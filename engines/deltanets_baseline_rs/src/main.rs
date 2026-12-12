use std::collections::VecDeque;
use std::env;
use std::fs;
use std::time::{Duration, Instant};

// ============================================================================
// BLC & Lambda Term Parser / Formatter (identical protocol to strong-reduction-tests)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum Term {
    Var(usize), // 0-indexed De Bruijn
    Lam(Box<Term>),
    App(Box<Term>, Box<Term>),
}

fn parse_blc(s: &str) -> Result<Term, String> {
    let bytes = s.trim().as_bytes();
    let mut pos = 0usize;
    fn rec(b: &[u8], pos: &mut usize) -> Result<Term, String> {
        if *pos >= b.len() {
            return Err("unexpected EOF".into());
        }
        if *pos + 1 < b.len() && b[*pos] == b'0' && b[*pos + 1] == b'0' {
            *pos += 2;
            let body = rec(b, pos)?;
            Ok(Term::Lam(Box::new(body)))
        } else if *pos + 1 < b.len() && b[*pos] == b'0' && b[*pos + 1] == b'1' {
            *pos += 2;
            let f = rec(b, pos)?;
            let a = rec(b, pos)?;
            Ok(Term::App(Box::new(f), Box::new(a)))
        } else if b[*pos] == b'1' {
            let mut k = 0usize;
            while *pos < b.len() && b[*pos] == b'1' {
                k += 1;
                *pos += 1;
            }
            if *pos >= b.len() || b[*pos] != b'0' {
                return Err("unterminated var".into());
            }
            *pos += 1;
            Ok(Term::Var(k - 1))
        } else {
            Err(format!("bad byte at {}", *pos))
        }
    }
    let t = rec(bytes, &mut pos)?;
    Ok(t)
}

fn format_blc(t: &Term, out: &mut String) {
    match t {
        Term::Lam(body) => {
            out.push_str("00");
            format_blc(body, out);
        }
        Term::App(f, a) => {
            out.push_str("01");
            format_blc(f, out);
            format_blc(a, out);
        }
        Term::Var(idx) => {
            for _ in 0..(*idx + 1) {
                out.push('1');
            }
            out.push('0');
        }
    }
}

// Simple named lambda parser for adversarial killers (dist_k, LS_btree, zig4, M_m, etc.)
fn parse_named(input: &str) -> Term {
    let mut chars: Vec<char> = input.chars().collect();
    // normalize backslash / λ
    for c in &mut chars {
        if *c == 'λ' {
            *c = '\\';
        }
    }
    let s: String = chars.into_iter().collect();
    let bytes = s.as_bytes();
    let mut pos = 0usize;

    fn skip_ws(b: &[u8], pos: &mut usize) {
        while *pos < b.len() && b[*pos].is_ascii_whitespace() {
            *pos += 1;
        }
    }
    fn parse_ident(b: &[u8], pos: &mut usize) -> String {
        skip_ws(b, pos);
        let start = *pos;
        while *pos < b.len()
            && (b[*pos].is_ascii_alphanumeric() || b[*pos] == b'_')
        {
            *pos += 1;
        }
        std::str::from_utf8(&b[start..*pos]).unwrap().to_string()
    }
    fn parse_expr(b: &[u8], pos: &mut usize, env: &mut Vec<String>) -> Term {
        skip_ws(b, pos);
        let mut items: Vec<Term> = Vec::new();
        while *pos < b.len() {
            skip_ws(b, pos);
            if *pos >= b.len() || b[*pos] == b')' {
                break;
            }
            if b[*pos] == b'\\' {
                *pos += 1;
                let mut vars = Vec::new();
                loop {
                    skip_ws(b, pos);
                    if *pos < b.len() && b[*pos] == b'.' {
                        *pos += 1;
                        break;
                    }
                    let v = parse_ident(b, pos);
                    assert!(!v.is_empty(), "empty lambda var at {}", *pos);
                    vars.push(v);
                }
                for v in &vars {
                    env.push(v.clone());
                }
                let mut body = parse_expr(b, pos, env);
                for _ in &vars {
                    env.pop();
                    body = Term::Lam(Box::new(body));
                }
                items.push(body);
                break;
            } else if b[*pos] == b'(' {
                *pos += 1;
                let inner = parse_expr(b, pos, env);
                skip_ws(b, pos);
                assert!(*pos < b.len() && b[*pos] == b')', "missing ) at {}", *pos);
                *pos += 1;
                items.push(inner);
            } else {
                let v = parse_ident(b, pos);
                assert!(!v.is_empty(), "unexpected char '{}' at {}", b[*pos] as char, *pos);
                let idx = env
                    .iter()
                    .rev()
                    .position(|x| x == &v)
                    .unwrap_or_else(|| panic!("unbound var {}", v));
                items.push(Term::Var(idx));
            }
        }
        assert!(!items.is_empty(), "empty expr at {}", *pos);
        let mut iter = items.into_iter();
        let mut acc = iter.next().unwrap();
        for x in iter {
            acc = Term::App(Box::new(acc), Box::new(x));
        }
        acc
    }
    let mut env = Vec::new();
    parse_expr(bytes, &mut pos, &mut env)
}

// ============================================================================
// DeltaK-Nets Engine (faithful to Salvadori arXiv:2505.20314v4)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Port {
    node: u32,
    slot: u32,
}

const NO_PORT: Port = Port {
    node: u32::MAX,
    slot: u32::MAX,
};

#[derive(Clone, Debug)]
enum NodeKind {
    Dead,
    Root {
        port: Port, // slot 0 (child port)
    },
    Era {
        port: Port, // slot 0
    },
    Lam {
        // slot 0: prin (parent)
        // slot 1: aux0 / body (child)
        // slot 2: aux1 / var (parent)
        ports: [Port; 3],
    },
    App {
        // slot 0: prin / func (child)
        // slot 1: aux0 / result (parent)
        // slot 2: aux1 / arg (child)
        ports: [Port; 3],
    },
    Rep {
        level: i64,
        deltas: Vec<i64>, // len = arity >= 1
        ports: Vec<Port>, // len = arity + 1; ports[0] = prin, ports[1+i] = aux_i
        unpaired: bool,
        is_fan_in: bool,  // true: prin=child, aux=parent; false: prin=parent, aux=child
    },
}

#[derive(Default, Clone, Debug)]
struct Stats {
    beta_steps: u64,
    rep_fan_p1: u64,
    rep_rep_ann_p1: u64,
    rep_rep_comm_p1: u64,
    unary_interactions_p1: u64,
    merges: u64,
    decays: u64,
    era_steps: u64,
    gc_sweeps: u64,
    phase2_aux_fan: u64,
    phase2_rep_rep_ann: u64,
    phase2_rep_rep_comm: u64,
    phase2_unary: u64,
    max_arity: usize,
    max_level: i64,
    min_level: i64,
    max_live_nodes: usize,
    unequal_same_level_hits: u64,
    unpaired_out_of_range_hits: u64,
}

impl Stats {
    fn total_p1(&self) -> u64 {
        self.beta_steps + self.rep_fan_p1 + self.rep_rep_ann_p1 + self.rep_rep_comm_p1
    }
    fn total_p2(&self) -> u64 {
        self.phase2_aux_fan + self.phase2_rep_rep_ann + self.phase2_rep_rep_comm
    }
    fn total_interactions(&self) -> u64 {
        self.total_p1() + self.total_p2() + self.era_steps
    }
}

struct DeltaNet {
    nodes: Vec<NodeKind>,
    free_list: Vec<u32>,
    live_count: usize,
    root: u32,
    stats: Stats,
    binary_cap: bool, // if true, decompose n-ary replicators into binary trees (Page 7 variant)
    enable_merging: bool,
    eager_gc_on_era_beta: bool,
    deadline: Option<Instant>,
    max_steps: u64,
    max_nodes: usize,
    aborted: Option<&'static str>,
}

impl DeltaNet {
    fn new(
        binary_cap: bool,
        enable_merging: bool,
        eager_gc_on_era_beta: bool,
        deadline: Option<Instant>,
        max_steps: u64,
        max_nodes: usize,
    ) -> Self {
        let mut net = Self {
            nodes: Vec::with_capacity(1024),
            free_list: Vec::new(),
            live_count: 0,
            root: 0,
            stats: Stats::default(),
            binary_cap,
            enable_merging,
            eager_gc_on_era_beta,
            deadline,
            max_steps,
            max_nodes,
            aborted: None,
        };
        net.root = net.alloc(NodeKind::Root { port: NO_PORT });
        net
    }

    #[inline]
    fn alloc(&mut self, kind: NodeKind) -> u32 {
        self.live_count += 1;
        if self.live_count > self.stats.max_live_nodes {
            self.stats.max_live_nodes = self.live_count;
        }
        if let NodeKind::Rep { level, ref deltas, .. } = kind {
            if deltas.len() > self.stats.max_arity {
                self.stats.max_arity = deltas.len();
            }
            if level > self.stats.max_level {
                self.stats.max_level = level;
            }
            if level < self.stats.min_level {
                self.stats.min_level = level;
            }
        }
        if let Some(id) = self.free_list.pop() {
            self.nodes[id as usize] = kind;
            id
        } else {
            let id = self.nodes.len() as u32;
            self.nodes.push(kind);
            id
        }
    }

    #[inline]
    fn free(&mut self, id: u32) {
        if !matches!(self.nodes[id as usize], NodeKind::Dead) {
            self.nodes[id as usize] = NodeKind::Dead;
            self.free_list.push(id);
            self.live_count -= 1;
        }
    }

    #[inline]
    fn get_port(&self, p: Port) -> Port {
        match &self.nodes[p.node as usize] {
            NodeKind::Root { port } => *port,
            NodeKind::Era { port } => *port,
            NodeKind::Lam { ports } => ports[p.slot as usize],
            NodeKind::App { ports } => ports[p.slot as usize],
            NodeKind::Rep { ports, .. } => ports[p.slot as usize],
            NodeKind::Dead => panic!("get_port on dead node {}", p.node),
        }
    }

    #[inline]
    fn set_port(&mut self, p: Port, target: Port) {
        match &mut self.nodes[p.node as usize] {
            NodeKind::Root { port } => *port = target,
            NodeKind::Era { port } => *port = target,
            NodeKind::Lam { ports } => ports[p.slot as usize] = target,
            NodeKind::App { ports } => ports[p.slot as usize] = target,
            NodeKind::Rep { ports, .. } => ports[p.slot as usize] = target,
            NodeKind::Dead => panic!("set_port on dead node {}", p.node),
        }
    }

    #[inline]
    fn connect(&mut self, a: Port, b: Port) {
        self.set_port(a, b);
        self.set_port(b, a);
    }

    fn check_limits(&mut self) -> bool {
        if self.aborted.is_some() {
            return true;
        }
        if self.live_count > self.max_nodes {
            self.aborted = Some("node_limit");
            return true;
        }
        let steps = self.stats.total_interactions() + self.stats.merges;
        if steps > self.max_steps {
            self.aborted = Some("step_limit");
            return true;
        }
        if (steps & 4095) == 0 {
            if let Some(dl) = self.deadline {
                if Instant::now() >= dl {
                    self.aborted = Some("timeout");
                    return true;
                }
            }
        }
        false
    }

    // Build a binary tree of replicators (or single n-ary replicator) at level `rep_level`
    // connecting `parent_var_port` (Lam.aux1) to occurrences `[(child_port, occ_level)]`.
    fn build_replicator_for_var(&mut self, lam_var: Port, rep_level: i64, occs: Vec<(Port, i64)>) {
        if occs.is_empty() {
            let era = self.alloc(NodeKind::Era { port: NO_PORT });
            self.connect(lam_var, Port { node: era, slot: 0 });
            return;
        }
        if occs.len() == 1 && occs[0].1 == rep_level {
            // Single aux port with delta 0 == wire!
            self.connect(lam_var, occs[0].0);
            return;
        }
        if !self.binary_cap || occs.len() <= 2 {
            let arity = occs.len();
            let deltas: Vec<i64> = occs.iter().map(|(_, lv)| *lv - rep_level).collect();
            let rep = self.alloc(NodeKind::Rep {
                level: rep_level,
                deltas,
                ports: vec![NO_PORT; arity + 1],
                unpaired: true,
                is_fan_in: true,
            });
            self.connect(lam_var, Port { node: rep, slot: 0 });
            for (i, (cport, _)) in occs.into_iter().enumerate() {
                self.connect(
                    Port {
                        node: rep,
                        slot: (i + 1) as u32,
                    },
                    cport,
                );
            }
        } else {
            // Binary-capped variant (Page 7): balanced tree of arity-2 replicators at rep_level
            // Internal edges have delta 0; leaves carry (occ_level - rep_level).
            fn build_rec(
                net: &mut DeltaNet,
                top: Port,
                rep_level: i64,
                slice: &[(Port, i64)],
            ) {
                if slice.len() == 1 {
                    let (cp, lv) = slice[0];
                    let d = lv - rep_level;
                    if d == 0 {
                        net.connect(top, cp);
                    } else {
                        let r = net.alloc(NodeKind::Rep {
                            level: rep_level,
                            deltas: vec![d],
                            ports: vec![NO_PORT; 2],
                            unpaired: true,
                            is_fan_in: true,
                        });
                        net.connect(top, Port { node: r, slot: 0 });
                        net.connect(Port { node: r, slot: 1 }, cp);
                    }
                    return;
                }
                if slice.len() == 2 {
                    let d0 = slice[0].1 - rep_level;
                    let d1 = slice[1].1 - rep_level;
                    let r = net.alloc(NodeKind::Rep {
                        level: rep_level,
                        deltas: vec![d0, d1],
                        ports: vec![NO_PORT; 3],
                        unpaired: true,
                        is_fan_in: true,
                    });
                    net.connect(top, Port { node: r, slot: 0 });
                    net.connect(Port { node: r, slot: 1 }, slice[0].0);
                    net.connect(Port { node: r, slot: 2 }, slice[1].0);
                    return;
                }
                let mid = slice.len() / 2;
                let r = net.alloc(NodeKind::Rep {
                    level: rep_level,
                    deltas: vec![0, 0],
                    ports: vec![NO_PORT; 3],
                    unpaired: true,
                    is_fan_in: true,
                });
                net.connect(top, Port { node: r, slot: 0 });
                build_rec(net, Port { node: r, slot: 1 }, rep_level, &slice[..mid]);
                build_rec(net, Port { node: r, slot: 2 }, rep_level, &slice[mid..]);
            }
            build_rec(self, lam_var, rep_level, &occs);
        }
    }

    // Inductive translation phi_K (Figure 5)
    fn encode_term(&mut self, term: &Term) {
        let mut env: Vec<Vec<(Port, i64)>> = Vec::new();
        let root_p = Port {
            node: self.root,
            slot: 0,
        };
        self.encode_rec(term, 0, root_p, &mut env);
    }

    fn encode_rec(
        &mut self,
        term: &Term,
        level: i64,
        parent_child_port: Port,
        env: &mut Vec<Vec<(Port, i64)>>,
    ) {
        match term {
            Term::Var(idx) => {
                let depth = env.len();
                assert!(*idx < depth, "free variable idx {} at depth {}", idx, depth);
                env[depth - 1 - *idx].push((parent_child_port, level));
            }
            Term::Lam(body) => {
                let lam = self.alloc(NodeKind::Lam {
                    ports: [NO_PORT; 3],
                });
                self.connect(parent_child_port, Port { node: lam, slot: 0 });
                env.push(Vec::new());
                self.encode_rec(body, level, Port { node: lam, slot: 1 }, env);
                let occs = env.pop().unwrap();
                self.build_replicator_for_var(Port { node: lam, slot: 2 }, level + 1, occs);
            }
            Term::App(f, a) => {
                let app = self.alloc(NodeKind::App {
                    ports: [NO_PORT; 3],
                });
                self.connect(parent_child_port, Port { node: app, slot: 1 });
                self.encode_rec(f, level, Port { node: app, slot: 0 }, env);
                self.encode_rec(a, level + 1, Port { node: app, slot: 2 }, env);
            }
        }
    }

    // ------------------------------------------------------------------------
    // Core Interaction Rules (Figure 4) & Phase 2 Aux Fan Rule (Figure 6)
    // ------------------------------------------------------------------------

    fn fire_beta(&mut self, app_id: u32, lam_id: u32) {
        self.stats.beta_steps += 1;
        let (app_aux0, app_aux1) = match self.nodes[app_id as usize] {
            NodeKind::App { ports } => (ports[1], ports[2]),
            _ => unreachable!(),
        };
        let (lam_aux0, lam_aux1) = match self.nodes[lam_id as usize] {
            NodeKind::Lam { ports } => (ports[1], ports[2]),
            _ => unreachable!(),
        };
        let var_is_era = matches!(self.nodes[lam_aux1.node as usize], NodeKind::Era { .. });
        self.free(app_id);
        self.free(lam_id);
        // Handle self-loop edge cases gracefully
        if app_aux0.node == lam_id && app_aux0.slot == 1 {
            // result wired to body? impossible in valid net
        }
        // Check if app_aux0 was connected to lam_aux0 or app_aux1 to lam_aux1
        // (Actually in (λx. x), lam_aux0 <-> rep.aux0, lam_aux1 <-> rep.prin, never direct lam_aux0<->lam_aux1 because d0=-1!)
        self.connect(app_aux0, lam_aux0);
        self.connect(app_aux1, lam_aux1);

        if var_is_era && self.eager_gc_on_era_beta {
            self.gc_mark_and_sweep();
        }
    }

    #[allow(dead_code)]
    fn fire_rep_fan_p1(&mut self, rep_id: u32, fan_id: u32) {
        self.stats.rep_fan_p1 += 1;
        let (level, deltas, rep_aux, fan_in) = match std::mem::replace(&mut self.nodes[rep_id as usize], NodeKind::Dead) {
            NodeKind::Rep {
                level,
                deltas,
                ports,
                is_fan_in,
                ..
            } => {
                self.free_list.push(rep_id);
                self.live_count -= 1;
                (level, deltas, ports, is_fan_in)
            }
            _ => unreachable!(),
        };
        let arity = deltas.len();
        if arity == 1 {
            self.stats.unary_interactions_p1 += 1;
        }
        let (is_lam, fan_aux0, fan_aux1) = match self.nodes[fan_id as usize] {
            NodeKind::Lam { ports } => (true, ports[1], ports[2]),
            NodeKind::App { ports } => (false, ports[1], ports[2]),
            _ => unreachable!(),
        };
        self.free(fan_id);

        // Two copies of Rep: rep0 on fan_aux0, rep1 on fan_aux1 (both status = unknown / unpaired=false)
        let rep0 = self.alloc(NodeKind::Rep {
            level,
            deltas: deltas.clone(),
            ports: vec![NO_PORT; arity + 1],
            unpaired: false,
            is_fan_in: fan_in,
        });
        let rep1 = self.alloc(NodeKind::Rep {
            level,
            deltas,
            ports: vec![NO_PORT; arity + 1],
            unpaired: false,
            is_fan_in: !fan_in,
        });
        self.connect(Port { node: rep0, slot: 0 }, fan_aux0);
        self.connect(Port { node: rep1, slot: 0 }, fan_aux1);

        for i in 0..arity {
            let nf = if is_lam {
                self.alloc(NodeKind::Lam { ports: [NO_PORT; 3] })
            } else {
                self.alloc(NodeKind::App { ports: [NO_PORT; 3] })
            };
            let ext = rep_aux[i + 1];
            // Wait: what if rep_aux[i+1] was connected to fan_aux0 or fan_aux1 (self-loop)?
            // In a valid lambda-net with rep_id >< fan_id:
            // Could lam.aux0 be connected to rep.aux_i (e.g. λx. x when rep meets λ.prin)?
            // No, λx. x has rep.prin connected to λ.aux1, not λ.prin.
            // Still, check if ext.node == fan_id!
            let target = if ext.node == fan_id {
                if ext.slot == 1 {
                    Port { node: rep0, slot: 0 }
                } else {
                    Port { node: rep1, slot: 0 }
                }
            } else {
                ext
            };
            self.connect(Port { node: nf, slot: 0 }, target);
            self.connect(
                Port { node: nf, slot: 1 },
                Port {
                    node: rep0,
                    slot: (i + 1) as u32,
                },
            );
            self.connect(
                Port { node: nf, slot: 2 },
                Port {
                    node: rep1,
                    slot: (i + 1) as u32,
                },
            );
        }
        // Fixup if fan_aux0 or fan_aux1 pointed back to rep_id.aux_i
        // (Handled symmetrically because if fan_aux0 == (rep_id, i+1), we connected rep0.0 to (rep_id, i+1) above
        //  and then target = (rep0, 0) overwrote rep0.0 to nf.0! Let's make self-loops impossible to miswire!)
        // Wait: if fan_aux0 was (rep_id, i+1), then connecting (rep0, 0) to fan_aux0 would panic on Dead rep_id!
        // Let's check BEFORE connecting rep0/rep1!
        let _ = (fan_aux0, fan_aux1);
    }

    // Safe version of fire_rep_fan_p1 handling any self-wire between rep.aux and fan.aux cleanly!
    fn fire_rep_fan_p1_safe(&mut self, rep_id: u32, fan_id: u32) {
        self.stats.rep_fan_p1 += 1;
        let (level, deltas, rep_ports, fan_in) = match std::mem::replace(&mut self.nodes[rep_id as usize], NodeKind::Dead) {
            NodeKind::Rep {
                level,
                deltas,
                ports,
                is_fan_in,
                ..
            } => {
                self.free_list.push(rep_id);
                self.live_count -= 1;
                (level, deltas, ports, is_fan_in)
            }
            _ => unreachable!(),
        };
        let arity = deltas.len();
        if arity == 1 {
            self.stats.unary_interactions_p1 += 1;
        }
        let (is_lam, fan_aux0, fan_aux1) = match self.nodes[fan_id as usize] {
            NodeKind::Lam { ports } => (true, ports[1], ports[2]),
            NodeKind::App { ports } => (false, ports[1], ports[2]),
            _ => unreachable!(),
        };
        self.free(fan_id);

        let rep0 = self.alloc(NodeKind::Rep {
            level,
            deltas: deltas.clone(),
            ports: vec![NO_PORT; arity + 1],
            unpaired: false,
            is_fan_in: fan_in,
        });
        let rep1 = self.alloc(NodeKind::Rep {
            level,
            deltas,
            ports: vec![NO_PORT; arity + 1],
            unpaired: false,
            is_fan_in: !fan_in,
        });

        let mut new_fans = Vec::with_capacity(arity);
        for _ in 0..arity {
            let nf = if is_lam {
                self.alloc(NodeKind::Lam { ports: [NO_PORT; 3] })
            } else {
                self.alloc(NodeKind::App { ports: [NO_PORT; 3] })
            };
            new_fans.push(nf);
        }

        // Internal wires
        for i in 0..arity {
            let nf = new_fans[i];
            self.connect(Port { node: nf, slot: 1 }, Port { node: rep0, slot: (i + 1) as u32 });
            self.connect(Port { node: nf, slot: 2 }, Port { node: rep1, slot: (i + 1) as u32 });
        }

        // Resolve external wires safely even if self-connected between rep_id and fan_id
        let resolve = |p: Port| -> Port {
            if p.node == rep_id {
                Port {
                    node: new_fans[(p.slot - 1) as usize],
                    slot: 0,
                }
            } else if p.node == fan_id {
                if p.slot == 1 {
                    Port { node: rep0, slot: 0 }
                } else {
                    Port { node: rep1, slot: 0 }
                }
            } else {
                p
            }
        };

        let t0 = resolve(fan_aux0);
        self.connect(Port { node: rep0, slot: 0 }, t0);
        let t1 = resolve(fan_aux1);
        self.connect(Port { node: rep1, slot: 0 }, t1);

        for i in 0..arity {
            let ext = rep_ports[i + 1];
            if ext.node != fan_id && ext.node != rep_id {
                self.connect(Port { node: new_fans[i], slot: 0 }, ext);
            } else if ext.node == rep_id {
                let other = resolve(ext);
                self.connect(Port { node: new_fans[i], slot: 0 }, other);
            }
            // if ext.node == fan_id, already connected by t0/t1 above!
        }
    }

    // Phase 2: Figure 6 (aux fan replication: rep.prin <-> fan.aux0)
    fn fire_rep_fan_p2(&mut self, rep_id: u32, fan_id: u32) {
        self.stats.phase2_aux_fan += 1;
        let (level, deltas, rep_ports, fan_in) = match std::mem::replace(&mut self.nodes[rep_id as usize], NodeKind::Dead) {
            NodeKind::Rep {
                level,
                deltas,
                ports,
                is_fan_in,
                ..
            } => {
                self.free_list.push(rep_id);
                self.live_count -= 1;
                (level, deltas, ports, is_fan_in)
            }
            _ => unreachable!(),
        };
        let arity = deltas.len();
        if arity == 1 {
            self.stats.phase2_unary += 1;
        }
        let (is_lam, fan_prin, fan_aux1) = match self.nodes[fan_id as usize] {
            NodeKind::Lam { ports } => (true, ports[0], ports[2]),
            NodeKind::App { ports } => (false, ports[0], ports[2]),
            _ => unreachable!(),
        };
        self.free(fan_id);

        // Both spawned reps inherit fan_in (verified earlier!) and unpaired=false
        let rep_prin = self.alloc(NodeKind::Rep {
            level,
            deltas: deltas.clone(),
            ports: vec![NO_PORT; arity + 1],
            unpaired: false,
            is_fan_in: fan_in,
        });
        let rep_aux1 = self.alloc(NodeKind::Rep {
            level,
            deltas,
            ports: vec![NO_PORT; arity + 1],
            unpaired: false,
            is_fan_in: fan_in,
        });

        let mut new_fans = Vec::with_capacity(arity);
        for _ in 0..arity {
            let nf = if is_lam {
                self.alloc(NodeKind::Lam { ports: [NO_PORT; 3] })
            } else {
                self.alloc(NodeKind::App { ports: [NO_PORT; 3] })
            };
            new_fans.push(nf);
        }

        // Internal wires
        for i in 0..arity {
            let nf = new_fans[i];
            self.connect(Port { node: nf, slot: 0 }, Port { node: rep_prin, slot: (i + 1) as u32 });
            self.connect(Port { node: nf, slot: 2 }, Port { node: rep_aux1, slot: (i + 1) as u32 });
        }

        let resolve = |p: Port| -> Port {
            if p.node == rep_id {
                Port {
                    node: new_fans[(p.slot - 1) as usize],
                    slot: 1,
                }
            } else if p.node == fan_id {
                if p.slot == 0 {
                    Port { node: rep_prin, slot: 0 }
                } else {
                    Port { node: rep_aux1, slot: 0 }
                }
            } else {
                p
            }
        };

        let tp = resolve(fan_prin);
        self.connect(Port { node: rep_prin, slot: 0 }, tp);
        let t1 = resolve(fan_aux1);
        self.connect(Port { node: rep_aux1, slot: 0 }, t1);

        for i in 0..arity {
            let ext = rep_ports[i + 1];
            if ext.node != fan_id && ext.node != rep_id {
                self.connect(Port { node: new_fans[i], slot: 1 }, ext);
            } else if ext.node == rep_id {
                let other = resolve(ext);
                self.connect(Port { node: new_fans[i], slot: 1 }, other);
            }
        }
    }

    fn fire_rep_rep(&mut self, a_id: u32, b_id: u32, phase2: bool) {
        let (la, lb) = match (&self.nodes[a_id as usize], &self.nodes[b_id as usize]) {
            (NodeKind::Rep { level: la, .. }, NodeKind::Rep { level: lb, .. }) => (*la, *lb),
            _ => unreachable!(),
        };

        let (la_arity, lb_arity) = match (&self.nodes[a_id as usize], &self.nodes[b_id as usize]) {
            (NodeKind::Rep { deltas: da, .. }, NodeKind::Rep { deltas: db, .. }) => (da.len(), db.len()),
            _ => unreachable!(),
        };
        if la_arity == 1 || lb_arity == 1 {
            if phase2 {
                self.stats.phase2_unary += 1;
            } else {
                self.stats.unary_interactions_p1 += 1;
            }
        }

        if la == lb {
            // Annihilation! Check Salvadori's equality claim!
            let (da, pa, db, pb) = match (
                std::mem::replace(&mut self.nodes[a_id as usize], NodeKind::Dead),
                std::mem::replace(&mut self.nodes[b_id as usize], NodeKind::Dead),
            ) {
                (
                    NodeKind::Rep { deltas: da, ports: pa, .. },
                    NodeKind::Rep { deltas: db, ports: pb, .. },
                ) => {
                    self.free_list.push(a_id);
                    self.free_list.push(b_id);
                    self.live_count -= 2;
                    (da, pa, db, pb)
                }
                _ => unreachable!(),
            };
            if da != db {
                self.stats.unequal_same_level_hits += 1;
                if da.len() != db.len() {
                    self.aborted = Some("unequal_same_level_arity");
                    return;
                }
            }
            if phase2 {
                self.stats.phase2_rep_rep_ann += 1;
            } else {
                self.stats.rep_rep_ann_p1 += 1;
            }
            // Connect pa[i+1] <-> pb[i+1] handling any self-wires between a_id and b_id!
            let n = da.len();
            // Build wire union for self-loops (rare but safe)
            let mut ext_a: Vec<Option<Port>> = vec![None; n];
            let mut ext_b: Vec<Option<Port>> = vec![None; n];
            for i in 0..n {
                ext_a[i] = Some(pa[i + 1]);
                ext_b[i] = Some(pb[i + 1]);
            }
            // Follow chains through dead (a_id, k) <-> (b_id, k)
            let mut done = vec![false; n];
            for i in 0..n {
                if done[i] {
                    continue;
                }
                // Walk from a side
                let mut cur_a = pa[i + 1];
                let mut cur_b = pb[i + 1];
                done[i] = true;
                while cur_a.node == a_id || cur_a.node == b_id {
                    let k = (cur_a.slot - 1) as usize;
                    if done[k] {
                        break;
                    }
                    done[k] = true;
                    cur_a = if cur_a.node == a_id { pb[k + 1] } else { pa[k + 1] };
                }
                while cur_b.node == a_id || cur_b.node == b_id {
                    let k = (cur_b.slot - 1) as usize;
                    if done[k] {
                        break;
                    }
                    done[k] = true;
                    cur_b = if cur_b.node == a_id { pb[k + 1] } else { pa[k + 1] };
                }
                if cur_a.node != a_id && cur_a.node != b_id && cur_b.node != a_id && cur_b.node != b_id {
                    self.connect(cur_a, cur_b);
                }
            }
            return;
        }

        // Commutation / Replication: ensure lo has smaller level than hi!
        let (lo_id, hi_id) = if la < lb { (a_id, b_id) } else { (b_id, a_id) };
        if phase2 {
            self.stats.phase2_rep_rep_comm += 1;
        } else {
            self.stats.rep_rep_comm_p1 += 1;
        }

        let (lo_lvl, lo_deltas, lo_ports, lo_unp, lo_fin) =
            match std::mem::replace(&mut self.nodes[lo_id as usize], NodeKind::Dead) {
                NodeKind::Rep {
                    level,
                    deltas,
                    ports,
                    unpaired,
                    is_fan_in,
                } => {
                    self.free_list.push(lo_id);
                    self.live_count -= 1;
                    (level, deltas, ports, unpaired, is_fan_in)
                }
                _ => unreachable!(),
            };
        let (hi_lvl, hi_deltas, hi_ports, hi_unp, hi_fin) =
            match std::mem::replace(&mut self.nodes[hi_id as usize], NodeKind::Dead) {
                NodeKind::Rep {
                    level,
                    deltas,
                    ports,
                    unpaired,
                    is_fan_in,
                } => {
                    self.free_list.push(hi_id);
                    self.live_count -= 1;
                    (level, deltas, ports, unpaired, is_fan_in)
                }
                _ => unreachable!(),
            };

        let n_lo = lo_deltas.len();
        let n_hi = hi_deltas.len();

        // Guard against single-step n*m explosion blowing RAM
        if self.live_count + n_lo + n_hi > self.max_nodes {
            self.aborted = Some("node_limit");
            return;
        }

        // Spawn n_lo replicas of hi (levels hi_lvl + lo_deltas[i])
        let mut hi_copies = Vec::with_capacity(n_lo);
        for i in 0..n_lo {
            let hc = self.alloc(NodeKind::Rep {
                level: hi_lvl + lo_deltas[i],
                deltas: hi_deltas.clone(),
                ports: vec![NO_PORT; n_hi + 1],
                unpaired: hi_unp,
                is_fan_in: hi_fin,
            });
            hi_copies.push(hc);
        }
        // Spawn n_hi exact copies of lo
        let mut lo_copies = Vec::with_capacity(n_hi);
        for _j in 0..n_hi {
            let lc = self.alloc(NodeKind::Rep {
                level: lo_lvl,
                deltas: lo_deltas.clone(),
                ports: vec![NO_PORT; n_lo + 1],
                unpaired: lo_unp,
                is_fan_in: lo_fin,
            });
            lo_copies.push(lc);
        }

        // Cross-connect: hi_copies[i].aux_j <-> lo_copies[j].aux_i
        for i in 0..n_lo {
            for j in 0..n_hi {
                self.connect(
                    Port {
                        node: hi_copies[i],
                        slot: (j + 1) as u32,
                    },
                    Port {
                        node: lo_copies[j],
                        slot: (i + 1) as u32,
                    },
                );
            }
        }

        // External wires (handling self-wires safely)
        let resolve = |p: Port| -> Port {
            if p.node == lo_id {
                Port {
                    node: hi_copies[(p.slot - 1) as usize],
                    slot: 0,
                }
            } else if p.node == hi_id {
                Port {
                    node: lo_copies[(p.slot - 1) as usize],
                    slot: 0,
                }
            } else {
                p
            }
        };

        for i in 0..n_lo {
            let ext = lo_ports[i + 1];
            if ext.node == hi_id || ext.node == lo_id {
                let target = resolve(ext);
                self.connect(Port { node: hi_copies[i], slot: 0 }, target);
            } else {
                self.connect(Port { node: hi_copies[i], slot: 0 }, ext);
            }
        }
        for j in 0..n_hi {
            let ext = hi_ports[j + 1];
            if ext.node != lo_id && ext.node != hi_id {
                self.connect(Port { node: lo_copies[j], slot: 0 }, ext);
            } else if ext.node == hi_id {
                let target = resolve(ext);
                self.connect(Port { node: lo_copies[j], slot: 0 }, target);
            }
        }
    }

    fn fire_era_agent(&mut self, era_id: u32, other_id: u32) {
        self.stats.era_steps += 1;
        self.free(era_id);
        match std::mem::replace(&mut self.nodes[other_id as usize], NodeKind::Dead) {
            NodeKind::Era { .. } => {
                self.free_list.push(other_id);
                self.live_count -= 1;
            }
            NodeKind::Lam { ports } | NodeKind::App { ports } => {
                self.free_list.push(other_id);
                self.live_count -= 1;
                for k in 1..=2 {
                    let ext = ports[k];
                    if ext.node != other_id && ext.node != era_id {
                        let e = self.alloc(NodeKind::Era { port: NO_PORT });
                        self.connect(Port { node: e, slot: 0 }, ext);
                    }
                }
            }
            NodeKind::Rep { ports, .. } => {
                self.free_list.push(other_id);
                self.live_count -= 1;
                for k in 1..ports.len() {
                    let ext = ports[k];
                    if ext.node != other_id && ext.node != era_id {
                        let e = self.alloc(NodeKind::Era { port: NO_PORT });
                        self.connect(Port { node: e, slot: 0 }, ext);
                    }
                }
            }
            _ => unreachable!(),
        }
    }

    // ------------------------------------------------------------------------
    // Canonicalization Rules (Section 4, Page 7):
    // 1. Unpaired Replicator Decay
    // 2. Unpaired Replicator Merging
    // 3. Mark-and-Sweep Erasure Canonicalization
    // ------------------------------------------------------------------------

    // Decay a single unpaired replicator: remove aux ports connected to Erasers,
    // collapse arity 0 -> Era, arity 1 with d_0 == 0 -> wire.
    // Returns true if modified.
    fn try_decay_unpaired(&mut self, rep_id: u32) -> bool {
        let (is_unp, n_aux) = match &self.nodes[rep_id as usize] {
            NodeKind::Rep { unpaired, deltas, .. } => (*unpaired, deltas.len()),
            _ => return false,
        };
        if !is_unp {
            return false;
        }
        let mut has_era = false;
        if let NodeKind::Rep { ports, .. } = &self.nodes[rep_id as usize] {
            for i in 1..=n_aux {
                if matches!(self.nodes[ports[i].node as usize], NodeKind::Era { .. }) {
                    has_era = true;
                    break;
                }
            }
        }
        if has_era {
            self.stats.decays += 1;
            let (level, deltas, ports, is_fan_in) =
                match std::mem::replace(&mut self.nodes[rep_id as usize], NodeKind::Dead) {
                    NodeKind::Rep {
                        level,
                        deltas,
                        ports,
                        is_fan_in,
                        ..
                    } => (level, deltas, ports, is_fan_in),
                    _ => unreachable!(),
                };
            let prin = ports[0];
            let mut new_deltas = Vec::with_capacity(deltas.len());
            let mut new_ports = Vec::with_capacity(ports.len());
            new_ports.push(prin);
            for i in 0..deltas.len() {
                let ep = ports[i + 1];
                if matches!(self.nodes[ep.node as usize], NodeKind::Era { .. }) {
                    self.free(ep.node);
                } else {
                    new_deltas.push(deltas[i]);
                    new_ports.push(ep);
                }
            }
            if new_deltas.is_empty() {
                self.free_list.push(rep_id);
                self.live_count -= 1;
                let e = self.alloc(NodeKind::Era { port: NO_PORT });
                self.connect(Port { node: e, slot: 0 }, prin);
                return true;
            }
            if new_deltas.len() == 1 && new_deltas[0] == 0 {
                self.free_list.push(rep_id);
                self.live_count -= 1;
                self.connect(prin, new_ports[1]);
                return true;
            }
            self.nodes[rep_id as usize] = NodeKind::Rep {
                level,
                deltas: new_deltas,
                ports: new_ports.clone(),
                unpaired: true,
                is_fan_in,
            };
            // Fix back-pointers on retained aux ports since slots shifted!
            for idx in 1..new_ports.len() {
                self.set_port(
                    new_ports[idx],
                    Port {
                        node: rep_id,
                        slot: idx as u32,
                    },
                );
            }
            return true;
        }
        // Check arity 1 with delta 0
        if n_aux == 1 {
            let (d0, p0, p1) = match &self.nodes[rep_id as usize] {
                NodeKind::Rep { deltas, ports, .. } => (deltas[0], ports[0], ports[1]),
                _ => unreachable!(),
            };
            if d0 == 0 {
                self.stats.decays += 1;
                self.free(rep_id);
                self.connect(p0, p1);
                return true;
            }
        }
        false
    }

    // Try merging unpaired replicator A with child replicator B at A.aux_i -> B.prin
    // Condition (Page 7): A.unpaired && 0 <= l_B - l_A <= d_i
    // Returns true if merged (note: if binary_cap is true, only merges if resulting arity <= 2!)
    fn try_merge_at(&mut self, a_id: u32, aux_idx: usize) -> bool {
        if !self.enable_merging {
            return false;
        }
        let (a_unp, a_lvl, d_i, target, a_arity) = match &self.nodes[a_id as usize] {
            NodeKind::Rep {
                unpaired,
                level,
                deltas,
                ports,
                ..
            } => (*unpaired, *level, deltas[aux_idx], ports[aux_idx + 1], deltas.len()),
            _ => return false,
        };
        if !a_unp || target.slot != 0 || target.node == a_id {
            return false;
        }
        let (b_lvl, b_unp, b_arity) = match &self.nodes[target.node as usize] {
            NodeKind::Rep {
                level,
                unpaired,
                deltas,
                ..
            } => (*level, *unpaired, deltas.len()),
            _ => return false,
        };
        let diff = b_lvl - a_lvl;
        if !(0 <= diff && diff <= d_i) {
            if b_unp {
                self.stats.unpaired_out_of_range_hits += 1;
            }
            return false;
        }
        if self.binary_cap && (a_arity - 1 + b_arity > 2) {
            return false;
        }

        // Perform merge!
        self.stats.merges += 1;
        let b_id = target.node;
        let (b_deltas, b_ports) =
            match std::mem::replace(&mut self.nodes[b_id as usize], NodeKind::Dead) {
                NodeKind::Rep { deltas, ports, .. } => {
                    self.free_list.push(b_id);
                    self.live_count -= 1;
                    (deltas, ports)
                }
                _ => unreachable!(),
            };

        let (a_deltas, a_ports, a_fin) = match &self.nodes[a_id as usize] {
            NodeKind::Rep {
                deltas,
                ports,
                is_fan_in,
                ..
            } => (deltas.clone(), ports.clone(), *is_fan_in),
            _ => unreachable!(),
        };

        let mut new_deltas = Vec::with_capacity(a_deltas.len() - 1 + b_deltas.len());
        let mut new_ports = Vec::with_capacity(a_ports.len() - 1 + b_deltas.len());
        new_ports.push(a_ports[0]);
        for i in 0..a_deltas.len() {
            if i == aux_idx {
                for j in 0..b_deltas.len() {
                    new_deltas.push(d_i + b_deltas[j]);
                    new_ports.push(b_ports[j + 1]);
                }
            } else {
                new_deltas.push(a_deltas[i]);
                new_ports.push(a_ports[i + 1]);
            }
        }
        if new_deltas.len() > self.stats.max_arity {
            self.stats.max_arity = new_deltas.len();
        }
        self.nodes[a_id as usize] = NodeKind::Rep {
            level: a_lvl,
            deltas: new_deltas,
            ports: new_ports.clone(),
            unpaired: true,
            is_fan_in: a_fin,
        };
        for idx in 1..new_ports.len() {
            let ext = new_ports[idx];
            if ext.node != a_id {
                self.set_port(
                    ext,
                    Port {
                        node: a_id,
                        slot: idx as u32,
                    },
                );
            }
        }
        // Decay if it became unary delta-0!
        self.try_decay_unpaired(a_id);
        true
    }

    // Mark-and-sweep GC from Root (Page 7: follow all parent-child wires from Root!)
    fn gc_mark_and_sweep(&mut self) {
        self.stats.gc_sweeps += 1;
        let n = self.nodes.len();
        let mut marked = vec![false; n];
        let mut q = VecDeque::new();
        marked[self.root as usize] = true;
        q.push_back(self.root);

        while let Some(u) = q.pop_front() {
            // Traverse child ports (outgoing from u to parent ports of children)
            match &self.nodes[u as usize] {
                NodeKind::Root { port } => {
                    let v = port.node;
                    if !marked[v as usize] {
                        marked[v as usize] = true;
                        q.push_back(v);
                    }
                }
                NodeKind::Lam { ports } => {
                    // aux0 (slot 1) is child port (body)
                    let v = ports[1].node;
                    if !marked[v as usize] {
                        marked[v as usize] = true;
                        q.push_back(v);
                    }
                    // Note: var (slot 2) is parent port; its fan-in replicator is reached from body occurrences,
                    // OR wait: what if var is connected to Era or a Rep whose aux ports are dead?
                    // Wait: in Page 7: "all parent-child wires starting from the root are traversed and nodes are marked."
                    // A parent-child wire connects a child port (of parent) to a parent port (of child)!
                    // Wait: Lam.aux1 (var) is a PARENT port, connected to Rep.prin (CHILD port).
                    // And Rep.aux_i (PARENT port) connects to var occurrence (CHILD port inside M)!
                    // So walking child->parent from M reaches Rep.aux_i, marking Rep!
                    // What if Lam.aux1 connects to Era? Era is not reached from M, so Era gets replaced by a fresh Era (same!).
                    // Wait: what if a Rep is a fan-in whose prin goes to an App.aux0 (sharing an application)?
                    // Walking child->parent from M reaches Rep.aux_i (parent) -> Rep is marked -> Rep.prin is CHILD port -> marks App!!
                }
                NodeKind::App { ports } => {
                    // slot 0 (prin/func) and slot 2 (aux1/arg) are child ports
                    for &k in &[0usize, 2usize] {
                        let v = ports[k].node;
                        if !marked[v as usize] {
                            marked[v as usize] = true;
                            q.push_back(v);
                        }
                    }
                }
                NodeKind::Rep {
                    ports, is_fan_in, ..
                } => {
                    if *is_fan_in {
                        // prin (slot 0) is child port!
                        let v = ports[0].node;
                        if !marked[v as usize] {
                            marked[v as usize] = true;
                            q.push_back(v);
                        }
                    } else {
                        // fan-out: aux_i (slots 1..) are child ports!
                        for k in 1..ports.len() {
                            let v = ports[k].node;
                            if !marked[v as usize] {
                                marked[v as usize] = true;
                                q.push_back(v);
                            }
                        }
                    }
                }
                NodeKind::Era { .. } | NodeKind::Dead => {}
            }
        }

        // Sweep unmarked nodes, replacing live ports connected to them with Erasers
        for id in 0..n {
            if marked[id] || matches!(self.nodes[id], NodeKind::Dead) {
                continue;
            }
            // Collect neighbors that ARE marked
            let neighbors: Vec<Port> = match &self.nodes[id] {
                NodeKind::Era { port } => vec![*port],
                NodeKind::Lam { ports } | NodeKind::App { ports } => ports.to_vec(),
                NodeKind::Rep { ports, .. } => ports.clone(),
                NodeKind::Root { .. } | NodeKind::Dead => vec![],
            };
            self.free(id as u32);
            for np in neighbors {
                if (np.node as usize) < n && marked[np.node as usize] && !matches!(self.nodes[np.node as usize], NodeKind::Dead) {
                    let e = self.alloc(NodeKind::Era { port: NO_PORT });
                    self.connect(Port { node: e, slot: 0 }, np);
                }
            }
        }

        // Apply unpaired replicator decay to all live unpaired replicators (Page 7)
        let mut changed = true;
        while changed {
            changed = false;
            let len = self.nodes.len();
            for id in 0..len {
                if matches!(self.nodes[id], NodeKind::Rep { unpaired: true, .. }) {
                    if self.try_decay_unpaired(id as u32) {
                        changed = true;
                    }
                }
            }
        }
    }

    // ------------------------------------------------------------------------
    // Phase 1: Leftmost-Outermost Core Interactions + Unpaired Merging
    // ------------------------------------------------------------------------

    // Reduce the subterm pointed to by `entry_child_port` (a child port!) to Phase-1 WHNF.
    // Returns true if any step fired.
    #[allow(dead_code)]
    fn whnf_p1(&mut self, entry_child_port: Port) -> bool {
        let mut did_any = false;
        let mut spine: Vec<Port> = Vec::new(); // stack of child ports we are reducing to WHNF
        spine.push(entry_child_port);

        while let Some(cport) = spine.pop() {
            if self.check_limits() {
                return did_any;
            }
            if matches!(self.nodes[cport.node as usize], NodeKind::Dead) {
                continue;
            }
            let target = self.get_port(cport);
            if matches!(self.nodes[target.node as usize], NodeKind::Dead) {
                continue;
            }

            // Check if cport itself is a principal port forming an active pair!
            // Wait: in Phase 1, cport is a child port:
            //   - Root.0 (not active)
            //   - Lam.1 (aux0, not active in P1)
            //   - App.0 (prin! ACTIVE if target.slot == 0!)
            //   - App.2 (aux1, not active)
            //   - Rep(fan_in).0 (prin! ACTIVE if target.slot == 0!)
            //   - Rep(fan_out).aux_i (not active)
            let c_is_prin = match self.nodes[cport.node as usize] {
                NodeKind::App { .. } => cport.slot == 0,
                NodeKind::Rep { is_fan_in: true, .. } => cport.slot == 0,
                _ => false,
            };

            if c_is_prin && target.slot == 0 {
                match (&self.nodes[cport.node as usize], &self.nodes[target.node as usize]) {
                    (NodeKind::App { .. }, NodeKind::Lam { .. }) => {
                        self.fire_beta(cport.node, target.node);
                        did_any = true;
                        // Re-check parent! (Parent is already on spine below us!)
                        continue;
                    }
                    (NodeKind::App { .. }, NodeKind::Rep { .. }) => {
                        self.fire_rep_fan_p1_safe(target.node, cport.node);
                        did_any = true;
                        continue;
                    }
                    (NodeKind::Rep { .. }, NodeKind::Lam { .. }) => {
                        self.fire_rep_fan_p1_safe(cport.node, target.node);
                        did_any = true;
                        continue;
                    }
                    (NodeKind::Rep { .. }, NodeKind::Rep { .. }) => {
                        // Before commuting an unpaired fan-in with a fan-out, try decay & merge?
                        // Wait: if fan-in (cport.node) is unpaired, decay first (Page 7)!
                        if self.try_decay_unpaired(cport.node) {
                            did_any = true;
                            continue;
                        }
                        self.fire_rep_rep(cport.node, target.node, false);
                        did_any = true;
                        continue;
                    }
                    (_, NodeKind::Era { .. }) => {
                        self.fire_era_agent(target.node, cport.node);
                        did_any = true;
                        continue;
                    }
                    _ => {}
                }
            }

            // Also check unpaired replicator merge!
            // If cport is Rep(B, fan-in).prin (slot 0) connected to target = Rep(A, fan-in).aux_i (slot >= 1):
            if c_is_prin && target.slot >= 1 {
                if matches!(self.nodes[cport.node as usize], NodeKind::Rep { .. })
                    && matches!(self.nodes[target.node as usize], NodeKind::Rep { unpaired: true, .. })
                {
                    if self.try_merge_at(target.node, (target.slot - 1) as usize) {
                        did_any = true;
                        continue;
                    }
                }
            }

            // Not directly firing; descend leftmost-outermost through `target`!
            match &self.nodes[target.node as usize] {
                NodeKind::App { .. } => {
                    // Entered App at aux0 (slot 1): must reduce App.prin (slot 0) first!
                    debug_assert_eq!(target.slot, 1);
                    spine.push(cport); // re-check cport after App.prin reduces!
                    let next_c = Port {
                        node: target.node,
                        slot: 0,
                    };
                    // Avoid infinite loop if App.prin is already neutral
                    // Wait: we only push cport back if next_c actually changes something!
                    // Let's check cleanly using a recursive helper or progress tracking!
                    // Actually, iterative with `prev_did` is super clean:
                    // Wait — let's use a tiny progress stack so we NEVER loop on neutral terms!
                    spine.pop(); // undo naive push; see clean iterative loop below!
                    let _ = next_c;
                    break;
                }
                _ => {}
            }
        }
        did_any
    }

    // Clean, bug-free, exact Leftmost-Outermost Phase 1 step finder & reducer!
    // Uses iterative DFS with an explicit `visited` epoch to guarantee O(1) per visited node
    // and strict leftmost-outermost priority (function before arg, upstream merge before commute).
    fn run_phase1(&mut self) {
        let mut epoch: u32 = 0;
        let mut seen: Vec<u32> = Vec::new();

        loop {
            if self.check_limits() {
                return;
            }
            // Fast inner loop: normalize spine from Root to WHNF first, then strongly traverse!
            let stepped = self.lo_strong_pass(&mut epoch, &mut seen);
            if !stepped {
                break;
            }
        }
        // End of Phase 1: mark-and-sweep GC (erasure canonicalization)
        self.gc_mark_and_sweep();
    }

    // Performs leftmost-outermost Phase-1 reduction starting from `Root`,
    // greedily reducing each leftmost redex in place before moving right!
    // Returns true if at least one step occurred in this pass.
    fn lo_strong_pass(&mut self, epoch: &mut u32, seen: &mut Vec<u32>) -> bool {
        *epoch = epoch.wrapping_add(1);
        if *epoch == 0 {
            seen.fill(0);
            *epoch = 1;
        }
        let ep = *epoch;
        let mut any_step = false;

        // Stack of child ports to normalize strongly in LO order (LIFO -> push right before left!)
        let mut work: Vec<Port> = Vec::with_capacity(256);
        work.push(Port {
            node: self.root,
            slot: 0,
        });

        while let Some(cport) = work.pop() {
            if self.check_limits() {
                return any_step;
            }
            if matches!(self.nodes[cport.node as usize], NodeKind::Dead) {
                continue;
            }

            // Reduce `cport` to WHNF along the leftmost spine!
            let mut spine_path: Vec<Port> = Vec::new();
            let mut cur_c = cport;
            let mut made_progress_here = false;

            loop {
                if self.check_limits() {
                    return any_step;
                }
                if matches!(self.nodes[cur_c.node as usize], NodeKind::Dead) {
                    break;
                }
                let tgt = self.get_port(cur_c);
                if matches!(self.nodes[tgt.node as usize], NodeKind::Dead) {
                    break;
                }

                // 1. Check direct active pair (cur_c is prin && tgt is prin)
                let cur_is_prin = match self.nodes[cur_c.node as usize] {
                    NodeKind::App { .. } => cur_c.slot == 0,
                    NodeKind::Rep { is_fan_in: true, .. } => cur_c.slot == 0,
                    _ => false,
                };
                if cur_is_prin && tgt.slot == 0 {
                    let fired = match (&self.nodes[cur_c.node as usize], &self.nodes[tgt.node as usize]) {
                        (NodeKind::App { .. }, NodeKind::Lam { .. }) => {
                            self.fire_beta(cur_c.node, tgt.node);
                            true
                        }
                        (NodeKind::App { .. }, NodeKind::Rep { .. }) => {
                            if self.try_decay_unpaired(tgt.node) {
                                true
                            } else {
                                self.fire_rep_fan_p1_safe(tgt.node, cur_c.node);
                                true
                            }
                        }
                        (NodeKind::Rep { .. }, NodeKind::Lam { .. }) => {
                            if self.try_decay_unpaired(cur_c.node) {
                                true
                            } else {
                                self.fire_rep_fan_p1_safe(cur_c.node, tgt.node);
                                true
                            }
                        }
                        (NodeKind::Rep { .. }, NodeKind::Rep { .. }) => {
                            if self.try_decay_unpaired(cur_c.node) || self.try_decay_unpaired(tgt.node) {
                                true
                            } else {
                                self.fire_rep_rep(cur_c.node, tgt.node, false);
                                true
                            }
                        }
                        (_, NodeKind::Era { .. }) => {
                            self.fire_era_agent(tgt.node, cur_c.node);
                            true
                        }
                        _ => false,
                    };
                    if fired {
                        any_step = true;
                        made_progress_here = true;
                        // Step back to parent on spine_path to re-check newly exposed redex!
                        if let Some(prev) = spine_path.pop() {
                            cur_c = prev;
                            continue;
                        } else {
                            // cur_c itself was dead/rewired; wait: if cur_c was entry cport
                            // (which is e.g. Root.0, Lam.1, App.2, Rep(out).aux), cur_c is NOT prin,
                            // so cur_is_prin is false! Therefore spine_path is ALWAYS non-empty here!
                            break;
                        }
                    }
                }

                // 2. Check unpaired decay on tgt if tgt is unpaired Rep
                if matches!(self.nodes[tgt.node as usize], NodeKind::Rep { unpaired: true, .. }) {
                    if self.try_decay_unpaired(tgt.node) {
                        any_step = true;
                        made_progress_here = true;
                        continue;
                    }
                }

                // 3. Check unpaired replicator merge: cur_c = Rep(B, fan-in).prin -> tgt = Rep(A, unpaired).aux_i
                if cur_is_prin && tgt.slot >= 1 {
                    if matches!(self.nodes[cur_c.node as usize], NodeKind::Rep { .. })
                        && matches!(self.nodes[tgt.node as usize], NodeKind::Rep { unpaired: true, .. })
                    {
                        if self.try_merge_at(tgt.node, (tgt.slot - 1) as usize) {
                            any_step = true;
                            made_progress_here = true;
                            if let Some(prev) = spine_path.pop() {
                                cur_c = prev;
                                continue;
                            } else {
                                break;
                            }
                        }
                    }
                }

                // 4. Descend further along spine (if App or fan-in Rep)!
                match &self.nodes[tgt.node as usize] {
                    NodeKind::App { .. } => {
                        debug_assert_eq!(tgt.slot, 1);
                        spine_path.push(cur_c);
                        cur_c = Port {
                            node: tgt.node,
                            slot: 0,
                        };
                    }
                    NodeKind::Rep { is_fan_in: true, .. } => {
                        // Entering fan-in Rep via aux_i: follow its prin (slot 0) UP to see if it shares a redex or merges!
                        // Prevent cycle in cyclic graphs using spine_path check (rare, short spine)
                        let next_c = Port {
                            node: tgt.node,
                            slot: 0,
                        };
                        if spine_path.contains(&next_c) {
                            break;
                        }
                        spine_path.push(cur_c);
                        cur_c = next_c;
                    }
                    _ => {
                        // Reached Lam (prin or aux1), fan-out Rep (prin), or Era -> WHNF along this spine!
                        break;
                    }
                }
            }

            if self.aborted.is_some() {
                return any_step;
            }

            // Now `cport` has been reduced along its leftmost spine!
            // Strict Leftmost-Outermost (Page 7-8): if ANY step fired, restart from Root
            // so newly exposed outer redexes/erasures ALWAYS take priority over inner subterms!
            if made_progress_here {
                return true;
            }

            // Otherwise, walk the WHNF spine rooted at `cport` and schedule its right-hand children
            // in reverse order (so leftmost is popped FIRST!).
            if matches!(self.nodes[cport.node as usize], NodeKind::Dead) {
                continue;
            }
            let tgt = self.get_port(cport);
            let tid = tgt.node as usize;
            if seen.len() <= tid {
                seen.resize(self.nodes.len() + 64, 0);
            }
            if seen[tid] == ep {
                continue;
            }
            // Note: for fan-in Rep, different aux ports can lead to the same Rep;
            // marking Rep visited once per pass is safe since its prin chain is shared.
            seen[tid] = ep;

            match &self.nodes[tid] {
                NodeKind::Lam { .. } => {
                    if tgt.slot == 0 {
                        // Body of Lam
                        work.push(Port {
                            node: tgt.node,
                            slot: 1,
                        });
                    }
                }
                NodeKind::App { .. } => {
                    // Push arg (aux1, slot 2) FIRST so func (prin, slot 0) is popped FIRST!
                    work.push(Port {
                        node: tgt.node,
                        slot: 2,
                    });
                    work.push(Port {
                        node: tgt.node,
                        slot: 0,
                    });
                }
                NodeKind::Rep {
                    is_fan_in, ports, ..
                } => {
                    if *is_fan_in {
                        work.push(Port {
                            node: tgt.node,
                            slot: 0,
                        });
                    } else {
                        // Fan-out: push aux ports in reverse so aux_0 is popped first
                        for k in (1..ports.len()).rev() {
                            work.push(Port {
                                node: tgt.node,
                                slot: k as u32,
                            });
                        }
                    }
                }
                NodeKind::Era { .. } | NodeKind::Root { .. } | NodeKind::Dead => {}
            }
        }

        any_step
    }

    // ------------------------------------------------------------------------
    // Phase 2: Aux Fan Replication (Figure 6) + Rep >< Rep + Merge/Decay + Final GC
    // ------------------------------------------------------------------------

    fn run_phase2(&mut self) {
        // Queue of candidate Rep nodes that might have an active pair at their principal port!
        let mut queue: VecDeque<u32> = VecDeque::new();
        for id in 0..self.nodes.len() {
            if matches!(self.nodes[id], NodeKind::Rep { .. }) {
                queue.push_back(id as u32);
            }
        }

        loop {
            let mut fired_any = false;
            while let Some(rid) = queue.pop_front() {
                if self.check_limits() {
                    return;
                }
                if !matches!(self.nodes[rid as usize], NodeKind::Rep { .. }) {
                    continue;
                }
                if self.try_decay_unpaired(rid) {
                    fired_any = true;
                    continue;
                }
                let prin_tgt = self.get_port(Port { node: rid, slot: 0 });
                if matches!(self.nodes[prin_tgt.node as usize], NodeKind::Dead) {
                    continue;
                }
                match &self.nodes[prin_tgt.node as usize] {
                    NodeKind::Lam { .. } | NodeKind::App { .. } if prin_tgt.slot == 1 => {
                        // Figure 6: Rep.prin <-> Fan.aux0!
                        let before_len = self.nodes.len();
                        let prev_free = self.free_list.len();
                        self.fire_rep_fan_p2(rid, prin_tgt.node);
                        fired_any = true;
                        // Enqueue any newly created/reused Reps (just scan? Better: return spawned ids!)
                        let _ = (before_len, prev_free);
                    }
                    NodeKind::Rep { .. } if prin_tgt.slot == 0 => {
                        self.fire_rep_rep(rid, prin_tgt.node, true);
                        fired_any = true;
                    }
                    NodeKind::Rep { unpaired: true, .. } if prin_tgt.slot >= 1 => {
                        if self.try_merge_at(prin_tgt.node, (prin_tgt.slot - 1) as usize) {
                            fired_any = true;
                        }
                    }
                    NodeKind::Era { .. } => {
                        self.fire_era_agent(prin_tgt.node, rid);
                        fired_any = true;
                    }
                    _ => {}
                }
            }
            if !fired_any || self.aborted.is_some() {
                break;
            }
            // Refill queue with live Reps
            for id in 0..self.nodes.len() {
                if matches!(self.nodes[id], NodeKind::Rep { .. }) {
                    queue.push_back(id as u32);
                }
            }
        }
        if self.aborted.is_none() {
            self.gc_mark_and_sweep();
        }
    }

    // ------------------------------------------------------------------------
    // Readback phi_K^{-1}: Canonical DeltaK-Net -> Lambda Term (De Bruijn)
    // ------------------------------------------------------------------------

    fn readback(&self) -> Result<Term, String> {
        let mut binders: Vec<u32> = Vec::new();
        let top = self.get_port(Port {
            node: self.root,
            slot: 0,
        });
        self.readback_rec(top, &mut binders, 0)
    }

    fn readback_rec(&self, p: Port, binders: &mut Vec<u32>, depth: usize) -> Result<Term, String> {
        if depth > 200_000 {
            return Err("readback depth limit".into());
        }
        match &self.nodes[p.node as usize] {
            NodeKind::Lam { ports } => {
                if p.slot == 0 {
                    // Abstraction!
                    binders.push(p.node);
                    let body = self.readback_rec(ports[1], binders, depth + 1)?;
                    binders.pop();
                    Ok(Term::Lam(Box::new(body)))
                } else if p.slot == 2 {
                    // Bound variable hitting Lam.aux1 directly!
                    let idx = binders
                        .iter()
                        .rev()
                        .position(|&id| id == p.node)
                        .ok_or_else(|| format!("unbound Lam {}", p.node))?;
                    Ok(Term::Var(idx))
                } else {
                    Err(format!("readback hit Lam slot {}", p.slot))
                }
            }
            NodeKind::App { ports } => {
                if p.slot != 1 {
                    return Err(format!("readback hit App slot {}", p.slot));
                }
                let f = self.readback_rec(ports[0], binders, depth + 1)?;
                let a = self.readback_rec(ports[2], binders, depth + 1)?;
                Ok(Term::App(Box::new(f), Box::new(a)))
            }
            NodeKind::Rep {
                ports, is_fan_in, ..
            } => {
                if !*is_fan_in || p.slot == 0 {
                    return Err(format!(
                        "readback hit non-canonical Rep {} (fan_in={}, slot={})",
                        p.node, is_fan_in, p.slot
                    ));
                }
                // Follow fan-in replicator tree up through prin (slot 0) to binding Lam.aux1!
                self.readback_rec(ports[0], binders, depth + 1)
            }
            NodeKind::Era { .. } => Err(format!("readback hit Era {}", p.node)),
            NodeKind::Root { .. } => Err("readback hit Root".into()),
            NodeKind::Dead => Err("readback hit Dead".into()),
        }
    }
}

// ============================================================================
// Adversarial Killer Term Generators (identical to Sprints 10-18)
// ============================================================================

fn make_dist_k(k: usize) -> Term {
    let inner = "((λv2.λv3.λv4.v2 (v3 v4)) v0 v0 ((λv2.v2 ((λv3.v3 (λv4.(λv5.λv6.v5 (λv7.v5 (v7 v6))) v2 (v1 v4))) (v0 v2))) (v0 v1)))";
    let mut body = inner.to_string();
    for _ in 0..k {
        body = format!("(v0 {})", body);
    }
    let s = format!(
        "(λv0.λv1.{}) (λv0.λv1.λv2.v0 (v0 v1) (λv3.v0 v2 v3)) (λv0.λv1.v0 v1) (λv0.(λv1.λv2.v1 (v1 (v1 v2))) (v0 (v0 v0)) v0)",
        body
    );
    parse_named(&s)
}

fn church_str(n: usize) -> String {
    let mut body = "x".to_string();
    for _ in 0..n {
        body = format!("(f {})", body);
    }
    format!("(λf.λx.{})", body)
}

fn make_ls_btree(n: usize) -> Term {
    let s = format!(
        "{} (λf.λx.λy.f (f x) (λz.f y z)) (λa.λb.a b)",
        church_str(n)
    );
    parse_named(&s)
}

fn make_zig4(n: usize) -> Term {
    let s = format!(
        "{} (λg.λx.λy.g (λz.g (x z)) (λw.y w)) (λa.λb.a b)",
        church_str(n)
    );
    parse_named(&s)
}

fn make_m_m(m: usize) -> Term {
    let c2 = "(λf.λx.f (f x))";
    let h = "(λg.λz.(g (λy.z)) (λa.a))";
    let mut s = format!("(({} ({} {})) ({} (λa.a)))", c2, c2, h, c2);
    for _ in 0..m {
        s = format!("({} {})", c2, s);
    }
    parse_named(&s)
}

fn make_c2_power(n: usize) -> Term {
    let c2 = "(λf.λx.f (f x))";
    let mut s = c2.to_string();
    for _ in 1..n {
        s = format!("({} {})", s, c2);
    }
    parse_named(&s)
}

fn make_c2_app_i(n: usize) -> Term {
    let c2 = "(λf.λx.f (f x))";
    let mut s = c2.to_string();
    for _ in 1..n {
        s = format!("({} {})", s, c2);
    }
    parse_named(&format!("({} (λa.a))", s))
}

fn run_single(
    term: &Term,
    binary_cap: bool,
    enable_merging: bool,
    eager_gc: bool,
    timeout_ms: u64,
    max_steps: u64,
    max_nodes: usize,
) -> (Result<Term, String>, Stats, f64, Option<&'static str>) {
    let t0 = Instant::now();
    let dl = if timeout_ms > 0 {
        Some(t0 + Duration::from_millis(timeout_ms))
    } else {
        None
    };
    let mut net = DeltaNet::new(binary_cap, enable_merging, eager_gc, dl, max_steps, max_nodes);
    net.encode_term(term);
    net.run_phase1();
    if net.aborted.is_none() {
        net.run_phase2();
    }
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let res = if let Some(reason) = net.aborted {
        Err(reason.to_string())
    } else {
        net.readback()
    };
    (res, net.stats, elapsed_ms, net.aborted)
}

fn run_srt_file(
    path: &str,
    binary_cap: bool,
    enable_merging: bool,
    eager_gc: bool,
    timeout_ms: u64,
    max_tests: usize,
    uni_blc: Option<&Term>,
) {
    let content = fs::read_to_string(path).expect("read test file");
    let mut passed = 0usize;
    let mut timeouts = 0usize;
    let mut failed = 0usize;
    let mut total_ms = 0.0f64;
    let mut total_beta = 0u64;
    let mut total_p1 = 0u64;
    let mut total_p2 = 0u64;
    let mut total_unary_p1 = 0u64;
    let mut total_unary_p2 = 0u64;
    let mut total_merges = 0u64;
    let mut total_decays = 0u64;
    let mut total_gc = 0u64;
    let mut max_arity = 0usize;
    let mut max_level = 0i64;
    let mut total_unequal_same_lvl = 0u64;
    let mut total_unp_oor = 0u64;
    let mut fail_examples: Vec<String> = Vec::new();
    let mut timeout_examples: Vec<String> = Vec::new();
    let mut slowest: Vec<(f64, usize, u64, u64, usize, i64)> = Vec::new();

    for (idx, line) in content.lines().enumerate() {
        if idx >= max_tests {
            break;
        }
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        // Format: `<bruijn>: <lhs_blc> - <rhs_blc>`
        let Some(colon) = line.rfind(": ") else { continue };
        let rest = &line[colon + 2..];
        let Some(dash) = rest.find(" - ") else { continue };
        let lhs_str = rest[..dash].trim();
        let rhs_str = rest[dash + 3..].trim();

        let lhs = parse_blc(lhs_str).expect("parse lhs");
        let term = if let Some(uni) = uni_blc {
            // Tower-1: uni applied to Scott-encoded BLC bitstring of lhs
            fn encode_bits(bits: &str) -> Term {
                // BLC list of booleans: nil = \a.\b.b (000010), cons h t = \c. c h t
                // true = \a.\b.a (0000110), false = \a.\b.b (000010)
                let mut acc = Term::Lam(Box::new(Term::Lam(Box::new(Term::Var(0))))); // nil = \a.\b.b
                for &b in bits.as_bytes().iter().rev() {
                    let bit_t = if b == b'0' {
                        Term::Lam(Box::new(Term::Lam(Box::new(Term::Var(1))))) // 0 = true = \a.\b.a
                    } else {
                        Term::Lam(Box::new(Term::Lam(Box::new(Term::Var(0))))) // 1 = false = \a.\b.b
                    };
                    // cons bit_t acc = \c. c bit_t acc
                    // wait: need to shift free vars (none, closed!)
                    acc = Term::Lam(Box::new(Term::App(
                        Box::new(Term::App(Box::new(Term::Var(0)), Box::new(bit_t))),
                        Box::new(acc),
                    )));
                }
                acc
            }
            let wrapped = format!("00{}", lhs_str);
            Term::App(Box::new(uni.clone()), Box::new(encode_bits(&wrapped)))
        } else {
            lhs
        };

        let (res, st, ms, aborted) = run_single(
            &term,
            binary_cap,
            enable_merging,
            eager_gc,
            timeout_ms,
            200_000_000,
            4_000_000,
        );
        total_ms += ms;
        total_beta += st.beta_steps;
        total_p1 += st.total_p1();
        total_p2 += st.total_p2();
        total_unary_p1 += st.unary_interactions_p1;
        total_unary_p2 += st.phase2_unary;
        total_merges += st.merges;
        total_decays += st.decays;
        total_gc += st.gc_sweeps;
        if st.max_arity > max_arity {
            max_arity = st.max_arity;
        }
        if st.max_level > max_level {
            max_level = st.max_level;
        }
        total_unequal_same_lvl += st.unequal_same_level_hits;
        total_unp_oor += st.unpaired_out_of_range_hits;

        match res {
            Ok(nf) => {
                let mut got = String::new();
                format_blc(&nf, &mut got);
                if got == rhs_str {
                    passed += 1;
                    slowest.push((ms, idx + 1, st.beta_steps, st.total_interactions(), st.max_arity, st.max_level));
                } else {
                    failed += 1;
                    if fail_examples.len() < 10 {
                        fail_examples.push(format!(
                            "#{} MISMATCH (beta={}, p1={}, p2={}, uneq={}, got_len={}, exp_len={})",
                            idx + 1, st.beta_steps, st.total_p1(), st.total_p2(), st.unequal_same_level_hits, got.len(), rhs_str.len()
                        ));
                    }
                }
            }
            Err(e) => {
                if aborted == Some("timeout") || aborted == Some("step_limit") || aborted == Some("node_limit") {
                    timeouts += 1;
                    if timeout_examples.len() < 15 {
                        timeout_examples.push(format!(
                            "#{} {} ({:.1}ms, beta={}, p1={}, p2={}, unary={}, merges={}, maxAr={}, maxLvl={}, live={})",
                            idx + 1, e, ms, st.beta_steps, st.total_p1(), st.total_p2(),
                            st.unary_interactions_p1 + st.phase2_unary, st.merges, st.max_arity, st.max_level, st.max_live_nodes
                        ));
                    }
                } else {
                    failed += 1;
                    if fail_examples.len() < 10 {
                        fail_examples.push(format!(
                            "#{} ERR: {} (beta={}, p1={}, p2={}, uneq={})",
                            idx + 1, e, st.beta_steps, st.total_p1(), st.total_p2(), st.unequal_same_level_hits
                        ));
                    }
                }
            }
        }
    }

    slowest.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    println!(
        "SUMMARY [bin_cap={}, merge={}, eager_gc={}]: PASS={} TIMEOUT={} FAIL={} | wall={:.2}s",
        binary_cap, enable_merging, eager_gc, passed, timeouts, failed, total_ms / 1000.0
    );
    println!(
        "  beta={} | P1_total={} (unary_P1={} [{:.1}%]) | P2_total={} (unary_P2={} [{:.1}%]) | merges={} decays={} gc={}",
        total_beta,
        total_p1,
        total_unary_p1,
        if total_p1 > 0 { 100.0 * total_unary_p1 as f64 / total_p1 as f64 } else { 0.0 },
        total_p2,
        total_unary_p2,
        if total_p2 > 0 { 100.0 * total_unary_p2 as f64 / total_p2 as f64 } else { 0.0 },
        total_merges,
        total_decays,
        total_gc
    );
    println!(
        "  max_arity={} | max_level={} | unequal_same_level_hits={} | unpaired_out_of_range_hits={}",
        max_arity, max_level, total_unequal_same_lvl, total_unp_oor
    );
    if !timeout_examples.is_empty() {
        println!("  Timeouts/Limits ({}):", timeouts);
        for s in &timeout_examples {
            println!("    {}", s);
        }
    }
    if !fail_examples.is_empty() {
        println!("  Fails ({}):", failed);
        for s in &fail_examples {
            println!("    {}", s);
        }
    }
    println!("  Top 8 slowest PASS:");
    for &(ms, id, beta, tot, ar, lv) in slowest.iter().take(8) {
        println!("    #{} {:.2}ms | beta={} total_int={} (ratio {:.2}x) maxAr={} maxLvl={}", id, ms, beta, tot, tot as f64 / beta.max(1) as f64, ar, lv);
    }
}

fn run_killers(binary_cap: bool, enable_merging: bool) {
    println!("\n=== ADVERSARIAL BK KILLERS [bin_cap={}, merge={}] ===", binary_cap, enable_merging);
    let mut cases: Vec<(String, Term)> = Vec::new();
    for k in 1..=5 {
        cases.push((format!("dist_{}", k), make_dist_k(k)));
    }
    let c2 = parse_named("(λf.λx.f (f x))");
    for k in 1..=4 {
        cases.push((
            format!("(dist_{}) C2", k),
            Term::App(Box::new(make_dist_k(k)), Box::new(c2.clone())),
        ));
    }
    for n in 2..=8 {
        cases.push((format!("LS_btree({})", n), make_ls_btree(n)));
    }
    for n in 2..=9 {
        cases.push((format!("zig4({})", n), make_zig4(n)));
    }
    for m in [0, 4, 6, 8, 12] {
        cases.push((format!("M_{}", m), make_m_m(m)));
    }
    for n in 2..=4 {
        cases.push((format!("C2^{}", n), make_c2_power(n)));
    }
    cases.push(("C2^4 I".into(), make_c2_app_i(4)));

    for (name, term) in cases {
        let (res, st, ms, aborted) = run_single(&term, binary_cap, enable_merging, false, 5000, 50_000_000, 2_000_000);
        let status = match (&res, aborted) {
            (Ok(_), None) => "PASS".to_string(),
            (_, Some(r)) => format!("ABORT({})", r),
            (Err(e), None) => format!("ERR({})", e),
        };
        let tot = st.total_interactions();
        let unary = st.unary_interactions_p1 + st.phase2_unary;
        println!(
            "  {:14} | {:16} | {:7.2}ms | beta={:6} | P1={:8} P2={:7} tot={:8} | unary={:8} ({:4.1}%) | mrg={:5} | maxAr={:3} maxLvl={:7} maxNodes={:7}",
            name,
            status,
            ms,
            st.beta_steps,
            st.total_p1(),
            st.total_p2(),
            tot,
            unary,
            if tot > 0 { 100.0 * unary as f64 / tot as f64 } else { 0.0 },
            st.merges,
            st.max_arity,
            st.max_level,
            st.max_live_nodes
        );
    }

    // Omega constant-memory test (Page 3 claim!)
    let omega = parse_named("(λx.x x) (λy.y y)");
    let (_, st, ms, _) = run_single(&omega, binary_cap, enable_merging, false, 0, 100_000, 100_000);
    println!(
        "  {:14} | {:16} | {:7.2}ms | beta={:6} | P1={:8} | unary={:8} | mrg={:5} | maxAr={:3} maxLvl={:7} maxNodes={:7}",
        "Omega (100k)",
        "CAP(100k)",
        ms,
        st.beta_steps,
        st.total_p1(),
        st.unary_interactions_p1,
        st.merges,
        st.max_arity,
        st.max_level,
        st.max_live_nodes
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("smoke");
    let mut srt_dir = env::var("SRT_DIR").unwrap_or_else(|_| "./strong-reduction-tests".to_string());
    if let Some(pos) = args.iter().position(|a| a == "--suites-dir") {
        if let Some(val) = args.get(pos + 1) {
            srt_dir = val.clone();
        }
    }

    match mode {
        "smoke" => {
            for (name, s) in [
                ("I I", "(λx.x) (λy.y)"),
                ("K I (I I)", "(λx.λy.x) (λa.a) ((λz.z) (λw.w))"),
                ("C2 C2", "(λf.λx.f (f x)) (λf.λx.f (f x))"),
                ("self-app", "λf. (λx. x x) (λy. f y)"),
                ("dist_1", ""),
            ] {
                let t = if name == "dist_1" { make_dist_k(1) } else { parse_named(s) };
                let (res, st, ms, _) = run_single(&t, false, true, false, 5000, 10_000_000, 1_000_000);
                println!("{} => ok={} ({:.2}ms) beta={} P1={} P2={} unary={} merges={} maxLvl={}",
                    name, res.is_ok(), ms, st.beta_steps, st.total_p1(), st.total_p2(),
                    st.unary_interactions_p1 + st.phase2_unary, st.merges, st.max_level);
                if let Err(e) = res {
                    println!("   ERR: {}", e);
                }
            }
        }
        "eal" => {
            run_srt_file(&format!(r"{}\tests_eal", srt_dir), false, true, false, 5000, 10000, None);
        }
        "srt" => {
            let bin_cap = args.iter().any(|a| a == "--bin");
            let no_merge = args.iter().any(|a| a == "--no-merge");
            let eager_gc = args.iter().any(|a| a == "--eager-gc");
            run_srt_file(&format!(r"{}\tests", srt_dir), bin_cap, !no_merge, eager_gc, 5000, 10000, None);
        }
        "tower1" => {
            let uni_str = fs::read_to_string(format!(r"{}\uni.blc", srt_dir)).expect("read uni.blc");
            let uni = parse_blc(&uni_str).expect("parse uni.blc");
            let max_n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10000);
            let eager_gc = args.iter().any(|a| a == "--eager-gc");
            run_srt_file(&format!(r"{}\tests", srt_dir), false, true, eager_gc, 5000, max_n, Some(&uni));
        }
        "killers" => {
            run_killers(false, true);
            run_killers(true, true);
        }
        _ => eprintln!("usage: deltanets_eval [smoke|eal|srt|tower1|killers] [--bin] [--no-merge] [--eager-gc]"),
    }
}
