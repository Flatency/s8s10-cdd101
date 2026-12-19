//! Derived from ../Falsify/fuzz.rs. Each of the three reductions uses
//! its own arithmetic and tests. Fixed point results are exact until a run
//! exhausts its budget, overflows or needs more than 92 fraction bits.

use std::fmt;
use std::time::Instant;
type Pt = u128;
const ONE: Pt = 1 << 92;
type Id = usize;
type W = i32;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tag {
    L,
    A,
    P,
    N,
    E,
    F,
    H,
    K,
    B,
    V,
}
use Tag::*;
impl Tag {
    fn pos(self) -> bool {
        matches!(self, L | P | E | H)
    }
    fn aux(self) -> &'static [bool] {
        match self {
            L => &[true, false],
            A => &[false, true],
            P => &[false, false],
            N => &[true, true],
            H => &[false],
            K => &[true],
            _ => &[],
        }
    }
}
#[derive(Clone, Copy, Debug)]
enum Word {
    Id,
    X,
    Cat(W, W),
    Lift(W),
}
#[derive(Clone, Copy, Debug)]
struct Node {
    tag: Tag,
    pt: Pt,
    key: usize,
    src: usize,
}
#[derive(Debug, Clone)]
enum Term {
    Var(usize),
    Lam(Box<Term>),
    App(Box<(Term, Term)>),
}
use Term::*;
fn l(t: Term) -> Term {
    Lam(Box::new(t))
}
fn a(t: Term, s: Term) -> Term {
    App(Box::new((t, s)))
}
impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Var(i) => write!(f, "{}", i),
            Lam(t) => write!(f, "[{}]", t),
            App(p) => write!(f, "[{},{}]", p.0, p.1),
        }
    }
}
struct R(u64);
impl R {
    fn pick(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 as usize % n
    }
    fn term(&mut self, n: usize, d: usize) -> Term {
        if n < 2 {
            return Var(self.pick(d));
        }
        if n == 2 || self.pick(4) == 0 {
            return l(self.term(n - 1, d + 1));
        }
        let k = 1 + self.pick(n - 2);
        a(self.term(k, d), self.term(n - k - 1, d))
    }
    fn leaf(&mut self) -> Term {
        let x = Var(0);
        let y = Var(1);
        let z = Var(2);
        let xx = a(x.clone(), x.clone());
        let yx = a(y.clone(), x.clone());
        let yy = a(y.clone(), y.clone());
        match self.pick(26) {
            0..=2 => l(xx),
            3..=4 => l(l(a(y, yx))),
            5 => l(a(xx, x)),
            6 => l(a(x, xx)),
            7 => l(l(l(a(a(z, x), yx)))),
            8 => l(l(a(yx.clone(), yx))),
            9 => l(l(a(yx, a(x, y)))),
            10 => l(l(a(yy, xx))),
            11 => l(l(a(yx, xx))),
            12 => l(l(a(x.clone(), a(x, y)))),
            13 => l(l(a(y, xx))),
            14 => l(a(a(x.clone(), l(yx)), x)),
            15 => l(l(a(yy, x))),
            16 => l(l(a(x, yy))),
            17 => l(a(l(xx), l(a(x, y)))),
            _ => {
                let n = 4 + self.pick(24);
                l(self.term(n, 1))
            }
        }
    }
    fn sample(&mut self) -> Term {
        let m = 2 + self.pick(5);
        let mut terms: Vec<_> = (0..m).map(|_| self.leaf()).collect();
        while terms.len() > 1 {
            let i = self.pick(terms.len() - 1);
            let b = terms.remove(i + 1);
            let c = terms.remove(i);
            terms.insert(i, a(c, b));
        }
        terms.pop().unwrap()
    }
    fn mutate(&mut self, mut t: Term, d: usize, steps: u32) -> Term {
        if steps == 0 || self.pick(5) == 0 {
            return match self.pick(8) {
                0..=2 => {
                    let n = 2 + self.pick(8);
                    self.term(n, d.max(1)).wrap(d == 0)
                }
                3 => a(t.clone(), t),
                4 => a(self.leaf(), t),
                5 => a(t, self.leaf()),
                6 => a(l(a(Var(0), Var(0))), t),
                _ => l(t),
            };
        }
        match &mut t {
            Var(_) => return self.mutate(t, d, 0),
            Lam(body) => **body = self.mutate((**body).clone(), d + 1, steps - 1),
            App(p) => {
                let x = if self.pick(2) == 0 {
                    &mut p.0
                } else {
                    &mut p.1
                };
                *x = self.mutate(x.clone(), d, steps - 1)
            }
        }
        t
    }
    fn triple(&mut self) -> Term {
        let x = Var(0);
        let y = Var(1);
        let z = Var(2);
        let head = l(l(a(a(y.clone(), x.clone()), a(x.clone(), y.clone()))));
        let sub = l(l(a(
            l(a(z.clone(), a(x.clone(), x.clone()))),
            a(x.clone(), a(a(y.clone(), l(y.clone())), y.clone())),
        )));
        let s = l(l(l(a(a(z.clone(), x.clone()), a(y.clone(), x.clone())))));
        let mut t = a(a(head, sub), s);
        for _ in 0..1 + self.pick(3) {
            t = self.mutate(t, 0, 10)
        }
        t
    }
}
impl Term {
    fn wrap(self, b: bool) -> Self {
        if b {
            l(self)
        } else {
            self
        }
    }
}
struct Net {
    n: Vec<Node>,
    e: Vec<(Id, W)>,
    q: Vec<Id>,
    head: usize,
    w: Vec<Word>,
    cache: Vec<[(Pt, Pt); 2]>,
    fuel: usize,
    trace: Vec<(usize, usize)>,
    tests: Vec<(usize, usize, Pt, Pt)>,
    serial: Vec<usize>,
    real: usize,
    mode: usize,
}
impl Net {
    fn new() -> Self {
        Self {
            n: vec![],
            e: vec![],
            q: vec![],
            head: 0,
            w: vec![],
            cache: vec![],
            fuel: 0,
            trace: vec![],
            tests: vec![],
            serial: vec![],
            real: 0,
            mode: 0,
        }
    }
    fn cell(&mut self, t: Tag) -> Id {
        let id = self.n.len();
        self.n.push(Node {
            tag: t,
            pt: 0,
            key: id,
            src: id,
        });
        self.e.extend([(0, 0); 3]);
        self.serial.push(self.real);
        if !matches!(t, B | V) {
            self.real += 1
        }
        id * 3
    }
    fn dup(&mut self, t: Tag, p: Pt, k: usize, s: usize) -> Id {
        let id = self.cell(t);
        self.n[id / 3] = Node {
            tag: t,
            pt: p,
            key: k,
            src: s,
        };
        id
    }
    fn word(&mut self, w: Word) -> W {
        self.w.push(w);
        self.cache.push([(0, 0); 2]);
        self.w.len() as W - 1
    }
    fn cat(&mut self, x: W, y: W) -> W {
        if x == 0 {
            y
        } else if y == 0 {
            x
        } else if x == -y {
            0
        } else {
            self.word(Word::Cat(x, y))
        }
    }
    fn lift(&mut self, x: W) -> W {
        if x == 0 {
            0
        } else {
            self.word(Word::Lift(x))
        }
    }
    fn shift(&mut self, k: usize) -> W {
        let mut z = 0;
        for _ in 0..k {
            z = self.cat(z, -1)
        }
        z
    }
    fn ev(&mut self, w: W, x: Pt) -> Option<Pt> {
        if w == 0 {
            return Some(x);
        }
        if self.fuel == 0 {
            return None;
        }
        let id = w.unsigned_abs() as usize;
        let dir = (w < 0) as usize;
        if self.cache[id][dir].0 == x {
            return Some(self.cache[id][dir].1);
        }
        self.fuel -= 1;
        let y = match self.w[id] {
            Word::Id => Some(x),
            Word::X => {
                if w > 0 {
                    if x <= 2 * ONE {
                        if x & 1 != 0 {
                            None
                        } else {
                            Some(x / 2)
                        }
                    } else {
                        Some(x - ONE)
                    }
                } else if x <= ONE {
                    Some(x * 2)
                } else {
                    x.checked_add(ONE)
                }
            }
            Word::Cat(a, b) => {
                let (s, t) = if w > 0 { (a, b) } else { (-b, -a) };
                let z = self.ev(s, x)?;
                self.ev(t, z)
            }
            Word::Lift(a) => {
                if x <= ONE {
                    Some(x)
                } else {
                    self.ev(if w > 0 { a } else { -a }, x - ONE)?
                        .checked_add(ONE)
                }
            }
        }?;
        self.cache[id][dir] = (x, y);
        self.cache[id][1 - dir] = (y, x);
        Some(y)
    }
    fn link(&mut self, i: Id, j: Id, w: W) {
        self.e[i] = (j, w);
        self.e[j] = (i, -w);
        if i % 3 == 0
            && j % 3 == 0
            && i != 0
            && j != 0
            && self.n[i / 3].tag != V
            && self.n[j / 3].tag != V
        {
            debug_assert_ne!(self.n[i / 3].tag.pos(), self.n[j / 3].tag.pos());
            self.q.push(if self.n[i / 3].tag.pos() { i } else { j })
        }
    }
    fn patch(&mut self, i: Id, j: Id, w: W) {
        let (x, u) = self.e[i];
        let v = self.cat(-u, w);
        self.link(x, j, v)
    }
    fn join(&mut self, i: Id, j: Id, w: W) {
        let (x, u) = self.e[i];
        if x == j {
            return;
        }
        let (y, v) = self.e[j];
        let t = self.cat(-u, w);
        let z = self.cat(t, v);
        self.link(x, y, z)
    }
    fn compile(&mut self, t: &Term) -> (Id, Vec<(Id, usize)>) {
        match t {
            Var(k) => {
                let p = self.cell(V);
                let mut f = vec![(0, 0); *k + 1];
                f[*k] = (p, 0);
                (p, f)
            }
            Lam(body) => {
                let (q, mut f) = self.compile(body);
                let i = self.cell(L);
                self.link(i + 2, q, 0);
                let (v, k) = if f.is_empty() { (0, 0) } else { f.remove(0) };
                let v = if v == 0 { self.cell(F) } else { v };
                let w = self.shift(k);
                self.bound(i + 1, v, w);
                for pair in &mut f {
                    pair.1 += 1
                }
                (i, f)
            }
            App(p) => {
                let (b, mut f) = self.compile(&p.0);
                let (c, g) = self.compile(&p.1);
                let i = self.cell(A);
                self.link(i, b, 0);
                self.link(i + 1, c, 0);
                if g.len() > f.len() {
                    f.resize(g.len(), (0, 0))
                }
                for (k, (v, h)) in g.into_iter().enumerate() {
                    if v == 0 {
                        continue;
                    }
                    let (u, j) = f[k];
                    if u == 0 {
                        f[k] = (v, h);
                        continue;
                    }
                    let d = self.cell(N);
                    self.n[d / 3].pt = (k as Pt + 1) * ONE;
                    let w = self.shift(j);
                    self.bound(d + 1, u, w);
                    let w = self.shift(h);
                    self.bound(d + 2, v, w);
                    f[k] = (d, 0)
                }
                (i + 2, f)
            }
        }
    }
    fn bound(&mut self, i: Id, v: Id, w: W) {
        if self.n[v / 3].tag == V {
            self.patch(v, i, -w)
        } else {
            self.link(i, v, w)
        }
    }
    fn step(&mut self, i: Id) -> Option<bool> {
        let (j, w) = self.e[i];
        let x = self.n[i / 3];
        let y = self.n[j / 3];
        self.trace.push((self.serial[i / 3], self.serial[j / 3]));
        match (x.tag, y.tag) {
            (E, _) | (_, F) => {
                let (v, t) = if x.tag == E { (j, y.tag) } else { (i, x.tag) };
                for (k, p) in t.aux().iter().enumerate() {
                    let h = self.cell(if *p { E } else { F });
                    self.patch(v + k + 1, h, 0)
                }
            }
            (L, A) => {
                let beta = self.ev(w, ONE)?;
                self.tests.push((self.trace.len(), 1, beta, ONE));
                let u = if self.mode == 0 && beta <= ONE {
                    self.cat(1, w)
                } else {
                    let v = self.lift(w);
                    self.cat(v, 1)
                };
                // c = x [x] X X. Postcompose by c or its inverse.
                let u = if self.mode == 2 {
                    let h = self.lift(-1);
                    let z = self.cat(-1, h);
                    let z = self.cat(z, 1);
                    let z = self.cat(z, 1);
                    let z = if self.trace.len() % 2 == 0 { z } else { -z };
                    self.cat(u, z)
                } else {
                    u
                };
                self.join(i + 1, j + 1, u);
                self.join(i + 2, j + 2, u)
            }
            (H, K) => self.join(i + 1, j + 1, w),
            (L, K) => {
                let h = self.cell(L);
                let u = self.cell(H);
                let v = self.cell(K);
                self.patch(j + 1, h, -w);
                self.patch(i + 1, u, 0);
                self.patch(i + 2, v, 0);
                self.link(u + 1, h + 1, 0);
                self.link(v + 1, h + 2, 0)
            }
            (H, _) => {
                let h = self.dup(y.tag, y.pt, y.key, y.src);
                self.patch(i + 1, h, w);
                for (k, p) in y.tag.aux().iter().enumerate() {
                    let v = self.cell(if *p { H } else { K });
                    self.patch(j + k + 1, v, 0);
                    self.link(h + k + 1, v + 1, 0)
                }
            }
            (P, K) => {
                let a = self.cell(K);
                let b = self.cell(K);
                let c = self.dup(P, x.pt, x.key, x.src);
                self.patch(i + 1, a, 0);
                self.patch(i + 2, b, 0);
                self.patch(j + 1, c, -w);
                self.link(a + 1, c + 1, 0);
                self.link(b + 1, c + 2, 0)
            }
            (L, N) => {
                let u = self.ev(-w, y.pt)?.checked_add(ONE)?;
                let a = self.cell(L);
                let b = self.cell(L);
                let f = self.dup(P, u, y.key, y.src);
                let g = self.dup(N, u, y.key, y.src);
                self.patch(j + 1, a, -w);
                self.patch(j + 2, b, -w);
                self.patch(i + 1, f, 0);
                self.patch(i + 2, g, 0);
                self.link(f + 1, a + 1, 0);
                self.link(f + 2, b + 1, 0);
                self.link(g + 1, a + 2, 0);
                self.link(g + 2, b + 2, 0)
            }
            (P, A) | (P, N) => {
                let p = self.ev(w, x.pt)?;
                let isfan = y.tag == N;
                if !isfan {
                    self.tests.push((self.trace.len(), 2, p, ONE));
                }
                let (a, b, f, g);
                if isfan {
                    self.tests.push((self.trace.len(), 0, p, y.pt));
                    if p == y.pt {
                        self.join(i + 1, j + 1, w);
                        self.join(i + 2, j + 2, w);
                        return Some(true);
                    }
                    let q = self.ev(-w, y.pt)?;
                    let (m, n, r, s) = (y.key, y.key, x.key, x.key);
                    a = self.dup(N, q, m, y.src);
                    b = self.dup(N, q, n, y.src);
                    f = self.dup(P, p, r, x.src);
                    g = self.dup(P, p, s, x.src)
                } else {
                    a = self.cell(A);
                    b = self.cell(A);
                    f = self.dup(N, p, x.key, x.src);
                    g = self.dup(P, p, x.key, x.src)
                }
                let u = if isfan { 0 } else { w };
                self.patch(i + 1, a, u);
                self.patch(i + 2, b, u);
                self.patch(j + 1, f, 0);
                self.patch(j + 2, g, 0);
                let u = if isfan { w } else { 0 };
                self.link(a + 1, f + 1, u);
                self.link(a + 2, g + 1, u);
                self.link(b + 1, f + 2, u);
                self.link(b + 2, g + 2, u)
            }
            _ => panic!("bad pair {:?} {:?}", x, y),
        }
        Some(true)
    }
    fn run(&mut self, t: &Term, limit: usize, schedule: usize, r: &mut R) -> usize {
        self.trace.clear();
        self.tests.clear();
        self.n.clear();
        self.e.clear();
        self.q.clear();
        self.head = 0;
        self.w.clear();
        self.cache.clear();
        self.serial.clear();
        self.real = 0;
        self.fuel = 100000;
        self.cell(B);
        self.word(Word::Id);
        self.word(Word::X);
        let (p, f) = self.compile(t);
        assert!(f.is_empty());

        let k = self.cell(K);
        self.link(0, k + 1, 0);
        self.link(k, p, 0);
        for _ in 0..limit {
            if self.q.len() == self.head {
                return 0;
            }
            let i = match schedule {
                0 => {
                    self.head += 1;
                    self.q[self.head - 1]
                }
                1 => self.q.pop().unwrap(),
                _ => {
                    let idx = r.pick(self.q.len());
                    self.q.swap_remove(idx)
                }
            };
            match self.step(i) {
                Some(true) => {}
                Some(false) => {
                    println!("{}\n{:?}", t, self.trace);
                    panic!("failure");
                }
                None => {
                    self.tests.retain(|p| p.0 < self.trace.len());
                    self.trace.pop();
                    return 2;
                }
            }
        }
        if self.head == self.q.len() {
            0
        } else {
            1
        }
    }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let mut r = R(args[1].parse().unwrap());
    let runs = args[2].parse().unwrap();
    let steps = args[3].parse().unwrap();
    let audit = args.get(4).is_some_and(|s| s == "audit");
    let mut gs = [Net::new(), Net::new(), Net::new()];
    let clock = Instant::now();
    let mut stop = [0usize; 3];
    let mut pn = [0usize; 3];
    let mut different = [[0usize; 2]; 2];
    let (mut total, mut pa, mut beta) = (0usize, 0usize, 0usize);
    for z in 0..runs {
        let t = if z % 2 == 1 { r.triple() } else { r.sample() };
        let seed = r.0;
        let mut reason = 0;
        for (mode, g) in gs.iter_mut().enumerate() {
            g.mode = mode;
            reason = reason.max(g.run(&t, steps, z % 3, &mut R(seed)));
            if audit {
                println!("{}\t{}\t{:?}\t{:?}", mode, t, g.trace, g.tests);
            }
        }
        stop[reason] += 1;
        let u = gs.iter().map(|g| g.trace.len()).min().unwrap();
        let mut cursor = 0;
        for &(i, k, p, q) in &gs[0].tests {
            if i > u {
                break;
            }
            match k {
                0 => pn[usize::from(p >= q) + usize::from(p > q)] += 1,
                1 => beta += 1,
                2 => {
                    pa += 1;
                    assert!(p > q, "PA at or below one {z} {i} {t}");
                }
                _ => unreachable!(),
            }
            for m in 1..=2 {
                let (j, h, v, w) = gs[m].tests[cursor];
                assert_eq!((i, k), (j, h), "sample {z} {t}");
                match k {
                    0 => {
                        assert_eq!(p.cmp(&q), v.cmp(&w), "PN mismatch {z} {i} {m} {t}");
                        different[m - 1][0] += usize::from((p, q) != (v, w));
                    }
                    1 => different[m - 1][1] += usize::from((p <= q) != (v <= w)),
                    2 => assert!(v > w, "PA at or below one {z} {i} {m} {t}"),
                    _ => unreachable!(),
                }
            }
            cursor += 1;
        }
        for g in &gs {
            assert_eq!(cursor, g.tests.iter().take_while(|x| x.0 <= u).count());
            assert_eq!(
                &gs[0].trace[..u],
                &g.trace[..u],
                "schedule mismatch {z} {t}"
            );
            if reason != 2 {
                assert_eq!(u, g.trace.len());
            }
        }
        total += u;
    }
    println!("Stats (done,step_limit,numeric_limit)={stop:?} steps={total} PA={pa} beta={beta} PN(lt,eq,gt)={pn:?} differences(PN_values,beta_bits)={different:?} {:?}",clock.elapsed());
}
