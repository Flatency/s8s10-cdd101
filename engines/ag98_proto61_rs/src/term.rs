//! Iterative arena-backed de Bruijn lambda-term AST, BLC parser/serializer,
//! named lambda parser, alpha-eq & beta-eta-eq checker, and `uni.blc` tower generator.

use std::collections::HashMap;

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub struct TermId(pub u32);

#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum TermNode {
    Var(u32),
    Lam(TermId),
    App(TermId, TermId),
}

#[derive(Clone, Debug, Default)]
pub struct TermArena {
    pub nodes: Vec<TermNode>,
}

impl TermArena {
    pub fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self { nodes: Vec::with_capacity(cap) }
    }

    #[inline]
    pub fn var(&mut self, idx: u32) -> TermId {
        let id = TermId(self.nodes.len() as u32);
        self.nodes.push(TermNode::Var(idx));
        id
    }

    #[inline]
    pub fn lam(&mut self, body: TermId) -> TermId {
        let id = TermId(self.nodes.len() as u32);
        self.nodes.push(TermNode::Lam(body));
        id
    }

    #[inline]
    pub fn app(&mut self, func: TermId, arg: TermId) -> TermId {
        let id = TermId(self.nodes.len() as u32);
        self.nodes.push(TermNode::App(func, arg));
        id
    }

    #[inline]
    pub fn get(&self, id: TermId) -> TermNode {
        self.nodes[id.0 as usize]
    }

    pub fn church(&mut self, n: usize) -> TermId {
        let mut cur = self.var(0);
        for _ in 0..n {
            let f = self.var(1);
            cur = self.app(f, cur);
        }
        let inner = self.lam(cur);
        self.lam(inner)
    }

    pub fn clone_from(&mut self, other: &TermArena, root: TermId) -> TermId {
        enum Frame {
            Enter(TermId),
            BuildLam,
            BuildApp,
        }
        let mut stack = vec![Frame::Enter(root)];
        let mut results: Vec<TermId> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(id) => match other.get(id) {
                    TermNode::Var(v) => results.push(self.var(v)),
                    TermNode::Lam(b) => {
                        stack.push(Frame::BuildLam);
                        stack.push(Frame::Enter(b));
                    }
                    TermNode::App(f, a) => {
                        stack.push(Frame::BuildApp);
                        stack.push(Frame::Enter(a));
                        stack.push(Frame::Enter(f));
                    }
                },
                Frame::BuildLam => {
                    let b = results.pop().unwrap();
                    results.push(self.lam(b));
                }
                Frame::BuildApp => {
                    let a = results.pop().unwrap();
                    let f = results.pop().unwrap();
                    results.push(self.app(f, a));
                }
            }
        }
        results.pop().unwrap()
    }

    /// Iterative check that a term has no free variables.
    pub fn is_closed(&self, root: TermId) -> bool {
        let mut stack = vec![(root, 0u32)];
        while let Some((id, depth)) = stack.pop() {
            match self.get(id) {
                TermNode::Var(v) => {
                    if v >= depth {
                        return false;
                    }
                }
                TermNode::Lam(b) => stack.push((b, depth + 1)),
                TermNode::App(f, a) => {
                    stack.push((a, depth));
                    stack.push((f, depth));
                }
            }
        }
        true
    }

    /// Iterative check that a term is in beta-normal form (contains no `(λx. M) N` redex).
    pub fn is_beta_nf(&self, root: TermId) -> bool {
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            match self.get(id) {
                TermNode::Var(_) => {}
                TermNode::Lam(b) => stack.push(b),
                TermNode::App(f, a) => {
                    if matches!(self.get(f), TermNode::Lam(_)) {
                        return false;
                    }
                    stack.push(a);
                    stack.push(f);
                }
            }
        }
        true
    }

    /// Strictly O(N) iterative post-order pass returning a bitset `boxable[tid]` marking
    /// every statically closed `Lam` subterm (and strictly beta-NF if `nf_only == true`).
    /// Safe on DAG-shared `TermArena`s (e.g. from `parse_named` macros) and million-node terms.
    pub fn compute_boxable_lams(&self, root: TermId, nf_only: bool) -> Vec<bool> {
        let n = self.nodes.len();
        let mut req: Vec<i32> = vec![i32::MIN; n];
        let mut nf_ok: Vec<bool> = vec![false; n];
        let mut boxable: Vec<bool> = vec![false; n];
        let mut stack: Vec<(TermId, bool)> = Vec::with_capacity(64);
        stack.push((root, false));

        while let Some((tid, visited)) = stack.pop() {
            let idx = tid.0 as usize;
            if req[idx] != i32::MIN {
                continue;
            }
            if !visited {
                stack.push((tid, true));
                match self.get(tid) {
                    TermNode::Var(_) => {}
                    TermNode::Lam(b) => {
                        if req[b.0 as usize] == i32::MIN {
                            stack.push((b, false));
                        }
                    }
                    TermNode::App(f, a) => {
                        if req[a.0 as usize] == i32::MIN {
                            stack.push((a, false));
                        }
                        if req[f.0 as usize] == i32::MIN {
                            stack.push((f, false));
                        }
                    }
                }
            } else {
                match self.get(tid) {
                    TermNode::Var(v) => {
                        req[idx] = v as i32;
                        nf_ok[idx] = true;
                    }
                    TermNode::Lam(b) => {
                        let bi = b.0 as usize;
                        let r = req[bi];
                        let nr = if r >= 0 { r - 1 } else { -1 };
                        req[idx] = nr;
                        let is_nf = nf_ok[bi];
                        nf_ok[idx] = is_nf;
                        if nr < 0 && (!nf_only || is_nf) {
                            boxable[idx] = true;
                        }
                    }
                    TermNode::App(f, a) => {
                        let fi = f.0 as usize;
                        let ai = a.0 as usize;
                        req[idx] = req[fi].max(req[ai]);
                        nf_ok[idx] = !matches!(self.get(f), TermNode::Lam(_))
                            && nf_ok[fi]
                            && nf_ok[ai];
                    }
                }
            }
        }
        boxable
    }

    /// Iterative BLC parser: handles multi-million-bit terms without stack overflow.
    pub fn parse_blc(bits: &str) -> Result<(Self, TermId), String> {
        let bytes = bits.as_bytes();
        let n = bytes.len();
        let mut arena = TermArena::with_capacity((n / 4).max(16));
        enum Frame {
            Parse,
            BuildLam,
            BuildApp,
        }
        let mut stack = vec![Frame::Parse];
        let mut results: Vec<TermId> = Vec::new();
        let mut pos = 0usize;

        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Parse => {
                    if pos >= n {
                        return Err("unexpected end of BLC input".into());
                    }
                    if bytes[pos] == b'0' {
                        if pos + 1 >= n {
                            return Err("truncated 0-tag in BLC".into());
                        }
                        match bytes[pos + 1] {
                            b'0' => {
                                pos += 2;
                                stack.push(Frame::BuildLam);
                                stack.push(Frame::Parse);
                            }
                            b'1' => {
                                pos += 2;
                                stack.push(Frame::BuildApp);
                                stack.push(Frame::Parse);
                                stack.push(Frame::Parse);
                            }
                            other => return Err(format!("invalid BLC byte {} at {}", other, pos + 1)),
                        }
                    } else if bytes[pos] == b'1' {
                        let start = pos;
                        while pos < n && bytes[pos] == b'1' {
                            pos += 1;
                        }
                        if pos >= n || bytes[pos] != b'0' {
                            return Err(format!("unterminated BLC variable at {}", start));
                        }
                        let idx = (pos - start - 1) as u32;
                        pos += 1;
                        results.push(arena.var(idx));
                    } else {
                        return Err(format!("invalid BLC byte {} at {}", bytes[pos], pos));
                    }
                }
                Frame::BuildLam => {
                    let body = results.pop().unwrap();
                    results.push(arena.lam(body));
                }
                Frame::BuildApp => {
                    let arg = results.pop().unwrap();
                    let func = results.pop().unwrap();
                    results.push(arena.app(func, arg));
                }
            }
        }
        if pos != n {
            return Err(format!("trailing BLC bits at offset {} (len={})", pos, n));
        }
        Ok((arena, results.pop().unwrap()))
    }

    /// Iterative BLC serializer.
    pub fn to_blc(&self, root: TermId) -> String {
        let mut out = String::new();
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            match self.get(id) {
                TermNode::Var(v) => {
                    for _ in 0..=v {
                        out.push('1');
                    }
                    out.push('0');
                }
                TermNode::Lam(b) => {
                    out.push_str("00");
                    stack.push(b);
                }
                TermNode::App(f, a) => {
                    out.push_str("01");
                    stack.push(a);
                    stack.push(f);
                }
            }
        }
        out
    }

    /// Exact structural (alpha) equality between two de Bruijn terms.
    pub fn alpha_eq(a1: &TermArena, r1: TermId, a2: &TermArena, r2: TermId) -> bool {
        let mut stack = vec![(r1, r2)];
        while let Some((x, y)) = stack.pop() {
            match (a1.get(x), a2.get(y)) {
                (TermNode::Var(i), TermNode::Var(j)) => {
                    if i != j {
                        return false;
                    }
                }
                (TermNode::Lam(b1), TermNode::Lam(b2)) => stack.push((b1, b2)),
                (TermNode::App(f1, g1), TermNode::App(f2, g2)) => {
                    stack.push((g1, g2));
                    stack.push((f1, f2));
                }
                _ => return false,
            }
        }
        true
    }

    fn contains_bound_var(&self, root: TermId, target_depth: u32) -> bool {
        let mut stack = vec![(root, target_depth)];
        while let Some((id, d)) = stack.pop() {
            match self.get(id) {
                TermNode::Var(v) => {
                    if v == d {
                        return true;
                    }
                }
                TermNode::Lam(b) => stack.push((b, d + 1)),
                TermNode::App(f, a) => {
                    stack.push((a, d));
                    stack.push((f, d));
                }
            }
        }
        false
    }

    fn drop_binder(&mut self, root: TermId, target_depth: u32) -> TermId {
        enum Frame {
            Enter(TermId, u32),
            BuildLam,
            BuildApp,
        }
        let mut stack = vec![Frame::Enter(root, target_depth)];
        let mut results: Vec<TermId> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(id, d) => match self.get(id) {
                    TermNode::Var(v) => {
                        let nv = if v > d { v - 1 } else { v };
                        results.push(self.var(nv));
                    }
                    TermNode::Lam(b) => {
                        stack.push(Frame::BuildLam);
                        stack.push(Frame::Enter(b, d + 1));
                    }
                    TermNode::App(f, a) => {
                        stack.push(Frame::BuildApp);
                        stack.push(Frame::Enter(a, d));
                        stack.push(Frame::Enter(f, d));
                    }
                },
                Frame::BuildLam => {
                    let b = results.pop().unwrap();
                    results.push(self.lam(b));
                }
                Frame::BuildApp => {
                    let a = results.pop().unwrap();
                    let f = results.pop().unwrap();
                    results.push(self.app(f, a));
                }
            }
        }
        results.pop().unwrap()
    }

    /// Iterative strong eta-normal-form (matches `blc.py::eta_normal_form` 1-to-1).
    pub fn eta_normal_form(&mut self, root: TermId) -> TermId {
        enum Frame {
            Enter(TermId),
            BuildLam,
            BuildApp,
        }
        let mut stack = vec![Frame::Enter(root)];
        let mut results: Vec<TermId> = Vec::new();
        while let Some(frame) = stack.pop() {
            match frame {
                Frame::Enter(id) => match self.get(id) {
                    TermNode::Var(v) => results.push(self.var(v)),
                    TermNode::Lam(b) => {
                        stack.push(Frame::BuildLam);
                        stack.push(Frame::Enter(b));
                    }
                    TermNode::App(f, a) => {
                        stack.push(Frame::BuildApp);
                        stack.push(Frame::Enter(a));
                        stack.push(Frame::Enter(f));
                    }
                },
                Frame::BuildLam => {
                    let body = results.pop().unwrap();
                    if let TermNode::App(func, arg) = self.get(body) {
                        if let TermNode::Var(0) = self.get(arg) {
                            if !self.contains_bound_var(func, 0) {
                                let dropped = self.drop_binder(func, 0);
                                results.push(dropped);
                                continue;
                            }
                        }
                    }
                    results.push(self.lam(body));
                }
                Frame::BuildApp => {
                    let a = results.pop().unwrap();
                    let f = results.pop().unwrap();
                    results.push(self.app(f, a));
                }
            }
        }
        results.pop().unwrap()
    }

    pub fn eta_eq_blc(a: &str, b: &str) -> Result<bool, String> {
        let (mut a1, r1) = Self::parse_blc(a)?;
        let (mut a2, r2) = Self::parse_blc(b)?;
        let e1 = a1.eta_normal_form(r1);
        let e2 = a2.eta_normal_form(r2);
        Ok(Self::alpha_eq(&a1, e1, &a2, e2))
    }
}

/// Generate `uni.blc` self-interpreter tower of given height (matches `towerify.py` 1-to-1).
pub fn towerify_blc(source: &str, uni: &str, height: usize) -> String {
    const CHURCH_TRUE: &str = "0000110";
    const CHURCH_FALSE: &str = "000010";
    const LIST_NIL: &str = "000010";
    const CONS_PREFIX: &str = "00010110";

    let mut current = source.to_string();
    for _ in 0..height {
        let mut next = String::with_capacity(2 + uni.len() + (current.len() + 2) * 16 + 8);
        next.push_str("01");
        next.push_str(uni);
        // meta("00" + current)
        for &b in b"00".iter().chain(current.as_bytes().iter()) {
            next.push_str(CONS_PREFIX);
            next.push_str(if b == b'0' { CHURCH_TRUE } else { CHURCH_FALSE });
        }
        next.push_str(LIST_NIL);
        current = next;
    }
    current
}

#[derive(Clone, Debug)]
pub struct TestCase {
    pub label: String,
    pub source: String,
    pub normal: String,
}

/// Parse `tests` / `tests_eal` file lines (`<label>: <source_blc> - <normal_blc>`).
pub fn parse_test_file(contents: &str) -> Result<Vec<TestCase>, String> {
    let mut out = Vec::new();
    for (idx, raw_line) in contents.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        // Find last " - " separating source and normal BLC, and last ":" before source
        let dash_pos = line
            .rfind(" - ")
            .ok_or_else(|| format!("line {}: missing ' - '", idx + 1))?;
        let normal = line[dash_pos + 3..].trim();
        let left = line[..dash_pos].trim_end();
        let colon_pos = left
            .rfind(':')
            .ok_or_else(|| format!("line {}: missing ':'", idx + 1))?;
        let label = left[..colon_pos].to_string();
        let source = left[colon_pos + 1..].trim();
        if source.is_empty()
            || normal.is_empty()
            || !source.bytes().all(|b| b == b'0' || b == b'1')
            || !normal.bytes().all(|b| b == b'0' || b == b'1')
        {
            return Err(format!("line {}: invalid BLC bits", idx + 1));
        }
        out.push(TestCase {
            label,
            source: source.to_string(),
            normal: normal.to_string(),
        });
    }
    Ok(out)
}

// =============================================================================
// Named Lambda Calculus Parser (matches `lambda_term.py::parse` 1-to-1)
// =============================================================================

fn tokenize_named(src: &str) -> Result<Vec<String>, String> {
    let mut tokens = Vec::new();
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut i = 0;
    while i < n {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
        } else if matches!(c, '(' | ')' | '.') {
            tokens.push(c.to_string());
            i += 1;
        } else if c == 'λ' || c == '\\' {
            tokens.push("λ".to_string());
            i += 1;
        } else if c.is_alphanumeric() || c == '_' || c == '\'' {
            let start = i;
            i += 1;
            while i < n && (chars[i].is_alphanumeric() || chars[i] == '_' || chars[i] == '\'') {
                i += 1;
            }
            tokens.push(chars[start..i].iter().collect());
        } else {
            return Err(format!("Unexpected character {:?} at index {}", c, i));
        }
    }
    Ok(tokens)
}

struct NamedParser<'a> {
    tokens: Vec<String>,
    pos: usize,
    arena: &'a mut TermArena,
    macros: &'a HashMap<String, TermId>,
}

impl<'a> NamedParser<'a> {
    fn peek(&self) -> Option<&str> {
        self.tokens.get(self.pos).map(|s| s.as_str())
    }

    fn consume(&mut self, expected: Option<&str>) -> Result<String, String> {
        if self.pos >= self.tokens.len() {
            return Err(format!("Unexpected EOF, expected {:?}", expected));
        }
        let tok = self.tokens[self.pos].clone();
        if let Some(exp) = expected {
            if tok != exp {
                return Err(format!("Expected {:?}, got {:?} at {}", exp, tok, self.pos));
            }
        }
        self.pos += 1;
        Ok(tok)
    }

    fn parse_expr(&mut self, binders: &mut Vec<String>) -> Result<TermId, String> {
        if self.peek() == Some("λ") {
            self.consume(Some("λ"))?;
            let mut vars_bound = Vec::new();
            while let Some(t) = self.peek() {
                if matches!(t, "." | "(" | ")" | "λ") {
                    break;
                }
                vars_bound.push(self.consume(None)?);
            }
            if vars_bound.is_empty() {
                return Err("Lambda must bind at least one variable".into());
            }
            self.consume(Some("."))?;
            for v in &vars_bound {
                binders.push(v.clone());
            }
            let mut body = self.parse_expr(binders)?;
            for _ in 0..vars_bound.len() {
                binders.pop();
                body = self.arena.lam(body);
            }
            return Ok(body);
        }
        self.parse_app(binders)
    }

    fn parse_app(&mut self, binders: &mut Vec<String>) -> Result<TermId, String> {
        let mut items = Vec::new();
        loop {
            match self.peek() {
                None | Some(")") => break,
                Some("λ") => {
                    items.push(self.parse_expr(binders)?);
                    break;
                }
                _ => items.push(self.parse_atom(binders)?),
            }
        }
        if items.is_empty() {
            return Err(format!("Empty expression at token {}", self.pos));
        }
        let mut res = items[0];
        for &item in &items[1..] {
            res = self.arena.app(res, item);
        }
        Ok(res)
    }

    fn parse_atom(&mut self, binders: &mut Vec<String>) -> Result<TermId, String> {
        match self.peek() {
            Some("(") => {
                self.consume(Some("("))?;
                let inner = self.parse_expr(binders)?;
                self.consume(Some(")"))?;
                Ok(inner)
            }
            None | Some(")") | Some(".") | Some("λ") => {
                Err(format!("Unexpected token {:?} at {}", self.peek(), self.pos))
            }
            Some(_) => {
                let name = self.consume(None)?;
                if let Some(pos) = binders.iter().rposition(|b| b == &name) {
                    let db_idx = (binders.len() - 1 - pos) as u32;
                    return Ok(self.arena.var(db_idx));
                }
                if let Some(&macro_id) = self.macros.get(&name) {
                    return Ok(macro_id);
                }
                Err(format!("Unbound variable {:?} (binders={:?})", name, binders))
            }
        }
    }
}

pub fn parse_named(
    arena: &mut TermArena,
    src: &str,
    macros: &HashMap<String, TermId>,
) -> Result<TermId, String> {
    let tokens = tokenize_named(src)?;
    let mut p = NamedParser {
        tokens,
        pos: 0,
        arena,
        macros,
    };
    let mut binders = Vec::new();
    let res = p.parse_expr(&mut binders)?;
    if p.pos != p.tokens.len() {
        return Err(format!("Trailing tokens at {}", p.pos));
    }
    Ok(res)
}
