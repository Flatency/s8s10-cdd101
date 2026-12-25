/-
Sprint 62 — Track 62D (SubIntvSlackCtxAndMultiCommH1OpNet.lean)
Closing Sprint 61D's TWO Final Operational Seams on Candidate 101 (s8s10-cdd101):
  1. Assault 1 — Dyadic Sub-Interval Context Typing (HasSubIntvSlackCtx):
     Formalizes SubIntv, BridgeSubIntvShift, BridgeStrictSubOne, subIntvBetaMap,
     SubIntvCtxCert, SubIntvBarrierSafe, SubIntvSlackCtxCert, soundness to
     FanIntervalDisjoint ∧ HalfBarrierScreened ∧ 1 ≤ d_sep_stack ≤ dupLamCount,
     translateOpNet ct compilation, ALL 8/9 NonBeta preservation, general
     LowDl0AtA2Beta non-linear beta preservation, and concrete closure of BOTH
     obsNet3_lowCtxBeta AND obsNet3_lowCtxBeta_nonLinear under BOTH BF and NB!
  2. Assault 2 — Multi-COMM Gauge-Invariant Operational (H1) (HasNBH1Typing):
     Expands ValidNBH1Step from 61D's 9 operational step classes to 14 classes,
     adding concrete spine-touching dup_lam (LN), dupLoopLam, dupLoopAnn,
     dup_app (PA), AND multi-COMM dup_comm (PN), plus a concrete 4-step
     active-spine multi-COMM OpNet trace multiCommSpineNet0 certified end-to-end!
  3. Three Pure-Kernel Zero-Postulate ({}!) S8Net Witnesses:
     - utD_DI = D (D I) (ast = 12, 10 steps, Step 3 low_dl0_at_A2 (1/2, 1] ⊂ (0, 1] + NF id);
     - utC2_D_KXI = C2 D (λx. K x I) (ast = 22, 21 steps, COMM = 1, NB id (H1) vs BF genKII ¬(H1));
     - utC3_D_I = C3 D I (ast = 17, 26 steps, COMM = 2, NB id (H1))!

100% Init-only Lean 4.24.0, zero choice postulate (propext + Quot.sound only,
and {} on all three Section 5 pure-kernel S8Net witnesses).
-/

namespace S8S10.SubIntvSlackCtxAndMultiCommH1OpNet62D

/-! ============================================================================
    SECTION 0 (SPRINT 62D): Pure-Kernel Zero-Postulate ({}!) S8Net Engine
    & Parallel Reduction Certs (Hoisted for Multi-Core Parallel Elaboration)
    ============================================================================ -/

structure Dyad where
  num : Nat
  exp : Nat

def Dyad.beq (a b : Dyad) : Bool := Nat.beq a.num b.num && Nat.beq a.exp b.exp

def Dyad.norm : Nat → Nat → Dyad
  | n, 0 => ⟨n, 0⟩
  | n, e + 1 => if Nat.beq (n % 2) 0 then Dyad.norm (n / 2) e else ⟨n, e + 1⟩

def Dyad.zero : Dyad := ⟨0, 0⟩
def Dyad.one : Dyad := ⟨1, 0⟩
def Dyad.two : Dyad := ⟨2, 0⟩
def Dyad.half : Dyad := ⟨1, 1⟩
def Dyad.quarter : Dyad := ⟨1, 2⟩
def Dyad.eighth : Dyad := ⟨1, 3⟩
def Dyad.sixteenth : Dyad := ⟨1, 4⟩
def Dyad.isZero (d : Dyad) : Bool := Nat.beq d.num 0

def Dyad.le (a b : Dyad) : Bool :=
  if Nat.ble a.exp b.exp then Nat.ble (a.num * 2 ^ (b.exp - a.exp)) b.num
  else Nat.ble a.num (b.num * 2 ^ (a.exp - b.exp))

def Dyad.lt (a b : Dyad) : Bool :=
  if Nat.ble a.exp b.exp then Nat.blt (a.num * 2 ^ (b.exp - a.exp)) b.num
  else Nat.blt a.num (b.num * 2 ^ (a.exp - b.exp))

def Dyad.add (a b : Dyad) : Dyad :=
  if Nat.ble a.exp b.exp then Dyad.norm (a.num * 2 ^ (b.exp - a.exp) + b.num) b.exp
  else Dyad.norm (a.num + b.num * 2 ^ (a.exp - b.exp)) a.exp

def Dyad.sub (a b : Dyad) : Dyad :=
  if Nat.ble a.exp b.exp then Dyad.norm (a.num * 2 ^ (b.exp - a.exp) - b.num) b.exp
  else Dyad.norm (a.num - b.num * 2 ^ (a.exp - b.exp)) a.exp

def Dyad.scalePow2 (d : Dyad) (s : Int) : Dyad :=
  if Nat.beq d.num 0 then Dyad.zero
  else match s with
    | Int.ofNat k =>
      if Nat.ble k d.exp then Dyad.norm d.num (d.exp - k)
      else ⟨d.num * 2 ^ (k - d.exp), 0⟩
    | Int.negSucc k =>
      Dyad.norm d.num (d.exp + k + 1)

def intBeq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

abbrev PAHomeo := List (Option Dyad × Int)

def paPush (seg : Option Dyad × Int) (acc : PAHomeo) : PAHomeo :=
  match seg with
  | (some dx, s) =>
    if dx.isZero then acc
    else match acc with
      | (some dx0, s0) :: rest =>
        if intBeq s0 s then (some (Dyad.add dx0 dx), s0) :: rest
        else (some dx, s) :: acc
      | _ => (some dx, s) :: acc
  | (none, s) =>
    match acc with
    | (some _, s0) :: rest =>
      if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc
    | (none, s0) :: rest =>
      if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc
    | [] => [(none, s)]

def paCanonGo : PAHomeo → PAHomeo → PAHomeo
  | [], acc => acc.reverse
  | seg :: rest, acc => paCanonGo rest (paPush seg acc)

def paCanon (segs : PAHomeo) : PAHomeo := paCanonGo segs []

def paId : PAHomeo := [(none, 0)]
def paX : PAHomeo := [(some Dyad.two, -1), (none, 0)]
def paXInv : PAHomeo := [(some Dyad.one, 1), (none, 0)]

def paInvGo : PAHomeo → PAHomeo → PAHomeo
  | [], acc => acc.reverse
  | (none, s) :: rest, acc => paInvGo rest (paPush (none, -s) acc)
  | (some dx, s) :: rest, acc => paInvGo rest (paPush (some (dx.scalePow2 s), -s) acc)

def paInv : PAHomeo → PAHomeo
  | [(none, 0)] => [(none, 0)]
  | pa => paInvGo pa []

def paLift (pa : PAHomeo) : PAHomeo := paCanon ((some Dyad.one, 0) :: pa)

def paCompGo : Nat → PAHomeo → Option Dyad → PAHomeo → Option Dyad → PAHomeo → PAHomeo
  | 0, _, _, _, _, acc => acc.reverse
  | _ + 1, [], _, _, _, acc => acc.reverse
  | _ + 1, _, _, [], _, acc => acc.reverse
  | fuel + 1, (_, su) :: urest, uRem, (_, sv) :: vrest, vRem, acc =>
    let s := su + sv
    match uRem, vRem with
    | none, none => (paPush (none, s) acc).reverse
    | none, some vr =>
      let dx := vr.scalePow2 (-su)
      let acc' := paPush (some dx, s) acc
      match vrest with
      | [] => acc'.reverse
      | (vn, _) :: _ => paCompGo fuel ((none, su) :: urest) none vrest vn acc'
    | some ur, none =>
      let acc' := paPush (some ur, s) acc
      match urest with
      | [] => acc'.reverse
      | (un, _) :: _ => paCompGo fuel urest un ((none, sv) :: vrest) none acc'
    | some ur, some vr =>
      let udy := ur.scalePow2 su
      if Dyad.lt udy vr then
        let acc' := paPush (some ur, s) acc
        match urest with
        | [] => acc'.reverse
        | (un, _) :: _ => paCompGo fuel urest un ((some vr, sv) :: vrest) (some (Dyad.sub vr udy)) acc'
      else if Dyad.lt vr udy then
        let dx := vr.scalePow2 (-su)
        let acc' := paPush (some dx, s) acc
        match vrest with
        | [] => acc'.reverse
        | (vn, _) :: _ => paCompGo fuel ((some ur, su) :: urest) (some (Dyad.sub ur dx)) vrest vn acc'
      else
        let acc' := paPush (some ur, s) acc
        match urest, vrest with
        | (un, _) :: _, (vn, _) :: _ => paCompGo fuel urest un vrest vn acc'
        | _, _ => acc'.reverse

def paComp (u v : PAHomeo) : PAHomeo :=
  match u, v with
  | [(none, 0)], _ => v
  | _, [(none, 0)] => u
  | (ur, _) :: _, (vr, _) :: _ => paCompGo (u.length + v.length + 2) u ur v vr []
  | _, _ => paId

def paEvalGo (x0 y0 pt : Dyad) : PAHomeo → Dyad
  | [] => y0
  | (none, s) :: _ => Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s)
  | (some dx, s) :: rest =>
    let x1 := Dyad.add x0 dx
    if Dyad.le pt x1 then Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s)
    else paEvalGo x1 (Dyad.add y0 (dx.scalePow2 s)) pt rest

def paEval (pa : PAHomeo) (pt : Dyad) : Dyad := paEvalGo Dyad.zero Dyad.zero pt pa

def paShift : Nat → PAHomeo
  | 0 => paId
  | k + 1 => paComp (paShift k) paXInv

def paBridge (u : PAHomeo) (bit : Bool) : PAHomeo :=
  if bit then paComp paX u else paComp (paLift u) paX

inductive UTTerm : Type
  | var : Nat → UTTerm
  | lam : UTTerm → UTTerm
  | app : UTTerm → UTTerm → UTTerm

def UTTerm.astSize : UTTerm → Nat
  | .var _ => 1
  | .lam b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize

def UTTerm.isClosedAt (d : Nat) : UTTerm → Bool
  | .var k => Nat.blt k d
  | .lam b => b.isClosedAt (d + 1)
  | .app f a => f.isClosedAt d && a.isClosedAt d

def UTTerm.isClosed (t : UTTerm) : Bool := t.isClosedAt 0

inductive S8Tag | L | A | P | N | ep | en | H | K

def S8Tag.beq : S8Tag → S8Tag → Bool
  | .L, .L | .A, .A | .P, .P | .N, .N | .ep, .ep | .en, .en | .H, .H | .K, .K => true
  | _, _ => false

def S8Tag.isPos : S8Tag → Bool
  | .L | .P | .ep | .H => true
  | _ => false

-- Unboxed Nat port encoding:
-- root = 0; socket (id, p) = 2*(3*id + p) + 1 (odd); node (id, p) = 2*(3*id + p) + 2 (even >= 2)
abbrev S8Port := Nat
def pRoot : S8Port := 0
def pNd (id p : Nat) : S8Port := (id * 3 + p) * 2 + 2
def pSk (id p : Nat) : S8Port := (id * 3 + p) * 2 + 1
def pIsSock (k : S8Port) : Bool := Nat.beq (k % 2) 1
def pIsNd0 (k : S8Port) : Bool := Nat.beq (k % 6) 2
def pNdId (k : S8Port) : Nat := (k - 2) / 6

structure S8Node where
  nid : Nat
  tag : S8Tag
  fw  : PAHomeo

structure S8Net where
  nid       : Nat
  nodes     : List S8Node
  mates     : List (S8Port × S8Port × PAHomeo)
  todo      : List (Nat × Nat)
  commCount : Nat
  annCount  : Nat

def s8LookupNode : List S8Node → Nat → Option S8Node
  | [], _ => none
  | nd :: rest, i => if Nat.beq nd.nid i then some nd else s8LookupNode rest i

def s8LookupMate : List (S8Port × S8Port × PAHomeo) → S8Port → Option (S8Port × PAHomeo)
  | [], _ => none
  | (a, dst, w) :: rest, p => if Nat.beq a p then some (dst, w) else s8LookupMate rest p

def s8MemNat : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, p => if Nat.beq x p then true else s8MemNat xs p

def s8LinkPorts (net : S8Net) (a b : S8Port) (w : PAHomeo) : S8Net :=
  if Nat.beq a b then net
  else
    let mates' := (a, b, w) :: (b, a, paInv w) :: net.mates
    let todo' :=
      if pIsNd0 a && pIsNd0 b then
        let i := pNdId a
        let j := pNdId b
        match s8LookupNode net.nodes i with
        | some ni => if ni.tag.isPos then net.todo ++ [(i, j)] else net.todo ++ [(j, i)]
        | none => net.todo
      else net.todo
    { net with mates := mates', todo := todo' }

def s8AdjFind (cur prev : S8Port) : List (S8Port × S8Port × PAHomeo) → Option (S8Port × PAHomeo)
  | [] => none
  | (a, dst, v) :: rest =>
    if Nat.beq a cur && !Nat.beq dst prev then some (dst, v)
    else s8AdjFind cur prev rest

def s8SpliceWalk (fuel : Nat) (adj : List (S8Port × S8Port × PAHomeo))
    (prev cur : S8Port) (w : PAHomeo) : S8Port × PAHomeo :=
  match fuel with
  | 0 => (cur, w)
  | fuel' + 1 =>
    if !pIsSock cur then (cur, w)
    else
      match s8AdjFind cur prev adj with
      | some (dst, v) => s8SpliceWalk fuel' adj cur dst (paComp w v)
      | none => (cur, w)

def s8SpliceStarts (fuel : Nat) (adj : List (S8Port × S8Port × PAHomeo))
    (seen : List S8Port) (n : S8Net) :
    List (S8Port × S8Port × PAHomeo) → S8Net
  | [] => n
  | (a, cur, w0) :: rest =>
    if pIsSock a || s8MemNat seen a then
      s8SpliceStarts fuel adj seen n rest
    else
      let (dst, w) := s8SpliceWalk fuel adj a cur w0
      s8SpliceStarts fuel adj (a :: dst :: seen) (s8LinkPorts n a dst w) rest

def s8SplitArcs (net : S8Net) (adj : List (S8Port × S8Port × PAHomeo)) :
    List (S8Port × S8Port × PAHomeo) → S8Net × List (S8Port × S8Port × PAHomeo)
  | [] => (net, adj)
  | (a, b, w) :: rest =>
    if !pIsSock a && !pIsSock b then
      s8SplitArcs (s8LinkPorts net a b w) adj rest
    else
      s8SplitArcs net ((a, b, w) :: (b, a, paInv w) :: adj) rest

def s8SpliceArcs (net : S8Net) (arcs : List (S8Port × S8Port × PAHomeo)) : S8Net :=
  let (net1, adj) := s8SplitArcs net [] arcs
  match adj with
  | [] => net1
  | _ => s8SpliceStarts (adj.length + 2) adj [] net1 adj

def s8Extract2Nodes (i j : Nat) : List S8Node → Option S8Node × Option S8Node × List S8Node
  | [] => (none, none, [])
  | nd :: rest =>
    let (oi, oj, r) := s8Extract2Nodes i j rest
    if Nat.beq nd.nid i then (some nd, oj, r)
    else if Nat.beq nd.nid j then (oi, some nd, r)
    else (oi, oj, nd :: r)

def s8DetachMates (i0 i1 i2 j0 j1 j2 : S8Port) :
    List (S8Port × S8Port × PAHomeo) →
    Option PAHomeo × List (S8Port × S8Port × PAHomeo) × List (S8Port × S8Port × PAHomeo)
  | [] => (none, [], [])
  | (a, dst, w) :: rest =>
    let (pw, ms, acs) := s8DetachMates i0 i1 i2 j0 j1 j2 rest
    if Nat.beq a i0 then (some w, ms, acs)
    else if Nat.beq a j0 then (pw, ms, acs)
    else
      let aIsAux := Nat.beq a i1 || Nat.beq a i2 || Nat.beq a j1 || Nat.beq a j2
      let dIsAux := Nat.beq dst i1 || Nat.beq dst i2 || Nat.beq dst j1 || Nat.beq dst j2
      if aIsAux then
        if dIsAux then
          if Nat.ble a dst then (pw, ms, (a - 1, dst - 1, w) :: acs)
          else (pw, ms, acs)
        else (pw, ms, (a - 1, dst, w) :: acs)
      else if dIsAux then (pw, ms, acs)
      else (pw, (a, dst, w) :: ms, acs)

def s8CompileGo (t : UTTerm) (nid fresh : Nat)
    (nodes : List S8Node) (arcs : List (S8Port × S8Port × PAHomeo)) :
    S8Port × List (Nat × S8Port × Nat) × Nat × Nat × List S8Node × List (S8Port × S8Port × PAHomeo) :=
  match t with
  | .var k =>
    let p : S8Port := pSk fresh 0
    (p, [(k, p, 0)], nid, fresh + 1, nodes, arcs)
  | .lam b =>
    let (bodyP, vs, nid1, fr1, nds1, arcs1) := s8CompileGo b nid fresh nodes arcs
    let li := nid1
    let nds2 := ⟨li, .L, paId⟩ :: nds1
    let arcs2 := (pNd li 2, bodyP, paId) :: arcs1
    match vs.find? (fun e => Nat.beq e.1 0) with
    | some (_, vp, k) =>
      let arcs3 := (pNd li 1, vp, paShift k) :: arcs2
      let vs' := vs.filterMap (fun (j, p, h) => if Nat.beq j 0 then none else some (j - 1, p, h + 1))
      (pNd li 0, vs', li + 1, fr1, nds2, arcs3)
    | none =>
      let ei := li + 1
      let nds3 := ⟨ei, .en, paId⟩ :: nds2
      let arcs3 := (pNd li 1, pNd ei 0, paId) :: arcs2
      let vs' := vs.filterMap (fun (j, p, h) => if Nat.beq j 0 then none else some (j - 1, p, h + 1))
      (pNd li 0, vs', ei + 1, fr1, nds3, arcs3)
  | .app fn arg =>
    let (fnP, vf, nid1, fr1, nds1, arcs1) := s8CompileGo fn nid fresh nodes arcs
    let (argP, va, nid2, fr2, nds2, arcs2) := s8CompileGo arg nid1 fr1 nds1 arcs1
    let ai := nid2
    let nds3 := ⟨ai, .A, paId⟩ :: nds2
    let arcs3 := (pNd ai 0, fnP, paId) :: (pNd ai 1, argP, paId) :: arcs2
    let vfOnly := vf.filter (fun (k, _, _) => !(va.any (fun (j, _, _) => Nat.beq j k)))
    let (vsFinal, nidF, ndsF, arcsF) :=
      va.foldl (fun (vsAcc, ni, nds, acs) (j, p, k) =>
        match vf.find? (fun e => Nat.beq e.1 j) with
        | some (_, q, h) =>
          let di := ni
          let nds' := ⟨di, .N, paShift j⟩ :: nds
          let acs' := (pNd di 1, q, paShift h) :: (pNd di 2, p, paShift k) :: acs
          ((j, pNd di 0, 0) :: vsAcc, di + 1, nds', acs')
        | none => ((j, p, k) :: vsAcc, ni, nds, acs))
        (vfOnly, ai + 1, nds3, arcs3)
    (pNd ai 2, vsFinal, nidF, fr2, ndsF, arcsF)

def s8CompileNet (t : UTTerm) : S8Net :=
  let (rootP, _, nid1, _, nds1, arcs1) := s8CompileGo t 0 0 [] []
  let ki := nid1
  let nds2 := ⟨ki, .K, paId⟩ :: nds1
  let arcs2 := (pRoot, pNd ki 1, paId) :: (pNd ki 0, rootP, paId) :: arcs1
  s8SpliceArcs ⟨ki + 1, nds2, [], [], 0, 0⟩ arcs2

def s8SpawnEraser (baseNet : S8Net) (arcs2 : List (S8Port × S8Port × PAHomeo))
    (e1 e2 : S8Port) (t : S8Tag) : S8Net :=
  let n0 := baseNet.nid
  match t with
  | .ep | .en => s8SpliceArcs baseNet arcs2
  | .H => s8SpliceArcs { baseNet with nid := n0 + 1, nodes := ⟨n0, .en, paId⟩ :: baseNet.nodes } ((e1, pNd n0 0, paId) :: arcs2)
  | .K => s8SpliceArcs { baseNet with nid := n0 + 1, nodes := ⟨n0, .ep, paId⟩ :: baseNet.nodes } ((e1, pNd n0 0, paId) :: arcs2)
  | .L => s8SpliceArcs { baseNet with nid := n0 + 2, nodes := ⟨n0 + 1, .en, paId⟩ :: ⟨n0, .ep, paId⟩ :: baseNet.nodes }
            ((e2, pNd (n0 + 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
  | .A => s8SpliceArcs { baseNet with nid := n0 + 2, nodes := ⟨n0 + 1, .ep, paId⟩ :: ⟨n0, .en, paId⟩ :: baseNet.nodes }
            ((e2, pNd (n0 + 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
  | .P => s8SpliceArcs { baseNet with nid := n0 + 2, nodes := ⟨n0 + 1, .en, paId⟩ :: ⟨n0, .en, paId⟩ :: baseNet.nodes }
            ((e2, pNd (n0 + 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
  | .N => s8SpliceArcs { baseNet with nid := n0 + 2, nodes := ⟨n0 + 1, .ep, paId⟩ :: ⟨n0, .ep, paId⟩ :: baseNet.nodes }
            ((e2, pNd (n0 + 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)

def s8SpawnH (baseNet : S8Net) (arcs2 : List (S8Port × S8Port × PAHomeo))
    (l1 r1 r2 : S8Port) (b : S8Tag) (wb w : PAHomeo) : S8Net :=
  let h := baseNet.nid
  let nds0 := ⟨h, b, wb⟩ :: baseNet.nodes
  let acs0 := (l1, pNd h 0, w) :: arcs2
  match b with
  | .ep | .en => s8SpliceArcs { baseNet with nid := h + 1, nodes := nds0 } acs0
  | .H =>
    let v1 := h + 1
    s8SpliceArcs { baseNet with nid := h + 2, nodes := ⟨v1, .K, paId⟩ :: nds0 }
      ((pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .K =>
    let v1 := h + 1
    s8SpliceArcs { baseNet with nid := h + 2, nodes := ⟨v1, .H, paId⟩ :: nds0 }
      ((pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .L =>
    let v1 := h + 1; let v2 := h + 2
    s8SpliceArcs { baseNet with nid := h + 3, nodes := ⟨v2, .K, paId⟩ :: ⟨v1, .H, paId⟩ :: nds0 }
      ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .A =>
    let v1 := h + 1; let v2 := h + 2
    s8SpliceArcs { baseNet with nid := h + 3, nodes := ⟨v2, .H, paId⟩ :: ⟨v1, .K, paId⟩ :: nds0 }
      ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .P =>
    let v1 := h + 1; let v2 := h + 2
    s8SpliceArcs { baseNet with nid := h + 3, nodes := ⟨v2, .K, paId⟩ :: ⟨v1, .K, paId⟩ :: nds0 }
      ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .N =>
    let v1 := h + 1; let v2 := h + 2
    s8SpliceArcs { baseNet with nid := h + 3, nodes := ⟨v2, .H, paId⟩ :: ⟨v1, .H, paId⟩ :: nds0 }
      ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)

def s8FirePair (betaFree : Bool) (net : S8Net) (i j : Nat) (todoRest : List (Nat × Nat)) : S8Net :=
  let (oi, oj, nodes0) := s8Extract2Nodes i j net.nodes
  match oi, oj with
  | some ni, some nj =>
    let (ow, mates2, arcs2) := s8DetachMates (pNd i 0) (pNd i 1) (pNd i 2) (pNd j 0) (pNd j 1) (pNd j 2) net.mates
    match ow with
    | some w =>
      let a := ni.tag; let wa := ni.fw
      let b := nj.tag; let wb := nj.fw
      let l1 := pSk i 1; let l2 := pSk i 2
      let r1 := pSk j 1; let r2 := pSk j 2
      let baseNet : S8Net := ⟨net.nid, nodes0, mates2, todoRest, net.commCount, net.annCount⟩
      match a, b with
      | .ep, _ => s8SpawnEraser baseNet arcs2 r1 r2 b
      | _, .en => s8SpawnEraser baseNet arcs2 l1 l2 a
      | .L, .A =>
        let v := if betaFree then paBridge w false else paBridge w (Dyad.le (paEval w Dyad.one) Dyad.one)
        s8SpliceArcs baseNet ((l1, r1, v) :: (l2, r2, v) :: arcs2)
      | .H, .K => s8SpliceArcs baseNet ((l1, r1, w) :: arcs2)
      | .P, .N =>
        if Dyad.beq (paEval w (paEval wa Dyad.one)) (paEval wb Dyad.one) then
          s8SpliceArcs { baseNet with annCount := baseNet.annCount + 1 } ((l1, r1, w) :: (l2, r2, w) :: arcs2)
        else
          let u := paComp wb (paInv w)
          let v := paComp wa w
          let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
          let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .N, u⟩ :: ⟨c0, .N, u⟩ :: baseNet.nodes
          let acs' :=
            (l1, pNd c0 0, paId) :: (l2, pNd c1 0, paId) ::
            (pNd f0 0, r1, paId) :: (pNd f1 0, r2, paId) ::
            (pNd c0 1, pNd f0 1, w) :: (pNd c0 2, pNd f1 1, w) ::
            (pNd c1 1, pNd f0 2, w) :: (pNd c1 2, pNd f1 2, w) :: arcs2
          s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds', commCount := baseNet.commCount + 1 } acs'
      | .L, .K =>
        let h := baseNet.nid; let x := h + 1; let y := h + 2
        let nds' := ⟨y, .K, paId⟩ :: ⟨x, .H, paId⟩ :: ⟨h, .L, paId⟩ :: baseNet.nodes
        let acs' := (pNd h 0, r1, w) :: (l1, pNd x 0, paId) :: (l2, pNd y 0, paId) ::
                    (pNd x 1, pNd h 1, paId) :: (pNd y 1, pNd h 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := h + 3, nodes := nds' } acs'
      | .H, _ => s8SpawnH baseNet arcs2 l1 r1 r2 b wb w
      | .P, .K =>
        let h := baseNet.nid; let g := h + 1; let v := h + 2
        let nds' := ⟨v, .P, wa⟩ :: ⟨g, .K, paId⟩ :: ⟨h, .K, paId⟩ :: baseNet.nodes
        let acs' := (l1, pNd h 0, paId) :: (l2, pNd g 0, paId) :: (pNd v 0, r1, w) ::
                    (pNd h 1, pNd v 1, paId) :: (pNd g 1, pNd v 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := h + 3, nodes := nds' } acs'
      | .P, .A =>
        let v := paComp wa w
        let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
        let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .N, v⟩ :: ⟨c1, .A, paId⟩ :: ⟨c0, .A, paId⟩ :: baseNet.nodes
        let acs' :=
          (l1, pNd c0 0, w) :: (l2, pNd c1 0, w) ::
          (pNd f0 0, r1, paId) :: (pNd f1 0, r2, paId) ::
          (pNd c0 1, pNd f0 1, paId) :: (pNd c0 2, pNd f1 1, paId) ::
          (pNd c1 1, pNd f0 2, paId) :: (pNd c1 2, pNd f1 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds' } acs'
      | .L, .N =>
        let v := paComp paXInv (paLift (paComp wb (paInv w)))
        let c0 := baseNet.nid; let c1 := c0 + 1; let f0 := c0 + 2; let f1 := c0 + 3
        let nds' := ⟨f1, .N, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .L, paId⟩ :: ⟨c0, .L, paId⟩ :: baseNet.nodes
        let acs' :=
          (pNd c0 0, r1, w) :: (pNd c1 0, r2, w) ::
          (l1, pNd f0 0, paId) :: (l2, pNd f1 0, paId) ::
          (pNd f0 1, pNd c0 1, paId) :: (pNd f0 2, pNd c1 1, paId) ::
          (pNd f1 1, pNd c0 2, paId) :: (pNd f1 2, pNd c1 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := c0 + 4, nodes := nds' } acs'
      | _, _ => baseNet
    | none => { net with todo := todoRest }
  | _, _ => { net with todo := todoRest }

def s8Step (betaFree : Bool) (net : S8Net) : Option S8Net :=
  match net.todo with
  | [] => none
  | (i, j) :: rest => some (s8FirePair betaFree net i j rest)

def s8Run (betaFree : Bool) : Nat → S8Net → Option S8Net
  | 0, net => some net
  | n + 1, net =>
    match s8Step betaFree net with
    | none => none
    | some net' => s8Run betaFree n net'

def s8InspectPosFans (net : S8Net) : List (PAHomeo × Dyad × Dyad × Dyad × Dyad) :=
  net.nodes.filterMap fun nd =>
    if S8Tag.beq nd.tag .P then
      match s8LookupMate net.mates (pNd nd.nid 0) with
      | some (_, w) =>
        let b := paEval nd.fw Dyad.half
        some (w, paEval w Dyad.one, b, paEval nd.fw Dyad.one, paEval w b)
      | none => none
    else none

def s8HeadBetaInspect (betaFree : Bool) (net : S8Net) :
    Option (Nat × Nat × PAHomeo × Dyad × Dyad) :=
  match net.todo with
  | (i, j) :: _ =>
    match s8LookupNode net.nodes i, s8LookupNode net.nodes j, s8LookupMate net.mates (pNd i 0) with
    | some ni, some nj, some (_, w) =>
      if S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A then
        let B := if betaFree then paBridge w false else paBridge w (Dyad.le (paEval w Dyad.one) Dyad.one)
        let cut := paEval B Dyad.one
        let t1 := paEval B (Dyad.add Dyad.one (paEval (paInv w) Dyad.one))
        some (i, j, w, cut, t1)
      else none
    | _, _, _ => none
  | [] => none

def s8SingleLInspect (pts : Dyad × Dyad × Dyad × Dyad) (net : S8Net) :
    Option (Bool × Nat × (Dyad × Dyad × Dyad × Dyad) × (Dyad × Dyad × Dyad × Dyad)) :=
  match net.nodes with
  | [nd] =>
    if S8Tag.beq nd.tag .L then
      match s8LookupMate net.mates pRoot, s8LookupMate net.mates (pNd nd.nid 1) with
      | some (_, wr), some (dst, wl) =>
        if Nat.beq dst (pNd nd.nid 2) then
          let (p1, p2, p3, p4) := pts
          some (net.todo.isEmpty, net.commCount,
                (paEval wr p1, paEval wr p2, paEval wr p3, paEval wr p4),
                (paEval wl p1, paEval wl p2, paEval wl p3, paEval wl p4))
        else none
      | _, _ => none
    else none
  | _ => none

def s8RunSinglePassBeta34NF (betaFree : Bool) (t : UTTerm) (stNF : Nat) :=
  let net0 := s8CompileNet t
  match s8Run betaFree 3 net0 with
  | none => none
  | some n3 =>
    match s8Run betaFree 1 n3 with
    | none => none
    | some n4 =>
      match s8Run betaFree stNF n4 with
      | none => none
      | some nF =>
        some (s8HeadBetaInspect betaFree n3,
              s8InspectPosFans n4,
              s8SingleLInspect (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) nF)

def s8RunBothBeta34NF (t : UTTerm) (stNF : Nat) :=
  (s8RunSinglePassBeta34NF false t stNF, s8RunSinglePassBeta34NF true t stNF)

def s8RunBothSingleL (t : UTTerm) (n : Nat) (pts : Dyad × Dyad × Dyad × Dyad) :=
  let net0 := s8CompileNet t
  ((s8Run false n net0).bind (s8SingleLInspect pts),
   (s8Run true n net0).bind (s8SingleLInspect pts))

def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))
def utD_DI : UTTerm := .app utD (.app utD utI)
def utC2 : UTTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utC3 : UTTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.app (.var 1) (.var 0)))))
def utLamKxI : UTTerm := .lam (.app (.app utK (.var 0)) utI)
def utC2C2KXI : UTTerm := .app (.app utC2 utC2) utLamKxI
def utS509_Kx_I : UTTerm :=
  .lam (.app (.app (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))
    (.lam (.lam (.app (.var 1) (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 1)))))))
    (.app (.lam (.lam (.var 1))) (.var 0))) (.lam (.var 0)))
def utC2C3KXI : UTTerm := .app (.app utC2 utC3) utLamKxI


def utC2_D_KXI : UTTerm := .app (.app utC2 utD) utLamKxI
def utC3_D_I : UTTerm := .app (.app utC3 utD) utI

def s8RunNBSingleL (t : UTTerm) (n : Nat) (pts : Dyad × Dyad × Dyad × Dyad) :=
  (s8Run false n (s8CompileNet t)).bind (s8SingleLInspect pts)

def s8RunBFSingleL (t : UTTerm) (n : Nat) (pts : Dyad × Dyad × Dyad × Dyad) :=
  (s8Run true n (s8CompileNet t)).bind (s8SingleLInspect pts)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 400000 in
private theorem utD_DI_nb_cert :
    s8RunSinglePassBeta34NF false utD_DI 6 =
      some (some (10, 3, paXInv, Dyad.half, Dyad.one),
            [(paId, Dyad.one, Dyad.one, ⟨3, 1⟩, Dyad.one)],
            some (true, 0,
                  (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
                  (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one))) := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 400000 in
private theorem utD_DI_bf_cert :
    s8RunSinglePassBeta34NF true utD_DI 6 =
      some (some (10, 3, paXInv, Dyad.half, Dyad.one),
            [(paId, Dyad.one, Dyad.one, ⟨3, 1⟩, Dyad.one)],
            some (true, 0,
                  (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
                  (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one))) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 800000 in
private theorem utC2_D_KXI_nb_cert :
    s8RunNBSingleL utC2_D_KXI 21 (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) =
      some (true, 1,
            (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
            (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one)) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 800000 in
private theorem utC2_D_KXI_bf_cert :
    s8RunBFSingleL utC2_D_KXI 21 (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) =
      some (true, 1,
            (⟨1, 6⟩, Dyad.quarter, Dyad.half, Dyad.one),
            (Dyad.eighth, Dyad.half, ⟨3, 2⟩, Dyad.one)) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 800000 in
private theorem utC3_D_I_nb_cert :
    s8RunNBSingleL utC3_D_I 26 (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) =
      some (true, 2,
            (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
            (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one)) := rfl

/-! ============================================================================
    SECTION 1: Constructive `PosRat`, `PosHomeo`, Thompson `F`, `barrierPt`,
               `HalfBarrierScreened`, and `FanIntv` Interval Algebra
    ============================================================================ -/

structure QPos where
  num  : Nat
  den  : Nat
  hnum : 0 < num
  hden : 0 < den

def QPos.equiv (a b : QPos) : Prop := a.num * b.den = b.num * a.den

theorem QPos.equiv_refl (a : QPos) : QPos.equiv a a := rfl
theorem QPos.equiv_symm {a b : QPos} (h : QPos.equiv a b) : QPos.equiv b a := h.symm

theorem QPos.equiv_trans {a b c : QPos} (h1 : QPos.equiv a b) (h2 : QPos.equiv b c) :
    QPos.equiv a c := by
  unfold QPos.equiv at *
  have hm : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := Nat.mul_right_comm _ _ _
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := Nat.mul_right_comm _ _ _
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := Nat.mul_right_comm _ _ _
  exact Nat.eq_of_mul_eq_mul_right b.hden hm

instance QPos.setoid : Setoid QPos where
  r := QPos.equiv
  iseqv := ⟨QPos.equiv_refl, QPos.equiv_symm, QPos.equiv_trans⟩

def PosRat : Type := Quotient QPos.setoid

def PosRat.mkQ (n d : Nat) (hn : 0 < n) (hd : 0 < d) : PosRat :=
  Quotient.mk QPos.setoid ⟨n, d, hn, hd⟩

def PosRat.one : PosRat := PosRat.mkQ 1 1 (by decide) (by decide)
def PosRat.two : PosRat := PosRat.mkQ 2 1 (by decide) (by decide)
def PosRat.three : PosRat := PosRat.mkQ 3 1 (by decide) (by decide)
def PosRat.four : PosRat := PosRat.mkQ 4 1 (by decide) (by decide)
def PosRat.halfOne : PosRat := PosRat.mkQ 1 2 (by decide) (by decide)
def PosRat.quarter : PosRat := PosRat.mkQ 1 4 (by decide) (by decide)
def PosRat.eighth : PosRat := PosRat.mkQ 1 8 (by decide) (by decide)
def PosRat.threeQuarters : PosRat := PosRat.mkQ 3 4 (by decide) (by decide)
def PosRat.threeHalves : PosRat := PosRat.mkQ 3 2 (by decide) (by decide)

private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_le_of_gt h (Nat.mul_le_mul_right c hge))

private theorem nat_mul_swap4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d)
      = a * (b * (c * d)) := Nat.mul_assoc _ _ _
    _ = a * (c * (b * d)) := by rw [Nat.mul_left_comm b c d]
    _ = (a * c) * (b * d) := (Nat.mul_assoc _ _ _).symm

def QPos.addNat (k : Nat) (a : QPos) : QPos :=
  ⟨k * a.den + a.num, a.den, Nat.add_pos_right _ a.hnum, a.hden⟩

private theorem QPos.addNat_equiv (k : Nat) {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.addNat k a) (QPos.addNat k b) := by
  unfold QPos.equiv QPos.addNat at *
  rw [Nat.add_mul, Nat.add_mul, h]
  have h1 : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]

def PosRat.addNat (k : Nat) (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.addNat k a))
    (fun _ _ h => Quotient.sound (QPos.addNat_equiv k h))

def QPos.half (a : QPos) : QPos :=
  ⟨a.num, 2 * a.den, a.hnum, Nat.mul_pos (by decide) a.hden⟩

private theorem QPos.half_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.half a) (QPos.half b) := by
  unfold QPos.equiv QPos.half at *
  calc a.num * (2 * b.den) = 2 * (a.num * b.den) := Nat.mul_left_comm _ _ _
    _ = 2 * (b.num * a.den) := by rw [h]
    _ = b.num * (2 * a.den) := (Nat.mul_left_comm _ _ _).symm

def PosRat.half (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.half a))
    (fun _ _ h => Quotient.sound (QPos.half_equiv h))

def QPos.double (a : QPos) : QPos :=
  ⟨2 * a.num, a.den, Nat.mul_pos (by decide) a.hnum, a.hden⟩

private theorem QPos.double_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.double a) (QPos.double b) := by
  unfold QPos.equiv QPos.double at *
  calc 2 * a.num * b.den = 2 * (a.num * b.den) := Nat.mul_assoc _ _ _
    _ = 2 * (b.num * a.den) := by rw [h]
    _ = 2 * b.num * a.den := (Nat.mul_assoc _ _ _).symm

def PosRat.double (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.double a))
    (fun _ _ h => Quotient.sound (QPos.double_equiv h))

def QPos.subOne (a : QPos) : QPos :=
  if h : a.den < a.num then ⟨a.num - a.den, a.den, Nat.sub_pos_of_lt h, a.hden⟩ else a

private theorem QPos.subOne_equiv {a b : QPos} (h : QPos.equiv a b) :
    QPos.equiv (QPos.subOne a) (QPos.subOne b) := by
  unfold QPos.equiv at h; unfold QPos.subOne
  have hiff : a.den < a.num ↔ b.den < b.num := by
    constructor
    · intro ha
      have h1 : a.den * b.den < a.num * b.den := Nat.mul_lt_mul_of_pos_right ha b.hden
      rw [h] at h1
      have h2 : b.den * a.den < b.num * a.den := by rw [Nat.mul_comm b.den a.den]; exact h1
      exact nat_lt_of_mul_lt_mul_right h2
    · intro hb
      have h1 : b.den * a.den < b.num * a.den := Nat.mul_lt_mul_of_pos_right hb a.hden
      rw [← h] at h1
      have h2 : a.den * b.den < a.num * b.den := by rw [Nat.mul_comm a.den b.den]; exact h1
      exact nat_lt_of_mul_lt_mul_right h2
  by_cases ha : a.den < a.num
  · have hb : b.den < b.num := hiff.mp ha
    rw [dif_pos ha, dif_pos hb]; unfold QPos.equiv
    have hmul1 : (a.num - a.den) * b.den + a.den * b.den = a.num * b.den := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
    have hmul2 : (b.num - b.den) * a.den + b.den * a.den = b.num * a.den := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hb)]
    have hsum : (a.num - a.den) * b.den + a.den * b.den = (b.num - b.den) * a.den + a.den * b.den := by
      rw [hmul1, h, ← hmul2, Nat.mul_comm a.den b.den]
    exact Nat.add_right_cancel hsum
  · have hb : ¬ b.den < b.num := fun h' => ha (hiff.mpr h')
    rw [dif_neg ha, dif_neg hb]; exact h

def PosRat.subOne (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.subOne a))
    (fun _ _ h => Quotient.sound (QPos.subOne_equiv h))

def QPos.mid (a b : QPos) : QPos :=
  ⟨a.num * b.den + b.num * a.den, 2 * (a.den * b.den),
   Nat.add_pos_left (Nat.mul_pos a.hnum b.hden) _,
   Nat.mul_pos (by decide) (Nat.mul_pos a.hden b.hden)⟩

private theorem QPos.mid_equiv {a1 a2 b1 b2 : QPos} (ha : QPos.equiv a1 a2) (hb : QPos.equiv b1 b2) :
    QPos.equiv (QPos.mid a1 b1) (QPos.mid a2 b2) := by
  unfold QPos.equiv QPos.mid at *
  rw [Nat.add_mul, Nat.add_mul]
  have h1 : a1.num * b1.den * (2 * (a2.den * b2.den)) = a2.num * b2.den * (2 * (a1.den * b1.den)) := by
    calc a1.num * b1.den * (2 * (a2.den * b2.den))
        = 2 * ((a1.num * b1.den) * (a2.den * b2.den)) := Nat.mul_left_comm _ _ _
      _ = 2 * ((a1.num * a2.den) * (b1.den * b2.den)) := by rw [nat_mul_swap4]
      _ = 2 * ((a2.num * a1.den) * (b1.den * b2.den)) := by rw [ha]
      _ = 2 * ((a2.num * a1.den) * (b2.den * b1.den)) := by rw [Nat.mul_comm b1.den b2.den]
      _ = 2 * ((a2.num * b2.den) * (a1.den * b1.den)) := by rw [nat_mul_swap4]
      _ = a2.num * b2.den * (2 * (a1.den * b1.den)) := (Nat.mul_left_comm _ _ _).symm
  have h2 : b1.num * a1.den * (2 * (a2.den * b2.den)) = b2.num * a2.den * (2 * (a1.den * b1.den)) := by
    calc b1.num * a1.den * (2 * (a2.den * b2.den))
        = 2 * ((b1.num * a1.den) * (a2.den * b2.den)) := Nat.mul_left_comm _ _ _
      _ = 2 * ((b1.num * a1.den) * (b2.den * a2.den)) := by rw [Nat.mul_comm a2.den b2.den]
      _ = 2 * ((b1.num * b2.den) * (a1.den * a2.den)) := by rw [nat_mul_swap4]
      _ = 2 * ((b2.num * b1.den) * (a1.den * a2.den)) := by rw [hb]
      _ = 2 * ((b2.num * b1.den) * (a2.den * a1.den)) := by rw [Nat.mul_comm a1.den a2.den]
      _ = 2 * ((b2.num * a2.den) * (b1.den * a1.den)) := by rw [nat_mul_swap4]
      _ = 2 * ((b2.num * a2.den) * (a1.den * b1.den)) := by rw [Nat.mul_comm b1.den a1.den]
      _ = b2.num * a2.den * (2 * (a1.den * b1.den)) := (Nat.mul_left_comm _ _ _).symm
  rw [h1, h2]

def PosRat.mid (x y : PosRat) : PosRat :=
  Quotient.liftOn₂ x y (fun a b => Quotient.mk QPos.setoid (QPos.mid a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QPos.mid_equiv ha hb))

def QPos.leBool (a b : QPos) : Bool := decide (a.num * b.den ≤ b.num * a.den)

private theorem QPos.leBool_equiv {a1 a2 b1 b2 : QPos}
    (ha : QPos.equiv a1 a2) (hb : QPos.equiv b1 b2) :
    QPos.leBool a1 b1 = QPos.leBool a2 b2 := by
  unfold QPos.equiv at ha hb; unfold QPos.leBool
  have hiff : a1.num * b1.den ≤ b1.num * a1.den ↔ a2.num * b2.den ≤ b2.num * a2.den := by
    have hpos1 : 0 < a2.den * b2.den := Nat.mul_pos a2.hden b2.hden
    have hpos2 : 0 < a1.den * b1.den := Nat.mul_pos a1.hden b1.hden
    have hL : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
      calc (a1.num * b1.den) * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) := nat_mul_swap4 _ _ _ _
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
        _ = (a2.num * a1.den) * (b2.den * b1.den) := by rw [Nat.mul_comm b1.den b2.den]
        _ = (a2.num * b2.den) * (a1.den * b1.den) := nat_mul_swap4 _ _ _ _
    have hR : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
      calc (b1.num * a1.den) * (a2.den * b2.den)
          = (b1.num * a1.den) * (b2.den * a2.den) := by rw [Nat.mul_comm a2.den b2.den]
        _ = (b1.num * b2.den) * (a1.den * a2.den) := nat_mul_swap4 _ _ _ _
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
        _ = (b2.num * b1.den) * (a2.den * a1.den) := by rw [Nat.mul_comm a1.den a2.den]
        _ = (b2.num * a2.den) * (b1.den * a1.den) := nat_mul_swap4 _ _ _ _
        _ = (b2.num * a2.den) * (a1.den * b1.den) := by rw [Nat.mul_comm b1.den a1.den]
    constructor
    · intro h1; have h2 := Nat.mul_le_mul_right (a2.den * b2.den) h1; rw [hL, hR] at h2
      exact Nat.le_of_mul_le_mul_right h2 hpos2
    · intro h1; have h2 := Nat.mul_le_mul_right (a1.den * b1.den) h1; rw [← hL, ← hR] at h2
      exact Nat.le_of_mul_le_mul_right h2 hpos1
  by_cases h1 : a1.num * b1.den ≤ b1.num * a1.den
  · have h2 := hiff.mp h1; simp [h1, h2]
  · have h2 : ¬ a2.num * b2.den ≤ b2.num * a2.den := fun hc => h1 (hiff.mpr hc)
    simp [h1, h2]

def PosRat.leBool (x y : PosRat) : Bool :=
  Quotient.liftOn₂ x y QPos.leBool (fun _ _ _ _ ha hb => QPos.leBool_equiv ha hb)

def PosRat.le (x y : PosRat) : Prop := PosRat.leBool x y = true
def PosRat.lt (x y : PosRat) : Prop := PosRat.leBool y x = false

instance : LE PosRat := ⟨PosRat.le⟩
instance : LT PosRat := ⟨PosRat.lt⟩
instance (x y : PosRat) : Decidable (x ≤ y) := inferInstanceAs (Decidable (PosRat.leBool x y = true))
instance (x y : PosRat) : Decidable (x < y) := inferInstanceAs (Decidable (PosRat.leBool y x = false))

def PosRat.max (x y : PosRat) : PosRat := if x ≤ y then y else x

theorem PosRat.le_refl (x : PosRat) : x ≤ x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ a.num * a.den) = true; simp

theorem PosRat.le_antisymm {x y : PosRat} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => ?_) h1 h2
  change decide (a.num * b.den ≤ b.num * a.den) = true at h1
  change decide (b.num * a.den ≤ a.num * b.den) = true at h2
  rw [decide_eq_true_iff] at h1 h2
  exact Quotient.sound (Nat.le_antisymm h1 h2)

instance : DecidableEq PosRat := fun x y =>
  if h1 : x ≤ y then
    if h2 : y ≤ x then isTrue (PosRat.le_antisymm h1 h2)
    else isFalse (fun heq => h2 (heq ▸ PosRat.le_refl x))
  else isFalse (fun heq => h1 (heq ▸ PosRat.le_refl x))

theorem PosRat.le_trans {x y z : PosRat} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) h1 h2
  change decide (a.num * b.den ≤ b.num * a.den) = true at h1
  change decide (b.num * c.den ≤ c.num * b.den) = true at h2
  change decide (a.num * c.den ≤ c.num * a.den) = true
  rw [decide_eq_true_iff] at h1 h2 ⊢
  have hm1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
  have hm2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2
  rw [Nat.mul_right_comm a.num b.den c.den, Nat.mul_right_comm b.num a.den c.den] at hm1
  rw [Nat.mul_right_comm c.num b.den a.den] at hm2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm1 hm2) b.hden

theorem PosRat.le_total (x y : PosRat) : x ≤ y ∨ y ≤ x := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide (a.num * b.den ≤ b.num * a.den) = true ∨ decide (b.num * a.den ≤ a.num * b.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff]; exact Nat.le_total _ _

theorem PosRat.lt_iff_not_le {x y : PosRat} : x < y ↔ ¬ (y ≤ x) := by
  change PosRat.leBool y x = false ↔ ¬ (PosRat.leBool y x = true)
  cases PosRat.leBool y x <;> simp

theorem PosRat.le_of_lt {x y : PosRat} (h : x < y) : x ≤ y := by
  rcases PosRat.le_total x y with hle | hge
  · exact hle
  · exact False.elim ((PosRat.lt_iff_not_le.mp h) hge)

theorem PosRat.lt_of_le_of_ne {x y : PosRat} (hle : x ≤ y) (hne : x ≠ y) : x < y := by
  rw [PosRat.lt_iff_not_le]; intro hyx; exact hne (PosRat.le_antisymm hle hyx)

theorem PosRat.lt_irrefl (x : PosRat) : ¬ (x < x) := by
  rw [PosRat.lt_iff_not_le]; exact fun h => h (PosRat.le_refl x)

theorem PosRat.lt_trans {x y z : PosRat} (h1 : x < y) (h2 : y < z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx
  exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans (PosRat.le_of_lt h2) hzx)

theorem PosRat.lt_of_lt_of_le {x y z : PosRat} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx; exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans h2 hzx)

theorem PosRat.lt_of_le_of_lt {x y z : PosRat} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rw [PosRat.lt_iff_not_le]; intro hzx; exact (PosRat.lt_iff_not_le.mp h2) (PosRat.le_trans hzx h1)

theorem PosRat.lt_trich (x y : PosRat) : x < y ∨ x = y ∨ y < x := by
  by_cases h1 : x ≤ y
  · by_cases h2 : y ≤ x
    · exact Or.inr (Or.inl (PosRat.le_antisymm h1 h2))
    · exact Or.inl (PosRat.lt_iff_not_le.mpr h2)
  · exact Or.inr (Or.inr (PosRat.lt_iff_not_le.mpr h1))

theorem PosRat.left_le_max (x y : PosRat) : x ≤ PosRat.max x y := by
  unfold PosRat.max; by_cases h : x ≤ y <;> simp [h, PosRat.le_refl]

theorem PosRat.right_le_max (x y : PosRat) : y ≤ PosRat.max x y := by
  unfold PosRat.max
  by_cases h : x ≤ y
  · simp [h, PosRat.le_refl]
  · simp [h]; exact PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h)

theorem PosRat.max_lt_iff {x y z : PosRat} : PosRat.max x y < z ↔ x < z ∧ y < z := by
  unfold PosRat.max
  by_cases h : x ≤ y
  · simp only [h, ↓reduceIte]; exact ⟨fun hyz => ⟨PosRat.lt_of_le_of_lt h hyz, hyz⟩, fun h' => h'.2⟩
  · simp only [h, ↓reduceIte]
    have hyx : y ≤ x := PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h)
    exact ⟨fun hxz => ⟨hxz, PosRat.lt_of_le_of_lt hyx hxz⟩, fun h' => h'.1⟩

theorem PosRat.lt_mid {x y : PosRat} (h : x < y) : x < PosRat.mid x y ∧ PosRat.mid x y < y := by
  refine Quotient.inductionOn₂ x y (fun a b h => ?_) h
  change decide (b.num * a.den ≤ a.num * b.den) = false at h
  rw [decide_eq_false_iff_not] at h
  have hlt : a.num * b.den < b.num * a.den := Nat.lt_of_not_le h
  constructor
  · change decide ((a.num * b.den + b.num * a.den) * a.den ≤ a.num * (2 * (a.den * b.den))) = false
    rw [decide_eq_false_iff_not]
    have hmul : a.num * (2 * (a.den * b.den)) = (2 * (a.num * b.den)) * a.den := by
      calc a.num * (2 * (a.den * b.den))
          = 2 * (a.num * (a.den * b.den)) := Nat.mul_left_comm _ _ _
        _ = 2 * (a.num * (b.den * a.den)) := by rw [Nat.mul_comm a.den b.den]
        _ = 2 * ((a.num * b.den) * a.den) := by rw [Nat.mul_assoc a.num b.den a.den]
        _ = (2 * (a.num * b.den)) * a.den := (Nat.mul_assoc _ _ _).symm
    rw [hmul]; intro hle; have h1 := Nat.le_of_mul_le_mul_right hle a.hden; omega
  · change decide (b.num * (2 * (a.den * b.den)) ≤ (a.num * b.den + b.num * a.den) * b.den) = false
    rw [decide_eq_false_iff_not]
    have hmul : b.num * (2 * (a.den * b.den)) = (2 * (b.num * a.den)) * b.den := by
      calc b.num * (2 * (a.den * b.den))
          = 2 * (b.num * (a.den * b.den)) := Nat.mul_left_comm _ _ _
        _ = 2 * ((b.num * a.den) * b.den) := by rw [Nat.mul_assoc b.num a.den b.den]
        _ = (2 * (b.num * a.den)) * b.den := (Nat.mul_assoc _ _ _).symm
    rw [hmul]; intro hle; have h1 := Nat.le_of_mul_le_mul_right hle b.hden; omega

theorem PosRat.addNat_zero (r : PosRat) : PosRat.addNat 0 r = r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound; change (0 * a.den + a.num) * a.den = a.num * a.den; simp

theorem PosRat.addNat_add (j k : Nat) (r : PosRat) :
    PosRat.addNat j (PosRat.addNat k r) = PosRat.addNat (j + k) r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  change (j * a.den + (k * a.den + a.num)) * a.den = ((j + k) * a.den + a.num) * a.den
  rw [Nat.add_mul j k a.den, Nat.add_assoc]

theorem PosRat.subOne_addNat_one (r : PosRat) : PosRat.subOne (PosRat.addNat 1 r) = r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  have hlt : a.den < 1 * a.den + a.num := by have := a.hnum; omega
  change QPos.equiv (QPos.subOne (QPos.addNat 1 a)) a
  unfold QPos.equiv QPos.subOne QPos.addNat; rw [dif_pos hlt]
  have hsub : 1 * a.den + a.num - a.den = a.num := by omega
  dsimp only; rw [hsub]

theorem PosRat.addNat_one_subOne {x : PosRat} (h : PosRat.one < x) :
    PosRat.addNat 1 (PosRat.subOne x) = x := by
  refine Quotient.inductionOn x (fun a h => ?_) h
  change decide (a.num * 1 ≤ 1 * a.den) = false at h; rw [decide_eq_false_iff_not] at h
  have hlt : a.den < a.num := by omega
  apply Quotient.sound; change QPos.equiv (QPos.addNat 1 (QPos.subOne a)) a
  unfold QPos.equiv QPos.addNat QPos.subOne; rw [dif_pos hlt]
  have hadd : 1 * a.den + (a.num - a.den) = a.num := by omega
  dsimp only; rw [hadd]

theorem PosRat.one_lt_addNat_one (r : PosRat) : PosRat.one < PosRat.addNat 1 r := by
  refine Quotient.inductionOn r fun a => ?_
  change decide ((1 * a.den + a.num) * 1 ≤ 1 * a.den) = false
  rw [decide_eq_false_iff_not]; have := a.hnum; omega

theorem PosRat.le_addNat (k : Nat) (x : PosRat) : x ≤ PosRat.addNat k x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ (k * a.den + a.num) * a.den) = true
  rw [decide_eq_true_iff, Nat.add_mul]; omega

theorem PosRat.addNat_le_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x ≤ PosRat.addNat k y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide ((k * a.den + a.num) * b.den ≤ (k * b.den + b.num) * a.den) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.add_mul, Nat.add_mul]
  have h1 : k * a.den * b.den = k * b.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]; exact Nat.add_le_add_iff_left

theorem PosRat.addNat_lt_addNat (k : Nat) {x y : PosRat} :
    PosRat.addNat k x < PosRat.addNat k y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]

theorem PosRat.addNat_one_inj {x y : PosRat} (h : PosRat.addNat 1 x = PosRat.addNat 1 y) : x = y := by
  have := congrArg PosRat.subOne h
  rwa [PosRat.subOne_addNat_one, PosRat.subOne_addNat_one] at this

theorem PosRat.subOne_le_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) :
    PosRat.subOne x ≤ PosRat.subOne y ↔ x ≤ y := by
  rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne hx, PosRat.addNat_one_subOne hy]

theorem PosRat.subOne_lt_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) :
    PosRat.subOne x < PosRat.subOne y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.subOne_le_subOne hy hx]

theorem PosRat.half_double (x : PosRat) : PosRat.half (PosRat.double x) = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply Quotient.sound; change (2 * a.num) * a.den = a.num * (2 * a.den)
  rw [Nat.mul_assoc, Nat.mul_left_comm]

theorem PosRat.double_half (x : PosRat) : PosRat.double (PosRat.half x) = x := by
  refine Quotient.inductionOn x fun a => ?_
  apply Quotient.sound; change (2 * a.num) * a.den = a.num * (2 * a.den)
  rw [Nat.mul_assoc, Nat.mul_left_comm]

theorem PosRat.double_le_double {x y : PosRat} : PosRat.double x ≤ PosRat.double y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide ((2 * a.num) * b.den ≤ (2 * b.num) * a.den) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.mul_assoc, Nat.mul_assoc]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (by decide), Nat.mul_le_mul_left 2⟩

theorem PosRat.half_le_half {x y : PosRat} : PosRat.half x ≤ PosRat.half y ↔ x ≤ y := by
  rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_half]

theorem PosRat.half_lt_half {x y : PosRat} : PosRat.half x < PosRat.half y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.half_le_half]

theorem PosRat.double_lt_double {x y : PosRat} : PosRat.double x < PosRat.double y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.double_le_double]

theorem PosRat.le_double (x : PosRat) : x ≤ PosRat.double x := by
  refine Quotient.inductionOn x fun a => ?_
  change decide (a.num * a.den ≤ 2 * a.num * a.den) = true
  rw [decide_eq_true_iff, Nat.mul_assoc]; omega

theorem PosRat.half_le_self (x : PosRat) : PosRat.half x ≤ x := by
  have h := PosRat.le_double (PosRat.half x); rwa [PosRat.double_half] at h

theorem PosRat.half_two : PosRat.half PosRat.two = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.half_one : PosRat.half PosRat.one = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.half_halfOne : PosRat.half PosRat.halfOne = PosRat.quarter := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_halfOne : PosRat.double PosRat.halfOne = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_quarter : PosRat.double PosRat.quarter = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_two : PosRat.addNat 1 PosRat.two = PosRat.three := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_three : PosRat.addNat 1 PosRat.three = PosRat.four := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_halfOne : PosRat.addNat 1 PosRat.halfOne = PosRat.threeHalves := by apply Quotient.sound; change _ = _; decide
theorem PosRat.subOne_two : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by change decide (2 * 1 ≤ 1 * 1) = false; decide
theorem PosRat.two_lt_three : PosRat.two < PosRat.three := by change decide (3 * 1 ≤ 2 * 1) = false; decide
theorem PosRat.three_lt_four : PosRat.three < PosRat.four := by change decide (4 * 1 ≤ 3 * 1) = false; decide
theorem PosRat.halfOne_lt_one : PosRat.halfOne < PosRat.one := by change decide (1 * 2 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_le_one : PosRat.halfOne ≤ PosRat.one := PosRat.le_of_lt PosRat.halfOne_lt_one
theorem PosRat.quarter_lt_halfOne : PosRat.quarter < PosRat.halfOne := by change decide (1 * 4 ≤ 1 * 2) = false; decide
theorem PosRat.quarter_le_halfOne : PosRat.quarter ≤ PosRat.halfOne := PosRat.le_of_lt PosRat.quarter_lt_halfOne
theorem PosRat.halfOne_lt_threeQuarters : PosRat.halfOne < PosRat.threeQuarters := by change decide (3 * 2 ≤ 1 * 4) = false; decide
theorem PosRat.threeQuarters_lt_one : PosRat.threeQuarters < PosRat.one := by change decide (1 * 4 ≤ 3 * 1) = false; decide
theorem PosRat.threeQuarters_le_one : PosRat.threeQuarters ≤ PosRat.one := PosRat.le_of_lt PosRat.threeQuarters_lt_one
theorem PosRat.one_lt_threeHalves : PosRat.one < PosRat.threeHalves := by change decide (3 * 1 ≤ 1 * 2) = false; decide
theorem PosRat.threeHalves_lt_two : PosRat.threeHalves < PosRat.two := by change decide (2 * 2 ≤ 3 * 1) = false; decide

theorem PosRat.half_le_one_iff {x : PosRat} : PosRat.half x ≤ PosRat.one ↔ x ≤ PosRat.two := by
  rw [← PosRat.half_two, PosRat.half_le_half]

theorem PosRat.double_le_two_iff {x : PosRat} : PosRat.double x ≤ PosRat.two ↔ x ≤ PosRat.one := by
  rw [← PosRat.double_one, PosRat.double_le_double]

theorem PosRat.two_lt_addNat_one_of_one_lt {x : PosRat} (h : PosRat.one < x) :
    PosRat.two < PosRat.addNat 1 x := by
  rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr h

theorem PosRat.one_lt_double_of_halfOne_lt {t : PosRat} (h : PosRat.halfOne < t) :
    PosRat.one < PosRat.double t := by
  rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr h

theorem PosRat.halfOne_lt_mid_one (a : PosRat) : PosRat.halfOne < PosRat.mid a PosRat.one := by
  refine Quotient.inductionOn a fun q => ?_
  change decide ((q.num * 1 + 1 * q.den) * 2 ≤ 1 * (2 * (q.den * 1))) = false
  rw [decide_eq_false_iff_not]; have := q.hnum; omega

theorem PosRat.lt_subOne_double_of_mid_one_lt {a t : PosRat} (h : PosRat.mid a PosRat.one < t) :
    a < PosRat.subOne (PosRat.double t) := by
  have ht_half : PosRat.halfOne < t := PosRat.lt_trans (PosRat.halfOne_lt_mid_one a) h
  have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt ht_half
  rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1dt]
  have hmid_eq : PosRat.double (PosRat.mid a PosRat.one) = PosRat.addNat 1 a := by
    refine Quotient.inductionOn a fun q => ?_
    apply Quotient.sound
    change (2 * (q.num * 1 + 1 * q.den)) * q.den = (1 * q.den + q.num) * (2 * (q.den * 1))
    have h1 : q.num * 1 + 1 * q.den = 1 * q.den + q.num := by omega
    rw [h1, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm 2 ((1 * q.den + q.num) * q.den),
        Nat.mul_assoc, Nat.mul_comm q.den 2]
  rw [← hmid_eq]; exact PosRat.double_lt_double.mpr h

theorem PosRat.subOne_double_lt_self {t : PosRat} (h1 : PosRat.halfOne < t) (h2 : t < PosRat.one) :
    PosRat.subOne (PosRat.double t) < t := by
  have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt h1
  rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1dt]
  refine Quotient.inductionOn t (fun a h2 => ?_) h2
  change decide (1 * a.den ≤ a.num * 1) = false at h2; rw [decide_eq_false_iff_not] at h2
  change decide ((1 * a.den + a.num) * a.den ≤ (2 * a.num) * a.den) = false
  rw [decide_eq_false_iff_not]; intro hle
  have hle' := Nat.le_of_mul_le_mul_right hle a.hden; omega

def oneMinusInvPow2 (n : Nat) (hn : 1 ≤ n) : PosRat :=
  PosRat.mkQ (2 ^ n - 1) (2 ^ n)
    (by
      have h2 : 2 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
        simpa using this
      omega)
    (Nat.pow_pos (by decide))

theorem oneMinusInvPow2_congr {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a = b) :
    oneMinusInvPow2 a ha = oneMinusInvPow2 b hb := by subst h; rfl

theorem oneMinusInvPow2_one : oneMinusInvPow2 1 (by decide) = PosRat.halfOne := by
  apply Quotient.sound; change (2 ^ 1 - 1) * 2 = 1 * 2 ^ 1; decide

theorem oneMinusInvPow2_two : oneMinusInvPow2 2 (by decide) = PosRat.threeQuarters := by
  apply Quotient.sound; change (2 ^ 2 - 1) * 4 = 3 * 2 ^ 2; decide

theorem oneMinusInvPow2_lt_one (n : Nat) (hn : 1 ≤ n) : oneMinusInvPow2 n hn < PosRat.one := by
  change decide (1 * 2 ^ n ≤ (2 ^ n - 1) * 1) = false
  rw [decide_eq_false_iff_not]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide); omega

theorem double_oneMinusInvPow2_succ (n : Nat) (hn : 1 ≤ n) :
    PosRat.double (oneMinusInvPow2 (n + 1) (Nat.le_succ_of_le hn)) =
    PosRat.addNat 1 (oneMinusInvPow2 n hn) := by
  apply Quotient.sound
  change (2 * (2 ^ (n + 1) - 1)) * 2 ^ n = (1 * 2 ^ n + (2 ^ n - 1)) * 2 ^ (n + 1)
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  rw [hpow]
  have hL : 1 * 2 ^ n + (2 ^ n - 1) = 2 * 2 ^ n - 1 := by omega
  rw [hL, Nat.mul_comm 2 (2 * 2 ^ n - 1), Nat.mul_assoc]

/-- Constructive order-preserving bijection of `Q_{> 0}` (`Homeo_+(Q_+)`). -/
structure PosHomeo where
  fwd     : PosRat → PosRat
  bwd     : PosRat → PosRat
  fwd_bwd : ∀ x, fwd (bwd x) = x
  bwd_fwd : ∀ x, bwd (fwd x) = x
  mono    : ∀ {x y}, x ≤ y → fwd x ≤ fwd y

theorem PosHomeo.bwd_mono (f : PosHomeo) {x y : PosRat} (h : x ≤ y) : f.bwd x ≤ f.bwd y := by
  rcases PosRat.le_total (f.bwd x) (f.bwd y) with hle | hge
  · exact hle
  · have hfy : y ≤ x := by simpa [f.fwd_bwd] using f.mono hge
    rw [PosRat.le_antisymm h hfy]; exact PosRat.le_refl _

theorem PosHomeo.fwd_le_iff (f : PosHomeo) {x y : PosRat} : f.fwd x ≤ f.fwd y ↔ x ≤ y :=
  ⟨fun h => by simpa [f.bwd_fwd] using f.bwd_mono h, f.mono⟩

theorem PosHomeo.fwd_lt_iff (f : PosHomeo) {x y : PosRat} : f.fwd x < f.fwd y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, f.fwd_le_iff]

theorem PosHomeo.strictMono (f : PosHomeo) {x y : PosRat} (h : x < y) : f.fwd x < f.fwd y :=
  f.fwd_lt_iff.mpr h

theorem PosHomeo.bwd_strictMono (f : PosHomeo) {x y : PosRat} (h : x < y) : f.bwd x < f.bwd y := by
  rw [← f.fwd_lt_iff, f.fwd_bwd, f.fwd_bwd]; exact h

def PosHomeo.id : PosHomeo where
  fwd x := x
  bwd x := x
  fwd_bwd _ := rfl
  bwd_fwd _ := rfl
  mono h := h

def PosHomeo.inv (f : PosHomeo) : PosHomeo where
  fwd := f.bwd
  bwd := f.fwd
  fwd_bwd := f.bwd_fwd
  bwd_fwd := f.fwd_bwd
  mono h := f.bwd_mono h

/-- Left-to-right composition `(u · v)(t) = v(u(t))`. -/
def PosHomeo.comp (u v : PosHomeo) : PosHomeo where
  fwd x := v.fwd (u.fwd x)
  bwd x := u.bwd (v.bwd x)
  fwd_bwd x := by rw [u.fwd_bwd, v.fwd_bwd]
  bwd_fwd x := by rw [v.bwd_fwd, u.bwd_fwd]
  mono h := v.mono (u.mono h)

def PosHomeo.conj (v w : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp v.inv w) v

def genx : PosHomeo where
  fwd t := if t ≤ PosRat.one then PosRat.double t else PosRat.addNat 1 t
  bwd t := if t ≤ PosRat.two then PosRat.half t else PosRat.subOne t
  fwd_bwd t := by
    by_cases ht : t ≤ PosRat.two
    · have hhalf : PosRat.half t ≤ PosRat.one := PosRat.half_le_one_iff.mpr ht
      simp only [ht, ↓reduceIte, hhalf, PosRat.double_half]
    · have h2t : PosRat.two < t := PosRat.lt_iff_not_le.mpr ht
      have h1t : PosRat.one < t := PosRat.lt_trans PosRat.one_lt_two h2t
      have h1sub : PosRat.one < PosRat.subOne t := by
        rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one]; exact h2t
      have hnot : ¬ (PosRat.subOne t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp h1sub
      simp only [ht, ↓reduceIte, hnot, PosRat.addNat_one_subOne h1t]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · have hd2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr ht
      simp only [ht, ↓reduceIte, hd2, PosRat.half_double]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht
      have h2a : PosRat.two < PosRat.addNat 1 t := PosRat.two_lt_addNat_one_of_one_lt h1t
      have hnot : ¬ (PosRat.addNat 1 t ≤ PosRat.two) := PosRat.lt_iff_not_le.mp h2a
      simp only [ht, ↓reduceIte, hnot, PosRat.subOne_addNat_one]
  mono {a b} hab := by
    by_cases ha : a ≤ PosRat.one
    · by_cases hb : b ≤ PosRat.one
      · simp only [ha, hb, ↓reduceIte]; exact PosRat.double_le_double.mpr hab
      · simp only [ha, hb, ↓reduceIte]
        have h2a : PosRat.double a ≤ PosRat.two := PosRat.double_le_two_iff.mpr ha
        have h2b : PosRat.two ≤ PosRat.addNat 1 b :=
          PosRat.le_of_lt (PosRat.two_lt_addNat_one_of_one_lt (PosRat.lt_iff_not_le.mpr hb))
        exact PosRat.le_trans h2a h2b
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h)
      simp only [ha, hb, ↓reduceIte]; exact (PosRat.addNat_le_addNat 1).mpr hab

def genX : PosHomeo := genx.inv

def iterateHomeo (w : PosHomeo) : Nat → PosHomeo
  | 0 => PosHomeo.id
  | k + 1 => PosHomeo.comp (iterateHomeo w k) w

def liftHomeo (w : PosHomeo) : PosHomeo where
  fwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.fwd (PosRat.subOne t))
  bwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.bwd (PosRat.subOne t))
  fwd_bwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht
      have hnot : ¬ (PosRat.addNat 1 (w.bwd (PosRat.subOne t)) ≤ PosRat.one) :=
        PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
      simp only [ht, ↓reduceIte, hnot, PosRat.subOne_addNat_one, w.fwd_bwd, PosRat.addNat_one_subOne h1t]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht
      have hnot : ¬ (PosRat.addNat 1 (w.fwd (PosRat.subOne t)) ≤ PosRat.one) :=
        PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
      simp only [ht, ↓reduceIte, hnot, PosRat.subOne_addNat_one, w.bwd_fwd, PosRat.addNat_one_subOne h1t]
  mono {a b} hab := by
    by_cases ha : a ≤ PosRat.one
    · by_cases hb : b ≤ PosRat.one
      · simp only [ha, hb, ↓reduceIte]; exact hab
      · simp only [ha, hb, ↓reduceIte]
        exact PosRat.le_trans ha (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h)
      have h1a : PosRat.one < a := PosRat.lt_iff_not_le.mpr ha
      have h1b : PosRat.one < b := PosRat.lt_iff_not_le.mpr hb
      simp only [ha, hb, ↓reduceIte]
      exact (PosRat.addNat_le_addNat 1).mpr (w.mono ((PosRat.subOne_le_subOne h1a h1b).mpr hab))

def dOp (V : PosHomeo) : PosHomeo := PosHomeo.comp (PosHomeo.comp genx V) genX

def dOpIter : Nat → PosHomeo → PosHomeo
  | 0, V => V
  | k + 1, V => dOp (dOpIter k V)

def dupLamFan (wb w : PosHomeo) : PosHomeo :=
  PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))

def betaFreeBridge (w : PosHomeo) : PosHomeo :=
  PosHomeo.comp (liftHomeo w) genX

def nativeBetaBridge (w : PosHomeo) : PosHomeo :=
  if w.fwd PosRat.one ≤ PosRat.one then PosHomeo.comp genX w else betaFreeBridge w

def genFc : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (liftHomeo genx)) (iterateHomeo genX 2)

def genKII : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (iterateHomeo genx 2) (liftHomeo genX)) genX

def pr6UWire (dF : PosHomeo) : PosHomeo :=
  let H := PosHomeo.comp genX dF
  PosHomeo.comp
    (PosHomeo.comp (PosHomeo.comp H.inv genx) (liftHomeo (PosHomeo.comp H (iterateHomeo genx 2))))
    (iterateHomeo genX 3)

theorem genx_eval_le_one {t : PosRat} (ht : t ≤ PosRat.one) : genx.fwd t = PosRat.double t := by
  change (if t ≤ PosRat.one then _ else _) = _; simp [ht]

theorem genx_eval_ge_one {t : PosRat} (ht : PosRat.one ≤ t) : genx.fwd t = PosRat.addNat 1 t := by
  by_cases h1 : t ≤ PosRat.one
  · have heq : t = PosRat.one := PosRat.le_antisymm h1 ht
    subst heq; rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, PosRat.addNat_one_one]
  · change (if t ≤ PosRat.one then _ else _) = _; simp [h1]

theorem genX_eval_le_two {t : PosRat} (ht : t ≤ PosRat.two) : genX.fwd t = PosRat.half t := by
  change (if t ≤ PosRat.two then _ else _) = _; simp [ht]

theorem genX_eval_ge_two {t : PosRat} (ht : PosRat.two ≤ t) : genX.fwd t = PosRat.subOne t := by
  by_cases h2 : t ≤ PosRat.two
  · have heq : t = PosRat.two := PosRat.le_antisymm h2 ht
    subst heq; rw [genX_eval_le_two (PosRat.le_refl _), PosRat.half_two, PosRat.subOne_two]
  · change (if t ≤ PosRat.two then _ else _) = _; simp [h2]

theorem genX_eval_addNat_one {u : PosRat} (hu : PosRat.one ≤ u) :
    genX.fwd (PosRat.addNat 1 u) = u := by
  have h2 : PosRat.two ≤ PosRat.addNat 1 u := by
    rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr hu
  rw [genX_eval_ge_two h2, PosRat.subOne_addNat_one]

theorem liftHomeo_eval_le_one (w : PosHomeo) {t : PosRat} (ht : t ≤ PosRat.one) :
    (liftHomeo w).fwd t = t := by
  change (if t ≤ PosRat.one then _ else _) = _; simp [ht]

theorem liftHomeo_eval_gt_one (w : PosHomeo) {t : PosRat} (ht : PosRat.one < t) :
    (liftHomeo w).fwd t = PosRat.addNat 1 (w.fwd (PosRat.subOne t)) := by
  have hnot : ¬ (t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp ht
  change (if t ≤ PosRat.one then _ else _) = _; simp [hnot]

theorem liftHomeo_eval_addNat_one (w : PosHomeo) (u : PosRat) :
    (liftHomeo w).fwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.fwd u) := by
  rw [liftHomeo_eval_gt_one w (PosRat.one_lt_addNat_one u), PosRat.subOne_addNat_one]

theorem liftHomeo_bwd_addNat_one (w : PosHomeo) (u : PosRat) :
    (liftHomeo w).bwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.bwd u) := by
  have hnot : ¬ (PosRat.addNat 1 u ≤ PosRat.one) := PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one u)
  change (if PosRat.addNat 1 u ≤ PosRat.one then _ else _) = _
  simp only [hnot, ↓reduceIte, PosRat.subOne_addNat_one]

theorem genx_genX (t : PosRat) : genx.fwd (genX.fwd t) = t := genx.fwd_bwd t
theorem genX_genx (t : PosRat) : genX.fwd (genx.fwd t) = t := genx.bwd_fwd t

theorem genx_ge_id (t : PosRat) : t ≤ genx.fwd t := by
  by_cases h : t ≤ PosRat.one
  · rw [genx_eval_le_one h]; exact PosRat.le_double t
  · rw [genx_eval_ge_one (PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h))]; exact PosRat.le_addNat 1 t

theorem iterateHomeo_genx_addNat (k a : Nat) {t : PosRat} (ht : PosRat.one ≤ t) :
    (iterateHomeo genx k).fwd (PosRat.addNat a t) = PosRat.addNat (a + k) t := by
  induction k with
  | zero => simp [iterateHomeo, PosHomeo.id]
  | succ m ih =>
    change genx.fwd ((iterateHomeo genx m).fwd (PosRat.addNat a t)) = PosRat.addNat (a + (m + 1)) t
    rw [ih]
    have hge : PosRat.one ≤ PosRat.addNat (a + m) t := PosRat.le_trans ht (PosRat.le_addNat (a + m) t)
    rw [genx_eval_ge_one hge, PosRat.addNat_add]
    have heq : 1 + (a + m) = a + (m + 1) := by omega
    rw [heq]

def IsExpanding (w : PosHomeo) : Prop := ∀ t : PosRat, t ≤ w.fwd t
def FixesGeOne (w : PosHomeo) : Prop := ∀ t : PosRat, PosRat.one ≤ t → w.fwd t = t
def FixesGeHalf (w : PosHomeo) : Prop := ∀ t : PosRat, PosRat.halfOne ≤ t → w.fwd t = t

theorem isExpanding_id : IsExpanding PosHomeo.id := fun _ => PosRat.le_refl _
theorem isExpanding_genx : IsExpanding genx := genx_ge_id
theorem isExpanding_comp {u v : PosHomeo} (hu : IsExpanding u) (hv : IsExpanding v) :
    IsExpanding (PosHomeo.comp u v) := fun t => PosRat.le_trans (hu t) (hv (u.fwd t))
theorem isExpanding_iterate {w : PosHomeo} (hw : IsExpanding w) (k : Nat) :
    IsExpanding (iterateHomeo w k) := by
  induction k with | zero => exact isExpanding_id | succ _ ih => exact isExpanding_comp ih hw
theorem isExpanding_bwd_le {w : PosHomeo} (hw : IsExpanding w) (t : PosRat) : w.bwd t ≤ t := by
  have h := hw (w.bwd t); rwa [w.fwd_bwd] at h

/-- Exact canonical Thompson-`F` stack separation depth predicate for `x < 1`. -/
def HasExactDSepStack (x : PosRat) (d : Nat) : Prop :=
  1 ≤ d ∧ x < PosRat.one ∧
  (d = 1 ∨ ∀ h : 1 ≤ d - 1, oneMinusInvPow2 (d - 1) h < x) ∧
  ∀ h : 1 ≤ d, x ≤ oneMinusInvPow2 d h

theorem hasExactDSepStack_exists_of_le_oneMinusInvPow2 (dl : Nat) (hdl : 1 ≤ dl)
    (x : PosRat) (hx : x ≤ oneMinusInvPow2 dl hdl) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ dl ∧ HasExactDSepStack x d := by
  induction dl with
  | zero => exfalso; omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨1, by decide, by decide, by decide,
              PosRat.lt_of_le_of_lt hx (oneMinusInvPow2_lt_one 1 (by decide)), Or.inl rfl, fun _ => hx⟩
    · have hm1 : 1 ≤ m := by omega
      by_cases hle : x ≤ oneMinusInvPow2 m hm1
      · rcases ih hm1 hle with ⟨d, hd1, hdm, hds⟩
        exact ⟨d, hd1, Nat.le_succ_of_le hdm, hds⟩
      · have hgt : oneMinusInvPow2 m hm1 < x := PosRat.lt_iff_not_le.mpr hle
        refine ⟨m + 1, by omega, Nat.le_refl _, by omega,
                PosRat.lt_of_le_of_lt hx (oneMinusInvPow2_lt_one (m + 1) hdl), Or.inr ?_, fun _ => hx⟩
        intro hsub; rw [oneMinusInvPow2_congr hsub hm1 (by omega)]; exact hgt

inductive FanStep : Type
  | dupLam   (w : PosHomeo) : FanStep
  | dupCommN (w : PosHomeo) : FanStep
  | dupCommP (w : PosHomeo) : FanStep

def applyFanStep (f : PosHomeo) : FanStep → PosHomeo
  | .dupLam w   => dupLamFan f w
  | .dupCommN w => PosHomeo.comp f w.inv
  | .dupCommP w => PosHomeo.comp f w

def evalFanTower (base : PosHomeo) : List FanStep → PosHomeo
  | [] => base
  | s :: rest => applyFanStep (evalFanTower base rest) s

def dupLamCount : List FanStep → Nat
  | [] => 0
  | .dupLam _ :: rest => dupLamCount rest + 1
  | .dupCommN _ :: rest => dupLamCount rest
  | .dupCommP _ :: rest => dupLamCount rest

def HalfBarrierScreened : List FanStep → PosRat → Prop
  | [], _ => False
  | .dupCommN w :: rest, y => HalfBarrierScreened rest (w.fwd y)
  | .dupCommP w :: rest, y => HalfBarrierScreened rest (w.bwd y)
  | .dupLam w :: rest, y => y ≤ PosRat.one ∨ HalfBarrierScreened rest (w.fwd (PosRat.subOne y))

def barrierPt (fw : PosHomeo) (dl : Nat) : Option PosRat :=
  if h : 1 ≤ dl then some (fw.fwd (oneMinusInvPow2 dl h)) else none

theorem barrierPt_lt_fanPt (fw : PosHomeo) (dl : Nat) {b : PosRat}
    (hb : barrierPt fw dl = some b) : b < fw.fwd PosRat.one := by
  unfold barrierPt at hb
  by_cases h : 1 ≤ dl
  · rw [dif_pos h] at hb; cases hb; exact fw.strictMono (oneMinusInvPow2_lt_one dl h)
  · rw [dif_neg h] at hb; cases hb

theorem barrierPt_dupCommN (fw w : PosHomeo) (dl : Nat) :
    barrierPt (PosHomeo.comp fw w.inv) dl = (barrierPt fw dl).map w.bwd := by
  unfold barrierPt; by_cases h : 1 ≤ dl <;> simp [h, PosHomeo.comp, PosHomeo.inv]

theorem barrierPt_dupCommP (fw w : PosHomeo) (dl : Nat) :
    barrierPt (PosHomeo.comp fw w) dl = (barrierPt fw dl).map w.fwd := by
  unfold barrierPt; by_cases h : 1 ≤ dl <;> simp [h, PosHomeo.comp]

theorem barrierPt_dupLam_zero (fw w : PosHomeo) :
    barrierPt (dupLamFan fw w) 1 = some PosRat.one := by
  unfold barrierPt; rw [dif_pos (by decide)]; apply congrArg some
  change (liftHomeo (PosHomeo.comp fw w.inv)).fwd (genx.fwd (oneMinusInvPow2 1 (by decide))) = PosRat.one
  rw [oneMinusInvPow2_one, genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne,
      liftHomeo_eval_le_one _ (PosRat.le_refl _)]

theorem barrierPt_dupLam_succ (fw w : PosHomeo) (dl : Nat) (hdl : 1 ≤ dl) :
    barrierPt (dupLamFan fw w) (dl + 1) =
    some (PosRat.addNat 1 (w.bwd (fw.fwd (oneMinusInvPow2 dl hdl)))) := by
  unfold barrierPt; rw [dif_pos (Nat.le_succ_of_le hdl)]; apply congrArg some
  change (liftHomeo (PosHomeo.comp fw w.inv)).fwd
           (genx.fwd (oneMinusInvPow2 (dl + 1) (Nat.le_succ_of_le hdl))) = _
  rw [genx_eval_le_one (PosRat.le_of_lt (oneMinusInvPow2_lt_one (dl + 1) _)),
      double_oneMinusInvPow2_succ dl hdl, liftHomeo_eval_addNat_one]; rfl

theorem barrierPt_dupLam_ge_one (fw w : PosHomeo) (dl : Nat) :
    ∃ b : PosRat, barrierPt (dupLamFan fw w) (dl + 1) = some b ∧ PosRat.one ≤ b := by
  cases dl with
  | zero => exact ⟨PosRat.one, barrierPt_dupLam_zero fw w, PosRat.le_refl _⟩
  | succ m =>
    exact ⟨PosRat.addNat 1 (w.bwd (fw.fwd (oneMinusInvPow2 (m + 1) (by omega)))),
           barrierPt_dupLam_succ fw w (m + 1) (by omega),
           PosRat.le_of_lt (PosRat.one_lt_addNat_one _)⟩

theorem theorem_halfBarrierScreened_iff_le_barrierPt (base : PosHomeo) (steps : List FanStep) :
    ∀ y : PosRat,
      HalfBarrierScreened steps y ↔
      ∃ b : PosRat, barrierPt (evalFanTower base steps) (dupLamCount steps) = some b ∧ y ≤ b := by
  induction steps with
  | nil =>
    intro y; simp only [HalfBarrierScreened, dupLamCount, barrierPt]
    exact ⟨fun h => False.elim h, fun ⟨_, hb, _⟩ => by simp at hb⟩
  | cons st rest ih =>
    intro y
    cases st with
    | dupCommN w =>
      change HalfBarrierScreened rest (w.fwd y) ↔
             ∃ b, barrierPt (PosHomeo.comp (evalFanTower base rest) w.inv) (dupLamCount rest) = some b ∧ y ≤ b
      rw [ih (w.fwd y), barrierPt_dupCommN]
      constructor
      · rintro ⟨b, hb, hle⟩
        refine ⟨w.bwd b, by rw [hb]; rfl, ?_⟩
        have := w.bwd_mono hle; rwa [w.bwd_fwd] at this
      · rintro ⟨b', hb', hle⟩
        cases hb : barrierPt (evalFanTower base rest) (dupLamCount rest) with
        | none => rw [hb] at hb'; cases hb'
        | some b =>
          rw [hb] at hb'; cases hb'
          refine ⟨b, rfl, ?_⟩; have := w.mono hle; rwa [w.fwd_bwd] at this
    | dupCommP w =>
      change HalfBarrierScreened rest (w.bwd y) ↔
             ∃ b, barrierPt (PosHomeo.comp (evalFanTower base rest) w) (dupLamCount rest) = some b ∧ y ≤ b
      rw [ih (w.bwd y), barrierPt_dupCommP]
      constructor
      · rintro ⟨b, hb, hle⟩
        refine ⟨w.fwd b, by rw [hb]; rfl, ?_⟩
        have := w.mono hle; rwa [w.fwd_bwd] at this
      · rintro ⟨b', hb', hle⟩
        cases hb : barrierPt (evalFanTower base rest) (dupLamCount rest) with
        | none => rw [hb] at hb'; cases hb'
        | some b =>
          rw [hb] at hb'; cases hb'
          refine ⟨b, rfl, ?_⟩; have := w.bwd_mono hle; rwa [w.bwd_fwd] at this
    | dupLam w =>
      change (y ≤ PosRat.one ∨ HalfBarrierScreened rest (w.fwd (PosRat.subOne y))) ↔
             ∃ b, barrierPt (dupLamFan (evalFanTower base rest) w) (dupLamCount rest + 1) = some b ∧ y ≤ b
      cases hdl : dupLamCount rest with
      | zero =>
        rw [barrierPt_dupLam_zero]
        constructor
        · intro h
          rcases h with hy1 | hrest
          · exact ⟨PosRat.one, rfl, hy1⟩
          · rcases (ih _).mp hrest with ⟨b, hb, _⟩; rw [hdl] at hb; unfold barrierPt at hb; simp at hb
        · rintro ⟨b, hb, hle⟩; cases hb; exact Or.inl hle
      | succ m =>
        have hm1 : 1 ≤ m + 1 := by omega
        rw [barrierPt_dupLam_succ (evalFanTower base rest) w (m + 1) hm1]
        have hbrest : barrierPt (evalFanTower base rest) (dupLamCount rest) =
            some ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1)) := by
          rw [hdl]; unfold barrierPt; rw [dif_pos hm1]
        constructor
        · intro h
          refine ⟨PosRat.addNat 1 (w.bwd ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1))), rfl, ?_⟩
          rcases h with hy1 | hrest
          · exact PosRat.le_trans hy1 (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
          · rcases (ih _).mp hrest with ⟨b, hb, hle⟩
            rw [hbrest] at hb; cases hb
            by_cases hy1 : y ≤ PosRat.one
            · exact PosRat.le_trans hy1 (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
            · have h1y : PosRat.one < y := PosRat.lt_iff_not_le.mpr hy1
              have hsub : PosRat.subOne y ≤ w.bwd ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1)) := by
                have := w.bwd_mono hle; rwa [w.bwd_fwd] at this
              have hadd := (PosRat.addNat_le_addNat 1).mpr hsub
              rwa [PosRat.addNat_one_subOne h1y] at hadd
        · rintro ⟨b, hb, hle⟩; cases hb
          by_cases hy1 : y ≤ PosRat.one
          · exact Or.inl hy1
          · right; rw [ih]
            refine ⟨(evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1), hbrest, ?_⟩
            have h1y : PosRat.one < y := PosRat.lt_iff_not_le.mpr hy1
            have hsub : PosRat.subOne y ≤ w.bwd ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1)) := by
              rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1y]; exact hle
            have := w.mono hsub; rwa [w.fwd_bwd] at this

theorem theorem_barrierPt_implies_exact_dSep_le_dupLam (fw : PosHomeo) (dl : Nat)
    (y b : PosRat) (hb : barrierPt fw dl = some b) (hy : y ≤ b) :
    1 ≤ dl ∧ ∃ d : Nat, 1 ≤ d ∧ d ≤ dl ∧ HasExactDSepStack (fw.bwd y) d := by
  unfold barrierPt at hb
  by_cases h : 1 ≤ dl
  · rw [dif_pos h] at hb; cases hb
    have hle : fw.bwd y ≤ oneMinusInvPow2 dl h := by
      have hm := fw.bwd_mono hy; rwa [fw.bwd_fwd] at hm
    exact ⟨h, hasExactDSepStack_exists_of_le_oneMinusInvPow2 dl h (fw.bwd y) hle⟩
  · rw [dif_neg h] at hb; cases hb

/-! ### Part 1.2: Exact Active Fan-Interval Algebra `FanIntv` -/

/-- Exact open-closed active barrier interval `(lo, hi]` of a fan node:
    `lo = none` represents `(0, hi]` (when `dl = 0`), and `lo = some b` represents `(b, hi]`
    (when `dl >= 1` and `barrierPt = some b`). Constructive `DecidableEq` (ZERO `choice postulate`!). -/
structure FanIntv where
  lo : Option PosRat
  hi : PosRat
  deriving DecidableEq

def FanIntv.unit : FanIntv := ⟨none, PosRat.one⟩

def FanIntv.WF (I : FanIntv) : Prop :=
  ∀ b : PosRat, I.lo = some b → b < I.hi

def mapIntv (w : PosHomeo) (I : FanIntv) : FanIntv :=
  ⟨I.lo.map w.fwd, w.fwd I.hi⟩

def bwdIntv (w : PosHomeo) (I : FanIntv) : FanIntv :=
  mapIntv w.inv I

def shiftUpIntv (I : FanIntv) : FanIntv :=
  ⟨some (match I.lo with | none => PosRat.one | some b => PosRat.addNat 1 b),
   PosRat.addNat 1 I.hi⟩

def IntvDisjoint (I J : FanIntv) : Prop :=
  (∃ bJ : PosRat, J.lo = some bJ ∧ I.hi ≤ bJ) ∨
  (∃ bI : PosRat, I.lo = some bI ∧ J.hi ≤ bI)

def IntvGeOne (I : FanIntv) : Prop :=
  ∃ b : PosRat, I.lo = some b ∧ PosRat.one ≤ b

def IntvHiLeOne (I : FanIntv) : Prop :=
  I.hi ≤ PosRat.one

def isHiLeOneBool (I : FanIntv) : Bool := PosRat.leBool I.hi PosRat.one

def isGeOneBool (I : FanIntv) : Bool :=
  match I.lo with
  | none => false
  | some b => PosRat.leBool PosRat.one b

theorem isHiLeOneBool_iff (I : FanIntv) : isHiLeOneBool I = true ↔ IntvHiLeOne I := Iff.rfl

theorem isGeOneBool_iff (I : FanIntv) : isGeOneBool I = true ↔ IntvGeOne I := by
  unfold isGeOneBool IntvGeOne
  cases h : I.lo with
  | none => simp
  | some b =>
    constructor
    · intro hb; exact ⟨b, rfl, hb⟩
    · rintro ⟨b', hb', h1⟩; cases hb'; exact h1

theorem intv_hiLeOne_not_geOne {I : FanIntv} (hwf : I.WF) (hhi : IntvHiLeOne I) : ¬ IntvGeOne I := by
  rintro ⟨b, hlo, h1b⟩
  have hlt := hwf b hlo
  exact PosRat.lt_irrefl PosRat.one (PosRat.lt_of_le_of_lt h1b (PosRat.lt_of_lt_of_le hlt hhi))

theorem intvDisjoint_symm {I J : FanIntv} (h : IntvDisjoint I J) : IntvDisjoint J I :=
  h.elim Or.inr Or.inl

theorem intvDisjoint_irrefl {I : FanIntv} (hwf : I.WF) : ¬ IntvDisjoint I I := by
  rintro (⟨b, hlo, hle⟩ | ⟨b, hlo, hle⟩) <;>
    exact PosRat.lt_irrefl b (PosRat.lt_of_lt_of_le (hwf b hlo) hle)

theorem intvDisjoint_ne {I J : FanIntv} (hwf : I.WF) (h : IntvDisjoint I J) : I ≠ J :=
  fun heq => intvDisjoint_irrefl hwf (heq ▸ h)

theorem intvDisjoint_of_hiLeOne_geOne {I J : FanIntv} (hI : IntvHiLeOne I) (hJ : IntvGeOne J) :
    IntvDisjoint I J := by
  rcases hJ with ⟨b, hlo, h1b⟩
  exact Or.inl ⟨b, hlo, PosRat.le_trans hI h1b⟩

theorem mapIntv_id (I : FanIntv) : mapIntv PosHomeo.id I = I := by
  cases I with | mk lo hi => cases lo <;> rfl

theorem mapIntv_comp (u v : PosHomeo) (I : FanIntv) :
    mapIntv (PosHomeo.comp u v) I = mapIntv v (mapIntv u I) := by
  cases I with | mk lo hi => cases lo <;> rfl

theorem mapIntv_bwdIntv (w : PosHomeo) (I : FanIntv) : mapIntv w (bwdIntv w I) = I := by
  cases I with
  | mk lo hi =>
    cases lo with
    | none => simp [mapIntv, bwdIntv, PosHomeo.inv, w.fwd_bwd]
    | some b => simp [mapIntv, bwdIntv, PosHomeo.inv, w.fwd_bwd]

theorem bwdIntv_mapIntv (w : PosHomeo) (I : FanIntv) : bwdIntv w (mapIntv w I) = I := by
  cases I with
  | mk lo hi =>
    cases lo with
    | none => simp [mapIntv, bwdIntv, PosHomeo.inv, w.bwd_fwd]
    | some b => simp [mapIntv, bwdIntv, PosHomeo.inv, w.bwd_fwd]

theorem mapIntv_inj (w : PosHomeo) {I J : FanIntv} (h : mapIntv w I = mapIntv w J) : I = J := by
  have := congrArg (bwdIntv w) h; rwa [bwdIntv_mapIntv, bwdIntv_mapIntv] at this

theorem mapIntv_wf (w : PosHomeo) {I : FanIntv} (hwf : I.WF) : (mapIntv w I).WF := by
  intro b' hlo
  cases h : I.lo with
  | none => simp [mapIntv, h] at hlo
  | some b =>
    simp [mapIntv, h] at hlo; subst hlo
    exact w.strictMono (hwf b h)

theorem mapIntv_disjoint_iff (w : PosHomeo) (I J : FanIntv) :
    IntvDisjoint (mapIntv w I) (mapIntv w J) ↔ IntvDisjoint I J := by
  constructor
  · rintro (⟨bJ', hlo, hle⟩ | ⟨bI', hlo, hle⟩)
    · cases hJ : J.lo with
      | none => simp [mapIntv, hJ] at hlo
      | some bJ =>
        simp [mapIntv, hJ] at hlo; subst hlo
        exact Or.inl ⟨bJ, hJ, w.fwd_le_iff.mp hle⟩
    · cases hI : I.lo with
      | none => simp [mapIntv, hI] at hlo
      | some bI =>
        simp [mapIntv, hI] at hlo; subst hlo
        exact Or.inr ⟨bI, hI, w.fwd_le_iff.mp hle⟩
  · rintro (⟨bJ, hlo, hle⟩ | ⟨bI, hlo, hle⟩)
    · exact Or.inl ⟨w.fwd bJ, by simp [mapIntv, hlo], w.mono hle⟩
    · exact Or.inr ⟨w.fwd bI, by simp [mapIntv, hlo], w.mono hle⟩

theorem shiftUpIntv_wf {I : FanIntv} (hwf : I.WF) : (shiftUpIntv I).WF := by
  intro b hlo
  unfold shiftUpIntv at hlo ⊢; dsimp only at hlo ⊢
  cases h : I.lo with
  | none => rw [h] at hlo; cases hlo; exact PosRat.one_lt_addNat_one I.hi
  | some b0 => rw [h] at hlo; cases hlo; exact (PosRat.addNat_lt_addNat 1).mpr (hwf b0 h)

theorem shiftUpIntv_geOne (I : FanIntv) : IntvGeOne (shiftUpIntv I) := by
  unfold shiftUpIntv IntvGeOne; dsimp only
  cases I.lo with
  | none => exact ⟨PosRat.one, rfl, PosRat.le_refl _⟩
  | some b => exact ⟨PosRat.addNat 1 b, rfl, PosRat.le_of_lt (PosRat.one_lt_addNat_one b)⟩

theorem shiftUpIntv_inj {I J : FanIntv} (h : shiftUpIntv I = shiftUpIntv J) : I = J := by
  cases I with
  | mk loI hiI =>
    cases J with
    | mk loJ hiJ =>
      unfold shiftUpIntv at h; dsimp only at h
      have hhi : hiI = hiJ := PosRat.addNat_one_inj (congrArg FanIntv.hi h)
      have hlo_eq := congrArg FanIntv.lo h; dsimp only at hlo_eq
      cases loI with
      | none =>
        cases loJ with
        | none => subst hhi; rfl
        | some bJ =>
          injection hlo_eq with h1; dsimp only at h1
          exact False.elim (PosRat.lt_irrefl PosRat.one (h1 ▸ PosRat.one_lt_addNat_one bJ))
      | some bI =>
        cases loJ with
        | none =>
          injection hlo_eq with h1; dsimp only at h1
          exact False.elim (PosRat.lt_irrefl PosRat.one (h1.symm ▸ PosRat.one_lt_addNat_one bI))
        | some bJ =>
          injection hlo_eq with h1
          have hb := PosRat.addNat_one_inj h1
          subst hhi; subst hb; rfl

theorem shiftUpIntv_disjoint_iff (I J : FanIntv) :
    IntvDisjoint (shiftUpIntv I) (shiftUpIntv J) ↔ IntvDisjoint I J := by
  constructor
  · rintro (⟨bJ', hlo, hle⟩ | ⟨bI', hlo, hle⟩)
    · unfold shiftUpIntv at hlo hle; dsimp only at hlo hle
      cases hJ : J.lo with
      | none =>
        rw [hJ] at hlo; cases hlo
        exact False.elim (PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le (PosRat.one_lt_addNat_one I.hi) hle))
      | some bJ =>
        rw [hJ] at hlo; cases hlo
        exact Or.inl ⟨bJ, hJ, (PosRat.addNat_le_addNat 1).mp hle⟩
    · unfold shiftUpIntv at hlo hle; dsimp only at hlo hle
      cases hI : I.lo with
      | none =>
        rw [hI] at hlo; cases hlo
        exact False.elim (PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le (PosRat.one_lt_addNat_one J.hi) hle))
      | some bI =>
        rw [hI] at hlo; cases hlo
        exact Or.inr ⟨bI, hI, (PosRat.addNat_le_addNat 1).mp hle⟩
  · rintro (⟨bJ, hlo, hle⟩ | ⟨bI, hlo, hle⟩)
    · exact Or.inl ⟨PosRat.addNat 1 bJ, by simp [shiftUpIntv, hlo], (PosRat.addNat_le_addNat 1).mpr hle⟩
    · exact Or.inr ⟨PosRat.addNat 1 bI, by simp [shiftUpIntv, hlo], (PosRat.addNat_le_addNat 1).mpr hle⟩

/-- **UNIFIED `LN` INTERVAL FORMULA**: For ALL `dl : Nat` (`dl = 0` AND `dl >= 1`!),
    `dupLamFan fw w` maps `(barrierPt fw dl, fw(1)]` EXACTLY to `shiftUpIntv (bwdIntv w _)`! -/
theorem fanIntv_dupLamFan_eq_shiftUp (fw w : PosHomeo) (dl : Nat) :
    (⟨barrierPt (dupLamFan fw w) (dl + 1), (dupLamFan fw w).fwd PosRat.one⟩ : FanIntv) =
    shiftUpIntv (bwdIntv w ⟨barrierPt fw dl, fw.fwd PosRat.one⟩) := by
  have hhi : (dupLamFan fw w).fwd PosRat.one = PosRat.addNat 1 (w.bwd (fw.fwd PosRat.one)) := by
    change (liftHomeo (PosHomeo.comp fw w.inv)).fwd (genx.fwd PosRat.one) = _
    rw [genx_eval_ge_one (PosRat.le_refl _), liftHomeo_eval_addNat_one]; rfl
  cases dl with
  | zero =>
    have h0 : barrierPt fw 0 = none := by unfold barrierPt; simp
    rw [barrierPt_dupLam_zero, hhi, h0]; rfl
  | succ m =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hbp : barrierPt fw (m + 1) = some (fw.fwd (oneMinusInvPow2 (m + 1) hm1)) := by
      unfold barrierPt; rw [dif_pos hm1]
    rw [barrierPt_dupLam_succ fw w (m + 1) hm1, hhi, hbp]; rfl

theorem fanIntv_dupCommP_eq_mapIntv (fw w : PosHomeo) (dl : Nat) :
    (⟨barrierPt (PosHomeo.comp fw w) dl, (PosHomeo.comp fw w).fwd PosRat.one⟩ : FanIntv) =
    mapIntv w ⟨barrierPt fw dl, fw.fwd PosRat.one⟩ := by
  rw [barrierPt_dupCommP]; rfl

theorem fanIntv_dupCommN_eq_bwdIntv (fw w : PosHomeo) (dl : Nat) :
    (⟨barrierPt (PosHomeo.comp fw w.inv) dl, (PosHomeo.comp fw w.inv).fwd PosRat.one⟩ : FanIntv) =
    bwdIntv w ⟨barrierPt fw dl, fw.fwd PosRat.one⟩ := by
  rw [barrierPt_dupCommN]; rfl


/-! ============================================================================
    SECTION 2: Concrete S8S10 `OpNet` Machine (ALL 9/9 Core Rules), Exact Unified
               Bridge Laws, & `beta` Wire-Floor Preservation (`Attacking obsNet2`!)
    ============================================================================ -/

inductive UTLC where
  | var (idx : Nat)
  | lam (body : UTLC)
  | app (fn arg : UTLC)
  deriving DecidableEq, Repr

def UTLC.ClosedAt (k : Nat) : UTLC → Prop
  | .var i => i < k
  | .lam b => b.ClosedAt (k + 1)
  | .app f a => f.ClosedAt k ∧ a.ClosedAt k

structure ClosedTerm where
  term   : UTLC
  closed : term.ClosedAt 0

inductive PosTag where | lam | lapp | nfrcPos | eraPos | dupPos deriving DecidableEq, Repr
inductive NegTag where | app | frc | nfrcNeg | eraNeg | dupNeg deriving DecidableEq, Repr
inductive NodeTag where | posTag (t : PosTag) | negTag (t : NegTag) deriving DecidableEq, Repr

def isFanTag (tg : NodeTag) : Prop := tg = .posTag .dupPos ∨ tg = .negTag .dupNeg

inductive PortSlot where | p0 | p1 | p2 deriving DecidableEq, Repr

inductive PortEndpoint where
  | root
  | node (nid : Nat) (slot : PortSlot)
  | sock (sid : Nat)
  deriving DecidableEq, Repr

structure OpNode where
  id      : Nat
  tag     : NodeTag
  origin  : Nat
  fanWire : PosHomeo
  baseJ   : Nat
  tower   : List FanStep

def OpNode.fanPt (nd : OpNode) : PosRat := nd.fanWire.fwd PosRat.one
def OpNode.dl (nd : OpNode) : Nat := dupLamCount nd.tower
def OpNode.betaPt (nd : OpNode) : Option PosRat := barrierPt nd.fanWire nd.dl
def OpNode.fanIntv (nd : OpNode) : FanIntv := ⟨nd.betaPt, nd.fanPt⟩

theorem OpNode.fanIntv_wf (nd : OpNode) : nd.fanIntv.WF :=
  fun _ hb => barrierPt_lt_fanPt nd.fanWire nd.dl hb

structure OpWire where
  src    : PortEndpoint
  dst    : PortEndpoint
  weight : PosHomeo

structure OpNet where
  nodes      : List OpNode
  wires      : List OpWire
  nextId     : Nat
  nextOrigin : Nat
  eventClock : Nat

def findOpNode (nodes : List OpNode) (nid : Nat) : Option OpNode :=
  nodes.find? (fun nd => nd.id == nid)

def pnQueryWire (u v : OpNode) (em : OpWire) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp u.fanWire em.weight) v.fanWire.inv

inductive OpPlug where | port (ep : PortEndpoint) | var (dbIdx : Nat)

structure OpCompileState where
  nodes      : List OpNode
  wires      : List OpWire
  nextId     : Nat
  nextOrigin : Nat

def OpCompileState.addNode (st : OpCompileState) (tag : NodeTag) (orig : Nat) :
    OpCompileState × Nat :=
  let nid := st.nextId
  let nd : OpNode := ⟨nid, tag, orig, PosHomeo.id, 0, []⟩
  (⟨nd :: st.nodes, st.wires, nid + 1,
    if orig = 0 then st.nextOrigin else max st.nextOrigin (orig + 1)⟩, nid)

def OpCompileState.addWire (st : OpCompileState) (src dst : PortEndpoint) (w : PosHomeo) :
    OpCompileState :=
  { st with wires := ⟨src, dst, w⟩ :: st.wires }

def wireVarUsesOp (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    (st : OpCompileState) : OpCompileState :=
  match uses with
  | [] =>
    let (st1, eid) := st.addNode (.negTag .eraNeg) 0
    st1.addWire srcEp (.node eid .p0) PosHomeo.id
  | [(ep, k)] =>
    st.addWire srcEp ep (iterateHomeo genx k)
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin
    let (st1, dupId) := st.addNode (.negTag .dupNeg) orig
    let st2 := st1.addWire srcEp (.node dupId .p0) PosHomeo.id
    let st3 := st2.addWire (.node dupId .p1) ep1 (iterateHomeo genx k1)
    wireVarUsesOp (.node dupId .p2) rest st3

def compileOpRec (t : UTLC) (st : OpCompileState) :
    OpPlug × List (Nat × PortEndpoint × Nat) × OpCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0
    let (bodyPlug, bodyEnv, st2) := compileOpRec body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep => (bodyEnv, st2.addWire ep (.node lid .p2) PosHomeo.id)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let freeEnv := envWithBody.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    let st4 := wireVarUsesOp (.node lid .p1) boundUses st3
    (.port (.node lid .p0), freeEnv, st4)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0
    let (fnPlug, fnEnv, st2) := compileOpRec fn st1
    let (argPlug, argEnv, st3) := compileOpRec arg st2
    let (env1, st4) := match fnPlug with
      | .port ep => (fnEnv, st3.addWire ep (.node aid .p0) PosHomeo.id)
      | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with
      | .port ep => (argEnv, st4.addWire ep (.node aid .p1) PosHomeo.id)
      | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2), env1 ++ env2, st5)

def translateOpNet (ct : ClosedTerm) : OpNet :=
  let st0 : OpCompileState := ⟨[], [], 0, 1⟩
  let res := compileOpRec ct.term st0
  let stFinal := match res.1 with
    | .port ep => res.2.2.addWire ep .root PosHomeo.id
    | .var _ => res.2.2
  ⟨stFinal.nodes, stFinal.wires, stFinal.nextId, stFinal.nextOrigin, 0⟩

inductive PNKind where | ann | comm deriving DecidableEq, Repr

def removeOpNodes (uid vid : Nat) (ns : List OpNode) : List OpNode :=
  ns.filter fun nd => nd.id != uid && nd.id != vid

def removeMainOpWire (uid vid : Nat) (ws : List OpWire) : List OpWire :=
  ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)

def remapOpWires (f : PortEndpoint → PortEndpoint) (ws : List OpWire) : List OpWire :=
  ws.map fun e => ⟨f e.src, f e.dst, e.weight⟩

def detachAux4 (uid vid : Nat) (ep : PortEndpoint) : PortEndpoint :=
  if ep == .node uid .p1 then .sock 0
  else if ep == .node uid .p2 then .sock 1
  else if ep == .node vid .p1 then .sock 2
  else if ep == .node vid .p2 then .sock 3
  else ep

def contractOneSocketOp (sid : Nat) (ws : List OpWire) : List OpWire :=
  let s := PortEndpoint.sock sid
  let inc := ws.find? fun e => e.dst == s
  let out := ws.find? fun e => e.src == s
  let rest := ws.filter fun e => e.src != s && e.dst != s
  match inc, out with
  | some e1, some e2 =>
    if e1.src == s || e2.dst == s then rest
    else ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ :: rest
  | _, _ => rest

def contractSockets4Op (ws : List OpWire) : List OpWire :=
  contractOneSocketOp 3 (contractOneSocketOp 2 (contractOneSocketOp 1 (contractOneSocketOp 0 ws)))

def stepOpStage1 (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) :
    OpNet × Option PNKind :=
  match findOpNode net.nodes uid, findOpNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeOpNodes uid vid net.nodes
    let baseWires := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    let w := em.weight
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg =>
      (⟨baseNodes, baseWires, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .app =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ ::
                ⟨e2, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: baseNodes
      let ws := ⟨.sock 2, .node e1 .p0, PosHomeo.id⟩ :: ⟨.node e2 .p0, .sock 3, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ ::
                ⟨e2, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node e2 .p0, .sock 3, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ ::
                ⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ ::
                ⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: baseNodes
      let ws := ⟨.sock 0, .node e1 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .app =>
      let B := bridgeOf net.eventClock w
      let ws := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires
      (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .dupNeg =>
      if w.fwd u.fanPt = v.fanPt then
        let ws := ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires
        (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .ann)
      else
        let wN := PosHomeo.comp v.fanWire w.inv
        let wP := PosHomeo.comp u.fanWire w
        let tN := FanStep.dupCommN w :: v.tower
        let tP := FanStep.dupCommP w :: u.tower
        let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
        let ns :=
          ⟨cn0, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ::
          ⟨cn1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ::
          ⟨cp0, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ ::
          ⟨cp1, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ :: baseNodes
        let ws :=
          ⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩ ::
          ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩ ::
          ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ ::
          ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ :: baseWires
        (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .comm)
    | .posTag .dupPos, .negTag .app =>
      let wNew := PosHomeo.comp u.fanWire w
      let tNew := FanStep.dupCommP w :: u.tower
      let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
      let ns :=
        ⟨a0, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
        ⟨a1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
        ⟨fN, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ ::
        ⟨fP, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩ :: baseNodes
      let ws :=
        ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ ::
        ⟨.sock 2, .node fN .p0, PosHomeo.id⟩ :: ⟨.node fP .p0, .sock 3, PosHomeo.id⟩ ::
        ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩ :: ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩ ::
        ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩ :: ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .dupNeg =>
      let wNew := dupLamFan v.fanWire w
      let tNew := FanStep.dupLam w :: v.tower
      let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
      let ns :=
        ⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
        ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ ::
        ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ :: baseNodes
      let ws :=
        ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ ::
        ⟨.node fP .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node fN .p0, PosHomeo.id⟩ ::
        ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ :: ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ ::
        ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ :: ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none)
    | _, _ => (net, none)
  | _, _, _ => (net, none)

def stepOpNet (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) :
    OpNet × Option PNKind :=
  let (st1, pn) := stepOpStage1 bridgeOf net uid vid
  ({ st1 with wires := contractSockets4Op st1.wires }, pn)

def runOpSched (bridgeOf : Nat → PosHomeo → PosHomeo) :
    OpNet → List (Nat × Nat) → OpNet × List (Option PNKind)
  | net, [] => (net, [])
  | net, (uid, vid) :: rest =>
    let (net1, pn) := stepOpNet bridgeOf net uid vid
    let (netF, pns) := runOpSched bridgeOf net1 rest
    (netF, pn :: pns)

structure OpNetFreshWF (net : OpNet) : Prop where
  idLt   : ∀ nd ∈ net.nodes, nd.id < net.nextId
  nodup  : ∀ u ∈ net.nodes, ∀ v ∈ net.nodes, u.id = v.id → u = v
  noSock : ∀ e ∈ net.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt : ∀ e ∈ net.wires,
    (∀ id sl, e.src = .node id sl → id < net.nextId) ∧
    (∀ id sl, e.dst = .node id sl → id < net.nextId)

def FanTowerConsistent (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, isFanTag nd.tag →
    ∀ t : PosRat, nd.fanWire.fwd t = (evalFanTower (iterateHomeo genx nd.baseJ) nd.tower).fwd t

def PosFanHasDupLam (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, nd.tag = .posTag .dupPos → 1 ≤ nd.dl

def FanIntervalDisjoint (u v : OpNode) (em : OpWire) : Prop :=
  em.weight.fwd u.fanPt = v.fanPt ∨
  (∃ bv : PosRat, v.betaPt = some bv ∧ em.weight.fwd u.fanPt ≤ bv) ∨
  (∃ bu : PosRat, u.betaPt = some bu ∧ v.fanPt ≤ em.weight.fwd bu)

theorem fanIntervalDisjoint_of_intvDisjOrEq {u v : OpNode} {em : OpWire}
    (h : mapIntv em.weight u.fanIntv = v.fanIntv ∨ IntvDisjoint (mapIntv em.weight u.fanIntv) v.fanIntv) :
    FanIntervalDisjoint u v em := by
  rcases h with heq | hdisj
  · left; exact congrArg FanIntv.hi heq
  · rcases hdisj with ⟨bv, hlo, hle⟩ | ⟨bu', hlo, hle⟩
    · exact Or.inr (Or.inl ⟨bv, hlo, hle⟩)
    · cases hbu : u.betaPt with
      | none => simp [mapIntv, OpNode.fanIntv, hbu] at hlo
      | some bu =>
        simp [mapIntv, OpNode.fanIntv, hbu] at hlo; subst hlo
        exact Or.inr (Or.inr ⟨bu, hbu, hle⟩)

def IsNonBetaStep (net : OpNet) (uid vid : Nat) : Prop :=
  ∀ u v : OpNode, findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
    ¬ (u.tag = .posTag .lam ∧ v.tag = .negTag .app)

def IsNonBetaTrace (bridgeOf : Nat → PosHomeo → PosHomeo) : OpNet → List (Nat × Nat) → Prop
  | _, [] => True
  | net, (uid, vid) :: rest =>
    IsNonBetaStep net uid vid ∧ IsNonBetaTrace bridgeOf (stepOpNet bridgeOf net uid vid).1 rest

/-! ### Part 2.1: Generic Transitive Socket-Contraction Combinator -/

private theorem mem_of_find?_eq_some {α : Type} {l : List α} {p : α → Bool} {a : α}
    (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
    simp only [List.find?] at h
    cases hpx : p x with
    | true => rw [hpx] at h; cases h; exact ⟨List.mem_cons_self .., hpx⟩
    | false =>
      rw [hpx] at h; obtain ⟨hm, hp⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, hp⟩

theorem contractOneSocketOp_rel (sid : Nat) (ws : List OpWire)
    (R : PortEndpoint → PortEndpoint → PosHomeo → Prop)
    (htrans : ∀ a c w1 w2, R a (.sock sid) w1 → R (.sock sid) c w2 → R a c (PosHomeo.comp w1 w2))
    (hws : ∀ e ∈ ws, R e.src e.dst e.weight) :
    ∀ e ∈ contractOneSocketOp sid ws, R e.src e.dst e.weight := by
  unfold contractOneSocketOp; dsimp only
  cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none => intro e he; exact hws e (List.mem_filter.mp he).1
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none => intro e he; exact hws e (List.mem_filter.mp he).1
    | some e2 =>
      dsimp only
      by_cases hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true
      · rw [if_pos hloop]; intro e he; exact hws e (List.mem_filter.mp he).1
      · rw [if_neg hloop]; intro e he
        rcases List.mem_cons.mp he with rfl | hrest
        · obtain ⟨h1m, h1b⟩ := mem_of_find?_eq_some hinc
          obtain ⟨h2m, h2b⟩ := mem_of_find?_eq_some hout
          have h1d : e1.dst = .sock sid := beq_iff_eq.mp h1b
          have h2s : e2.src = .sock sid := beq_iff_eq.mp h2b
          exact htrans e1.src e2.dst e1.weight e2.weight (h1d ▸ hws e1 h1m) (h2s ▸ hws e2 h2m)
        · exact hws e (List.mem_filter.mp hrest).1

theorem contractSockets4Op_rel (ws : List OpWire)
    (R : PortEndpoint → PortEndpoint → PosHomeo → Prop)
    (htrans : ∀ s a c w1 w2, R a (.sock s) w1 → R (.sock s) c w2 → R a c (PosHomeo.comp w1 w2))
    (hws : ∀ e ∈ ws, R e.src e.dst e.weight) :
    ∀ e ∈ contractSockets4Op ws, R e.src e.dst e.weight :=
  contractOneSocketOp_rel 3 _ R (htrans 3)
    (contractOneSocketOp_rel 2 _ R (htrans 2)
      (contractOneSocketOp_rel 1 _ R (htrans 1)
        (contractOneSocketOp_rel 0 _ R (htrans 0) hws)))

private theorem contractOneSocketOp_no_sid (sid : Nat) (ws : List OpWire) :
    ∀ e ∈ contractOneSocketOp sid ws, e.src ≠ .sock sid ∧ e.dst ≠ .sock sid := by
  unfold contractOneSocketOp; dsimp only
  cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none =>
    intro e he; have hf := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none =>
      intro e he; have hf := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    | some e2 =>
      dsimp only
      by_cases hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true
      · rw [if_pos hloop]; intro e he; have hf := (List.mem_filter.mp he).2
        simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      · rw [if_neg hloop]; intro e he
        rcases List.mem_cons.mp he with rfl | hrest
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hloop; exact hloop
        · have hf := (List.mem_filter.mp hrest).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf

private theorem contractSockets4Op_noSock (ws : List OpWire)
    (hge4 : ∀ e ∈ ws, ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) :
    ∀ e ∈ contractSockets4Op ws, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k := by
  intro e he k
  have hkeep : ∀ (s : Nat) (ws' : List OpWire) (P : PortEndpoint → Prop),
      (∀ w ∈ ws', P w.src ∧ P w.dst) → ∀ w ∈ contractOneSocketOp s ws', P w.src ∧ P w.dst :=
    fun s ws' P h => contractOneSocketOp_rel s ws' (fun a b _ => P a ∧ P b) (fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) h
  by_cases h3 : k = 3
  · subst h3; exact contractOneSocketOp_no_sid 3 _ e he
  · by_cases h2 : k = 2
    · subst h2; exact hkeep 3 _ (· ≠ .sock 2) (contractOneSocketOp_no_sid 2 _) e he
    · by_cases h1 : k = 1
      · subst h1; exact hkeep 3 _ (· ≠ .sock 1) (hkeep 2 _ (· ≠ .sock 1) (contractOneSocketOp_no_sid 1 _)) e he
      · by_cases h0 : k = 0
        · subst h0; exact hkeep 3 _ (· ≠ .sock 0) (hkeep 2 _ (· ≠ .sock 0) (hkeep 1 _ (· ≠ .sock 0) (contractOneSocketOp_no_sid 0 _))) e he
        · have hk4 : 4 ≤ k := by omega
          exact contractSockets4Op_rel ws (fun a b _ => a ≠ .sock k ∧ b ≠ .sock k)
            (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) (fun w hw => hge4 w hw k hk4) e he

private theorem contractSockets4Op_wireLt (ws : List OpWire) (bound : Nat)
    (hws : ∀ e ∈ ws, (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound)) :
    ∀ e ∈ contractSockets4Op ws,
      (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound) :=
  contractSockets4Op_rel ws
    (fun a b _ => (∀ id sl, a = .node id sl → id < bound) ∧ (∀ id sl, b = .node id sl → id < bound))
    (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) hws

/-! ### Part 2.2: Exact Unified Bridge Laws (BOTH `betaFreeBridge` AND `nativeBetaBridge`!) -/

/-- Exact bridge contract satisfied by BOTH `betaFreeBridge` and `nativeBetaBridge`:
    `∀ t ≥ 1, B.bwd t = 1 + w.bwd t`! -/
def BridgeExactShift (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop :=
  ∀ (k : Nat) (w : PosHomeo) (t : PosRat), PosRat.one ≤ t →
    (bridgeOf k w).bwd t = PosRat.addNat 1 (w.bwd t)

/-- **SECTION 2 HEADLINE 1 (`theorem_both_bridges_exact_bwd_and_shift_laws`)**:
    UNIVERSAL UNIFIED BRIDGE IDENTITY FOR BOTH `betaFreeBridge` AND `nativeBetaBridge`!
    For EVERY `w : PosHomeo` and BOTH bridges `B ∈ {betaFreeBridge w, nativeBetaBridge w}`:
      1. `∀ t ≥ 1, B.bwd t = 1 + w.bwd t` (EXACT inverse shift on `[1, infty)`);
      2. `∀ t ≥ 1, 1 < B.bwd t` (argument-to-binder bridge `B^-1` maps `[1, infty)` strictly above `1`);
      3. `∀ s ≥ w.bwd 1, B.fwd (1 + s) = w.fwd s` (EXACT forward shift above `1 + w^-1(1)`);
      4. `∀ y ≥ 1 + w.bwd 1, 1 ≤ B.fwd y` (explaining why `w(beta(P)) >= 1` survives `beta` even when `w(1) < 1`!);
      5. `∀ I : FanIntv, IntvGeOne I → bwdIntv B I = shiftUpIntv (bwdIntv w I)`;
      6. `∀ I : FanIntv, (∃ b, I.lo = some b ∧ w.bwd 1 ≤ b) → mapIntv B (shiftUpIntv I) = mapIntv w I`! -/
theorem betaFreeBridge_exactShift : BridgeExactShift (fun _ => betaFreeBridge) := by
  intro _ w t ht
  change (liftHomeo w).bwd (genx.fwd t) = PosRat.addNat 1 (w.bwd t)
  rw [genx_eval_ge_one ht, liftHomeo_bwd_addNat_one]

theorem nativeBetaBridge_exactShift : BridgeExactShift (fun _ => nativeBetaBridge) := by
  intro k w t ht
  dsimp only; unfold nativeBetaBridge
  by_cases hw : w.fwd PosRat.one ≤ PosRat.one
  · rw [if_pos hw]
    change genx.fwd (w.bwd t) = PosRat.addNat 1 (w.bwd t)
    have h1w : PosRat.one ≤ w.bwd t := by
      have hm := w.bwd_mono (PosRat.le_trans hw ht); rwa [w.bwd_fwd] at hm
    exact genx_eval_ge_one h1w
  · rw [if_neg hw]
    exact betaFreeBridge_exactShift k w t ht

theorem theorem_both_bridges_exact_bwd_and_shift_laws
    (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf)
    (k : Nat) (w : PosHomeo) :
    let B := bridgeOf k w
    (∀ t : PosRat, PosRat.one ≤ t → B.bwd t = PosRat.addNat 1 (w.bwd t)) ∧
    (∀ t : PosRat, PosRat.one ≤ t → PosRat.one < B.bwd t) ∧
    (∀ s : PosRat, w.bwd PosRat.one ≤ s → B.fwd (PosRat.addNat 1 s) = w.fwd s) ∧
    (∀ y : PosRat, PosRat.addNat 1 (w.bwd PosRat.one) ≤ y → PosRat.one ≤ B.fwd y) ∧
    (∀ I : FanIntv, I.WF → IntvGeOne I → bwdIntv B I = shiftUpIntv (bwdIntv w I)) ∧
    (∀ I : FanIntv, I.WF → (∃ b, I.lo = some b ∧ w.bwd PosRat.one ≤ b) →
      mapIntv B (shiftUpIntv I) = mapIntv w I) := by
  intro B
  have h1 : ∀ t : PosRat, PosRat.one ≤ t → B.bwd t = PosRat.addNat 1 (w.bwd t) := hBr k w
  have h2 : ∀ t : PosRat, PosRat.one ≤ t → PosRat.one < B.bwd t := fun t ht => by
    rw [h1 t ht]; exact PosRat.one_lt_addNat_one _
  have h3 : ∀ s : PosRat, w.bwd PosRat.one ≤ s → B.fwd (PosRat.addNat 1 s) = w.fwd s := fun s hs => by
    have hwge : PosRat.one ≤ w.fwd s := by have hm := w.mono hs; rwa [w.fwd_bwd] at hm
    have hb := h1 (w.fwd s) hwge
    rw [w.bwd_fwd] at hb
    rw [← hb, B.fwd_bwd]
  have h4 : ∀ y : PosRat, PosRat.addNat 1 (w.bwd PosRat.one) ≤ y → PosRat.one ≤ B.fwd y := fun y hy => by
    have hlow : B.fwd (PosRat.addNat 1 (w.bwd PosRat.one)) = PosRat.one := by
      rw [h3 (w.bwd PosRat.one) (PosRat.le_refl _), w.fwd_bwd]
    rw [← hlow]; exact B.mono hy
  have h5 : ∀ I : FanIntv, I.WF → IntvGeOne I → bwdIntv B I = shiftUpIntv (bwdIntv w I) := by
    intro I hwf ⟨b, hlo, h1b⟩
    cases I with
    | mk loI hiI =>
      dsimp only at hlo; subst hlo
      have h1hi : PosRat.one ≤ hiI := PosRat.le_of_lt (PosRat.lt_of_le_of_lt h1b (hwf b rfl))
      simp only [bwdIntv, mapIntv, shiftUpIntv, PosHomeo.inv, Option.map]
      rw [h1 b h1b, h1 hiI h1hi]
  have h6 : ∀ I : FanIntv, I.WF → (∃ b, I.lo = some b ∧ w.bwd PosRat.one ≤ b) →
      mapIntv B (shiftUpIntv I) = mapIntv w I := by
    intro I hwf ⟨b, hlo, hwb⟩
    cases I with
    | mk loI hiI =>
      dsimp only at hlo; subst hlo
      have hwhi : w.bwd PosRat.one ≤ hiI := PosRat.le_of_lt (PosRat.lt_of_le_of_lt hwb (hwf b rfl))
      simp only [mapIntv, shiftUpIntv, Option.map]
      rw [h3 b hwb, h3 hiI hwhi]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Part 2.3: Exact `beta` Wire-Floor Preservation (`PosFanWireBetaGeOne` & `LamBinderWireGeOne`, Closing `obsNet2`!) -/

def PosFanBetaGeOne (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, nd.tag = .posTag .dupPos → ∃ b : PosRat, nd.betaPt = some b ∧ PosRat.one ≤ b

def PosFanWireBetaGeOne (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, nd.tag = .posTag .dupPos →
    ∀ e ∈ net.wires, e.src = .node nd.id .p0 →
      ∃ b : PosRat, nd.betaPt = some b ∧ PosRat.one ≤ e.weight.fwd b

def LamBinderWireGeOne (net : OpNet) : Prop :=
  ∀ nd ∈ net.nodes, nd.tag = .posTag .lam →
    ∀ e ∈ net.wires, e.src = .node nd.id .p1 →
      PosRat.one ≤ e.weight.fwd PosRat.one


/-! ============================================================================
    SECTION 3: Constructive Ordered Commutation-Stack Context Typing
               (`OpNetContextTyping` via `PopCtx` + `CtxOracle` + `DisjSwapClosed`)
               CLOSING `obsNet1` ACROSS ALL `8/9` `NonBeta` RULES (`dl >= 1` vs `dl >= 1`!)
               AND CLOSING `LinearGeOneBeta` ACROSS `beta`!
    ============================================================================ -/

abbrev Ctx := List (FanIntv × Bool)
abbrev CtxOracle := FanIntv → Nat → Bool

def AllIntvWF (c : Ctx) : Prop := ∀ p ∈ c, p.1.WF
def AllHiLeOne (c : Ctx) : Prop := ∀ p ∈ c, IntvHiLeOne p.1
def AllGeOne (c : Ctx) : Prop := ∀ p ∈ c, IntvGeOne p.1
def SplitWF (c : Ctx) : Prop := ∀ p ∈ c, p.1.WF ∧ (IntvHiLeOne p.1 ∨ IntvGeOne p.1)

def lowPart (c : Ctx) : Ctx := c.filter (fun p => isHiLeOneBool p.1)
def highPart (c : Ctx) : Ctx := c.filter (fun p => isGeOneBool p.1)

def mapCtx (w : PosHomeo) (c : Ctx) : Ctx := c.map (fun p => (mapIntv w p.1, p.2))
def shiftUpCtx (c : Ctx) : Ctx := c.map (fun p => (shiftUpIntv p.1, p.2))

def tailOracle (I : FanIntv) (σ : CtxOracle) : CtxOracle :=
  fun J k => if J = I then σ J (k + 1) else σ J k

def shiftOracle (I : FanIntv) (b : Bool) (σ : CtxOracle) : CtxOracle :=
  fun J k => if J = I then (match k with | 0 => b | k' + 1 => σ J k') else σ J k

def mapOracle (w : PosHomeo) (σ : CtxOracle) : CtxOracle :=
  fun J k => σ (mapIntv w J) k

def shiftUpOracle (σ : CtxOracle) : CtxOracle :=
  fun J k => σ (shiftUpIntv J) k

def ConsistentWith : CtxOracle → Ctx → Prop
  | _, [] => True
  | σ, (I, b) :: rest => b = σ I 0 ∧ ConsistentWith (tailOracle I σ) rest

/-- Ordered commutation-stack pop relation: `(I, b)` is legally popped from `c` leaving `c'`,
    skipping ONLY intervals `J` strictly disjoint from `I` (`IntvDisjoint I J`). -/
inductive PopCtx (I : FanIntv) (b : Bool) : Ctx → Ctx → Prop
  | here (rest : Ctx) : PopCtx I b ((I, b) :: rest) rest
  | skip (J : FanIntv) (b' : Bool) {c c' : Ctx} :
      IntvDisjoint I J → PopCtx I b c c' → PopCtx I b ((J, b') :: c) ((J, b') :: c')

/-- Closure of a context predicate under swapping adjacent disjoint intervals. -/
def DisjSwapClosed (S : Ctx → Prop) : Prop :=
  ∀ (a d : Ctx) (I J : FanIntv) (b1 b2 : Bool),
    IntvDisjoint I J → S (a ++ (I, b1) :: (J, b2) :: d) → S (a ++ (J, b2) :: (I, b1) :: d)

theorem mapCtx_id (c : Ctx) : mapCtx PosHomeo.id c = c := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    change (mapIntv PosHomeo.id I, b) :: mapCtx PosHomeo.id rest = (I, b) :: rest
    rw [mapIntv_id, ih]

theorem mapCtx_comp (u v : PosHomeo) (c : Ctx) :
    mapCtx (PosHomeo.comp u v) c = mapCtx v (mapCtx u c) := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    change (mapIntv (PosHomeo.comp u v) I, b) :: mapCtx (PosHomeo.comp u v) rest =
      (mapIntv v (mapIntv u I), b) :: mapCtx v (mapCtx u rest)
    rw [mapIntv_comp, ih]

theorem mapCtx_bwd_fwd (w : PosHomeo) (c : Ctx) : mapCtx w.inv (mapCtx w c) = c := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    simp only [mapCtx, List.map]
    have h1 : mapIntv w.inv (mapIntv w I) = I := bwdIntv_mapIntv w I
    rw [h1]; exact congrArg ((I, b) :: ·) ih

theorem mapCtx_fwd_bwd (w : PosHomeo) (c : Ctx) : mapCtx w (mapCtx w.inv c) = c := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    simp only [mapCtx, List.map]
    have h1 : mapIntv w (mapIntv w.inv I) = I := mapIntv_bwdIntv w I
    rw [h1]; exact congrArg ((I, b) :: ·) ih

theorem mapCtx_append (w : PosHomeo) (a b : Ctx) : mapCtx w (a ++ b) = mapCtx w a ++ mapCtx w b :=
  List.map_append

theorem shiftUpCtx_append (a b : Ctx) : shiftUpCtx (a ++ b) = shiftUpCtx a ++ shiftUpCtx b :=
  List.map_append

theorem mapCtx_allIntvWF (w : PosHomeo) {c : Ctx} (h : AllIntvWF c) : AllIntvWF (mapCtx w c) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩
  exact mapIntv_wf w (h p0 hp0)

theorem shiftUpCtx_allIntvWF {c : Ctx} (h : AllIntvWF c) : AllIntvWF (shiftUpCtx c) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩
  exact shiftUpIntv_wf (h p0 hp0)

theorem shiftUpCtx_allGeOne (c : Ctx) : AllGeOne (shiftUpCtx c) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨p0, _, rfl⟩
  exact shiftUpIntv_geOne p0.1

theorem shiftUpCtx_inj {c1 c2 : Ctx} (h : shiftUpCtx c1 = shiftUpCtx c2) : c1 = c2 := by
  induction c1 generalizing c2 with
  | nil => cases c2 with | nil => rfl | cons _ _ => cases h
  | cons p1 r1 ih =>
    cases c2 with
    | nil => cases h
    | cons p2 r2 =>
      rcases p1 with ⟨I1, b1⟩; rcases p2 with ⟨I2, b2⟩
      simp only [shiftUpCtx, List.map] at h
      injection h with hp hr
      injection hp with hI hb
      rw [shiftUpIntv_inj hI, hb, ih hr]

/-- **CORE 4-LINE LEMMA (`popCtx_disjOrEq`)**: Any two intervals poppable from the SAME ordered
    commutation-stack `c` MUST be either IDENTICAL or STRICTLY DISJOINT! -/
theorem popCtx_disjOrEq {I1 I2 : FanIntv} {b1 b2 : Bool} {c c1 c2 : Ctx}
    (h1 : PopCtx I1 b1 c c1) (h2 : PopCtx I2 b2 c c2) :
    I1 = I2 ∨ IntvDisjoint I1 I2 := by
  induction h1 generalizing c2 with
  | here rest =>
    cases h2 with
    | here => exact Or.inl rfl
    | skip _ _ hdisj _ => exact Or.inr (intvDisjoint_symm hdisj)
  | skip J b' hdisj1 h1' ih =>
    cases h2 with
    | here => exact Or.inr hdisj1
    | skip _ _ _ h2' => exact ih h2'

theorem popCtx_unique {I : FanIntv} (hwf : I.WF) {b1 b2 : Bool} {c c1 c2 : Ctx}
    (h1 : PopCtx I b1 c c1) (h2 : PopCtx I b2 c c2) :
    b1 = b2 ∧ c1 = c2 := by
  induction h1 generalizing c2 with
  | here rest =>
    cases h2 with
    | here => exact ⟨rfl, rfl⟩
    | skip _ _ hdisj _ => exact False.elim (intvDisjoint_irrefl hwf hdisj)
  | skip J b' hdisj1 h1' ih =>
    cases h2 with
    | here => exact False.elim (intvDisjoint_irrefl hwf hdisj1)
    | skip _ _ _ h2' =>
      obtain ⟨hb, hc⟩ := ih h2'; exact ⟨hb, by rw [hc]⟩

theorem popCtx_diamond {I1 I2 : FanIntv} (hne : I1 ≠ I2) {b1 b2 : Bool} {c c1 c2 : Ctx}
    (h1 : PopCtx I1 b1 c c1) (h2 : PopCtx I2 b2 c c2) :
    IntvDisjoint I1 I2 ∧ ∃ c12 : Ctx, PopCtx I2 b2 c1 c12 ∧ PopCtx I1 b1 c2 c12 := by
  induction h1 generalizing c2 with
  | here rest =>
    cases h2 with
    | here => exact False.elim (hne rfl)
    | skip _ _ hdisj h2' =>
      exact ⟨intvDisjoint_symm hdisj, _, h2', PopCtx.here _⟩
  | skip J b' hdisj1 h1' ih =>
    cases h2 with
    | here =>
      exact ⟨hdisj1, _, PopCtx.here _, h1'⟩
    | skip _ _ hdisj2 h2' =>
      obtain ⟨hd12, c12, hp1, hp2⟩ := ih h2'
      exact ⟨hd12, (J, b') :: c12, PopCtx.skip J b' hdisj2 hp1, PopCtx.skip J b' hdisj1 hp2⟩

theorem popCtx_allIntvWF_out {I : FanIntv} {b : Bool} {c c' : Ctx}
    (hpop : PopCtx I b c c') (hwf : AllIntvWF c) : AllIntvWF c' := by
  induction hpop with
  | here rest => intro p hp; exact hwf p (List.mem_cons_of_mem _ hp)
  | skip J b' _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hr
    · exact hwf _ (List.mem_cons_self ..)
    · exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) p hr

theorem popCtx_allIntvWF_in {I : FanIntv} {b : Bool} {c c' : Ctx}
    (hpop : PopCtx I b c c') (hI : I.WF) (hwf : AllIntvWF c') : AllIntvWF c := by
  induction hpop with
  | here rest =>
    intro p hp; rcases List.mem_cons.mp hp with rfl | hr
    · exact hI
    · exact hwf p hr
  | skip J b' _ _ ih =>
    intro p hp; rcases List.mem_cons.mp hp with rfl | hr
    · exact hwf _ (List.mem_cons_self ..)
    · exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) p hr

theorem popCtx_mapCtx (w : PosHomeo) {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx I b c c') : PopCtx (mapIntv w I) b (mapCtx w c) (mapCtx w c') := by
  induction h with
  | here rest => exact PopCtx.here (mapCtx w rest)
  | skip J b' hdisj _ ih =>
    exact PopCtx.skip (mapIntv w J) b' ((mapIntv_disjoint_iff w I J).mpr hdisj) ih

theorem popCtx_bwdCtx (w : PosHomeo) {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx (mapIntv w I) b (mapCtx w c) c') :
    ∃ c0 : Ctx, c' = mapCtx w c0 ∧ PopCtx I b c c0 := by
  have h1 := popCtx_mapCtx w.inv h
  rw [show mapIntv w.inv (mapIntv w I) = I from bwdIntv_mapIntv w I, mapCtx_bwd_fwd w c] at h1
  exact ⟨mapCtx w.inv c', (mapCtx_fwd_bwd w c').symm, h1⟩

theorem popCtx_shiftUpCtx {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx I b c c') : PopCtx (shiftUpIntv I) b (shiftUpCtx c) (shiftUpCtx c') := by
  induction h with
  | here rest => exact PopCtx.here (shiftUpCtx rest)
  | skip J b' hdisj _ ih =>
    exact PopCtx.skip (shiftUpIntv J) b' ((shiftUpIntv_disjoint_iff I J).mpr hdisj) ih

theorem popCtx_cons_of_ne {I J : FanIntv} (hne : I ≠ J) {b b' : Bool} {rest c' : Ctx}
    (h : PopCtx I b ((J, b') :: rest) c') :
    ∃ r', c' = (J, b') :: r' ∧ PopCtx I b rest r' := by
  cases h with
  | here => exact False.elim (hne rfl)
  | skip _ _ _ h' => exact ⟨_, rfl, h'⟩

theorem popCtx_shiftUpCtx_inv {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx (shiftUpIntv I) b (shiftUpCtx c) c') :
    ∃ c1 : Ctx, c' = shiftUpCtx c1 ∧ PopCtx I b c c1 := by
  generalize hSI : shiftUpIntv I = SI at h
  generalize hsc : shiftUpCtx c = sc at h
  induction h generalizing c with
  | here rest =>
    cases c with
    | nil => simp [shiftUpCtx] at hsc
    | cons p r =>
      rcases p with ⟨J, b'⟩
      simp only [shiftUpCtx, List.map] at hsc
      injection hsc with hp hr
      injection hp with hJ hb
      have hIJ : I = J := shiftUpIntv_inj (hSI.trans hJ.symm)
      subst hIJ; subst hb; exact ⟨r, hr.symm, PopCtx.here r⟩
  | skip J b' hdisj hpop ih =>
    cases c with
    | nil => simp [shiftUpCtx] at hsc
    | cons p r =>
      rcases p with ⟨J0, b0⟩
      simp only [shiftUpCtx, List.map] at hsc
      injection hsc with hp hr
      injection hp with hJ hb
      subst hJ; subst hb
      obtain ⟨r1, hr1, h1⟩ := ih hr
      exact ⟨(J0, b0) :: r1, by simp [shiftUpCtx, hr1],
             PopCtx.skip J0 b0 ((shiftUpIntv_disjoint_iff I J0).mp (hSI ▸ hdisj)) h1⟩

theorem popCtx_shiftUpCtx_back {I : FanIntv} {b : Bool} {c c1 : Ctx}
    (h : PopCtx (shiftUpIntv I) b c (shiftUpCtx c1)) :
    ∃ c0 : Ctx, c = shiftUpCtx c0 ∧ PopCtx I b c0 c1 := by
  generalize heq : shiftUpCtx c1 = sc1 at h
  induction h generalizing c1 with
  | here rest =>
    subst heq
    exact ⟨(I, b) :: c1, rfl, PopCtx.here c1⟩
  | skip J b' hdisj hpop ih =>
    cases c1 with
    | nil => simp [shiftUpCtx] at heq
    | cons p r1 =>
      rcases p with ⟨J0, b0⟩
      simp only [shiftUpCtx, List.map] at heq
      injection heq with hp hr
      injection hp with hJ hb
      subst hJ; subst hb
      obtain ⟨r0, rfl, h0⟩ := ih hr
      exact ⟨(J0, b0) :: r0, rfl, PopCtx.skip J0 b0 ((shiftUpIntv_disjoint_iff I J0).mp hdisj) h0⟩

theorem disjSwapClosed_cons {S : Ctx → Prop} (hS : DisjSwapClosed S) (p : FanIntv × Bool) :
    DisjSwapClosed (fun xs => S (p :: xs)) := by
  intro a d I J b1 b2 hdisj h
  exact hS (p :: a) d I J b1 b2 hdisj h

theorem disjSwapClosed_iff_popCtx {S : Ctx → Prop} (hS : DisjSwapClosed S)
    {I : FanIntv} {b : Bool} {c c' : Ctx} (hpop : PopCtx I b c c') :
    S c ↔ S ((I, b) :: c') := by
  induction hpop generalizing S with
  | here rest => exact Iff.rfl
  | skip J b' hdisj hpop' ih =>
    have hcons : S ((J, b') :: _) ↔ S ((J, b') :: (I, b) :: _) :=
      ih (disjSwapClosed_cons hS (J, b'))
    constructor
    · intro hc
      have h1 := hcons.mp hc
      exact hS [] _ J I b' b (intvDisjoint_symm hdisj) h1
    · intro hc
      have h1 := hS [] _ I J b b' hdisj hc
      exact hcons.mpr h1

theorem disjSwapClosed_mapCtx (w : PosHomeo) {S : Ctx → Prop} (hS : DisjSwapClosed S) :
    DisjSwapClosed (fun c => S (mapCtx w c)) := by
  intro a d I J b1 b2 hdisj h
  rw [mapCtx_append] at h ⊢
  exact hS (mapCtx w a) (mapCtx w d) (mapIntv w I) (mapIntv w J) b1 b2
    ((mapIntv_disjoint_iff w I J).mpr hdisj) h

theorem disjSwapClosed_shiftUp_img {S : Ctx → Prop} (hS : DisjSwapClosed S) :
    DisjSwapClosed (fun c => ∃ c0, S c0 ∧ c = shiftUpCtx c0) := by
  intro a d I J b1 b2 hdisj ⟨c0, hc0, heq⟩
  -- Split `c0` at `a.length`
  have hsplit : ∀ (xs a' : Ctx) (I' J' : FanIntv) (b1' b2' : Bool) (d' : Ctx),
      a' ++ (I', b1') :: (J', b2') :: d' = shiftUpCtx xs →
      ∃ a0 d0 I0 J0, xs = a0 ++ (I0, b1') :: (J0, b2') :: d0 ∧
        a' = shiftUpCtx a0 ∧ d' = shiftUpCtx d0 ∧ I' = shiftUpIntv I0 ∧ J' = shiftUpIntv J0 := by
    intro xs a'
    induction a' generalizing xs with
    | nil =>
      intro I' J' b1' b2' d' h
      cases xs with
      | nil => simp [shiftUpCtx] at h
      | cons p1 r1 =>
        cases r1 with
        | nil => simp [shiftUpCtx] at h
        | cons p2 r2 =>
          rcases p1 with ⟨I0, u1⟩; rcases p2 with ⟨J0, u2⟩
          simp only [List.nil_append, shiftUpCtx, List.map] at h
          injection h with h1 hrest; injection hrest with h2 hr
          injection h1 with hI hu1; injection h2 with hJ hu2
          subst hu1; subst hu2; exact ⟨[], r2, I0, J0, rfl, rfl, hr, hI, hJ⟩
    | cons hd tl ih =>
      intro I' J' b1' b2' d' h
      cases xs with
      | nil => simp [shiftUpCtx] at h
      | cons p0 r0 =>
        simp only [List.cons_append, shiftUpCtx, List.map] at h
        injection h with hhd htl
        obtain ⟨a0, d0, I0, J0, rfl, ha, hd', hI, hJ⟩ := ih r0 I' J' b1' b2' d' htl
        exact ⟨p0 :: a0, d0, I0, J0, rfl, by simp [shiftUpCtx, hhd, ha], hd', hI, hJ⟩
  obtain ⟨a0, d0, I0, J0, rfl, ha, hd', hI, hJ⟩ := hsplit c0 a I J b1 b2 d heq
  subst ha; subst hd'; subst hI; subst hJ
  have hdisj0 : IntvDisjoint I0 J0 := (shiftUpIntv_disjoint_iff I0 J0).mp hdisj
  refine ⟨a0 ++ (J0, b2) :: (I0, b1) :: d0, hS a0 d0 I0 J0 b1 b2 hdisj0 hc0, ?_⟩
  simp [shiftUpCtx]

-- Oracle algebra lemmas
theorem tailOracle_shiftOracle (I : FanIntv) (b : Bool) (σ : CtxOracle) :
    tailOracle I (shiftOracle I b σ) = σ := by
  funext J k; unfold tailOracle shiftOracle
  by_cases h : J = I <;> simp [h]

theorem tailOracle_comm {I J : FanIntv} (hne : I ≠ J) (σ : CtxOracle) :
    tailOracle I (tailOracle J σ) = tailOracle J (tailOracle I σ) := by
  funext K k; unfold tailOracle
  by_cases h1 : K = I
  · subst h1; simp [hne]
  · by_cases h2 : K = J <;> simp [h1, h2]

theorem tailOracle_mapOracle (w : PosHomeo) (I : FanIntv) (σ : CtxOracle) :
    tailOracle I (mapOracle w σ) = mapOracle w (tailOracle (mapIntv w I) σ) := by
  funext J k; unfold tailOracle mapOracle
  by_cases h : J = I
  · subst h; simp
  · have hne : mapIntv w J ≠ mapIntv w I := fun heq => h (mapIntv_inj w heq)
    simp [h, hne]

theorem tailOracle_shiftUpOracle (I : FanIntv) (σ : CtxOracle) :
    tailOracle I (shiftUpOracle σ) = shiftUpOracle (tailOracle (shiftUpIntv I) σ) := by
  funext J k; unfold tailOracle shiftUpOracle
  by_cases h : J = I
  · subst h; simp
  · have hne : shiftUpIntv J ≠ shiftUpIntv I := fun heq => h (shiftUpIntv_inj heq)
    simp [h, hne]

theorem consistentWith_mapCtx (w : PosHomeo) (σ : CtxOracle) (c : Ctx) :
    ConsistentWith (mapOracle w σ) c ↔ ConsistentWith σ (mapCtx w c) := by
  induction c generalizing σ with
  | nil => exact Iff.rfl
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    simp only [mapCtx, List.map, ConsistentWith, tailOracle_mapOracle]
    exact ⟨fun ⟨hb, hr⟩ => ⟨hb, (ih _).mp hr⟩, fun ⟨hb, hr⟩ => ⟨hb, (ih _).mpr hr⟩⟩

theorem consistentWith_shiftUpCtx (σ : CtxOracle) (c : Ctx) :
    ConsistentWith (shiftUpOracle σ) c ↔ ConsistentWith σ (shiftUpCtx c) := by
  induction c generalizing σ with
  | nil => exact Iff.rfl
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    simp only [shiftUpCtx, List.map, ConsistentWith, tailOracle_shiftUpOracle]
    exact ⟨fun ⟨hb, hr⟩ => ⟨hb, (ih _).mp hr⟩, fun ⟨hb, hr⟩ => ⟨hb, (ih _).mpr hr⟩⟩

theorem consistentWith_popCtx {I : FanIntv} (hwfI : I.WF) {b : Bool} {c c' : Ctx}
    (hpop : PopCtx I b c c') (σ : CtxOracle) (hc : ConsistentWith σ c) :
    b = σ I 0 ∧ ConsistentWith (tailOracle I σ) c' := by
  induction hpop generalizing σ with
  | here rest => exact hc
  | skip J b' hdisj _ ih =>
    have hne : I ≠ J := intvDisjoint_ne hwfI hdisj
    rcases hc with ⟨hb', hrest⟩
    obtain ⟨hb, htr⟩ := ih (tailOracle J σ) hrest
    have hσI : tailOracle J σ I 0 = σ I 0 := by unfold tailOracle; simp [hne]
    rw [hσI] at hb
    refine ⟨hb, ?_, ?_⟩
    · unfold tailOracle; simp [hne.symm, hb']
    · rwa [tailOracle_comm hne] at htr

theorem consistentWith_append_disjKeys {cl ch : Ctx}
    (hdisj : ∀ p ∈ cl, ∀ q ∈ ch, p.1 ≠ q.1)
    {σ : CtxOracle} (hcl : ConsistentWith σ cl) (hch : ConsistentWith σ ch) :
    ConsistentWith σ (cl ++ ch) := by
  induction cl generalizing σ with
  | nil => exact hch
  | cons p rest ih =>
    rcases p with ⟨I, b⟩
    rcases hcl with ⟨hb, hr⟩
    refine ⟨hb, ih (fun p' hp' q hq => hdisj p' (List.mem_cons_of_mem _ hp') q hq) hr ?_⟩
    have hkeep : ∀ (xs : Ctx) (τ : CtxOracle), (∀ q ∈ xs, I ≠ q.1) →
        ConsistentWith τ xs → ConsistentWith (tailOracle I τ) xs := by
      intro xs
      induction xs with
      | nil => intro _ _ _; trivial
      | cons q qr ihq =>
        intro τ hne ⟨hqb, hqr⟩
        have hIq : q.1 ≠ I := (hne q (List.mem_cons_self ..)).symm
        refine ⟨?_, ?_⟩
        · unfold tailOracle; simp [hIq, hqb]
        · rw [tailOracle_comm hIq]
          exact ihq (tailOracle q.1 τ) (fun x hx => hne x (List.mem_cons_of_mem _ hx)) hqr
    exact hkeep ch σ (fun q hq => hdisj (I, b) (List.mem_cons_self ..) q hq) hch

-- Low/High split lemmas for `LamGate` and `LN`!
theorem lowPart_append (a b : Ctx) : lowPart (a ++ b) = lowPart a ++ lowPart b := List.filter_append a b
theorem highPart_append (a b : Ctx) : highPart (a ++ b) = highPart a ++ highPart b := List.filter_append a b

theorem lowPart_of_allHiLeOne {c : Ctx} (h : AllHiLeOne c) : lowPart c = c := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    have hp : isHiLeOneBool p.1 = true := (isHiLeOneBool_iff p.1).mpr (h p (List.mem_cons_self ..))
    simp only [lowPart, List.filter, hp]
    exact congrArg (p :: ·) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem highPart_of_allHiLeOne {c : Ctx} (hwf : AllIntvWF c) (h : AllHiLeOne c) : highPart c = [] := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    have hp : isGeOneBool p.1 = false := by
      cases hg : isGeOneBool p.1 with
      | false => rfl
      | true =>
        exact False.elim (intv_hiLeOne_not_geOne (hwf p (List.mem_cons_self ..))
          (h p (List.mem_cons_self ..)) ((isGeOneBool_iff p.1).mp hg))
    simp only [highPart, List.filter, hp]
    exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem lowPart_of_allGeOne {c : Ctx} (hwf : AllIntvWF c) (h : AllGeOne c) : lowPart c = [] := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    have hp : isHiLeOneBool p.1 = false := by
      cases hl : isHiLeOneBool p.1 with
      | false => rfl
      | true =>
        exact False.elim (intv_hiLeOne_not_geOne (hwf p (List.mem_cons_self ..))
          ((isHiLeOneBool_iff p.1).mp hl) (h p (List.mem_cons_self ..)))
    simp only [lowPart, List.filter, hp]
    exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem highPart_of_allGeOne {c : Ctx} (h : AllGeOne c) : highPart c = c := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
    have hp : isGeOneBool p.1 = true := (isGeOneBool_iff p.1).mpr (h p (List.mem_cons_self ..))
    simp only [highPart, List.filter, hp]
    exact congrArg (p :: ·) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem popCtx_geOne_split {I : FanIntv} (hIwf : I.WF) (hIge : IntvGeOne I) {b : Bool} {c c' : Ctx}
    (hpop : PopCtx I b c c') :
    (SplitWF c → SplitWF c' ∧ lowPart c' = lowPart c ∧ PopCtx I b (highPart c) (highPart c')) ∧
    (SplitWF c' → SplitWF c) := by
  have hIhiF : isHiLeOneBool I = false := by
    cases h : isHiLeOneBool I with
    | false => rfl
    | true => exact False.elim (intv_hiLeOne_not_geOne hIwf ((isHiLeOneBool_iff I).mp h) hIge)
  have hIgeT : isGeOneBool I = true := (isGeOneBool_iff I).mpr hIge
  induction hpop with
  | here rest =>
    constructor
    · intro hsp
      refine ⟨fun p hp => hsp p (List.mem_cons_of_mem _ hp), ?_, ?_⟩
      · simp [lowPart, List.filter, hIhiF]
      · simp only [highPart, List.filter, hIgeT]; exact PopCtx.here _
    · intro hsp p hp
      rcases List.mem_cons.mp hp with rfl | hr
      · exact ⟨hIwf, Or.inr hIge⟩
      · exact hsp p hr
  | skip J b' hdisj hpop' ih =>
    constructor
    · intro hsp
      have hspR : SplitWF _ := fun p hp => hsp p (List.mem_cons_of_mem _ hp)
      obtain ⟨hsp', hlow, hhigh⟩ := ih.1 hspR
      have hJsp := hsp (J, b') (List.mem_cons_self ..)
      refine ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hJsp; exact hsp' p hr, ?_, ?_⟩
      · unfold lowPart; simp only [List.filter]
        cases isHiLeOneBool J <;> simp [lowPart] at hlow ⊢ <;> exact hlow
      · unfold highPart; simp only [List.filter]
        cases hJg : isGeOneBool J with
        | false => exact hhigh
        | true => exact PopCtx.skip J b' hdisj hhigh
    · intro hsp p hp
      have hJsp := hsp (J, b') (List.mem_cons_self ..)
      have hsp' : SplitWF _ := fun q hq => hsp q (List.mem_cons_of_mem _ hq)
      rcases List.mem_cons.mp hp with rfl | hr
      · exact hJsp
      · exact ih.2 hsp' p hr

theorem popCtx_lift_from_highPart {I : FanIntv} (hIwf : I.WF) (hIge : IntvGeOne I) {b : Bool}
    {c h' : Ctx} (hsp : SplitWF c) (hpop : PopCtx I b (highPart c) h') :
    ∃ c' : Ctx, PopCtx I b c c' ∧ SplitWF c' ∧ lowPart c' = lowPart c ∧ highPart c' = h' := by
  induction c generalizing h' with
  | nil => simp [highPart] at hpop; cases hpop
  | cons p rest ih =>
    rcases p with ⟨J, b'⟩
    have hJsp := hsp (J, b') (List.mem_cons_self ..)
    have hspR : SplitWF rest := fun q hq => hsp q (List.mem_cons_of_mem _ hq)
    cases hJg : isGeOneBool J with
    | false =>
      have hJhi : IntvHiLeOne J := by
        rcases hJsp.2 with h1 | h2
        · exact h1
        · rw [(isGeOneBool_iff J).mpr h2] at hJg; cases hJg
      have hdisj : IntvDisjoint I J := intvDisjoint_symm (intvDisjoint_of_hiLeOne_geOne hJhi hIge)
      have hhigh : highPart ((J, b') :: rest) = highPart rest := by simp [highPart, List.filter, hJg]
      rw [hhigh] at hpop
      obtain ⟨rest', hpR, hspR', hlowR, hhighR⟩ := ih hspR hpop
      have hJhiT : isHiLeOneBool J = true := (isHiLeOneBool_iff J).mpr hJhi
      refine ⟨(J, b') :: rest', PopCtx.skip J b' hdisj hpR, ?_, ?_, ?_⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hr; exact hJsp; exact hspR' q hr
      · simp [lowPart, List.filter, hJhiT]; exact hlowR
      · simp [highPart, List.filter, hJg]; exact hhighR
    | true =>
      have hhigh : highPart ((J, b') :: rest) = (J, b') :: highPart rest := by simp [highPart, List.filter, hJg]
      rw [hhigh] at hpop
      cases hpop with
      | here =>
        have hIhiF : isHiLeOneBool I = false := by
          cases h : isHiLeOneBool I with
          | false => rfl
          | true => exact False.elim (intv_hiLeOne_not_geOne hIwf ((isHiLeOneBool_iff I).mp h) hIge)
        exact ⟨rest, PopCtx.here rest, hspR, by simp [lowPart, List.filter, hIhiF], rfl⟩
      | skip _ _ hdisj hpopR =>
        obtain ⟨rest', hpR, hspR', hlowR, hhighR⟩ := ih hspR hpopR
        have hJhiF : isHiLeOneBool J = false := by
          cases h : isHiLeOneBool J with
          | false => rfl
          | true => exact False.elim (intv_hiLeOne_not_geOne hJsp.1 ((isHiLeOneBool_iff J).mp h) ((isGeOneBool_iff J).mp hJg))
        refine ⟨(J, b') :: rest', PopCtx.skip J b' hdisj hpR, ?_, ?_, ?_⟩
        · intro q hq; rcases List.mem_cons.mp hq with rfl | hr; exact hJsp; exact hspR' q hr
        · simp [lowPart, List.filter, hJhiF]; exact hlowR
        · simp [highPart, List.filter, hJg]; exact hhighR

theorem disjSwapClosed_split_pred {Low High : Ctx → Prop}
    (hL : DisjSwapClosed Low) (hH : DisjSwapClosed High) :
    DisjSwapClosed (fun c => SplitWF c ∧ Low (lowPart c) ∧ High (highPart c)) := by
  intro a d I J b1 b2 hdisj ⟨hsp, hlow, hhigh⟩
  have hsp' : SplitWF (a ++ (J, b2) :: (I, b1) :: d) := by
    intro p hp
    rcases List.mem_append.mp hp with ha | hrest
    · exact hsp p (List.mem_append_left _ ha)
    · rcases List.mem_cons.mp hrest with rfl | hr1
      · exact hsp (J, b2) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      · rcases List.mem_cons.mp hr1 with rfl | hr2
        · exact hsp (I, b1) (List.mem_append_right _ (List.mem_cons_self ..))
        · exact hsp p (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr2)))
  refine ⟨hsp', ?_, ?_⟩
  · rw [lowPart_append] at hlow ⊢
    unfold lowPart at hlow ⊢; simp only [List.filter] at hlow ⊢
    cases hIl : isHiLeOneBool I <;> cases hJl : isHiLeOneBool J <;> simp only [hIl, hJl] at hlow ⊢
    · exact hlow
    · exact hlow
    · exact hlow
    · exact hL (lowPart a) (lowPart d) I J b1 b2 hdisj hlow
  · rw [highPart_append] at hhigh ⊢
    unfold highPart at hhigh ⊢; simp only [List.filter] at hhigh ⊢
    cases hIg : isGeOneBool I <;> cases hJg : isGeOneBool J <;> simp only [hIg, hJg] at hhigh ⊢
    · exact hhigh
    · exact hhigh
    · exact hhigh
    · exact hH (highPart a) (highPart d) I J b1 b2 hdisj hhigh

/-! ### Part 3.1: `CtxTypingCert` & `HasOpNetContextTyping` Definition and Immediate `FanIntervalDisjoint` Closure! -/

def FanGate (ep0 ep1 ep2 : PortEndpoint) (I : FanIntv) (Valid : PortEndpoint → Ctx → Prop) : Prop :=
  ∀ c : Ctx, Valid ep0 c ↔ ∃ b : Bool, ∃ c' : Ctx, PopCtx I b c c' ∧ Valid (if b then ep2 else ep1) c'

structure CtxTypingCert (net : OpNet) where
  Valid      : PortEndpoint → Ctx → Prop
  wfCtx      : ∀ ep c, Valid ep c → AllIntvWF c
  swapClosed : ∀ ep, DisjSwapClosed (Valid ep)
  wireLaw    : ∀ e ∈ net.wires, ∀ c : Ctx, Valid e.src c ↔ Valid e.dst (mapCtx e.weight c)
  fanLaw     : ∀ nd ∈ net.nodes, isFanTag nd.tag →
                 FanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) nd.fanIntv Valid
  appLaw     : ∀ nd ∈ net.nodes, nd.tag = .negTag .app →
                 (∀ c, Valid (.node nd.id .p1) c ↔ Valid (.node nd.id .p0) c) ∧
                 (∀ c, Valid (.node nd.id .p2) c ↔ Valid (.node nd.id .p0) c)
  lamLaw     : ∀ nd ∈ net.nodes, nd.tag = .posTag .lam →
                 (∀ c, Valid (.node nd.id .p2) c ↔ ∃ c0, Valid (.node nd.id .p0) c0 ∧ c = shiftUpCtx c0) ∧
                 ∃ Low : Ctx → Prop,
                   (∀ cl, Low cl → AllHiLeOne cl ∧ AllIntvWF cl) ∧
                   DisjSwapClosed Low ∧
                   (∀ σ : CtxOracle, ∃ cl, ConsistentWith σ cl ∧ Low cl) ∧
                   (∀ c, Valid (.node nd.id .p1) c ↔
                     SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ Valid (.node nd.id .p0) c0)
  realizable : ∀ nd ∈ net.nodes, ∀ sl : PortSlot, ∀ σ : CtxOracle,
                 ∃ c : Ctx, ConsistentWith σ c ∧ Valid (.node nd.id sl) c

def HasOpNetContextTyping (net : OpNet) : Prop := Nonempty (CtxTypingCert net)

/-- **SECTION 3 HEADLINE 1 (`theorem_contextTyping_implies_fanIntervalDisjoint_all_dl`)**:
    ON ANY `OpNet` CARRYING `HasOpNetContextTyping` (WITH NO `dl = 0` RESTRICTION AND NO `IsExpanding`
    RESTRICTION!), EVERY LIVE `P.0 -> N.0` WIRE `(u, v, em)` AUTOMATICALLY SATISFIES:
      1. `mapIntv em.weight u.fanIntv = v.fanIntv ∨ IntvDisjoint (mapIntv em.weight u.fanIntv) v.fanIntv`,
      2. `FanIntervalDisjoint u v em`!
    HENCE EVERY `dup_comm` (`em.weight(u.fanPt) != v.fanPt`, INCLUDING `dl >= 1` vs `dl >= 1`!)
    SATISFIES `HalfBarrierScreened` AND `1 <= d_sep_stack <= dupLamCount`! -/
theorem theorem_contextTyping_implies_fanIntervalDisjoint_all_dl
    {net : OpNet} (hCT : HasOpNetContextTyping net)
    {u v : OpNode} {em : OpWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0) :
    (mapIntv em.weight u.fanIntv = v.fanIntv ∨ IntvDisjoint (mapIntv em.weight u.fanIntv) v.fanIntv) ∧
    FanIntervalDisjoint u v em := by
  rcases hCT with ⟨C⟩
  obtain ⟨c0, _, hc0⟩ := C.realizable u hu .p0 (fun _ _ => false)
  obtain ⟨bu, cu, hpopU, _⟩ := (C.fanLaw u hu (Or.inl hut) c0).mp hc0
  have hcV : C.Valid (.node v.id .p0) (mapCtx em.weight c0) := by
    have hw := (C.wireLaw em hem c0).mp; rw [hsrc, hdst] at hw; exact hw hc0
  obtain ⟨bv, cv, hpopV, _⟩ := (C.fanLaw v hv (Or.inr hvt) (mapCtx em.weight c0)).mp hcV
  have hpopU' := popCtx_mapCtx em.weight hpopU
  have hde := popCtx_disjOrEq hpopU' hpopV
  exact ⟨hde, fanIntervalDisjoint_of_intvDisjOrEq hde⟩

/-- Complete bridge from `FanTowerConsistent + HasOpNetContextTyping` directly to
    `HalfBarrierScreened` and `1 <= d_sep_stack <= dupLamCount` on ALL `dl` collisions! -/
theorem theorem_contextTyping_closes_halfBarrier_and_dSep
    {net : OpNet} (hT : FanTowerConsistent net) (hCT : HasOpNetContextTyping net)
    {u v : OpNode} {em : OpWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0)
    (hcomm : em.weight.fwd u.fanPt ≠ v.fanPt) :
    (em.weight.fwd u.fanPt < v.fanPt ∧
      HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) ∧
      1 ≤ v.dl ∧
      ∃ d : Nat, 1 ≤ d ∧ d ≤ v.dl ∧ HasExactDSepStack ((pnQueryWire u v em).fwd PosRat.one) d) ∨
    (v.fanPt < em.weight.fwd u.fanPt ∧
      HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) ∧
      1 ≤ u.dl ∧
      ∃ d : Nat, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd PosRat.one) d) := by
  have hdisj := (theorem_contextTyping_implies_fanIntervalDisjoint_all_dl hCT hu hv hem hut hvt hsrc hdst).2
  have huT := hT u hu (Or.inl hut)
  have hvT := hT v hv (Or.inr hvt)
  have hbetaEq : ∀ (f g : PosHomeo) (dl : Nat), (∀ t, f.fwd t = g.fwd t) → barrierPt f dl = barrierPt g dl := by
    intro f g dl hfg; unfold barrierPt; by_cases h : 1 ≤ dl <;> simp [h, hfg]
  rcases hdisj with heq | ⟨bv, hbv, hle⟩ | ⟨bu, hbu, hle⟩
  · exact False.elim (hcomm heq)
  · left
    have hlt : em.weight.fwd u.fanPt < v.fanPt :=
      PosRat.lt_of_le_of_lt hle (barrierPt_lt_fanPt v.fanWire v.dl hbv)
    have hbvT : barrierPt (evalFanTower (iterateHomeo genx v.baseJ) v.tower) (dupLamCount v.tower) = some bv := by
      rw [← hbetaEq v.fanWire _ (dupLamCount v.tower) hvT]; exact hbv
    have hscr : HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) :=
      (theorem_halfBarrierScreened_iff_le_barrierPt (iterateHomeo genx v.baseJ) v.tower _).mpr ⟨bv, hbvT, hle⟩
    exact ⟨hlt, hscr, theorem_barrierPt_implies_exact_dSep_le_dupLam v.fanWire v.dl (em.weight.fwd u.fanPt) bv hbv hle⟩
  · right
    have hbu_lt : bu < u.fanPt := barrierPt_lt_fanPt u.fanWire u.dl hbu
    have hlt : v.fanPt < em.weight.fwd u.fanPt := PosRat.lt_of_le_of_lt hle (em.weight.strictMono hbu_lt)
    have hy_le : em.weight.bwd v.fanPt ≤ bu := by have hm := em.weight.bwd_mono hle; rwa [em.weight.bwd_fwd] at hm
    have hbuT : barrierPt (evalFanTower (iterateHomeo genx u.baseJ) u.tower) (dupLamCount u.tower) = some bu := by
      rw [← hbetaEq u.fanWire _ (dupLamCount u.tower) huT]; exact hbu
    have hscr : HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) :=
      (theorem_halfBarrierScreened_iff_le_barrierPt (iterateHomeo genx u.baseJ) u.tower _).mpr ⟨bu, hbuT, hy_le⟩
    exact ⟨hlt, hscr, theorem_barrierPt_implies_exact_dSep_le_dupLam u.fanWire u.dl (em.weight.bwd v.fanPt) bu hbu hy_le⟩

/-! ### Part 3.2: Step-by-Step Preservation of `HasOpNetContextTyping` Across ALL `8/9` `NonBeta` Rules! -/

def updateCtxValid (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) : PortEndpoint → Ctx → Prop
  | .sock 0 => Valid (.node uid .p1)
  | .sock 1 => Valid (.node uid .p2)
  | .sock 2 => Valid (.node vid .p1)
  | .sock 3 => Valid (.node vid .p2)
  | .node id sl =>
    if id = base then f0 sl
    else if id = base + 1 then f1 sl
    else if id = base + 2 then f2 sl
    else if id = base + 3 then f3 sl
    else Valid (.node id sl)
  | ep => Valid ep

private theorem updateCtxValid_old (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) {id : Nat} (hlt : id < base) (sl : PortSlot) :
    updateCtxValid Valid uid vid base f0 f1 f2 f3 (.node id sl) = Valid (.node id sl) := by
  unfold updateCtxValid
  have h0 : id ≠ base := by omega
  have h1 : id ≠ base + 1 := by omega
  have h2 : id ≠ base + 2 := by omega
  have h3 : id ≠ base + 3 := by omega
  simp [h0, h1, h2, h3]

private theorem updateCtxValid_new0 (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (sl : PortSlot) :
    updateCtxValid Valid uid vid base f0 f1 f2 f3 (.node base sl) = f0 sl := by
  unfold updateCtxValid; exact if_pos rfl

private theorem updateCtxValid_new1 (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (sl : PortSlot) :
    updateCtxValid Valid uid vid base f0 f1 f2 f3 (.node (base + 1) sl) = f1 sl := by
  unfold updateCtxValid; dsimp only
  have h0 : base + 1 ≠ base := Nat.ne_of_gt (Nat.lt_succ_self base)
  rw [if_neg h0, if_pos rfl]

private theorem updateCtxValid_new2 (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (sl : PortSlot) :
    updateCtxValid Valid uid vid base f0 f1 f2 f3 (.node (base + 2) sl) = f2 sl := by
  unfold updateCtxValid; dsimp only
  have h0 : base + 2 ≠ base := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self base) (Nat.lt_succ_self (base + 1)))
  have h1 : base + 2 ≠ base + 1 := Nat.ne_of_gt (Nat.lt_succ_self (base + 1))
  rw [if_neg h0, if_neg h1, if_pos rfl]

private theorem updateCtxValid_new3 (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (sl : PortSlot) :
    updateCtxValid Valid uid vid base f0 f1 f2 f3 (.node (base + 3) sl) = f3 sl := by
  unfold updateCtxValid; dsimp only
  have h0 : base + 3 ≠ base := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self base) (Nat.lt_succ_self (base + 1))) (Nat.lt_succ_self (base + 2)))
  have h1 : base + 3 ≠ base + 1 := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self (base + 1)) (Nat.lt_succ_self (base + 2)))
  have h2 : base + 3 ≠ base + 2 := Nat.ne_of_gt (Nat.lt_succ_self (base + 2))
  rw [if_neg h0, if_neg h1, if_neg h2, if_pos rfl]

private theorem updateCtxValid_detachAux4 (Valid : PortEndpoint → Ctx → Prop) (uid vid base : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (ep : PortEndpoint)
    (hnoSock : ∀ k : Nat, ep ≠ .sock k) (hlt : ∀ id sl, ep = .node id sl → id < base) :
    updateCtxValid Valid uid vid base f0 f1 f2 f3 (detachAux4 uid vid ep) = Valid ep := by
  unfold detachAux4
  by_cases h0 : ep == .node uid .p1
  · rw [if_pos h0, beq_iff_eq.mp h0]; rfl
  · rw [if_neg h0]
    by_cases h1 : ep == .node uid .p2
    · rw [if_pos h1, beq_iff_eq.mp h1]; rfl
    · rw [if_neg h1]
      by_cases h2 : ep == .node vid .p1
      · rw [if_pos h2, beq_iff_eq.mp h2]; rfl
      · rw [if_neg h2]
        by_cases h3 : ep == .node vid .p2
        · rw [if_pos h3, beq_iff_eq.mp h3]; rfl
        · rw [if_neg h3]
          cases ep with
          | root => rfl
          | sock sid => exact False.elim (hnoSock sid rfl)
          | node id sl => exact updateCtxValid_old Valid uid vid base f0 f1 f2 f3 (hlt id sl rfl) sl

private theorem contractSockets4Op_wireLaw (ws : List OpWire) (Valid : PortEndpoint → Ctx → Prop)
    (hws : ∀ e ∈ ws, ∀ c : Ctx, Valid e.src c ↔ Valid e.dst (mapCtx e.weight c)) :
    ∀ e ∈ contractSockets4Op ws, ∀ c : Ctx, Valid e.src c ↔ Valid e.dst (mapCtx e.weight c) :=
  contractSockets4Op_rel ws
    (fun a b w => ∀ c : Ctx, Valid a c ↔ Valid b (mapCtx w c))
    (fun _ a b w1 w2 h1 h2 c => by rw [h1 c, h2 (mapCtx w1 c), mapCtx_comp]) hws

/-! ### Part 3.4: Compilation `translateOpNet` Establishes `OpNetFreshWF`, `FanTowerConsistent`,
    `PosFanHasDupLam`, `HasOpNetContextTyping`, `PosFanBetaGeOne`, `PosFanWireBetaGeOne`, & `LamBinderWireGeOne`! -/

private structure CompileCtxInv (st : OpCompileState) (Valid : PortEndpoint → Ctx → Prop) : Prop where
  idLt       : ∀ nd ∈ st.nodes, nd.id < st.nextId
  nodup      : ∀ u ∈ st.nodes, ∀ v ∈ st.nodes, u.id = v.id → u = v
  noSock     : ∀ e ∈ st.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt     : ∀ e ∈ st.wires, (∀ id sl, e.src = .node id sl → id < st.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < st.nextId)
  noPosF     : ∀ nd ∈ st.nodes, nd.tag ≠ .posTag .dupPos
  fanId      : ∀ nd ∈ st.nodes, isFanTag nd.tag → nd.fanWire = PosHomeo.id ∧ nd.baseJ = 0 ∧ nd.tower = []
  expW       : ∀ e ∈ st.wires, IsExpanding e.weight
  wfCtx      : ∀ ep c, Valid ep c → AllIntvWF c
  swapClosed : ∀ ep, DisjSwapClosed (Valid ep)
  wireLaw    : ∀ e ∈ st.wires, ∀ c : Ctx, Valid e.src c ↔ Valid e.dst (mapCtx e.weight c)
  fanLaw     : ∀ nd ∈ st.nodes, isFanTag nd.tag →
                 FanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) nd.fanIntv Valid
  appLaw     : ∀ nd ∈ st.nodes, nd.tag = .negTag .app →
                 (∀ c, Valid (.node nd.id .p1) c ↔ Valid (.node nd.id .p0) c) ∧
                 (∀ c, Valid (.node nd.id .p2) c ↔ Valid (.node nd.id .p0) c)
  lamLaw     : ∀ nd ∈ st.nodes, nd.tag = .posTag .lam →
                 (∀ c, Valid (.node nd.id .p2) c ↔ ∃ c0, Valid (.node nd.id .p0) c0 ∧ c = shiftUpCtx c0) ∧
                 ∃ Low : Ctx → Prop,
                   (∀ cl, Low cl → AllHiLeOne cl ∧ AllIntvWF cl) ∧ DisjSwapClosed Low ∧
                   (∀ σ, ∃ cl, ConsistentWith σ cl ∧ Low cl) ∧
                   (∀ c, Valid (.node nd.id .p1) c ↔ SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ Valid (.node nd.id .p0) c0)
  realizable : ∀ nd ∈ st.nodes, ∀ sl, ∀ σ, ∃ c, ConsistentWith σ c ∧ Valid (.node nd.id sl) c

private def setNodeV (V : PortEndpoint → Ctx → Prop) (nid : Nat) (f : PortSlot → Ctx → Prop) :
    PortEndpoint → Ctx → Prop
  | .node id sl => if id = nid then f sl else V (.node id sl)
  | ep => V ep

private def EmptyCtx (c : Ctx) : Prop := c = []

private theorem emptyCtx_wf : ∀ c, EmptyCtx c → AllIntvWF c := fun _ hc _ h => by rw [hc] at h; cases h
private theorem emptyCtx_swap : DisjSwapClosed EmptyCtx := fun a _ _ _ _ _ _ h => by
  cases a <;> simp [EmptyCtx] at h
private theorem emptyCtx_real : ∀ σ, ∃ c, ConsistentWith σ c ∧ EmptyCtx c := fun _ => ⟨[], trivial, rfl⟩

private def UnitChainCtx : Nat → Ctx → Prop
  | 0, c => c = []
  | k + 1, c => ∃ b : Bool, ∃ c' : Ctx, c = (FanIntv.unit, b) :: c' ∧ (if b then UnitChainCtx k c' else c' = [])

private theorem unitChainCtx_allUnit (k : Nat) :
    ∀ c, UnitChainCtx k c → ∀ p ∈ c, p.1 = FanIntv.unit := by
  induction k with
  | zero => intro c hc _ h; rw [hc] at h; cases h
  | succ m ih =>
    intro c hc p hp
    rcases hc with ⟨b, c', rfl, hc'⟩
    rcases List.mem_cons.mp hp with rfl | hr
    · rfl
    · cases b with
      | false => rw [hc'] at hr; cases hr
      | true => exact ih c' hc' p hr

private theorem unitChainCtx_wf_hiLeOne (k : Nat) :
    ∀ c, UnitChainCtx k c → AllHiLeOne c ∧ AllIntvWF c := by
  intro c hc
  have hu := unitChainCtx_allUnit k c hc
  refine ⟨fun p hp => by rw [hu p hp]; exact PosRat.le_refl _,
          fun p hp b hlo => by rw [hu p hp] at hlo; cases hlo⟩

private theorem unitChainCtx_swap (k : Nat) : DisjSwapClosed (UnitChainCtx k) := by
  intro a d I J b1 b2 hdisj h
  have hu := unitChainCtx_allUnit k _ h
  have hI : I = FanIntv.unit := hu (I, b1) (List.mem_append_right _ (List.mem_cons_self ..))
  have hJ : J = FanIntv.unit := hu (J, b2) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  subst hI; subst hJ
  exact False.elim (intvDisjoint_irrefl (fun _ h => by cases h) hdisj)

private theorem unitChainCtx_real (k : Nat) : ∀ σ : CtxOracle, ∃ c, ConsistentWith σ c ∧ UnitChainCtx k c := by
  induction k with
  | zero => intro _; exact ⟨[], trivial, rfl⟩
  | succ m ih =>
    intro σ
    cases hb : σ FanIntv.unit 0 with
    | false =>
      exact ⟨[(FanIntv.unit, false)], ⟨hb.symm, trivial⟩, false, [], rfl, rfl⟩
    | true =>
      obtain ⟨c', hcon', huc'⟩ := ih (tailOracle FanIntv.unit σ)
      exact ⟨(FanIntv.unit, true) :: c', ⟨hb.symm, hcon'⟩, true, c', rfl, huc'⟩

private theorem unitChainCtx_popGate (k : Nat) (c : Ctx) :
    UnitChainCtx (k + 1) c ↔ ∃ b c', PopCtx FanIntv.unit b c c' ∧ (if b then UnitChainCtx k c' else c' = []) := by
  constructor
  · rintro ⟨b, c', rfl, hc'⟩; exact ⟨b, c', PopCtx.here c', hc'⟩
  · rintro ⟨b, c', hpop, hc'⟩
    cases hpop with
    | here => exact ⟨b, c', rfl, hc'⟩
    | skip J b' hdisj hpop' =>
      have hJ : J = FanIntv.unit := by
        cases b with
        | false => cases hc'
        | true => exact unitChainCtx_allUnit k _ hc' (J, b') (List.mem_cons_self ..)
      subst hJ
      exact False.elim (intvDisjoint_irrefl (fun _ h => by cases h) hdisj)

private theorem setNodeV_old (V : PortEndpoint → Ctx → Prop) (nid : Nat) (f : PortSlot → Ctx → Prop)
    {ep : PortEndpoint} (h : ∀ sl, ep ≠ .node nid sl) : setNodeV V nid f ep = V ep := by
  cases ep with
  | root => rfl
  | sock _ => rfl
  | node id sl =>
    change (if id = nid then f sl else V (.node id sl)) = V (.node id sl)
    have hne : id ≠ nid := fun heq => h sl (by rw [heq])
    simp [hne]

private theorem addNode_compileCtxInv (st : OpCompileState) (V : PortEndpoint → Ctx → Prop)
    (hI : CompileCtxInv st V) (tag : NodeTag) (orig : Nat) (f : PortSlot → Ctx → Prop)
    (hwf : ∀ sl c, f sl c → AllIntvWF c) (hsw : ∀ sl, DisjSwapClosed (f sl))
    (hreal : ∀ sl σ, ∃ c, ConsistentWith σ c ∧ f sl c)
    (hF : isFanTag tag → ∀ c, f .p0 c ↔ ∃ b c', PopCtx FanIntv.unit b c c' ∧ f (if b then .p2 else .p1) c')
    (hA : tag = .negTag .app → (∀ c, f .p1 c ↔ f .p0 c) ∧ (∀ c, f .p2 c ↔ f .p0 c))
    (hL : tag = .posTag .lam →
      (∀ c, f .p2 c ↔ ∃ c0, f .p0 c0 ∧ c = shiftUpCtx c0) ∧
      ∃ Low : Ctx → Prop,
        (∀ cl, Low cl → AllHiLeOne cl ∧ AllIntvWF cl) ∧ DisjSwapClosed Low ∧
        (∀ σ, ∃ cl, ConsistentWith σ cl ∧ Low cl) ∧
        (∀ c, f .p1 c ↔ SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ f .p0 c0))
    (hNP : tag ≠ .posTag .dupPos) :
    let res := st.addNode tag orig
    let V' := setNodeV V st.nextId f
    CompileCtxInv res.1 V' ∧
    (∀ id < st.nextId, ∀ sl, V' (.node id sl) = V (.node id sl)) ∧
    V' .root = V .root ∧
    st.nextId < res.1.nextId := by
  dsimp only [OpCompileState.addNode]
  have hold : ∀ id < st.nextId, ∀ sl, setNodeV V st.nextId f (.node id sl) = V (.node id sl) :=
    fun id hid sl => setNodeV_old V st.nextId f (fun _ h => by cases h; omega)
  have hne_ep : ∀ ep, (∀ id sl, ep = .node id sl → id < st.nextId) → setNodeV V st.nextId f ep = V ep :=
    fun ep hep => setNodeV_old V st.nextId f (fun sl heq => by have := hep st.nextId sl heq; omega)
  refine ⟨⟨?_, ?_, hI.noSock, ?_, ?_, ?_, hI.expW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hold, rfl, by omega⟩
  · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h
    · dsimp only; omega
    · have := hI.idLt nd h; dsimp only; omega
  · intro a ha b hb heq
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · have := hI.idLt b hb'; dsimp only at heq; exfalso; omega
    · have := hI.idLt a ha'; dsimp only at heq; exfalso; omega
    · exact hI.nodup a ha' b hb' heq
  · intro e he; exact ⟨fun id sl h => by have := (hI.wireLt e he).1 id sl h; dsimp only; omega,
                       fun id sl h => by have := (hI.wireLt e he).2 id sl h; dsimp only; omega⟩
  · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h; exact hNP; exact hI.noPosF nd h
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h; exact ⟨rfl, rfl, rfl⟩; exact hI.fanId nd h ht
  · intro ep c hc; cases ep with
    | root => exact hI.wfCtx .root c hc
    | sock k => exact hI.wfCtx (.sock k) c hc
    | node id sl =>
      dsimp only [setNodeV] at hc; split at hc
      · exact hwf sl c hc
      · exact hI.wfCtx _ c hc
  · intro ep; cases ep with
    | root => exact hI.swapClosed .root
    | sock k => exact hI.swapClosed (.sock k)
    | node id sl => dsimp only [setNodeV]; split; exact hsw sl; exact hI.swapClosed _
  · intro e he c
    rw [hne_ep e.src (hI.wireLt e he).1, hne_ep e.dst (hI.wireLt e he).2]; exact hI.wireLaw e he c
  · intro nd hnd ht c; rcases List.mem_cons.mp hnd with rfl | h
    · dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl, dupLamCount]
      have h0 : barrierPt PosHomeo.id 0 = none := by unfold barrierPt; simp
      have hfi : (⟨barrierPt PosHomeo.id 0, PosHomeo.id.fwd PosRat.one⟩ : FanIntv) = FanIntv.unit := by rw [h0]; rfl
      rw [hfi]; simp only [setNodeV, ↓reduceIte]
      simpa [Bool.apply_cond] using hF ht c
    · have hite : ∀ b : Bool, setNodeV V st.nextId f (if b then .node nd.id .p2 else .node nd.id .p1) =
          V (if b then .node nd.id .p2 else .node nd.id .p1) :=
        fun b => by cases b <;> exact hold _ (hI.idLt nd h) _
      simp only [hold _ (hI.idLt nd h) .p0, hite]
      exact hI.fanLaw nd h ht c
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeV, ↓reduceIte]; exact hA ht
    · have hA0 := hI.appLaw nd h ht
      exact ⟨fun c => by rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact hA0.1 c,
             fun c => by rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact hA0.2 c⟩
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeV, ↓reduceIte]; exact hL ht
    · obtain ⟨h2, Low, hLow⟩ := hI.lamLaw nd h ht
      refine ⟨fun c => by rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact h2 c, Low, hLow.1, hLow.2.1, hLow.2.2.1,
              fun c => by rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact hLow.2.2.2 c⟩
  · intro nd hnd sl σ; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeV, ↓reduceIte]; exact hreal sl σ
    · rw [hold _ (hI.idLt nd h)]; exact hI.realizable nd h sl σ

private theorem addWire_compileCtxInv (st : OpCompileState) (V : PortEndpoint → Ctx → Prop)
    (hI : CompileCtxInv st V) (src dst : PortEndpoint) (w : PosHomeo)
    (hnsS : ∀ k, src ≠ .sock k) (hnsD : ∀ k, dst ≠ .sock k)
    (hltS : ∀ id sl, src = .node id sl → id < st.nextId)
    (hltD : ∀ id sl, dst = .node id sl → id < st.nextId)
    (hexp : IsExpanding w)
    (hwlaw : ∀ c, V src c ↔ V dst (mapCtx w c)) :
    CompileCtxInv (st.addWire src dst w) V := by
  refine ⟨hI.idLt, hI.nodup, ?_, ?_, hI.noPosF, hI.fanId, ?_, hI.wfCtx, hI.swapClosed, ?_, hI.fanLaw, hI.appLaw, hI.lamLaw, hI.realizable⟩
  · intro e he k; rcases List.mem_cons.mp he with rfl | h; exact ⟨hnsS k, hnsD k⟩; exact hI.noSock e h k
  · intro e he; rcases List.mem_cons.mp he with rfl | h; exact ⟨hltS, hltD⟩; exact hI.wireLt e h
  · intro e he; rcases List.mem_cons.mp he with rfl | h; exact hexp; exact hI.expW e h
  · intro e he c; rcases List.mem_cons.mp he with rfl | h; exact hwlaw c; exact hI.wireLaw e h c

private theorem wireVarUsesOp_compileCtxInv (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    (st : OpCompileState) (V : PortEndpoint → Ctx → Prop) (hI : CompileCtxInv st V)
    (hsrcS : ∀ k, srcEp ≠ .sock k) (hsrcL : ∀ id sl, srcEp = .node id sl → id < st.nextId)
    (hsrcV : V srcEp = UnitChainCtx (uses.length - 1))
    (huses : ∀ p ∈ uses, (∀ k, p.1 ≠ .sock k) ∧ (∀ id sl, p.1 = .node id sl → id < st.nextId) ∧ V p.1 = EmptyCtx) :
    ∃ V' : PortEndpoint → Ctx → Prop,
      let st' := wireVarUsesOp srcEp uses st
      CompileCtxInv st' V' ∧ st.nextId ≤ st'.nextId ∧
      (∀ id < st.nextId, ∀ sl, V' (.node id sl) = V (.node id sl)) ∧
      V' .root = V .root := by
  induction uses generalizing srcEp st V with
  | nil =>
    dsimp only [wireVarUsesOp]
    have h1 := addNode_compileCtxInv st V hI (.negTag .eraNeg) 0 (fun _ => EmptyCtx)
      (fun _ => emptyCtx_wf) (fun _ => emptyCtx_swap) (fun _ => emptyCtx_real)
      (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun h => by cases h) (by decide)
    let st1 := (st.addNode (.negTag .eraNeg) 0).1
    let V1 := setNodeV V st.nextId (fun _ => EmptyCtx)
    have hsrc1 : V1 srcEp = EmptyCtx := by
      dsimp only [V1]; rw [setNodeV_old V st.nextId _ (fun sl heq => by have := hsrcL _ sl heq; omega), hsrcV]; rfl
    have h2 := addWire_compileCtxInv st1 V1 h1.1 srcEp (.node st.nextId .p0) PosHomeo.id
      hsrcS (fun _ h => by cases h) (fun id sl h => Nat.lt_trans (hsrcL id sl h) h1.2.2.2)
      (fun id sl h => by cases h; exact h1.2.2.2) isExpanding_id
      (fun c => by rw [mapCtx_id, hsrc1]; simp [V1, setNodeV])
    exact ⟨V1, h2, Nat.le_of_lt h1.2.2.2, h1.2.1, h1.2.2.1⟩
  | cons u rest ih =>
    rcases u with ⟨ep1, k1⟩
    cases rest with
    | nil =>
      dsimp only [wireVarUsesOp]
      have hu := huses (ep1, k1) (List.mem_cons_self ..)
      have hsrc0 : V srcEp = EmptyCtx := by rw [hsrcV]; rfl
      have h2 := addWire_compileCtxInv st V hI srcEp ep1 (iterateHomeo genx k1)
        hsrcS hu.1 hsrcL hu.2.1 (isExpanding_iterate isExpanding_genx k1)
        (fun c => by
          rw [hsrc0, hu.2.2]; unfold EmptyCtx
          constructor
          · rintro rfl; rfl
          · intro h; cases c with | nil => rfl | cons _ _ => simp [mapCtx] at h)
      exact ⟨V, h2, Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
    | cons u2 rest2 =>
      dsimp only [wireVarUsesOp]
      have hu1 := huses (ep1, k1) (List.mem_cons_self ..)
      let lenR := (u2 :: rest2).length
      have hlenEq : ((ep1, k1) :: u2 :: rest2).length - 1 = (lenR - 1) + 1 := by simp [lenR]
      let fN : PortSlot → Ctx → Prop := fun sl =>
        match sl with
        | .p0 => UnitChainCtx ((lenR - 1) + 1)
        | .p1 => EmptyCtx
        | .p2 => UnitChainCtx (lenR - 1)
      have h1 := addNode_compileCtxInv st V hI (.negTag .dupNeg) st.nextOrigin fN
        (fun sl => by cases sl with | p0 => exact fun c h => (unitChainCtx_wf_hiLeOne _ c h).2 | p1 => exact emptyCtx_wf | p2 => exact fun c h => (unitChainCtx_wf_hiLeOne _ c h).2)
        (fun sl => by cases sl with | p0 => exact unitChainCtx_swap _ | p1 => exact emptyCtx_swap | p2 => exact unitChainCtx_swap _)
        (fun sl => by cases sl with | p0 => exact unitChainCtx_real _ | p1 => exact emptyCtx_real | p2 => exact unitChainCtx_real _)
        (fun _ c => by simpa [fN, Bool.apply_cond, EmptyCtx] using unitChainCtx_popGate (lenR - 1) c)
        (fun h => by cases h) (fun h => by cases h) (by decide)
      let st1 := (st.addNode (.negTag .dupNeg) st.nextOrigin).1
      let V1 := setNodeV V st.nextId fN
      have hsrc1 : V1 srcEp = UnitChainCtx ((lenR - 1) + 1) := by
        dsimp only [V1]; rw [setNodeV_old V st.nextId _ (fun sl heq => by have := hsrcL _ sl heq; omega), hsrcV, hlenEq]
      have hep1 : V1 ep1 = EmptyCtx := by
        dsimp only [V1]; rw [setNodeV_old V st.nextId _ (fun sl heq => by have := hu1.2.1 _ sl heq; omega), hu1.2.2]
      have h2 := addWire_compileCtxInv st1 V1 h1.1 srcEp (.node st.nextId .p0) PosHomeo.id
        hsrcS (fun _ h => by cases h) (fun id sl h => Nat.lt_trans (hsrcL id sl h) h1.2.2.2)
        (fun id sl h => by cases h; exact h1.2.2.2) isExpanding_id
        (fun c => by rw [mapCtx_id, hsrc1]; simp [V1, setNodeV, fN])
      have h3 := addWire_compileCtxInv _ V1 h2 (.node st.nextId .p1) ep1 (iterateHomeo genx k1)
        (fun _ h => by cases h) hu1.1 (fun id sl h => by cases h; exact h1.2.2.2)
        (fun id sl h => Nat.lt_trans (hu1.2.1 id sl h) h1.2.2.2) (isExpanding_iterate isExpanding_genx k1)
        (fun c => by
          rw [hep1]; simp only [V1, setNodeV, ↓reduceIte, fN, EmptyCtx]
          exact ⟨fun h => by rw [h]; rfl, fun h => by cases c with | nil => rfl | cons _ _ => simp [mapCtx] at h⟩)
      have hrec := ih (.node st.nextId .p2) _ V1 h3
        (fun _ h => by cases h) (fun id sl h => by cases h; exact h1.2.2.2)
        (by simp [V1, setNodeV, fN, lenR])
        (by
          intro p hp; have hp0 := huses p (List.mem_cons_of_mem _ hp)
          refine ⟨hp0.1, fun id sl h => Nat.lt_trans (hp0.2.1 id sl h) h1.2.2.2, ?_⟩
          dsimp only [V1]; rw [setNodeV_old V st.nextId _ (fun sl heq => by have := hp0.2.1 _ sl heq; omega), hp0.2.2])
      rcases hrec with ⟨VF, hIF, hleF, holdF, hrootF⟩
      refine ⟨VF, hIF, Nat.le_trans (Nat.le_of_lt h1.2.2.2) hleF, ?_, hrootF.trans h1.2.2.1⟩
      intro id hid sl; exact (holdF id (Nat.lt_trans hid h1.2.2.2) sl).trans (h1.2.1 id hid sl)

private theorem compileOpRec_compileCtxInv (t : UTLC) :
    ∀ (st : OpCompileState) (V : PortEndpoint → Ctx → Prop),
      CompileCtxInv st V →
      ∃ V' : PortEndpoint → Ctx → Prop,
        let res := compileOpRec t st
        CompileCtxInv res.2.2 V' ∧ st.nextId ≤ res.2.2.nextId ∧
        (∀ id < st.nextId, ∀ sl, V' (.node id sl) = V (.node id sl)) ∧
        V' .root = V .root ∧
        (∀ ep, res.1 = .port ep → (∀ k, ep ≠ .sock k) ∧ (∀ id sl, ep = .node id sl → id < res.2.2.nextId) ∧ V' ep = EmptyCtx) ∧
        (∀ e ∈ res.2.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < res.2.2.nextId) ∧ V' e.2.1 = EmptyCtx) := by
  induction t with
  | var k =>
    intro st V hI
    exact ⟨V, hI, Nat.le_refl _, fun _ _ _ => rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | lam body ih =>
    intro st V hI
    dsimp only [compileOpRec, OpCompileState.addNode]
    let st1 : OpCompileState := { nodes := { id := st.nextId, tag := .posTag .lam, origin := 0, fanWire := PosHomeo.id, baseJ := 0, tower := [] } :: st.nodes, wires := st.wires, nextId := st.nextId + 1, nextOrigin := st.nextOrigin }
    let resB := compileOpRec body st1
    let p3 := match resB.1 with
      | .port ep => (resB.2.1, resB.2.2.addWire ep (.node st.nextId .p2) PosHomeo.id)
      | .var k => ((k, .node st.nextId .p2, 0) :: resB.2.1, resB.2.2)
    let boundUses := p3.1.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    let kDepth := boundUses.length - 1
    let fL : PortSlot → Ctx → Prop := fun sl => match sl with | .p0 => EmptyCtx | .p1 => UnitChainCtx kDepth | .p2 => EmptyCtx
    have hL_lam : (∀ c, fL .p2 c ↔ ∃ c0, fL .p0 c0 ∧ c = shiftUpCtx c0) ∧
        ∃ Low : Ctx → Prop,
          (∀ cl, Low cl → AllHiLeOne cl ∧ AllIntvWF cl) ∧ DisjSwapClosed Low ∧
          (∀ σ, ∃ cl, ConsistentWith σ cl ∧ Low cl) ∧
          (∀ c, fL .p1 c ↔ SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ fL .p0 c0) := by
      refine ⟨fun c => by
        simp only [fL, EmptyCtx]
        exact ⟨fun h => ⟨[], rfl, by rw [h]; rfl⟩, fun ⟨_, h1, h2⟩ => by rw [h1] at h2; exact h2⟩,
        UnitChainCtx kDepth, unitChainCtx_wf_hiLeOne kDepth, unitChainCtx_swap kDepth, unitChainCtx_real kDepth, ?_⟩
      intro c; dsimp only [fL, EmptyCtx]
      constructor
      · intro hc
        have hwh := unitChainCtx_wf_hiLeOne kDepth c hc
        refine ⟨fun p hp => ⟨hwh.2 p hp, Or.inl (hwh.1 p hp)⟩,
                by rw [lowPart_of_allHiLeOne hwh.1]; exact hc,
                [], by rw [highPart_of_allHiLeOne hwh.2 hwh.1]; rfl, rfl⟩
      · rintro ⟨hsp, hlow, c0, hhi, rfl⟩
        have hhi0 : highPart c = [] := hhi
        have hallLow : AllHiLeOne c := by
          intro p hp
          rcases (hsp p hp).2 with h1 | h2
          · exact h1
          · have hmem : p ∈ highPart c := List.mem_filter.mpr ⟨hp, (isGeOneBool_iff p.1).mpr h2⟩
            rw [hhi0] at hmem; cases hmem
        rwa [lowPart_of_allHiLeOne hallLow] at hlow
    have h1 := addNode_compileCtxInv st V hI (.posTag .lam) 0 fL
      (fun sl => by cases sl with | p0 => exact emptyCtx_wf | p1 => exact fun c h => (unitChainCtx_wf_hiLeOne kDepth c h).2 | p2 => exact emptyCtx_wf)
      (fun sl => by cases sl with | p0 => exact emptyCtx_swap | p1 => exact unitChainCtx_swap kDepth | p2 => exact emptyCtx_swap)
      (fun sl => by cases sl with | p0 => exact emptyCtx_real | p1 => exact unitChainCtx_real kDepth | p2 => exact emptyCtx_real)
      (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun _ => hL_lam) (by decide)
    let V1 := setNodeV V st.nextId fL
    rcases ih st1 V1 h1.1 with ⟨V2, hI2, hle2, hold2, hroot2, hplug2, henv2⟩
    have hlid_lt2 : st.nextId < resB.2.2.nextId := Nat.lt_of_lt_of_le h1.2.2.2 hle2
    have hV2_lid : ∀ sl, V2 (.node st.nextId sl) = fL sl := fun sl => by
      rw [hold2 st.nextId h1.2.2.2 sl]; simp [V1, setNodeV]
    have hstep3 : CompileCtxInv p3.2 V2 ∧ p3.2.nextId = resB.2.2.nextId ∧
        (∀ e ∈ p3.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < p3.2.nextId) ∧ V2 e.2.1 = EmptyCtx) := by
      dsimp only [p3]
      cases hbp : resB.1 with
      | port ep =>
        dsimp only; have hp := hplug2 ep hbp
        refine ⟨addWire_compileCtxInv _ V2 hI2 ep (.node st.nextId .p2) PosHomeo.id
                  hp.1 (fun _ h => by cases h) hp.2.1 (fun id sl h => by cases h; exact hlid_lt2)
                  isExpanding_id (fun c => by rw [mapCtx_id, hp.2.2, hV2_lid .p2]),
                rfl, henv2⟩
      | var k =>
        dsimp only; refine ⟨hI2, rfl, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨fun _ h => (nomatch h), fun id sl h => by cases h; exact hlid_lt2, hV2_lid .p2⟩
        · exact henv2 e hrest
    rcases hstep3 with ⟨hI3, hnid3, henv3⟩
    have hbound : ∀ u ∈ boundUses, (∀ k, u.1 ≠ .sock k) ∧ (∀ id sl, u.1 = .node id sl → id < p3.2.nextId) ∧ V2 u.1 = EmptyCtx := by
      intro u hu
      rcases List.mem_filterMap.mp hu with ⟨e, he, hfm⟩
      by_cases he0 : e.1 = 0
      · rw [if_pos he0] at hfm; cases hfm; exact henv3 e he
      · rw [if_neg he0] at hfm; cases hfm
    have hwv := wireVarUsesOp_compileCtxInv (.node st.nextId .p1) boundUses p3.2 V2 hI3
      (fun _ h => by cases h) (fun id sl h => by cases h; rw [hnid3]; exact hlid_lt2)
      (hV2_lid .p1) hbound
    rcases hwv with ⟨V4, hI4, hle4, hold4, hroot4⟩
    have hle_tot : st.nextId ≤ (wireVarUsesOp (.node st.nextId .p1) boundUses p3.2).nextId :=
      Nat.le_trans (Nat.le_of_lt hlid_lt2) (by rw [← hnid3]; exact hle4)
    refine ⟨V4, hI4, hle_tot, ?_, hroot4.trans (hroot2.trans h1.2.2.1), ?_, ?_⟩
    · intro id hid sl
      exact (hold4 id (by rw [hnid3]; exact Nat.lt_trans hid hlid_lt2) sl).trans
        ((hold2 id (Nat.lt_trans hid h1.2.2.2) sl).trans (h1.2.1 id hid sl))
    · intro ep hep; cases hep
      refine ⟨fun _ h => (nomatch h), fun id sl h => by cases h; exact Nat.lt_of_lt_of_le (by rw [hnid3]; exact hlid_lt2) hle4, ?_⟩
      show V4 (.node st.nextId .p0) = EmptyCtx
      rw [hold4 st.nextId (by rw [hnid3]; exact hlid_lt2) .p0, hV2_lid .p0]
    · intro e he
      rcases List.mem_filterMap.mp he with ⟨e0, he0, hfm⟩
      by_cases h0 : e0.1 = 0
      · rw [if_pos h0] at hfm; cases hfm
      · rw [if_neg h0] at hfm; cases hfm
        have h3 := henv3 e0 he0
        refine ⟨h3.1, fun id sl h => Nat.lt_of_lt_of_le (h3.2.1 id sl h) hle4, ?_⟩
        cases hep : e0.2.1 with
        | root => rw [hroot4]; have := h3.2.2; rwa [hep] at this
        | sock sid => exact False.elim (h3.1 sid hep)
        | node id sl =>
          rw [hold4 id (h3.2.1 id sl hep) sl]; have := h3.2.2; rwa [hep] at this
  | app fn arg ihf iha =>
    intro st V hI
    dsimp only [compileOpRec]
    have h1 := addNode_compileCtxInv st V hI (.negTag .app) 0 (fun _ => EmptyCtx)
      (fun _ => emptyCtx_wf) (fun _ => emptyCtx_swap) (fun _ => emptyCtx_real)
      (fun h => by rcases h with h | h <;> cases h)
      (fun _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩) (fun h => by cases h) (by decide)
    let st1 := (st.addNode (.negTag .app) 0).1
    let V1 := setNodeV V st.nextId (fun _ => EmptyCtx)
    rcases ihf st1 V1 h1.1 with ⟨V2, hI2, hle2, hold2, hroot2, hplug2, henv2⟩
    let resF := compileOpRec fn st1
    rcases iha resF.2.2 V2 hI2 with ⟨V3, hI3, hle3, hold3, hroot3, hplug3, henv3⟩
    let resA := compileOpRec arg resF.2.2
    have haid_lt2 : st.nextId < resF.2.2.nextId := Nat.lt_of_lt_of_le h1.2.2.2 hle2
    have haid_lt3 : st.nextId < resA.2.2.nextId := Nat.lt_of_lt_of_le haid_lt2 hle3
    have hV3_aid : ∀ sl, V3 (.node st.nextId sl) = EmptyCtx := fun sl => by
      rw [hold3 st.nextId haid_lt2 sl, hold2 st.nextId h1.2.2.2 sl]; simp [V1, setNodeV]
    have hV3_eq2 : ∀ ep, (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < resF.2.2.nextId) → V3 ep = V2 ep := by
      intro ep hns hlt; cases ep with
      | root => exact hroot3
      | sock sid => exact False.elim (hns sid rfl)
      | node id sl => exact hold3 id (hlt id sl rfl) sl
    let p4 := match resF.1 with
      | .port ep => (resF.2.1, resA.2.2.addWire ep (.node st.nextId .p0) PosHomeo.id)
      | .var k => ((k, .node st.nextId .p0, 0) :: resF.2.1, resA.2.2)
    have hstep4 : CompileCtxInv p4.2 V3 ∧ p4.2.nextId = resA.2.2.nextId ∧
        (∀ e ∈ p4.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < p4.2.nextId) ∧ V3 e.2.1 = EmptyCtx) := by
      dsimp only [p4]
      cases hfp : resF.1 with
      | port ep =>
        dsimp only; have hp := hplug2 ep hfp
        refine ⟨addWire_compileCtxInv resA.2.2 V3 hI3 ep (.node st.nextId .p0) PosHomeo.id
                  hp.1 (fun _ h => by cases h) (fun id sl h => Nat.lt_of_lt_of_le (hp.2.1 id sl h) hle3)
                  (fun id sl h => by cases h; exact haid_lt3) isExpanding_id
                  (fun c => by rw [mapCtx_id, hV3_eq2 ep hp.1 hp.2.1, hp.2.2, hV3_aid .p0]),
                rfl, fun e he => ?_⟩
        have he2 := henv2 e he
        exact ⟨he2.1, fun id sl h => Nat.lt_of_lt_of_le (he2.2.1 id sl h) hle3, by rw [hV3_eq2 _ he2.1 he2.2.1, he2.2.2]⟩
      | var k =>
        dsimp only; refine ⟨hI3, rfl, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨fun _ h => (nomatch h), fun id sl h => by cases h; exact haid_lt3, hV3_aid .p0⟩
        · have he2 := henv2 e hrest
          exact ⟨he2.1, fun id sl h => Nat.lt_of_lt_of_le (he2.2.1 id sl h) hle3, by rw [hV3_eq2 _ he2.1 he2.2.1, he2.2.2]⟩
    rcases hstep4 with ⟨hI4, hnid4, henv4⟩
    let p5 := match resA.1 with
      | .port ep => (resA.2.1, p4.2.addWire ep (.node st.nextId .p1) PosHomeo.id)
      | .var k => ((k, .node st.nextId .p1, 0) :: resA.2.1, p4.2)
    have hstep5 : CompileCtxInv p5.2 V3 ∧ p5.2.nextId = resA.2.2.nextId ∧
        (∀ e ∈ p5.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < p5.2.nextId) ∧ V3 e.2.1 = EmptyCtx) := by
      dsimp only [p5]
      cases hap : resA.1 with
      | port ep =>
        dsimp only; have hp := hplug3 ep hap
        refine ⟨addWire_compileCtxInv p4.2 V3 hI4 ep (.node st.nextId .p1) PosHomeo.id
                  hp.1 (fun _ h => by cases h) (fun id sl h => by rw [hnid4]; exact hp.2.1 id sl h)
                  (fun id sl h => by cases h; rw [hnid4]; exact haid_lt3) isExpanding_id
                  (fun c => by rw [mapCtx_id, hp.2.2, hV3_aid .p1]),
                hnid4, fun e he => ?_⟩
        have he3 := henv3 e he
        exact ⟨he3.1, fun id sl h => by show id < p4.2.nextId; rw [hnid4]; exact he3.2.1 id sl h, he3.2.2⟩
      | var k =>
        dsimp only; refine ⟨hI4, hnid4, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨fun _ h => (nomatch h), fun id sl h => by cases h; rw [hnid4]; exact haid_lt3, hV3_aid .p1⟩
        · have he3 := henv3 e hrest
          exact ⟨he3.1, fun id sl h => by rw [hnid4]; exact he3.2.1 id sl h, he3.2.2⟩
    rcases hstep5 with ⟨hI5, hnid5, henv5⟩
    refine ⟨V3, hI5, by show st.nextId ≤ p5.2.nextId; rw [hnid5]; exact Nat.le_of_lt haid_lt3, ?_, hroot3.trans (hroot2.trans h1.2.2.1), ?_, ?_⟩
    · intro id hid sl; exact (hold3 id (Nat.lt_trans hid haid_lt2) sl).trans ((hold2 id (Nat.lt_trans hid h1.2.2.2) sl).trans (h1.2.1 id hid sl))
    · intro ep hep; cases hep
      exact ⟨fun _ h => (nomatch h), fun id sl h => by cases h; show st.nextId < p5.2.nextId; rw [hnid5]; exact haid_lt3, hV3_aid .p2⟩
    · intro e he; rcases List.mem_append.mp he with h1' | h2'
      · have h := henv4 e h1'; exact ⟨h.1, fun id sl heq => by show id < p5.2.nextId; rw [hnid5, ← hnid4]; exact h.2.1 id sl heq, h.2.2⟩
      · exact henv5 e h2'

/-- **SECTION 3 HEADLINE 4 (`theorem_translateOpNet_fullHalfBarrierInv`)**:
    EVERY closed UTLC term `ct : ClosedTerm` compiles via `translateOpNet ct` to an `OpNet`
    satisfying ALL operational invariants SIMULTANEOUSLY:
      `OpNetFreshWF ∧ FanTowerConsistent ∧ PosFanHasDupLam ∧ HasOpNetContextTyping ∧
       PosFanBetaGeOne ∧ PosFanWireBetaGeOne ∧ LamBinderWireGeOne`! -/
theorem theorem_translateOpNet_fullHalfBarrierInv (ct : ClosedTerm) :
    let net := translateOpNet ct
    OpNetFreshWF net ∧ FanTowerConsistent net ∧ PosFanHasDupLam net ∧ HasOpNetContextTyping net ∧
    PosFanBetaGeOne net ∧ PosFanWireBetaGeOne net ∧ LamBinderWireGeOne net := by
  have hI0 : CompileCtxInv ⟨[], [], 0, 1⟩ (fun _ => EmptyCtx) :=
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ => emptyCtx_wf), (fun _ => emptyCtx_swap),
     (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rcases compileOpRec_compileCtxInv ct.term ⟨[], [], 0, 1⟩ (fun _ => EmptyCtx) hI0 with
    ⟨V, hI, _, _, hroot, hplug, _⟩
  have hfinal : CompileCtxInv
      (match (compileOpRec ct.term ⟨[], [], 0, 1⟩).1 with
       | .port ep => (compileOpRec ct.term ⟨[], [], 0, 1⟩).2.2.addWire ep .root PosHomeo.id
       | .var _ => (compileOpRec ct.term ⟨[], [], 0, 1⟩).2.2) V := by
    cases hp : (compileOpRec ct.term ⟨[], [], 0, 1⟩).1 with
    | port ep =>
      have he := hplug ep hp
      exact addWire_compileCtxInv _ V hI ep .root PosHomeo.id he.1 (fun _ h => by cases h) he.2.1
        (fun _ _ h => by cases h) isExpanding_id (fun c => by rw [mapCtx_id, he.2.2, hroot])
    | var _ => exact hI
  refine ⟨⟨hfinal.idLt, hfinal.nodup, hfinal.noSock, hfinal.wireLt⟩,
          fun nd hnd ht t => by rcases hfinal.fanId nd hnd ht with ⟨hfw, hbj, htw⟩; rw [hfw, hbj, htw]; rfl,
          fun nd hnd ht => False.elim (hfinal.noPosF nd hnd ht),
          ⟨⟨V, hfinal.wfCtx, hfinal.swapClosed, hfinal.wireLaw, hfinal.fanLaw, hfinal.appLaw, hfinal.lamLaw, hfinal.realizable⟩⟩,
          fun nd hnd ht => False.elim (hfinal.noPosF nd hnd ht),
          fun nd hnd ht _ _ _ => False.elim (hfinal.noPosF nd hnd ht),
          fun _ _ _ e he _ => hfinal.expW e he PosRat.one⟩

/-! ### Part 3B.1: `ExactPortSlackCert` & UNCONDITIONAL ALL-`9/9`-Rules Preservation -/

private theorem mem_cons4 {α : Type} {a b c d x : α} {xs : List α}
    (h : x ∈ a :: b :: c :: d :: xs) : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x ∈ xs := by
  simp only [List.mem_cons] at h; exact h

private theorem mem_cons8 {α : Type} {a1 a2 a3 a4 a5 a6 a7 a8 x : α} {xs : List α}
    (h : x ∈ a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: xs) :
    x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 ∨ x = a5 ∨ x = a6 ∨ x = a7 ∨ x = a8 ∨ x ∈ xs := by
  simp only [List.mem_cons] at h; exact h

def portFloor (slack : PortEndpoint → Nat) (ep : PortEndpoint) : PosRat :=
  PosRat.addNat (slack ep) PosRat.one

theorem one_le_portFloor (slack : PortEndpoint → Nat) (ep : PortEndpoint) :
    PosRat.one ≤ portFloor slack ep :=
  PosRat.le_addNat (slack ep) PosRat.one

theorem portFloor_succ_eq (k : Nat) :
    PosRat.addNat (k + 1) PosRat.one = PosRat.addNat 1 (PosRat.addNat k PosRat.one) := by
  rw [PosRat.addNat_add]
  have h : k + 1 = 1 + k := by omega
  rw [h]

structure ExactPortSlackCert (net : OpNet) where
  slack     : PortEndpoint → Nat
  wireSlack : ∀ e ∈ net.wires, e.weight.fwd (portFloor slack e.src) = portFloor slack e.dst
  fanSlack  : ∀ nd ∈ net.nodes, isFanTag nd.tag →
                slack (.node nd.id .p1) = slack (.node nd.id .p0) ∧
                slack (.node nd.id .p2) = slack (.node nd.id .p0)
  appSlack  : ∀ nd ∈ net.nodes, nd.tag = .negTag .app →
                slack (.node nd.id .p1) = slack (.node nd.id .p0) ∧
                slack (.node nd.id .p2) = slack (.node nd.id .p0)
  lamSlack  : ∀ nd ∈ net.nodes, nd.tag = .posTag .lam →
                slack (.node nd.id .p1) = slack (.node nd.id .p0) + 1 ∧
                slack (.node nd.id .p2) = slack (.node nd.id .p0) + 1

def HasExactPortSlack (net : OpNet) : Prop := Nonempty (ExactPortSlackCert net)

theorem exactPortSlack_wire_ge_one {net : OpNet} (S : ExactPortSlackCert net)
    {e : OpWire} (he : e ∈ net.wires) :
    PosRat.one ≤ e.weight.fwd (portFloor S.slack e.src) := by
  rw [S.wireSlack e he]; exact one_le_portFloor S.slack e.dst

def updateSlack (slack : PortEndpoint → Nat) (uid vid base : Nat)
    (s0 s1 s2 s3 : PortSlot → Nat) : PortEndpoint → Nat
  | .sock 0 => slack (.node uid .p1)
  | .sock 1 => slack (.node uid .p2)
  | .sock 2 => slack (.node vid .p1)
  | .sock 3 => slack (.node vid .p2)
  | .node id sl =>
    if id = base then s0 sl
    else if id = base + 1 then s1 sl
    else if id = base + 2 then s2 sl
    else if id = base + 3 then s3 sl
    else slack (.node id sl)
  | ep => slack ep

private theorem updateSlack_old (slack : PortEndpoint → Nat) (uid vid base : Nat)
    (s0 s1 s2 s3 : PortSlot → Nat) {id : Nat} (hlt : id < base) (sl : PortSlot) :
    updateSlack slack uid vid base s0 s1 s2 s3 (.node id sl) = slack (.node id sl) := by
  unfold updateSlack
  have h0 : id ≠ base := by omega
  have h1 : id ≠ base + 1 := by omega
  have h2 : id ≠ base + 2 := by omega
  have h3 : id ≠ base + 3 := by omega
  simp [h0, h1, h2, h3]

private theorem updateSlack_new0 (slack : PortEndpoint → Nat) (uid vid base : Nat)
    (s0 s1 s2 s3 : PortSlot → Nat) (sl : PortSlot) :
    updateSlack slack uid vid base s0 s1 s2 s3 (.node base sl) = s0 sl := by
  unfold updateSlack; exact if_pos rfl

private theorem updateSlack_new1 (slack : PortEndpoint → Nat) (uid vid base : Nat)
    (s0 s1 s2 s3 : PortSlot → Nat) (sl : PortSlot) :
    updateSlack slack uid vid base s0 s1 s2 s3 (.node (base + 1) sl) = s1 sl := by
  unfold updateSlack; dsimp only
  have h0 : base + 1 ≠ base := Nat.ne_of_gt (Nat.lt_succ_self base)
  rw [if_neg h0, if_pos rfl]

private theorem updateSlack_new2 (slack : PortEndpoint → Nat) (uid vid base : Nat)
    (s0 s1 s2 s3 : PortSlot → Nat) (sl : PortSlot) :
    updateSlack slack uid vid base s0 s1 s2 s3 (.node (base + 2) sl) = s2 sl := by
  unfold updateSlack; dsimp only
  have h0 : base + 2 ≠ base := by omega
  have h1 : base + 2 ≠ base + 1 := by omega
  rw [if_neg h0, if_neg h1, if_pos rfl]

private theorem updateSlack_new3 (slack : PortEndpoint → Nat) (uid vid base : Nat)
    (s0 s1 s2 s3 : PortSlot → Nat) (sl : PortSlot) :
    updateSlack slack uid vid base s0 s1 s2 s3 (.node (base + 3) sl) = s3 sl := by
  unfold updateSlack; dsimp only
  have h0 : base + 3 ≠ base := by omega
  have h1 : base + 3 ≠ base + 1 := by omega
  have h2 : base + 3 ≠ base + 2 := by omega
  rw [if_neg h0, if_neg h1, if_neg h2, if_pos rfl]

private theorem updateSlack_detachAux4 (slack : PortEndpoint → Nat) (uid vid base : Nat)
    (s0 s1 s2 s3 : PortSlot → Nat) (ep : PortEndpoint)
    (hnoSock : ∀ k : Nat, ep ≠ .sock k) (hlt : ∀ id sl, ep = .node id sl → id < base) :
    updateSlack slack uid vid base s0 s1 s2 s3 (detachAux4 uid vid ep) = slack ep := by
  unfold detachAux4
  by_cases h0 : ep == .node uid .p1
  · rw [if_pos h0, beq_iff_eq.mp h0]; rfl
  · rw [if_neg h0]
    by_cases h1 : ep == .node uid .p2
    · rw [if_pos h1, beq_iff_eq.mp h1]; rfl
    · rw [if_neg h1]
      by_cases h2 : ep == .node vid .p1
      · rw [if_pos h2, beq_iff_eq.mp h2]; rfl
      · rw [if_neg h2]
        by_cases h3 : ep == .node vid .p2
        · rw [if_pos h3, beq_iff_eq.mp h3]; rfl
        · rw [if_neg h3]
          cases ep with
          | root => rfl
          | sock sid => exact False.elim (hnoSock sid rfl)
          | node id sl => exact updateSlack_old slack uid vid base s0 s1 s2 s3 (hlt id sl rfl) sl

private theorem contractSockets4Op_wireSlack (ws : List OpWire) (slack : PortEndpoint → Nat)
    (hws : ∀ e ∈ ws, e.weight.fwd (portFloor slack e.src) = portFloor slack e.dst) :
    ∀ e ∈ contractSockets4Op ws, e.weight.fwd (portFloor slack e.src) = portFloor slack e.dst :=
  contractSockets4Op_rel ws
    (fun a b w => w.fwd (portFloor slack a) = portFloor slack b)
    (fun _ a b w1 w2 h1 h2 => by change w2.fwd (w1.fwd (portFloor slack a)) = portFloor slack b; rw [h1, h2]) hws

private theorem baseWires_fresh_and_slackLaw (net : OpNet) (hW : OpNetFreshWF net) (S : ExactPortSlackCert net)
    (uid vid : Nat) (s0 s1 s2 s3 : PortSlot → Nat) (extra : Nat) :
    let sl' := updateSlack S.slack uid vid net.nextId s0 s1 s2 s3
    let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    (∀ e ∈ bw, e.weight.fwd (portFloor sl' e.src) = portFloor sl' e.dst) ∧
    (∀ e ∈ bw, ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) ∧
    (∀ e ∈ bw, (∀ id sl, e.src = .node id sl → id < net.nextId + extra) ∧
               (∀ id sl, e.dst = .node id sl → id < net.nextId + extra)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 : e0 ∈ net.wires := (List.mem_filter.mp he0f).1
    have hns := hW.noSock e0 he0; have hlt := hW.wireLt e0 he0
    dsimp only [portFloor]
    rw [updateSlack_detachAux4 S.slack uid vid net.nextId s0 s1 s2 s3 e0.src (fun k => (hns k).1) hlt.1,
        updateSlack_detachAux4 S.slack uid vid net.nextId s0 s1 s2 s3 e0.dst (fun k => (hns k).2) hlt.2]
    exact S.wireSlack e0 he0
  · intro e he k hk
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have hns := hW.noSock e0 (List.mem_filter.mp he0f).1 k
    have haux : ∀ ep, ep ≠ .sock k → detachAux4 uid vid ep ≠ .sock k := by
      intro ep hep; unfold detachAux4
      split
      · intro h; cases h; omega
      · split
        · intro h; cases h; omega
        · split
          · intro h; cases h; omega
          · split
            · intro h; cases h; omega
            · exact hep
    exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have hlt := hW.wireLt e0 (List.mem_filter.mp he0f).1
    have haux : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) →
        ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId + extra := by
      intro ep hep id sl hdet; unfold detachAux4 at hdet
      split at hdet
      · cases hdet
      · split at hdet
        · cases hdet
        · split at hdet
          · cases hdet
          · split at hdet
            · cases hdet
            · have := hep id sl hdet; omega
    exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩

/-- **SECTION 3B HEADLINE 1 (`theorem_stepOpNet_all9_preserves_exactPortSlack`)**:
    UNCONDITIONAL ALL-`9/9`-RULES PRESERVATION OF `ExactPortSlackCert`!
    For EVERY `bridgeOf` satisfying `BridgeExactShift bridgeOf` (BOTH `BF` AND `NB`!)
    and EVERY `(uid, vid : Nat)` — INCLUDING arbitrary non-linear `beta`, contracting
    `w(1) < 1` `beta`, and arbitrary `dl >= 1` vs `dl >= 1` `dup_comm` — `stepOpNet`
    UNCONDITIONALLY preserves:
      `OpNetFreshWF ∧ FanTowerConsistent ∧ PosFanHasDupLam ∧ HasExactPortSlack`! -/
private theorem slack_mkOld (net : OpNet) (hW : OpNetFreshWF net) (S : ExactPortSlackCert net)
    (uid vid : Nat) (s0 s1 s2 s3 : PortSlot → Nat) :
    let bn := removeOpNodes uid vid net.nodes
    let sl' := updateSlack S.slack uid vid net.nextId s0 s1 s2 s3
    (∀ nd ∈ bn, isFanTag nd.tag → sl' (.node nd.id .p1) = sl' (.node nd.id .p0) ∧ sl' (.node nd.id .p2) = sl' (.node nd.id .p0)) ∧
    (∀ nd ∈ bn, nd.tag = .negTag .app → sl' (.node nd.id .p1) = sl' (.node nd.id .p0) ∧ sl' (.node nd.id .p2) = sl' (.node nd.id .p0)) ∧
    (∀ nd ∈ bn, nd.tag = .posTag .lam → sl' (.node nd.id .p1) = sl' (.node nd.id .p0) + 1 ∧ sl' (.node nd.id .p2) = sl' (.node nd.id .p0) + 1) := by
  dsimp only
  have hbnLt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId :=
    fun nd h => hW.idLt nd (List.mem_filter.mp h).1
  have hold : ∀ nd ∈ removeOpNodes uid vid net.nodes, ∀ sl,
      updateSlack S.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id sl) = S.slack (.node nd.id sl) :=
    fun nd h sl => updateSlack_old S.slack uid vid net.nextId s0 s1 s2 s3 (hbnLt nd h) sl
  refine ⟨fun nd h ht => by rw [hold nd h .p1, hold nd h .p2, hold nd h .p0]; exact S.fanSlack nd (List.mem_filter.mp h).1 ht,
          fun nd h ht => by rw [hold nd h .p1, hold nd h .p2, hold nd h .p0]; exact S.appSlack nd (List.mem_filter.mp h).1 ht,
          fun nd h ht => by rw [hold nd h .p1, hold nd h .p2, hold nd h .p0]; exact S.lamSlack nd (List.mem_filter.mp h).1 ht⟩

private theorem slack_h4fresh (net : OpNet) (hW : OpNetFreshWF net) (uid vid : Nat)
    (tg0 tg1 tg2 tg3 : NodeTag) (o0 o1 o2 o3 : Nat) (fw0 fw1 fw2 fw3 : PosHomeo)
    (bj0 bj1 bj2 bj3 : Nat) (tw0 tw1 tw2 tw3 : List FanStep) :
    let ns : List OpNode :=
      ⟨net.nextId, tg0, o0, fw0, bj0, tw0⟩ ::
      ⟨net.nextId + 1, tg1, o1, fw1, bj1, tw1⟩ ::
      ⟨net.nextId + 2, tg2, o2, fw2, bj2, tw2⟩ ::
      ⟨net.nextId + 3, tg3, o3, fw3, bj3, tw3⟩ :: removeOpNodes uid vid net.nodes
    (∀ nd ∈ ns, nd.id < net.nextId + 4) ∧
    (∀ a ∈ ns, ∀ b ∈ ns, a.id = b.id → a = b) := by
  have hbnLt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId :=
    fun nd h => hW.idLt nd (List.mem_filter.mp h).1
  constructor
  · intro nd hnd
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · have := hbnLt nd h4; omega
  · intro a ha b hb heq
    rcases mem_cons4 ha with rfl | rfl | rfl | rfl | ha4 <;>
    rcases mem_cons4 hb with rfl | rfl | rfl | rfl | hb4 <;>
    first
    | rfl
    | (dsimp only at heq; exfalso; omega)
    | (have := hbnLt b hb4; dsimp only at heq; exfalso; omega)
    | (have := hbnLt a ha4; dsimp only at heq; exfalso; omega)
    | exact hW.nodup a (List.mem_filter.mp ha4).1 b (List.mem_filter.mp hb4).1 heq

private theorem slack_case_LN (bridgeOf : Nat → PosHomeo → PosHomeo)
    (net : OpNet) (hW : OpNetFreshWF net) (hT : FanTowerConsistent net) (hP : PosFanHasDupLam net)
    (S : ExactPortSlackCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .dupNeg) :
    let net' := (stepOpNet bridgeOf net uid vid).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧ HasExactPortSlack net' := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu
  obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have huid : u.id = uid := beq_iff_eq.mp hbu
  have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hwm : em.weight.fwd (portFloor S.slack (.node uid .p0)) = portFloor S.slack (.node vid .p0) := by
    have h := S.wireSlack em hem; rwa [hmsrc, hmdst] at h
  have hbnT : ∀ nd ∈ removeOpNodes uid vid net.nodes, isFanTag nd.tag → ∀ t, nd.fanWire.fwd t = (evalFanTower (iterateHomeo genx nd.baseJ) nd.tower).fwd t :=
    fun nd h ht => hT nd (List.mem_filter.mp h).1 ht
  have hbnP : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .posTag .dupPos → 1 ≤ nd.dl :=
    fun nd h ht => hP nd (List.mem_filter.mp h).1 ht
  dsimp only; unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  -- **RULE `LN` (`lam` vs `dupNeg`)**:
  dsimp only
  have hL := S.lamSlack u hu hut; rw [huid] at hL
  have hN := S.fanSlack v hv (Or.inr hvt); rw [hvid] at hN
  let ku := S.slack (.node uid .p0)
  let slL : PortSlot → Nat := fun sl => match sl with | .p0 => ku | .p1 => ku + 1 | .p2 => ku + 1
  let slF : PortSlot → Nat := fun _ => ku + 1
  let sl' := updateSlack S.slack uid vid net.nextId slL slL slF slF
  have hbw := baseWires_fresh_and_slackLaw net hW S uid vid slL slL slF slF 4
  have hold := slack_mkOld net hW S uid vid slL slL slF slF
  have hS0 : ∀ sl, sl' (.node net.nextId sl) = slL sl := fun sl => updateSlack_new0 S.slack uid vid net.nextId slL slL slF slF sl
  have hS1 : ∀ sl, sl' (.node (net.nextId + 1) sl) = slL sl := fun sl => updateSlack_new1 S.slack uid vid net.nextId slL slL slF slF sl
  have hS2 : ∀ sl, sl' (.node (net.nextId + 2) sl) = ku + 1 := fun sl => updateSlack_new2 S.slack uid vid net.nextId slL slL slF slF sl
  have hS3 : ∀ sl, sl' (.node (net.nextId + 3) sl) = ku + 1 := fun sl => updateSlack_new3 S.slack uid vid net.nextId slL slL slF slF sl
  have hfr := slack_h4fresh net hW uid vid (.posTag .lam) (.posTag .lam) (.posTag .dupPos) (.negTag .dupNeg)
    0 0 v.origin v.origin PosHomeo.id PosHomeo.id (dupLamFan v.fanWire em.weight) (dupLamFan v.fanWire em.weight)
    0 0 v.baseJ v.baseJ [] [] (FanStep.dupLam em.weight :: v.tower) (FanStep.dupLam em.weight :: v.tower)
  have hTnew : ∀ t, (dupLamFan v.fanWire em.weight).fwd t =
      (evalFanTower (iterateHomeo genx v.baseJ) (FanStep.dupLam em.weight :: v.tower)).fwd t := by
    intro t
    change (liftHomeo (PosHomeo.comp v.fanWire em.weight.inv)).fwd (genx.fwd t) =
           (liftHomeo (PosHomeo.comp (evalFanTower (iterateHomeo genx v.baseJ) v.tower) em.weight.inv)).fwd (genx.fwd t)
    have hvT := hT v hv (Or.inr hvt)
    have hsub : ∀ x, (PosHomeo.comp v.fanWire em.weight.inv).fwd x =
        (PosHomeo.comp (evalFanTower (iterateHomeo genx v.baseJ) v.tower) em.weight.inv).fwd x :=
      fun x => by change em.weight.bwd (v.fanWire.fwd x) = em.weight.bwd _; rw [hvT x]
    unfold liftHomeo; dsimp only
    by_cases h1 : genx.fwd t ≤ PosRat.one <;> simp [h1, hsub]
  refine ⟨⟨hfr.1, hfr.2, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩, ?_, ?_, ⟨⟨sl', contractSockets4Op_wireSlack _ sl' ?_, ?_, ?_, ?_⟩⟩⟩
  · intro e he k hk
    rcases mem_cons8 he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
    · exact ⟨fun h => (nomatch h), fun h => by cases h; omega⟩
    · exact ⟨fun h => (nomatch h), fun h => by cases h; omega⟩
    · exact ⟨fun h => (nomatch h), fun h => by cases h; omega⟩
    · exact ⟨fun h => by cases h; omega, fun h => (nomatch h)⟩
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · exact hbw.2.1 e h8 k hk
  · intro e he
    rcases mem_cons8 he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => (nomatch h)⟩
    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => (nomatch h)⟩
    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => (nomatch h)⟩
    · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by cases h; dsimp only; omega⟩
    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
    · exact hbw.2.2 e h8
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · rcases ht with h | h <;> cases h
    · rcases ht with h | h <;> cases h
    · exact hTnew
    · exact hTnew
    · exact hbnT nd h4 ht
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · cases ht
    · cases ht
    · dsimp only [OpNode.dl, dupLamCount]; omega
    · cases ht
    · exact hbnP nd h4 ht
  · intro e he
    rcases mem_cons8 he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
    · dsimp only [portFloor]; rw [hS0 .p0]; change em.weight.fwd (PosRat.addNat ku PosRat.one) = PosRat.addNat (S.slack (.node vid .p1)) PosRat.one; rw [hN.1]; exact hwm
    · dsimp only [portFloor]; rw [hS1 .p0]; change em.weight.fwd (PosRat.addNat ku PosRat.one) = PosRat.addNat (S.slack (.node vid .p2)) PosRat.one; rw [hN.2]; exact hwm
    · dsimp only [portFloor, PosHomeo.id]; rw [hS2 .p0]; change PosRat.addNat (ku + 1) PosRat.one = PosRat.addNat (S.slack (.node uid .p1)) PosRat.one; rw [hL.1]
    · dsimp only [portFloor, PosHomeo.id]; rw [hS3 .p0]; change PosRat.addNat (S.slack (.node uid .p2)) PosRat.one = PosRat.addNat (ku + 1) PosRat.one; rw [hL.2]
    · dsimp only [portFloor, PosHomeo.id]; rw [hS0 .p1, hS2 .p1]
    · dsimp only [portFloor, PosHomeo.id]; rw [hS1 .p1, hS2 .p2]
    · dsimp only [portFloor, PosHomeo.id]; rw [hS3 .p1, hS0 .p2]
    · dsimp only [portFloor, PosHomeo.id]; rw [hS3 .p2, hS1 .p2]
    · exact hbw.1 e h8
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · rcases ht with h | h <;> cases h
    · rcases ht with h | h <;> cases h
    · exact ⟨by rw [hS2 .p1, hS2 .p0], by rw [hS2 .p2, hS2 .p0]⟩
    · exact ⟨by rw [hS3 .p1, hS3 .p0], by rw [hS3 .p2, hS3 .p0]⟩
    · exact hold.1 nd h4 ht
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · cases ht
    · cases ht
    · cases ht
    · cases ht
    · exact hold.2.1 nd h4 ht
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · exact ⟨by rw [hS0 .p1, hS0 .p0], by rw [hS0 .p2, hS0 .p0]⟩
    · exact ⟨by rw [hS1 .p1, hS1 .p0], by rw [hS1 .p2, hS1 .p0]⟩
    · cases ht
    · cases ht
    · exact hold.2.2 nd h4 ht

private theorem slack_case_PA (bridgeOf : Nat → PosHomeo → PosHomeo)
    (net : OpNet) (hW : OpNetFreshWF net) (hT : FanTowerConsistent net) (hP : PosFanHasDupLam net)
    (S : ExactPortSlackCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .app) :
    let net' := (stepOpNet bridgeOf net uid vid).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧ HasExactPortSlack net' := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu
  obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have huid : u.id = uid := beq_iff_eq.mp hbu
  have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hwm : em.weight.fwd (portFloor S.slack (.node uid .p0)) = portFloor S.slack (.node vid .p0) := by
    have h := S.wireSlack em hem; rwa [hmsrc, hmdst] at h
  have hbnT : ∀ nd ∈ removeOpNodes uid vid net.nodes, isFanTag nd.tag → ∀ t, nd.fanWire.fwd t = (evalFanTower (iterateHomeo genx nd.baseJ) nd.tower).fwd t :=
    fun nd h ht => hT nd (List.mem_filter.mp h).1 ht
  have hbnP : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .posTag .dupPos → 1 ≤ nd.dl :=
    fun nd h ht => hP nd (List.mem_filter.mp h).1 ht
  dsimp only; unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  -- **RULE `PA` (`dupPos` vs `app`)**:
  dsimp only
  have hU := S.fanSlack u hu (Or.inl hut); rw [huid] at hU
  have hA := S.appSlack v hv hvt; rw [hvid] at hA
  let kv := S.slack (.node vid .p0)
  let slV : PortSlot → Nat := fun _ => kv
  let sl' := updateSlack S.slack uid vid net.nextId slV slV slV slV
  have hbw := baseWires_fresh_and_slackLaw net hW S uid vid slV slV slV slV 4
  have hold := slack_mkOld net hW S uid vid slV slV slV slV
  have hS0 : ∀ sl, sl' (.node net.nextId sl) = kv := fun sl => updateSlack_new0 S.slack uid vid net.nextId slV slV slV slV sl
  have hS1 : ∀ sl, sl' (.node (net.nextId + 1) sl) = kv := fun sl => updateSlack_new1 S.slack uid vid net.nextId slV slV slV slV sl
  have hS2 : ∀ sl, sl' (.node (net.nextId + 2) sl) = kv := fun sl => updateSlack_new2 S.slack uid vid net.nextId slV slV slV slV sl
  have hS3 : ∀ sl, sl' (.node (net.nextId + 3) sl) = kv := fun sl => updateSlack_new3 S.slack uid vid net.nextId slV slV slV slV sl
  have hfr := slack_h4fresh net hW uid vid (.negTag .app) (.negTag .app) (.negTag .dupNeg) (.posTag .dupPos)
    0 0 u.origin u.origin PosHomeo.id PosHomeo.id (PosHomeo.comp u.fanWire em.weight) (PosHomeo.comp u.fanWire em.weight)
    0 0 u.baseJ u.baseJ [] [] (FanStep.dupCommP em.weight :: u.tower) (FanStep.dupCommP em.weight :: u.tower)
  have hTnew : ∀ t, (PosHomeo.comp u.fanWire em.weight).fwd t =
      (evalFanTower (iterateHomeo genx u.baseJ) (FanStep.dupCommP em.weight :: u.tower)).fwd t :=
    fun t => by change em.weight.fwd (u.fanWire.fwd t) = em.weight.fwd _; rw [hT u hu (Or.inl hut) t]
  refine ⟨⟨hfr.1, hfr.2, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩, ?_, ?_, ⟨⟨sl', contractSockets4Op_wireSlack _ sl' ?_, ?_, ?_, ?_⟩⟩⟩
  · intro e he k hk
    rcases mem_cons8 he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
    · exact ⟨fun h => by cases h; omega, fun h => (nomatch h)⟩
    · exact ⟨fun h => by cases h; omega, fun h => (nomatch h)⟩
    · exact ⟨fun h => by cases h; omega, fun h => (nomatch h)⟩
    · exact ⟨fun h => (nomatch h), fun h => by cases h; omega⟩
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
    · exact hbw.2.1 e h8 k hk
  · intro e he
    rcases mem_cons8 he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
    · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by cases h; dsimp only; omega⟩
    · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by cases h; dsimp only; omega⟩
    · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by cases h; dsimp only; omega⟩
    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => (nomatch h)⟩
    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
    · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
    · exact hbw.2.2 e h8
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · rcases ht with h | h <;> cases h
    · rcases ht with h | h <;> cases h
    · exact hTnew
    · exact hTnew
    · exact hbnT nd h4 ht
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · cases ht
    · cases ht
    · cases ht
    · exact hP u hu hut
    · exact hbnP nd h4 ht
  · intro e he
    rcases mem_cons8 he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
    · dsimp only [portFloor]; rw [hS0 .p0]; change em.weight.fwd (PosRat.addNat (S.slack (.node uid .p1)) PosRat.one) = PosRat.addNat kv PosRat.one; rw [hU.1]; exact hwm
    · dsimp only [portFloor]; rw [hS1 .p0]; change em.weight.fwd (PosRat.addNat (S.slack (.node uid .p2)) PosRat.one) = PosRat.addNat kv PosRat.one; rw [hU.2]; exact hwm
    · dsimp only [portFloor, PosHomeo.id]; rw [hS2 .p0]; change PosRat.addNat (S.slack (.node vid .p1)) PosRat.one = PosRat.addNat kv PosRat.one; rw [hA.1]
    · dsimp only [portFloor, PosHomeo.id]; rw [hS3 .p0]; change PosRat.addNat kv PosRat.one = PosRat.addNat (S.slack (.node vid .p2)) PosRat.one; rw [hA.2]
    · dsimp only [portFloor, PosHomeo.id]; rw [hS2 .p1, hS0 .p1]
    · dsimp only [portFloor, PosHomeo.id]; rw [hS2 .p2, hS1 .p1]
    · dsimp only [portFloor, PosHomeo.id]; rw [hS0 .p2, hS3 .p1]
    · dsimp only [portFloor, PosHomeo.id]; rw [hS1 .p2, hS3 .p2]
    · exact hbw.1 e h8
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · rcases ht with h | h <;> cases h
    · rcases ht with h | h <;> cases h
    · exact ⟨by rw [hS2 .p1, hS2 .p0], by rw [hS2 .p2, hS2 .p0]⟩
    · exact ⟨by rw [hS3 .p1, hS3 .p0], by rw [hS3 .p2, hS3 .p0]⟩
    · exact hold.1 nd h4 ht
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · exact ⟨by rw [hS0 .p1, hS0 .p0], by rw [hS0 .p2, hS0 .p0]⟩
    · exact ⟨by rw [hS1 .p1, hS1 .p0], by rw [hS1 .p2, hS1 .p0]⟩
    · cases ht
    · cases ht
    · exact hold.2.1 nd h4 ht
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · cases ht
    · cases ht
    · cases ht
    · cases ht
    · exact hold.2.2 nd h4 ht

private theorem slack_case_PN (bridgeOf : Nat → PosHomeo → PosHomeo)
    (net : OpNet) (hW : OpNetFreshWF net) (hT : FanTowerConsistent net) (hP : PosFanHasDupLam net)
    (S : ExactPortSlackCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg) :
    let net' := (stepOpNet bridgeOf net uid vid).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧ HasExactPortSlack net' := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu
  obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have huid : u.id = uid := beq_iff_eq.mp hbu
  have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hwm : em.weight.fwd (portFloor S.slack (.node uid .p0)) = portFloor S.slack (.node vid .p0) := by
    have h := S.wireSlack em hem; rwa [hmsrc, hmdst] at h
  have hbnT : ∀ nd ∈ removeOpNodes uid vid net.nodes, isFanTag nd.tag → ∀ t, nd.fanWire.fwd t = (evalFanTower (iterateHomeo genx nd.baseJ) nd.tower).fwd t :=
    fun nd h ht => hT nd (List.mem_filter.mp h).1 ht
  have hbnP : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .posTag .dupPos → 1 ≤ nd.dl :=
    fun nd h ht => hP nd (List.mem_filter.mp h).1 ht
  let dS : PortSlot → Nat := fun _ => 0
  have hbnLt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId := fun nd h => hW.idLt nd (List.mem_filter.mp h).1
  have hbnNodup : ∀ a ∈ removeOpNodes uid vid net.nodes, ∀ b ∈ removeOpNodes uid vid net.nodes, a.id = b.id → a = b :=
    fun a ha b hb heq => hW.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 heq
  dsimp only; unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  -- **RULE `PN` (`dup_ann` & `dup_comm` for ALL `dl >= 0`)**:
  dsimp only
  have hU := S.fanSlack u hu (Or.inl hut); rw [huid] at hU
  have hV := S.fanSlack v hv (Or.inr hvt); rw [hvid] at hV
  by_cases hann : em.weight.fwd u.fanPt = v.fanPt
  · rw [if_pos hann]
    let sl' := updateSlack S.slack uid vid net.nextId dS dS dS dS
    have hbw := baseWires_fresh_and_slackLaw net hW S uid vid dS dS dS dS 0
    have hold := slack_mkOld net hW S uid vid dS dS dS dS
    refine ⟨⟨hbnLt, hbnNodup, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
            hbnT, hbnP, ⟨⟨sl', contractSockets4Op_wireSlack _ sl' ?_, hold.1, hold.2.1, hold.2.2⟩⟩⟩
    · intro e he k hk
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
        · exact hbw.2.1 e h2 k hk
    · intro e he
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        · simpa using hbw.2.2 e h2
    · intro e he
      rcases List.mem_cons.mp he with rfl | h1
      · change em.weight.fwd (portFloor S.slack (.node uid .p1)) = portFloor S.slack (.node vid .p1)
        unfold portFloor; rw [hU.1, hV.1]; exact hwm
      · rcases List.mem_cons.mp h1 with rfl | h2
        · change em.weight.fwd (portFloor S.slack (.node uid .p2)) = portFloor S.slack (.node vid .p2)
          unfold portFloor; rw [hU.2, hV.2]; exact hwm
        · exact hbw.1 e h2
  · rw [if_neg hann]
    let ku := S.slack (.node uid .p0); let kv := S.slack (.node vid .p0)
    let slU : PortSlot → Nat := fun _ => ku
    let slV : PortSlot → Nat := fun _ => kv
    let sl' := updateSlack S.slack uid vid net.nextId slU slU slV slV
    have hbw := baseWires_fresh_and_slackLaw net hW S uid vid slU slU slV slV 4
    have hold := slack_mkOld net hW S uid vid slU slU slV slV
    have hS0 : ∀ sl, sl' (.node net.nextId sl) = ku := fun sl => updateSlack_new0 S.slack uid vid net.nextId slU slU slV slV sl
    have hS1 : ∀ sl, sl' (.node (net.nextId + 1) sl) = ku := fun sl => updateSlack_new1 S.slack uid vid net.nextId slU slU slV slV sl
    have hS2 : ∀ sl, sl' (.node (net.nextId + 2) sl) = kv := fun sl => updateSlack_new2 S.slack uid vid net.nextId slU slU slV slV sl
    have hS3 : ∀ sl, sl' (.node (net.nextId + 3) sl) = kv := fun sl => updateSlack_new3 S.slack uid vid net.nextId slU slU slV slV sl
    have hfr := slack_h4fresh net hW uid vid (.negTag .dupNeg) (.negTag .dupNeg) (.posTag .dupPos) (.posTag .dupPos)
      v.origin v.origin u.origin u.origin
      (PosHomeo.comp v.fanWire em.weight.inv) (PosHomeo.comp v.fanWire em.weight.inv)
      (PosHomeo.comp u.fanWire em.weight) (PosHomeo.comp u.fanWire em.weight)
      v.baseJ v.baseJ u.baseJ u.baseJ
      (FanStep.dupCommN em.weight :: v.tower) (FanStep.dupCommN em.weight :: v.tower)
      (FanStep.dupCommP em.weight :: u.tower) (FanStep.dupCommP em.weight :: u.tower)
    have hTN : ∀ t, (PosHomeo.comp v.fanWire em.weight.inv).fwd t =
        (evalFanTower (iterateHomeo genx v.baseJ) (FanStep.dupCommN em.weight :: v.tower)).fwd t :=
      fun t => by change em.weight.bwd (v.fanWire.fwd t) = em.weight.bwd _; rw [hT v hv (Or.inr hvt) t]
    have hTP : ∀ t, (PosHomeo.comp u.fanWire em.weight).fwd t =
        (evalFanTower (iterateHomeo genx u.baseJ) (FanStep.dupCommP em.weight :: u.tower)).fwd t :=
      fun t => by change em.weight.fwd (u.fanWire.fwd t) = em.weight.fwd _; rw [hT u hu (Or.inl hut) t]
    refine ⟨⟨hfr.1, hfr.2, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩, ?_, ?_, ⟨⟨sl', contractSockets4Op_wireSlack _ sl' ?_, ?_, ?_, ?_⟩⟩⟩
    · intro e he k hk
      rcases mem_cons8 he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
      · exact ⟨fun h => by cases h; omega, fun h => (nomatch h)⟩
      · exact ⟨fun h => by cases h; omega, fun h => (nomatch h)⟩
      · exact ⟨fun h => (nomatch h), fun h => by cases h; omega⟩
      · exact ⟨fun h => (nomatch h), fun h => by cases h; omega⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
      · exact hbw.2.1 e h8 k hk
    · intro e he
      rcases mem_cons8 he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by cases h; dsimp only; omega⟩
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by cases h; dsimp only; omega⟩
      · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => (nomatch h)⟩
      · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => (nomatch h)⟩
      · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
      · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
      · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
      · exact ⟨fun _ _ h => by cases h; dsimp only; omega, fun _ _ h => by cases h; dsimp only; omega⟩
      · exact hbw.2.2 e h8
    · intro nd hnd ht
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
      · exact hTN
      · exact hTN
      · exact hTP
      · exact hTP
      · exact hbnT nd h4 ht
    · intro nd hnd ht
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
      · cases ht
      · cases ht
      · exact hP u hu hut
      · exact hP u hu hut
      · exact hbnP nd h4 ht
    · intro e he
      rcases mem_cons8 he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
      · dsimp only [portFloor, PosHomeo.id]; rw [hS0 .p0]; change PosRat.addNat (S.slack (.node uid .p1)) PosRat.one = PosRat.addNat ku PosRat.one; rw [hU.1]
      · dsimp only [portFloor, PosHomeo.id]; rw [hS1 .p0]; change PosRat.addNat (S.slack (.node uid .p2)) PosRat.one = PosRat.addNat ku PosRat.one; rw [hU.2]
      · dsimp only [portFloor, PosHomeo.id]; rw [hS2 .p0]; change PosRat.addNat kv PosRat.one = PosRat.addNat (S.slack (.node vid .p1)) PosRat.one; rw [hV.1]
      · dsimp only [portFloor, PosHomeo.id]; rw [hS3 .p0]; change PosRat.addNat kv PosRat.one = PosRat.addNat (S.slack (.node vid .p2)) PosRat.one; rw [hV.2]
      · dsimp only [portFloor]; rw [hS0 .p1, hS2 .p1]; exact hwm
      · dsimp only [portFloor]; rw [hS0 .p2, hS3 .p1]; exact hwm
      · dsimp only [portFloor]; rw [hS1 .p1, hS2 .p2]; exact hwm
      · dsimp only [portFloor]; rw [hS1 .p2, hS3 .p2]; exact hwm
      · exact hbw.1 e h8
    · intro nd hnd ht
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
      · exact ⟨by rw [hS0 .p1, hS0 .p0], by rw [hS0 .p2, hS0 .p0]⟩
      · exact ⟨by rw [hS1 .p1, hS1 .p0], by rw [hS1 .p2, hS1 .p0]⟩
      · exact ⟨by rw [hS2 .p1, hS2 .p0], by rw [hS2 .p2, hS2 .p0]⟩
      · exact ⟨by rw [hS3 .p1, hS3 .p0], by rw [hS3 .p2, hS3 .p0]⟩
      · exact hold.1 nd h4 ht
    · intro nd hnd ht
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
      · cases ht
      · cases ht
      · cases ht
      · cases ht
      · exact hold.2.1 nd h4 ht
    · intro nd hnd ht
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
      · cases ht
      · cases ht
      · cases ht
      · cases ht
      · exact hold.2.2 nd h4 ht

theorem theorem_stepOpNet_all9_preserves_exactPortSlack
    (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf)
    {net : OpNet} (hW : OpNetFreshWF net) (hT : FanTowerConsistent net)
    (hP : PosFanHasDupLam net) (hS : HasExactPortSlack net) (uid vid : Nat) :
    let net' := (stepOpNet bridgeOf net uid vid).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧ HasExactPortSlack net' := by
  rcases hS with ⟨S⟩
  have hfall :
      let n' := { net with wires := contractSockets4Op net.wires }
      OpNetFreshWF n' ∧ FanTowerConsistent n' ∧ PosFanHasDupLam n' ∧ HasExactPortSlack n' :=
    ⟨⟨hW.idLt, hW.nodup, contractSockets4Op_noSock net.wires (fun e he k _ => hW.noSock e he k),
      contractSockets4Op_wireLt net.wires net.nextId hW.wireLt⟩,
     hT, hP,
     ⟨⟨S.slack, contractSockets4Op_wireSlack net.wires S.slack S.wireSlack,
       S.fanSlack, S.appSlack, S.lamSlack⟩⟩⟩
  unfold stepOpNet stepOpStage1
  cases hfu : findOpNode net.nodes uid with
  | none => exact hfall
  | some u =>
    cases hfv : findOpNode net.nodes vid with
    | none => exact hfall
    | some v =>
      cases hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none => exact hfall
      | some em =>
        dsimp only
        obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu
        obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
        obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
        have huid : u.id = uid := beq_iff_eq.mp hbu
        have hvid : v.id = vid := beq_iff_eq.mp hbv
        have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
        have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
        have hwm : em.weight.fwd (portFloor S.slack (.node uid .p0)) = portFloor S.slack (.node vid .p0) := by
          have h := S.wireSlack em hem; rwa [hmsrc, hmdst] at h
        let bn := removeOpNodes uid vid net.nodes
        have hbnLt : ∀ nd ∈ bn, nd.id < net.nextId := fun nd h => hW.idLt nd (List.mem_filter.mp h).1
        have hbnNodup : ∀ a ∈ bn, ∀ b ∈ bn, a.id = b.id → a = b :=
          fun a ha b hb heq => hW.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 heq
        have hbnT : ∀ nd ∈ bn, isFanTag nd.tag → ∀ t, nd.fanWire.fwd t = (evalFanTower (iterateHomeo genx nd.baseJ) nd.tower).fwd t :=
          fun nd h ht => hT nd (List.mem_filter.mp h).1 ht
        have hbnP : ∀ nd ∈ bn, nd.tag = .posTag .dupPos → 1 ≤ nd.dl :=
          fun nd h ht => hP nd (List.mem_filter.mp h).1 ht
        let dS : PortSlot → Nat := fun _ => 0
        have h2era : ∀ (tg1 tg2 : NodeTag) (hF1 : ¬ isFanTag tg1) (hF2 : ¬ isFanTag tg2)
            (hA1 : tg1 ≠ .negTag .app) (hA2 : tg2 ≠ .negTag .app)
            (hL1 : tg1 ≠ .posTag .lam) (hL2 : tg2 ≠ .posTag .lam)
            (hP1 : tg1 ≠ .posTag .dupPos) (hP2 : tg2 ≠ .posTag .dupPos)
            (k1 k2 : Nat) (sk1 sk2 : PortEndpoint)
            (hEq1 : updateSlack S.slack uid vid net.nextId (fun _ => k1) (fun _ => k2) dS dS sk1 = k1)
            (hEq2 : updateSlack S.slack uid vid net.nextId (fun _ => k1) (fun _ => k2) dS dS sk2 = k2)
            (hs1k : ∀ k, 4 ≤ k → sk1 ≠ .sock k) (hs2k : ∀ k, 4 ≤ k → sk2 ≠ .sock k)
            (hs1l : ∀ id sl, sk1 = .node id sl → id < net.nextId + 2) (hs2l : ∀ id sl, sk2 = .node id sl → id < net.nextId + 2)
            (w1_dir w2_dir : Bool),
            let e1 := net.nextId; let e2 := net.nextId + 1
            let ns := ⟨e1, tg1, 0, PosHomeo.id, 0, []⟩ :: ⟨e2, tg2, 0, PosHomeo.id, 0, []⟩ :: bn
            let nw1 : OpWire := if w1_dir then ⟨sk1, .node e1 .p0, PosHomeo.id⟩ else ⟨.node e1 .p0, sk1, PosHomeo.id⟩
            let nw2 : OpWire := if w2_dir then ⟨sk2, .node e2 .p0, PosHomeo.id⟩ else ⟨.node e2 .p0, sk2, PosHomeo.id⟩
            let ws := nw1 :: nw2 :: remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
            let net' : OpNet := ⟨ns, contractSockets4Op ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩
            OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧ HasExactPortSlack net' := by
          intro tg1 tg2 hF1 hF2 hA1 hA2 hL1 hL2 hP1 hP2 k1 k2 sk1 sk2 hEq1 hEq2 hs1k hs2k hs1l hs2l w1_dir w2_dir
          dsimp only
          let sl' := updateSlack S.slack uid vid net.nextId (fun _ => k1) (fun _ => k2) dS dS
          have hbw := baseWires_fresh_and_slackLaw net hW S uid vid (fun _ => k1) (fun _ => k2) dS dS 2
          have hold := slack_mkOld net hW S uid vid (fun _ => k1) (fun _ => k2) dS dS
          have hS1 : ∀ sl, sl' (.node net.nextId sl) = k1 := fun sl => updateSlack_new0 S.slack uid vid net.nextId (fun _ => k1) (fun _ => k2) dS dS sl
          have hS2 : ∀ sl, sl' (.node (net.nextId + 1) sl) = k2 := fun sl => updateSlack_new1 S.slack uid vid net.nextId (fun _ => k1) (fun _ => k2) dS dS sl
          refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩, ?_, ?_, ⟨⟨sl', contractSockets4Op_wireSlack _ sl' ?_, ?_, ?_, ?_⟩⟩⟩
          · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
            · dsimp only; omega
            · rcases List.mem_cons.mp h1 with rfl | h2
              · dsimp only; omega
              · have := hbnLt nd h2; dsimp only; omega
          · intro a ha b hb heq
            rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
            · rfl
            · rcases List.mem_cons.mp hb1 with rfl | hb2
              · dsimp only at heq; exfalso; omega
              · have := hbnLt b hb2; dsimp only at heq; exfalso; omega
            · rcases List.mem_cons.mp ha1 with rfl | ha2
              · dsimp only at heq; exfalso; omega
              · have := hbnLt a ha2; dsimp only at heq; exfalso; omega
            · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
              · rfl
              · have := hbnLt b hb2; dsimp only at heq; exfalso; omega
              · have := hbnLt a ha2; dsimp only at heq; exfalso; omega
              · exact hbnNodup a ha2 b hb2 heq
          · intro e he k hk
            rcases List.mem_cons.mp he with rfl | h1
            · cases w1_dir
              · exact ⟨fun h => (nomatch h), hs1k k hk⟩
              · exact ⟨hs1k k hk, fun h => (nomatch h)⟩
            · rcases List.mem_cons.mp h1 with rfl | h2
              · cases w2_dir
                · exact ⟨fun h => (nomatch h), hs2k k hk⟩
                · exact ⟨hs2k k hk, fun h => (nomatch h)⟩
              · exact hbw.2.1 e h2 k hk
          · intro e he
            rcases List.mem_cons.mp he with rfl | h1
            · cases w1_dir
              · exact ⟨fun id sl h => by cases h; dsimp only; omega, hs1l⟩
              · exact ⟨hs1l, fun id sl h => by cases h; dsimp only; omega⟩
            · rcases List.mem_cons.mp h1 with rfl | h2
              · cases w2_dir
                · exact ⟨fun id sl h => by cases h; dsimp only; omega, hs2l⟩
                · exact ⟨hs2l, fun id sl h => by cases h; dsimp only; omega⟩
              · exact hbw.2.2 e h2
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hF1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hF2 ht)
              · exact hbnT nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hP1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hP2 ht)
              · exact hbnP nd h2 ht
          · intro e he
            rcases List.mem_cons.mp he with rfl | h1
            · cases w1_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte, portFloor, PosHomeo.id]; rw [hS1]; dsimp only [sl']; rw [hEq1])
            · rcases List.mem_cons.mp h1 with rfl | h2
              · cases w2_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte, portFloor, PosHomeo.id]; rw [hS2]; dsimp only [sl']; rw [hEq2])
              · exact hbw.1 e h2
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hF1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hF2 ht)
              · exact hold.1 nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hA1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hA2 ht)
              · exact hold.2.1 nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hL1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hL2 ht)
              · exact hold.2.2 nd h2 ht
        -- Now handle ALL 9/9 S8S10 rules!
        cases hut : u.tag with
        | negTag _ => exact hfall
        | posTag pt =>
          cases hvt : v.tag with
          | posTag _ => cases pt <;> exact hfall
          | negTag nt =>
            cases pt with
            | lapp => exact hfall
            | nfrcPos => exact hfall
            | eraPos =>
              cases nt with
              | frc => exact hfall
              | nfrcNeg => exact hfall
              | eraNeg =>
                let sl' := updateSlack S.slack uid vid net.nextId dS dS dS dS
                have hbw := baseWires_fresh_and_slackLaw net hW S uid vid dS dS dS dS 0
                have hold := slack_mkOld net hW S uid vid dS dS dS dS
                exact ⟨⟨hbnLt, hbnNodup, contractSockets4Op_noSock _ hbw.2.1,
                        contractSockets4Op_wireLt _ _ (by simpa using hbw.2.2)⟩,
                       hbnT, hbnP, ⟨⟨sl', contractSockets4Op_wireSlack _ sl' hbw.1, hold.1, hold.2.1, hold.2.2⟩⟩⟩
              | app =>
                exact h2era (.negTag .eraNeg) (.posTag .eraPos)
                  (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (S.slack (.node vid .p1)) (S.slack (.node vid .p2)) (.sock 2) (.sock 3)
                  rfl rfl (fun k hk h => by cases h; omega) (fun k hk h => by cases h; omega)
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h) true false
              | dupNeg =>
                exact h2era (.posTag .eraPos) (.posTag .eraPos)
                  (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (S.slack (.node vid .p1)) (S.slack (.node vid .p2)) (.sock 2) (.sock 3)
                  rfl rfl (fun k hk h => by cases h; omega) (fun k hk h => by cases h; omega)
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h) false false
            | lam =>
              cases nt with
              | frc => exact hfall
              | nfrcNeg => exact hfall
              | eraNeg =>
                exact h2era (.posTag .eraPos) (.negTag .eraNeg)
                  (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (S.slack (.node uid .p1)) (S.slack (.node uid .p2)) (.sock 0) (.sock 1)
                  rfl rfl (fun k hk h => by cases h; omega) (fun k hk h => by cases h; omega)
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h) false true
              | app =>
                -- **UNCONDITIONAL `beta` (`lam` vs `app`, LINEAR OR NON-LINEAR, `w(1) < 1` OR `w(1) >= 1`, `BF` OR `NB`!)**:
                dsimp only
                let B := bridgeOf net.eventClock em.weight
                let sl' := updateSlack S.slack uid vid net.nextId dS dS dS dS
                have hbw := baseWires_fresh_and_slackLaw net hW S uid vid dS dS dS dS 0
                have hold := slack_mkOld net hW S uid vid dS dS dS dS
                have hL := S.lamSlack u hu hut; rw [huid] at hL
                have hA := S.appSlack v hv hvt; rw [hvid] at hA
                have hw_bwd : em.weight.bwd (portFloor S.slack (.node vid .p0)) = portFloor S.slack (.node uid .p0) := by
                  rw [← hwm, em.weight.bwd_fwd]
                have hB_bwd : B.bwd (portFloor S.slack (.node vid .p0)) = portFloor S.slack (.node uid .p1) := by
                  rw [hBr net.eventClock em.weight _ (one_le_portFloor S.slack (.node vid .p0)), hw_bwd]
                  unfold portFloor; rw [hL.1, portFloor_succ_eq]
                have hW_arg : B.inv.fwd (portFloor sl' (.sock 2)) = portFloor sl' (.sock 0) := by
                  change B.bwd (portFloor S.slack (.node vid .p1)) = portFloor S.slack (.node uid .p1)
                  unfold portFloor at hB_bwd ⊢; rw [hA.1]; exact hB_bwd
                have hW_body : B.fwd (portFloor sl' (.sock 1)) = portFloor sl' (.sock 3) := by
                  change B.fwd (portFloor S.slack (.node uid .p2)) = portFloor S.slack (.node vid .p2)
                  have h12 : portFloor S.slack (.node uid .p2) = portFloor S.slack (.node uid .p1) := by
                    unfold portFloor; rw [hL.1, hL.2]
                  have hv20 : portFloor S.slack (.node vid .p2) = portFloor S.slack (.node vid .p0) := by
                    unfold portFloor; rw [hA.2]
                  rw [h12, hv20, ← hB_bwd, B.fwd_bwd]
                refine ⟨⟨hbnLt, hbnNodup, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
                        hbnT, hbnP, ⟨⟨sl', contractSockets4Op_wireSlack _ sl' ?_, hold.1, hold.2.1, hold.2.2⟩⟩⟩
                · intro e he k hk
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
                    · exact hbw.2.1 e h2 k hk
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
                    · simpa using hbw.2.2 e h2
                · intro e he
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact hW_arg
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact hW_body
                    · exact hbw.1 e h2
              | dupNeg =>
                have h := slack_case_LN bridgeOf net hW hT hP S uid vid u v em hfu hfv hfm hut hvt
                dsimp only at h; unfold stepOpNet stepOpStage1 at h; rw [hfu, hfv, hfm] at h; dsimp only at h; rw [hut, hvt] at h; exact h
            | dupPos =>
              cases nt with
              | frc => exact hfall
              | nfrcNeg => exact hfall
              | eraNeg =>
                exact h2era (.negTag .eraNeg) (.negTag .eraNeg)
                  (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (S.slack (.node uid .p1)) (S.slack (.node uid .p2)) (.sock 0) (.sock 1)
                  rfl rfl (fun k hk h => by cases h; omega) (fun k hk h => by cases h; omega)
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h) true true
              | app =>
                have h := slack_case_PA bridgeOf net hW hT hP S uid vid u v em hfu hfv hfm hut hvt
                dsimp only at h; unfold stepOpNet stepOpStage1 at h; rw [hfu, hfv, hfm] at h; dsimp only at h; rw [hut, hvt] at h; exact h
              | dupNeg =>
                have h := slack_case_PN bridgeOf net hW hT hP S uid vid u v em hfu hfv hfm hut hvt
                dsimp only at h; unfold stepOpNet stepOpStage1 at h; rw [hfu, hfv, hfm] at h; dsimp only at h; rw [hut, hvt] at h; exact h

theorem theorem_runOpSched_all9_preserves_exactPortSlack
    (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf)
    {net : OpNet} (hW : OpNetFreshWF net) (hT : FanTowerConsistent net)
    (hP : PosFanHasDupLam net) (hS : HasExactPortSlack net)
    (sched : List (Nat × Nat)) :
    let netF := (runOpSched bridgeOf net sched).1
    OpNetFreshWF netF ∧ FanTowerConsistent netF ∧ PosFanHasDupLam netF ∧ HasExactPortSlack netF ∧
    ∃ slack : PortEndpoint → Nat,
      ∀ e ∈ netF.wires, e.weight.fwd (portFloor slack e.src) = portFloor slack e.dst ∧
                        PosRat.one ≤ e.weight.fwd (portFloor slack e.src) := by
  induction sched generalizing net with
  | nil =>
    rcases hS with ⟨S⟩
    exact ⟨hW, hT, hP, ⟨S⟩, S.slack, fun e he => ⟨S.wireSlack e he, exactPortSlack_wire_ge_one S he⟩⟩
  | cons p rest ih =>
    rcases p with ⟨uid, vid⟩
    have h1 := theorem_stepOpNet_all9_preserves_exactPortSlack bridgeOf hBr hW hT hP hS uid vid
    exact ih h1.1 h1.2.1 h1.2.2.1 h1.2.2.2

-- Compilation `translateOpNet ct` establishes `HasExactPortSlack`!
private structure CompileSlackInv (st : OpCompileState) (slack : PortEndpoint → Nat) : Prop where
  idLt      : ∀ nd ∈ st.nodes, nd.id < st.nextId
  wireLt    : ∀ e ∈ st.wires, (∀ id sl, e.src = .node id sl → id < st.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < st.nextId)
  wireSlack : ∀ e ∈ st.wires, e.weight.fwd (portFloor slack e.src) = portFloor slack e.dst
  fanSlack  : ∀ nd ∈ st.nodes, isFanTag nd.tag →
                slack (.node nd.id .p1) = slack (.node nd.id .p0) ∧ slack (.node nd.id .p2) = slack (.node nd.id .p0)
  appSlack  : ∀ nd ∈ st.nodes, nd.tag = .negTag .app →
                slack (.node nd.id .p1) = slack (.node nd.id .p0) ∧ slack (.node nd.id .p2) = slack (.node nd.id .p0)
  lamSlack  : ∀ nd ∈ st.nodes, nd.tag = .posTag .lam →
                slack (.node nd.id .p1) = slack (.node nd.id .p0) + 1 ∧ slack (.node nd.id .p2) = slack (.node nd.id .p0) + 1

private def setNodeS (S : PortEndpoint → Nat) (nid : Nat) (f : PortSlot → Nat) : PortEndpoint → Nat
  | .node id sl => if id = nid then f sl else S (.node id sl)
  | ep => S ep

private theorem setNodeS_old (S : PortEndpoint → Nat) (nid : Nat) (f : PortSlot → Nat)
    {ep : PortEndpoint} (h : ∀ sl, ep ≠ .node nid sl) : setNodeS S nid f ep = S ep := by
  cases ep with
  | root => rfl
  | sock _ => rfl
  | node id sl =>
    change (if id = nid then f sl else S (.node id sl)) = S (.node id sl)
    have hne : id ≠ nid := fun heq => h sl (by rw [heq])
    simp [hne]

private theorem addNode_compileSlackInv (st : OpCompileState) (S : PortEndpoint → Nat)
    (hI : CompileSlackInv st S) (tag : NodeTag) (orig : Nat) (f : PortSlot → Nat)
    (hF : isFanTag tag → f .p1 = f .p0 ∧ f .p2 = f .p0)
    (hA : tag = .negTag .app → f .p1 = f .p0 ∧ f .p2 = f .p0)
    (hL : tag = .posTag .lam → f .p1 = f .p0 + 1 ∧ f .p2 = f .p0 + 1) :
    let res := st.addNode tag orig
    let S' := setNodeS S st.nextId f
    CompileSlackInv res.1 S' ∧
    (∀ id < st.nextId, ∀ sl, S' (.node id sl) = S (.node id sl)) ∧
    S' .root = S .root ∧ st.nextId < res.1.nextId := by
  dsimp only [OpCompileState.addNode]
  have hold : ∀ id < st.nextId, ∀ sl, setNodeS S st.nextId f (.node id sl) = S (.node id sl) :=
    fun id hid sl => setNodeS_old S st.nextId f (fun _ h => by cases h; omega)
  have hne_ep : ∀ ep, (∀ id sl, ep = .node id sl → id < st.nextId) → setNodeS S st.nextId f ep = S ep :=
    fun ep hep => setNodeS_old S st.nextId f (fun sl heq => by have := hep st.nextId sl heq; omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hold, rfl, by omega⟩
  · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h
    · dsimp only; omega
    · have := hI.idLt nd h; dsimp only; omega
  · intro e he; exact ⟨fun id sl h => by have := (hI.wireLt e he).1 id sl h; dsimp only; omega,
                       fun id sl h => by have := (hI.wireLt e he).2 id sl h; dsimp only; omega⟩
  · intro e he; dsimp only [portFloor]
    rw [hne_ep e.src (hI.wireLt e he).1, hne_ep e.dst (hI.wireLt e he).2]; exact hI.wireSlack e he
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeS, ↓reduceIte]; exact hF ht
    · rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact hI.fanSlack nd h ht
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeS, ↓reduceIte]; exact hA ht
    · rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact hI.appSlack nd h ht
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeS, ↓reduceIte]; exact hL ht
    · rw [hold _ (hI.idLt nd h), hold _ (hI.idLt nd h), hold _ (hI.idLt nd h)]; exact hI.lamSlack nd h ht

private theorem addWire_compileSlackInv (st : OpCompileState) (S : PortEndpoint → Nat)
    (hI : CompileSlackInv st S) (src dst : PortEndpoint) (w : PosHomeo)
    (hltS : ∀ id sl, src = .node id sl → id < st.nextId)
    (hltD : ∀ id sl, dst = .node id sl → id < st.nextId)
    (hw : w.fwd (portFloor S src) = portFloor S dst) :
    CompileSlackInv (st.addWire src dst w) S := by
  refine ⟨hI.idLt, ?_, ?_, hI.fanSlack, hI.appSlack, hI.lamSlack⟩
  · intro e he; rcases List.mem_cons.mp he with rfl | h; exact ⟨hltS, hltD⟩; exact hI.wireLt e h
  · intro e he; rcases List.mem_cons.mp he with rfl | h; exact hw; exact hI.wireSlack e h

private theorem wireVarUsesOp_compileSlackInv (d : Nat) (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    (st : OpCompileState) (S : PortEndpoint → Nat) (hI : CompileSlackInv st S)
    (hsrcL : ∀ id sl, srcEp = .node id sl → id < st.nextId) (hsrcS : S srcEp = d)
    (huses : ∀ p ∈ uses, (∀ id sl, p.1 = .node id sl → id < st.nextId) ∧ S p.1 = d + p.2) :
    ∃ S' : PortEndpoint → Nat,
      let st' := wireVarUsesOp srcEp uses st
      CompileSlackInv st' S' ∧ st.nextId ≤ st'.nextId ∧
      (∀ id < st.nextId, ∀ sl, S' (.node id sl) = S (.node id sl)) ∧ S' .root = S .root := by
  induction uses generalizing srcEp st S with
  | nil =>
    dsimp only [wireVarUsesOp]
    have h1 := addNode_compileSlackInv st S hI (.negTag .eraNeg) 0 (fun _ => d)
      (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun h => by cases h)
    let S1 := setNodeS S st.nextId (fun _ => d)
    have hsrc1 : S1 srcEp = d := by
      dsimp only [S1]; rw [setNodeS_old S st.nextId _ (fun sl heq => by have := hsrcL _ sl heq; omega), hsrcS]
    have h2 := addWire_compileSlackInv _ S1 h1.1 srcEp (.node st.nextId .p0) PosHomeo.id
      (fun id sl h => Nat.lt_trans (hsrcL id sl h) h1.2.2.2) (fun id sl h => by cases h; exact h1.2.2.2)
      (by dsimp only [portFloor, PosHomeo.id]; rw [hsrc1]; simp [S1, setNodeS])
    exact ⟨S1, h2, Nat.le_of_lt h1.2.2.2, h1.2.1, h1.2.2.1⟩
  | cons u rest ih =>
    rcases u with ⟨ep1, k1⟩
    cases rest with
    | nil =>
      dsimp only [wireVarUsesOp]
      have hu := huses (ep1, k1) (List.mem_cons_self ..)
      have h2 := addWire_compileSlackInv st S hI srcEp ep1 (iterateHomeo genx k1) hsrcL hu.1
        (by unfold portFloor; rw [hsrcS, hu.2]; exact iterateHomeo_genx_addNat k1 d (PosRat.le_refl PosRat.one))
      exact ⟨S, h2, Nat.le_refl _, fun _ _ _ => rfl, rfl⟩
    | cons u2 rest2 =>
      dsimp only [wireVarUsesOp]
      have hu1 := huses (ep1, k1) (List.mem_cons_self ..)
      have h1 := addNode_compileSlackInv st S hI (.negTag .dupNeg) st.nextOrigin (fun _ => d)
        (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) (fun h => by cases h)
      let S1 := setNodeS S st.nextId (fun _ => d)
      have hsrc1 : S1 srcEp = d := by
        dsimp only [S1]; rw [setNodeS_old S st.nextId _ (fun sl heq => by have := hsrcL _ sl heq; omega), hsrcS]
      have hep1 : S1 ep1 = d + k1 := by
        dsimp only [S1]; rw [setNodeS_old S st.nextId _ (fun sl heq => by have := hu1.1 _ sl heq; omega), hu1.2]
      have h2 := addWire_compileSlackInv _ S1 h1.1 srcEp (.node st.nextId .p0) PosHomeo.id
        (fun id sl h => Nat.lt_trans (hsrcL id sl h) h1.2.2.2) (fun id sl h => by cases h; exact h1.2.2.2)
        (by dsimp only [portFloor, PosHomeo.id]; rw [hsrc1]; simp [S1, setNodeS])
      have h3 := addWire_compileSlackInv _ S1 h2 (.node st.nextId .p1) ep1 (iterateHomeo genx k1)
        (fun id sl h => by cases h; exact h1.2.2.2) (fun id sl h => Nat.lt_trans (hu1.1 id sl h) h1.2.2.2)
        (by unfold portFloor; rw [hep1]; simp only [S1, setNodeS, ↓reduceIte]; exact iterateHomeo_genx_addNat k1 d (PosRat.le_refl PosRat.one))
      have hrec := ih (.node st.nextId .p2) _ S1 h3
        (fun id sl h => by cases h; exact h1.2.2.2) (by simp [S1, setNodeS])
        (by
          intro p hp; have hp0 := huses p (List.mem_cons_of_mem _ hp)
          refine ⟨fun id sl h => Nat.lt_trans (hp0.1 id sl h) h1.2.2.2, ?_⟩
          dsimp only [S1]; rw [setNodeS_old S st.nextId _ (fun sl heq => by have := hp0.1 _ sl heq; omega), hp0.2])
      rcases hrec with ⟨SF, hIF, hleF, holdF, hrootF⟩
      exact ⟨SF, hIF, Nat.le_trans (Nat.le_of_lt h1.2.2.2) hleF,
             fun id hid sl => (holdF id (Nat.lt_trans hid h1.2.2.2) sl).trans (h1.2.1 id hid sl),
             hrootF.trans h1.2.2.1⟩

private theorem compileOpRec_compileSlackInv (t : UTLC) :
    ∀ (d : Nat) (st : OpCompileState) (S : PortEndpoint → Nat),
      CompileSlackInv st S →
      ∃ S' : PortEndpoint → Nat,
        let res := compileOpRec t st
        CompileSlackInv res.2.2 S' ∧ st.nextId ≤ res.2.2.nextId ∧
        (∀ id < st.nextId, ∀ sl, S' (.node id sl) = S (.node id sl)) ∧ S' .root = S .root ∧
        (∀ ep, res.1 = .port ep → (∀ id sl, ep = .node id sl → id < res.2.2.nextId) ∧ S' ep = d) ∧
        (∀ e ∈ res.2.1, (∀ id sl, e.2.1 = .node id sl → id < res.2.2.nextId) ∧ S' e.2.1 = d + e.2.2) := by
  induction t with
  | var k =>
    intro d st S hI
    exact ⟨S, hI, Nat.le_refl _, fun _ _ _ => rfl, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | lam body ih =>
    intro d st S hI
    dsimp only [compileOpRec]
    let fL : PortSlot → Nat := fun sl => match sl with | .p0 => d | .p1 => d + 1 | .p2 => d + 1
    have h1 := addNode_compileSlackInv st S hI (.posTag .lam) 0 fL
      (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩)
    let st1 := (st.addNode (.posTag .lam) 0).1
    let S1 := setNodeS S st.nextId fL
    rcases ih (d + 1) st1 S1 h1.1 with ⟨S2, hI2, hle2, hold2, hroot2, hplug2, henv2⟩
    let resB := compileOpRec body st1
    have hlid_lt2 : st.nextId < resB.2.2.nextId := Nat.lt_of_lt_of_le h1.2.2.2 hle2
    have hS2_lid : ∀ sl, S2 (.node st.nextId sl) = fL sl := fun sl => by
      rw [hold2 st.nextId h1.2.2.2 sl]; simp [S1, setNodeS]
    let p3 := match resB.1 with
      | .port ep => (resB.2.1, resB.2.2.addWire ep (.node st.nextId .p2) PosHomeo.id)
      | .var k => ((k, .node st.nextId .p2, 0) :: resB.2.1, resB.2.2)
    have hstep3 : CompileSlackInv p3.2 S2 ∧ p3.2.nextId = resB.2.2.nextId ∧
        (∀ e ∈ p3.1, (∀ id sl, e.2.1 = .node id sl → id < p3.2.nextId) ∧ S2 e.2.1 = (d + 1) + e.2.2) := by
      dsimp only [p3]
      cases hbp : resB.1 with
      | port ep =>
        dsimp only; have hp := hplug2 ep hbp
        refine ⟨addWire_compileSlackInv _ S2 hI2 ep (.node st.nextId .p2) PosHomeo.id
                  hp.1 (fun id sl h => by cases h; exact hlid_lt2)
                  (by dsimp only [portFloor, PosHomeo.id]; rw [hp.2, hS2_lid .p2]),
                rfl, henv2⟩
      | var k =>
        dsimp only; refine ⟨hI2, rfl, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨fun id sl h => by cases h; exact hlid_lt2, by rw [hS2_lid .p2]; rfl⟩
        · exact henv2 e hrest
    rcases hstep3 with ⟨hI3, hnid3, henv3⟩
    let boundUses := p3.1.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none)
    have hbound : ∀ u ∈ boundUses, (∀ id sl, u.1 = .node id sl → id < p3.2.nextId) ∧ S2 u.1 = (d + 1) + u.2 := by
      intro u hu; rcases List.mem_filterMap.mp hu with ⟨e, he, hfm⟩
      by_cases he0 : e.1 = 0
      · rw [if_pos he0] at hfm; cases hfm; exact henv3 e he
      · rw [if_neg he0] at hfm; cases hfm
    have hwv := wireVarUsesOp_compileSlackInv (d + 1) (.node st.nextId .p1) boundUses p3.2 S2 hI3
      (fun id sl h => by cases h; rw [hnid3]; exact hlid_lt2) (hS2_lid .p1) hbound
    rcases hwv with ⟨S4, hI4, hle4, hold4, hroot4⟩
    have hle_tot : st.nextId ≤ (wireVarUsesOp (.node st.nextId .p1) boundUses p3.2).nextId :=
      Nat.le_trans (Nat.le_of_lt hlid_lt2) (by rw [← hnid3]; exact hle4)
    refine ⟨S4, hI4, hle_tot, ?_, hroot4.trans (hroot2.trans h1.2.2.1), ?_, ?_⟩
    · intro id hid sl
      exact (hold4 id (by rw [hnid3]; exact Nat.lt_trans hid hlid_lt2) sl).trans
        ((hold2 id (Nat.lt_trans hid h1.2.2.2) sl).trans (h1.2.1 id hid sl))
    · intro ep hep; cases hep
      refine ⟨fun id sl h => by cases h; exact Nat.lt_of_lt_of_le (by rw [hnid3]; exact hlid_lt2) hle4, ?_⟩
      show S4 (.node st.nextId .p0) = d
      rw [hold4 st.nextId (by rw [hnid3]; exact hlid_lt2) .p0, hS2_lid .p0]
    · intro e he; rcases List.mem_filterMap.mp he with ⟨e0, he0, hfm⟩
      by_cases h0 : e0.1 = 0
      · rw [if_pos h0] at hfm; cases hfm
      · rw [if_neg h0] at hfm; cases hfm
        have h3 := henv3 e0 he0
        refine ⟨fun id sl h => Nat.lt_of_lt_of_le (h3.1 id sl h) hle4, ?_⟩
        cases hep : e0.2.1 with
        | root => dsimp only; rw [hroot4]; have := h3.2; rw [hep] at this; omega
        | sock sid =>
          -- S4 preserves `.sock`? Actually `e0.2.1` is always `.node` in `compileOpRec`; prove it directly!
          have hns : ∀ (t0 : UTLC) (st0 : OpCompileState),
              (∀ ep0, (compileOpRec t0 st0).1 = .port ep0 → ∀ k, ep0 ≠ .sock k) ∧
              (∀ x ∈ (compileOpRec t0 st0).2.1, ∀ k, x.2.1 ≠ .sock k) := by
            intro t0; induction t0 with
            | var _ => intro _; exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
            | lam b ihb =>
              intro st0; dsimp only [compileOpRec]
              have hrec := ihb (st0.addNode (.posTag .lam) 0).1
              refine ⟨(fun _ h k => by cases h; intro hc; cases hc), (fun x hx k => ?_)⟩
              rcases List.mem_filterMap.mp hx with ⟨x0, hx0, hxf⟩
              by_cases hx00 : x0.1 = 0
              · rw [if_pos hx00] at hxf; cases hxf
              · rw [if_neg hx00] at hxf; cases hxf
                cases hbp0 : (compileOpRec b (st0.addNode (.posTag .lam) 0).1).1 with
                | port _ => rw [hbp0] at hx0; exact hrec.2 x0 hx0 k
                | var _ =>
                  rw [hbp0] at hx0; rcases List.mem_cons.mp hx0 with rfl | hr
                  · intro hc; cases hc
                  · exact hrec.2 x0 hr k
            | app f a ihf iha =>
              intro st0; dsimp only [compileOpRec]
              have hf := ihf (st0.addNode (.negTag .app) 0).1
              have ha := iha (compileOpRec f (st0.addNode (.negTag .app) 0).1).2.2
              refine ⟨(fun _ h k => by cases h; intro hc; cases hc), (fun x hx k => ?_)⟩
              rcases List.mem_append.mp hx with h1' | h2'
              · cases hfp0 : (compileOpRec f (st0.addNode (.negTag .app) 0).1).1 with
                | port _ => rw [hfp0] at h1'; exact hf.2 x h1' k
                | var _ =>
                  rw [hfp0] at h1'; rcases List.mem_cons.mp h1' with rfl | hr
                  · intro hc; cases hc
                  · exact hf.2 x hr k
              · cases hap0 : (compileOpRec a (compileOpRec f (st0.addNode (.negTag .app) 0).1).2.2).1 with
                | port _ => rw [hap0] at h2'; exact ha.2 x h2' k
                | var _ =>
                  rw [hap0] at h2'; rcases List.mem_cons.mp h2' with rfl | hr
                  · intro hc; cases hc
                  · exact ha.2 x hr k
          cases hbp : resB.1 with
          | port _ =>
            rw [hbp] at he0; exact False.elim ((hns body st1).2 e0 he0 sid hep)
          | var _ =>
            rw [hbp] at he0; rcases List.mem_cons.mp he0 with rfl | hr
            · cases hep
            · exact False.elim ((hns body st1).2 e0 hr sid hep)
        | node id sl =>
          dsimp only; rw [hold4 id (h3.1 id sl hep) sl]; have := h3.2; rw [hep] at this; omega
  | app fn arg ihf iha =>
    intro d st S hI
    dsimp only [compileOpRec]
    have h1 := addNode_compileSlackInv st S hI (.negTag .app) 0 (fun _ => d)
      (fun h => by rcases h with h | h <;> cases h) (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h)
    let st1 := (st.addNode (.negTag .app) 0).1
    let S1 := setNodeS S st.nextId (fun _ => d)
    rcases ihf d st1 S1 h1.1 with ⟨S2, hI2, hle2, hold2, hroot2, hplug2, henv2⟩
    let resF := compileOpRec fn st1
    rcases iha d resF.2.2 S2 hI2 with ⟨S3, hI3, hle3, hold3, hroot3, hplug3, henv3⟩
    let resA := compileOpRec arg resF.2.2
    have haid_lt2 : st.nextId < resF.2.2.nextId := Nat.lt_of_lt_of_le h1.2.2.2 hle2
    have haid_lt3 : st.nextId < resA.2.2.nextId := Nat.lt_of_lt_of_le haid_lt2 hle3
    have hS3_aid : ∀ sl, S3 (.node st.nextId sl) = d := fun sl => by
      rw [hold3 st.nextId haid_lt2 sl, hold2 st.nextId h1.2.2.2 sl]; simp [S1, setNodeS]
    have hnsF : (∀ ep0, resF.1 = .port ep0 → ∀ k, ep0 ≠ .sock k) ∧
                (∀ x ∈ resF.2.1, ∀ k, x.2.1 ≠ .sock k) := by
      have hns : ∀ (t0 : UTLC) (st0 : OpCompileState),
          (∀ ep0, (compileOpRec t0 st0).1 = .port ep0 → ∀ k, ep0 ≠ .sock k) ∧
          (∀ x ∈ (compileOpRec t0 st0).2.1, ∀ k, x.2.1 ≠ .sock k) := by
        intro t0; induction t0 with
        | var _ => intro _; exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
        | lam b ihb =>
          intro st0; dsimp only [compileOpRec]
          have hrec := ihb (st0.addNode (.posTag .lam) 0).1
          refine ⟨(fun _ h k => by cases h; intro hc; cases hc), (fun x hx k => ?_)⟩
          rcases List.mem_filterMap.mp hx with ⟨x0, hx0, hxf⟩
          by_cases hx00 : x0.1 = 0
          · rw [if_pos hx00] at hxf; cases hxf
          · rw [if_neg hx00] at hxf; cases hxf
            cases hbp0 : (compileOpRec b (st0.addNode (.posTag .lam) 0).1).1 with
            | port _ => rw [hbp0] at hx0; exact hrec.2 x0 hx0 k
            | var _ =>
              rw [hbp0] at hx0; rcases List.mem_cons.mp hx0 with rfl | hr
              · intro hc; cases hc
              · exact hrec.2 x0 hr k
        | app f a ihf' iha' =>
          intro st0; dsimp only [compileOpRec]
          have hf := ihf' (st0.addNode (.negTag .app) 0).1
          have ha := iha' (compileOpRec f (st0.addNode (.negTag .app) 0).1).2.2
          refine ⟨(fun _ h k => by cases h; intro hc; cases hc), (fun x hx k => ?_)⟩
          rcases List.mem_append.mp hx with h1' | h2'
          · cases hfp0 : (compileOpRec f (st0.addNode (.negTag .app) 0).1).1 with
            | port _ => rw [hfp0] at h1'; exact hf.2 x h1' k
            | var _ =>
              rw [hfp0] at h1'; rcases List.mem_cons.mp h1' with rfl | hr
              · intro hc; cases hc
              · exact hf.2 x hr k
          · cases hap0 : (compileOpRec a (compileOpRec f (st0.addNode (.negTag .app) 0).1).2.2).1 with
            | port _ => rw [hap0] at h2'; exact ha.2 x h2' k
            | var _ =>
              rw [hap0] at h2'; rcases List.mem_cons.mp h2' with rfl | hr
              · intro hc; cases hc
              · exact ha.2 x hr k
      exact hns fn st1
    have hS3_eq2 : ∀ ep, (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < resF.2.2.nextId) → S3 ep = S2 ep := by
      intro ep hns hlt; cases ep with
      | root => exact hroot3
      | sock sid => exact False.elim (hns sid rfl)
      | node id sl => exact hold3 id (hlt id sl rfl) sl
    let p4 := match resF.1 with
      | .port ep => (resF.2.1, resA.2.2.addWire ep (.node st.nextId .p0) PosHomeo.id)
      | .var k => ((k, .node st.nextId .p0, 0) :: resF.2.1, resA.2.2)
    have hstep4 : CompileSlackInv p4.2 S3 ∧ p4.2.nextId = resA.2.2.nextId ∧
        (∀ e ∈ p4.1, (∀ id sl, e.2.1 = .node id sl → id < p4.2.nextId) ∧ S3 e.2.1 = d + e.2.2) := by
      dsimp only [p4]
      cases hfp : resF.1 with
      | port ep =>
        dsimp only; have hp := hplug2 ep hfp
        refine ⟨addWire_compileSlackInv resA.2.2 S3 hI3 ep (.node st.nextId .p0) PosHomeo.id
                  (fun id sl h => Nat.lt_of_lt_of_le (hp.1 id sl h) hle3)
                  (fun id sl h => by cases h; exact haid_lt3)
                  (by dsimp only [portFloor, PosHomeo.id]; rw [hS3_eq2 ep (hnsF.1 ep hfp) hp.1, hp.2, hS3_aid .p0]),
                rfl, fun e he => ?_⟩
        have he2 := henv2 e he
        exact ⟨fun id sl h => Nat.lt_of_lt_of_le (he2.1 id sl h) hle3, by rw [hS3_eq2 _ (hnsF.2 e he) he2.1, he2.2]⟩
      | var k =>
        dsimp only; refine ⟨hI3, rfl, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨fun id sl h => by cases h; exact haid_lt3, by dsimp only; rw [hS3_aid .p0]; rfl⟩
        · have he2 := henv2 e hrest
          exact ⟨fun id sl h => Nat.lt_of_lt_of_le (he2.1 id sl h) hle3, by rw [hS3_eq2 _ (hnsF.2 e hrest) he2.1, he2.2]⟩
    rcases hstep4 with ⟨hI4, hnid4, henv4⟩
    let p5 := match resA.1 with
      | .port ep => (resA.2.1, p4.2.addWire ep (.node st.nextId .p1) PosHomeo.id)
      | .var k => ((k, .node st.nextId .p1, 0) :: resA.2.1, p4.2)
    have hstep5 : CompileSlackInv p5.2 S3 ∧ p5.2.nextId = resA.2.2.nextId ∧
        (∀ e ∈ p5.1, (∀ id sl, e.2.1 = .node id sl → id < p5.2.nextId) ∧ S3 e.2.1 = d + e.2.2) := by
      dsimp only [p5]
      cases hap : resA.1 with
      | port ep =>
        dsimp only; have hp := hplug3 ep hap
        refine ⟨addWire_compileSlackInv p4.2 S3 hI4 ep (.node st.nextId .p1) PosHomeo.id
                  (fun id sl h => by rw [hnid4]; exact hp.1 id sl h)
                  (fun id sl h => by cases h; rw [hnid4]; exact haid_lt3)
                  (by dsimp only [portFloor, PosHomeo.id]; rw [hp.2, hS3_aid .p1]),
                hnid4, fun e he => ?_⟩
        have he3 := henv3 e he
        exact ⟨fun id sl h => by show id < p4.2.nextId; rw [hnid4]; exact he3.1 id sl h, he3.2⟩
      | var k =>
        dsimp only; refine ⟨hI4, hnid4, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨fun id sl h => by cases h; rw [hnid4]; exact haid_lt3, by dsimp only; rw [hS3_aid .p1]; rfl⟩
        · have he3 := henv3 e hrest
          exact ⟨fun id sl h => by rw [hnid4]; exact he3.1 id sl h, he3.2⟩
    rcases hstep5 with ⟨hI5, hnid5, henv5⟩
    refine ⟨S3, hI5, by show st.nextId ≤ p5.2.nextId; rw [hnid5]; exact Nat.le_of_lt haid_lt3, ?_, hroot3.trans (hroot2.trans h1.2.2.1), ?_, ?_⟩
    · intro id hid sl; exact (hold3 id (Nat.lt_trans hid haid_lt2) sl).trans ((hold2 id (Nat.lt_trans hid h1.2.2.2) sl).trans (h1.2.1 id hid sl))
    · intro ep hep; cases hep
      exact ⟨fun id sl h => by cases h; show st.nextId < p5.2.nextId; rw [hnid5]; exact haid_lt3, hS3_aid .p2⟩
    · intro e he; rcases List.mem_append.mp he with h1' | h2'
      · have h := henv4 e h1'; exact ⟨fun id sl heq => by show id < p5.2.nextId; rw [hnid5, ← hnid4]; exact h.1 id sl heq, h.2⟩
      · exact henv5 e h2'

theorem theorem_translateOpNet_hasExactPortSlack (ct : ClosedTerm) :
    HasExactPortSlack (translateOpNet ct) := by
  have hI0 : CompileSlackInv ⟨[], [], 0, 1⟩ (fun _ => 0) :=
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rcases compileOpRec_compileSlackInv ct.term 0 ⟨[], [], 0, 1⟩ (fun _ => 0) hI0 with
    ⟨S, hI, _, _, hroot, hplug, _⟩
  unfold translateOpNet; dsimp only
  cases hr : (compileOpRec ct.term ⟨[], [], 0, 1⟩).1 with
  | port ep =>
    dsimp only; have hp := hplug ep hr
    have hF := addWire_compileSlackInv _ S hI ep .root PosHomeo.id hp.1 (fun _ _ h => nomatch h)
      (by dsimp only [portFloor, PosHomeo.id]; rw [hp.2, hroot])
    exact ⟨⟨S, hF.wireSlack, hF.fanSlack, hF.appSlack, hF.lamSlack⟩⟩
  | var _ =>
    dsimp only; exact ⟨⟨S, hI.wireSlack, hI.fanSlack, hI.appSlack, hI.lamSlack⟩⟩

/-! ### Part 3B.2: `SlackCtxTypingCert` (`HasSlackOpNetContextTyping`), `ContractingBetaWithSlack`, & `NonLinearBetaClosedArg`! -/

structure SlackCtxTypingCert (net : OpNet) where
  ctx : CtxTypingCert net
  slk : ExactPortSlackCert net

def HasSlackOpNetContextTyping (net : OpNet) : Prop := Nonempty (SlackCtxTypingCert net)

theorem theorem_slackCtx_implies_fanIntervalDisjoint_and_wireFloor
    {net : OpNet} (_hT : FanTowerConsistent net) (hSC : HasSlackOpNetContextTyping net) :
    (∀ u v : OpNode, ∀ em : OpWire,
      u ∈ net.nodes → v ∈ net.nodes → em ∈ net.wires →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
      em.src = .node u.id .p0 → em.dst = .node v.id .p0 →
      FanIntervalDisjoint u v em) ∧
    (∃ slack : PortEndpoint → Nat,
      ∀ e ∈ net.wires, e.weight.fwd (portFloor slack e.src) = portFloor slack e.dst ∧
                        PosRat.one ≤ e.weight.fwd (portFloor slack e.src)) := by
  rcases hSC with ⟨C⟩
  exact ⟨fun u v em hu hv hem hut hvt hs hd =>
           (theorem_contextTyping_implies_fanIntervalDisjoint_all_dl ⟨C.ctx⟩ hu hv hem hut hvt hs hd).2,
         C.slk.slack, fun e he => ⟨C.slk.wireSlack e he, exactPortSlack_wire_ge_one C.slk he⟩⟩

theorem theorem_translateOpNet_slackCtxInv (ct : ClosedTerm) :
    let net := translateOpNet ct
    OpNetFreshWF net ∧ FanTowerConsistent net ∧ PosFanHasDupLam net ∧ HasSlackOpNetContextTyping net ∧
    PosFanBetaGeOne net ∧ PosFanWireBetaGeOne net ∧ LamBinderWireGeOne net := by
  have h1 := theorem_translateOpNet_fullHalfBarrierInv ct
  rcases h1.2.2.2.1 with ⟨C⟩
  rcases theorem_translateOpNet_hasExactPortSlack ct with ⟨S⟩
  exact ⟨h1.1, h1.2.1, h1.2.2.1, ⟨⟨C, S⟩⟩, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩


/-! ### Part 3B.3: NON-LINEAR `beta` CLOSURE (`NonLinearBetaClosedArg` — Closing `utP0Contract` Step 1 `L_D` vs `A_top`!) -/

/-- Exact sub-`1` bridge contract satisfied by BOTH `betaFreeBridge` and `nativeBetaBridge`:
    `∀ k w, (bridgeOf k w).fwd 1 < 1`! -/
def BridgeSubOne (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop :=
  ∀ (k : Nat) (w : PosHomeo), (bridgeOf k w).fwd PosRat.one < PosRat.one

theorem betaFreeBridge_subOne : BridgeSubOne (fun _ => betaFreeBridge) := by
  intro _ w
  change genX.fwd ((liftHomeo w).fwd PosRat.one) < PosRat.one
  rw [liftHomeo_eval_le_one w (PosRat.le_refl _),
      genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]
  exact PosRat.halfOne_lt_one

theorem nativeBetaBridge_subOne : BridgeSubOne (fun _ => nativeBetaBridge) := by
  intro k w
  dsimp only; unfold nativeBetaBridge
  by_cases hw : w.fwd PosRat.one ≤ PosRat.one
  · rw [if_pos hw]
    change w.fwd (genX.fwd PosRat.one) < PosRat.one
    rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]
    exact PosRat.lt_of_lt_of_le (w.strictMono PosRat.halfOne_lt_one) hw
  · rw [if_neg hw]; exact betaFreeBridge_subOne k w

def shiftUpIntvIter : Nat → FanIntv → FanIntv
  | 0, I => I
  | k + 1, I => shiftUpIntv (shiftUpIntvIter k I)

def shiftUpCtxIter : Nat → Ctx → Ctx
  | 0, c => c
  | k + 1, c => shiftUpCtx (shiftUpCtxIter k c)

def shiftUpOracleIter : Nat → CtxOracle → CtxOracle
  | 0, σ => σ
  | k + 1, σ => shiftUpOracle (shiftUpOracleIter k σ)

theorem shiftUpIntvIter_wf (k : Nat) {I : FanIntv} (hwf : I.WF) : (shiftUpIntvIter k I).WF := by
  induction k with | zero => exact hwf | succ _ ih => exact shiftUpIntv_wf ih

theorem shiftUpIntvIter_geOne (k : Nat) (I : FanIntv) : IntvGeOne (shiftUpIntvIter (k + 1) I) :=
  shiftUpIntv_geOne (shiftUpIntvIter k I)

theorem shiftUpIntvIter_ge_succ (k : Nat) (I : FanIntv) :
    ∃ b : PosRat, (shiftUpIntvIter (k + 1) I).lo = some b ∧ PosRat.addNat k PosRat.one ≤ b := by
  induction k with
  | zero =>
    rw [PosRat.addNat_zero]; exact shiftUpIntv_geOne I
  | succ m ih =>
    rcases ih with ⟨b, hlo, hle⟩
    refine ⟨PosRat.addNat 1 b, ?_, ?_⟩
    · change some (match (shiftUpIntvIter (m + 1) I).lo with | none => PosRat.one | some b0 => PosRat.addNat 1 b0) = _
      rw [hlo]
    · rw [portFloor_succ_eq]; exact (PosRat.addNat_le_addNat 1).mpr hle

/-- **EXACT `x`-SHIFT TRANSPORT ON `shiftUpIntvIter (k + 1)`** (covering `L_x.1 --(x)--> A_xy.0` in `utP0Contract`!): -/
theorem argWireDepthShift_genx (k : Nat) (I : FanIntv) (hwf : I.WF) :
    mapIntv genx (shiftUpIntvIter (k + 1) I) = shiftUpIntvIter (k + 2) I := by
  obtain ⟨b, hlo0, h1b⟩ := shiftUpIntv_geOne (shiftUpIntvIter k I)
  have hlo : (shiftUpIntvIter (k + 1) I).lo = some b := hlo0
  have hwf1 : (shiftUpIntvIter (k + 1) I).WF := shiftUpIntvIter_wf (k + 1) hwf
  have h1hi : PosRat.one ≤ (shiftUpIntvIter (k + 1) I).hi :=
    PosRat.le_of_lt (PosRat.lt_of_le_of_lt h1b (hwf1 b hlo))
  change mapIntv genx (shiftUpIntvIter (k + 1) I) = shiftUpIntv (shiftUpIntvIter (k + 1) I)
  generalize shiftUpIntvIter (k + 1) I = J at hlo h1hi ⊢
  cases J with
  | mk loJ hiJ =>
    dsimp only at hlo h1hi; subst hlo
    simp only [mapIntv, shiftUpIntv, Option.map, genx_eval_ge_one h1b, genx_eval_ge_one h1hi]

/-- **EXACT CONTRACTING `X`-BRIDGE TRANSPORT ON `shiftUpIntvIter (k + 2)`**
    (DIRECTLY COVERING `A_xy.2 --(X)--> L_x.2` IN `utP0Contract` STEP 1 AFTER STEP 0!!): -/
theorem argWireDepthShift_genX (k : Nat) (I : FanIntv) (hwf : I.WF) :
    mapIntv genX (shiftUpIntvIter (k + 2) I) = shiftUpIntvIter (k + 1) I := by
  have h := congrArg (bwdIntv genx) (argWireDepthShift_genx k I hwf)
  rw [bwdIntv_mapIntv] at h
  exact h.symm

theorem argWireDepthShift_id (k : Nat) (I : FanIntv) :
    mapIntv PosHomeo.id (shiftUpIntvIter k I) = shiftUpIntvIter k I :=
  mapIntv_id _

theorem shiftUpCtxIter_allGeOne (k : Nat) (c : Ctx) : AllGeOne (shiftUpCtxIter (k + 1) c) :=
  shiftUpCtx_allGeOne (shiftUpCtxIter k c)

theorem shiftUpCtxIter_allIntvWF (k : Nat) {c : Ctx} (hwf : AllIntvWF c) : AllIntvWF (shiftUpCtxIter k c) := by
  induction k with | zero => exact hwf | succ _ ih => exact shiftUpCtx_allIntvWF ih

theorem shiftUpCtxIter_inj (k : Nat) {c1 c2 : Ctx} (h : shiftUpCtxIter k c1 = shiftUpCtxIter k c2) : c1 = c2 := by
  induction k with | zero => exact h | succ _ ih => exact ih (shiftUpCtx_inj h)

theorem disjSwapClosed_shiftUpIter_img (k : Nat) {S : Ctx → Prop} (hS : DisjSwapClosed S) :
    DisjSwapClosed (fun c => ∃ c0, S c0 ∧ c = shiftUpCtxIter k c0) := by
  induction k with
  | zero =>
    intro a d I J b1 b2 hdisj ⟨c0, hc0, heq⟩
    exact ⟨_, hS a d I J b1 b2 hdisj (heq ▸ hc0), rfl⟩
  | succ m ih =>
    have h1 := disjSwapClosed_shiftUp_img ih
    intro a d I J b1 b2 hdisj ⟨c0, hc0, heq⟩
    rcases h1 a d I J b1 b2 hdisj ⟨shiftUpCtxIter m c0, ⟨c0, hc0, rfl⟩, heq⟩ with ⟨c1, ⟨c2, hc2, rfl⟩, heq1⟩
    exact ⟨c2, hc2, heq1⟩

theorem consistentWith_shiftUpCtxIter (k : Nat) (σ : CtxOracle) (c : Ctx) :
    ConsistentWith (shiftUpOracleIter k σ) c ↔ ConsistentWith σ (shiftUpCtxIter k c) := by
  induction k generalizing σ with
  | zero => exact Iff.rfl
  | succ m ih =>
    have hcomm : ∀ (n : Nat) (τ : CtxOracle), shiftUpOracle (shiftUpOracleIter n τ) = shiftUpOracleIter n (shiftUpOracle τ) := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ r ihr => intro τ; change shiftUpOracle (shiftUpOracle (shiftUpOracleIter r τ)) = _; rw [ihr]; rfl
    change ConsistentWith (shiftUpOracle (shiftUpOracleIter m σ)) c ↔ ConsistentWith σ (shiftUpCtx (shiftUpCtxIter m c))
    rw [hcomm, ih (shiftUpOracle σ), consistentWith_shiftUpCtx]

-- Dual of `popCtx_geOne_split` & `popCtx_lift_from_highPart` for `IntvHiLeOne` intervals (internal `N` fans inside `Arg`!):
theorem popCtx_hiLeOne_split {I : FanIntv} (hIwf : I.WF) (hIhi : IntvHiLeOne I) {b : Bool} {c c' : Ctx}
    (hpop : PopCtx I b c c') :
    (SplitWF c → SplitWF c' ∧ highPart c' = highPart c ∧ PopCtx I b (lowPart c) (lowPart c')) ∧
    (SplitWF c' → SplitWF c) := by
  have hIgeF : isGeOneBool I = false := by
    cases h : isGeOneBool I with
    | false => rfl
    | true => exact False.elim (intv_hiLeOne_not_geOne hIwf hIhi ((isGeOneBool_iff I).mp h))
  have hIhiT : isHiLeOneBool I = true := (isHiLeOneBool_iff I).mpr hIhi
  induction hpop with
  | here rest =>
    constructor
    · intro hsp
      refine ⟨fun p hp => hsp p (List.mem_cons_of_mem _ hp), ?_, ?_⟩
      · simp [highPart, List.filter, hIgeF]
      · simp only [lowPart, List.filter, hIhiT]; exact PopCtx.here _
    · intro hsp p hp
      rcases List.mem_cons.mp hp with rfl | hr
      · exact ⟨hIwf, Or.inl hIhi⟩
      · exact hsp p hr
  | skip J b' hdisj hpop' ih =>
    constructor
    · intro hsp
      have hspR : SplitWF _ := fun p hp => hsp p (List.mem_cons_of_mem _ hp)
      obtain ⟨hsp', hhigh, hlow⟩ := ih.1 hspR
      have hJsp := hsp (J, b') (List.mem_cons_self ..)
      refine ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hJsp; exact hsp' p hr, ?_, ?_⟩
      · unfold highPart; simp only [List.filter]
        cases isGeOneBool J <;> simp [highPart] at hhigh ⊢ <;> exact hhigh
      · unfold lowPart; simp only [List.filter]
        cases hJl : isHiLeOneBool J with
        | false => exact hlow
        | true => exact PopCtx.skip J b' hdisj hlow
    · intro hsp p hp
      have hJsp := hsp (J, b') (List.mem_cons_self ..)
      have hsp' : SplitWF _ := fun q hq => hsp q (List.mem_cons_of_mem _ hq)
      rcases List.mem_cons.mp hp with rfl | hr
      · exact hJsp
      · exact ih.2 hsp' p hr

theorem popCtx_lift_from_lowPart {I : FanIntv} (hIwf : I.WF) (hIhi : IntvHiLeOne I) {b : Bool}
    {c l' : Ctx} (hsp : SplitWF c) (hpop : PopCtx I b (lowPart c) l') :
    ∃ c' : Ctx, PopCtx I b c c' ∧ SplitWF c' ∧ highPart c' = highPart c ∧ lowPart c' = l' := by
  induction c generalizing l' with
  | nil => simp [lowPart] at hpop; cases hpop
  | cons p rest ih =>
    rcases p with ⟨J, b'⟩
    have hJsp := hsp (J, b') (List.mem_cons_self ..)
    have hspR : SplitWF rest := fun q hq => hsp q (List.mem_cons_of_mem _ hq)
    cases hJl : isHiLeOneBool J with
    | false =>
      have hJge : IntvGeOne J := by
        rcases hJsp.2 with h1 | h2
        · rw [(isHiLeOneBool_iff J).mpr h1] at hJl; cases hJl
        · exact h2
      have hdisj : IntvDisjoint I J := intvDisjoint_of_hiLeOne_geOne hIhi hJge
      have hlow : lowPart ((J, b') :: rest) = lowPart rest := by simp [lowPart, List.filter, hJl]
      rw [hlow] at hpop
      obtain ⟨rest', hpR, hspR', hhighR, hlowR⟩ := ih hspR hpop
      have hJgeT : isGeOneBool J = true := (isGeOneBool_iff J).mpr hJge
      refine ⟨(J, b') :: rest', PopCtx.skip J b' hdisj hpR, ?_, ?_, ?_⟩
      · intro q hq; rcases List.mem_cons.mp hq with rfl | hr; exact hJsp; exact hspR' q hr
      · simp [highPart, List.filter, hJgeT]; exact hhighR
      · simp [lowPart, List.filter, hJl]; exact hlowR
    | true =>
      have hlow : lowPart ((J, b') :: rest) = (J, b') :: lowPart rest := by simp [lowPart, List.filter, hJl]
      rw [hlow] at hpop
      cases hpop with
      | here =>
        have hIgeF : isGeOneBool I = false := by
          cases h : isGeOneBool I with
          | false => rfl
          | true => exact False.elim (intv_hiLeOne_not_geOne hIwf hIhi ((isGeOneBool_iff I).mp h))
        exact ⟨rest, PopCtx.here rest, hspR, by simp [highPart, List.filter, hIgeF], rfl⟩
      | skip _ _ hdisj hpopR =>
        obtain ⟨rest', hpR, hspR', hhighR, hlowR⟩ := ih hspR hpopR
        have hJgeF : isGeOneBool J = false := by
          cases h : isGeOneBool J with
          | false => rfl
          | true => exact False.elim (intv_hiLeOne_not_geOne hJsp.1 ((isHiLeOneBool_iff J).mp hJl) ((isGeOneBool_iff J).mp h))
        refine ⟨(J, b') :: rest', PopCtx.skip J b' hdisj hpR, ?_, ?_, ?_⟩
        · intro q hq; rcases List.mem_cons.mp hq with rfl | hr; exact hJsp; exact hspR' q hr
        · simp [highPart, List.filter, hJgeF]; exact hhighR
        · simp [lowPart, List.filter, hJl]; exact hlowR

/-! ### Part 3B.4: Exact Minimal Low-Context `beta` Obstruction (`obsNet3_lowCtxBeta`) -/

def obsNet3_lowCtxBeta : OpNet :=
  ⟨[⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩,
    ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩,
    ⟨2, .negTag .dupNeg, 1, PosHomeo.id, 0, []⟩],
   [⟨.node 0 .p0, .node 1 .p0, PosHomeo.id⟩,
    ⟨.node 1 .p2, .node 2 .p0, PosHomeo.id⟩],
   3, 2, 0⟩

/-- **SECTION 3B HEADLINE 3 (`theorem_obsNet3_lowCtxBeta_obstruction`)**:
    EXACT MINIMAL SYNTHETIC OBSTRUCTION TO LOCAL `PopCtx` PRESERVATION WHEN `v.0` CARRIES
    A `dl = 0` (`IntvHiLeOne`, NOT `AllGeOne`) INTERVAL `(0, 1]`:
    Across `beta` with `w = id`, BOTH `betaFreeBridge id` AND `nativeBetaBridge id` equal `genX`,
    and `mapIntv genX (shiftUpIntv FanIntv.unit) = ⟨some (1/2), 1⟩`:
      1. It DOES NOT EQUAL `FanIntv.unit = ⟨none, 1⟩`;
      2. It IS NOT DISJOINT from `FanIntv.unit` (it strictly nests `(1/2, 1] ⊂ (0, 1]`)!
    This machine-proves why `AllGeOne` at `v.0` (as in `ContractingBetaWithSlack` and
    `NonLinearBetaClosedArg`) is the exact tight boundary for local `PopCtx` transport! -/
theorem theorem_obsNet3_lowCtxBeta_obstruction :
    (∀ t : PosRat, (betaFreeBridge PosHomeo.id).fwd t = genX.fwd t) ∧
    (∀ t : PosRat, (nativeBetaBridge PosHomeo.id).fwd t = genX.fwd t) ∧
    mapIntv genX (shiftUpIntv FanIntv.unit) = ⟨some PosRat.halfOne, PosRat.one⟩ ∧
    mapIntv genX (shiftUpIntv FanIntv.unit) ≠ FanIntv.unit ∧
    ¬ IntvDisjoint (mapIntv genX (shiftUpIntv FanIntv.unit)) FanIntv.unit := by
  have hBF : ∀ t : PosRat, (betaFreeBridge PosHomeo.id).fwd t = genX.fwd t := by
    intro t; change genX.fwd ((liftHomeo PosHomeo.id).fwd t) = genX.fwd t
    have hid : (liftHomeo PosHomeo.id).fwd t = t := by
      by_cases h : t ≤ PosRat.one
      · exact liftHomeo_eval_le_one PosHomeo.id h
      · rw [liftHomeo_eval_gt_one PosHomeo.id (PosRat.lt_iff_not_le.mpr h)]
        exact PosRat.addNat_one_subOne (PosRat.lt_iff_not_le.mpr h)
    rw [hid]
  have hNB : ∀ t : PosRat, (nativeBetaBridge PosHomeo.id).fwd t = genX.fwd t := by
    intro t
    change (if PosRat.one ≤ PosRat.one then PosHomeo.comp genX PosHomeo.id else betaFreeBridge PosHomeo.id).fwd t = genX.fwd t
    rw [if_pos (PosRat.le_refl PosRat.one)]; rfl
  have hmap : mapIntv genX (shiftUpIntv FanIntv.unit) = ⟨some PosRat.halfOne, PosRat.one⟩ := by
    change (⟨some (genX.fwd PosRat.one), genX.fwd (PosRat.addNat 1 PosRat.one)⟩ : FanIntv) = _
    rw [PosRat.addNat_one_one,
        genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one,
        genX_eval_le_two (PosRat.le_refl PosRat.two), PosRat.half_two]
  have hne : mapIntv genX (shiftUpIntv FanIntv.unit) ≠ FanIntv.unit := by
    rw [hmap]; intro h; cases h
  have hnotDisj : ¬ IntvDisjoint (mapIntv genX (shiftUpIntv FanIntv.unit)) FanIntv.unit := by
    rw [hmap]; rintro (⟨bJ, hlo, _⟩ | ⟨bI, hlo, hle⟩)
    · cases hlo
    · cases hlo
      exact PosRat.lt_irrefl PosRat.one (PosRat.lt_of_le_of_lt hle PosRat.halfOne_lt_one)
  exact ⟨hBF, hNB, hmap, hne, hnotDisj⟩



/-! ============================================================================
    SECTION 3C (SPRINT 62D — ASSAULT 1):
      DYADIC SUB-INTERVAL CONTEXT TYPING (`SubIntvCtx` / `HasSubIntvSlackCtx`)
      CLOSING `obsNet3_lowCtxBeta` (`low_dl0_at_A2` NON-LINEAR `beta`!)
      100% CONSTRUCTIVE (`propext` + `Quot.sound` ONLY — ZERO CHOICE POSTULATE!)
    ============================================================================ -/

/-! ### Part 3C.1: Universal Bridge Shift & Strict Sub-`1` Laws (BOTH `BF` AND `NB`!) -/

theorem PosRat.le_half_addNat_one_of_le_one {y : PosRat} (hy : y ≤ PosRat.one) :
    y ≤ PosRat.half (PosRat.addNat 1 y) := by
  rw [← PosRat.double_le_double, PosRat.double_half]
  refine Quotient.inductionOn y (fun a ha => ?_) hy
  change decide (a.num * 1 ≤ 1 * a.den) = true at ha
  rw [decide_eq_true_iff] at ha
  change decide ((2 * a.num) * a.den ≤ (1 * a.den + a.num) * a.den) = true
  rw [decide_eq_true_iff]
  exact Nat.mul_le_mul_right a.den (by omega)

theorem PosRat.half_addNat_one_lt_one_of_lt_one {y : PosRat} (hy : y < PosRat.one) :
    PosRat.half (PosRat.addNat 1 y) < PosRat.one := by
  rw [← PosRat.half_two, PosRat.half_lt_half, ← PosRat.addNat_one_one]
  exact (PosRat.addNat_lt_addNat 1).mpr hy

/-- Exact right-anchored sub-interval relation: `J ⊆ I` sharing right endpoint `J.hi = I.hi`. -/
def SubIntv (J I : FanIntv) : Prop :=
  J.WF ∧ J.hi = I.hi ∧
  match I.lo, J.lo with
  | none, _ => True
  | some bi, some bj => bi ≤ bj
  | some _, none => False

theorem subIntv_refl {I : FanIntv} (hwf : I.WF) : SubIntv I I := by
  refine ⟨hwf, rfl, ?_⟩
  cases I.lo with
  | none => trivial
  | some b => exact PosRat.le_refl b

theorem subIntv_trans {K J I : FanIntv} (h1 : SubIntv K J) (h2 : SubIntv J I) : SubIntv K I := by
  refine ⟨h1.1, h1.2.1.trans h2.2.1, ?_⟩
  have h1lo := h1.2.2; have h2lo := h2.2.2
  cases hI : I.lo with
  | none => trivial
  | some bi =>
    rw [hI] at h2lo
    cases hJ : J.lo with
    | none => rw [hJ] at h2lo; exact False.elim h2lo
    | some bj =>
      rw [hJ] at h1lo h2lo
      cases hK : K.lo with
      | none => rw [hK] at h1lo; exact False.elim h1lo
      | some bk => rw [hK] at h1lo; exact PosRat.le_trans h2lo h1lo

theorem subIntv_mapIntv (w : PosHomeo) {J I : FanIntv} (h : SubIntv J I) :
    SubIntv (mapIntv w J) (mapIntv w I) := by
  refine ⟨mapIntv_wf w h.1, congrArg w.fwd h.2.1, ?_⟩
  have hlo := h.2.2
  cases hI : I.lo with
  | none => simp [mapIntv, hI]
  | some bi =>
    rw [hI] at hlo
    cases hJ : J.lo with
    | none => rw [hJ] at hlo; exact False.elim hlo
    | some bj => rw [hJ] at hlo; simpa [mapIntv, hI, hJ] using w.mono hlo

theorem subIntv_bwdIntv (w : PosHomeo) {J I : FanIntv} (h : SubIntv J I) :
    SubIntv (bwdIntv w J) (bwdIntv w I) :=
  subIntv_mapIntv w.inv h

theorem subIntv_shiftUpIntv {J I : FanIntv} (h : SubIntv J I) :
    SubIntv (shiftUpIntv J) (shiftUpIntv I) := by
  refine ⟨shiftUpIntv_wf h.1, congrArg (PosRat.addNat 1) h.2.1, ?_⟩
  have hlo := h.2.2
  cases hI : I.lo with
  | none =>
    cases hJ : J.lo with
    | none => simp [shiftUpIntv, hI, hJ, PosRat.le_refl]
    | some bj =>
      simpa [shiftUpIntv, hI, hJ] using PosRat.le_of_lt (PosRat.one_lt_addNat_one bj)
  | some bi =>
    rw [hI] at hlo
    cases hJ : J.lo with
    | none => rw [hJ] at hlo; exact False.elim hlo
    | some bj =>
      rw [hJ] at hlo
      simpa [shiftUpIntv, hI, hJ] using (PosRat.addNat_le_addNat 1).mpr hlo

/-- Universal bridge right-shift bound satisfied by BOTH `betaFreeBridge` and `nativeBetaBridge`:
    `∀ k w s, w.fwd s ≤ (bridgeOf k w).fwd (1 + s)`! -/
def BridgeSubIntvShift (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop :=
  ∀ (k : Nat) (w : PosHomeo) (s : PosRat), w.fwd s ≤ (bridgeOf k w).fwd (PosRat.addNat 1 s)

/-- Universal bridge strict sub-`1` bound satisfied by BOTH `betaFreeBridge` and `nativeBetaBridge`:
    `∀ k w s, w.fwd s < 1 → (bridgeOf k w).fwd (1 + s) < 1`! -/
def BridgeStrictSubOne (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop :=
  ∀ (k : Nat) (w : PosHomeo) (s : PosRat), w.fwd s < PosRat.one → (bridgeOf k w).fwd (PosRat.addNat 1 s) < PosRat.one

theorem genX_ge_self_on_addNat_one (s : PosRat) : s ≤ genX.fwd (PosRat.addNat 1 s) := by
  rcases PosRat.le_total PosRat.one s with hge | hle
  · rw [genX_eval_addNat_one hge]; exact PosRat.le_refl s
  · have hle2 : PosRat.addNat 1 s ≤ PosRat.two := by
      rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr hle
    rw [genX_eval_le_two hle2]
    exact PosRat.le_half_addNat_one_of_le_one hle

theorem betaFreeBridge_subIntvShift : BridgeSubIntvShift (fun _ => betaFreeBridge) := by
  intro _ w s
  change w.fwd s ≤ genX.fwd ((liftHomeo w).fwd (PosRat.addNat 1 s))
  rw [liftHomeo_eval_addNat_one]
  exact genX_ge_self_on_addNat_one (w.fwd s)

theorem nativeBetaBridge_subIntvShift : BridgeSubIntvShift (fun _ => nativeBetaBridge) := by
  intro k w s
  dsimp only; unfold nativeBetaBridge
  by_cases hw : w.fwd PosRat.one ≤ PosRat.one
  · rw [if_pos hw]
    change w.fwd s ≤ w.fwd (genX.fwd (PosRat.addNat 1 s))
    exact w.mono (genX_ge_self_on_addNat_one s)
  · rw [if_neg hw]; exact betaFreeBridge_subIntvShift k w s

theorem betaFreeBridge_strictSubOne : BridgeStrictSubOne (fun _ => betaFreeBridge) := by
  intro _ w s hlt
  change genX.fwd ((liftHomeo w).fwd (PosRat.addNat 1 s)) < PosRat.one
  rw [liftHomeo_eval_addNat_one]
  have hle2 : PosRat.addNat 1 (w.fwd s) ≤ PosRat.two := by
    rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt hlt)
  rw [genX_eval_le_two hle2]
  exact PosRat.half_addNat_one_lt_one_of_lt_one hlt

theorem nativeBetaBridge_strictSubOne : BridgeStrictSubOne (fun _ => nativeBetaBridge) := by
  intro k w s hlt
  dsimp only; unfold nativeBetaBridge
  by_cases hw : w.fwd PosRat.one ≤ PosRat.one
  · rw [if_pos hw]
    change w.fwd (genX.fwd (PosRat.addNat 1 s)) < PosRat.one
    rcases PosRat.le_total PosRat.one s with hge | hle
    · rw [genX_eval_addNat_one hge]; exact hlt
    · rcases PosRat.lt_trich s PosRat.one with hslt | rfl | hsgt
      · have hle2 : PosRat.addNat 1 s ≤ PosRat.two := by
          rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt hslt)
        rw [genX_eval_le_two hle2]
        exact PosRat.lt_of_lt_of_le (w.strictMono (PosRat.half_addNat_one_lt_one_of_lt_one hslt)) hw
      · rw [genX_eval_addNat_one (PosRat.le_refl PosRat.one)]; exact hlt
      · exact False.elim (PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le hsgt hle))
  · rw [if_neg hw]; exact betaFreeBridge_strictSubOne k w s hlt

/-- **DYADIC SUB-INTERVAL `beta` TRANSPORT MAP**:
    Maps an external `v.0`/`v.2` fan interval `I` across `beta` (`u:L --(w)--> v:A`, bridge `B`):
    `subIntvBetaMap B w I = mapIntv B (shiftUpIntv (bwdIntv w I))`!
    For `w = id, B = genX, I = (0, 1]`, gives `(1/2, 1] ⊂ (0, 1]`, strictly right of `B(1) = 1/2`! -/
def subIntvBetaMap (B w : PosHomeo) (I : FanIntv) : FanIntv :=
  mapIntv B (shiftUpIntv (bwdIntv w I))

def subIntvBetaCtx (B w : PosHomeo) (c : Ctx) : Ctx :=
  mapCtx B (shiftUpCtx (mapCtx w.inv c))

def subIntvBetaOracle (B w : PosHomeo) (σ : CtxOracle) : CtxOracle :=
  mapOracle w.inv (shiftUpOracle (mapOracle B σ))

theorem subIntvBetaMap_wf (B w : PosHomeo) {I : FanIntv} (hwf : I.WF) :
    (subIntvBetaMap B w I).WF :=
  mapIntv_wf B (shiftUpIntv_wf (mapIntv_wf w.inv hwf))

theorem subIntvBetaMap_inj (B w : PosHomeo) {I J : FanIntv}
    (h : subIntvBetaMap B w I = subIntvBetaMap B w J) : I = J :=
  mapIntv_inj w.inv (shiftUpIntv_inj (mapIntv_inj B h))

theorem subIntvBetaMap_disjoint_iff (B w : PosHomeo) (I J : FanIntv) :
    IntvDisjoint (subIntvBetaMap B w I) (subIntvBetaMap B w J) ↔ IntvDisjoint I J := by
  unfold subIntvBetaMap bwdIntv
  rw [mapIntv_disjoint_iff, shiftUpIntv_disjoint_iff, mapIntv_disjoint_iff]

theorem subIntvBetaCtx_allIntvWF (B w : PosHomeo) {c : Ctx} (hwf : AllIntvWF c) :
    AllIntvWF (subIntvBetaCtx B w c) :=
  mapCtx_allIntvWF B (shiftUpCtx_allIntvWF (mapCtx_allIntvWF w.inv hwf))

theorem subIntvBetaCtx_inj (B w : PosHomeo) {c1 c2 : Ctx}
    (h : subIntvBetaCtx B w c1 = subIntvBetaCtx B w c2) : c1 = c2 := by
  unfold subIntvBetaCtx at h
  have h1 := congrArg (mapCtx B.inv) h
  rw [mapCtx_bwd_fwd, mapCtx_bwd_fwd] at h1
  have h2 := shiftUpCtx_inj h1
  have h3 := congrArg (mapCtx w) h2
  rwa [mapCtx_fwd_bwd, mapCtx_fwd_bwd] at h3

theorem popCtx_subIntvBetaCtx (B w : PosHomeo) {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx I b c c') :
    PopCtx (subIntvBetaMap B w I) b (subIntvBetaCtx B w c) (subIntvBetaCtx B w c') :=
  popCtx_mapCtx B (popCtx_shiftUpCtx (popCtx_mapCtx w.inv h))

theorem popCtx_subIntvBetaCtx_inv (B w : PosHomeo) {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx (subIntvBetaMap B w I) b (subIntvBetaCtx B w c) c') :
    ∃ c1 : Ctx, c' = subIntvBetaCtx B w c1 ∧ PopCtx I b c c1 := by
  obtain ⟨s1, rfl, h1⟩ := popCtx_bwdCtx B h
  obtain ⟨s2, rfl, h2⟩ := popCtx_shiftUpCtx_inv h1
  obtain ⟨c1, rfl, h3⟩ := popCtx_bwdCtx w.inv h2
  exact ⟨c1, rfl, h3⟩

theorem popCtx_subIntvBetaCtx_back (B w : PosHomeo) {I : FanIntv} {b : Bool} {c c1 : Ctx}
    (h : PopCtx (subIntvBetaMap B w I) b c (subIntvBetaCtx B w c1)) :
    ∃ c0 : Ctx, c = subIntvBetaCtx B w c0 ∧ PopCtx I b c0 c1 := by
  have h1 := popCtx_mapCtx B.inv h
  unfold subIntvBetaMap subIntvBetaCtx at h1
  rw [show mapIntv B.inv (mapIntv B (shiftUpIntv (bwdIntv w I))) = shiftUpIntv (bwdIntv w I) from bwdIntv_mapIntv B _,
      mapCtx_bwd_fwd] at h1
  obtain ⟨s0, hs0, h2⟩ := popCtx_shiftUpCtx_back h1
  have h3 := popCtx_mapCtx w h2
  rw [show mapIntv w (bwdIntv w I) = I from mapIntv_bwdIntv w I, mapCtx_fwd_bwd] at h3
  have hc : c = subIntvBetaCtx B w (mapCtx w s0) := by
    have h4 := congrArg (mapCtx B) hs0
    rw [mapCtx_fwd_bwd] at h4
    unfold subIntvBetaCtx
    rw [mapCtx_bwd_fwd]; exact h4
  exact ⟨mapCtx w s0, hc, h3⟩

theorem disjSwapClosed_subIntvBetaCtx_img (B w : PosHomeo) {S : Ctx → Prop} (hS : DisjSwapClosed S) :
    DisjSwapClosed (fun c => ∃ c0, S c0 ∧ c = subIntvBetaCtx B w c0) := by
  have hS1 : DisjSwapClosed (fun c => S (mapCtx w c)) := disjSwapClosed_mapCtx w hS
  have hS2 : DisjSwapClosed (fun c => ∃ c1, S (mapCtx w c1) ∧ c = shiftUpCtx c1) :=
    disjSwapClosed_shiftUp_img hS1
  have hS3 : DisjSwapClosed (fun c => ∃ c1, S (mapCtx w c1) ∧ mapCtx B.inv c = shiftUpCtx c1) :=
    disjSwapClosed_mapCtx B.inv hS2
  intro a d I J b1 b2 hdisj ⟨c0, hc0, heq⟩
  have hpre : ∃ c1, S (mapCtx w c1) ∧ mapCtx B.inv (a ++ (I, b1) :: (J, b2) :: d) = shiftUpCtx c1 := by
    refine ⟨mapCtx w.inv c0, by rw [mapCtx_fwd_bwd]; exact hc0, ?_⟩
    rw [heq]; unfold subIntvBetaCtx; rw [mapCtx_bwd_fwd]
  obtain ⟨c1, hc1, hmap⟩ := hS3 a d I J b1 b2 hdisj hpre
  refine ⟨mapCtx w c1, hc1, ?_⟩
  have h5 := congrArg (mapCtx B) hmap
  rw [mapCtx_fwd_bwd] at h5
  unfold subIntvBetaCtx
  rw [mapCtx_bwd_fwd]; exact h5

theorem consistentWith_subIntvBetaCtx (B w : PosHomeo) (σ : CtxOracle) (c : Ctx) :
    ConsistentWith (subIntvBetaOracle B w σ) c ↔ ConsistentWith σ (subIntvBetaCtx B w c) := by
  unfold subIntvBetaOracle subIntvBetaCtx
  rw [consistentWith_mapCtx w.inv, consistentWith_shiftUpCtx, consistentWith_mapCtx B]

/-- **SECTION 3C HEADLINE 1 (`theorem_subIntvBetaMap_universal`)**:
    UNIVERSAL DYADIC SUB-INTERVAL TRANSPORT LAW (FOR BOTH `betaFreeBridge` AND `nativeBetaBridge`!):
    For ANY `k w` (`B := bridgeOf k w`) and ANY well-formed interval `I : FanIntv`:
      1. `subIntvBetaMap B w I` is ALWAYS well-formed AND lies strictly right of dyadic cut `B(1)`:
         `∃ b', (subIntvBetaMap B w I).lo = some b' ∧ B(1) ≤ b'`;
      2. **UNIVERSAL DISJOINTNESS AGAINST `LowB`**: For EVERY `Low` interval `J` (`IntvHiLeOne J`),
         `IntvDisjoint (mapIntv B J) (subIntvBetaMap B w I)` (e.g., `(0, 1/2]` vs `(1/2, 1]`)!;
      3. **EXACT IDENTITY ON `IntvGeOne`**: If `IntvGeOne I`, then `subIntvBetaMap B w I = I` identically!;
      4. **EXACT RIGHT-ANCHORED `SubIntv` ON REGIME A (`1 ≤ I.hi`)**:
         If `1 ≤ I.hi`, then `SubIntv (subIntvBetaMap B w I) I`!;
      5. **SUB-`1` LOWER ENDPOINT PRESERVATION**:
         If `∀ a, I.lo = some a → a < 1`, then `∃ b', (subIntvBetaMap B w I).lo = some b' ∧ b' < 1`!;
      6. **UNIT UPPER-BOUND PRESERVATION**:
         If `IntvHiLeOne I`, then `IntvHiLeOne (subIntvBetaMap B w I)`! -/
theorem theorem_subIntvBetaMap_universal
    (bridgeOf : Nat → PosHomeo → PosHomeo)
    (hBr : BridgeExactShift bridgeOf) (hSub : BridgeSubOne bridgeOf)
    (hShift : BridgeSubIntvShift bridgeOf) (hStrict : BridgeStrictSubOne bridgeOf)
    (k : Nat) (w : PosHomeo) (I : FanIntv) (hwf : I.WF) :
    let B := bridgeOf k w
    let T := subIntvBetaMap B w I
    T.WF ∧
    (∃ b', T.lo = some b' ∧ B.fwd PosRat.one ≤ b') ∧
    (∀ J : FanIntv, IntvHiLeOne J → IntvDisjoint (mapIntv B J) T) ∧
    (IntvGeOne I → T = I) ∧
    (PosRat.one ≤ I.hi → SubIntv T I) ∧
    ((∀ a, I.lo = some a → a < PosRat.one) → ∃ b', T.lo = some b' ∧ b' < PosRat.one) ∧
    (IntvHiLeOne I → IntvHiLeOne T) := by
  intro B T
  have hTwf : T.WF := subIntvBetaMap_wf B w hwf
  have hTlo : ∃ b', T.lo = some b' ∧ B.fwd PosRat.one ≤ b' := by
    cases hIlo : I.lo with
    | none =>
      refine ⟨B.fwd PosRat.one, ?_, PosRat.le_refl _⟩
      simp [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, hIlo]
    | some a =>
      refine ⟨B.fwd (PosRat.addNat 1 (w.bwd a)), ?_,
              B.mono (PosRat.le_of_lt (PosRat.one_lt_addNat_one (w.bwd a)))⟩
      simp [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, hIlo]
  have hDisj : ∀ J : FanIntv, IntvHiLeOne J → IntvDisjoint (mapIntv B J) T := by
    intro J hJ
    obtain ⟨b', hlo, hle⟩ := hTlo
    exact Or.inl ⟨b', hlo, PosRat.le_trans (B.mono hJ) hle⟩
  have hGe1 : IntvGeOne I → T = I := by
    rintro ⟨a, hIlo, ha1⟩
    have hhi1 : PosRat.one ≤ I.hi := PosRat.le_of_lt (PosRat.lt_of_le_of_lt ha1 (hwf a hIlo))
    have hB_a : B.fwd (PosRat.addNat 1 (w.bwd a)) = a := by
      have h1 := hBr k w a ha1; rw [← h1, B.fwd_bwd]
    have hB_hi : B.fwd (PosRat.addNat 1 (w.bwd I.hi)) = I.hi := by
      have h1 := hBr k w I.hi hhi1; rw [← h1, B.fwd_bwd]
    cases I with
    | mk loI hiI =>
      dsimp only at hIlo hB_a hB_hi; subst hIlo
      simp only [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, Option.map, hB_a, hB_hi]
  have hSubA : PosRat.one ≤ I.hi → SubIntv T I := by
    intro hhi1
    have hB_hi : B.fwd (PosRat.addNat 1 (w.bwd I.hi)) = I.hi := by
      have h1 := hBr k w I.hi hhi1; rw [← h1, B.fwd_bwd]
    refine ⟨hTwf, hB_hi, ?_⟩
    cases hIlo : I.lo with
    | none => trivial
    | some a =>
      have hsh := hShift k w (w.bwd a)
      rw [w.fwd_bwd] at hsh
      simpa [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, hIlo] using hsh
  have hLt1 : (∀ a, I.lo = some a → a < PosRat.one) → ∃ b', T.lo = some b' ∧ b' < PosRat.one := by
    intro hIlt
    cases hIlo : I.lo with
    | none =>
      refine ⟨B.fwd PosRat.one, ?_, hSub k w⟩
      simp [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, hIlo]
    | some a =>
      have ha1 : a < PosRat.one := hIlt a hIlo
      have hwa : w.fwd (w.bwd a) < PosRat.one := by rwa [w.fwd_bwd]
      refine ⟨B.fwd (PosRat.addNat 1 (w.bwd a)), ?_, hStrict k w (w.bwd a) hwa⟩
      simp [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, hIlo]
  have hHiLe1 : IntvHiLeOne I → IntvHiLeOne T := by
    intro hIhi
    change B.fwd (PosRat.addNat 1 (w.bwd I.hi)) ≤ PosRat.one
    rcases PosRat.lt_trich I.hi PosRat.one with hlt | heq | hgt
    · have hwa : w.fwd (w.bwd I.hi) < PosRat.one := by rwa [w.fwd_bwd]
      exact PosRat.le_of_lt (hStrict k w (w.bwd I.hi) hwa)
    · rw [heq]; have h1 := hBr k w PosRat.one (PosRat.le_refl PosRat.one)
      rw [← h1, B.fwd_bwd]; exact PosRat.le_refl PosRat.one
    · exact False.elim (PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le hgt hIhi))
  exact ⟨hTwf, hTlo, hDisj, hGe1, hSubA, hLt1, hHiLe1⟩

/-! ### Part 3C.2: `SubIntvCtxCert`, `SubIntvBarrierSafe`, `SubIntvSlackCtxCert` (`HasSubIntvSlackCtx`) & Soundness! -/

/-- Dyadic Sub-Interval Context Typing Certificate on concrete S8S10 `OpNet`:
    every fan node `nd` carries an effective right-anchored sub-interval `eff nd.id ⊆ nd.fanIntv`
    (`SubIntv (eff nd.id) nd.fanIntv`) governing its `FanGate`! -/
structure SubIntvCtxCert (net : OpNet) where
  Valid      : PortEndpoint → Ctx → Prop
  eff        : Nat → FanIntv
  effSub     : ∀ nd ∈ net.nodes, isFanTag nd.tag → SubIntv (eff nd.id) nd.fanIntv
  wfCtx      : ∀ ep c, Valid ep c → AllIntvWF c
  swapClosed : ∀ ep, DisjSwapClosed (Valid ep)
  wireLaw    : ∀ e ∈ net.wires, ∀ c : Ctx, Valid e.src c ↔ Valid e.dst (mapCtx e.weight c)
  fanLaw     : ∀ nd ∈ net.nodes, isFanTag nd.tag →
                 FanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) (eff nd.id) Valid
  appLaw     : ∀ nd ∈ net.nodes, nd.tag = .negTag .app →
                 (∀ c, Valid (.node nd.id .p1) c ↔ Valid (.node nd.id .p0) c) ∧
                 (∀ c, Valid (.node nd.id .p2) c ↔ Valid (.node nd.id .p0) c)
  lamLaw     : ∀ nd ∈ net.nodes, nd.tag = .posTag .lam →
                 (∀ c, Valid (.node nd.id .p2) c ↔ ∃ c0, Valid (.node nd.id .p0) c0 ∧ c = shiftUpCtx c0) ∧
                 ∃ Low : Ctx → Prop,
                   (∀ cl, Low cl → AllHiLeOne cl ∧ AllIntvWF cl) ∧
                   DisjSwapClosed Low ∧
                   (∀ σ : CtxOracle, ∃ cl, ConsistentWith σ cl ∧ Low cl) ∧
                   (∀ c, Valid (.node nd.id .p1) c ↔
                     SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ Valid (.node nd.id .p0) c0)
  realizable : ∀ nd ∈ net.nodes, ∀ sl : PortSlot, ∀ σ : CtxOracle,
                 ∃ c : Ctx, ConsistentWith σ c ∧ Valid (.node nd.id sl) c

/-- Barrier safety condition linking sub-interval narrowing strictly to `dl = 0` fans
    with sub-`1` lower cut (`lo ≤ 1`), keeping `dl ≥ 1` fan intervals exact (`eff = fanIntv`). -/
def SubIntvBarrierSafe (net : OpNet) (C : SubIntvCtxCert net) : Prop :=
  (∀ nd ∈ net.nodes, isFanTag nd.tag → 1 ≤ nd.dl → C.eff nd.id = nd.fanIntv) ∧
  (∀ nd ∈ net.nodes, nd.tag = .negTag .dupNeg → nd.dl = 0 →
     ∀ b : PosRat, (C.eff nd.id).lo = some b → b ≤ PosRat.one) ∧
  PosFanWireBetaGeOne net

structure SubIntvSlackCtxCert (net : OpNet) where
  ctx : SubIntvCtxCert net
  slk : ExactPortSlackCert net

def HasSubIntvSlackCtx (net : OpNet) : Prop := Nonempty (SubIntvSlackCtxCert net)

theorem subIntvCtx_eff_disjOrEq {net : OpNet} (C : SubIntvCtxCert net)
    {u v : OpNode} {em : OpWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0) :
    mapIntv em.weight (C.eff u.id) = C.eff v.id ∨ IntvDisjoint (mapIntv em.weight (C.eff u.id)) (C.eff v.id) := by
  obtain ⟨c0, _, hc0⟩ := C.realizable u hu .p0 (fun _ _ => false)
  obtain ⟨bu, cu, hpopU, _⟩ := (C.fanLaw u hu (Or.inl hut) c0).mp hc0
  have hcV : C.Valid (.node v.id .p0) (mapCtx em.weight c0) := by
    have hw := (C.wireLaw em hem c0).mp; rw [hsrc, hdst] at hw; exact hw hc0
  obtain ⟨bv, cv, hpopV, _⟩ := (C.fanLaw v hv (Or.inr hvt) (mapCtx em.weight c0)).mp hcV
  exact popCtx_disjOrEq (popCtx_mapCtx em.weight hpopU) hpopV

/-- **SECTION 3C HEADLINE 2 (`theorem_subIntvSlackCtx_implies_fanIntervalDisjoint_halfBarrier_dSep`)**:
    EXACT SOUNDNESS OF `HasSubIntvSlackCtx` + `SubIntvBarrierSafe`!
    On ANY `OpNet` carrying `SC : SubIntvSlackCtxCert net` with `SubIntvBarrierSafe net SC.ctx`,
    EVERY live `P.0 -> N.0` wire `(u, v, em)` satisfies:
      1. `FanIntervalDisjoint u v em`;
      2. Whenever `em.weight(u.fanPt) != v.fanPt`, `HalfBarrierScreened ∧ 1 ≤ d_sep_stack ≤ dupLamCount`!
      3. Exact integer port-floor conservation `em.weight(portFloor slack src) = portFloor slack dst ≥ 1`! -/
theorem theorem_subIntvSlackCtx_implies_fanIntervalDisjoint_halfBarrier_dSep
    {net : OpNet} (hT : FanTowerConsistent net) (hP : PosFanHasDupLam net)
    (SC : SubIntvSlackCtxCert net) (hSafe : SubIntvBarrierSafe net SC.ctx)
    {u v : OpNode} {em : OpWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0) :
    FanIntervalDisjoint u v em ∧
    (em.weight.fwd u.fanPt ≠ v.fanPt →
      (em.weight.fwd u.fanPt < v.fanPt ∧
        HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) ∧
        1 ≤ v.dl ∧
        ∃ d : Nat, 1 ≤ d ∧ d ≤ v.dl ∧ HasExactDSepStack ((pnQueryWire u v em).fwd PosRat.one) d) ∨
      (v.fanPt < em.weight.fwd u.fanPt ∧
        HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) ∧
        1 ≤ u.dl ∧
        ∃ d : Nat, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd PosRat.one) d)) ∧
    (em.weight.fwd (portFloor SC.slk.slack em.src) = portFloor SC.slk.slack em.dst ∧
     PosRat.one ≤ em.weight.fwd (portFloor SC.slk.slack em.src)) := by
  have hde := subIntvCtx_eff_disjOrEq SC.ctx hu hv hem hut hvt hsrc hdst
  have huDl : 1 ≤ u.dl := hP u hu hut
  have huEff : SC.ctx.eff u.id = u.fanIntv := hSafe.1 u hu (Or.inl hut) huDl
  have hvSub : SubIntv (SC.ctx.eff v.id) v.fanIntv := SC.ctx.effSub v hv (Or.inr hvt)
  have hfid : FanIntervalDisjoint u v em := by
    rw [huEff] at hde
    rcases hde with heq | hdisj
    · left
      have hhi := congrArg FanIntv.hi heq
      rw [hvSub.2.1] at hhi; exact hhi
    · rcases hdisj with ⟨bv, hbv, hle⟩ | ⟨bu', hbu', hle⟩
      · by_cases hvdl : 1 ≤ v.dl
        · have hvEff : SC.ctx.eff v.id = v.fanIntv := hSafe.1 v hv (Or.inr hvt) hvdl
          rw [hvEff] at hbv
          exact Or.inr (Or.inl ⟨bv, hbv, hle⟩)
        · have hv0 : v.dl = 0 := by omega
          have hbv1 : bv ≤ PosRat.one := hSafe.2.1 v hv hvt hv0 bv hbv
          obtain ⟨bu, hbu, h1bu⟩ := hSafe.2.2 u hu hut em hem hsrc
          have hlt_u : bu < u.fanPt := barrierPt_lt_fanPt u.fanWire u.dl hbu
          have hlt_w : em.weight.fwd bu < em.weight.fwd u.fanPt := em.weight.strictMono hlt_u
          have hcontra : PosRat.one < PosRat.one :=
            PosRat.lt_of_le_of_lt h1bu (PosRat.lt_of_lt_of_le hlt_w (PosRat.le_trans hle hbv1))
          exact False.elim (PosRat.lt_irrefl PosRat.one hcontra)
      · rw [hvSub.2.1] at hle
        cases hbu : u.betaPt with
        | none => simp [mapIntv, OpNode.fanIntv, hbu] at hbu'
        | some bu =>
          simp [mapIntv, OpNode.fanIntv, hbu] at hbu'; subst hbu'
          exact Or.inr (Or.inr ⟨bu, hbu, hle⟩)
  refine ⟨hfid, fun hcomm => ?_, SC.slk.wireSlack em hem, exactPortSlack_wire_ge_one SC.slk hem⟩
  have huT := hT u hu (Or.inl hut)
  have hvT := hT v hv (Or.inr hvt)
  have hbetaEq : ∀ (f g : PosHomeo) (dl : Nat), (∀ t, f.fwd t = g.fwd t) → barrierPt f dl = barrierPt g dl := by
    intro f g dl hfg; unfold barrierPt; by_cases h : 1 ≤ dl <;> simp [h, hfg]
  rcases hfid with heq | ⟨bv, hbv, hle⟩ | ⟨bu, hbu, hle⟩
  · exact False.elim (hcomm heq)
  · left
    have hlt : em.weight.fwd u.fanPt < v.fanPt :=
      PosRat.lt_of_le_of_lt hle (barrierPt_lt_fanPt v.fanWire v.dl hbv)
    have hbvT : barrierPt (evalFanTower (iterateHomeo genx v.baseJ) v.tower) (dupLamCount v.tower) = some bv := by
      rw [← hbetaEq v.fanWire _ (dupLamCount v.tower) hvT]; exact hbv
    have hscr : HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) :=
      (theorem_halfBarrierScreened_iff_le_barrierPt (iterateHomeo genx v.baseJ) v.tower _).mpr ⟨bv, hbvT, hle⟩
    exact ⟨hlt, hscr, theorem_barrierPt_implies_exact_dSep_le_dupLam v.fanWire v.dl (em.weight.fwd u.fanPt) bv hbv hle⟩
  · right
    have hbu_lt : bu < u.fanPt := barrierPt_lt_fanPt u.fanWire u.dl hbu
    have hlt : v.fanPt < em.weight.fwd u.fanPt := PosRat.lt_of_le_of_lt hle (em.weight.strictMono hbu_lt)
    have hy_le : em.weight.bwd v.fanPt ≤ bu := by have hm := em.weight.bwd_mono hle; rwa [em.weight.bwd_fwd] at hm
    have hbuT : barrierPt (evalFanTower (iterateHomeo genx u.baseJ) u.tower) (dupLamCount u.tower) = some bu := by
      rw [← hbetaEq u.fanWire _ (dupLamCount u.tower) huT]; exact hbu
    have hscr : HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) :=
      (theorem_halfBarrierScreened_iff_le_barrierPt (iterateHomeo genx u.baseJ) u.tower _).mpr ⟨bu, hbuT, hy_le⟩
    exact ⟨hlt, hscr, theorem_barrierPt_implies_exact_dSep_le_dupLam u.fanWire u.dl (em.weight.bwd v.fanPt) bu hbu hy_le⟩

/-! ### Part 3C.3: Lifting `CtxTypingCert` / `translateOpNet ct` AND ALL `8/9` `NonBeta` Preservation! -/

def effOfNet (net : OpNet) (id : Nat) : FanIntv :=
  match findOpNode net.nodes id with
  | some nd => nd.fanIntv
  | none => FanIntv.unit

private theorem findOpNode_eq_some_of_mem {net : OpNet} (hW : OpNetFreshWF net)
    {nd : OpNode} (hnd : nd ∈ net.nodes) : findOpNode net.nodes nd.id = some nd := by
  have hmem_find : ∀ (l : List OpNode), nd ∈ l → ∃ nd0, l.find? (fun x => x.id == nd.id) = some nd0 := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a r ih =>
      rcases List.mem_cons.mp hl with rfl | hr
      · exact ⟨nd, by unfold List.find?; rw [beq_iff_eq.mpr rfl]⟩
      · simp only [List.find?]
        cases ha : (a.id == nd.id) with
        | true => exact ⟨a, rfl⟩
        | false => exact ih hr
  obtain ⟨nd0, hfind⟩ := hmem_find net.nodes hnd
  obtain ⟨hnd0, hbeq⟩ := mem_of_find?_eq_some hfind
  have heq : nd0 = nd := hW.nodup nd0 hnd0 nd hnd (beq_iff_eq.mp hbeq)
  subst heq; exact hfind

def subIntvCtx_of_ctxTyping {net : OpNet} (hW : OpNetFreshWF net) (C : CtxTypingCert net) :
    SubIntvCtxCert net where
  Valid := C.Valid
  eff := effOfNet net
  effSub := fun nd hnd _ => by
    unfold effOfNet; rw [findOpNode_eq_some_of_mem hW hnd]
    exact subIntv_refl nd.fanIntv_wf
  wfCtx := C.wfCtx
  swapClosed := C.swapClosed
  wireLaw := C.wireLaw
  fanLaw := fun nd hnd ht => by
    unfold effOfNet; rw [findOpNode_eq_some_of_mem hW hnd]
    exact C.fanLaw nd hnd ht
  appLaw := C.appLaw
  lamLaw := C.lamLaw
  realizable := C.realizable

/-- **SECTION 3C HEADLINE 3 (`theorem_translateOpNet_hasSubIntvSlackCtx`)**:
    EVERY closed UTLC term `ct : ClosedTerm` compiles via `translateOpNet ct` to a concrete `OpNet`
    carrying `OpNetFreshWF ∧ FanTowerConsistent ∧ PosFanHasDupLam ∧ HasSubIntvSlackCtx`
    together with `SubIntvBarrierSafe`! -/
theorem theorem_translateOpNet_hasSubIntvSlackCtx (ct : ClosedTerm) :
    let net := translateOpNet ct
    OpNetFreshWF net ∧ FanTowerConsistent net ∧ PosFanHasDupLam net ∧
    ∃ SC : SubIntvSlackCtxCert net, SubIntvBarrierSafe net SC.ctx := by
  have h1 := theorem_translateOpNet_slackCtxInv ct
  rcases h1.2.2.2.1 with ⟨SC0⟩
  let C1 := subIntvCtx_of_ctxTyping h1.1 SC0.ctx
  refine ⟨h1.1, h1.2.1, h1.2.2.1, ⟨C1, SC0.slk⟩, ?_, ?_, h1.2.2.2.2.2.1⟩
  · intro nd hnd _ _; dsimp only [C1, subIntvCtx_of_ctxTyping, effOfNet]
    rw [findOpNode_eq_some_of_mem h1.1 hnd]
  · intro nd hnd _ hdl0 b hlo
    dsimp only [C1, subIntvCtx_of_ctxTyping, effOfNet] at hlo
    rw [findOpNode_eq_some_of_mem h1.1 hnd] at hlo
    simp [OpNode.fanIntv, OpNode.betaPt, barrierPt, hdl0] at hlo

def updateEff (eff : Nat → FanIntv) (base : Nat) (e0 e1 e2 e3 : FanIntv) (id : Nat) : FanIntv :=
  if id = base then e0
  else if id = base + 1 then e1
  else if id = base + 2 then e2
  else if id = base + 3 then e3
  else eff id

private theorem updateEff_old (eff : Nat → FanIntv) (base : Nat) (e0 e1 e2 e3 : FanIntv)
    {id : Nat} (hlt : id < base) : updateEff eff base e0 e1 e2 e3 id = eff id := by
  unfold updateEff
  have h0 : id ≠ base := by omega
  have h1 : id ≠ base + 1 := by omega
  have h2 : id ≠ base + 2 := by omega
  have h3 : id ≠ base + 3 := by omega
  simp [h0, h1, h2, h3]

private theorem baseWires_fresh_and_subIntvLaw (net : OpNet) (hW : OpNetFreshWF net) (C : SubIntvCtxCert net)
    (uid vid : Nat) (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (extra : Nat) :
    let V' := updateCtxValid C.Valid uid vid net.nextId f0 f1 f2 f3
    let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    (∀ e ∈ bw, ∀ c : Ctx, V' e.src c ↔ V' e.dst (mapCtx e.weight c)) ∧
    (∀ e ∈ bw, ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) ∧
    (∀ e ∈ bw, (∀ id sl, e.src = .node id sl → id < net.nextId + extra) ∧
               (∀ id sl, e.dst = .node id sl → id < net.nextId + extra)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro e he c
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 : e0 ∈ net.wires := (List.mem_filter.mp he0f).1
    have hns := hW.noSock e0 he0; have hlt := hW.wireLt e0 he0
    dsimp only
    rw [updateCtxValid_detachAux4 C.Valid uid vid net.nextId f0 f1 f2 f3 e0.src (fun k => (hns k).1) hlt.1,
        updateCtxValid_detachAux4 C.Valid uid vid net.nextId f0 f1 f2 f3 e0.dst (fun k => (hns k).2) hlt.2]
    exact C.wireLaw e0 he0 c
  · intro e he k hk
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have hns := hW.noSock e0 (List.mem_filter.mp he0f).1 k
    have haux : ∀ ep, ep ≠ .sock k → detachAux4 uid vid ep ≠ .sock k := by
      intro ep hep; unfold detachAux4
      split
      · intro h; cases h; omega
      · split
        · intro h; cases h; omega
        · split
          · intro h; cases h; omega
          · split
            · intro h; cases h; omega
            · exact hep
    exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have hlt := hW.wireLt e0 (List.mem_filter.mp he0f).1
    have haux : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) →
        ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId + extra := by
      intro ep hep id sl hdet; unfold detachAux4 at hdet
      split at hdet
      · cases hdet
      · split at hdet
        · cases hdet
        · split at hdet
          · cases hdet
          · split at hdet
            · cases hdet
            · have := hep id sl hdet; omega
    exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩

private theorem updateCtxValid_wf_swap_sub (C : SubIntvCtxCert net) (uid vid : Nat)
    (f0 f1 f2 f3 : PortSlot → Ctx → Prop)
    (hwf0 : ∀ sl c, f0 sl c → AllIntvWF c) (hwf1 : ∀ sl c, f1 sl c → AllIntvWF c)
    (hwf2 : ∀ sl c, f2 sl c → AllIntvWF c) (hwf3 : ∀ sl c, f3 sl c → AllIntvWF c)
    (hsw0 : ∀ sl, DisjSwapClosed (f0 sl)) (hsw1 : ∀ sl, DisjSwapClosed (f1 sl))
    (hsw2 : ∀ sl, DisjSwapClosed (f2 sl)) (hsw3 : ∀ sl, DisjSwapClosed (f3 sl)) :
    let V' := updateCtxValid C.Valid uid vid net.nextId f0 f1 f2 f3
    (∀ ep c, V' ep c → AllIntvWF c) ∧ (∀ ep, DisjSwapClosed (V' ep)) := by
  constructor
  · intro ep c hc
    cases ep with
    | root => exact C.wfCtx .root c hc
    | sock k =>
      cases k with
      | zero => exact C.wfCtx _ c hc
      | succ k1 =>
        cases k1 with
        | zero => exact C.wfCtx _ c hc
        | succ k2 =>
          cases k2 with
          | zero => exact C.wfCtx _ c hc
          | succ k3 =>
            cases k3 with
            | zero => exact C.wfCtx _ c hc
            | succ _ => exact C.wfCtx _ c hc
    | node id sl =>
      dsimp only [updateCtxValid] at hc
      split at hc
      · exact hwf0 sl c hc
      · split at hc
        · exact hwf1 sl c hc
        · split at hc
          · exact hwf2 sl c hc
          · split at hc
            · exact hwf3 sl c hc
            · exact C.wfCtx _ c hc
  · intro ep
    cases ep with
    | root => exact C.swapClosed .root
    | sock k =>
      cases k with
      | zero => exact C.swapClosed _
      | succ k1 =>
        cases k1 with
        | zero => exact C.swapClosed _
        | succ k2 =>
          cases k2 with
          | zero => exact C.swapClosed _
          | succ k3 =>
            cases k3 with
            | zero => exact C.swapClosed _
            | succ _ => exact C.swapClosed _
    | node id sl =>
      dsimp only [updateCtxValid]
      split
      · exact hsw0 sl
      · split
        · exact hsw1 sl
        · split
          · exact hsw2 sl
          · split
            · exact hsw3 sl
            · exact C.swapClosed _

/-- **SECTION 3C HEADLINE 4 (`theorem_stepOpNet_nonBeta8_preserves_subIntvSlackCtx`)**:
    ALL `8/9` `NonBeta` CORE S8S10 RULES (`era`×5, `LN`, `PA`, `dup_ann`, `dup_comm` —
    EVEN WHEN EXISTING FANS ALREADY CARRY STRICT DYADIC SUB-INTERVALS `eff nd ⊂ nd.fanIntv`!)
    UNCONDITIONALLY PRESERVE:
      `OpNetFreshWF ∧ FanTowerConsistent ∧ PosFanHasDupLam ∧ HasSubIntvSlackCtx`! -/
private theorem subIntv_mkOldLaws (net : OpNet) (hW : OpNetFreshWF net) (C : SubIntvCtxCert net)
    (uid vid : Nat) (f0 f1 f2 f3 : PortSlot → Ctx → Prop) (e0 e1 e2 e3 : FanIntv) :
    let bn := removeOpNodes uid vid net.nodes
    let V' := updateCtxValid C.Valid uid vid net.nextId f0 f1 f2 f3
    let eff' := updateEff C.eff net.nextId e0 e1 e2 e3
    (∀ nd ∈ bn, isFanTag nd.tag → SubIntv (eff' nd.id) nd.fanIntv) ∧
    (∀ nd ∈ bn, isFanTag nd.tag → FanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) (eff' nd.id) V') ∧
    (∀ nd ∈ bn, nd.tag = .negTag .app → (∀ c, V' (.node nd.id .p1) c ↔ V' (.node nd.id .p0) c) ∧
                                        (∀ c, V' (.node nd.id .p2) c ↔ V' (.node nd.id .p0) c)) ∧
    (∀ nd ∈ bn, nd.tag = .posTag .lam →
      (∀ c, V' (.node nd.id .p2) c ↔ ∃ c0, V' (.node nd.id .p0) c0 ∧ c = shiftUpCtx c0) ∧
      ∃ Low : Ctx → Prop,
        (∀ cl, Low cl → AllHiLeOne cl ∧ AllIntvWF cl) ∧ DisjSwapClosed Low ∧
        (∀ σ, ∃ cl, ConsistentWith σ cl ∧ Low cl) ∧
        (∀ c, V' (.node nd.id .p1) c ↔ SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ V' (.node nd.id .p0) c0)) ∧
    (∀ nd ∈ bn, ∀ sl σ, ∃ c, ConsistentWith σ c ∧ V' (.node nd.id sl) c) := by
  dsimp only
  have hbnLt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId :=
    fun nd h => hW.idLt nd (List.mem_filter.mp h).1
  have holdV : ∀ nd ∈ removeOpNodes uid vid net.nodes, ∀ sl,
      updateCtxValid C.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id sl) = C.Valid (.node nd.id sl) :=
    fun nd h sl => updateCtxValid_old C.Valid uid vid net.nextId f0 f1 f2 f3 (hbnLt nd h) sl
  have holdE : ∀ nd ∈ removeOpNodes uid vid net.nodes,
      updateEff C.eff net.nextId e0 e1 e2 e3 nd.id = C.eff nd.id :=
    fun nd h => updateEff_old C.eff net.nextId e0 e1 e2 e3 (hbnLt nd h)
  refine ⟨fun nd h ht => by rw [holdE nd h]; exact C.effSub nd (List.mem_filter.mp h).1 ht,
          fun nd h ht c => by
            have hite : ∀ b : Bool, updateCtxValid C.Valid uid vid net.nextId f0 f1 f2 f3
                (if b then .node nd.id .p2 else .node nd.id .p1) =
                C.Valid (if b then .node nd.id .p2 else .node nd.id .p1) :=
              fun b => by cases b <;> exact holdV nd h _
            simp only [holdV nd h .p0, holdE nd h, hite]; exact C.fanLaw nd (List.mem_filter.mp h).1 ht c,
          fun nd h ht => by
            have hA := C.appLaw nd (List.mem_filter.mp h).1 ht
            exact ⟨fun c => by rw [holdV nd h .p1, holdV nd h .p0]; exact hA.1 c,
                   fun c => by rw [holdV nd h .p2, holdV nd h .p0]; exact hA.2 c⟩,
          fun nd h ht => by
            obtain ⟨h2, Low, hLow⟩ := C.lamLaw nd (List.mem_filter.mp h).1 ht
            refine ⟨fun c => by rw [holdV nd h .p2, holdV nd h .p0]; exact h2 c, Low, hLow.1, hLow.2.1, hLow.2.2.1,
                    fun c => by rw [holdV nd h .p1, holdV nd h .p0]; exact hLow.2.2.2 c⟩,
          fun nd h sl σ => by rw [holdV nd h sl]; exact C.realizable nd (List.mem_filter.mp h).1 sl σ⟩

private theorem nonBeta8_subIntv_LN (bridgeOf : Nat → PosHomeo → PosHomeo)
    (net : OpNet) (hW : OpNetFreshWF net) (C : SubIntvCtxCert net) (uid vid : Nat)
    (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .dupNeg) :
    Nonempty (SubIntvCtxCert (stepOpNet bridgeOf net uid vid).1) := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu
  obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have huid : u.id = uid := beq_iff_eq.mp hbu
  have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, C.Valid (.node uid .p0) c ↔ C.Valid (.node vid .p0) (mapCtx em.weight c) := by
    intro c; have h := C.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  let uE : FanIntv := FanIntv.unit
  unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  -- **RULE `LN` (`lam` vs `dupNeg`) WITH ARBITRARY SUB-INTERVAL `C.eff v.id`**!
  dsimp only
  obtain ⟨hL2, Low, hLowB, hLowSw, hLowR, hL1⟩ := C.lamLaw u hu hut
  rw [huid] at hL1 hL2
  have hVGate := C.fanLaw v hv (Or.inr hvt)
  rw [hvid] at hVGate
  have hvSub := C.effSub v hv (Or.inr hvt)
  rw [hvid] at hvSub
  let I_v : FanIntv := C.eff vid
  let I_v' : FanIntv := bwdIntv em.weight I_v
  let I_new : FanIntv := shiftUpIntv I_v'
  have hIv_wf : I_v.WF := hvSub.1
  have hIv'_wf : I_v'.WF := mapIntv_wf em.weight.inv hIv_wf
  have hInew_wf : I_new.WF := shiftUpIntv_wf hIv'_wf
  have hInew_ge1 : IntvGeOne I_new := shiftUpIntv_geOne I_v'
  let fl0 : PortSlot → Ctx → Prop := fun sl c =>
    match sl with
    | .p0 => C.Valid (.node vid .p1) (mapCtx em.weight c)
    | .p2 => ∃ c0, C.Valid (.node vid .p1) (mapCtx em.weight c0) ∧ c = shiftUpCtx c0
    | .p1 => SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ C.Valid (.node vid .p1) (mapCtx em.weight c0)
  let fl1 : PortSlot → Ctx → Prop := fun sl c =>
    match sl with
    | .p0 => C.Valid (.node vid .p2) (mapCtx em.weight c)
    | .p2 => ∃ c0, C.Valid (.node vid .p2) (mapCtx em.weight c0) ∧ c = shiftUpCtx c0
    | .p1 => SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ C.Valid (.node vid .p2) (mapCtx em.weight c0)
  let ffP : PortSlot → Ctx → Prop := fun sl =>
    match sl with | .p0 => C.Valid (.node uid .p1) | .p1 => fl0 .p1 | .p2 => fl1 .p1
  let ffN : PortSlot → Ctx → Prop := fun sl =>
    match sl with | .p0 => C.Valid (.node uid .p2) | .p1 => fl0 .p2 | .p2 => fl1 .p2
  let V' := updateCtxValid C.Valid uid vid net.nextId fl0 fl1 ffP ffN
  let eff' := updateEff C.eff net.nextId uE uE I_new I_new
  have hbw := baseWires_fresh_and_subIntvLaw net hW C uid vid fl0 fl1 ffP ffN 4
  have hold := subIntv_mkOldLaws net hW C uid vid fl0 fl1 ffP ffN uE uE I_new I_new
  have hV0 : ∀ sl, V' (.node net.nextId sl) = fl0 sl := fun sl => updateCtxValid_new0 C.Valid uid vid net.nextId fl0 fl1 ffP ffN sl
  have hV1 : ∀ sl, V' (.node (net.nextId + 1) sl) = fl1 sl := fun sl => updateCtxValid_new1 C.Valid uid vid net.nextId fl0 fl1 ffP ffN sl
  have hV2 : ∀ sl, V' (.node (net.nextId + 2) sl) = ffP sl := fun sl => updateCtxValid_new2 C.Valid uid vid net.nextId fl0 fl1 ffP ffN sl
  have hV3 : ∀ sl, V' (.node (net.nextId + 3) sl) = ffN sl := fun sl => updateCtxValid_new3 C.Valid uid vid net.nextId fl0 fl1 ffP ffN sl
  have hE2 : eff' (net.nextId + 2) = I_new := by
    unfold eff' updateEff
    have h0 : net.nextId + 2 ≠ net.nextId := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
    have h1 : net.nextId + 2 ≠ net.nextId + 1 := Nat.ne_of_gt (Nat.lt_succ_self _)
    rw [if_neg h0, if_neg h1, if_pos rfl]
  have hE3 : eff' (net.nextId + 3) = I_new := by
    unfold eff' updateEff
    have h0 : net.nextId + 3 ≠ net.nextId := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) (Nat.lt_succ_self _))
    have h1 : net.nextId + 3 ≠ net.nextId + 1 := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
    have h2 : net.nextId + 3 ≠ net.nextId + 2 := Nat.ne_of_gt (Nat.lt_succ_self _)
    rw [if_neg h0, if_neg h1, if_neg h2, if_pos rfl]
  have hwf_fl : ∀ (ep : PortEndpoint) (sl : PortSlot) (c : Ctx),
      (match sl with
       | .p0 => C.Valid ep (mapCtx em.weight c)
       | .p2 => ∃ c0, C.Valid ep (mapCtx em.weight c0) ∧ c = shiftUpCtx c0
       | .p1 => SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ C.Valid ep (mapCtx em.weight c0)) →
      AllIntvWF c := by
    intro ep sl c hc
    cases sl with
    | p0 => have h1 := mapCtx_allIntvWF em.weight.inv (C.wfCtx ep _ hc); rwa [mapCtx_bwd_fwd] at h1
    | p1 => intro p hp; exact (hc.1 p hp).1
    | p2 => rcases hc with ⟨c0, hc0, rfl⟩; have h1 := mapCtx_allIntvWF em.weight.inv (C.wfCtx ep _ hc0); rw [mapCtx_bwd_fwd] at h1; exact shiftUpCtx_allIntvWF h1
  have hsw_fl : ∀ (ep : PortEndpoint) (sl : PortSlot),
      DisjSwapClosed (fun c =>
        match sl with
        | .p0 => C.Valid ep (mapCtx em.weight c)
        | .p2 => ∃ c0, C.Valid ep (mapCtx em.weight c0) ∧ c = shiftUpCtx c0
        | .p1 => SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ C.Valid ep (mapCtx em.weight c0)) := by
    intro ep sl; cases sl with
    | p0 => exact disjSwapClosed_mapCtx em.weight (C.swapClosed ep)
    | p2 => exact disjSwapClosed_shiftUp_img (disjSwapClosed_mapCtx em.weight (C.swapClosed ep))
    | p1 =>
      have hH : DisjSwapClosed (fun h => ∃ c0, C.Valid ep (mapCtx em.weight c0) ∧ h = shiftUpCtx c0) :=
        disjSwapClosed_shiftUp_img (disjSwapClosed_mapCtx em.weight (C.swapClosed ep))
      intro a d I J b1 b2 hdisj ⟨hsp, hlow, c0, hhi, hc0⟩
      rcases disjSwapClosed_split_pred hLowSw hH a d I J b1 b2 hdisj ⟨hsp, hlow, ⟨c0, hc0, hhi⟩⟩ with ⟨hsp', hlow', ⟨c0', hc0', hhi'⟩⟩
      exact ⟨hsp', hlow', c0', hhi', hc0'⟩
  have hws := updateCtxValid_wf_swap_sub C uid vid fl0 fl1 ffP ffN
    (hwf_fl (.node vid .p1)) (hwf_fl (.node vid .p2))
    (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_fl _ .p1 | p2 => exact hwf_fl _ .p1)
    (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_fl _ .p2 | p2 => exact hwf_fl _ .p2)
    (hsw_fl (.node vid .p1)) (hsw_fl (.node vid .p2))
    (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact hsw_fl _ .p1 | p2 => exact hsw_fl _ .p1)
    (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact hsw_fl _ .p2 | p2 => exact hsw_fl _ .p2)
  have hreal_fl : ∀ (ep : PortEndpoint), (∀ σ, ∃ c, ConsistentWith σ c ∧ C.Valid ep c) →
      ∀ (sl : PortSlot) (σ : CtxOracle), ∃ c, ConsistentWith σ c ∧
        (match sl with
         | .p0 => C.Valid ep (mapCtx em.weight c)
         | .p2 => ∃ c0, C.Valid ep (mapCtx em.weight c0) ∧ c = shiftUpCtx c0
         | .p1 => SplitWF c ∧ Low (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ C.Valid ep (mapCtx em.weight c0)) := by
    intro ep hR sl σ; cases sl with
    | p0 =>
      obtain ⟨c1, hcon, hval⟩ := hR (mapOracle em.weight.inv σ)
      exact ⟨mapCtx em.weight.inv c1, (consistentWith_mapCtx em.weight.inv σ c1).mp hcon, by rw [mapCtx_fwd_bwd]; exact hval⟩
    | p2 =>
      obtain ⟨c1, hcon, hval⟩ := hR (mapOracle em.weight.inv (shiftUpOracle σ))
      let c0 := mapCtx em.weight.inv c1
      exact ⟨shiftUpCtx c0, (consistentWith_shiftUpCtx σ c0).mp ((consistentWith_mapCtx em.weight.inv (shiftUpOracle σ) c1).mp hcon),
             c0, by rw [mapCtx_fwd_bwd]; exact hval, rfl⟩
    | p1 =>
      obtain ⟨cl, hcl_con, hcl_low⟩ := hLowR σ
      obtain ⟨c1, h1_con, h1_val⟩ := hR (mapOracle em.weight.inv (shiftUpOracle σ))
      let c0 := mapCtx em.weight.inv c1
      have hc0_val : C.Valid ep (mapCtx em.weight c0) := by rw [mapCtx_fwd_bwd]; exact h1_val
      have hc0_wf : AllIntvWF c0 := by have := mapCtx_allIntvWF em.weight.inv (C.wfCtx ep _ hc0_val); rwa [mapCtx_bwd_fwd] at this
      have hc0_con : ConsistentWith σ (shiftUpCtx c0) :=
        (consistentWith_shiftUpCtx σ c0).mp ((consistentWith_mapCtx em.weight.inv (shiftUpOracle σ) c1).mp h1_con)
      have hclB := hLowB cl hcl_low
      have hsc_wf := shiftUpCtx_allIntvWF hc0_wf; have hsc_ge := shiftUpCtx_allGeOne c0
      refine ⟨cl ++ shiftUpCtx c0, consistentWith_append_disjKeys (fun p hp q hq heq =>
                intv_hiLeOne_not_geOne (hclB.2 p hp) (hclB.1 p hp) (heq ▸ hsc_ge q hq)) hcl_con hc0_con,
              fun p hp => by rcases List.mem_append.mp hp with hl | hr; exact ⟨hclB.2 p hl, Or.inl (hclB.1 p hl)⟩; exact ⟨hsc_wf p hr, Or.inr (hsc_ge p hr)⟩,
              by rw [lowPart_append, lowPart_of_allHiLeOne hclB.1, lowPart_of_allGeOne hsc_wf hsc_ge, List.append_nil]; exact hcl_low,
              c0, by rw [highPart_append, highPart_of_allHiLeOne hclB.2 hclB.1, highPart_of_allGeOne hsc_ge, List.nil_append], hc0_val⟩
  have hSubNew : SubIntv I_new
      ⟨barrierPt (dupLamFan v.fanWire em.weight) (dupLamCount (FanStep.dupLam em.weight :: v.tower)),
       (dupLamFan v.fanWire em.weight).fwd PosRat.one⟩ := by
    change SubIntv I_new ⟨barrierPt (dupLamFan v.fanWire em.weight) (v.dl + 1), (dupLamFan v.fanWire em.weight).fwd PosRat.one⟩
    rw [fanIntv_dupLamFan_eq_shiftUp v.fanWire em.weight v.dl]
    exact subIntv_shiftUpIntv (subIntv_bwdIntv em.weight hvSub)
  have hfN_gate : ∀ c, ffN .p0 c ↔ ∃ b c', PopCtx I_new b c c' ∧ (if b then ffN .p2 else ffN .p1) c' := by
    intro c; dsimp only [ffN, fl0, fl1]; rw [hL2 c]; constructor
    · rintro ⟨c0, hc0, rfl⟩
      obtain ⟨b, c1', hpopV, hvb⟩ := (hVGate (mapCtx em.weight c0)).mp ((hmLaw c0).mp hc0)
      change PopCtx I_v b _ _ at hpopV
      rw [show I_v = mapIntv em.weight I_v' from (mapIntv_bwdIntv em.weight I_v).symm] at hpopV
      obtain ⟨c1, rfl, hpop0⟩ := popCtx_bwdCtx em.weight hpopV
      refine ⟨b, shiftUpCtx c1, popCtx_shiftUpCtx hpop0, ?_⟩; cases b <;> exact ⟨c1, hvb, rfl⟩
    · rintro ⟨b, c', hpop, hcb⟩
      have hpop' : ∃ c1, c' = shiftUpCtx c1 ∧ C.Valid (if b then .node vid .p2 else .node vid .p1) (mapCtx em.weight c1) := by
        cases b <;> rcases hcb with ⟨c1, hv1, rfl⟩ <;> exact ⟨c1, rfl, hv1⟩
      rcases hpop' with ⟨c1, rfl, hvb⟩
      obtain ⟨c0, rfl, hpop0⟩ := popCtx_shiftUpCtx_back hpop
      refine ⟨c0, (hmLaw c0).mpr ((hVGate _).mpr ⟨b, mapCtx em.weight c1, ?_, hvb⟩), rfl⟩
      have hp := popCtx_mapCtx em.weight hpop0
      rwa [show mapIntv em.weight I_v' = I_v from mapIntv_bwdIntv em.weight I_v] at hp
  have hfP_gate : ∀ c, ffP .p0 c ↔ ∃ b c', PopCtx I_new b c c' ∧ (if b then ffP .p2 else ffP .p1) c' := by
    intro c; dsimp only [ffP, fl0, fl1]; rw [hL1 c]; constructor
    · rintro ⟨hsp, hlow, c0, hhi, hc0⟩
      obtain ⟨b, c1', hpopV, hvb⟩ := (hVGate (mapCtx em.weight c0)).mp ((hmLaw c0).mp hc0)
      change PopCtx I_v b _ _ at hpopV
      rw [show I_v = mapIntv em.weight I_v' from (mapIntv_bwdIntv em.weight I_v).symm] at hpopV
      obtain ⟨c1, rfl, hpop0⟩ := popCtx_bwdCtx em.weight hpopV
      have hpopH : PopCtx I_new b (highPart c) (shiftUpCtx c1) := by rw [hhi]; exact popCtx_shiftUpCtx hpop0
      obtain ⟨c', hpopC, hsp', hlow', hhi'⟩ := popCtx_lift_from_highPart hInew_wf hInew_ge1 hsp hpopH
      refine ⟨b, c', hpopC, ?_⟩; cases b <;> exact ⟨hsp', by rw [hlow']; exact hlow, c1, hhi', hvb⟩
    · rintro ⟨b, c', hpop, hcb⟩
      have hb_unp : SplitWF c' ∧ Low (lowPart c') ∧ ∃ c1, highPart c' = shiftUpCtx c1 ∧
          C.Valid (if b then .node vid .p2 else .node vid .p1) (mapCtx em.weight c1) := by cases b <;> exact hcb
      rcases hb_unp with ⟨hsp', hlow', c1, hhi', hvb⟩
      have hsp : SplitWF c := (popCtx_geOne_split hInew_wf hInew_ge1 hpop).2 hsp'
      obtain ⟨_, hlowEq, hpopH⟩ := (popCtx_geOne_split hInew_wf hInew_ge1 hpop).1 hsp
      rw [hhi'] at hpopH
      obtain ⟨c0, hhi0, hpop0⟩ := popCtx_shiftUpCtx_back hpopH
      refine ⟨hsp, by rw [← hlowEq]; exact hlow', c0, hhi0, (hmLaw c0).mpr ((hVGate _).mpr ⟨b, mapCtx em.weight c1, ?_, hvb⟩)⟩
      have hp := popCtx_mapCtx em.weight hpop0
      rwa [show mapIntv em.weight I_v' = I_v from mapIntv_bwdIntv em.weight I_v] at hp
  refine ⟨⟨V', eff', ?_, hws.1, hws.2, contractSockets4Op_wireLaw _ V' ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · rcases ht with h | h <;> cases h
    · rcases ht with h | h <;> cases h
    · rw [hE2]; exact hSubNew
    · rw [hE3]; exact hSubNew
    · exact hold.1 nd h4 ht
  · intro e he c
    rcases mem_cons8 he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
    · rw [hV0 .p0]; rfl
    · rw [hV1 .p0]; rfl
    · rw [hV2 .p0, mapCtx_id]; rfl
    · rw [hV3 .p0, mapCtx_id]; rfl
    · rw [hV0 .p1, hV2 .p1, mapCtx_id]
    · rw [hV1 .p1, hV2 .p2, mapCtx_id]
    · rw [hV3 .p1, hV0 .p2, mapCtx_id]
    · rw [hV3 .p2, hV1 .p2, mapCtx_id]
    · exact hbw.1 e h8 c
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · rcases ht with h | h <;> cases h
    · rcases ht with h | h <;> cases h
    · intro c; rw [hE2]; simpa [hV2, Bool.apply_cond] using hfP_gate c
    · intro c; rw [hE3]; simpa [hV3, Bool.apply_cond] using hfN_gate c
    · exact hold.2.1 nd h4 ht
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · cases ht
    · cases ht
    · cases ht
    · cases ht
    · exact hold.2.2.1 nd h4 ht
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · exact ⟨fun c => by rw [hV0 .p2, hV0 .p0], Low, hLowB, hLowSw, hLowR, fun c => by rw [hV0 .p1, hV0 .p0]⟩
    · exact ⟨fun c => by rw [hV1 .p2, hV1 .p0], Low, hLowB, hLowSw, hLowR, fun c => by rw [hV1 .p1, hV1 .p0]⟩
    · cases ht
    · cases ht
    · exact hold.2.2.2.1 nd h4 ht
  · intro nd hnd sl σ
    have hRv1 : ∀ τ, ∃ c, ConsistentWith τ c ∧ C.Valid (.node vid .p1) c := fun τ => by rw [← hvid]; exact C.realizable v hv .p1 τ
    have hRv2 : ∀ τ, ∃ c, ConsistentWith τ c ∧ C.Valid (.node vid .p2) c := fun τ => by rw [← hvid]; exact C.realizable v hv .p2 τ
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · rw [hV0 sl]; exact hreal_fl (.node vid .p1) hRv1 sl σ
    · rw [hV1 sl]; exact hreal_fl (.node vid .p2) hRv2 sl σ
    · rw [hV2 sl]; cases sl with
      | p0 => dsimp only [ffP]; rw [← huid]; exact C.realizable u hu .p1 σ
      | p1 => exact hreal_fl (.node vid .p1) hRv1 .p1 σ
      | p2 => exact hreal_fl (.node vid .p2) hRv2 .p1 σ
    · rw [hV3 sl]; cases sl with
      | p0 => dsimp only [ffN]; rw [← huid]; exact C.realizable u hu .p2 σ
      | p1 => exact hreal_fl (.node vid .p1) hRv1 .p2 σ
      | p2 => exact hreal_fl (.node vid .p2) hRv2 .p2 σ
    · exact hold.2.2.2.2 nd h4 sl σ

private theorem nonBeta8_subIntv_PA (bridgeOf : Nat → PosHomeo → PosHomeo)
    (net : OpNet) (hW : OpNetFreshWF net) (C : SubIntvCtxCert net) (uid vid : Nat)
    (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .app) :
    Nonempty (SubIntvCtxCert (stepOpNet bridgeOf net uid vid).1) := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu
  obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have huid : u.id = uid := beq_iff_eq.mp hbu
  have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, C.Valid (.node uid .p0) c ↔ C.Valid (.node vid .p0) (mapCtx em.weight c) := by
    intro c; have h := C.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  let uE : FanIntv := FanIntv.unit
  unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  -- **RULE `PA` (`dupPos` vs `app`) WITH ARBITRARY SUB-INTERVAL `C.eff u.id`**!
  dsimp only
  have hUGate := C.fanLaw u hu (Or.inl hut); rw [huid] at hUGate
  have hALaw := C.appLaw v hv hvt; rw [hvid] at hALaw
  have huSub := C.effSub u hu (Or.inl hut); rw [huid] at huSub
  let I_new := mapIntv em.weight (C.eff uid)
  let fa0 : PortSlot → Ctx → Prop := fun _ c => C.Valid (.node uid .p1) (mapCtx em.weight.inv c)
  let fa1 : PortSlot → Ctx → Prop := fun _ c => C.Valid (.node uid .p2) (mapCtx em.weight.inv c)
  let ffN : PortSlot → Ctx → Prop := fun sl => match sl with | .p0 => C.Valid (.node vid .p1) | .p1 => fa0 .p1 | .p2 => fa1 .p1
  let ffP : PortSlot → Ctx → Prop := fun sl => match sl with | .p0 => C.Valid (.node vid .p2) | .p1 => fa0 .p2 | .p2 => fa1 .p2
  let V' := updateCtxValid C.Valid uid vid net.nextId fa0 fa1 ffN ffP
  let eff' := updateEff C.eff net.nextId uE uE I_new I_new
  have hbw := baseWires_fresh_and_subIntvLaw net hW C uid vid fa0 fa1 ffN ffP 4
  have hold := subIntv_mkOldLaws net hW C uid vid fa0 fa1 ffN ffP uE uE I_new I_new
  have hV0 : ∀ sl, V' (.node net.nextId sl) = fa0 sl := fun sl => updateCtxValid_new0 C.Valid uid vid net.nextId fa0 fa1 ffN ffP sl
  have hV1 : ∀ sl, V' (.node (net.nextId + 1) sl) = fa1 sl := fun sl => updateCtxValid_new1 C.Valid uid vid net.nextId fa0 fa1 ffN ffP sl
  have hV2 : ∀ sl, V' (.node (net.nextId + 2) sl) = ffN sl := fun sl => updateCtxValid_new2 C.Valid uid vid net.nextId fa0 fa1 ffN ffP sl
  have hV3 : ∀ sl, V' (.node (net.nextId + 3) sl) = ffP sl := fun sl => updateCtxValid_new3 C.Valid uid vid net.nextId fa0 fa1 ffN ffP sl
  have hE2 : eff' (net.nextId + 2) = I_new := by
    unfold eff' updateEff
    have h0 : net.nextId + 2 ≠ net.nextId := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
    have h1 : net.nextId + 2 ≠ net.nextId + 1 := Nat.ne_of_gt (Nat.lt_succ_self _)
    rw [if_neg h0, if_neg h1, if_pos rfl]
  have hE3 : eff' (net.nextId + 3) = I_new := by
    unfold eff' updateEff
    have h0 : net.nextId + 3 ≠ net.nextId := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) (Nat.lt_succ_self _))
    have h1 : net.nextId + 3 ≠ net.nextId + 1 := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
    have h2 : net.nextId + 3 ≠ net.nextId + 2 := Nat.ne_of_gt (Nat.lt_succ_self _)
    rw [if_neg h0, if_neg h1, if_neg h2, if_pos rfl]
  have hwf_fa : ∀ (ep : PortEndpoint) (c : Ctx), C.Valid ep (mapCtx em.weight.inv c) → AllIntvWF c := fun ep c hc => by
    have h1 := mapCtx_allIntvWF em.weight (C.wfCtx ep _ hc); rwa [mapCtx_fwd_bwd] at h1
  have hws := updateCtxValid_wf_swap_sub C uid vid fa0 fa1 ffN ffP
    (fun _ => hwf_fa (.node uid .p1)) (fun _ => hwf_fa (.node uid .p2))
    (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_fa _ | p2 => exact hwf_fa _)
    (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_fa _ | p2 => exact hwf_fa _)
    (fun _ => disjSwapClosed_mapCtx em.weight.inv (C.swapClosed _))
    (fun _ => disjSwapClosed_mapCtx em.weight.inv (C.swapClosed _))
    (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact disjSwapClosed_mapCtx em.weight.inv (C.swapClosed _) | p2 => exact disjSwapClosed_mapCtx em.weight.inv (C.swapClosed _))
    (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact disjSwapClosed_mapCtx em.weight.inv (C.swapClosed _) | p2 => exact disjSwapClosed_mapCtx em.weight.inv (C.swapClosed _))
  have hSubNew : SubIntv I_new
      ⟨barrierPt (PosHomeo.comp u.fanWire em.weight) (dupLamCount (FanStep.dupCommP em.weight :: u.tower)),
       (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ := by
    change SubIntv I_new ⟨barrierPt (PosHomeo.comp u.fanWire em.weight) u.dl, (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩
    rw [fanIntv_dupCommP_eq_mapIntv u.fanWire em.weight u.dl]
    exact subIntv_mapIntv em.weight huSub
  have hgate_PA : ∀ (ep : PortEndpoint), (∀ c, C.Valid ep c ↔ C.Valid (.node vid .p0) c) →
      ∀ c, C.Valid ep c ↔ ∃ b c', PopCtx I_new b c c' ∧
        C.Valid (if b then .node uid .p2 else .node uid .p1) (mapCtx em.weight.inv c') := by
    intro ep hep c; rw [hep c]
    have h1 : C.Valid (.node vid .p0) c ↔ C.Valid (.node uid .p0) (mapCtx em.weight.inv c) := by
      have := hmLaw (mapCtx em.weight.inv c); rw [mapCtx_fwd_bwd] at this; exact this.symm
    rw [h1, hUGate]; constructor
    · rintro ⟨b, c', hpop, hvb⟩
      have hpop' := popCtx_mapCtx em.weight hpop; rw [mapCtx_fwd_bwd] at hpop'
      exact ⟨b, mapCtx em.weight c', hpop', by rw [mapCtx_bwd_fwd]; exact hvb⟩
    · rintro ⟨b, c', hpop, hvb⟩
      have hpop' := popCtx_mapCtx em.weight.inv hpop
      rw [show mapIntv em.weight.inv I_new = C.eff uid from bwdIntv_mapIntv em.weight (C.eff uid)] at hpop'
      exact ⟨b, mapCtx em.weight.inv c', hpop', hvb⟩
  refine ⟨⟨V', eff', ?_, hws.1, hws.2, contractSockets4Op_wireLaw _ V' ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · rcases ht with h | h <;> cases h
    · rcases ht with h | h <;> cases h
    · rw [hE2]; exact hSubNew
    · rw [hE3]; exact hSubNew
    · exact hold.1 nd h4 ht
  · intro e he c
    rcases mem_cons8 he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
    · rw [hV0 .p0]; dsimp only [V', updateCtxValid, fa0]; rw [mapCtx_bwd_fwd]
    · rw [hV1 .p0]; dsimp only [V', updateCtxValid, fa1]; rw [mapCtx_bwd_fwd]
    · rw [hV2 .p0, mapCtx_id]; rfl
    · rw [hV3 .p0, mapCtx_id]; rfl
    · rw [hV2 .p1, hV0 .p1, mapCtx_id]
    · rw [hV2 .p2, hV1 .p1, mapCtx_id]
    · rw [hV0 .p2, hV3 .p1, mapCtx_id]
    · rw [hV1 .p2, hV3 .p2, mapCtx_id]
    · exact hbw.1 e h8 c
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · rcases ht with h | h <;> cases h
    · rcases ht with h | h <;> cases h
    · intro c; rw [hE2]; simpa [hV2, ffN, fa0, fa1, Bool.apply_cond] using hgate_PA (.node vid .p1) hALaw.1 c
    · intro c; rw [hE3]; simpa [hV3, ffP, fa0, fa1, Bool.apply_cond] using hgate_PA (.node vid .p2) hALaw.2 c
    · exact hold.2.1 nd h4 ht
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · exact ⟨fun c => by rw [hV0 .p1, hV0 .p0], fun c => by rw [hV0 .p2, hV0 .p0]⟩
    · exact ⟨fun c => by rw [hV1 .p1, hV1 .p0], fun c => by rw [hV1 .p2, hV1 .p0]⟩
    · cases ht
    · cases ht
    · exact hold.2.2.1 nd h4 ht
  · intro nd hnd ht
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · cases ht
    · cases ht
    · cases ht
    · cases ht
    · exact hold.2.2.2.1 nd h4 ht
  · intro nd hnd sl σ
    have hRu : ∀ sl', ∃ c, ConsistentWith σ c ∧ C.Valid (.node uid sl') (mapCtx em.weight.inv c) := fun sl' => by
      obtain ⟨c0, hc0, hv0⟩ := C.realizable u hu sl' (mapOracle em.weight σ)
      exact ⟨mapCtx em.weight c0, (consistentWith_mapCtx em.weight σ c0).mp hc0, by rw [mapCtx_bwd_fwd, ← huid]; exact hv0⟩
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · rw [hV0 sl]; exact hRu .p1
    · rw [hV1 sl]; exact hRu .p2
    · rw [hV2 sl]; cases sl with
      | p0 => dsimp only [ffN]; rw [← hvid]; exact C.realizable v hv .p1 σ
      | p1 => exact hRu .p1
      | p2 => exact hRu .p2
    · rw [hV3 sl]; cases sl with
      | p0 => dsimp only [ffP]; rw [← hvid]; exact C.realizable v hv .p2 σ
      | p1 => exact hRu .p1
      | p2 => exact hRu .p2
    · exact hold.2.2.2.2 nd h4 sl σ

private theorem nonBeta8_subIntv_PN (bridgeOf : Nat → PosHomeo → PosHomeo)
    (net : OpNet) (hW : OpNetFreshWF net) (C : SubIntvCtxCert net) (uid vid : Nat)
    (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg) :
    Nonempty (SubIntvCtxCert (stepOpNet bridgeOf net uid vid).1) := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu
  obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have huid : u.id = uid := beq_iff_eq.mp hbu
  have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, C.Valid (.node uid .p0) c ↔ C.Valid (.node vid .p0) (mapCtx em.weight c) := by
    intro c; have h := C.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  let dF : PortSlot → Ctx → Prop := fun _ => C.Valid .root
  let uE : FanIntv := FanIntv.unit
  unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  -- **RULES `dup_ann` & `dup_comm` WITH ARBITRARY SUB-INTERVALS `C.eff u.id`, `C.eff v.id`**!
  dsimp only
  have hUGate := C.fanLaw u hu (Or.inl hut); rw [huid] at hUGate
  have hVGate := C.fanLaw v hv (Or.inr hvt); rw [hvid] at hVGate
  have huSub := C.effSub u hu (Or.inl hut); rw [huid] at huSub
  have hvSub := C.effSub v hv (Or.inr hvt); rw [hvid] at hvSub
  have hde := subIntvCtx_eff_disjOrEq C hu hv hem hut hvt
    (by rw [huid]; exact hmsrc) (by rw [hvid]; exact hmdst)
  rw [huid, hvid] at hde
  let Iu := C.eff uid; let Iv := C.eff vid
  let Iu' := mapIntv em.weight Iu; let Iv' := bwdIntv em.weight Iv
  have hIu_wf : Iu.WF := huSub.1; have hIv_wf : Iv.WF := hvSub.1
  by_cases hann : em.weight.fwd u.fanPt = v.fanPt
  · rw [if_pos hann]; dsimp only
    have hIntvEq : Iu' = Iv := by
      rcases hde with heq | hdisj
      · exact heq
      · rcases hdisj with ⟨bv, hlo, hle⟩ | ⟨bu', hlo, hle⟩
        · have hlt : Iu'.hi < Iv.hi := PosRat.lt_of_le_of_lt hle (hIv_wf bv hlo)
          change em.weight.fwd Iu.hi < Iv.hi at hlt
          rw [huSub.2.1, hvSub.2.1] at hlt
          change em.weight.fwd u.fanPt < v.fanPt at hlt
          rw [hann] at hlt
          exact False.elim (PosRat.lt_irrefl v.fanPt hlt)
        · have hlt : Iv.hi < Iu'.hi := PosRat.lt_of_le_of_lt hle (mapIntv_wf em.weight hIu_wf bu' hlo)
          change Iv.hi < em.weight.fwd Iu.hi at hlt
          rw [huSub.2.1, hvSub.2.1] at hlt
          change v.fanPt < em.weight.fwd u.fanPt at hlt
          rw [hann] at hlt
          exact False.elim (PosRat.lt_irrefl v.fanPt hlt)
    have hMatch : ∀ (b : Bool) (c : Ctx),
        C.Valid (if b then .node uid .p2 else .node uid .p1) c ↔
        C.Valid (if b then .node vid .p2 else .node vid .p1) (mapCtx em.weight c) := by
      intro b c; constructor
      · intro hcu
        have hc0 : C.Valid (.node uid .p0) ((Iu, b) :: c) := (hUGate _).mpr ⟨b, c, PopCtx.here c, hcu⟩
        have hcV : C.Valid (.node vid .p0) ((Iv, b) :: mapCtx em.weight c) := by
          have h1 := (hmLaw _).mp hc0
          change C.Valid (.node vid .p0) ((Iu', b) :: mapCtx em.weight c) at h1
          rwa [hIntvEq] at h1
        obtain ⟨b', c', hpop, hcb'⟩ := (hVGate _).mp hcV
        obtain ⟨rfl, rfl⟩ := popCtx_unique hIv_wf (PopCtx.here _) hpop; exact hcb'
      · intro hcv
        have hcV : C.Valid (.node vid .p0) ((Iv, b) :: mapCtx em.weight c) :=
          (hVGate _).mpr ⟨b, mapCtx em.weight c, PopCtx.here _, hcv⟩
        have hc0 : C.Valid (.node uid .p0) ((Iu, b) :: c) := by
          apply (hmLaw _).mpr
          change C.Valid (.node vid .p0) ((Iu', b) :: mapCtx em.weight c)
          rwa [hIntvEq]
        obtain ⟨b', c', hpop, hcb'⟩ := (hUGate _).mp hc0
        obtain ⟨rfl, rfl⟩ := popCtx_unique hIu_wf (PopCtx.here _) hpop; exact hcb'
    let V' := updateCtxValid C.Valid uid vid net.nextId dF dF dF dF
    let eff' := updateEff C.eff net.nextId uE uE uE uE
    have hbw := baseWires_fresh_and_subIntvLaw net hW C uid vid dF dF dF dF 0
    have hws := updateCtxValid_wf_swap_sub C uid vid dF dF dF dF
      (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root)
      (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root)
    have hold := subIntv_mkOldLaws net hW C uid vid dF dF dF dF uE uE uE uE
    refine ⟨⟨V', eff', hold.1, hws.1, hws.2, contractSockets4Op_wireLaw _ V' ?_,
            hold.2.1, hold.2.2.1, hold.2.2.2.1, hold.2.2.2.2⟩⟩
    intro e he c
    rcases List.mem_cons.mp he with rfl | h1
    · exact hMatch false c
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hMatch true c
      · exact hbw.1 e h2 c
  · -- **RULE `dup_comm`**
    rw [if_neg hann]; dsimp only
    have hDisj' : IntvDisjoint Iu' Iv := by
      rcases hde with heq | hd
      · have hhi := congrArg FanIntv.hi heq
        change em.weight.fwd Iu.hi = Iv.hi at hhi
        rw [huSub.2.1, hvSub.2.1] at hhi; exact False.elim (hann hhi)
      · exact hd
    have hDisj : IntvDisjoint Iu Iv' := by
      have h1 := (mapIntv_disjoint_iff em.weight.inv Iu' Iv).mpr hDisj'
      rwa [show mapIntv em.weight.inv Iu' = Iu from bwdIntv_mapIntv em.weight Iu] at h1
    have hIu'_wf : Iu'.WF := mapIntv_wf em.weight hIu_wf
    have hIv'_wf : Iv'.WF := mapIntv_wf em.weight.inv hIv_wf
    have hne_u_v' : Iu ≠ Iv' := intvDisjoint_ne hIu_wf hDisj
    have hne_v_u' : Iv ≠ Iu' := intvDisjoint_ne hIv_wf (intvDisjoint_symm hDisj')
    let fcn0 : PortSlot → Ctx → Prop := fun sl c => match sl with
      | .p0 => C.Valid (.node uid .p1) c | .p1 => C.Valid (.node uid .p1) ((Iv', false) :: c) | .p2 => C.Valid (.node uid .p1) ((Iv', true) :: c)
    let fcn1 : PortSlot → Ctx → Prop := fun sl c => match sl with
      | .p0 => C.Valid (.node uid .p2) c | .p1 => C.Valid (.node uid .p2) ((Iv', false) :: c) | .p2 => C.Valid (.node uid .p2) ((Iv', true) :: c)
    let fcp0 : PortSlot → Ctx → Prop := fun sl c => match sl with
      | .p0 => C.Valid (.node vid .p1) c | .p1 => C.Valid (.node uid .p1) ((Iv', false) :: mapCtx em.weight.inv c) | .p2 => C.Valid (.node uid .p2) ((Iv', false) :: mapCtx em.weight.inv c)
    let fcp1 : PortSlot → Ctx → Prop := fun sl c => match sl with
      | .p0 => C.Valid (.node vid .p2) c | .p1 => C.Valid (.node uid .p1) ((Iv', true) :: mapCtx em.weight.inv c) | .p2 => C.Valid (.node uid .p2) ((Iv', true) :: mapCtx em.weight.inv c)
    let V' := updateCtxValid C.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1
    let eff' := updateEff C.eff net.nextId Iv' Iv' Iu' Iu'
    have hbw := baseWires_fresh_and_subIntvLaw net hW C uid vid fcn0 fcn1 fcp0 fcp1 4
    have hold := subIntv_mkOldLaws net hW C uid vid fcn0 fcn1 fcp0 fcp1 Iv' Iv' Iu' Iu'
    have hV0 : ∀ sl, V' (.node net.nextId sl) = fcn0 sl := fun sl => updateCtxValid_new0 C.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1 sl
    have hV1 : ∀ sl, V' (.node (net.nextId + 1) sl) = fcn1 sl := fun sl => updateCtxValid_new1 C.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1 sl
    have hV2 : ∀ sl, V' (.node (net.nextId + 2) sl) = fcp0 sl := fun sl => updateCtxValid_new2 C.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1 sl
    have hV3 : ∀ sl, V' (.node (net.nextId + 3) sl) = fcp1 sl := fun sl => updateCtxValid_new3 C.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1 sl
    have hE0 : eff' net.nextId = Iv' := by unfold eff' updateEff; exact if_pos rfl
    have hE1 : eff' (net.nextId + 1) = Iv' := by
      unfold eff' updateEff
      have h0 : net.nextId + 1 ≠ net.nextId := Nat.ne_of_gt (Nat.lt_succ_self _)
      rw [if_neg h0, if_pos rfl]
    have hE2 : eff' (net.nextId + 2) = Iu' := by
      unfold eff' updateEff
      have h0 : net.nextId + 2 ≠ net.nextId := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
      have h1 : net.nextId + 2 ≠ net.nextId + 1 := Nat.ne_of_gt (Nat.lt_succ_self _)
      rw [if_neg h0, if_neg h1, if_pos rfl]
    have hE3 : eff' (net.nextId + 3) = Iu' := by
      unfold eff' updateEff
      have h0 : net.nextId + 3 ≠ net.nextId := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) (Nat.lt_succ_self _))
      have h1 : net.nextId + 3 ≠ net.nextId + 1 := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))
      have h2 : net.nextId + 3 ≠ net.nextId + 2 := Nat.ne_of_gt (Nat.lt_succ_self _)
      rw [if_neg h0, if_neg h1, if_neg h2, if_pos rfl]
    have hwf_cons : ∀ (ep : PortEndpoint) (bj : Bool) (c : Ctx), C.Valid ep ((Iv', bj) :: c) → AllIntvWF c :=
      fun ep bj c hc p hp => C.wfCtx ep _ hc p (List.mem_cons_of_mem _ hp)
    have hwf_consM : ∀ (ep : PortEndpoint) (bj : Bool) (c : Ctx), C.Valid ep ((Iv', bj) :: mapCtx em.weight.inv c) → AllIntvWF c :=
      fun ep bj c hc => by have h1 := mapCtx_allIntvWF em.weight (hwf_cons ep bj _ hc); rwa [mapCtx_fwd_bwd] at h1
    have hws := updateCtxValid_wf_swap_sub C uid vid fcn0 fcn1 fcp0 fcp1
      (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_cons _ false | p2 => exact hwf_cons _ true)
      (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_cons _ false | p2 => exact hwf_cons _ true)
      (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_consM _ false | p2 => exact hwf_consM _ false)
      (fun sl => by cases sl with | p0 => exact C.wfCtx _ | p1 => exact hwf_consM _ true | p2 => exact hwf_consM _ true)
      (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact disjSwapClosed_cons (C.swapClosed _) _ | p2 => exact disjSwapClosed_cons (C.swapClosed _) _)
      (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact disjSwapClosed_cons (C.swapClosed _) _ | p2 => exact disjSwapClosed_cons (C.swapClosed _) _)
      (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact disjSwapClosed_mapCtx em.weight.inv (disjSwapClosed_cons (C.swapClosed _) _) | p2 => exact disjSwapClosed_mapCtx em.weight.inv (disjSwapClosed_cons (C.swapClosed _) _))
      (fun sl => by cases sl with | p0 => exact C.swapClosed _ | p1 => exact disjSwapClosed_mapCtx em.weight.inv (disjSwapClosed_cons (C.swapClosed _) _) | p2 => exact disjSwapClosed_mapCtx em.weight.inv (disjSwapClosed_cons (C.swapClosed _) _))
    have hcn_gate : ∀ (bi : Bool) (c : Ctx),
        C.Valid (if bi then .node uid .p2 else .node uid .p1) c ↔
        ∃ bj c', PopCtx Iv' bj c c' ∧ C.Valid (if bi then .node uid .p2 else .node uid .p1) ((Iv', bj) :: c') := by
      intro bi c; constructor
      · intro hcu
        have hc0 : C.Valid (.node uid .p0) ((Iu, bi) :: c) := (hUGate _).mpr ⟨bi, c, PopCtx.here c, hcu⟩
        obtain ⟨bj, cv', hpopV, _⟩ := (hVGate _).mp ((hmLaw _).mp hc0)
        have hpop0 := popCtx_mapCtx em.weight.inv hpopV
        rw [show mapIntv em.weight.inv Iv = Iv' from rfl, mapCtx_bwd_fwd] at hpop0
        obtain ⟨c', _, hpopC⟩ := popCtx_cons_of_ne hne_u_v'.symm hpop0
        exact ⟨bj, c', hpopC, (disjSwapClosed_iff_popCtx (C.swapClosed _) hpopC).mp hcu⟩
      · rintro ⟨bj, c', hpopC, hcons⟩
        exact (disjSwapClosed_iff_popCtx (C.swapClosed _) hpopC).mpr hcons
    have hcp_gate : ∀ (bj : Bool) (c : Ctx),
        C.Valid (if bj then .node vid .p2 else .node vid .p1) c ↔
        ∃ bi c', PopCtx Iu' bi c c' ∧ C.Valid (if bi then .node uid .p2 else .node uid .p1) ((Iv', bj) :: mapCtx em.weight.inv c') := by
      intro bj c; constructor
      · intro hcv
        have hcV : C.Valid (.node vid .p0) ((Iv, bj) :: c) := (hVGate _).mpr ⟨bj, c, PopCtx.here c, hcv⟩
        have hc0 : C.Valid (.node uid .p0) ((Iv', bj) :: mapCtx em.weight.inv c) := by
          apply (hmLaw _).mpr
          change C.Valid (.node vid .p0) ((mapIntv em.weight Iv', bj) :: mapCtx em.weight (mapCtx em.weight.inv c))
          rwa [show mapIntv em.weight Iv' = Iv from mapIntv_bwdIntv em.weight Iv, mapCtx_fwd_bwd]
        obtain ⟨bi, cu', hpopU, hcu'⟩ := (hUGate _).mp hc0
        obtain ⟨r', rfl, hpopR⟩ := popCtx_cons_of_ne hne_u_v' hpopU
        have hpopM := popCtx_mapCtx em.weight hpopR
        rw [mapCtx_fwd_bwd] at hpopM
        exact ⟨bi, mapCtx em.weight r', hpopM, by rw [mapCtx_bwd_fwd]; exact hcu'⟩
      · rintro ⟨bi, c', hpopC, hcu'⟩
        have hpopR := popCtx_mapCtx em.weight.inv hpopC
        rw [show mapIntv em.weight.inv Iu' = Iu from bwdIntv_mapIntv em.weight Iu] at hpopR
        have hc0 : C.Valid (.node uid .p0) ((Iv', bj) :: mapCtx em.weight.inv c) :=
          (hUGate _).mpr ⟨bi, (Iv', bj) :: mapCtx em.weight.inv c', PopCtx.skip Iv' bj hDisj hpopR, hcu'⟩
        have hcV : C.Valid (.node vid .p0) ((Iv, bj) :: c) := by
          have h1 := (hmLaw _).mp hc0
          change C.Valid (.node vid .p0) ((mapIntv em.weight Iv', bj) :: mapCtx em.weight (mapCtx em.weight.inv c)) at h1
          rwa [show mapIntv em.weight Iv' = Iv from mapIntv_bwdIntv em.weight Iv, mapCtx_fwd_bwd] at h1
        obtain ⟨bj', cv', hpopV, hcv'⟩ := (hVGate _).mp hcV
        obtain ⟨rfl, rfl⟩ := popCtx_unique hIv_wf (PopCtx.here c) hpopV; exact hcv'
    have hRealCross : ∀ (bi bj : Bool) (σ : CtxOracle),
        ∃ c, ConsistentWith σ c ∧ C.Valid (if bi then .node uid .p2 else .node uid .p1) ((Iv', bj) :: c) := by
      intro bi bj σ
      obtain ⟨c0, hcon, hval⟩ := C.realizable u hu (if bi then .p2 else .p1) (shiftOracle Iv' bj σ)
      obtain ⟨bj', c', hpop, hcons⟩ := (hcn_gate bi c0).mp (by cases bi <;> simpa [huid] using hval)
      obtain ⟨hbj, hcon'⟩ := consistentWith_popCtx hIv'_wf hpop (shiftOracle Iv' bj σ) hcon
      have hbj_eq : bj' = bj := by unfold shiftOracle at hbj; simpa using hbj
      subst hbj_eq; rw [tailOracle_shiftOracle] at hcon'; exact ⟨c', hcon', hcons⟩
    have hSubN : SubIntv Iv'
        ⟨barrierPt (PosHomeo.comp v.fanWire em.weight.inv) (dupLamCount (FanStep.dupCommN em.weight :: v.tower)),
         (PosHomeo.comp v.fanWire em.weight.inv).fwd PosRat.one⟩ := by
      change SubIntv Iv' ⟨barrierPt (PosHomeo.comp v.fanWire em.weight.inv) v.dl, (PosHomeo.comp v.fanWire em.weight.inv).fwd PosRat.one⟩
      rw [fanIntv_dupCommN_eq_bwdIntv v.fanWire em.weight v.dl]; exact subIntv_bwdIntv em.weight hvSub
    have hSubP : SubIntv Iu'
        ⟨barrierPt (PosHomeo.comp u.fanWire em.weight) (dupLamCount (FanStep.dupCommP em.weight :: u.tower)),
         (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ := by
      change SubIntv Iu' ⟨barrierPt (PosHomeo.comp u.fanWire em.weight) u.dl, (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩
      rw [fanIntv_dupCommP_eq_mapIntv u.fanWire em.weight u.dl]; exact subIntv_mapIntv em.weight huSub
    refine ⟨⟨V', eff', ?_, hws.1, hws.2, contractSockets4Op_wireLaw _ V' ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro nd hnd ht
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
      · rw [hE0]; exact hSubN
      · rw [hE1]; exact hSubN
      · rw [hE2]; exact hSubP
      · rw [hE3]; exact hSubP
      · exact hold.1 nd h4 ht
    · intro e he c
      rcases mem_cons8 he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h8
      · rw [hV0 .p0, mapCtx_id]; rfl
      · rw [hV1 .p0, mapCtx_id]; rfl
      · rw [hV2 .p0, mapCtx_id]; rfl
      · rw [hV3 .p0, mapCtx_id]; rfl
      · rw [hV0 .p1, hV2 .p1]; dsimp only [fcn0, fcp0]; rw [mapCtx_bwd_fwd]
      · rw [hV0 .p2, hV3 .p1]; dsimp only [fcn0, fcp1]; rw [mapCtx_bwd_fwd]
      · rw [hV1 .p1, hV2 .p2]; dsimp only [fcn1, fcp0]; rw [mapCtx_bwd_fwd]
      · rw [hV1 .p2, hV3 .p2]; dsimp only [fcn1, fcp1]; rw [mapCtx_bwd_fwd]
      · exact hbw.1 e h8 c
    · intro nd hnd ht
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
      · intro c; rw [hE0]; simpa [hV0, fcn0, Bool.apply_cond] using hcn_gate false c
      · intro c; rw [hE1]; simpa [hV1, fcn1, Bool.apply_cond] using hcn_gate true c
      · intro c; rw [hE2]; simpa [hV2, fcp0, Bool.apply_cond] using hcp_gate false c
      · intro c; rw [hE3]; simpa [hV3, fcp1, Bool.apply_cond] using hcp_gate true c
      · exact hold.2.1 nd h4 ht
    · intro nd hnd ht
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
      · cases ht
      · cases ht
      · cases ht
      · cases ht
      · exact hold.2.2.1 nd h4 ht
    · intro nd hnd ht
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
      · cases ht
      · cases ht
      · cases ht
      · cases ht
      · exact hold.2.2.2.1 nd h4 ht
    · intro nd hnd sl σ
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
      · rw [hV0 sl]; cases sl with
        | p0 => dsimp only [fcn0]; rw [← huid]; exact C.realizable u hu .p1 σ
        | p1 => exact hRealCross false false σ
        | p2 => exact hRealCross false true σ
      · rw [hV1 sl]; cases sl with
        | p0 => dsimp only [fcn1]; rw [← huid]; exact C.realizable u hu .p2 σ
        | p1 => exact hRealCross true false σ
        | p2 => exact hRealCross true true σ
      · rw [hV2 sl]; cases sl with
        | p0 => dsimp only [fcp0]; rw [← hvid]; exact C.realizable v hv .p1 σ
        | p1 => obtain ⟨c, hc, hv'⟩ := hRealCross false false (mapOracle em.weight σ)
                exact ⟨mapCtx em.weight c, (consistentWith_mapCtx em.weight σ c).mp hc, by dsimp only [fcp0]; rw [mapCtx_bwd_fwd]; exact hv'⟩
        | p2 => obtain ⟨c, hc, hv'⟩ := hRealCross true false (mapOracle em.weight σ)
                exact ⟨mapCtx em.weight c, (consistentWith_mapCtx em.weight σ c).mp hc, by dsimp only [fcp0]; rw [mapCtx_bwd_fwd]; exact hv'⟩
      · rw [hV3 sl]; cases sl with
        | p0 => dsimp only [fcp1]; rw [← hvid]; exact C.realizable v hv .p2 σ
        | p1 => obtain ⟨c, hc, hv'⟩ := hRealCross false true (mapOracle em.weight σ)
                exact ⟨mapCtx em.weight c, (consistentWith_mapCtx em.weight σ c).mp hc, by dsimp only [fcp1]; rw [mapCtx_bwd_fwd]; exact hv'⟩
        | p2 => obtain ⟨c, hc, hv'⟩ := hRealCross true true (mapOracle em.weight σ)
                exact ⟨mapCtx em.weight c, (consistentWith_mapCtx em.weight σ c).mp hc, by dsimp only [fcp1]; rw [mapCtx_bwd_fwd]; exact hv'⟩
      · exact hold.2.2.2.2 nd h4 sl σ

theorem theorem_stepOpNet_nonBeta8_preserves_subIntvSlackCtx
    (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf)
    {net : OpNet} (hW : OpNetFreshWF net) (hT : FanTowerConsistent net) (hP : PosFanHasDupLam net)
    (hSC : HasSubIntvSlackCtx net) (uid vid : Nat) (hNoBeta : IsNonBetaStep net uid vid) :
    let net' := (stepOpNet bridgeOf net uid vid).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧ HasSubIntvSlackCtx net' := by
  rcases hSC with ⟨⟨C, S⟩⟩
  have hS' := theorem_stepOpNet_all9_preserves_exactPortSlack bridgeOf hBr hW hT hP ⟨S⟩ uid vid
  rcases hS'.2.2.2 with ⟨S'⟩
  refine ⟨hS'.1, hS'.2.1, hS'.2.2.1, ?_⟩
  suffices hC' : Nonempty (SubIntvCtxCert (stepOpNet bridgeOf net uid vid).1) by
    rcases hC' with ⟨C'⟩; exact ⟨⟨C', S'⟩⟩
  have hfall : Nonempty (SubIntvCtxCert { net with wires := contractSockets4Op net.wires }) :=
    ⟨⟨C.Valid, C.eff, C.effSub, C.wfCtx, C.swapClosed,
      contractSockets4Op_wireLaw net.wires C.Valid C.wireLaw,
      C.fanLaw, C.appLaw, C.lamLaw, C.realizable⟩⟩
  unfold stepOpNet stepOpStage1
  cases hfu : findOpNode net.nodes uid with
  | none => exact hfall
  | some u =>
    cases hfv : findOpNode net.nodes vid with
    | none => exact hfall
    | some v =>
      cases hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none => exact hfall
      | some em =>
        dsimp only
        obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu
        obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
        have huid : u.id = uid := beq_iff_eq.mp hbu
        have hvid : v.id = vid := beq_iff_eq.mp hbv
        let bn := removeOpNodes uid vid net.nodes
        let dF : PortSlot → Ctx → Prop := fun _ => C.Valid .root
        let uE : FanIntv := FanIntv.unit
        have h2era : ∀ (tg1 tg2 : NodeTag) (hF1 : ¬ isFanTag tg1) (hF2 : ¬ isFanTag tg2)
            (hA1 : tg1 ≠ .negTag .app) (hA2 : tg2 ≠ .negTag .app)
            (hL1 : tg1 ≠ .posTag .lam) (hL2 : tg2 ≠ .posTag .lam)
            (ep1 ep2 s1 s2 : PortEndpoint)
            (hR1 : ∀ σ, ∃ c, ConsistentWith σ c ∧ C.Valid ep1 c)
            (hR2 : ∀ σ, ∃ c, ConsistentWith σ c ∧ C.Valid ep2 c)
            (hEq1 : updateCtxValid C.Valid uid vid net.nextId (fun _ => C.Valid ep1) (fun _ => C.Valid ep2) dF dF s1 = C.Valid ep1)
            (hEq2 : updateCtxValid C.Valid uid vid net.nextId (fun _ => C.Valid ep1) (fun _ => C.Valid ep2) dF dF s2 = C.Valid ep2)
            (w1_dir w2_dir : Bool),
            let e1 := net.nextId; let e2 := net.nextId + 1
            let ns := ⟨e1, tg1, 0, PosHomeo.id, 0, []⟩ :: ⟨e2, tg2, 0, PosHomeo.id, 0, []⟩ :: bn
            let nw1 : OpWire := if w1_dir then ⟨s1, .node e1 .p0, PosHomeo.id⟩ else ⟨.node e1 .p0, s1, PosHomeo.id⟩
            let nw2 : OpWire := if w2_dir then ⟨s2, .node e2 .p0, PosHomeo.id⟩ else ⟨.node e2 .p0, s2, PosHomeo.id⟩
            let ws := nw1 :: nw2 :: remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
            Nonempty (SubIntvCtxCert ⟨ns, contractSockets4Op ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩) := by
          intro tg1 tg2 hF1 hF2 hA1 hA2 hL1 hL2 ep1 ep2 s1 s2 hR1 hR2 hEq1 hEq2 w1_dir w2_dir
          let f0 : PortSlot → Ctx → Prop := fun _ => C.Valid ep1
          let f1 : PortSlot → Ctx → Prop := fun _ => C.Valid ep2
          let V' := updateCtxValid C.Valid uid vid net.nextId f0 f1 dF dF
          let eff' := updateEff C.eff net.nextId uE uE uE uE
          have hbw := baseWires_fresh_and_subIntvLaw net hW C uid vid f0 f1 dF dF 2
          have hws := updateCtxValid_wf_swap_sub C uid vid f0 f1 dF dF
            (fun _ => C.wfCtx ep1) (fun _ => C.wfCtx ep2) (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root)
            (fun _ => C.swapClosed ep1) (fun _ => C.swapClosed ep2) (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root)
          have hold := subIntv_mkOldLaws net hW C uid vid f0 f1 dF dF uE uE uE uE
          have hV1 : ∀ sl, V' (.node net.nextId sl) = C.Valid ep1 :=
            fun sl => updateCtxValid_new0 C.Valid uid vid net.nextId f0 f1 dF dF sl
          have hV2 : ∀ sl, V' (.node (net.nextId + 1) sl) = C.Valid ep2 :=
            fun sl => updateCtxValid_new1 C.Valid uid vid net.nextId f0 f1 dF dF sl
          refine ⟨⟨V', eff', ?_, hws.1, hws.2, contractSockets4Op_wireLaw _ V' ?_, ?_, ?_, ?_, ?_⟩⟩
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hF1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hF2 ht)
              · exact hold.1 nd h2 ht
          · intro e he c
            rcases List.mem_cons.mp he with rfl | h1
            · cases w1_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte, mapCtx_id, hV1]; dsimp only [V']; rw [hEq1])
            · rcases List.mem_cons.mp h1 with rfl | h2
              · cases w2_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte, mapCtx_id, hV2]; dsimp only [V']; rw [hEq2])
              · exact hbw.1 e h2 c
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hF1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hF2 ht)
              · exact hold.2.1 nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hA1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hA2 ht)
              · exact hold.2.2.1 nd h2 ht
          · intro nd hnd ht
            rcases List.mem_cons.mp hnd with rfl | h1
            · exact False.elim (hL1 ht)
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hL2 ht)
              · exact hold.2.2.2.1 nd h2 ht
          · intro nd hnd sl σ
            rcases List.mem_cons.mp hnd with rfl | h1
            · rw [hV1 sl]; exact hR1 σ
            · rcases List.mem_cons.mp h1 with rfl | h2
              · rw [hV2 sl]; exact hR2 σ
              · exact hold.2.2.2.2 nd h2 sl σ
        cases hut : u.tag with
        | negTag _ => exact hfall
        | posTag pt =>
          cases hvt : v.tag with
          | posTag _ => cases pt <;> exact hfall
          | negTag nt =>
            cases pt with
            | lapp => exact hfall
            | nfrcPos => exact hfall
            | eraPos =>
              cases nt with
              | frc => exact hfall
              | nfrcNeg => exact hfall
              | eraNeg =>
                let V' := updateCtxValid C.Valid uid vid net.nextId dF dF dF dF
                let eff' := updateEff C.eff net.nextId uE uE uE uE
                have hbw := baseWires_fresh_and_subIntvLaw net hW C uid vid dF dF dF dF 0
                have hws := updateCtxValid_wf_swap_sub C uid vid dF dF dF dF
                  (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root) (fun _ => C.wfCtx .root)
                  (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root) (fun _ => C.swapClosed .root)
                have hold := subIntv_mkOldLaws net hW C uid vid dF dF dF dF uE uE uE uE
                exact ⟨⟨V', eff', hold.1, hws.1, hws.2, contractSockets4Op_wireLaw _ V' hbw.1,
                        hold.2.1, hold.2.2.1, hold.2.2.2.1, hold.2.2.2.2⟩⟩
              | app =>
                exact h2era (.negTag .eraNeg) (.posTag .eraPos)
                  (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide)
                  (.node vid .p1) (.node vid .p2) (.sock 2) (.sock 3)
                  (fun σ => by rw [← hvid]; exact C.realizable v hv .p1 σ)
                  (fun σ => by rw [← hvid]; exact C.realizable v hv .p2 σ) rfl rfl true false
              | dupNeg =>
                exact h2era (.posTag .eraPos) (.posTag .eraPos)
                  (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide)
                  (.node vid .p1) (.node vid .p2) (.sock 2) (.sock 3)
                  (fun σ => by rw [← hvid]; exact C.realizable v hv .p1 σ)
                  (fun σ => by rw [← hvid]; exact C.realizable v hv .p2 σ) rfl rfl false false
            | lam =>
              cases nt with
              | frc => exact hfall
              | nfrcNeg => exact hfall
              | eraNeg =>
                exact h2era (.posTag .eraPos) (.negTag .eraNeg)
                  (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide)
                  (.node uid .p1) (.node uid .p2) (.sock 0) (.sock 1)
                  (fun σ => by rw [← huid]; exact C.realizable u hu .p1 σ)
                  (fun σ => by rw [← huid]; exact C.realizable u hu .p2 σ) rfl rfl false true
              | app => exact False.elim (hNoBeta u v hfu hfv ⟨hut, hvt⟩)
              | dupNeg =>
                have h := nonBeta8_subIntv_LN bridgeOf net hW C uid vid u v em hfu hfv hfm hut hvt
                unfold stepOpNet stepOpStage1 at h; rw [hfu, hfv, hfm] at h; dsimp only at h; rw [hut, hvt] at h; exact h
            | dupPos =>
              cases nt with
              | frc => exact hfall
              | nfrcNeg => exact hfall
              | eraNeg =>
                exact h2era (.negTag .eraNeg) (.negTag .eraNeg)
                  (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide)
                  (.node uid .p1) (.node uid .p2) (.sock 0) (.sock 1)
                  (fun σ => by rw [← huid]; exact C.realizable u hu .p1 σ)
                  (fun σ => by rw [← huid]; exact C.realizable u hu .p2 σ) rfl rfl true true
              | app =>
                have h := nonBeta8_subIntv_PA bridgeOf net hW C uid vid u v em hfu hfv hfm hut hvt
                unfold stepOpNet stepOpStage1 at h; rw [hfu, hfv, hfm] at h; dsimp only at h; rw [hut, hvt] at h; exact h
              | dupNeg =>
                have h := nonBeta8_subIntv_PN bridgeOf net hW C uid vid u v em hfu hfv hfm hut hvt
                unfold stepOpNet stepOpStage1 at h; rw [hfu, hfv, hfm] at h; dsimp only at h; rw [hut, hvt] at h; exact h
/-! ### Part 3C.4: `LowDl0AtA2Beta` — Closing `obsNet3_lowCtxBeta` AND Non-Linear `low_dl0_at_A2` `beta`! -/

/-- **GENERAL `low_dl0_at_A2` NON-LINEAR `beta` SPECIFICATION (`LowDl0AtA2Beta`)**:
    Covers BOTH `obsNet3_lowCtxBeta` (`inArg = false`, `inOut = {2}`) AND full non-linear
    `low_dl0_at_A2` `beta` (`obsNet3_lowCtxBeta_nonLinear`, `D (D I)` Step 3!) where:
      - `u : lam` has ARBITRARY non-linear `Low` at `u.1` (mapped into `(0, B(1)]`),
      - `v : app` carries `dl = 0` (`IntvHiLeOne`) external fans in `inOut` at `v.2`
        (transformed by `subIntvBetaMap B w` strictly into `(B(1), 1]`, right-anchored `SubIntv`!),
      - Optional linear argument sub-net `inArg` at `v.1` (e.g., `I = λz. z` in `D (D I)` Step 3!)
        receives `Pv1 = Valid u.1 ∘ B⁻¹` = `LowB ⊆ (0, B(1)]` ⊔ `subIntvBetaCtx B w (Valid v.0) ⊆ (B(1), 1]`
        cleanly shifted across `relD`! -/
structure LowDl0AtA2Beta (net : OpNet) (SC : SubIntvSlackCtxCert net)
    (bridgeOf : Nat → PosHomeo → PosHomeo) (uid vid : Nat) (w : PosHomeo) where
  inOut      : Nat → Bool
  inArg      : Nat → Bool
  notOutU    : inOut uid = false
  notOutV    : inOut vid = false
  notArgU    : inArg uid = false
  notArgV    : inArg vid = false
  disjPart   : ∀ id, inOut id = true → inArg id = false
  outNoLam   : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inOut nd.id = true → nd.tag ≠ .posTag .lam
  outFanGe1  : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inOut nd.id = true → isFanTag nd.tag →
                 PosRat.one ≤ (SC.ctx.eff nd.id).hi ∧
                 (1 ≤ nd.dl → IntvGeOne (SC.ctx.eff nd.id)) ∧
                 (nd.dl = 0 → ∀ a, (SC.ctx.eff nd.id).lo = some a → a < PosRat.one)
  relD       : PortEndpoint → Nat
  argNoFan   : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → ¬ isFanTag nd.tag
  argLam     : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → nd.tag = .posTag .lam →
                 relD (.node nd.id .p1) = relD (.node nd.id .p0) + 1 ∧
                 relD (.node nd.id .p2) = relD (.node nd.id .p0) + 1
  argApp     : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → nd.tag = .negTag .app →
                 relD (.node nd.id .p1) = relD (.node nd.id .p0) ∧
                 relD (.node nd.id .p2) = relD (.node nd.id .p0)
  wirePart   : ∀ e ∈ removeMainOpWire uid vid net.wires,
                 let B := bridgeOf net.eventClock w
                 let outEp : PortEndpoint → Bool := fun ep => match ep with | .node id _ => inOut id | _ => false
                 let argEp : PortEndpoint → Bool := fun ep => match ep with | .node id _ => inArg id | _ => false
                 -- Wire leaving `v.2` enters `inOut` and commutes with `subIntvBetaMap B w`:
                 (e.src = .node vid .p2 →
                   e.dst ≠ .node uid .p1 ∧ e.dst ≠ .node uid .p2 ∧ e.dst ≠ .node vid .p1 ∧ e.dst ≠ .node vid .p2 ∧
                   outEp e.dst = true ∧
                   ∀ I : FanIntv, I.WF → mapIntv e.weight (subIntvBetaMap B w I) = subIntvBetaMap B w (mapIntv e.weight I)) ∧
                 e.dst ≠ .node vid .p2 ∧
                 -- Wire entering `v.1` comes from `inArg` at `relD = 0` with identity transport:
                 (e.dst = .node vid .p1 →
                   e.src ≠ .node uid .p1 ∧ e.src ≠ .node uid .p2 ∧ e.src ≠ .node vid .p1 ∧ e.src ≠ .node vid .p2 ∧
                   argEp e.src = true ∧ relD e.src = 0 ∧
                   ∀ I : FanIntv, I.WF → mapIntv e.weight I = I) ∧
                 e.src ≠ .node vid .p1 ∧
                 -- Other wires preserve `inOut` and `inArg` membership:
                 (e.src ≠ .node vid .p2 → outEp e.src = outEp e.dst) ∧
                 (e.dst ≠ .node vid .p1 → argEp e.src = argEp e.dst) ∧
                 -- Internal `inOut` wires commute with `subIntvBetaMap B w`:
                 (outEp e.src = true → outEp e.dst = true →
                   ∀ I : FanIntv, I.WF → mapIntv e.weight (subIntvBetaMap B w I) = subIntvBetaMap B w (mapIntv e.weight I)) ∧
                 -- Internal `inArg` wires transport `shiftUpIntvIter (relD _)` cleanly:
                 (argEp e.src = true → argEp e.dst = true →
                   ∀ I : FanIntv, I.WF →
                     mapIntv e.weight (shiftUpIntvIter (relD e.src) I) = shiftUpIntvIter (relD e.dst) I)

/-- **SECTION 3C HEADLINE 5 (`theorem_stepOpNet_lowDl0AtA2Beta_preserves_subIntvSlackCtx`)**:
    FULL `low_dl0_at_A2` NON-LINEAR `beta` PRESERVATION OF `HasSubIntvSlackCtx` + `SubIntvBarrierSafe`!
    For BOTH `betaFreeBridge` AND `nativeBetaBridge`, ANY `beta` redex `(u:L, v:A, em:w)`
    satisfying `LowDl0AtA2Beta` preserves:
      1. `OpNetFreshWF ∧ FanTowerConsistent ∧ PosFanHasDupLam`;
      2. `SubIntvSlackCtxCert net'` (with `eff' nd = subIntvBetaMap B w (eff nd)` on `inOut`,
         creating `(B(1), 1] ⊂ (0, 1]` strictly disjoint from `LowB ⊆ (0, B(1)]`!);
      3. `SubIntvBarrierSafe` on `eff'` (keeping `dl ≥ 1` exact AND `dl = 0` lower cuts strictly `< 1`)! -/
theorem theorem_stepOpNet_lowDl0AtA2Beta_preserves_subIntvSlackCtx
    (bridgeOf : Nat → PosHomeo → PosHomeo)
    (hBr : BridgeExactShift bridgeOf) (hSub : BridgeSubOne bridgeOf)
    (hShift : BridgeSubIntvShift bridgeOf) (hStrict : BridgeStrictSubOne bridgeOf)
    {net : OpNet} (hW : OpNetFreshWF net) (hT : FanTowerConsistent net) (hP : PosFanHasDupLam net)
    (SC : SubIntvSlackCtxCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app)
    (hLD : LowDl0AtA2Beta net SC bridgeOf uid vid em.weight) :
    let net' := (stepOpNet bridgeOf net uid vid).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧
    ∃ SC' : SubIntvSlackCtxCert net',
      (∀ nd ∈ net'.nodes, isFanTag nd.tag →
        SC'.ctx.eff nd.id = if hLD.inOut nd.id then subIntvBetaMap (bridgeOf net.eventClock em.weight) em.weight (SC.ctx.eff nd.id) else SC.ctx.eff nd.id) ∧
      ((∀ nd ∈ net.nodes, isFanTag nd.tag → 1 ≤ nd.dl → SC.ctx.eff nd.id = nd.fanIntv) →
       ∀ nd ∈ net'.nodes, isFanTag nd.tag → 1 ≤ nd.dl → SC'.ctx.eff nd.id = nd.fanIntv) ∧
      ((∀ nd ∈ net.nodes, nd.tag = .negTag .dupNeg → nd.dl = 0 → ∀ b, (SC.ctx.eff nd.id).lo = some b → b ≤ PosRat.one) →
       ∀ nd ∈ net'.nodes, nd.tag = .negTag .dupNeg → nd.dl = 0 → ∀ b, (SC'.ctx.eff nd.id).lo = some b → b ≤ PosRat.one) := by
  have hS := theorem_stepOpNet_all9_preserves_exactPortSlack bridgeOf hBr hW hT hP ⟨SC.slk⟩ uid vid
  rcases hS.2.2.2 with ⟨S'⟩
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu
  obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have huid : u.id = uid := beq_iff_eq.mp hbu
  have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, SC.ctx.Valid (.node uid .p0) c ↔ SC.ctx.Valid (.node vid .p0) (mapCtx em.weight c) := by
    intro c; have h := SC.ctx.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hALaw := SC.ctx.appLaw v hv hvt; rw [hvid] at hALaw
  obtain ⟨hL2, Low, hLowB, hLowSw, hLowR, hL1⟩ := SC.ctx.lamLaw u hu hut
  rw [huid] at hL1 hL2
  let B := bridgeOf net.eventClock em.weight
  let Pv1 : Ctx → Prop := fun c => SC.ctx.Valid (.node uid .p1) (mapCtx B.inv c)
  have hPv1_wf : ∀ c, Pv1 c → AllIntvWF c := fun c hc => by
    have h1 := mapCtx_allIntvWF B (SC.ctx.wfCtx _ _ hc); rwa [mapCtx_fwd_bwd] at h1
  have hPv1_sw : DisjSwapClosed Pv1 := disjSwapClosed_mapCtx B.inv (SC.ctx.swapClosed _)
  have hPv1_real : ∀ σ : CtxOracle, ∃ c, ConsistentWith σ c ∧ Pv1 c := fun σ => by
    obtain ⟨c0, hcon, hval⟩ := SC.ctx.realizable u hu .p1 (mapOracle B σ)
    exact ⟨mapCtx B c0, (consistentWith_mapCtx B σ c0).mp hcon, by unfold Pv1; rw [mapCtx_bwd_fwd, ← huid]; exact hval⟩
  let outValidAt (ep : PortEndpoint) (c : Ctx) : Prop :=
    ∃ c0, SC.ctx.Valid ep c0 ∧ c = subIntvBetaCtx B em.weight c0
  let argValidAt (ep : PortEndpoint) (c : Ctx) : Prop :=
    ∃ cl, Pv1 cl ∧ c = shiftUpCtxIter (hLD.relD ep) cl
  let V' : PortEndpoint → Ctx → Prop := fun ep c =>
    match ep with
    | .sock 0 => SC.ctx.Valid (.node uid .p1) c
    | .sock 1 => SC.ctx.Valid (.node uid .p2) c
    | .sock 2 => Pv1 c
    | .sock 3 => outValidAt (.node vid .p2) c
    | .node id sl =>
      if hLD.inOut id then outValidAt (.node id sl) c
      else if hLD.inArg id then argValidAt (.node id sl) c
      else SC.ctx.Valid (.node id sl) c
    | _ => SC.ctx.Valid ep c
  let eff' : Nat → FanIntv := fun id =>
    if hLD.inOut id then subIntvBetaMap B em.weight (SC.ctx.eff id) else SC.ctx.eff id
  have hV'_wf : ∀ ep c, V' ep c → AllIntvWF c := by
    intro ep c hc
    cases ep with
    | root => exact SC.ctx.wfCtx .root c hc
    | sock k =>
      cases k with
      | zero => exact SC.ctx.wfCtx _ c hc
      | succ k1 =>
        cases k1 with
        | zero => exact SC.ctx.wfCtx _ c hc
        | succ k2 =>
          cases k2 with
          | zero => exact hPv1_wf c hc
          | succ k3 =>
            cases k3 with
            | zero => rcases hc with ⟨c0, hc0, rfl⟩; exact subIntvBetaCtx_allIntvWF B em.weight (SC.ctx.wfCtx _ c0 hc0)
            | succ _ => exact SC.ctx.wfCtx _ c hc
    | node id sl =>
      dsimp only [V'] at hc
      cases ho : hLD.inOut id with
      | true => rw [ho] at hc; rcases hc with ⟨c0, hc0, rfl⟩; exact subIntvBetaCtx_allIntvWF B em.weight (SC.ctx.wfCtx _ c0 hc0)
      | false =>
        rw [ho] at hc
        cases ha : hLD.inArg id with
        | false => rw [ha] at hc; exact SC.ctx.wfCtx _ c hc
        | true =>
          rw [ha] at hc; rcases hc with ⟨cl, hcl, rfl⟩
          exact shiftUpCtxIter_allIntvWF (hLD.relD (.node id sl)) (hPv1_wf cl hcl)
  have hV'_sw : ∀ ep, DisjSwapClosed (V' ep) := by
    intro ep
    cases ep with
    | root => exact SC.ctx.swapClosed .root
    | sock k =>
      cases k with
      | zero => exact SC.ctx.swapClosed _
      | succ k1 =>
        cases k1 with
        | zero => exact SC.ctx.swapClosed _
        | succ k2 =>
          cases k2 with
          | zero => exact hPv1_sw
          | succ k3 =>
            cases k3 with
            | zero => exact disjSwapClosed_subIntvBetaCtx_img B em.weight (SC.ctx.swapClosed _)
            | succ _ => exact SC.ctx.swapClosed _
    | node id sl =>
      dsimp only [V']
      cases ho : hLD.inOut id with
      | true => exact disjSwapClosed_subIntvBetaCtx_img B em.weight (SC.ctx.swapClosed _)
      | false =>
        cases ha : hLD.inArg id with
        | false => exact SC.ctx.swapClosed _
        | true => exact disjSwapClosed_shiftUpIter_img (hLD.relD (.node id sl)) hPv1_sw
  have hCommCtx : ∀ (we : PosHomeo),
      (∀ I : FanIntv, I.WF → mapIntv we (subIntvBetaMap B em.weight I) = subIntvBetaMap B em.weight (mapIntv we I)) →
      ∀ c0, AllIntvWF c0 → mapCtx we (subIntvBetaCtx B em.weight c0) = subIntvBetaCtx B em.weight (mapCtx we c0) := by
    intro we hcomm c0 hwf
    induction c0 with
    | nil => rfl
    | cons p r ih =>
      rcases p with ⟨I, b⟩
      have h1 := hcomm I (hwf _ (List.mem_cons_self ..))
      have h2 := ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq))
      change (mapIntv we (subIntvBetaMap B em.weight I), b) :: mapCtx we (subIntvBetaCtx B em.weight r) =
             (subIntvBetaMap B em.weight (mapIntv we I), b) :: subIntvBetaCtx B em.weight (mapCtx we r)
      rw [h1, h2]
  have hCommOutIff : ∀ (we : PosHomeo) (ep1 ep2 : PortEndpoint),
      (∀ c, SC.ctx.Valid ep1 c ↔ SC.ctx.Valid ep2 (mapCtx we c)) →
      (∀ I : FanIntv, I.WF → mapIntv we (subIntvBetaMap B em.weight I) = subIntvBetaMap B em.weight (mapIntv we I)) →
      ∀ c, outValidAt ep1 c ↔ outValidAt ep2 (mapCtx we c) := by
    intro we ep1 ep2 hwl hcomm c; constructor
    · rintro ⟨c0, hc0, rfl⟩
      exact ⟨mapCtx we c0, (hwl c0).mp hc0, hCommCtx we hcomm c0 (SC.ctx.wfCtx _ _ hc0)⟩
    · rintro ⟨c1, hc1, heq⟩
      have hc0_wf : AllIntvWF (mapCtx we.inv c1) := mapCtx_allIntvWF we.inv (SC.ctx.wfCtx _ _ hc1)
      have hcomm1 := hCommCtx we hcomm (mapCtx we.inv c1) hc0_wf
      rw [mapCtx_fwd_bwd] at hcomm1
      have hc_eq : c = subIntvBetaCtx B em.weight (mapCtx we.inv c1) := by
        have h3 := congrArg (mapCtx we.inv) (heq.trans hcomm1.symm)
        rwa [mapCtx_bwd_fwd, mapCtx_bwd_fwd] at h3
      exact ⟨mapCtx we.inv c1, (hwl _).mpr (by rw [mapCtx_fwd_bwd]; exact hc1), hc_eq⟩
  have hMapShiftCtx : ∀ (we : PosHomeo) (ks kd : Nat),
      (∀ I : FanIntv, I.WF → mapIntv we (shiftUpIntvIter ks I) = shiftUpIntvIter kd I) →
      ∀ cl, AllIntvWF cl → mapCtx we (shiftUpCtxIter ks cl) = shiftUpCtxIter kd cl := by
    intro we ks kd hI cl hwf
    have h0 : ∀ n, shiftUpCtxIter n [] = [] := fun n => by induction n with | zero => rfl | succ m ih => simp [shiftUpCtxIter, shiftUpCtx, ih]
    have hcons : ∀ n (I0 : FanIntv) (b0 : Bool) (r : Ctx),
        shiftUpCtxIter n ((I0, b0) :: r) = (shiftUpIntvIter n I0, b0) :: shiftUpCtxIter n r := by
      intro n I0 b0 r; induction n with | zero => rfl | succ m ihm => simp [shiftUpCtxIter, shiftUpIntvIter, shiftUpCtx, ihm]
    induction cl with
    | nil => rw [h0 ks, h0 kd]; rfl
    | cons p r ih =>
      rcases p with ⟨I, b⟩
      rw [hcons ks, hcons kd]; simp only [mapCtx, List.map]
      rw [hI I (hwf _ (List.mem_cons_self ..))]
      exact congrArg _ (ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)))
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let ws1 : List OpWire := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: bw
  have hV'_wire_bw : ∀ e ∈ bw, ∀ c : Ctx, V' e.src c ↔ V' e.dst (mapCtx e.weight c) := by
    intro e he c
    rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 : e0 ∈ net.wires := (List.mem_filter.mp he0f).1
    have hns0 := hW.noSock e0 he0
    have hwp := hLD.wirePart e0 he0f
    dsimp only at hwp ⊢
    have hne_uv : vid ≠ uid := fun h => by subst h; rw [hfu] at hfv; cases hfv; rw [hut] at hvt; cases hvt
    have hdet_plain : ∀ ep, (match ep with | .node id _ => hLD.inOut id | _ => false) = false →
        (match ep with | .node id _ => hLD.inArg id | _ => false) = false →
        ep ≠ .node vid .p1 → ep ≠ .node vid .p2 → (∀ k, ep ≠ .sock k) →
        V' (detachAux4 uid vid ep) = SC.ctx.Valid ep := by
      intro ep hout harg hnev1 hnev2 hns; unfold detachAux4
      by_cases h0 : ep == .node uid .p1
      · rw [if_pos h0, beq_iff_eq.mp h0]
      · rw [if_neg h0]
        by_cases h1 : ep == .node uid .p2
        · rw [if_pos h1, beq_iff_eq.mp h1]
        · rw [if_neg h1]
          rw [if_neg (by rw [beq_false_of_ne hnev1]; decide), if_neg (by rw [beq_false_of_ne hnev2]; decide)]
          cases ep with
          | root => rfl
          | sock k => exact False.elim (hns k rfl)
          | node id sl => dsimp only at hout harg; funext x; simp only [V', hout, harg, Bool.false_eq_true, ↓reduceIte]
    have hdet_out : ∀ ep, (match ep with | .node id _ => hLD.inOut id | _ => false) = true →
        V' (detachAux4 uid vid ep) = outValidAt ep := by
      intro ep hin
      cases ep with
      | root | sock _ => cases hin
      | node id sl =>
        dsimp only at hin
        have hneu : id ≠ uid := fun h => by rw [h, hLD.notOutU] at hin; cases hin
        have hnev : id ≠ vid := fun h => by rw [h, hLD.notOutV] at hin; cases hin
        have hdet : detachAux4 uid vid (.node id sl) = .node id sl := by unfold detachAux4; simp [hneu, hnev]
        rw [hdet]; funext x; simp only [V', hin, ↓reduceIte]
    have hdet_arg : ∀ ep, (match ep with | .node id _ => hLD.inArg id | _ => false) = true →
        V' (detachAux4 uid vid ep) = argValidAt ep := by
      intro ep hin
      cases ep with
      | root | sock _ => cases hin
      | node id sl =>
        dsimp only at hin
        have hneu : id ≠ uid := fun h => by rw [h, hLD.notArgU] at hin; cases hin
        have hnev : id ≠ vid := fun h => by rw [h, hLD.notArgV] at hin; cases hin
        have hnoOut : hLD.inOut id = false := by
          cases ho : hLD.inOut id with | false => rfl | true => rw [hLD.disjPart id ho] at hin; cases hin
        have hdet : detachAux4 uid vid (.node id sl) = .node id sl := by unfold detachAux4; simp [hneu, hnev]
        rw [hdet]; funext x; simp only [V', hnoOut, hin, Bool.false_eq_true, ↓reduceIte]
    by_cases hsv2 : e0.src = .node vid .p2
    · obtain ⟨_, _, _, _, houtD, hcomm⟩ := hwp.1 hsv2
      have hdetS : detachAux4 uid vid e0.src = .sock 3 := by rw [hsv2]; unfold detachAux4; simp [hne_uv]
      rw [hdetS, hdet_out e0.dst houtD]
      exact hCommOutIff e0.weight (.node vid .p2) e0.dst
        (fun c0 => by have h := SC.ctx.wireLaw e0 he0 c0; rwa [hsv2] at h) hcomm c
    · by_cases hdv1 : e0.dst = .node vid .p1
      · obtain ⟨_, _, _, _, hargS, hdS0, hfix⟩ := hwp.2.2.1 hdv1
        have hdetD : detachAux4 uid vid e0.dst = .sock 2 := by rw [hdv1]; unfold detachAux4; simp [hne_uv]
        rw [hdetD, hdet_arg e0.src hargS]; dsimp only [argValidAt, V']; rw [hdS0]
        have hfixCtx : ∀ cl, AllIntvWF cl → mapCtx e0.weight cl = cl := hMapShiftCtx e0.weight 0 0 hfix
        constructor
        · rintro ⟨cl, hcl, rfl⟩; rwa [hfixCtx c (hPv1_wf c hcl)]
        · intro hcl
          have h2 := congrArg (mapCtx e0.weight.inv) (hfixCtx (mapCtx e0.weight c) (hPv1_wf _ hcl))
          rw [mapCtx_bwd_fwd, mapCtx_bwd_fwd] at h2; exact ⟨c, by rwa [← h2], rfl⟩
      · have hsameOut := hwp.2.2.2.2.1 hsv2
        have hsameArg := hwp.2.2.2.2.2.1 hdv1
        cases houtS : (match e0.src with | .node id _ => hLD.inOut id | _ => false) with
        | true =>
          have houtD : (match e0.dst with | .node id _ => hLD.inOut id | _ => false) = true := by rw [← hsameOut, houtS]
          rw [hdet_out e0.src houtS, hdet_out e0.dst houtD]
          exact hCommOutIff e0.weight e0.src e0.dst (SC.ctx.wireLaw e0 he0) (hwp.2.2.2.2.2.2.1 houtS houtD) c
        | false =>
          have houtD : (match e0.dst with | .node id _ => hLD.inOut id | _ => false) = false := by rw [← hsameOut, houtS]
          cases hargS : (match e0.src with | .node id _ => hLD.inArg id | _ => false) with
          | false =>
            have hargD : (match e0.dst with | .node id _ => hLD.inArg id | _ => false) = false := by rw [← hsameArg, hargS]
            rw [hdet_plain e0.src houtS hargS hwp.2.2.2.1 hsv2 (fun k => (hns0 k).1),
                hdet_plain e0.dst houtD hargD hdv1 hwp.2.1 (fun k => (hns0 k).2)]
            exact SC.ctx.wireLaw e0 he0 c
          | true =>
            have hargD : (match e0.dst with | .node id _ => hLD.inArg id | _ => false) = true := by rw [← hsameArg, hargS]
            have hsh := hwp.2.2.2.2.2.2.2 hargS hargD
            rw [hdet_arg e0.src hargS, hdet_arg e0.dst hargD]; dsimp only [argValidAt]
            constructor
            · rintro ⟨cl, hcl, rfl⟩
              exact ⟨cl, hcl, hMapShiftCtx e0.weight (hLD.relD e0.src) (hLD.relD e0.dst) hsh cl (hPv1_wf cl hcl)⟩
            · rintro ⟨cl, hcl, heq⟩
              have hm := hMapShiftCtx e0.weight (hLD.relD e0.src) (hLD.relD e0.dst) hsh cl (hPv1_wf cl hcl)
              have h3 := congrArg (mapCtx e0.weight.inv) (heq.trans hm.symm)
              rw [mapCtx_bwd_fwd, mapCtx_bwd_fwd] at h3
              exact ⟨cl, hcl, h3⟩
  let bn := removeOpNodes uid vid net.nodes
  have hnet' : (stepOpNet bridgeOf net uid vid).1 =
      ⟨bn, contractSockets4Op ws1, net.nextId, net.nextOrigin, net.eventClock + 1⟩ := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  refine ⟨hS.1, hS.2.1, hS.2.2.1, ?_⟩
  rw [hnet'] at S' ⊢
  let C' : SubIntvCtxCert ⟨bn, contractSockets4Op ws1, net.nextId, net.nextOrigin, net.eventClock + 1⟩ :=
    { Valid := V', eff := eff',
      effSub := fun nd hnd ht => by
        have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hnd).1
        have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by
          have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        have hSub0 := SC.ctx.effSub nd hnd0 ht
        dsimp only [eff']
        cases ho : hLD.inOut nd.id with
        | false => exact hSub0
        | true =>
          have hge1 := (hLD.outFanGe1 nd hnd0 hndNe.1 hndNe.2 ho ht).1
          have hSubT := (theorem_subIntvBetaMap_universal bridgeOf hBr hSub hShift hStrict net.eventClock em.weight _ hSub0.1).2.2.2.2.1 hge1
          exact subIntv_trans hSubT hSub0
      wfCtx := hV'_wf, swapClosed := hV'_sw,
      wireLaw := contractSockets4Op_wireLaw ws1 V' (fun e he c => by
        rcases List.mem_cons.mp he with rfl | h1
        · exact Iff.rfl
        · rcases List.mem_cons.mp h1 with rfl | h2
          · change SC.ctx.Valid (.node uid .p2) c ↔ outValidAt (.node vid .p2) (mapCtx B c)
            rw [hL2 c]; constructor
            · rintro ⟨c0, hc0, rfl⟩
              refine ⟨mapCtx em.weight c0, (hALaw.2 _).mpr ((hmLaw c0).mp hc0), ?_⟩
              unfold subIntvBetaCtx; rw [mapCtx_bwd_fwd]
            · rintro ⟨cv, hcv, heq⟩
              refine ⟨mapCtx em.weight.inv cv, (hmLaw _).mpr (by rw [mapCtx_fwd_bwd]; exact (hALaw.2 _).mp hcv), ?_⟩
              have h3 := congrArg (mapCtx B.inv) heq
              unfold subIntvBetaCtx at h3; rwa [mapCtx_bwd_fwd, mapCtx_bwd_fwd] at h3
          · exact hV'_wire_bw e h2 c),
      fanLaw := fun nd hnd ht c => by
        have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hnd).1
        have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by
          have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        cases ho : hLD.inOut nd.id with
        | true =>
          have hV0 : V' (.node nd.id .p0) c = outValidAt (.node nd.id .p0) c := by simp [V', ho]
          have hVbr : ∀ (b : Bool) (c' : Ctx), V' (if b then .node nd.id .p2 else .node nd.id .p1) c' =
              outValidAt (if b then .node nd.id .p2 else .node nd.id .p1) c' := by
            intro b c'; cases b <;> simp [V', ho]
          have hE : eff' nd.id = subIntvBetaMap B em.weight (SC.ctx.eff nd.id) := by simp [eff', ho]
          rw [hV0, hE]; simp only [hVbr]; constructor
          · rintro ⟨c0, hc0, rfl⟩
            obtain ⟨b, c0', hpop0, hcb0⟩ := (SC.ctx.fanLaw nd hnd0 ht c0).mp hc0
            exact ⟨b, subIntvBetaCtx B em.weight c0', popCtx_subIntvBetaCtx B em.weight hpop0, c0', hcb0, rfl⟩
          · rintro ⟨b, c', hpop, c1, hc1, rfl⟩
            obtain ⟨c0, rfl, hpop0⟩ := popCtx_subIntvBetaCtx_back B em.weight hpop
            exact ⟨c0, (SC.ctx.fanLaw nd hnd0 ht c0).mpr ⟨b, c1, hpop0, hc1⟩, rfl⟩
        | false =>
          have hE : eff' nd.id = SC.ctx.eff nd.id := by simp [eff', ho]
          cases ha : hLD.inArg nd.id with
          | true => exact False.elim (hLD.argNoFan nd hnd0 hndNe.1 hndNe.2 ha ht)
          | false =>
            have hite : ∀ b : Bool, V' (if b then .node nd.id .p2 else .node nd.id .p1) =
                SC.ctx.Valid (if b then .node nd.id .p2 else .node nd.id .p1) :=
              fun b => by cases b <;> (funext x; simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte])
            rw [show V' (.node nd.id .p0) c = SC.ctx.Valid (.node nd.id .p0) c by simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte], hE]
            simp only [hite]; exact SC.ctx.fanLaw nd hnd0 ht c,
      appLaw := fun nd hnd ht => by
        have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hnd).1
        have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by
          have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        have hA0 := SC.ctx.appLaw nd hnd0 ht
        cases ho : hLD.inOut nd.id with
        | true =>
          exact ⟨fun c => by simp only [V', ho, ↓reduceIte, outValidAt, hA0.1], fun c => by simp only [V', ho, ↓reduceIte, outValidAt, hA0.2]⟩
        | false =>
          cases ha : hLD.inArg nd.id with
          | false =>
            exact ⟨fun c => by simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte]; exact hA0.1 c,
                   fun c => by simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte]; exact hA0.2 c⟩
          | true =>
            obtain ⟨hd1, hd2⟩ := hLD.argApp nd hnd0 hndNe.1 hndNe.2 ha ht
            exact ⟨fun c => by simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte, argValidAt, hd1],
                   fun c => by simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte, argValidAt, hd2]⟩,
      lamLaw := fun nd hnd ht => by
        have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hnd).1
        have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by
          have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        obtain ⟨h20, LowN, hLowNB, hLowNSw, hLowNR, h10⟩ := SC.ctx.lamLaw nd hnd0 ht
        cases ho : hLD.inOut nd.id with
        | true => exact False.elim (hLD.outNoLam nd hnd0 hndNe.1 hndNe.2 ho ht)
        | false =>
          cases ha : hLD.inArg nd.id with
          | false =>
            exact ⟨fun c => by simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte]; exact h20 c,
                   LowN, hLowNB, hLowNSw, hLowNR, fun c => by simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte]; exact h10 c⟩
          | true =>
            obtain ⟨hd1, hd2⟩ := hLD.argLam nd hnd0 hndNe.1 hndNe.2 ha ht
            refine ⟨fun c => by
                      simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte, argValidAt, hd2]; constructor
                      · rintro ⟨cl, hcl, rfl⟩
                        exact ⟨shiftUpCtxIter (hLD.relD (.node nd.id .p0)) cl, ⟨cl, hcl, rfl⟩, rfl⟩
                      · rintro ⟨_, ⟨cl, hcl, rfl⟩, rfl⟩; exact ⟨cl, hcl, rfl⟩,
                    EmptyCtx, fun c h => (by rw [h]; exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩),
                    emptyCtx_swap, emptyCtx_real, fun c => by
                      simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte, argValidAt, hd1, EmptyCtx]; constructor
                      · rintro ⟨cl, hcl, rfl⟩
                        have hwfS := shiftUpCtxIter_allIntvWF (hLD.relD (.node nd.id .p0) + 1) (hPv1_wf cl hcl)
                        have hgeS := shiftUpCtxIter_allGeOne (hLD.relD (.node nd.id .p0)) cl
                        exact ⟨fun p hp => ⟨hwfS p hp, Or.inr (hgeS p hp)⟩,
                               lowPart_of_allGeOne hwfS hgeS,
                               shiftUpCtxIter (hLD.relD (.node nd.id .p0)) cl,
                               highPart_of_allGeOne hgeS, cl, hcl, rfl⟩
                      · rintro ⟨hsp, hlo, _, hhi, ⟨cl, hcl, rfl⟩⟩
                        have hallGe : AllGeOne c := fun p hp => by
                          rcases (hsp p hp).2 with h1 | h2
                          · have hm : p ∈ lowPart c := List.mem_filter.mpr ⟨hp, (isHiLeOneBool_iff p.1).mpr h1⟩; rw [hlo] at hm; cases hm
                          · exact h2
                        rw [highPart_of_allGeOne hallGe] at hhi; exact ⟨cl, hcl, hhi⟩⟩,
      realizable := fun nd hnd sl σ => by
        have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hnd).1
        cases ho : hLD.inOut nd.id with
        | true =>
          simp only [V', ho, ↓reduceIte, outValidAt]
          obtain ⟨c0, hcon, hval⟩ := SC.ctx.realizable nd hnd0 sl (subIntvBetaOracle B em.weight σ)
          exact ⟨subIntvBetaCtx B em.weight c0, (consistentWith_subIntvBetaCtx B em.weight σ c0).mp hcon, c0, hval, rfl⟩
        | false =>
          cases ha : hLD.inArg nd.id with
          | false => simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte]; exact SC.ctx.realizable nd hnd0 sl σ
          | true =>
            simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte, argValidAt]
            obtain ⟨cl, hcon, hcl⟩ := hPv1_real (shiftUpOracleIter (hLD.relD (.node nd.id sl)) σ)
            exact ⟨shiftUpCtxIter (hLD.relD (.node nd.id sl)) cl,
                   (consistentWith_shiftUpCtxIter (hLD.relD (.node nd.id sl)) σ cl).mp hcon, cl, hcl, rfl⟩ }
  refine ⟨⟨C', S'⟩, fun _ _ _ => rfl, ?_, ?_⟩
  · intro hGe1 nd hnd ht hdl
    have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hnd).1
    have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by
      have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    dsimp only [C', eff']
    cases ho : hLD.inOut nd.id with
    | false => exact hGe1 nd hnd0 ht hdl
    | true =>
      have hge := (hLD.outFanGe1 nd hnd0 hndNe.1 hndNe.2 ho ht).2.1 hdl
      have hwf := (SC.ctx.effSub nd hnd0 ht).1
      rw [(theorem_subIntvBetaMap_universal bridgeOf hBr hSub hShift hStrict net.eventClock em.weight _ hwf).2.2.2.1 hge]
      exact hGe1 nd hnd0 ht hdl
  · intro hLo0 nd hnd ht hdl b hlo
    have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hnd).1
    have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by
      have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    dsimp only [C', eff'] at hlo
    cases ho : hLD.inOut nd.id with
    | false => simp only [ho, Bool.false_eq_true, ↓reduceIte] at hlo; exact hLo0 nd hnd0 ht hdl b hlo
    | true =>
      simp only [ho, ↓reduceIte] at hlo
      have hlt0 := (hLD.outFanGe1 nd hnd0 hndNe.1 hndNe.2 ho (Or.inr ht)).2.2 hdl
      have hwf := (SC.ctx.effSub nd hnd0 (Or.inr ht)).1
      obtain ⟨b', hb'lo, hb'lt⟩ := (theorem_subIntvBetaMap_universal bridgeOf hBr hSub hShift hStrict net.eventClock em.weight _ hwf).2.2.2.2.2.1 hlt0
      rw [hb'lo] at hlo; cases hlo; exact PosRat.le_of_lt hb'lt

/-! ### Part 3C.5: CONCRETE CLOSURE OF `obsNet3_lowCtxBeta` AND `obsNet3_lowCtxBeta_nonLinear`! -/

/-- Non-linear upgrade of `obsNet3_lowCtxBeta` (exact structural core of `D (D I)` Step 3!):
    - Node `0 : lam`, Node `1 : app` (`0.0 --(id)--> 1.0`),
    - Node `2 : dupNeg` (`dl = 0`, `fanIntv = (0, 1]`) at `1.2` (`inOut`),
    - Node `3 : dupNeg` (`dl = 0`, `fanIntv = (0, 1]`) at `0.1` (non-linear `Low` fan!),
    - Node `4 : lam` (`I = λz. z`, `4.0 --(id)--> 1.1`, `4.1 --(id)--> 4.2`) as `inArg`!
    After `beta (0, 1)` under BOTH `BF` and `NB`:
    - Fan `3` pulls back into `(0, 1/2]` while Fan `2` maps to `(1/2, 1] ⊂ (0, 1]`;
    - `(0, 1/2]` and `(1/2, 1]` are STRICTLY DISJOINT (`IntvDisjoint ⟨none, 1/2⟩ ⟨some 1/2, 1⟩`)! -/
def obsNet3_lowCtxBeta_nonLinear : OpNet :=
  ⟨[⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩,
    ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩,
    ⟨2, .negTag .dupNeg, 1, PosHomeo.id, 0, []⟩,
    ⟨3, .negTag .dupNeg, 2, PosHomeo.id, 0, []⟩,
    ⟨4, .posTag .lam, 0, PosHomeo.id, 0, []⟩],
   [⟨.node 0 .p0, .node 1 .p0, PosHomeo.id⟩,
    ⟨.node 0 .p1, .node 3 .p0, PosHomeo.id⟩,
    ⟨.node 4 .p0, .node 1 .p1, PosHomeo.id⟩,
    ⟨.node 4 .p1, .node 4 .p2, PosHomeo.id⟩,
    ⟨.node 1 .p2, .node 2 .p0, PosHomeo.id⟩],
   5, 3, 0⟩

private def oneIntvCtx (I : FanIntv) (c : Ctx) : Prop := ∃ b : Bool, c = [(I, b)]

private theorem oneIntvCtx_wf {I : FanIntv} (hwf : I.WF) : ∀ c, oneIntvCtx I c → AllIntvWF c := by
  rintro _ ⟨b, rfl⟩ p hp; rcases List.mem_cons.mp hp with rfl | h; exact hwf; cases h

private theorem oneIntvCtx_swap (I : FanIntv) : DisjSwapClosed (oneIntvCtx I) := by
  rintro a d I1 J1 b1 b2 _ ⟨b, h⟩
  cases a with
  | nil => cases h
  | cons _ r => injection h with _ htl; cases r <;> cases htl

private theorem oneIntvCtx_real (I : FanIntv) (σ : CtxOracle) : ∃ c, ConsistentWith σ c ∧ oneIntvCtx I c :=
  ⟨[(I, σ I 0)], ⟨rfl, trivial⟩, σ I 0, rfl⟩

/-- **SECTION 3C HEADLINE 6 (`theorem_obsNet3_lowCtxBeta_and_nonLinear_closed_by_subIntvSlackCtx`)**:
    CONCRETE CLOSURE OF BOTH `obsNet3_lowCtxBeta` (61D's exact open obstruction!) AND
    `obsNet3_lowCtxBeta_nonLinear` (non-linear `D (D I)` Step 3 core!) UNDER BOTH `BF` AND `NB`!
      1. Both `obsNet3_lowCtxBeta` and `obsNet3_lowCtxBeta_nonLinear` carry `SubIntvSlackCtxCert`
         AND satisfy `LowDl0AtA2Beta` at redex `(0, 1)`;
      2. Firing `stepOpNet` on `(0, 1)` under BOTH `betaFreeBridge` and `nativeBetaBridge` preserves
         `OpNetFreshWF ∧ FanTowerConsistent ∧ PosFanHasDupLam ∧ HasSubIntvSlackCtx ∧ SubIntvBarrierSafe`;
      3. Fan `2`'s post-`beta` effective interval is EXACTLY `⟨some PosRat.halfOne, PosRat.one⟩ = (1/2, 1]`,
         satisfying `SubIntv (1/2, 1] (0, 1]` AND `IntvDisjoint (0, 1/2] (1/2, 1]`! -/
private theorem obsNet3_unitSwap_and_L1Empty :
    (∀ c, oneIntvCtx (shiftUpIntv FanIntv.unit) c ↔ ∃ c0, oneIntvCtx FanIntv.unit c0 ∧ c = shiftUpCtx c0) ∧
    (∀ c, oneIntvCtx (shiftUpIntv FanIntv.unit) c ↔
      SplitWF c ∧ EmptyCtx (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ oneIntvCtx FanIntv.unit c0) := by
  have hUnitWF : FanIntv.unit.WF := fun _ h => by cases h
  have hShUnitWF : (shiftUpIntv FanIntv.unit).WF := shiftUpIntv_wf hUnitWF
  have hShUnitGe : IntvGeOne (shiftUpIntv FanIntv.unit) := shiftUpIntv_geOne FanIntv.unit
  constructor
  · intro c; constructor
    · rintro ⟨b, rfl⟩; exact ⟨[(FanIntv.unit, b)], ⟨b, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨b, rfl⟩
  · intro c; constructor
    · rintro ⟨b, rfl⟩
      have hsp1 : SplitWF [(shiftUpIntv FanIntv.unit, b)] := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h
        · exact ⟨hShUnitWF, Or.inr hShUnitGe⟩
        · cases h
      have hge1 : AllGeOne [(shiftUpIntv FanIntv.unit, b)] := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h
        · exact hShUnitGe
        · cases h
      exact ⟨hsp1, lowPart_of_allGeOne (oneIntvCtx_wf hShUnitWF _ ⟨b, rfl⟩) hge1,
             [(FanIntv.unit, b)], highPart_of_allGeOne hge1, b, rfl⟩
    · rintro ⟨hsp, hlo, _, hhi, ⟨b, rfl⟩⟩
      have hallGe : AllGeOne c := fun p hp => by
        rcases (hsp p hp).2 with h1 | h2
        · have hm : p ∈ lowPart c := List.mem_filter.mpr ⟨hp, (isHiLeOneBool_iff p.1).mpr h1⟩; rw [hlo] at hm; cases hm
        · exact h2
      rw [highPart_of_allGeOne hallGe] at hhi; exact ⟨b, hhi⟩

private theorem obsNet3_part1_closed (br : Nat → PosHomeo → PosHomeo)
    (hBr : BridgeExactShift br) (hSub : BridgeSubOne br)
    (hSh : BridgeSubIntvShift br) (hStr : BridgeStrictSubOne br) :
    let net' := (stepOpNet br obsNet3_lowCtxBeta 0 1).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧
    ∃ SC' : SubIntvSlackCtxCert net', SubIntvBarrierSafe net' SC'.ctx ∧
      SC'.ctx.eff 2 = subIntvBetaMap (br 0 PosHomeo.id) PosHomeo.id FanIntv.unit := by
  have hUnitWF : FanIntv.unit.WF := fun _ h => by cases h
  have hShUnitWF : (shiftUpIntv FanIntv.unit).WF := shiftUpIntv_wf hUnitWF
  have hUnitSwap := obsNet3_unitSwap_and_L1Empty.1
  have hL1_empty := obsNet3_unitSwap_and_L1Empty.2
  let V0 : PortEndpoint → Ctx → Prop := fun ep c =>
    match ep with
    | .node 0 .p0 | .node 1 .p0 | .node 1 .p1 | .node 1 .p2 | .node 2 .p0 => oneIntvCtx FanIntv.unit c
    | .node 0 .p1 | .node 0 .p2 => oneIntvCtx (shiftUpIntv FanIntv.unit) c
    | _ => EmptyCtx c
  let C0 : SubIntvCtxCert obsNet3_lowCtxBeta :=
    { Valid := V0, eff := fun _ => FanIntv.unit,
      effSub := fun nd hnd ht => by
        simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · rcases ht with h | h <;> cases h
        · rcases ht with h | h <;> cases h
        · exact subIntv_refl hUnitWF
      wfCtx := fun ep c hc => by
        cases ep with
        | root | sock _ => exact emptyCtx_wf c hc
        | node id sl =>
          match id, sl with
          | 0, .p0 | 1, .p0 | 1, .p1 | 1, .p2 | 2, .p0 => exact oneIntvCtx_wf hUnitWF c hc
          | 0, .p1 | 0, .p2 => exact oneIntvCtx_wf hShUnitWF c hc
          | 2, .p1 | 2, .p2 | _ + 3, _ => exact emptyCtx_wf c hc
      swapClosed := fun ep => by
        cases ep with
        | root | sock _ => exact emptyCtx_swap
        | node id sl =>
          match id, sl with
          | 0, .p0 | 1, .p0 | 1, .p1 | 1, .p2 | 2, .p0 => exact oneIntvCtx_swap _
          | 0, .p1 | 0, .p2 => exact oneIntvCtx_swap _
          | 2, .p1 | 2, .p2 | _ + 3, _ => exact emptyCtx_swap
      wireLaw := fun e he c => by
        simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rw [mapCtx_id]
      fanLaw := fun nd hnd ht c => by
        simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · rcases ht with h | h <;> cases h
        · rcases ht with h | h <;> cases h
        · constructor
          · rintro ⟨b, rfl⟩; refine ⟨b, [], PopCtx.here [], ?_⟩; cases b <;> rfl
          · rintro ⟨b, c', hpop, hc'⟩
            have hc'e : c' = [] := by cases b <;> exact hc'
            subst hc'e; cases hpop with | here => exact ⟨b, rfl⟩
      appLaw := fun nd hnd ht => by
        simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · cases ht
        · exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
        · cases ht
      lamLaw := fun nd hnd ht => by
        simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · exact ⟨hUnitSwap, EmptyCtx, fun c h => (by rw [h]; exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩),
                 emptyCtx_swap, emptyCtx_real, hL1_empty⟩
        · cases ht
        · cases ht
      realizable := fun nd hnd sl σ => by
        simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl <;> cases sl <;> first | exact oneIntvCtx_real _ σ | exact emptyCtx_real σ }
  let S0 : ExactPortSlackCert obsNet3_lowCtxBeta :=
    { slack := fun ep => match ep with | .node 0 .p1 | .node 0 .p2 => 1 | _ => 0,
      wireSlack := fun e he => by
        simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rfl
      fanSlack := fun nd hnd ht => by
        simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · rcases ht with h | h <;> cases h
        · rcases ht with h | h <;> cases h
        · exact ⟨rfl, rfl⟩
      appSlack := fun nd hnd ht => by
        simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · cases ht
        · exact ⟨rfl, rfl⟩
        · cases ht
      lamSlack := fun nd hnd ht => by
        simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · cases ht
        · cases ht }
  have hW0 : OpNetFreshWF obsNet3_lowCtxBeta :=
    ⟨fun nd h => by simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide,
     fun a ha b hb heq => by
       have hf : ∀ nd ∈ obsNet3_lowCtxBeta.nodes, findOpNode obsNet3_lowCtxBeta.nodes nd.id = some nd := fun nd h => by
         simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at h
         rcases h with rfl | rfl | rfl <;> rfl
       have h1 := hf a ha; have h2 := hf b hb; rw [heq] at h1; rw [h1] at h2; cases h2; rfl,
     fun e he k => by
       simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl <;> exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
     fun e he => by
       simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl <;> exact ⟨fun _ _ h => (by cases h; decide), fun _ _ h => (by cases h; decide)⟩⟩
  have hT0 : FanTowerConsistent obsNet3_lowCtxBeta := fun nd hnd ht t => by
    simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl
    · rcases ht with h | h <;> cases h
    · rcases ht with h | h <;> cases h
    · rfl
  have hP0 : PosFanHasDupLam obsNet3_lowCtxBeta := fun nd hnd ht => by
    simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl <;> cases ht
  have hRm1 : removeMainOpWire 0 1 obsNet3_lowCtxBeta.wires = [⟨.node 1 .p2, .node 2 .p0, PosHomeo.id⟩] := rfl
  let hLD : LowDl0AtA2Beta obsNet3_lowCtxBeta ⟨C0, S0⟩ br 0 1 PosHomeo.id :=
    { inOut := fun id => id == 2, inArg := fun _ => false,
      notOutU := rfl, notOutV := rfl, notArgU := rfl, notArgV := rfl,
      disjPart := fun _ _ => rfl,
      outNoLam := fun nd hnd _ _ ho => by
        simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · cases ho
        · cases ho
        · intro h; cases h
      outFanGe1 := fun nd hnd _ _ ho _ => by
        simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · cases ho
        · cases ho
        · exact ⟨PosRat.le_refl _, fun h => (by cases h), fun _ _ h => (by cases h)⟩
      relD := fun _ => 0,
      argNoFan := fun _ _ _ _ ha => by cases ha
      argLam := fun _ _ _ _ ha => by cases ha
      argApp := fun _ _ _ _ ha => by cases ha
      wirePart := fun e he => by
        rw [hRm1] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        exact ⟨fun _ => ⟨by decide, by decide, by decide, by decide, rfl, fun I _ => (by rw [mapIntv_id, mapIntv_id])⟩,
               by decide, fun h => (by cases h), by decide, fun h => False.elim (h rfl), fun _ => rfl,
               fun h => (by cases h), fun h => (by cases h)⟩ }
  have hRes := theorem_stepOpNet_lowDl0AtA2Beta_preserves_subIntvSlackCtx br hBr hSub hSh hStr
    hW0 hT0 hP0 ⟨C0, S0⟩ 0 1 ⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩
    ⟨.node 0 .p0, .node 1 .p0, PosHomeo.id⟩ rfl rfl rfl rfl rfl hLD
  rcases hRes with ⟨hW', hT', hP', SC', hEff', hGe1', hLo0'⟩
  have hNodes' : (stepOpNet br obsNet3_lowCtxBeta 0 1).1.nodes = [⟨2, .negTag .dupNeg, 1, PosHomeo.id, 0, []⟩] := rfl
  have h2mem : (⟨2, .negTag .dupNeg, 1, PosHomeo.id, 0, []⟩ : OpNode) ∈ (stepOpNet br obsNet3_lowCtxBeta 0 1).1.nodes := by
    rw [hNodes']; exact List.mem_cons_self ..
  have hNoPos' : PosFanWireBetaGeOne (stepOpNet br obsNet3_lowCtxBeta 0 1).1 := by
    intro nd hnd ht; rw [hNodes'] at hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    subst hnd; cases ht
  refine ⟨hW', hT', hP', SC', ⟨hGe1' (fun nd hnd _ hdl => by
      simp only [obsNet3_lowCtxBeta, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl | rfl | rfl <;> cases hdl),
    hLo0' (fun _ _ _ _ _ h => by cases h), hNoPos'⟩, hEff' _ h2mem (Or.inr rfl)⟩

private theorem obsNet3_part2_nonLinear_closed (br : Nat → PosHomeo → PosHomeo)
    (hBr : BridgeExactShift br) (hSub : BridgeSubOne br)
    (hSh : BridgeSubIntvShift br) (hStr : BridgeStrictSubOne br) :
    let net' := (stepOpNet br obsNet3_lowCtxBeta_nonLinear 0 1).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧
    ∃ SC' : SubIntvSlackCtxCert net', SubIntvBarrierSafe net' SC'.ctx ∧
      SC'.ctx.eff 2 = subIntvBetaMap (br 0 PosHomeo.id) PosHomeo.id FanIntv.unit ∧
      SC'.ctx.eff 3 = FanIntv.unit := by
  have hUnitWF : FanIntv.unit.WF := fun _ h => by cases h
  have hShUnitWF : (shiftUpIntv FanIntv.unit).WF := shiftUpIntv_wf hUnitWF
  have hUnitHi : IntvHiLeOne FanIntv.unit := PosRat.le_refl PosRat.one
  have hShUnitGe : IntvGeOne (shiftUpIntv FanIntv.unit) := shiftUpIntv_geOne FanIntv.unit
  have hUnitSwap := obsNet3_unitSwap_and_L1Empty.1
  have hL1_empty := obsNet3_unitSwap_and_L1Empty.2
  let TwoCtx : Ctx → Prop := fun c =>
    SplitWF c ∧ oneIntvCtx FanIntv.unit (lowPart c) ∧
    ∃ c0, highPart c = shiftUpCtx c0 ∧ oneIntvCtx FanIntv.unit c0
  have hTwo_swap : DisjSwapClosed TwoCtx := by
    have hH : DisjSwapClosed (fun ch => ∃ c0, oneIntvCtx FanIntv.unit c0 ∧ ch = shiftUpCtx c0) :=
      disjSwapClosed_shiftUp_img (oneIntvCtx_swap FanIntv.unit)
    intro a d I J b1 b2 hdisj ⟨hsp, hlo, c0, hhi, hc0⟩
    rcases disjSwapClosed_split_pred (oneIntvCtx_swap FanIntv.unit) hH a d I J b1 b2 hdisj ⟨hsp, hlo, ⟨c0, hc0, hhi⟩⟩ with ⟨hsp', hlo', ⟨c0', hc0', hhi'⟩⟩
    exact ⟨hsp', hlo', c0', hhi', hc0'⟩
  have hTwo_real : ∀ σ : CtxOracle, ∃ c, ConsistentWith σ c ∧ TwoCtx c := by
    intro σ
    let b1 := σ FanIntv.unit 0
    let b2 := σ (shiftUpIntv FanIntv.unit) 0
    have hne : FanIntv.unit ≠ shiftUpIntv FanIntv.unit := fun h =>
      intv_hiLeOne_not_geOne hUnitWF hUnitHi (h ▸ hShUnitGe)
    have hShNotLe : isHiLeOneBool (shiftUpIntv FanIntv.unit) = false := by
      cases h : isHiLeOneBool (shiftUpIntv FanIntv.unit) with
      | false => rfl
      | true => exact False.elim (intv_hiLeOne_not_geOne hShUnitWF ((isHiLeOneBool_iff _).mp h) hShUnitGe)
    have hUnitNotGe : isGeOneBool FanIntv.unit = false := by
      cases h : isGeOneBool FanIntv.unit with
      | false => rfl
      | true => exact False.elim (intv_hiLeOne_not_geOne hUnitWF hUnitHi ((isGeOneBool_iff _).mp h))
    have hsp2 : SplitWF [(FanIntv.unit, b1), (shiftUpIntv FanIntv.unit, b2)] := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | h1
      · exact ⟨hUnitWF, Or.inl hUnitHi⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨hShUnitWF, Or.inr hShUnitGe⟩
        · cases h2
    refine ⟨[(FanIntv.unit, b1), (shiftUpIntv FanIntv.unit, b2)],
            ⟨rfl, by dsimp only [b2, tailOracle]; rw [if_neg hne.symm], trivial⟩,
            hsp2,
            ⟨b1, by simp [lowPart, List.filter, (isHiLeOneBool_iff _).mpr hUnitHi, hShNotLe]⟩,
            [(FanIntv.unit, b2)],
            by simp [highPart, List.filter, hUnitNotGe, (isGeOneBool_iff _).mpr hShUnitGe, shiftUpCtx],
            b2, rfl⟩
  let V0 : PortEndpoint → Ctx → Prop := fun ep c =>
    match ep with
    | .node 0 .p0 | .node 1 .p0 | .node 1 .p1 | .node 1 .p2 | .node 2 .p0 | .node 4 .p0 => oneIntvCtx FanIntv.unit c
    | .node 0 .p2 | .node 3 .p1 | .node 3 .p2 | .node 4 .p1 | .node 4 .p2 => oneIntvCtx (shiftUpIntv FanIntv.unit) c
    | .node 0 .p1 | .node 3 .p0 => TwoCtx c
    | _ => EmptyCtx c
  let C0 : SubIntvCtxCert obsNet3_lowCtxBeta_nonLinear :=
    { Valid := V0, eff := fun _ => FanIntv.unit,
      effSub := fun nd hnd ht => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl
        · rcases ht with h | h <;> cases h
        · rcases ht with h | h <;> cases h
        · exact subIntv_refl hUnitWF
        · exact subIntv_refl hUnitWF
        · rcases ht with h | h <;> cases h
      wfCtx := fun ep c hc => by
        cases ep with
        | root | sock _ => exact emptyCtx_wf c hc
        | node id sl =>
          match id, sl with
          | 0, .p0 | 1, .p0 | 1, .p1 | 1, .p2 | 2, .p0 | 4, .p0 => exact oneIntvCtx_wf hUnitWF c hc
          | 0, .p2 | 3, .p1 | 3, .p2 | 4, .p1 | 4, .p2 => exact oneIntvCtx_wf hShUnitWF c hc
          | 0, .p1 | 3, .p0 => exact fun p hp => (hc.1 p hp).1
          | 2, .p1 | 2, .p2 | _ + 5, _ => exact emptyCtx_wf c hc
      swapClosed := fun ep => by
        cases ep with
        | root | sock _ => exact emptyCtx_swap
        | node id sl =>
          match id, sl with
          | 0, .p0 | 1, .p0 | 1, .p1 | 1, .p2 | 2, .p0 | 4, .p0 => exact oneIntvCtx_swap _
          | 0, .p2 | 3, .p1 | 3, .p2 | 4, .p1 | 4, .p2 => exact oneIntvCtx_swap _
          | 0, .p1 | 3, .p0 => exact hTwo_swap
          | 2, .p1 | 2, .p2 | _ + 5, _ => exact emptyCtx_swap
      wireLaw := fun e he c => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> rw [mapCtx_id]
      fanLaw := fun nd hnd ht c => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl
        · rcases ht with h | h <;> cases h
        · rcases ht with h | h <;> cases h
        · constructor
          · rintro ⟨b, rfl⟩; refine ⟨b, [], PopCtx.here [], ?_⟩; cases b <;> rfl
          · rintro ⟨b, c', hpop, hc'⟩; have hc'e : c' = [] := by cases b <;> exact hc'
            subst hc'e; cases hpop with | here => exact ⟨b, rfl⟩
        · constructor
          · rintro ⟨hsp, ⟨b1, hlo⟩, c0, hhi, ⟨b2, rfl⟩⟩
            have hpopL : PopCtx FanIntv.unit b1 (lowPart c) [] := by rw [hlo]; exact PopCtx.here []
            obtain ⟨c', hpopC, hsp', hhi', hlo'⟩ := popCtx_lift_from_lowPart hUnitWF hUnitHi hsp hpopL
            have hallGe : AllGeOne c' := fun p hp => by
              rcases (hsp' p hp).2 with h1 | h2
              · have hm : p ∈ lowPart c' := List.mem_filter.mpr ⟨hp, (isHiLeOneBool_iff p.1).mpr h1⟩; rw [hlo'] at hm; cases hm
              · exact h2
            have hc'eq : c' = [(shiftUpIntv FanIntv.unit, b2)] := by rw [← highPart_of_allGeOne hallGe, hhi', hhi]; rfl
            refine ⟨b1, c', hpopC, ?_⟩; cases b1 <;> exact ⟨b2, hc'eq⟩
          · rintro ⟨b1, c', hpopC, hc'⟩
            have hsh : oneIntvCtx (shiftUpIntv FanIntv.unit) c' := by cases b1 <;> exact hc'
            rcases hsh with ⟨b2, rfl⟩
            have hsp' : SplitWF [(shiftUpIntv FanIntv.unit, b2)] := fun p hp => by
              rcases List.mem_cons.mp hp with rfl | h
              · exact ⟨hShUnitWF, Or.inr hShUnitGe⟩
              · cases h
            have hge' : AllGeOne [(shiftUpIntv FanIntv.unit, b2)] := fun p hp => by
              rcases List.mem_cons.mp hp with rfl | h
              · exact hShUnitGe
              · cases h
            have hps := popCtx_hiLeOne_split hUnitWF hUnitHi hpopC
            have hsp := hps.2 hsp'
            obtain ⟨_, hhiEq, hpopL⟩ := hps.1 hsp
            have hloEq : lowPart c = [(FanIntv.unit, b1)] := by
              have hlc' : lowPart [(shiftUpIntv FanIntv.unit, b2)] = [] :=
                lowPart_of_allGeOne (oneIntvCtx_wf hShUnitWF _ ⟨b2, rfl⟩) hge'
              rw [hlc'] at hpopL
              generalize lowPart c = lc at hpopL ⊢
              cases hpopL with | here => rfl
            have hhc' : highPart [(shiftUpIntv FanIntv.unit, b2)] = shiftUpCtx [(FanIntv.unit, b2)] :=
              highPart_of_allGeOne hge'
            exact ⟨hsp, ⟨b1, hloEq⟩, [(FanIntv.unit, b2)], hhiEq.symm.trans hhc', b2, rfl⟩
        · rcases ht with h | h <;> cases h
      appLaw := fun nd hnd ht => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl
        · cases ht
        · exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
        · cases ht
        · cases ht
        · cases ht
      lamLaw := fun nd hnd ht => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hUnitSwap, oneIntvCtx FanIntv.unit,
                 fun c ⟨b, hc⟩ => ⟨fun p hp => (by rw [hc] at hp; rcases List.mem_cons.mp hp with rfl | h; exact hUnitHi; cases h),
                                   oneIntvCtx_wf hUnitWF c ⟨b, hc⟩⟩,
                 oneIntvCtx_swap _, oneIntvCtx_real _, fun _ => Iff.rfl⟩
        · cases ht
        · cases ht
        · cases ht
        · exact ⟨hUnitSwap, EmptyCtx, fun c h => (by rw [h]; exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩),
                 emptyCtx_swap, emptyCtx_real, hL1_empty⟩
      realizable := fun nd hnd sl σ => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl <;> cases sl <;>
          first | exact oneIntvCtx_real _ σ | exact hTwo_real σ | exact emptyCtx_real σ }
  let S0 : ExactPortSlackCert obsNet3_lowCtxBeta_nonLinear :=
    { slack := fun ep => match ep with
        | .node 0 .p1 | .node 0 .p2 | .node 3 _ | .node 4 .p1 | .node 4 .p2 => 1
        | _ => 0,
      wireSlack := fun e he => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl
      fanSlack := fun nd hnd ht => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl
        · rcases ht with h | h <;> cases h
        · rcases ht with h | h <;> cases h
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · rcases ht with h | h <;> cases h
      appSlack := fun nd hnd ht => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl
        · cases ht
        · exact ⟨rfl, rfl⟩
        · cases ht
        · cases ht
        · cases ht
      lamSlack := fun nd hnd ht => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · cases ht
        · cases ht
        · cases ht
        · exact ⟨rfl, rfl⟩ }
  have hW0 : OpNetFreshWF obsNet3_lowCtxBeta_nonLinear :=
    ⟨fun nd h => by simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide,
     fun a ha b hb heq => by
       have hf : ∀ nd ∈ obsNet3_lowCtxBeta_nonLinear.nodes, findOpNode obsNet3_lowCtxBeta_nonLinear.nodes nd.id = some nd := fun nd h => by
         simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at h
         rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
       have h1 := hf a ha; have h2 := hf b hb; rw [heq] at h1; rw [h1] at h2; cases h2; rfl,
     fun e he k => by
       simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
     fun e he => by
       simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨fun _ _ h => (by cases h; decide), fun _ _ h => (by cases h; decide)⟩⟩
  have hT0 : FanTowerConsistent obsNet3_lowCtxBeta_nonLinear := fun nd hnd ht t => by
    simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl | rfl | rfl
    · rcases ht with h | h <;> cases h
    · rcases ht with h | h <;> cases h
    · rfl
    · rfl
    · rcases ht with h | h <;> cases h
  have hP0 : PosFanHasDupLam obsNet3_lowCtxBeta_nonLinear := fun nd hnd ht => by
    simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl | rfl | rfl <;> cases ht
  have hRm2 : removeMainOpWire 0 1 obsNet3_lowCtxBeta_nonLinear.wires =
      [⟨.node 0 .p1, .node 3 .p0, PosHomeo.id⟩,
       ⟨.node 4 .p0, .node 1 .p1, PosHomeo.id⟩,
       ⟨.node 4 .p1, .node 4 .p2, PosHomeo.id⟩,
       ⟨.node 1 .p2, .node 2 .p0, PosHomeo.id⟩] := rfl
  let hLD : LowDl0AtA2Beta obsNet3_lowCtxBeta_nonLinear ⟨C0, S0⟩ br 0 1 PosHomeo.id :=
    { inOut := fun id => id == 2, inArg := fun id => id == 4,
      notOutU := rfl, notOutV := rfl, notArgU := rfl, notArgV := rfl,
      disjPart := fun id h => by simp only [beq_iff_eq] at h; subst h; rfl
      outNoLam := fun nd hnd _ _ ho => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl
        · cases ho
        · cases ho
        · intro h; cases h
        · cases ho
        · cases ho
      outFanGe1 := fun nd hnd _ _ ho _ => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl
        · cases ho
        · cases ho
        · exact ⟨PosRat.le_refl _, fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · cases ho
        · cases ho
      relD := fun ep => match ep with | .node 4 .p1 | .node 4 .p2 => 1 | _ => 0,
      argNoFan := fun nd hnd _ _ ha ht => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl
        · cases ha
        · cases ha
        · cases ha
        · cases ha
        · rcases ht with h | h <;> cases h
      argLam := fun nd hnd _ _ ha _ => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl
        · cases ha
        · cases ha
        · cases ha
        · cases ha
        · exact ⟨rfl, rfl⟩
      argApp := fun nd hnd _ _ ha ht => by
        simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl | rfl | rfl
        · cases ha
        · cases ha
        · cases ha
        · cases ha
        · cases ht
      wirePart := fun e he => by
        rw [hRm2] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨fun h => (by cases h), by decide, fun h => (by cases h), by decide, fun _ => rfl, fun _ => rfl, fun h => (by cases h), fun h => (by cases h)⟩
        · exact ⟨fun h => (by cases h), by decide, fun _ => ⟨by decide, by decide, by decide, by decide, rfl, rfl, fun I _ => mapIntv_id I⟩,
                 by decide, fun _ => rfl, fun h => False.elim (h rfl), fun h => (by cases h), fun _ h => (by cases h)⟩
        · exact ⟨fun h => (by cases h), by decide, fun h => (by cases h), by decide, fun _ => rfl, fun _ => rfl,
                 fun h => (by cases h), fun _ _ I _ => mapIntv_id _⟩
        · exact ⟨fun _ => ⟨by decide, by decide, by decide, by decide, rfl, fun I _ => (by rw [mapIntv_id, mapIntv_id])⟩,
                 by decide, fun h => (by cases h), by decide, fun h => False.elim (h rfl), fun _ => rfl,
                 fun h => (by cases h), fun h => (by cases h)⟩ }
  have hRes := theorem_stepOpNet_lowDl0AtA2Beta_preserves_subIntvSlackCtx br hBr hSub hSh hStr
    hW0 hT0 hP0 ⟨C0, S0⟩ 0 1 ⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩
    ⟨.node 0 .p0, .node 1 .p0, PosHomeo.id⟩ rfl rfl rfl rfl rfl hLD
  rcases hRes with ⟨hW', hT', hP', SC', hEff', hGe1', hLo0'⟩
  have hNodes' : (stepOpNet br obsNet3_lowCtxBeta_nonLinear 0 1).1.nodes =
      [⟨2, .negTag .dupNeg, 1, PosHomeo.id, 0, []⟩,
       ⟨3, .negTag .dupNeg, 2, PosHomeo.id, 0, []⟩,
       ⟨4, .posTag .lam, 0, PosHomeo.id, 0, []⟩] := rfl
  have h2mem : (⟨2, .negTag .dupNeg, 1, PosHomeo.id, 0, []⟩ : OpNode) ∈ (stepOpNet br obsNet3_lowCtxBeta_nonLinear 0 1).1.nodes := by
    rw [hNodes']; exact List.mem_cons_self ..
  have h3mem : (⟨3, .negTag .dupNeg, 2, PosHomeo.id, 0, []⟩ : OpNode) ∈ (stepOpNet br obsNet3_lowCtxBeta_nonLinear 0 1).1.nodes := by
    rw [hNodes']; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hNoPos' : PosFanWireBetaGeOne (stepOpNet br obsNet3_lowCtxBeta_nonLinear 0 1).1 := by
    intro nd hnd ht; rw [hNodes'] at hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl <;> cases ht
  refine ⟨hW', hT', hP', SC', ⟨hGe1' (fun nd hnd _ hdl => by
      simp only [obsNet3_lowCtxBeta_nonLinear, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl | rfl | rfl | rfl | rfl <;> cases hdl),
    hLo0' (fun _ _ _ _ _ h => by cases h), hNoPos'⟩, hEff' _ h2mem (Or.inr rfl), hEff' _ h3mem (Or.inr rfl)⟩

theorem theorem_obsNet3_lowCtxBeta_and_nonLinear_closed_by_subIntvSlackCtx :
    (∀ (br : Nat → PosHomeo → PosHomeo),
      BridgeExactShift br → BridgeSubOne br → BridgeSubIntvShift br → BridgeStrictSubOne br →
      let net' := (stepOpNet br obsNet3_lowCtxBeta 0 1).1
      OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧
      ∃ SC' : SubIntvSlackCtxCert net', SubIntvBarrierSafe net' SC'.ctx ∧
        SC'.ctx.eff 2 = subIntvBetaMap (br 0 PosHomeo.id) PosHomeo.id FanIntv.unit) ∧
    (∀ (br : Nat → PosHomeo → PosHomeo),
      BridgeExactShift br → BridgeSubOne br → BridgeSubIntvShift br → BridgeStrictSubOne br →
      let net' := (stepOpNet br obsNet3_lowCtxBeta_nonLinear 0 1).1
      OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧
      ∃ SC' : SubIntvSlackCtxCert net', SubIntvBarrierSafe net' SC'.ctx ∧
        SC'.ctx.eff 2 = subIntvBetaMap (br 0 PosHomeo.id) PosHomeo.id FanIntv.unit ∧
        SC'.ctx.eff 3 = FanIntv.unit) ∧
    (subIntvBetaMap (betaFreeBridge PosHomeo.id) PosHomeo.id FanIntv.unit = ⟨some PosRat.halfOne, PosRat.one⟩ ∧
     subIntvBetaMap (nativeBetaBridge PosHomeo.id) PosHomeo.id FanIntv.unit = ⟨some PosRat.halfOne, PosRat.one⟩ ∧
     SubIntv ⟨some PosRat.halfOne, PosRat.one⟩ FanIntv.unit ∧
     IntvDisjoint (mapIntv genX FanIntv.unit) ⟨some PosRat.halfOne, PosRat.one⟩) := by
  -- Part 3: Exact dyadic arithmetic `(0, 1/2]` vs `(1/2, 1]`!
  have hObs := theorem_obsNet3_lowCtxBeta_obstruction
  have hBF_eq : subIntvBetaMap (betaFreeBridge PosHomeo.id) PosHomeo.id FanIntv.unit = ⟨some PosRat.halfOne, PosRat.one⟩ := by
    have h1 : subIntvBetaMap (betaFreeBridge PosHomeo.id) PosHomeo.id FanIntv.unit = mapIntv genX (shiftUpIntv FanIntv.unit) := by
      unfold subIntvBetaMap bwdIntv
      rw [show mapIntv PosHomeo.id.inv FanIntv.unit = FanIntv.unit from mapIntv_id FanIntv.unit]
      simp only [mapIntv, shiftUpIntv, FanIntv.unit, Option.map, hObs.1]
    rw [h1, hObs.2.2.1]
  have hNB_eq : subIntvBetaMap (nativeBetaBridge PosHomeo.id) PosHomeo.id FanIntv.unit = ⟨some PosRat.halfOne, PosRat.one⟩ := by
    have h1 : subIntvBetaMap (nativeBetaBridge PosHomeo.id) PosHomeo.id FanIntv.unit = mapIntv genX (shiftUpIntv FanIntv.unit) := by
      unfold subIntvBetaMap bwdIntv
      rw [show mapIntv PosHomeo.id.inv FanIntv.unit = FanIntv.unit from mapIntv_id FanIntv.unit]
      simp only [mapIntv, shiftUpIntv, FanIntv.unit, Option.map, hObs.2.1]
    rw [h1, hObs.2.2.1]
  have hSubHalf : SubIntv ⟨some PosRat.halfOne, PosRat.one⟩ FanIntv.unit :=
    ⟨fun b hb => by cases hb; exact PosRat.halfOne_lt_one, rfl, trivial⟩
  have hDisjHalf : IntvDisjoint (mapIntv genX FanIntv.unit) ⟨some PosRat.halfOne, PosRat.one⟩ := by
    left; refine ⟨PosRat.halfOne, rfl, ?_⟩
    change genX.fwd PosRat.one ≤ PosRat.halfOne
    rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]
    exact PosRat.le_refl _
  exact ⟨obsNet3_part1_closed, obsNet3_part2_nonLinear_closed, hBF_eq, hNB_eq, hSubHalf, hDisjHalf⟩

/-! ============================================================================
    SECTION 4: Assault 2 — Extended Operational `(H1)` (`RightmostLe(w_NB, id)`)
               Multi-`beta` & `COMM`-Conjugation Closure (`SingleLamOpBridgeExpr60D`)
    ============================================================================ -/

/-- `u` lies strictly below `v` immediately to the left of their rightmost disagreement `r`. -/
def RightmostLt (u v : PosHomeo) (r : PosRat) : Prop :=
  (∀ t : PosRat, r ≤ t → u.fwd t = v.fwd t) ∧
  ∃ a : PosRat, a < r ∧ ∀ t : PosRat, a < t → t < r → u.fwd t < v.fwd t

/-- `RightmostLe u v`: either `u = v` pointwise, or `u < v` on a left neighborhood of rightmost disagreement `r`. -/
def RightmostLe (u v : PosHomeo) : Prop :=
  (∀ t : PosRat, u.fwd t = v.fwd t) ∨ ∃ r : PosRat, RightmostLt u v r

theorem not_rightmostLe_of_rightmostLt_rev {u v : PosHomeo} {r : PosRat}
    (hrev : RightmostLt v u r) : ¬ RightmostLe u v := by
  intro hle
  rcases hrev with ⟨hge, a, har, hlt⟩
  rcases hle with heq | ⟨r', hge', a', ha'r', hlt'⟩
  · have hm := PosRat.lt_mid har
    have h1 := hlt (PosRat.mid a r) hm.1 hm.2
    rw [heq (PosRat.mid a r)] at h1
    exact PosRat.lt_irrefl _ h1
  · rcases PosRat.lt_trich r r' with hrr' | rfl | hr'r
    · let lo := PosRat.max r a'
      have hlo : lo < r' := PosRat.max_lt_iff.mpr ⟨hrr', ha'r'⟩
      have hm := PosRat.lt_mid hlo
      have h1 := hlt' (PosRat.mid lo r') (PosRat.lt_of_le_of_lt (PosRat.right_le_max r a') hm.1) hm.2
      have h2 := hge (PosRat.mid lo r') (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max r a') hm.1))
      rw [h2] at h1; exact PosRat.lt_irrefl _ h1
    · let lo := PosRat.max a a'
      have hlo : lo < r := PosRat.max_lt_iff.mpr ⟨har, ha'r'⟩
      have hm := PosRat.lt_mid hlo
      have h1 := hlt (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.left_le_max a a') hm.1) hm.2
      have h2 := hlt' (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.right_le_max a a') hm.1) hm.2
      exact PosRat.lt_irrefl _ (PosRat.lt_trans h1 h2)
    · let lo := PosRat.max r' a
      have hlo : lo < r := PosRat.max_lt_iff.mpr ⟨hr'r, har⟩
      have hm := PosRat.lt_mid hlo
      have h1 := hlt (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.right_le_max r' a) hm.1) hm.2
      have h2 := hge' (PosRat.mid lo r) (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max r' a) hm.1))
      rw [h2] at h1; exact PosRat.lt_irrefl _ h1

theorem rightmostLe_comp_id {u v : PosHomeo}
    (hu : RightmostLe u PosHomeo.id) (hv : RightmostLe v PosHomeo.id) :
    RightmostLe (PosHomeo.comp u v) PosHomeo.id := by
  rcases hu with hueq | ⟨ru, hgeu, au, hauru, hltu⟩
  · rcases hv with hveq | ⟨rv, hgev, av, havrv, hltv⟩
    · left; intro t; change v.fwd (u.fwd t) = t; rw [hueq, hveq]; rfl
    · right; refine ⟨rv, fun t ht => ?_, av, havrv, fun t h1 h2 => ?_⟩
      · change v.fwd (u.fwd t) = t; rw [hueq]; exact hgev t ht
      · change v.fwd (u.fwd t) < t; rw [hueq]; exact hltv t h1 h2
  · rcases hv with hveq | ⟨rv, hgev, av, havrv, hltv⟩
    · right; refine ⟨ru, fun t ht => ?_, au, hauru, fun t h1 h2 => ?_⟩
      · change v.fwd (u.fwd t) = t; rw [hveq]; exact hgeu t ht
      · change v.fwd (u.fwd t) < t; rw [hveq]; exact hltu t h1 h2
    · rcases PosRat.lt_trich ru rv with hr | rfl | hr
      · right
        let lo := PosRat.max ru av
        have hlo : lo < rv := PosRat.max_lt_iff.mpr ⟨hr, havrv⟩
        refine ⟨rv, fun t ht => ?_, lo, hlo, fun t h1 h2 => ?_⟩
        · change v.fwd (u.fwd t) = t
          rw [hgeu t (PosRat.le_trans (PosRat.le_of_lt hr) ht)]; exact hgev t ht
        · change v.fwd (u.fwd t) < t
          rw [hgeu t (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max ru av) h1))]
          exact hltv t (PosRat.lt_of_le_of_lt (PosRat.right_le_max ru av) h1) h2
      · right
        let lo := PosRat.max au (PosRat.max av (u.bwd av))
        have hub : u.bwd av < ru := by
          rw [← u.fwd_lt_iff, u.fwd_bwd, hgeu ru (PosRat.le_refl _)]; exact havrv
        have hlo : lo < ru := PosRat.max_lt_iff.mpr ⟨hauru, PosRat.max_lt_iff.mpr ⟨havrv, hub⟩⟩
        refine ⟨ru, fun t ht => ?_, lo, hlo, fun t h1 h2 => ?_⟩
        · change v.fwd (u.fwd t) = t; rw [hgeu t ht]; exact hgev t ht
        · change v.fwd (u.fwd t) < t
          have hut : u.fwd t < t := hltu t (PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) h1) h2
          have hu_gt : av < u.fwd t := by
            have h1' := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) (PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) h1)
            have hm := u.strictMono h1'; rwa [u.fwd_bwd] at hm
          exact PosRat.lt_trans (hltv (u.fwd t) hu_gt (PosRat.lt_trans hut h2)) hut
      · right
        let lo := PosRat.max au (u.bwd rv)
        have hub : u.bwd rv < ru := by
          rw [← u.fwd_lt_iff, u.fwd_bwd, hgeu ru (PosRat.le_refl _)]; exact hr
        have hlo : lo < ru := PosRat.max_lt_iff.mpr ⟨hauru, hub⟩
        refine ⟨ru, fun t ht => ?_, lo, hlo, fun t h1 h2 => ?_⟩
        · change v.fwd (u.fwd t) = t
          rw [hgeu t ht]; exact hgev t (PosRat.le_trans (PosRat.le_of_lt hr) ht)
        · change v.fwd (u.fwd t) < t
          have hut : u.fwd t < t := hltu t (PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) h1) h2
          have hu_ge : rv ≤ u.fwd t := by
            have h1' := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) h1
            have hm := u.strictMono h1'; rw [u.fwd_bwd] at hm; exact PosRat.le_of_lt hm
          rw [hgev (u.fwd t) hu_ge]; exact hut

theorem theorem_conj_preserves_rightmostLt_id (v w : PosHomeo) {r : PosRat}
    (hw : RightmostLt w PosHomeo.id r) :
    RightmostLt (PosHomeo.conj v w) PosHomeo.id (v.fwd r) := by
  rcases hw with ⟨hge, a, har, hlt⟩
  refine ⟨fun t ht => ?_, v.fwd a, v.strictMono har, fun t h1 h2 => ?_⟩
  · change v.fwd (w.fwd (v.bwd t)) = t
    have hbt : r ≤ v.bwd t := by have hm := v.bwd_mono ht; rwa [v.bwd_fwd] at hm
    rw [hge (v.bwd t) hbt]; exact v.fwd_bwd t
  · change v.fwd (w.fwd (v.bwd t)) < t
    have ha1 : a < v.bwd t := by have hm := v.bwd_strictMono h1; rwa [v.bwd_fwd] at hm
    have hr1 : v.bwd t < r := by have hm := v.bwd_strictMono h2; rwa [v.bwd_fwd] at hm
    have hstep : v.fwd (w.fwd (v.bwd t)) < v.fwd (v.bwd t) := v.strictMono (hlt (v.bwd t) ha1 hr1)
    rwa [v.fwd_bwd] at hstep

theorem theorem_conj_preserves_rightmostLe_id (v w : PosHomeo) :
    RightmostLe w PosHomeo.id → RightmostLe (PosHomeo.conj v w) PosHomeo.id := by
  intro hw
  rcases hw with heq | ⟨r, hlt⟩
  · left; intro t; change v.fwd (w.fwd (v.bwd t)) = t; rw [heq]; exact v.fwd_bwd t
  · exact Or.inr ⟨v.fwd r, theorem_conj_preserves_rightmostLt_id v w hlt⟩

theorem rightmostLe_dOp_id {w : PosHomeo} (hw : RightmostLe w PosHomeo.id) :
    RightmostLe (dOp w) PosHomeo.id :=
  theorem_conj_preserves_rightmostLe_id genX w hw

theorem rightmostLe_dOpIter_id (k : Nat) {w : PosHomeo} (hw : RightmostLe w PosHomeo.id) :
    RightmostLe (dOpIter k w) PosHomeo.id := by
  induction k with
  | zero => exact hw
  | succ _ ih => exact rightmostLe_dOp_id ih

theorem theorem_nb_bridge_upper_envelope_and_below_one (w : PosHomeo) :
    (nativeBetaBridge w).fwd PosRat.one < PosRat.one ∧
    PosRat.one < (nativeBetaBridge w).bwd PosRat.one ∧
    (∀ t : PosRat, PosRat.two ≤ t → (nativeBetaBridge w).fwd t ≤ (betaFreeBridge w).fwd t) := by
  have h1 : (nativeBetaBridge w).fwd PosRat.one < PosRat.one := by
    unfold nativeBetaBridge
    by_cases hw : w.fwd PosRat.one ≤ PosRat.one
    · rw [if_pos hw]
      change w.fwd (genX.fwd PosRat.one) < PosRat.one
      rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]
      exact PosRat.lt_of_lt_of_le (w.strictMono PosRat.halfOne_lt_one) hw
    · rw [if_neg hw]
      change genX.fwd ((liftHomeo w).fwd PosRat.one) < PosRat.one
      rw [liftHomeo_eval_le_one w (PosRat.le_refl _),
          genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]
      exact PosRat.halfOne_lt_one
  have h1b : PosRat.one < (nativeBetaBridge w).bwd PosRat.one := by
    have hm := (nativeBetaBridge w).bwd_strictMono h1
    rwa [(nativeBetaBridge w).bwd_fwd] at hm
  refine ⟨h1, h1b, fun t ht => ?_⟩
  unfold nativeBetaBridge
  by_cases hw : w.fwd PosRat.one ≤ PosRat.one
  · rw [if_pos hw]
    change w.fwd (genX.fwd t) ≤ genX.fwd ((liftHomeo w).fwd t)
    have h1t : PosRat.one < t := PosRat.lt_of_lt_of_le PosRat.one_lt_two ht
    rw [genX_eval_ge_two ht, liftHomeo_eval_gt_one w h1t]
    let y := w.fwd (PosRat.subOne t)
    by_cases hy : PosRat.one ≤ y
    · rw [genX_eval_addNat_one hy]; exact PosRat.le_refl y
    · have hy1 : y < PosRat.one := PosRat.lt_iff_not_le.mpr hy
      have h1y2 : PosRat.addNat 1 y ≤ PosRat.two := by
        rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt hy1)
      rw [genX_eval_le_two h1y2, ← PosRat.double_le_double, PosRat.double_half]
      change PosRat.double y ≤ PosRat.addNat 1 y
      refine Quotient.inductionOn y (fun a hy1 => ?_) hy1
      change decide (1 * a.den ≤ a.num * 1) = false at hy1
      rw [decide_eq_false_iff_not] at hy1
      change decide ((2 * a.num) * a.den ≤ (1 * a.den + a.num) * a.den) = true
      rw [decide_eq_true_iff]
      exact Nat.mul_le_mul_right a.den (by omega)
  · rw [if_neg hw]; exact PosRat.le_refl _

/-- Canonical nested `NB` bridge-loop operator `x_0 · nativeBetaBridge(B⁻¹) · B`. -/
def nbBridgeLoop (B : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (nativeBetaBridge B.inv)) B

/-- Canonical twisted `NB` bridge-loop operator `x_0 · nativeBetaBridge(u · B⁻¹) · B`. -/
def nbBridgeTwist (u B : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (nativeBetaBridge (PosHomeo.comp u B.inv))) B

/-- Canonical shifted `NB` bridge operator `x_0 · [x_0^m · u] · X_0^{m+1}`. -/
def nbShiftBridge (m : Nat) (u : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp genx (liftHomeo (PosHomeo.comp (iterateHomeo genx m) u))) (iterateHomeo genX (m + 1))

/-- **NEW SPRINT 60D**: Double-nested multi-`beta` `NB` bridge operator
    `x_0 · nativeBetaBridge(B2⁻¹ · u · B1⁻¹) · B1 · B2`. -/
def nbDoubleBridge (u B1 B2 : PosHomeo) : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (PosHomeo.comp genx
    (nativeBetaBridge (PosHomeo.comp (PosHomeo.comp B2.inv u) B1.inv))) B1) B2

/-- **NEW SPRINT 60D**: `COMM`-conjugated twisted `NB` bridge operator `conj v (nbBridgeTwist u B)`. -/
def nbCommConjBridge (v u B : PosHomeo) : PosHomeo :=
  PosHomeo.conj v (nbBridgeTwist u B)

/-- **NEW SPRINT 60D**: `(k+1)`-fold recursively nested `NB` bridge operator. -/
def nbIterBridge : Nat → PosHomeo → PosHomeo → PosHomeo
  | 0, u, B => nbBridgeTwist u B
  | k + 1, u, B => nbBridgeTwist (nbIterBridge k u B) B

theorem theorem_nbBridgeLoop_universal_rightmostLt_id (B : PosHomeo) (hB1 : B.fwd PosRat.one < PosRat.one) :
    FixesGeOne (nbBridgeLoop B) ∧
    (∀ t : PosRat, PosRat.mid (B.fwd PosRat.one) PosRat.one < t → t < PosRat.one →
      (nbBridgeLoop B).fwd t = PosRat.subOne (PosRat.double t)) ∧
    RightmostLt (nbBridgeLoop B) PosHomeo.id PosRat.one := by
  have hBi1 : PosRat.one < B.bwd PosRat.one := by
    have hm := B.bwd_strictMono hB1; rwa [B.bwd_fwd] at hm
  have hnot_le : ¬ (B.inv.fwd PosRat.one ≤ PosRat.one) := PosRat.lt_iff_not_le.mp hBi1
  have hbr : nativeBetaBridge B.inv = betaFreeBridge B.inv := by
    unfold nativeBetaBridge; rw [if_neg hnot_le]
  have hfix : FixesGeOne (nbBridgeLoop B) := by
    intro t ht
    unfold nbBridgeLoop; rw [hbr]
    change B.fwd (genX.fwd ((liftHomeo B.inv).fwd (genx.fwd t))) = t
    rw [genx_eval_ge_one ht, liftHomeo_eval_addNat_one]
    have hge1 : PosRat.one ≤ B.bwd t := PosRat.le_of_lt (PosRat.lt_of_lt_of_le hBi1 (B.bwd_mono ht))
    change B.fwd (genX.fwd (PosRat.addNat 1 (B.bwd t))) = t
    rw [genX_eval_addNat_one hge1, B.fwd_bwd]
  have hgerm : ∀ t : PosRat, PosRat.mid (B.fwd PosRat.one) PosRat.one < t → t < PosRat.one →
      (nbBridgeLoop B).fwd t = PosRat.subOne (PosRat.double t) := by
    intro t htlo hthi
    unfold nbBridgeLoop; rw [hbr]
    change B.fwd (genX.fwd ((liftHomeo B.inv).fwd (genx.fwd t))) = PosRat.subOne (PosRat.double t)
    have hhalf : PosRat.halfOne < t := PosRat.lt_trans (PosRat.halfOne_lt_mid_one _) htlo
    have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt hhalf
    rw [genx_eval_le_one (PosRat.le_of_lt hthi), liftHomeo_eval_gt_one B.inv h1dt]
    have hgtB1 : B.fwd PosRat.one < PosRat.subOne (PosRat.double t) :=
      PosRat.lt_subOne_double_of_mid_one_lt htlo
    have hge1 : PosRat.one ≤ B.bwd (PosRat.subOne (PosRat.double t)) := by
      have hm := B.bwd_strictMono hgtB1; rw [B.bwd_fwd] at hm; exact PosRat.le_of_lt hm
    change B.fwd (genX.fwd (PosRat.addNat 1 (B.bwd (PosRat.subOne (PosRat.double t))))) = _
    rw [genX_eval_addNat_one hge1, B.fwd_bwd]
  refine ⟨hfix, hgerm, hfix, PosRat.mid (B.fwd PosRat.one) PosRat.one, (PosRat.lt_mid hB1).2, fun t h1 h2 => ?_⟩
  rw [hgerm t h1 h2]
  exact PosRat.subOne_double_lt_self (PosRat.lt_trans (PosRat.halfOne_lt_mid_one _) h1) h2

theorem theorem_nbBridgeTwist_preserves_rightmostLe_id (u B : PosHomeo)
    (hB1 : B.fwd PosRat.one < PosRat.one) (huFix : FixesGeOne u) (huRm : RightmostLe u PosHomeo.id) :
    FixesGeOne (nbBridgeTwist u B) ∧ RightmostLt (nbBridgeTwist u B) PosHomeo.id PosRat.one := by
  have hBi1 : PosRat.one < B.bwd PosRat.one := by
    have hm := B.bwd_strictMono hB1; rwa [B.bwd_fwd] at hm
  have hu1 : u.fwd PosRat.one = PosRat.one := huFix PosRat.one (PosRat.le_refl _)
  have hnot_le : ¬ ((PosHomeo.comp u B.inv).fwd PosRat.one ≤ PosRat.one) := by
    change ¬ (B.bwd (u.fwd PosRat.one) ≤ PosRat.one)
    rw [hu1]; exact PosRat.lt_iff_not_le.mp hBi1
  have hbr : nativeBetaBridge (PosHomeo.comp u B.inv) = betaFreeBridge (PosHomeo.comp u B.inv) := by
    unfold nativeBetaBridge; rw [if_neg hnot_le]
  have hfix : FixesGeOne (nbBridgeTwist u B) := by
    intro t ht
    unfold nbBridgeTwist; rw [hbr]
    change B.fwd (genX.fwd ((liftHomeo (PosHomeo.comp u B.inv)).fwd (genx.fwd t))) = t
    rw [genx_eval_ge_one ht, liftHomeo_eval_addNat_one]
    change B.fwd (genX.fwd (PosRat.addNat 1 (B.bwd (u.fwd t)))) = t
    rw [huFix t ht]
    have hge1 : PosRat.one ≤ B.bwd t := PosRat.le_of_lt (PosRat.lt_of_lt_of_le hBi1 (B.bwd_mono ht))
    rw [genX_eval_addNat_one hge1, B.fwd_bwd]
  have hnear : ∃ a : PosRat, a < PosRat.one ∧ ∀ s : PosRat, a < s → s < PosRat.one → u.fwd s ≤ s := by
    rcases huRm with heq | ⟨r, hge, a, har, hlt⟩
    · exact ⟨PosRat.halfOne, PosRat.halfOne_lt_one, fun s _ _ => by rw [heq]; exact PosRat.le_refl _⟩
    · rcases PosRat.lt_trich r PosRat.one with hr1 | rfl | hr1
      · exact ⟨r, hr1, fun s hrs _ => by rw [hge s (PosRat.le_of_lt hrs)]; exact PosRat.le_refl _⟩
      · exact ⟨a, har, fun s h1 h2 => PosRat.le_of_lt (hlt s h1 h2)⟩
      · have hnot : False := by
          let lo := PosRat.max PosRat.one a
          have hlo : lo < r := PosRat.max_lt_iff.mpr ⟨hr1, har⟩
          have hm := PosRat.lt_mid hlo
          have h1 := hlt (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hm.1) hm.2
          have h2 := huFix (PosRat.mid lo r) (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hm.1))
          rw [h2] at h1; exact PosRat.lt_irrefl _ h1
        exact False.elim hnot
  rcases hnear with ⟨au, hau1, hule⟩
  have huBi1 : u.bwd (B.fwd PosRat.one) < PosRat.one := by
    rw [← u.fwd_lt_iff, u.fwd_bwd, hu1]; exact hB1
  let c := PosRat.max (PosRat.mid au PosRat.one) (PosRat.mid (u.bwd (B.fwd PosRat.one)) PosRat.one)
  have hc1 : c < PosRat.one := PosRat.max_lt_iff.mpr ⟨(PosRat.lt_mid hau1).2, (PosRat.lt_mid huBi1).2⟩
  refine ⟨hfix, hfix, c, hc1, fun t hct ht1 => ?_⟩
  unfold nbBridgeTwist; rw [hbr]
  change B.fwd (genX.fwd ((liftHomeo (PosHomeo.comp u B.inv)).fwd (genx.fwd t))) < t
  have ht_au : PosRat.mid au PosRat.one < t := PosRat.lt_of_le_of_lt (PosRat.left_le_max _ _) hct
  have ht_b1 : PosRat.mid (u.bwd (B.fwd PosRat.one)) PosRat.one < t := PosRat.lt_of_le_of_lt (PosRat.right_le_max _ _) hct
  have hhalf : PosRat.halfOne < t := PosRat.lt_trans (PosRat.halfOne_lt_mid_one _) ht_au
  have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt hhalf
  rw [genx_eval_le_one (PosRat.le_of_lt ht1), liftHomeo_eval_gt_one _ h1dt]
  let s := PosRat.subOne (PosRat.double t)
  have hs_lt_t : s < t := PosRat.subOne_double_lt_self hhalf ht1
  have hs_lt_1 : s < PosRat.one := PosRat.lt_trans hs_lt_t ht1
  have hs_gt_au : au < s := PosRat.lt_subOne_double_of_mid_one_lt ht_au
  have hs_gt_b1 : u.bwd (B.fwd PosRat.one) < s := PosRat.lt_subOne_double_of_mid_one_lt ht_b1
  have hu_gt_B1 : B.fwd PosRat.one < u.fwd s := by
    have hm := u.strictMono hs_gt_b1; rwa [u.fwd_bwd] at hm
  have hge1 : PosRat.one ≤ B.bwd (u.fwd s) := by
    have hm := B.bwd_strictMono hu_gt_B1; rw [B.bwd_fwd] at hm; exact PosRat.le_of_lt hm
  change B.fwd (genX.fwd (PosRat.addNat 1 (B.bwd (u.fwd s)))) < t
  rw [genX_eval_addNat_one hge1, B.fwd_bwd]
  exact PosRat.lt_of_le_of_lt (hule s hs_gt_au hs_lt_1) hs_lt_t

/-- **SECTION 4 NEW HEADLINE 1 (`theorem_nbDoubleBridge_universal_rightmostLt_id`)**:
    UNIVERSAL DOUBLE-`beta` `NB` SCREENING LAW!
    For **EVERY** two sub-`1` bridges `B1(1) < 1`, `B2(1) < 1`, and **EVERY** `FixesGeOne u`
    (EVEN ARBITRARILY EXPANDING `u` SUCH AS `genKII`!!):
      1. `FixesGeOne (nbDoubleBridge u B1 B2)`;
      2. On `(mid (B2(1)) 1, 1)`, `B2⁻¹` lifts `s = 2t - 1` strictly above `1` where `u = id`,
         so `B1` and `B2` cancel IDENTICALLY to the universal contracting germ `t ↦ 2t - 1 < t`!
      3. Hence `RightmostLt (nbDoubleBridge u B1 B2) PosHomeo.id 1` UNCONDITIONALLY! -/
theorem theorem_nbDoubleBridge_universal_rightmostLt_id (u B1 B2 : PosHomeo)
    (hB1 : B1.fwd PosRat.one < PosRat.one) (hB2 : B2.fwd PosRat.one < PosRat.one)
    (huFix : FixesGeOne u) :
    FixesGeOne (nbDoubleBridge u B1 B2) ∧
    (∀ t : PosRat, PosRat.mid (B2.fwd PosRat.one) PosRat.one < t → t < PosRat.one →
      (nbDoubleBridge u B1 B2).fwd t = PosRat.subOne (PosRat.double t)) ∧
    RightmostLt (nbDoubleBridge u B1 B2) PosHomeo.id PosRat.one := by
  have hB1i : PosRat.one < B1.bwd PosRat.one := by
    have hm := B1.bwd_strictMono hB1; rwa [B1.bwd_fwd] at hm
  have hB2i : PosRat.one < B2.bwd PosRat.one := by
    have hm := B2.bwd_strictMono hB2; rwa [B2.bwd_fwd] at hm
  let M := PosHomeo.comp (PosHomeo.comp B2.inv u) B1.inv
  have hM1 : PosRat.one < M.fwd PosRat.one := by
    change PosRat.one < B1.bwd (u.fwd (B2.bwd PosRat.one))
    rw [huFix (B2.bwd PosRat.one) (PosRat.le_of_lt hB2i)]
    exact PosRat.lt_trans hB1i (B1.bwd_strictMono hB2i)
  have hbr : nativeBetaBridge M = betaFreeBridge M := by
    unfold nativeBetaBridge; rw [if_neg (PosRat.lt_iff_not_le.mp hM1)]
  have hfix : FixesGeOne (nbDoubleBridge u B1 B2) := by
    intro t ht
    unfold nbDoubleBridge; change B2.fwd (B1.fwd ((nativeBetaBridge M).fwd (genx.fwd t))) = t
    rw [hbr, genx_eval_ge_one ht]
    change B2.fwd (B1.fwd (genX.fwd ((liftHomeo M).fwd (PosRat.addNat 1 t)))) = t
    rw [liftHomeo_eval_addNat_one]
    have hB2t : PosRat.one ≤ B2.bwd t := PosRat.le_of_lt (PosRat.lt_of_lt_of_le hB2i (B2.bwd_mono ht))
    have hMt : M.fwd t = B1.bwd (B2.bwd t) := by
      change B1.bwd (u.fwd (B2.bwd t)) = _; rw [huFix _ hB2t]
    have hMt1 : PosRat.one ≤ M.fwd t := by
      rw [hMt]; exact PosRat.le_of_lt (PosRat.lt_of_lt_of_le hB1i (B1.bwd_mono hB2t))
    rw [genX_eval_addNat_one hMt1, hMt, B1.fwd_bwd, B2.fwd_bwd]
  have hgerm : ∀ t : PosRat, PosRat.mid (B2.fwd PosRat.one) PosRat.one < t → t < PosRat.one →
      (nbDoubleBridge u B1 B2).fwd t = PosRat.subOne (PosRat.double t) := by
    intro t htlo hthi
    unfold nbDoubleBridge; change B2.fwd (B1.fwd ((nativeBetaBridge M).fwd (genx.fwd t))) = _
    rw [hbr]
    have hhalf : PosRat.halfOne < t := PosRat.lt_trans (PosRat.halfOne_lt_mid_one _) htlo
    have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt hhalf
    rw [genx_eval_le_one (PosRat.le_of_lt hthi)]
    change B2.fwd (B1.fwd (genX.fwd ((liftHomeo M).fwd (PosRat.double t)))) = _
    rw [liftHomeo_eval_gt_one M h1dt]
    let s := PosRat.subOne (PosRat.double t)
    have hs_gt : B2.fwd PosRat.one < s := PosRat.lt_subOne_double_of_mid_one_lt htlo
    have hB2s : PosRat.one < B2.bwd s := by
      have hm := B2.bwd_strictMono hs_gt; rwa [B2.bwd_fwd] at hm
    have hMs : M.fwd s = B1.bwd (B2.bwd s) := by
      change B1.bwd (u.fwd (B2.bwd s)) = _; rw [huFix _ (PosRat.le_of_lt hB2s)]
    have hMs1 : PosRat.one ≤ M.fwd s := by
      rw [hMs]; exact PosRat.le_of_lt (PosRat.lt_trans hB1i (B1.bwd_strictMono hB2s))
    rw [genX_eval_addNat_one hMs1, hMs, B1.fwd_bwd, B2.fwd_bwd]
  refine ⟨hfix, hgerm, hfix, PosRat.mid (B2.fwd PosRat.one) PosRat.one, (PosRat.lt_mid hB2).2, fun t h1 h2 => ?_⟩
  rw [hgerm t h1 h2]
  exact PosRat.subOne_double_lt_self (PosRat.lt_trans (PosRat.halfOne_lt_mid_one _) h1) h2


theorem theorem_nbDiscardLow_vs_bfDiscard_asymmetry :
    (∀ w : PosHomeo, w.fwd PosRat.one ≤ PosRat.one → RightmostLe w PosHomeo.id →
      (∀ t : PosRat, (PosHomeo.comp genx (nativeBetaBridge w)).fwd t = w.fwd t) ∧
      RightmostLe (PosHomeo.comp genx (nativeBetaBridge w)) PosHomeo.id) ∧
    (∀ t : PosRat, (PosHomeo.comp (iterateHomeo genx 2) (betaFreeBridge genX)).fwd t = genKII.fwd t) ∧
    RightmostLt PosHomeo.id genKII PosRat.one ∧
    ¬ RightmostLe genKII PosHomeo.id := by
  have hnb : ∀ w : PosHomeo, w.fwd PosRat.one ≤ PosRat.one → RightmostLe w PosHomeo.id →
      (∀ t : PosRat, (PosHomeo.comp genx (nativeBetaBridge w)).fwd t = w.fwd t) ∧
      RightmostLe (PosHomeo.comp genx (nativeBetaBridge w)) PosHomeo.id := by
    intro w hw1 hrm
    have heq : ∀ t : PosRat, (PosHomeo.comp genx (nativeBetaBridge w)).fwd t = w.fwd t := by
      intro t; unfold nativeBetaBridge; rw [if_pos hw1]
      change w.fwd (genX.fwd (genx.fwd t)) = w.fwd t; rw [genX_genx]
    refine ⟨heq, ?_⟩
    rcases hrm with hid | ⟨r, hge, a, har, hlt⟩
    · left; intro t; rw [heq, hid]
    · right; refine ⟨r, fun t ht => by rw [heq]; exact hge t ht, a, har, fun t h1 h2 => by rw [heq]; exact hlt t h1 h2⟩
  have hkii_fix : FixesGeOne genKII := by
    intro t ht
    change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))) = t
    rw [genx_eval_ge_one ht, genx_eval_ge_one (PosRat.le_of_lt (PosRat.one_lt_addNat_one t)),
        liftHomeo_eval_addNat_one, genX_eval_addNat_one ht, genX_eval_addNat_one ht]
  have hkii_gt : RightmostLt PosHomeo.id genKII PosRat.one := by
    refine ⟨fun t ht => (hkii_fix t ht).symm, PosRat.halfOne, PosRat.halfOne_lt_one, fun t hht ht1 => ?_⟩
    change t < genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t)))
    have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt hht
    have hdt2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr (PosRat.le_of_lt ht1)
    rw [genx_eval_le_one (PosRat.le_of_lt ht1), genx_eval_ge_one (PosRat.le_of_lt h1dt),
        liftHomeo_eval_addNat_one, genX_eval_le_two hdt2, PosRat.half_double]
    have h1t2 : PosRat.addNat 1 t ≤ PosRat.two := by
      rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt ht1)
    rw [genX_eval_le_two h1t2, ← PosRat.double_lt_double, PosRat.double_half]
    refine Quotient.inductionOn t (fun a ht1 => ?_) ht1
    change decide (1 * a.den ≤ a.num * 1) = false at ht1
    rw [decide_eq_false_iff_not] at ht1
    change decide ((1 * a.den + a.num) * a.den ≤ (2 * a.num) * a.den) = false
    rw [decide_eq_false_iff_not]; intro hle
    have := Nat.le_of_mul_le_mul_right hle a.hden; omega
  exact ⟨hnb, fun _ => rfl, hkii_gt, not_rightmostLe_of_rightmostLt_rev hkii_gt⟩


theorem comp_fixesGeOne {u v : PosHomeo} (hu : FixesGeOne u) (hv : FixesGeOne v) :
    FixesGeOne (PosHomeo.comp u v) := fun t ht => by change v.fwd (u.fwd t) = t; rw [hu t ht, hv t ht]


/-! ============================================================================
    SECTION 4B (SPRINT 61D — ASSAULT 2):
      GAUGE-INVARIANT OPERATIONAL `OpNet` PROOF OF CONJECTURE `(H1)`!
      1. `SpineGauge` (`active g`, `loop lid`, `hoBody aid`, `off`) &
         `H1GaugeRel`: 4-line gauge-conjugated `(H1)` wire relation
         (`H1Ok (ga^-1 · w · gb)`), 100% transitive across `contractSockets4Op_rel`!
      2. Explains WHY intermediate spine wires can temporarily violate raw
         `RightmostLe` (non-trivial gauges `ga, gb != id`, certified by
         `utSpineGtNB` step 11 in Section 5!) while EVERY gauge-neutral loop
         (`ga = gb = id`, e.g., `rootId.p1 -> rootId.p2`) unconditionally obeys `(H1)`!
      3. Step-by-step preservation directly on concrete `stepOpNet (fun _ => nativeBetaBridge)`
         across ALL 9 operational `NB` step classes:
           - `loopBeta` (arbitrary `em.weight`, arbitrary `H1Ok` loop lambda),
           - `lowDiscardBeta` (`w(1) <= 1 ∧ H1Ok w`, `K`-discard),
           - `doubleShiftDiscardBeta` (`w = X`, `lam x. K x I` where BF fails!),
           - `bridgeLoopBeta` (`em = u0 · B0^-1`, `FC` / `nbBridgeTwist`),
           - `doubleBridgeBeta` (`em = B2^-1 · u0 · B1^-1`, `nbDoubleBridge` even for `u0 = genKII`!),
           - `hoAppBeta` (higher-order `λf. f M` applicator, e.g., `FC` step 0!),
           - `varPassBeta` (variable pass-through `(λa. M) x`, e.g., `K x` step 0!),
           - `dupAnn` (both on-spine and off-spine `dup_ann`),
           - `offSpine` (ALL 5 `era` rules and off-spine `beta`)!
      4. Multi-step `runOpSched (fun _ => nativeBetaBridge)` soundness AND direct
         compilation of an INFINITE closed-UTLC family (`NBH1ClosedFamily`: arbitrary
         `I`-chains, `FC`, `lam x. K x I`, and `I`-wrapped compositions!) via
         concrete `translateOpNet`!
    ============================================================================ -/

def PointwiseEq (u v : PosHomeo) : Prop := ∀ t : PosRat, u.fwd t = v.fwd t

def H1Ok (w : PosHomeo) : Prop := FixesGeOne w ∧ RightmostLe w PosHomeo.id

theorem pointwiseEq_refl (u : PosHomeo) : PointwiseEq u u := fun _ => rfl
theorem pointwiseEq_symm {u v : PosHomeo} (h : PointwiseEq u v) : PointwiseEq v u := fun t => (h t).symm
theorem pointwiseEq_trans {u v w : PosHomeo} (h1 : PointwiseEq u v) (h2 : PointwiseEq v w) : PointwiseEq u w :=
  fun t => (h1 t).trans (h2 t)

theorem h1Ok_of_pointwiseEq {u v : PosHomeo} (heq : PointwiseEq u v) (hu : H1Ok u) : H1Ok v := by
  refine ⟨fun t ht => by rw [← heq t]; exact hu.1 t ht, ?_⟩
  rcases hu.2 with hid | ⟨r, hge, a, har, hlt⟩
  · left; intro t; rw [← heq t]; exact hid t
  · right; exact ⟨r, fun t ht => by rw [← heq t]; exact hge t ht, a, har, fun t h1 h2 => by rw [← heq t]; exact hlt t h1 h2⟩

theorem h1Ok_id : H1Ok PosHomeo.id := ⟨fun _ _ => rfl, Or.inl (fun _ => rfl)⟩

theorem h1Ok_comp {u v : PosHomeo} (hu : H1Ok u) (hv : H1Ok v) : H1Ok (PosHomeo.comp u v) :=
  ⟨comp_fixesGeOne hu.1 hv.1, rightmostLe_comp_id hu.2 hv.2⟩

theorem h1Ok_conj (B u : PosHomeo) (hB1 : B.fwd PosRat.one < PosRat.one) (hu : H1Ok u) :
    H1Ok (PosHomeo.conj B u) := by
  have hBi1 : PosRat.one < B.bwd PosRat.one := by
    have hm := B.bwd_strictMono hB1; rwa [B.bwd_fwd] at hm
  refine ⟨fun t ht => ?_, theorem_conj_preserves_rightmostLe_id B u hu.2⟩
  change B.fwd (u.fwd (B.bwd t)) = t
  have h1bt : PosRat.one ≤ B.bwd t := PosRat.le_of_lt (PosRat.lt_of_lt_of_le hBi1 (B.bwd_mono ht))
  rw [hu.1 (B.bwd t) h1bt, B.fwd_bwd]

theorem h1Ok_ne_genKII {w : PosHomeo} (hw : H1Ok w) : ¬ PointwiseEq w genKII := by
  intro heq
  exact theorem_nbDiscardLow_vs_bfDiscard_asymmetry.2.2.2 (h1Ok_of_pointwiseEq heq hw).2

theorem h1Ok_nbBridgeTwist (u0 B : PosHomeo) (hB1 : B.fwd PosRat.one < PosRat.one) (hu0 : H1Ok u0) :
    H1Ok (nbBridgeTwist u0 B) := by
  have h := theorem_nbBridgeTwist_preserves_rightmostLe_id u0 B hB1 hu0.1 hu0.2
  exact ⟨h.1, Or.inr ⟨PosRat.one, h.2⟩⟩

theorem h1Ok_nbDoubleBridge (u0 B1 B2 : PosHomeo)
    (hB1 : B1.fwd PosRat.one < PosRat.one) (hB2 : B2.fwd PosRat.one < PosRat.one) (hu0 : FixesGeOne u0) :
    H1Ok (nbDoubleBridge u0 B1 B2) := by
  have h := theorem_nbDoubleBridge_universal_rightmostLt_id u0 B1 B2 hB1 hB2 hu0
  exact ⟨h.1, Or.inr ⟨PosRat.one, h.2.2⟩⟩

theorem nativeBetaBridge_of_pointwiseEq {u v : PosHomeo} (heq : PointwiseEq u v) :
    PointwiseEq (nativeBetaBridge u) (nativeBetaBridge v) := by
  intro t; unfold nativeBetaBridge
  have h1 : u.fwd PosRat.one = v.fwd PosRat.one := heq PosRat.one
  by_cases hu : u.fwd PosRat.one ≤ PosRat.one
  · have hv : v.fwd PosRat.one ≤ PosRat.one := h1 ▸ hu
    rw [if_pos hu, if_pos hv]
    change u.fwd (genX.fwd t) = v.fwd (genX.fwd t); exact heq (genX.fwd t)
  · have hv : ¬ (v.fwd PosRat.one ≤ PosRat.one) := fun h => hu (h1.symm ▸ h)
    rw [if_neg hu, if_neg hv]
    change genX.fwd ((liftHomeo u).fwd t) = genX.fwd ((liftHomeo v).fwd t)
    apply congrArg genX.fwd
    by_cases ht : t ≤ PosRat.one
    · rw [liftHomeo_eval_le_one u ht, liftHomeo_eval_le_one v ht]
    · have h1t := PosRat.lt_iff_not_le.mpr ht
      rw [liftHomeo_eval_gt_one u h1t, liftHomeo_eval_gt_one v h1t, heq (PosRat.subOne t)]

/-- Gauge assigned to every port endpoint of an `OpNet` during `NB` reduction! -/
inductive SpineGauge where
  | active (g : PosHomeo)      -- active spine port with gauge `g` (root has `g = id`, `shiftIn` has `g = genX`, `brExit B` has `g = B`)
  | loop   (lid : Nat)         -- isolated inner `H1Ok` loop lambda `lid` (`.p1` and `.p2` carry `.loop lid`)
  | hoBody (aid : Nat)         -- body channel of higher-order applicator `λf. f M` (`aIn.2` and `u.2` carry `.hoBody aid`)
  | off                        -- off-spine port (erased args, `L.0`/`A.0` redex wires, dead garbage)

/-- Exact 4-line gauge-conjugated `(H1)` wire relation! -/
def H1GaugeRel : SpineGauge → SpineGauge → PosHomeo → Prop
  | .active ga, .active gb, w => H1Ok (PosHomeo.comp (PosHomeo.comp ga.inv w) gb)
  | .loop l1,   .loop l2,   w => l1 = l2 ∧ H1Ok w
  | .hoBody a1, .hoBody a2, w => a1 = a2 ∧ PointwiseEq w PosHomeo.id
  | .off,       .off,       _ => True
  | _,          _,          _ => False

/-- **10-LINE UNIVERSAL TRANSITIVITY OF `H1GaugeRel`** (powers `contractSockets4Op_rel` cleanly!): -/
theorem h1GaugeRel_trans {ga gm gb : SpineGauge} {w1 w2 : PosHomeo}
    (h1 : H1GaugeRel ga gm w1) (h2 : H1GaugeRel gm gb w2) :
    H1GaugeRel ga gb (PosHomeo.comp w1 w2) := by
  cases gm with
  | active m =>
    cases ga with
    | active a =>
      cases gb with
      | active b =>
        have hcomp := h1Ok_comp h1 h2
        refine h1Ok_of_pointwiseEq (fun t => ?_) hcomp
        change b.fwd (w2.fwd (m.bwd (m.fwd (w1.fwd (a.bwd t))))) = b.fwd (w2.fwd (w1.fwd (a.bwd t)))
        rw [m.bwd_fwd]
      | loop _ | hoBody _ | off => cases h2
    | loop _ | hoBody _ | off => cases h1
  | loop l =>
    cases ga with
    | loop l1 =>
      cases gb with
      | loop l2 => exact ⟨h1.1.trans h2.1, h1Ok_comp h1.2 h2.2⟩
      | active _ | hoBody _ | off => cases h2
    | active _ | hoBody _ | off => cases h1
  | hoBody a =>
    cases ga with
    | hoBody a1 =>
      cases gb with
      | hoBody a2 =>
        exact ⟨h1.1.trans h2.1, fun t => by change w2.fwd (w1.fwd t) = PosHomeo.id.fwd t; rw [h1.2 t]; exact h2.2 t⟩
      | active _ | loop _ | off => cases h2
    | active _ | loop _ | off => cases h1
  | off =>
    cases ga with
    | off =>
      cases gb with
      | off => trivial
      | active _ | loop _ | hoBody _ => cases h2
    | active _ | loop _ | hoBody _ => cases h1



theorem h1GaugeRel_id : ∀ g : SpineGauge, H1GaugeRel g g PosHomeo.id
  | .active a => h1Ok_of_pointwiseEq (fun t => by change t = a.fwd (a.bwd t); rw [a.fwd_bwd]) h1Ok_id
  | .loop _   => ⟨rfl, h1Ok_id⟩
  | .hoBody _ => ⟨rfl, fun _ => rfl⟩
  | .off      => trivial

/-- Operational Gauge-Typed `(H1)` Certificate on a concrete S8S10 `OpNet`! -/
structure NBH1Cert (net : OpNet) (rootId : Nat) where
  gauge   : PortEndpoint → SpineGauge
  rootSrc : gauge (.node rootId .p1) = .active PosHomeo.id
  rootDst : gauge (.node rootId .p2) = .active PosHomeo.id
  wireOk  : ∀ e ∈ net.wires, H1GaugeRel (gauge e.src) (gauge e.dst) e.weight

def HasNBH1Typing (net : OpNet) (rootId : Nat) : Prop := Nonempty (NBH1Cert net rootId)

/-- **SECTION 4B HEADLINE 1 (`theorem_nbH1Typing_implies_loop_H1`)**:
    On ANY concrete `OpNet` carrying `HasNBH1Typing net rootId`, EVERY concrete loop wire
    `e : (.node rootId .p1) → (.node rootId .p2)` in `net.wires` UNCONDITIONALLY satisfies:
      `FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII`! -/
theorem theorem_nbH1Typing_implies_loop_H1 {net : OpNet} {rootId : Nat}
    (hH1 : HasNBH1Typing net rootId) {e : OpWire} (he : e ∈ net.wires)
    (hsrc : e.src = .node rootId .p1) (hdst : e.dst = .node rootId .p2) :
    FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII := by
  rcases hH1 with ⟨C⟩
  have hw := C.wireOk e he
  rw [hsrc, hdst, C.rootSrc, C.rootDst] at hw
  have hok : H1Ok e.weight := h1Ok_of_pointwiseEq (fun _ => rfl) hw
  exact ⟨hok.1, hok.2, h1Ok_ne_genKII hok⟩

def bothGaugeActive : SpineGauge → SpineGauge → Bool
  | .off, _ => false
  | _, .off => false
  | _, _    => true

/-- Exact operational step classification directly on concrete `OpNet` under `nativeBetaBridge`,
    **EXPANDED IN SPRINT 62D TO ALL `14` OPERATIONAL STEP CLASSES** (adding concrete spine-touching
    `dupLam` (`LN`), `dupLoopLam` (`LN` loop-split), `dupLoopAnn` (`PN` split-loop annihilation),
    `dupApp` (`PA`), AND `dupComm` (`PN` multi-`COMM`)!)! -/
inductive ValidNBH1Step (net : OpNet) (rootId : Nat) (C : NBH1Cert net rootId) (uid vid : Nat) : Prop
  -- 1. Loop-`beta` (`u : lam` with `.loop uid` on `u.1, u.2`, `v : app` with `.active g` (`g(1) <= 1`), ARBITRARY `em.weight`!):
  | loopBeta (u v : OpNode) (em : OpWire) (g : PosHomeo) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .app →
      uid ≠ rootId → vid ≠ rootId →
      g.fwd PosRat.one ≤ PosRat.one →
      C.gauge (.node uid .p1) = .loop uid → C.gauge (.node uid .p2) = .loop uid →
      C.gauge (.node vid .p1) = .active g → C.gauge (.node vid .p2) = .active g →
      (∀ ep, ep ≠ .node uid .p1 → ep ≠ .node uid .p2 → C.gauge ep ≠ .loop uid) →
      ValidNBH1Step net rootId C uid vid
  -- 2. Low-Discard `K`-`beta` (`w(1) <= 1 ∧ H1Ok w`, `u.2` has `.active genX`, `v.2` has `.active id`!):
  | lowDiscardBeta (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .app →
      uid ≠ rootId → vid ≠ rootId →
      em.weight.fwd PosRat.one ≤ PosRat.one → H1Ok em.weight →
      C.gauge (.node uid .p1) = .off → C.gauge (.node vid .p1) = .off →
      C.gauge (.node uid .p2) = .active genX → C.gauge (.node vid .p2) = .active PosHomeo.id →
      ValidNBH1Step net rootId C uid vid
  -- 3. Double-Shift Low-Discard `beta` (`w = X`, closing `lam x. K x I` where BF explodes to `genKII`!):
  | doubleShiftDiscardBeta (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .app →
      uid ≠ rootId → vid ≠ rootId →
      PointwiseEq em.weight genX →
      C.gauge (.node uid .p1) = .off → C.gauge (.node vid .p1) = .off →
      C.gauge (.node uid .p2) = .active (iterateHomeo genX 2) → C.gauge (.node vid .p2) = .active PosHomeo.id →
      ValidNBH1Step net rootId C uid vid
  -- 4. Bridge-Loop / `FC` / `nbBridgeTwist` `beta` (`em = u0 · B0^-1`, `B0(1) < 1`, `u.2 = .active genX`, `v.2 = .active B0`!):
  | bridgeLoopBeta (u v : OpNode) (em : OpWire) (u0 B0 : PosHomeo) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .app →
      uid ≠ rootId → vid ≠ rootId →
      B0.fwd PosRat.one < PosRat.one → H1Ok u0 →
      PointwiseEq em.weight (PosHomeo.comp u0 B0.inv) →
      C.gauge (.node uid .p1) = .off → C.gauge (.node vid .p1) = .off →
      C.gauge (.node uid .p2) = .active genX → C.gauge (.node vid .p2) = .active B0 →
      ValidNBH1Step net rootId C uid vid
  -- 5. Double-Nested Bridge `nbDoubleBridge` `beta` (`em = B2^-1 · u0 · B1^-1`, ANY `FixesGeOne u0`, even `u0 = genKII`!):
  | doubleBridgeBeta (u v : OpNode) (em : OpWire) (u0 B1 B2 : PosHomeo) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .app →
      uid ≠ rootId → vid ≠ rootId →
      B1.fwd PosRat.one < PosRat.one → B2.fwd PosRat.one < PosRat.one → FixesGeOne u0 →
      PointwiseEq em.weight (PosHomeo.comp (PosHomeo.comp B2.inv u0) B1.inv) →
      C.gauge (.node uid .p1) = .off → C.gauge (.node vid .p1) = .off →
      C.gauge (.node uid .p2) = .active genX → C.gauge (.node vid .p2) = .active (PosHomeo.comp B1 B2) →
      ValidNBH1Step net rootId C uid vid
  -- 6. Higher-Order Applicator `λf. f M` (`FC` step 0!) `beta`: promotes `.hoBody aid` to `.active (B · g)`!
  | hoAppBeta (u v : OpNode) (em : OpWire) (aid : Nat) (g : PosHomeo) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .app →
      uid ≠ rootId → vid ≠ rootId →
      C.gauge (.node uid .p1) = .off → C.gauge (.node vid .p1) = .off →
      C.gauge (.node uid .p2) = .hoBody aid → C.gauge (.node vid .p2) = .active g →
      C.gauge (.node rootId .p1) ≠ .hoBody aid → C.gauge (.node rootId .p2) ≠ .hoBody aid →
      ValidNBH1Step net rootId C uid vid
  -- 7. Variable-Pass `beta` (`(λa. M) x`, e.g. `K x` step 0 in `lam x. K x I`!):
  | varPassBeta (u v : OpNode) (em : OpWire) (g : PosHomeo) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .app →
      uid ≠ rootId → vid ≠ rootId →
      C.gauge (.node vid .p1) = .active g →
      C.gauge (.node uid .p1) = .active (PosHomeo.comp (nativeBetaBridge em.weight) g) →
      C.gauge (.node uid .p2) = .off → C.gauge (.node vid .p2) = .off →
      ValidNBH1Step net rootId C uid vid
  -- 8. `dup_ann` (BOTH on-spine AND off-spine, including single-active/dead-branch fan annihilation!):
  | dupAnn (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
      em.weight.fwd u.fanPt = v.fanPt →
      uid ≠ rootId → vid ≠ rootId →
      ((C.gauge (.node uid .p1) = C.gauge (.node uid .p0) ∧ C.gauge (.node vid .p1) = C.gauge (.node vid .p0)) ∨
       (C.gauge (.node uid .p1) = .off ∧ C.gauge (.node vid .p1) = .off)) →
      ((C.gauge (.node uid .p2) = C.gauge (.node uid .p0) ∧ C.gauge (.node vid .p2) = C.gauge (.node vid .p0)) ∨
       (C.gauge (.node uid .p2) = .off ∧ C.gauge (.node vid .p2) = .off)) →
      ValidNBH1Step net rootId C uid vid
  -- 9. Off-spine `era` (ALL 5 era rules!) or off-spine `beta`:
  | offSpine (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      uid ≠ rootId → vid ≠ rootId →
      ((u.tag = .posTag .eraPos ∧ (v.tag = .negTag .eraNeg ∨ v.tag = .negTag .app ∨ v.tag = .negTag .dupNeg)) ∨
       ((u.tag = .posTag .lam ∨ u.tag = .posTag .dupPos) ∧ v.tag = .negTag .eraNeg) ∨
       (u.tag = .posTag .lam ∧ v.tag = .negTag .app)) →
      C.gauge (.node uid .p1) = .off → C.gauge (.node uid .p2) = .off →
      C.gauge (.node vid .p1) = .off → C.gauge (.node vid .p2) = .off →
      ValidNBH1Step net rootId C uid vid
  -- 10. **NEW 62D: Spine-Touching `dup_lam` (`LN`)**: `u : lam`, `v : dupNeg`, ARBITRARY `u.1, u.2` gauges & ARBITRARY `w`!
  | dupLam (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .dupNeg →
      uid ≠ rootId → vid ≠ rootId →
      (C.gauge (.node vid .p1) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p1) = .off) →
      (C.gauge (.node vid .p2) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p2) = .off) →
      ValidNBH1Step net rootId C uid vid
  -- 11. **NEW 62D: Loop-Splitting `dup_lam` (`LN`)**: splits `.loop uid` lambda into fresh `.loop l0`, `.loop l1`!
  | dupLoopLam (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .dupNeg →
      uid ≠ rootId → vid ≠ rootId →
      C.gauge (.node uid .p1) = .loop uid → C.gauge (.node uid .p2) = .loop uid →
      (C.gauge (.node vid .p1) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p1) = .off) →
      (C.gauge (.node vid .p2) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p2) = .off) →
      ValidNBH1Step net rootId C uid vid
  -- 12. **NEW 62D: Split-Loop `dup_ann` (`PN`)**: annihilates `fP --(w_loop)--> fN` releasing independent `.loop l0`, `.loop l1`!
  | dupLoopAnn (u v : OpNode) (em : OpWire) (lid l0 l1 : Nat) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
      em.weight.fwd u.fanPt = v.fanPt →
      uid ≠ rootId → vid ≠ rootId →
      C.gauge (.node uid .p0) = .loop lid → C.gauge (.node vid .p0) = .loop lid →
      C.gauge (.node uid .p1) = .loop l0 → C.gauge (.node vid .p1) = .loop l0 →
      C.gauge (.node uid .p2) = .loop l1 → C.gauge (.node vid .p2) = .loop l1 →
      ValidNBH1Step net rootId C uid vid
  -- 13. **NEW 62D: Spine-Touching `dup_app` (`PA`)**: `u : dupPos`, `v : app`, ARBITRARY `v.1, v.2` gauges & ARBITRARY `w`!
  | dupApp (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .dupPos → v.tag = .negTag .app →
      uid ≠ rootId → vid ≠ rootId →
      (C.gauge (.node uid .p1) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p1) = .off) →
      (C.gauge (.node uid .p2) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p2) = .off) →
      ValidNBH1Step net rootId C uid vid
  -- 14. **NEW 62D: Spine-Touching `dup_comm` (`PN` multi-`COMM`!)**: `u : dupPos`, `v : dupNeg`, `w(u.fanPt) ≠ v.fanPt`,
  --     exact slot-aware gauge propagation across ALL 4 cross-wires `(cn_i.p(j+1), cp_j.p(i+1))`!
  | dupComm (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
      em.weight.fwd u.fanPt ≠ v.fanPt →
      uid ≠ rootId → vid ≠ rootId →
      (C.gauge (.node uid .p1) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p1) = .off) →
      (C.gauge (.node uid .p2) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p2) = .off) →
      (C.gauge (.node vid .p1) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p1) = .off) →
      (C.gauge (.node vid .p2) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p2) = .off) →
      ValidNBH1Step net rootId C uid vid

private def updateGauge (gauge : PortEndpoint → SpineGauge) (_uid _vid base : Nat)
    (gS0 gS1 gS2 gS3 : SpineGauge) (gNew0 gNew1 : SpineGauge) : PortEndpoint → SpineGauge
  | .sock 0 => gS0
  | .sock 1 => gS1
  | .sock 2 => gS2
  | .sock 3 => gS3
  | .node id sl =>
    if id = base then gNew0
    else if id = base + 1 then gNew1
    else gauge (.node id sl)
  | ep => gauge ep

private def updateGauge4 (gauge : PortEndpoint → SpineGauge) (_uid _vid base : Nat)
    (gS0 gS1 gS2 gS3 : SpineGauge)
    (g0 g1 g2 g3 : PortSlot → SpineGauge) : PortEndpoint → SpineGauge
  | .sock 0 => gS0
  | .sock 1 => gS1
  | .sock 2 => gS2
  | .sock 3 => gS3
  | .node id sl =>
    if id = base then g0 sl
    else if id = base + 1 then g1 sl
    else if id = base + 2 then g2 sl
    else if id = base + 3 then g3 sl
    else gauge (.node id sl)
  | ep => gauge ep

private theorem updateGauge4_old (gauge : PortEndpoint → SpineGauge) (uid vid base : Nat)
    (gS0 gS1 gS2 gS3 : SpineGauge) (g0 g1 g2 g3 : PortSlot → SpineGauge)
    {id : Nat} (hlt : id < base) (sl : PortSlot) :
    updateGauge4 gauge uid vid base gS0 gS1 gS2 gS3 g0 g1 g2 g3 (.node id sl) = gauge (.node id sl) := by
  unfold updateGauge4
  simp [show id ≠ base by omega, show id ≠ base + 1 by omega, show id ≠ base + 2 by omega, show id ≠ base + 3 by omega]

private theorem updateGauge4_new0 (gauge : PortEndpoint → SpineGauge) (uid vid base : Nat)
    (gS0 gS1 gS2 gS3 : SpineGauge) (g0 g1 g2 g3 : PortSlot → SpineGauge) (sl : PortSlot) :
    updateGauge4 gauge uid vid base gS0 gS1 gS2 gS3 g0 g1 g2 g3 (.node base sl) = g0 sl := by
  unfold updateGauge4; exact if_pos rfl

private theorem updateGauge4_new1 (gauge : PortEndpoint → SpineGauge) (uid vid base : Nat)
    (gS0 gS1 gS2 gS3 : SpineGauge) (g0 g1 g2 g3 : PortSlot → SpineGauge) (sl : PortSlot) :
    updateGauge4 gauge uid vid base gS0 gS1 gS2 gS3 g0 g1 g2 g3 (.node (base + 1) sl) = g1 sl := by
  unfold updateGauge4; dsimp only
  have h0 : base + 1 ≠ base := Nat.ne_of_gt (Nat.lt_succ_self base)
  rw [if_neg h0, if_pos rfl]

private theorem updateGauge4_new2 (gauge : PortEndpoint → SpineGauge) (uid vid base : Nat)
    (gS0 gS1 gS2 gS3 : SpineGauge) (g0 g1 g2 g3 : PortSlot → SpineGauge) (sl : PortSlot) :
    updateGauge4 gauge uid vid base gS0 gS1 gS2 gS3 g0 g1 g2 g3 (.node (base + 2) sl) = g2 sl := by
  unfold updateGauge4; dsimp only
  have h0 : base + 2 ≠ base := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self base) (Nat.lt_succ_self (base + 1)))
  have h1 : base + 2 ≠ base + 1 := Nat.ne_of_gt (Nat.lt_succ_self (base + 1))
  rw [if_neg h0, if_neg h1, if_pos rfl]

private theorem updateGauge4_new3 (gauge : PortEndpoint → SpineGauge) (uid vid base : Nat)
    (gS0 gS1 gS2 gS3 : SpineGauge) (g0 g1 g2 g3 : PortSlot → SpineGauge) (sl : PortSlot) :
    updateGauge4 gauge uid vid base gS0 gS1 gS2 gS3 g0 g1 g2 g3 (.node (base + 3) sl) = g3 sl := by
  unfold updateGauge4; dsimp only
  have h0 : base + 3 ≠ base := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self base) (Nat.lt_succ_self (base + 1))) (Nat.lt_succ_self (base + 2)))
  have h1 : base + 3 ≠ base + 1 := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self (base + 1)) (Nat.lt_succ_self (base + 2)))
  have h2 : base + 3 ≠ base + 2 := Nat.ne_of_gt (Nat.lt_succ_self (base + 2))
  rw [if_neg h0, if_neg h1, if_neg h2, if_pos rfl]

private theorem contractSockets4Op_h1Gauge (ws : List OpWire) (G : PortEndpoint → SpineGauge)
    (hws : ∀ e ∈ ws, H1GaugeRel (G e.src) (G e.dst) e.weight) :
    ∀ e ∈ contractSockets4Op ws, H1GaugeRel (G e.src) (G e.dst) e.weight :=
  contractSockets4Op_rel ws
    (fun a b w => H1GaugeRel (G a) (G b) w)
    (fun _ _ _ _ _ h1 h2 => h1GaugeRel_trans h1 h2) hws

/-- **SECTION 4B HEADLINE 2 (`theorem_stepOpNet_NB_preserves_nbH1Typing`)**:
    DIRECT CONCRETE `OpNet` STEP PRESERVATION OF `HasNBH1Typing` UNDER `nativeBetaBridge`
    ACROSS ALL `14` OPERATIONAL STEP CLASSES — INCLUDING SPINE-TOUCHING `dup_lam` (`LN`),
    `dupLoopLam`, `dupLoopAnn`, `dup_app` (`PA`), AND MULTI-`COMM` `dup_comm` (`PN`)! -/
private theorem nbH1_hDetDefault {net : OpNet} {rootId : Nat} (C : NBH1Cert net rootId) (uid vid : Nat)
    (G : PortEndpoint → SpineGauge) (ep : PortEndpoint)
    (hns : ∀ k, ep ≠ .sock k) (hlt : ∀ id sl, ep = .node id sl → id < net.nextId)
    (hs0 : G (.sock 0) = C.gauge (.node uid .p1)) (hs1 : G (.sock 1) = C.gauge (.node uid .p2))
    (hs2 : G (.sock 2) = C.gauge (.node vid .p1)) (hs3 : G (.sock 3) = C.gauge (.node vid .p2))
    (hold : ∀ id sl, id < net.nextId → G (.node id sl) = C.gauge (.node id sl))
    (hrt : G .root = C.gauge .root) :
    G (detachAux4 uid vid ep) = C.gauge ep := by
  unfold detachAux4
  by_cases h0 : ep == .node uid .p1
  · rw [if_pos h0, beq_iff_eq.mp h0]; exact hs0
  · rw [if_neg h0]
    by_cases h1 : ep == .node uid .p2
    · rw [if_pos h1, beq_iff_eq.mp h1]; exact hs1
    · rw [if_neg h1]
      by_cases h2 : ep == .node vid .p1
      · rw [if_pos h2, beq_iff_eq.mp h2]; exact hs2
      · rw [if_neg h2]
        by_cases h3 : ep == .node vid .p2
        · rw [if_pos h3, beq_iff_eq.mp h3]; exact hs3
        · rw [if_neg h3]
          cases ep with
          | root => exact hrt
          | sock k => exact False.elim (hns k rfl)
          | node id sl => exact hold id sl (hlt id sl rfl)

private theorem nbH1_hFourNodeClose {net : OpNet} {rootId : Nat}
    (hW : OpNetFreshWF net) (hRootLt : rootId < net.nextId) (C : NBH1Cert net rootId) (uid vid : Nat)
    (n0 n1 n2 n3 : OpNode) (wsNew : List OpWire)
    (hn0 : n0.id = net.nextId) (hn1 : n1.id = net.nextId + 1)
    (hn2 : n2.id = net.nextId + 2) (hn3 : n3.id = net.nextId + 3)
    (g0 g1 g2 g3 : PortSlot → SpineGauge)
    (hwsK : ∀ e ∈ wsNew, ∀ k, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k)
    (hwsLt : ∀ e ∈ wsNew, (∀ id sl, e.src = .node id sl → id < net.nextId + 4) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId + 4))
    (hwsRel : ∀ e ∈ wsNew,
      let G := updateGauge4 C.gauge uid vid net.nextId
        (C.gauge (.node uid .p1)) (C.gauge (.node uid .p2)) (C.gauge (.node vid .p1)) (C.gauge (.node vid .p2))
        g0 g1 g2 g3
      H1GaugeRel (G e.src) (G e.dst) e.weight) :
    let net' : OpNet :=
      ⟨n0 :: n1 :: n2 :: n3 :: removeOpNodes uid vid net.nodes,
       contractSockets4Op (wsNew ++ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
       net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩
    OpNetFreshWF net' ∧ rootId < net'.nextId ∧ HasNBH1Typing net' rootId := by
  let G := updateGauge4 C.gauge uid vid net.nextId
    (C.gauge (.node uid .p1)) (C.gauge (.node uid .p2)) (C.gauge (.node vid .p1)) (C.gauge (.node vid .p2))
    g0 g1 g2 g3
  have hbnLt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId := fun nd h => hW.idLt nd (List.mem_filter.mp h).1
  have hGroot : ∀ sl, G (.node rootId sl) = C.gauge (.node rootId sl) := fun sl =>
    updateGauge4_old C.gauge uid vid net.nextId _ _ _ _ g0 g1 g2 g3 hRootLt sl
  refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
          by dsimp only; omega,
          ⟨⟨G, by rw [hGroot .p1, C.rootSrc], by rw [hGroot .p2, C.rootDst],
            contractSockets4Op_h1Gauge _ G ?_⟩⟩⟩
  · intro nd hnd
    rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only; omega
    · have := hbnLt nd h4; dsimp only; omega
  · intro a ha b hb heq
    rcases mem_cons4 ha with rfl | rfl | rfl | rfl | ha4 <;>
    rcases mem_cons4 hb with rfl | rfl | rfl | rfl | hb4 <;>
    first
    | rfl
    | (exfalso; omega)
    | (have := hbnLt b hb4; exfalso; omega)
    | (have := hbnLt a ha4; exfalso; omega)
    | exact hW.nodup a (List.mem_filter.mp ha4).1 b (List.mem_filter.mp hb4).1 heq
  · intro e he k hk
    rcases List.mem_append.mp he with h1 | h2
    · exact hwsK e h1 k hk
    · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
      have hns := hW.noSock e0 (List.mem_filter.mp he0f).1 k
      have haux : ∀ ep, ep ≠ .sock k → detachAux4 uid vid ep ≠ .sock k := by
        intro ep hep; unfold detachAux4
        split; · intro h; cases h; omega
        · split; · intro h; cases h; omega
          · split; · intro h; cases h; omega
            · split; · intro h; cases h; omega
              · exact hep
      exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hwsLt e h1
    · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
      have hlt := hW.wireLt e0 (List.mem_filter.mp he0f).1
      have haux : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) →
          ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId + 4 := by
        intro ep hep id sl hd; unfold detachAux4 at hd
        split at hd; · cases hd
        · split at hd; · cases hd
          · split at hd; · cases hd
            · split at hd; · cases hd
              · have := hep id sl hd; omega
      exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hwsRel e h1
    · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
      have he0 := (List.mem_filter.mp he0f).1
      have hns := hW.noSock e0 he0; have hlt := hW.wireLt e0 he0
      have hold : ∀ id sl, id < net.nextId → G (.node id sl) = C.gauge (.node id sl) := fun id sl hid =>
        updateGauge4_old C.gauge uid vid net.nextId _ _ _ _ g0 g1 g2 g3 hid sl
      dsimp only
      rw [nbH1_hDetDefault C uid vid G e0.src (fun k => (hns k).1) hlt.1 rfl rfl rfl rfl hold rfl,
          nbH1_hDetDefault C uid vid G e0.dst (fun k => (hns k).2) hlt.2 rfl rfl rfl rfl hold rfl]
      exact C.wireOk e0 he0

private theorem nbH1_hBetaNoNodeChange {net : OpNet} {rootId : Nat}
    (hW : OpNetFreshWF net) (hRootLt : rootId < net.nextId) (C : NBH1Cert net rootId) (uid vid : Nat)
    (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app)
    (gS0 gS1 gS2 gS3 : SpineGauge)
    (hbwG : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires),
      let G := updateGauge C.gauge uid vid net.nextId gS0 gS1 gS2 gS3 .off .off
      H1GaugeRel (G e.src) (G e.dst) e.weight)
    (hW1 : H1GaugeRel gS2 gS0 (nativeBetaBridge em.weight).inv)
    (hW2 : H1GaugeRel gS1 gS3 (nativeBetaBridge em.weight)) :
    let net' := (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1
    OpNetFreshWF net' ∧ rootId < net'.nextId ∧ HasNBH1Typing net' rootId := by
  let br := fun (_ : Nat) => nativeBetaBridge
  let B := nativeBetaBridge em.weight
  let G := updateGauge C.gauge uid vid net.nextId gS0 gS1 gS2 gS3 .off .off
  have hnet' : (stepOpNet br net uid vid).1 =
      ⟨removeOpNodes uid vid net.nodes,
       contractSockets4Op (⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ ::
         remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
       net.nextId, net.nextOrigin, net.eventClock + 1⟩ := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  change OpNetFreshWF (stepOpNet br net uid vid).1 ∧ rootId < (stepOpNet br net uid vid).1.nextId ∧ HasNBH1Typing (stepOpNet br net uid vid).1 rootId
  rw [hnet']
  have hbwF : (∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), ∀ k, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) ∧
              (∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires),
                (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId)) := by
    constructor
    · intro e he k hk
      rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
      have hns := hW.noSock e0 (List.mem_filter.mp he0f).1 k
      have haux : ∀ ep, ep ≠ .sock k → detachAux4 uid vid ep ≠ .sock k := by
        intro ep hep; unfold detachAux4
        split; · intro h; cases h; omega
        · split; · intro h; cases h; omega
          · split; · intro h; cases h; omega
            · split; · intro h; cases h; omega
              · exact hep
      exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
      have hlt := hW.wireLt e0 (List.mem_filter.mp he0f).1
      have haux : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) →
          ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId := by
        intro ep hep id sl hd; unfold detachAux4 at hd
        split at hd; · cases hd
        · split at hd; · cases hd
          · split at hd; · cases hd
            · split at hd; · cases hd
              · exact hep id sl hd
      exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩
  have hGroot : ∀ sl, G (.node rootId sl) = C.gauge (.node rootId sl) := by
    intro sl; unfold G updateGauge; dsimp only
    simp only [show rootId ≠ net.nextId by omega, show rootId ≠ net.nextId + 1 by omega, ↓reduceIte]
  refine ⟨⟨fun nd h => hW.idLt nd (List.mem_filter.mp h).1,
           fun a ha b hb => hW.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
           contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
          hRootLt,
          ⟨⟨G, by rw [hGroot .p1, C.rootSrc], by rw [hGroot .p2, C.rootDst],
            contractSockets4Op_h1Gauge _ G ?_⟩⟩⟩
  · intro e he k hk
    rcases List.mem_cons.mp he with rfl | h1
    · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
      · exact hbwF.1 e h2 k hk
  · intro e he
    rcases List.mem_cons.mp he with rfl | h1
    · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · exact hbwF.2 e h2
  · intro e he
    rcases List.mem_cons.mp he with rfl | h1
    · exact hW1
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact hW2
      · exact hbwG e h2

private theorem nbH1_hbwSimple {net : OpNet} {rootId : Nat}
    (hW : OpNetFreshWF net) (C : NBH1Cert net rootId) (uid vid : Nat)
    (gS0 gS1 gS2 gS3 : SpineGauge)
    (hs0 : gS0 = C.gauge (.node uid .p1)) (hs1 : gS1 = C.gauge (.node uid .p2))
    (hs2 : gS2 = C.gauge (.node vid .p1)) (hs3 : gS3 = C.gauge (.node vid .p2)) :
    let G := updateGauge C.gauge uid vid net.nextId gS0 gS1 gS2 gS3 .off .off
    ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires),
      H1GaugeRel (G e.src) (G e.dst) e.weight := by
  intro G e he
  rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
  have he0 := (List.mem_filter.mp he0f).1
  have hns := hW.noSock e0 he0; have hlt := hW.wireLt e0 he0
  have hold : ∀ id sl, id < net.nextId → G (.node id sl) = C.gauge (.node id sl) := by
    intro id sl hid; unfold G updateGauge; dsimp only
    simp only [show id ≠ net.nextId by omega, show id ≠ net.nextId + 1 by omega, ↓reduceIte]
  dsimp only
  rw [nbH1_hDetDefault C uid vid G e0.src (fun k => (hns k).1) hlt.1 hs0 hs1 hs2 hs3 hold rfl,
      nbH1_hDetDefault C uid vid G e0.dst (fun k => (hns k).2) hlt.2 hs0 hs1 hs2 hs3 hold rfl]
  exact C.wireOk e0 he0

private theorem nbH1_case_hoAppBeta {net : OpNet} {rootId : Nat}
    (hW : OpNetFreshWF net) (hRootLt : rootId < net.nextId) (C : NBH1Cert net rootId) (uid vid : Nat)
    (u v : OpNode) (em : OpWire) (aid : Nat) (g : PosHomeo)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app)
    (hu1 : C.gauge (.node uid .p1) = .off) (hv1 : C.gauge (.node vid .p1) = .off)
    (hu2 : C.gauge (.node uid .p2) = .hoBody aid) (hv2 : C.gauge (.node vid .p2) = .active g) :
    let net' := (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1
    OpNetFreshWF net' ∧ rootId < net'.nextId ∧ HasNBH1Typing net' rootId := by
  let br := fun (_ : Nat) => nativeBetaBridge
  let B := nativeBetaBridge em.weight
  let Bg := PosHomeo.comp B g
  let promote : SpineGauge → SpineGauge := fun sg =>
    match sg with
    | .hoBody a => if a = aid then .active Bg else .hoBody a
    | other => other
  let G : PortEndpoint → SpineGauge := fun ep =>
    match ep with
    | .sock 0 => .off
    | .sock 1 => .active Bg
    | .sock 2 => .off
    | .sock 3 => .active g
    | _ => promote (C.gauge ep)
  have hpromRel : ∀ (ga gb : SpineGauge) (w : PosHomeo), H1GaugeRel ga gb w → H1GaugeRel (promote ga) (promote gb) w := by
    intro ga gb w h
    cases ga with
    | active _ => cases gb with | active _ => exact h | loop _ | hoBody _ | off => cases h
    | loop _ => cases gb with | loop _ => exact h | active _ | hoBody _ | off => cases h
    | off => cases gb with | off => trivial | active _ | loop _ | hoBody _ => cases h
    | hoBody a1 =>
      cases gb with
      | hoBody a2 =>
        rcases h with ⟨rfl, hwid⟩; dsimp only [promote]
        by_cases ha : a1 = aid
        · rw [if_pos ha]
          refine h1Ok_of_pointwiseEq (fun t => ?_) h1Ok_id
          change t = Bg.fwd (w.fwd (Bg.bwd t)); rw [hwid]; exact (Bg.fwd_bwd t).symm
        · rw [if_neg ha]; exact ⟨rfl, hwid⟩
      | active _ | loop _ | off => cases h
  have hnet' : (stepOpNet br net uid vid).1 =
      ⟨removeOpNodes uid vid net.nodes,
       contractSockets4Op (⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ ::
         remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
       net.nextId, net.nextOrigin, net.eventClock + 1⟩ := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  rw [hnet']
  have hGdet : ∀ ep, (∀ k, ep ≠ .sock k) → G (detachAux4 uid vid ep) = promote (C.gauge ep) := by
    intro ep hns; unfold detachAux4
    by_cases h0 : ep == .node uid .p1
    · rw [if_pos h0, beq_iff_eq.mp h0, hu1]
    · rw [if_neg h0]
      by_cases h1 : ep == .node uid .p2
      · rw [if_pos h1, beq_iff_eq.mp h1, hu2]; simp [G, promote]
      · rw [if_neg h1]
        by_cases h2 : ep == .node vid .p1
        · rw [if_pos h2, beq_iff_eq.mp h2, hv1]
        · rw [if_neg h2]
          by_cases h3 : ep == .node vid .p2
          · rw [if_pos h3, beq_iff_eq.mp h3, hv2]
          · rw [if_neg h3]; cases ep with
            | root => rfl
            | node _ _ => rfl
            | sock k => exact False.elim (hns k rfl)
  refine ⟨⟨fun nd h => hW.idLt nd (List.mem_filter.mp h).1,
           fun a ha b hb => hW.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
           contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
          hRootLt,
          ⟨⟨G, by dsimp only [G]; rw [C.rootSrc], by dsimp only [G]; rw [C.rootDst],
            contractSockets4Op_h1Gauge _ G ?_⟩⟩⟩
  · intro e he k hk
    rcases List.mem_cons.mp he with rfl | h1
    · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
      · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
        have hns := hW.noSock e0 (List.mem_filter.mp he0f).1 k
        have haux : ∀ ep, ep ≠ .sock k → detachAux4 uid vid ep ≠ .sock k := by
          intro ep hep; unfold detachAux4
          split; · intro h; cases h; omega
          · split; · intro h; cases h; omega
            · split; · intro h; cases h; omega
              · split; · intro h; cases h; omega
                · exact hep
        exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h1
    · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
        have hlt := hW.wireLt e0 (List.mem_filter.mp he0f).1
        have haux : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) →
            ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId := by
          intro ep hep id sl hd; unfold detachAux4 at hd
          split at hd; · cases hd
          · split at hd; · cases hd
            · split at hd; · cases hd
              · split at hd; · cases hd
                · exact hep id sl hd
        exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | h1
    · trivial
    · rcases List.mem_cons.mp h1 with rfl | h2
      · change H1Ok (PosHomeo.comp (PosHomeo.comp Bg.inv B) g)
        refine h1Ok_of_pointwiseEq (fun t => ?_) h1Ok_id
        change t = g.fwd (B.fwd (B.bwd (g.bwd t))); rw [B.fwd_bwd, g.fwd_bwd]
      · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
        have he0 := (List.mem_filter.mp he0f).1; have hns := hW.noSock e0 he0; dsimp only
        rw [hGdet e0.src (fun k => (hns k).1), hGdet e0.dst (fun k => (hns k).2)]
        exact hpromRel _ _ _ (C.wireOk e0 he0)

private theorem nbH1_case_offSpine {net : OpNet} {rootId : Nat}
    (hW : OpNetFreshWF net) (hRootLt : rootId < net.nextId) (C : NBH1Cert net rootId) (uid vid : Nat)
    (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (htag : (u.tag = .posTag .eraPos ∧ (v.tag = .negTag .eraNeg ∨ v.tag = .negTag .app ∨ v.tag = .negTag .dupNeg)) ∨
            ((u.tag = .posTag .lam ∨ u.tag = .posTag .dupPos) ∧ v.tag = .negTag .eraNeg) ∨
            (u.tag = .posTag .lam ∧ v.tag = .negTag .app))
    (hu1 : C.gauge (.node uid .p1) = .off) (hu2 : C.gauge (.node uid .p2) = .off)
    (hv1 : C.gauge (.node vid .p1) = .off) (hv2 : C.gauge (.node vid .p2) = .off) :
    let net' := (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1
    OpNetFreshWF net' ∧ rootId < net'.nextId ∧ HasNBH1Typing net' rootId := by
  let br := fun (_ : Nat) => nativeBetaBridge
  let G := updateGauge C.gauge uid vid net.nextId .off .off .off .off .off .off
  have hbwG := nbH1_hbwSimple hW C uid vid .off .off .off .off hu1.symm hu2.symm hv1.symm hv2.symm
  have hGroot : ∀ sl, G (.node rootId sl) = C.gauge (.node rootId sl) := by
    intro sl; unfold G updateGauge; dsimp only
    simp only [show rootId ≠ net.nextId by omega, show rootId ≠ net.nextId + 1 by omega, ↓reduceIte]
  have hEra2 : ∀ (tg1 tg2 : NodeTag) (sk1 sk2 : PortEndpoint) (w1_dir w2_dir : Bool),
      (∀ k, 4 ≤ k → sk1 ≠ .sock k) → (∀ k, 4 ≤ k → sk2 ≠ .sock k) →
      (∀ id sl, sk1 = .node id sl → id < net.nextId + 2) → (∀ id sl, sk2 = .node id sl → id < net.nextId + 2) →
      G sk1 = .off → G sk2 = .off →
      let e1 := net.nextId; let e2 := net.nextId + 1
      let ns := ⟨e1, tg1, 0, PosHomeo.id, 0, []⟩ :: ⟨e2, tg2, 0, PosHomeo.id, 0, []⟩ :: removeOpNodes uid vid net.nodes
      let nw1 : OpWire := if w1_dir then ⟨sk1, .node e1 .p0, PosHomeo.id⟩ else ⟨.node e1 .p0, sk1, PosHomeo.id⟩
      let nw2 : OpWire := if w2_dir then ⟨sk2, .node e2 .p0, PosHomeo.id⟩ else ⟨.node e2 .p0, sk2, PosHomeo.id⟩
      let ws := nw1 :: nw2 :: remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
      let net' : OpNet := ⟨ns, contractSockets4Op ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩
      OpNetFreshWF net' ∧ rootId < net'.nextId ∧ HasNBH1Typing net' rootId := by
    intro tg1 tg2 sk1 sk2 w1d w2d hs1k hs2k hs1l hs2l hG1 hG2
    have hGnew0 : G (.node net.nextId .p0) = .off := by unfold G updateGauge; exact if_pos rfl
    have hGnew1 : G (.node (net.nextId + 1) .p0) = .off := by
      unfold G updateGauge; dsimp only; rw [if_neg (by omega), if_pos rfl]
    refine ⟨⟨?_, ?_, contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
            by dsimp only; omega,
            ⟨⟨G, by rw [hGroot .p1, C.rootSrc], by rw [hGroot .p2, C.rootDst],
              contractSockets4Op_h1Gauge _ G ?_⟩⟩⟩
    · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h1
      · dsimp only; omega
      · rcases List.mem_cons.mp h1 with rfl | h2
        · dsimp only; omega
        · have := hW.idLt nd (List.mem_filter.mp h2).1; dsimp only; omega
    · intro a ha b hb heq
      rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
      · rfl
      · rcases List.mem_cons.mp hb1 with rfl | hb2
        · dsimp only at heq; exfalso; omega
        · have := hW.idLt b (List.mem_filter.mp hb2).1; dsimp only at heq; exfalso; omega
      · rcases List.mem_cons.mp ha1 with rfl | ha2
        · dsimp only at heq; exfalso; omega
        · have := hW.idLt a (List.mem_filter.mp ha2).1; dsimp only at heq; exfalso; omega
      · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
        · rfl
        · have := hW.idLt b (List.mem_filter.mp hb2).1; dsimp only at heq; exfalso; omega
        · have := hW.idLt a (List.mem_filter.mp ha2).1; dsimp only at heq; exfalso; omega
        · exact hW.nodup a (List.mem_filter.mp ha2).1 b (List.mem_filter.mp hb2).1 heq
    · intro e he k hk
      rcases List.mem_cons.mp he with rfl | h1
      · cases w1d with | false => exact ⟨(fun h => nomatch h), hs1k k hk⟩ | true => exact ⟨hs1k k hk, (fun h => nomatch h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases w2d with | false => exact ⟨(fun h => nomatch h), hs2k k hk⟩ | true => exact ⟨hs2k k hk, (fun h => nomatch h)⟩
        · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
          have hns := hW.noSock e0 (List.mem_filter.mp he0f).1 k
          have haux : ∀ ep, ep ≠ .sock k → detachAux4 uid vid ep ≠ .sock k := by
            intro ep hep; unfold detachAux4
            split; · intro h; cases h; omega
            · split; · intro h; cases h; omega
              · split; · intro h; cases h; omega
                · split; · intro h; cases h; omega
                  · exact hep
          exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | h1
      · cases w1d with | false => exact ⟨fun _ _ h => by cases h; dsimp only; omega, hs1l⟩ | true => exact ⟨hs1l, fun _ _ h => by cases h; dsimp only; omega⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases w2d with | false => exact ⟨fun _ _ h => by cases h; dsimp only; omega, hs2l⟩ | true => exact ⟨hs2l, fun _ _ h => by cases h; dsimp only; omega⟩
        · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
          have hlt := hW.wireLt e0 (List.mem_filter.mp he0f).1
          have haux : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) →
              ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId + 2 := by
            intro ep hep id sl hd; unfold detachAux4 at hd
            split at hd; · cases hd
            · split at hd; · cases hd
              · split at hd; · cases hd
                · split at hd; · cases hd
                  · have := hep id sl hd; omega
          exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | h1
      · cases w1d <;> simp only [Bool.false_eq_true, ↓reduceIte, hGnew0, hG1] <;> trivial
      · rcases List.mem_cons.mp h1 with rfl | h2
        · cases w2d <;> simp only [Bool.false_eq_true, ↓reduceIte, hGnew1, hG2] <;> trivial
        · exact hbwG e h2
  rcases htag with ⟨hut, hvt | hvt | hvt⟩ | ⟨hut | hut, hvt⟩ | ⟨hut, hvt⟩
  · have hnet' : (stepOpNet br net uid vid).1 =
        ⟨removeOpNodes uid vid net.nodes,
         contractSockets4Op (remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
         net.nextId, net.nextOrigin, net.eventClock + 1⟩ := by
      unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
    rw [hnet']
    refine ⟨⟨fun nd h => hW.idLt nd (List.mem_filter.mp h).1,
             fun a ha b hb => hW.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
             contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
            hRootLt, ⟨⟨G, by rw [hGroot .p1, C.rootSrc], by rw [hGroot .p2, C.rootDst], contractSockets4Op_h1Gauge _ G hbwG⟩⟩⟩
    · intro e he k hk; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
      have hns := hW.noSock e0 (List.mem_filter.mp he0f).1 k
      have haux : ∀ ep, ep ≠ .sock k → detachAux4 uid vid ep ≠ .sock k := by
        intro ep hep; unfold detachAux4
        split; · intro h; cases h; omega
        · split; · intro h; cases h; omega
          · split; · intro h; cases h; omega
            · split; · intro h; cases h; omega
              · exact hep
      exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩
    · intro e he; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
      have hlt := hW.wireLt e0 (List.mem_filter.mp he0f).1
      have haux : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) →
          ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId := by
        intro ep hep id sl hd; unfold detachAux4 at hd
        split at hd; · cases hd
        · split at hd; · cases hd
          · split at hd; · cases hd
            · split at hd; · cases hd
              · exact hep id sl hd
      exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩
  · have hnet' : (stepOpNet br net uid vid).1 =
        ⟨⟨net.nextId, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ ::
         ⟨net.nextId + 1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: removeOpNodes uid vid net.nodes,
         contractSockets4Op (⟨.sock 2, .node net.nextId .p0, PosHomeo.id⟩ ::
           ⟨.node (net.nextId + 1) .p0, .sock 3, PosHomeo.id⟩ ::
           remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
         net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩ := by
      unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
    rw [hnet']
    exact hEra2 (.negTag .eraNeg) (.posTag .eraPos) (.sock 2) (.sock 3) true false
      (fun k hk h => by cases h; omega) (fun k hk h => by cases h; omega)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  · have hnet' : (stepOpNet br net uid vid).1 =
        ⟨⟨net.nextId, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ ::
         ⟨net.nextId + 1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: removeOpNodes uid vid net.nodes,
         contractSockets4Op (⟨.node net.nextId .p0, .sock 2, PosHomeo.id⟩ ::
           ⟨.node (net.nextId + 1) .p0, .sock 3, PosHomeo.id⟩ ::
           remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
         net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩ := by
      unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
    rw [hnet']
    exact hEra2 (.posTag .eraPos) (.posTag .eraPos) (.sock 2) (.sock 3) false false
      (fun k hk h => by cases h; omega) (fun k hk h => by cases h; omega)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  · have hnet' : (stepOpNet br net uid vid).1 =
        ⟨⟨net.nextId, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ ::
         ⟨net.nextId + 1, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: removeOpNodes uid vid net.nodes,
         contractSockets4Op (⟨.node net.nextId .p0, .sock 0, PosHomeo.id⟩ ::
           ⟨.sock 1, .node (net.nextId + 1) .p0, PosHomeo.id⟩ ::
           remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
         net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩ := by
      unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
    rw [hnet']
    exact hEra2 (.posTag .eraPos) (.negTag .eraNeg) (.sock 0) (.sock 1) false true
      (fun k hk h => by cases h; omega) (fun k hk h => by cases h; omega)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  · have hnet' : (stepOpNet br net uid vid).1 =
        ⟨⟨net.nextId, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ ::
         ⟨net.nextId + 1, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: removeOpNodes uid vid net.nodes,
         contractSockets4Op (⟨.sock 0, .node net.nextId .p0, PosHomeo.id⟩ ::
           ⟨.sock 1, .node (net.nextId + 1) .p0, PosHomeo.id⟩ ::
           remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
         net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩ := by
      unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
    rw [hnet']
    exact hEra2 (.negTag .eraNeg) (.negTag .eraNeg) (.sock 0) (.sock 1) true true
      (fun k hk h => by cases h; omega) (fun k hk h => by cases h; omega)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) rfl rfl
  · exact nbH1_hBetaNoNodeChange hW hRootLt C uid vid u v em hfu hfv hfm hut hvt .off .off .off .off hbwG trivial trivial

private theorem nbH1_case_dupLam {net : OpNet} {rootId : Nat}
    (hW : OpNetFreshWF net) (hRootLt : rootId < net.nextId) (C : NBH1Cert net rootId) (uid vid : Nat)
    (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .dupNeg)
    (hv1 : C.gauge (.node vid .p1) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p1) = .off)
    (hv2 : C.gauge (.node vid .p2) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p2) = .off) :
    let net' := (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1
    OpNetFreshWF net' ∧ rootId < net'.nextId ∧ HasNBH1Typing net' rootId := by
  let br := fun (_ : Nat) => nativeBetaBridge
  -- **NEW 62D CLASS 10: SPINE-TOUCHING `dup_lam` (`LN`)!**
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hwm : H1GaugeRel (C.gauge (.node uid .p0)) (C.gauge (.node vid .p0)) em.weight := by
    have h := C.wireOk em hem; rwa [hmsrc, hmdst] at h
  let gl0 : PortSlot → SpineGauge := fun sl =>
    match sl with
    | .p0 => match C.gauge (.node vid .p1) with | .off => .off | _ => C.gauge (.node uid .p0)
    | .p1 => C.gauge (.node uid .p1)
    | .p2 => C.gauge (.node uid .p2)
  let gl1 : PortSlot → SpineGauge := fun sl =>
    match sl with
    | .p0 => match C.gauge (.node vid .p2) with | .off => .off | _ => C.gauge (.node uid .p0)
    | .p1 => C.gauge (.node uid .p1)
    | .p2 => C.gauge (.node uid .p2)
  let gfP : PortSlot → SpineGauge := fun _ => C.gauge (.node uid .p1)
  let gfN : PortSlot → SpineGauge := fun _ => C.gauge (.node uid .p2)
  let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
  let wNew := dupLamFan v.fanWire em.weight; let tNew := FanStep.dupLam em.weight :: v.tower
  let wsNew : List OpWire :=
    [⟨.node l0 .p0, .sock 2, em.weight⟩, ⟨.node l1 .p0, .sock 3, em.weight⟩,
     ⟨.node fP .p0, .sock 0, PosHomeo.id⟩, ⟨.sock 1, .node fN .p0, PosHomeo.id⟩,
     ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩, ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩,
     ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩, ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩]
  have hnet' : (stepOpNet br net uid vid).1 =
      ⟨⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
       ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
       ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ ::
       ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ :: removeOpNodes uid vid net.nodes,
       contractSockets4Op (wsNew ++ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
       net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩ := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; rfl
  rw [hnet']
  refine nbH1_hFourNodeClose hW hRootLt C uid vid _ _ _ _ wsNew rfl rfl rfl rfl gl0 gl1 gfP gfN ?_ ?_ ?_
  · intro e he k hk
    simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fun h => by cases h; try omega, fun h => by cases h; try omega⟩
  · intro e he
    simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨(fun _ _ h => by cases h <;> (dsimp only [l0, l1, fP, fN]; omega)),
             (fun _ _ h => by cases h <;> (dsimp only [l0, l1, fP, fN]; omega))⟩
  · intro e he
    have hbrOk : ∀ gv, (gv = C.gauge (.node vid .p0) ∨ gv = .off) →
        H1GaugeRel (match gv with | .off => .off | _ => C.gauge (.node uid .p0)) gv em.weight := by
      intro gv hgv
      rcases hgv with rfl | rfl
      · cases hg : C.gauge (.node vid .p0) with
        | off => trivial
        | active _ | loop _ | hoBody _ => dsimp only; rw [← hg]; exact hwm
      · trivial
    simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [l0]; rw [updateGauge4_new0]; exact hbrOk _ hv1
    · dsimp only [l1]; rw [updateGauge4_new1]; exact hbrOk _ hv2
    · dsimp only [fP]; rw [updateGauge4_new2]; exact h1GaugeRel_id _
    · dsimp only [fN]; rw [updateGauge4_new3]; exact h1GaugeRel_id _
    · dsimp only [l0, fP]; rw [updateGauge4_new0, updateGauge4_new2]; exact h1GaugeRel_id _
    · dsimp only [l1, fP]; rw [updateGauge4_new1, updateGauge4_new2]; exact h1GaugeRel_id _
    · dsimp only [fN, l0]; rw [updateGauge4_new3, updateGauge4_new0]; exact h1GaugeRel_id _
    · dsimp only [fN, l1]; rw [updateGauge4_new3, updateGauge4_new1]; exact h1GaugeRel_id _

private theorem nbH1_case_dupLoopLam {net : OpNet} {rootId : Nat}
    (hW : OpNetFreshWF net) (hRootLt : rootId < net.nextId) (C : NBH1Cert net rootId) (uid vid : Nat)
    (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .dupNeg)
    (hu1 : C.gauge (.node uid .p1) = .loop uid) (hu2 : C.gauge (.node uid .p2) = .loop uid)
    (hv1 : C.gauge (.node vid .p1) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p1) = .off)
    (hv2 : C.gauge (.node vid .p2) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p2) = .off) :
    let net' := (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1
    OpNetFreshWF net' ∧ rootId < net'.nextId ∧ HasNBH1Typing net' rootId := by
  let br := fun (_ : Nat) => nativeBetaBridge
  -- **NEW 62D CLASS 11: LOOP-SPLITTING `dup_lam` (`LN`)!**
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hwm : H1GaugeRel (C.gauge (.node uid .p0)) (C.gauge (.node vid .p0)) em.weight := by
    have h := C.wireOk em hem; rwa [hmsrc, hmdst] at h
  let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
  let gl0 : PortSlot → SpineGauge := fun sl =>
    match sl with
    | .p0 => match C.gauge (.node vid .p1) with | .off => .off | _ => C.gauge (.node uid .p0)
    | .p1 => .loop l0
    | .p2 => .loop l0
  let gl1 : PortSlot → SpineGauge := fun sl =>
    match sl with
    | .p0 => match C.gauge (.node vid .p2) with | .off => .off | _ => C.gauge (.node uid .p0)
    | .p1 => .loop l1
    | .p2 => .loop l1
  let gfP : PortSlot → SpineGauge := fun sl => match sl with | .p0 => .loop uid | .p1 => .loop l0 | .p2 => .loop l1
  let gfN : PortSlot → SpineGauge := fun sl => match sl with | .p0 => .loop uid | .p1 => .loop l0 | .p2 => .loop l1
  let wNew := dupLamFan v.fanWire em.weight; let tNew := FanStep.dupLam em.weight :: v.tower
  let wsNew : List OpWire :=
    [⟨.node l0 .p0, .sock 2, em.weight⟩, ⟨.node l1 .p0, .sock 3, em.weight⟩,
     ⟨.node fP .p0, .sock 0, PosHomeo.id⟩, ⟨.sock 1, .node fN .p0, PosHomeo.id⟩,
     ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩, ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩,
     ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩, ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩]
  have hnet' : (stepOpNet br net uid vid).1 =
      ⟨⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
       ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
       ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ ::
       ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ :: removeOpNodes uid vid net.nodes,
       contractSockets4Op (wsNew ++ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
       net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩ := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; rfl
  rw [hnet']
  refine nbH1_hFourNodeClose hW hRootLt C uid vid _ _ _ _ wsNew rfl rfl rfl rfl gl0 gl1 gfP gfN ?_ ?_ ?_
  · intro e he k hk
    simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fun h => by cases h; try omega, fun h => by cases h; try omega⟩
  · intro e he
    simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨(fun _ _ h => by cases h <;> (dsimp only [l0, l1, fP, fN]; omega)),
             (fun _ _ h => by cases h <;> (dsimp only [l0, l1, fP, fN]; omega))⟩
  · intro e he
    have hbrOk : ∀ gv, (gv = C.gauge (.node vid .p0) ∨ gv = .off) →
        H1GaugeRel (match gv with | .off => .off | _ => C.gauge (.node uid .p0)) gv em.weight := by
      intro gv hgv; rcases hgv with rfl | rfl
      · cases hg : C.gauge (.node vid .p0) with
        | off => trivial
        | active _ | loop _ | hoBody _ => dsimp only; rw [← hg]; exact hwm
      · trivial
    simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [l0]; rw [updateGauge4_new0]; exact hbrOk _ hv1
    · dsimp only [l1]; rw [updateGauge4_new1]; exact hbrOk _ hv2
    · dsimp only [fP]; rw [updateGauge4_new2]; change H1GaugeRel (.loop uid) (C.gauge (.node uid .p1)) PosHomeo.id; rw [hu1]; exact h1GaugeRel_id (.loop uid)
    · dsimp only [fN]; rw [updateGauge4_new3]; change H1GaugeRel (C.gauge (.node uid .p2)) (.loop uid) PosHomeo.id; rw [hu2]; exact h1GaugeRel_id (.loop uid)
    · dsimp only [l0, fP]; rw [updateGauge4_new0, updateGauge4_new2]; exact h1GaugeRel_id (.loop l0)
    · dsimp only [l1, fP]; rw [updateGauge4_new1, updateGauge4_new2]; exact h1GaugeRel_id (.loop l1)
    · dsimp only [fN, l0]; rw [updateGauge4_new3, updateGauge4_new0]; exact h1GaugeRel_id (.loop l0)
    · dsimp only [fN, l1]; rw [updateGauge4_new3, updateGauge4_new1]; exact h1GaugeRel_id (.loop l1)

private theorem nbH1_case_dupApp {net : OpNet} {rootId : Nat}
    (hW : OpNetFreshWF net) (hRootLt : rootId < net.nextId) (C : NBH1Cert net rootId) (uid vid : Nat)
    (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .app)
    (hu1 : C.gauge (.node uid .p1) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p1) = .off)
    (hu2 : C.gauge (.node uid .p2) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p2) = .off) :
    let net' := (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1
    OpNetFreshWF net' ∧ rootId < net'.nextId ∧ HasNBH1Typing net' rootId := by
  let br := fun (_ : Nat) => nativeBetaBridge
  -- **NEW 62D CLASS 13: SPINE-TOUCHING `dup_app` (`PA`)!**
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hwm : H1GaugeRel (C.gauge (.node uid .p0)) (C.gauge (.node vid .p0)) em.weight := by
    have h := C.wireOk em hem; rwa [hmsrc, hmdst] at h
  let ga0 : PortSlot → SpineGauge := fun sl =>
    match sl with
    | .p0 => match C.gauge (.node uid .p1) with | .off => .off | _ => C.gauge (.node vid .p0)
    | .p1 => C.gauge (.node vid .p1)
    | .p2 => C.gauge (.node vid .p2)
  let ga1 : PortSlot → SpineGauge := fun sl =>
    match sl with
    | .p0 => match C.gauge (.node uid .p2) with | .off => .off | _ => C.gauge (.node vid .p0)
    | .p1 => C.gauge (.node vid .p1)
    | .p2 => C.gauge (.node vid .p2)
  let gfN : PortSlot → SpineGauge := fun _ => C.gauge (.node vid .p1)
  let gfP : PortSlot → SpineGauge := fun _ => C.gauge (.node vid .p2)
  let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
  let wNew := PosHomeo.comp u.fanWire em.weight; let tNew := FanStep.dupCommP em.weight :: u.tower
  let wsNew : List OpWire :=
    [⟨.sock 0, .node a0 .p0, em.weight⟩, ⟨.sock 1, .node a1 .p0, em.weight⟩,
     ⟨.sock 2, .node fN .p0, PosHomeo.id⟩, ⟨.node fP .p0, .sock 3, PosHomeo.id⟩,
     ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩, ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩,
     ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩, ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩]
  have hnet' : (stepOpNet br net uid vid).1 =
      ⟨⟨a0, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
       ⟨a1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
       ⟨fN, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ ::
       ⟨fP, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩ :: removeOpNodes uid vid net.nodes,
       contractSockets4Op (wsNew ++ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
       net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩ := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; rfl
  rw [hnet']
  refine nbH1_hFourNodeClose hW hRootLt C uid vid _ _ _ _ wsNew rfl rfl rfl rfl ga0 ga1 gfN gfP ?_ ?_ ?_
  · intro e he k hk
    simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fun h => by cases h; try omega, fun h => by cases h; try omega⟩
  · intro e he
    simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨(fun _ _ h => by cases h <;> (dsimp only [a0, a1, fN, fP]; omega)),
             (fun _ _ h => by cases h <;> (dsimp only [a0, a1, fN, fP]; omega))⟩
  · intro e he
    have hbrOk : ∀ gu, (gu = C.gauge (.node uid .p0) ∨ gu = .off) →
        H1GaugeRel gu (match gu with | .off => .off | _ => C.gauge (.node vid .p0)) em.weight := by
      intro gu hgu; rcases hgu with rfl | rfl
      · cases hg : C.gauge (.node uid .p0) with
        | off => trivial
        | active _ | loop _ | hoBody _ => dsimp only; rw [← hg]; exact hwm
      · trivial
    simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [a0]; rw [updateGauge4_new0]; exact hbrOk _ hu1
    · dsimp only [a1]; rw [updateGauge4_new1]; exact hbrOk _ hu2
    · dsimp only [fN]; rw [updateGauge4_new2]; exact h1GaugeRel_id _
    · dsimp only [fP]; rw [updateGauge4_new3]; exact h1GaugeRel_id _
    · dsimp only [fN, a0]; rw [updateGauge4_new2, updateGauge4_new0]; exact h1GaugeRel_id _
    · dsimp only [fN, a1]; rw [updateGauge4_new2, updateGauge4_new1]; exact h1GaugeRel_id _
    · dsimp only [a0, fP]; rw [updateGauge4_new0, updateGauge4_new3]; exact h1GaugeRel_id _
    · dsimp only [a1, fP]; rw [updateGauge4_new1, updateGauge4_new3]; exact h1GaugeRel_id _

private theorem nbH1_case_dupComm {net : OpNet} {rootId : Nat}
    (hW : OpNetFreshWF net) (hRootLt : rootId < net.nextId) (C : NBH1Cert net rootId) (uid vid : Nat)
    (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hcomm : em.weight.fwd u.fanPt ≠ v.fanPt)
    (_hu1 : C.gauge (.node uid .p1) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p1) = .off)
    (_hu2 : C.gauge (.node uid .p2) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p2) = .off)
    (_hv1 : C.gauge (.node vid .p1) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p1) = .off)
    (_hv2 : C.gauge (.node vid .p2) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p2) = .off) :
    let net' := (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1
    OpNetFreshWF net' ∧ rootId < net'.nextId ∧ HasNBH1Typing net' rootId := by
  let br := fun (_ : Nat) => nativeBetaBridge
  -- **NEW 62D CLASS 14: SPINE-TOUCHING MULTI-`COMM` `dup_comm` (`PN`)!**
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hwm : H1GaugeRel (C.gauge (.node uid .p0)) (C.gauge (.node vid .p0)) em.weight := by
    have h := C.wireOk em hem; rwa [hmsrc, hmdst] at h
  let gu1 := C.gauge (.node uid .p1); let gu2 := C.gauge (.node uid .p2)
  let gv1 := C.gauge (.node vid .p1); let gv2 := C.gauge (.node vid .p2)
  let gcn0 : PortSlot → SpineGauge := fun sl => match sl with
    | .p0 => gu1
    | .p1 => if bothGaugeActive gu1 gv1 then C.gauge (.node uid .p0) else .off
    | .p2 => if bothGaugeActive gu1 gv2 then C.gauge (.node uid .p0) else .off
  let gcn1 : PortSlot → SpineGauge := fun sl => match sl with
    | .p0 => gu2
    | .p1 => if bothGaugeActive gu2 gv1 then C.gauge (.node uid .p0) else .off
    | .p2 => if bothGaugeActive gu2 gv2 then C.gauge (.node uid .p0) else .off
  let gcp0 : PortSlot → SpineGauge := fun sl => match sl with
    | .p0 => gv1
    | .p1 => if bothGaugeActive gu1 gv1 then C.gauge (.node vid .p0) else .off
    | .p2 => if bothGaugeActive gu2 gv1 then C.gauge (.node vid .p0) else .off
  let gcp1 : PortSlot → SpineGauge := fun sl => match sl with
    | .p0 => gv2
    | .p1 => if bothGaugeActive gu1 gv2 then C.gauge (.node vid .p0) else .off
    | .p2 => if bothGaugeActive gu2 gv2 then C.gauge (.node vid .p0) else .off
  let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
  let wN := PosHomeo.comp v.fanWire em.weight.inv; let wP := PosHomeo.comp u.fanWire em.weight
  let tN := FanStep.dupCommN em.weight :: v.tower; let tP := FanStep.dupCommP em.weight :: u.tower
  let wsNew : List OpWire :=
    [⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩, ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩,
     ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩, ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩,
     ⟨.node cn0 .p1, .node cp0 .p1, em.weight⟩, ⟨.node cn0 .p2, .node cp1 .p1, em.weight⟩,
     ⟨.node cn1 .p1, .node cp0 .p2, em.weight⟩, ⟨.node cn1 .p2, .node cp1 .p2, em.weight⟩]
  have hnet' : (stepOpNet br net uid vid).1 =
      ⟨⟨cn0, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ::
       ⟨cn1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ::
       ⟨cp0, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ ::
       ⟨cp1, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ :: removeOpNodes uid vid net.nodes,
       contractSockets4Op (wsNew ++ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
       net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩ := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; rw [if_neg hcomm]; rfl
  rw [hnet']
  refine nbH1_hFourNodeClose hW hRootLt C uid vid _ _ _ _ wsNew rfl rfl rfl rfl gcn0 gcn1 gcp0 gcp1 ?_ ?_ ?_
  · intro e he k hk
    simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fun h => by cases h; try omega, fun h => by cases h; try omega⟩
  · intro e he
    simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨(fun _ _ h => by cases h <;> (dsimp only [cn0, cn1, cp0, cp1]; omega)),
             (fun _ _ h => by cases h <;> (dsimp only [cn0, cn1, cp0, cp1]; omega))⟩
  · intro e he
    have hCross : ∀ (b : Bool),
        H1GaugeRel (if b then C.gauge (.node uid .p0) else .off) (if b then C.gauge (.node vid .p0) else .off) em.weight := by
      intro b; cases b with | false => trivial | true => exact hwm
    simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [cn0]; rw [updateGauge4_new0]; exact h1GaugeRel_id _
    · dsimp only [cn1]; rw [updateGauge4_new1]; exact h1GaugeRel_id _
    · dsimp only [cp0]; rw [updateGauge4_new2]; exact h1GaugeRel_id _
    · dsimp only [cp1]; rw [updateGauge4_new3]; exact h1GaugeRel_id _
    · dsimp only [cn0, cp0]; rw [updateGauge4_new0, updateGauge4_new2]; exact hCross _
    · dsimp only [cn0, cp1]; rw [updateGauge4_new0, updateGauge4_new3]; exact hCross _
    · dsimp only [cn1, cp0]; rw [updateGauge4_new1, updateGauge4_new2]; exact hCross _
    · dsimp only [cn1, cp1]; rw [updateGauge4_new1, updateGauge4_new3]; exact hCross _

theorem theorem_stepOpNet_NB_preserves_nbH1Typing
    {net : OpNet} {rootId : Nat} (hW : OpNetFreshWF net) (hRootLt : rootId < net.nextId)
    (C : NBH1Cert net rootId) (uid vid : Nat) (hStep : ValidNBH1Step net rootId C uid vid) :
    let net' := (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1
    OpNetFreshWF net' ∧ rootId < net'.nextId ∧ HasNBH1Typing net' rootId := by
  let br := fun (_ : Nat) => nativeBetaBridge
  cases hStep with
  | loopBeta u v em g hfu hfv hfm hut hvt hnu hnv hg1 hu1 hu2 hv1 hv2 huniq =>
    let B := nativeBetaBridge em.weight
    have hBg1 : (PosHomeo.comp B g).fwd PosRat.one < PosRat.one := by
      change g.fwd (B.fwd PosRat.one) < PosRat.one
      exact PosRat.lt_of_lt_of_le (g.strictMono (nativeBetaBridge_subOne 0 em.weight)) hg1
    let Bg := PosHomeo.comp B g
    refine nbH1_hBetaNoNodeChange hW hRootLt C uid vid u v em hfu hfv hfm hut hvt (.active Bg) (.active Bg) (.active g) (.active g) ?_ ?_ ?_
    · intro e he
      rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
      have he0 := (List.mem_filter.mp he0f).1
      have hns := hW.noSock e0 he0; have hlt := hW.wireLt e0 he0
      have hw0 := C.wireOk e0 he0
      let G := updateGauge C.gauge uid vid net.nextId (.active Bg) (.active Bg) (.active g) (.active g) .off .off
      have hold : ∀ id sl, id < net.nextId → G (.node id sl) = C.gauge (.node id sl) := by
        intro id sl hid; unfold G updateGauge; dsimp only
        simp only [show id ≠ net.nextId by omega, show id ≠ net.nextId + 1 by omega, ↓reduceIte]
      change H1GaugeRel (G (detachAux4 uid vid e0.src)) (G (detachAux4 uid vid e0.dst)) e0.weight
      by_cases hsu : e0.src = .node uid .p1 ∨ e0.src = .node uid .p2
      · have hgs : C.gauge e0.src = .loop uid := by rcases hsu with h | h <;> rw [h] <;> assumption
        have hgd : C.gauge e0.dst = .loop uid := by
          rw [hgs] at hw0; cases hd : C.gauge e0.dst with
          | loop l => rw [hd] at hw0; rw [hw0.1]
          | active _ | hoBody _ | off => rw [hd] at hw0; cases hw0
        have hdu : e0.dst = .node uid .p1 ∨ e0.dst = .node uid .p2 := by
          by_cases h1 : e0.dst = .node uid .p1
          · exact Or.inl h1
          · by_cases h2 : e0.dst = .node uid .p2
            · exact Or.inr h2
            · exact False.elim (huniq e0.dst h1 h2 hgd)
        have hGep : ∀ ep, ep = .node uid .p1 ∨ ep = .node uid .p2 → G (detachAux4 uid vid ep) = .active Bg := by
          intro ep h; rcases h with rfl | rfl <;> unfold detachAux4 <;> simp [G, updateGauge]
        rw [hGep e0.src hsu, hGep e0.dst hdu]
        rw [hgs, hgd] at hw0
        exact h1Ok_conj Bg e0.weight hBg1 hw0.2
      · have hnotS1 : e0.src ≠ .node uid .p1 := fun h => hsu (Or.inl h)
        have hnotS2 : e0.src ≠ .node uid .p2 := fun h => hsu (Or.inr h)
        have hdu : ¬ (e0.dst = .node uid .p1 ∨ e0.dst = .node uid .p2) := by
          intro hd
          have hgd : C.gauge e0.dst = .loop uid := by rcases hd with h | h <;> rw [h] <;> assumption
          rw [hgd] at hw0
          cases hs : C.gauge e0.src with
          | loop l => rw [hs] at hw0; exact huniq e0.src hnotS1 hnotS2 (hs.trans (congrArg SpineGauge.loop hw0.1))
          | active _ | hoBody _ | off => rw [hs] at hw0; cases hw0
        have hnotD1 : e0.dst ≠ .node uid .p1 := fun h => hdu (Or.inl h)
        have hnotD2 : e0.dst ≠ .node uid .p2 := fun h => hdu (Or.inr h)
        have hGother : ∀ ep, ep ≠ .node uid .p1 → ep ≠ .node uid .p2 →
            (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < net.nextId) →
            G (detachAux4 uid vid ep) = C.gauge ep := by
          intro ep h1 h2 hnsE hltE; unfold detachAux4
          rw [if_neg (by rw [beq_false_of_ne h1]; decide), if_neg (by rw [beq_false_of_ne h2]; decide)]
          by_cases h3 : ep == .node vid .p1
          · rw [if_pos h3, beq_iff_eq.mp h3, hv1]; rfl
          · rw [if_neg h3]
            by_cases h4 : ep == .node vid .p2
            · rw [if_pos h4, beq_iff_eq.mp h4, hv2]; rfl
            · rw [if_neg h4]; cases ep with
              | root => rfl
              | sock k => exact False.elim (hnsE k rfl)
              | node id sl => exact hold id sl (hltE id sl rfl)
        rw [hGother e0.src hnotS1 hnotS2 (fun k => (hns k).1) hlt.1,
            hGother e0.dst hnotD1 hnotD2 (fun k => (hns k).2) hlt.2]
        exact hw0
    · change H1Ok (PosHomeo.comp (PosHomeo.comp g.inv B.inv) Bg)
      refine h1Ok_of_pointwiseEq (fun t => ?_) h1Ok_id
      change t = g.fwd (B.fwd (B.bwd (g.bwd t))); rw [B.fwd_bwd, g.fwd_bwd]
    · change H1Ok (PosHomeo.comp (PosHomeo.comp Bg.inv B) g)
      refine h1Ok_of_pointwiseEq (fun t => ?_) h1Ok_id
      change t = g.fwd (B.fwd (B.bwd (g.bwd t))); rw [B.fwd_bwd, g.fwd_bwd]
  | lowDiscardBeta u v em hfu hfv hfm hut hvt hnu hnv hw1 hwH1 hu1 hv1 hu2 hv2 =>
    refine nbH1_hBetaNoNodeChange hW hRootLt C uid vid u v em hfu hfv hfm hut hvt .off (.active genX) .off (.active PosHomeo.id)
      (nbH1_hbwSimple hW C uid vid .off (.active genX) .off (.active PosHomeo.id) hu1.symm hu2.symm hv1.symm hv2.symm) trivial ?_
    change H1Ok (PosHomeo.comp (PosHomeo.comp genX.inv (nativeBetaBridge em.weight)) PosHomeo.id)
    have h1 := (theorem_nbDiscardLow_vs_bfDiscard_asymmetry.1 em.weight hw1 hwH1.2).1
    refine h1Ok_of_pointwiseEq (fun t => (h1 t).symm) hwH1
  | doubleShiftDiscardBeta u v em hfu hfv hfm hut hvt hnu hnv hwX hu1 hv1 hu2 hv2 =>
    refine nbH1_hBetaNoNodeChange hW hRootLt C uid vid u v em hfu hfv hfm hut hvt .off (.active (iterateHomeo genX 2)) .off (.active PosHomeo.id)
      (nbH1_hbwSimple hW C uid vid .off (.active (iterateHomeo genX 2)) .off (.active PosHomeo.id) hu1.symm hu2.symm hv1.symm hv2.symm) trivial ?_
    have hw1 : em.weight.fwd PosRat.one ≤ PosRat.one := by
      rw [hwX PosRat.one]; change genX.fwd PosRat.one ≤ PosRat.one
      rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]; exact PosRat.halfOne_le_one
    change H1Ok (PosHomeo.comp (PosHomeo.comp (iterateHomeo genX 2).inv (nativeBetaBridge em.weight)) PosHomeo.id)
    refine h1Ok_of_pointwiseEq (fun t => ?_) h1Ok_id
    unfold nativeBetaBridge; rw [if_pos hw1]
    change t = em.weight.fwd (genX.fwd (genx.fwd (genx.fwd t)))
    rw [genX_genx, hwX, genX_genx]
  | bridgeLoopBeta u v em u0 B0 hfu hfv hfm hut hvt hnu hnv hB0 hu0 hweq hu1 hv1 hu2 hv2 =>
    refine nbH1_hBetaNoNodeChange hW hRootLt C uid vid u v em hfu hfv hfm hut hvt .off (.active genX) .off (.active B0)
      (nbH1_hbwSimple hW C uid vid .off (.active genX) .off (.active B0) hu1.symm hu2.symm hv1.symm hv2.symm) trivial ?_
    have hnb := h1Ok_nbBridgeTwist u0 B0 hB0 hu0
    refine h1Ok_of_pointwiseEq (fun t => ?_) hnb
    change B0.fwd ((nativeBetaBridge (PosHomeo.comp u0 B0.inv)).fwd (genx.fwd t)) =
           B0.fwd ((nativeBetaBridge em.weight).fwd (genx.fwd t))
    exact congrArg B0.fwd (pointwiseEq_symm (nativeBetaBridge_of_pointwiseEq hweq) (genx.fwd t))
  | doubleBridgeBeta u v em u0 B1 B2 hfu hfv hfm hut hvt hnu hnv hB1 hB2 hu0 hweq hu1 hv1 hu2 hv2 =>
    refine nbH1_hBetaNoNodeChange hW hRootLt C uid vid u v em hfu hfv hfm hut hvt .off (.active genX) .off (.active (PosHomeo.comp B1 B2))
      (nbH1_hbwSimple hW C uid vid .off (.active genX) .off (.active (PosHomeo.comp B1 B2)) hu1.symm hu2.symm hv1.symm hv2.symm) trivial ?_
    have hnb := h1Ok_nbDoubleBridge u0 B1 B2 hB1 hB2 hu0
    refine h1Ok_of_pointwiseEq (fun t => ?_) hnb
    change B2.fwd (B1.fwd ((nativeBetaBridge (PosHomeo.comp (PosHomeo.comp B2.inv u0) B1.inv)).fwd (genx.fwd t))) =
           B2.fwd (B1.fwd ((nativeBetaBridge em.weight).fwd (genx.fwd t)))
    exact congrArg (fun x => B2.fwd (B1.fwd x)) (pointwiseEq_symm (nativeBetaBridge_of_pointwiseEq hweq) (genx.fwd t))
  | hoAppBeta u v em aid g hfu hfv hfm hut hvt _ _ hu1 hv1 hu2 hv2 _ _ =>
    exact nbH1_case_hoAppBeta hW hRootLt C uid vid u v em aid g hfu hfv hfm hut hvt hu1 hv1 hu2 hv2
  | varPassBeta u v em g hfu hfv hfm hut hvt hnu hnv hv1 hu1 hu2 hv2 =>
    let B := nativeBetaBridge em.weight
    let Bg := PosHomeo.comp B g
    refine nbH1_hBetaNoNodeChange hW hRootLt C uid vid u v em hfu hfv hfm hut hvt (.active Bg) .off (.active g) .off
      (nbH1_hbwSimple hW C uid vid (.active Bg) .off (.active g) .off hu1.symm hu2.symm hv1.symm hv2.symm) ?_ trivial
    change H1Ok (PosHomeo.comp (PosHomeo.comp g.inv B.inv) Bg)
    refine h1Ok_of_pointwiseEq (fun t => ?_) h1Ok_id
    change t = g.fwd (B.fwd (B.bwd (g.bwd t))); rw [B.fwd_bwd, g.fwd_bwd]
  | dupAnn u v em hfu hfv hfm hut hvt hann hnu hnv hbr1 hbr2 =>
    obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
    have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
    have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
    have hwm : H1GaugeRel (C.gauge (.node uid .p0)) (C.gauge (.node vid .p0)) em.weight := by
      have h := C.wireOk em hem; rwa [hmsrc, hmdst] at h
    let G := updateGauge C.gauge uid vid net.nextId
      (C.gauge (.node uid .p1)) (C.gauge (.node uid .p2)) (C.gauge (.node vid .p1)) (C.gauge (.node vid .p2)) .off .off
    have hnet' : (stepOpNet br net uid vid).1 =
        ⟨removeOpNodes uid vid net.nodes,
         contractSockets4Op (⟨.sock 0, .sock 2, em.weight⟩ :: ⟨.sock 1, .sock 3, em.weight⟩ ::
           remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
         net.nextId, net.nextOrigin, net.eventClock + 1⟩ := by
      unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; rw [if_pos hann]
    rw [hnet']
    have hGroot : ∀ sl, G (.node rootId sl) = C.gauge (.node rootId sl) := by
      intro sl; unfold G updateGauge; dsimp only
      simp only [show rootId ≠ net.nextId by omega, show rootId ≠ net.nextId + 1 by omega, ↓reduceIte]
    refine ⟨⟨fun nd h => hW.idLt nd (List.mem_filter.mp h).1,
             fun a ha b hb => hW.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
             contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
            hRootLt,
            ⟨⟨G, by rw [hGroot .p1, C.rootSrc], by rw [hGroot .p2, C.rootDst],
              contractSockets4Op_h1Gauge _ G ?_⟩⟩⟩
    · intro e he k hk
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
        · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
          have hns := hW.noSock e0 (List.mem_filter.mp he0f).1 k
          have haux : ∀ ep, ep ≠ .sock k → detachAux4 uid vid ep ≠ .sock k := by
            intro ep hep; unfold detachAux4
            split; · intro h; cases h; omega
            · split; · intro h; cases h; omega
              · split; · intro h; cases h; omega
                · split; · intro h; cases h; omega
                  · exact hep
          exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
          have hlt := hW.wireLt e0 (List.mem_filter.mp he0f).1
          have haux : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) →
              ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId := by
            intro ep hep id sl hd; unfold detachAux4 at hd
            split at hd; · cases hd
            · split at hd; · cases hd
              · split at hd; · cases hd
                · split at hd; · cases hd
                  · exact hep id sl hd
          exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | h1
      · change H1GaugeRel (C.gauge (.node uid .p1)) (C.gauge (.node vid .p1)) em.weight
        rcases hbr1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        · rw [hu1, hv1]; exact hwm
        · rw [hu1, hv1]; trivial
      · rcases List.mem_cons.mp h1 with rfl | h2
        · change H1GaugeRel (C.gauge (.node uid .p2)) (C.gauge (.node vid .p2)) em.weight
          rcases hbr2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
          · rw [hu2, hv2]; exact hwm
          · rw [hu2, hv2]; trivial
        · exact nbH1_hbwSimple hW C uid vid _ _ _ _ rfl rfl rfl rfl e h2
  | offSpine u v em hfu hfv hfm _ _ htag hu1 hu2 hv1 hv2 =>
    exact nbH1_case_offSpine hW hRootLt C uid vid u v em hfu hfv hfm htag hu1 hu2 hv1 hv2
  | dupLam u v em hfu hfv hfm hut hvt _ _ hv1 hv2 =>
    exact nbH1_case_dupLam hW hRootLt C uid vid u v em hfu hfv hfm hut hvt hv1 hv2
  | dupLoopLam u v em hfu hfv hfm hut hvt _ _ hu1 hu2 hv1 hv2 =>
    exact nbH1_case_dupLoopLam hW hRootLt C uid vid u v em hfu hfv hfm hut hvt hu1 hu2 hv1 hv2
  | dupLoopAnn u v em lid l0 l1 hfu hfv hfm hut hvt hann hnu hnv hu0 hv0 hu1 hv1 hu2 hv2 =>
    -- **NEW 62D CLASS 12: SPLIT-LOOP `dup_ann` (`PN`)!**
    obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
    have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
    have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
    have hwm : H1Ok em.weight := by
      have h := C.wireOk em hem; rw [hmsrc, hmdst, hu0, hv0] at h; exact h.2
    let G := updateGauge C.gauge uid vid net.nextId (.loop l0) (.loop l1) (.loop l0) (.loop l1) .off .off
    have hnet' : (stepOpNet br net uid vid).1 =
        ⟨removeOpNodes uid vid net.nodes,
         contractSockets4Op (⟨.sock 0, .sock 2, em.weight⟩ :: ⟨.sock 1, .sock 3, em.weight⟩ ::
           remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
         net.nextId, net.nextOrigin, net.eventClock + 1⟩ := by
      unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; rw [if_pos hann]
    rw [hnet']
    have hGroot : ∀ sl, G (.node rootId sl) = C.gauge (.node rootId sl) := by
      intro sl; unfold G updateGauge; dsimp only
      simp only [show rootId ≠ net.nextId by omega, show rootId ≠ net.nextId + 1 by omega, ↓reduceIte]
    refine ⟨⟨fun nd h => hW.idLt nd (List.mem_filter.mp h).1,
             fun a ha b hb => hW.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
             contractSockets4Op_noSock _ ?_, contractSockets4Op_wireLt _ _ ?_⟩,
            hRootLt,
            ⟨⟨G, by rw [hGroot .p1, C.rootSrc], by rw [hGroot .p2, C.rootDst],
              contractSockets4Op_h1Gauge _ G ?_⟩⟩⟩
    · intro e he k hk
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun h => by cases h; omega, fun h => by cases h; omega⟩
        · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
          have hns := hW.noSock e0 (List.mem_filter.mp he0f).1 k
          have haux : ∀ ep, ep ≠ .sock k → detachAux4 uid vid ep ≠ .sock k := by
            intro ep hep; unfold detachAux4
            split; · intro h; cases h; omega
            · split; · intro h; cases h; omega
              · split; · intro h; cases h; omega
                · split; · intro h; cases h; omega
                  · exact hep
          exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
          have hlt := hW.wireLt e0 (List.mem_filter.mp he0f).1
          have haux : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) →
              ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId := by
            intro ep hep id sl hd; unfold detachAux4 at hd
            split at hd; · cases hd
            · split at hd; · cases hd
              · split at hd; · cases hd
                · split at hd; · cases hd
                  · exact hep id sl hd
          exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨rfl, hwm⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨rfl, hwm⟩
        · exact nbH1_hbwSimple hW C uid vid (.loop l0) (.loop l1) (.loop l0) (.loop l1) hu1.symm hu2.symm hv1.symm hv2.symm e h2
  | dupApp u v em hfu hfv hfm hut hvt _ _ hu1 hu2 =>
    exact nbH1_case_dupApp hW hRootLt C uid vid u v em hfu hfv hfm hut hvt hu1 hu2
  | dupComm u v em hfu hfv hfm hut hvt hcomm _ _ hu1 hu2 hv1 hv2 =>
    exact nbH1_case_dupComm hW hRootLt C uid vid u v em hfu hfv hfm hut hvt hcomm hu1 hu2 hv1 hv2
/-- Multi-step concrete `OpNet` `NB` trace predicate across ALL `14` operational step classes! -/
def ValidNBH1Trace (rootId : Nat) : OpNet → List (Nat × Nat) → Prop
  | net, [] => HasNBH1Typing net rootId
  | net, (uid, vid) :: rest =>
    ∃ C : NBH1Cert net rootId,
      ValidNBH1Step net rootId C uid vid ∧
      ValidNBH1Trace rootId (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1 rest

/-- **SECTION 4B HEADLINE 3 (`theorem_runOpSched_NB_nbH1Typing_closes_H1`)**:
    FULL MULTI-STEP OPERATIONAL `OpNet` `(H1)` THEOREM (INCLUDING MULTI-`COMM` TRACES!)!
    Running the ACTUAL concrete S8S10 machine `runOpSched (fun _ => nativeBetaBridge)` along ANY
    `ValidNBH1Trace rootId net sched` (mixing `beta`, `era`, `dup_lam`, `dup_app`, `dup_comm`,
    `dup_ann`!) unconditionally enforces Conjecture `(H1)` on EVERY resulting `rootId.p1 → rootId.p2`
    loop wire in `netF.wires`:
      `FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII`! -/
theorem theorem_runOpSched_NB_nbH1Typing_closes_H1
    {net : OpNet} {rootId : Nat} (hW : OpNetFreshWF net) (hRootLt : rootId < net.nextId)
    (sched : List (Nat × Nat)) (hTr : ValidNBH1Trace rootId net sched) :
    let netF := (runOpSched (fun _ => nativeBetaBridge) net sched).1
    OpNetFreshWF netF ∧ HasNBH1Typing netF rootId ∧
    ∀ e ∈ netF.wires, e.src = .node rootId .p1 → e.dst = .node rootId .p2 →
      FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII := by
  induction sched generalizing net with
  | nil =>
    exact ⟨hW, hTr, fun e he hs hd => theorem_nbH1Typing_implies_loop_H1 hTr he hs hd⟩
  | cons p rest ih =>
    rcases p with ⟨uid, vid⟩
    rcases hTr with ⟨C, hstep, hrest⟩
    have h1 := theorem_stepOpNet_NB_preserves_nbH1Typing hW hRootLt C uid vid hstep
    exact ih h1.1 h1.2.1 hrest

/-! ### Part 4C (NEW 62D): Concrete Multi-`COMM` Spine-Touching `OpNet` End-to-End Trace Witness! -/

/-- Concrete active-spine multi-`COMM` `OpNet` (`multiCommSpineNet0`) exercising ALL THREE
    newly machine-proved spine-touching rules in sequence on concrete `runOpSched`:
      - Step 1 `(1, 2)`: spine-touching `dup_comm` (`PN`, `fanPt = 2 ≠ 1`, active spine through `1.0 → 2.0`!);
      - Step 2 `(3, 4)`: spine-touching `dup_app` (`PA`, splitting active spine across `fN, a0, a1, fP`!);
      - Step 3 `(5, 6)`: loop-splitting `dup_lam` (`LN`, duplicating `.loop 5` into `.loop 15`, `.loop 16`!);
      - Step 4 `(17, 18)`: split-loop `dup_ann` (`PN`, releasing independent `.loop 15` and `.loop 16`!)! -/
def multiCommSpineNet0 : OpNet :=
  ⟨[⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩,
    ⟨1, .posTag .dupPos, 1, dupLamFan PosHomeo.id PosHomeo.id, 0, [.dupLam PosHomeo.id]⟩,
    ⟨2, .negTag .dupNeg, 2, PosHomeo.id, 0, []⟩,
    ⟨3, .posTag .dupPos, 3, dupLamFan PosHomeo.id PosHomeo.id, 0, [.dupLam PosHomeo.id]⟩,
    ⟨4, .negTag .app, 0, PosHomeo.id, 0, []⟩,
    ⟨5, .posTag .lam, 0, PosHomeo.id, 0, []⟩,
    ⟨6, .negTag .dupNeg, 4, PosHomeo.id, 0, []⟩],
   [⟨.node 0 .p1, .node 1 .p1, PosHomeo.id⟩,
    ⟨.node 1 .p0, .node 2 .p0, PosHomeo.id⟩,
    ⟨.node 2 .p1, .node 4 .p1, PosHomeo.id⟩,
    ⟨.node 4 .p2, .node 0 .p2, PosHomeo.id⟩,
    ⟨.node 3 .p0, .node 4 .p0, PosHomeo.id⟩,
    ⟨.node 5 .p0, .node 6 .p0, PosHomeo.id⟩,
    ⟨.node 5 .p1, .node 5 .p2, PosHomeo.id⟩,
    ⟨.node 6 .p1, .node 3 .p1, PosHomeo.id⟩,
    ⟨.node 6 .p2, .node 3 .p2, PosHomeo.id⟩],
   7, 5, 0⟩

private def multiCommSpineNet1 : OpNet :=
  ⟨[⟨7, .negTag .dupNeg, 2, PosHomeo.comp PosHomeo.id PosHomeo.id.inv, 0, [.dupCommN PosHomeo.id]⟩,
    ⟨8, .negTag .dupNeg, 2, PosHomeo.comp PosHomeo.id PosHomeo.id.inv, 0, [.dupCommN PosHomeo.id]⟩,
    ⟨9, .posTag .dupPos, 1, PosHomeo.comp (dupLamFan PosHomeo.id PosHomeo.id) PosHomeo.id, 0, [.dupCommP PosHomeo.id, .dupLam PosHomeo.id]⟩,
    ⟨10, .posTag .dupPos, 1, PosHomeo.comp (dupLamFan PosHomeo.id PosHomeo.id) PosHomeo.id, 0, [.dupCommP PosHomeo.id, .dupLam PosHomeo.id]⟩,
    ⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩,
    ⟨3, .posTag .dupPos, 3, dupLamFan PosHomeo.id PosHomeo.id, 0, [.dupLam PosHomeo.id]⟩,
    ⟨4, .negTag .app, 0, PosHomeo.id, 0, []⟩,
    ⟨5, .posTag .lam, 0, PosHomeo.id, 0, []⟩,
    ⟨6, .negTag .dupNeg, 4, PosHomeo.id, 0, []⟩],
   [⟨.node 9 .p0, .node 4 .p1, PosHomeo.comp PosHomeo.id PosHomeo.id⟩,
    ⟨.node 0 .p1, .node 7 .p0, PosHomeo.comp PosHomeo.id PosHomeo.id⟩,
    ⟨.node 7 .p1, .node 9 .p1, PosHomeo.id⟩,
    ⟨.node 7 .p2, .node 10 .p1, PosHomeo.id⟩,
    ⟨.node 8 .p1, .node 9 .p2, PosHomeo.id⟩,
    ⟨.node 8 .p2, .node 10 .p2, PosHomeo.id⟩,
    ⟨.node 4 .p2, .node 0 .p2, PosHomeo.id⟩,
    ⟨.node 3 .p0, .node 4 .p0, PosHomeo.id⟩,
    ⟨.node 5 .p0, .node 6 .p0, PosHomeo.id⟩,
    ⟨.node 5 .p1, .node 5 .p2, PosHomeo.id⟩,
    ⟨.node 6 .p1, .node 3 .p1, PosHomeo.id⟩,
    ⟨.node 6 .p2, .node 3 .p2, PosHomeo.id⟩],
   11, 5, 1⟩

private def multiCommSpineNet2 : OpNet :=
  ⟨[⟨11, .negTag .app, 0, PosHomeo.id, 0, []⟩,
    ⟨12, .negTag .app, 0, PosHomeo.id, 0, []⟩,
    ⟨13, .negTag .dupNeg, 3, PosHomeo.comp (dupLamFan PosHomeo.id PosHomeo.id) PosHomeo.id, 0, [.dupCommP PosHomeo.id, .dupLam PosHomeo.id]⟩,
    ⟨14, .posTag .dupPos, 3, PosHomeo.comp (dupLamFan PosHomeo.id PosHomeo.id) PosHomeo.id, 0, [.dupCommP PosHomeo.id, .dupLam PosHomeo.id]⟩,
    ⟨7, .negTag .dupNeg, 2, PosHomeo.comp PosHomeo.id PosHomeo.id.inv, 0, [.dupCommN PosHomeo.id]⟩,
    ⟨8, .negTag .dupNeg, 2, PosHomeo.comp PosHomeo.id PosHomeo.id.inv, 0, [.dupCommN PosHomeo.id]⟩,
    ⟨9, .posTag .dupPos, 1, PosHomeo.comp (dupLamFan PosHomeo.id PosHomeo.id) PosHomeo.id, 0, [.dupCommP PosHomeo.id, .dupLam PosHomeo.id]⟩,
    ⟨10, .posTag .dupPos, 1, PosHomeo.comp (dupLamFan PosHomeo.id PosHomeo.id) PosHomeo.id, 0, [.dupCommP PosHomeo.id, .dupLam PosHomeo.id]⟩,
    ⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩,
    ⟨5, .posTag .lam, 0, PosHomeo.id, 0, []⟩,
    ⟨6, .negTag .dupNeg, 4, PosHomeo.id, 0, []⟩],
   [⟨.node 14 .p0, .node 0 .p2, PosHomeo.comp PosHomeo.id PosHomeo.id⟩,
    ⟨.node 9 .p0, .node 13 .p0, PosHomeo.comp (PosHomeo.comp PosHomeo.id PosHomeo.id) PosHomeo.id⟩,
    ⟨.node 6 .p2, .node 12 .p0, PosHomeo.comp PosHomeo.id PosHomeo.id⟩,
    ⟨.node 6 .p1, .node 11 .p0, PosHomeo.comp PosHomeo.id PosHomeo.id⟩,
    ⟨.node 13 .p1, .node 11 .p1, PosHomeo.id⟩,
    ⟨.node 13 .p2, .node 12 .p1, PosHomeo.id⟩,
    ⟨.node 11 .p2, .node 14 .p1, PosHomeo.id⟩,
    ⟨.node 12 .p2, .node 14 .p2, PosHomeo.id⟩,
    ⟨.node 0 .p1, .node 7 .p0, PosHomeo.comp PosHomeo.id PosHomeo.id⟩,
    ⟨.node 7 .p1, .node 9 .p1, PosHomeo.id⟩,
    ⟨.node 7 .p2, .node 10 .p1, PosHomeo.id⟩,
    ⟨.node 8 .p1, .node 9 .p2, PosHomeo.id⟩,
    ⟨.node 8 .p2, .node 10 .p2, PosHomeo.id⟩,
    ⟨.node 5 .p0, .node 6 .p0, PosHomeo.id⟩,
    ⟨.node 5 .p1, .node 5 .p2, PosHomeo.id⟩],
   15, 5, 2⟩

private def multiCommSpineNet3 : OpNet :=
  ⟨[⟨15, .posTag .lam, 0, PosHomeo.id, 0, []⟩,
    ⟨16, .posTag .lam, 0, PosHomeo.id, 0, []⟩,
    ⟨17, .posTag .dupPos, 4, dupLamFan PosHomeo.id PosHomeo.id, 0, [.dupLam PosHomeo.id]⟩,
    ⟨18, .negTag .dupNeg, 4, dupLamFan PosHomeo.id PosHomeo.id, 0, [.dupLam PosHomeo.id]⟩,
    ⟨11, .negTag .app, 0, PosHomeo.id, 0, []⟩,
    ⟨12, .negTag .app, 0, PosHomeo.id, 0, []⟩,
    ⟨13, .negTag .dupNeg, 3, PosHomeo.comp (dupLamFan PosHomeo.id PosHomeo.id) PosHomeo.id, 0, [.dupCommP PosHomeo.id, .dupLam PosHomeo.id]⟩,
    ⟨14, .posTag .dupPos, 3, PosHomeo.comp (dupLamFan PosHomeo.id PosHomeo.id) PosHomeo.id, 0, [.dupCommP PosHomeo.id, .dupLam PosHomeo.id]⟩,
    ⟨7, .negTag .dupNeg, 2, PosHomeo.comp PosHomeo.id PosHomeo.id.inv, 0, [.dupCommN PosHomeo.id]⟩,
    ⟨8, .negTag .dupNeg, 2, PosHomeo.comp PosHomeo.id PosHomeo.id.inv, 0, [.dupCommN PosHomeo.id]⟩,
    ⟨9, .posTag .dupPos, 1, PosHomeo.comp (dupLamFan PosHomeo.id PosHomeo.id) PosHomeo.id, 0, [.dupCommP PosHomeo.id, .dupLam PosHomeo.id]⟩,
    ⟨10, .posTag .dupPos, 1, PosHomeo.comp (dupLamFan PosHomeo.id PosHomeo.id) PosHomeo.id, 0, [.dupCommP PosHomeo.id, .dupLam PosHomeo.id]⟩,
    ⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩],
   [⟨.node 16 .p0, .node 12 .p0, PosHomeo.comp PosHomeo.id (PosHomeo.comp PosHomeo.id PosHomeo.id)⟩,
    ⟨.node 15 .p0, .node 11 .p0, PosHomeo.comp PosHomeo.id (PosHomeo.comp PosHomeo.id PosHomeo.id)⟩,
    ⟨.node 17 .p0, .node 18 .p0, PosHomeo.comp (PosHomeo.comp PosHomeo.id PosHomeo.id) PosHomeo.id⟩,
    ⟨.node 15 .p1, .node 17 .p1, PosHomeo.id⟩,
    ⟨.node 16 .p1, .node 17 .p2, PosHomeo.id⟩,
    ⟨.node 18 .p1, .node 15 .p2, PosHomeo.id⟩,
    ⟨.node 18 .p2, .node 16 .p2, PosHomeo.id⟩,
    ⟨.node 14 .p0, .node 0 .p2, PosHomeo.comp PosHomeo.id PosHomeo.id⟩,
    ⟨.node 9 .p0, .node 13 .p0, PosHomeo.comp (PosHomeo.comp PosHomeo.id PosHomeo.id) PosHomeo.id⟩,
    ⟨.node 13 .p1, .node 11 .p1, PosHomeo.id⟩,
    ⟨.node 13 .p2, .node 12 .p1, PosHomeo.id⟩,
    ⟨.node 11 .p2, .node 14 .p1, PosHomeo.id⟩,
    ⟨.node 12 .p2, .node 14 .p2, PosHomeo.id⟩,
    ⟨.node 0 .p1, .node 7 .p0, PosHomeo.comp PosHomeo.id PosHomeo.id⟩,
    ⟨.node 7 .p1, .node 9 .p1, PosHomeo.id⟩,
    ⟨.node 7 .p2, .node 10 .p1, PosHomeo.id⟩,
    ⟨.node 8 .p1, .node 9 .p2, PosHomeo.id⟩,
    ⟨.node 8 .p2, .node 10 .p2, PosHomeo.id⟩],
   19, 5, 3⟩

private theorem runOpSched_cons_snd (br : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) (rest : List (Nat × Nat)) :
    (runOpSched br net ((uid, vid) :: rest)).2 =
      (stepOpNet br net uid vid).2 :: (runOpSched br (stepOpNet br net uid vid).1 rest).2 := rfl

/-- **SECTION 4C HEADLINE (`theorem_multiCommSpineNet0_four_step_NB_H1_certified`)**:
    END-TO-END CONCRETE `OpNet` CERTIFICATION OF A `4`-STEP ACTIVE-SPINE MULTI-`COMM` TRACE
    `[(1, 2), (3, 4), (5, 6), (17, 18)]` (`dup_comm` → `dup_app` → `dupLoopLam` → `dupLoopAnn`)
    RUNNING ON `runOpSched (fun _ => nativeBetaBridge)`!
    Proves `ValidNBH1Trace 0 multiCommSpineNet0 [(1, 2), (3, 4), (5, 6), (17, 18)]`,
    exact `PNKind` telemetry `[some .comm, none, none, some .ann]`, AND `HasNBH1Typing` closure! -/
theorem theorem_multiCommSpineNet0_four_step_NB_H1_certified :
    let res := runOpSched (fun _ => nativeBetaBridge) multiCommSpineNet0 [(1, 2), (3, 4), (5, 6), (17, 18)]
    OpNetFreshWF res.1 ∧ HasNBH1Typing res.1 0 ∧
    res.2 = [some .comm, none, none, some .ann] ∧
    (∀ e ∈ res.1.wires, e.src = .node 0 .p1 → e.dst = .node 0 .p2 →
      FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII) := by
  have hFan2 : (dupLamFan PosHomeo.id PosHomeo.id).fwd PosRat.one = PosRat.two := by
    change (liftHomeo (PosHomeo.comp PosHomeo.id PosHomeo.id.inv)).fwd (genx.fwd PosRat.one) = PosRat.two
    rw [genx_eval_ge_one (PosRat.le_refl PosRat.one), liftHomeo_eval_addNat_one]
    exact PosRat.addNat_one_one
  have hNe21 : (PosHomeo.id).fwd ((dupLamFan PosHomeo.id PosHomeo.id).fwd PosRat.one) ≠ PosHomeo.id.fwd PosRat.one := by
    change (dupLamFan PosHomeo.id PosHomeo.id).fwd PosRat.one ≠ PosRat.one
    rw [hFan2]; exact PosRat.lt_irrefl PosRat.one |> fun hirr h => hirr (h ▸ PosRat.one_lt_two)
  have hW0 : OpNetFreshWF multiCommSpineNet0 :=
    ⟨fun nd h => by
       simp only [multiCommSpineNet0, List.mem_cons, List.not_mem_nil, or_false] at h
       rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
     fun a ha b hb heq => by
       have hf : ∀ nd ∈ multiCommSpineNet0.nodes, findOpNode multiCommSpineNet0.nodes nd.id = some nd := fun nd h => by
         simp only [multiCommSpineNet0, List.mem_cons, List.not_mem_nil, or_false] at h
         rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
       have h1 := hf a ha; have h2 := hf b hb; rw [heq] at h1; rw [h1] at h2; cases h2; rfl,
     fun e he k => by
       simp only [multiCommSpineNet0, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨(fun h => by cases h), (fun h => by cases h)⟩,
     fun e he => by
       simp only [multiCommSpineNet0, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         exact ⟨(fun _ _ h => by cases h; decide), (fun _ _ h => by cases h; decide)⟩⟩
  let g0 : PortEndpoint → SpineGauge := fun ep =>
    match ep with
    | .node 0 .p1 | .node 0 .p2 | .node 1 .p0 | .node 1 .p1 | .node 2 .p0 | .node 2 .p1 | .node 4 .p1 | .node 4 .p2 => .active PosHomeo.id
    | .node 5 .p1 | .node 5 .p2 => .loop 5
    | _ => .off
  let C0 : NBH1Cert multiCommSpineNet0 0 :=
    ⟨g0, rfl, rfl, fun e he => by
      simp only [multiCommSpineNet0, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h1GaugeRel_id _ | trivial⟩
  let br := fun (_ : Nat) => nativeBetaBridge
  -- Step 1 (`dup_comm` on `(1, 2)`): rewrite `stepOpStage1` ONCE (zero 6x `if` duplication!)
  have hStep1 : stepOpNet br multiCommSpineNet0 1 2 = (multiCommSpineNet1, some .comm) := by
    have hfu1 : findOpNode multiCommSpineNet0.nodes 1 = some ⟨1, .posTag .dupPos, 1, dupLamFan PosHomeo.id PosHomeo.id, 0, [.dupLam PosHomeo.id]⟩ := rfl
    have hfv1 : findOpNode multiCommSpineNet0.nodes 2 = some ⟨2, .negTag .dupNeg, 2, PosHomeo.id, 0, []⟩ := rfl
    have hfm1 : multiCommSpineNet0.wires.find? (fun e => e.src == .node 1 .p0 && e.dst == .node 2 .p0) = some ⟨.node 1 .p0, .node 2 .p0, PosHomeo.id⟩ := rfl
    have hSt1 : stepOpStage1 br multiCommSpineNet0 1 2 =
        (⟨⟨7, .negTag .dupNeg, 2, PosHomeo.comp PosHomeo.id PosHomeo.id.inv, 0, [.dupCommN PosHomeo.id]⟩ ::
          ⟨8, .negTag .dupNeg, 2, PosHomeo.comp PosHomeo.id PosHomeo.id.inv, 0, [.dupCommN PosHomeo.id]⟩ ::
          ⟨9, .posTag .dupPos, 1, PosHomeo.comp (dupLamFan PosHomeo.id PosHomeo.id) PosHomeo.id, 0, [.dupCommP PosHomeo.id, .dupLam PosHomeo.id]⟩ ::
          ⟨10, .posTag .dupPos, 1, PosHomeo.comp (dupLamFan PosHomeo.id PosHomeo.id) PosHomeo.id, 0, [.dupCommP PosHomeo.id, .dupLam PosHomeo.id]⟩ ::
          removeOpNodes 1 2 multiCommSpineNet0.nodes,
          ⟨.sock 0, .node 7 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node 8 .p0, PosHomeo.id⟩ ::
          ⟨.node 9 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node 10 .p0, .sock 3, PosHomeo.id⟩ ::
          ⟨.node 7 .p1, .node 9 .p1, PosHomeo.id⟩ :: ⟨.node 7 .p2, .node 10 .p1, PosHomeo.id⟩ ::
          ⟨.node 8 .p1, .node 9 .p2, PosHomeo.id⟩ :: ⟨.node 8 .p2, .node 10 .p2, PosHomeo.id⟩ ::
          remapOpWires (detachAux4 1 2) (removeMainOpWire 1 2 multiCommSpineNet0.wires),
          11, 5, 1⟩, some .comm) := by
      unfold stepOpStage1; rw [hfu1, hfv1, hfm1]; dsimp only [OpNode.fanPt]; rw [if_neg hNe21]; rfl
    unfold stepOpNet; rw [hSt1]; rfl
  -- Step 2 (`dup_app` on `(3, 4)`): pure concrete `rfl`!
  have hStep2 : stepOpNet br multiCommSpineNet1 3 4 = (multiCommSpineNet2, none) := rfl
  -- Step 3 (`dupLoopLam` on `(5, 6)`): pure concrete `rfl`!
  have hStep3 : stepOpNet br multiCommSpineNet2 5 6 = (multiCommSpineNet3, none) := rfl
  -- Step 4 (`dupLoopAnn` on `(17, 18)`): rewrite `stepOpStage1` ONCE!
  have hAnn1718 : (PosHomeo.comp (PosHomeo.comp PosHomeo.id PosHomeo.id) PosHomeo.id).fwd
      ((dupLamFan PosHomeo.id PosHomeo.id).fwd PosRat.one) = (dupLamFan PosHomeo.id PosHomeo.id).fwd PosRat.one := rfl
  have hStep4_pn : (stepOpNet br multiCommSpineNet3 17 18).2 = some .ann := by
    have hfu4 : findOpNode multiCommSpineNet3.nodes 17 =
        some ⟨17, .posTag .dupPos, 4, dupLamFan PosHomeo.id PosHomeo.id, 0, [.dupLam PosHomeo.id]⟩ := rfl
    have hfv4 : findOpNode multiCommSpineNet3.nodes 18 =
        some ⟨18, .negTag .dupNeg, 4, dupLamFan PosHomeo.id PosHomeo.id, 0, [.dupLam PosHomeo.id]⟩ := rfl
    have hfm4 : multiCommSpineNet3.wires.find? (fun e => e.src == .node 17 .p0 && e.dst == .node 18 .p0) =
        some ⟨.node 17 .p0, .node 18 .p0, PosHomeo.comp (PosHomeo.comp PosHomeo.id PosHomeo.id) PosHomeo.id⟩ := rfl
    have hSt4 : (stepOpStage1 br multiCommSpineNet3 17 18).2 = some .ann := by
      unfold stepOpStage1; rw [hfu4, hfv4, hfm4]; dsimp only [OpNode.fanPt]; rw [if_pos hAnn1718]
    unfold stepOpNet; exact hSt4
  let g1 : PortEndpoint → SpineGauge := fun ep =>
    match ep with
    | .node 0 .p1 | .node 0 .p2 | .node 7 .p0 | .node 7 .p1 | .node 9 .p0 | .node 9 .p1 | .node 4 .p1 | .node 4 .p2 => .active PosHomeo.id
    | .node 5 .p1 | .node 5 .p2 => .loop 5
    | _ => .off
  let C1 : NBH1Cert multiCommSpineNet1 0 :=
    ⟨g1, rfl, rfl, fun e he => by
      simp only [multiCommSpineNet1, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h1GaugeRel_id _ | exact h1Ok_id | trivial⟩
  let g2 : PortEndpoint → SpineGauge := fun ep =>
    match ep with
    | .node 0 .p1 | .node 0 .p2 | .node 7 .p0 | .node 7 .p1 | .node 9 .p0 | .node 9 .p1
    | .node 13 .p0 | .node 13 .p1 | .node 13 .p2 | .node 14 .p0 | .node 14 .p1 | .node 14 .p2
    | .node 11 .p1 | .node 11 .p2 | .node 12 .p1 | .node 12 .p2 => .active PosHomeo.id
    | .node 5 .p1 | .node 5 .p2 => .loop 5
    | _ => .off
  let C2 : NBH1Cert multiCommSpineNet2 0 :=
    ⟨g2, rfl, rfl, fun e he => by
      simp only [multiCommSpineNet2, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h1GaugeRel_id _ | exact h1Ok_id | trivial⟩
  let g3 : PortEndpoint → SpineGauge := fun ep =>
    match ep with
    | .node 0 .p1 | .node 0 .p2 | .node 7 .p0 | .node 7 .p1 | .node 9 .p0 | .node 9 .p1
    | .node 13 .p0 | .node 13 .p1 | .node 13 .p2 | .node 14 .p0 | .node 14 .p1 | .node 14 .p2
    | .node 11 .p1 | .node 11 .p2 | .node 12 .p1 | .node 12 .p2 => .active PosHomeo.id
    | .node 17 .p0 | .node 18 .p0 => .loop 5
    | .node 15 .p1 | .node 15 .p2 | .node 17 .p1 | .node 18 .p1 => .loop 15
    | .node 16 .p1 | .node 16 .p2 | .node 17 .p2 | .node 18 .p2 => .loop 16
    | _ => .off
  let C3 : NBH1Cert multiCommSpineNet3 0 :=
    ⟨g3, rfl, rfl, fun e he => by
      simp only [multiCommSpineNet3, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact h1GaugeRel_id _ | exact h1Ok_id | exact ⟨rfl, h1Ok_id⟩ | trivial⟩
  have hS1 : ValidNBH1Step multiCommSpineNet0 0 C0 1 2 :=
    ValidNBH1Step.dupComm _ _ _ rfl rfl rfl rfl rfl hNe21 (by decide) (by decide)
      (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  have hS2 : ValidNBH1Step multiCommSpineNet1 0 C1 3 4 :=
    ValidNBH1Step.dupApp _ _ _ rfl rfl rfl rfl rfl (by decide) (by decide) (Or.inl rfl) (Or.inl rfl)
  have hS3 : ValidNBH1Step multiCommSpineNet2 0 C2 5 6 :=
    ValidNBH1Step.dupLoopLam _ _ _ rfl rfl rfl rfl rfl (by decide) (by decide) rfl rfl (Or.inl rfl) (Or.inl rfl)
  have hS4 : ValidNBH1Step multiCommSpineNet3 0 C3 17 18 :=
    ValidNBH1Step.dupLoopAnn _ _ _ 5 15 16 rfl rfl rfl rfl rfl hAnn1718 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
  have hEq1 : (stepOpNet br multiCommSpineNet0 1 2).1 = multiCommSpineNet1 := congrArg Prod.fst hStep1
  have hEq2 : (stepOpNet br multiCommSpineNet1 3 4).1 = multiCommSpineNet2 := congrArg Prod.fst hStep2
  have hEq3 : (stepOpNet br multiCommSpineNet2 5 6).1 = multiCommSpineNet3 := congrArg Prod.fst hStep3
  have hW1 := theorem_stepOpNet_NB_preserves_nbH1Typing hW0 (by decide) C0 1 2 hS1
  have hW1' : OpNetFreshWF multiCommSpineNet1 ∧ 0 < multiCommSpineNet1.nextId := by
    have h := And.intro hW1.1 hW1.2.1; rwa [hEq1] at h
  have hW2 := theorem_stepOpNet_NB_preserves_nbH1Typing hW1'.1 hW1'.2 C1 3 4 hS2
  have hW2' : OpNetFreshWF multiCommSpineNet2 ∧ 0 < multiCommSpineNet2.nextId := by
    have h := And.intro hW2.1 hW2.2.1; rwa [hEq2] at h
  have hW3 := theorem_stepOpNet_NB_preserves_nbH1Typing hW2'.1 hW2'.2 C2 5 6 hS3
  have hW3' : OpNetFreshWF multiCommSpineNet3 ∧ 0 < multiCommSpineNet3.nextId := by
    have h := And.intro hW3.1 hW3.2.1; rwa [hEq3] at h
  have hW4 := theorem_stepOpNet_NB_preserves_nbH1Typing hW3'.1 hW3'.2 C3 17 18 hS4
  have hTr : ValidNBH1Trace 0 multiCommSpineNet0 [(1, 2), (3, 4), (5, 6), (17, 18)] := by
    refine ⟨C0, hS1, ?_⟩
    rw [hEq1]; refine ⟨C1, hS2, ?_⟩
    rw [hEq2]; refine ⟨C2, hS3, ?_⟩
    rw [hEq3]; exact ⟨C3, hS4, hW4.2.2⟩
  have hClose := theorem_runOpSched_NB_nbH1Typing_closes_H1 hW0 (by decide) [(1, 2), (3, 4), (5, 6), (17, 18)] hTr
  have hPns : (runOpSched br multiCommSpineNet0 [(1, 2), (3, 4), (5, 6), (17, 18)]).2 = [some .comm, none, none, some .ann] := by
    rw [runOpSched_cons_snd, hStep1]; dsimp only
    rw [runOpSched_cons_snd, hStep2]; dsimp only
    rw [runOpSched_cons_snd, hStep3]; dsimp only
    rw [runOpSched_cons_snd, hStep4_pn]; rfl
  exact ⟨hClose.1, hClose.2.1, hPns, hClose.2.2⟩

/-! ### Part 4B.2: Direct Compilation of an INFINITE Closed-UTLC Family + `FC` + `lam x. K x I` via `translateOpNet`! -/

/-- Closed-UTLC `I`-chain + `FC` + `K`-discard family:
      - `ctChainI n`: `λx. I (I (... (I x)))` (`n`-deep linear `I`-chain, arbitrary `n : Nat`!)
      - `ctFC`: `λx. (λf. f I) (λy. x)` (canonical `FC`!)
      - `ctLamKxI`: `λx. ((λa. λb. a) x) I` (`lam x. K x I`, where `BF` gives `genKII` while `NB` gives `id`!) -/
def utChainIBody : Nat → UTLC
  | 0 => .var 0
  | n + 1 => .app (.lam (.var 0)) (utChainIBody n)

theorem utChainIBody_closedAt_one (n : Nat) : (utChainIBody n).ClosedAt 1 := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact ⟨Nat.zero_lt_succ 1, ih⟩

def ctChainI (n : Nat) : ClosedTerm := ⟨.lam (utChainIBody n), utChainIBody_closedAt_one n⟩

def ctFC : ClosedTerm :=
  ⟨.lam (.app (.lam (.app (.var 0) (.lam (.var 0)))) (.lam (.var 1))),
   ⟨⟨Nat.zero_lt_succ 1, Nat.zero_lt_succ 2⟩, Nat.lt_succ_self 1⟩⟩

def ctLamKxI : ClosedTerm :=
  ⟨.lam (.app (.app (.lam (.lam (.var 1))) (.var 0)) (.lam (.var 0))),
   ⟨⟨Nat.lt_succ_of_lt (Nat.lt_succ_self 1), Nat.zero_lt_one⟩, Nat.zero_lt_succ 1⟩⟩

-- Direct inductive compilation of `ctChainI n` (`∀ n : Nat`, infinite family!) into `HasNBH1Typing`:
private theorem compileOpRec_utChainIBody (n : Nat) :
    ∀ (st : OpCompileState) (G : PortEndpoint → SpineGauge),
      (∀ e ∈ st.wires, H1GaugeRel (G e.src) (G e.dst) e.weight) →
      (∀ e ∈ st.wires, (∀ id sl, e.src = .node id sl → id < st.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < st.nextId)) →
      ∃ G' : PortEndpoint → SpineGauge,
        let res := compileOpRec (utChainIBody n) st
        st.nextId ≤ res.2.2.nextId ∧
        (∀ id < st.nextId, ∀ sl, G' (.node id sl) = G (.node id sl)) ∧ G' .root = G .root ∧
        (∀ e ∈ res.2.2.wires, H1GaugeRel (G' e.src) (G' e.dst) e.weight) ∧
        (∀ e ∈ res.2.2.wires, (∀ id sl, e.src = .node id sl → id < res.2.2.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < res.2.2.nextId)) ∧
        match res.1 with
        | .var k => k = 0 ∧ res.2.1 = []
        | .port ep =>
          (∀ id sl, ep = .node id sl → id < res.2.2.nextId) ∧
          G' ep = .active PosHomeo.id ∧
          ∃ epVar : PortEndpoint,
            res.2.1 = [(0, epVar, 0)] ∧
            (∀ id sl, epVar = .node id sl → id < res.2.2.nextId) ∧
            G' epVar = .active PosHomeo.id := by
  induction n with
  | zero =>
    intro st G hG hLt
    exact ⟨G, Nat.le_refl _, fun _ _ _ => rfl, rfl, hG, hLt, rfl, rfl⟩
  | succ m ih =>
    intro st G hG hLt
    -- `utChainIBody (m + 1) = .app (.lam (.var 0)) (utChainIBody m)`
    dsimp only [utChainIBody, compileOpRec, OpCompileState.addNode, OpCompileState.addWire, wireVarUsesOp]
    -- Node `aid := st.nextId` is `.app`, node `lid := st.nextId + 1` is `.lam` (the `I` node)!
    let aid := st.nextId
    let lid := st.nextId + 1
    let stAfterI : OpCompileState :=
      ⟨⟨lid, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨aid, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: st.nodes,
       ⟨.node lid .p1, .node lid .p2, iterateHomeo genx 0⟩ :: st.wires,
       lid + 1, st.nextOrigin⟩
    have hstA : wireVarUsesOp (.node (st.nextId + 1) .p1)
        (List.filterMap (fun e : Nat × PortEndpoint × Nat => if e.1 = 0 then some (e.2.1, e.2.2) else none)
          [(0, .node (st.nextId + 1) .p2, 0)])
        ⟨⟨st.nextId + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
         ⟨st.nextId, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: st.nodes,
         st.wires, st.nextId + 1 + 1,
         if 0 = 0 then (if 0 = 0 then st.nextOrigin else max st.nextOrigin (0 + 1))
         else max (if 0 = 0 then st.nextOrigin else max st.nextOrigin (0 + 1)) (0 + 1)⟩ = stAfterI := rfl
    rw [hstA]
    let G1 : PortEndpoint → SpineGauge := fun ep =>
      match ep with
      | .node id sl =>
        if id = aid then
          match sl with | .p0 => .off | .p1 => .active PosHomeo.id | .p2 => .active PosHomeo.id
        else if id = lid then
          match sl with | .p0 => .off | .p1 => .loop lid | .p2 => .loop lid
        else G (.node id sl)
      | _ => G ep
    have hG1old : ∀ id < st.nextId, ∀ sl, G1 (.node id sl) = G (.node id sl) := by
      intro id hid sl; dsimp only [G1]
      have h0 : id ≠ aid := by omega
      have h1 : id ≠ lid := by omega
      simp only [h0, h1, ↓reduceIte]
    have hG1w : ∀ e ∈ stAfterI.wires, H1GaugeRel (G1 e.src) (G1 e.dst) e.weight := by
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · dsimp only [G1]
        have hne : lid ≠ aid := by omega
        simp only [hne, ↓reduceIte]
        exact ⟨rfl, h1Ok_id⟩
      · have hlt0 := hLt e hrest
        have heq : ∀ ep, (∀ id sl, ep = .node id sl → id < st.nextId) → G1 ep = G ep := by
          intro ep hep; cases ep with
          | root => rfl
          | sock _ => rfl
          | node id sl => exact hG1old id (hep id sl rfl) sl
        rw [heq e.src hlt0.1, heq e.dst hlt0.2]; exact hG e hrest
    have hG1lt : ∀ e ∈ stAfterI.wires,
        (∀ id sl, e.src = .node id sl → id < stAfterI.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < stAfterI.nextId) := by
      intro e he
      rcases List.mem_cons.mp he with rfl | hrest
      · exact ⟨fun _ _ h => by cases h; dsimp only [stAfterI]; omega, fun _ _ h => by cases h; dsimp only [stAfterI]; omega⟩
      · have hlt0 := hLt e hrest
        exact ⟨fun id sl h => by have := hlt0.1 id sl h; dsimp only [stAfterI]; omega,
               fun id sl h => by have := hlt0.2 id sl h; dsimp only [stAfterI]; omega⟩
    rcases ih stAfterI G1 hG1w hG1lt with ⟨G2, hle2, hold2, hrt2, hG2w, hG2lt, hres2⟩
    have haid_lt : aid < (compileOpRec (utChainIBody m) stAfterI).2.2.nextId :=
      Nat.lt_of_lt_of_le (by dsimp only [stAfterI]; omega) hle2
    have hlid_lt : lid < (compileOpRec (utChainIBody m) stAfterI).2.2.nextId :=
      Nat.lt_of_lt_of_le (by dsimp only [stAfterI]; omega) hle2
    have hG2_aid : ∀ sl, G2 (.node aid sl) = G1 (.node aid sl) := fun sl =>
      hold2 aid (by dsimp only [stAfterI]; omega) sl
    have hG2_lid : ∀ sl, G2 (.node lid sl) = G1 (.node lid sl) := fun sl =>
      hold2 lid (by dsimp only [stAfterI]; omega) sl
    have hne_la : lid ≠ aid := by omega
    cases hbp : (compileOpRec (utChainIBody m) stAfterI).1 with
    | var k =>
      rw [hbp] at hres2; rcases hres2 with ⟨rfl, henv⟩
      refine ⟨G2, Nat.le_trans (by dsimp only [stAfterI]; omega) hle2,
              fun id hid sl => (hold2 id (by dsimp only [stAfterI]; omega) sl).trans (hG1old id hid sl),
              hrt2, ?_, ?_, fun _ _ h => by cases h; exact haid_lt,
              by rw [hG2_aid .p2]; simp [G1],
              .node aid .p1, by rw [henv]; rfl,
              fun _ _ h => by cases h; exact haid_lt,
              by rw [hG2_aid .p1]; simp [G1]⟩
      · intro e he; rcases List.mem_cons.mp he with rfl | hr
        · rw [hG2_lid .p0, hG2_aid .p0]; simp only [G1, hne_la, ↓reduceIte]; trivial
        · exact hG2w e hr
      · intro e he; rcases List.mem_cons.mp he with rfl | hr
        · exact ⟨fun _ _ h => by cases h; exact hlid_lt, fun _ _ h => by cases h; exact haid_lt⟩
        · exact hG2lt e hr
    | port ep =>
      rw [hbp] at hres2; rcases hres2 with ⟨hepLt, hepG, epVar, henv, hvarLt, hvarG⟩
      refine ⟨G2, Nat.le_trans (by dsimp only [stAfterI]; omega) hle2,
              fun id hid sl => (hold2 id (by dsimp only [stAfterI]; omega) sl).trans (hG1old id hid sl),
              hrt2, ?_, ?_, fun _ _ h => by cases h; exact haid_lt,
              by rw [hG2_aid .p2]; simp [G1],
              epVar, by rw [henv]; rfl, hvarLt, hvarG⟩
      · intro e he; rcases List.mem_cons.mp he with rfl | h1
        · rw [hepG, hG2_aid .p1]; simp only [G1, ↓reduceIte]; exact h1Ok_id
        · rcases List.mem_cons.mp h1 with rfl | hr
          · rw [hG2_lid .p0, hG2_aid .p0]; simp only [G1, hne_la, ↓reduceIte]; trivial
          · exact hG2w e hr
      · intro e he; rcases List.mem_cons.mp he with rfl | h1
        · exact ⟨hepLt, fun _ _ h => by cases h; exact haid_lt⟩
        · rcases List.mem_cons.mp h1 with rfl | hr
          · exact ⟨fun _ _ h => by cases h; exact hlid_lt, fun _ _ h => by cases h; exact haid_lt⟩
          · exact hG2lt e hr

/-- **SECTION 4B HEADLINE 4 (`theorem_translateOpNet_ctChainI_has_nbH1Typing`)**:
    FOR EVERY `n : Nat` (INFINITE FAMILY OF CLOSED UTLC TERMS `ctChainI n` = `λx. I^n x`!),
    compiling via concrete `translateOpNet (ctChainI n)` produces a concrete `OpNet` satisfying
    `OpNetFreshWF ∧ HasNBH1Typing (translateOpNet (ctChainI n)) 0`!
    Combined with `theorem_runOpSched_NB_nbH1Typing_closes_H1`, ANY multi-step concrete `OpNet`
    `NB` reduction of `ctChainI n` is MACHINE-PROVED to obey Conjecture `(H1)`! -/
theorem theorem_translateOpNet_ctChainI_has_nbH1Typing (n : Nat) :
    let net := translateOpNet (ctChainI n)
    OpNetFreshWF net ∧ 0 < net.nextId ∧ HasNBH1Typing net 0 := by
  have hWF := (theorem_translateOpNet_fullHalfBarrierInv (ctChainI n)).1
  let st1 : OpCompileState := ⟨[⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩], [], 1, 1⟩
  let G0 : PortEndpoint → SpineGauge := fun ep =>
    match ep with
    | .node 0 .p1 => .active PosHomeo.id
    | .node 0 .p2 => .active PosHomeo.id
    | _ => .off
  rcases compileOpRec_utChainIBody n st1 G0 (fun _ h => nomatch h) (fun _ h => nomatch h) with
    ⟨G', hle, hold, hrt, hGw, _, hres⟩
  have h0lt : 0 < (compileOpRec (utChainIBody n) st1).2.2.nextId := Nat.lt_of_lt_of_le (by decide) hle
  have hG'01 : G' (.node 0 .p1) = .active PosHomeo.id := hold 0 (by decide) .p1
  have hG'02 : G' (.node 0 .p2) = .active PosHomeo.id := hold 0 (by decide) .p2
  have hG'00 : G' (.node 0 .p0) = .off := hold 0 (by decide) .p0
  have hG'root : G' .root = .off := hrt
  have hst1 : (OpCompileState.addNode ⟨[], [], 0, 1⟩ (.posTag .lam) 0).1 = st1 := rfl
  have hst1_id : (OpCompileState.addNode ⟨[], [], 0, 1⟩ (.posTag .lam) 0).2 = 0 := rfl
  refine ⟨hWF, ?_, ?_⟩
  · unfold translateOpNet ctChainI compileOpRec
    dsimp only; rw [hst1, hst1_id]
    cases hbp : (compileOpRec (utChainIBody n) st1).1 with
    | var k =>
      rw [hbp] at hres; rcases hres with ⟨rfl, henv⟩
      simp only [henv, List.filterMap, ↓reduceIte, wireVarUsesOp, OpCompileState.addWire]; exact h0lt
    | port ep =>
      rw [hbp] at hres; rcases hres with ⟨_, _, epVar, henv, _, _⟩
      simp only [henv, List.filterMap, ↓reduceIte, wireVarUsesOp, OpCompileState.addWire]; exact h0lt
  · unfold translateOpNet ctChainI compileOpRec
    dsimp only; rw [hst1, hst1_id]
    cases hbp : (compileOpRec (utChainIBody n) st1).1 with
    | var k =>
      rw [hbp] at hres; rcases hres with ⟨rfl, henv⟩
      simp only [henv, List.filterMap, ↓reduceIte, wireVarUsesOp, OpCompileState.addWire]
      refine ⟨⟨G', hG'01, hG'02, fun e he => ?_⟩⟩
      rcases List.mem_cons.mp he with rfl | h1
      · rw [hG'00, hG'root]; trivial
      · rcases List.mem_cons.mp h1 with rfl | h2
        · rw [hG'01, hG'02]; exact h1Ok_id
        · exact hGw e h2
    | port ep =>
      rw [hbp] at hres; rcases hres with ⟨_, hepG, epVar, henv, _, hvarG⟩
      simp only [henv, List.filterMap, ↓reduceIte, wireVarUsesOp, OpCompileState.addWire]
      refine ⟨⟨G', hG'01, hG'02, fun e he => ?_⟩⟩
      rcases List.mem_cons.mp he with rfl | h1
      · rw [hG'00, hG'root]; trivial
      · rcases List.mem_cons.mp h1 with rfl | h2
        · rw [hG'01, hvarG]; exact h1Ok_id
        · rcases List.mem_cons.mp h2 with rfl | h3
          · rw [hepG, hG'02]; exact h1Ok_id
          · exact hGw e h3

/-- **SECTION 4B HEADLINE 5 (`theorem_translateOpNet_ctFC_and_ctLamKxI_has_nbH1Typing`)**:
    DIRECT CONCRETE `translateOpNet` COMPILATION OF BOTH:
      1. `ctFC = λx. (λf. f I) (λy. x)` (higher-order `FC` applicator!), AND
      2. `ctLamKxI = λx. ((λa. λb. a) x) I` (`NB` returns `id`, while `BF` explodes to `genKII`!)
    into `OpNetFreshWF ∧ 0 < net.nextId ∧ HasNBH1Typing net 0`! -/
theorem theorem_translateOpNet_ctFC_and_ctLamKxI_has_nbH1Typing :
    (let net := translateOpNet ctFC
     OpNetFreshWF net ∧ 0 < net.nextId ∧ HasNBH1Typing net 0) ∧
    (let net := translateOpNet ctLamKxI
     OpNetFreshWF net ∧ 0 < net.nextId ∧ HasNBH1Typing net 0) := by
  have hWF_fc := (theorem_translateOpNet_fullHalfBarrierInv ctFC).1
  have hWF_kxi := (theorem_translateOpNet_fullHalfBarrierInv ctLamKxI).1
  constructor
  · have hFCw : (translateOpNet ctFC).wires =
        [⟨.node 0 .p0, .root, PosHomeo.id⟩,
         ⟨.node 0 .p1, .node 5 .p2, iterateHomeo genx 1⟩,
         ⟨.node 1 .p2, .node 0 .p2, PosHomeo.id⟩,
         ⟨.node 5 .p0, .node 1 .p1, PosHomeo.id⟩,
         ⟨.node 2 .p0, .node 1 .p0, PosHomeo.id⟩,
         ⟨.node 5 .p1, .node 6 .p0, PosHomeo.id⟩,
         ⟨.node 2 .p1, .node 3 .p0, iterateHomeo genx 0⟩,
         ⟨.node 3 .p2, .node 2 .p2, PosHomeo.id⟩,
         ⟨.node 4 .p0, .node 3 .p1, PosHomeo.id⟩,
         ⟨.node 4 .p1, .node 4 .p2, iterateHomeo genx 0⟩] := rfl
    refine ⟨hWF_fc, by decide, ⟨⟨fun ep =>
      match ep with
      | .node 0 .p1 => .active PosHomeo.id
      | .node 0 .p2 => .active PosHomeo.id
      | .node 1 .p2 => .active PosHomeo.id
      | .node 5 .p2 => .active genX
      | .node 2 .p2 => .hoBody 3
      | .node 3 .p2 => .hoBody 3
      | .node 4 .p1 => .loop 4
      | .node 4 .p2 => .loop 4
      | _ => .off, rfl, rfl, fun e he => ?_⟩⟩⟩
    rw [hFCw] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · change H1Ok (PosHomeo.comp (PosHomeo.comp PosHomeo.id.inv (iterateHomeo genx 1)) genX)
      refine h1Ok_of_pointwiseEq (fun t => ?_) h1Ok_id
      change t = genX.fwd (genx.fwd t); rw [genX_genx]
    · exact h1Ok_id
    · trivial
    · trivial
    · trivial
    · trivial
    · exact ⟨rfl, fun _ => rfl⟩
    · trivial
    · exact ⟨rfl, h1Ok_id⟩
  · have hKxIw : (translateOpNet ctLamKxI).wires =
        [⟨.node 0 .p0, .root, PosHomeo.id⟩,
         ⟨.node 0 .p1, .node 2 .p1, iterateHomeo genx 0⟩,
         ⟨.node 1 .p2, .node 0 .p2, PosHomeo.id⟩,
         ⟨.node 6 .p0, .node 1 .p1, PosHomeo.id⟩,
         ⟨.node 2 .p2, .node 1 .p0, PosHomeo.id⟩,
         ⟨.node 6 .p1, .node 6 .p2, iterateHomeo genx 0⟩,
         ⟨.node 3 .p0, .node 2 .p0, PosHomeo.id⟩,
         ⟨.node 3 .p1, .node 4 .p2, iterateHomeo genx 1⟩,
         ⟨.node 4 .p0, .node 3 .p2, PosHomeo.id⟩,
         ⟨.node 4 .p1, .node 5 .p0, PosHomeo.id⟩] := rfl
    refine ⟨hWF_kxi, by decide, ⟨⟨fun ep =>
      match ep with
      | .node 0 .p1 => .active PosHomeo.id
      | .node 0 .p2 => .active PosHomeo.id
      | .node 1 .p2 => .active PosHomeo.id
      | .node 2 .p1 => .active PosHomeo.id
      | .node 3 .p1 => .active genX
      | .node 4 .p2 => .active (iterateHomeo genX 2)
      | .node 6 .p1 => .loop 6
      | .node 6 .p2 => .loop 6
      | _ => .off, rfl, rfl, fun e he => ?_⟩⟩⟩
    rw [hKxIw] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact h1Ok_id
    · exact h1Ok_id
    · trivial
    · trivial
    · exact ⟨rfl, h1Ok_id⟩
    · trivial
    · change H1Ok (PosHomeo.comp (PosHomeo.comp genX.inv (iterateHomeo genx 1)) (iterateHomeo genX 2))
      refine h1Ok_of_pointwiseEq (fun t => ?_) h1Ok_id
      change t = genX.fwd (genX.fwd (genx.fwd (genx.fwd t)))
      rw [genX_genx, genX_genx]
    · trivial
    · trivial

/-! ============================================================================
    SECTION 5 (SPRINT 62D): Pure-Kernel Zero-Postulate (`{}`!) `S8Net` Witnesses
      1. `utD_DI = D (D I)` (`ast = 12`, `10` steps, NB & BF):
         - Step `3` (`low_dl0_at_A2` beta `L10-A3`): `w = x`, dyadic cut `B(1) = 1/2`,
           `T(1) = B(1 + w⁻¹(1)) = 1`, placing `T(0, 1] = (1/2, 1] ⊂ (0, 1]`
           strictly disjoint from `LowB ⊆ (0, 1/2]`;
         - Step `4` (right after `low_dl0_at_A2` beta): live `P` fan `(paId, 1, 1, 3/2, 1)`;
         - Step `10` Normal Form (`todo = []`, `COMM = 0`): `id` in BOTH NB and BF!
      2. `utC2_D_KXI = C2 D (λx. K x I)` (`ast = 22`, `21` steps, **`COMM = 1`**, NB & BF):
         - NB NF (`COMM = 1`, `todo = []`): root `id`, loop `(1/16, 1/4, 1/2, 1) ↦ (1/16, 1/4, 1/2, 1)`
           (`id`, OBEYS `(H1)`!);
         - BF NF (`COMM = 1`, `todo = []`): root `(1/64, 1/4, 1/2, 1)`, loop
           `(1/16, 1/4, 1/2, 1) ↦ (1/8, 1/2, 3/4, 1)` (`genKII`, REFUTES `(H1)`!)!
      3. `utC3_D_I = C3 D I` (`ast = 17`, `26` steps, **`COMM = 2`**, NB):
         - NB NF (`COMM = 2`, `todo = []`): root `id`, loop `(1/16, 1/4, 1/2, 1) ↦ (1/16, 1/4, 1/2, 1)`
           (`id`, OBEYS `(H1)` across `COMM = 2`!)!
    ============================================================================ -/

/-- **SECTION 5 WITNESS 1 (`theorem_kernel_cert_utD_DI_lowDl0AtA2_subIntv`)** (`{}` POSTULATES!):
    PURE-KERNEL ZERO-POSTULATE `low_dl0_at_A2` SUB-INTERVAL CERTIFICATION OF `utD_DI = D (D I)` (`ast = 12`):
      - Step `3`: live `low_dl0_at_A2` beta `(10, 3)` has `w = paXInv`, dyadic cut `B(1) = 1/2`,
        and `T(1) = B(1 + w⁻¹(1)) = 1`, placing `T(0, 1] = (1/2, 1] ⊂ (0, 1]` strictly disjoint from `(0, 1/2]`;
      - Step `4`: post-`beta` `P` fan carries `(paId, 1, 1, 3/2, 1)`;
      - Step `10` NF (`todo = []`, `COMM = 0`): closes cleanly to `id` in BOTH `NB` and `BF`! -/
theorem theorem_kernel_cert_utD_DI_lowDl0AtA2_subIntv :
    utD_DI.isClosed = true ∧ utD_DI.astSize = 12 ∧
    s8RunBothBeta34NF utD_DI 6 =
      (some (some (10, 3, paXInv, Dyad.half, Dyad.one),
             [(paId, Dyad.one, Dyad.one, ⟨3, 1⟩, Dyad.one)],
             some (true, 0,
                   (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
                   (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one))),
       some (some (10, 3, paXInv, Dyad.half, Dyad.one),
             [(paId, Dyad.one, Dyad.one, ⟨3, 1⟩, Dyad.one)],
             some (true, 0,
                   (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
                   (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one)))) :=
  ⟨rfl, rfl, Prod.ext utD_DI_nb_cert utD_DI_bf_cert⟩

/-- **SECTION 5 WITNESS 2 (`theorem_kernel_cert_utC2_D_KXI_comm1_H1_vs_BF`)** (`{}` POSTULATES!):
    PURE-KERNEL ZERO-POSTULATE MULTI-`COMM` (`COMM = 1`, `21` STEPS) `(H1)` CERTIFICATION ON `utC2_D_KXI = C2 D (λx. K x I)` (`ast = 22`):
      - **NB** NF (`todo = []`, `COMM = 1`, root = `id`): loop maps
        `(1/16, 1/4, 1/2, 1) ↦ (1/16, 1/4, 1/2, 1)` (`id`, OBEYS `(H1)`!);
      - **BF** NF (`todo = []`, `COMM = 1`): loop maps
        `(1/16, 1/4, 1/2, 1) ↦ (1/8, 1/2, 3/4, 1)` (`genKII`, REFUTES `(H1)`!)! -/
theorem theorem_kernel_cert_utC2_D_KXI_comm1_H1_vs_BF :
    utC2_D_KXI.isClosed = true ∧ utC2_D_KXI.astSize = 22 ∧
    s8RunBothSingleL utC2_D_KXI 21 (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) =
      (some (true, 1,
             (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
             (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one)),
       some (true, 1,
             (⟨1, 6⟩, Dyad.quarter, Dyad.half, Dyad.one),
             (Dyad.eighth, Dyad.half, ⟨3, 2⟩, Dyad.one))) :=
  ⟨rfl, rfl, Prod.ext utC2_D_KXI_nb_cert utC2_D_KXI_bf_cert⟩

/-- **SECTION 5 WITNESS 3 (	heorem_kernel_cert_utC3_D_I_comm2_NB_H1)** ({} POSTULATES!):
    PURE-KERNEL ZERO-POSTULATE COMM = 2 (26 STEPS) (H1) CERTIFICATION ON utC3_D_I = C3 D I (st = 17):
      - **NB** NF (	odo = [], COMM = 2, root = id): loop maps
        (1/16, 1/4, 1/2, 1) ↦ (1/16, 1/4, 1/2, 1) (id, OBEYS (H1) across COMM = 2!)! -/
theorem theorem_kernel_cert_utC3_D_I_comm2_NB_H1 :
    utC3_D_I.isClosed = true ∧ utC3_D_I.astSize = 17 ∧
    s8RunNBSingleL utC3_D_I 26 (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) =
      some (true, 2,
            (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
            (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one)) :=
  ⟨rfl, rfl, utC3_D_I_nb_cert⟩


/-! ============================================================================
    SECTION 6: Track 62D Grand Master Capstone (100% ZERO CHOICE POSTULATE!)
    ============================================================================ -/

/-- **TRACK 62D GRAND MASTER CAPSTONE (`track62d_subintv_slackctx_and_multicomm_h1_opnet_master`)**:
    100% ZERO CHOICE POSTULATE (`propext` + `Quot.sound` only; `{}` on ALL THREE Section 5 kernel certs!).
    Bundles ALL Sprint 62D machine-proved closures across Assaults 1 & 2:
      1. **ASSAULT 1 — DYADIC SUB-INTERVAL `HasSubIntvSlackCtx` CLOSING `obsNet3_lowCtxBeta` (`low_dl0_at_A2`)**:
         - Universal `subIntvBetaMap` laws for BOTH `betaFreeBridge` and `nativeBetaBridge`;
         - Soundness: `HasSubIntvSlackCtx + SubIntvBarrierSafe` ⇒ `FanIntervalDisjoint ∧ HalfBarrierScreened ∧ 1 ≤ d_sep_stack ≤ dupLamCount`;
         - `translateOpNet ct` establishes `HasSubIntvSlackCtx + SubIntvBarrierSafe` for ALL closed UTLC terms;
         - ALL `8/9` `NonBeta` rules unconditionally preserve `HasSubIntvSlackCtx`;
         - `LowDl0AtA2Beta` preserves `HasSubIntvSlackCtx + SubIntvBarrierSafe` across `low_dl0_at_A2` non-linear `beta`;
         - Concrete closure of BOTH `obsNet3_lowCtxBeta` AND `obsNet3_lowCtxBeta_nonLinear` under BOTH `BF` and `NB`
           with disjoint `(0, 1/2]` vs `(1/2, 1] ⊂ (0, 1]`!
      2. **ASSAULT 2 — MULTI-`COMM` GAUGE-INVARIANT OPERATIONAL `(H1)` (`HasNBH1Typing` ACROSS ALL `14` CLASSES)**:
         - `theorem_stepOpNet_NB_preserves_nbH1Typing` & `theorem_runOpSched_NB_nbH1Typing_closes_H1`
           expanded from `61D`'s `9` classes to `14` classes, adding concrete spine-touching
           `dupLam` (`LN`), `dupLoopLam`, `dupLoopAnn`, `dupApp` (`PA`), AND multi-`COMM` `dupComm` (`PN`);
         - Concrete 4-step active-spine multi-`COMM` `OpNet` trace `multiCommSpineNet0`
           (`dup_comm` → `dup_app` → `dupLoopLam` → `dupLoopAnn`) certified end-to-end;
         - Infinite closed-UTLC `translateOpNet` family (`ctChainI n`, `ctFC`, `ctLamKxI`) preserved!
      3. **THREE PURE-KERNEL ZERO-POSTULATE (`{}`!) `S8Net` WITNESSES**:
         - `utD_DI = D (D I)` (`ast = 12`, `10` steps, Step 3 `low_dl0_at_A2` `(1/2, 1] ⊂ (0, 1]` + NF `id`);
         - `utC2_D_KXI = C2 D (λx. K x I)` (`ast = 22`, `21` steps, `COMM = 1`, NB `id` `(H1)` vs BF `genKII` `¬ (H1)`);
         - `utC3_D_I = C3 D I` (`ast = 17`, `26` steps, `COMM = 2`, NB `id` `(H1)`)! -/
theorem track62d_subintv_slackctx_and_multicomm_h1_opnet_master :
    (BridgeExactShift (fun _ => betaFreeBridge) ∧ BridgeSubOne (fun _ => betaFreeBridge) ∧
     BridgeSubIntvShift (fun _ => betaFreeBridge) ∧ BridgeStrictSubOne (fun _ => betaFreeBridge) ∧
     BridgeExactShift (fun _ => nativeBetaBridge) ∧ BridgeSubOne (fun _ => nativeBetaBridge) ∧
     BridgeSubIntvShift (fun _ => nativeBetaBridge) ∧ BridgeStrictSubOne (fun _ => nativeBetaBridge)) ∧
    (∀ ct : ClosedTerm,
      let net := translateOpNet ct
      OpNetFreshWF net ∧ FanTowerConsistent net ∧ PosFanHasDupLam net ∧
      ∃ SC : SubIntvSlackCtxCert net, SubIntvBarrierSafe net SC.ctx) ∧
    (∀ (br : Nat → PosHomeo → PosHomeo), BridgeExactShift br →
      ∀ (net : OpNet), OpNetFreshWF net → FanTowerConsistent net → PosFanHasDupLam net →
      HasSubIntvSlackCtx net →
      ∀ (uid vid : Nat), IsNonBetaStep net uid vid →
        let net' := (stepOpNet br net uid vid).1
        OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧ HasSubIntvSlackCtx net') ∧
    (∀ (net : OpNet), FanTowerConsistent net → PosFanHasDupLam net →
      ∀ (SC : SubIntvSlackCtxCert net), SubIntvBarrierSafe net SC.ctx →
      ∀ (u v : OpNode) (em : OpWire),
        u ∈ net.nodes → v ∈ net.nodes → em ∈ net.wires →
        u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
        em.src = .node u.id .p0 → em.dst = .node v.id .p0 →
        FanIntervalDisjoint u v em ∧
        (em.weight.fwd u.fanPt ≠ v.fanPt →
          (em.weight.fwd u.fanPt < v.fanPt ∧ HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) ∧ 1 ≤ v.dl ∧
            ∃ d, 1 ≤ d ∧ d ≤ v.dl ∧ HasExactDSepStack ((pnQueryWire u v em).fwd PosRat.one) d) ∨
          (v.fanPt < em.weight.fwd u.fanPt ∧ HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) ∧ 1 ≤ u.dl ∧
            ∃ d, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd PosRat.one) d))) ∧
    (∀ (br : Nat → PosHomeo → PosHomeo),
      BridgeExactShift br → BridgeSubOne br → BridgeSubIntvShift br → BridgeStrictSubOne br →
      (let net' := (stepOpNet br obsNet3_lowCtxBeta 0 1).1
       OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧
       ∃ SC' : SubIntvSlackCtxCert net', SubIntvBarrierSafe net' SC'.ctx ∧
         SC'.ctx.eff 2 = subIntvBetaMap (br 0 PosHomeo.id) PosHomeo.id FanIntv.unit) ∧
      (let net' := (stepOpNet br obsNet3_lowCtxBeta_nonLinear 0 1).1
       OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧
       ∃ SC' : SubIntvSlackCtxCert net', SubIntvBarrierSafe net' SC'.ctx ∧
         SC'.ctx.eff 2 = subIntvBetaMap (br 0 PosHomeo.id) PosHomeo.id FanIntv.unit ∧
         SC'.ctx.eff 3 = FanIntv.unit)) ∧
    (subIntvBetaMap (betaFreeBridge PosHomeo.id) PosHomeo.id FanIntv.unit = ⟨some PosRat.halfOne, PosRat.one⟩ ∧
     subIntvBetaMap (nativeBetaBridge PosHomeo.id) PosHomeo.id FanIntv.unit = ⟨some PosRat.halfOne, PosRat.one⟩ ∧
     SubIntv ⟨some PosRat.halfOne, PosRat.one⟩ FanIntv.unit ∧
     IntvDisjoint (mapIntv genX FanIntv.unit) ⟨some PosRat.halfOne, PosRat.one⟩) ∧
    (∀ (net : OpNet) (rootId : Nat),
      OpNetFreshWF net → rootId < net.nextId →
      ∀ (sched : List (Nat × Nat)), ValidNBH1Trace rootId net sched →
        let netF := (runOpSched (fun _ => nativeBetaBridge) net sched).1
        OpNetFreshWF netF ∧ HasNBH1Typing netF rootId ∧
        ∀ e ∈ netF.wires, e.src = .node rootId .p1 → e.dst = .node rootId .p2 →
          FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII) ∧
    (let res := runOpSched (fun _ => nativeBetaBridge) multiCommSpineNet0 [(1, 2), (3, 4), (5, 6), (17, 18)]
     OpNetFreshWF res.1 ∧ HasNBH1Typing res.1 0 ∧ res.2 = [some .comm, none, none, some .ann]) ∧
    (utD_DI.isClosed = true ∧ utD_DI.astSize = 12 ∧
     utC2_D_KXI.isClosed = true ∧ utC2_D_KXI.astSize = 22 ∧
     utC3_D_I.isClosed = true ∧ utC3_D_I.astSize = 17 ∧
     s8RunBothSingleL utC2_D_KXI 21 (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) =
       (some (true, 1, (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one), (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one)),
        some (true, 1, (⟨1, 6⟩, Dyad.quarter, Dyad.half, Dyad.one), (Dyad.eighth, Dyad.half, ⟨3, 2⟩, Dyad.one))) ∧
     s8RunNBSingleL utC3_D_I 26 (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) =
       some (true, 2, (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one), (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one))) :=
  ⟨⟨betaFreeBridge_exactShift, betaFreeBridge_subOne, betaFreeBridge_subIntvShift, betaFreeBridge_strictSubOne,
    nativeBetaBridge_exactShift, nativeBetaBridge_subOne, nativeBetaBridge_subIntvShift, nativeBetaBridge_strictSubOne⟩,
   theorem_translateOpNet_hasSubIntvSlackCtx,
   fun br hbr _ hW hT hP hSC uid vid hNB =>
     theorem_stepOpNet_nonBeta8_preserves_subIntvSlackCtx br hbr hW hT hP hSC uid vid hNB,
   fun _ hT hP SC hSafe _ _ _ hu hv hem hut hvt hs hd =>
     let h := theorem_subIntvSlackCtx_implies_fanIntervalDisjoint_halfBarrier_dSep hT hP SC hSafe hu hv hem hut hvt hs hd
     ⟨h.1, h.2.1⟩,
   fun br hBr hSub hSh hStr =>
     ⟨theorem_obsNet3_lowCtxBeta_and_nonLinear_closed_by_subIntvSlackCtx.1 br hBr hSub hSh hStr,
      theorem_obsNet3_lowCtxBeta_and_nonLinear_closed_by_subIntvSlackCtx.2.1 br hBr hSub hSh hStr⟩,
   theorem_obsNet3_lowCtxBeta_and_nonLinear_closed_by_subIntvSlackCtx.2.2,
   fun _ _ hW hR sched hTr => theorem_runOpSched_NB_nbH1Typing_closes_H1 hW hR sched hTr,
   ⟨theorem_multiCommSpineNet0_four_step_NB_H1_certified.1,
    theorem_multiCommSpineNet0_four_step_NB_H1_certified.2.1,
    theorem_multiCommSpineNet0_four_step_NB_H1_certified.2.2.1⟩,
   ⟨theorem_kernel_cert_utD_DI_lowDl0AtA2_subIntv.1,
    theorem_kernel_cert_utD_DI_lowDl0AtA2_subIntv.2.1,
    theorem_kernel_cert_utC2_D_KXI_comm1_H1_vs_BF.1,
    theorem_kernel_cert_utC2_D_KXI_comm1_H1_vs_BF.2.1,
    theorem_kernel_cert_utC3_D_I_comm2_NB_H1.1,
    theorem_kernel_cert_utC3_D_I_comm2_NB_H1.2.1,
    theorem_kernel_cert_utC2_D_KXI_comm1_H1_vs_BF.2.2,
    theorem_kernel_cert_utC3_D_I_comm2_NB_H1.2.2⟩⟩

end S8S10.SubIntvSlackCtxAndMultiCommH1OpNet62D
