/-! Track 67D1 — General Single-`L` `S/B/C/W/K/I` Combinator `(H1)` Grammar & Pure-Kernel Prover Candidate 101 (`s8s10-cdd101`), Lean 4.24.0, standalone `Init`-only (0 imports), 100% zero choice! -/
namespace S8S10.GeneralSingleLCombinatorH167D1
/-! ============================================================================ SECTION 0: Pure-Kernel Zero-Postulate (`{}`!) `S8Net` Engine & Hoisted Parallel Flagship Certifications ============================================================================ -/
structure Dyad where
  num : Nat
  exp : Nat
def Dyad.beq (a b : Dyad) : Bool := Nat.beq a.num b.num && Nat.beq a.exp b.exp
def Dyad.norm : Nat → Nat → Dyad
  | 0, _ => ⟨0, 0⟩
  | n, 0 => ⟨n, 0⟩
  | n, e + 1 => if Nat.beq (Nat.mod n 2) 0 then Dyad.norm (Nat.div n 2) e else ⟨n, Nat.add e 1⟩
def Dyad.zero : Dyad := ⟨0, 0⟩
def Dyad.one : Dyad := ⟨1, 0⟩
def Dyad.two : Dyad := ⟨2, 0⟩
def Dyad.half : Dyad := ⟨1, 1⟩
def Dyad.quarter : Dyad := ⟨1, 2⟩
def Dyad.eighth : Dyad := ⟨1, 3⟩
def Dyad.sixteenth : Dyad := ⟨1, 4⟩
def Dyad.isZero (d : Dyad) : Bool := Nat.beq d.num 0
def Dyad.le (a b : Dyad) : Bool := if Nat.beq a.exp b.exp then Nat.ble a.num b.num else if Nat.ble a.exp b.exp then Nat.ble (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num else Nat.ble a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))
def Dyad.lt (a b : Dyad) : Bool := if Nat.beq a.exp b.exp then Nat.blt a.num b.num else if Nat.ble a.exp b.exp then Nat.blt (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num else Nat.blt a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))
def Dyad.add (a b : Dyad) : Dyad := if Nat.beq a.exp b.exp then Dyad.norm (Nat.add a.num b.num) a.exp else if Nat.ble a.exp b.exp then Dyad.norm (Nat.add (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num) b.exp else Dyad.norm (Nat.add a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))) a.exp
def Dyad.sub (a b : Dyad) : Dyad := if Nat.beq a.exp b.exp then Dyad.norm (Nat.sub a.num b.num) a.exp else if Nat.ble a.exp b.exp then Dyad.norm (Nat.sub (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num) b.exp else Dyad.norm (Nat.sub a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))) a.exp
def Dyad.scalePow2 (d : Dyad) (s : Int) : Dyad := if Nat.beq d.num 0 then Dyad.zero else match s with
    | Int.ofNat 0 => d
    | Int.ofNat k =>
      if Nat.ble k d.exp then Dyad.norm d.num (Nat.sub d.exp k)
      else ⟨Nat.mul d.num (Nat.pow 2 (Nat.sub k d.exp)), 0⟩
    | Int.negSucc k => Dyad.norm d.num (Nat.add (Nat.add d.exp k) 1)
def intBeq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false
def intNeg : Int → Int
  | Int.ofNat 0 => Int.ofNat 0
  | Int.ofNat (k + 1) => Int.negSucc k
  | Int.negSucc k => Int.ofNat (Nat.add k 1)
def intAdd : Int → Int → Int
  | Int.ofNat 0, y => y
  | x, Int.ofNat 0 => x
  | Int.ofNat a, Int.ofNat b => Int.ofNat (Nat.add a b)
  | Int.negSucc a, Int.negSucc b => Int.negSucc (Nat.add (Nat.add a b) 1)
  | Int.ofNat a, Int.negSucc b =>
    if Nat.ble (Nat.add b 1) a then Int.ofNat (Nat.sub a (Nat.add b 1))
    else Int.negSucc (Nat.sub b a)
  | Int.negSucc a, Int.ofNat b =>
    if Nat.ble (Nat.add a 1) b then Int.ofNat (Nat.sub b (Nat.add a 1))
    else Int.negSucc (Nat.sub a b)
abbrev PAHomeo := List (Option Dyad × Int)
def paPush (seg : Option Dyad × Int) (acc : PAHomeo) : PAHomeo := match seg with
  | (some dx, s) =>
    if dx.isZero then acc
    else match acc with
      | (some dx0, s0) :: rest =>
        if intBeq s0 s then (some (Dyad.add dx0 dx), s0) :: rest
        else (some dx, s) :: acc
      | _ => (some dx, s) :: acc
  | (none, s) =>
    match acc with
    | (some _, s0) :: rest => if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc
    | (none, s0) :: rest => if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc
    | [] => [(none, s)]
def paId : PAHomeo := [(none, 0)]
def paX : PAHomeo := [(some Dyad.two, -1), (none, 0)]
def paXInv : PAHomeo := [(some Dyad.one, 1), (none, 0)]
def paInvGo : PAHomeo → PAHomeo → PAHomeo
  | [], acc => acc.reverse
  | (none, s) :: rest, acc => paInvGo rest (paPush (none, intNeg s) acc)
  | (some dx, s) :: rest, acc => paInvGo rest (paPush (some (dx.scalePow2 s), intNeg s) acc)
def paInv : PAHomeo → PAHomeo
  | [(none, 0)] => [(none, 0)]
  | pa => paInvGo pa []
def paLift : PAHomeo → PAHomeo
  | [(none, 0)] => [(none, 0)]
  | (some dx, Int.ofNat 0) :: rest => (some (Dyad.add Dyad.one dx), 0) :: rest
  | pa => (some Dyad.one, 0) :: pa
def paCompGo : Nat → PAHomeo → Option Dyad → PAHomeo → Option Dyad → PAHomeo → PAHomeo
  | 0, _, _, _, _, acc => acc.reverse
  | _ + 1, [], _, _, _, acc => acc.reverse
  | _ + 1, _, _, [], _, acc => acc.reverse
  | fuel + 1, (_, su) :: urest, uRem, (_, sv) :: vrest, vRem, acc =>
    let s := intAdd su sv
    match uRem, vRem with
    | none, none => (paPush (none, s) acc).reverse
    | none, some vr =>
      let dx := vr.scalePow2 (intNeg su); let acc' := paPush (some dx, s) acc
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
        let dx := vr.scalePow2 (intNeg su); let acc' := paPush (some dx, s) acc
        match vrest with
        | [] => acc'.reverse
        | (vn, _) :: _ => paCompGo fuel ((some ur, su) :: urest) (some (Dyad.sub ur dx)) vrest vn acc'
      else
        let acc' := paPush (some ur, s) acc
        match urest, vrest with
        | (un, _) :: _, (vn, _) :: _ => paCompGo fuel urest un vrest vn acc'
        | _, _ => acc'.reverse
def paComp (u v : PAHomeo) : PAHomeo := match u, v with
  | [(none, 0)], _ => v
  | _, [(none, 0)] => u
  | (ur, _) :: _, (vr, _) :: _ => paCompGo (Nat.add (Nat.add u.length v.length) 2) u ur v vr []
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
def paBridge (u : PAHomeo) (bit : Bool) : PAHomeo := if bit then paComp paX u else paComp (paLift u) paX
inductive UTTerm : Type
  | var : Nat → UTTerm
  | lam : UTTerm → UTTerm
  | app : UTTerm → UTTerm → UTTerm
inductive S8Tag | L | A | P | N | ep | en | H | K
def S8Tag.beq : S8Tag → S8Tag → Bool
  | .L, .L | .A, .A | .P, .P | .N, .N | .ep, .ep | .en, .en | .H, .H | .K, .K => true
  | _, _ => false
def S8Tag.isPos : S8Tag → Bool
  | .L | .P | .ep | .H => true
  | _ => false
abbrev S8Port := Nat
def pRoot : S8Port := 0
def pNd (id p : Nat) : S8Port := Nat.add (Nat.mul (Nat.add (Nat.mul id 3) p) 2) 2
def pSk (id p : Nat) : S8Port := Nat.add (Nat.mul (Nat.add (Nat.mul id 3) p) 2) 1
def pIsSock (k : S8Port) : Bool := Nat.beq (Nat.mod k 2) 1
def pIsNd0 (k : S8Port) : Bool := Nat.beq (Nat.mod k 6) 2
def pNdId (k : S8Port) : Nat := Nat.div (Nat.sub k 2) 6
structure S8Node where
  nid : Nat
  tag : S8Tag
  fw  : PAHomeo
structure S8Net where
  nid       : Nat
  nodes     : List S8Node
  mates     : List (S8Port × S8Port × PAHomeo)
  todo      : List (Nat × Nat)
  todoBack  : List (Nat × Nat)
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
def s8LinkPorts (net : S8Net) (a b : S8Port) (w : PAHomeo) : S8Net := if Nat.beq a b then net else
    let mates' := (a, b, w) :: (b, a, paInv w) :: net.mates
    let tb' :=
      if pIsNd0 a && pIsNd0 b then
        let i := pNdId a; let j := pNdId b
        match s8LookupNode net.nodes i with
        | some ni => if ni.tag.isPos then (i, j) :: net.todoBack else (j, i) :: net.todoBack
        | none => net.todoBack
      else net.todoBack
    { net with mates := mates', todoBack := tb' }
def s8AdjFind (cur prev : S8Port) : List (S8Port × S8Port × PAHomeo) → Option (S8Port × PAHomeo)
  | [] => none
  | (a, dst, v) :: rest =>
    if Nat.beq a cur && !Nat.beq dst prev then some (dst, v)
    else s8AdjFind cur prev rest
def s8SpliceWalk (fuel : Nat) (adj : List (S8Port × S8Port × PAHomeo)) (prev cur : S8Port) (w : PAHomeo) : S8Port × PAHomeo := match fuel with
  | 0 => (cur, w)
  | fuel' + 1 =>
    if !pIsSock cur then (cur, w)
    else
      match s8AdjFind cur prev adj with
      | some (dst, v) => s8SpliceWalk fuel' adj cur dst (paComp w v)
      | none => (cur, w)
def s8SpliceStarts (fuel : Nat) (adj : List (S8Port × S8Port × PAHomeo)) (seen : List S8Port) (n : S8Net) : List (S8Port × S8Port × PAHomeo) → S8Net
  | [] => n
  | (a, cur, w0) :: rest =>
    if pIsSock a || s8MemNat seen a then
      s8SpliceStarts fuel adj seen n rest
    else
      let (dst, w) := s8SpliceWalk fuel adj a cur w0
      s8SpliceStarts fuel adj (a :: dst :: seen) (s8LinkPorts n a dst w) rest
def s8SplitArcs (net : S8Net) (adj : List (S8Port × S8Port × PAHomeo)) : List (S8Port × S8Port × PAHomeo) → S8Net × List (S8Port × S8Port × PAHomeo)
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
  | _ => s8SpliceStarts (Nat.add adj.length 2) adj [] net1 adj
def s8Extract2NodesGo (i j : Nat) (oi oj : Option S8Node) (acc : List S8Node) : List S8Node → Option S8Node × Option S8Node × List S8Node
  | [] => (oi, oj, acc)
  | nd :: rest =>
    if Nat.beq nd.nid i then s8Extract2NodesGo i j (some nd) oj acc rest
    else if Nat.beq nd.nid j then s8Extract2NodesGo i j oi (some nd) acc rest
    else s8Extract2NodesGo i j oi oj (nd :: acc) rest
def s8DetachMatesGo (i0 i1 i2 j0 j1 j2 : S8Port) (pw : Option PAHomeo) (ms acs : List (S8Port × S8Port × PAHomeo)) : List (S8Port × S8Port × PAHomeo) → Option PAHomeo × List (S8Port × S8Port × PAHomeo) × List (S8Port × S8Port × PAHomeo)
  | [] => (pw, ms, acs.reverse)
  | (a, dst, w) :: rest =>
    if Nat.beq a i0 then s8DetachMatesGo i0 i1 i2 j0 j1 j2 (some w) ms acs rest
    else if Nat.beq a j0 then s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms acs rest
    else
      let aIsAux := Nat.beq a i1 || Nat.beq a i2 || Nat.beq a j1 || Nat.beq a j2
      let dIsAux := Nat.beq dst i1 || Nat.beq dst i2 || Nat.beq dst j1 || Nat.beq dst j2
      if aIsAux then
        if dIsAux then
          if Nat.ble a dst then s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms ((Nat.sub a 1, Nat.sub dst 1, w) :: acs) rest
          else s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms acs rest
        else s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms ((Nat.sub a 1, dst, w) :: acs) rest
      else if dIsAux then s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms acs rest
      else s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ((a, dst, w) :: ms) acs rest
def s8CompileGo (t : UTTerm) (nid fresh : Nat) (nodes : List S8Node) (arcs : List (S8Port × S8Port × PAHomeo)) : S8Port × List (Nat × S8Port × Nat) × Nat × Nat × List S8Node × List (S8Port × S8Port × PAHomeo) := match t with
  | .var k =>
    let p : S8Port := pSk fresh 0
    (p, [(k, p, 0)], nid, Nat.add fresh 1, nodes, arcs)
  | .lam b =>
    let (bodyP, vs, nid1, fr1, nds1, arcs1) := s8CompileGo b nid fresh nodes arcs; let li := nid1; let nds2 := ⟨li, .L, paId⟩ :: nds1; let arcs2 := (pNd li 2, bodyP, paId) :: arcs1
    match vs.find? (fun e => Nat.beq e.1 0) with
    | some (_, vp, k) =>
      let arcs3 := (pNd li 1, vp, paShift k) :: arcs2; let vs' := vs.filterMap (fun (j, p, h) => if Nat.beq j 0 then none else some (Nat.sub j 1, p, Nat.add h 1))
      (pNd li 0, vs', Nat.add li 1, fr1, nds2, arcs3)
    | none =>
      let ei := Nat.add li 1; let nds3 := ⟨ei, .en, paId⟩ :: nds2; let arcs3 := (pNd li 1, pNd ei 0, paId) :: arcs2; let vs' := vs.filterMap (fun (j, p, h) => if Nat.beq j 0 then none else some (Nat.sub j 1, p, Nat.add h 1))
      (pNd li 0, vs', Nat.add ei 1, fr1, nds3, arcs3)
  | .app fn arg =>
    let (fnP, vf, nid1, fr1, nds1, arcs1) := s8CompileGo fn nid fresh nodes arcs; let (argP, va, nid2, fr2, nds2, arcs2) := s8CompileGo arg nid1 fr1 nds1 arcs1; let ai := nid2; let nds3 := ⟨ai, .A, paId⟩ :: nds2; let arcs3 := (pNd ai 0, fnP, paId) :: (pNd ai 1, argP, paId) :: arcs2; let vfOnly := vf.filter (fun (k, _, _) => !(va.any (fun (j, _, _) => Nat.beq j k)))
    let (vsFinal, nidF, ndsF, arcsF) := va.foldl (fun (vsAcc, ni, nds, acs) (j, p, k) =>
        match vf.find? (fun e => Nat.beq e.1 j) with
        | some (_, q, h) =>
          let di := ni; let nds' := ⟨di, .N, paShift j⟩ :: nds; let acs' := (pNd di 1, q, paShift h) :: (pNd di 2, p, paShift k) :: acs
          ((j, pNd di 0, 0) :: vsAcc, Nat.add di 1, nds', acs')
        | none => ((j, p, k) :: vsAcc, ni, nds, acs))
        (vfOnly, Nat.add ai 1, nds3, arcs3)
    (pNd ai 2, vsFinal, nidF, fr2, ndsF, arcsF)
def s8CompileNet (t : UTTerm) : S8Net :=
  let (rootP, _, nid1, _, nds1, arcs1) := s8CompileGo t 0 0 [] []; let ki := nid1; let nds2 := ⟨ki, .K, paId⟩ :: nds1; let arcs2 := (pRoot, pNd ki 1, paId) :: (pNd ki 0, rootP, paId) :: arcs1
  s8SpliceArcs ⟨Nat.add ki 1, nds2, [], [], [], 0, 0⟩ arcs2
def s8SpawnEraser (baseNet : S8Net) (arcs2 : List (S8Port × S8Port × PAHomeo)) (e1 e2 : S8Port) (t : S8Tag) : S8Net :=
  let n0 := baseNet.nid
  match t with
  | .ep | .en => s8SpliceArcs baseNet arcs2
  | .H => s8SpliceArcs { baseNet with nid := Nat.add n0 1, nodes := ⟨n0, .en, paId⟩ :: baseNet.nodes } ((e1, pNd n0 0, paId) :: arcs2)
  | .K => s8SpliceArcs { baseNet with nid := Nat.add n0 1, nodes := ⟨n0, .ep, paId⟩ :: baseNet.nodes } ((e1, pNd n0 0, paId) :: arcs2)
  | .L => s8SpliceArcs { baseNet with nid := Nat.add n0 2, nodes := ⟨Nat.add n0 1, .en, paId⟩ :: ⟨n0, .ep, paId⟩ :: baseNet.nodes }
            ((e2, pNd (Nat.add n0 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
  | .A => s8SpliceArcs { baseNet with nid := Nat.add n0 2, nodes := ⟨Nat.add n0 1, .ep, paId⟩ :: ⟨n0, .en, paId⟩ :: baseNet.nodes }
            ((e2, pNd (Nat.add n0 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
  | .P => s8SpliceArcs { baseNet with nid := Nat.add n0 2, nodes := ⟨Nat.add n0 1, .en, paId⟩ :: ⟨n0, .en, paId⟩ :: baseNet.nodes }
            ((e2, pNd (Nat.add n0 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
  | .N => s8SpliceArcs { baseNet with nid := Nat.add n0 2, nodes := ⟨Nat.add n0 1, .ep, paId⟩ :: ⟨n0, .ep, paId⟩ :: baseNet.nodes }
            ((e2, pNd (Nat.add n0 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
def s8SpawnH (baseNet : S8Net) (arcs2 : List (S8Port × S8Port × PAHomeo)) (l1 r1 r2 : S8Port) (b : S8Tag) (wb w : PAHomeo) : S8Net :=
  let h := baseNet.nid; let nds0 := ⟨h, b, wb⟩ :: baseNet.nodes; let acs0 := (l1, pNd h 0, w) :: arcs2
  match b with
  | .ep | .en => s8SpliceArcs { baseNet with nid := Nat.add h 1, nodes := nds0 } acs0
  | .H =>
    let v1 := Nat.add h 1
    s8SpliceArcs { baseNet with nid := Nat.add h 2, nodes := ⟨v1, .K, paId⟩ :: nds0 } ((pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .K =>
    let v1 := Nat.add h 1
    s8SpliceArcs { baseNet with nid := Nat.add h 2, nodes := ⟨v1, .H, paId⟩ :: nds0 } ((pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .L =>
    let v1 := Nat.add h 1; let v2 := Nat.add h 2
    s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := ⟨v2, .K, paId⟩ :: ⟨v1, .H, paId⟩ :: nds0 } ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .A =>
    let v1 := Nat.add h 1; let v2 := Nat.add h 2
    s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := ⟨v2, .H, paId⟩ :: ⟨v1, .K, paId⟩ :: nds0 } ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .P =>
    let v1 := Nat.add h 1; let v2 := Nat.add h 2
    s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := ⟨v2, .K, paId⟩ :: ⟨v1, .K, paId⟩ :: nds0 } ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .N =>
    let v1 := Nat.add h 1; let v2 := Nat.add h 2
    s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := ⟨v2, .H, paId⟩ :: ⟨v1, .H, paId⟩ :: nds0 } ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
def s8FirePair (betaFree : Bool) (net : S8Net) (i j : Nat) (todoRest : List (Nat × Nat)) (tb : List (Nat × Nat)) : S8Net :=
  let (oi, oj, nodes0) := s8Extract2NodesGo i j none none [] net.nodes
  match oi, oj with
  | some ni, some nj =>
    let (ow, mates2, arcs2) := s8DetachMatesGo (pNd i 0) (pNd i 1) (pNd i 2) (pNd j 0) (pNd j 1) (pNd j 2) none [] [] net.mates
    match ow with
    | some w =>
      let a := ni.tag; let wa := ni.fw; let b := nj.tag; let wb := nj.fw; let l1 := pSk i 1; let l2 := pSk i 2; let r1 := pSk j 1; let r2 := pSk j 2; let baseNet : S8Net := ⟨net.nid, nodes0, mates2, todoRest, tb, net.commCount, net.annCount⟩
      match a, b with
      | .ep, _ => s8SpawnEraser baseNet arcs2 r1 r2 b
      | _, .en => s8SpawnEraser baseNet arcs2 l1 l2 a
      | .L, .A =>
        let v := if betaFree then paBridge w false else paBridge w (Dyad.le (paEval w Dyad.one) Dyad.one)
        s8SpliceArcs baseNet ((l1, r1, v) :: (l2, r2, v) :: arcs2)
      | .H, .K => s8SpliceArcs baseNet ((l1, r1, w) :: arcs2)
      | .P, .N =>
        if Dyad.beq (paEval w (paEval wa Dyad.one)) (paEval wb Dyad.one) then
          s8SpliceArcs { baseNet with annCount := Nat.add baseNet.annCount 1 } ((l1, r1, w) :: (l2, r2, w) :: arcs2)
        else
          let u := paComp wb (paInv w); let v := paComp wa w; let c0 := baseNet.nid; let c1 := Nat.add c0 1; let f0 := Nat.add c0 2; let f1 := Nat.add c0 3; let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .N, u⟩ :: ⟨c0, .N, u⟩ :: baseNet.nodes; let acs' := (l1, pNd c0 0, paId) :: (l2, pNd c1 0, paId) :: (pNd f0 0, r1, paId) :: (pNd f1 0, r2, paId) :: (pNd c0 1, pNd f0 1, w) :: (pNd c0 2, pNd f1 1, w) :: (pNd c1 1, pNd f0 2, w) :: (pNd c1 2, pNd f1 2, w) :: arcs2
          s8SpliceArcs { baseNet with nid := Nat.add c0 4, nodes := nds', commCount := Nat.add baseNet.commCount 1 } acs'
      | .L, .K =>
        let h := baseNet.nid; let x := Nat.add h 1; let y := Nat.add h 2; let nds' := ⟨y, .K, paId⟩ :: ⟨x, .H, paId⟩ :: ⟨h, .L, paId⟩ :: baseNet.nodes; let acs' := (pNd h 0, r1, w) :: (l1, pNd x 0, paId) :: (l2, pNd y 0, paId) :: (pNd x 1, pNd h 1, paId) :: (pNd y 1, pNd h 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := nds' } acs'
      | .H, _ => s8SpawnH baseNet arcs2 l1 r1 r2 b wb w
      | .P, .K =>
        let h := baseNet.nid; let g := Nat.add h 1; let v := Nat.add h 2; let nds' := ⟨v, .P, wa⟩ :: ⟨g, .K, paId⟩ :: ⟨h, .K, paId⟩ :: baseNet.nodes; let acs' := (l1, pNd h 0, paId) :: (l2, pNd g 0, paId) :: (pNd v 0, r1, w) :: (pNd h 1, pNd v 1, paId) :: (pNd g 1, pNd v 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := nds' } acs'
      | .P, .A =>
        let v := paComp wa w; let c0 := baseNet.nid; let c1 := Nat.add c0 1; let f0 := Nat.add c0 2; let f1 := Nat.add c0 3; let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .N, v⟩ :: ⟨c1, .A, paId⟩ :: ⟨c0, .A, paId⟩ :: baseNet.nodes; let acs' := (l1, pNd c0 0, w) :: (l2, pNd c1 0, w) :: (pNd f0 0, r1, paId) :: (pNd f1 0, r2, paId) :: (pNd c0 1, pNd f0 1, paId) :: (pNd c0 2, pNd f1 1, paId) :: (pNd c1 1, pNd f0 2, paId) :: (pNd c1 2, pNd f1 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := Nat.add c0 4, nodes := nds' } acs'
      | .L, .N =>
        let v := paComp paXInv (paLift (paComp wb (paInv w))); let c0 := baseNet.nid; let c1 := Nat.add c0 1; let f0 := Nat.add c0 2; let f1 := Nat.add c0 3; let nds' := ⟨f1, .N, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .L, paId⟩ :: ⟨c0, .L, paId⟩ :: baseNet.nodes; let acs' := (pNd c0 0, r1, w) :: (pNd c1 0, r2, w) :: (l1, pNd f0 0, paId) :: (l2, pNd f1 0, paId) :: (pNd f0 1, pNd c0 1, paId) :: (pNd f0 2, pNd c1 1, paId) :: (pNd f1 1, pNd c0 2, paId) :: (pNd f1 2, pNd c1 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := Nat.add c0 4, nodes := nds' } acs'
      | _, _ => baseNet
    | none => { net with todo := todoRest, todoBack := tb }
  | _, _ => { net with todo := todoRest, todoBack := tb }
def s8Step (betaFree : Bool) (net : S8Net) : Option S8Net := match net.todo with
  | (i, j) :: rest => some (s8FirePair betaFree net i j rest net.todoBack)
  | [] =>
    match net.todoBack.reverse with
    | [] => none
    | (i, j) :: rest => some (s8FirePair betaFree net i j rest [])
def s8Run (betaFree : Bool) : Nat → S8Net → Option S8Net
  | 0, net => some net
  | n + 1, net =>
    match s8Step betaFree net with
    | none => none
    | some net' => s8Run betaFree n net'
def s8SingleLInspect (pts : Dyad × Dyad × Dyad × Dyad) (net : S8Net) : Option (Bool × Nat × (Dyad × Dyad × Dyad × Dyad) × (Dyad × Dyad × Dyad × Dyad)) := match net.nodes with
  | [nd] =>
    if S8Tag.beq nd.tag .L then
      match s8LookupMate net.mates pRoot, s8LookupMate net.mates (pNd nd.nid 1) with
      | some (_, wr), some (dst, wl) =>
        if Nat.beq dst (pNd nd.nid 2) then
          let (p1, p2, p3, p4) := pts
          some (net.todo.isEmpty && net.todoBack.isEmpty, net.commCount, (paEval wr p1, paEval wr p2, paEval wr p3, paEval wr p4), (paEval wl p1, paEval wl p2, paEval wl p3, paEval wl p4))
        else none
      | _, _ => none
    else none
  | _ => none
def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))
def utS : UTTerm := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))
def utB : UTTerm := .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))
def utC : UTTerm := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1))))
def utW : UTTerm := .lam (.lam (.app (.app (.var 1) (.var 0)) (.var 0)))
def utC2 : UTTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utKXI : UTTerm := .lam (.app (.app utK (.var 0)) utI)
def utWB (b : UTTerm) : UTTerm := .app (.app utW utB) b
def s8RunNBSingleL (t : UTTerm) (n : Nat) (pts : Dyad × Dyad × Dyad × Dyad) := (s8Run false n (s8CompileNet t)).bind (s8SingleLInspect pts)
def s8RunBFSingleL (t : UTTerm) (n : Nat) (pts : Dyad × Dyad × Dyad × Dyad) := (s8Run true n (s8CompileNet t)).bind (s8SingleLInspect pts)
def utWarblerDiag2_KXI : UTTerm := .app (utWB (utWB utD)) utKXI
def utS_WBD_C2D_KXI : UTTerm := .app (.app (.app utS (utWB utD)) (.app utC2 utD)) utKXI
def utCW_C2_D_KXI : UTTerm := .app (.app (.app (.app utC utW) utC2) utD) utKXI
def ptsStd4 : Dyad × Dyad × Dyad × Dyad := (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one)
def ptsCW4 : Dyad × Dyad × Dyad × Dyad := (⟨1, 5⟩, Dyad.sixteenth, Dyad.half, Dyad.one)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 600000 in
private theorem utWarblerDiag2_nb_cert : s8RunNBSingleL utWarblerDiag2_KXI 44 ptsStd4 = some (true, 3, ptsStd4, ptsStd4) := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 600000 in
private theorem utWarblerDiag2_bf_cert : s8RunBFSingleL utWarblerDiag2_KXI 44 ptsStd4 = some (true, 3, ptsStd4, (Dyad.eighth, Dyad.half, ⟨3, 2⟩, Dyad.one)) := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 600000 in
private theorem utS_WBD_C2D_nb_cert : s8RunNBSingleL utS_WBD_C2D_KXI 45 ptsStd4 = some (true, 2, ptsStd4, ptsStd4) := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 600000 in
private theorem utS_WBD_C2D_bf_cert : s8RunBFSingleL utS_WBD_C2D_KXI 45 ptsStd4 = some (true, 2, (⟨1, 7⟩, Dyad.quarter, Dyad.half, Dyad.one), (Dyad.eighth, Dyad.half, ⟨3, 2⟩, Dyad.one)) := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 600000 in
private theorem utCW_C2_D_KXI_nb_cert : s8RunNBSingleL utCW_C2_D_KXI 77 ptsCW4 = some (true, 7, (⟨33, 5⟩, ⟨17, 4⟩, ⟨3, 1⟩, Dyad.two), ptsCW4) := by rfl
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 600000 in
private theorem utCW_C2_D_KXI_bf_cert : s8RunBFSingleL utCW_C2_D_KXI 77 ptsCW4 = some (true, 7, (⟨1, 2⟩, Dyad.half, ⟨131, 7⟩, Dyad.two), (⟨131071, 21⟩, Dyad.sixteenth, Dyad.half, Dyad.one)) := by rfl
/-! ============================================================================ SECTION 1: Constructive `PosRat`, `PosHomeo`, Thompson `F`, & Concrete `OpNet` ============================================================================ -/
structure QPos where
  num  : Nat
  den  : Nat
  hnum : 0 < num
  hden : 0 < den
def QPos.equiv (a b : QPos) : Prop := a.num * b.den = b.num * a.den
theorem QPos.equiv_refl (a : QPos) : QPos.equiv a a := rfl
theorem QPos.equiv_symm {a b : QPos} (h : QPos.equiv a b) : QPos.equiv b a := h.symm
theorem QPos.equiv_trans {a b c : QPos} (h1 : QPos.equiv a b) (h2 : QPos.equiv b c) : QPos.equiv a c := by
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
def PosRat.mkQ (n d : Nat) (hn : 0 < n) (hd : 0 < d) : PosRat := Quotient.mk QPos.setoid ⟨n, d, hn, hd⟩
def PosRat.one : PosRat := PosRat.mkQ 1 1 (by decide) (by decide)
def PosRat.two : PosRat := PosRat.mkQ 2 1 (by decide) (by decide)
def PosRat.halfOne : PosRat := PosRat.mkQ 1 2 (by decide) (by decide)
def PosRat.quarter : PosRat := PosRat.mkQ 1 4 (by decide) (by decide)
def PosRat.eighth : PosRat := PosRat.mkQ 1 8 (by decide) (by decide)
private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (Nat.not_le_of_gt h (Nat.mul_le_mul_right c hge))
private theorem nat_mul_swap4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d)
      = a * (b * (c * d)) := Nat.mul_assoc _ _ _
    _ = a * (c * (b * d)) := by rw [Nat.mul_left_comm b c d]
    _ = (a * c) * (b * d) := (Nat.mul_assoc _ _ _).symm
def QPos.addNat (k : Nat) (a : QPos) : QPos := ⟨k * a.den + a.num, a.den, Nat.add_pos_right _ a.hnum, a.hden⟩
private theorem QPos.addNat_equiv (k : Nat) {a b : QPos} (h : QPos.equiv a b) : QPos.equiv (QPos.addNat k a) (QPos.addNat k b) := by
  unfold QPos.equiv QPos.addNat at *; rw [Nat.add_mul, Nat.add_mul, h]; have h1 : k * a.den * b.den = k * b.den * a.den := by rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]
def PosRat.addNat (k : Nat) (r : PosRat) : PosRat := Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.addNat k a)) (fun _ _ h => Quotient.sound (QPos.addNat_equiv k h))
def QPos.half (a : QPos) : QPos := ⟨a.num, 2 * a.den, a.hnum, Nat.mul_pos (by decide) a.hden⟩
private theorem QPos.half_equiv {a b : QPos} (h : QPos.equiv a b) : QPos.equiv (QPos.half a) (QPos.half b) := by
  unfold QPos.equiv QPos.half at *
  calc a.num * (2 * b.den) = 2 * (a.num * b.den) := Nat.mul_left_comm _ _ _
    _ = 2 * (b.num * a.den) := by rw [h]
    _ = b.num * (2 * a.den) := (Nat.mul_left_comm _ _ _).symm
def PosRat.half (r : PosRat) : PosRat := Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.half a)) (fun _ _ h => Quotient.sound (QPos.half_equiv h))
def QPos.double (a : QPos) : QPos := ⟨2 * a.num, a.den, Nat.mul_pos (by decide) a.hnum, a.hden⟩
private theorem QPos.double_equiv {a b : QPos} (h : QPos.equiv a b) : QPos.equiv (QPos.double a) (QPos.double b) := by
  unfold QPos.equiv QPos.double at *
  calc 2 * a.num * b.den = 2 * (a.num * b.den) := Nat.mul_assoc _ _ _
    _ = 2 * (b.num * a.den) := by rw [h]
    _ = 2 * b.num * a.den := (Nat.mul_assoc _ _ _).symm
def PosRat.double (r : PosRat) : PosRat := Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.double a)) (fun _ _ h => Quotient.sound (QPos.double_equiv h))
def QPos.subOne (a : QPos) : QPos := if h : a.den < a.num then ⟨a.num - a.den, a.den, Nat.sub_pos_of_lt h, a.hden⟩ else a
private theorem QPos.subOne_equiv {a b : QPos} (h : QPos.equiv a b) : QPos.equiv (QPos.subOne a) (QPos.subOne b) := by
  unfold QPos.equiv at h; unfold QPos.subOne
  have hiff : a.den < a.num ↔ b.den < b.num := by
    constructor
    · intro ha; have h1 : a.den * b.den < a.num * b.den := Nat.mul_lt_mul_of_pos_right ha b.hden; rw [h] at h1; have h2 : b.den * a.den < b.num * a.den := by rw [Nat.mul_comm b.den a.den]; exact h1
      exact nat_lt_of_mul_lt_mul_right h2
    · intro hb; have h1 : b.den * a.den < b.num * a.den := Nat.mul_lt_mul_of_pos_right hb a.hden; rw [← h] at h1; have h2 : a.den * b.den < a.num * b.den := by rw [Nat.mul_comm a.den b.den]; exact h1
      exact nat_lt_of_mul_lt_mul_right h2
  by_cases ha : a.den < a.num
  · have hb : b.den < b.num := hiff.mp ha; rw [dif_pos ha, dif_pos hb]; unfold QPos.equiv; have hmul1 : (a.num - a.den) * b.den + a.den * b.den = a.num * b.den := by rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
    have hmul2 : (b.num - b.den) * a.den + b.den * a.den = b.num * a.den := (by rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hb)]); have hsum : (a.num - a.den) * b.den + a.den * b.den = (b.num - b.den) * a.den + a.den * b.den := (by rw [hmul1, h, ← hmul2, Nat.mul_comm a.den b.den]); exact Nat.add_right_cancel hsum
  · have hb : ¬ b.den < b.num := fun h' => ha (hiff.mpr h')
    rw [dif_neg ha, dif_neg hb]; exact h
def PosRat.subOne (r : PosRat) : PosRat := Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.subOne a)) (fun _ _ h => Quotient.sound (QPos.subOne_equiv h))
def QPos.mid (a b : QPos) : QPos := ⟨a.num * b.den + b.num * a.den, 2 * (a.den * b.den), Nat.add_pos_left (Nat.mul_pos a.hnum b.hden) _, Nat.mul_pos (by decide) (Nat.mul_pos a.hden b.hden)⟩
private theorem QPos.mid_equiv {a1 a2 b1 b2 : QPos} (ha : QPos.equiv a1 a2) (hb : QPos.equiv b1 b2) : QPos.equiv (QPos.mid a1 b1) (QPos.mid a2 b2) := by
  unfold QPos.equiv QPos.mid at *; rw [Nat.add_mul, Nat.add_mul]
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
def PosRat.mid (x y : PosRat) : PosRat := Quotient.liftOn₂ x y (fun a b => Quotient.mk QPos.setoid (QPos.mid a b)) (fun _ _ _ _ ha hb => Quotient.sound (QPos.mid_equiv ha hb))
def QPos.leBool (a b : QPos) : Bool := decide (a.num * b.den ≤ b.num * a.den)
private theorem QPos.leBool_equiv {a1 a2 b1 b2 : QPos} (ha : QPos.equiv a1 a2) (hb : QPos.equiv b1 b2) : QPos.leBool a1 b1 = QPos.leBool a2 b2 := by
  unfold QPos.equiv at ha hb; unfold QPos.leBool
  have hiff : a1.num * b1.den ≤ b1.num * a1.den ↔ a2.num * b2.den ≤ b2.num * a2.den := by
    have hpos1 : 0 < a2.den * b2.den := Nat.mul_pos a2.hden b2.hden; have hpos2 : 0 < a1.den * b1.den := Nat.mul_pos a1.hden b1.hden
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
    · intro h1; have h2 := Nat.mul_le_mul_right (a2.den * b2.den) h1; rw [hL, hR] at h2; exact Nat.le_of_mul_le_mul_right h2 hpos2
    · intro h1; have h2 := Nat.mul_le_mul_right (a1.den * b1.den) h1; rw [← hL, ← hR] at h2; exact Nat.le_of_mul_le_mul_right h2 hpos1
  by_cases h1 : a1.num * b1.den ≤ b1.num * a1.den
  · have h2 := hiff.mp h1; simp [h1, h2]
  · have h2 : ¬ a2.num * b2.den ≤ b2.num * a2.den := fun hc => h1 (hiff.mpr hc)
    simp [h1, h2]
def PosRat.leBool (x y : PosRat) : Bool := Quotient.liftOn₂ x y QPos.leBool (fun _ _ _ _ ha hb => QPos.leBool_equiv ha hb)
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
  change decide (a.num * b.den ≤ b.num * a.den) = true at h1; change decide (b.num * a.den ≤ a.num * b.den) = true at h2; rw [decide_eq_true_iff] at h1 h2; exact Quotient.sound (Nat.le_antisymm h1 h2)
instance : DecidableEq PosRat := fun x y =>
  if h1 : x ≤ y then
    if h2 : y ≤ x then isTrue (PosRat.le_antisymm h1 h2)
    else isFalse (fun heq => h2 (heq ▸ PosRat.le_refl x))
  else isFalse (fun heq => h1 (heq ▸ PosRat.le_refl x))
theorem PosRat.le_trans {x y z : PosRat} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) h1 h2
  change decide (a.num * b.den ≤ b.num * a.den) = true at h1; change decide (b.num * c.den ≤ c.num * b.den) = true at h2; change decide (a.num * c.den ≤ c.num * a.den) = true; rw [decide_eq_true_iff] at h1 h2 ⊢; have hm1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1; have hm2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2; rw [Nat.mul_right_comm a.num b.den c.den, Nat.mul_right_comm b.num a.den c.den] at hm1; rw [Nat.mul_right_comm c.num b.den a.den] at hm2; exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm1 hm2) b.hden
theorem PosRat.le_total (x y : PosRat) : x ≤ y ∨ y ≤ x := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide (a.num * b.den ≤ b.num * a.den) = true ∨ decide (b.num * a.den ≤ a.num * b.den) = true; rw [decide_eq_true_iff, decide_eq_true_iff]; exact Nat.le_total _ _
theorem PosRat.lt_iff_not_le {x y : PosRat} : x < y ↔ ¬ (y ≤ x) := by
  change PosRat.leBool y x = false ↔ ¬ (PosRat.leBool y x = true)
  cases PosRat.leBool y x <;> simp
theorem PosRat.le_of_lt {x y : PosRat} (h : x < y) : x ≤ y := by
  rcases PosRat.le_total x y with hle | hge
  · exact hle
  · exact False.elim ((PosRat.lt_iff_not_le.mp h) hge)
theorem PosRat.lt_irrefl (x : PosRat) : ¬ (x < x) := by rw [PosRat.lt_iff_not_le]; exact fun h => h (PosRat.le_refl x)
theorem PosRat.lt_trans {x y z : PosRat} (h1 : x < y) (h2 : y < z) : x < z := by rw [PosRat.lt_iff_not_le]; intro hzx; exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans (PosRat.le_of_lt h2) hzx)
theorem PosRat.lt_of_lt_of_le {x y z : PosRat} (h1 : x < y) (h2 : y ≤ z) : x < z := by rw [PosRat.lt_iff_not_le]; intro hzx; exact (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans h2 hzx)
theorem PosRat.lt_of_le_of_lt {x y z : PosRat} (h1 : x ≤ y) (h2 : y < z) : x < z := by rw [PosRat.lt_iff_not_le]; intro hzx; exact (PosRat.lt_iff_not_le.mp h2) (PosRat.le_trans hzx h1)
theorem PosRat.lt_trich (x y : PosRat) : x < y ∨ x = y ∨ y < x := by
  by_cases h1 : x ≤ y
  · by_cases h2 : y ≤ x
    · exact Or.inr (Or.inl (PosRat.le_antisymm h1 h2))
    · exact Or.inl (PosRat.lt_iff_not_le.mpr h2)
  · exact Or.inr (Or.inr (PosRat.lt_iff_not_le.mpr h1))
theorem PosRat.left_le_max (x y : PosRat) : x ≤ PosRat.max x y := by unfold PosRat.max; by_cases h : x ≤ y <;> simp [h, PosRat.le_refl]
theorem PosRat.right_le_max (x y : PosRat) : y ≤ PosRat.max x y := by
  unfold PosRat.max
  by_cases h : x ≤ y
  · simp [h, PosRat.le_refl]
  · simp [h]; exact PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h)
theorem PosRat.max_lt_iff {x y z : PosRat} : PosRat.max x y < z ↔ x < z ∧ y < z := by
  unfold PosRat.max
  by_cases h : x ≤ y
  · simp only [h, ↓reduceIte]; exact ⟨fun hyz => ⟨PosRat.lt_of_le_of_lt h hyz, hyz⟩, fun h' => h'.2⟩
  · simp only [h, ↓reduceIte]; have hyx : y ≤ x := PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h); exact ⟨fun hxz => ⟨hxz, PosRat.lt_of_le_of_lt hyx hxz⟩, fun h' => h'.1⟩
theorem PosRat.lt_mid {x y : PosRat} (h : x < y) : x < PosRat.mid x y ∧ PosRat.mid x y < y := by
  refine Quotient.inductionOn₂ x y (fun a b h => ?_) h
  change decide (b.num * a.den ≤ a.num * b.den) = false at h; rw [decide_eq_false_iff_not] at h; have hlt : a.num * b.den < b.num * a.den := Nat.lt_of_not_le h
  constructor
  · change decide ((a.num * b.den + b.num * a.den) * a.den ≤ a.num * (2 * (a.den * b.den))) = false; rw [decide_eq_false_iff_not]
    have hmul : a.num * (2 * (a.den * b.den)) = (2 * (a.num * b.den)) * a.den := by
      calc a.num * (2 * (a.den * b.den))
          = 2 * (a.num * (a.den * b.den)) := Nat.mul_left_comm _ _ _
        _ = 2 * (a.num * (b.den * a.den)) := by rw [Nat.mul_comm a.den b.den]
        _ = 2 * ((a.num * b.den) * a.den) := by rw [Nat.mul_assoc a.num b.den a.den]
        _ = (2 * (a.num * b.den)) * a.den := (Nat.mul_assoc _ _ _).symm
    rw [hmul]; intro hle; have h1 := Nat.le_of_mul_le_mul_right hle a.hden; omega
  · change decide (b.num * (2 * (a.den * b.den)) ≤ (a.num * b.den + b.num * a.den) * b.den) = false; rw [decide_eq_false_iff_not]
    have hmul : b.num * (2 * (a.den * b.den)) = (2 * (b.num * a.den)) * b.den := by
      calc b.num * (2 * (a.den * b.den))
          = 2 * (b.num * (a.den * b.den)) := Nat.mul_left_comm _ _ _
        _ = 2 * ((b.num * a.den) * b.den) := by rw [Nat.mul_assoc b.num a.den b.den]
        _ = (2 * (b.num * a.den)) * b.den := (Nat.mul_assoc _ _ _).symm
    rw [hmul]; intro hle; have h1 := Nat.le_of_mul_le_mul_right hle b.hden; omega
theorem PosRat.subOne_addNat_one (r : PosRat) : PosRat.subOne (PosRat.addNat 1 r) = r := by
  refine Quotient.inductionOn r fun a => ?_
  apply Quotient.sound
  have hlt : a.den < 1 * a.den + a.num := (by have := a.hnum; omega); change QPos.equiv (QPos.subOne (QPos.addNat 1 a)) a; unfold QPos.equiv QPos.subOne QPos.addNat; rw [dif_pos hlt]; have hsub : 1 * a.den + a.num - a.den = a.num := (by omega); dsimp only; rw [hsub]
theorem PosRat.addNat_one_subOne {x : PosRat} (h : PosRat.one < x) : PosRat.addNat 1 (PosRat.subOne x) = x := by
  refine Quotient.inductionOn x (fun a h => ?_) h
  change decide (a.num * 1 ≤ 1 * a.den) = false at h; rw [decide_eq_false_iff_not] at h; have hlt : a.den < a.num := by omega
  apply Quotient.sound; change QPos.equiv (QPos.addNat 1 (QPos.subOne a)) a
  unfold QPos.equiv QPos.addNat QPos.subOne; rw [dif_pos hlt]; have hadd : 1 * a.den + (a.num - a.den) = a.num := by omega
  dsimp only; rw [hadd]
theorem PosRat.one_lt_addNat_one (r : PosRat) : PosRat.one < PosRat.addNat 1 r := by
  refine Quotient.inductionOn r fun a => ?_
  change decide ((1 * a.den + a.num) * 1 ≤ 1 * a.den) = false; rw [decide_eq_false_iff_not]; have := a.hnum; omega
theorem PosRat.addNat_le_addNat (k : Nat) {x y : PosRat} : PosRat.addNat k x ≤ PosRat.addNat k y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  change decide ((k * a.den + a.num) * b.den ≤ (k * b.den + b.num) * a.den) = true ↔
         decide (a.num * b.den ≤ b.num * a.den) = true
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.add_mul, Nat.add_mul]; have h1 : k * a.den * b.den = k * b.den * a.den := by rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
  rw [h1]; exact Nat.add_le_add_iff_left
theorem PosRat.addNat_lt_addNat (k : Nat) {x y : PosRat} : PosRat.addNat k x < PosRat.addNat k y ↔ x < y := by rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]
theorem PosRat.subOne_le_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) : PosRat.subOne x ≤ PosRat.subOne y ↔ x ≤ y := by rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne hx, PosRat.addNat_one_subOne hy]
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
  rw [decide_eq_true_iff, decide_eq_true_iff, Nat.mul_assoc, Nat.mul_assoc]; exact ⟨fun h => Nat.le_of_mul_le_mul_left h (by decide), Nat.mul_le_mul_left 2⟩
theorem PosRat.half_le_half {x y : PosRat} : PosRat.half x ≤ PosRat.half y ↔ x ≤ y := by rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_half]
theorem PosRat.double_lt_double {x y : PosRat} : PosRat.double x < PosRat.double y ↔ x < y := by rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.double_le_double]
theorem PosRat.half_two : PosRat.half PosRat.two = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.half_one : PosRat.half PosRat.one = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_halfOne : PosRat.double PosRat.halfOne = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.subOne_two : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by change decide (2 * 1 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_lt_one : PosRat.halfOne < PosRat.one := by change decide (1 * 2 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_le_one : PosRat.halfOne ≤ PosRat.one := PosRat.le_of_lt PosRat.halfOne_lt_one
theorem PosRat.half_le_one_iff {x : PosRat} : PosRat.half x ≤ PosRat.one ↔ x ≤ PosRat.two := by rw [← PosRat.half_two, PosRat.half_le_half]
theorem PosRat.double_le_two_iff {x : PosRat} : PosRat.double x ≤ PosRat.two ↔ x ≤ PosRat.one := by rw [← PosRat.double_one, PosRat.double_le_double]
theorem PosRat.two_lt_addNat_one_of_one_lt {x : PosRat} (h : PosRat.one < x) : PosRat.two < PosRat.addNat 1 x := by rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr h
theorem PosRat.one_lt_double_of_halfOne_lt {t : PosRat} (h : PosRat.halfOne < t) : PosRat.one < PosRat.double t := by rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr h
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
theorem PosHomeo.fwd_le_iff (f : PosHomeo) {x y : PosRat} : f.fwd x ≤ f.fwd y ↔ x ≤ y := ⟨fun h => by simpa [f.bwd_fwd] using f.bwd_mono h, f.mono⟩
theorem PosHomeo.fwd_lt_iff (f : PosHomeo) {x y : PosRat} : f.fwd x < f.fwd y ↔ x < y := by rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, f.fwd_le_iff]
theorem PosHomeo.strictMono (f : PosHomeo) {x y : PosRat} (h : x < y) : f.fwd x < f.fwd y := f.fwd_lt_iff.mpr h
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
def PosHomeo.comp (u v : PosHomeo) : PosHomeo where
  fwd x := v.fwd (u.fwd x)
  bwd x := u.bwd (v.bwd x)
  fwd_bwd x := by rw [u.fwd_bwd, v.fwd_bwd]
  bwd_fwd x := by rw [v.bwd_fwd, u.bwd_fwd]
  mono h := v.mono (u.mono h)
def genx : PosHomeo where
  fwd t := if t ≤ PosRat.one then PosRat.double t else PosRat.addNat 1 t
  bwd t := if t ≤ PosRat.two then PosRat.half t else PosRat.subOne t
  fwd_bwd t := by
    by_cases ht : t ≤ PosRat.two
    · have hhalf : PosRat.half t ≤ PosRat.one := PosRat.half_le_one_iff.mpr ht; simp only [ht, ↓reduceIte, hhalf, PosRat.double_half]
    · have h2t : PosRat.two < t := PosRat.lt_iff_not_le.mpr ht; have h1t : PosRat.one < t := PosRat.lt_trans PosRat.one_lt_two h2t; have h1sub : PosRat.one < PosRat.subOne t := by rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one]; exact h2t
      have hnot : ¬ (PosRat.subOne t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp h1sub; simp only [ht, ↓reduceIte, hnot, PosRat.addNat_one_subOne h1t]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · have hd2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr ht; simp only [ht, ↓reduceIte, hd2, PosRat.half_double]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht; have h2a : PosRat.two < PosRat.addNat 1 t := PosRat.two_lt_addNat_one_of_one_lt h1t; have hnot : ¬ (PosRat.addNat 1 t ≤ PosRat.two) := PosRat.lt_iff_not_le.mp h2a; simp only [ht, ↓reduceIte, hnot, PosRat.subOne_addNat_one]
  mono {a b} hab := by
    by_cases ha : a ≤ PosRat.one
    · by_cases hb : b ≤ PosRat.one
      · simp only [ha, hb, ↓reduceIte]; exact PosRat.double_le_double.mpr hab
      · simp only [ha, hb, ↓reduceIte]; have h2a : PosRat.double a ≤ PosRat.two := PosRat.double_le_two_iff.mpr ha; have h2b : PosRat.two ≤ PosRat.addNat 1 b := PosRat.le_of_lt (PosRat.two_lt_addNat_one_of_one_lt (PosRat.lt_iff_not_le.mpr hb)); exact PosRat.le_trans h2a h2b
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
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht; have hnot : ¬ (PosRat.addNat 1 (w.bwd (PosRat.subOne t)) ≤ PosRat.one) := PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _); simp only [ht, ↓reduceIte, hnot, PosRat.subOne_addNat_one, w.fwd_bwd, PosRat.addNat_one_subOne h1t]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte]
    · have h1t : PosRat.one < t := PosRat.lt_iff_not_le.mpr ht; have hnot : ¬ (PosRat.addNat 1 (w.fwd (PosRat.subOne t)) ≤ PosRat.one) := PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _); simp only [ht, ↓reduceIte, hnot, PosRat.subOne_addNat_one, w.bwd_fwd, PosRat.addNat_one_subOne h1t]
  mono {a b} hab := by
    by_cases ha : a ≤ PosRat.one
    · by_cases hb : b ≤ PosRat.one
      · simp only [ha, hb, ↓reduceIte]; exact hab
      · simp only [ha, hb, ↓reduceIte]; exact PosRat.le_trans ha (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h)
      have h1a : PosRat.one < a := PosRat.lt_iff_not_le.mpr ha; have h1b : PosRat.one < b := PosRat.lt_iff_not_le.mpr hb; simp only [ha, hb, ↓reduceIte]; exact (PosRat.addNat_le_addNat 1).mpr (w.mono ((PosRat.subOne_le_subOne h1a h1b).mpr hab))
def dupLamFan (wb w : PosHomeo) : PosHomeo := PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))
def betaFreeBridge (w : PosHomeo) : PosHomeo := PosHomeo.comp (liftHomeo w) genX
def nativeBetaBridge (w : PosHomeo) : PosHomeo := if w.fwd PosRat.one ≤ PosRat.one then PosHomeo.comp genX w else betaFreeBridge w
def genKII : PosHomeo := PosHomeo.comp (PosHomeo.comp (iterateHomeo genx 2) (liftHomeo genX)) genX
theorem genx_eval_le_one {t : PosRat} (ht : t ≤ PosRat.one) : genx.fwd t = PosRat.double t := by change (if t ≤ PosRat.one then _ else _) = _; simp [ht]
theorem genx_eval_ge_one {t : PosRat} (ht : PosRat.one ≤ t) : genx.fwd t = PosRat.addNat 1 t := by
  by_cases h1 : t ≤ PosRat.one
  · have heq : t = PosRat.one := PosRat.le_antisymm h1 ht; subst heq; rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, PosRat.addNat_one_one]
  · change (if t ≤ PosRat.one then _ else _) = _; simp [h1]
theorem genX_eval_le_two {t : PosRat} (ht : t ≤ PosRat.two) : genX.fwd t = PosRat.half t := by change (if t ≤ PosRat.two then _ else _) = _; simp [ht]
theorem genX_eval_ge_two {t : PosRat} (ht : PosRat.two ≤ t) : genX.fwd t = PosRat.subOne t := by
  by_cases h2 : t ≤ PosRat.two
  · have heq : t = PosRat.two := PosRat.le_antisymm h2 ht; subst heq; rw [genX_eval_le_two (PosRat.le_refl _), PosRat.half_two, PosRat.subOne_two]
  · change (if t ≤ PosRat.two then _ else _) = _; simp [h2]
theorem genX_eval_addNat_one {u : PosRat} (hu : PosRat.one ≤ u) : genX.fwd (PosRat.addNat 1 u) = u := by have h2 : PosRat.two ≤ PosRat.addNat 1 u := (by rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr hu); rw [genX_eval_ge_two h2, PosRat.subOne_addNat_one]
theorem liftHomeo_eval_le_one (w : PosHomeo) {t : PosRat} (ht : t ≤ PosRat.one) : (liftHomeo w).fwd t = t := by change (if t ≤ PosRat.one then _ else _) = _; simp [ht]
theorem liftHomeo_eval_gt_one (w : PosHomeo) {t : PosRat} (ht : PosRat.one < t) : (liftHomeo w).fwd t = PosRat.addNat 1 (w.fwd (PosRat.subOne t)) := by have hnot : ¬ (t ≤ PosRat.one) := PosRat.lt_iff_not_le.mp ht; change (if t ≤ PosRat.one then _ else _) = _; simp [hnot]
theorem liftHomeo_eval_addNat_one (w : PosHomeo) (u : PosRat) : (liftHomeo w).fwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.fwd u) := by rw [liftHomeo_eval_gt_one w (PosRat.one_lt_addNat_one u), PosRat.subOne_addNat_one]
theorem genX_genx (t : PosRat) : genX.fwd (genx.fwd t) = t := genx.bwd_fwd t
def FixesGeOne (w : PosHomeo) : Prop := ∀ t : PosRat, PosRat.one ≤ t → w.fwd t = t
def BridgeSubOne (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop := ∀ (k : Nat) (w : PosHomeo), (bridgeOf k w).fwd PosRat.one < PosRat.one
theorem betaFreeBridge_subOne : BridgeSubOne (fun _ => betaFreeBridge) := by intro _ w; change genX.fwd ((liftHomeo w).fwd PosRat.one) < PosRat.one; rw [liftHomeo_eval_le_one w (PosRat.le_refl _), genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]; exact PosRat.halfOne_lt_one
theorem nativeBetaBridge_subOne : BridgeSubOne (fun _ => nativeBetaBridge) := by
  intro k w; dsimp only; unfold nativeBetaBridge
  by_cases hw : w.fwd PosRat.one ≤ PosRat.one
  · rw [if_pos hw]; change w.fwd (genX.fwd PosRat.one) < PosRat.one; rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]; exact PosRat.lt_of_lt_of_le (w.strictMono PosRat.halfOne_lt_one) hw
  · rw [if_neg hw]; exact betaFreeBridge_subOne k w
inductive FanStep : Type
  | dupLam   (w : PosHomeo) : FanStep
  | dupCommN (w : PosHomeo) : FanStep
  | dupCommP (w : PosHomeo) : FanStep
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
def findOpNode (nodes : List OpNode) (nid : Nat) : Option OpNode := nodes.find? (fun nd => nd.id == nid)
inductive OpPlug where | port (ep : PortEndpoint) | var (dbIdx : Nat)
structure OpCompileState where
  nodes      : List OpNode
  wires      : List OpWire
  nextId     : Nat
  nextOrigin : Nat
def OpCompileState.addNode (st : OpCompileState) (tag : NodeTag) (orig : Nat) : OpCompileState × Nat :=
  let nid := st.nextId; let nd : OpNode := ⟨nid, tag, orig, PosHomeo.id, 0, []⟩
  (⟨nd :: st.nodes, st.wires, nid + 1,
    if orig = 0 then st.nextOrigin else max st.nextOrigin (orig + 1)⟩, nid)
def OpCompileState.addWire (st : OpCompileState) (src dst : PortEndpoint) (w : PosHomeo) : OpCompileState := { st with wires := ⟨src, dst, w⟩ :: st.wires }
def wireVarUsesOp (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : OpCompileState) : OpCompileState := match uses with
  | [] =>
    let (st1, eid) := st.addNode (.negTag .eraNeg) 0
    st1.addWire srcEp (.node eid .p0) PosHomeo.id
  | [(ep, k)] => st.addWire srcEp ep (iterateHomeo genx k)
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin; let (st1, dupId) := st.addNode (.negTag .dupNeg) orig; let st2 := st1.addWire srcEp (.node dupId .p0) PosHomeo.id; let st3 := st2.addWire (.node dupId .p1) ep1 (iterateHomeo genx k1)
    wireVarUsesOp (.node dupId .p2) rest st3
def compileOpRec (t : UTLC) (st : OpCompileState) : OpPlug × List (Nat × PortEndpoint × Nat) × OpCompileState := match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0; let (bodyPlug, bodyEnv, st2) := compileOpRec body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep => (bodyEnv, st2.addWire ep (.node lid .p2) PosHomeo.id)
      | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none); let freeEnv := envWithBody.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1)); let st4 := wireVarUsesOp (.node lid .p1) boundUses st3
    (.port (.node lid .p0), freeEnv, st4)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0; let (fnPlug, fnEnv, st2) := compileOpRec fn st1; let (argPlug, argEnv, st3) := compileOpRec arg st2
    let (env1, st4) := match fnPlug with
      | .port ep => (fnEnv, st3.addWire ep (.node aid .p0) PosHomeo.id)
      | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with
      | .port ep => (argEnv, st4.addWire ep (.node aid .p1) PosHomeo.id)
      | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2), env1 ++ env2, st5)
def translateOpNet (ct : ClosedTerm) : OpNet :=
  let st0 : OpCompileState := ⟨[], [], 0, 1⟩; let res := compileOpRec ct.term st0
  let stFinal := match res.1 with
    | .port ep => res.2.2.addWire ep .root PosHomeo.id
    | .var _ => res.2.2
  ⟨stFinal.nodes, stFinal.wires, stFinal.nextId, stFinal.nextOrigin, 0⟩
inductive PNKind where | ann | comm deriving DecidableEq, Repr
def removeOpNodes (uid vid : Nat) (ns : List OpNode) : List OpNode := ns.filter fun nd => nd.id != uid && nd.id != vid
def removeMainOpWire (uid vid : Nat) (ws : List OpWire) : List OpWire := ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)
def remapOpWires (f : PortEndpoint → PortEndpoint) (ws : List OpWire) : List OpWire := ws.map fun e => ⟨f e.src, f e.dst, e.weight⟩
def detachAux4 (uid vid : Nat) (ep : PortEndpoint) : PortEndpoint := if ep == .node uid .p1 then .sock 0 else if ep == .node uid .p2 then .sock 1 else if ep == .node vid .p1 then .sock 2 else if ep == .node vid .p2 then .sock 3 else ep
def contractOneSocketOp (sid : Nat) (ws : List OpWire) : List OpWire :=
  let s := PortEndpoint.sock sid; let inc := ws.find? fun e => e.dst == s
  let out := ws.find? fun e => e.src == s
  let rest := ws.filter fun e => e.src != s && e.dst != s
  match inc, out with
  | some e1, some e2 =>
    if e1.src == s || e2.dst == s then rest
    else ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ :: rest
  | _, _ => rest
def contractSockets4Op (ws : List OpWire) : List OpWire := contractOneSocketOp 3 (contractOneSocketOp 2 (contractOneSocketOp 1 (contractOneSocketOp 0 ws)))
def stepOpStage1 (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) : OpNet × Option PNKind := match findOpNode net.nodes uid, findOpNode net.nodes vid, net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeOpNodes uid vid net.nodes; let baseWires := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires); let w := em.weight
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg => (⟨baseNodes, baseWires, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .app =>
      let e1 := net.nextId; let e2 := net.nextId + 1; let ns := ⟨e1, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: ⟨e2, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: baseNodes; let ws := ⟨.sock 2, .node e1 .p0, PosHomeo.id⟩ :: ⟨.node e2 .p0, .sock 3, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1; let ns := ⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: ⟨e2, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: baseNodes; let ws := ⟨.node e1 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node e2 .p0, .sock 3, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1; let ns := ⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: ⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: baseNodes; let ws := ⟨.node e1 .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1; let ns := ⟨e1, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: ⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: baseNodes; let ws := ⟨.sock 0, .node e1 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .app =>
      let B := bridgeOf net.eventClock w; let ws := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires
      (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .dupNeg =>
      if w.fwd u.fanPt = v.fanPt then
        let ws := ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires
        (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .ann)
      else
        let wN := PosHomeo.comp v.fanWire w.inv; let wP := PosHomeo.comp u.fanWire w; let tN := FanStep.dupCommN w :: v.tower; let tP := FanStep.dupCommP w :: u.tower; let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3; let ns := ⟨cn0, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ :: ⟨cn1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ :: ⟨cp0, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ :: ⟨cp1, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ :: baseNodes; let ws := ⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩ :: ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩ :: ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ :: ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ :: baseWires
        (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .comm)
    | .posTag .dupPos, .negTag .app =>
      let wNew := PosHomeo.comp u.fanWire w; let tNew := FanStep.dupCommP w :: u.tower; let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3; let ns := ⟨a0, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨a1, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨fN, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ :: ⟨fP, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩ :: baseNodes; let ws := ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ :: ⟨.sock 2, .node fN .p0, PosHomeo.id⟩ :: ⟨.node fP .p0, .sock 3, PosHomeo.id⟩ :: ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩ :: ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩ :: ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩ :: ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .dupNeg =>
      let wNew := dupLamFan v.fanWire w; let tNew := FanStep.dupLam w :: v.tower; let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3; let ns := ⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ :: ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ :: baseNodes; let ws := ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ :: ⟨.node fP .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node fN .p0, PosHomeo.id⟩ :: ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ :: ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ :: ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ :: ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none)
    | _, _ => (net, none)
  | _, _, _ => (net, none)
def stepOpNet (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) : OpNet × Option PNKind :=
  let (st1, pn) := stepOpStage1 bridgeOf net uid vid
  ({ st1 with wires := contractSockets4Op st1.wires }, pn)
def runOpSched (bridgeOf : Nat → PosHomeo → PosHomeo) : OpNet → List (Nat × Nat) → OpNet × List (Option PNKind)
  | net, [] => (net, [])
  | net, (uid, vid) :: rest =>
    let (net1, pn) := stepOpNet bridgeOf net uid vid; let (netF, pns) := runOpSched bridgeOf net1 rest
    (netF, pn :: pns)
structure OpNetFreshWF (net : OpNet) : Prop where
  idLt   : ∀ nd ∈ net.nodes, nd.id < net.nextId
  nodup  : ∀ u ∈ net.nodes, ∀ v ∈ net.nodes, u.id = v.id → u = v
  noSock : ∀ e ∈ net.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt : ∀ e ∈ net.wires, (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId)
private theorem mem_of_find?_eq_some {α : Type} {l : List α} {p : α → Bool} {a : α} (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
    simp only [List.find?] at h
    cases hpx : p x with
    | true => rw [hpx] at h; cases h; exact ⟨List.mem_cons_self .., hpx⟩
    | false => rw [hpx] at h; obtain ⟨hm, hp⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, hp⟩
theorem contractOneSocketOp_rel (sid : Nat) (ws : List OpWire) (R : PortEndpoint → PortEndpoint → PosHomeo → Prop) (htrans : ∀ a c w1 w2, R a (.sock sid) w1 → R (.sock sid) c w2 → R a c (PosHomeo.comp w1 w2)) (hws : ∀ e ∈ ws, R e.src e.dst e.weight) : ∀ e ∈ contractOneSocketOp sid ws, R e.src e.dst e.weight := by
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
      · rw [if_neg hloop]; intro e he; rcases List.mem_cons.mp he with rfl | hrest
        · obtain ⟨h1m, h1b⟩ := mem_of_find?_eq_some hinc; obtain ⟨h2m, h2b⟩ := mem_of_find?_eq_some hout; have h1d : e1.dst = .sock sid := beq_iff_eq.mp h1b; have h2s : e2.src = .sock sid := beq_iff_eq.mp h2b; exact htrans e1.src e2.dst e1.weight e2.weight (h1d ▸ hws e1 h1m) (h2s ▸ hws e2 h2m)
        · exact hws e (List.mem_filter.mp hrest).1
theorem contractSockets4Op_rel (ws : List OpWire) (R : PortEndpoint → PortEndpoint → PosHomeo → Prop) (htrans : ∀ s a c w1 w2, R a (.sock s) w1 → R (.sock s) c w2 → R a c (PosHomeo.comp w1 w2)) (hws : ∀ e ∈ ws, R e.src e.dst e.weight) : ∀ e ∈ contractSockets4Op ws, R e.src e.dst e.weight := contractOneSocketOp_rel 3 _ R (htrans 3) (contractOneSocketOp_rel 2 _ R (htrans 2) (contractOneSocketOp_rel 1 _ R (htrans 1) (contractOneSocketOp_rel 0 _ R (htrans 0) hws)))
private theorem contractOneSocketOp_no_sid (sid : Nat) (ws : List OpWire) : ∀ e ∈ contractOneSocketOp sid ws, e.src ≠ .sock sid ∧ e.dst ≠ .sock sid := by
  unfold contractOneSocketOp; dsimp only
  cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none => intro e he; have hf := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none => intro e he; have hf := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    | some e2 =>
      dsimp only
      by_cases hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true
      · rw [if_pos hloop]; intro e he; have hf := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      · rw [if_neg hloop]; intro e he; rcases List.mem_cons.mp he with rfl | hrest
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hloop; exact hloop
        · have hf := (List.mem_filter.mp hrest).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
private theorem contractSockets4Op_noSock (ws : List OpWire) (hge4 : ∀ e ∈ ws, ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) : ∀ e ∈ contractSockets4Op ws, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k := by
  intro e he k; have hkeep : ∀ (s : Nat) (ws' : List OpWire) (P : PortEndpoint → Prop), (∀ w ∈ ws', P w.src ∧ P w.dst) → ∀ w ∈ contractOneSocketOp s ws', P w.src ∧ P w.dst := fun s ws' P h => contractOneSocketOp_rel s ws' (fun a b _ => P a ∧ P b) (fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) h
  by_cases h3 : k = 3
  · subst h3; exact contractOneSocketOp_no_sid 3 _ e he
  · by_cases h2 : k = 2
    · subst h2; exact hkeep 3 _ (· ≠ .sock 2) (contractOneSocketOp_no_sid 2 _) e he
    · by_cases h1 : k = 1
      · subst h1; exact hkeep 3 _ (· ≠ .sock 1) (hkeep 2 _ (· ≠ .sock 1) (contractOneSocketOp_no_sid 1 _)) e he
      · by_cases h0 : k = 0
        · subst h0; exact hkeep 3 _ (· ≠ .sock 0) (hkeep 2 _ (· ≠ .sock 0) (hkeep 1 _ (· ≠ .sock 0) (contractOneSocketOp_no_sid 0 _))) e he
        · have hk4 : 4 ≤ k := by omega
          exact contractSockets4Op_rel ws (fun a b _ => a ≠ .sock k ∧ b ≠ .sock k) (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) (fun w hw => hge4 w hw k hk4) e he
private theorem contractSockets4Op_wireLt (ws : List OpWire) (bound : Nat) (hws : ∀ e ∈ ws, (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound)) : ∀ e ∈ contractSockets4Op ws, (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound) := contractSockets4Op_rel ws (fun a b _ => (∀ id sl, a = .node id sl → id < bound) ∧ (∀ id sl, b = .node id sl → id < bound)) (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) hws
private theorem mem_cons4 {α : Type} {a b c d x : α} {xs : List α} (h : x ∈ a :: b :: c :: d :: xs) : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x ∈ xs := by simp only [List.mem_cons] at h; exact h
private theorem findOpNode_eq_some_of_mem {net : OpNet} (hW : OpNetFreshWF net) {nd : OpNode} (hnd : nd ∈ net.nodes) : findOpNode net.nodes nd.id = some nd := by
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
  obtain ⟨nd0, hfind⟩ := hmem_find net.nodes hnd; obtain ⟨hnd0, hbeq⟩ := mem_of_find?_eq_some hfind; have heq : nd0 = nd := hW.nodup nd0 hnd0 nd hnd (beq_iff_eq.mp hbeq); subst heq; exact hfind
private theorem endpoint_ne_of_id_ne {a b : Nat} {sl1 sl2 : PortSlot} (h : a ≠ b) : PortEndpoint.node a sl1 ≠ .node b sl2 := fun hc => h (by cases hc; rfl)
private theorem count_comm_append (l1 l2 : List (Option PNKind)) : (l1 ++ l2).count (some .comm) = l1.count (some .comm) + l2.count (some .comm) := by
  induction l1 with
  | nil => simp
  | cons a r ih =>
    simp only [List.cons_append, List.count_cons, ih]
    cases a == some PNKind.comm <;> simp [Nat.add_comm, Nat.add_left_comm]
/-! ============================================================================ SECTION 2: Gauge-Invariant Operational `(H1)` Typing & `ValidNBH1LoopTrace` ============================================================================ -/
def RightmostLt (u v : PosHomeo) (r : PosRat) : Prop := (∀ t : PosRat, r ≤ t → u.fwd t = v.fwd t) ∧ ∃ a : PosRat, a < r ∧ ∀ t : PosRat, a < t → t < r → u.fwd t < v.fwd t
def RightmostLe (u v : PosHomeo) : Prop := (∀ t : PosRat, u.fwd t = v.fwd t) ∨ ∃ r : PosRat, RightmostLt u v r
theorem not_rightmostLe_of_rightmostLt_rev {u v : PosHomeo} {r : PosRat} (hrev : RightmostLt v u r) : ¬ RightmostLe u v := by
  intro hle; rcases hrev with ⟨hge, a, har, hlt⟩
  rcases hle with heq | ⟨r', hge', a', ha'r', hlt'⟩
  · have hm := PosRat.lt_mid har; have h1 := hlt (PosRat.mid a r) hm.1 hm.2; rw [heq (PosRat.mid a r)] at h1; exact PosRat.lt_irrefl _ h1
  · rcases PosRat.lt_trich r r' with hrr' | rfl | hr'r
    · let lo := PosRat.max r a'; have hlo : lo < r' := PosRat.max_lt_iff.mpr ⟨hrr', ha'r'⟩; have hm := PosRat.lt_mid hlo; have h1 := hlt' (PosRat.mid lo r') (PosRat.lt_of_le_of_lt (PosRat.right_le_max r a') hm.1) hm.2; have h2 := hge (PosRat.mid lo r') (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max r a') hm.1)); rw [h2] at h1; exact PosRat.lt_irrefl _ h1
    · let lo := PosRat.max a a'; have hlo : lo < r := PosRat.max_lt_iff.mpr ⟨har, ha'r'⟩; have hm := PosRat.lt_mid hlo; have h1 := hlt (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.left_le_max a a') hm.1) hm.2; have h2 := hlt' (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.right_le_max a a') hm.1) hm.2; exact PosRat.lt_irrefl _ (PosRat.lt_trans h1 h2)
    · let lo := PosRat.max r' a; have hlo : lo < r := PosRat.max_lt_iff.mpr ⟨hr'r, har⟩; have hm := PosRat.lt_mid hlo; have h1 := hlt (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.right_le_max r' a) hm.1) hm.2; have h2 := hge' (PosRat.mid lo r) (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max r' a) hm.1)); rw [h2] at h1; exact PosRat.lt_irrefl _ h1
theorem theorem_nbDiscardLow_vs_bfDiscard_asymmetry : (∀ w : PosHomeo, w.fwd PosRat.one ≤ PosRat.one → RightmostLe w PosHomeo.id → (∀ t : PosRat, (PosHomeo.comp genx (nativeBetaBridge w)).fwd t = w.fwd t) ∧ RightmostLe (PosHomeo.comp genx (nativeBetaBridge w)) PosHomeo.id) ∧ (∀ t : PosRat, (PosHomeo.comp (iterateHomeo genx 2) (betaFreeBridge genX)).fwd t = genKII.fwd t) ∧ RightmostLt PosHomeo.id genKII PosRat.one ∧ ¬ RightmostLe genKII PosHomeo.id := by
  have hnb : ∀ w : PosHomeo, w.fwd PosRat.one ≤ PosRat.one → RightmostLe w PosHomeo.id → (∀ t : PosRat, (PosHomeo.comp genx (nativeBetaBridge w)).fwd t = w.fwd t) ∧
      RightmostLe (PosHomeo.comp genx (nativeBetaBridge w)) PosHomeo.id := by
    intro w hw1 hrm; have heq : ∀ t : PosRat, (PosHomeo.comp genx (nativeBetaBridge w)).fwd t = w.fwd t := by intro t; unfold nativeBetaBridge; rw [if_pos hw1]; change w.fwd (genX.fwd (genx.fwd t)) = w.fwd t; rw [genX_genx]
    refine ⟨heq, ?_⟩
    rcases hrm with hid | ⟨r, hge, a, har, hlt⟩
    · left; intro t; rw [heq, hid]
    · right; refine ⟨r, fun t ht => by rw [heq]; exact hge t ht, a, har, fun t h1 h2 => by rw [heq]; exact hlt t h1 h2⟩
  have hkii_fix : FixesGeOne genKII := by intro t ht; change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))) = t; rw [genx_eval_ge_one ht, genx_eval_ge_one (PosRat.le_of_lt (PosRat.one_lt_addNat_one t)), liftHomeo_eval_addNat_one, genX_eval_addNat_one ht, genX_eval_addNat_one ht]
  have hkii_gt : RightmostLt PosHomeo.id genKII PosRat.one := by
    refine ⟨fun t ht => (hkii_fix t ht).symm, PosRat.halfOne, PosRat.halfOne_lt_one, fun t hht ht1 => ?_⟩
    change t < genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))); have h1dt : PosRat.one < PosRat.double t := PosRat.one_lt_double_of_halfOne_lt hht; have hdt2 : PosRat.double t ≤ PosRat.two := PosRat.double_le_two_iff.mpr (PosRat.le_of_lt ht1); rw [genx_eval_le_one (PosRat.le_of_lt ht1), genx_eval_ge_one (PosRat.le_of_lt h1dt), liftHomeo_eval_addNat_one, genX_eval_le_two hdt2, PosRat.half_double]; have h1t2 : PosRat.addNat 1 t ≤ PosRat.two := by rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt ht1)
    rw [genX_eval_le_two h1t2, ← PosRat.double_lt_double, PosRat.double_half]; refine Quotient.inductionOn t (fun a ht1 => ?_) ht1; change decide (1 * a.den ≤ a.num * 1) = false at ht1; rw [decide_eq_false_iff_not] at ht1; change decide ((1 * a.den + a.num) * a.den ≤ (2 * a.num) * a.den) = false; rw [decide_eq_false_iff_not]; intro hle; have := Nat.le_of_mul_le_mul_right hle a.hden; omega
  exact ⟨hnb, fun _ => rfl, hkii_gt, not_rightmostLe_of_rightmostLt_rev hkii_gt⟩
def PointwiseEq (u v : PosHomeo) : Prop := ∀ t : PosRat, u.fwd t = v.fwd t
def H1Ok (w : PosHomeo) : Prop := FixesGeOne w ∧ RightmostLe w PosHomeo.id
theorem h1Ok_of_pointwiseEq {u v : PosHomeo} (heq : PointwiseEq u v) (hu : H1Ok u) : H1Ok v := by
  refine ⟨fun t ht => by rw [← heq t]; exact hu.1 t ht, ?_⟩
  rcases hu.2 with hid | ⟨r, hge, a, har, hlt⟩
  · left; intro t; rw [← heq t]; exact hid t
  · right; exact ⟨r, fun t ht => by rw [← heq t]; exact hge t ht, a, har, fun t h1 h2 => by rw [← heq t]; exact hlt t h1 h2⟩
theorem h1Ok_id : H1Ok PosHomeo.id := ⟨fun _ _ => rfl, Or.inl (fun _ => rfl)⟩
theorem h1Ok_ne_genKII {w : PosHomeo} (hw : H1Ok w) : ¬ PointwiseEq w genKII := by intro heq; exact theorem_nbDiscardLow_vs_bfDiscard_asymmetry.2.2.2 (h1Ok_of_pointwiseEq heq hw).2
inductive SpineGauge where
  | active (g : PosHomeo)
  | loop   (lid : Nat)
  | hoBody (aid : Nat)
  | off
def H1GaugeRel : SpineGauge → SpineGauge → PosHomeo → Prop
  | .active ga, .active gb, w => H1Ok (PosHomeo.comp (PosHomeo.comp ga.inv w) gb)
  | .loop l1,   .loop l2,   w => l1 = l2 ∧ H1Ok w
  | .hoBody a1, .hoBody a2, w => a1 = a2 ∧ PointwiseEq w PosHomeo.id
  | .off,       .off,       _ => True
  | _,          _,          _ => False
structure NBH1Cert (net : OpNet) (rootId : Nat) where
  gauge   : PortEndpoint → SpineGauge
  rootSrc : gauge (.node rootId .p1) = .active PosHomeo.id
  rootDst : gauge (.node rootId .p2) = .active PosHomeo.id
  wireOk  : ∀ e ∈ net.wires, H1GaugeRel (gauge e.src) (gauge e.dst) e.weight
def HasNBH1Typing (net : OpNet) (rootId : Nat) : Prop := Nonempty (NBH1Cert net rootId)
theorem theorem_nbH1Typing_implies_loop_H1 {net : OpNet} {rootId : Nat} (hH1 : HasNBH1Typing net rootId) {e : OpWire} (he : e ∈ net.wires) (hsrc : e.src = .node rootId .p1) (hdst : e.dst = .node rootId .p2) : FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII := by rcases hH1 with ⟨C⟩; have hw := C.wireOk e he; rw [hsrc, hdst, C.rootSrc, C.rootDst] at hw; have hok : H1Ok e.weight := h1Ok_of_pointwiseEq (fun _ => rfl) hw; exact ⟨hok.1, hok.2, h1Ok_ne_genKII hok⟩
structure NBH1LoopCert (net : OpNet) where
  gauge  : PortEndpoint → SpineGauge
  wireOk : ∀ e ∈ net.wires, H1GaugeRel (gauge e.src) (gauge e.dst) e.weight
def HasNBH1LoopTyping (net : OpNet) : Prop := Nonempty (NBH1LoopCert net)
theorem nbH1LoopCert_to_nbH1Typing_of_loop {net : OpNet} (C : NBH1LoopCert net) {lid : Nat} (h1 : C.gauge (.node lid .p1) = .loop lid) (h2 : C.gauge (.node lid .p2) = .loop lid) : HasNBH1Typing net lid ∧ ∀ e ∈ net.wires, e.src = .node lid .p1 → e.dst = .node lid .p2 → FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII := by
  let g' : PortEndpoint → SpineGauge := fun ep =>
    match C.gauge ep with
    | .loop l => if l = lid then .active PosHomeo.id else .loop l
    | g => g
  have hC' : NBH1Cert net lid :=
    ⟨g', by simp [g', h1], by simp [g', h2], fun e he => by
      have hw := C.wireOk e he; dsimp only [g']
      cases hs : C.gauge e.src <;> cases hd : C.gauge e.dst <;> rw [hs, hd] at hw
      · exact hw
      · cases hw
      · cases hw
      · cases hw
      · cases hw
      · rcases hw with ⟨rfl, hok⟩
        rename_i l
        by_cases hl : l = lid
        · simp only [hl, ↓reduceIte]; exact h1Ok_of_pointwiseEq (fun _ => rfl) hok
        · simp only [hl, ↓reduceIte]; exact ⟨rfl, hok⟩
      · cases hw
      · cases hw
      · cases hw
      · cases hw
      · exact hw
      · cases hw
      · cases hw
      · cases hw
      · cases hw
      · trivial⟩
  exact ⟨⟨hC'⟩, fun e he hs hd => theorem_nbH1Typing_implies_loop_H1 ⟨hC'⟩ he hs hd⟩
inductive ValidNBH1StepLoop (net : OpNet) (C : NBH1LoopCert net) (uid vid : Nat) : Prop
  | offSpine (u v : OpNode) (em : OpWire) : findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v → net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em → ((u.tag = .posTag .eraPos ∧ (v.tag = .negTag .eraNeg ∨ v.tag = .negTag .app ∨ v.tag = .negTag .dupNeg)) ∨ ((u.tag = .posTag .lam ∨ u.tag = .posTag .dupPos) ∧ v.tag = .negTag .eraNeg) ∨ (u.tag = .posTag .lam ∧ v.tag = .negTag .app)) → C.gauge (.node uid .p1) = .off → C.gauge (.node uid .p2) = .off → C.gauge (.node vid .p1) = .off → C.gauge (.node vid .p2) = .off → ValidNBH1StepLoop net C uid vid
  | varPassBeta (u v : OpNode) (em : OpWire) (g : PosHomeo) : findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v → net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em → u.tag = .posTag .lam → v.tag = .negTag .app → C.gauge (.node vid .p1) = .active g → C.gauge (.node uid .p1) = .active (PosHomeo.comp (nativeBetaBridge em.weight) g) → C.gauge (.node uid .p2) = .off → C.gauge (.node vid .p2) = .off → ValidNBH1StepLoop net C uid vid
  | doubleShiftDiscardBeta (u v : OpNode) (em : OpWire) : findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v → net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em → u.tag = .posTag .lam → v.tag = .negTag .app → PointwiseEq em.weight genX → C.gauge (.node uid .p1) = .off → C.gauge (.node vid .p1) = .off → C.gauge (.node uid .p2) = .active (iterateHomeo genX 2) → C.gauge (.node vid .p2) = .active PosHomeo.id → ValidNBH1StepLoop net C uid vid
  | dupAnn (u v : OpNode) (em : OpWire) : findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v → net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em → u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg → em.weight.fwd u.fanPt = v.fanPt → ((C.gauge (.node uid .p1) = C.gauge (.node uid .p0) ∧ C.gauge (.node vid .p1) = C.gauge (.node vid .p0)) ∨ (C.gauge (.node uid .p1) = .off ∧ C.gauge (.node vid .p1) = .off)) → ((C.gauge (.node uid .p2) = C.gauge (.node uid .p0) ∧ C.gauge (.node vid .p2) = C.gauge (.node vid .p0)) ∨ (C.gauge (.node uid .p2) = .off ∧ C.gauge (.node vid .p2) = .off)) → ValidNBH1StepLoop net C uid vid
  | dupLam (u v : OpNode) (em : OpWire) : findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v → net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em → u.tag = .posTag .lam → v.tag = .negTag .dupNeg → (C.gauge (.node vid .p1) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p1) = .off) → (C.gauge (.node vid .p2) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p2) = .off) → ValidNBH1StepLoop net C uid vid
  | dupLoopLam (u v : OpNode) (em : OpWire) : findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v → net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em → u.tag = .posTag .lam → v.tag = .negTag .dupNeg → C.gauge (.node uid .p1) = .loop uid → C.gauge (.node uid .p2) = .loop uid → (C.gauge (.node vid .p1) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p1) = .off) → (C.gauge (.node vid .p2) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p2) = .off) → ValidNBH1StepLoop net C uid vid
  | dupLoopAnn (u v : OpNode) (em : OpWire) (lid l0 l1 : Nat) : findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v → net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em → u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg → em.weight.fwd u.fanPt = v.fanPt → C.gauge (.node uid .p0) = .loop lid → C.gauge (.node vid .p0) = .loop lid → C.gauge (.node uid .p1) = .loop l0 → C.gauge (.node vid .p1) = .loop l0 → C.gauge (.node uid .p2) = .loop l1 → C.gauge (.node vid .p2) = .loop l1 → ValidNBH1StepLoop net C uid vid
  | dupApp (u v : OpNode) (em : OpWire) : findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v → net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em → u.tag = .posTag .dupPos → v.tag = .negTag .app → (C.gauge (.node uid .p1) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p1) = .off) → (C.gauge (.node uid .p2) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p2) = .off) → ValidNBH1StepLoop net C uid vid
  | dupComm (u v : OpNode) (em : OpWire) : findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v → net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em → u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg → em.weight.fwd u.fanPt ≠ v.fanPt → (C.gauge (.node uid .p1) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p1) = .off) → (C.gauge (.node uid .p2) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p2) = .off) → (C.gauge (.node vid .p1) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p1) = .off) → (C.gauge (.node vid .p2) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p2) = .off) → ValidNBH1StepLoop net C uid vid
  | offLoopBeta (u v : OpNode) (em : OpWire) : findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v → net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em → u.tag = .posTag .lam → v.tag = .negTag .app → C.gauge (.node uid .p1) = .loop uid → C.gauge (.node uid .p2) = .loop uid → C.gauge (.node vid .p1) = .off → C.gauge (.node vid .p2) = .off → (∀ ep, ep ≠ .node uid .p1 → ep ≠ .node uid .p2 → C.gauge ep ≠ .loop uid) → ValidNBH1StepLoop net C uid vid
def ValidNBH1LoopTrace : OpNet → List (Nat × Nat) → Prop
  | net, [] => HasNBH1LoopTyping net
  | net, (uid, vid) :: rest => ∃ C : NBH1LoopCert net, ValidNBH1StepLoop net C uid vid ∧ ValidNBH1LoopTrace (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1 rest
theorem validNBH1LoopTrace_append {net : OpNet} {s1 s2 : List (Nat × Nat)} (h1 : ValidNBH1LoopTrace net s1) (h2 : ValidNBH1LoopTrace (runOpSched (fun _ => nativeBetaBridge) net s1).1 s2) : ValidNBH1LoopTrace net (s1 ++ s2) := by
  induction s1 generalizing net with
  | nil => exact h2
  | cons p rest ih => rcases p with ⟨uid, vid⟩; rcases h1 with ⟨C, hstep, hrest⟩; exact ⟨C, hstep, ih hrest h2⟩
theorem runOpSched_append (br : Nat → PosHomeo → PosHomeo) (net : OpNet) (s1 s2 : List (Nat × Nat)) : runOpSched br net (s1 ++ s2) =
      let r1 := runOpSched br net s1; let r2 := runOpSched br r1.1 s2
      (r2.1, r1.2 ++ r2.2) := by
  induction s1 generalizing net with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨uid, vid⟩; simp only [List.cons_append, runOpSched, ih]
/-! ============================================================================ SECTION 3: `PortLinear`, `CleanOpState`, Structural Step Engine, Universal `theorem_translateOpNet_cleanOpState`, & `NoAuxWires` ============================================================================ -/
def PortLinear (ws : List OpWire) : Prop := (∀ e1 ∈ ws, ∀ e2 ∈ ws, e1.src = e2.src → e1 = e2) ∧ (∀ e1 ∈ ws, ∀ e2 ∈ ws, e1.dst = e2.dst → e1 = e2)
theorem find?_wire_of_portLinear {ws : List OpWire} (hPL : PortLinear ws) {e : OpWire} (he : e ∈ ws) : ws.find? (fun x => x.src == e.src && x.dst == e.dst) = some e := by
  have hex : ∀ (l : List OpWire), e ∈ l → ∃ e0, l.find? (fun x => x.src == e.src && x.dst == e.dst) = some e0 := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a r ih =>
      rcases List.mem_cons.mp hl with rfl | hr
      · exact ⟨e, by simp [List.find?]⟩
      · simp only [List.find?]
        cases ha : (a.src == e.src && a.dst == e.dst) with
        | true => exact ⟨a, rfl⟩
        | false => exact ih hr
  obtain ⟨e0, hfind⟩ := hex ws he; obtain ⟨he0, hb⟩ := mem_of_find?_eq_some hfind; simp only [Bool.and_eq_true, beq_iff_eq] at hb; have heq : e0 = e := hPL.1 e0 he0 e he hb.1; subst heq; exact hfind
theorem find?_src_of_portLinear {ws : List OpWire} (hPL : PortLinear ws) {e : OpWire} (he : e ∈ ws) : ws.find? (fun x => x.src == e.src) = some e := by
  have hex : ∀ (l : List OpWire), e ∈ l → ∃ e0, l.find? (fun x => x.src == e.src) = some e0 := by
    intro l hl; induction l with
    | nil => cases hl
    | cons a r ih =>
      rcases List.mem_cons.mp hl with rfl | hr
      · exact ⟨e, by simp [List.find?]⟩
      · simp only [List.find?]; cases ha : (a.src == e.src) with | true => exact ⟨a, rfl⟩ | false => exact ih hr
  obtain ⟨e0, hfind⟩ := hex ws he; obtain ⟨he0, hb⟩ := mem_of_find?_eq_some hfind; have heq : e0 = e := hPL.1 e0 he0 e he (beq_iff_eq.mp hb); subst heq; exact hfind
theorem find?_dst_of_portLinear {ws : List OpWire} (hPL : PortLinear ws) {e : OpWire} (he : e ∈ ws) : ws.find? (fun x => x.dst == e.dst) = some e := by
  have hex : ∀ (l : List OpWire), e ∈ l → ∃ e0, l.find? (fun x => x.dst == e.dst) = some e0 := by
    intro l hl; induction l with
    | nil => cases hl
    | cons a r ih =>
      rcases List.mem_cons.mp hl with rfl | hr
      · exact ⟨e, by simp [List.find?]⟩
      · simp only [List.find?]; cases ha : (a.dst == e.dst) with | true => exact ⟨a, rfl⟩ | false => exact ih hr
  obtain ⟨e0, hfind⟩ := hex ws he; obtain ⟨he0, hb⟩ := mem_of_find?_eq_some hfind; have heq : e0 = e := hPL.2 e0 he0 e he (beq_iff_eq.mp hb); subst heq; exact hfind
theorem contractOneSocketOp_pair {sid : Nat} {ws : List OpWire} (hPL : PortLinear ws) {e1 e2 : OpWire} (he1 : e1 ∈ ws) (he2 : e2 ∈ ws) (hd1 : e1.dst = .sock sid) (hs1 : e1.src ≠ .sock sid) (hs2 : e2.src = .sock sid) (hd2 : e2.dst ≠ .sock sid) : PortLinear (contractOneSocketOp sid ws) ∧ (∀ e, e ∈ contractOneSocketOp sid ws ↔ e = ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ ∨ (e ∈ ws ∧ e.src ≠ .sock sid ∧ e.dst ≠ .sock sid)) := by
  have hf1 : ws.find? (fun e => e.dst == .sock sid) = some e1 := (by rw [← hd1]; exact find?_dst_of_portLinear hPL he1); have hf2 : ws.find? (fun e => e.src == .sock sid) = some e2 := (by rw [← hs2]; exact find?_src_of_portLinear hPL he2); have hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = false := (by simp [hs1, hd2]); have heq : contractOneSocketOp sid ws = ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ ::
        ws.filter (fun e => e.src != PortEndpoint.sock sid && e.dst != PortEndpoint.sock sid) := by
    unfold contractOneSocketOp; dsimp only; rw [hf1, hf2]; dsimp only; rw [hloop]; rfl
  have hmem : ∀ e, e ∈ contractOneSocketOp sid ws ↔ e = ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ ∨
      (e ∈ ws ∧ e.src ≠ .sock sid ∧ e.dst ≠ .sock sid) := by
    intro e; rw [heq]; simp only [List.mem_cons, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨?_, ?_⟩, hmem⟩
  · intro a ha b hb hsrc; rcases (hmem a).mp ha with rfl | ⟨haw, has, had⟩ <;> rcases (hmem b).mp hb with rfl | ⟨hbw, hbs, hbd⟩
    · rfl
    · have := hPL.1 e1 he1 b hbw hsrc; rw [this] at hd1; exact False.elim (hbd hd1)
    · have := hPL.1 a haw e1 he1 hsrc; rw [← this] at hd1; exact False.elim (had hd1)
    · exact hPL.1 a haw b hbw hsrc
  · intro a ha b hb hdst; rcases (hmem a).mp ha with rfl | ⟨haw, has, had⟩ <;> rcases (hmem b).mp hb with rfl | ⟨hbw, hbs, hbd⟩
    · rfl
    · have := hPL.2 e2 he2 b hbw hdst; rw [this] at hs2; exact False.elim (hbs hs2)
    · have := hPL.2 a haw e2 he2 hdst; rw [← this] at hs2; exact False.elim (has hs2)
    · exact hPL.2 a haw b hbw hdst
theorem contractOneSocketOp_unused {sid : Nat} {ws : List OpWire} (hno : ∀ e ∈ ws, e.src ≠ .sock sid ∧ e.dst ≠ .sock sid) : contractOneSocketOp sid ws = ws := by
  have hf1 : ws.find? (fun e => e.dst == .sock sid) = none := by
    cases h : ws.find? (fun e => e.dst == .sock sid) with
    | none => rfl
    | some e => obtain ⟨he, hb⟩ := mem_of_find?_eq_some h; exact False.elim ((hno e he).2 (beq_iff_eq.mp hb))
  have hfilt : ∀ l : List OpWire, (∀ e ∈ l, e.src ≠ .sock sid ∧ e.dst ≠ .sock sid) →
      l.filter (fun e => e.src != PortEndpoint.sock sid && e.dst != PortEndpoint.sock sid) = l := by
    intro l hl; induction l with
    | nil => rfl
    | cons a r ih => have ha := hl a (List.mem_cons_self ..); have hb : (a.src != PortEndpoint.sock sid && a.dst != PortEndpoint.sock sid) = true := (by simp [ha.1, ha.2]); simp only [List.filter, hb]; exact congrArg (a :: ·) (ih (fun e he => hl e (List.mem_cons_of_mem _ he)))
  unfold contractOneSocketOp; dsimp only; rw [hf1]; exact hfilt ws hno
private theorem detachAux4_ne_sock_of_ge4 (uid vid : Nat) (ep : PortEndpoint) (k : Nat) (hk : 4 ≤ k) (h : ep ≠ .sock k) : detachAux4 uid vid ep ≠ .sock k := by
  unfold detachAux4
  split; · intro hc; cases hc; omega
  · split; · intro hc; cases hc; omega
    · split; · intro hc; cases hc; omega
      · split; · intro hc; cases hc; omega
        · exact h
private theorem detachAux4_inj (uid vid : Nat) (_hne : uid ≠ vid) (ep1 ep2 : PortEndpoint) (h1 : ∀ k, ep1 ≠ .sock k) (h2 : ∀ k, ep2 ≠ .sock k) (heq : detachAux4 uid vid ep1 = detachAux4 uid vid ep2) : ep1 = ep2 := by
  unfold detachAux4 at heq
  by_cases a0 : ep1 == .node uid .p1 <;> by_cases b0 : ep2 == .node uid .p1
  · exact (beq_iff_eq.mp a0).trans (beq_iff_eq.mp b0).symm
  · rw [if_pos a0, if_neg b0] at heq
    split at heq
    · cases heq
    · split at heq
      · cases heq
      · split at heq
        · cases heq
        · exact False.elim (h2 0 heq.symm)
  · rw [if_neg a0, if_pos b0] at heq
    split at heq
    · cases heq
    · split at heq
      · cases heq
      · split at heq
        · cases heq
        · exact False.elim (h1 0 heq)
  · rw [if_neg a0, if_neg b0] at heq
    by_cases a1 : ep1 == .node uid .p2 <;> by_cases b1 : ep2 == .node uid .p2
    · exact (beq_iff_eq.mp a1).trans (beq_iff_eq.mp b1).symm
    · rw [if_pos a1, if_neg b1] at heq
      split at heq
      · cases heq
      · split at heq
        · cases heq
        · exact False.elim (h2 1 heq.symm)
    · rw [if_neg a1, if_pos b1] at heq
      split at heq
      · cases heq
      · split at heq
        · cases heq
        · exact False.elim (h1 1 heq)
    · rw [if_neg a1, if_neg b1] at heq
      by_cases a2 : ep1 == .node vid .p1 <;> by_cases b2 : ep2 == .node vid .p1
      · exact (beq_iff_eq.mp a2).trans (beq_iff_eq.mp b2).symm
      · rw [if_pos a2, if_neg b2] at heq
        split at heq
        · cases heq
        · exact False.elim (h2 2 heq.symm)
      · rw [if_neg a2, if_pos b2] at heq
        split at heq
        · cases heq
        · exact False.elim (h1 2 heq)
      · rw [if_neg a2, if_neg b2] at heq
        by_cases a3 : ep1 == .node vid .p2 <;> by_cases b3 : ep2 == .node vid .p2
        · exact (beq_iff_eq.mp a3).trans (beq_iff_eq.mp b3).symm
        · rw [if_pos a3, if_neg b3] at heq; exact False.elim (h2 3 heq.symm)
        · rw [if_neg a3, if_pos b3] at heq; exact False.elim (h1 3 heq)
        · rw [if_neg a3, if_neg b3] at heq; exact heq
private theorem baseWires_portLinear {net : OpNet} (hW : OpNetFreshWF net) (hPL : PortLinear net.wires) (uid vid : Nat) (hne : uid ≠ vid) : PortLinear (remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)) := by
  constructor
  · intro a ha b hb hsrc; rcases List.mem_map.mp ha with ⟨a0, ha0f, rfl⟩
    rcases List.mem_map.mp hb with ⟨b0, hb0f, rfl⟩; have ha0 := (List.mem_filter.mp ha0f).1; have hb0 := (List.mem_filter.mp hb0f).1; have hs := detachAux4_inj uid vid hne a0.src b0.src (fun k => (hW.noSock a0 ha0 k).1) (fun k => (hW.noSock b0 hb0 k).1) hsrc; have heq := hPL.1 a0 ha0 b0 hb0 hs; subst heq; rfl
  · intro a ha b hb hdst; rcases List.mem_map.mp ha with ⟨a0, ha0f, rfl⟩
    rcases List.mem_map.mp hb with ⟨b0, hb0f, rfl⟩; have ha0 := (List.mem_filter.mp ha0f).1; have hb0 := (List.mem_filter.mp hb0f).1; have hd := detachAux4_inj uid vid hne a0.dst b0.dst (fun k => (hW.noSock a0 ha0 k).2) (fun k => (hW.noSock b0 hb0 k).2) hdst; have heq := hPL.2 a0 ha0 b0 hb0 hd; subst heq; rfl
private theorem detachAux4_plain (uid vid : Nat) (ep : PortEndpoint) (h1 : ep ≠ .node uid .p1) (h2 : ep ≠ .node uid .p2) (h3 : ep ≠ .node vid .p1) (h4 : ep ≠ .node vid .p2) : detachAux4 uid vid ep = ep := by unfold detachAux4; simp [h1, h2, h3, h4]
private theorem portLinear_cons {e : OpWire} {ws : List OpWire} (hPL : PortLinear ws) (hs : ∀ x ∈ ws, x.src ≠ e.src) (hd : ∀ x ∈ ws, x.dst ≠ e.dst) : PortLinear (e :: ws) := by
  constructor
  · intro a ha b hb heq; rcases List.mem_cons.mp ha with rfl | har <;> rcases List.mem_cons.mp hb with rfl | hbr
    · rfl
    · exact False.elim (hs b hbr heq.symm)
    · exact False.elim (hs a har heq)
    · exact hPL.1 a har b hbr heq
  · intro a ha b hb heq; rcases List.mem_cons.mp ha with rfl | har <;> rcases List.mem_cons.mp hb with rfl | hbr
    · rfl
    · exact False.elim (hd b hbr heq.symm)
    · exact False.elim (hd a har heq)
    · exact hPL.2 a har b hbr heq
private theorem baseWires_lt {net : OpNet} (hW : OpNetFreshWF net) (uid vid : Nat) {e : OpWire} (he : e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)) : (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId) := by
  rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩; have hlt := hW.wireLt e0 (List.mem_filter.mp he0f).1; have haux : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) →
      ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId := by
    intro ep hep id sl hd; unfold detachAux4 at hd
    split at hd; · cases hd
    · split at hd; · cases hd
      · split at hd; · cases hd
        · split at hd; · cases hd
          · exact hep id sl hd
  exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩
private theorem baseWires_mem_of_untouched {net : OpNet} (uid vid : Nat) {e0 : OpWire} (he0 : e0 ∈ net.wires) (hnotM : ¬ (e0.src = .node uid .p0 ∧ e0.dst = .node vid .p0)) (hs : e0.src ≠ .node uid .p1 ∧ e0.src ≠ .node uid .p2 ∧ e0.src ≠ .node vid .p1 ∧ e0.src ≠ .node vid .p2) (hd : e0.dst ≠ .node uid .p1 ∧ e0.dst ≠ .node uid .p2 ∧ e0.dst ≠ .node vid .p1 ∧ e0.dst ≠ .node vid .p2) : e0 ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires) := by
  have hf : e0 ∈ removeMainOpWire uid vid net.wires := by
    refine List.mem_filter.mpr ⟨he0, ?_⟩
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    by_cases h1 : e0.src = .node uid .p0
    · right; intro h2; exact hnotM ⟨h1, h2⟩
    · left; exact h1
  have hm : (⟨detachAux4 uid vid e0.src, detachAux4 uid vid e0.dst, e0.weight⟩ : OpWire) ∈
      remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires) := List.mem_map.mpr ⟨e0, hf, rfl⟩
  rw [detachAux4_plain uid vid e0.src hs.1 hs.2.1 hs.2.2.1 hs.2.2.2, detachAux4_plain uid vid e0.dst hd.1 hd.2.1 hd.2.2.1 hd.2.2.2] at hm; exact hm
def PortBipartite (ws : List OpWire) : Prop := ∀ e1 ∈ ws, ∀ e2 ∈ ws, e1.src ≠ e2.dst
structure CleanOpState (net : OpNet) : Prop where
  wf  : OpNetFreshWF net
  pl  : PortLinear net.wires
  bip : PortBipartite net.wires
def NonSockBipartite (ws : List OpWire) : Prop := ∀ e1 ∈ ws, ∀ e2 ∈ ws, (∀ k : Nat, e1.src ≠ .sock k) → e1.src ≠ e2.dst
private theorem baseWires_bip {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (hne : uid ≠ vid) : PortBipartite (remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)) := by
  intro a ha b hb heq; rcases List.mem_map.mp ha with ⟨a0, ha0f, rfl⟩
  rcases List.mem_map.mp hb with ⟨b0, hb0f, rfl⟩; have ha0 := (List.mem_filter.mp ha0f).1; have hb0 := (List.mem_filter.mp hb0f).1; have h0 := detachAux4_inj uid vid hne a0.src b0.dst (fun k => (hC.wf.noSock a0 ha0 k).1) (fun k => (hC.wf.noSock b0 hb0 k).2) heq; exact hC.bip a0 ha0 b0 hb0 h0
private theorem nonSockBip_of_bip {ws : List OpWire} (h : PortBipartite ws) : NonSockBipartite ws := fun e1 h1 e2 h2 _ => h e1 h1 e2 h2
private theorem bip_of_nonSockBip {ws : List OpWire} (h : NonSockBipartite ws) (hns : ∀ e ∈ ws, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k) : PortBipartite ws := fun e1 h1 e2 h2 => h e1 h1 e2 h2 (fun k => (hns e1 h1 k).1)
private theorem nonSockBip_cons {e : OpWire} {ws : List OpWire} (hB : NonSockBipartite ws) (hself : (∀ k, e.src ≠ .sock k) → e.src ≠ e.dst) (hs : (∀ k, e.src ≠ .sock k) → ∀ x ∈ ws, e.src ≠ x.dst) (hd : ∀ x ∈ ws, (∀ k, x.src ≠ .sock k) → x.src ≠ e.dst) : NonSockBipartite (e :: ws) := by
  intro a ha b hb hnsA; rcases List.mem_cons.mp ha with rfl | har <;> rcases List.mem_cons.mp hb with rfl | hbr
  · exact hself hnsA
  · exact hs hnsA b hbr
  · exact hd a har hnsA
  · exact hB a har b hbr hnsA
private theorem contractOneSocketOp_pair_nsb {sid : Nat} {ws : List OpWire} (hPL : PortLinear ws) (hNSB : NonSockBipartite ws) {e1 e2 : OpWire} (he1 : e1 ∈ ws) (he2 : e2 ∈ ws) (hd1 : e1.dst = .sock sid) (hs1 : e1.src ≠ .sock sid) (hs2 : e2.src = .sock sid) (hd2 : e2.dst ≠ .sock sid) : PortLinear (contractOneSocketOp sid ws) ∧ NonSockBipartite (contractOneSocketOp sid ws) ∧ (∀ e, e ∈ contractOneSocketOp sid ws ↔ e = ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ ∨ (e ∈ ws ∧ e.src ≠ .sock sid ∧ e.dst ≠ .sock sid)) := by
  obtain ⟨hPL', hmem⟩ := contractOneSocketOp_pair hPL he1 he2 hd1 hs1 hs2 hd2; refine ⟨hPL', ?_, hmem⟩; intro a ha b hb hnsA; rcases (hmem a).mp ha with rfl | ⟨haw, _, _⟩ <;> rcases (hmem b).mp hb with rfl | ⟨hbw, _, _⟩
  · exact hNSB e1 he1 e2 he2 hnsA
  · exact hNSB e1 he1 b hbw hnsA
  · exact hNSB a haw e2 he2 hnsA
  · exact hNSB a haw b hbw hnsA
private theorem baseWires_no_sock_of_missing_src {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (hne : uid ≠ vid) (ep : PortEndpoint) (sid : Nat) (hns_ep : ∀ k, ep ≠ .sock k) (hdet : detachAux4 uid vid ep = .sock sid) (hno : ∀ e ∈ net.wires, e.src ≠ ep) : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), e.src ≠ .sock sid := by
  intro e he heq; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
  have he0 := (List.mem_filter.mp he0f).1; have h1 := detachAux4_inj uid vid hne e0.src ep (fun k => (hC.wf.noSock e0 he0 k).1) hns_ep (heq.trans hdet.symm); exact hno e0 he0 h1
private theorem baseWires_no_sock_of_missing_dst {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (hne : uid ≠ vid) (ep : PortEndpoint) (sid : Nat) (hns_ep : ∀ k, ep ≠ .sock k) (hdet : detachAux4 uid vid ep = .sock sid) (hno : ∀ e ∈ net.wires, e.dst ≠ ep) : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), e.dst ≠ .sock sid := by
  intro e he heq; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
  have he0 := (List.mem_filter.mp he0f).1; have h1 := detachAux4_inj uid vid hne e0.dst ep (fun k => (hC.wf.noSock e0 he0 k).2) hns_ep (heq.trans hdet.symm); exact hno e0 he0 h1
private theorem baseWires_no_node_ge {net : OpNet} (hW : OpNetFreshWF net) (uid vid : Nat) (nid : Nat) (hge : net.nextId ≤ nid) (sl : PortSlot) : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), e.src ≠ .node nid sl ∧ e.dst ≠ .node nid sl := by intro e he; have hlt := baseWires_lt hW uid vid he; exact ⟨fun h => by have := hlt.1 nid sl h; omega, fun h => by have := hlt.2 nid sl h; omega⟩
private theorem mem_baseWires_of_mem {net : OpNet} (uid vid : Nat) {e0 : OpWire} (he0 : e0 ∈ net.wires) (hnotM : ¬ (e0.src = .node uid .p0 ∧ e0.dst = .node vid .p0)) : ⟨detachAux4 uid vid e0.src, detachAux4 uid vid e0.dst, e0.weight⟩ ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires) := by
  refine List.mem_map.mpr ⟨e0, List.mem_filter.mpr ⟨he0, ?_⟩, rfl⟩
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  by_cases h1 : e0.src = .node uid .p0
  · right; intro h2; exact hnotM ⟨h1, h2⟩
  · left; exact h1
private theorem baseWires_noSock_ge4 {net : OpNet} (hW : OpNetFreshWF net) (uid vid : Nat) : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k := by
  intro e he k hk; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
  have hns := hW.noSock e0 (List.mem_filter.mp he0f).1 k; exact ⟨detachAux4_ne_sock_of_ge4 uid vid e0.src k hk hns.1, detachAux4_ne_sock_of_ge4 uid vid e0.dst k hk hns.2⟩
private theorem freshNodes4_wf {net : OpNet} (hW : OpNetFreshWF net) (uid vid : Nat) (n0 n1 n2 n3 : OpNode) (h0 : n0.id = net.nextId) (h1 : n1.id = net.nextId + 1) (h2 : n2.id = net.nextId + 2) (h3 : n3.id = net.nextId + 3) :
    let ns := n0 :: n1 :: n2 :: n3 :: removeOpNodes uid vid net.nodes
    (∀ nd ∈ ns, nd.id < net.nextId + 4) ∧
    (∀ a ∈ ns, ∀ b ∈ ns, a.id = b.id → a = b) := by
  have hbnLt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId := fun nd h => hW.idLt nd (List.mem_filter.mp h).1
  refine ⟨fun nd h => ?_, fun a ha b hb heq => ?_⟩
  · rcases mem_cons4 h with rfl | rfl | rfl | rfl | hr
    · omega
    · omega
    · omega
    · omega
    · have := hbnLt nd hr; omega
  · rcases mem_cons4 ha with rfl | rfl | rfl | rfl | har <;>
    rcases mem_cons4 hb with rfl | rfl | rfl | rfl | hbr
    · rfl
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · have := hbnLt b hbr; exact False.elim (by omega)
    · exact False.elim (by omega)
    · rfl
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · have := hbnLt b hbr; exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · rfl
    · exact False.elim (by omega)
    · have := hbnLt b hbr; exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · rfl
    · have := hbnLt b hbr; exact False.elim (by omega)
    · have := hbnLt a har; exact False.elim (by omega)
    · have := hbnLt a har; exact False.elim (by omega)
    · have := hbnLt a har; exact False.elim (by omega)
    · have := hbnLt a har; exact False.elim (by omega)
    · exact hW.nodup a (List.mem_filter.mp har).1 b (List.mem_filter.mp hbr).1 heq
private theorem contract4_pairs_exact {ws : List OpWire} (hPL : PortLinear ws) (hNSB : NonSockBipartite ws) {a0 b0 a1 b1 a2 b2 a3 b3 : OpWire} (ha0 : a0 ∈ ws) (hb0 : b0 ∈ ws) (hda0 : a0.dst = .sock 0) (hsa0 : a0.src ≠ .sock 0) (hsb0 : b0.src = .sock 0) (hdb0 : b0.dst ≠ .sock 0) (h1_spec : ∀ ws1 : List OpWire, (∀ e, e ∈ ws1 ↔ e = ⟨a0.src, b0.dst, PosHomeo.comp a0.weight b0.weight⟩ ∨ (e ∈ ws ∧ e.src ≠ .sock 0 ∧ e.dst ≠ .sock 0)) → a1 ∈ ws1 ∧ b1 ∈ ws1 ∧ a1.dst = .sock 1 ∧ a1.src ≠ .sock 1 ∧ b1.src = .sock 1 ∧ b1.dst ≠ .sock 1) (h2_spec : ∀ ws1 ws2 : List OpWire, (∀ e, e ∈ ws1 ↔ e = ⟨a0.src, b0.dst, PosHomeo.comp a0.weight b0.weight⟩ ∨ (e ∈ ws ∧ e.src ≠ .sock 0 ∧ e.dst ≠ .sock 0)) → (∀ e, e ∈ ws2 ↔ e = ⟨a1.src, b1.dst, PosHomeo.comp a1.weight b1.weight⟩ ∨ (e ∈ ws1 ∧ e.src ≠ .sock 1 ∧ e.dst ≠ .sock 1)) → a2 ∈ ws2 ∧ b2 ∈ ws2 ∧ a2.dst = .sock 2 ∧ a2.src ≠ .sock 2 ∧ b2.src = .sock 2 ∧ b2.dst ≠ .sock 2) (h3_spec : ∀ ws1 ws2 ws3 : List OpWire, (∀ e, e ∈ ws1 ↔ e = ⟨a0.src, b0.dst, PosHomeo.comp a0.weight b0.weight⟩ ∨ (e ∈ ws ∧ e.src ≠ .sock 0 ∧ e.dst ≠ .sock 0)) → (∀ e, e ∈ ws2 ↔ e = ⟨a1.src, b1.dst, PosHomeo.comp a1.weight b1.weight⟩ ∨ (e ∈ ws1 ∧ e.src ≠ .sock 1 ∧ e.dst ≠ .sock 1)) → (∀ e, e ∈ ws3 ↔ e = ⟨a2.src, b2.dst, PosHomeo.comp a2.weight b2.weight⟩ ∨ (e ∈ ws2 ∧ e.src ≠ .sock 2 ∧ e.dst ≠ .sock 2)) → a3 ∈ ws3 ∧ b3 ∈ ws3 ∧ a3.dst = .sock 3 ∧ a3.src ≠ .sock 3 ∧ b3.src = .sock 3 ∧ b3.dst ≠ .sock 3) : PortLinear (contractSockets4Op ws) ∧ NonSockBipartite (contractSockets4Op ws) ∧ (∀ e ∈ ws, (∀ k : Nat, k < 4 → e.src ≠ .sock k ∧ e.dst ≠ .sock k) → e ∈ contractSockets4Op ws) ∧ ⟨a3.src, b3.dst, PosHomeo.comp a3.weight b3.weight⟩ ∈ contractSockets4Op ws ∧ (a2.src ≠ .sock 3 → b2.dst ≠ .sock 3 → ⟨a2.src, b2.dst, PosHomeo.comp a2.weight b2.weight⟩ ∈ contractSockets4Op ws) ∧ (a1.src ≠ .sock 2 → b1.dst ≠ .sock 2 → a1.src ≠ .sock 3 → b1.dst ≠ .sock 3 → ⟨a1.src, b1.dst, PosHomeo.comp a1.weight b1.weight⟩ ∈ contractSockets4Op ws) ∧ (a0.src ≠ .sock 1 → b0.dst ≠ .sock 1 → a0.src ≠ .sock 2 → b0.dst ≠ .sock 2 → a0.src ≠ .sock 3 → b0.dst ≠ .sock 3 → ⟨a0.src, b0.dst, PosHomeo.comp a0.weight b0.weight⟩ ∈ contractSockets4Op ws) := by
  obtain ⟨hPL1, hNSB1, hm1⟩ := contractOneSocketOp_pair_nsb hPL hNSB ha0 hb0 hda0 hsa0 hsb0 hdb0; obtain ⟨ha1, hb1, hda1, hsa1, hsb1, hdb1⟩ := h1_spec _ hm1; obtain ⟨hPL2, hNSB2, hm2⟩ := contractOneSocketOp_pair_nsb hPL1 hNSB1 ha1 hb1 hda1 hsa1 hsb1 hdb1; obtain ⟨ha2, hb2, hda2, hsa2, hsb2, hdb2⟩ := h2_spec _ _ hm1 hm2; obtain ⟨hPL3, hNSB3, hm3⟩ := contractOneSocketOp_pair_nsb hPL2 hNSB2 ha2 hb2 hda2 hsa2 hsb2 hdb2; obtain ⟨ha3, hb3, hda3, hsa3, hsb3, hdb3⟩ := h3_spec _ _ _ hm1 hm2 hm3; obtain ⟨hPL4, hNSB4, hm4⟩ := contractOneSocketOp_pair_nsb hPL3 hNSB3 ha3 hb3 hda3 hsa3 hsb3 hdb3; refine ⟨hPL4, hNSB4, ?_, (hm4 _).mpr (Or.inl rfl), ?_, ?_, ?_⟩
  · intro e he hno
    exact (hm4 e).mpr (Or.inr ⟨(hm3 e).mpr (Or.inr ⟨(hm2 e).mpr (Or.inr ⟨(hm1 e).mpr (Or.inr ⟨he, (hno 0 (by decide)).1, (hno 0 (by decide)).2⟩),
      (hno 1 (by decide)).1, (hno 1 (by decide)).2⟩), (hno 2 (by decide)).1, (hno 2 (by decide)).2⟩),
      (hno 3 (by decide)).1, (hno 3 (by decide)).2⟩)
  · intro hs3 hd3; exact (hm4 _).mpr (Or.inr ⟨(hm3 _).mpr (Or.inl rfl), hs3, hd3⟩)
  · intro hs2 hd2 hs3 hd3; exact (hm4 _).mpr (Or.inr ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inl rfl), hs2, hd2⟩), hs3, hd3⟩)
  · intro hs1 hd1 hs2 hd2 hs3 hd3; exact (hm4 _).mpr (Or.inr ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inl rfl), hs1, hd1⟩), hs2, hd2⟩), hs3, hd3⟩)
private def fanChainTarget (f0 a0 : Nat) : Nat → PortEndpoint
  | 0 => .node a0 .p0
  | _ + 1 => .node f0 .p0
private def fanChainWeight : Nat → PosHomeo
  | 0 => iterateHomeo genx 1
  | _ + 1 => PosHomeo.id
private def shiftEp (N : Nat) : PortEndpoint → PortEndpoint
  | .node j sl => .node (N + j) sl
  | ep => ep
private theorem shiftEp_inj (N : Nat) {a b : PortEndpoint} (h : shiftEp N a = shiftEp N b) : a = b := by
  cases a with
  | root => cases b <;> simp [shiftEp] at h; rfl
  | sock k => cases b <;> simp [shiftEp] at h; rw [h]
  | node i sl => cases b <;> simp [shiftEp] at h; rw [h.1, h.2]
private theorem mem8_0 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : a0 ∈ [a0, a1, a2, a3, a4, a5, a6, a7] := List.mem_cons_self ..
private theorem mem8_1 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : a1 ∈ [a0, a1, a2, a3, a4, a5, a6, a7] := List.mem_cons_of_mem _ (List.mem_cons_self ..)
private theorem mem8_2 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : a2 ∈ [a0, a1, a2, a3, a4, a5, a6, a7] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
private theorem mem8_3 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : a3 ∈ [a0, a1, a2, a3, a4, a5, a6, a7] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
private theorem mem8_4 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : a4 ∈ [a0, a1, a2, a3, a4, a5, a6, a7] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
private theorem mem8_5 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : a5 ∈ [a0, a1, a2, a3, a4, a5, a6, a7] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
private theorem mem8_6 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : a6 ∈ [a0, a1, a2, a3, a4, a5, a6, a7] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
private theorem mem8_7 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : a7 ∈ [a0, a1, a2, a3, a4, a5, a6, a7] := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
private def pairsDisj : List (PortEndpoint × PortEndpoint) → Bool
  | [] => true
  | p :: rest => rest.all (fun q => p.1 != q.1 && p.2 != q.2) && pairsDisj rest
private def pairsNSB (ps : List (PortEndpoint × PortEndpoint)) : Bool := ps.all fun p => match p.1 with | .sock _ => true | _ => ps.all fun q => p.1 != q.2
private theorem portLinear_of_shift_pairsDisj (N : Nat) (ws0 : List OpWire) (h : pairsDisj (ws0.map fun e => (e.src, e.dst)) = true) : PortLinear (ws0.map fun e => ⟨shiftEp N e.src, shiftEp N e.dst, e.weight⟩) := by
  induction ws0 with
  | nil => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons a r ih =>
    simp only [List.map, pairsDisj, Bool.and_eq_true, List.all_eq_true, List.mem_map] at h; have ihr := ih h.2; refine portLinear_cons ihr ?_ ?_
    · intro x hx heq; rcases List.mem_map.mp hx with ⟨b, hbr, rfl⟩
      have hb := h.1 (b.src, b.dst) ⟨b, hbr, rfl⟩; simp only [bne_iff_ne] at hb; exact hb.1 (shiftEp_inj N heq.symm)
    · intro x hx heq; rcases List.mem_map.mp hx with ⟨b, hbr, rfl⟩
      have hb := h.1 (b.src, b.dst) ⟨b, hbr, rfl⟩; simp only [bne_iff_ne] at hb; exact hb.2 (shiftEp_inj N heq.symm)
private theorem nonSockBip_of_shift_pairsNSB (N : Nat) (ws0 : List OpWire) (h : pairsNSB (ws0.map fun e => (e.src, e.dst)) = true) : NonSockBipartite (ws0.map fun e => ⟨shiftEp N e.src, shiftEp N e.dst, e.weight⟩) := by
  intro a ha b hb hnsA heq; rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
  rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩; unfold pairsNSB at h; have h1 := (List.all_eq_true.mp h) (a0.src, a0.dst) (List.mem_map.mpr ⟨a0, ha0, rfl⟩)
  cases hs : a0.src with
  | sock k => exact hnsA k (by simp [shiftEp, hs])
  | root | node _ _ => rw [hs] at h1; dsimp only at h1; have h2 := (List.all_eq_true.mp h1) (b0.src, b0.dst) (List.mem_map.mpr ⟨b0, hb0, rfl⟩); rw [← hs] at h2; exact (bne_iff_ne.mp h2) (shiftEp_inj N heq)
private theorem dupLam_wsNew_pl_nsb (N : Nat) (w : PosHomeo) :
    let ws : List OpWire := [⟨.node N .p0, .sock 2, w⟩, ⟨.node (N + 1) .p0, .sock 3, w⟩, ⟨.node (N + 2) .p0, .sock 0, PosHomeo.id⟩, ⟨.sock 1, .node (N + 3) .p0, PosHomeo.id⟩, ⟨.node N .p1, .node (N + 2) .p1, PosHomeo.id⟩, ⟨.node (N + 1) .p1, .node (N + 2) .p2, PosHomeo.id⟩, ⟨.node (N + 3) .p1, .node N .p2, PosHomeo.id⟩, ⟨.node (N + 3) .p2, .node (N + 1) .p2, PosHomeo.id⟩]
    PortLinear ws ∧ NonSockBipartite ws :=
  let b : List OpWire := [⟨.node 0 .p0, .sock 2, w⟩, ⟨.node 1 .p0, .sock 3, w⟩, ⟨.node 2 .p0, .sock 0, PosHomeo.id⟩, ⟨.sock 1, .node 3 .p0, PosHomeo.id⟩, ⟨.node 0 .p1, .node 2 .p1, PosHomeo.id⟩, ⟨.node 1 .p1, .node 2 .p2, PosHomeo.id⟩, ⟨.node 3 .p1, .node 0 .p2, PosHomeo.id⟩, ⟨.node 3 .p2, .node 1 .p2, PosHomeo.id⟩]
  ⟨portLinear_of_shift_pairsDisj N b rfl, nonSockBip_of_shift_pairsNSB N b rfl⟩
private theorem dupComm_wsNew_pl_nsb (N : Nat) (w : PosHomeo) :
    let ws : List OpWire := [⟨.sock 0, .node N .p0, PosHomeo.id⟩, ⟨.sock 1, .node (N + 1) .p0, PosHomeo.id⟩, ⟨.node (N + 2) .p0, .sock 2, PosHomeo.id⟩, ⟨.node (N + 3) .p0, .sock 3, PosHomeo.id⟩, ⟨.node N .p1, .node (N + 2) .p1, w⟩, ⟨.node N .p2, .node (N + 3) .p1, w⟩, ⟨.node (N + 1) .p1, .node (N + 2) .p2, w⟩, ⟨.node (N + 1) .p2, .node (N + 3) .p2, w⟩]
    PortLinear ws ∧ NonSockBipartite ws :=
  let b : List OpWire := [⟨.sock 0, .node 0 .p0, PosHomeo.id⟩, ⟨.sock 1, .node 1 .p0, PosHomeo.id⟩, ⟨.node 2 .p0, .sock 2, PosHomeo.id⟩, ⟨.node 3 .p0, .sock 3, PosHomeo.id⟩, ⟨.node 0 .p1, .node 2 .p1, w⟩, ⟨.node 0 .p2, .node 3 .p1, w⟩, ⟨.node 1 .p1, .node 2 .p2, w⟩, ⟨.node 1 .p2, .node 3 .p2, w⟩]
  ⟨portLinear_of_shift_pairsDisj N b rfl, nonSockBip_of_shift_pairsNSB N b rfl⟩
private theorem dupApp_wsNew_pl_nsb (N : Nat) (w : PosHomeo) :
    let ws : List OpWire := [⟨.sock 0, .node N .p0, w⟩, ⟨.sock 1, .node (N + 1) .p0, w⟩, ⟨.sock 2, .node (N + 2) .p0, PosHomeo.id⟩, ⟨.node (N + 3) .p0, .sock 3, PosHomeo.id⟩, ⟨.node (N + 2) .p1, .node N .p1, PosHomeo.id⟩, ⟨.node (N + 2) .p2, .node (N + 1) .p1, PosHomeo.id⟩, ⟨.node N .p2, .node (N + 3) .p1, PosHomeo.id⟩, ⟨.node (N + 1) .p2, .node (N + 3) .p2, PosHomeo.id⟩]
    PortLinear ws ∧ NonSockBipartite ws :=
  let b : List OpWire := [⟨.sock 0, .node 0 .p0, w⟩, ⟨.sock 1, .node 1 .p0, w⟩, ⟨.sock 2, .node 2 .p0, PosHomeo.id⟩, ⟨.node 3 .p0, .sock 3, PosHomeo.id⟩, ⟨.node 2 .p1, .node 0 .p1, PosHomeo.id⟩, ⟨.node 2 .p2, .node 1 .p1, PosHomeo.id⟩, ⟨.node 0 .p2, .node 3 .p1, PosHomeo.id⟩, ⟨.node 1 .p2, .node 3 .p2, PosHomeo.id⟩]
  ⟨portLinear_of_shift_pairsDisj N b rfl, nonSockBip_of_shift_pairsNSB N b rfl⟩
private theorem append_pl_nsb {ws1 ws2 : List OpWire} (hPL1 : PortLinear ws1) (hPL2 : PortLinear ws2) (hNSB1 : NonSockBipartite ws1) (hNSB2 : NonSockBipartite ws2) (hsrc : ∀ a ∈ ws1, ∀ b ∈ ws2, a.src ≠ b.src) (hdst : ∀ a ∈ ws1, ∀ b ∈ ws2, a.dst ≠ b.dst) (hs1d2 : ∀ a ∈ ws1, (∀ k, a.src ≠ .sock k) → ∀ b ∈ ws2, a.src ≠ b.dst) (hs2d1 : ∀ b ∈ ws2, (∀ k, b.src ≠ .sock k) → ∀ a ∈ ws1, b.src ≠ a.dst) : PortLinear (ws1 ++ ws2) ∧ NonSockBipartite (ws1 ++ ws2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb heq; rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
    · exact hPL1.1 a ha1 b hb1 heq
    · exact False.elim (hsrc a ha1 b hb2 heq)
    · exact False.elim (hsrc b hb1 a ha2 heq.symm)
    · exact hPL2.1 a ha2 b hb2 heq
  · intro a ha b hb heq; rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
    · exact hPL1.2 a ha1 b hb1 heq
    · exact False.elim (hdst a ha1 b hb2 heq)
    · exact False.elim (hdst b hb1 a ha2 heq.symm)
    · exact hPL2.2 a ha2 b hb2 heq
  · intro a ha b hb hnsA; rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
    · exact hNSB1 a ha1 b hb1 hnsA
    · exact hs1d2 a ha1 hnsA b hb2
    · exact hs2d1 a ha2 hnsA b hb1
    · exact hNSB2 a ha2 b hb2 hnsA
private theorem untouched_wire_in_bw {net : OpNet} (hW : OpNetFreshWF net) (uid vid : Nat) {e : OpWire} (he : e ∈ net.wires) (hs : e.src ≠ .node uid .p0 ∧ e.src ≠ .node uid .p1 ∧ e.src ≠ .node uid .p2 ∧ e.src ≠ .node vid .p0 ∧ e.src ≠ .node vid .p1 ∧ e.src ≠ .node vid .p2) (hd : e.dst ≠ .node uid .p0 ∧ e.dst ≠ .node uid .p1 ∧ e.dst ≠ .node uid .p2 ∧ e.dst ≠ .node vid .p0 ∧ e.dst ≠ .node vid .p1 ∧ e.dst ≠ .node vid .p2) : e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires) ∧ (∀ k : Nat, k < 4 → e.src ≠ .sock k ∧ e.dst ≠ .sock k) := by refine ⟨baseWires_mem_of_untouched uid vid he (fun h => hs.1 h.1) ⟨hs.2.1, hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩ ⟨hd.2.1, hd.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩, fun k _ => hW.noSock e he k⟩
private theorem freshNodes2_wf {net : OpNet} (hW : OpNetFreshWF net) (uid vid : Nat) (n0 n1 : OpNode) (h0 : n0.id = net.nextId) (h1 : n1.id = net.nextId + 1) :
    let ns := n0 :: n1 :: removeOpNodes uid vid net.nodes
    (∀ nd ∈ ns, nd.id < net.nextId + 2) ∧
    (∀ a ∈ ns, ∀ b ∈ ns, a.id = b.id → a = b) := by
  have hbnLt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId := fun nd h => hW.idLt nd (List.mem_filter.mp h).1
  refine ⟨fun nd h => ?_, fun a ha b hb heq => ?_⟩
  · rcases List.mem_cons.mp h with rfl | h'
    · omega
    · rcases List.mem_cons.mp h' with rfl | hr
      · omega
      · have := hbnLt nd hr; omega
  · rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · rcases List.mem_cons.mp hb' with rfl | hbr
      · exact False.elim (by omega)
      · have := hbnLt b hbr; exact False.elim (by omega)
    · rcases List.mem_cons.mp ha' with rfl | har
      · exact False.elim (by omega)
      · have := hbnLt a har; exact False.elim (by omega)
    · rcases List.mem_cons.mp ha' with rfl | har <;> rcases List.mem_cons.mp hb' with rfl | hbr
      · rfl
      · have := hbnLt b hbr; exact False.elim (by omega)
      · have := hbnLt a har; exact False.elim (by omega)
      · exact hW.nodup a (List.mem_filter.mp har).1 b (List.mem_filter.mp hbr).1 heq
private theorem append_fresh4_clean {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (hne : uid ≠ vid) (wsNew : List OpWire) (hPLnew : PortLinear wsNew) (hNSBnew : NonSockBipartite wsNew) (hSrcNew : ∀ a ∈ wsNew, (∃ k < 4, a.src = .sock k ∧ ∀ b ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), b.src ≠ .sock k) ∨ (∃ j < 4, ∃ sl, a.src = .node (net.nextId + j) sl)) (hDstNew : ∀ a ∈ wsNew, (∃ k < 4, a.dst = .sock k ∧ ∀ b ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), b.dst ≠ .sock k) ∨ (∃ j < 4, ∃ sl, a.dst = .node (net.nextId + j) sl)) :
    let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    PortLinear (wsNew ++ bw) ∧ NonSockBipartite (wsNew ++ bw) ∧ (∀ e ∈ contractSockets4Op (wsNew ++ bw), ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k) ∧ (∀ e ∈ contractSockets4Op (wsNew ++ bw), (∀ id sl, e.src = .node id sl → id < net.nextId + 4) ∧
      (∀ id sl, e.dst = .node id sl → id < net.nextId + 4)) := by
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires); have hbwN := fun (nid : Nat) (hge : net.nextId ≤ nid) (sl : PortSlot) => baseWires_no_node_ge hC.wf uid vid nid hge sl
  have hApp := append_pl_nsb hPLnew (baseWires_portLinear hC.wf hC.pl uid vid hne)
    hNSBnew (nonSockBip_of_bip (baseWires_bip hC uid vid hne))
    (fun a ha b hb => by
      rcases hSrcNew a ha with ⟨k, _, hs, hno⟩ | ⟨j, _, sl, hs⟩
      · rw [hs]; exact (hno b hb).symm
      · rw [hs]; exact (hbwN (net.nextId + j) (Nat.le_add_right _ _) sl b hb).1.symm)
    (fun a ha b hb => by
      rcases hDstNew a ha with ⟨k, _, hd, hno⟩ | ⟨j, _, sl, hd⟩
      · rw [hd]; exact (hno b hb).symm
      · rw [hd]; exact (hbwN (net.nextId + j) (Nat.le_add_right _ _) sl b hb).2.symm)
    (fun a ha hnsA b hb => by
      rcases hSrcNew a ha with ⟨k, _, hs, _⟩ | ⟨j, _, sl, hs⟩
      · exact False.elim (hnsA k hs)
      · rw [hs]; exact (hbwN (net.nextId + j) (Nat.le_add_right _ _) sl b hb).2.symm)
    (fun b hb hnsB a ha => by
      rcases hDstNew a ha with ⟨k, _, hd, _⟩ | ⟨j, _, sl, hd⟩
      · rw [hd]; exact hnsB k
      · rw [hd]; exact (hbwN (net.nextId + j) (Nat.le_add_right _ _) sl b hb).1)
  have hnoSock' : ∀ e ∈ contractSockets4Op (wsNew ++ bw), ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock (wsNew ++ bw) (fun e he k hk => by
      rcases List.mem_append.mp he with h1 | h2
      · refine ⟨?_, ?_⟩
        · rcases hSrcNew e h1 with ⟨k', hk', hs, _⟩ | ⟨_, _, _, hs⟩ <;> (rw [hs]; intro hc; cases hc; try omega)
        · rcases hDstNew e h1 with ⟨k', hk', hd, _⟩ | ⟨_, _, _, hd⟩ <;> (rw [hd]; intro hc; cases hc; try omega)
      · exact baseWires_noSock_ge4 hC.wf uid vid e h2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op (wsNew ++ bw), (∀ id sl, e.src = .node id sl → id < net.nextId + 4) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId + 4) :=
    contractSockets4Op_wireLt (wsNew ++ bw) (net.nextId + 4) (fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · refine ⟨fun id sl hs => ?_, fun id sl hd => ?_⟩
        · rcases hSrcNew e h1 with ⟨_, _, h, _⟩ | ⟨j, hj, _, h⟩ <;> (rw [h] at hs; cases hs; try omega)
        · rcases hDstNew e h1 with ⟨_, _, h, _⟩ | ⟨j, hj, _, h⟩ <;> (rw [h] at hd; cases hd; try omega)
      · have hlt := baseWires_lt hC.wf uid vid h2
        exact ⟨fun id sl hs => Nat.lt_of_lt_of_le (hlt.1 id sl hs) (Nat.le_add_right _ _), fun id sl hd => Nat.lt_of_lt_of_le (hlt.2 id sl hd) (Nat.le_add_right _ _)⟩)
  exact ⟨hApp.1, hApp.2, hnoSock', hwireLt'⟩
private theorem step_beta_clean {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0) {du1 su2 sv1 dv2 : PortEndpoint} {wu1 wu2 wv1 wv2 : PosHomeo} (heu1 : ⟨.node uid .p1, du1, wu1⟩ ∈ net.wires) (heu2 : ⟨su2, .node uid .p2, wu2⟩ ∈ net.wires) (hev1 : ⟨sv1, .node vid .p1, wv1⟩ ∈ net.wires) (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires) (hdu1 : du1 ≠ .node uid .p1 ∧ du1 ≠ .node uid .p2 ∧ du1 ≠ .node vid .p1 ∧ du1 ≠ .node vid .p2) (hsu2 : su2 ≠ .node uid .p1 ∧ su2 ≠ .node uid .p2 ∧ su2 ≠ .node vid .p1 ∧ su2 ≠ .node vid .p2) (hsv1 : sv1 ≠ .node uid .p1 ∧ sv1 ≠ .node uid .p2 ∧ sv1 ≠ .node vid .p1 ∧ sv1 ≠ .node vid .p2) (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid; let B := nativeBetaBridge em.weight
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧ net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧ res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId ∧ (∀ nd, nd ∈ res.1.nodes ↔ nd ∈ net.nodes ∧ nd.id ≠ uid ∧ nd.id ≠ vid) ∧ ⟨sv1, du1, PosHomeo.comp wv1 (PosHomeo.comp B.inv wu1)⟩ ∈ res.1.wires ∧ ⟨su2, dv2, PosHomeo.comp (PosHomeo.comp wu2 B) wv2⟩ ∈ res.1.wires ∧ (∀ e ∈ net.wires, e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 → e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 → e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 → e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := (by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu); have hfv : findOpNode net.nodes vid = some v := (by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv); have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := (by rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem); let B := nativeBetaBridge em.weight; let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires); let ws0 : List OpWire := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: bw; have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨removeOpNodes uid vid net.nodes, contractSockets4Op ws0, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  have hbwPL : PortLinear bw := baseWires_portLinear hC.wf hC.pl uid vid hne; have hbwNSB : NonSockBipartite bw := nonSockBip_of_bip (baseWires_bip hC uid vid hne); have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := (by unfold detachAux4; simp); have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := (by unfold detachAux4; simp); have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := (by unfold detachAux4; simp [hne.symm]); have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := (by unfold detachAux4; simp [hne.symm]); have hnoS2 : ∀ e ∈ bw, e.src ≠ .sock 2 := baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip e he _ hev1 h); have hnoD0 : ∀ e ∈ bw, e.dst ≠ .sock 0 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip _ heu1 e he h.symm); have hnoS1 : ∀ e ∈ bw, e.src ≠ .sock 1 := baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heu2 h); have hnoD3 : ∀ e ∈ bw, e.dst ≠ .sock 3 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm)
  have hws0_PL : PortLinear ws0 := by
    refine portLinear_cons (portLinear_cons hbwPL hnoS1 hnoD3) ?_ ?_
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoS2 x hx'
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoD0 x hx'
  have hws0_NSB : NonSockBipartite ws0 := nonSockBip_cons (nonSockBip_cons hbwNSB (fun h => False.elim (h 1 rfl)) (fun h => False.elim (h 1 rfl)) (fun _ _ hnsX => hnsX 3)) (fun h => False.elim (h 2 rfl)) (fun h => False.elim (h 2 rfl)) (fun _ _ hnsX => hnsX 0); have hbw_u1 : ⟨.sock 0, du1, wu1⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heu1 (by intro ⟨h1, _⟩; cases h1); rwa [hdet0, detachAux4_plain uid vid du1 hdu1.1 hdu1.2.1 hdu1.2.2.1 hdu1.2.2.2] at h); have hbw_u2 : ⟨su2, .sock 1, wu2⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heu2 (by intro ⟨_, h2⟩; cases h2); rwa [hdet1, detachAux4_plain uid vid su2 hsu2.1 hsu2.2.1 hsu2.2.2.1 hsu2.2.2.2] at h); have hbw_v1 : ⟨sv1, .sock 2, wv1⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨_, h2⟩; cases h2); rwa [hdet2, detachAux4_plain uid vid sv1 hsv1.1 hsv1.2.1 hsv1.2.2.1 hsv1.2.2.2] at h); have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1); rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h); have hns_du1 : ∀ k, du1 ≠ .sock k := fun k => (hC.wf.noSock _ heu1 k).2
  have hns_su2 : ∀ k, su2 ≠ .sock k := fun k => (hC.wf.noSock _ heu2 k).1
  have hns_sv1 : ∀ k, sv1 ≠ .sock k := fun k => (hC.wf.noSock _ hev1 k).1
  have hns_dv2 : ∀ k, dv2 ≠ .sock k := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hws0_PL hws0_NSB (a0 := ⟨.sock 2, .sock 0, B.inv⟩) (b0 := ⟨.sock 0, du1, wu1⟩) (a1 := ⟨su2, .sock 1, wu2⟩) (b1 := ⟨.sock 1, .sock 3, B⟩) (a2 := ⟨sv1, .sock 2, wv1⟩) (b2 := ⟨.sock 2, du1, PosHomeo.comp B.inv wu1⟩) (a3 := ⟨su2, .sock 3, PosHomeo.comp wu2 B⟩) (b3 := ⟨.sock 3, dv2, wv2⟩) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_u1))
    rfl (fun h => by cases h) rfl (hns_du1 0)
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_u2), hns_su2 0, (fun h => by cases h)⟩), (hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, hns_su2 1, rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_v1), hns_sv1 0, (fun h => by cases h)⟩), hns_sv1 1, (fun h => by cases h)⟩), (hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inl rfl), (fun h => by cases h), hns_du1 1⟩),
                         rfl, hns_sv1 2, rfl, hns_du1 2⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inl rfl), hns_su2 2, (fun h => by cases h)⟩), (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_v2), (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, hns_su2 3, rfl, hns_dv2 3⟩)
  have hnoSock' : ∀ e ∈ contractSockets4Op ws0, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock ws0 (fun e he k hk => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
        · exact baseWires_noSock_ge4 hC.wf uid vid e h2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op ws0, (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId) :=
    contractSockets4Op_wireLt ws0 net.nextId (fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        · exact baseWires_lt hC.wf uid vid h2)
  generalize hwsOut : contractSockets4Op ws0 = wsOut at hC4 hnoSock' hwireLt' hStep; rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl, ⟨⟨fun nd h => hC.wf.idLt nd (List.mem_filter.mp h).1, fun a ha b hb => hC.wf.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1, hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩,
          rfl, fun nd => by simp only [removeOpNodes, List.mem_filter, Bool.and_eq_true, bne_iff_ne],
          hC4.2.2.2.2.1 (hns_sv1 3) (hns_du1 3), hC4.2.2.2.1,
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            have hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            exact hC4.2.2.1 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu.1)) hu.2⟩
private theorem step_loopBeta_clean {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0) {sv1 dv2 : PortEndpoint} {wL wv1 wv2 : PosHomeo} (heL : ⟨.node uid .p1, .node uid .p2, wL⟩ ∈ net.wires) (hev1 : ⟨sv1, .node vid .p1, wv1⟩ ∈ net.wires) (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires) (hsv1 : sv1 ≠ .node uid .p1 ∧ sv1 ≠ .node uid .p2 ∧ sv1 ≠ .node vid .p1 ∧ sv1 ≠ .node vid .p2) (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧ net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧ res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId ∧ (∀ nd, nd ∈ res.1.nodes ↔ nd ∈ net.nodes ∧ nd.id ≠ uid ∧ nd.id ≠ vid) ∧ (∃ wOut : PosHomeo, ⟨sv1, dv2, wOut⟩ ∈ res.1.wires ∧ PointwiseEq wOut (PosHomeo.comp (PosHomeo.comp wv1 (PosHomeo.comp (PosHomeo.comp (nativeBetaBridge em.weight).inv wL) (nativeBetaBridge em.weight))) wv2)) ∧ (∀ e ∈ net.wires, e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 → e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 → e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 → e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := (by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu); have hfv : findOpNode net.nodes vid = some v := (by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv); have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := (by rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem); let B := nativeBetaBridge em.weight; let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires); let ws0 : List OpWire := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: bw; have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨removeOpNodes uid vid net.nodes, contractSockets4Op ws0, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  have hbwPL : PortLinear bw := baseWires_portLinear hC.wf hC.pl uid vid hne; have hbwNSB : NonSockBipartite bw := nonSockBip_of_bip (baseWires_bip hC uid vid hne); have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := (by unfold detachAux4; simp); have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := (by unfold detachAux4; simp); have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := (by unfold detachAux4; simp [hne.symm]); have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := (by unfold detachAux4; simp [hne.symm]); have hnoS2 : ∀ e ∈ bw, e.src ≠ .sock 2 := baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip e he _ hev1 h); have hnoD0 : ∀ e ∈ bw, e.dst ≠ .sock 0 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip _ heL e he h.symm); have hnoS1 : ∀ e ∈ bw, e.src ≠ .sock 1 := baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heL h); have hnoD3 : ∀ e ∈ bw, e.dst ≠ .sock 3 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm)
  have hws0_PL : PortLinear ws0 := by
    refine portLinear_cons (portLinear_cons hbwPL hnoS1 hnoD3) ?_ ?_
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoS2 x hx'
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoD0 x hx'
  have hws0_NSB : NonSockBipartite ws0 := nonSockBip_cons (nonSockBip_cons hbwNSB (fun h => False.elim (h 1 rfl)) (fun h => False.elim (h 1 rfl)) (fun _ _ hnsX => hnsX 3)) (fun h => False.elim (h 2 rfl)) (fun h => False.elim (h 2 rfl)) (fun _ _ hnsX => hnsX 0); have hbw_L : ⟨.sock 0, .sock 1, wL⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heL (by intro ⟨h1, _⟩; cases h1); rwa [hdet0, hdet1] at h); have hbw_v1 : ⟨sv1, .sock 2, wv1⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨_, h2⟩; cases h2); rwa [hdet2, detachAux4_plain uid vid sv1 hsv1.1 hsv1.2.1 hsv1.2.2.1 hsv1.2.2.2] at h); have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1); rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h); have hns_sv1 : ∀ k, sv1 ≠ .sock k := fun k => (hC.wf.noSock _ hev1 k).1
  have hns_dv2 : ∀ k, dv2 ≠ .sock k := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hws0_PL hws0_NSB (a0 := ⟨.sock 2, .sock 0, B.inv⟩) (b0 := ⟨.sock 0, .sock 1, wL⟩) (a1 := ⟨.sock 2, .sock 1, PosHomeo.comp B.inv wL⟩) (b1 := ⟨.sock 1, .sock 3, B⟩) (a2 := ⟨sv1, .sock 2, wv1⟩) (b2 := ⟨.sock 2, .sock 3, PosHomeo.comp (PosHomeo.comp B.inv wL) B⟩) (a3 := ⟨sv1, .sock 3, PosHomeo.comp wv1 (PosHomeo.comp (PosHomeo.comp B.inv wL) B)⟩) (b3 := ⟨.sock 3, dv2, wv2⟩) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_L))
    rfl (fun h => by cases h) rfl (fun h => by cases h)
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inl rfl), (hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, (fun h => by cases h), rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_v1), hns_sv1 0, (fun h => by cases h)⟩), hns_sv1 1, (fun h => by cases h)⟩),
                         (hm2 _).mpr (Or.inl rfl), rfl, hns_sv1 2, rfl, (fun h => by cases h)⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inl rfl), (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_v2), (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, hns_sv1 3, rfl, hns_dv2 3⟩)
  have hnoSock' : ∀ e ∈ contractSockets4Op ws0, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock ws0 (fun e he k hk => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
        · exact baseWires_noSock_ge4 hC.wf uid vid e h2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op ws0, (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId) :=
    contractSockets4Op_wireLt ws0 net.nextId (fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        · exact baseWires_lt hC.wf uid vid h2)
  generalize hwsOut : contractSockets4Op ws0 = wsOut at hC4 hnoSock' hwireLt' hStep; rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl, ⟨⟨fun nd h => hC.wf.idLt nd (List.mem_filter.mp h).1, fun a ha b hb => hC.wf.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1, hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩,
          rfl, fun nd => by simp only [removeOpNodes, List.mem_filter, Bool.and_eq_true, bne_iff_ne],
          ⟨_, hC4.2.2.2.1, fun _ => rfl⟩,
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            have hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            exact hC4.2.2.1 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu.1)) hu.2⟩
private theorem step_dupAnn_clean {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg) (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0) (hann : em.weight.fwd u.fanPt = v.fanPt) {su1 su2 dv1 dv2 : PortEndpoint} {wu1 wu2 wv1 wv2 : PosHomeo} (heu1 : ⟨su1, .node uid .p1, wu1⟩ ∈ net.wires) (heu2 : ⟨su2, .node uid .p2, wu2⟩ ∈ net.wires) (hev1 : ⟨.node vid .p1, dv1, wv1⟩ ∈ net.wires) (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires) (hsu1 : su1 ≠ .node uid .p1 ∧ su1 ≠ .node uid .p2 ∧ su1 ≠ .node vid .p1 ∧ su1 ≠ .node vid .p2) (hsu2 : su2 ≠ .node uid .p1 ∧ su2 ≠ .node uid .p2 ∧ su2 ≠ .node vid .p1 ∧ su2 ≠ .node vid .p2) (hdv1 : dv1 ≠ .node uid .p1 ∧ dv1 ≠ .node uid .p2 ∧ dv1 ≠ .node vid .p1 ∧ dv1 ≠ .node vid .p2) (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧ net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧ res.2 = some .ann ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId ∧ (∀ nd, nd ∈ res.1.nodes ↔ nd ∈ net.nodes ∧ nd.id ≠ uid ∧ nd.id ≠ vid) ∧ ⟨su1, dv1, PosHomeo.comp (PosHomeo.comp wu1 em.weight) wv1⟩ ∈ res.1.wires ∧ ⟨su2, dv2, PosHomeo.comp (PosHomeo.comp wu2 em.weight) wv2⟩ ∈ res.1.wires ∧ (∀ e ∈ net.wires, e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 → e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 → e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 → e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := (by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu); have hfv : findOpNode net.nodes vid = some v := (by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv); have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := (by rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem); let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires); let ws0 : List OpWire := ⟨.sock 0, .sock 2, em.weight⟩ :: ⟨.sock 1, .sock 3, em.weight⟩ :: bw; have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨removeOpNodes uid vid net.nodes, contractSockets4Op ws0, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .ann) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; rw [if_pos hann]
  have hbwPL : PortLinear bw := baseWires_portLinear hC.wf hC.pl uid vid hne; have hbwNSB : NonSockBipartite bw := nonSockBip_of_bip (baseWires_bip hC uid vid hne); have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := (by unfold detachAux4; simp); have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := (by unfold detachAux4; simp); have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := (by unfold detachAux4; simp [hne.symm]); have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := (by unfold detachAux4; simp [hne.symm]); have hnoS0 : ∀ e ∈ bw, e.src ≠ .sock 0 := baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip e he _ heu1 h); have hnoS1 : ∀ e ∈ bw, e.src ≠ .sock 1 := baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heu2 h); have hnoD2 : ∀ e ∈ bw, e.dst ≠ .sock 2 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip _ hev1 e he h.symm); have hnoD3 : ∀ e ∈ bw, e.dst ≠ .sock 3 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm)
  have hws0_PL : PortLinear ws0 := by
    refine portLinear_cons (portLinear_cons hbwPL hnoS1 hnoD3) ?_ ?_
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoS0 x hx'
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoD2 x hx'
  have hws0_NSB : NonSockBipartite ws0 := nonSockBip_cons (nonSockBip_cons hbwNSB (fun h => False.elim (h 1 rfl)) (fun h => False.elim (h 1 rfl)) (fun _ _ hnsX => hnsX 3)) (fun h => False.elim (h 0 rfl)) (fun h => False.elim (h 0 rfl)) (fun _ _ hnsX => hnsX 2); have hbw_u1 : ⟨su1, .sock 0, wu1⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heu1 (by intro ⟨_, h2⟩; cases h2); rwa [hdet0, detachAux4_plain uid vid su1 hsu1.1 hsu1.2.1 hsu1.2.2.1 hsu1.2.2.2] at h); have hbw_u2 : ⟨su2, .sock 1, wu2⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heu2 (by intro ⟨_, h2⟩; cases h2); rwa [hdet1, detachAux4_plain uid vid su2 hsu2.1 hsu2.2.1 hsu2.2.2.1 hsu2.2.2.2] at h); have hbw_v1 : ⟨.sock 2, dv1, wv1⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨h1, _⟩; cases h1); rwa [hdet2, detachAux4_plain uid vid dv1 hdv1.1 hdv1.2.1 hdv1.2.2.1 hdv1.2.2.2] at h); have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1); rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h); have hns_su1 : ∀ k, su1 ≠ .sock k := fun k => (hC.wf.noSock _ heu1 k).1
  have hns_su2 : ∀ k, su2 ≠ .sock k := fun k => (hC.wf.noSock _ heu2 k).1
  have hns_dv1 : ∀ k, dv1 ≠ .sock k := fun k => (hC.wf.noSock _ hev1 k).2
  have hns_dv2 : ∀ k, dv2 ≠ .sock k := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hws0_PL hws0_NSB (a0 := ⟨su1, .sock 0, wu1⟩) (b0 := ⟨.sock 0, .sock 2, em.weight⟩) (a1 := ⟨su2, .sock 1, wu2⟩) (b1 := ⟨.sock 1, .sock 3, em.weight⟩) (a2 := ⟨su1, .sock 2, PosHomeo.comp wu1 em.weight⟩) (b2 := ⟨.sock 2, dv1, wv1⟩) (a3 := ⟨su2, .sock 3, PosHomeo.comp wu2 em.weight⟩) (b3 := ⟨.sock 3, dv2, wv2⟩) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_u1)) (List.mem_cons_self ..)
    rfl (hns_su1 0) rfl (fun h => by cases h)
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_u2), hns_su2 0, (fun h => by cases h)⟩), (hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, hns_su2 1, rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inl rfl), hns_su1 1, (fun h => by cases h)⟩), (hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_v1), (fun h => by cases h), hns_dv1 0⟩), (fun h => by cases h), hns_dv1 1⟩),
                         rfl, hns_su1 2, rfl, hns_dv1 2⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inl rfl), hns_su2 2, (fun h => by cases h)⟩), (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_v2), (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, hns_su2 3, rfl, hns_dv2 3⟩)
  have hnoSock' : ∀ e ∈ contractSockets4Op ws0, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock ws0 (fun e he k hk => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
        · exact baseWires_noSock_ge4 hC.wf uid vid e h2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op ws0, (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId) :=
    contractSockets4Op_wireLt ws0 net.nextId (fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        · exact baseWires_lt hC.wf uid vid h2)
  generalize hwsOut : contractSockets4Op ws0 = wsOut at hC4 hnoSock' hwireLt' hStep; rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl, ⟨⟨fun nd h => hC.wf.idLt nd (List.mem_filter.mp h).1, fun a ha b hb => hC.wf.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1, hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩,
          rfl, fun nd => by simp only [removeOpNodes, List.mem_filter, Bool.and_eq_true, bne_iff_ne],
          hC4.2.2.2.2.1 (hns_su1 3) (hns_dv1 3), hC4.2.2.2.1,
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            have hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            exact hC4.2.2.1 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu.1)) hu.2⟩
private theorem step_dupLam_clean {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .dupNeg) (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0) {du1 su2 dv1 dv2 : PortEndpoint} {wu1 wu2 wv1 wv2 : PosHomeo} (heu1 : ⟨.node uid .p1, du1, wu1⟩ ∈ net.wires) (heu2 : ⟨su2, .node uid .p2, wu2⟩ ∈ net.wires) (hev1 : ⟨.node vid .p1, dv1, wv1⟩ ∈ net.wires) (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires) (hdu1 : du1 ≠ .node uid .p1 ∧ du1 ≠ .node uid .p2 ∧ du1 ≠ .node vid .p1 ∧ du1 ≠ .node vid .p2) (hsu2 : su2 ≠ .node uid .p1 ∧ su2 ≠ .node uid .p2 ∧ su2 ≠ .node vid .p1 ∧ su2 ≠ .node vid .p2) (hdv1 : dv1 ≠ .node uid .p1 ∧ dv1 ≠ .node uid .p2 ∧ dv1 ≠ .node vid .p1 ∧ dv1 ≠ .node vid .p2) (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid; let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3; let wNew := dupLamFan v.fanWire em.weight; let tNew := FanStep.dupLam em.weight :: v.tower
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧ net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧ res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId + 4 ∧ (⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧ (⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧ (⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ : OpNode) ∈ res.1.nodes ∧ (⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ : OpNode) ∈ res.1.nodes ∧ (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd ∈ res.1.nodes) ∧ ⟨.node l0 .p0, dv1, PosHomeo.comp em.weight wv1⟩ ∈ res.1.wires ∧ ⟨.node l1 .p0, dv2, PosHomeo.comp em.weight wv2⟩ ∈ res.1.wires ∧ ⟨.node fP .p0, du1, PosHomeo.comp PosHomeo.id wu1⟩ ∈ res.1.wires ∧ ⟨su2, .node fN .p0, PosHomeo.comp wu2 PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ ∈ res.1.wires ∧ (∀ e ∈ net.wires, e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 → e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 → e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 → e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := (by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu); have hfv : findOpNode net.nodes vid = some v := (by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv); have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := (by rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem); let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3; let wNew := dupLamFan v.fanWire em.weight; let tNew := FanStep.dupLam em.weight :: v.tower; let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires); let wsNew : List OpWire := [⟨.node l0 .p0, .sock 2, em.weight⟩, ⟨.node l1 .p0, .sock 3, em.weight⟩, ⟨.node fP .p0, .sock 0, PosHomeo.id⟩, ⟨.sock 1, .node fN .p0, PosHomeo.id⟩, ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩, ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩, ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩, ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩]
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid = (⟨⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ :: ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ :: removeOpNodes uid vid net.nodes,
        contractSockets4Op (wsNew ++ bw), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; rfl
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := (by unfold detachAux4; simp); have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := (by unfold detachAux4; simp); have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := (by unfold detachAux4; simp [hne.symm]); have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := (by unfold detachAux4; simp [hne.symm]); have hnoD0 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip _ heu1 e he h.symm); have hnoS1 := baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heu2 h); have hnoD2 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip _ hev1 e he h.symm); have hnoD3 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm); have hAF := append_fresh4_clean hC uid vid hne wsNew (dupLam_wsNew_pl_nsb net.nextId em.weight).1 (dupLam_wsNew_pl_nsb net.nextId em.weight).2
    (fun a ha => by simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact Or.inr ⟨0, by decide, .p0, rfl⟩
                    · exact Or.inr ⟨1, by decide, .p0, rfl⟩
                    · exact Or.inr ⟨2, by decide, .p0, rfl⟩
                    · exact Or.inl ⟨1, by decide, rfl, hnoS1⟩
                    · exact Or.inr ⟨0, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨1, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨3, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨3, by decide, .p2, rfl⟩)
    (fun a ha => by simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact Or.inl ⟨2, by decide, rfl, hnoD2⟩
                    · exact Or.inl ⟨3, by decide, rfl, hnoD3⟩
                    · exact Or.inl ⟨0, by decide, rfl, hnoD0⟩
                    · exact Or.inr ⟨3, by decide, .p0, rfl⟩
                    · exact Or.inr ⟨2, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨2, by decide, .p2, rfl⟩
                    · exact Or.inr ⟨0, by decide, .p2, rfl⟩
                    · exact Or.inr ⟨1, by decide, .p2, rfl⟩)
  have hbw_u1 : ⟨.sock 0, du1, wu1⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heu1 (by intro ⟨h1, _⟩; cases h1); rwa [hdet0, detachAux4_plain uid vid du1 hdu1.1 hdu1.2.1 hdu1.2.2.1 hdu1.2.2.2] at h); have hbw_u2 : ⟨su2, .sock 1, wu2⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heu2 (by intro ⟨_, h2⟩; cases h2); rwa [hdet1, detachAux4_plain uid vid su2 hsu2.1 hsu2.2.1 hsu2.2.2.1 hsu2.2.2.2] at h); have hbw_v1 : ⟨.sock 2, dv1, wv1⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨h1, _⟩; cases h1); rwa [hdet2, detachAux4_plain uid vid dv1 hdv1.1 hdv1.2.1 hdv1.2.2.1 hdv1.2.2.2] at h); have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1); rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h); have hns_du1 := fun k => (hC.wf.noSock _ heu1 k).2; have hns_su2 := fun k => (hC.wf.noSock _ heu2 k).1
  have hns_dv1 := fun k => (hC.wf.noSock _ hev1 k).2; have hns_dv2 := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hAF.1 hAF.2.1 (a0 := ⟨.node fP .p0, .sock 0, PosHomeo.id⟩) (b0 := ⟨.sock 0, du1, wu1⟩) (a1 := ⟨su2, .sock 1, wu2⟩) (b1 := ⟨.sock 1, .node fN .p0, PosHomeo.id⟩) (a2 := ⟨.node l0 .p0, .sock 2, em.weight⟩) (b2 := ⟨.sock 2, dv1, wv1⟩) (a3 := ⟨.node l1 .p0, .sock 3, em.weight⟩) (b3 := ⟨.sock 3, dv2, wv2⟩) (List.mem_append_left _ (mem8_2 ..)) (List.mem_append_right _ hbw_u1) rfl ((fun h => by cases h)) rfl (hns_du1 0)
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_u2, hns_su2 0, (fun h => by cases h)⟩), (hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_3 ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, hns_su2 1, rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_0 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v1, (fun h => by cases h), hns_dv1 0⟩), (fun h => by cases h), hns_dv1 1⟩),
                         rfl, (fun h => by cases h), rfl, hns_dv1 2⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_1 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v2, (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, (fun h => by cases h), rfl, hns_dv2 3⟩)
  have hN4 := freshNodes4_wf hC.wf uid vid ⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ rfl rfl rfl rfl; have hnoSock' := hAF.2.2.1; have hwireLt' := hAF.2.2.2; generalize hwsOut : contractSockets4Op (wsNew ++ bw) = wsOut at hC4 hnoSock' hwireLt' hStep; rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl, ⟨⟨hN4.1, hN4.2, hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩, rfl, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), fun nd hnd h1 h2 => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hnd, by simp [h1, h2]⟩)))), hC4.2.2.2.2.1 ((fun h => by cases h)) (hns_dv1 3), hC4.2.2.2.1, hC4.2.2.2.2.2.2 ((fun h => by cases h)) (hns_du1 1) ((fun h => by cases h)) (hns_du1 2) ((fun h => by cases h)) (hns_du1 3), hC4.2.2.2.2.2.1 (hns_su2 2) ((fun h => by cases h)) (hns_su2 3) ((fun h => by cases h)), hC4.2.2.1 _ (List.mem_append_left _ (mem8_4 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), hC4.2.2.1 _ (List.mem_append_left _ (mem8_5 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), hC4.2.2.1 _ (List.mem_append_left _ (mem8_6 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), hC4.2.2.1 _ (List.mem_append_left _ (mem8_7 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 =>
            let hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            hC4.2.2.1 e (List.mem_append_right _ hu.1) hu.2⟩
private theorem step_dupLoopLam_clean {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .dupNeg) (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0) {dv1 dv2 : PortEndpoint} {wL wv1 wv2 : PosHomeo} (heL : ⟨.node uid .p1, .node uid .p2, wL⟩ ∈ net.wires) (hev1 : ⟨.node vid .p1, dv1, wv1⟩ ∈ net.wires) (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires) (hdv1 : dv1 ≠ .node uid .p1 ∧ dv1 ≠ .node uid .p2 ∧ dv1 ≠ .node vid .p1 ∧ dv1 ≠ .node vid .p2) (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid; let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3; let wNew := dupLamFan v.fanWire em.weight; let tNew := FanStep.dupLam em.weight :: v.tower
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧ net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧ res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId + 4 ∧ (⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧ (⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧ (⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ : OpNode) ∈ res.1.nodes ∧ (⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ : OpNode) ∈ res.1.nodes ∧ (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd ∈ res.1.nodes) ∧ ⟨.node l0 .p0, dv1, PosHomeo.comp em.weight wv1⟩ ∈ res.1.wires ∧ ⟨.node l1 .p0, dv2, PosHomeo.comp em.weight wv2⟩ ∈ res.1.wires ∧ ⟨.node fP .p0, .node fN .p0, PosHomeo.comp (PosHomeo.comp PosHomeo.id wL) PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ ∈ res.1.wires ∧ (∀ e ∈ net.wires, e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 → e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 → e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 → e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := (by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu); have hfv : findOpNode net.nodes vid = some v := (by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv); have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := (by rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem); let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3; let wNew := dupLamFan v.fanWire em.weight; let tNew := FanStep.dupLam em.weight :: v.tower; let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires); let wsNew : List OpWire := [⟨.node l0 .p0, .sock 2, em.weight⟩, ⟨.node l1 .p0, .sock 3, em.weight⟩, ⟨.node fP .p0, .sock 0, PosHomeo.id⟩, ⟨.sock 1, .node fN .p0, PosHomeo.id⟩, ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩, ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩, ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩, ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩]
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid = (⟨⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ :: ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ :: removeOpNodes uid vid net.nodes,
        contractSockets4Op (wsNew ++ bw), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; rfl
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := (by unfold detachAux4; simp); have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := (by unfold detachAux4; simp); have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := (by unfold detachAux4; simp [hne.symm]); have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := (by unfold detachAux4; simp [hne.symm]); have hnoD0 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip _ heL e he h.symm); have hnoS1 := baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heL h); have hnoD2 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip _ hev1 e he h.symm); have hnoD3 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm); have hAF := append_fresh4_clean hC uid vid hne wsNew (dupLam_wsNew_pl_nsb net.nextId em.weight).1 (dupLam_wsNew_pl_nsb net.nextId em.weight).2
    (fun a ha => by simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact Or.inr ⟨0, by decide, .p0, rfl⟩
                    · exact Or.inr ⟨1, by decide, .p0, rfl⟩
                    · exact Or.inr ⟨2, by decide, .p0, rfl⟩
                    · exact Or.inl ⟨1, by decide, rfl, hnoS1⟩
                    · exact Or.inr ⟨0, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨1, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨3, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨3, by decide, .p2, rfl⟩)
    (fun a ha => by simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact Or.inl ⟨2, by decide, rfl, hnoD2⟩
                    · exact Or.inl ⟨3, by decide, rfl, hnoD3⟩
                    · exact Or.inl ⟨0, by decide, rfl, hnoD0⟩
                    · exact Or.inr ⟨3, by decide, .p0, rfl⟩
                    · exact Or.inr ⟨2, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨2, by decide, .p2, rfl⟩
                    · exact Or.inr ⟨0, by decide, .p2, rfl⟩
                    · exact Or.inr ⟨1, by decide, .p2, rfl⟩)
  have hbw_L : ⟨.sock 0, .sock 1, wL⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heL (by intro ⟨h1, _⟩; cases h1); rwa [hdet0, hdet1] at h); have hbw_v1 : ⟨.sock 2, dv1, wv1⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨h1, _⟩; cases h1); rwa [hdet2, detachAux4_plain uid vid dv1 hdv1.1 hdv1.2.1 hdv1.2.2.1 hdv1.2.2.2] at h); have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1); rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h); have hns_dv1 := fun k => (hC.wf.noSock _ hev1 k).2; have hns_dv2 := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hAF.1 hAF.2.1 (a0 := ⟨.node fP .p0, .sock 0, PosHomeo.id⟩) (b0 := ⟨.sock 0, .sock 1, wL⟩) (a1 := ⟨.node fP .p0, .sock 1, PosHomeo.comp PosHomeo.id wL⟩) (b1 := ⟨.sock 1, .node fN .p0, PosHomeo.id⟩) (a2 := ⟨.node l0 .p0, .sock 2, em.weight⟩) (b2 := ⟨.sock 2, dv1, wv1⟩) (a3 := ⟨.node l1 .p0, .sock 3, em.weight⟩) (b3 := ⟨.sock 3, dv2, wv2⟩) (List.mem_append_left _ (mem8_2 ..)) (List.mem_append_right _ hbw_L) rfl ((fun h => by cases h)) rfl ((fun h => by cases h))
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inl rfl), (hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_3 ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, (fun h => by cases h), rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_0 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v1, (fun h => by cases h), hns_dv1 0⟩), (fun h => by cases h), hns_dv1 1⟩),
                         rfl, (fun h => by cases h), rfl, hns_dv1 2⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_1 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v2, (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, (fun h => by cases h), rfl, hns_dv2 3⟩)
  have hN4 := freshNodes4_wf hC.wf uid vid ⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ rfl rfl rfl rfl; have hnoSock' := hAF.2.2.1; have hwireLt' := hAF.2.2.2; generalize hwsOut : contractSockets4Op (wsNew ++ bw) = wsOut at hC4 hnoSock' hwireLt' hStep; rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl, ⟨⟨hN4.1, hN4.2, hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩, rfl, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), fun nd hnd h1 h2 => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hnd, by simp [h1, h2]⟩)))), hC4.2.2.2.2.1 ((fun h => by cases h)) (hns_dv1 3), hC4.2.2.2.1, hC4.2.2.2.2.2.1 ((fun h => by cases h)) ((fun h => by cases h)) ((fun h => by cases h)) ((fun h => by cases h)), hC4.2.2.1 _ (List.mem_append_left _ (mem8_4 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), hC4.2.2.1 _ (List.mem_append_left _ (mem8_5 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), hC4.2.2.1 _ (List.mem_append_left _ (mem8_6 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), hC4.2.2.1 _ (List.mem_append_left _ (mem8_7 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 =>
            let hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            hC4.2.2.1 e (List.mem_append_right _ hu.1) hu.2⟩
private theorem step_dupComm_clean {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg) (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0) (hcomm : em.weight.fwd u.fanPt ≠ v.fanPt) {su1 su2 dv1 dv2 : PortEndpoint} {wu1 wu2 wv1 wv2 : PosHomeo} (heu1 : ⟨su1, .node uid .p1, wu1⟩ ∈ net.wires) (heu2 : ⟨su2, .node uid .p2, wu2⟩ ∈ net.wires) (hev1 : ⟨.node vid .p1, dv1, wv1⟩ ∈ net.wires) (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires) (hsu1 : su1 ≠ .node uid .p1 ∧ su1 ≠ .node uid .p2 ∧ su1 ≠ .node vid .p1 ∧ su1 ≠ .node vid .p2) (hsu2 : su2 ≠ .node uid .p1 ∧ su2 ≠ .node uid .p2 ∧ su2 ≠ .node vid .p1 ∧ su2 ≠ .node vid .p2) (hdv1 : dv1 ≠ .node uid .p1 ∧ dv1 ≠ .node uid .p2 ∧ dv1 ≠ .node vid .p1 ∧ dv1 ≠ .node vid .p2) (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid; let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3; let wN := PosHomeo.comp v.fanWire em.weight.inv; let wP := PosHomeo.comp u.fanWire em.weight; let tN := FanStep.dupCommN em.weight :: v.tower; let tP := FanStep.dupCommP em.weight :: u.tower
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧ net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧ res.2 = some .comm ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId + 4 ∧ (⟨cn0, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ : OpNode) ∈ res.1.nodes ∧ (⟨cn1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ : OpNode) ∈ res.1.nodes ∧ (⟨cp0, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ : OpNode) ∈ res.1.nodes ∧ (⟨cp1, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ : OpNode) ∈ res.1.nodes ∧ (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd ∈ res.1.nodes) ∧ ⟨su1, .node cn0 .p0, PosHomeo.comp wu1 PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨su2, .node cn1 .p0, PosHomeo.comp wu2 PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node cp0 .p0, dv1, PosHomeo.comp PosHomeo.id wv1⟩ ∈ res.1.wires ∧ ⟨.node cp1 .p0, dv2, PosHomeo.comp PosHomeo.id wv2⟩ ∈ res.1.wires ∧ ⟨.node cn0 .p1, .node cp0 .p1, em.weight⟩ ∈ res.1.wires ∧ ⟨.node cn0 .p2, .node cp1 .p1, em.weight⟩ ∈ res.1.wires ∧ ⟨.node cn1 .p1, .node cp0 .p2, em.weight⟩ ∈ res.1.wires ∧ ⟨.node cn1 .p2, .node cp1 .p2, em.weight⟩ ∈ res.1.wires ∧ (∀ e ∈ net.wires, e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 → e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 → e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 → e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := (by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu); have hfv : findOpNode net.nodes vid = some v := (by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv); have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := (by rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem); let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3; let wN := PosHomeo.comp v.fanWire em.weight.inv; let wP := PosHomeo.comp u.fanWire em.weight; let tN := FanStep.dupCommN em.weight :: v.tower; let tP := FanStep.dupCommP em.weight :: u.tower; let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires); let wsNew : List OpWire := [⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩, ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩, ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩, ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩, ⟨.node cn0 .p1, .node cp0 .p1, em.weight⟩, ⟨.node cn0 .p2, .node cp1 .p1, em.weight⟩, ⟨.node cn1 .p1, .node cp0 .p2, em.weight⟩, ⟨.node cn1 .p2, .node cp1 .p2, em.weight⟩]
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid = (⟨⟨cn0, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ :: ⟨cn1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ :: ⟨cp0, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ :: ⟨cp1, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ ::
        removeOpNodes uid vid net.nodes, contractSockets4Op (wsNew ++ bw), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .comm) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; rw [if_neg hcomm]; rfl
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := (by unfold detachAux4; simp); have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := (by unfold detachAux4; simp); have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := (by unfold detachAux4; simp [hne.symm]); have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := (by unfold detachAux4; simp [hne.symm]); have hnoS0 := baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip e he _ heu1 h); have hnoS1 := baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heu2 h); have hnoD2 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip _ hev1 e he h.symm); have hnoD3 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm); have hAF := append_fresh4_clean hC uid vid hne wsNew (dupComm_wsNew_pl_nsb net.nextId em.weight).1 (dupComm_wsNew_pl_nsb net.nextId em.weight).2
    (fun a ha => by simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact Or.inl ⟨0, by decide, rfl, hnoS0⟩
                    · exact Or.inl ⟨1, by decide, rfl, hnoS1⟩
                    · exact Or.inr ⟨2, by decide, .p0, rfl⟩
                    · exact Or.inr ⟨3, by decide, .p0, rfl⟩
                    · exact Or.inr ⟨0, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨0, by decide, .p2, rfl⟩
                    · exact Or.inr ⟨1, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨1, by decide, .p2, rfl⟩)
    (fun a ha => by simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact Or.inr ⟨0, by decide, .p0, rfl⟩
                    · exact Or.inr ⟨1, by decide, .p0, rfl⟩
                    · exact Or.inl ⟨2, by decide, rfl, hnoD2⟩
                    · exact Or.inl ⟨3, by decide, rfl, hnoD3⟩
                    · exact Or.inr ⟨2, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨3, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨2, by decide, .p2, rfl⟩
                    · exact Or.inr ⟨3, by decide, .p2, rfl⟩)
  have hbw_u1 : ⟨su1, .sock 0, wu1⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heu1 (by intro ⟨_, h2⟩; cases h2); rwa [hdet0, detachAux4_plain uid vid su1 hsu1.1 hsu1.2.1 hsu1.2.2.1 hsu1.2.2.2] at h); have hbw_u2 : ⟨su2, .sock 1, wu2⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heu2 (by intro ⟨_, h2⟩; cases h2); rwa [hdet1, detachAux4_plain uid vid su2 hsu2.1 hsu2.2.1 hsu2.2.2.1 hsu2.2.2.2] at h); have hbw_v1 : ⟨.sock 2, dv1, wv1⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨h1, _⟩; cases h1); rwa [hdet2, detachAux4_plain uid vid dv1 hdv1.1 hdv1.2.1 hdv1.2.2.1 hdv1.2.2.2] at h); have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1); rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h); have hns_su1 := fun k => (hC.wf.noSock _ heu1 k).1; have hns_su2 := fun k => (hC.wf.noSock _ heu2 k).1
  have hns_dv1 := fun k => (hC.wf.noSock _ hev1 k).2; have hns_dv2 := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hAF.1 hAF.2.1 (a0 := ⟨su1, .sock 0, wu1⟩) (b0 := ⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩) (a1 := ⟨su2, .sock 1, wu2⟩) (b1 := ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩) (a2 := ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩) (b2 := ⟨.sock 2, dv1, wv1⟩) (a3 := ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩) (b3 := ⟨.sock 3, dv2, wv2⟩) (List.mem_append_right _ hbw_u1) (List.mem_append_left _ (mem8_0 ..)) rfl (hns_su1 0) rfl ((fun h => by cases h))
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_u2, hns_su2 0, (fun h => by cases h)⟩), (hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_1 ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, hns_su2 1, rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_2 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v1, (fun h => by cases h), hns_dv1 0⟩), (fun h => by cases h), hns_dv1 1⟩),
                         rfl, (fun h => by cases h), rfl, hns_dv1 2⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_3 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v2, (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, (fun h => by cases h), rfl, hns_dv2 3⟩)
  have hN4 := freshNodes4_wf hC.wf uid vid ⟨cn0, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ⟨cn1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ⟨cp0, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ ⟨cp1, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ rfl rfl rfl rfl; have hnoSock' := hAF.2.2.1; have hwireLt' := hAF.2.2.2; generalize hwsOut : contractSockets4Op (wsNew ++ bw) = wsOut at hC4 hnoSock' hwireLt' hStep; rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl, ⟨⟨hN4.1, hN4.2, hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩, rfl, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), fun nd hnd h1 h2 => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hnd, by simp [h1, h2]⟩)))), hC4.2.2.2.2.2.2 (hns_su1 1) ((fun h => by cases h)) (hns_su1 2) ((fun h => by cases h)) (hns_su1 3) ((fun h => by cases h)), hC4.2.2.2.2.2.1 (hns_su2 2) ((fun h => by cases h)) (hns_su2 3) ((fun h => by cases h)), hC4.2.2.2.2.1 ((fun h => by cases h)) (hns_dv1 3), hC4.2.2.2.1, hC4.2.2.1 _ (List.mem_append_left _ (mem8_4 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), hC4.2.2.1 _ (List.mem_append_left _ (mem8_5 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), hC4.2.2.1 _ (List.mem_append_left _ (mem8_6 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), hC4.2.2.1 _ (List.mem_append_left _ (mem8_7 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 =>
            let hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            hC4.2.2.1 e (List.mem_append_right _ hu.1) hu.2⟩
private theorem step_dupApp_clean {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .app) (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0) {su1 su2 sv1 dv2 : PortEndpoint} {wu1 wu2 wv1 wv2 : PosHomeo} (heu1 : ⟨su1, .node uid .p1, wu1⟩ ∈ net.wires) (heu2 : ⟨su2, .node uid .p2, wu2⟩ ∈ net.wires) (hev1 : ⟨sv1, .node vid .p1, wv1⟩ ∈ net.wires) (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires) (hsu1 : su1 ≠ .node uid .p1 ∧ su1 ≠ .node uid .p2 ∧ su1 ≠ .node vid .p1 ∧ su1 ≠ .node vid .p2) (hsu2 : su2 ≠ .node uid .p1 ∧ su2 ≠ .node uid .p2 ∧ su2 ≠ .node vid .p1 ∧ su2 ≠ .node vid .p2) (hsv1 : sv1 ≠ .node uid .p1 ∧ sv1 ≠ .node uid .p2 ∧ sv1 ≠ .node vid .p1 ∧ sv1 ≠ .node vid .p2) (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid; let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3; let wNew := PosHomeo.comp u.fanWire em.weight; let tNew := FanStep.dupCommP em.weight :: u.tower
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧ net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧ res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId + 4 ∧ (⟨a0, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧ (⟨a1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧ (⟨fN, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ : OpNode) ∈ res.1.nodes ∧ (⟨fP, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩ : OpNode) ∈ res.1.nodes ∧ (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd ∈ res.1.nodes) ∧ ⟨su1, .node a0 .p0, PosHomeo.comp wu1 em.weight⟩ ∈ res.1.wires ∧ ⟨su2, .node a1 .p0, PosHomeo.comp wu2 em.weight⟩ ∈ res.1.wires ∧ ⟨sv1, .node fN .p0, PosHomeo.comp wv1 PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node fP .p0, dv2, PosHomeo.comp PosHomeo.id wv2⟩ ∈ res.1.wires ∧ ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩ ∈ res.1.wires ∧ ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩ ∈ res.1.wires ∧ (∀ e ∈ net.wires, e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 → e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 → e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 → e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := (by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu); have hfv : findOpNode net.nodes vid = some v := (by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv); have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := (by rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem); let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3; let wNew := PosHomeo.comp u.fanWire em.weight; let tNew := FanStep.dupCommP em.weight :: u.tower; let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires); let wsNew : List OpWire := [⟨.sock 0, .node a0 .p0, em.weight⟩, ⟨.sock 1, .node a1 .p0, em.weight⟩, ⟨.sock 2, .node fN .p0, PosHomeo.id⟩, ⟨.node fP .p0, .sock 3, PosHomeo.id⟩, ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩, ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩, ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩, ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩]
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid = (⟨⟨a0, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨a1, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨fN, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ :: ⟨fP, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩ ::
        removeOpNodes uid vid net.nodes, contractSockets4Op (wsNew ++ bw), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; rfl
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := (by unfold detachAux4; simp); have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := (by unfold detachAux4; simp); have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := (by unfold detachAux4; simp [hne.symm]); have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := (by unfold detachAux4; simp [hne.symm]); have hnoS0 := baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip e he _ heu1 h); have hnoS1 := baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heu2 h); have hnoS2 := baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip e he _ hev1 h); have hnoD3 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm); have hAF := append_fresh4_clean hC uid vid hne wsNew (dupApp_wsNew_pl_nsb net.nextId em.weight).1 (dupApp_wsNew_pl_nsb net.nextId em.weight).2
    (fun a ha => by simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact Or.inl ⟨0, by decide, rfl, hnoS0⟩
                    · exact Or.inl ⟨1, by decide, rfl, hnoS1⟩
                    · exact Or.inl ⟨2, by decide, rfl, hnoS2⟩
                    · exact Or.inr ⟨3, by decide, .p0, rfl⟩
                    · exact Or.inr ⟨2, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨2, by decide, .p2, rfl⟩
                    · exact Or.inr ⟨0, by decide, .p2, rfl⟩
                    · exact Or.inr ⟨1, by decide, .p2, rfl⟩)
    (fun a ha => by simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact Or.inr ⟨0, by decide, .p0, rfl⟩
                    · exact Or.inr ⟨1, by decide, .p0, rfl⟩
                    · exact Or.inr ⟨2, by decide, .p0, rfl⟩
                    · exact Or.inl ⟨3, by decide, rfl, hnoD3⟩
                    · exact Or.inr ⟨0, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨1, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨3, by decide, .p1, rfl⟩
                    · exact Or.inr ⟨3, by decide, .p2, rfl⟩)
  have hbw_u1 : ⟨su1, .sock 0, wu1⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heu1 (by intro ⟨_, h2⟩; cases h2); rwa [hdet0, detachAux4_plain uid vid su1 hsu1.1 hsu1.2.1 hsu1.2.2.1 hsu1.2.2.2] at h); have hbw_u2 : ⟨su2, .sock 1, wu2⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heu2 (by intro ⟨_, h2⟩; cases h2); rwa [hdet1, detachAux4_plain uid vid su2 hsu2.1 hsu2.2.1 hsu2.2.2.1 hsu2.2.2.2] at h); have hbw_v1 : ⟨sv1, .sock 2, wv1⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨_, h2⟩; cases h2); rwa [hdet2, detachAux4_plain uid vid sv1 hsv1.1 hsv1.2.1 hsv1.2.2.1 hsv1.2.2.2] at h); have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1); rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h); have hns_su1 := fun k => (hC.wf.noSock _ heu1 k).1; have hns_su2 := fun k => (hC.wf.noSock _ heu2 k).1
  have hns_sv1 := fun k => (hC.wf.noSock _ hev1 k).1; have hns_dv2 := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hAF.1 hAF.2.1 (a0 := ⟨su1, .sock 0, wu1⟩) (b0 := ⟨.sock 0, .node a0 .p0, em.weight⟩) (a1 := ⟨su2, .sock 1, wu2⟩) (b1 := ⟨.sock 1, .node a1 .p0, em.weight⟩) (a2 := ⟨sv1, .sock 2, wv1⟩) (b2 := ⟨.sock 2, .node fN .p0, PosHomeo.id⟩) (a3 := ⟨.node fP .p0, .sock 3, PosHomeo.id⟩) (b3 := ⟨.sock 3, dv2, wv2⟩) (List.mem_append_right _ hbw_u1) (List.mem_append_left _ (mem8_0 ..)) rfl (hns_su1 0) rfl ((fun h => by cases h))
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_u2, hns_su2 0, (fun h => by cases h)⟩), (hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_1 ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, hns_su2 1, rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v1, hns_sv1 0, (fun h => by cases h)⟩), hns_sv1 1, (fun h => by cases h)⟩), (hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_2 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩),
                         rfl, hns_sv1 2, rfl, (fun h => by cases h)⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_3 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v2, (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, (fun h => by cases h), rfl, hns_dv2 3⟩)
  have hN4 := freshNodes4_wf hC.wf uid vid ⟨a0, .negTag .app, 0, PosHomeo.id, 0, []⟩ ⟨a1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ⟨fN, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ ⟨fP, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩ rfl rfl rfl rfl; have hnoSock' := hAF.2.2.1; have hwireLt' := hAF.2.2.2; generalize hwsOut : contractSockets4Op (wsNew ++ bw) = wsOut at hC4 hnoSock' hwireLt' hStep; rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl, ⟨⟨hN4.1, hN4.2, hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩, rfl, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), fun nd hnd h1 h2 => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hnd, by simp [h1, h2]⟩)))), hC4.2.2.2.2.2.2 (hns_su1 1) ((fun h => by cases h)) (hns_su1 2) ((fun h => by cases h)) (hns_su1 3) ((fun h => by cases h)), hC4.2.2.2.2.2.1 (hns_su2 2) ((fun h => by cases h)) (hns_su2 3) ((fun h => by cases h)), hC4.2.2.2.2.1 (hns_sv1 3) ((fun h => by cases h)), hC4.2.2.2.1, hC4.2.2.1 _ (List.mem_append_left _ (mem8_4 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), hC4.2.2.1 _ (List.mem_append_left _ (mem8_5 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), hC4.2.2.1 _ (List.mem_append_left _ (mem8_6 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), hC4.2.2.1 _ (List.mem_append_left _ (mem8_7 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩), fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 =>
            let hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            hC4.2.2.1 e (List.mem_append_right _ hu.1) hu.2⟩
private theorem step_eraLam_loop_clean {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .eraNeg) (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0) {wL : PosHomeo} (heL : ⟨.node uid .p1, .node uid .p2, wL⟩ ∈ net.wires) (hnoV : ∀ e ∈ net.wires, e.src ≠ .node vid .p1 ∧ e.dst ≠ .node vid .p1 ∧ e.src ≠ .node vid .p2 ∧ e.dst ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid; let e1 := net.nextId; let e2 := net.nextId + 1
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧ net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧ res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId + 2 ∧ (⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧ (⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧ (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd ∈ res.1.nodes) ∧ ⟨.node e1 .p0, .node e2 .p0, PosHomeo.comp (PosHomeo.comp PosHomeo.id wL) PosHomeo.id⟩ ∈ res.1.wires ∧ (∀ e ∈ res.1.wires, e.src ≠ .node e1 .p1 ∧ e.dst ≠ .node e1 .p1 ∧ e.src ≠ .node e1 .p2 ∧ e.dst ≠ .node e1 .p2 ∧ e.src ≠ .node e2 .p1 ∧ e.dst ≠ .node e2 .p1 ∧ e.src ≠ .node e2 .p2 ∧ e.dst ≠ .node e2 .p2) ∧ (∀ e ∈ net.wires, e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 → e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 → e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 → e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := (by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu); have hfv : findOpNode net.nodes vid = some v := (by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv); have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := (by rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem); let e1 := net.nextId; let e2 := net.nextId + 1; let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires); let ws0 : List OpWire := ⟨.node e1 .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: bw
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid = (⟨⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: ⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: removeOpNodes uid vid net.nodes,
        contractSockets4Op ws0, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := (by unfold detachAux4; simp); have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := (by unfold detachAux4; simp); have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := (by unfold detachAux4; simp [hne.symm]); have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := (by unfold detachAux4; simp [hne.symm]); have hnoD0 : ∀ e ∈ bw, e.dst ≠ .sock 0 := baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip _ heL e he h.symm); have hnoS1 : ∀ e ∈ bw, e.src ≠ .sock 1 := baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heL h); have hno2 : ∀ e ∈ bw, e.src ≠ .sock 2 ∧ e.dst ≠ .sock 2 := fun e he => ⟨baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun x hx => (hnoV x hx).1) e he, baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun x hx => (hnoV x hx).2.1) e he⟩
  have hno3 : ∀ e ∈ bw, e.src ≠ .sock 3 ∧ e.dst ≠ .sock 3 := fun e he => ⟨baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun x hx => (hnoV x hx).2.2.1) e he, baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun x hx => (hnoV x hx).2.2.2) e he⟩
  have hbwN := fun (nid : Nat) (hge : net.nextId ≤ nid) (sl : PortSlot) => baseWires_no_node_ge hC.wf uid vid nid hge sl
  have hws0_PL : PortLinear ws0 := by
    refine portLinear_cons (portLinear_cons (baseWires_portLinear hC.wf hC.pl uid vid hne) hnoS1 (fun x hx => (hbwN e2 (by omega) .p0 x hx).2)) ?_ ?_
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact (hbwN e1 (by omega) .p0 x hx').1
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoD0 x hx'
  have hws0_NSB : NonSockBipartite ws0 := nonSockBip_cons (nonSockBip_cons (nonSockBip_of_bip (baseWires_bip hC uid vid hne)) (fun h => False.elim (h 1 rfl)) (fun h => False.elim (h 1 rfl))
      (fun x hx _ => (hbwN e2 (by omega) .p0 x hx).1))
      (fun _ h => by cases h)
      (fun _ x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · intro h; injection h with h1 _; dsimp only [e1, e2] at h1; omega
        · exact (hbwN e1 (by omega) .p0 x hx').2.symm)
      (fun _ _ hnsX => hnsX 0)
  have hbw_L : ⟨.sock 0, .sock 1, wL⟩ ∈ bw := (by have h := mem_baseWires_of_mem uid vid heL (by intro ⟨h1, _⟩; cases h1); rwa [hdet0, hdet1] at h); obtain ⟨hPL1, hNSB1, hm1⟩ := contractOneSocketOp_pair_nsb hws0_PL hws0_NSB (e1 := ⟨.node e1 .p0, .sock 0, PosHomeo.id⟩) (e2 := ⟨.sock 0, .sock 1, wL⟩) (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_L))
    rfl (fun h => by cases h) rfl (fun h => by cases h)
  obtain ⟨hPL2, hNSB2, hm2⟩ := contractOneSocketOp_pair_nsb hPL1 hNSB1 (e1 := ⟨.node e1 .p0, .sock 1, PosHomeo.comp PosHomeo.id wL⟩) (e2 := ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩) ((hm1 _).mpr (Or.inl rfl)) ((hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), (fun h => by cases h), (fun h => by cases h)⟩))
    rfl (fun h => by cases h) rfl (fun h => by cases h)
  have hno2_ws2 : ∀ e ∈ contractOneSocketOp 1 (contractOneSocketOp 0 ws0), e.src ≠ .sock 2 ∧ e.dst ≠ .sock 2 := by
    intro e he; rcases (hm2 e).mp he with rfl | ⟨he1, _, _⟩
    · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · rcases (hm1 e).mp he1 with rfl | ⟨he0, _, _⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · rcases List.mem_cons.mp he0 with rfl | h1
        · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          · exact hno2 e h2
  have hno3_ws2 : ∀ e ∈ contractOneSocketOp 1 (contractOneSocketOp 0 ws0), e.src ≠ .sock 3 ∧ e.dst ≠ .sock 3 := by
    intro e he; rcases (hm2 e).mp he with rfl | ⟨he1, _, _⟩
    · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · rcases (hm1 e).mp he1 with rfl | ⟨he0, _, _⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · rcases List.mem_cons.mp he0 with rfl | h1
        · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          · exact hno3 e h2
  have hcs4 : contractSockets4Op ws0 = contractOneSocketOp 1 (contractOneSocketOp 0 ws0) := by unfold contractSockets4Op; rw [contractOneSocketOp_unused hno2_ws2, contractOneSocketOp_unused hno3_ws2]
  have hnoSock' : ∀ e ∈ contractSockets4Op ws0, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock ws0 (fun e he k hk => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩
        · exact baseWires_noSock_ge4 hC.wf uid vid e h2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op ws0, (∀ id sl, e.src = .node id sl → id < net.nextId + 2) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId + 2) :=
    contractSockets4Op_wireLt ws0 (net.nextId + 2) (fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => by injection h with h1 _; dsimp only [e1] at h1; omega, fun _ _ h => (nomatch h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by injection h with h1 _; dsimp only [e2] at h1; omega⟩
        · have hlt := baseWires_lt hC.wf uid vid h2
          exact ⟨fun id sl h => Nat.lt_of_lt_of_le (hlt.1 id sl h) (Nat.le_add_right _ _), fun id sl h => Nat.lt_of_lt_of_le (hlt.2 id sl h) (Nat.le_add_right _ _)⟩)
  have hnf := freshNodes2_wf hC.wf uid vid ⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ ⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ rfl rfl; rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl, ⟨⟨hnf.1, hnf.2, hnoSock', hwireLt'⟩, hcs4 ▸ hPL2, bip_of_nonSockBip (hcs4 ▸ hNSB2) hnoSock'⟩, rfl, List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), fun nd hnd h1 h2 => by simp [removeOpNodes, hnd, h1, h2], by rw [hcs4]; exact (hm2 _).mpr (Or.inl rfl),
          fun e he => by
            rw [hcs4] at he; have hslot : ∀ (a b : Nat) (s1 s2 : PortSlot), s1 ≠ s2 → PortEndpoint.node a s1 ≠ .node b s2 := fun _ _ _ _ hs h => hs (by cases h; rfl)
            rcases (hm2 e).mp he with rfl | ⟨he1, _, _⟩
            · refine ⟨hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide)⟩
            · rcases (hm1 e).mp he1 with rfl | ⟨he0, _, _⟩
              · refine ⟨hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h)⟩
              · rcases List.mem_cons.mp he0 with rfl | h1
                · refine ⟨hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h)⟩
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · refine ⟨(fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide)⟩
                  · exact ⟨(hbwN e1 (by omega) .p1 e h2).1, (hbwN e1 (by omega) .p1 e h2).2, (hbwN e1 (by omega) .p2 e h2).1, (hbwN e1 (by omega) .p2 e h2).2, (hbwN e2 (by omega) .p1 e h2).1, (hbwN e2 (by omega) .p1 e h2).2,
                           (hbwN e2 (by omega) .p2 e h2).1, (hbwN e2 (by omega) .p2 e h2).2⟩,
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            rw [hcs4]; have hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            exact (hm2 e).mpr (Or.inr ⟨(hm1 e).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu.1),
              (hu.2 0 (by decide)).1, (hu.2 0 (by decide)).2⟩), (hu.2 1 (by decide)).1, (hu.2 1 (by decide)).2⟩)⟩
private theorem step_eraEra_clean {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .eraPos) (hvt : v.tag = .negTag .eraNeg) (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0) (hnoUV : ∀ e ∈ net.wires, e.src ≠ .node uid .p1 ∧ e.dst ≠ .node uid .p1 ∧ e.src ≠ .node uid .p2 ∧ e.dst ≠ .node uid .p2 ∧ e.src ≠ .node vid .p1 ∧ e.dst ≠ .node vid .p1 ∧ e.src ≠ .node vid .p2 ∧ e.dst ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧ net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧ res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId ∧ (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd ∈ res.1.nodes) ∧ (∀ e ∈ net.wires, e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 → e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 → e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 → e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := (by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu); have hfv : findOpNode net.nodes vid = some v := (by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv); have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := (by rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem); let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires); have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨removeOpNodes uid vid net.nodes, contractSockets4Op bw, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := (by unfold detachAux4; simp); have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := (by unfold detachAux4; simp); have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := (by unfold detachAux4; simp [hne.symm]); have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := (by unfold detachAux4; simp [hne.symm]); have hbwPL : PortLinear bw := baseWires_portLinear hC.wf hC.pl uid vid hne; have hno0 : ∀ e ∈ bw, e.src ≠ .sock 0 ∧ e.dst ≠ .sock 0 := fun e he => ⟨baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun x hx => (hnoUV x hx).1) e he, baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun x hx => (hnoUV x hx).2.1) e he⟩
  have hno1 : ∀ e ∈ bw, e.src ≠ .sock 1 ∧ e.dst ≠ .sock 1 := fun e he => ⟨baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun x hx => (hnoUV x hx).2.2.1) e he, baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun x hx => (hnoUV x hx).2.2.2.1) e he⟩
  have hno2 : ∀ e ∈ bw, e.src ≠ .sock 2 ∧ e.dst ≠ .sock 2 := fun e he => ⟨baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun x hx => (hnoUV x hx).2.2.2.2.1) e he, baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun x hx => (hnoUV x hx).2.2.2.2.2.1) e he⟩
  have hno3 : ∀ e ∈ bw, e.src ≠ .sock 3 ∧ e.dst ≠ .sock 3 := fun e he => ⟨baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun x hx => (hnoUV x hx).2.2.2.2.2.2.1) e he, baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun x hx => (hnoUV x hx).2.2.2.2.2.2.2) e he⟩
  have hcs4 : contractSockets4Op bw = bw := (by unfold contractSockets4Op; rw [contractOneSocketOp_unused hno0, contractOneSocketOp_unused hno1, contractOneSocketOp_unused hno2, contractOneSocketOp_unused hno3]); have hnoSock' : ∀ e ∈ contractSockets4Op bw, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k := contractSockets4Op_noSock bw (baseWires_noSock_ge4 hC.wf uid vid); have hwireLt' : ∀ e ∈ contractSockets4Op bw, (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId) := contractSockets4Op_wireLt bw net.nextId (fun e he => baseWires_lt hC.wf uid vid he); rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl, ⟨⟨fun nd h => hC.wf.idLt nd (List.mem_filter.mp h).1, fun a ha b hb => hC.wf.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
            hnoSock', hwireLt'⟩, (by rw [hcs4]; exact hbwPL), (by rw [hcs4]; exact baseWires_bip hC uid vid hne)⟩, rfl, fun nd hnd h1 h2 => by simp [removeOpNodes, hnd, h1, h2],
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            rw [hcs4]
            exact (untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩).1⟩
private def tagSlotIsSrc : NodeTag → PortSlot → Bool
  | .posTag .lam, .p0 | .posTag .lam, .p1 => true
  | .posTag .dupPos, .p0 => true
  | .posTag .eraPos, .p0 => true
  | .negTag .app, .p2 => true
  | .negTag .dupNeg, .p1 | .negTag .dupNeg, .p2 => true
  | _, _ => false
private def epIsSrcOf (st : OpCompileState) (ep : PortEndpoint) : Prop := ∃ nd ∈ st.nodes, ∃ sl : PortSlot, ep = .node nd.id sl ∧ tagSlotIsSrc nd.tag sl = true
private def epIsDstOf (st : OpCompileState) (ep : PortEndpoint) : Prop := ep = .root ∨ ∃ nd ∈ st.nodes, ∃ sl : PortSlot, ep = .node nd.id sl ∧ tagSlotIsSrc nd.tag sl = false
private structure CompileCleanInv (st : OpCompileState) : Prop where
  idLt   : ∀ nd ∈ st.nodes, nd.id < st.nextId
  nodup  : ∀ u ∈ st.nodes, ∀ v ∈ st.nodes, u.id = v.id → u = v
  noSock : ∀ e ∈ st.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt : ∀ e ∈ st.wires, (∀ id sl, e.src = .node id sl → id < st.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < st.nextId)
  pl     : PortLinear st.wires
  srcPol : ∀ e ∈ st.wires, epIsSrcOf st e.src
  dstPol : ∀ e ∈ st.wires, epIsDstOf st e.dst
private theorem compileCleanInv_bip {st : OpCompileState} (h : CompileCleanInv st) : PortBipartite st.wires := by
  intro e1 h1 e2 h2 heq; rcases h.srcPol e1 h1 with ⟨u, hu, sl1, hs1, hts1⟩
  rcases h.dstPol e2 h2 with hr | ⟨v, hv, sl2, hd2, hts2⟩
  · rw [hs1, hr] at heq; cases heq
  · rw [hs1, hd2] at heq; injection heq with hid hsl; subst hsl
    have huv : u = v := h.nodup u hu v hv hid; subst huv; rw [hts1] at hts2; cases hts2
private theorem epIsSrcOf_mono {st st' : OpCompileState} (hsub : ∀ nd ∈ st.nodes, nd ∈ st'.nodes) {ep : PortEndpoint} (h : epIsSrcOf st ep) : epIsSrcOf st' ep := by rcases h with ⟨nd, hnd, sl, heq, ht⟩; exact ⟨nd, hsub nd hnd, sl, heq, ht⟩
private theorem epIsDstOf_mono {st st' : OpCompileState} (hsub : ∀ nd ∈ st.nodes, nd ∈ st'.nodes) {ep : PortEndpoint} (h : epIsDstOf st ep) : epIsDstOf st' ep := h.imp id (fun ⟨nd, hnd, sl, heq, ht⟩ => ⟨nd, hsub nd hnd, sl, heq, ht⟩)
private theorem addNode_cleanInv {st : OpCompileState} (h : CompileCleanInv st) (tag : NodeTag) (orig : Nat) :
    let st1 := (st.addNode tag orig).1
    CompileCleanInv st1 ∧ st1.nextId = st.nextId + 1 ∧ (∀ nd ∈ st.nodes, nd ∈ st1.nodes) ∧ st1.wires = st.wires ∧
    (⟨st.nextId, tag, orig, PosHomeo.id, 0, []⟩ : OpNode) ∈ st1.nodes := by
  have hsub : ∀ nd ∈ st.nodes, nd ∈ (st.addNode tag orig).1.nodes := fun nd hnd => List.mem_cons_of_mem _ hnd
  refine ⟨⟨fun nd hnd => by rcases List.mem_cons.mp hnd with rfl | h0; exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt (h.idLt nd h0),
           fun u hu v hv heq => by
             rcases List.mem_cons.mp hu with rfl | hu0 <;> rcases List.mem_cons.mp hv with rfl | hv0
             · rfl
             · exact False.elim (Nat.lt_irrefl _ (heq ▸ h.idLt v hv0))
             · exact False.elim (Nat.lt_irrefl _ (heq.symm ▸ h.idLt u hu0))
             · exact h.nodup u hu0 v hv0 heq, h.noSock, fun e he => ⟨fun id sl hs => Nat.lt_succ_of_lt ((h.wireLt e he).1 id sl hs), fun id sl hd => Nat.lt_succ_of_lt ((h.wireLt e he).2 id sl hd)⟩, h.pl, fun e he => epIsSrcOf_mono hsub (h.srcPol e he), fun e he => epIsDstOf_mono hsub (h.dstPol e he)⟩,
          rfl, hsub, rfl, List.mem_cons_self ..⟩
private theorem addWire_cleanInv {st : OpCompileState} (h : CompileCleanInv st) {src dst : PortEndpoint} (w : PosHomeo) (hSpol : epIsSrcOf st src) (hDpol : epIsDstOf st dst) (hSfresh : ∀ e ∈ st.wires, e.src ≠ src) (hDfresh : ∀ e ∈ st.wires, e.dst ≠ dst) : CompileCleanInv (st.addWire src dst w) := by
  have hSns : ∀ k, src ≠ .sock k := fun k hc => by rcases hSpol with ⟨_, _, _, hs, _⟩; rw [hc] at hs; cases hs
  have hDns : ∀ k, dst ≠ .sock k := fun k hc => by
    rcases hDpol with hr | ⟨_, _, _, hd, _⟩
    · rw [hc] at hr; cases hr
    · rw [hc] at hd; cases hd
  have hSlt : ∀ id sl, src = .node id sl → id < st.nextId := fun id sl hs => by rcases hSpol with ⟨nd, hnd, sl', hs', _⟩; rw [hs] at hs'; injection hs' with hid _; subst hid; exact h.idLt nd hnd
  have hDlt : ∀ id sl, dst = .node id sl → id < st.nextId := fun id sl hd => by
    rcases hDpol with hr | ⟨nd, hnd, sl', hd', _⟩
    · rw [hd] at hr; cases hr
    · rw [hd] at hd'; injection hd' with hid _; subst hid; exact h.idLt nd hnd
  refine ⟨h.idLt, h.nodup, fun e he k => by rcases List.mem_cons.mp he with rfl | he0; exact ⟨hSns k, hDns k⟩; exact h.noSock e he0 k, fun e he => by rcases List.mem_cons.mp he with rfl | he0; exact ⟨hSlt, hDlt⟩; exact h.wireLt e he0,
          ⟨fun a ha b hb heq => by
             rcases List.mem_cons.mp ha with rfl | ha0 <;> rcases List.mem_cons.mp hb with rfl | hb0
             · rfl
             · exact False.elim (hSfresh b hb0 heq.symm)
             · exact False.elim (hSfresh a ha0 heq)
             · exact h.pl.1 a ha0 b hb0 heq,
           fun a ha b hb heq => by
             rcases List.mem_cons.mp ha with rfl | ha0 <;> rcases List.mem_cons.mp hb with rfl | hb0
             · rfl
             · exact False.elim (hDfresh b hb0 heq.symm)
             · exact False.elim (hDfresh a ha0 heq)
             · exact h.pl.2 a ha0 b hb0 heq⟩, fun e he => by rcases List.mem_cons.mp he with rfl | he0; exact hSpol; exact h.srcPol e he0,
          fun e he => by rcases List.mem_cons.mp he with rfl | he0; exact hDpol; exact h.dstPol e he0⟩
private theorem wireVarUsesOp_cleanInv (uses : List (PortEndpoint × Nat)) : ∀ (srcEp : PortEndpoint) (st : OpCompileState), CompileCleanInv st → epIsSrcOf st srcEp → (∀ e ∈ st.wires, e.src ≠ srcEp) → (∀ u ∈ uses, epIsDstOf st u.1 ∧ (∀ e ∈ st.wires, e.dst ≠ u.1)) → (uses.map Prod.fst).Nodup →
      let st' := wireVarUsesOp srcEp uses st
      CompileCleanInv st' ∧ st.nextId ≤ st'.nextId ∧ (∀ nd ∈ st.nodes, nd ∈ st'.nodes) ∧ (∀ e ∈ st.wires, e ∈ st'.wires) ∧ (∀ e ∈ st'.wires, e ∈ st.wires ∨ ((e.src = srcEp ∨ ∃ id sl, e.src = .node id sl ∧ st.nextId ≤ id) ∧
         (e.dst ∈ uses.map Prod.fst ∨ ∃ id sl, e.dst = .node id sl ∧ st.nextId ≤ id))) := by
  induction uses with
  | nil =>
    intro srcEp st hC hSpol hSfr _ _; obtain ⟨hC1, hnid1, hsub1, hws1, hnd1⟩ := addNode_cleanInv hC (.negTag .eraNeg) 0; have hDpol : epIsDstOf (st.addNode (.negTag .eraNeg) 0).1 (.node st.nextId .p0) := Or.inr ⟨_, hnd1, .p0, rfl, rfl⟩; have hDfr : ∀ e ∈ (st.addNode (.negTag .eraNeg) 0).1.wires, e.dst ≠ .node st.nextId .p0 := fun e he hc => by rw [hws1] at he; exact Nat.lt_irrefl _ ((hC.wireLt e he).2 _ _ hc)
    have hC2 := addWire_cleanInv hC1 PosHomeo.id (epIsSrcOf_mono hsub1 hSpol) hDpol (by rw [hws1]; exact hSfr) hDfr; refine ⟨hC2, by dsimp only [wireVarUsesOp, OpCompileState.addWire]; omega, hsub1, fun e he => List.mem_cons_of_mem _ (hws1 ▸ he), fun e he => ?_⟩; rcases List.mem_cons.mp he with rfl | he0
    · exact Or.inr ⟨Or.inl rfl, Or.inr ⟨st.nextId, .p0, rfl, Nat.le_refl _⟩⟩
    · exact Or.inl (hws1 ▸ he0)
  | cons hd tl ih =>
    intro srcEp st hC hSpol hSfr hUses hNodup; rcases hd with ⟨ep1, k1⟩
    cases tl with
    | nil =>
      have hu1 := hUses (ep1, k1) (List.mem_cons_self ..); have hC1 := addWire_cleanInv hC (iterateHomeo genx k1) hSpol hu1.1 hSfr hu1.2; refine ⟨hC1, Nat.le_refl _, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, fun e he => ?_⟩; rcases List.mem_cons.mp he with rfl | he0
      · exact Or.inr ⟨Or.inl rfl, Or.inl (List.mem_cons_self ..)⟩
      · exact Or.inl he0
    | cons hd2 tl2 =>
      have hu1 := hUses (ep1, k1) (List.mem_cons_self ..); have hNodup' := List.nodup_cons.mp hNodup; obtain ⟨hC1, hnid1, hsub1, hws1, hnd1⟩ := addNode_cleanInv hC (.negTag .dupNeg) st.nextOrigin; let st1 := (st.addNode (.negTag .dupNeg) st.nextOrigin).1; have hDupD : epIsDstOf st1 (.node st.nextId .p0) := Or.inr ⟨_, hnd1, .p0, rfl, rfl⟩; have hDupS1 : epIsSrcOf st1 (.node st.nextId .p1) := ⟨_, hnd1, .p1, rfl, rfl⟩; have hDupS2 : epIsSrcOf st1 (.node st.nextId .p2) := ⟨_, hnd1, .p2, rfl, rfl⟩; have hC2 := addWire_cleanInv hC1 PosHomeo.id (epIsSrcOf_mono hsub1 hSpol) hDupD (by rw [hws1]; exact hSfr) (fun e he hc => by rw [hws1] at he; exact Nat.lt_irrefl _ ((hC.wireLt e he).2 _ _ hc)); let st2 := st1.addWire srcEp (.node st.nextId .p0) PosHomeo.id; have hSrcNeP1 : srcEp ≠ .node st.nextId .p1 := fun hc => by rcases hSpol with ⟨nd, hnd, sl, hs, _⟩; rw [hc] at hs; injection hs with hid _; exact Nat.lt_irrefl _ (hid ▸ hC.idLt nd hnd)
      have hEp1NeP0 : ep1 ≠ .node st.nextId .p0 := fun hc => by
        rcases hu1.1 with hr | ⟨nd, hnd, sl, hd, _⟩
        · rw [hc] at hr; cases hr
        · rw [hc] at hd; injection hd with hid _; exact Nat.lt_irrefl _ (hid ▸ hC.idLt nd hnd)
      have hC3 := addWire_cleanInv hC2 (iterateHomeo genx k1) hDupS1 (epIsDstOf_mono hsub1 hu1.1)
        (fun e he hc => by
          rcases List.mem_cons.mp he with rfl | he0
          · exact hSrcNeP1 hc
          · rw [hws1] at he0; exact Nat.lt_irrefl _ ((hC.wireLt e he0).1 _ _ hc))
        (fun e he hc => by
          rcases List.mem_cons.mp he with rfl | he0
          · exact hEp1NeP0 hc.symm
          · rw [hws1] at he0; exact hu1.2 e he0 hc)
      let st3 := st2.addWire (.node st.nextId .p1) ep1 (iterateHomeo genx k1); have hRec := ih (.node st.nextId .p2) st3 hC3 hDupS2
        (fun e he hc => by
          rcases List.mem_cons.mp he with rfl | h1
          · cases hc
          · rcases List.mem_cons.mp h1 with rfl | he0
            · dsimp only at hc; rcases hSpol with ⟨nd, hnd, sl, hs, _⟩; rw [hc] at hs; injection hs with hid _; exact Nat.lt_irrefl _ (hid ▸ hC.idLt nd hnd)
            · rw [hws1] at he0; exact Nat.lt_irrefl _ ((hC.wireLt e he0).1 _ _ hc))
        (fun u hu => by
          have hu' := hUses u (List.mem_cons_of_mem _ hu); refine ⟨epIsDstOf_mono hsub1 hu'.1, fun e he hc => ?_⟩; rcases List.mem_cons.mp he with rfl | h1
          · dsimp only at hc; exact hNodup'.1 (hc ▸ List.mem_map.mpr ⟨u, hu, rfl⟩)
          · rcases List.mem_cons.mp h1 with rfl | he0
            · rcases hu'.1 with hr | ⟨nd, hnd, sl, hd, _⟩
              · rw [← hc] at hr; cases hr
              · rw [← hc] at hd; injection hd with hid _; exact Nat.lt_irrefl _ (hid ▸ hC.idLt nd hnd)
            · rw [hws1] at he0; exact hu'.2 e he0 hc)
        hNodup'.2
      rcases hRec with ⟨hCF, hnidF, hsubF, hwsF, hnewF⟩; have hst3_nid : st3.nextId = st.nextId + 1 := hnid1; refine ⟨hCF, Nat.le_trans (by omega) hnidF, fun nd hnd => hsubF nd (hsub1 nd hnd), fun e he => hwsF e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hws1 ▸ he))), fun e he => ?_⟩; rcases hnewF e he with he3 | ⟨hs, hd⟩
      · rcases List.mem_cons.mp he3 with rfl | h1
        · exact Or.inr ⟨Or.inr ⟨st.nextId, .p1, rfl, Nat.le_refl _⟩, Or.inl (List.mem_cons_self ..)⟩
        · rcases List.mem_cons.mp h1 with rfl | he0
          · exact Or.inr ⟨Or.inl rfl, Or.inr ⟨st.nextId, .p0, rfl, Nat.le_refl _⟩⟩
          · exact Or.inl (hws1 ▸ he0)
      · refine Or.inr ⟨?_, ?_⟩
        · rcases hs with hs' | ⟨id, sl, hs', hle⟩
          · exact Or.inr ⟨st.nextId, .p2, hs', Nat.le_refl _⟩
          · exact Or.inr ⟨id, sl, hs', by omega⟩
        · rcases hd with hmem | ⟨id, sl, hd', hle⟩
          · exact Or.inl (List.mem_cons_of_mem _ hmem)
          · exact Or.inr ⟨id, sl, hd', by omega⟩
private theorem filterMap_nodup_ep {α : Type} {f : Nat × PortEndpoint × Nat → Option α} {getEp : α → PortEndpoint} (hget : ∀ x a, f x = some a → getEp a = x.2.1) {l : List (Nat × PortEndpoint × Nat)} (hnd : (l.map (fun x => x.2.1)).Nodup) : ((l.filterMap f).map getEp).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    have hnd' := List.nodup_cons.mp hnd; simp only [List.filterMap_cons]
    cases hf : f hd with
    | none => exact ih hnd'.2
    | some a =>
      simp only [List.map_cons, List.nodup_cons]; refine ⟨fun hmem => ?_, ih hnd'.2⟩; rcases List.mem_map.mp hmem with ⟨b, hb, hbeq⟩
      rcases List.mem_filterMap.mp hb with ⟨y, hy, hfy⟩; have h1 := hget hd a hf; have h2 := hget y b hfy; rw [hbeq, h1] at h2; exact hnd'.1 (by dsimp only; rw [h2]; exact List.mem_map.mpr ⟨y, hy, rfl⟩)
private theorem compileOpRec_cleanInv (t : UTLC) : ∀ (st : OpCompileState), CompileCleanInv st →
      let res := compileOpRec t st; let st' := res.2.2
      CompileCleanInv st' ∧ st.nextId ≤ st'.nextId ∧ (∀ nd ∈ st.nodes, nd ∈ st'.nodes) ∧ (∀ e ∈ st.wires, e ∈ st'.wires) ∧ (∀ e ∈ st'.wires, e ∈ st.wires ∨ (∃ id sl, e.src = .node id sl ∧ st.nextId ≤ id) ∧ (∃ id sl, e.dst = .node id sl ∧ st.nextId ≤ id)) ∧ (∀ ep, res.1 = .port ep → (∃ id sl, ep = .node id sl ∧ st.nextId ≤ id) ∧ epIsSrcOf st' ep ∧ ∀ e ∈ st'.wires, e.src ≠ ep) ∧ (res.2.1.map (fun x => x.2.1)).Nodup ∧
      (∀ x ∈ res.2.1, (∃ id sl, x.2.1 = .node id sl ∧ st.nextId ≤ id) ∧ epIsDstOf st' x.2.1 ∧ ∀ e ∈ st'.wires, e.dst ≠ x.2.1) := by
  induction t with
  | var k =>
    intro st hC
    exact ⟨hC, Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => Or.inl h,
           (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h)⟩
  | lam body ih =>
    intro st hC; let lid := st.nextId; obtain ⟨hC1, hnid1, hsub1, hws1, hnd1⟩ := addNode_cleanInv hC (.posTag .lam) 0; let st1 := (st.addNode (.posTag .lam) 0).1; have hst1_nid : st1.nextId = lid + 1 := hnid1; have hBody := ih st1 hC1; rcases hBody with ⟨hC2, hnid2, hsub2, hws2, hnew2, hplug2, hndEnv2, hEnv2⟩
    let resB := compileOpRec body st1; let st2 := resB.2.2; have hsub12 : ∀ nd ∈ st.nodes, nd ∈ st2.nodes := fun nd h => hsub2 nd (hsub1 nd h)
    have hLidFr : ∀ sl, ∀ e ∈ st2.wires, e.src ≠ .node lid sl ∧ e.dst ≠ .node lid sl := fun sl e he => by
      rcases hnew2 e he with he1 | ⟨⟨id1, sl1, hs1, hle1⟩, ⟨id2, sl2, hd2, hle2⟩⟩
      · rw [hws1] at he1; exact ⟨fun hc => Nat.lt_irrefl _ ((hC.wireLt e he1).1 _ _ hc), fun hc => Nat.lt_irrefl _ ((hC.wireLt e he1).2 _ _ hc)⟩
      · exact ⟨fun hc => by rw [hs1] at hc; cases hc; exact Nat.not_lt_of_ge hle1 (by rw [hst1_nid]; exact Nat.lt_succ_self _),
               fun hc => by rw [hd2] at hc; cases hc; exact Nat.not_lt_of_ge hle2 (by rw [hst1_nid]; exact Nat.lt_succ_self _)⟩
    let env3 := match resB.1 with | .port _ => resB.2.1 | .var k => (k, .node lid .p2, 0) :: resB.2.1
    let st3 := match resB.1 with | .port ep => st2.addWire ep (.node lid .p2) PosHomeo.id | .var _ => st2
    have hSt3 : CompileCleanInv st3 ∧ st2.nextId = st3.nextId ∧ (∀ nd ∈ st2.nodes, nd ∈ st3.nodes) ∧ (∀ e ∈ st2.wires, e ∈ st3.wires) ∧ (∀ e ∈ st3.wires, e ∈ st.wires ∨ (∃ id sl, e.src = .node id sl ∧ lid ≤ id) ∧ (∃ id sl, e.dst = .node id sl ∧ lid ≤ id)) ∧ (∀ sl, sl ≠ .p2 → ∀ e ∈ st3.wires, e.src ≠ .node lid sl ∧ e.dst ≠ .node lid sl) ∧ (env3.map (fun x => x.2.1)).Nodup ∧
                (∀ x ∈ env3, (∃ id sl, x.2.1 = .node id sl ∧ lid ≤ id) ∧ epIsDstOf st3 x.2.1 ∧ ∀ e ∈ st3.wires, e.dst ≠ x.2.1) := by
      dsimp only [env3, st3]
      cases hp : resB.1 with
      | var k =>
        refine ⟨hC2, rfl, fun _ h => h, fun _ h => h, fun e he => ?_, fun sl _ => hLidFr sl, ?_, fun x hx => ?_⟩
        · rcases hnew2 e he with he1 | ⟨⟨i1, s1, hs1, hl1⟩, ⟨i2, s2, hd2, hl2⟩⟩
          · exact Or.inl (hws1 ▸ he1)
          · exact Or.inr ⟨⟨i1, s1, hs1, Nat.le_trans (Nat.le_add_right lid 1) (hst1_nid ▸ hl1)⟩,
                          ⟨i2, s2, hd2, Nat.le_trans (Nat.le_add_right lid 1) (hst1_nid ▸ hl2)⟩⟩
        · simp only [List.map_cons, List.nodup_cons]; refine ⟨fun hmem => ?_, hndEnv2⟩; rcases List.mem_map.mp hmem with ⟨y, hy, hyeq⟩
          obtain ⟨⟨id, sl, heq, hle⟩, _, _⟩ := hEnv2 y hy; rw [hyeq] at heq; cases heq; exact Nat.not_lt_of_ge (hst1_nid ▸ hle) (Nat.lt_succ_self _)
        · rcases List.mem_cons.mp hx with rfl | hxt
          · exact ⟨⟨lid, .p2, rfl, Nat.le_refl _⟩, Or.inr ⟨_, hsub2 _ hnd1, .p2, rfl, rfl⟩, fun e he => (hLidFr .p2 e he).2⟩
          · obtain ⟨⟨id, sl, heq, hle⟩, hdp, hfr⟩ := hEnv2 x hxt; exact ⟨⟨id, sl, heq, Nat.le_trans (Nat.le_add_right lid 1) (hst1_nid ▸ hle)⟩, hdp, hfr⟩
      | port ep =>
        obtain ⟨⟨idE, slE, hepE, hleE⟩, hSpolE, hSfrE⟩ := hplug2 ep hp; have hDpol2 : epIsDstOf st2 (.node lid .p2) := Or.inr ⟨_, hsub2 _ hnd1, .p2, rfl, rfl⟩; have hC3 := addWire_cleanInv hC2 PosHomeo.id hSpolE hDpol2 hSfrE (fun e he => (hLidFr .p2 e he).2); refine ⟨hC3, rfl, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, fun e he => ?_, fun sl hsl e he => ?_, hndEnv2, fun x hx => ?_⟩
        · rcases List.mem_cons.mp he with rfl | he2
          · exact Or.inr ⟨⟨idE, slE, hepE, Nat.le_trans (Nat.le_add_right lid 1) (hst1_nid ▸ hleE)⟩, ⟨lid, .p2, rfl, Nat.le_refl _⟩⟩
          · rcases hnew2 e he2 with he1 | ⟨⟨i1, s1, hs1, hl1⟩, ⟨i2, s2, hd2, hl2⟩⟩
            · exact Or.inl (hws1 ▸ he1)
            · exact Or.inr ⟨⟨i1, s1, hs1, Nat.le_trans (Nat.le_add_right lid 1) (hst1_nid ▸ hl1)⟩,
                            ⟨i2, s2, hd2, Nat.le_trans (Nat.le_add_right lid 1) (hst1_nid ▸ hl2)⟩⟩
        · rcases List.mem_cons.mp he with rfl | he2
          · exact ⟨fun hc => by rw [hepE] at hc; cases hc; exact Nat.not_lt_of_ge (hst1_nid ▸ hleE) (Nat.lt_succ_self _),
                   fun hc => hsl (by cases hc; rfl)⟩
          · exact hLidFr sl e he2
        · obtain ⟨⟨id, sl, heq, hle⟩, hdp, hfr⟩ := hEnv2 x hx; refine ⟨⟨id, sl, heq, Nat.le_trans (Nat.le_add_right lid 1) (hst1_nid ▸ hle)⟩, hdp, fun e he => ?_⟩; rcases List.mem_cons.mp he with rfl | he2
          · intro hc; rw [← hc] at heq; cases heq; exact Nat.not_lt_of_ge (hst1_nid ▸ hle) (Nat.lt_succ_self _)
          · exact hfr e he2
    rcases hSt3 with ⟨hC3, hnid3, hsub3, hws3, hnew3, hLid3, hndEnv3, hEnv3⟩; let boundUses := env3.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none); let freeEnv := env3.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    have hNdB : (boundUses.map Prod.fst).Nodup :=
      filterMap_nodup_ep (getEp := Prod.fst) (fun x a hf => by
        split at hf
        · cases hf; rfl
        · cases hf) hndEnv3
    have hNdF : (freeEnv.map (fun x => x.2.1)).Nodup :=
      filterMap_nodup_ep (getEp := fun (x : Nat × PortEndpoint × Nat) => x.2.1) (fun x a hf => by
        split at hf
        · cases hf
        · cases hf; rfl) hndEnv3
    have hDisjBF : ∀ x ∈ freeEnv, x.2.1 ∉ boundUses.map Prod.fst := fun x hx hmem => by
      rcases List.mem_filterMap.mp hx with ⟨a, ha, hfa⟩; rcases List.mem_map.mp hmem with ⟨u, hu, hueq⟩; rcases List.mem_filterMap.mp hu with ⟨b, hb, hfb⟩; have haNe : a.1 ≠ 0 ∧ x.2.1 = a.2.1 := by split at hfa; cases hfa; cases hfa; exact ⟨‹_›, rfl⟩
      have hb0 : b.1 = 0 ∧ u.1 = b.2.1 := (by split at hfb; cases hfb; exact ⟨‹_›, rfl⟩; cases hfb); have hSame : a.2.1 = b.2.1 := haNe.2.symm.trans (hueq.symm.trans hb0.2); have hInj : ∀ (l : List (Nat × PortEndpoint × Nat)), (l.map (fun z => z.2.1)).Nodup →
          ∀ p ∈ l, ∀ q ∈ l, p.2.1 = q.2.1 → p = q := fun l => by
        induction l with
        | nil => intro _ _ hp; cases hp
        | cons z r ihr =>
          intro hnd' p hp q hq heq; have hndc := List.nodup_cons.mp hnd'; rcases List.mem_cons.mp hp with rfl | hpr <;> rcases List.mem_cons.mp hq with rfl | hqr
          · rfl
          · exact False.elim (hndc.1 (by dsimp only; rw [heq]; exact List.mem_map.mpr ⟨q, hqr, rfl⟩))
          · exact False.elim (hndc.1 (by dsimp only; rw [← heq]; exact List.mem_map.mpr ⟨p, hpr, rfl⟩))
          · exact ihr hndc.2 p hpr q hqr heq
      have hab := hInj env3 hndEnv3 a ha b hb hSame; rw [hab] at haNe; exact haNe.1 hb0.1
    have hWire4 := wireVarUsesOp_cleanInv boundUses (.node lid .p1) st3 hC3 ⟨_, hsub3 _ (hsub2 _ hnd1), .p1, rfl, rfl⟩ (fun e he => (hLid3 .p1 (by decide) e he).1)
      (fun u hu => by
        rcases List.mem_filterMap.mp hu with ⟨a, ha, hfa⟩; have hueq : u.1 = a.2.1 := by split at hfa; cases hfa; rfl; cases hfa
        have ha3 := hEnv3 a ha; rw [hueq]; exact ⟨ha3.2.1, ha3.2.2⟩)
      hNdB
    rcases hWire4 with ⟨hC4, hnid4, hsub4, hws4, hnew4⟩; have hst3_ge : lid + 1 ≤ st3.nextId := hnid3 ▸ (hst1_nid ▸ hnid2)
    have hLamEq : compileOpRec (.lam body) st = (.port (.node lid .p0), freeEnv, wireVarUsesOp (.node lid .p1) boundUses st3) := by
      simp only [compileOpRec, lid, freeEnv, boundUses, env3, st3, resB, st2, st1]
      cases (compileOpRec body (st.addNode (.posTag .lam) 0).1).1 <;> rfl
    rw [hLamEq]
    refine ⟨hC4, Nat.le_trans (Nat.le_trans (Nat.le_succ lid) hst3_ge) hnid4, fun nd hnd => hsub4 nd (hsub3 nd (hsub12 nd hnd)),
            fun e he => hws4 e (hws3 e (hws2 e (hws1 ▸ he))), fun e he => ?_, fun ep hep => ?_, hNdF, fun x hx => ?_⟩
    · rcases hnew4 e he with he3 | ⟨hs4, hd4⟩
      · exact hnew3 e he3
      · refine Or.inr ⟨?_, ?_⟩
        · rcases hs4 with hs' | ⟨id, sl, hs', hle⟩
          · exact ⟨lid, .p1, hs', Nat.le_refl _⟩
          · exact ⟨id, sl, hs', Nat.le_trans (Nat.le_trans (Nat.le_succ lid) hst3_ge) hle⟩
        · rcases hd4 with hmem | ⟨id, sl, hd', hle⟩
          · rcases List.mem_map.mp hmem with ⟨u, hu, hueq⟩; rcases List.mem_filterMap.mp hu with ⟨a, ha, hfa⟩; have hueq' : u.1 = a.2.1 := by split at hfa; cases hfa; rfl; cases hfa
            obtain ⟨id, sl, heq, hle⟩ := (hEnv3 a ha).1; exact ⟨id, sl, hueq.symm.trans (hueq'.trans heq), hle⟩
          · exact ⟨id, sl, hd', Nat.le_trans (Nat.le_trans (Nat.le_succ lid) hst3_ge) hle⟩
    · cases hep
      refine ⟨⟨lid, .p0, rfl, Nat.le_refl _⟩, ⟨_, hsub4 _ (hsub3 _ (hsub2 _ hnd1)), .p0, rfl, rfl⟩, fun e he hc => ?_⟩
      rcases hnew4 e he with he3 | ⟨hs4, _⟩
      · exact (hLid3 .p0 (by decide) e he3).1 hc
      · rcases hs4 with hs' | ⟨id, sl, hs', hle⟩
        · rw [hs'] at hc; cases hc
        · rw [hs'] at hc; cases hc; exact Nat.not_lt_of_ge (Nat.le_trans hst3_ge hle) (Nat.lt_succ_self _)
    · rcases List.mem_filterMap.mp hx with ⟨a, ha, hfa⟩; have hxeq : x.2.1 = a.2.1 := by split at hfa; cases hfa; cases hfa; rfl
      obtain ⟨⟨id, sl, heq, hle⟩, hdp, hfr⟩ := hEnv3 a ha
      have hlt_a : id < st3.nextId := by
        rcases hdp with hr | ⟨nd, hnd, sl', hd', _⟩
        · rw [heq] at hr; cases hr
        · rw [heq] at hd'; injection hd' with hid _; subst hid; exact hC3.idLt nd hnd
      refine ⟨⟨id, sl, hxeq.trans heq, hle⟩, epIsDstOf_mono hsub4 (hxeq ▸ hdp), fun e he hc => ?_⟩
      rcases hnew4 e he with he3 | ⟨_, hd4⟩
      · exact hfr e he3 (hc.trans hxeq)
      · rcases hd4 with hmem | ⟨id', sl', hd', hle'⟩
        · exact hDisjBF x hx (hc ▸ hmem)
        · rw [hc, hxeq, heq] at hd'; cases hd'; exact Nat.not_lt_of_ge hle' hlt_a
  | app fn arg ihFn ihArg =>
    intro st hC; let aid := st.nextId; obtain ⟨hC1, hnid1, hsub1, hws1, hnd1⟩ := addNode_cleanInv hC (.negTag .app) 0; let st1 := (st.addNode (.negTag .app) 0).1; have hst1_nid : st1.nextId = aid + 1 := hnid1; have hFn := ihFn st1 hC1; rcases hFn with ⟨hC2, hnid2, hsub2, hws2, hnew2, hplug2, hndEnv2, hEnv2⟩
    let resF := compileOpRec fn st1; let st2 := resF.2.2; have hst2_nid : st1.nextId ≤ st2.nextId := hnid2; have hArg := ihArg st2 hC2; rcases hArg with ⟨hC3, hnid3, hsub3, hws3, hnew3, hplug3, hndEnv3, hEnv3⟩
    let resA := compileOpRec arg st2; let st3 := resA.2.2; have hst3_nid : st2.nextId ≤ st3.nextId := hnid3
    have hAidFr : ∀ sl, ∀ e ∈ st3.wires, e.src ≠ .node aid sl ∧ e.dst ≠ .node aid sl := fun sl e he => by
      have ha12 : aid + 1 ≤ st2.nextId := hst1_nid ▸ hst2_nid; rcases hnew3 e he with he2 | ⟨⟨i1, _, hs1, hl1⟩, ⟨i2, _, hd2, hl2⟩⟩
      · rcases hnew2 e he2 with he1 | ⟨⟨i1, _, hs1, hl1⟩, ⟨i2, _, hd2, hl2⟩⟩
        · rw [hws1] at he1; exact ⟨fun hc => Nat.lt_irrefl _ ((hC.wireLt e he1).1 _ _ hc), fun hc => Nat.lt_irrefl _ ((hC.wireLt e he1).2 _ _ hc)⟩
        · exact ⟨fun hc => by rw [hs1] at hc; cases hc; exact Nat.not_lt_of_ge (hst1_nid ▸ hl1) (Nat.lt_succ_self _),
                 fun hc => by rw [hd2] at hc; cases hc; exact Nat.not_lt_of_ge (hst1_nid ▸ hl2) (Nat.lt_succ_self _)⟩
      · exact ⟨fun hc => by rw [hs1] at hc; cases hc; exact Nat.not_lt_of_ge (Nat.le_trans ha12 hl1) (Nat.lt_succ_self _),
               fun hc => by rw [hd2] at hc; cases hc; exact Nat.not_lt_of_ge (Nat.le_trans ha12 hl2) (Nat.lt_succ_self _)⟩
    have hFnFreshIn3 : ∀ ep, resF.1 = .port ep → ∀ e ∈ st3.wires, e.src ≠ ep := fun ep hp e he hc => by
      obtain ⟨⟨id, sl, hep, _⟩, hSpol, hSfr⟩ := hplug2 ep hp; have hlt : id < st2.nextId := by rcases hSpol with ⟨nd, hnd, _, hs', _⟩; rw [hep] at hs'; injection hs' with hid _; subst hid; exact hC2.idLt nd hnd
      rcases hnew3 e he with he2 | ⟨⟨id1, _, hs1, hle1⟩, _⟩
      · exact hSfr e he2 hc
      · rw [hc, hep] at hs1; cases hs1; exact Nat.not_lt_of_ge hle1 hlt
    have hFnEnvFreshIn3 : ∀ x ∈ resF.2.1, ∀ e ∈ st3.wires, e.dst ≠ x.2.1 := fun x hx e he hc => by
      obtain ⟨⟨id, sl, heq, _⟩, hdp, hfr⟩ := hEnv2 x hx
      have hlt : id < st2.nextId := by
        rcases hdp with hr | ⟨nd, hnd, _, hd', _⟩
        · rw [heq] at hr; cases hr
        · rw [heq] at hd'; injection hd' with hid _; subst hid; exact hC2.idLt nd hnd
      rcases hnew3 e he with he2 | ⟨_, ⟨id2, _, hd2, hle2⟩⟩
      · exact hfr e he2 hc
      · rw [hc, heq] at hd2; cases hd2; exact Nat.not_lt_of_ge hle2 hlt
    have hFnEnvLt : ∀ x ∈ resF.2.1, ∀ id sl, x.2.1 = .node id sl → id < st2.nextId := fun x hx id sl heq => by
      rcases (hEnv2 x hx).2.1 with hr | ⟨nd, hnd, _, hd', _⟩
      · rw [heq] at hr; cases hr
      · rw [heq] at hd'; injection hd' with hid _; subst hid; exact hC2.idLt nd hnd
    have ha12 : aid + 1 ≤ st2.nextId := hst1_nid ▸ hst2_nid
    let env1 := match resF.1 with | .port _ => resF.2.1 | .var k => (k, .node aid .p0, 0) :: resF.2.1
    let st4 := match resF.1 with | .port ep => st3.addWire ep (.node aid .p0) PosHomeo.id | .var _ => st3
    have hSt4 : CompileCleanInv st4 ∧ st4.nextId = st3.nextId ∧ (∀ nd ∈ st3.nodes, nd ∈ st4.nodes) ∧ (∀ e ∈ st3.wires, e ∈ st4.wires) ∧ (∀ e ∈ st4.wires, e ∈ st3.wires ∨ (∃ id sl, e.src = .node id sl ∧ aid ≤ id) ∧ e.dst = .node aid .p0) ∧ (env1.map (fun x => x.2.1)).Nodup ∧
        (∀ x ∈ env1, (∃ id sl, x.2.1 = .node id sl ∧ aid ≤ id ∧ id < st2.nextId) ∧ epIsDstOf st4 x.2.1 ∧ ∀ e ∈ st4.wires, e.dst ≠ x.2.1) := by
      dsimp only [env1, st4]
      cases hp : resF.1 with
      | var k =>
        refine ⟨hC3, rfl, fun _ h => h, fun _ h => h, fun _ h => Or.inl h, ?_, fun x hx => ?_⟩
        · simp only [List.map_cons, List.nodup_cons]; refine ⟨fun hmem => ?_, hndEnv2⟩; rcases List.mem_map.mp hmem with ⟨y, hy, hyeq⟩
          obtain ⟨⟨id, sl, heq, hle⟩, _, _⟩ := hEnv2 y hy; rw [hyeq] at heq; cases heq; exact Nat.not_lt_of_ge (hst1_nid ▸ hle) (Nat.lt_succ_self _)
        · rcases List.mem_cons.mp hx with rfl | hxt
          · exact ⟨⟨aid, .p0, rfl, Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self aid) ha12⟩,
                   Or.inr ⟨_, hsub3 _ (hsub2 _ hnd1), .p0, rfl, rfl⟩, fun e he => (hAidFr .p0 e he).2⟩
          · obtain ⟨⟨id, sl, heq, hle⟩, hdp, _⟩ := hEnv2 x hxt; exact ⟨⟨id, sl, heq, Nat.le_trans (Nat.le_add_right aid 1) (hst1_nid ▸ hle), hFnEnvLt x hxt id sl heq⟩, epIsDstOf_mono hsub3 hdp, hFnEnvFreshIn3 x hxt⟩
      | port ep =>
        obtain ⟨⟨idE, slE, hepE, hleE⟩, hSpolE, _⟩ := hplug2 ep hp; have hC4 := addWire_cleanInv hC3 PosHomeo.id (epIsSrcOf_mono hsub3 hSpolE) (Or.inr ⟨_, hsub3 _ (hsub2 _ hnd1), .p0, rfl, rfl⟩) (hFnFreshIn3 ep hp) (fun e he => (hAidFr .p0 e he).2); refine ⟨hC4, rfl, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, fun e he => ?_, hndEnv2, fun x hx => ?_⟩
        · rcases List.mem_cons.mp he with rfl | he3
          · exact Or.inr ⟨⟨idE, slE, hepE, Nat.le_trans (Nat.le_add_right aid 1) (hst1_nid ▸ hleE)⟩, rfl⟩
          · exact Or.inl he3
        · obtain ⟨⟨id, sl, heq, hle⟩, hdp, _⟩ := hEnv2 x hx; refine ⟨⟨id, sl, heq, Nat.le_trans (Nat.le_add_right aid 1) (hst1_nid ▸ hle), hFnEnvLt x hx id sl heq⟩, epIsDstOf_mono hsub3 hdp, fun e he => ?_⟩; rcases List.mem_cons.mp he with rfl | he3
          · intro hc; rw [← hc] at heq; cases heq; exact Nat.not_lt_of_ge (hst1_nid ▸ hle) (Nat.lt_succ_self _)
          · exact hFnEnvFreshIn3 x hx e he3
    rcases hSt4 with ⟨hC4, hnid4, hsub4, hws4, hnew4, hndEnv4, hEnv4⟩
    let env2 := match resA.1 with | .port _ => resA.2.1 | .var k => (k, .node aid .p1, 0) :: resA.2.1
    let st5 := match resA.1 with | .port ep => st4.addWire ep (.node aid .p1) PosHomeo.id | .var _ => st4
    have hAidP1Fr4 : ∀ e ∈ st4.wires, e.dst ≠ .node aid .p1 := fun e he hc => by
      rcases hnew4 e he with he3 | ⟨_, hd⟩
      · exact (hAidFr .p1 e he3).2 hc
      · rw [hd] at hc; cases hc
    have hAidP2Fr4 : ∀ e ∈ st4.wires, e.src ≠ .node aid .p2 := fun e he hc => by
      cases hp : resF.1 with
      | var _ => simp only [st4, hp] at he; exact (hAidFr .p2 e he).1 hc
      | port epF =>
        simp only [st4, hp, OpCompileState.addWire, List.mem_cons] at he; rcases he with rfl | he3
        · obtain ⟨⟨idF, _, hepF, hleF⟩, _, _⟩ := hplug2 epF hp; rw [hepF] at hc; cases hc; exact Nat.not_lt_of_ge (hst1_nid ▸ hleF) (Nat.lt_succ_self _)
        · exact (hAidFr .p2 e he3).1 hc
    have hArgPlugFr4 : ∀ ep, resA.1 = .port ep → ∀ e ∈ st4.wires, e.src ≠ ep := fun ep hp e he hc => by
      obtain ⟨⟨idA, _, hepA, hleA⟩, _, hSfrA⟩ := hplug3 ep hp
      cases hpF : resF.1 with
      | var _ => simp only [st4, hpF] at he; exact hSfrA e he hc
      | port epF =>
        simp only [st4, hpF, OpCompileState.addWire, List.mem_cons] at he; rcases he with rfl | he3
        · obtain ⟨⟨idF, _, hepF, _⟩, hSpolF, _⟩ := hplug2 epF hpF; have hltF : idF < st2.nextId := by rcases hSpolF with ⟨nd, hnd, _, hs', _⟩; rw [hepF] at hs'; injection hs' with hid _; subst hid; exact hC2.idLt nd hnd
          rw [hepF, hepA] at hc; cases hc; exact Nat.not_lt_of_ge hleA hltF
        · exact hSfrA e he3 hc
    have hSt5 : CompileCleanInv st5 ∧ st5.nextId = st3.nextId ∧ (∀ nd ∈ st4.nodes, nd ∈ st5.nodes) ∧ (∀ e ∈ st4.wires, e ∈ st5.wires) ∧ (∀ e ∈ st5.wires, e ∈ st4.wires ∨ (∃ id sl, e.src = .node id sl ∧ st2.nextId ≤ id) ∧ e.dst = .node aid .p1) ∧ (env2.map (fun x => x.2.1)).Nodup ∧ (∀ x ∈ env2, (x.2.1 = .node aid .p1 ∨ ∃ id sl, x.2.1 = .node id sl ∧ st2.nextId ≤ id) ∧
          epIsDstOf st5 x.2.1 ∧ ∀ e ∈ st5.wires, e.dst ≠ x.2.1) := by
      dsimp only [env2, st5]
      cases hp : resA.1 with
      | var k =>
        refine ⟨hC4, hnid4, fun _ h => h, fun _ h => h, fun _ h => Or.inl h, ?_, fun x hx => ?_⟩
        · simp only [List.map_cons, List.nodup_cons]; refine ⟨fun hmem => ?_, hndEnv3⟩; rcases List.mem_map.mp hmem with ⟨y, hy, hyeq⟩
          obtain ⟨⟨id, sl, heq, hle⟩, _, _⟩ := hEnv3 y hy; rw [hyeq] at heq; cases heq; exact Nat.not_lt_of_ge (Nat.le_trans ha12 hle) (Nat.lt_succ_self _)
        · rcases List.mem_cons.mp hx with rfl | hxt
          · exact ⟨Or.inl rfl, Or.inr ⟨_, hsub4 _ (hsub3 _ (hsub2 _ hnd1)), .p1, rfl, rfl⟩, hAidP1Fr4⟩
          · obtain ⟨⟨id, sl, heq, hle⟩, hdp, hfr⟩ := hEnv3 x hxt; refine ⟨Or.inr ⟨id, sl, heq, hle⟩, epIsDstOf_mono hsub4 hdp, fun e he => ?_⟩; rcases hnew4 e he with he3 | ⟨_, hd⟩
            · exact hfr e he3
            · intro hc; rw [hd] at hc; rw [← hc] at heq; cases heq; exact Nat.not_lt_of_ge (Nat.le_trans ha12 hle) (Nat.lt_succ_self _)
      | port ep =>
        obtain ⟨⟨idE, slE, hepE, hleE⟩, hSpolE, _⟩ := hplug3 ep hp; have hC5 := addWire_cleanInv hC4 PosHomeo.id (epIsSrcOf_mono hsub4 hSpolE) (Or.inr ⟨_, hsub4 _ (hsub3 _ (hsub2 _ hnd1)), .p1, rfl, rfl⟩) (hArgPlugFr4 ep hp) hAidP1Fr4; refine ⟨hC5, hnid4, fun _ h => h, fun _ h => List.mem_cons_of_mem _ h, fun e he => ?_, hndEnv3, fun x hx => ?_⟩
        · rcases List.mem_cons.mp he with rfl | he4
          · exact Or.inr ⟨⟨idE, slE, hepE, hleE⟩, rfl⟩
          · exact Or.inl he4
        · obtain ⟨⟨id, sl, heq, hle⟩, hdp, hfr⟩ := hEnv3 x hx; refine ⟨Or.inr ⟨id, sl, heq, hle⟩, epIsDstOf_mono hsub4 hdp, fun e he => ?_⟩; rcases List.mem_cons.mp he with rfl | he4
          · intro hc; rw [← hc] at heq; cases heq; exact Nat.not_lt_of_ge (Nat.le_trans ha12 hle) (Nat.lt_succ_self _)
          · rcases hnew4 e he4 with he3 | ⟨_, hd⟩
            · exact hfr e he3
            · intro hc; rw [hd] at hc; rw [← hc] at heq; cases heq; exact Nat.not_lt_of_ge (Nat.le_trans ha12 hle) (Nat.lt_succ_self _)
    rcases hSt5 with ⟨hC5, hnid5, hsub5, hws5, hnew5, hndEnv5, hEnv5⟩
    have hAppEq : compileOpRec (.app fn arg) st = (.port (.node aid .p2), env1 ++ env2, st5) := by
      simp only [compileOpRec, aid, env1, env2, st5, st4, resA, st3, resF, st2, st1]
      cases (compileOpRec fn (st.addNode (.negTag .app) 0).1).1 <;>
      cases (compileOpRec arg (compileOpRec fn (st.addNode (.negTag .app) 0).1).2.2).1 <;> rfl
    rw [hAppEq]
    refine ⟨hC5, hnid5.symm ▸ Nat.le_trans (Nat.le_trans (Nat.le_succ aid) ha12) hst3_nid, fun nd hnd => hsub5 nd (hsub4 nd (hsub3 nd (hsub2 nd (hsub1 nd hnd)))),
            fun e he => hws5 e (hws4 e (hws3 e (hws2 e (hws1 ▸ he)))), fun e he => ?_, fun ep hep => ?_, ?_, fun x hx => ?_⟩
    · rcases hnew5 e he with he4 | ⟨⟨i1, s1, hs1, hl1⟩, hd1⟩
      · rcases hnew4 e he4 with he3 | ⟨hs4, hd4⟩
        · rcases hnew3 e he3 with he2 | ⟨⟨i1, s1, hs1, hl1⟩, ⟨i2, s2, hd2, hl2⟩⟩
          · rcases hnew2 e he2 with he1 | ⟨⟨i1, s1, hs1, hl1⟩, ⟨i2, s2, hd2, hl2⟩⟩
            · exact Or.inl (hws1 ▸ he1)
            · exact Or.inr ⟨⟨i1, s1, hs1, Nat.le_trans (Nat.le_add_right aid 1) (hst1_nid ▸ hl1)⟩,
                            ⟨i2, s2, hd2, Nat.le_trans (Nat.le_add_right aid 1) (hst1_nid ▸ hl2)⟩⟩
          · exact Or.inr ⟨⟨i1, s1, hs1, Nat.le_trans (Nat.le_trans (Nat.le_succ aid) ha12) hl1⟩,
                          ⟨i2, s2, hd2, Nat.le_trans (Nat.le_trans (Nat.le_succ aid) ha12) hl2⟩⟩
        · exact Or.inr ⟨hs4, ⟨aid, .p0, hd4, Nat.le_refl _⟩⟩
      · exact Or.inr ⟨⟨i1, s1, hs1, Nat.le_trans (Nat.le_trans (Nat.le_succ aid) ha12) hl1⟩, ⟨aid, .p1, hd1, Nat.le_refl _⟩⟩
    · cases hep
      refine ⟨⟨aid, .p2, rfl, Nat.le_refl _⟩, ⟨_, hsub5 _ (hsub4 _ (hsub3 _ (hsub2 _ hnd1))), .p2, rfl, rfl⟩, fun e he hc => ?_⟩
      rcases hnew5 e he with he4 | ⟨⟨i1, _, hs1, hl1⟩, _⟩
      · exact hAidP2Fr4 e he4 hc
      · rw [hs1] at hc; cases hc; exact Nat.not_lt_of_ge (Nat.le_trans ha12 hl1) (Nat.lt_succ_self _)
    · rw [List.map_append, List.nodup_append]; refine ⟨hndEnv4, hndEnv5, fun ep1 h1 ep2 h2 heq => ?_⟩; rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp h2 with ⟨y, hy, rfl⟩; obtain ⟨⟨idx, slx, hxe, hle1, hlt2⟩, _, _⟩ := hEnv4 x hx; rcases (hEnv5 y hy).1 with hyP1 | ⟨idy, sly, hye, hge2⟩
      · rw [hyP1] at heq
        cases hp : resF.1 with
        | var _ =>
          simp only [env1, hp, List.mem_cons] at hx; rcases hx with rfl | hxt
          · cases heq
          · obtain ⟨⟨id', _, heq', hle'⟩, _, _⟩ := hEnv2 x hxt; rw [heq] at heq'; cases heq'; exact Nat.not_lt_of_ge (hst1_nid ▸ hle') (Nat.lt_succ_self _)
        | port _ => simp only [env1, hp] at hx; obtain ⟨⟨id', _, heq', hle'⟩, _, _⟩ := hEnv2 x hx; rw [heq] at heq'; cases heq'; exact Nat.not_lt_of_ge (hst1_nid ▸ hle') (Nat.lt_succ_self _)
      · rw [heq, hye] at hxe; cases hxe; exact Nat.not_lt_of_ge hge2 hlt2
    · rcases List.mem_append.mp hx with hx1 | hx2
      · obtain ⟨⟨id, sl, heq, hle1, hlt2⟩, hdp, hfr⟩ := hEnv4 x hx1; refine ⟨⟨id, sl, heq, hle1⟩, epIsDstOf_mono hsub5 hdp, fun e he hc => ?_⟩; rcases hnew5 e he with he4 | ⟨_, hd1⟩
        · exact hfr e he4 hc
        · rw [hd1] at hc; cases hp : resF.1 with
          | var _ =>
            simp only [env1, hp, List.mem_cons] at hx1; rcases hx1 with rfl | hxt
            · cases hc
            · obtain ⟨⟨id', _, heq', hle'⟩, _, _⟩ := hEnv2 x hxt; rw [← hc] at heq'; cases heq'; exact Nat.not_lt_of_ge (hst1_nid ▸ hle') (Nat.lt_succ_self _)
          | port _ => simp only [env1, hp] at hx1; obtain ⟨⟨id', _, heq', hle'⟩, _, _⟩ := hEnv2 x hx1; rw [← hc] at heq'; cases heq'; exact Nat.not_lt_of_ge (hst1_nid ▸ hle') (Nat.lt_succ_self _)
      · obtain ⟨hpos, hdp, hfr⟩ := hEnv5 x hx2; refine ⟨?_, hdp, hfr⟩; rcases hpos with hp1 | ⟨id, sl, heq, hge2⟩
        · exact ⟨aid, .p1, hp1, Nat.le_refl _⟩
        · exact ⟨id, sl, heq, Nat.le_trans (Nat.le_trans (Nat.le_succ aid) ha12) hge2⟩
/-- **SECTION 4F HEADLINE 1 (`theorem_translateOpNet_cleanOpState`)**: UNIVERSAL `CleanOpState` (`OpNetFreshWF ∧ PortLinear ∧ PortBipartite`) FOR EVERY CLOSED UTLC TERM! -/
theorem theorem_translateOpNet_cleanOpState (ct : ClosedTerm) : CleanOpState (translateOpNet ct) := by
  let st0 : OpCompileState := ⟨[], [], 0, 1⟩
  have hC0 : CompileCleanInv st0 :=
    ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
     ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hRes := compileOpRec_cleanInv ct.term st0 hC0; rcases hRes with ⟨hC1, _, _, _, hnew1, hplug1, _, _⟩
  unfold translateOpNet; dsimp only
  cases hp : (compileOpRec ct.term st0).1 with
  | var _ => dsimp only; exact ⟨⟨hC1.idLt, hC1.nodup, hC1.noSock, hC1.wireLt⟩, hC1.pl, compileCleanInv_bip hC1⟩
  | port ep =>
    dsimp only; obtain ⟨_, hSpol, hSfr⟩ := hplug1 ep hp
    have hDfr : ∀ e ∈ (compileOpRec ct.term st0).2.2.wires, e.dst ≠ .root := fun e he hc => by
      rcases hnew1 e he with h0 | ⟨_, ⟨_, _, hd, _⟩⟩
      · cases h0
      · rw [hc] at hd; cases hd
    have hCF := addWire_cleanInv hC1 PosHomeo.id hSpol (Or.inl rfl) hSfr hDfr; exact ⟨⟨hCF.idLt, hCF.nodup, hCF.noSock, hCF.wireLt⟩, hCF.pl, compileCleanInv_bip hCF⟩
private def NoAuxWires (net : OpNet) (eid : Nat) : Prop := ∀ e ∈ net.wires, e.src ≠ .node eid .p1 ∧ e.dst ≠ .node eid .p1 ∧ e.src ≠ .node eid .p2 ∧ e.dst ≠ .node eid .p2
private theorem stepOpNet_nextId_le (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) : net.nextId ≤ (stepOpNet bridgeOf net uid vid).1.nextId := by
  unfold stepOpNet stepOpStage1
  cases findOpNode net.nodes uid with
  | none => exact Nat.le_refl _
  | some u =>
    cases findOpNode net.nodes vid with
    | none => exact Nat.le_refl _
    | some v =>
      cases net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none => exact Nat.le_refl _
      | some em =>
        dsimp only
        cases u.tag with
        | negTag _ => exact Nat.le_refl _
        | posTag pt =>
          cases v.tag with
          | posTag _ => cases pt <;> exact Nat.le_refl _
          | negTag nt =>
            cases pt <;> cases nt <;> dsimp only <;> try exact Nat.le_refl _
            · exact Nat.le_add_right _ _
            · exact Nat.le_add_right _ _
            · exact Nat.le_add_right _ _
            · exact Nat.le_add_right _ _
            · exact Nat.le_add_right _ _
            · exact Nat.le_add_right _ _
            · split
              · exact Nat.le_refl _
              · exact Nat.le_add_right _ _
private theorem stepOpNet_preserves_noAuxWires (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} {eid : Nat} (hlt : eid < net.nextId) (hNo : NoAuxWires net eid) (uid vid : Nat) : NoAuxWires (stepOpNet bridgeOf net uid vid).1 eid := by
  let R : PortEndpoint → PortEndpoint → PosHomeo → Prop := fun s d _ => s ≠ .node eid .p1 ∧ d ≠ .node eid .p1 ∧ s ≠ .node eid .p2 ∧ d ≠ .node eid .p2
  have hTrans : ∀ (s : Nat) a c w1 w2, R a (.sock s) w1 → R (.sock s) c w2 → R a c (PosHomeo.comp w1 w2) := fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2.1, h1.2.2.1, h2.2.2.2⟩
  have hBw : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires),
      R e.src e.dst e.weight := by
    intro e he; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have hp := hNo e0 (List.mem_filter.mp he0f).1
    have hdet : ∀ ep sl, ep ≠ .node eid sl → detachAux4 uid vid ep ≠ .node eid sl := by
      intro ep sl hne; unfold detachAux4
      split; · intro h; cases h
      · split; · intro h; cases h
        · split; · intro h; cases h
          · split; · intro h; cases h
            · exact hne
    exact ⟨hdet _ _ hp.1, hdet _ _ hp.2.1, hdet _ _ hp.2.2.1, hdet _ _ hp.2.2.2⟩
  have hR_sock : ∀ (k1 k2 : Nat) (w : PosHomeo), R (.sock k1) (.sock k2) w := fun _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  have hR_sn : ∀ (k j : Nat) (sl : PortSlot) (w : PosHomeo), R (.sock k) (.node (net.nextId + j) sl) w := fun _ j _ _ => ⟨(fun h => by cases h), endpoint_ne_of_id_ne (by omega), (fun h => by cases h), endpoint_ne_of_id_ne (by omega)⟩
  have hR_ns : ∀ (j k : Nat) (sl : PortSlot) (w : PosHomeo), R (.node (net.nextId + j) sl) (.sock k) w := fun j _ _ _ => ⟨endpoint_ne_of_id_ne (by omega), (fun h => by cases h), endpoint_ne_of_id_ne (by omega), (fun h => by cases h)⟩
  have hR_nn : ∀ (j1 j2 : Nat) (s1 s2 : PortSlot) (w : PosHomeo), R (.node (net.nextId + j1) s1) (.node (net.nextId + j2) s2) w :=
    fun j1 j2 _ _ _ => ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega),
                        endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩
  have hNoC : NoAuxWires { net with wires := contractSockets4Op net.wires } eid := contractSockets4Op_rel net.wires R hTrans (fun e he => hNo e he); unfold stepOpNet stepOpStage1
  cases findOpNode net.nodes uid with
  | none => exact hNoC
  | some u =>
    cases findOpNode net.nodes vid with
    | none => exact hNoC
    | some v =>
      cases net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none => exact hNoC
      | some em =>
        dsimp only
        cases u.tag with
        | negTag _ => exact hNoC
        | posTag pt =>
          cases v.tag with
          | posTag _ => cases pt <;> exact hNoC
          | negTag nt =>
            cases pt <;> cases nt <;> dsimp only <;> try exact hNoC
            ·
              refine contractSockets4Op_rel _ R hTrans (fun e he => ?_)
              rcases List.mem_cons.mp he with rfl | h1
              · exact hR_sock 2 0 PosHomeo.id
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact hR_sock 1 3 PosHomeo.id
                · exact hBw e h2
            ·
              refine contractSockets4Op_rel _ R hTrans (fun e he => ?_)
              rcases List.mem_cons.mp he with rfl | h1
              · exact hR_ns 0 0 .p0 PosHomeo.id
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact hR_sn 1 1 .p0 PosHomeo.id
                · exact hBw e h2
            ·
              refine contractSockets4Op_rel _ R hTrans (fun e he => ?_)
              rcases List.mem_cons.mp he with rfl | h1
              · exact hR_ns 0 2 .p0 PosHomeo.id
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact hR_ns 1 3 .p0 PosHomeo.id
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact hR_ns 2 0 .p0 PosHomeo.id
                  · rcases List.mem_cons.mp h3 with rfl | h4
                    · exact hR_sn 1 3 .p0 PosHomeo.id
                    · rcases List.mem_cons.mp h4 with rfl | h5
                      · exact hR_nn 0 2 .p1 .p1 PosHomeo.id
                      · rcases List.mem_cons.mp h5 with rfl | h6
                        · exact hR_nn 1 2 .p1 .p2 PosHomeo.id
                        · rcases List.mem_cons.mp h6 with rfl | h7
                          · exact hR_nn 3 0 .p1 .p2 PosHomeo.id
                          · rcases List.mem_cons.mp h7 with rfl | h8
                            · exact hR_nn 3 1 .p2 .p2 PosHomeo.id
                            · exact hBw e h8
            ·
              refine contractSockets4Op_rel _ R hTrans (fun e he => ?_)
              rcases List.mem_cons.mp he with rfl | h1
              · exact hR_sn 2 0 .p0 PosHomeo.id
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact hR_ns 1 3 .p0 PosHomeo.id
                · exact hBw e h2
            · exact contractSockets4Op_rel _ R hTrans hBw
            ·
              refine contractSockets4Op_rel _ R hTrans (fun e he => ?_)
              rcases List.mem_cons.mp he with rfl | h1
              · exact hR_ns 0 2 .p0 PosHomeo.id
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact hR_ns 1 3 .p0 PosHomeo.id
                · exact hBw e h2
            ·
              refine contractSockets4Op_rel _ R hTrans (fun e he => ?_)
              rcases List.mem_cons.mp he with rfl | h1
              · exact hR_sn 0 0 .p0 PosHomeo.id
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact hR_sn 1 1 .p0 PosHomeo.id
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact hR_sn 2 2 .p0 PosHomeo.id
                  · rcases List.mem_cons.mp h3 with rfl | h4
                    · exact hR_ns 3 3 .p0 PosHomeo.id
                    · rcases List.mem_cons.mp h4 with rfl | h5
                      · exact hR_nn 2 0 .p1 .p1 PosHomeo.id
                      · rcases List.mem_cons.mp h5 with rfl | h6
                        · exact hR_nn 2 1 .p2 .p1 PosHomeo.id
                        · rcases List.mem_cons.mp h6 with rfl | h7
                          · exact hR_nn 0 3 .p2 .p1 PosHomeo.id
                          · rcases List.mem_cons.mp h7 with rfl | h8
                            · exact hR_nn 1 3 .p2 .p2 PosHomeo.id
                            · exact hBw e h8
            ·
              refine contractSockets4Op_rel _ R hTrans (fun e he => ?_)
              rcases List.mem_cons.mp he with rfl | h1
              · exact hR_sn 0 0 .p0 PosHomeo.id
              · rcases List.mem_cons.mp h1 with rfl | h2
                · exact hR_sn 1 1 .p0 PosHomeo.id
                · exact hBw e h2
            ·
              split
              · refine contractSockets4Op_rel _ R hTrans (fun e he => ?_)
                rcases List.mem_cons.mp he with rfl | h1
                · exact hR_sock 0 2 PosHomeo.id
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · exact hR_sock 1 3 PosHomeo.id
                  · exact hBw e h2
              · refine contractSockets4Op_rel _ R hTrans (fun e he => ?_)
                rcases List.mem_cons.mp he with rfl | h1
                · exact hR_sn 0 0 .p0 PosHomeo.id
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · exact hR_sn 1 1 .p0 PosHomeo.id
                  · rcases List.mem_cons.mp h2 with rfl | h3
                    · exact hR_ns 2 2 .p0 PosHomeo.id
                    · rcases List.mem_cons.mp h3 with rfl | h4
                      · exact hR_ns 3 3 .p0 PosHomeo.id
                      · rcases List.mem_cons.mp h4 with rfl | h5
                        · exact hR_nn 0 2 .p1 .p1 PosHomeo.id
                        · rcases List.mem_cons.mp h5 with rfl | h6
                          · exact hR_nn 0 3 .p2 .p1 PosHomeo.id
                          · rcases List.mem_cons.mp h6 with rfl | h7
                            · exact hR_nn 1 2 .p1 .p2 PosHomeo.id
                            · rcases List.mem_cons.mp h7 with rfl | h8
                              · exact hR_nn 1 3 .p2 .p2 PosHomeo.id
                              · exact hBw e h8
private theorem runOpSched_preserves_noAuxWires (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} {eid : Nat} (hlt : eid < net.nextId) (hNo : NoAuxWires net eid) (sched : List (Nat × Nat)) : NoAuxWires (runOpSched bridgeOf net sched).1 eid ∧ net.nextId ≤ (runOpSched bridgeOf net sched).1.nextId := by
  induction sched generalizing net with
  | nil => exact ⟨hNo, Nat.le_refl _⟩
  | cons p rest ih => rcases p with ⟨uid, vid⟩; have h1 := stepOpNet_preserves_noAuxWires bridgeOf hlt hNo uid vid; have hle := stepOpNet_nextId_le bridgeOf net uid vid; have h2 := ih (Nat.lt_of_lt_of_le hlt hle) h1; exact ⟨h2.1, Nat.le_trans hle h2.2⟩
/-! ============================================================================ SECTION 4: Operational Macros (`CleanLoopGadget`, `BetaDChain`, `EvalLamBetaDSpine`) ============================================================================ -/
private theorem pointwiseEq_bwd {u v : PosHomeo} (h : PointwiseEq u v) (t : PosRat) : u.bwd t = v.bwd t := by have h1 := congrArg u.bwd (h (v.bwd t)); rw [u.bwd_fwd, v.fwd_bwd] at h1; exact h1.symm
private theorem pointwiseEq_comp_id {u v : PosHomeo} (hu : PointwiseEq u PosHomeo.id) (hv : PointwiseEq v PosHomeo.id) : PointwiseEq (PosHomeo.comp u v) PosHomeo.id := fun t => by change v.fwd (u.fwd t) = t; rw [hu t]; exact hv t
private theorem h1Ok_comp_id_lr {w : PosHomeo} (hw : H1Ok w) : H1Ok (PosHomeo.comp (PosHomeo.comp PosHomeo.id w) PosHomeo.id) := h1Ok_of_pointwiseEq (fun _ => rfl) hw
private theorem nativeBetaBridge_id_eq_genX : PointwiseEq (nativeBetaBridge PosHomeo.id) genX := by intro t; unfold nativeBetaBridge; have h1 : PosHomeo.id.fwd PosRat.one ≤ PosRat.one := PosRat.le_refl _; rw [if_pos h1]; rfl
private theorem nativeBetaBridge_genX_eq_genX2 {w : PosHomeo} (hw : PointwiseEq w genX) : PointwiseEq (nativeBetaBridge w) (iterateHomeo genX 2) := by
  intro t; unfold nativeBetaBridge; have h1 : w.fwd PosRat.one ≤ PosRat.one := by rw [hw PosRat.one]; change genX.fwd PosRat.one ≤ PosRat.one; rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]; exact PosRat.halfOne_le_one
  rw [if_pos h1]; change w.fwd (genX.fwd t) = genX.fwd (genX.fwd t); exact hw (genX.fwd t)
private def singleLoopCert {net : OpNet} (hC : CleanOpState net) {lid : Nat} {wL : PosHomeo} (heL : ⟨.node lid .p1, .node lid .p2, wL⟩ ∈ net.wires) (hwL : H1Ok wL) : NBH1LoopCert net where
  gauge ep := if ep = .node lid .p1 ∨ ep = .node lid .p2 then .loop lid else .off
  wireOk e he := by
    by_cases hs : e.src = .node lid .p1 ∨ e.src = .node lid .p2
    · rcases hs with hs1 | hs2
      · have heq := hC.pl.1 e he _ heL hs1; subst heq; simp only [true_or, or_true, ↓reduceIte]; exact ⟨rfl, hwL⟩
      · exact False.elim (hC.bip e he _ heL hs2)
    · by_cases hd : e.dst = .node lid .p1 ∨ e.dst = .node lid .p2
      · rcases hd with hd1 | hd2
        · exact False.elim (hC.bip _ heL e he hd1.symm)
        · have heq := hC.pl.2 e he _ heL hd2; subst heq; exact False.elim (hs (Or.inl rfl))
      · simp only [hs, hd, ↓reduceIte]; trivial
private def splitLoopCert {net : OpNet} (hC : CleanOpState net) {lid l0 l1 fP fN : Nat} {w0 : PosHomeo} (h01 : l0 ≠ l1) (h0P : l0 ≠ fP) (h0N : l0 ≠ fN) (h1P : l1 ≠ fP) (h1N : l1 ≠ fN) (_hPN : fP ≠ fN) (hf : ⟨.node fP .p0, .node fN .p0, w0⟩ ∈ net.wires) (hw0 : H1Ok w0) (ha : ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ ∈ net.wires) (hb : ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ ∈ net.wires) (hc : ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ ∈ net.wires) (hd : ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ ∈ net.wires) : NBH1LoopCert net where
  gauge ep :=
    if ep = .node fP .p0 ∨ ep = .node fN .p0 then .loop lid
    else if ep = .node l0 .p1 ∨ ep = .node fP .p1 ∨ ep = .node fN .p1 ∨ ep = .node l0 .p2 then .loop l0
    else if ep = .node l1 .p1 ∨ ep = .node fP .p2 ∨ ep = .node fN .p2 ∨ ep = .node l1 .p2 then .loop l1
    else .off
  wireOk e he := by
    by_cases hA : e.src = .node fP .p0 ∨ e.src = .node fN .p0
    · rcases hA with h | h
      · have heq := hC.pl.1 e he _ hf h; subst heq; simp only [true_or, or_true, ↓reduceIte]; exact ⟨rfl, hw0⟩
      · exact False.elim (hC.bip e he _ hf h)
    · by_cases hB : e.src = .node l0 .p1 ∨ e.src = .node fP .p1 ∨ e.src = .node fN .p1 ∨ e.src = .node l0 .p2
      · rcases hB with h | h | h | h
        · have heq := hC.pl.1 e he _ ha h; subst heq; simp; exact ⟨rfl, h1Ok_id⟩
        · exact False.elim (hC.bip e he _ ha h)
        · have heq := hC.pl.1 e he _ hc h; subst heq; simp; exact ⟨rfl, h1Ok_id⟩
        · exact False.elim (hC.bip e he _ hc h)
      · by_cases hC1 : e.src = .node l1 .p1 ∨ e.src = .node fP .p2 ∨ e.src = .node fN .p2 ∨ e.src = .node l1 .p2
        · rcases hC1 with h | h | h | h
          · have heq := hC.pl.1 e he _ hb h; subst heq; simp [h01.symm, h0P.symm, h1P, h1N]; exact ⟨rfl, h1Ok_id⟩
          · exact False.elim (hC.bip e he _ hb h)
          · have heq := hC.pl.1 e he _ hd h; subst heq; simp [h0N.symm, h01.symm]; exact ⟨rfl, h1Ok_id⟩
          · exact False.elim (hC.bip e he _ hd h)
        · by_cases hAd : e.dst = .node fP .p0 ∨ e.dst = .node fN .p0
          · rcases hAd with h | h
            · exact False.elim (hC.bip _ hf e he h.symm)
            · have heq := hC.pl.2 e he _ hf h; subst heq; exact False.elim (hA (Or.inl rfl))
          · by_cases hBd : e.dst = .node l0 .p1 ∨ e.dst = .node fP .p1 ∨ e.dst = .node fN .p1 ∨ e.dst = .node l0 .p2
            · rcases hBd with h | h | h | h
              · exact False.elim (hC.bip _ ha e he h.symm)
              · have heq := hC.pl.2 e he _ ha h; subst heq; exact False.elim (hB (Or.inl rfl))
              · exact False.elim (hC.bip _ hc e he h.symm)
              · have heq := hC.pl.2 e he _ hc h; subst heq; exact False.elim (hB (Or.inr (Or.inr (Or.inl rfl))))
            · by_cases hCd : e.dst = .node l1 .p1 ∨ e.dst = .node fP .p2 ∨ e.dst = .node fN .p2 ∨ e.dst = .node l1 .p2
              · rcases hCd with h | h | h | h
                · exact False.elim (hC.bip _ hb e he h.symm)
                · have heq := hC.pl.2 e he _ hb h; subst heq; exact False.elim (hC1 (Or.inl rfl))
                · exact False.elim (hC.bip _ hd e he h.symm)
                · have heq := hC.pl.2 e he _ hd h; subst heq; exact False.elim (hC1 (Or.inr (Or.inr (Or.inl rfl))))
              · simp only [hA, hB, hC1, hAd, hBd, hCd, ↓reduceIte]; trivial
private def twoLoopCert {net : OpNet} (hC : CleanOpState net) {l0 l1 : Nat} (hne : l0 ≠ l1) {w0 w1 : PosHomeo} (he0 : ⟨.node l0 .p1, .node l0 .p2, w0⟩ ∈ net.wires) (hw0 : H1Ok w0) (he1 : ⟨.node l1 .p1, .node l1 .p2, w1⟩ ∈ net.wires) (hw1 : H1Ok w1) : NBH1LoopCert net where
  gauge ep :=
    if ep = .node l0 .p1 ∨ ep = .node l0 .p2 then .loop l0
    else if ep = .node l1 .p1 ∨ ep = .node l1 .p2 then .loop l1
    else .off
  wireOk e he := by
    by_cases h0 : e.src = .node l0 .p1 ∨ e.src = .node l0 .p2
    · rcases h0 with h | h
      · have heq := hC.pl.1 e he _ he0 h; subst heq; simp only [true_or, or_true, ↓reduceIte]; exact ⟨rfl, hw0⟩
      · exact False.elim (hC.bip e he _ he0 h)
    · by_cases h1 : e.src = .node l1 .p1 ∨ e.src = .node l1 .p2
      · rcases h1 with h | h
        · have heq := hC.pl.1 e he _ he1 h; subst heq; simp [hne.symm]; exact ⟨rfl, hw1⟩
        · exact False.elim (hC.bip e he _ he1 h)
      · by_cases hd0 : e.dst = .node l0 .p1 ∨ e.dst = .node l0 .p2
        · rcases hd0 with h | h
          · exact False.elim (hC.bip _ he0 e he h.symm)
          · have heq := hC.pl.2 e he _ he0 h; subst heq; exact False.elim (h0 (Or.inl rfl))
        · by_cases hd1 : e.dst = .node l1 .p1 ∨ e.dst = .node l1 .p2
          · rcases hd1 with h | h
            · exact False.elim (hC.bip _ he1 e he h.symm)
            · have heq := hC.pl.2 e he _ he1 h; subst heq; exact False.elim (h1 (Or.inl rfl))
          · simp only [h0, h1, hd0, hd1, ↓reduceIte]; trivial
private def kxiStep1Cert {net : OpNet} (hC : CleanOpState net) (b : Nat) (h1 : ⟨.node b .p1, .node (b + 2) .p1, PosHomeo.id⟩ ∈ net.wires) (h2 : ⟨.node (b + 3) .p1, .node (b + 4) .p2, iterateHomeo genx 1⟩ ∈ net.wires) (h3 : ⟨.node (b + 1) .p2, .node b .p2, PosHomeo.id⟩ ∈ net.wires) : NBH1LoopCert net where
  gauge ep :=
    if ep = .node b .p1 ∨ ep = .node (b + 2) .p1 ∨ ep = .node (b + 1) .p2 ∨ ep = .node b .p2 then
      .active PosHomeo.id
    else if ep = .node (b + 3) .p1 then
      .active (PosHomeo.comp (nativeBetaBridge PosHomeo.id) PosHomeo.id)
    else if ep = .node (b + 4) .p2 then
      .active (iterateHomeo genX 2)
    else .off
  wireOk e he := by
    have hOk2 : H1Ok (PosHomeo.comp (PosHomeo.comp (PosHomeo.comp (nativeBetaBridge PosHomeo.id) PosHomeo.id).inv (iterateHomeo genx 1)) (iterateHomeo genX 2)) := by
      refine h1Ok_of_pointwiseEq (fun t => ?_) h1Ok_id
      change t = genX.fwd (genX.fwd (genx.fwd ((nativeBetaBridge PosHomeo.id).bwd t))); rw [pointwiseEq_bwd nativeBetaBridge_id_eq_genX t]; change t = genX.fwd (genX.fwd (genx.fwd (genx.fwd t))); rw [genX_genx, genX_genx]
    by_cases hA : e.src = .node b .p1 ∨ e.src = .node (b + 2) .p1 ∨ e.src = .node (b + 1) .p2 ∨ e.src = .node b .p2
    · rcases hA with h | h | h | h
      · have heq := hC.pl.1 e he _ h1 h; subst heq; simp only [true_or, or_true, ↓reduceIte]; exact h1Ok_id
      · exact False.elim (hC.bip e he _ h1 h)
      · have heq := hC.pl.1 e he _ h3 h; subst heq; simp only [true_or, or_true, ↓reduceIte]; exact h1Ok_id
      · exact False.elim (hC.bip e he _ h3 h)
    · by_cases hB : e.src = .node (b + 3) .p1
      · have heq := hC.pl.1 e he _ h2 hB; subst heq
        have hnot1 : ¬ (PortEndpoint.node (b + 3) .p1 = .node b .p1 ∨ PortEndpoint.node (b + 3) .p1 = .node (b + 2) .p1 ∨
                        PortEndpoint.node (b + 3) .p1 = .node (b + 1) .p2 ∨ PortEndpoint.node (b + 3) .p1 = .node b .p2) := by
          intro hc; rcases hc with hc | hc | hc | hc <;> (cases hc; try omega)
        have hnot2 : ¬ (PortEndpoint.node (b + 4) .p2 = .node b .p1 ∨ PortEndpoint.node (b + 4) .p2 = .node (b + 2) .p1 ∨
                        PortEndpoint.node (b + 4) .p2 = .node (b + 1) .p2 ∨ PortEndpoint.node (b + 4) .p2 = .node b .p2) := by
          intro hc; rcases hc with hc | hc | hc | hc <;> (cases hc; try omega)
        have hnot3 : PortEndpoint.node (b + 4) .p2 ≠ .node (b + 3) .p1 := (by intro hc; cases hc); simp only [hnot1, hnot2, hnot3, ↓reduceIte]; exact hOk2
      · by_cases hC1 : e.src = .node (b + 4) .p2
        · exact False.elim (hC.bip e he _ h2 hC1)
        · by_cases hAd : e.dst = .node b .p1 ∨ e.dst = .node (b + 2) .p1 ∨ e.dst = .node (b + 1) .p2 ∨ e.dst = .node b .p2
          · rcases hAd with h | h | h | h
            · exact False.elim (hC.bip _ h1 e he h.symm)
            · have heq := hC.pl.2 e he _ h1 h; subst heq; exact False.elim (hA (Or.inl rfl))
            · exact False.elim (hC.bip _ h3 e he h.symm)
            · have heq := hC.pl.2 e he _ h3 h; subst heq; exact False.elim (hA (Or.inr (Or.inr (Or.inl rfl))))
          · by_cases hBd : e.dst = .node (b + 3) .p1
            · exact False.elim (hC.bip _ h2 e he hBd.symm)
            · by_cases hCd : e.dst = .node (b + 4) .p2
              · have heq := hC.pl.2 e he _ h2 hCd; subst heq; exact False.elim (hB rfl)
              · simp only [hA, hB, hC1, hAd, hBd, hCd, ↓reduceIte]; trivial
private def kxiStep2Cert {net : OpNet} (hC : CleanOpState net) (b : Nat) {wArg : PosHomeo} (hwArg : PointwiseEq wArg (iterateHomeo genx 2)) (h1 : ⟨.node b .p1, .node (b + 4) .p2, wArg⟩ ∈ net.wires) (h2 : ⟨.node (b + 1) .p2, .node b .p2, PosHomeo.id⟩ ∈ net.wires) : NBH1LoopCert net where
  gauge ep :=
    if ep = .node b .p1 ∨ ep = .node (b + 1) .p2 ∨ ep = .node b .p2 then .active PosHomeo.id
    else if ep = .node (b + 4) .p2 then .active (iterateHomeo genX 2)
    else .off
  wireOk e he := by
    have hOk1 : H1Ok (PosHomeo.comp (PosHomeo.comp PosHomeo.id.inv wArg) (iterateHomeo genX 2)) := by
      refine h1Ok_of_pointwiseEq (fun t => ?_) h1Ok_id
      change t = genX.fwd (genX.fwd (wArg.fwd t)); rw [hwArg t]; change t = genX.fwd (genX.fwd (genx.fwd (genx.fwd t))); rw [genX_genx, genX_genx]
    by_cases hA : e.src = .node b .p1 ∨ e.src = .node (b + 1) .p2 ∨ e.src = .node b .p2
    · rcases hA with h | h | h
      · have heq := hC.pl.1 e he _ h1 h; subst heq
        have hnot : ¬ (PortEndpoint.node (b + 4) .p2 = .node b .p1 ∨ PortEndpoint.node (b + 4) .p2 = .node (b + 1) .p2 ∨
                       PortEndpoint.node (b + 4) .p2 = .node b .p2) := by
          intro hc; rcases hc with hc | hc | hc <;> (cases hc; try omega)
        simp only [true_or, hnot, ↓reduceIte]; exact hOk1
      · have heq := hC.pl.1 e he _ h2 h; subst heq; simp only [true_or, or_true, ↓reduceIte]; exact h1Ok_id
      · exact False.elim (hC.bip e he _ h2 h)
    · by_cases hB : e.src = .node (b + 4) .p2
      · exact False.elim (hC.bip e he _ h1 hB)
      · by_cases hAd : e.dst = .node b .p1 ∨ e.dst = .node (b + 1) .p2 ∨ e.dst = .node b .p2
        · rcases hAd with h | h | h
          · exact False.elim (hC.bip _ h1 e he h.symm)
          · exact False.elim (hC.bip _ h2 e he h.symm)
          · have heq := hC.pl.2 e he _ h2 h; subst heq; exact False.elim (hA (Or.inr (Or.inl rfl)))
        · by_cases hBd : e.dst = .node (b + 4) .p2
          · have heq := hC.pl.2 e he _ h1 hBd; subst heq; exact False.elim (hA (Or.inl rfl))
          · simp only [hA, hB, hAd, hBd, ↓reduceIte]; trivial
private theorem validTrace_step {net net1 : OpNet} {uid vid : Nat} {rest : List (Nat × Nat)} (h1 : (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1 = net1) (C : NBH1LoopCert net) (hV : ValidNBH1StepLoop net C uid vid) (hR : ValidNBH1LoopTrace net1 rest) : ValidNBH1LoopTrace net ((uid, vid) :: rest) := ⟨C, hV, h1 ▸ hR⟩
private theorem runOpSched_step {net net1 : OpNet} {uid vid : Nat} {rest : List (Nat × Nat)} {pn : Option PNKind} (h1 : (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1 = net1) (h2 : (stepOpNet (fun _ => nativeBetaBridge) net uid vid).2 = pn) : runOpSched (fun _ => nativeBetaBridge) net ((uid, vid) :: rest) =
      let r := runOpSched (fun _ => nativeBetaBridge) net1 rest
      (r.1, pn :: r.2) := by
  cases hst : stepOpNet (fun _ => nativeBetaBridge) net uid vid with
  | mk a b => rw [hst] at h1 h2; dsimp only at h1 h2; subst h1; subst h2; simp only [runOpSched, hst]
structure CleanLoopGadget (net : OpNet) (lid : Nat) (dst : PortEndpoint) : Prop where
  hasL  : ∃ uL ∈ net.nodes, uL.id = lid ∧ uL.tag = .posTag .lam
  hasW0 : ∃ w0 : PosHomeo, ⟨.node lid .p0, dst, w0⟩ ∈ net.wires
  hasWL : ∃ wL : PosHomeo, ⟨.node lid .p1, .node lid .p2, wL⟩ ∈ net.wires ∧ H1Ok wL
private theorem ne_self_add {N k : Nat} (h : 0 < k) : N ≠ N + k := Nat.ne_of_lt (Nat.lt_add_of_pos_right h)
private theorem ne_add_self {N k : Nat} (h : 0 < k) : N + k ≠ N := (ne_self_add h).symm
private theorem ne_lt_add {x N : Nat} (h : x < N) (k : Nat) : x ≠ N + k := Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right N k))
private theorem ne_add_lt {x N : Nat} (h : x < N) (k : Nat) : N + k ≠ x := (ne_lt_add h k).symm
private theorem ne_lt_self {x N : Nat} (h : x < N) : x ≠ N := Nat.ne_of_lt h
private theorem ne_self_lt {x N : Nat} (h : x < N) : N ≠ x := (Nat.ne_of_lt h).symm
private theorem ne_lt_add_self {b N k : Nat} (h : b + 6 < N) : b ≠ N + k := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right b 6) (Nat.lt_of_lt_of_le h (Nat.le_add_right N k)))
private theorem ne_lt_self_b6 {b N : Nat} (h : b + 6 < N) : b ≠ N := Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right b 6) h)
private theorem ne_add_b6_symm {b N k : Nat} (h : b + 6 < N) : N + k ≠ b := (ne_lt_add_self h).symm
private theorem ne_self_b6_symm {b N : Nat} (h : b + 6 < N) : N ≠ b := (ne_lt_self_b6 h).symm
private theorem nat_wireDst_ne_add {net : OpNet} (hW : OpNetFreshWF net) {e : OpWire} (he : e ∈ net.wires) (k : Nat) (sl : PortSlot) : e.dst ≠ .node (net.nextId + k) sl := fun h => Nat.not_lt_of_ge (Nat.le_add_right net.nextId k) ((hW.wireLt e he).2 (net.nextId + k) sl h)
private theorem nat_wireDst_ne_self {net : OpNet} (hW : OpNetFreshWF net) {e : OpWire} (he : e ∈ net.wires) (sl : PortSlot) : e.dst ≠ .node net.nextId sl := fun h => Nat.lt_irrefl net.nextId ((hW.wireLt e he).2 net.nextId sl h)
private theorem nat_wireLt_src_ne_add {net : OpNet} {e : OpWire} (hlt : (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId)) (k : Nat) (sl : PortSlot) : e.src ≠ .node (net.nextId + k) sl := fun h => Nat.not_lt_of_ge (Nat.le_add_right net.nextId k) (hlt.1 _ sl h)
private theorem nat_wireLt_dst_ne_add {net : OpNet} {e : OpWire} (hlt : (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId)) (k : Nat) (sl : PortSlot) : e.dst ≠ .node (net.nextId + k) sl := fun h => Nat.not_lt_of_ge (Nat.le_add_right net.nextId k) (hlt.2 _ sl h)
private theorem nat_wireLt_src_ne_self {net : OpNet} {e : OpWire} (hlt : (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId)) (sl : PortSlot) : e.src ≠ .node net.nextId sl := fun h => Nat.lt_irrefl net.nextId (hlt.1 _ sl h)
private theorem nat_wireLt_dst_ne_self {net : OpNet} {e : OpWire} (hlt : (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId)) (sl : PortSlot) : e.dst ≠ .node net.nextId sl := fun h => Nat.lt_irrefl net.nextId (hlt.2 _ sl h)
private theorem nat_ne_add {N a b : Nat} (h : Nat.beq a b = false) : N + a ≠ N + b := fun heq => Bool.noConfusion ((Nat.add_left_cancel heq ▸ h).symm.trans (Nat.beq_refl b))
private theorem nat_ne_self_add {N k : Nat} (h : Nat.beq 0 k = false) : N ≠ N + k := fun heq => Bool.noConfusion ((Nat.add_left_cancel ((Nat.add_zero N).trans heq) ▸ h).symm.trans (Nat.beq_refl k))
private theorem nat_ne_add_self {N k : Nat} (h : Nat.beq 0 k = false) : N + k ≠ N := fun heq => nat_ne_self_add h heq.symm
private theorem nat_lt_c {a b : Nat} (h : Nat.ble (a + 1) b = true) : a < b := Nat.le_of_ble_eq_true h
private theorem nat_le_c {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
private theorem ep4_s {a c d : Nat} {sa : PortSlot} (h1 : a ≠ c) (h2 : a ≠ d) : PortEndpoint.node a sa ≠ .node c .p1 ∧ PortEndpoint.node a sa ≠ .node c .p2 ∧ PortEndpoint.node a sa ≠ .node d .p1 ∧ PortEndpoint.node a sa ≠ .node d .p2 := ⟨endpoint_ne_of_id_ne h1, endpoint_ne_of_id_ne h1, endpoint_ne_of_id_ne h2, endpoint_ne_of_id_ne h2⟩
private theorem ep4_w {a b c d : Nat} {sa sb : PortSlot} (h1 : a ≠ c) (h2 : b ≠ c) (h3 : a ≠ d) (h4 : b ≠ d) : ∀ sl, PortEndpoint.node a sa ≠ .node c sl ∧ PortEndpoint.node b sb ≠ .node c sl ∧ PortEndpoint.node a sa ≠ .node d sl ∧ PortEndpoint.node b sb ≠ .node d sl := fun _ => ⟨endpoint_ne_of_id_ne h1, endpoint_ne_of_id_ne h2, endpoint_ne_of_id_ne h3, endpoint_ne_of_id_ne h4⟩
private theorem macro_reduceKXI_step4 {net : OpNet} (hC : CleanOpState net) (b : Nat) {dst : PortEndpoint} (hb0 : (⟨b, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hb1 : (⟨b + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hb2 : (⟨b + 2, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hb3 : (⟨b + 3, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hb4 : (⟨b + 4, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hb5 : (⟨b + 5, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hb6 : (⟨b + 6, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hw0 : ⟨.node b .p0, dst, PosHomeo.id⟩ ∈ net.wires) (hw1 : ⟨.node b .p1, .node (b + 2) .p1, PosHomeo.id⟩ ∈ net.wires) (hw2 : ⟨.node (b + 1) .p2, .node b .p2, PosHomeo.id⟩ ∈ net.wires) (hw3 : ⟨.node (b + 2) .p2, .node (b + 1) .p0, PosHomeo.id⟩ ∈ net.wires) (hw4 : ⟨.node (b + 6) .p0, .node (b + 1) .p1, PosHomeo.id⟩ ∈ net.wires) (hw5 : ⟨.node (b + 3) .p0, .node (b + 2) .p0, PosHomeo.id⟩ ∈ net.wires) (hw6 : ⟨.node (b + 4) .p0, .node (b + 3) .p2, PosHomeo.id⟩ ∈ net.wires) (hw7 : ⟨.node (b + 3) .p1, .node (b + 4) .p2, iterateHomeo genx 1⟩ ∈ net.wires) (hw8 : ⟨.node (b + 4) .p1, .node (b + 5) .p0, PosHomeo.id⟩ ∈ net.wires) (hw9 : ⟨.node (b + 6) .p1, .node (b + 6) .p2, PosHomeo.id⟩ ∈ net.wires) (hnoB5 : ∀ e ∈ net.wires, e.src ≠ .node (b + 5) .p1 ∧ e.dst ≠ .node (b + 5) .p1 ∧ e.src ≠ .node (b + 5) .p2 ∧ e.dst ≠ .node (b + 5) .p2) (hdst : ∀ k : Nat, k < 7 → ∀ sl, dst ≠ .node (b + k) sl) :
    let sched : List (Nat × Nat) := [(b + 3, b + 2), (b + 4, b + 1), (b + 6, b + 5), (net.nextId, net.nextId + 1)]
    ∃ net' : OpNet, runOpSched (fun _ => nativeBetaBridge) net sched = (net', [none, none, none, none]) ∧ CleanOpState net' ∧ net'.nextId = net.nextId + 2 ∧ ValidNBH1LoopTrace net sched ∧ CleanLoopGadget net' b dst ∧ (∃ wL : PosHomeo, ⟨.node b .p1, .node b .p2, wL⟩ ∈ net'.wires ∧ PointwiseEq wL PosHomeo.id) ∧ (∀ nd ∈ net.nodes, (∀ k : Nat, 1 ≤ k → k < 7 → nd.id ≠ b + k) → nd ∈ net'.nodes) ∧ (∀ e ∈ net.wires, (∀ k : Nat, 1 ≤ k → k < 7 → ∀ sl, e.src ≠ .node (b + k) sl ∧ e.dst ≠ .node (b + k) sl) → e.src ≠ .node b .p1 → e.dst ≠ .node b .p1 → e.src ≠ .node b .p2 → e.dst ≠ .node b .p2 →
        e ∈ net'.wires) := by
  have hlt6 : b + 6 < net.nextId := hC.wf.idLt _ hb6; let N := net.nextId; have hS1 := step_beta_clean hC (b + 3) (b + 2) _ _ ⟨.node (b + 3) .p0, .node (b + 2) .p0, PosHomeo.id⟩
    hb3 hb2 hw5 rfl rfl rfl rfl rfl rfl hw7 hw6 hw1 hw3
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hnd1, hb0b4_1, hb4b1_1, hkeep1⟩; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net (b + 3) (b + 2)).1 = net1 at *; let C1 := kxiStep1Cert hC b hw1 hw7 hw2
  have hV1 : ValidNBH1StepLoop net C1 (b + 3) (b + 2) := by
    refine ValidNBH1StepLoop.varPassBeta _ _ _ PosHomeo.id hfu1 hfv1 hfm1 rfl rfl ?_ ?_ ?_ ?_
    · simp only [C1, kxiStep1Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_true, true_or, ↓reduceIte]
    · simp only [C1, kxiStep1Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (nat_ne_add_self rfl : b + 3 ≠ b), eq_false (nat_ne_add rfl : b + 3 ≠ b + 2), ↓reduceIte]
    · simp only [C1, kxiStep1Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, eq_false (nat_ne_add rfl : b + 3 ≠ b + 1), eq_false (nat_ne_add_self rfl : b + 3 ≠ b),
        eq_false (nat_ne_add rfl : b + 3 ≠ b + 4), ↓reduceIte]
    · simp only [C1, kxiStep1Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, eq_false (nat_ne_add rfl : b + 2 ≠ b + 1), eq_false (nat_ne_add_self rfl : b + 2 ≠ b), eq_false (nat_ne_add rfl : b + 2 ≠ b + 4), ↓reduceIte]
  have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node (b + 3) sl ∧ e.dst ≠ .node (b + 3) sl ∧ e.src ≠ .node (b + 2) sl ∧ e.dst ≠ .node (b + 2) sl) → e ∈ net1.wires := fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hb0_1 := (hnd1 _).mpr ⟨hb0, nat_ne_self_add rfl, nat_ne_self_add rfl⟩; have hb1_1 := (hnd1 _).mpr ⟨hb1, nat_ne_add rfl, nat_ne_add rfl⟩; have hb4_1 := (hnd1 _).mpr ⟨hb4, nat_ne_add rfl, nat_ne_add rfl⟩; have hb5_1 := (hnd1 _).mpr ⟨hb5, nat_ne_add rfl, nat_ne_add rfl⟩; have hb6_1 := (hnd1 _).mpr ⟨hb6, nat_ne_add rfl, nat_ne_add rfl⟩; have hw0_1 := hkeep1_ex _ hw0 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), hdst 3 (nat_lt_c rfl) sl, endpoint_ne_of_id_ne (nat_ne_self_add rfl), hdst 2 (nat_lt_c rfl) sl⟩); have hw2_1 := hkeep1_ex _ hw2 (ep4_w (nat_ne_add rfl) (nat_ne_self_add rfl) (nat_ne_add rfl) (nat_ne_self_add rfl)); have hw4_1 := hkeep1_ex _ hw4 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)); have hw8_1 := hkeep1_ex _ hw8 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)); have hw9_1 := hkeep1_ex _ hw9 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)); let wArg := PosHomeo.comp PosHomeo.id (PosHomeo.comp (nativeBetaBridge PosHomeo.id).inv (iterateHomeo genx 1)); let wK2 := PosHomeo.comp (PosHomeo.comp PosHomeo.id (nativeBetaBridge PosHomeo.id)) PosHomeo.id; have hwArg_eq : PointwiseEq wArg (iterateHomeo genx 2) := fun t => by change genx.fwd ((nativeBetaBridge PosHomeo.id).bwd t) = genx.fwd (genx.fwd t); rw [pointwiseEq_bwd nativeBetaBridge_id_eq_genX t]; rfl
  have hwK2_eq : PointwiseEq wK2 genX := fun t => nativeBetaBridge_id_eq_genX t
  have hS2 := step_beta_clean hC1 (b + 4) (b + 1) _ _ ⟨.node (b + 4) .p0, .node (b + 1) .p0, wK2⟩
    hb4_1 hb1_1 hb4b1_1 rfl rfl rfl rfl rfl rfl hw8_1 hb0b4_1 hw4_1 hw2_1
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl))
  rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hnd2, hb6b5_2, hb0loop_2, hkeep2⟩; generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 (b + 4) (b + 1)).1 = net2 at *; rw [hnid1] at hnid2; let C2 := kxiStep2Cert hC1 b hwArg_eq hb0b4_1 hw2_1
  have hV2 : ValidNBH1StepLoop net1 C2 (b + 4) (b + 1) := by
    refine ValidNBH1StepLoop.doubleShiftDiscardBeta _ _ _ hfu2 hfv2 hfm2 rfl rfl hwK2_eq ?_ ?_ ?_ ?_
    · simp only [C2, kxiStep2Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (nat_ne_add_self rfl : b + 4 ≠ b), ↓reduceIte]
    · simp only [C2, kxiStep2Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (nat_ne_add_self rfl : b + 1 ≠ b), ↓reduceIte]
    · simp only [C2, kxiStep2Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (nat_ne_add rfl : b + 4 ≠ b + 1), eq_false (nat_ne_add_self rfl : b + 4 ≠ b), ↓reduceIte]
    · simp only [C2, kxiStep2Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_true, true_or, ↓reduceIte]
  have hkeep2_ex : ∀ e ∈ net1.wires, (∀ sl, e.src ≠ .node (b + 4) sl ∧ e.dst ≠ .node (b + 4) sl ∧ e.src ≠ .node (b + 1) sl ∧ e.dst ≠ .node (b + 1) sl) → e ∈ net2.wires := fun e he h => hkeep2 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hb0_2 := (hnd2 _).mpr ⟨hb0_1, nat_ne_self_add rfl, nat_ne_self_add rfl⟩; have hb5_2 := (hnd2 _).mpr ⟨hb5_1, nat_ne_add rfl, nat_ne_add rfl⟩; have hb6_2 := (hnd2 _).mpr ⟨hb6_1, nat_ne_add rfl, nat_ne_add rfl⟩; have hw0_2 := hkeep2_ex _ hw0_1 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), hdst 4 (nat_lt_c rfl) sl, endpoint_ne_of_id_ne (nat_ne_self_add rfl), hdst 1 (nat_lt_c rfl) sl⟩); have hw9_2 := hkeep2_ex _ hw9_1 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)); let wLoop := PosHomeo.comp (PosHomeo.comp wArg (nativeBetaBridge wK2)) PosHomeo.id; have hwLoopId : PointwiseEq wLoop PosHomeo.id := fun t => by change (nativeBetaBridge wK2).fwd (wArg.fwd t) = t; rw [nativeBetaBridge_genX_eq_genX2 hwK2_eq, hwArg_eq]; change genX.fwd (genX.fwd (genx.fwd (genx.fwd t))) = t; rw [genX_genx, genX_genx]
  have hwLoopOk : H1Ok wLoop := h1Ok_of_pointwiseEq (fun t => (hwLoopId t).symm) h1Ok_id
  have hnoB5_2 : ∀ e ∈ net2.wires, e.src ≠ .node (b + 5) .p1 ∧ e.dst ≠ .node (b + 5) .p1 ∧ e.src ≠ .node (b + 5) .p2 ∧ e.dst ≠ .node (b + 5) .p2 := by
    have hinv : ∀ (n1 n2 : OpNet) (u v : Nat) (B : PosHomeo), (∀ e ∈ n1.wires, e.src ≠ .node (b + 5) .p1 ∧ e.dst ≠ .node (b + 5) .p1 ∧ e.src ≠ .node (b + 5) .p2 ∧ e.dst ≠ .node (b + 5) .p2) → n2.wires = contractSockets4Op (⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: remapOpWires (detachAux4 u v) (removeMainOpWire u v n1.wires)) → u ≠ b + 5 → v ≠ b + 5 →
        ∀ e ∈ n2.wires, e.src ≠ .node (b + 5) .p1 ∧ e.dst ≠ .node (b + 5) .p1 ∧ e.src ≠ .node (b + 5) .p2 ∧ e.dst ≠ .node (b + 5) .p2 := by
      intro n1 n2 u v B hprev hweq hu hv; rw [hweq]; refine contractSockets4Op_rel _ (fun s d _ => s ≠ .node (b + 5) .p1 ∧ d ≠ .node (b + 5) .p1 ∧ s ≠ .node (b + 5) .p2 ∧ d ≠ .node (b + 5) .p2) (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2.1, h1.2.2.1, h2.2.2.2⟩) ?_; intro e he; rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
        · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩; have hp := hprev e0 (List.mem_filter.mp he0f).1
          have hdet : ∀ ep sl, ep ≠ .node (b + 5) sl → detachAux4 u v ep ≠ .node (b + 5) sl := by
            intro ep sl hne; unfold detachAux4
            split; · intro h; cases h
            · split; · intro h; cases h
              · split; · intro h; cases h
                · split; · intro h; cases h
                  · exact hne
          exact ⟨hdet _ _ hp.1, hdet _ _ hp.2.1, hdet _ _ hp.2.2.1, hdet _ _ hp.2.2.2⟩
    have hnoB5_1 : ∀ e ∈ net1.wires, e.src ≠ .node (b + 5) .p1 ∧ e.dst ≠ .node (b + 5) .p1 ∧ e.src ≠ .node (b + 5) .p2 ∧ e.dst ≠ .node (b + 5) .p2 := hinv net net1 (b + 3) (b + 2) (nativeBetaBridge PosHomeo.id) hnoB5 (by rw [← hnet1]; unfold stepOpNet stepOpStage1; rw [hfu1, hfv1, hfm1]) (nat_ne_add rfl) (nat_ne_add rfl); exact hinv net1 net2 (b + 4) (b + 1) (nativeBetaBridge wK2) hnoB5_1 (by rw [← hnet2]; unfold stepOpNet stepOpStage1; rw [hfu2, hfv2, hfm2]) (nat_ne_add rfl) (nat_ne_add rfl)
  have hS3 := step_eraLam_loop_clean hC2 (b + 6) (b + 5) _ _ ⟨.node (b + 6) .p0, .node (b + 5) .p0, PosHomeo.comp PosHomeo.id (PosHomeo.comp (nativeBetaBridge wK2).inv PosHomeo.id)⟩
    hb6_2 hb5_2 hb6b5_2 rfl rfl rfl rfl rfl rfl hw9_2 hnoB5_2
  rcases hS3 with ⟨hfu3, hfv3, hfm3, hpn3, hC3, hnid3, he1m3, he2m3, hnd3, he1e2_3, hnoE_3, hkeep3⟩; generalize hnet3 : (stepOpNet (fun _ => nativeBetaBridge) net2 (b + 6) (b + 5)).1 = net3 at *; rw [hnid2] at hnid3 he1m3 he2m3 he1e2_3 hnoE_3
  have hV3 : ValidNBH1StepLoop net2 (singleLoopCert hC2 hb0loop_2 hwLoopOk) (b + 6) (b + 5) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu3 hfv3 hfm3 (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp only [singleLoopCert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, eq_false (nat_ne_add_self rfl : b + 6 ≠ b), eq_false (nat_ne_add_self rfl : b + 5 ≠ b), ↓reduceIte]
  have hkeep3_ex : ∀ e ∈ net2.wires, (∀ sl, e.src ≠ .node (b + 6) sl ∧ e.dst ≠ .node (b + 6) sl ∧ e.src ≠ .node (b + 5) sl ∧ e.dst ≠ .node (b + 5) sl) → e ∈ net3.wires := fun e he h => hkeep3 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hb0_3 := hnd3 _ hb0_2 (nat_ne_self_add rfl) (nat_ne_self_add rfl); have hw0_3 := hkeep3_ex _ hw0_2 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), hdst 6 (nat_lt_c rfl) sl, endpoint_ne_of_id_ne (nat_ne_self_add rfl), hdst 5 (nat_lt_c rfl) sl⟩); have hb0loop_3 := hkeep3_ex _ hb0loop_2 (ep4_w (nat_ne_self_add rfl) (nat_ne_self_add rfl) (nat_ne_self_add rfl) (nat_ne_self_add rfl)); have hS4 := step_eraEra_clean hC3 N (N + 1) _ _ ⟨.node N .p0, .node (N + 1) .p0, PosHomeo.comp (PosHomeo.comp PosHomeo.id PosHomeo.id) PosHomeo.id⟩
    he1m3 he2m3 he1e2_3 rfl rfl rfl rfl rfl rfl hnoE_3
  rcases hS4 with ⟨hfu4, hfv4, hfm4, hpn4, hC4, hnid4, hnd4, hkeep4⟩; generalize hnet4 : (stepOpNet (fun _ => nativeBetaBridge) net3 N (N + 1)).1 = net4 at *; rw [hnid3] at hnid4
  have hV4 : ValidNBH1StepLoop net3 (singleLoopCert hC3 hb0loop_3 hwLoopOk) N (N + 1) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu4 hfv4 hfm4 (Or.inl ⟨rfl, Or.inl rfl⟩) ?_ ?_ ?_ ?_ <;>
      simp only [singleLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, eq_false (ne_self_b6_symm hlt6), eq_false (ne_add_b6_symm hlt6), ↓reduceIte]
  have hkeep4_ex : ∀ e ∈ net3.wires, (∀ sl, e.src ≠ .node N sl ∧ e.dst ≠ .node N sl ∧ e.src ≠ .node (N + 1) sl ∧ e.dst ≠ .node (N + 1) sl) → e ∈ net4.wires := fun e he h => hkeep4 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hb0_4 := hnd4 _ hb0_3 (ne_lt_self_b6 hlt6) (ne_lt_add_self hlt6); have hw0_4 := hkeep4_ex _ hw0_3 (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_self_b6 hlt6), nat_wireDst_ne_self hC.wf hw0 sl, endpoint_ne_of_id_ne (ne_lt_add_self hlt6), nat_wireDst_ne_add hC.wf hw0 1 sl⟩); have hb0loop_4 := hkeep4_ex _ hb0loop_3 (ep4_w (ne_lt_self_b6 hlt6) (ne_lt_self_b6 hlt6) (ne_lt_add_self hlt6) (ne_lt_add_self hlt6)); have hRun4 : runOpSched (fun _ => nativeBetaBridge) net [(b + 3, b + 2), (b + 4, b + 1), (b + 6, b + 5), (N, N + 1)] =
      (net4, [none, none, none, none]) := by
    rw [runOpSched_step hnet1 hpn1, runOpSched_step hnet2 hpn2, runOpSched_step hnet3 hpn3, runOpSched_step hnet4 hpn4]; rfl
  refine ⟨net4, hRun4, hC4, hnid4, validTrace_step hnet1 C1 hV1 (validTrace_step hnet2 C2 hV2 (validTrace_step hnet3 (singleLoopCert hC2 hb0loop_2 hwLoopOk) hV3 (validTrace_step hnet4 (singleLoopCert hC3 hb0loop_3 hwLoopOk) hV4 ⟨singleLoopCert hC4 hb0loop_4 hwLoopOk⟩))), ⟨⟨_, hb0_4, rfl, rfl⟩, ⟨_, hw0_4⟩, ⟨_, hb0loop_4, hwLoopOk⟩⟩, ⟨wLoop, hb0loop_4, hwLoopId⟩, fun nd hnd hnot =>
            let hlt := hC.wf.idLt nd hnd
            hnd4 nd (hnd3 nd ((hnd2 nd).mpr ⟨(hnd1 nd).mpr ⟨hnd, hnot 3 (nat_le_c rfl) (nat_lt_c rfl), hnot 2 (nat_le_c rfl) (nat_lt_c rfl)⟩, hnot 4 (nat_le_c rfl) (nat_lt_c rfl), hnot 1 (nat_le_c rfl) (nat_lt_c rfl)⟩) (hnot 6 (nat_le_c rfl) (nat_lt_c rfl)) (hnot 5 (nat_le_c rfl) (nat_lt_c rfl))) (ne_lt_self hlt) (ne_lt_add hlt 1), fun e he hnot _ _ _ _ =>
            let hlt := hC.wf.wireLt e he; let h1 := hkeep1_ex e he (fun sl => ⟨(hnot 3 (nat_le_c rfl) (nat_lt_c rfl) sl).1, (hnot 3 (nat_le_c rfl) (nat_lt_c rfl) sl).2, (hnot 2 (nat_le_c rfl) (nat_lt_c rfl) sl).1, (hnot 2 (nat_le_c rfl) (nat_lt_c rfl) sl).2⟩); let h2 := hkeep2_ex e h1 (fun sl => ⟨(hnot 4 (nat_le_c rfl) (nat_lt_c rfl) sl).1, (hnot 4 (nat_le_c rfl) (nat_lt_c rfl) sl).2, (hnot 1 (nat_le_c rfl) (nat_lt_c rfl) sl).1, (hnot 1 (nat_le_c rfl) (nat_lt_c rfl) sl).2⟩); let h3 := hkeep3_ex e h2 (fun sl => ⟨(hnot 6 (nat_le_c rfl) (nat_lt_c rfl) sl).1, (hnot 6 (nat_le_c rfl) (nat_lt_c rfl) sl).2, (hnot 5 (nat_le_c rfl) (nat_lt_c rfl) sl).1, (hnot 5 (nat_le_c rfl) (nat_lt_c rfl) sl).2⟩)
            hkeep4_ex e h3 (fun sl => ⟨nat_wireLt_src_ne_self hlt sl, nat_wireLt_dst_ne_self hlt sl, nat_wireLt_src_ne_add hlt 1 sl, nat_wireLt_dst_ne_add hlt 1 sl⟩)⟩
def utChurchBody : Nat → UTLC
  | 0 => .var 0
  | k + 1 => .app (.var 1) (utChurchBody k)
def utChurch (n : Nat) : UTLC := .lam (.lam (utChurchBody n))
def utDiagD : UTLC := .lam (.app (.var 0) (.var 0))
def utIdI : UTLC := .lam (.var 0)
def utLamKXI : UTLC := .lam (.app (.app (.lam (.lam (.var 1))) (.var 0)) (.lam (.var 0)))
theorem utChurchBody_closedAt (n : Nat) : (utChurchBody n).ClosedAt 2 := by
  induction n with
  | zero => unfold utChurchBody UTLC.ClosedAt; omega
  | succ _ ih => exact ⟨by unfold UTLC.ClosedAt; omega, ih⟩
private def churchFUses (a0 : Nat) : Nat → List (PortEndpoint × Nat)
  | 0 => [(.node a0 .p0, 1)]
  | k + 1 => (.node a0 .p0, 1) :: churchFUses (a0 + 1) k
private def churchFEnv (a0 : Nat) : Nat → List (Nat × PortEndpoint × Nat)
  | 0 => [(1, .node a0 .p0, 0)]
  | k + 1 => (1, .node a0 .p0, 0) :: churchFEnv (a0 + 1) k
private theorem churchFEnv_filterMap_zero (a0 k : Nat) : (churchFEnv a0 k ++ [(0, PortEndpoint.node (a0 + k) .p1, 0)]).filterMap (fun (e : Nat × PortEndpoint × Nat) => if e.1 = 0 then some (e.2.1, e.2.2) else none) = [(PortEndpoint.node (a0 + k) .p1, 0)] := by
  induction k generalizing a0 with
  | zero => rfl
  | succ m ih => simp only [churchFEnv, List.cons_append, List.filterMap_cons]; have := ih (a0 + 1); rwa [show a0 + 1 + m = a0 + (m + 1) by omega] at this
private theorem churchFEnv_filterMap_free (a0 k : Nat) : (churchFEnv a0 k ++ [(0, PortEndpoint.node (a0 + k) .p1, 0)]).filterMap (fun (e : Nat × PortEndpoint × Nat) => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1)) = (churchFUses a0 k).map (fun p => (0, p.1, p.2)) := by
  induction k generalizing a0 with
  | zero => rfl
  | succ m ih => simp only [churchFEnv, churchFUses, List.cons_append, List.filterMap_cons, List.map_cons]; have := ih (a0 + 1); rw [show a0 + 1 + m = a0 + (m + 1) by omega] at this; exact congrArg _ this
private theorem churchFUses_filterMap_zero (a0 k : Nat) : ((churchFUses a0 k).map (fun p => (0, p.1, p.2))).filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none) = churchFUses a0 k := by
  induction k generalizing a0 with
  | zero => rfl
  | succ m ih => simp only [churchFUses, List.map_cons, List.filterMap_cons, ↓reduceIte, ih (a0 + 1)]
private theorem churchFUses_filterMap_free (a0 k : Nat) : ((churchFUses a0 k).map (fun p => (0, p.1, p.2))).filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1)) = [] := by
  induction k generalizing a0 with
  | zero => rfl
  | succ m ih => simp only [churchFUses, List.map_cons, List.filterMap_cons, ↓reduceIte, ih (a0 + 1)]
private theorem compileOpRec_utChurchBody (k : Nat) (st : OpCompileState) :
    let res := compileOpRec (utChurchBody (k + 1)) st; let a0 := st.nextId
    res.1 = .port (.node a0 .p2) ∧ res.2.1 = churchFEnv a0 k ++ [(0, .node (a0 + k) .p1, 0)] ∧ res.2.2.nextId = a0 + (k + 1) ∧ res.2.2.nextOrigin = st.nextOrigin ∧ (∀ nd, nd ∈ res.2.2.nodes ↔ nd ∈ st.nodes ∨ ∃ j < k + 1, nd = ⟨a0 + j, .negTag .app, 0, PosHomeo.id, 0, []⟩) ∧ (∀ e, e ∈ res.2.2.wires ↔ e ∈ st.wires ∨
      ∃ j < k, e = ⟨.node (a0 + j + 1) .p2, .node (a0 + j) .p1, PosHomeo.id⟩) := by
  induction k generalizing st with
  | zero =>
    refine ⟨rfl, rfl, rfl, rfl, fun nd => ?_, fun e => ?_⟩
    · simp only [utChurchBody, compileOpRec, OpCompileState.addNode, List.mem_cons]
      constructor
      · intro h; rcases h with rfl | h
        · exact Or.inr ⟨0, by decide, by simp⟩
        · exact Or.inl h
      · intro h; rcases h with h | ⟨j, hj, rfl⟩
        · exact Or.inr h
        · have hj0 : j = 0 := by omega
          subst hj0; exact Or.inl (by simp)
    · simp only [utChurchBody, compileOpRec, OpCompileState.addNode, Nat.not_lt_zero, false_and, exists_false, or_false]
  | succ m ih =>
    let st1 := (st.addNode (.negTag .app) 0).1; have hih := ih st1; rcases hih with ⟨hp, henv, hnid, horig, hnds, hws⟩
    have hst1_nid : st1.nextId = st.nextId + 1 := rfl; have hst1_orig : st1.nextOrigin = st.nextOrigin := rfl
    have hstep : compileOpRec (utChurchBody (m + 2)) st = (.port (.node st.nextId .p2), (1, .node st.nextId .p0, 0) :: (compileOpRec (utChurchBody (m + 1)) st1).2.1,
         (compileOpRec (utChurchBody (m + 1)) st1).2.2.addWire (.node (st.nextId + 1) .p2) (.node st.nextId .p1) PosHomeo.id) := by
      have hvar : compileOpRec (.var 1) st1 = (.var 1, [], st1) := rfl; have hst1eq : (st.addNode (.negTag .app) 0).1 = st1 := rfl; have haid : (st.addNode (.negTag .app) 0).2 = st.nextId := rfl
      conv => lhs; unfold utChurchBody compileOpRec
      dsimp only; rw [hst1eq, haid, hvar]; dsimp only; rw [hp, hst1_nid]; rfl
    rw [hstep, henv]
    refine ⟨rfl, ?_, by rw [OpCompileState.addWire, hnid, hst1_nid]; omega,
            by rw [OpCompileState.addWire, horig, hst1_orig], fun nd => ?_, fun e => ?_⟩
    · simp only [churchFEnv, List.cons_append, hst1_nid]; rw [show st.nextId + 1 + m = st.nextId + (m + 1) by omega]
    · simp only [OpCompileState.addWire]; rw [hnds]; simp only [st1, OpCompileState.addNode, List.mem_cons]
      constructor
      · rintro ((rfl | h) | ⟨j, hj, rfl⟩)
        · exact Or.inr ⟨0, by omega, by simp⟩
        · exact Or.inl h
        · exact Or.inr ⟨j + 1, by omega, by rw [show st.nextId + 1 + j = st.nextId + (j + 1) by omega]⟩
      · rintro (h | ⟨j, hj, rfl⟩)
        · exact Or.inl (Or.inr h)
        · cases j with
          | zero => exact Or.inl (Or.inl (by simp))
          | succ j' => exact Or.inr ⟨j', by omega, by rw [show st.nextId + 1 + j' = st.nextId + (j' + 1) by omega]⟩
    · simp only [OpCompileState.addWire, List.mem_cons]; rw [hws]; simp only [st1, OpCompileState.addNode]
      constructor
      · rintro (rfl | h | ⟨j, hj, rfl⟩)
        · exact Or.inr ⟨0, by omega, by simp⟩
        · exact Or.inl h
        · exact Or.inr ⟨j + 1, by omega, by rw [show st.nextId + 1 + j = st.nextId + (j + 1) by omega]⟩
      · rintro (h | ⟨j, hj, rfl⟩)
        · exact Or.inr (Or.inl h)
        · cases j with
          | zero => exact Or.inl (by simp)
          | succ j' => exact Or.inr (Or.inr ⟨j', by omega, by rw [show st.nextId + 1 + j' = st.nextId + (j' + 1) by omega]⟩)
private theorem wireVarUsesOp_churchFUses (k : Nat) (srcEp : PortEndpoint) (a0 : Nat) (st : OpCompileState) (hOrig : 1 ≤ st.nextOrigin) :
    let st' := wireVarUsesOp srcEp (churchFUses a0 k) st; let f0 := st.nextId
    st'.nextId = f0 + k ∧ st'.nextOrigin = st.nextOrigin + k ∧ (∀ nd, nd ∈ st'.nodes ↔ nd ∈ st.nodes ∨ ∃ j < k, nd = ⟨f0 + j, .negTag .dupNeg, st.nextOrigin + j, PosHomeo.id, 0, []⟩) ∧ (∀ e, e ∈ st'.wires ↔ e ∈ st.wires ∨ e = ⟨srcEp, fanChainTarget f0 a0 k, fanChainWeight k⟩ ∨ (∃ j < k, e = ⟨.node (f0 + j) .p1, .node (a0 + j) .p0, iterateHomeo genx 1⟩) ∨
      (∃ j < k, e = ⟨.node (f0 + j) .p2, fanChainTarget (f0 + j + 1) (a0 + j + 1) (k - 1 - j), fanChainWeight (k - 1 - j)⟩)) := by
  induction k generalizing srcEp a0 st with
  | zero =>
    refine ⟨rfl, rfl, fun _ => ?_, fun _ => ?_⟩
    · simp only [churchFUses, wireVarUsesOp, OpCompileState.addWire, Nat.not_lt_zero, false_and, exists_false, or_false]
    · simp only [churchFUses, wireVarUsesOp, OpCompileState.addWire, List.mem_cons, Nat.not_lt_zero, false_and, exists_false, or_false, fanChainTarget, fanChainWeight]; exact or_comm
  | succ m ih =>
    have hcons : churchFUses a0 (m + 1) = (.node a0 .p0, 1) :: churchFUses (a0 + 1) m := rfl; have hne : churchFUses (a0 + 1) m ≠ [] := (by cases m <;> simp [churchFUses]); let st3 := ((st.addNode (.negTag .dupNeg) st.nextOrigin).1.addWire srcEp (.node st.nextId .p0) PosHomeo.id).addWire
      (.node st.nextId .p1) (.node a0 .p0) (iterateHomeo genx 1)
    have hstep : wireVarUsesOp srcEp (churchFUses a0 (m + 1)) st =
        wireVarUsesOp (.node st.nextId .p2) (churchFUses (a0 + 1) m) st3 := by
      rw [hcons]
      cases hm : churchFUses (a0 + 1) m with
      | nil => exact False.elim (hne hm)
      | cons hd tl =>
        conv => lhs; unfold wireVarUsesOp
        rfl
    have hst3_nid : st3.nextId = st.nextId + 1 := rfl; have hst3_orig : st3.nextOrigin = st.nextOrigin + 1 := (by simp only [st3, OpCompileState.addWire, OpCompileState.addNode, show st.nextOrigin ≠ 0 by omega, ↓reduceIte]; omega); have hih := ih (.node st.nextId .p2) (a0 + 1) st3 (by omega); rcases hih with ⟨hnid, horig, hnds, hws⟩
    rw [hstep]; refine ⟨by rw [hnid, hst3_nid]; omega, by rw [horig, hst3_orig]; omega, fun nd => ?_, fun e => ?_⟩
    · rw [hnds, hst3_orig]; simp only [st3, OpCompileState.addWire, OpCompileState.addNode, List.mem_cons]
      constructor
      · rintro ((rfl | h) | ⟨j, hj, rfl⟩)
        · exact Or.inr ⟨0, by omega, by simp⟩
        · exact Or.inl h
        · exact Or.inr ⟨j + 1, by omega, by rw [show st.nextId + 1 + j = st.nextId + (j + 1) by omega,
            show st.nextOrigin + 1 + j = st.nextOrigin + (j + 1) by omega]⟩
      · rintro (h | ⟨j, hj, rfl⟩)
        · exact Or.inl (Or.inr h)
        · cases j with
          | zero => exact Or.inl (Or.inl (by simp))
          | succ j' => exact Or.inr ⟨j', by omega, by rw [show st.nextId + 1 + j' = st.nextId + (j' + 1) by omega,
              show st.nextOrigin + 1 + j' = st.nextOrigin + (j' + 1) by omega]⟩
    · rw [hws]; simp only [st3, OpCompileState.addWire, OpCompileState.addNode, List.mem_cons, fanChainTarget, fanChainWeight]
      constructor
      · rintro ((rfl | rfl | h) | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, by simp⟩))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr ⟨0, by omega, by simp⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨j + 1, by omega, by rw [show st.nextId + 1 + j = st.nextId + (j + 1) by omega,
            show a0 + 1 + j = a0 + (j + 1) by omega]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨j + 1, by omega, by
            rw [show st.nextId + 1 + j = st.nextId + (j + 1) by omega,
                show a0 + 1 + j = a0 + (j + 1) by omega,
                show m + 1 - 1 - (j + 1) = m - 1 - j by omega]⟩))
      · rintro (h | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · cases j with
          | zero => exact Or.inl (Or.inl (by simp))
          | succ j' => exact Or.inr (Or.inr (Or.inl ⟨j', by omega, by rw [show st.nextId + 1 + j' = st.nextId + (j' + 1) by omega,
              show a0 + 1 + j' = a0 + (j' + 1) by omega]⟩))
        · cases j with
          | zero => exact Or.inr (Or.inl (by simp))
          | succ j' => exact Or.inr (Or.inr (Or.inr ⟨j', by omega, by
              rw [show st.nextId + 1 + j' = st.nextId + (j' + 1) by omega,
                  show a0 + 1 + j' = a0 + (j' + 1) by omega,
                  show m + 1 - 1 - (j' + 1) = m - 1 - j' by omega]⟩))
private theorem runOpSched_append_pair {net net1 netF : OpNet} {s1 s2 : List (Nat × Nat)} {pns1 pns2 : List (Option PNKind)} (h1 : runOpSched (fun _ => nativeBetaBridge) net s1 = (net1, pns1)) (h2 : runOpSched (fun _ => nativeBetaBridge) net1 s2 = (netF, pns2)) : runOpSched (fun _ => nativeBetaBridge) net (s1 ++ s2) = (netF, pns1 ++ pns2) := by rw [runOpSched_append, h1]; dsimp only; rw [h2]
private theorem validNBH1LoopTrace_append_pair {net net1 : OpNet} {s1 s2 : List (Nat × Nat)} {pns1 : List (Option PNKind)} (h1 : runOpSched (fun _ => nativeBetaBridge) net s1 = (net1, pns1)) (ht1 : ValidNBH1LoopTrace net s1) (ht2 : ValidNBH1LoopTrace net1 s2) : ValidNBH1LoopTrace net (s1 ++ s2) := validNBH1LoopTrace_append ht1 (by rw [h1]; exact ht2)
private theorem pointwiseEq_refl (w : PosHomeo) : PointwiseEq w w := fun _ => rfl
private theorem pointwiseEq_symm {u v : PosHomeo} (h : PointwiseEq u v) : PointwiseEq v u := fun t => (h t).symm
private theorem pointwiseEq_trans {u v w : PosHomeo} (h1 : PointwiseEq u v) (h2 : PointwiseEq v w) : PointwiseEq u w := fun t => (h1 t).trans (h2 t)
private theorem pointwiseEq_comp_congr {u1 u2 v1 v2 : PosHomeo} (hu : PointwiseEq u1 u2) (hv : PointwiseEq v1 v2) : PointwiseEq (PosHomeo.comp u1 v1) (PosHomeo.comp u2 v2) := fun t => by change v1.fwd (u1.fwd t) = v2.fwd (u2.fwd t); rw [hu t, hv (u2.fwd t)]
private theorem pointwiseEq_comp_id_r (w : PosHomeo) : PointwiseEq (PosHomeo.comp w PosHomeo.id) w := fun _ => rfl
private def betaDChainNextDst (outDst : PortEndpoint) : List (Nat × Nat) → PortEndpoint
  | [] => outDst
  | (dNext, _) :: _ => .node dNext .p0
private def BetaDChain (net : OpNet) (inSrc outDst : PortEndpoint) (P_in P_out : PosHomeo) : List (Nat × Nat) → Prop
  | [] => ∃ wEnd : PosHomeo, ⟨inSrc, outDst, wEnd⟩ ∈ net.wires ∧ PointwiseEq (PosHomeo.comp P_in wEnd) P_out
  | (dId, aId) :: rest => dId ≠ aId ∧ (∃ uD ∈ net.nodes, uD.id = dId ∧ uD.tag = .negTag .dupNeg ∧ ∃ uA ∈ net.nodes, uA.id = aId ∧ uA.tag = .negTag .app ∧ ∃ eIn u1 u2 : PosHomeo, ⟨inSrc, .node dId .p0, eIn⟩ ∈ net.wires ∧ ⟨.node dId .p1, .node aId .p0, u1⟩ ∈ net.wires ∧ ⟨.node dId .p2, .node aId .p1, u2⟩ ∈ net.wires ∧ PointwiseEq u1 u2 ∧ (PosHomeo.comp P_in eIn).bwd uD.fanPt ≤ PosRat.one ∧ (∀ sl, inSrc ≠ .node dId sl ∧ inSrc ≠ .node aId sl ∧ outDst ≠ .node dId sl ∧ outDst ≠ .node aId sl) ∧ (∀ x ∈ rest, dId ≠ x.1 ∧ dId ≠ x.2 ∧ aId ≠ x.1 ∧ aId ≠ x.2) ∧ BetaDChain net (.node aId .p2) outDst (PosHomeo.comp (PosHomeo.comp P_in eIn) u1) P_out rest)
private def BetaDChainRaw (net : OpNet) (inSrc outDst : PortEndpoint) : List (Nat × Nat) → Prop
  | [] => ∃ wEnd : PosHomeo, ⟨inSrc, outDst, wEnd⟩ ∈ net.wires
  | (dId, aId) :: rest => dId ≠ aId ∧ (∃ uD ∈ net.nodes, uD.id = dId ∧ uD.tag = .negTag .dupNeg ∧ ∃ uA ∈ net.nodes, uA.id = aId ∧ uA.tag = .negTag .app ∧ ∃ eIn u1 u2 : PosHomeo, ⟨inSrc, .node dId .p0, eIn⟩ ∈ net.wires ∧ ⟨.node dId .p1, .node aId .p0, u1⟩ ∈ net.wires ∧ ⟨.node dId .p2, .node aId .p1, u2⟩ ∈ net.wires ∧ (∀ sl, inSrc ≠ .node dId sl ∧ inSrc ≠ .node aId sl ∧ outDst ≠ .node dId sl ∧ outDst ≠ .node aId sl) ∧ (∀ x ∈ rest, dId ≠ x.1 ∧ dId ≠ x.2 ∧ aId ≠ x.1 ∧ aId ≠ x.2) ∧ BetaDChainRaw net (.node aId .p2) outDst rest)
private theorem betaDChain_headWire {net : OpNet} {inSrc outDst : PortEndpoint} {P_in P_out : PosHomeo} {xs : List (Nat × Nat)} (h : BetaDChain net inSrc outDst P_in P_out xs) : ∃ w : PosHomeo, ⟨inSrc, betaDChainNextDst outDst xs, w⟩ ∈ net.wires := by
  cases xs with
  | nil => rcases h with ⟨w, hw, _⟩; exact ⟨w, hw⟩
  | cons hd rest => rcases hd with ⟨d, a⟩; rcases h with ⟨_, _, _, _, _, _, _, _, _, eIn, _, _, heIn, _⟩; exact ⟨eIn, heIn⟩
private theorem betaDChainRaw_headWire {net : OpNet} {inSrc outDst : PortEndpoint} {xs : List (Nat × Nat)} (h : BetaDChainRaw net inSrc outDst xs) : ∃ w : PosHomeo, ⟨inSrc, betaDChainNextDst outDst xs, w⟩ ∈ net.wires := by
  cases xs with
  | nil => rcases h with ⟨w, hw⟩; exact ⟨w, hw⟩
  | cons hd rest => rcases hd with ⟨d, a⟩; rcases h with ⟨_, _, _, _, _, _, _, _, _, eIn, _, _, heIn, _⟩; exact ⟨eIn, heIn⟩
private theorem betaDChain_lt {net : OpNet} (hW : OpNetFreshWF net) {inSrc outDst : PortEndpoint} {P_in P_out : PosHomeo} {xs : List (Nat × Nat)} (h : BetaDChain net inSrc outDst P_in P_out xs) : ∀ x ∈ xs, x.1 < net.nextId ∧ x.2 < net.nextId := by
  induction xs generalizing inSrc P_in with
  | nil => intro _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨d, a⟩; rcases h with ⟨_, uD, huD, huDid, _, uA, huA, huAid, _, _, _, _, _, _, _, _, _, _, _, hrest⟩; intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
    · exact ⟨huDid ▸ hW.idLt uD huD, huAid ▸ hW.idLt uA huA⟩
    · exact ih hrest x hxr
private theorem betaDChainRaw_lt {net : OpNet} (hW : OpNetFreshWF net) {inSrc outDst : PortEndpoint} {xs : List (Nat × Nat)} (h : BetaDChainRaw net inSrc outDst xs) : ∀ x ∈ xs, x.1 < net.nextId ∧ x.2 < net.nextId := by
  induction xs generalizing inSrc with
  | nil => intro _ hm; cases hm
  | cons hd rest ih =>
    rcases hd with ⟨d, a⟩; rcases h with ⟨_, uD, huD, huDid, _, uA, huA, huAid, _, _, _, _, _, _, _, _, _, hrest⟩; intro x hx; rcases List.mem_cons.mp hx with rfl | hxr
    · exact ⟨huDid ▸ hW.idLt uD huD, huAid ▸ hW.idLt uA huA⟩
    · exact ih hrest x hxr
private theorem betaDChain_remap {net net' : OpNet} {inSrc inSrc' outDst outDst' : PortEndpoint} {P_in P_in' P_out : PosHomeo} {xs : List (Nat × Nat)} (hCh : BetaDChain net inSrc outDst P_in P_out xs) (hP : PointwiseEq P_in P_in') (hHead : ∀ w, ⟨inSrc, betaDChainNextDst outDst xs, w⟩ ∈ net.wires → ∃ w', ⟨inSrc', betaDChainNextDst outDst' xs, w'⟩ ∈ net'.wires ∧ PointwiseEq w w') (hTail : ∀ lastSrc w, xs ≠ [] → ⟨lastSrc, outDst, w⟩ ∈ net.wires → (∃ x ∈ xs, lastSrc = .node x.2 .p2) → ∃ w', ⟨lastSrc, outDst', w'⟩ ∈ net'.wires ∧ PointwiseEq w w') (hInNe : ∀ x ∈ xs, ∀ sl, inSrc' ≠ .node x.1 sl ∧ inSrc' ≠ .node x.2 sl) (hOutNe : ∀ x ∈ xs, ∀ sl, outDst' ≠ .node x.1 sl ∧ outDst' ≠ .node x.2 sl) (hNd : ∀ x ∈ xs, ∀ nd ∈ net.nodes, (nd.id = x.1 ∨ nd.id = x.2) → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, (∃ x ∈ xs, ∃ sl, e.src = .node x.1 sl ∨ e.src = .node x.2 sl) → (∃ x ∈ xs, ∃ sl, e.dst = .node x.1 sl ∨ e.dst = .node x.2 sl) → e ∈ net'.wires) : BetaDChain net' inSrc' outDst' P_in' P_out xs := by
  induction xs generalizing inSrc inSrc' P_in P_in' with
  | nil => rcases hCh with ⟨wEnd, hwEnd, hPeq⟩; obtain ⟨wEnd', hwEnd', hwEq⟩ := hHead wEnd hwEnd; exact ⟨wEnd', hwEnd', pointwiseEq_trans (pointwiseEq_comp_congr (pointwiseEq_symm hP) (pointwiseEq_symm hwEq)) hPeq⟩
  | cons hd rest ih =>
    rcases hd with ⟨d, a⟩; rcases hCh with ⟨hne, uD, huD, huDid, huDt, uA, huA, huAid, huAt, eIn, u1, u2, heIn, hu1, hu2, hu12, hGuard, _, hDisj, hrest⟩; obtain ⟨eIn', heIn', heEq⟩ := hHead eIn heIn; have hPeEq : PointwiseEq (PosHomeo.comp P_in eIn) (PosHomeo.comp P_in' eIn') := pointwiseEq_comp_congr hP heEq; have hGuard' : (PosHomeo.comp P_in' eIn').bwd uD.fanPt ≤ PosRat.one := by rwa [← pointwiseEq_bwd hPeEq uD.fanPt]
    have hu1' : ⟨.node d .p1, .node a .p0, u1⟩ ∈ net'.wires := hW _ hu1 ⟨(d, a), List.mem_cons_self .., .p1, Or.inl rfl⟩ ⟨(d, a), List.mem_cons_self .., .p0, Or.inr rfl⟩; have hu2' : ⟨.node d .p2, .node a .p1, u2⟩ ∈ net'.wires := hW _ hu2 ⟨(d, a), List.mem_cons_self .., .p2, Or.inl rfl⟩ ⟨(d, a), List.mem_cons_self .., .p1, Or.inr rfl⟩; have hInHd := hInNe (d, a) (List.mem_cons_self ..); have hOutHd := hOutNe (d, a) (List.mem_cons_self ..); refine ⟨hne, uD, hNd (d, a) (List.mem_cons_self ..) uD huD (Or.inl huDid), huDid, huDt, uA, hNd (d, a) (List.mem_cons_self ..) uA huA (Or.inr huAid), huAid, huAt, eIn', u1, u2, heIn', hu1', hu2', hu12, hGuard', fun sl => ⟨(hInHd sl).1, (hInHd sl).2, (hOutHd sl).1, (hOutHd sl).2⟩, hDisj, ?_⟩; refine ih hrest (pointwiseEq_comp_congr hPeEq (pointwiseEq_refl u1)) ?_ (fun lastSrc w hneR hw ⟨x, hx, hls⟩ => hTail lastSrc w (by intro hc; cases hc) hw ⟨x, List.mem_cons_of_mem _ hx, hls⟩) (fun x hx sl => ⟨endpoint_ne_of_id_ne (hDisj x hx).2.2.1, endpoint_ne_of_id_ne (hDisj x hx).2.2.2⟩) (fun x hx => hOutNe x (List.mem_cons_of_mem _ hx)) (fun x hx => hNd x (List.mem_cons_of_mem _ hx)) (fun e he ⟨x, hx, sl1, hs⟩ ⟨y, hy, sl2, hd⟩ => hW e he ⟨x, List.mem_cons_of_mem _ hx, sl1, hs⟩ ⟨y, List.mem_cons_of_mem _ hy, sl2, hd⟩); intro w hw
    cases rest with
    | nil => exact hTail (.node a .p2) w (by intro hc; cases hc) hw ⟨(d, a), List.mem_cons_self .., rfl⟩
    | cons nxt _ => exact ⟨w, hW _ hw ⟨(d, a), List.mem_cons_self .., .p2, Or.inr rfl⟩ ⟨nxt, List.mem_cons_of_mem _ (List.mem_cons_self ..), .p0, Or.inl rfl⟩, pointwiseEq_refl w⟩
private theorem betaDChain_to_raw_remap {net net' : OpNet} {inSrc inSrc' outDst outDst' : PortEndpoint} {P_in P_out : PosHomeo} {xs : List (Nat × Nat)} (hCh : BetaDChain net inSrc outDst P_in P_out xs) (hHead : ∀ w, ⟨inSrc, betaDChainNextDst outDst xs, w⟩ ∈ net.wires → ∃ w', ⟨inSrc', betaDChainNextDst outDst' xs, w'⟩ ∈ net'.wires) (hTail : ∀ lastSrc w, xs ≠ [] → ⟨lastSrc, outDst, w⟩ ∈ net.wires → (∃ x ∈ xs, lastSrc = .node x.2 .p2) → ∃ w', ⟨lastSrc, outDst', w'⟩ ∈ net'.wires) (hInNe : ∀ x ∈ xs, ∀ sl, inSrc' ≠ .node x.1 sl ∧ inSrc' ≠ .node x.2 sl) (hOutNe : ∀ x ∈ xs, ∀ sl, outDst' ≠ .node x.1 sl ∧ outDst' ≠ .node x.2 sl) (hNd : ∀ x ∈ xs, ∀ nd ∈ net.nodes, (nd.id = x.1 ∨ nd.id = x.2) → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, (∃ x ∈ xs, ∃ sl, e.src = .node x.1 sl ∨ e.src = .node x.2 sl) → (∃ x ∈ xs, ∃ sl, e.dst = .node x.1 sl ∨ e.dst = .node x.2 sl) → e ∈ net'.wires) : BetaDChainRaw net' inSrc' outDst' xs := by
  induction xs generalizing inSrc inSrc' P_in with
  | nil => rcases hCh with ⟨w, hw, _⟩; exact hHead w hw
  | cons hd rest ih =>
    rcases hd with ⟨d, a⟩; rcases hCh with ⟨hne, uD, huD, huDid, huDt, uA, huA, huAid, huAt, eIn, u1, u2, heIn, hu1, hu2, _, _, _, hDisj, hrest⟩; obtain ⟨eIn', heIn'⟩ := hHead eIn heIn; have hInHd := hInNe (d, a) (List.mem_cons_self ..); have hOutHd := hOutNe (d, a) (List.mem_cons_self ..); refine ⟨hne, uD, hNd (d, a) (List.mem_cons_self ..) uD huD (Or.inl huDid), huDid, huDt, uA, hNd (d, a) (List.mem_cons_self ..) uA huA (Or.inr huAid), huAid, huAt, eIn', u1, u2, heIn', hW _ hu1 ⟨(d, a), List.mem_cons_self .., .p1, Or.inl rfl⟩ ⟨(d, a), List.mem_cons_self .., .p0, Or.inr rfl⟩, hW _ hu2 ⟨(d, a), List.mem_cons_self .., .p2, Or.inl rfl⟩ ⟨(d, a), List.mem_cons_self .., .p1, Or.inr rfl⟩, fun sl => ⟨(hInHd sl).1, (hInHd sl).2, (hOutHd sl).1, (hOutHd sl).2⟩, hDisj, ?_⟩; refine ih hrest ?_ (fun lastSrc w _ hw ⟨x, hx, hls⟩ => hTail lastSrc w (by intro hc; cases hc) hw ⟨x, List.mem_cons_of_mem _ hx, hls⟩) (fun x hx sl => ⟨endpoint_ne_of_id_ne (hDisj x hx).2.2.1, endpoint_ne_of_id_ne (hDisj x hx).2.2.2⟩) (fun x hx => hOutNe x (List.mem_cons_of_mem _ hx)) (fun x hx => hNd x (List.mem_cons_of_mem _ hx)) (fun e he ⟨x, hx, sl1, hs⟩ ⟨y, hy, sl2, hd⟩ => hW e he ⟨x, List.mem_cons_of_mem _ hx, sl1, hs⟩ ⟨y, List.mem_cons_of_mem _ hy, sl2, hd⟩); intro w hw
    cases rest with
    | nil => exact hTail (.node a .p2) w (by intro hc; cases hc) hw ⟨(d, a), List.mem_cons_self .., rfl⟩
    | cons nxt _ => exact ⟨w, hW _ hw ⟨(d, a), List.mem_cons_self .., .p2, Or.inr rfl⟩ ⟨nxt, List.mem_cons_of_mem _ (List.mem_cons_self ..), .p0, Or.inl rfl⟩⟩
private theorem betaDChainRaw_preserve {net net' : OpNet} {inSrc inSrc' outDst : PortEndpoint} {xs : List (Nat × Nat)} (hCh : BetaDChainRaw net inSrc outDst xs) (hHead : ∀ w, ⟨inSrc, betaDChainNextDst outDst xs, w⟩ ∈ net.wires → ∃ w', ⟨inSrc', betaDChainNextDst outDst xs, w'⟩ ∈ net'.wires) (hInNe : ∀ x ∈ xs, ∀ sl, inSrc' ≠ .node x.1 sl ∧ inSrc' ≠ .node x.2 sl) (hNd : ∀ x ∈ xs, ∀ nd ∈ net.nodes, (nd.id = x.1 ∨ nd.id = x.2) → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, (∃ x ∈ xs, ∃ sl, e.src = .node x.1 sl ∨ e.src = .node x.2 sl) → (e.dst = outDst ∨ ∃ x ∈ xs, ∃ sl, e.dst = .node x.1 sl ∨ e.dst = .node x.2 sl) → e ∈ net'.wires) : BetaDChainRaw net' inSrc' outDst xs := by
  induction xs generalizing inSrc inSrc' with
  | nil => rcases hCh with ⟨w, hw⟩; exact hHead w hw
  | cons hd rest ih =>
    rcases hd with ⟨d, a⟩; rcases hCh with ⟨hne, uD, huD, huDid, huDt, uA, huA, huAid, huAt, eIn, u1, u2, heIn, hu1, hu2, hneIO, hDisj, hrest⟩; obtain ⟨eIn', heIn'⟩ := hHead eIn heIn; have hInHd := hInNe (d, a) (List.mem_cons_self ..); refine ⟨hne, uD, hNd (d, a) (List.mem_cons_self ..) uD huD (Or.inl huDid), huDid, huDt, uA, hNd (d, a) (List.mem_cons_self ..) uA huA (Or.inr huAid), huAid, huAt, eIn', u1, u2, heIn', hW _ hu1 ⟨(d, a), List.mem_cons_self .., .p1, Or.inl rfl⟩ (Or.inr ⟨(d, a), List.mem_cons_self .., .p0, Or.inr rfl⟩), hW _ hu2 ⟨(d, a), List.mem_cons_self .., .p2, Or.inl rfl⟩ (Or.inr ⟨(d, a), List.mem_cons_self .., .p1, Or.inr rfl⟩), fun sl => ⟨(hInHd sl).1, (hInHd sl).2, (hneIO sl).2.2.1, (hneIO sl).2.2.2⟩, hDisj, ?_⟩; refine ih hrest ?_ (fun x hx sl => ⟨endpoint_ne_of_id_ne (hDisj x hx).2.2.1, endpoint_ne_of_id_ne (hDisj x hx).2.2.2⟩) (fun x hx => hNd x (List.mem_cons_of_mem _ hx)) (fun e he ⟨x, hx, sl1, hs⟩ hd => hW e he ⟨x, List.mem_cons_of_mem _ hx, sl1, hs⟩ (hd.imp id (fun ⟨y, hy, sl2, hdy⟩ => ⟨y, List.mem_cons_of_mem _ hy, sl2, hdy⟩))); intro w hw
    cases rest with
    | nil => exact ⟨w, hW _ hw ⟨(d, a), List.mem_cons_self .., .p2, Or.inr rfl⟩ (Or.inl rfl)⟩
    | cons nxt _ => exact ⟨w, hW _ hw ⟨(d, a), List.mem_cons_self .., .p2, Or.inr rfl⟩ (Or.inr ⟨nxt, List.mem_cons_of_mem _ (List.mem_cons_self ..), .p0, Or.inl rfl⟩)⟩
private structure CleanLamBetaDChain (net : OpNet) (lamId : Nat) (dst : PortEndpoint) (xs : List (Nat × Nat)) : Prop where
  hasLam : ∃ uL ∈ net.nodes, uL.id = lamId ∧ uL.tag = .posTag .lam
  hasW0  : ∃ w0 : PosHomeo, ⟨.node lamId .p0, dst, w0⟩ ∈ net.wires
  notIn  : ∀ x ∈ xs, lamId ≠ x.1 ∧ lamId ≠ x.2
  chain  : BetaDChain net (.node lamId .p1) (.node lamId .p2) PosHomeo.id PosHomeo.id xs
private theorem cleanLamBetaDChain_preserve {net net' : OpNet} {lamId : Nat} {dst : PortEndpoint} {xs : List (Nat × Nat)} (hL : CleanLamBetaDChain net lamId dst xs) (hNd : ∀ nd ∈ net.nodes, (nd.id = lamId ∨ ∃ x ∈ xs, nd.id = x.1 ∨ nd.id = x.2) → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, (∃ sl, e.src = .node lamId sl ∨ ∃ x ∈ xs, e.src = .node x.1 sl ∨ e.src = .node x.2 sl) → (e.dst = dst ∨ ∃ sl, e.dst = .node lamId sl ∨ ∃ x ∈ xs, e.dst = .node x.1 sl ∨ e.dst = .node x.2 sl) → e ∈ net'.wires) : CleanLamBetaDChain net' lamId dst xs := by
  obtain ⟨uL, huL, huLid, huLt⟩ := hL.hasLam; obtain ⟨w0, hw0⟩ := hL.hasW0; refine ⟨⟨uL, hNd uL huL (Or.inl huLid), huLid, huLt⟩, ⟨w0, hW _ hw0 ⟨.p0, Or.inl rfl⟩ (Or.inl rfl)⟩, hL.notIn, ?_⟩; refine betaDChain_remap hL.chain (pointwiseEq_refl _)
    (fun w hw => ⟨w, hW _ hw ⟨.p1, Or.inl rfl⟩ (by
      cases xs with
      | nil => exact Or.inr ⟨.p2, Or.inl rfl⟩
      | cons hd _ => exact Or.inr ⟨.p0, Or.inr ⟨hd, List.mem_cons_self .., Or.inl rfl⟩⟩), pointwiseEq_refl w⟩)
    (fun lastSrc w _ hw ⟨x, hx, hls⟩ => ⟨w, hW _ hw ⟨.p2, Or.inr ⟨x, hx, Or.inr hls⟩⟩ (Or.inr ⟨.p2, Or.inl rfl⟩), pointwiseEq_refl w⟩)
    (fun x hx sl => ⟨endpoint_ne_of_id_ne (hL.notIn x hx).1, endpoint_ne_of_id_ne (hL.notIn x hx).2⟩)
    (fun x hx sl => ⟨endpoint_ne_of_id_ne (hL.notIn x hx).1, endpoint_ne_of_id_ne (hL.notIn x hx).2⟩)
    (fun x hx nd hnd h => hNd nd hnd (Or.inr ⟨x, hx, h⟩))
    (fun e he ⟨x, hx, sl1, hs⟩ ⟨y, hy, sl2, hd⟩ => hW e he ⟨sl1, Or.inr ⟨x, hx, hs⟩⟩ (Or.inr ⟨sl2, Or.inr ⟨y, hy, hd⟩⟩))
private theorem macro_pushFP_through_betaD_step3 {net : OpNet} (hC : CleanOpState net) {fP dId aId lid : Nat} {s0 s1 nextDst dstL : PortEndpoint} {wF : PosHomeo} {uFP uD uA : OpNode} {P_in eIn u1 u2 ws0 ws1 wOut : PosHomeo} {p : PosRat} (hLoop : CleanLoopGadget net lid dstL) (huFPm : uFP ∈ net.nodes) (huFPid : uFP.id = fP) (huFPt : uFP.tag = .posTag .dupPos) (huFPpt : uFP.fanPt = P_in.fwd p) (hpGt1 : PosRat.one < p) (huDm : uD ∈ net.nodes) (huDid : uD.id = dId) (huDt : uD.tag = .negTag .dupNeg) (huAm : uA ∈ net.nodes) (huAid : uA.id = aId) (huAt : uA.tag = .negTag .app) (hdNeA : dId ≠ aId) (_hfPNeD : fP ≠ dId) (hfPNeA : fP ≠ aId) (hlidNe : lid ≠ fP ∧ lid ≠ dId ∧ lid ≠ aId) (heIn : ⟨.node fP .p0, .node dId .p0, eIn⟩ ∈ net.wires) (hws0 : ⟨s0, .node fP .p1, ws0⟩ ∈ net.wires) (hws0id : PointwiseEq ws0 PosHomeo.id) (hws1 : ⟨s1, .node fP .p2, ws1⟩ ∈ net.wires) (hws1id : PointwiseEq ws1 PosHomeo.id) (hu1 : ⟨.node dId .p1, .node aId .p0, u1⟩ ∈ net.wires) (hu2 : ⟨.node dId .p2, .node aId .p1, u2⟩ ∈ net.wires) (hu12 : PointwiseEq u1 u2) (hwOut : ⟨.node aId .p2, nextDst, wOut⟩ ∈ net.wires) (hGuard : (PosHomeo.comp P_in eIn).bwd uD.fanPt ≤ PosRat.one) (hs0Ne : ∀ id ∈ [fP, dId, aId], ∀ sl, s0 ≠ .node id sl) (hs1Ne : ∀ id ∈ [fP, dId, aId], ∀ sl, s1 ≠ .node id sl) (hnextNe : ∀ id ∈ [fP, dId, aId], ∀ sl, nextDst ≠ .node id sl) (hdstLNe : ∀ id ∈ [fP, dId, aId], ∀ sl, dstL ≠ .node id sl) :
    let N := net.nextId; let cn0 := N; let cn1 := N + 1; let a0 := N + 4; let a1 := N + 5; let faP := N + 7; let sched : List (Nat × Nat) := [(fP, dId), (N + 2, aId), (N + 3, N + 6)]
    ∃ (net' : OpNet) (uCN0 uCN1 uFaP : OpNode) (eIn0 eIn1 u1' u2' : PosHomeo), runOpSched (fun _ => nativeBetaBridge) net sched = (net', [some .comm, none, some .ann]) ∧ CleanOpState net' ∧ net'.nextId = N + 8 ∧ ValidNBH1LoopTrace net sched ∧ uCN0 ∈ net'.nodes ∧ uCN0.id = cn0 ∧ uCN0.tag = .negTag .dupNeg ∧ uCN0.fanPt = eIn.bwd uD.fanPt ∧ uCN1 ∈ net'.nodes ∧ uCN1.id = cn1 ∧ uCN1.tag = .negTag .dupNeg ∧ uCN1.fanPt = eIn.bwd uD.fanPt ∧ (⟨a0, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net'.nodes ∧ (⟨a1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net'.nodes ∧ uFaP ∈ net'.nodes ∧ uFaP.id = faP ∧ uFaP.tag = .posTag .dupPos ∧ uFaP.fanPt = (PosHomeo.comp (PosHomeo.comp P_in eIn) u1).fwd p ∧ ⟨s0, .node cn0 .p0, eIn0⟩ ∈ net'.wires ∧ PointwiseEq eIn0 PosHomeo.id ∧ ⟨s1, .node cn1 .p0, eIn1⟩ ∈ net'.wires ∧ PointwiseEq eIn1 PosHomeo.id ∧ ⟨.node cn0 .p1, .node a0 .p0, u1'⟩ ∈ net'.wires ∧ ⟨.node cn0 .p2, .node a0 .p1, u2'⟩ ∈ net'.wires ∧ ⟨.node cn1 .p1, .node a1 .p0, u1'⟩ ∈ net'.wires ∧ ⟨.node cn1 .p2, .node a1 .p1, u2'⟩ ∈ net'.wires ∧ PointwiseEq u1' (PosHomeo.comp eIn u1) ∧ PointwiseEq u2' (PosHomeo.comp eIn u1) ∧ ⟨.node a0 .p2, .node faP .p1, PosHomeo.id⟩ ∈ net'.wires ∧ ⟨.node a1 .p2, .node faP .p2, PosHomeo.id⟩ ∈ net'.wires ∧ ⟨.node faP .p0, nextDst, PosHomeo.comp PosHomeo.id wOut⟩ ∈ net'.wires ∧ CleanLoopGadget net' lid dstL ∧ (∀ nd ∈ net.nodes, nd.id ≠ fP → nd.id ≠ dId → nd.id ≠ aId → nd ∈ net'.nodes) ∧ (∀ e ∈ net.wires, (∀ id ∈ [fP, dId, aId], ∀ sl, e.src ≠ .node id sl ∧ e.dst ≠ .node id sl) →
        e ∈ net'.wires) := by
  let _ := wF; obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop.hasL; obtain ⟨wLp0, hwLp0m⟩ := hLoop.hasW0; obtain ⟨wLpL, hwLpLm, hwLpLok⟩ := hLoop.hasWL; have hltA : aId < net.nextId := huAid ▸ hC.wf.idLt uA huAm; have hltLp : lid < net.nextId := huLpid ▸ hC.wf.idLt uLp huLpm; let N := net.nextId
  have hCommNe : eIn.fwd uFP.fanPt ≠ uD.fanPt := by
    intro h; have h1 : (PosHomeo.comp P_in eIn).fwd p = uD.fanPt := by change eIn.fwd (P_in.fwd p) = uD.fanPt; rwa [← huFPpt]
    have h2 := congrArg (PosHomeo.comp P_in eIn).bwd h1; rw [(PosHomeo.comp P_in eIn).bwd_fwd] at h2; exact PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le hpGt1 (h2 ▸ hGuard))
  have hS1 := step_dupComm_clean hC fP dId uFP uD ⟨.node fP .p0, .node dId .p0, eIn⟩
    huFPm huDm heIn huFPid huDid huFPt huDt rfl rfl hCommNe
    hws0 hws1 hu1 hu2
    ⟨hs0Ne fP (by simp) .p1, hs0Ne fP (by simp) .p2, hs0Ne dId (by simp) .p1, hs0Ne dId (by simp) .p2⟩
    ⟨hs1Ne fP (by simp) .p1, hs1Ne fP (by simp) .p2, hs1Ne dId (by simp) .p1, hs1Ne dId (by simp) .p2⟩
    (ep4_s hfPNeA.symm hdNeA.symm)
    (ep4_s hfPNeA.symm hdNeA.symm)
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hcn0m1, hcn1m1, hcp0m1, hcp1m1, hnd1, hs0cn0_1, hs1cn1_1, hcp0a_1, hcp1a_1, hcn0cp0_1, hcn0cp1_1, hcn1cp0_1, hcn1cp1_1, hkeep1⟩; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net fP dId).1 = net1 at *
  have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpLm hwLpLok) fP dId := by
    refine ValidNBH1StepLoop.dupComm uFP uD _ hfu1 hfv1 hfm1 huFPt huDt hCommNe (Or.inr ?_) (Or.inr ?_) (Or.inr ?_) (Or.inr ?_) <;>
      simp [singleLoopCert, hlidNe.1.symm, hlidNe.2.1.symm]
  have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node fP sl ∧ e.dst ≠ .node fP sl ∧ e.src ≠ .node dId sl ∧ e.dst ≠ .node dId sl) → e ∈ net1.wires := fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have huAm1 := hnd1 uA huAm (huAid ▸ hfPNeA.symm) (huAid ▸ hdNeA.symm); have huLpm1 := hnd1 uLp huLpm (huLpid ▸ hlidNe.1) (huLpid ▸ hlidNe.2.1)
  have hwOut1 := hkeep1_ex _ hwOut (fun sl => ⟨endpoint_ne_of_id_ne hfPNeA.symm, hnextNe fP (by simp) sl,
    endpoint_ne_of_id_ne hdNeA.symm, hnextNe dId (by simp) sl⟩)
  have hwLpLm1 := hkeep1_ex _ hwLpLm (ep4_w hlidNe.1 hlidNe.1 hlidNe.2.1 hlidNe.2.1)
  have hwLp0m1 := hkeep1_ex _ hwLp0m (fun sl => ⟨endpoint_ne_of_id_ne hlidNe.1, hdstLNe fP (by simp) sl,
    endpoint_ne_of_id_ne hlidNe.2.1, hdstLNe dId (by simp) sl⟩)
  let wA1 := PosHomeo.comp PosHomeo.id u1; let uCP0 : OpNode := ⟨N + 2, .posTag .dupPos, uFP.origin, PosHomeo.comp uFP.fanWire eIn, uFP.baseJ, FanStep.dupCommP eIn :: uFP.tower⟩; let uCP1 : OpNode := ⟨N + 3, .posTag .dupPos, uFP.origin, PosHomeo.comp uFP.fanWire eIn, uFP.baseJ, FanStep.dupCommP eIn :: uFP.tower⟩; have hS2 := step_dupApp_clean hC1 (N + 2) aId uCP0 uA ⟨.node (N + 2) .p0, .node aId .p0, wA1⟩
    hcp0m1 huAm1 hcp0a_1 rfl huAid rfl huAt rfl rfl
    hcn0cp0_1 hcn1cp0_1 hcp1a_1 hwOut1
    (ep4_s (nat_ne_self_add rfl) (ne_self_lt hltA))
    (ep4_s (nat_ne_add rfl) (ne_add_lt hltA 1))
    (ep4_s (nat_ne_add rfl) (ne_add_lt hltA 3))
    ⟨nat_wireDst_ne_add hC.wf hwOut 2 .p1, nat_wireDst_ne_add hC.wf hwOut 2 .p2, hnextNe aId (by simp) .p1, hnextNe aId (by simp) .p2⟩
  rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, ha0m2, ha1m2, hfaNm2, hfaPm2, hnd2, hcn0a0_2, hcn1a1_2, hcp1faN_2, hfaPnext_2, hfaNa0_2, hfaNa1_2, ha0faP_2, ha1faP_2, hkeep2⟩; generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 (N + 2) aId).1 = net2 at *; rw [hnid1] at hnid2 ha0m2 ha1m2 hfaNm2 hfaPm2 hcn0a0_2 hcn1a1_2 hcp1faN_2 hfaPnext_2 hfaNa0_2 hfaNa1_2 ha0faP_2 ha1faP_2; simp only [Nat.add_assoc] at hnid2 ha0m2 ha1m2 hfaNm2 hfaPm2 hcn0a0_2 hcn1a1_2 hcp1faN_2 hfaPnext_2 hfaNa0_2 hfaNa1_2 ha0faP_2 ha1faP_2
  have hV2 : ValidNBH1StepLoop net1 (singleLoopCert hC1 hwLpLm1 hwLpLok) (N + 2) aId := by
    refine ValidNBH1StepLoop.dupApp _ uA _ hfu2 hfv2 hfm2 rfl huAt (Or.inr ?_) (Or.inr ?_) <;>
      simp only [singleLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, eq_false (ne_add_lt hltLp 2), ↓reduceIte]
  have hkeep2_ex : ∀ e ∈ net1.wires, (∀ sl, e.src ≠ .node (N + 2) sl ∧ e.dst ≠ .node (N + 2) sl ∧ e.src ≠ .node aId sl ∧ e.dst ≠ .node aId sl) → e ∈ net2.wires := fun e he h => hkeep2 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hcn0m2 := hnd2 _ hcn0m1 (nat_ne_self_add rfl) (ne_self_lt hltA); have hcn1m2 := hnd2 _ hcn1m1 (nat_ne_add rfl) (ne_add_lt hltA 1); have hcp1m2 := hnd2 _ hcp1m1 (nat_ne_add rfl) (ne_add_lt hltA 3); have huLpm2 := hnd2 _ huLpm1 (huLpid ▸ ne_lt_add hltLp 2) (huLpid ▸ hlidNe.2.2)
  have hs0cn0_2 := hkeep2_ex _ hs0cn0_1 (fun sl => ⟨nat_wireLt_src_ne_add (hC.wf.wireLt _ hws0) 2 sl, endpoint_ne_of_id_ne (nat_ne_self_add rfl),
    hs0Ne aId (by simp) sl, endpoint_ne_of_id_ne (ne_self_lt hltA)⟩)
  have hs1cn1_2 := hkeep2_ex _ hs1cn1_1 (fun sl => ⟨nat_wireLt_src_ne_add (hC.wf.wireLt _ hws1) 2 sl, endpoint_ne_of_id_ne (nat_ne_add rfl),
    hs1Ne aId (by simp) sl, endpoint_ne_of_id_ne (ne_add_lt hltA 1)⟩)
  have hcn0cp1_2 := hkeep2_ex _ hcn0cp1_1 (ep4_w (nat_ne_self_add rfl) (nat_ne_add rfl) (ne_self_lt hltA) (ne_add_lt hltA 3)); have hcn1cp1_2 := hkeep2_ex _ hcn1cp1_1 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (ne_add_lt hltA 1) (ne_add_lt hltA 3)); have hwLpLm2 := hkeep2_ex _ hwLpLm1 (ep4_w (ne_lt_add hltLp 2) (ne_lt_add hltLp 2) hlidNe.2.2 hlidNe.2.2)
  have hwLp0m2 := hkeep2_ex _ hwLp0m1 (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_add hltLp 2), nat_wireDst_ne_add hC.wf hwLp0m 2 sl,
    endpoint_ne_of_id_ne hlidNe.2.2, hdstLNe aId (by simp) sl⟩)
  let wAnn : PosHomeo := PosHomeo.comp (PosHomeo.comp PosHomeo.id u2) PosHomeo.id; let uFaN : OpNode := ⟨N + 6, .negTag .dupNeg, uFP.origin, PosHomeo.comp (PosHomeo.comp uFP.fanWire eIn) wA1, uFP.baseJ, FanStep.dupCommP wA1 :: FanStep.dupCommP eIn :: uFP.tower⟩; let uFaP : OpNode := ⟨N + 7, .posTag .dupPos, uFP.origin, PosHomeo.comp (PosHomeo.comp uFP.fanWire eIn) wA1, uFP.baseJ, FanStep.dupCommP wA1 :: FanStep.dupCommP eIn :: uFP.tower⟩; have hAnn : wAnn.fwd uCP1.fanPt = uFaN.fanPt := (by change u2.fwd (eIn.fwd uFP.fanPt) = u1.fwd (eIn.fwd uFP.fanPt); exact (hu12 (eIn.fwd uFP.fanPt)).symm); have hS3 := step_dupAnn_clean hC2 (N + 3) (N + 6) uCP1 uFaN ⟨.node (N + 3) .p0, .node (N + 6) .p0, wAnn⟩
    hcp1m2 hfaNm2 hcp1faN_2 rfl rfl rfl rfl rfl rfl hAnn
    hcn0cp1_2 hcn1cp1_2 hfaNa0_2 hfaNa1_2
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
  rcases hS3 with ⟨hfu3, hfv3, hfm3, hpn3, hC3, hnid3, hnd3, hcn0a0p1_3, hcn1a1p1_3, hkeep3⟩; generalize hnet3 : (stepOpNet (fun _ => nativeBetaBridge) net2 (N + 3) (N + 6)).1 = net3 at *; rw [hnid2] at hnid3
  have hV3 : ValidNBH1StepLoop net2 (singleLoopCert hC2 hwLpLm2 hwLpLok) (N + 3) (N + 6) := by
    refine ValidNBH1StepLoop.dupAnn _ _ _ hfu3 hfv3 hfm3 rfl rfl hAnn (Or.inr ⟨?_, ?_⟩) (Or.inr ⟨?_, ?_⟩) <;>
      simp only [singleLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, eq_false (ne_add_lt hltLp 3), eq_false (ne_add_lt hltLp 6), ↓reduceIte]
  have hkeep3_ex : ∀ e ∈ net2.wires, (∀ sl, e.src ≠ .node (N + 3) sl ∧ e.dst ≠ .node (N + 3) sl ∧ e.src ≠ .node (N + 6) sl ∧ e.dst ≠ .node (N + 6) sl) → e ∈ net3.wires := fun e he h => hkeep3 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hwLpLm3 := hkeep3_ex _ hwLpLm2 (ep4_w (ne_lt_add hltLp 3) (ne_lt_add hltLp 3) (ne_lt_add hltLp 6) (ne_lt_add hltLp 6)); have hwLp0m3 := hkeep3_ex _ hwLp0m2 (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_add hltLp 3), nat_wireDst_ne_add hC.wf hwLp0m 3 sl, endpoint_ne_of_id_ne (ne_lt_add hltLp 6), nat_wireDst_ne_add hC.wf hwLp0m 6 sl⟩); have hRun3 : runOpSched (fun _ => nativeBetaBridge) net [(fP, dId), (N + 2, aId), (N + 3, N + 6)] =
      (net3, [some .comm, none, some .ann]) := by
    rw [runOpSched_step hnet1 hpn1, runOpSched_step hnet2 hpn2, runOpSched_step hnet3 hpn3]; rfl
  refine ⟨net3, ⟨N, .negTag .dupNeg, uD.origin, PosHomeo.comp uD.fanWire eIn.inv, uD.baseJ, FanStep.dupCommN eIn :: uD.tower⟩, ⟨N + 1, .negTag .dupNeg, uD.origin, PosHomeo.comp uD.fanWire eIn.inv, uD.baseJ, FanStep.dupCommN eIn :: uD.tower⟩, uFaP, PosHomeo.comp ws0 PosHomeo.id, PosHomeo.comp ws1 PosHomeo.id, PosHomeo.comp eIn wA1, PosHomeo.comp (PosHomeo.comp eIn wAnn) PosHomeo.id, hRun3, hC3, hnid3, validTrace_step hnet1 (singleLoopCert hC hwLpLm hwLpLok) hV1 (validTrace_step hnet2 (singleLoopCert hC1 hwLpLm1 hwLpLok) hV2 (validTrace_step hnet3 (singleLoopCert hC2 hwLpLm2 hwLpLok) hV3 ⟨singleLoopCert hC3 hwLpLm3 hwLpLok⟩)), (hnd3 _).mpr ⟨hcn0m2, nat_ne_self_add rfl, nat_ne_self_add rfl⟩, rfl, rfl, rfl, (hnd3 _).mpr ⟨hcn1m2, nat_ne_add rfl, nat_ne_add rfl⟩, rfl, rfl, rfl, (hnd3 _).mpr ⟨ha0m2, nat_ne_add rfl, nat_ne_add rfl⟩, (hnd3 _).mpr ⟨ha1m2, nat_ne_add rfl, nat_ne_add rfl⟩, (hnd3 _).mpr ⟨hfaPm2, nat_ne_add rfl, nat_ne_add rfl⟩, rfl, rfl, by change u1.fwd (eIn.fwd uFP.fanPt) = u1.fwd (eIn.fwd (P_in.fwd p)); rw [huFPpt], hkeep3_ex _ hs0cn0_2 (fun sl => ⟨nat_wireLt_src_ne_add (hC.wf.wireLt _ hws0) 3 sl, endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireLt_src_ne_add (hC.wf.wireLt _ hws0) 6 sl, endpoint_ne_of_id_ne (nat_ne_self_add rfl)⟩), pointwiseEq_comp_id hws0id (fun _ => rfl), hkeep3_ex _ hs1cn1_2 (fun sl => ⟨nat_wireLt_src_ne_add (hC.wf.wireLt _ hws1) 3 sl, endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireLt_src_ne_add (hC.wf.wireLt _ hws1) 6 sl, endpoint_ne_of_id_ne (nat_ne_add rfl)⟩), pointwiseEq_comp_id hws1id (fun _ => rfl), hkeep3_ex _ hcn0a0_2 (ep4_w (nat_ne_self_add rfl) (nat_ne_add rfl) (nat_ne_self_add rfl) (nat_ne_add rfl)), hcn0a0p1_3, hkeep3_ex _ hcn1a1_2 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)), hcn1a1p1_3, (fun _ => rfl), (fun t => by change u2.fwd (eIn.fwd t) = u1.fwd (eIn.fwd t); exact (hu12 (eIn.fwd t)).symm), hkeep3_ex _ ha0faP_2 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)), hkeep3_ex _ ha1faP_2 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)), hkeep3_ex _ hfaPnext_2 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwOut 3 sl, endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwOut 6 sl⟩), ⟨⟨uLp, (hnd3 _).mpr ⟨huLpm2, huLpid ▸ ne_lt_add hltLp 3, huLpid ▸ ne_lt_add hltLp 6⟩, huLpid, huLpt⟩,
           ⟨wLp0, hwLp0m3⟩, ⟨wLpL, hwLpLm3, hwLpLok⟩⟩, fun nd hnd h1 h2 h3 =>
            let hlt := hC.wf.idLt nd hnd
            (hnd3 nd).mpr ⟨hnd2 nd (hnd1 nd hnd h1 h2) (ne_lt_add hlt 2) h3, ne_lt_add hlt 3, ne_lt_add hlt 6⟩, fun e he hne =>
            let hlt := hC.wf.wireLt e he; let h1 := hkeep1_ex e he (fun sl => ⟨(hne fP (by simp) sl).1, (hne fP (by simp) sl).2, (hne dId (by simp) sl).1, (hne dId (by simp) sl).2⟩); let h2 := hkeep2_ex e h1 (fun sl => ⟨nat_wireLt_src_ne_add hlt 2 sl, nat_wireLt_dst_ne_add hlt 2 sl, (hne aId (by simp) sl).1, (hne aId (by simp) sl).2⟩)
            hkeep3_ex e h2 (fun sl => ⟨nat_wireLt_src_ne_add hlt 3 sl, nat_wireLt_dst_ne_add hlt 3 sl, nat_wireLt_src_ne_add hlt 6 sl, nat_wireLt_dst_ne_add hlt 6 sl⟩)⟩
private theorem pushFPThroughBetaDChain (xs : List (Nat × Nat)) : ∀ {net : OpNet}, CleanOpState net → ∀ {fP fN lid : Nat} {s0 s1 t0 t1 dstL : PortEndpoint} {uFP uFN : OpNode} {P_in ws0 ws1 : PosHomeo} {p : PosRat}, CleanLoopGadget net lid dstL → uFP ∈ net.nodes → uFP.id = fP → uFP.tag = .posTag .dupPos → uFP.fanPt = P_in.fwd p → PosRat.one < p → uFN ∈ net.nodes → uFN.id = fN → uFN.tag = .negTag .dupNeg → uFN.fanPt = p → fP ≠ fN → (lid ≠ fP ∧ lid ≠ fN) → ⟨s0, .node fP .p1, ws0⟩ ∈ net.wires → PointwiseEq ws0 PosHomeo.id → ⟨s1, .node fP .p2, ws1⟩ ∈ net.wires → PointwiseEq ws1 PosHomeo.id → ⟨.node fN .p1, t0, PosHomeo.id⟩ ∈ net.wires → ⟨.node fN .p2, t1, PosHomeo.id⟩ ∈ net.wires → (∀ x ∈ xs, fP ≠ x.1 ∧ fP ≠ x.2 ∧ fN ≠ x.1 ∧ fN ≠ x.2 ∧ lid ≠ x.1 ∧ lid ≠ x.2) → (∀ sl, s0 ≠ .node fP sl ∧ s0 ≠ .node fN sl ∧ s1 ≠ .node fP sl ∧ s1 ≠ .node fN sl ∧ t0 ≠ .node fP sl ∧ t0 ≠ .node fN sl ∧ t1 ≠ .node fP sl ∧ t1 ≠ .node fN sl ∧ dstL ≠ .node fP sl ∧ dstL ≠ .node fN sl) → (∀ x ∈ xs, ∀ sl, s0 ≠ .node x.1 sl ∧ s0 ≠ .node x.2 sl ∧ s1 ≠ .node x.1 sl ∧ s1 ≠ .node x.2 sl ∧ t0 ≠ .node x.1 sl ∧ t0 ≠ .node x.2 sl ∧ t1 ≠ .node x.1 sl ∧ t1 ≠ .node x.2 sl ∧ dstL ≠ .node x.1 sl ∧ dstL ≠ .node x.2 sl) → BetaDChain net (.node fP .p0) (.node fN .p0) P_in PosHomeo.id xs → ∃ (sched : List (Nat × Nat)) (xs0 xs1 : List (Nat × Nat)) (netF : OpNet) (pns : List (Option PNKind)), runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧ pns.count (some .comm) = xs.length ∧ xs0.length = xs.length ∧ xs1.length = xs.length ∧ CleanOpState netF ∧ net.nextId ≤ netF.nextId ∧ ValidNBH1LoopTrace net sched ∧ BetaDChain netF s0 t0 P_in PosHomeo.id xs0 ∧ BetaDChain netF s1 t1 P_in PosHomeo.id xs1 ∧ (∀ x ∈ xs0, net.nextId ≤ x.1 ∧ net.nextId ≤ x.2) ∧ (∀ x ∈ xs1, net.nextId ≤ x.1 ∧ net.nextId ≤ x.2) ∧ (∀ x ∈ xs0, ∀ y ∈ xs1, x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2) ∧ CleanLoopGadget netF lid dstL ∧ (∀ nd ∈ net.nodes, nd.id ≠ fP → nd.id ≠ fN → (∀ x ∈ xs, nd.id ≠ x.1 ∧ nd.id ≠ x.2) → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ sl, e.src ≠ .node fP sl ∧ e.dst ≠ .node fP sl ∧ e.src ≠ .node fN sl ∧ e.dst ≠ .node fN sl ∧ (∀ x ∈ xs, e.src ≠ .node x.1 sl ∧ e.dst ≠ .node x.1 sl ∧ e.src ≠ .node x.2 sl ∧ e.dst ≠ .node x.2 sl)) → e ∈ netF.wires) := by
  induction xs with
  | nil =>
    intro net hC fP fN lid s0 s1 t0 t1 dstL uFP uFN P_in ws0 ws1 p hLoop
      huFPm huFPid huFPt huFPpt _ huFNm huFNid huFNt huFNpt _ hlidNe
      hws0 hws0id hws1 hws1id hfn1 hfn2 _ hEpNe _ hCh
    rcases hCh with ⟨wEnd, hwEnd, hPeq⟩; obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop.hasL; obtain ⟨wLp0, hwLp0m⟩ := hLoop.hasW0; obtain ⟨wLpL, hwLpLm, hwLpLok⟩ := hLoop.hasWL; have hAnn : wEnd.fwd uFP.fanPt = uFN.fanPt := by rw [huFPpt, huFNpt]; exact hPeq p
    have hS := step_dupAnn_clean hC fP fN uFP uFN ⟨.node fP .p0, .node fN .p0, wEnd⟩
      huFPm huFNm hwEnd huFPid huFNid huFPt huFNt rfl rfl hAnn hws0 hws1 hfn1 hfn2
      ⟨(hEpNe .p1).1, (hEpNe .p2).1, (hEpNe .p1).2.1, (hEpNe .p2).2.1⟩
      ⟨(hEpNe .p1).2.2.1, (hEpNe .p2).2.2.1, (hEpNe .p1).2.2.2.1, (hEpNe .p2).2.2.2.1⟩
      ⟨(hEpNe .p1).2.2.2.2.1, (hEpNe .p2).2.2.2.2.1, (hEpNe .p1).2.2.2.2.2.1, (hEpNe .p2).2.2.2.2.2.1⟩
      ⟨(hEpNe .p1).2.2.2.2.2.2.1, (hEpNe .p2).2.2.2.2.2.2.1, (hEpNe .p1).2.2.2.2.2.2.2.1, (hEpNe .p2).2.2.2.2.2.2.2.1⟩
    rcases hS with ⟨hfu, hfv, hfm, hpn, hC1, hnid1, hnd1, hs0t0, hs1t1, hkeep1⟩; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net fP fN).1 = net1 at *
    have hV : ValidNBH1StepLoop net (singleLoopCert hC hwLpLm hwLpLok) fP fN := by
      refine ValidNBH1StepLoop.dupAnn uFP uFN _ hfu hfv hfm huFPt huFNt hAnn (Or.inr ⟨?_, ?_⟩) (Or.inr ⟨?_, ?_⟩) <;>
        simp [singleLoopCert, hlidNe.1.symm, hlidNe.2.symm]
    have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node fP sl ∧ e.dst ≠ .node fP sl ∧ e.src ≠ .node fN sl ∧ e.dst ≠ .node fN sl) → e ∈ net1.wires := fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
    have hwLpLm1 := hkeep1_ex _ hwLpLm (ep4_w hlidNe.1 hlidNe.1 hlidNe.2 hlidNe.2); have hwLp0m1 := hkeep1_ex _ hwLp0m (fun sl => ⟨endpoint_ne_of_id_ne hlidNe.1, (hEpNe sl).2.2.2.2.2.2.2.2.1, endpoint_ne_of_id_ne hlidNe.2, (hEpNe sl).2.2.2.2.2.2.2.2.2⟩)
    refine ⟨[(fP, fN)], [], [], net1, [some .ann], by rw [runOpSched_step hnet1 hpn]; rfl, rfl, rfl, rfl, hC1, by omega, validTrace_step hnet1 (singleLoopCert hC hwLpLm hwLpLok) hV ⟨singleLoopCert hC1 hwLpLm1 hwLpLok⟩, ⟨_, hs0t0, pointwiseEq_trans (pointwiseEq_comp_congr (pointwiseEq_refl P_in) (pointwiseEq_trans (pointwiseEq_comp_id_r _) (pointwiseEq_comp_congr hws0id (pointwiseEq_refl wEnd)))) hPeq⟩, ⟨_, hs1t1, pointwiseEq_trans (pointwiseEq_comp_congr (pointwiseEq_refl P_in) (pointwiseEq_trans (pointwiseEq_comp_id_r _) (pointwiseEq_comp_congr hws1id (pointwiseEq_refl wEnd)))) hPeq⟩, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), ⟨⟨uLp, (hnd1 uLp).mpr ⟨huLpm, huLpid ▸ hlidNe.1, huLpid ▸ hlidNe.2⟩, huLpid, huLpt⟩, ⟨wLp0, hwLp0m1⟩, ⟨wLpL, hwLpLm1, hwLpLok⟩⟩, fun nd hnd h1 h2 _ => (hnd1 nd).mpr ⟨hnd, h1, h2⟩,
            fun e he h => hkeep1_ex e he (fun sl => ⟨(h sl).1, (h sl).2.1, (h sl).2.2.1, (h sl).2.2.2.1⟩)⟩
  | cons hd rest ih =>
    intro net hC fP fN lid s0 s1 t0 t1 dstL uFP uFN P_in ws0 ws1 p hLoop
      huFPm huFPid huFPt huFPpt hpGt1 huFNm huFNid huFNt huFNpt hfPN hlidNe
      hws0 hws0id hws1 hws1id hfn1 hfn2 hDisjXs hEpNe hEpXs hCh
    rcases hd with ⟨dId, aId⟩; rcases hCh with ⟨hdNeA, uD, huDm, huDid, huDt, uA, huAm, huAid, huAt, eIn, u1, u2, heIn, hu1, hu2, hu12, hGuard, _, hRestDisj, hRestCh⟩; obtain ⟨wOut, hwOut⟩ := betaDChain_headWire hRestCh; have hHdD := hDisjXs (dId, aId) (List.mem_cons_self ..); have hHdEp := hEpXs (dId, aId) (List.mem_cons_self ..)
    have hNextNe : ∀ id ∈ [fP, dId, aId], ∀ sl, betaDChainNextDst (.node fN .p0) rest ≠ .node id sl := by
      intro id hid sl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
      cases rest with
      | nil =>
        simp only [betaDChainNextDst]; rcases hid with rfl | rfl | rfl
        · exact endpoint_ne_of_id_ne hfPN.symm
        · exact endpoint_ne_of_id_ne hHdD.2.2.1
        · exact endpoint_ne_of_id_ne hHdD.2.2.2.1
      | cons nxt _ =>
        simp only [betaDChainNextDst]; have hN := hDisjXs nxt (List.mem_cons_of_mem _ (List.mem_cons_self ..)); have hR := hRestDisj nxt (List.mem_cons_self ..); rcases hid with rfl | rfl | rfl
        · exact endpoint_ne_of_id_ne hN.1.symm
        · exact endpoint_ne_of_id_ne hR.1.symm
        · exact endpoint_ne_of_id_ne hR.2.2.1.symm
    let N := net.nextId; have hSt3 := macro_pushFP_through_betaD_step3 hC (wF := PosHomeo.id) hLoop
      huFPm huFPid huFPt huFPpt hpGt1 huDm huDid huDt huAm huAid huAt
      hdNeA hHdD.1 hHdD.2.1 ⟨hlidNe.1, hHdD.2.2.2.2.1, hHdD.2.2.2.2.2⟩
      heIn hws0 hws0id hws1 hws1id hu1 hu2 hu12 hwOut hGuard
      (fun id hid sl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hid; rcases hid with rfl | rfl | rfl; exact (hEpNe sl).1; exact (hHdEp sl).1; exact (hHdEp sl).2.1)
      (fun id hid sl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hid; rcases hid with rfl | rfl | rfl; exact (hEpNe sl).2.2.1; exact (hHdEp sl).2.2.1; exact (hHdEp sl).2.2.2.1)
      hNextNe
      (fun id hid sl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hid; rcases hid with rfl | rfl | rfl; exact (hEpNe sl).2.2.2.2.2.2.2.2.1; exact (hHdEp sl).2.2.2.2.2.2.2.2.1; exact (hHdEp sl).2.2.2.2.2.2.2.2.2)
    let sched3 : List (Nat × Nat) := [(fP, dId), (N + 2, aId), (N + 3, N + 6)]; rcases hSt3 with ⟨net1, uCN0, uCN1, uFaP, eIn0, eIn1, u1', u2', hRun3, hC1, hnid1, hTr3, huCN0m, huCN0id, huCN0t, huCN0pt, huCN1m, huCN1id, huCN1t, huCN1pt, ha0m, ha1m, huFaPm, huFaPid, huFaPt, huFaPpt, hs0cn0, heIn0id, hs1cn1, heIn1id, hcn0a0p0, hcn0a0p1, hcn1a1p0, hcn1a1p1, hu1'eq, hu2'eq, ha0faP, ha1faP, hfaPnext, hLoop1, hnd1, hkeep1⟩
    have hltRest := betaDChain_lt hC.wf hRestCh; have hltFN : fN < N := huFNid ▸ hC.wf.idLt uFN huFNm; have hltLp : lid < N := (by obtain ⟨u, hu, hid, _⟩ := hLoop.hasL; exact hid ▸ hC.wf.idLt u hu); have hltT0 : ∀ id sl, t0 = .node id sl → id < N := (hC.wf.wireLt _ hfn1).2; have hltT1 : ∀ id sl, t1 = .node id sl → id < N := (hC.wf.wireLt _ hfn2).2; have hltDstL : ∀ id sl, dstL = .node id sl → id < N := (by obtain ⟨_, hw⟩ := hLoop.hasW0; exact (hC.wf.wireLt _ hw).2); have hltS0 : ∀ id sl, s0 = .node id sl → id < N := (hC.wf.wireLt _ hws0).1; have hltS1 : ∀ id sl, s1 = .node id sl → id < N := (hC.wf.wireLt _ hws1).1; have huFNm1 : uFN ∈ net1.nodes := hnd1 uFN huFNm (huFNid ▸ hfPN.symm) (huFNid ▸ hHdD.2.2.1) (huFNid ▸ hHdD.2.2.2.1)
    have hfn1_1 : ⟨.node fN .p1, t0, PosHomeo.id⟩ ∈ net1.wires := hkeep1 _ hfn1 (fun id hid sl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hid; rcases hid with rfl | rfl | rfl
      · exact ⟨endpoint_ne_of_id_ne hfPN.symm, (hEpNe sl).2.2.2.2.1⟩
      · exact ⟨endpoint_ne_of_id_ne hHdD.2.2.1, (hHdEp sl).2.2.2.2.1⟩
      · exact ⟨endpoint_ne_of_id_ne hHdD.2.2.2.1, (hHdEp sl).2.2.2.2.2.1⟩)
    have hfn2_1 : ⟨.node fN .p2, t1, PosHomeo.id⟩ ∈ net1.wires := hkeep1 _ hfn2 (fun id hid sl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hid; rcases hid with rfl | rfl | rfl
      · exact ⟨endpoint_ne_of_id_ne hfPN.symm, (hEpNe sl).2.2.2.2.2.2.1⟩
      · exact ⟨endpoint_ne_of_id_ne hHdD.2.2.1, (hHdEp sl).2.2.2.2.2.2.1⟩
      · exact ⟨endpoint_ne_of_id_ne hHdD.2.2.2.1, (hHdEp sl).2.2.2.2.2.2.2.1⟩)
    let P_next := PosHomeo.comp (PosHomeo.comp P_in eIn) u1
    have hRestCh1 : BetaDChain net1 (.node (N + 7) .p0) (.node fN .p0) P_next PosHomeo.id rest := by
      refine betaDChain_remap hRestCh (pointwiseEq_refl P_next) ?_ ?_ (fun x hx sl => ⟨endpoint_ne_of_id_ne (ne_add_lt (hltRest x hx).1 7), endpoint_ne_of_id_ne (ne_add_lt (hltRest x hx).2 7)⟩) (fun x hx sl => ⟨endpoint_ne_of_id_ne (hDisjXs x (List.mem_cons_of_mem _ hx)).2.2.1, endpoint_ne_of_id_ne (hDisjXs x (List.mem_cons_of_mem _ hx)).2.2.2.1⟩)
        (fun x hx nd hnd h => by
          have h1 := hDisjXs x (List.mem_cons_of_mem _ hx); have h2 := hRestDisj x hx; exact hnd1 nd hnd (by rcases h with h | h <;> rw [h]; exact h1.1.symm; exact h1.2.1.symm) (by rcases h with h | h <;> rw [h]; exact h2.1.symm; exact h2.2.1.symm)
            (by rcases h with h | h <;> rw [h]; exact h2.2.2.1.symm; exact h2.2.2.2.symm))
        (fun e he ⟨x, hx, sl1, hs⟩ ⟨y, hy, sl2, hd⟩ => hkeep1 e he (fun id hid sl => by
          have hx1 := hDisjXs x (List.mem_cons_of_mem _ hx); have hx2 := hRestDisj x hx; have hy1 := hDisjXs y (List.mem_cons_of_mem _ hy); have hy2 := hRestDisj y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hid; rcases hid with rfl | rfl | rfl
          · exact ⟨by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact hx1.1.symm | exact hx1.2.1.symm),
                   by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact hy1.1.symm | exact hy1.2.1.symm)⟩
          · exact ⟨by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact hx2.1.symm | exact hx2.2.1.symm),
                   by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact hy2.1.symm | exact hy2.2.1.symm)⟩
          · exact ⟨by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact hx2.2.2.1.symm | exact hx2.2.2.2.symm),
                   by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact hy2.2.2.1.symm | exact hy2.2.2.2.symm)⟩))
      · intro w hw; have heq := hC.pl.1 _ hw _ hwOut rfl; cases heq; exact ⟨PosHomeo.comp PosHomeo.id wOut, hfaPnext, fun _ => rfl⟩
      · intro lastSrc w _ hw ⟨x, hx, hls⟩; have hx1 := hDisjXs x (List.mem_cons_of_mem _ hx); have hx2 := hRestDisj x hx
        refine ⟨w, hkeep1 _ hw (fun id hid sl => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hid; rw [hls]; rcases hid with rfl | rfl | rfl
          · exact ⟨endpoint_ne_of_id_ne hx1.2.1.symm, endpoint_ne_of_id_ne hfPN.symm⟩
          · exact ⟨endpoint_ne_of_id_ne hx2.2.1.symm, endpoint_ne_of_id_ne hHdD.2.2.1⟩
          · exact ⟨endpoint_ne_of_id_ne hx2.2.2.2.symm, endpoint_ne_of_id_ne hHdD.2.2.2.1⟩), pointwiseEq_refl w⟩
    have hRec := ih hC1 (fP := N + 7) (fN := fN) (lid := lid) (s0 := .node (N + 4) .p2) (s1 := .node (N + 5) .p2) (t0 := t0) (t1 := t1) (dstL := dstL) (P_in := P_next) (p := p) hLoop1 huFaPm huFaPid huFaPt huFaPpt hpGt1
      huFNm1 huFNid huFNt huFNpt (ne_add_lt hltFN 7) ⟨ne_lt_add hltLp 7, hlidNe.2⟩
      ha0faP (fun _ => rfl) ha1faP (fun _ => rfl) hfn1_1 hfn2_1
      (fun x hx => let hlt := hltRest x hx; let h1 := hDisjXs x (List.mem_cons_of_mem _ hx)
        ⟨ne_add_lt hlt.1 7, ne_add_lt hlt.2 7, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩)
      (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (ne_add_lt hltFN 4), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (ne_add_lt hltFN 5), (fun h => Nat.not_lt_of_ge (Nat.le_add_right N 7) (hltT0 _ sl h)), (hEpNe sl).2.2.2.2.2.1, (fun h => Nat.not_lt_of_ge (Nat.le_add_right N 7) (hltT1 _ sl h)), (hEpNe sl).2.2.2.2.2.2.2.1, (fun h => Nat.not_lt_of_ge (Nat.le_add_right N 7) (hltDstL _ sl h)), (hEpNe sl).2.2.2.2.2.2.2.2.2⟩)
      (fun x hx sl => let hlt := hltRest x hx; let hE := hEpXs x (List.mem_cons_of_mem _ hx)
        ⟨endpoint_ne_of_id_ne (ne_add_lt hlt.1 4), endpoint_ne_of_id_ne (ne_add_lt hlt.2 4), endpoint_ne_of_id_ne (ne_add_lt hlt.1 5), endpoint_ne_of_id_ne (ne_add_lt hlt.2 5), (hE sl).2.2.2.2.1, (hE sl).2.2.2.2.2.1, (hE sl).2.2.2.2.2.2.1, (hE sl).2.2.2.2.2.2.2.1, (hE sl).2.2.2.2.2.2.2.2.1, (hE sl).2.2.2.2.2.2.2.2.2⟩)
      hRestCh1
    rcases hRec with ⟨schedR, xs0, xs1, netF, pnsR, hRunR, hCommR, hLen0, hLen1, hCF, hnidF, hTrR, hCh0R, hCh1R, hRng0, hRng1, hDisj01R, hLoopF, hndF, hkeepF⟩; rw [hnid1] at hnidF hRng0 hRng1
    have hKeepFreshN : ∀ nd ∈ net1.nodes, nd.id ∈ [N, N + 1, N + 4, N + 5] → nd ∈ netF.nodes := fun nd hnd hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; refine hndF nd hnd ?_ ?_ (fun x hx => let hlt := hltRest x hx; by rcases hmem with h | h | h | h <;> rw [h] <;> exact ⟨by omega, by omega⟩)
      · rcases hmem with h | h | h | h <;> rw [h] <;> omega
      · rcases hmem with h | h | h | h <;> rw [h] <;> omega
    have hKeepFreshW : ∀ e ∈ net1.wires, (∀ sl, e.src ≠ .node (N + 7) sl ∧ e.dst ≠ .node (N + 7) sl ∧ e.src ≠ .node fN sl ∧ e.dst ≠ .node fN sl ∧ ∀ x ∈ rest, e.src ≠ .node x.1 sl ∧ e.dst ≠ .node x.1 sl ∧ e.src ≠ .node x.2 sl ∧ e.dst ≠ .node x.2 sl) → e ∈ netF.wires := hkeepF
    have hW0_F : ⟨s0, .node N .p0, eIn0⟩ ∈ netF.wires := hKeepFreshW _ hs0cn0 (fun sl => ⟨(fun h => Nat.not_lt_of_ge (Nat.le_add_right N 7) (hltS0 _ sl h)), endpoint_ne_of_id_ne (nat_ne_self_add rfl), (hEpNe sl).2.1, endpoint_ne_of_id_ne (ne_self_lt hltFN), fun x hx => let hlt := hltRest x hx; let hE := hEpXs x (List.mem_cons_of_mem _ hx)
         ⟨(hE sl).1, endpoint_ne_of_id_ne (ne_self_lt hlt.1), (hE sl).2.1, endpoint_ne_of_id_ne (ne_self_lt hlt.2)⟩⟩)
    have hW1_F : ⟨s1, .node (N + 1) .p0, eIn1⟩ ∈ netF.wires := hKeepFreshW _ hs1cn1 (fun sl => ⟨(fun h => Nat.not_lt_of_ge (Nat.le_add_right N 7) (hltS1 _ sl h)), endpoint_ne_of_id_ne (nat_ne_add rfl), (hEpNe sl).2.2.2.1, endpoint_ne_of_id_ne (ne_add_lt hltFN 1), fun x hx => let hlt := hltRest x hx; let hE := hEpXs x (List.mem_cons_of_mem _ hx)
         ⟨(hE sl).2.2.1, endpoint_ne_of_id_ne (ne_add_lt hlt.1 1), (hE sl).2.2.2.1, endpoint_ne_of_id_ne (ne_add_lt hlt.2 1)⟩⟩)
    have hKeepPair : ∀ (a b : Nat) (sa sb : PortSlot) (w : PosHomeo), (a = N ∨ a = N + 1) → (b = N + 4 ∨ b = N + 5) →
        ⟨.node a sa, .node b sb, w⟩ ∈ net1.wires → ⟨.node a sa, .node b sb, w⟩ ∈ netF.wires := by
      intro a b sa sb w ha hb hw
      refine hKeepFreshW _ hw (fun sl => ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega),
        fun x hx => let hlt := hltRest x hx; ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega),
          endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩⟩)
    have hGuard0 : (PosHomeo.comp P_in eIn0).bwd uCN0.fanPt ≤ PosRat.one := by
      rw [huCN0pt]; have h1 : (PosHomeo.comp P_in eIn0).bwd (eIn.bwd uD.fanPt) = (PosHomeo.comp P_in eIn).bwd uD.fanPt := by change P_in.bwd (eIn0.bwd (eIn.bwd uD.fanPt)) = P_in.bwd (eIn.bwd uD.fanPt); rw [pointwiseEq_bwd heIn0id]; rfl
      rw [h1]; exact hGuard
    have hGuard1 : (PosHomeo.comp P_in eIn1).bwd uCN1.fanPt ≤ PosRat.one := by
      rw [huCN1pt]; have h1 : (PosHomeo.comp P_in eIn1).bwd (eIn.bwd uD.fanPt) = (PosHomeo.comp P_in eIn).bwd uD.fanPt := by change P_in.bwd (eIn1.bwd (eIn.bwd uD.fanPt)) = P_in.bwd (eIn.bwd uD.fanPt); rw [pointwiseEq_bwd heIn1id]; rfl
      rw [h1]; exact hGuard
    have hP0_eq : PointwiseEq P_next (PosHomeo.comp (PosHomeo.comp P_in eIn0) u1') := fun t => by change u1.fwd (eIn.fwd (P_in.fwd t)) = u1'.fwd (eIn0.fwd (P_in.fwd t)); rw [heIn0id (P_in.fwd t), hu1'eq]; rfl
    have hP1_eq : PointwiseEq P_next (PosHomeo.comp (PosHomeo.comp P_in eIn1) u1') := fun t => by change u1.fwd (eIn.fwd (P_in.fwd t)) = u1'.fwd (eIn1.fwd (P_in.fwd t)); rw [heIn1id (P_in.fwd t), hu1'eq]; rfl
    have hCh0R' : BetaDChain netF (.node (N + 4) .p2) t0 (PosHomeo.comp (PosHomeo.comp P_in eIn0) u1') PosHomeo.id xs0 := betaDChain_remap hCh0R hP0_eq (fun w hw => ⟨w, hw, pointwiseEq_refl w⟩) (fun _ w _ hw _ => ⟨w, hw, pointwiseEq_refl w⟩) (fun x hx sl => let hr := hRng0 x hx; ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩) (fun x hx sl => let hr := hRng0 x hx; ⟨(fun h => Nat.not_lt_of_ge (by omega) (hltT0 _ sl h)), (fun h => Nat.not_lt_of_ge (by omega) (hltT0 _ sl h))⟩) (fun _ _ _ h _ => h) (fun _ h _ _ => h); have hCh1R' : BetaDChain netF (.node (N + 5) .p2) t1 (PosHomeo.comp (PosHomeo.comp P_in eIn1) u1') PosHomeo.id xs1 := betaDChain_remap hCh1R hP1_eq (fun w hw => ⟨w, hw, pointwiseEq_refl w⟩) (fun _ w _ hw _ => ⟨w, hw, pointwiseEq_refl w⟩) (fun x hx sl => let hr := hRng1 x hx; ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩) (fun x hx sl => let hr := hRng1 x hx; ⟨(fun h => Nat.not_lt_of_ge (by omega) (hltT1 _ sl h)), (fun h => Nat.not_lt_of_ge (by omega) (hltT1 _ sl h))⟩) (fun _ _ _ h _ => h) (fun _ h _ _ => h)
    refine ⟨sched3 ++ schedR, (N, N + 4) :: xs0, (N + 1, N + 5) :: xs1, netF, [some .comm, none, some .ann] ++ pnsR, runOpSched_append_pair hRun3 hRunR, by rw [count_comm_append, hCommR, List.length_cons]; show 1 + rest.length = rest.length + 1; rw [Nat.add_comm], congrArg (· + 1) hLen0, congrArg (· + 1) hLen1, hCF, by omega, validNBH1LoopTrace_append_pair hRun3 hTr3 hTrR,
            ⟨nat_ne_self_add rfl, uCN0, hKeepFreshN _ huCN0m (by rw [huCN0id]; exact List.mem_cons_self ..), huCN0id, huCN0t, _, hKeepFreshN _ ha0m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), rfl, rfl, eIn0, u1', u2', hW0_F, hKeepPair N (N + 4) .p1 .p0 u1' (Or.inl rfl) (Or.inl rfl) hcn0a0p0, hKeepPair N (N + 4) .p2 .p1 u2' (Or.inl rfl) (Or.inl rfl) hcn0a0p1, pointwiseEq_trans hu1'eq (pointwiseEq_symm hu2'eq), hGuard0, fun sl => ⟨(fun h => Nat.lt_irrefl N (hltS0 _ sl h)), (fun h => Nat.not_lt_of_ge (Nat.le_add_right N 4) (hltS0 _ sl h)), (fun h => Nat.lt_irrefl N (hltT0 _ sl h)), (fun h => Nat.not_lt_of_ge (Nat.le_add_right N 4) (hltT0 _ sl h))⟩,
             fun x hx => let hr := hRng0 x hx; ⟨by omega, by omega, by omega, by omega⟩, hCh0R'⟩,
            ⟨nat_ne_add rfl, uCN1, hKeepFreshN _ huCN1m (by rw [huCN1id]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)), huCN1id, huCN1t, _, hKeepFreshN _ ha1m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))), rfl, rfl, eIn1, u1', u2', hW1_F, hKeepPair (N + 1) (N + 5) .p1 .p0 u1' (Or.inr rfl) (Or.inr rfl) hcn1a1p0, hKeepPair (N + 1) (N + 5) .p2 .p1 u2' (Or.inr rfl) (Or.inr rfl) hcn1a1p1, pointwiseEq_trans hu1'eq (pointwiseEq_symm hu2'eq), hGuard1, fun sl => ⟨(fun h => Nat.not_lt_of_ge (Nat.le_add_right N 1) (hltS1 _ sl h)), (fun h => Nat.not_lt_of_ge (Nat.le_add_right N 5) (hltS1 _ sl h)), (fun h => Nat.not_lt_of_ge (Nat.le_add_right N 1) (hltT1 _ sl h)), (fun h => Nat.not_lt_of_ge (Nat.le_add_right N 5) (hltT1 _ sl h))⟩,
             fun x hx => let hr := hRng1 x hx; ⟨by omega, by omega, by omega, by omega⟩, hCh1R'⟩, fun x hx => by rcases List.mem_cons.mp hx with rfl | hxr; exact ⟨Nat.le_refl _, by omega⟩; let hr := hRng0 x hxr; exact ⟨by omega, by omega⟩,
            fun x hx => by rcases List.mem_cons.mp hx with rfl | hxr; exact ⟨by omega, by omega⟩; let hr := hRng1 x hxr; exact ⟨by omega, by omega⟩,
            fun x hx y hy => by
              rcases List.mem_cons.mp hx with rfl | hxr <;> rcases List.mem_cons.mp hy with rfl | hyr
              · exact ⟨by omega, by omega, by omega, by omega⟩
              · let hr := hRng1 y hyr; exact ⟨by omega, by omega, by omega, by omega⟩
              · let hr := hRng0 x hxr; exact ⟨by omega, by omega, by omega, by omega⟩
              · exact hDisj01R x hxr y hyr, hLoopF, fun nd hnd hf1 hf2 hxs =>
              let hlt := hC.wf.idLt nd hnd; let hHd := hxs (dId, aId) (List.mem_cons_self ..)
              hndF nd (hnd1 nd hnd hf1 hHd.1 hHd.2) (ne_lt_add hlt 7) hf2 (fun x hx => hxs x (List.mem_cons_of_mem _ hx)), fun e he hall =>
              let hlt := hC.wf.wireLt e he
              have he1 : e ∈ net1.wires := hkeep1 e he (fun id hid sl => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hid; have hHd := (hall sl).2.2.2.2 (dId, aId) (List.mem_cons_self ..); rcases hid with rfl | rfl | rfl
                · exact ⟨(hall sl).1, (hall sl).2.1⟩
                · exact ⟨hHd.1, hHd.2.1⟩
                · exact ⟨hHd.2.2.1, hHd.2.2.2⟩)
              hkeepF e he1 (fun sl => ⟨nat_wireLt_src_ne_add hlt 7 sl, nat_wireLt_dst_ne_add hlt 7 sl, (hall sl).2.2.1, (hall sl).2.2.2.1, fun x hx => (hall sl).2.2.2.2 x (List.mem_cons_of_mem _ hx)⟩)⟩
private theorem macro_dupLamBetaDChain {net : OpNet} (hC : CleanOpState net) {lamId fk lid : Nat} {xs : List (Nat × Nat)} {dst1 dst2 dstL : PortEndpoint} (hL : CleanLamBetaDChain net lamId (.node fk .p0) xs) (hNeXs : xs ≠ []) (hLoop : CleanLoopGadget net lid dstL) (hF : ∃ uF ∈ net.nodes, uF.id = fk ∧ uF.tag = .negTag .dupNeg ∧ uF.fanPt = PosRat.one) (hF1 : ∃ wf1 : PosHomeo, ⟨.node fk .p1, dst1, wf1⟩ ∈ net.wires) (hF2 : ∃ wf2 : PosHomeo, ⟨.node fk .p2, dst2, wf2⟩ ∈ net.wires) (hfkNe : fk ≠ lamId ∧ ∀ x ∈ xs, fk ≠ x.1 ∧ fk ≠ x.2) (hlidNe : lid ≠ lamId ∧ lid ≠ fk ∧ ∀ x ∈ xs, lid ≠ x.1 ∧ lid ≠ x.2) (hdst1 : ∀ sl, dst1 ≠ .node lamId sl ∧ dst1 ≠ .node fk sl ∧ ∀ x ∈ xs, dst1 ≠ .node x.1 sl ∧ dst1 ≠ .node x.2 sl) (hdst2 : ∀ sl, dst2 ≠ .node lamId sl ∧ dst2 ≠ .node fk sl ∧ ∀ x ∈ xs, dst2 ≠ .node x.1 sl ∧ dst2 ≠ .node x.2 sl) (hdstL : ∀ sl, dstL ≠ .node lamId sl ∧ dstL ≠ .node fk sl ∧ ∀ x ∈ xs, dstL ≠ .node x.1 sl ∧ dstL ≠ .node x.2 sl) :
    let l0 := net.nextId; let l1 := net.nextId + 1
    ∃ (sched : List (Nat × Nat)) (xs0 xs1 : List (Nat × Nat)) (netF : OpNet) (pns : List (Option PNKind)), runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧ pns.count (some .comm) = xs.length ∧ xs0.length = xs.length ∧ xs1.length = xs.length ∧ CleanOpState netF ∧ net.nextId + 4 ≤ netF.nextId ∧ ValidNBH1LoopTrace net sched ∧ CleanLamBetaDChain netF l0 dst1 xs0 ∧ CleanLamBetaDChain netF l1 dst2 xs1 ∧ (∀ x ∈ xs0, net.nextId + 4 ≤ x.1 ∧ net.nextId + 4 ≤ x.2) ∧ (∀ x ∈ xs1, net.nextId + 4 ≤ x.1 ∧ net.nextId + 4 ≤ x.2) ∧ (∀ x ∈ xs0, ∀ y ∈ xs1, x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2) ∧ CleanLoopGadget netF lid dstL ∧ (∀ nd ∈ net.nodes, nd.id ≠ lamId → nd.id ≠ fk → (∀ x ∈ xs, nd.id ≠ x.1 ∧ nd.id ≠ x.2) → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lamId sl ∧ e.dst ≠ .node lamId sl ∧ e.src ≠ .node fk sl ∧ e.dst ≠ .node fk sl ∧ ∀ x ∈ xs, e.src ≠ .node x.1 sl ∧ e.dst ≠ .node x.1 sl ∧ e.src ≠ .node x.2 sl ∧ e.dst ≠ .node x.2 sl) →
        e ∈ netF.wires) := by
  obtain ⟨uL, huLm, huLid, huLt⟩ := hL.hasLam; obtain ⟨w0, hw0m⟩ := hL.hasW0; obtain ⟨uF, huFm, huFid, huFt, huFfp⟩ := hF; obtain ⟨wf1, hwf1m⟩ := hF1; obtain ⟨wf2, hwf2m⟩ := hF2; obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop.hasL; obtain ⟨wLp0, hwLp0m⟩ := hLoop.hasW0; obtain ⟨wLpL, hwLpLm, hwLpLok⟩ := hLoop.hasWL; obtain ⟨wHead, hwHead⟩ := betaDChain_headWire hL.chain; have hExTail : ∀ (ys : List (Nat × Nat)) (src : PortEndpoint) (Pin : PosHomeo), ys ≠ [] → BetaDChain net src (.node lamId .p2) Pin PosHomeo.id ys →
      ∃ x ∈ ys, ∃ wTail : PosHomeo, ⟨.node x.2 .p2, .node lamId .p2, wTail⟩ ∈ net.wires := by
    intro ys; induction ys with
    | nil => intro _ _ h; exact False.elim (h rfl)
    | cons hd tl iht =>
      intro src Pin _ hC'; rcases hd with ⟨d, a⟩
      rcases hC' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htl⟩
      cases tl with
      | nil => rcases htl with ⟨wT, hwT, _⟩; exact ⟨(d, a), List.mem_cons_self .., wT, hwT⟩
      | cons nxt r => obtain ⟨x, hx, wT, hwT⟩ := iht (.node a .p2) _ (List.cons_ne_nil _ _) htl; exact ⟨x, List.mem_cons_of_mem _ hx, wT, hwT⟩
  obtain ⟨xLast, hxLast, wTail, hwTail⟩ := hExTail xs (.node lamId .p1) PosHomeo.id hNeXs hL.chain; have hHeadNe : betaDChainNextDst (.node lamId .p2) xs ≠ .node lamId .p1 ∧ betaDChainNextDst (.node lamId .p2) xs ≠ .node lamId .p2 ∧ betaDChainNextDst (.node lamId .p2) xs ≠ .node fk .p1 ∧
      betaDChainNextDst (.node lamId .p2) xs ≠ .node fk .p2 := by
    cases xs with
    | nil => exact False.elim (hNeXs rfl)
    | cons hd _ => simp only [betaDChainNextDst]; exact ep4_s (hL.notIn hd (List.mem_cons_self ..)).1.symm (hfkNe.2 hd (List.mem_cons_self ..)).1.symm
  let N := net.nextId; have hS1 := step_dupLam_clean hC lamId fk uL uF ⟨.node lamId .p0, .node fk .p0, w0⟩
    huLm huFm hw0m huLid huFid huLt huFt rfl rfl hwHead hwTail hwf1m hwf2m
    hHeadNe (ep4_s (hL.notIn xLast hxLast).2.symm (hfkNe.2 xLast hxLast).2.symm)
    ⟨(hdst1 .p1).1, (hdst1 .p2).1, (hdst1 .p1).2.1, (hdst1 .p2).2.1⟩
    ⟨(hdst2 .p1).1, (hdst2 .p2).1, (hdst2 .p1).2.1, (hdst2 .p2).2.1⟩
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hl0m1, hl1m1, hfPm1, hfNm1, hnd1, hl0w1, hl1w1, hfPhead1, htailfN1, hl0fP1, hl1fP1, hfNl01, hfNl11, hkeep1⟩; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net lamId fk).1 = net1 at *
  have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpLm hwLpLok) lamId fk := by
    refine ValidNBH1StepLoop.dupLam uL uF _ hfu1 hfv1 hfm1 huLt huFt (Or.inr ?_) (Or.inr ?_) <;>
      simp [singleLoopCert, hlidNe.2.1.symm]
  have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lamId sl ∧ e.dst ≠ .node lamId sl ∧ e.src ≠ .node fk sl ∧ e.dst ≠ .node fk sl) → e ∈ net1.wires := fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hltXs := betaDChain_lt hC.wf hL.chain; have hltLp : lid < N := huLpid ▸ hC.wf.idLt uLp huLpm; have hLoop1 : CleanLoopGadget net1 lid dstL := ⟨⟨uLp, hnd1 uLp huLpm (huLpid ▸ hlidNe.1) (huLpid ▸ hlidNe.2.1), huLpid, huLpt⟩, ⟨wLp0, hkeep1_ex _ hwLp0m (fun sl => ⟨endpoint_ne_of_id_ne hlidNe.1, (hdstL sl).1, endpoint_ne_of_id_ne hlidNe.2.1, (hdstL sl).2.1⟩)⟩, ⟨wLpL, hkeep1_ex _ hwLpLm (ep4_w hlidNe.1 hlidNe.1 hlidNe.2.1 hlidNe.2.1), hwLpLok⟩⟩
  have hCh1 : BetaDChain net1 (.node (N + 2) .p0) (.node (N + 3) .p0) PosHomeo.id PosHomeo.id xs := by
    refine betaDChain_remap hL.chain (pointwiseEq_refl _) ?_ ?_ (fun x hx sl => ⟨endpoint_ne_of_id_ne (ne_add_lt (hltXs x hx).1 2), endpoint_ne_of_id_ne (ne_add_lt (hltXs x hx).2 2)⟩) (fun x hx sl => ⟨endpoint_ne_of_id_ne (ne_add_lt (hltXs x hx).1 3), endpoint_ne_of_id_ne (ne_add_lt (hltXs x hx).2 3)⟩)
      (fun x hx nd hnd h => hnd1 nd hnd (by rcases h with h | h <;> rw [h]; exact (hL.notIn x hx).1.symm; exact (hL.notIn x hx).2.symm)
        (by rcases h with h | h <;> rw [h]; exact (hfkNe.2 x hx).1.symm; exact (hfkNe.2 x hx).2.symm))
      (fun e he ⟨x, hx, sl1, hs⟩ ⟨y, hy, sl2, hd⟩ => hkeep1_ex e he (fun sl =>
        ⟨by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hL.notIn x hx).1.symm | exact (hL.notIn x hx).2.symm), by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hL.notIn y hy).1.symm | exact (hL.notIn y hy).2.symm), by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hfkNe.2 x hx).1.symm | exact (hfkNe.2 x hx).2.symm),
         by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hfkNe.2 y hy).1.symm | exact (hfkNe.2 y hy).2.symm)⟩))
    · intro w hw; have heq := hC.pl.1 _ hw _ hwHead rfl; cases heq
      cases xs with
      | nil => exact False.elim (hNeXs rfl)
      | cons _ _ => exact ⟨PosHomeo.comp PosHomeo.id wHead, hfPhead1, fun _ => rfl⟩
    · intro lastSrc w _ hw _; have heq := hC.pl.2 _ hw _ hwTail rfl; cases heq; exact ⟨PosHomeo.comp wTail PosHomeo.id, htailfN1, fun _ => rfl⟩
  let wFan := dupLamFan uF.fanWire w0; let p : PosRat := wFan.fwd PosRat.one; have hpGt1 : PosRat.one < p := (by have hpt : p = PosRat.addNat 1 (w0.bwd uF.fanPt) := (by change (liftHomeo (PosHomeo.comp uF.fanWire w0.inv)).fwd (genx.fwd PosRat.one) = _; rw [genx_eval_ge_one (PosRat.le_refl _), liftHomeo_eval_addNat_one]; rfl); rw [hpt]; exact PosRat.one_lt_addNat_one _); have hPush := pushFPThroughBetaDChain xs hC1 (fP := N + 2) (fN := N + 3) (lid := lid) (s0 := .node N .p1) (s1 := .node (N + 1) .p1) (t0 := .node N .p2) (t1 := .node (N + 1) .p2) (dstL := dstL) (P_in := PosHomeo.id) (p := p) hLoop1 hfPm1 rfl rfl rfl hpGt1 hfNm1 rfl rfl rfl (nat_ne_add rfl) ⟨ne_lt_add hltLp 2, ne_lt_add hltLp 3⟩
    hl0fP1 (fun _ => rfl) hl1fP1 (fun _ => rfl) hfNl01 hfNl11
    (fun x hx => let hlt := hltXs x hx; let hl := hlidNe.2.2 x hx
      ⟨ne_add_lt hlt.1 2, ne_add_lt hlt.2 2, ne_add_lt hlt.1 3, ne_add_lt hlt.2 3, hl.1, hl.2⟩)
    (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), endpoint_ne_of_id_ne (nat_ne_self_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_self_add rfl), endpoint_ne_of_id_ne (nat_ne_self_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), (fun h => Nat.not_lt_of_ge (Nat.le_add_right N 2) (by obtain ⟨_, hw⟩ := hLoop.hasW0; exact (hC.wf.wireLt _ hw).2 _ sl h)),
      (fun h => Nat.not_lt_of_ge (Nat.le_add_right N 3) (by obtain ⟨_, hw⟩ := hLoop.hasW0; exact (hC.wf.wireLt _ hw).2 _ sl h))⟩)
    (fun x hx sl => let hlt := hltXs x hx; let hdl := (hdstL sl).2.2 x hx
      ⟨endpoint_ne_of_id_ne (ne_self_lt hlt.1), endpoint_ne_of_id_ne (ne_self_lt hlt.2), endpoint_ne_of_id_ne (ne_add_lt hlt.1 1), endpoint_ne_of_id_ne (ne_add_lt hlt.2 1), endpoint_ne_of_id_ne (ne_self_lt hlt.1), endpoint_ne_of_id_ne (ne_self_lt hlt.2), endpoint_ne_of_id_ne (ne_add_lt hlt.1 1), endpoint_ne_of_id_ne (ne_add_lt hlt.2 1), hdl.1, hdl.2⟩)
    hCh1
  rcases hPush with ⟨schedP, xs0, xs1, netF, pnsP, hRunP, hCommP, hLen0, hLen1, hCF, hnidF, hTrP, hCh0, hCh1F, hRng0, hRng1, hDisj01, hLoopF, hndF, hkeepF⟩; rw [hnid1] at hnidF hRng0 hRng1; have hl0mF := hndF _ hl0m1 (nat_ne_self_add rfl) (nat_ne_self_add rfl) (fun x hx => ⟨ne_self_lt (hltXs x hx).1, ne_self_lt (hltXs x hx).2⟩); have hl1mF := hndF _ hl1m1 (nat_ne_add rfl) (nat_ne_add rfl) (fun x hx => ⟨ne_add_lt (hltXs x hx).1 1, ne_add_lt (hltXs x hx).2 1⟩); have hl0wF := hkeepF _ hl0w1 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireDst_ne_add hC.wf hwf1m 2 sl, endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireDst_ne_add hC.wf hwf1m 3 sl, fun x hx => ⟨endpoint_ne_of_id_ne (ne_self_lt (hltXs x hx).1), (hdst1 sl).2.2 x hx |>.1, endpoint_ne_of_id_ne (ne_self_lt (hltXs x hx).2), (hdst1 sl).2.2 x hx |>.2⟩⟩); have hl1wF := hkeepF _ hl1w1 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwf2m 2 sl, endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwf2m 3 sl, fun x hx => ⟨endpoint_ne_of_id_ne (ne_add_lt (hltXs x hx).1 1), (hdst2 sl).2.2 x hx |>.1, endpoint_ne_of_id_ne (ne_add_lt (hltXs x hx).2 1), (hdst2 sl).2.2 x hx |>.2⟩⟩)
  refine ⟨(lamId, fk) :: schedP, xs0, xs1, netF, none :: pnsP, by rw [runOpSched_step hnet1 hpn1, hRunP], by simp only [List.count_cons, show (none == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, hCommP]; omega, hLen0, hLen1, hCF, hnidF, validTrace_step hnet1 (singleLoopCert hC hwLpLm hwLpLok) hV1 hTrP, ⟨⟨_, hl0mF, rfl, rfl⟩, ⟨_, hl0wF⟩, fun x hx => let hr := hRng0 x hx; ⟨by omega, by omega⟩, hCh0⟩, ⟨⟨_, hl1mF, rfl, rfl⟩, ⟨_, hl1wF⟩, fun x hx => let hr := hRng1 x hx; ⟨by omega, by omega⟩, hCh1F⟩, hRng0, hRng1, hDisj01, hLoopF, fun nd hnd h1 h2 hxs => let hlt := hC.wf.idLt nd hnd
            hndF nd (hnd1 nd hnd h1 h2) (ne_lt_add hlt 2) (ne_lt_add hlt 3) hxs, fun e he hall => let hlt := hC.wf.wireLt e he
            hkeepF e (hkeep1_ex e he (fun sl => ⟨(hall sl).1, (hall sl).2.1, (hall sl).2.2.1, (hall sl).2.2.2.1⟩))
              (fun sl => ⟨nat_wireLt_src_ne_add hlt 2 sl, nat_wireLt_dst_ne_add hlt 2 sl, nat_wireLt_src_ne_add hlt 3 sl, nat_wireLt_dst_ne_add hlt 3 sl, (hall sl).2.2.2.2⟩)⟩
private def lamBetaDSpineNextDst (topDst : PortEndpoint) : List (Nat × List (Nat × Nat) × Nat) → PortEndpoint
  | [] => topDst
  | (_, _, nextApp) :: _ => .node nextApp .p1
private def EvalLamBetaDSpine (WPred : PosHomeo → Prop) (net : OpNet) (topDst : PortEndpoint) : List (Nat × List (Nat × Nat) × Nat) → Prop
  | [] => True
  | (lamId, xs, appId) :: rest =>
    let nextDst := lamBetaDSpineNextDst topDst rest
    CleanLamBetaDChain net lamId (.node appId .p0) xs ∧ (∃ uA ∈ net.nodes, uA.id = appId ∧ uA.tag = .negTag .app) ∧ (∃ wOut : PosHomeo, ⟨.node appId .p2, nextDst, wOut⟩ ∈ net.wires ∧ WPred wOut) ∧ (appId ≠ lamId ∧ ∀ x ∈ xs, appId ≠ x.1 ∧ appId ≠ x.2) ∧ (∀ sl, nextDst ≠ .node lamId sl ∧ nextDst ≠ .node appId sl ∧ ∀ x ∈ xs, nextDst ≠ .node x.1 sl ∧ nextDst ≠ .node x.2 sl) ∧ (∀ y ∈ rest, lamId ≠ y.1 ∧ lamId ≠ y.2.2 ∧ (∀ z ∈ y.2.1, lamId ≠ z.1 ∧ lamId ≠ z.2) ∧ appId ≠ y.1 ∧ appId ≠ y.2.2 ∧ (∀ z ∈ y.2.1, appId ≠ z.1 ∧ appId ≠ z.2) ∧ ∀ x ∈ xs, x.1 ≠ y.1 ∧ x.1 ≠ y.2.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2.2 ∧ ∀ z ∈ y.2.1, x.1 ≠ z.1 ∧ x.1 ≠ z.2 ∧ x.2 ≠ z.1 ∧ x.2 ≠ z.2) ∧ EvalLamBetaDSpine WPred net topDst rest
private theorem evalLamBetaDSpine_preserve {WPred : PosHomeo → Prop} {net net' : OpNet} {topDst : PortEndpoint} {gs : List (Nat × List (Nat × Nat) × Nat)} (hSp : EvalLamBetaDSpine WPred net topDst gs) (hNd : ∀ g ∈ gs, ∀ nd ∈ net.nodes, (nd.id = g.1 ∨ nd.id = g.2.2 ∨ ∃ x ∈ g.2.1, nd.id = x.1 ∨ nd.id = x.2) → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, (∃ g ∈ gs, ∃ sl, e.src = .node g.1 sl ∨ e.src = .node g.2.2 sl ∨ ∃ x ∈ g.2.1, e.src = .node x.1 sl ∨ e.src = .node x.2 sl) → (e.dst = topDst ∨ ∃ g ∈ gs, ∃ sl, e.dst = .node g.1 sl ∨ e.dst = .node g.2.2 sl ∨ ∃ x ∈ g.2.1, e.dst = .node x.1 sl ∨ e.dst = .node x.2 sl) → e ∈ net'.wires) : EvalLamBetaDSpine WPred net' topDst gs := by
  induction gs with
  | nil => trivial
  | cons hd rest ih =>
    rcases hd with ⟨lamId, xs, appId⟩; rcases hSp with ⟨hL, ⟨uA, huA, huAid, huAt⟩, ⟨wOut, hwOut, hwPred⟩, hneA, hneN, hdisj, hrest⟩; have hL' : CleanLamBetaDChain net' lamId (.node appId .p0) xs := cleanLamBetaDChain_preserve hL (fun nd hnd h => hNd (lamId, xs, appId) (List.mem_cons_self ..) nd hnd (by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inr h)))
        (fun e he ⟨sl1, hs⟩ hd => hW e he ⟨(lamId, xs, appId), List.mem_cons_self .., sl1, by rcases hs with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩
          (Or.inr (by rcases hd with h | ⟨sl2, hd2⟩
                      · exact ⟨(lamId, xs, appId), List.mem_cons_self .., .p0, Or.inr (Or.inl h)⟩
                      · exact ⟨(lamId, xs, appId), List.mem_cons_self .., sl2, by rcases hd2 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)⟩)))
    have hwOut' : ⟨.node appId .p2, lamBetaDSpineNextDst topDst rest, wOut⟩ ∈ net'.wires := by
      cases rest with
      | nil => exact hW _ hwOut ⟨(lamId, xs, appId), List.mem_cons_self .., .p2, Or.inr (Or.inl rfl)⟩ (Or.inl rfl)
      | cons nxt _ => exact hW _ hwOut ⟨(lamId, xs, appId), List.mem_cons_self .., .p2, Or.inr (Or.inl rfl)⟩ (Or.inr ⟨nxt, List.mem_cons_of_mem _ (List.mem_cons_self ..), .p1, Or.inr (Or.inl rfl)⟩)
    refine ⟨hL', ⟨uA, hNd (lamId, xs, appId) (List.mem_cons_self ..) uA huA (Or.inr (Or.inl huAid)), huAid, huAt⟩, ⟨wOut, hwOut', hwPred⟩, hneA, hneN, hdisj, ih hrest (fun g hg => hNd g (List.mem_cons_of_mem _ hg)) (fun e he ⟨g, hg, sl, hs⟩ hd => hW e he ⟨g, List.mem_cons_of_mem _ hg, sl, hs⟩ (hd.imp id (fun ⟨g2, hg2, sl2, hdg⟩ => ⟨g2, List.mem_cons_of_mem _ hg2, sl2, hdg⟩)))⟩
private theorem evalLamBetaDSpine_append_singleton {WPred : PosHomeo → Prop} {net : OpNet} {topDst : PortEndpoint} {gs : List (Nat × List (Nat × Nat) × Nat)} {lamT appT : Nat} {xsT : List (Nat × Nat)} (hSp : EvalLamBetaDSpine WPred net (.node appT .p1) gs) (hL : CleanLamBetaDChain net lamT (.node appT .p0) xsT) (hA : ∃ uA ∈ net.nodes, uA.id = appT ∧ uA.tag = .negTag .app) (hOut : ∃ wOut : PosHomeo, ⟨.node appT .p2, topDst, wOut⟩ ∈ net.wires ∧ WPred wOut) (hneA : appT ≠ lamT ∧ ∀ x ∈ xsT, appT ≠ x.1 ∧ appT ≠ x.2) (hneTop : ∀ sl, topDst ≠ .node lamT sl ∧ topDst ≠ .node appT sl ∧ ∀ x ∈ xsT, topDst ≠ .node x.1 sl ∧ topDst ≠ .node x.2 sl) (hdisj : ∀ g ∈ gs, g.1 ≠ lamT ∧ g.1 ≠ appT ∧ (∀ z ∈ xsT, g.1 ≠ z.1 ∧ g.1 ≠ z.2) ∧ g.2.2 ≠ lamT ∧ g.2.2 ≠ appT ∧ (∀ z ∈ xsT, g.2.2 ≠ z.1 ∧ g.2.2 ≠ z.2) ∧ ∀ x ∈ g.2.1, x.1 ≠ lamT ∧ x.1 ≠ appT ∧ x.2 ≠ lamT ∧ x.2 ≠ appT ∧ ∀ z ∈ xsT, x.1 ≠ z.1 ∧ x.1 ≠ z.2 ∧ x.2 ≠ z.1 ∧ x.2 ≠ z.2) : EvalLamBetaDSpine WPred net topDst (gs ++ [(lamT, xsT, appT)]) := by
  induction gs with
  | nil => exact ⟨hL, hA, hOut, hneA, hneTop, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  | cons hd rest ih =>
    rcases hd with ⟨lamId, xs, appId⟩; rcases hSp with ⟨hL0, hA0, hOut0, hneA0, hneN0, hdisj0, hrest⟩; have hDhd := hdisj (lamId, xs, appId) (List.mem_cons_self ..); have hdisj' : ∀ y ∈ rest ++ [(lamT, xsT, appT)], lamId ≠ y.1 ∧ lamId ≠ y.2.2 ∧ (∀ z ∈ y.2.1, lamId ≠ z.1 ∧ lamId ≠ z.2) ∧ appId ≠ y.1 ∧ appId ≠ y.2.2 ∧ (∀ z ∈ y.2.1, appId ≠ z.1 ∧ appId ≠ z.2) ∧ ∀ x ∈ xs, x.1 ≠ y.1 ∧ x.1 ≠ y.2.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2.2 ∧
          ∀ z ∈ y.2.1, x.1 ≠ z.1 ∧ x.1 ≠ z.2 ∧ x.2 ≠ z.1 ∧ x.2 ≠ z.2 := by
      intro y hy; rcases List.mem_append.mp hy with hyr | hyt
      · exact hdisj0 y hyr
      · simp only [List.mem_singleton] at hyt; subst hyt; exact hDhd
    cases rest with
    | nil => exact ⟨hL0, hA0, hOut0, hneA0, hneN0, hdisj', ih hrest (fun g hg => hdisj g (List.mem_cons_of_mem _ hg))⟩
    | cons _ _ => exact ⟨hL0, hA0, hOut0, hneA0, hneN0, hdisj', ih hrest (fun g hg => hdisj g (List.mem_cons_of_mem _ hg))⟩
private theorem evalLamBetaDSpine_lt {WPred : PosHomeo → Prop} {net : OpNet} (hW : OpNetFreshWF net) {topDst : PortEndpoint} {gs : List (Nat × List (Nat × Nat) × Nat)} (hSp : EvalLamBetaDSpine WPred net topDst gs) : ∀ g ∈ gs, g.1 < net.nextId ∧ g.2.2 < net.nextId ∧ ∀ x ∈ g.2.1, x.1 < net.nextId ∧ x.2 < net.nextId := by
  induction gs with
  | nil => intro _ h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨lamId, xs, appId⟩; rcases hSp with ⟨hL, ⟨uA, huA, huAid, _⟩, _, _, _, _, hrest⟩; obtain ⟨uL, huL, huLid, _⟩ := hL.hasLam; intro g hg; rcases List.mem_cons.mp hg with rfl | hgr
    · exact ⟨huLid ▸ hW.idLt uL huL, huAid ▸ hW.idLt uA huA, betaDChain_lt hW hL.chain⟩
    · exact ih hrest g hgr
private theorem macro_applyBetaD_to_loop_step3 {net : OpNet} (hC : CleanOpState net) {dId aId lid : Nat} {nextDst : PortEndpoint} (hLoop : CleanLoopGadget net lid (.node dId .p0)) (hdNeA : dId ≠ aId) (hlidNe : lid ≠ dId ∧ lid ≠ aId) (hD : ∃ uD ∈ net.nodes, uD.id = dId ∧ uD.tag = .negTag .dupNeg) (hA : ∃ uA ∈ net.nodes, uA.id = aId ∧ uA.tag = .negTag .app) (hu1 : ∃ w1 : PosHomeo, ⟨.node dId .p1, .node aId .p0, w1⟩ ∈ net.wires) (hu2 : ∃ w2 : PosHomeo, ⟨.node dId .p2, .node aId .p1, w2⟩ ∈ net.wires) (hwOut : ∃ wOut : PosHomeo, ⟨.node aId .p2, nextDst, wOut⟩ ∈ net.wires) (hnext : ∀ id ∈ [dId, aId, lid], ∀ sl, nextDst ≠ .node id sl) :
    let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3; let sched : List (Nat × Nat) := [(lid, dId), (fP, fN), (l0, aId)]
    ∃ net' : OpNet, runOpSched (fun _ => nativeBetaBridge) net sched = (net', [none, some .ann, none]) ∧ CleanOpState net' ∧ net'.nextId = net.nextId + 4 ∧ ValidNBH1LoopTrace net sched ∧ CleanLoopGadget net' l1 nextDst ∧ (∀ nd ∈ net.nodes, nd.id ≠ dId → nd.id ≠ aId → nd.id ≠ lid → nd ∈ net'.nodes) ∧
      (∀ e ∈ net.wires, (∀ id ∈ [dId, aId, lid], ∀ sl, e.src ≠ .node id sl ∧ e.dst ≠ .node id sl) → e ∈ net'.wires) := by
  obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop.hasL; obtain ⟨wLp0, hwLp0m⟩ := hLoop.hasW0; obtain ⟨wLpL, hwLpLm, hwLpLok⟩ := hLoop.hasWL; obtain ⟨uD, huDm, huDid, huDt⟩ := hD; obtain ⟨uA, huAm, huAid, huAt⟩ := hA; obtain ⟨w1, hw1m⟩ := hu1; obtain ⟨w2, hw2m⟩ := hu2; obtain ⟨wOut, hwOutm⟩ := hwOut; have hltA : aId < net.nextId := huAid ▸ hC.wf.idLt uA huAm; let N := net.nextId; have hS1 := step_dupLoopLam_clean hC lid dId uLp uD ⟨.node lid .p0, .node dId .p0, wLp0⟩
    huLpm huDm hwLp0m huLpid huDid huLpt huDt rfl rfl hwLpLm hw1m hw2m
    (ep4_s hlidNe.2.symm hdNeA.symm) (ep4_s hlidNe.2.symm hdNeA.symm)
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hl0m1, hl1m1, hfPm1, hfNm1, hnd1, hl0a_1, hl1a_1, hfPfN_1, hl0fP_1, hl1fP_1, hfNl0_1, hfNl1_1, hkeep1⟩; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net lid dId).1 = net1 at *
  have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpLm hwLpLok) lid dId := by
    refine ValidNBH1StepLoop.dupLoopLam uLp uD _ hfu1 hfv1 hfm1 huLpt huDt (by simp [singleLoopCert]) (by simp [singleLoopCert]) (Or.inr ?_) (Or.inr ?_) <;>
      simp [singleLoopCert, hlidNe.1.symm]
  have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lid sl ∧ e.dst ≠ .node lid sl ∧ e.src ≠ .node dId sl ∧ e.dst ≠ .node dId sl) → e ∈ net1.wires := fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have huAm1 := hnd1 uA huAm (huAid ▸ hlidNe.2.symm) (huAid ▸ hdNeA.symm)
  have hwOut1 := hkeep1_ex _ hwOutm (fun sl => ⟨endpoint_ne_of_id_ne hlidNe.2.symm, hnext lid (by simp) sl,
    endpoint_ne_of_id_ne hdNeA.symm, hnext dId (by simp) sl⟩)
  let wFan := dupLamFan uD.fanWire wLp0; let wLoopMid := PosHomeo.comp (PosHomeo.comp PosHomeo.id wLpL) PosHomeo.id; have hwLoopMidOk : H1Ok wLoopMid := h1Ok_comp_id_lr hwLpLok; have hAnn2 : wLoopMid.fwd (wFan.fwd PosRat.one) = wFan.fwd PosRat.one := (by have hfp : wFan.fwd PosRat.one = PosRat.addNat 1 (wLp0.bwd uD.fanPt) := (by change (liftHomeo (PosHomeo.comp uD.fanWire wLp0.inv)).fwd (genx.fwd PosRat.one) = _; rw [genx_eval_ge_one (PosRat.le_refl _), liftHomeo_eval_addNat_one]; rfl); exact hwLoopMidOk.1 (wFan.fwd PosRat.one) (hfp ▸ PosRat.le_of_lt (PosRat.one_lt_addNat_one _))); have hS2 := step_dupAnn_clean hC1 (N + 2) (N + 3) ⟨N + 2, .posTag .dupPos, uD.origin, wFan, uD.baseJ, FanStep.dupLam wLp0 :: uD.tower⟩ ⟨N + 3, .negTag .dupNeg, uD.origin, wFan, uD.baseJ, FanStep.dupLam wLp0 :: uD.tower⟩ ⟨.node (N + 2) .p0, .node (N + 3) .p0, wLoopMid⟩
    hfPm1 hfNm1 hfPfN_1 rfl rfl rfl rfl rfl rfl hAnn2 hl0fP_1 hl1fP_1 hfNl0_1 hfNl1_1
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl)) (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl)) (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
  rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hnd2, hl0loop2, hl1loop2, hkeep2⟩; generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 (N + 2) (N + 3)).1 = net2 at *; rw [hnid1] at hnid2; let Csplit := splitLoopCert (lid := lid) hC1
    (nat_ne_self_add rfl) (nat_ne_self_add rfl) (nat_ne_self_add rfl)
    (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)
    hfPfN_1 hwLoopMidOk hl0fP_1 hl1fP_1 hfNl0_1 hfNl1_1
  have hV2 : ValidNBH1StepLoop net1 Csplit (N + 2) (N + 3) := by
    refine ValidNBH1StepLoop.dupLoopAnn _ _ _ lid N (N + 1) hfu2 hfv2 hfm2 rfl rfl hAnn2 ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [Csplit, splitLoopCert, N, true_or, ↓reduceIte]
    · simp only [Csplit, splitLoopCert, N, or_true, ↓reduceIte]
    · simp only [Csplit, splitLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, or_true, true_or, ↓reduceIte]
    · simp only [Csplit, splitLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, or_true, ↓reduceIte]
    · simp only [Csplit, splitLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, or_true, eq_false (nat_ne_add_self rfl : N + 2 ≠ N), eq_false (nat_ne_add rfl : N + 2 ≠ N + 3),
        eq_false (nat_ne_add rfl : N + 2 ≠ N + 1), ↓reduceIte]
    · simp only [Csplit, splitLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, or_true, eq_false (nat_ne_add_self rfl : N + 3 ≠ N), eq_false (nat_ne_add rfl : N + 3 ≠ N + 2), eq_false (nat_ne_add rfl : N + 3 ≠ N + 1), ↓reduceIte]
  have hkeep2_ex : ∀ e ∈ net1.wires, (∀ sl, e.src ≠ .node (N + 2) sl ∧ e.dst ≠ .node (N + 2) sl ∧ e.src ≠ .node (N + 3) sl ∧ e.dst ≠ .node (N + 3) sl) → e ∈ net2.wires := fun e he h => hkeep2 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hl0m2 := (hnd2 _).mpr ⟨hl0m1, nat_ne_self_add rfl, nat_ne_self_add rfl⟩; have hl1m2 := (hnd2 _).mpr ⟨hl1m1, nat_ne_add rfl, nat_ne_add rfl⟩; have huAm2 := (hnd2 _).mpr ⟨huAm1, huAid ▸ ne_lt_add hltA 2, huAid ▸ ne_lt_add hltA 3⟩; have hl0a_2 := hkeep2_ex _ hl0a_1 (ep4_w (nat_ne_self_add rfl) (ne_lt_add hltA 2) (nat_ne_self_add rfl) (ne_lt_add hltA 3)); have hl1a_2 := hkeep2_ex _ hl1a_1 (ep4_w (nat_ne_add rfl) (ne_lt_add hltA 2) (nat_ne_add rfl) (ne_lt_add hltA 3)); have hwOut2 := hkeep2_ex _ hwOut1 (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_add hltA 2), nat_wireDst_ne_add hC.wf hwOutm 2 sl, endpoint_ne_of_id_ne (ne_lt_add hltA 3), nat_wireDst_ne_add hC.wf hwOutm 3 sl⟩); have hwLoopOutOk : H1Ok (PosHomeo.comp (PosHomeo.comp PosHomeo.id wLoopMid) PosHomeo.id) := h1Ok_comp_id_lr hwLoopMidOk; have hS3 := step_loopBeta_clean hC2 N aId ⟨N, .posTag .lam, 0, PosHomeo.id, 0, []⟩ uA ⟨.node N .p0, .node aId .p0, PosHomeo.comp wLp0 w1⟩
    hl0m2 huAm2 hl0a_2 rfl huAid rfl huAt rfl rfl hl0loop2 hl1a_2 hwOut2
    (ep4_s (nat_ne_add_self rfl) (ne_add_lt hltA 1))
    ⟨nat_wireDst_ne_self hC.wf hwOutm .p1, nat_wireDst_ne_self hC.wf hwOutm .p2, hnext aId (by simp) .p1, hnext aId (by simp) .p2⟩
  rcases hS3 with ⟨hfu3, hfv3, hfm3, hpn3, hC3, hnid3, hnd3, ⟨wOut3, hl1next3, _⟩, hkeep3⟩; generalize hnet3 : (stepOpNet (fun _ => nativeBetaBridge) net2 N aId).1 = net3 at *; rw [hnid2] at hnid3; let Ctwo := twoLoopCert hC2 (nat_ne_self_add rfl : N ≠ N + 1) hl0loop2 hwLoopOutOk hl1loop2 hwLoopOutOk
  have hV3 : ValidNBH1StepLoop net2 Ctwo N aId := by
    refine ValidNBH1StepLoop.offLoopBeta _ uA _ hfu3 hfv3 hfm3 rfl huAt
      (by simp [Ctwo, twoLoopCert]) (by simp [Ctwo, twoLoopCert]) ?_ ?_ ?_
    · simp only [Ctwo, twoLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (ne_lt_self hltA), eq_false (ne_lt_add hltA 1), ↓reduceIte]
    · simp only [Ctwo, twoLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (ne_lt_self hltA), eq_false (ne_lt_add hltA 1), ↓reduceIte]
    · intro ep h1 h2; unfold Ctwo twoLoopCert; dsimp only; rw [if_neg (by rintro (hc | hc); exact h1 hc; exact h2 hc)]
      split
      · exact fun hc => nat_ne_add_self rfl (SpineGauge.loop.inj hc)
      · intro hc; cases hc
  have hkeep3_ex : ∀ e ∈ net2.wires, (∀ sl, e.src ≠ .node N sl ∧ e.dst ≠ .node N sl ∧ e.src ≠ .node aId sl ∧ e.dst ≠ .node aId sl) → e ∈ net3.wires := fun e he h => hkeep3 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hl1loop3 := hkeep3_ex _ hl1loop2 (ep4_w (nat_ne_add_self rfl) (nat_ne_add_self rfl) (ne_add_lt hltA 1) (ne_add_lt hltA 1)); have hRun3 : runOpSched (fun _ => nativeBetaBridge) net [(lid, dId), (N + 2, N + 3), (N, aId)] = (net3, [none, some .ann, none]) := by rw [runOpSched_step hnet1 hpn1, runOpSched_step hnet2 hpn2, runOpSched_step hnet3 hpn3]; rfl
  refine ⟨net3, hRun3, hC3, hnid3, validTrace_step hnet1 (singleLoopCert hC hwLpLm hwLpLok) hV1 (validTrace_step hnet2 Csplit hV2 (validTrace_step hnet3 Ctwo hV3 ⟨singleLoopCert hC3 hl1loop3 hwLoopOutOk⟩)), ⟨⟨_, (hnd3 _).mpr ⟨hl1m2, nat_ne_add_self rfl, ne_add_lt hltA 1⟩, rfl, rfl⟩, ⟨wOut3, hl1next3⟩, ⟨_, hl1loop3, hwLoopOutOk⟩⟩, fun nd hnd hd ha hl =>
            let hlt := hC.wf.idLt nd hnd
            (hnd3 nd).mpr ⟨(hnd2 nd).mpr ⟨hnd1 nd hnd hl hd, ne_lt_add hlt 2, ne_lt_add hlt 3⟩, ne_lt_self hlt, ha⟩, fun e he hne =>
            let hlt := hC.wf.wireLt e he; let h1 := hkeep1_ex e he (fun sl => ⟨(hne lid (by simp) sl).1, (hne lid (by simp) sl).2, (hne dId (by simp) sl).1, (hne dId (by simp) sl).2⟩); let h2 := hkeep2_ex e h1 (fun sl => ⟨nat_wireLt_src_ne_add hlt 2 sl, nat_wireLt_dst_ne_add hlt 2 sl, nat_wireLt_src_ne_add hlt 3 sl, nat_wireLt_dst_ne_add hlt 3 sl⟩)
            hkeep3_ex e h2 (fun sl => ⟨nat_wireLt_src_ne_self hlt sl, nat_wireLt_dst_ne_self hlt sl,
              (hne aId (by simp) sl).1, (hne aId (by simp) sl).2⟩)⟩
private theorem evalBetaDChain_to_loop (xs : List (Nat × Nat)) : ∀ {net : OpNet}, CleanOpState net → ∀ (lid : Nat) (outDst : PortEndpoint), (∃ uL ∈ net.nodes, uL.id = lid ∧ uL.tag = .posTag .lam) → (∃ wL : PosHomeo, ⟨.node lid .p1, .node lid .p2, wL⟩ ∈ net.wires ∧ H1Ok wL) → (∀ x ∈ xs, lid ≠ x.1 ∧ lid ≠ x.2) → (∀ sl, outDst ≠ .node lid sl) → BetaDChainRaw net (.node lid .p0) outDst xs → ∃ (sched : List (Nat × Nat)) (finalId : Nat) (netF : OpNet) (pns : List (Option PNKind)), runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧ pns.count (some .comm) = 0 ∧ CleanOpState netF ∧ net.nextId ≤ netF.nextId ∧ (finalId = lid ∨ net.nextId ≤ finalId) ∧ ValidNBH1LoopTrace net sched ∧ CleanLoopGadget netF finalId outDst ∧ (∀ nd ∈ net.nodes, nd.id ≠ lid → (∀ x ∈ xs, nd.id ≠ x.1 ∧ nd.id ≠ x.2) → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lid sl ∧ e.dst ≠ .node lid sl ∧ ∀ x ∈ xs, e.src ≠ .node x.1 sl ∧ e.dst ≠ .node x.1 sl ∧ e.src ≠ .node x.2 sl ∧ e.dst ≠ .node x.2 sl) → e ∈ netF.wires) := by
  induction xs with
  | nil =>
    intro net hC lid outDst hLam hLoopW _ _ hCh; rcases hCh with ⟨w0, hw0⟩; obtain ⟨_, heL, hwL⟩ := hLoopW
    exact ⟨[], lid, net, [], rfl, rfl, hC, Nat.le_refl _, Or.inl rfl, ⟨singleLoopCert hC heL hwL⟩,
      ⟨hLam, ⟨w0, hw0⟩, ⟨_, heL, hwL⟩⟩, fun _ h _ _ => h, fun _ h _ => h⟩
  | cons hd rest ih =>
    intro net hC lid outDst hLam hLoopW hLidXs hOutLid hCh; rcases hd with ⟨dId, aId⟩
    rcases hCh with ⟨hdNeA, uD, huD, huDid, huDt, uA, huA, huAid, huAt, eIn, u1, u2, heIn, hu1, hu2, hneIO, hRestDisj, hRest⟩; obtain ⟨wOut, hwOut⟩ := betaDChainRaw_headWire hRest; have hHdLid := hLidXs (dId, aId) (List.mem_cons_self ..)
    have hNextNe : ∀ id ∈ [dId, aId, lid], ∀ sl, betaDChainNextDst outDst rest ≠ .node id sl := by
      intro id hid sl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
      cases rest with
      | nil =>
        simp only [betaDChainNextDst]; rcases hid with rfl | rfl | rfl
        · exact (hneIO sl).2.2.1
        · exact (hneIO sl).2.2.2
        · exact hOutLid sl
      | cons nxt _ =>
        simp only [betaDChainNextDst]; have hR := hRestDisj nxt (List.mem_cons_self ..); have hL := hLidXs nxt (List.mem_cons_of_mem _ (List.mem_cons_self ..)); rcases hid with rfl | rfl | rfl
        · exact endpoint_ne_of_id_ne hR.1.symm
        · exact endpoint_ne_of_id_ne hR.2.2.1.symm
        · exact endpoint_ne_of_id_ne hL.1.symm
    have hStep3 := macro_applyBetaD_to_loop_step3 hC (nextDst := betaDChainNextDst outDst rest) ⟨hLam, ⟨eIn, heIn⟩, hLoopW⟩ hdNeA hHdLid ⟨uD, huD, huDid, huDt⟩ ⟨uA, huA, huAid, huAt⟩ ⟨u1, hu1⟩ ⟨u2, hu2⟩ ⟨wOut, hwOut⟩ hNextNe; let sched3 : List (Nat × Nat) := [(lid, dId), (net.nextId + 2, net.nextId + 3), (net.nextId, aId)]; rcases hStep3 with ⟨net1, hRun3, hC1, hnid1, hTr3, hLoop1, hnd1, hkeep1⟩
    have hltRest := betaDChainRaw_lt hC.wf hRest; have hRest1 : BetaDChainRaw net1 (.node (net.nextId + 1) .p0) outDst rest := betaDChainRaw_preserve hRest (fun _ _ => hLoop1.hasW0) (fun x hx sl => ⟨endpoint_ne_of_id_ne (ne_add_lt (hltRest x hx).1 1), endpoint_ne_of_id_ne (ne_add_lt (hltRest x hx).2 1)⟩)
        (fun x hx nd hnd h =>
          have hR := hRestDisj x hx; have hL := hLidXs x (List.mem_cons_of_mem _ hx)
          hnd1 nd hnd (by rcases h with h | h <;> rw [h]; exact hR.1.symm; exact hR.2.1.symm) (by rcases h with h | h <;> rw [h]; exact hR.2.2.1.symm; exact hR.2.2.2.symm)
            (by rcases h with h | h <;> rw [h]; exact hL.1.symm; exact hL.2.symm))
        (fun e he ⟨x, hx, sl1, hs⟩ hd => hkeep1 e he (fun id hid sl => by
          have hR := hRestDisj x hx; have hL := hLidXs x (List.mem_cons_of_mem _ hx); simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
          have hneS : e.src ≠ .node id sl := by
            rcases hs with h | h <;> rw [h] <;> rcases hid with rfl | rfl | rfl <;>
              exact endpoint_ne_of_id_ne (by first | exact hR.1.symm | exact hR.2.1.symm | exact hR.2.2.1.symm | exact hR.2.2.2.symm | exact hL.1.symm | exact hL.2.symm)
          have hneD : e.dst ≠ .node id sl := by
            rcases hd with h | ⟨y, hy, sl2, hdy⟩
            · rw [h]; rcases hid with rfl | rfl | rfl
              · exact (hneIO sl).2.2.1
              · exact (hneIO sl).2.2.2
              · exact hOutLid sl
            · have hRy := hRestDisj y hy; have hLy := hLidXs y (List.mem_cons_of_mem _ hy); rcases hdy with h | h <;> rw [h] <;> rcases hid with rfl | rfl | rfl <;>
                exact endpoint_ne_of_id_ne (by first | exact hRy.1.symm | exact hRy.2.1.symm | exact hRy.2.2.1.symm | exact hRy.2.2.2.symm | exact hLy.1.symm | exact hLy.2.symm)
          exact ⟨hneS, hneD⟩))
    have hOutNe1 : ∀ sl, outDst ≠ .node (net.nextId + 1) sl := by
      intro sl h; cases rest with
      | nil => exact nat_wireDst_ne_add hC.wf hwOut 1 sl h
      | cons _ _ =>
        have hltO : ∀ (ys : List (Nat × Nat)) (src : PortEndpoint),
            BetaDChainRaw net src outDst ys → ∀ id sl, outDst = .node id sl → id < net.nextId := by
          intro ys; induction ys with
          | nil => intro src hR'; rcases hR' with ⟨_, hw⟩; exact (hC.wf.wireLt _ hw).2
          | cons p r ihr => intro src hR'; rcases hR' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hR''⟩; exact ihr _ hR''
        exact Nat.not_lt_of_ge (Nat.le_add_right net.nextId 1) (hltO _ _ hRest _ sl h)
    have hRec := ih hC1 (net.nextId + 1) outDst hLoop1.hasL hLoop1.hasWL (fun x hx => ⟨ne_add_lt (hltRest x hx).1 1, ne_add_lt (hltRest x hx).2 1⟩) hOutNe1 hRest1; rcases hRec with ⟨schedR, finalId, netF, pnsR, hRunR, hCommR, hCF, hnidF, hFinRng, hTrR, hLoopF, hndF, hkeepF⟩
    refine ⟨sched3 ++ schedR, finalId, netF, [none, some .ann, none] ++ pnsR, runOpSched_append_pair hRun3 hRunR, by rw [count_comm_append, hCommR]; rfl, hCF, Nat.le_trans (Nat.le_add_right net.nextId 4) (hnid1 ▸ hnidF), Or.inr (by rcases hFinRng with rfl | hge; exact Nat.le_add_right net.nextId 1; exact Nat.le_trans (Nat.le_add_right net.nextId 4) (hnid1 ▸ hge)), validNBH1LoopTrace_append_pair hRun3 hTr3 hTrR, hLoopF, fun nd hnd hl hxs => let hlt := hC.wf.idLt nd hnd; let hHd := hxs (dId, aId) (List.mem_cons_self ..)
              hndF nd (hnd1 nd hnd hHd.1 hHd.2 hl) (ne_lt_add hlt 1) (fun x hx => hxs x (List.mem_cons_of_mem _ hx)), fun e he hall => let hlt := hC.wf.wireLt e he
              have he1 := hkeep1 e he (fun id hid sl => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hid; have hHd := (hall sl).2.2 (dId, aId) (List.mem_cons_self ..); rcases hid with rfl | rfl | rfl
                · exact ⟨hHd.1, hHd.2.1⟩
                · exact ⟨hHd.2.2.1, hHd.2.2.2⟩
                · exact ⟨(hall sl).1, (hall sl).2.1⟩)
              hkeepF e he1 (fun sl => ⟨nat_wireLt_src_ne_add hlt 1 sl, nat_wireLt_dst_ne_add hlt 1 sl, fun x hx => (hall sl).2.2 x (List.mem_cons_of_mem _ hx)⟩)⟩
private theorem compileOpRec_utChurch_any (k : Nat) (st : OpCompileState) (hOrig : 1 ≤ st.nextOrigin) :
    let c := st.nextId; let o := st.nextOrigin; let res := compileOpRec (utChurch (k + 1)) st
    res.1 = .port (.node c .p0) ∧ res.2.1 = [] ∧ res.2.2.nextId = c + 3 + 2 * k ∧ res.2.2.nextOrigin = o + k ∧ (∀ nd, nd ∈ res.2.2.nodes ↔ nd ∈ st.nodes ∨ nd = ⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨ nd = ⟨c + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨ (∃ j < k + 1, nd = ⟨c + 2 + j, .negTag .app, 0, PosHomeo.id, 0, []⟩) ∨ (∃ j < k, nd = ⟨c + 3 + k + j, .negTag .dupNeg, o + j, PosHomeo.id, 0, []⟩)) ∧ (∀ e, e ∈ res.2.2.wires ↔ e ∈ st.wires ∨ e = ⟨.node (c + 1) .p0, .node c .p2, PosHomeo.id⟩ ∨ e = ⟨.node (c + 2) .p2, .node (c + 1) .p2, PosHomeo.id⟩ ∨ e = ⟨.node (c + 1) .p1, .node (c + 2 + k) .p1, PosHomeo.id⟩ ∨ (∃ j < k, e = ⟨.node (c + 2 + j + 1) .p2, .node (c + 2 + j) .p1, PosHomeo.id⟩) ∨ e = ⟨.node c .p1, fanChainTarget (c + 3 + k) (c + 2) k, fanChainWeight k⟩ ∨ (∃ j < k, e = ⟨.node (c + 3 + k + j) .p1, .node (c + 2 + j) .p0, iterateHomeo genx 1⟩) ∨
      (∃ j < k, e = ⟨.node (c + 3 + k + j) .p2, fanChainTarget (c + 3 + k + j + 1) (c + 2 + j + 1) (k - 1 - j), fanChainWeight (k - 1 - j)⟩)) := by
  let c := st.nextId; let o := st.nextOrigin; let stL0 := (st.addNode (.posTag .lam) 0).1; let stL1 := (stL0.addNode (.posTag .lam) 0).1; have hstL0_nid : stL0.nextId = c + 1 := rfl; have hstL1_nid : stL1.nextId = c + 2 := rfl; have hstL1_orig : stL1.nextOrigin = o := rfl; have hBody := compileOpRec_utChurchBody k stL1; rcases hBody with ⟨hBp, hBenv, hBnid, hBorig, hBnds, hBws⟩
  let stBody := (compileOpRec (utChurchBody (k + 1)) stL1).2.2; have hstBody_nid : stBody.nextId = c + 3 + k := (by dsimp only [stBody]; rw [hBnid, hstL1_nid]; omega); have hstBody_orig : stBody.nextOrigin = o := (by dsimp only [stBody]; rw [hBorig, hstL1_orig]); let stAfter1 := (stBody.addWire (.node (c + 2) .p2) (.node (c + 1) .p2) PosHomeo.id).addWire
    (.node (c + 1) .p1) (.node (c + 2 + k) .p1) PosHomeo.id
  let stAfter0 := wireVarUsesOp (.node c .p1) (churchFUses (c + 2) k)
    (stAfter1.addWire (.node (c + 1) .p0) (.node c .p2) PosHomeo.id)
  rw [hstL1_nid] at hBp hBenv; have hCh : compileOpRec (utChurch (k + 1)) st = (.port (.node c .p0), [], stAfter0) := by simp only [utChurch, compileOpRec]; change (let r := compileOpRec (utChurchBody (k + 1)) stL1; _) = _; rw [hBp, hBenv, churchFEnv_filterMap_zero (c + 2) k, churchFEnv_filterMap_free (c + 2) k]; simp only [wireVarUsesOp, churchFUses_filterMap_zero (c + 2) k, churchFUses_filterMap_free (c + 2) k, iterateHomeo]; rfl
  have hWiresF := wireVarUsesOp_churchFUses k (.node c .p1) (c + 2) (stAfter1.addWire (.node (c + 1) .p0) (.node c .p2) PosHomeo.id) (by simp only [stAfter1, OpCompileState.addWire, hstBody_orig]; exact hOrig); rcases hWiresF with ⟨hF_nid, hF_orig, hF_nds, hF_ws⟩
  rw [hCh]; refine ⟨rfl, rfl, ?_, ?_, fun nd => ?_, fun e => ?_⟩
  · dsimp only [stAfter0]; rw [hF_nid]; simp only [stAfter1, OpCompileState.addWire, hstBody_nid]; omega
  · dsimp only [stAfter0]; rw [hF_orig]; simp only [stAfter1, OpCompileState.addWire, hstBody_orig]; rfl
  · dsimp only [stAfter0]; rw [hF_nds]; dsimp only [stAfter1, OpCompileState.addWire]; rw [hBnds, hstBody_nid, hstBody_orig, hstL1_nid]; simp only [stL1, stL0, OpCompileState.addNode, List.mem_cons]
    constructor
    · rintro (((rfl | rfl | hst) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hst
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩)))
    · rintro (hst | rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl (Or.inr (Or.inr hst)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨j, hj, rfl⟩
  · dsimp only [stAfter0]; rw [hF_ws]; simp only [stAfter1, OpCompileState.addWire, List.mem_cons]; rw [hBws, hstBody_nid, hstL1_nid]; simp only [stL1, stL0, OpCompileState.addNode]
    constructor
    · rintro ((rfl | rfl | rfl | hst | ⟨j, hj, rfl⟩) | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl hst
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))))))
    · rintro (hst | rfl | rfl | rfl | ⟨j, hj, rfl⟩ | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hst))))
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))
private theorem betaDChain_tail_wire {net : OpNet} {inSrc outDst : PortEndpoint} {P_in P_out : PosHomeo} {xs : List (Nat × Nat)} (hNe : xs ≠ []) (hCh : BetaDChain net inSrc outDst P_in P_out xs) : ∃ x ∈ xs, ∃ wTail : PosHomeo, ⟨.node x.2 .p2, outDst, wTail⟩ ∈ net.wires := by
  induction xs generalizing inSrc P_in with
  | nil => exact False.elim (hNe rfl)
  | cons hd rest ih =>
    rcases hd with ⟨d, a⟩; rcases hCh with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrest⟩
    cases rest with
    | nil => rcases hrest with ⟨wT, hwT, _⟩; exact ⟨(d, a), List.mem_cons_self .., wT, hwT⟩
    | cons _ _ => obtain ⟨x, hx, wT, hwT⟩ := ih (List.cons_ne_nil _ _) hrest; exact ⟨x, List.mem_cons_of_mem _ hx, wT, hwT⟩
private theorem betaDChain_scale_and_splice {net net' : OpNet} {inSrc1 inSrc' outDst1 outDst' : PortEndpoint} {P_in1 P_in' B : PosHomeo} {xs1 xs2 : List (Nat × Nat)} (hNe1 : xs1 ≠ []) (hCh1 : BetaDChain net inSrc1 outDst1 P_in1 PosHomeo.id xs1) (hBsub : B.fwd PosRat.one ≤ PosRat.one) (hHead : ∀ w, ⟨inSrc1, betaDChainNextDst outDst1 xs1, w⟩ ∈ net.wires → ∃ w', ⟨inSrc', betaDChainNextDst outDst' xs1, w'⟩ ∈ net'.wires ∧ PointwiseEq (PosHomeo.comp P_in' w') (PosHomeo.comp B.inv (PosHomeo.comp P_in1 w))) (hTailSplice : ∀ lastSrc wTail P_mid, ⟨lastSrc, outDst1, wTail⟩ ∈ net.wires → (∃ x ∈ xs1, lastSrc = .node x.2 .p2) → PointwiseEq (PosHomeo.comp P_mid wTail) B.inv → BetaDChain net' lastSrc outDst' P_mid PosHomeo.id xs2) (hInNe : ∀ x ∈ xs1, ∀ sl, inSrc' ≠ .node x.1 sl ∧ inSrc' ≠ .node x.2 sl) (hOutNe : ∀ x ∈ xs1, ∀ sl, outDst' ≠ .node x.1 sl ∧ outDst' ≠ .node x.2 sl) (hDisj12 : ∀ x ∈ xs1, ∀ y ∈ xs2, x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2) (hNd : ∀ x ∈ xs1, ∀ nd ∈ net.nodes, (nd.id = x.1 ∨ nd.id = x.2) → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, (∃ x ∈ xs1, ∃ sl, e.src = .node x.1 sl ∨ e.src = .node x.2 sl) → (∃ x ∈ xs1, ∃ sl, e.dst = .node x.1 sl ∨ e.dst = .node x.2 sl) → e ∈ net'.wires) : BetaDChain net' inSrc' outDst' P_in' PosHomeo.id (xs1 ++ xs2) := by
  induction xs1 generalizing inSrc1 inSrc' P_in1 P_in' with
  | nil => exact False.elim (hNe1 rfl)
  | cons hd rest ih =>
    rcases hd with ⟨d, a⟩; rcases hCh1 with ⟨hne, uD, huD, huDid, huDt, uA, huA, huAid, huAt, eIn, u1, u2, heIn, hu1, hu2, hu12, hGuard, _, hDisjR, hrest⟩; obtain ⟨eIn', heIn', hPeEq⟩ := hHead eIn heIn; have hGuard' : (PosHomeo.comp P_in' eIn').bwd uD.fanPt ≤ PosRat.one := by rw [pointwiseEq_bwd hPeEq uD.fanPt]; change B.fwd ((PosHomeo.comp P_in1 eIn).bwd uD.fanPt) ≤ PosRat.one; exact PosRat.le_trans (B.mono hGuard) hBsub
    have hu1' : ⟨.node d .p1, .node a .p0, u1⟩ ∈ net'.wires := hW _ hu1 ⟨(d, a), List.mem_cons_self .., .p1, Or.inl rfl⟩ ⟨(d, a), List.mem_cons_self .., .p0, Or.inr rfl⟩; have hu2' : ⟨.node d .p2, .node a .p1, u2⟩ ∈ net'.wires := hW _ hu2 ⟨(d, a), List.mem_cons_self .., .p2, Or.inl rfl⟩ ⟨(d, a), List.mem_cons_self .., .p1, Or.inr rfl⟩; have hInHd := hInNe (d, a) (List.mem_cons_self ..); have hOutHd := hOutNe (d, a) (List.mem_cons_self ..)
    have hDisjAll : ∀ x ∈ rest ++ xs2, d ≠ x.1 ∧ d ≠ x.2 ∧ a ≠ x.1 ∧ a ≠ x.2 := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hDisjR x h1
      · exact hDisj12 (d, a) (List.mem_cons_self ..) x h2
    simp only [List.cons_append]; refine ⟨hne, uD, hNd (d, a) (List.mem_cons_self ..) uD huD (Or.inl huDid), huDid, huDt, uA, hNd (d, a) (List.mem_cons_self ..) uA huA (Or.inr huAid), huAid, huAt, eIn', u1, u2, heIn', hu1', hu2', hu12, hGuard', fun sl => ⟨(hInHd sl).1, (hInHd sl).2, (hOutHd sl).1, (hOutHd sl).2⟩, hDisjAll, ?_⟩
    cases rest with
    | nil =>
      rcases hrest with ⟨wTail, hwTail, hPeq⟩; have hMid : PointwiseEq (PosHomeo.comp (PosHomeo.comp (PosHomeo.comp P_in' eIn') u1) wTail) B.inv := fun t => by change wTail.fwd (u1.fwd ((PosHomeo.comp P_in' eIn').fwd t)) = B.bwd t; rw [hPeEq t]; change (PosHomeo.comp (PosHomeo.comp (PosHomeo.comp P_in1 eIn) u1) wTail).fwd (B.bwd t) = B.bwd t; exact hPeq (B.bwd t)
      exact hTailSplice (.node a .p2) wTail _ hwTail ⟨(d, a), List.mem_cons_self .., rfl⟩ hMid
    | cons nxt rest' =>
      refine ih (List.cons_ne_nil _ _) hrest ?_ (fun lastSrc wTail P_mid hwT ⟨x, hx, hls⟩ hPm => hTailSplice lastSrc wTail P_mid hwT ⟨x, List.mem_cons_of_mem _ hx, hls⟩ hPm) (fun x hx sl => ⟨endpoint_ne_of_id_ne (hDisjR x hx).2.2.1, endpoint_ne_of_id_ne (hDisjR x hx).2.2.2⟩) (fun x hx => hOutNe x (List.mem_cons_of_mem _ hx)) (fun x hx => hDisj12 x (List.mem_cons_of_mem _ hx)) (fun x hx => hNd x (List.mem_cons_of_mem _ hx)) (fun e he ⟨x, hx, sl1, hs⟩ ⟨y, hy, sl2, hd'⟩ => hW e he ⟨x, List.mem_cons_of_mem _ hx, sl1, hs⟩ ⟨y, List.mem_cons_of_mem _ hy, sl2, hd'⟩)
      intro w hw; refine ⟨w, hW _ hw ⟨(d, a), List.mem_cons_self .., .p2, Or.inr rfl⟩ ⟨nxt, List.mem_cons_of_mem _ (List.mem_cons_self ..), .p0, Or.inl rfl⟩, fun t => ?_⟩; change w.fwd (u1.fwd ((PosHomeo.comp P_in' eIn').fwd t)) = _; rw [hPeEq t]; rfl
private theorem macro_dupLamBetaDChain_any {net : OpNet} (hC : CleanOpState net) {lamId fk lid : Nat} {xs : List (Nat × Nat)} {dst1 dst2 dstL : PortEndpoint} (hL : CleanLamBetaDChain net lamId (.node fk .p0) xs) (hLoop : CleanLoopGadget net lid dstL) (hF : ∃ uF ∈ net.nodes, uF.id = fk ∧ uF.tag = .negTag .dupNeg ∧ uF.fanPt = PosRat.one) (hF1 : ∃ wf1 : PosHomeo, ⟨.node fk .p1, dst1, wf1⟩ ∈ net.wires) (hF2 : ∃ wf2 : PosHomeo, ⟨.node fk .p2, dst2, wf2⟩ ∈ net.wires) (hfkNe : fk ≠ lamId ∧ ∀ x ∈ xs, fk ≠ x.1 ∧ fk ≠ x.2) (hlidNe : lid ≠ lamId ∧ lid ≠ fk ∧ ∀ x ∈ xs, lid ≠ x.1 ∧ lid ≠ x.2) (hdst1 : ∀ sl, dst1 ≠ .node lamId sl ∧ dst1 ≠ .node fk sl ∧ ∀ x ∈ xs, dst1 ≠ .node x.1 sl ∧ dst1 ≠ .node x.2 sl) (hdst2 : ∀ sl, dst2 ≠ .node lamId sl ∧ dst2 ≠ .node fk sl ∧ ∀ x ∈ xs, dst2 ≠ .node x.1 sl ∧ dst2 ≠ .node x.2 sl) (hdstL : ∀ sl, dstL ≠ .node lamId sl ∧ dstL ≠ .node fk sl ∧ ∀ x ∈ xs, dstL ≠ .node x.1 sl ∧ dstL ≠ .node x.2 sl) :
    let l0 := net.nextId; let l1 := net.nextId + 1
    ∃ (sched : List (Nat × Nat)) (xs0 xs1 : List (Nat × Nat)) (netF : OpNet) (pns : List (Option PNKind)), runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧ pns.count (some .comm) = xs.length ∧ xs0.length = xs.length ∧ xs1.length = xs.length ∧ CleanOpState netF ∧ net.nextId + 4 ≤ netF.nextId ∧ ValidNBH1LoopTrace net sched ∧ CleanLamBetaDChain netF l0 dst1 xs0 ∧ CleanLamBetaDChain netF l1 dst2 xs1 ∧ (∀ x ∈ xs0, net.nextId + 4 ≤ x.1 ∧ net.nextId + 4 ≤ x.2) ∧ (∀ x ∈ xs1, net.nextId + 4 ≤ x.1 ∧ net.nextId + 4 ≤ x.2) ∧ (∀ x ∈ xs0, ∀ y ∈ xs1, x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2) ∧ CleanLoopGadget netF lid dstL ∧ (∀ nd ∈ net.nodes, nd.id ≠ lamId → nd.id ≠ fk → (∀ x ∈ xs, nd.id ≠ x.1 ∧ nd.id ≠ x.2) → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lamId sl ∧ e.dst ≠ .node lamId sl ∧ e.src ≠ .node fk sl ∧ e.dst ≠ .node fk sl ∧ ∀ x ∈ xs, e.src ≠ .node x.1 sl ∧ e.dst ≠ .node x.1 sl ∧ e.src ≠ .node x.2 sl ∧ e.dst ≠ .node x.2 sl) →
        e ∈ netF.wires) := by
  cases xs with
  | cons hd tl => exact macro_dupLamBetaDChain hC hL (List.cons_ne_nil hd tl) hLoop hF hF1 hF2 hfkNe hlidNe hdst1 hdst2 hdstL
  | nil =>
    obtain ⟨uL, huLm, huLid, huLt⟩ := hL.hasLam; obtain ⟨w0, hw0m⟩ := hL.hasW0; obtain ⟨wL, hwLm, hwLid⟩ := hL.chain; obtain ⟨uF, huFm, huFid, huFt, _⟩ := hF; obtain ⟨wf1, hwf1m⟩ := hF1; obtain ⟨wf2, hwf2m⟩ := hF2; obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop.hasL; obtain ⟨wLp0, hwLp0m⟩ := hLoop.hasW0; obtain ⟨wLpL, hwLpLm, hwLpLok⟩ := hLoop.hasWL; let N := net.nextId; have hltLp : lid < N := huLpid ▸ hC.wf.idLt uLp huLpm; have hS1 := step_dupLoopLam_clean hC lamId fk uL uF ⟨.node lamId .p0, .node fk .p0, w0⟩
      huLm huFm hw0m huLid huFid huLt huFt rfl rfl hwLm hwf1m hwf2m
      ⟨(hdst1 .p1).1, (hdst1 .p2).1, (hdst1 .p1).2.1, (hdst1 .p2).2.1⟩
      ⟨(hdst2 .p1).1, (hdst2 .p2).1, (hdst2 .p1).2.1, (hdst2 .p2).2.1⟩
    rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hl0m1, hl1m1, hfPm1, hfNm1, hnd1, hl0d1, hl1d2, hfPfN1, hl0fP1, hl1fP1, hfNl01, hfNl11, hkeep1⟩; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net lamId fk).1 = net1 at *
    have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpLm hwLpLok) lamId fk := by
      refine ValidNBH1StepLoop.dupLam uL uF _ hfu1 hfv1 hfm1 huLt huFt (Or.inr ?_) (Or.inr ?_) <;>
        simp [singleLoopCert, hlidNe.2.1.symm]
    have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lamId sl ∧ e.dst ≠ .node lamId sl ∧ e.src ≠ .node fk sl ∧ e.dst ≠ .node fk sl) → e ∈ net1.wires := fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
    have hwLpLm1 := hkeep1_ex _ hwLpLm (ep4_w hlidNe.1 hlidNe.1 hlidNe.2.1 hlidNe.2.1); let wFan := dupLamFan uF.fanWire w0; let wMid := PosHomeo.comp (PosHomeo.comp PosHomeo.id wL) PosHomeo.id; have hwMidId : PointwiseEq wMid PosHomeo.id := fun t => hwLid t
    have hAnn2 : wMid.fwd (wFan.fwd PosRat.one) = wFan.fwd PosRat.one := hwMidId _; have hS2 := step_dupAnn_clean hC1 (N + 2) (N + 3) ⟨N + 2, .posTag .dupPos, uF.origin, wFan, uF.baseJ, FanStep.dupLam w0 :: uF.tower⟩ ⟨N + 3, .negTag .dupNeg, uF.origin, wFan, uF.baseJ, FanStep.dupLam w0 :: uF.tower⟩ ⟨.node (N + 2) .p0, .node (N + 3) .p0, wMid⟩
      hfPm1 hfNm1 hfPfN1 rfl rfl rfl rfl rfl rfl hAnn2 hl0fP1 hl1fP1 hfNl01 hfNl11
      (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl)) (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
      (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl)) (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hnd2, hl0loop2, hl1loop2, hkeep2⟩; generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 (N + 2) (N + 3)).1 = net2 at *; rw [hnid1] at hnid2
    have hV2 : ValidNBH1StepLoop net1 (singleLoopCert hC1 hwLpLm1 hwLpLok) (N + 2) (N + 3) := by
      refine ValidNBH1StepLoop.dupAnn _ _ _ hfu2 hfv2 hfm2 rfl rfl hAnn2 (Or.inr ⟨?_, ?_⟩) (Or.inr ⟨?_, ?_⟩) <;>
        simp [singleLoopCert, ne_add_lt hltLp 2, ne_add_lt hltLp 3]
    have hkeep2_ex : ∀ e ∈ net1.wires, (∀ sl, e.src ≠ .node (N + 2) sl ∧ e.dst ≠ .node (N + 2) sl ∧ e.src ≠ .node (N + 3) sl ∧ e.dst ≠ .node (N + 3) sl) → e ∈ net2.wires := fun e he h => hkeep2 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
    have hwLpLm2 := hkeep2_ex _ hwLpLm1 (ep4_w (ne_lt_add hltLp 2) (ne_lt_add hltLp 2) (ne_lt_add hltLp 3) (ne_lt_add hltLp 3)); have hLoop2 : CleanLoopGadget net2 lid dstL := ⟨⟨uLp, (hnd2 uLp).mpr ⟨hnd1 uLp huLpm (huLpid ▸ hlidNe.1) (huLpid ▸ hlidNe.2.1), huLpid ▸ ne_lt_add hltLp 2, huLpid ▸ ne_lt_add hltLp 3⟩, huLpid, huLpt⟩, ⟨wLp0, hkeep2_ex _ (hkeep1_ex _ hwLp0m (fun sl => ⟨endpoint_ne_of_id_ne hlidNe.1, (hdstL sl).1, endpoint_ne_of_id_ne hlidNe.2.1, (hdstL sl).2.1⟩)) (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_add hltLp 2), nat_wireDst_ne_add hC.wf hwLp0m 2 sl, endpoint_ne_of_id_ne (ne_lt_add hltLp 3), nat_wireDst_ne_add hC.wf hwLp0m 3 sl⟩)⟩, ⟨wLpL, hwLpLm2, hwLpLok⟩⟩; have hl0d2 := hkeep2_ex _ hl0d1 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireDst_ne_add hC.wf hwf1m 2 sl, endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireDst_ne_add hC.wf hwf1m 3 sl⟩); have hl1d2' := hkeep2_ex _ hl1d2 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwf2m 2 sl, endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwf2m 3 sl⟩); have hLoopOutId : PointwiseEq (PosHomeo.comp PosHomeo.id (PosHomeo.comp (PosHomeo.comp PosHomeo.id wMid) PosHomeo.id)) PosHomeo.id := fun t => hwMidId t
    refine ⟨[(lamId, fk), (N + 2, N + 3)], [], [], net2, [none, some .ann], by rw [runOpSched_step hnet1 hpn1, runOpSched_step hnet2 hpn2]; rfl,
            rfl, rfl, rfl, hC2, by omega, validTrace_step hnet1 (singleLoopCert hC hwLpLm hwLpLok) hV1 (validTrace_step hnet2 (singleLoopCert hC1 hwLpLm1 hwLpLok) hV2 ⟨singleLoopCert hC2 hwLpLm2 hwLpLok⟩), ⟨⟨_, (hnd2 _).mpr ⟨hl0m1, nat_ne_self_add rfl, nat_ne_self_add rfl⟩, rfl, rfl⟩, ⟨_, hl0d2⟩, fun _ hm => False.elim (List.not_mem_nil hm), ⟨_, hl0loop2, hLoopOutId⟩⟩, ⟨⟨_, (hnd2 _).mpr ⟨hl1m1, nat_ne_add rfl, nat_ne_add rfl⟩, rfl, rfl⟩, ⟨_, hl1d2'⟩, fun _ hm => False.elim (List.not_mem_nil hm), ⟨_, hl1loop2, hLoopOutId⟩⟩, fun _ hm => False.elim (List.not_mem_nil hm), fun _ hm => False.elim (List.not_mem_nil hm), fun _ hm => False.elim (List.not_mem_nil hm), hLoop2, fun nd hnd h1 h2 _ => let hlt := hC.wf.idLt nd hnd
              (hnd2 nd).mpr ⟨hnd1 nd hnd h1 h2, ne_lt_add hlt 2, ne_lt_add hlt 3⟩, fun e he hall => let hlt := hC.wf.wireLt e he
              hkeep2_ex e (hkeep1_ex e he (fun sl => ⟨(hall sl).1, (hall sl).2.1, (hall sl).2.2.1, (hall sl).2.2.2.1⟩))
                (fun sl => ⟨nat_wireLt_src_ne_add hlt 2 sl, nat_wireLt_dst_ne_add hlt 2 sl, nat_wireLt_src_ne_add hlt 3 sl, nat_wireLt_dst_ne_add hlt 3 sl⟩)⟩
private theorem pushLamBetaDChain_any {WPred : PosHomeo → Prop} (m : Nat) : ∀ {net : OpNet}, CleanOpState net → ∀ (a0 f0 lamId lid : Nat) (xs : List (Nat × Nat)) (topDst dstL : PortEndpoint), CleanLamBetaDChain net lamId (fanChainTarget f0 a0 m) xs → CleanLoopGadget net lid dstL → (∀ j < m + 1, ∃ uA ∈ net.nodes, uA.id = a0 + j ∧ uA.tag = .negTag .app) → (∃ wTop : PosHomeo, ⟨.node a0 .p2, topDst, wTop⟩ ∈ net.wires ∧ WPred wTop) → (∀ j < m, ∃ wCh : PosHomeo, ⟨.node (a0 + j + 1) .p2, .node (a0 + j) .p1, wCh⟩ ∈ net.wires ∧ WPred wCh) → (∀ j < m, ∃ uF ∈ net.nodes, uF.id = f0 + j ∧ uF.tag = .negTag .dupNeg ∧ uF.fanPt = PosRat.one) → (∀ j < m, ∃ wf1 : PosHomeo, ⟨.node (f0 + j) .p1, .node (a0 + j) .p0, wf1⟩ ∈ net.wires) → (∀ j < m, ∃ wf2 : PosHomeo, ⟨.node (f0 + j) .p2, fanChainTarget (f0 + j + 1) (a0 + j + 1) (m - 1 - j), wf2⟩ ∈ net.wires) → (∀ j < m + 1, a0 + j ≠ lamId ∧ a0 + j ≠ lid ∧ ∀ x ∈ xs, a0 + j ≠ x.1 ∧ a0 + j ≠ x.2) → (∀ j < m, f0 + j ≠ lamId ∧ f0 + j ≠ lid ∧ (∀ x ∈ xs, f0 + j ≠ x.1 ∧ f0 + j ≠ x.2) ∧ ∀ i < m + 1, f0 + j ≠ a0 + i) → (lid ≠ lamId ∧ ∀ x ∈ xs, lid ≠ x.1 ∧ lid ≠ x.2) → (∀ sl, topDst ≠ .node lamId sl ∧ topDst ≠ .node lid sl ∧ (∀ x ∈ xs, topDst ≠ .node x.1 sl ∧ topDst ≠ .node x.2 sl) ∧ (∀ j < m + 1, topDst ≠ .node (a0 + j) sl) ∧ (∀ j < m, topDst ≠ .node (f0 + j) sl)) → (∀ sl, dstL ≠ .node lamId sl ∧ (∀ x ∈ xs, dstL ≠ .node x.1 sl ∧ dstL ≠ .node x.2 sl) ∧ (∀ j < m, dstL ≠ .node (f0 + j) sl)) → ∃ (sched : List (Nat × Nat)) (gs : List (Nat × List (Nat × Nat) × Nat)) (netF : OpNet) (pns : List (Option PNKind)), runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧ pns.count (some .comm) = m * xs.length ∧ gs.length = m + 1 ∧ CleanOpState netF ∧ net.nextId ≤ netF.nextId ∧ ValidNBH1LoopTrace net sched ∧ EvalLamBetaDSpine WPred netF topDst gs ∧ (match gs with | [] => False | (_, _, botApp) :: _ => botApp = a0 + m) ∧ CleanLoopGadget netF lid dstL ∧ (∀ g ∈ gs, g.2.1.length = xs.length ∧ (g.1 = lamId ∨ net.nextId ≤ g.1) ∧ (∀ x ∈ g.2.1, (∃ y ∈ xs, x.1 = y.1 ∧ x.2 = y.2) ∨ (net.nextId ≤ x.1 ∧ net.nextId ≤ x.2)) ∧ ∃ j < m + 1, g.2.2 = a0 + j) ∧ (∀ nd ∈ net.nodes, nd.id ≠ lamId → (∀ x ∈ xs, nd.id ≠ x.1 ∧ nd.id ≠ x.2) → (∀ j < m, nd.id ≠ f0 + j) → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lamId sl ∧ e.dst ≠ .node lamId sl ∧ (∀ x ∈ xs, e.src ≠ .node x.1 sl ∧ e.dst ≠ .node x.1 sl ∧ e.src ≠ .node x.2 sl ∧ e.dst ≠ .node x.2 sl) ∧
                 (∀ j < m, e.src ≠ .node (f0 + j) sl ∧ e.dst ≠ .node (f0 + j) sl)) →
          e ∈ netF.wires) := by
  induction m with
  | zero =>
    intro net hC a0 f0 lamId lid xs topDst dstL hL hLoop hApps hTop _ _ _ _ hneA _ _ hTopNe _; refine ⟨[], [(lamId, xs, a0)], net, [], rfl, (Nat.zero_mul xs.length).symm, rfl, hC, Nat.le_refl _, ?_, ?_, rfl, hLoop, ?_, fun _ h _ _ _ => h, fun _ h _ => h⟩
    · obtain ⟨_, heL, hwL⟩ := hLoop.hasWL; exact ⟨singleLoopCert hC heL hwL⟩
    · refine ⟨hL, hApps 0 (by decide), hTop, ⟨(hneA 0 (by decide)).1, (hneA 0 (by decide)).2.2⟩, fun sl => ⟨(hTopNe sl).1, (hTopNe sl).2.2.2.1 0 (by decide), (hTopNe sl).2.2.1⟩,
        fun _ h => False.elim (List.not_mem_nil h), trivial⟩
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨rfl, Or.inl rfl, fun x hx => Or.inl ⟨x, hx, rfl, rfl⟩, 0, by decide, rfl⟩
  | succ k ih =>
    intro net hC a0 f0 lamId lid xs topDst dstL hL hLoop hApps hTop hCh hFans hF1 hF2 hneA hneF hneL hTopNe hDstLNe; obtain ⟨wTop, hwTop, hwTopP⟩ := hTop; let N := net.nextId; have hlt_a : ∀ j < k + 2, a0 + j < N := fun j hj => by obtain ⟨u, hu, hid, _⟩ := hApps j hj; exact hid ▸ hC.wf.idLt u hu
    have hlt_f : ∀ j < k + 1, f0 + j < N := fun j hj => by obtain ⟨u, hu, hid, _, _⟩ := hFans j hj; exact hid ▸ hC.wf.idLt u hu
    have hlt_lid : lid < N := (by obtain ⟨u, hu, hid, _⟩ := hLoop.hasL; exact hid ▸ hC.wf.idLt u hu); have hltTop : ∀ id sl, topDst = .node id sl → id < N := (hC.wf.wireLt _ hwTop).2; have hltDstL : ∀ id sl, dstL = .node id sl → id < N := (by obtain ⟨_, hw⟩ := hLoop.hasW0; exact (hC.wf.wireLt _ hw).2); have hDup := macro_dupLamBetaDChain_any hC (dst1 := .node a0 .p0) (dst2 := fanChainTarget (f0 + 1) (a0 + 1) k) (dstL := dstL)
      hL hLoop (hFans 0 (Nat.zero_lt_succ k)) (hF1 0 (Nat.zero_lt_succ k))
      (by have h := hF2 0 (Nat.zero_lt_succ k); simpa only [Nat.add_zero, show k + 1 - 1 - 0 = k by omega] using h)
      ⟨(hneF 0 (Nat.zero_lt_succ k)).1, (hneF 0 (Nat.zero_lt_succ k)).2.2.1⟩
      ⟨hneL.1, (hneF 0 (Nat.zero_lt_succ k)).2.1.symm, hneL.2⟩
      (fun sl => ⟨endpoint_ne_of_id_ne (hneA 0 (Nat.zero_lt_succ _)).1, endpoint_ne_of_id_ne ((hneF 0 (Nat.zero_lt_succ _)).2.2.2 0 (Nat.zero_lt_succ _)).symm, fun x hx => ⟨endpoint_ne_of_id_ne ((hneA 0 (Nat.zero_lt_succ _)).2.2 x hx).1, endpoint_ne_of_id_ne ((hneA 0 (Nat.zero_lt_succ _)).2.2 x hx).2⟩⟩)
      (fun sl => by
        cases k with
        | zero =>
          simp only [fanChainTarget]
          exact ⟨endpoint_ne_of_id_ne (hneA 1 (by decide)).1, endpoint_ne_of_id_ne ((hneF 0 (by decide)).2.2.2 1 (by decide)).symm,
            fun x hx => ⟨endpoint_ne_of_id_ne ((hneA 1 (by decide)).2.2 x hx).1, endpoint_ne_of_id_ne ((hneA 1 (by decide)).2.2 x hx).2⟩⟩
        | succ k' =>
          simp only [fanChainTarget]
          exact ⟨endpoint_ne_of_id_ne (hneF 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).1, endpoint_ne_of_id_ne (ne_add_self (by decide)), fun x hx => ⟨endpoint_ne_of_id_ne ((hneF 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).2.2.1 x hx).1, endpoint_ne_of_id_ne ((hneF 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).2.2.1 x hx).2⟩⟩)
      (fun sl => ⟨(hDstLNe sl).1, by have := (hDstLNe sl).2.2 0 (Nat.zero_lt_succ _); simpa only [Nat.add_zero] using this, (hDstLNe sl).2.1⟩)
    rcases hDup with ⟨sched1, xs0, xs1, net1, pns1, hRun1, hComm1, hLen0, hLen1, hC1, hnid1, hTr1, hL0_1, hL1_1, hRng0, hRng1, hDisj01, hLoop1, hnd1, hkeep1⟩; have hRec := ih hC1 (a0 + 1) (f0 + 1) (N + 1) lid xs1 (.node a0 .p1) dstL hL1_1 hLoop1
      (fun j hj => by
        obtain ⟨u, hu, hid, ht⟩ := hApps (j + 1) (Nat.succ_lt_succ hj); have hA' := hneA (j + 1) (Nat.succ_lt_succ hj)
        exact ⟨u, hnd1 u hu (hid ▸ hA'.1) (hid ▸ ((hneF 0 (Nat.zero_lt_succ _)).2.2.2 (j + 1) (Nat.succ_lt_succ hj)).symm)
          (fun x hx => ⟨hid ▸ (hA'.2.2 x hx).1, hid ▸ (hA'.2.2 x hx).2⟩), by omega, ht⟩)
      (by
        obtain ⟨w, hw, hwP⟩ := hCh 0 (Nat.zero_lt_succ k)
        exact ⟨w, hkeep1 _ hw (fun sl => ⟨endpoint_ne_of_id_ne (hneA 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).1, endpoint_ne_of_id_ne (hneA 0 (Nat.zero_lt_succ _)).1, endpoint_ne_of_id_ne ((hneF 0 (Nat.zero_lt_succ _)).2.2.2 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).symm, endpoint_ne_of_id_ne ((hneF 0 (Nat.zero_lt_succ _)).2.2.2 0 (Nat.zero_lt_succ _)).symm, fun x hx => ⟨endpoint_ne_of_id_ne ((hneA 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).2.2 x hx).1, endpoint_ne_of_id_ne ((hneA 0 (Nat.zero_lt_succ _)).2.2 x hx).1, endpoint_ne_of_id_ne ((hneA 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).2.2 x hx).2, endpoint_ne_of_id_ne ((hneA 0 (Nat.zero_lt_succ _)).2.2 x hx).2⟩⟩), hwP⟩)
      (fun j hj => by
        obtain ⟨w, hw, hwP⟩ := hCh (j + 1) (Nat.succ_lt_succ hj); have hw' : ⟨.node (a0 + 1 + j + 1) .p2, .node (a0 + 1 + j) .p1, w⟩ ∈ net.wires := by simpa only [show a0 + (j + 1) + 1 = a0 + 1 + j + 1 by omega, show a0 + (j + 1) = a0 + 1 + j by omega] using hw
        have hA2 := hneA (j + 2) (by omega); have hA1 := hneA (j + 1) (by omega)
        exact ⟨w, hkeep1 _ hw' (fun sl => ⟨endpoint_ne_of_id_ne (by have := hA2.1; omega), endpoint_ne_of_id_ne (by have := hA1.1; omega), endpoint_ne_of_id_ne (by have := (hneF 0 (Nat.zero_lt_succ _)).2.2.2 (j + 2) (by omega); omega), endpoint_ne_of_id_ne (by have := (hneF 0 (Nat.zero_lt_succ _)).2.2.2 (j + 1) (by omega); omega),
          fun x hx => ⟨endpoint_ne_of_id_ne (by have := (hA2.2.2 x hx).1; omega), endpoint_ne_of_id_ne (by have := (hA1.2.2 x hx).1; omega),
                       endpoint_ne_of_id_ne (by have := (hA2.2.2 x hx).2; omega), endpoint_ne_of_id_ne (by have := (hA1.2.2 x hx).2; omega)⟩⟩), hwP⟩)
      (fun j hj => by
        obtain ⟨u, hu, hid, ht, hfp⟩ := hFans (j + 1) (Nat.succ_lt_succ hj); have hF' := hneF (j + 1) (Nat.succ_lt_succ hj)
        exact ⟨u, hnd1 u hu (hid ▸ hF'.1) (by omega) (fun x hx => ⟨hid ▸ (hF'.2.2.1 x hx).1, hid ▸ (hF'.2.2.1 x hx).2⟩), by omega, ht, hfp⟩)
      (fun j hj => by
        obtain ⟨w, hw⟩ := hF1 (j + 1) (Nat.succ_lt_succ hj); have hw' : ⟨.node (f0 + 1 + j) .p1, .node (a0 + 1 + j) .p0, w⟩ ∈ net.wires := by simpa only [show f0 + (j + 1) = f0 + 1 + j by omega, show a0 + (j + 1) = a0 + 1 + j by omega] using hw
        have hF' := hneF (j + 1) (Nat.succ_lt_succ hj); have hA' := hneA (j + 1) (by omega)
        exact ⟨w, hkeep1 _ hw' (fun sl => ⟨endpoint_ne_of_id_ne (by have := hF'.1; omega), endpoint_ne_of_id_ne (by have := hA'.1; omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by have := (hneF 0 (Nat.zero_lt_succ _)).2.2.2 (j + 1) (by omega); omega),
          fun x hx => ⟨endpoint_ne_of_id_ne (by have := (hF'.2.2.1 x hx).1; omega), endpoint_ne_of_id_ne (by have := (hA'.2.2 x hx).1; omega),
                       endpoint_ne_of_id_ne (by have := (hF'.2.2.1 x hx).2; omega), endpoint_ne_of_id_ne (by have := (hA'.2.2 x hx).2; omega)⟩⟩)⟩)
      (fun j hj => by
        obtain ⟨w, hw⟩ := hF2 (j + 1) (Nat.succ_lt_succ hj)
        have hw' : ⟨.node (f0 + 1 + j) .p2, fanChainTarget (f0 + 1 + j + 1) (a0 + 1 + j + 1) (k - 1 - j), w⟩ ∈ net.wires := by
          simpa only [show f0 + (j + 1) = f0 + 1 + j by omega, show f0 + (j + 1) + 1 = f0 + 1 + j + 1 by omega,
                      show a0 + (j + 1) + 1 = a0 + 1 + j + 1 by omega, show k + 1 - 1 - (j + 1) = k - 1 - j by omega] using hw
        have hF' := hneF (j + 1) (Nat.succ_lt_succ hj); refine ⟨w, hkeep1 _ hw' (fun sl => ?_)⟩; have hTgt : fanChainTarget (f0 + 1 + j + 1) (a0 + 1 + j + 1) (k - 1 - j) ≠ .node lamId sl ∧ fanChainTarget (f0 + 1 + j + 1) (a0 + 1 + j + 1) (k - 1 - j) ≠ .node f0 sl ∧ ∀ x ∈ xs, fanChainTarget (f0 + 1 + j + 1) (a0 + 1 + j + 1) (k - 1 - j) ≠ .node x.1 sl ∧
                      fanChainTarget (f0 + 1 + j + 1) (a0 + 1 + j + 1) (k - 1 - j) ≠ .node x.2 sl := by
          cases hm' : k - 1 - j with
          | zero =>
            simp only [fanChainTarget]; have hA2 := hneA (j + 2) (by omega)
            exact ⟨endpoint_ne_of_id_ne (by have := hA2.1; omega), endpoint_ne_of_id_ne (by have := (hneF 0 (Nat.zero_lt_succ _)).2.2.2 (j + 2) (by omega); omega),
              fun x hx => ⟨endpoint_ne_of_id_ne (by have := (hA2.2.2 x hx).1; omega), endpoint_ne_of_id_ne (by have := (hA2.2.2 x hx).2; omega)⟩⟩
          | succ _ =>
            simp only [fanChainTarget]; have hF2' := hneF (j + 2) (by omega)
            exact ⟨endpoint_ne_of_id_ne (by have := hF2'.1; omega), endpoint_ne_of_id_ne (by omega),
              fun x hx => ⟨endpoint_ne_of_id_ne (by have := (hF2'.2.2.1 x hx).1; omega), endpoint_ne_of_id_ne (by have := (hF2'.2.2.1 x hx).2; omega)⟩⟩
        exact ⟨endpoint_ne_of_id_ne (by have := hF'.1; omega), hTgt.1, endpoint_ne_of_id_ne (by omega), hTgt.2.1,
          fun x hx => ⟨endpoint_ne_of_id_ne (by have := (hF'.2.2.1 x hx).1; omega), (hTgt.2.2 x hx).1,
                       endpoint_ne_of_id_ne (by have := (hF'.2.2.1 x hx).2; omega), (hTgt.2.2 x hx).2⟩⟩)
      (fun j hj => let hlt : a0 + 1 + j < N := by have := hlt_a (j + 1) (Nat.succ_lt_succ hj); omega
        ⟨ne_lt_add hlt 1, by have := (hneA (j + 1) (Nat.succ_lt_succ hj)).2.1; omega,
         fun x hx => let hr := hRng1 x hx; ⟨by omega, by omega⟩⟩)
      (fun j hj => let hlt : f0 + 1 + j < N := by have := hlt_f (j + 1) (Nat.succ_lt_succ hj); omega
        ⟨ne_lt_add hlt 1, by have := (hneF (j + 1) (Nat.succ_lt_succ hj)).2.1; omega, fun x hx => let hr := hRng1 x hx; ⟨by omega, by omega⟩,
         fun i hi => by have := (hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.2 (i + 1) (Nat.succ_lt_succ hi); omega⟩)
      ⟨ne_lt_add hlt_lid 1, fun x hx => let hr := hRng1 x hx; ⟨by omega, by omega⟩⟩
      (fun sl => let ha0lt : a0 < N := by have := hlt_a 0 (Nat.zero_lt_succ _); omega
        ⟨endpoint_ne_of_id_ne (ne_lt_add ha0lt 1), endpoint_ne_of_id_ne (by have := (hneA 0 (Nat.zero_lt_succ _)).2.1; omega), fun x hx => let hr := hRng1 x hx; ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩, fun j hj => endpoint_ne_of_id_ne (by omega),
         fun j hj => endpoint_ne_of_id_ne (by have := ((hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.2 0 (Nat.zero_lt_succ _)).symm; omega)⟩)
      (fun sl => ⟨fun h => Nat.not_lt_of_ge (Nat.le_add_right N 1) (hltDstL _ sl h), fun x hx => let hr := hRng1 x hx; ⟨fun h => Nat.not_lt_of_ge (by omega) (hltDstL _ sl h), fun h => Nat.not_lt_of_ge (by omega) (hltDstL _ sl h)⟩,
        fun j hj => by have := (hDstLNe sl).2.2 (j + 1) (Nat.succ_lt_succ hj); rwa [show f0 + (j + 1) = f0 + 1 + j by omega] at this⟩)
    rcases hRec with ⟨schedR, gsR, netF, pnsR, hRunR, hCommR, hLenR, hCF, hnidF, hTrR, hSpR, hBotR, hLoopF, hRngR, hndF, hkeepF⟩; have ha0lt : a0 < N := by have := hlt_a 0 (Nat.zero_lt_succ _); omega
    obtain ⟨uA0, huA0, huA0id, huA0t⟩ := hApps 0 (Nat.zero_lt_succ _); have huA0id' : uA0.id = a0 := by omega
    have huA0_1 : uA0 ∈ net1.nodes := hnd1 uA0 huA0 (huA0id' ▸ (by have := (hneA 0 (Nat.zero_lt_succ _)).1; omega)) (huA0id' ▸ (by have := ((hneF 0 (Nat.zero_lt_succ _)).2.2.2 0 (Nat.zero_lt_succ _)).symm; omega))
      (fun x hx => ⟨huA0id' ▸ (by have := ((hneA 0 (Nat.zero_lt_succ _)).2.2 x hx).1; omega),
                    huA0id' ▸ (by have := ((hneA 0 (Nat.zero_lt_succ _)).2.2 x hx).2; omega)⟩)
    have huA0_F : uA0 ∈ netF.nodes := hndF uA0 huA0_1 (huA0id' ▸ ne_lt_add ha0lt 1) (fun x hx => let hr := hRng1 x hx; ⟨by omega, by omega⟩) (fun j hj => by have := ((hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.2 0 (Nat.zero_lt_succ _)).symm; omega)
    have hwTop_1 : ⟨.node a0 .p2, topDst, wTop⟩ ∈ net1.wires := hkeep1 _ hwTop (fun sl =>
      ⟨endpoint_ne_of_id_ne (by have := (hneA 0 (Nat.zero_lt_succ _)).1; omega), (hTopNe sl).1, endpoint_ne_of_id_ne (by have := ((hneF 0 (Nat.zero_lt_succ _)).2.2.2 0 (Nat.zero_lt_succ _)).symm; omega), by have := (hTopNe sl).2.2.2.2 0 (Nat.zero_lt_succ _); simpa only [Nat.add_zero] using this,
       fun x hx => ⟨endpoint_ne_of_id_ne (by have := ((hneA 0 (Nat.zero_lt_succ _)).2.2 x hx).1; omega), ((hTopNe sl).2.2.1 x hx).1,
                    endpoint_ne_of_id_ne (by have := ((hneA 0 (Nat.zero_lt_succ _)).2.2 x hx).2; omega), ((hTopNe sl).2.2.1 x hx).2⟩⟩)
    have hwTop_F : ⟨.node a0 .p2, topDst, wTop⟩ ∈ netF.wires := hkeepF _ hwTop_1 (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_add ha0lt 1), fun h => Nat.not_lt_of_ge (Nat.le_add_right N 1) (hltTop _ sl h),
       fun x hx => let hr := hRng1 x hx; ⟨endpoint_ne_of_id_ne (by omega), fun h => Nat.not_lt_of_ge (by omega) (hltTop _ sl h),
         endpoint_ne_of_id_ne (by omega), fun h => Nat.not_lt_of_ge (by omega) (hltTop _ sl h)⟩,
       fun j hj => ⟨endpoint_ne_of_id_ne (by have := ((hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.2 0 (Nat.zero_lt_succ _)).symm; omega),
         by have := (hTopNe sl).2.2.2.2 (j + 1) (Nat.succ_lt_succ hj); rwa [show f0 + (j + 1) = f0 + 1 + j by omega] at this⟩⟩)
    have hL0_F : CleanLamBetaDChain netF N (.node a0 .p0) xs0 := cleanLamBetaDChain_preserve hL0_1
        (fun nd hnd h => hndF nd hnd (by rcases h with h | ⟨x, hx, h1 | h2⟩; omega; let hr := hRng0 x hx; omega; let hr := hRng0 x hx; omega)
          (fun y hy => by
            rcases h with h | ⟨x, hx, h1 | h2⟩
            · let hr := hRng1 y hy; exact ⟨by omega, by omega⟩
            · let hd := hDisj01 x hx y hy; exact ⟨by omega, by omega⟩
            · let hd := hDisj01 x hx y hy; exact ⟨by omega, by omega⟩)
          (fun j hj => let hf := hlt_f (j + 1) (Nat.succ_lt_succ hj)
            by rcases h with h | ⟨x, hx, h1 | h2⟩; omega; let hr := hRng0 x hx; omega; let hr := hRng0 x hx; omega))
        (fun e he ⟨sl1, hs⟩ hd => hkeepF e he (fun sl =>
          have hSlt : ∀ id, (id = N + 1 ∨ (∃ y ∈ xs1, id = y.1 ∨ id = y.2) ∨ (∃ j < k, id = f0 + 1 + j)) → e.src ≠ .node id sl := by
            intro id hid; rcases hs with h | ⟨x, hx, h1 | h2⟩
            · rw [h]; rcases hid with rfl | ⟨y, hy, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact endpoint_ne_of_id_ne (by omega)
              · let hr := hRng1 y hy; exact endpoint_ne_of_id_ne (by omega)
              · let hr := hRng1 y hy; exact endpoint_ne_of_id_ne (by omega)
              · let hf := hlt_f (j + 1) (Nat.succ_lt_succ hj); exact endpoint_ne_of_id_ne (by omega)
            · rw [h1]; let hr0 := hRng0 x hx; rcases hid with rfl | ⟨y, hy, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact endpoint_ne_of_id_ne (by omega)
              · exact endpoint_ne_of_id_ne (hDisj01 x hx y hy).1
              · exact endpoint_ne_of_id_ne (hDisj01 x hx y hy).2.1
              · let hf := hlt_f (j + 1) (Nat.succ_lt_succ hj); exact endpoint_ne_of_id_ne (by omega)
            · rw [h2]; let hr0 := hRng0 x hx; rcases hid with rfl | ⟨y, hy, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact endpoint_ne_of_id_ne (by omega)
              · exact endpoint_ne_of_id_ne (hDisj01 x hx y hy).2.2.1
              · exact endpoint_ne_of_id_ne (hDisj01 x hx y hy).2.2.2
              · let hf := hlt_f (j + 1) (Nat.succ_lt_succ hj); exact endpoint_ne_of_id_ne (by omega)
          have hDlt : ∀ id, (id = N + 1 ∨ (∃ y ∈ xs1, id = y.1 ∨ id = y.2) ∨ (∃ j < k, id = f0 + 1 + j)) → e.dst ≠ .node id sl := by
            intro id hid; rcases hd with h | ⟨sl2, h | ⟨x, hx, h1 | h2⟩⟩
            · rw [h]; rcases hid with rfl | ⟨y, hy, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact endpoint_ne_of_id_ne (ne_lt_add ha0lt 1)
              · let hr := hRng1 y hy; exact endpoint_ne_of_id_ne (by omega)
              · let hr := hRng1 y hy; exact endpoint_ne_of_id_ne (by omega)
              · exact endpoint_ne_of_id_ne (by have := ((hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.2 0 (Nat.zero_lt_succ _)).symm; omega)
            · rw [h]; rcases hid with rfl | ⟨y, hy, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact endpoint_ne_of_id_ne (by omega)
              · let hr := hRng1 y hy; exact endpoint_ne_of_id_ne (by omega)
              · let hr := hRng1 y hy; exact endpoint_ne_of_id_ne (by omega)
              · let hf := hlt_f (j + 1) (Nat.succ_lt_succ hj); exact endpoint_ne_of_id_ne (by omega)
            · rw [h1]; let hr0 := hRng0 x hx; rcases hid with rfl | ⟨y, hy, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact endpoint_ne_of_id_ne (by omega)
              · exact endpoint_ne_of_id_ne (hDisj01 x hx y hy).1
              · exact endpoint_ne_of_id_ne (hDisj01 x hx y hy).2.1
              · let hf := hlt_f (j + 1) (Nat.succ_lt_succ hj); exact endpoint_ne_of_id_ne (by omega)
            · rw [h2]; let hr0 := hRng0 x hx; rcases hid with rfl | ⟨y, hy, rfl | rfl⟩ | ⟨j, hj, rfl⟩
              · exact endpoint_ne_of_id_ne (by omega)
              · exact endpoint_ne_of_id_ne (hDisj01 x hx y hy).2.2.1
              · exact endpoint_ne_of_id_ne (hDisj01 x hx y hy).2.2.2
              · let hf := hlt_f (j + 1) (Nat.succ_lt_succ hj); exact endpoint_ne_of_id_ne (by omega)
          ⟨hSlt _ (Or.inl rfl), hDlt _ (Or.inl rfl), fun y hy => ⟨hSlt _ (Or.inr (Or.inl ⟨y, hy, Or.inl rfl⟩)), hDlt _ (Or.inr (Or.inl ⟨y, hy, Or.inl rfl⟩)), hSlt _ (Or.inr (Or.inl ⟨y, hy, Or.inr rfl⟩)), hDlt _ (Or.inr (Or.inl ⟨y, hy, Or.inr rfl⟩))⟩, fun j hj => ⟨hSlt _ (Or.inr (Or.inr ⟨j, hj, rfl⟩)), hDlt _ (Or.inr (Or.inr ⟨j, hj, rfl⟩))⟩⟩))
    have hSpAll : EvalLamBetaDSpine WPred netF topDst (gsR ++ [(N, xs0, a0)]) := by
      have hlt0_1 := betaDChain_lt hC1.wf hL0_1.chain; refine evalLamBetaDSpine_append_singleton hSpR hL0_F ⟨uA0, huA0_F, huA0id', huA0t⟩ ⟨wTop, hwTop_F, hwTopP⟩ ⟨ne_lt_self ha0lt, fun x hx => let hr := hRng0 x hx; ⟨by omega, by omega⟩⟩
        (fun sl => ⟨fun h => Nat.lt_irrefl N (hltTop _ sl h), by have := (hTopNe sl).2.2.2.1 0 (Nat.zero_lt_succ _); simpa only [Nat.add_zero] using this,
          fun x hx => let hr := hRng0 x hx; ⟨fun h => Nat.not_lt_of_ge (by omega) (hltTop _ sl h), fun h => Nat.not_lt_of_ge (by omega) (hltTop _ sl h)⟩⟩)
        (fun g hg => by
          rcases hRngR g hg with ⟨_, hg1, hgx, j, hj, hg2⟩; have hltj : a0 + 1 + j < N := by have := hlt_a (j + 1) (Nat.succ_lt_succ hj); omega
          refine ⟨by rcases hg1 with h | h <;> omega, by rcases hg1 with h | h <;> omega, fun z hz => let hr0 := hRng0 z hz; let hltz := hlt0_1 z hz; by rcases hg1 with h | h <;> exact ⟨by omega, by omega⟩, by omega, by omega, fun z hz => let hr0 := hRng0 z hz; ⟨by omega, by omega⟩,
            fun x hx => by
              rcases hgx x hx with ⟨y, hy, hx1, hx2⟩ | ⟨hge1, hge2⟩
              · let hr1 := hRng1 y hy; exact ⟨by omega, by omega, by omega, by omega, fun z hz => let hd := hDisj01 z hz y hy; ⟨by omega, by omega, by omega, by omega⟩⟩
              · exact ⟨by omega, by omega, by omega, by omega, fun z hz => let hltz := hlt0_1 z hz; ⟨by omega, by omega, by omega, by omega⟩⟩⟩)
    have hBotAll : match gsR ++ [(N, xs0, a0)] with | [] => False | (_, _, botApp) :: _ => botApp = a0 + (k + 1) := by
      cases gsR with
      | nil => exact False.elim hBotR
      | cons hd _ => rcases hd with ⟨_, _, botApp⟩; simp only [List.cons_append] at hBotR ⊢; omega
    refine ⟨sched1 ++ schedR, gsR ++ [(N, xs0, a0)], netF, pns1 ++ pnsR, runOpSched_append_pair hRun1 hRunR, by rw [count_comm_append, hComm1, hCommR, hLen1, Nat.succ_mul, Nat.add_comm], by simp [hLenR], hCF, by omega, validNBH1LoopTrace_append_pair hRun1 hTr1 hTrR,
            hSpAll, hBotAll, hLoopF, ?_, ?_, ?_⟩
    · intro g hg; rcases List.mem_append.mp hg with hgr | hgt
      · rcases hRngR g hgr with ⟨hglen, hg1, hgx, j, hj, hg2⟩
        refine ⟨hglen.trans hLen1, Or.inr (by rcases hg1 with h | h <;> omega), fun x hx => Or.inr (by
          rcases hgx x hx with ⟨y, hy, hx1, hx2⟩ | ⟨h1, h2⟩
          · let hr := hRng1 y hy; exact ⟨by omega, by omega⟩
          · exact ⟨by omega, by omega⟩), j + 1, Nat.succ_lt_succ hj, by omega⟩
      · simp only [List.mem_singleton] at hgt; subst hgt; exact ⟨hLen0, Or.inr (Nat.le_refl _), fun x hx => Or.inr (let hr := hRng0 x hx; ⟨by omega, by omega⟩), 0, Nat.zero_lt_succ _, by dsimp only; omega⟩
    · intro nd hnd h1 hxs hf; have hlt := hC.wf.idLt nd hnd; have hnd_1 := hnd1 nd hnd h1 (by have := hf 0 (Nat.zero_lt_succ _); simpa using this) hxs; exact hndF nd hnd_1 (ne_lt_add hlt 1) (fun x hx => let hr := hRng1 x hx; ⟨by omega, by omega⟩)
        (fun j hj => by have := hf (j + 1) (Nat.succ_lt_succ hj); omega)
    · intro e he hall; have hlt := hC.wf.wireLt e he
      have he1 := hkeep1 e he (fun sl => ⟨(hall sl).1, (hall sl).2.1, by have := ((hall sl).2.2.2 0 (Nat.zero_lt_succ _)).1; simpa using this,
        by have := ((hall sl).2.2.2 0 (Nat.zero_lt_succ _)).2; simpa using this, (hall sl).2.2.1⟩)
      exact hkeepF e he1 (fun sl => ⟨nat_wireLt_src_ne_add hlt 1 sl, nat_wireLt_dst_ne_add hlt 1 sl,
        fun x hx => let hr := hRng1 x hx; ⟨fun h => Nat.not_lt_of_ge (by omega) (hlt.1 _ sl h), fun h => Nat.not_lt_of_ge (by omega) (hlt.2 _ sl h), fun h => Nat.not_lt_of_ge (by omega) (hlt.1 _ sl h),
          fun h => Nat.not_lt_of_ge (by omega) (hlt.2 _ sl h)⟩,
        fun j hj => by have := (hall sl).2.2.2 (j + 1) (Nat.succ_lt_succ hj); rwa [show f0 + (j + 1) = f0 + 1 + j by omega] at this⟩)
private theorem macro_flatten_evalLamBetaDSpine_any (gs : List (Nat × List (Nat × Nat) × Nat)) : ∀ {net : OpNet}, CleanOpState net → ∀ {lid : Nat} {inSrc outDst dstL : PortEndpoint} {P_in wIn : PosHomeo}, CleanLoopGadget net lid dstL → EvalLamBetaDSpine (fun w => PointwiseEq w PosHomeo.id) net outDst gs → ⟨inSrc, lamBetaDSpineNextDst outDst gs, wIn⟩ ∈ net.wires → PointwiseEq (PosHomeo.comp P_in wIn) PosHomeo.id → (∀ g ∈ gs, lid ≠ g.1 ∧ lid ≠ g.2.2 ∧ ∀ x ∈ g.2.1, lid ≠ x.1 ∧ lid ≠ x.2) → (∀ g ∈ gs, ∀ sl, inSrc ≠ .node g.1 sl ∧ inSrc ≠ .node g.2.2 sl ∧ (∀ x ∈ g.2.1, inSrc ≠ .node x.1 sl ∧ inSrc ≠ .node x.2 sl) ∧ outDst ≠ .node g.1 sl ∧ outDst ≠ .node g.2.2 sl ∧ (∀ x ∈ g.2.1, outDst ≠ .node x.1 sl ∧ outDst ≠ .node x.2 sl) ∧ dstL ≠ .node g.1 sl ∧ dstL ≠ .node g.2.2 sl ∧ (∀ x ∈ g.2.1, dstL ≠ .node x.1 sl ∧ dstL ≠ .node x.2 sl)) → ∃ (sched : List (Nat × Nat)) (netF : OpNet) (pns : List (Option PNKind)), runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧ pns.count (some .comm) = 0 ∧ CleanOpState netF ∧ netF.nextId = net.nextId ∧ ValidNBH1LoopTrace net sched ∧ BetaDChain netF inSrc outDst P_in PosHomeo.id (gs.flatMap (fun g => g.2.1)) ∧ CleanLoopGadget netF lid dstL ∧ (∀ nd ∈ net.nodes, (∀ g ∈ gs, nd.id ≠ g.1 ∧ nd.id ≠ g.2.2) → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ g ∈ gs, ∀ sl, e.src ≠ .node g.1 sl ∧ e.dst ≠ .node g.1 sl ∧ e.src ≠ .node g.2.2 sl ∧ e.dst ≠ .node g.2.2 sl) → e ∈ netF.wires) := by
  induction gs with
  | nil =>
    intro net hC lid inSrc outDst dstL P_in wIn hLoop _ hwIn hPin _ _; obtain ⟨_, heL, hwL⟩ := hLoop.hasWL
    exact ⟨[], net, [], rfl, rfl, hC, rfl, ⟨singleLoopCert hC heL hwL⟩, ⟨wIn, hwIn, hPin⟩, hLoop,
      fun _ h _ => h, fun _ h _ => h⟩
  | cons hd rest ih =>
    intro net hC lid inSrc outDst dstL P_in wIn hLoop hSp hwIn hPin hLidGs hEpGs; rcases hd with ⟨lamId, xs, appId⟩
    rcases hSp with ⟨hL, ⟨uA, huA, huAid, huAt⟩, ⟨wOut, hwOut, hwOutId⟩, hneA, hneNext, hdisj, hrest⟩; have hLidHd := hLidGs (lamId, xs, appId) (List.mem_cons_self ..); have hEpHd := hEpGs (lamId, xs, appId) (List.mem_cons_self ..); obtain ⟨uLam, huLam, huLamId, huLamT⟩ := hL.hasLam; obtain ⟨w0, hw0⟩ := hL.hasW0; obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop.hasL; obtain ⟨wLp0, hwLp0⟩ := hLoop.hasW0; obtain ⟨wLpL, hwLpL, hwLpLok⟩ := hLoop.hasWL; let nextDst := lamBetaDSpineNextDst outDst rest
    cases xs with
    | nil =>
      obtain ⟨wL, hwLm, hwLid⟩ := hL.chain; have hS1 := step_loopBeta_clean hC lamId appId uLam uA ⟨.node lamId .p0, .node appId .p0, w0⟩
        huLam huA hw0 huLamId huAid huLamT huAt rfl rfl hwLm hwIn hwOut
        ⟨(hEpHd .p1).1, (hEpHd .p2).1, (hEpHd .p1).2.1, (hEpHd .p2).2.1⟩
        ⟨(hneNext .p1).1, (hneNext .p2).1, (hneNext .p1).2.1, (hneNext .p2).2.1⟩
      rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hnd1, ⟨wNext, hwNext, hwNextEq⟩, hkeep1⟩; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net lamId appId).1 = net1 at *
      have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpL hwLpLok) lamId appId := by
        refine ValidNBH1StepLoop.offSpine uLam uA _ hfu1 hfv1 hfm1 (Or.inr (Or.inr ⟨huLamT, huAt⟩)) ?_ ?_ ?_ ?_ <;>
          simp [singleLoopCert, hLidHd.1.symm, hLidHd.2.1.symm]
      have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lamId sl ∧ e.dst ≠ .node lamId sl ∧ e.src ≠ .node appId sl ∧ e.dst ≠ .node appId sl) → e ∈ net1.wires := fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
      have hLoop1 : CleanLoopGadget net1 lid dstL := ⟨⟨uLp, (hnd1 uLp).mpr ⟨huLpm, huLpid ▸ hLidHd.1, huLpid ▸ hLidHd.2.1⟩, huLpid, huLpt⟩, ⟨wLp0, hkeep1_ex _ hwLp0 (fun sl => ⟨endpoint_ne_of_id_ne hLidHd.1, (hEpHd sl).2.2.2.2.2.2.1, endpoint_ne_of_id_ne hLidHd.2.1, (hEpHd sl).2.2.2.2.2.2.2.1⟩)⟩, ⟨wLpL, hkeep1_ex _ hwLpL (ep4_w hLidHd.1 hLidHd.1 hLidHd.2.1 hLidHd.2.1), hwLpLok⟩⟩; have hSp1 : EvalLamBetaDSpine (fun w => PointwiseEq w PosHomeo.id) net1 outDst rest := evalLamBetaDSpine_preserve hrest
          (fun g hg nd hnd h =>
            have hD := hdisj g hg
            (hnd1 nd).mpr ⟨hnd,
              by rcases h with h | h | ⟨x, hx, h1 | h2⟩
                 · exact h ▸ hD.1.symm
                 · exact h ▸ hD.2.1.symm
                 · exact h1 ▸ (hD.2.2.1 x hx).1.symm
                 · exact h2 ▸ (hD.2.2.1 x hx).2.symm,
              by rcases h with h | h | ⟨x, hx, h1 | h2⟩
                 · exact h ▸ hD.2.2.2.1.symm
                 · exact h ▸ hD.2.2.2.2.1.symm
                 · exact h1 ▸ (hD.2.2.2.2.2.1 x hx).1.symm
                 · exact h2 ▸ (hD.2.2.2.2.2.1 x hx).2.symm⟩)
          (fun e he ⟨g, hg, sl1, hs⟩ hd => hkeep1_ex e he (fun sl =>
            have hD := hdisj g hg
            have hneS : e.src ≠ .node lamId sl ∧ e.src ≠ .node appId sl := by
              rcases hs with h | h | ⟨x, hx, h1 | h2⟩
              · rw [h]; exact ⟨endpoint_ne_of_id_ne hD.1.symm, endpoint_ne_of_id_ne hD.2.2.2.1.symm⟩
              · rw [h]; exact ⟨endpoint_ne_of_id_ne hD.2.1.symm, endpoint_ne_of_id_ne hD.2.2.2.2.1.symm⟩
              · rw [h1]; exact ⟨endpoint_ne_of_id_ne (hD.2.2.1 x hx).1.symm, endpoint_ne_of_id_ne (hD.2.2.2.2.2.1 x hx).1.symm⟩
              · rw [h2]; exact ⟨endpoint_ne_of_id_ne (hD.2.2.1 x hx).2.symm, endpoint_ne_of_id_ne (hD.2.2.2.2.2.1 x hx).2.symm⟩
            have hneD : e.dst ≠ .node lamId sl ∧ e.dst ≠ .node appId sl := by
              rcases hd with h | ⟨g', hg', sl2, hdg⟩
              · rw [h]; exact ⟨(hEpHd sl).2.2.2.1, (hEpHd sl).2.2.2.2.1⟩
              · have hD' := hdisj g' hg'; rcases hdg with h | h | ⟨x, hx, h1 | h2⟩
                · rw [h]; exact ⟨endpoint_ne_of_id_ne hD'.1.symm, endpoint_ne_of_id_ne hD'.2.2.2.1.symm⟩
                · rw [h]; exact ⟨endpoint_ne_of_id_ne hD'.2.1.symm, endpoint_ne_of_id_ne hD'.2.2.2.2.1.symm⟩
                · rw [h1]; exact ⟨endpoint_ne_of_id_ne (hD'.2.2.1 x hx).1.symm, endpoint_ne_of_id_ne (hD'.2.2.2.2.2.1 x hx).1.symm⟩
                · rw [h2]; exact ⟨endpoint_ne_of_id_ne (hD'.2.2.1 x hx).2.symm, endpoint_ne_of_id_ne (hD'.2.2.2.2.2.1 x hx).2.symm⟩
            ⟨hneS.1, hneD.1, hneS.2, hneD.2⟩))
      have hPinNext : PointwiseEq (PosHomeo.comp P_in wNext) PosHomeo.id := fun t => by change wNext.fwd (P_in.fwd t) = t; rw [hwNextEq (P_in.fwd t)]; let B := nativeBetaBridge w0; change wOut.fwd (B.fwd (wL.fwd (B.bwd (wIn.fwd (P_in.fwd t))))) = t; have hp : wIn.fwd (P_in.fwd t) = t := hPin t; have hl : wL.fwd (B.bwd t) = B.bwd t := hwLid (B.bwd t); rw [hp, hl, B.fwd_bwd, hwOutId]; rfl
      have hRec := ih hC1 hLoop1 hSp1 hwNext hPinNext (fun g hg => hLidGs g (List.mem_cons_of_mem _ hg)) (fun g hg => hEpGs g (List.mem_cons_of_mem _ hg)); rcases hRec with ⟨schedR, netF, pnsR, hRunR, hCommR, hCF, hnidF, hTrR, hChRest, hLoopF, hndF, hkeepF⟩
      refine ⟨(lamId, appId) :: schedR, netF, none :: pnsR, by rw [runOpSched_step hnet1 hpn1, hRunR], by simp only [List.count_cons, show (none == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, hCommR], hCF, hnidF.trans hnid1, validTrace_step hnet1 (singleLoopCert hC hwLpL hwLpLok) hV1 hTrR, hChRest, hLoopF, fun nd hnd hne => let hHd := hne (lamId, [], appId) (List.mem_cons_self ..)
                hndF nd ((hnd1 nd).mpr ⟨hnd, hHd.1, hHd.2⟩) (fun g hg => hne g (List.mem_cons_of_mem _ hg)), fun e he hne => let hHd := hne (lamId, [], appId) (List.mem_cons_self ..)
                hkeepF e (hkeep1_ex e he hHd) (fun g hg => hne g (List.mem_cons_of_mem _ hg))⟩
    | cons xh xt =>
      let xs := xh :: xt; have hNeXs : xs ≠ [] := List.cons_ne_nil xh xt; obtain ⟨wHead, hwHead⟩ := betaDChain_headWire hL.chain; obtain ⟨xLast, hxLast, wTail, hwTail⟩ := betaDChain_tail_wire hNeXs hL.chain; have hHeadNe : betaDChainNextDst (.node lamId .p2) xs ≠ .node lamId .p1 ∧ betaDChainNextDst (.node lamId .p2) xs ≠ .node lamId .p2 ∧ betaDChainNextDst (.node lamId .p2) xs ≠ .node appId .p1 ∧
          betaDChainNextDst (.node lamId .p2) xs ≠ .node appId .p2 := by
        simp only [xs, betaDChainNextDst]; exact ep4_s (hL.notIn xh (List.mem_cons_self ..)).1.symm (hneA.2 xh (List.mem_cons_self ..)).1.symm
      have hS1 := step_beta_clean hC lamId appId uLam uA ⟨.node lamId .p0, .node appId .p0, w0⟩
        huLam huA hw0 huLamId huAid huLamT huAt rfl rfl hwHead hwTail hwIn hwOut
        hHeadNe (ep4_s (hL.notIn xLast hxLast).2.symm (hneA.2 xLast hxLast).2.symm)
        ⟨(hEpHd .p1).1, (hEpHd .p2).1, (hEpHd .p1).2.1, (hEpHd .p2).2.1⟩
        ⟨(hneNext .p1).1, (hneNext .p2).1, (hneNext .p1).2.1, (hneNext .p2).2.1⟩
      rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hnd1, hinHead1, hTailNext1, hkeep1⟩; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net lamId appId).1 = net1 at *
      have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpL hwLpLok) lamId appId := by
        refine ValidNBH1StepLoop.offSpine uLam uA _ hfu1 hfv1 hfm1 (Or.inr (Or.inr ⟨huLamT, huAt⟩)) ?_ ?_ ?_ ?_ <;>
          simp [singleLoopCert, hLidHd.1.symm, hLidHd.2.1.symm]
      have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lamId sl ∧ e.dst ≠ .node lamId sl ∧ e.src ≠ .node appId sl ∧ e.dst ≠ .node appId sl) → e ∈ net1.wires := fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
      have hLoop1 : CleanLoopGadget net1 lid dstL := ⟨⟨uLp, (hnd1 uLp).mpr ⟨huLpm, huLpid ▸ hLidHd.1, huLpid ▸ hLidHd.2.1⟩, huLpid, huLpt⟩, ⟨wLp0, hkeep1_ex _ hwLp0 (fun sl => ⟨endpoint_ne_of_id_ne hLidHd.1, (hEpHd sl).2.2.2.2.2.2.1, endpoint_ne_of_id_ne hLidHd.2.1, (hEpHd sl).2.2.2.2.2.2.2.1⟩)⟩, ⟨wLpL, hkeep1_ex _ hwLpL (ep4_w hLidHd.1 hLidHd.1 hLidHd.2.1 hLidHd.2.1), hwLpLok⟩⟩; have hSp1 : EvalLamBetaDSpine (fun w => PointwiseEq w PosHomeo.id) net1 outDst rest := evalLamBetaDSpine_preserve hrest
          (fun g hg nd hnd h =>
            have hD := hdisj g hg
            (hnd1 nd).mpr ⟨hnd,
              by rcases h with h | h | ⟨x, hx, h1 | h2⟩
                 · exact h ▸ hD.1.symm
                 · exact h ▸ hD.2.1.symm
                 · exact h1 ▸ (hD.2.2.1 x hx).1.symm
                 · exact h2 ▸ (hD.2.2.1 x hx).2.symm,
              by rcases h with h | h | ⟨x, hx, h1 | h2⟩
                 · exact h ▸ hD.2.2.2.1.symm
                 · exact h ▸ hD.2.2.2.2.1.symm
                 · exact h1 ▸ (hD.2.2.2.2.2.1 x hx).1.symm
                 · exact h2 ▸ (hD.2.2.2.2.2.1 x hx).2.symm⟩)
          (fun e he ⟨g, hg, sl1, hs⟩ hd => hkeep1_ex e he (fun sl =>
            have hD := hdisj g hg
            have hneS : e.src ≠ .node lamId sl ∧ e.src ≠ .node appId sl := by
              rcases hs with h | h | ⟨x, hx, h1 | h2⟩
              · rw [h]; exact ⟨endpoint_ne_of_id_ne hD.1.symm, endpoint_ne_of_id_ne hD.2.2.2.1.symm⟩
              · rw [h]; exact ⟨endpoint_ne_of_id_ne hD.2.1.symm, endpoint_ne_of_id_ne hD.2.2.2.2.1.symm⟩
              · rw [h1]; exact ⟨endpoint_ne_of_id_ne (hD.2.2.1 x hx).1.symm, endpoint_ne_of_id_ne (hD.2.2.2.2.2.1 x hx).1.symm⟩
              · rw [h2]; exact ⟨endpoint_ne_of_id_ne (hD.2.2.1 x hx).2.symm, endpoint_ne_of_id_ne (hD.2.2.2.2.2.1 x hx).2.symm⟩
            have hneD : e.dst ≠ .node lamId sl ∧ e.dst ≠ .node appId sl := by
              rcases hd with h | ⟨g', hg', sl2, hdg⟩
              · rw [h]; exact ⟨(hEpHd sl).2.2.2.1, (hEpHd sl).2.2.2.2.1⟩
              · have hD' := hdisj g' hg'; rcases hdg with h | h | ⟨x, hx, h1 | h2⟩
                · rw [h]; exact ⟨endpoint_ne_of_id_ne hD'.1.symm, endpoint_ne_of_id_ne hD'.2.2.2.1.symm⟩
                · rw [h]; exact ⟨endpoint_ne_of_id_ne hD'.2.1.symm, endpoint_ne_of_id_ne hD'.2.2.2.2.1.symm⟩
                · rw [h1]; exact ⟨endpoint_ne_of_id_ne (hD'.2.2.1 x hx).1.symm, endpoint_ne_of_id_ne (hD'.2.2.2.2.2.1 x hx).1.symm⟩
                · rw [h2]; exact ⟨endpoint_ne_of_id_ne (hD'.2.2.1 x hx).2.symm, endpoint_ne_of_id_ne (hD'.2.2.2.2.2.1 x hx).2.symm⟩
            ⟨hneS.1, hneD.1, hneS.2, hneD.2⟩))
      let B := nativeBetaBridge w0; let wNext := PosHomeo.comp (PosHomeo.comp wTail B) wOut; let P_tail : PosHomeo := PosHomeo.comp B.inv wTail.inv; have hPtailW : PointwiseEq (PosHomeo.comp P_tail wNext) PosHomeo.id := fun t => by change wOut.fwd (B.fwd (wTail.fwd (wTail.bwd (B.bwd t)))) = t; rw [wTail.fwd_bwd, B.fwd_bwd, hwOutId]; rfl
      have hRec := ih hC1 hLoop1 hSp1 hTailNext1 hPtailW (fun g hg => hLidGs g (List.mem_cons_of_mem _ hg))
        (fun g hg sl =>
          let hD := hdisj g hg; let hE := hEpGs g (List.mem_cons_of_mem _ hg); let hX := hD.2.2.2.2.2.2 xLast hxLast
          ⟨endpoint_ne_of_id_ne hX.2.2.1, endpoint_ne_of_id_ne hX.2.2.2.1, fun z hz => ⟨endpoint_ne_of_id_ne (hX.2.2.2.2 z hz).2.2.1, endpoint_ne_of_id_ne (hX.2.2.2.2 z hz).2.2.2⟩, (hE sl).2.2.2.1, (hE sl).2.2.2.2.1, (hE sl).2.2.2.2.2.1, (hE sl).2.2.2.2.2.2.1, (hE sl).2.2.2.2.2.2.2.1, (hE sl).2.2.2.2.2.2.2.2⟩)
      rcases hRec with ⟨schedR, netF, pnsR, hRunR, hCommR, hCF, hnidF, hTrR, hChRest, hLoopF, hndF, hkeepF⟩
      have hChAll : BetaDChain netF inSrc outDst P_in PosHomeo.id (xs ++ rest.flatMap (fun g => g.2.1)) := by
        refine betaDChain_scale_and_splice hNeXs hL.chain (PosRat.le_of_lt (nativeBetaBridge_subOne 0 w0)) ?_ ?_ (fun x hx sl => (hEpHd sl).2.2.1 x hx) (fun x hx sl => (hEpHd sl).2.2.2.2.2.1 x hx) (fun x hx y hy => by rcases List.mem_flatMap.mp hy with ⟨g, hg, hyg⟩; exact (hdisj g hg).2.2.2.2.2.2 x hx |>.2.2.2.2 y hyg)
          (fun x hx nd hnd h =>
            have hnd1' : nd ∈ net1.nodes := (hnd1 nd).mpr ⟨hnd, by rcases h with h | h <;> rw [h]; exact (hL.notIn x hx).1.symm; exact (hL.notIn x hx).2.symm,
              by rcases h with h | h <;> rw [h]; exact (hneA.2 x hx).1.symm; exact (hneA.2 x hx).2.symm⟩
            hndF nd hnd1' (fun g hg =>
              have hX := (hdisj g hg).2.2.2.2.2.2 x hx
              by rcases h with h | h <;> rw [h]
                 · exact ⟨hX.1, hX.2.1⟩
                 · exact ⟨hX.2.2.1, hX.2.2.2.1⟩))
          (fun e he ⟨x, hx, sl1, hs⟩ ⟨y, hy, sl2, hd'⟩ =>
            have he1 : e ∈ net1.wires := hkeep1_ex e he (fun sl =>
              ⟨by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hL.notIn x hx).1.symm | exact (hL.notIn x hx).2.symm), by rcases hd' with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hL.notIn y hy).1.symm | exact (hL.notIn y hy).2.symm), by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hneA.2 x hx).1.symm | exact (hneA.2 x hx).2.symm),
               by rcases hd' with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hneA.2 y hy).1.symm | exact (hneA.2 y hy).2.symm)⟩)
            hkeepF e he1 (fun g hg sl =>
              have hX := (hdisj g hg).2.2.2.2.2.2 x hx; have hY := (hdisj g hg).2.2.2.2.2.2 y hy
              ⟨by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact hX.1 | exact hX.2.2.1), by rcases hd' with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact hY.1 | exact hY.2.2.1), by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact hX.2.1 | exact hX.2.2.2.1),
               by rcases hd' with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact hY.2.1 | exact hY.2.2.2.1)⟩))
        · intro w hw; have heq := hC.pl.1 _ hw _ hwHead rfl; cases heq
          have hinF : ⟨inSrc, .node xh.1 .p0, PosHomeo.comp wIn (PosHomeo.comp B.inv wHead)⟩ ∈ netF.wires := hkeepF _ hinHead1 (fun g hg sl =>
              have hP := (hdisj g hg).2.2.2.2.2.2 xh (List.mem_cons_self ..); have hE := hEpGs g (List.mem_cons_of_mem _ hg) sl
              ⟨hE.1, endpoint_ne_of_id_ne hP.1, hE.2.1, endpoint_ne_of_id_ne hP.2.1⟩)
          refine ⟨PosHomeo.comp wIn (PosHomeo.comp B.inv wHead), hinF, fun t => ?_⟩
          change wHead.fwd (B.bwd (wIn.fwd (P_in.fwd t))) = wHead.fwd (B.bwd t); have hp : wIn.fwd (P_in.fwd t) = t := hPin t; rw [hp]
        · intro lastSrc wT P_mid hwT _ hPm; have heq := hC.pl.2 _ hwT _ hwTail rfl; cases heq; have hPmidEq : PointwiseEq P_tail P_mid := fun t => by have h1 : wTail.fwd (P_mid.fwd t) = B.bwd t := hPm t; have h2 := congrArg wTail.bwd h1; rw [wTail.bwd_fwd] at h2; exact h2.symm
          exact betaDChain_remap hChRest hPmidEq (fun w hw => ⟨w, hw, pointwiseEq_refl w⟩) (fun _ w _ hw _ => ⟨w, hw, pointwiseEq_refl w⟩)
            (fun y hy sl => by
              rcases List.mem_flatMap.mp hy with ⟨g, hg, hyg⟩; have hX := (hdisj g hg).2.2.2.2.2.2 xLast hxLast |>.2.2.2.2 y hyg
              exact ⟨endpoint_ne_of_id_ne hX.2.2.1, endpoint_ne_of_id_ne hX.2.2.2⟩)
            (fun y hy sl => by
              rcases List.mem_flatMap.mp hy with ⟨g, hg, hyg⟩
              exact (hEpGs g (List.mem_cons_of_mem _ hg) sl).2.2.2.2.2.1 y hyg)
            (fun _ _ _ h _ => h) (fun _ h _ _ => h)
      refine ⟨(lamId, appId) :: schedR, netF, none :: pnsR, by rw [runOpSched_step hnet1 hpn1, hRunR], by simp only [List.count_cons, show (none == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, hCommR], hCF, hnidF.trans hnid1, validTrace_step hnet1 (singleLoopCert hC hwLpL hwLpLok) hV1 hTrR, hChAll, hLoopF, fun nd hnd hne => let hHd := hne (lamId, xs, appId) (List.mem_cons_self ..)
                hndF nd ((hnd1 nd).mpr ⟨hnd, hHd.1, hHd.2⟩) (fun g hg => hne g (List.mem_cons_of_mem _ hg)), fun e he hne => let hHd := hne (lamId, xs, appId) (List.mem_cons_self ..)
                hkeepF e (hkeep1_ex e he hHd) (fun g hg => hne g (List.mem_cons_of_mem _ hg))⟩
private theorem evalLamBetaDSpine_any {WPred : PosHomeo → Prop} (gs : List (Nat × List (Nat × Nat) × Nat)) : ∀ {net : OpNet}, CleanOpState net → ∀ (lid : Nat) (topDst : PortEndpoint), EvalLamBetaDSpine WPred net topDst gs → CleanLoopGadget net lid (lamBetaDSpineNextDst topDst gs) → (∀ g ∈ gs, lid ≠ g.1 ∧ lid ≠ g.2.2 ∧ ∀ x ∈ g.2.1, lid ≠ x.1 ∧ lid ≠ x.2) → (∀ sl, topDst ≠ .node lid sl) → (∀ g ∈ gs, ∀ sl, topDst ≠ .node g.1 sl ∧ topDst ≠ .node g.2.2 sl ∧ ∀ x ∈ g.2.1, topDst ≠ .node x.1 sl ∧ topDst ≠ .node x.2 sl) → ∃ (sched : List (Nat × Nat)) (finalId : Nat) (netF : OpNet) (pns : List (Option PNKind)), runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧ pns.count (some .comm) = 0 ∧ CleanOpState netF ∧ net.nextId ≤ netF.nextId ∧ (finalId = lid ∨ net.nextId ≤ finalId) ∧ ValidNBH1LoopTrace net sched ∧ CleanLoopGadget netF finalId topDst ∧ (∀ nd ∈ net.nodes, nd.id ≠ lid → (∀ g ∈ gs, nd.id ≠ g.1 ∧ nd.id ≠ g.2.2 ∧ ∀ x ∈ g.2.1, nd.id ≠ x.1 ∧ nd.id ≠ x.2) → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lid sl ∧ e.dst ≠ .node lid sl ∧ ∀ g ∈ gs, e.src ≠ .node g.1 sl ∧ e.dst ≠ .node g.1 sl ∧ e.src ≠ .node g.2.2 sl ∧ e.dst ≠ .node g.2.2 sl ∧ ∀ x ∈ g.2.1, e.src ≠ .node x.1 sl ∧ e.dst ≠ .node x.1 sl ∧ e.src ≠ .node x.2 sl ∧ e.dst ≠ .node x.2 sl) → e ∈ netF.wires) := by
  induction gs with
  | nil =>
    intro net hC lid topDst _ hLoop _ _ _; obtain ⟨_, heL, hwL⟩ := hLoop.hasWL
    exact ⟨[], lid, net, [], rfl, rfl, hC, Nat.le_refl _, Or.inl rfl, ⟨singleLoopCert hC heL hwL⟩, hLoop,
      fun _ h _ _ => h, fun _ h _ => h⟩
  | cons hd rest ih =>
    intro net hC lid topDst hSp hLoop hLidDisj hTopLid hTopDisj; rcases hd with ⟨lamId, xs, appId⟩
    rcases hSp with ⟨hL, ⟨uA, huA, huAid, huAt⟩, ⟨wOut, hwOut, _⟩, hneA, hneNext, hdisj, hrest⟩; have hLidHd := hLidDisj (lamId, xs, appId) (List.mem_cons_self ..); obtain ⟨uLam, huLam, huLamId, huLamT⟩ := hL.hasLam; obtain ⟨w0, hw0⟩ := hL.hasW0; obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop.hasL; obtain ⟨wLp0, hwLp0⟩ := hLoop.hasW0; obtain ⟨wLpL, hwLpL, hwLpLok⟩ := hLoop.hasWL; let nextDst := lamBetaDSpineNextDst topDst rest
    cases xs with
    | nil =>
      obtain ⟨wL, hwLm, _⟩ := hL.chain; have hS1 := step_loopBeta_clean hC lamId appId uLam uA ⟨.node lamId .p0, .node appId .p0, w0⟩
        huLam huA hw0 huLamId huAid huLamT huAt rfl rfl hwLm hwLp0 hwOut
        (ep4_s hLidHd.1 hLidHd.2.1)
        ⟨(hneNext .p1).1, (hneNext .p2).1, (hneNext .p1).2.1, (hneNext .p2).2.1⟩
      rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hnd1, ⟨wNext, hwNext, _⟩, hkeep1⟩; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net lamId appId).1 = net1 at *
      have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpL hwLpLok) lamId appId := by
        refine ValidNBH1StepLoop.offSpine uLam uA _ hfu1 hfv1 hfm1 (Or.inr (Or.inr ⟨huLamT, huAt⟩)) ?_ ?_ ?_ ?_ <;>
          simp [singleLoopCert, hLidHd.1.symm, hLidHd.2.1.symm]
      have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lamId sl ∧ e.dst ≠ .node lamId sl ∧ e.src ≠ .node appId sl ∧ e.dst ≠ .node appId sl) → e ∈ net1.wires := fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
      have hLoop1 : CleanLoopGadget net1 lid nextDst := ⟨⟨uLp, (hnd1 uLp).mpr ⟨huLpm, huLpid ▸ hLidHd.1, huLpid ▸ hLidHd.2.1⟩, huLpid, huLpt⟩, ⟨wNext, hwNext⟩, ⟨wLpL, hkeep1_ex _ hwLpL (ep4_w hLidHd.1 hLidHd.1 hLidHd.2.1 hLidHd.2.1), hwLpLok⟩⟩; have hSp1 : EvalLamBetaDSpine WPred net1 topDst rest := evalLamBetaDSpine_preserve hrest
          (fun g hg nd hnd h =>
            have hD := hdisj g hg
            (hnd1 nd).mpr ⟨hnd,
              by rcases h with h | h | ⟨x, hx, h1 | h2⟩
                 · exact h ▸ hD.1.symm
                 · exact h ▸ hD.2.1.symm
                 · exact h1 ▸ (hD.2.2.1 x hx).1.symm
                 · exact h2 ▸ (hD.2.2.1 x hx).2.symm,
              by rcases h with h | h | ⟨x, hx, h1 | h2⟩
                 · exact h ▸ hD.2.2.2.1.symm
                 · exact h ▸ hD.2.2.2.2.1.symm
                 · exact h1 ▸ (hD.2.2.2.2.2.1 x hx).1.symm
                 · exact h2 ▸ (hD.2.2.2.2.2.1 x hx).2.symm⟩)
          (fun e he ⟨g, hg, sl1, hs⟩ hd => hkeep1_ex e he (fun sl =>
            have hD := hdisj g hg
            have hneS : e.src ≠ .node lamId sl ∧ e.src ≠ .node appId sl := by
              rcases hs with h | h | ⟨x, hx, h1 | h2⟩
              · rw [h]; exact ⟨endpoint_ne_of_id_ne hD.1.symm, endpoint_ne_of_id_ne hD.2.2.2.1.symm⟩
              · rw [h]; exact ⟨endpoint_ne_of_id_ne hD.2.1.symm, endpoint_ne_of_id_ne hD.2.2.2.2.1.symm⟩
              · rw [h1]; exact ⟨endpoint_ne_of_id_ne (hD.2.2.1 x hx).1.symm, endpoint_ne_of_id_ne (hD.2.2.2.2.2.1 x hx).1.symm⟩
              · rw [h2]; exact ⟨endpoint_ne_of_id_ne (hD.2.2.1 x hx).2.symm, endpoint_ne_of_id_ne (hD.2.2.2.2.2.1 x hx).2.symm⟩
            have hneD : e.dst ≠ .node lamId sl ∧ e.dst ≠ .node appId sl := by
              rcases hd with h | ⟨g', hg', sl2, hdg⟩
              · rw [h]; have hTH := hTopDisj (lamId, [], appId) (List.mem_cons_self ..) sl; exact ⟨hTH.1, hTH.2.1⟩
              · have hD' := hdisj g' hg'; rcases hdg with h | h | ⟨x, hx, h1 | h2⟩
                · rw [h]; exact ⟨endpoint_ne_of_id_ne hD'.1.symm, endpoint_ne_of_id_ne hD'.2.2.2.1.symm⟩
                · rw [h]; exact ⟨endpoint_ne_of_id_ne hD'.2.1.symm, endpoint_ne_of_id_ne hD'.2.2.2.2.1.symm⟩
                · rw [h1]; exact ⟨endpoint_ne_of_id_ne (hD'.2.2.1 x hx).1.symm, endpoint_ne_of_id_ne (hD'.2.2.2.2.2.1 x hx).1.symm⟩
                · rw [h2]; exact ⟨endpoint_ne_of_id_ne (hD'.2.2.1 x hx).2.symm, endpoint_ne_of_id_ne (hD'.2.2.2.2.2.1 x hx).2.symm⟩
            ⟨hneS.1, hneD.1, hneS.2, hneD.2⟩))
      have hRec := ih hC1 lid topDst hSp1 hLoop1 (fun g hg => hLidDisj g (List.mem_cons_of_mem _ hg)) hTopLid (fun g hg => hTopDisj g (List.mem_cons_of_mem _ hg)); rcases hRec with ⟨schedR, finalId, netF, pnsR, hRunR, hCommR, hCF, hnidF, hFinRng, hTrR, hLoopF, hndF, hkeepF⟩
      rw [hnid1] at hnidF hFinRng
      refine ⟨(lamId, appId) :: schedR, finalId, netF, none :: pnsR, by rw [runOpSched_step hnet1 hpn1, hRunR], by simp only [List.count_cons, show (none == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, hCommR], hCF, hnidF, hFinRng, validTrace_step hnet1 (singleLoopCert hC hwLpL hwLpLok) hV1 hTrR, hLoopF, fun nd hnd hl hgs => let hHd := hgs (lamId, [], appId) (List.mem_cons_self ..)
                hndF nd ((hnd1 nd).mpr ⟨hnd, hHd.1, hHd.2.1⟩) hl (fun g hg => hgs g (List.mem_cons_of_mem _ hg)), fun e he hall =>
                have he1 := hkeep1_ex e he (fun sl => let hHd := (hall sl).2.2 (lamId, [], appId) (List.mem_cons_self ..); ⟨hHd.1, hHd.2.1, hHd.2.2.1, hHd.2.2.2.1⟩)
                hkeepF e he1 (fun sl => ⟨(hall sl).1, (hall sl).2.1, fun g hg => (hall sl).2.2 g (List.mem_cons_of_mem _ hg)⟩)⟩
    | cons xh xt =>
      let xs := xh :: xt; have hNeXs : xs ≠ [] := List.cons_ne_nil xh xt; obtain ⟨wHead, hwHead⟩ := betaDChain_headWire hL.chain; obtain ⟨xLast, hxLast, wTail, hwTail⟩ := betaDChain_tail_wire hNeXs hL.chain; have hHeadNe : betaDChainNextDst (.node lamId .p2) xs ≠ .node lamId .p1 ∧ betaDChainNextDst (.node lamId .p2) xs ≠ .node lamId .p2 ∧ betaDChainNextDst (.node lamId .p2) xs ≠ .node appId .p1 ∧
          betaDChainNextDst (.node lamId .p2) xs ≠ .node appId .p2 := by
        simp only [xs, betaDChainNextDst]; exact ep4_s (hL.notIn xh (List.mem_cons_self ..)).1.symm (hneA.2 xh (List.mem_cons_self ..)).1.symm
      have hS1 := step_beta_clean hC lamId appId uLam uA ⟨.node lamId .p0, .node appId .p0, w0⟩
        huLam huA hw0 huLamId huAid huLamT huAt rfl rfl hwHead hwTail hwLp0 hwOut
        hHeadNe (ep4_s (hL.notIn xLast hxLast).2.symm (hneA.2 xLast hxLast).2.symm)
        (ep4_s hLidHd.1 hLidHd.2.1)
        ⟨(hneNext .p1).1, (hneNext .p2).1, (hneNext .p1).2.1, (hneNext .p2).2.1⟩
      rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hnd1, hLpHead1, hTailNext1, hkeep1⟩; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net lamId appId).1 = net1 at *
      have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpL hwLpLok) lamId appId := by
        refine ValidNBH1StepLoop.offSpine uLam uA _ hfu1 hfv1 hfm1 (Or.inr (Or.inr ⟨huLamT, huAt⟩)) ?_ ?_ ?_ ?_ <;>
          simp [singleLoopCert, hLidHd.1.symm, hLidHd.2.1.symm]
      have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lamId sl ∧ e.dst ≠ .node lamId sl ∧ e.src ≠ .node appId sl ∧ e.dst ≠ .node appId sl) → e ∈ net1.wires := fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1 (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
      have hRaw1 : BetaDChainRaw net1 (.node lid .p0) nextDst xs := by
        refine betaDChain_to_raw_remap hL.chain ?_ ?_ (fun x hx sl => ⟨endpoint_ne_of_id_ne (hLidHd.2.2 x hx).1, endpoint_ne_of_id_ne (hLidHd.2.2 x hx).2⟩) (fun x hx sl => (hneNext sl).2.2 x hx)
          (fun x hx nd hnd h => (hnd1 nd).mpr ⟨hnd, by rcases h with h | h <;> rw [h]; exact (hL.notIn x hx).1.symm; exact (hL.notIn x hx).2.symm,
            by rcases h with h | h <;> rw [h]; exact (hneA.2 x hx).1.symm; exact (hneA.2 x hx).2.symm⟩)
          (fun e he ⟨x, hx, sl1, hs⟩ ⟨y, hy, sl2, hd⟩ => hkeep1_ex e he (fun sl =>
            ⟨by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hL.notIn x hx).1.symm | exact (hL.notIn x hx).2.symm), by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hL.notIn y hy).1.symm | exact (hL.notIn y hy).2.symm), by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hneA.2 x hx).1.symm | exact (hneA.2 x hx).2.symm),
             by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hneA.2 y hy).1.symm | exact (hneA.2 y hy).2.symm)⟩))
        · intro w hw; have heq := hC.pl.1 _ hw _ hwHead rfl; cases heq; exact ⟨_, hLpHead1⟩
        · intro lastSrc w _ hw _; have heq := hC.pl.2 _ hw _ hwTail rfl; cases heq; exact ⟨_, hTailNext1⟩
      have hNextNeLid : ∀ sl, nextDst ≠ .node lid sl := by
        cases rest with
        | nil => exact hTopLid
        | cons nxt _ => intro sl; exact endpoint_ne_of_id_ne (hLidDisj nxt (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.1.symm
      have hEval := evalBetaDChain_to_loop xs hC1 lid nextDst ⟨uLp, (hnd1 uLp).mpr ⟨huLpm, huLpid ▸ hLidHd.1, huLpid ▸ hLidHd.2.1⟩, huLpid, huLpt⟩ ⟨wLpL, hkeep1_ex _ hwLpL (ep4_w hLidHd.1 hLidHd.1 hLidHd.2.1 hLidHd.2.1), hwLpLok⟩
        hLidHd.2.2 hNextNeLid hRaw1
      rcases hEval with ⟨schedE, midId, net2, pnsE, hRunE, hCommE, hC2, hnid2, hMidRng, hTrE, hLoop2, hnd2, hkeep2⟩; rw [hnid1] at hnid2 hMidRng; have hltRest := evalLamBetaDSpine_lt hC.wf hrest
      have hltTop : ∀ id sl, topDst = .node id sl → id < net.nextId := by
        have hAux : ∀ (l : List (Nat × List (Nat × Nat) × Nat)), l ≠ [] → EvalLamBetaDSpine WPred net topDst l →
            ∀ id sl, topDst = .node id sl → id < net.nextId := by
          intro l; induction l with
          | nil => intro hne; exact False.elim (hne rfl)
          | cons p r ihr =>
            intro _ hS; rcases p with ⟨_, _, a⟩; rcases hS with ⟨_, _, ⟨_, hw, _⟩, _, _, _, hr⟩
            cases r with | nil => exact (hC.wf.wireLt _ hw).2 | cons _ _ => exact ihr (List.cons_ne_nil _ _) hr
        cases rest with | nil => exact (hC.wf.wireLt _ hwOut).2 | cons _ _ => exact hAux _ (List.cons_ne_nil _ _) hrest
      have hSp2 : EvalLamBetaDSpine WPred net2 topDst rest := evalLamBetaDSpine_preserve hrest
          (fun g hg nd hnd h =>
            have hD := hdisj g hg; have hL' := hLidDisj g (List.mem_cons_of_mem _ hg)
            have hneLA : nd.id ≠ lamId ∧ nd.id ≠ appId := by
              rcases h with h | h | ⟨x, hx, h1 | h2⟩
              · exact ⟨h ▸ hD.1.symm, h ▸ hD.2.2.2.1.symm⟩
              · exact ⟨h ▸ hD.2.1.symm, h ▸ hD.2.2.2.2.1.symm⟩
              · exact ⟨h1 ▸ (hD.2.2.1 x hx).1.symm, h1 ▸ (hD.2.2.2.2.2.1 x hx).1.symm⟩
              · exact ⟨h2 ▸ (hD.2.2.1 x hx).2.symm, h2 ▸ (hD.2.2.2.2.2.1 x hx).2.symm⟩
            have hneLid : nd.id ≠ lid := by
              rcases h with h | h | ⟨x, hx, h1 | h2⟩
              · exact h ▸ hL'.1.symm
              · exact h ▸ hL'.2.1.symm
              · exact h1 ▸ (hL'.2.2 x hx).1.symm
              · exact h2 ▸ (hL'.2.2 x hx).2.symm
            have hneXs : ∀ y ∈ xs, nd.id ≠ y.1 ∧ nd.id ≠ y.2 := fun y hy => by
              have hyD := hD.2.2.2.2.2.2 y hy; rcases h with h | h | ⟨x, hx, h1 | h2⟩
              · exact ⟨h ▸ hyD.1.symm, h ▸ hyD.2.2.1.symm⟩
              · exact ⟨h ▸ hyD.2.1.symm, h ▸ hyD.2.2.2.1.symm⟩
              · exact ⟨h1 ▸ (hyD.2.2.2.2 x hx).1.symm, h1 ▸ (hyD.2.2.2.2 x hx).2.2.1.symm⟩
              · exact ⟨h2 ▸ (hyD.2.2.2.2 x hx).2.1.symm, h2 ▸ (hyD.2.2.2.2 x hx).2.2.2.symm⟩
            hnd2 nd ((hnd1 nd).mpr ⟨hnd, hneLA.1, hneLA.2⟩) hneLid hneXs)
          (fun e he ⟨g, hg, sl1, hs⟩ hd => by
            have hGne : ∀ (ep : PortEndpoint) (g' : Nat × List (Nat × Nat) × Nat), g' ∈ rest → (∃ sl, ep = .node g'.1 sl ∨ ep = .node g'.2.2 sl ∨ ∃ x ∈ g'.2.1, ep = .node x.1 sl ∨ ep = .node x.2 sl) → ∀ sl, ep ≠ .node lamId sl ∧ ep ≠ .node appId sl ∧ ep ≠ .node lid sl ∧
                      ∀ y ∈ xs, ep ≠ .node y.1 sl ∧ ep ≠ .node y.2 sl := by
              intro ep g' hg' ⟨_, hep⟩ sl; have hD := hdisj g' hg'; have hL' := hLidDisj g' (List.mem_cons_of_mem _ hg'); rcases hep with rfl | rfl | ⟨x, hx, rfl | rfl⟩
              · exact ⟨endpoint_ne_of_id_ne hD.1.symm, endpoint_ne_of_id_ne hD.2.2.2.1.symm, endpoint_ne_of_id_ne hL'.1.symm,
                  fun y hy => ⟨endpoint_ne_of_id_ne (hD.2.2.2.2.2.2 y hy).1.symm, endpoint_ne_of_id_ne (hD.2.2.2.2.2.2 y hy).2.2.1.symm⟩⟩
              · exact ⟨endpoint_ne_of_id_ne hD.2.1.symm, endpoint_ne_of_id_ne hD.2.2.2.2.1.symm, endpoint_ne_of_id_ne hL'.2.1.symm,
                  fun y hy => ⟨endpoint_ne_of_id_ne (hD.2.2.2.2.2.2 y hy).2.1.symm, endpoint_ne_of_id_ne (hD.2.2.2.2.2.2 y hy).2.2.2.1.symm⟩⟩
              · exact ⟨endpoint_ne_of_id_ne (hD.2.2.1 x hx).1.symm, endpoint_ne_of_id_ne (hD.2.2.2.2.2.1 x hx).1.symm, endpoint_ne_of_id_ne (hL'.2.2 x hx).1.symm,
                  fun y hy => ⟨endpoint_ne_of_id_ne ((hD.2.2.2.2.2.2 y hy).2.2.2.2 x hx).1.symm, endpoint_ne_of_id_ne ((hD.2.2.2.2.2.2 y hy).2.2.2.2 x hx).2.2.1.symm⟩⟩
              · exact ⟨endpoint_ne_of_id_ne (hD.2.2.1 x hx).2.symm, endpoint_ne_of_id_ne (hD.2.2.2.2.2.1 x hx).2.symm, endpoint_ne_of_id_ne (hL'.2.2 x hx).2.symm, fun y hy => ⟨endpoint_ne_of_id_ne ((hD.2.2.2.2.2.2 y hy).2.2.2.2 x hx).2.1.symm, endpoint_ne_of_id_ne ((hD.2.2.2.2.2.2 y hy).2.2.2.2 x hx).2.2.2.symm⟩⟩
            have hS := hGne e.src g hg ⟨sl1, hs⟩; have hD : ∀ sl, e.dst ≠ .node lamId sl ∧ e.dst ≠ .node appId sl ∧ e.dst ≠ .node lid sl ∧
                ∀ y ∈ xs, e.dst ≠ .node y.1 sl ∧ e.dst ≠ .node y.2 sl := by
              rcases hd with h | ⟨g', hg', sl2, hdg⟩
              · rw [h]; intro sl; have hTopHd := hTopDisj (lamId, xs, appId) (List.mem_cons_self ..) sl; exact ⟨hTopHd.1, hTopHd.2.1, hTopLid sl, hTopHd.2.2⟩
              · exact hGne e.dst g' hg' ⟨sl2, hdg⟩
            exact hkeep2 e (hkeep1_ex e he (fun sl => ⟨(hS sl).1, (hD sl).1, (hS sl).2.1, (hD sl).2.1⟩))
              (fun sl => ⟨(hS sl).2.2.1, (hD sl).2.2.1, fun y hy => ⟨((hS sl).2.2.2 y hy).1, ((hD sl).2.2.2 y hy).1, ((hS sl).2.2.2 y hy).2, ((hD sl).2.2.2 y hy).2⟩⟩))
      have hMidDisj : ∀ g ∈ rest, midId ≠ g.1 ∧ midId ≠ g.2.2 ∧ ∀ x ∈ g.2.1, midId ≠ x.1 ∧ midId ≠ x.2 := fun g hg => by
        rcases hMidRng with rfl | hge
        · exact hLidDisj g (List.mem_cons_of_mem _ hg)
        · have hlt := hltRest g hg; exact ⟨by omega, by omega, fun x hx => have hxlt := hlt.2.2 x hx; ⟨by omega, by omega⟩⟩
      have hTopMid : ∀ sl, topDst ≠ .node midId sl := fun sl h => by
        rcases hMidRng with rfl | hge
        · exact hTopLid sl h
        · exact Nat.not_lt_of_ge hge (hltTop _ sl h)
      have hRec := ih hC2 midId topDst hSp2 hLoop2 hMidDisj hTopMid (fun g hg => hTopDisj g (List.mem_cons_of_mem _ hg)); rcases hRec with ⟨schedR, finalId, netF, pnsR, hRunR, hCommR, hCF, hnidF, hFinRng, hTrR, hLoopF, hndF, hkeepF⟩
      refine ⟨(lamId, appId) :: (schedE ++ schedR), finalId, netF, none :: (pnsE ++ pnsR), by rw [runOpSched_step hnet1 hpn1, runOpSched_append_pair hRunE hRunR], by simp only [List.count_cons, show (none == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, count_comm_append, hCommE, hCommR], hCF, by omega, by rcases hFinRng with rfl | hge; exact hMidRng; exact Or.inr (Nat.le_trans hnid2 hge), validTrace_step hnet1 (singleLoopCert hC hwLpL hwLpLok) hV1 (validNBH1LoopTrace_append_pair hRunE hTrE hTrR), hLoopF, fun nd hnd hl hgs =>
                let hlt := hC.wf.idLt nd hnd; let hHd := hgs (lamId, xs, appId) (List.mem_cons_self ..)
                hndF nd (hnd2 nd ((hnd1 nd).mpr ⟨hnd, hHd.1, hHd.2.1⟩) hl hHd.2.2) (by rcases hMidRng with rfl | hge; exact hl; omega) (fun g hg => hgs g (List.mem_cons_of_mem _ hg)), fun e he hall =>
                let hlt := hC.wf.wireLt e he; have he1 := hkeep1_ex e he (fun sl => let hHd := (hall sl).2.2 (lamId, xs, appId) (List.mem_cons_self ..); ⟨hHd.1, hHd.2.1, hHd.2.2.1, hHd.2.2.2.1⟩); have he2 := hkeep2 e he1 (fun sl => let hHd := (hall sl).2.2 (lamId, xs, appId) (List.mem_cons_self ..); ⟨(hall sl).1, (hall sl).2.1, hHd.2.2.2.2⟩)
                hkeepF e he2 (fun sl => ⟨by rcases hMidRng with rfl | hge; exact (hall sl).1; exact fun h => Nat.not_lt_of_ge hge (hlt.1 _ sl h), by rcases hMidRng with rfl | hge; exact (hall sl).2.1; exact fun h => Nat.not_lt_of_ge hge (hlt.2 _ sl h), fun g hg => (hall sl).2.2 g (List.mem_cons_of_mem _ hg)⟩)⟩
/-! ============================================================================ SECTION 4B: Reusable `S / B / C / W / K` Combinator Reduction Macros 1. `macro_dupLoop_clean` (`CleanLoopGadget` 2-step fan split, `0` `COMM`s — for `S`!) 2. `macro_eraseLoop_clean` (`CleanLoopGadget` 2-step `eraNeg` erasure, `0` `COMM`s — for `C K`!) 3. `macro_applyLoop_to_loop` (`CleanLoopGadget` 1-step application, `0` `COMM`s — for `appProg` & `S`!) 4. `HasBGraph` / `HasCGraph` / `HasWGraph` / `HasSGraph` / `HasKGraph` + exact compilers 5. `macro_reduceB_on_two_chains` (shared `B`-composition reducer for `bComp`, `cFlipB`, `wDiagB`!) 6. `macro_reduceSII` (`S I I` → length-1 `CleanLamBetaDChain`, `0` `COMM`s!) 7. `macro_reduceCKI` (`C K I` → length-0 `CleanLamBetaDChain`, `0` `COMM`s!) ============================================================================ -/
def utKComb : UTLC := .lam (.lam (.var 1))
def utBComb : UTLC := .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))
def utCComb : UTLC := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.var 1))))
def utWComb : UTLC := .lam (.lam (.app (.app (.var 1) (.var 0)) (.var 0)))
def utSComb : UTLC := .lam (.lam (.lam (.app (.app (.var 2) (.var 0)) (.app (.var 1) (.var 0)))))
private theorem step_beta_clean_keep {net : OpNet} {uid vid : Nat} (h : ∀ e ∈ net.wires, e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 → e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 → e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 → e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 → e ∈ (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1.wires) : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node uid sl ∧ e.dst ≠ .node uid sl ∧ e.src ≠ .node vid sl ∧ e.dst ≠ .node vid sl) → e ∈ (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1.wires := fun e he hall => h e he (hall .p0).1 (hall .p1).1 (hall .p2).1 (hall .p0).2.2.1 (hall .p1).2.2.1 (hall .p2).2.2.1 (hall .p0).2.1 (hall .p1).2.1 (hall .p2).2.1 (hall .p0).2.2.2 (hall .p1).2.2.2 (hall .p2).2.2.2
private theorem macro_dupLoop_clean {net : OpNet} (hC : CleanOpState net) {lid fk : Nat} {dst1 dst2 : PortEndpoint} (hLoop : CleanLoopGadget net lid (.node fk .p0)) (hF : ∃ uF ∈ net.nodes, uF.id = fk ∧ uF.tag = .negTag .dupNeg ∧ uF.fanPt = PosRat.one) (hF1 : ∃ wf1 : PosHomeo, ⟨.node fk .p1, dst1, wf1⟩ ∈ net.wires) (hF2 : ∃ wf2 : PosHomeo, ⟨.node fk .p2, dst2, wf2⟩ ∈ net.wires) (hne : lid ≠ fk) (hdst1 : ∀ sl, dst1 ≠ .node lid sl ∧ dst1 ≠ .node fk sl) (hdst2 : ∀ sl, dst2 ≠ .node lid sl ∧ dst2 ≠ .node fk sl) :
    let l0 := net.nextId; let l1 := net.nextId + 1
    ∃ (netF : OpNet), runOpSched (fun _ => nativeBetaBridge) net [(lid, fk), (net.nextId + 2, net.nextId + 3)] = (netF, [none, some .ann]) ∧ CleanOpState netF ∧ netF.nextId = net.nextId + 4 ∧ ValidNBH1LoopTrace net [(lid, fk), (net.nextId + 2, net.nextId + 3)] ∧ CleanLoopGadget netF l0 dst1 ∧ CleanLoopGadget netF l1 dst2 ∧ (∀ nd ∈ net.nodes, nd.id ≠ lid → nd.id ≠ fk → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lid sl ∧ e.dst ≠ .node lid sl ∧ e.src ≠ .node fk sl ∧ e.dst ≠ .node fk sl) →
        e ∈ netF.wires) := by
  obtain ⟨uL, huLm, huLid, huLt⟩ := hLoop.hasL; obtain ⟨w0, hw0m⟩ := hLoop.hasW0; obtain ⟨wL, hwLm, hwLok⟩ := hLoop.hasWL; obtain ⟨uF, huFm, huFid, huFt, _⟩ := hF; obtain ⟨wf1, hwf1m⟩ := hF1; obtain ⟨wf2, hwf2m⟩ := hF2; let N := net.nextId; have hS1 := step_dupLoopLam_clean hC lid fk uL uF ⟨.node lid .p0, .node fk .p0, w0⟩
    huLm huFm hw0m huLid huFid huLt huFt rfl rfl hwLm hwf1m hwf2m
    ⟨(hdst1 .p1).1, (hdst1 .p2).1, (hdst1 .p1).2, (hdst1 .p2).2⟩
    ⟨(hdst2 .p1).1, (hdst2 .p2).1, (hdst2 .p1).2, (hdst2 .p2).2⟩
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hl0m1, hl1m1, hfPm1, hfNm1, hnd1, hl0d1, hl1d2, hfPfN1, hl0fP1, hl1fP1, hfNl01, hfNl11, hkeep1⟩; have hkeep1_ex := step_beta_clean_keep hkeep1; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net lid fk).1 = net1 at *
  have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLm hwLok) lid fk := by
    refine ValidNBH1StepLoop.dupLoopLam uL uF _ hfu1 hfv1 hfm1 huLt huFt ?_ ?_ (Or.inr ?_) (Or.inr ?_) <;>
      simp [singleLoopCert, hne.symm]
  let wFan := dupLamFan uF.fanWire w0; have hFanGe1 : PosRat.one ≤ wFan.fwd PosRat.one := (by change PosRat.one ≤ (liftHomeo (PosHomeo.comp uF.fanWire w0.inv)).fwd (genx.fwd PosRat.one); rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, ← PosRat.addNat_one_one, liftHomeo_eval_addNat_one]; exact PosRat.le_of_lt (PosRat.one_lt_addNat_one _)); let wMid := PosHomeo.comp (PosHomeo.comp PosHomeo.id wL) PosHomeo.id; have hAnn2 : wMid.fwd (wFan.fwd PosRat.one) = wFan.fwd PosRat.one := hwLok.1 _ hFanGe1; have hwMidOk : H1Ok wMid := h1Ok_comp_id_lr hwLok; have hS2 := step_dupAnn_clean hC1 (N + 2) (N + 3) ⟨N + 2, .posTag .dupPos, uF.origin, wFan, uF.baseJ, FanStep.dupLam w0 :: uF.tower⟩ ⟨N + 3, .negTag .dupNeg, uF.origin, wFan, uF.baseJ, FanStep.dupLam w0 :: uF.tower⟩ ⟨.node (N + 2) .p0, .node (N + 3) .p0, wMid⟩
    hfPm1 hfNm1 hfPfN1 rfl rfl rfl rfl rfl rfl hAnn2 hl0fP1 hl1fP1 hfNl01 hfNl11
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl)) (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl)) (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
  rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hnd2, hl0loop2, hl1loop2, hkeep2⟩; have hkeep2_ex := step_beta_clean_keep hkeep2; generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 (N + 2) (N + 3)).1 = net2 at *; rw [hnid1] at hnid2; let C1 := splitLoopCert hC1 (lid := lid) (nat_ne_self_add rfl) (nat_ne_self_add rfl) (nat_ne_self_add rfl)
    (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) hfPfN1 hwMidOk hl0fP1 hl1fP1 hfNl01 hfNl11
  have hV2 : ValidNBH1StepLoop net1 C1 (N + 2) (N + 3) := by
    refine ValidNBH1StepLoop.dupLoopAnn _ _ _ lid N (N + 1) hfu2 hfv2 hfm2 rfl rfl hAnn2 ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [C1, splitLoopCert, N, true_or, ↓reduceIte]
    · simp only [C1, splitLoopCert, N, or_true, ↓reduceIte]
    · simp only [C1, splitLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, or_true, true_or, ↓reduceIte]
    · simp only [C1, splitLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, or_true, ↓reduceIte]
    · simp only [C1, splitLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, or_true, eq_false (nat_ne_add_self rfl : N + 2 ≠ N), eq_false (nat_ne_add rfl : N + 2 ≠ N + 3),
        eq_false (nat_ne_add rfl : N + 2 ≠ N + 1), ↓reduceIte]
    · simp only [C1, splitLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, or_true, eq_false (nat_ne_add_self rfl : N + 3 ≠ N), eq_false (nat_ne_add rfl : N + 3 ≠ N + 2), eq_false (nat_ne_add rfl : N + 3 ≠ N + 1), ↓reduceIte]
  have hwOutOk : H1Ok (PosHomeo.comp PosHomeo.id (PosHomeo.comp (PosHomeo.comp PosHomeo.id wMid) PosHomeo.id)) := h1Ok_of_pointwiseEq (fun _ => rfl) hwMidOk
  refine ⟨net2, by rw [runOpSched_step hnet1 hpn1, runOpSched_step hnet2 hpn2]; rfl, hC2, hnid2, validTrace_step hnet1 (singleLoopCert hC hwLm hwLok) hV1 (validTrace_step hnet2 C1 hV2 ⟨twoLoopCert hC2 (nat_ne_self_add rfl) hl0loop2 hwOutOk hl1loop2 hwOutOk⟩), ⟨⟨_, (hnd2 _).mpr ⟨hl0m1, nat_ne_self_add rfl, nat_ne_self_add rfl⟩, rfl, rfl⟩, ⟨_, hkeep2_ex _ hl0d1 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireDst_ne_add hC.wf hwf1m 2 sl, endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireDst_ne_add hC.wf hwf1m 3 sl⟩)⟩, ⟨_, hl0loop2, hwOutOk⟩⟩, ⟨⟨_, (hnd2 _).mpr ⟨hl1m1, nat_ne_add rfl, nat_ne_add rfl⟩, rfl, rfl⟩, ⟨_, hkeep2_ex _ hl1d2 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwf2m 2 sl, endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwf2m 3 sl⟩)⟩, ⟨_, hl1loop2, hwOutOk⟩⟩, fun nd hnd h1 h2 => (hnd2 nd).mpr ⟨hnd1 nd hnd h1 h2, ne_lt_add (hC.wf.idLt nd hnd) 2, ne_lt_add (hC.wf.idLt nd hnd) 3⟩, fun e he hall => let hlt := hC.wf.wireLt e he
            hkeep2_ex e (hkeep1_ex e he hall) (fun sl => ⟨nat_wireLt_src_ne_add hlt 2 sl, nat_wireLt_dst_ne_add hlt 2 sl, nat_wireLt_src_ne_add hlt 3 sl, nat_wireLt_dst_ne_add hlt 3 sl⟩)⟩
private theorem macro_eraseLoop_clean {net : OpNet} (hC : CleanOpState net) {lidE eid lidK : Nat} {dstK : PortEndpoint} (hLoopE : CleanLoopGadget net lidE (.node eid .p0)) (hLoopK : CleanLoopGadget net lidK dstK) (hEra : ∃ uE ∈ net.nodes, uE.id = eid ∧ uE.tag = .negTag .eraNeg) (hNoAux : NoAuxWires net eid) (hne : lidE ≠ eid ∧ lidK ≠ lidE ∧ lidK ≠ eid) (hdstK : ∀ sl, dstK ≠ .node lidE sl ∧ dstK ≠ .node eid sl) : ∃ (netF : OpNet), runOpSched (fun _ => nativeBetaBridge) net [(lidE, eid), (net.nextId, net.nextId + 1)] = (netF, [none, none]) ∧ CleanOpState netF ∧ netF.nextId = net.nextId + 2 ∧ ValidNBH1LoopTrace net [(lidE, eid), (net.nextId, net.nextId + 1)] ∧ CleanLoopGadget netF lidK dstK ∧ (∀ nd ∈ net.nodes, nd.id ≠ lidE → nd.id ≠ eid → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lidE sl ∧ e.dst ≠ .node lidE sl ∧ e.src ≠ .node eid sl ∧ e.dst ≠ .node eid sl) → e ∈ netF.wires) := by
  obtain ⟨uE, huEm, huEid, huEt⟩ := hLoopE.hasL; obtain ⟨wE0, hwE0m⟩ := hLoopE.hasW0; obtain ⟨wEL, hwELm, _⟩ := hLoopE.hasWL; obtain ⟨uN, huNm, huNid, huNt⟩ := hEra; obtain ⟨uK, huKm, huKid, huKt⟩ := hLoopK.hasL; obtain ⟨wK0, hwK0m⟩ := hLoopK.hasW0; obtain ⟨wKL, hwKLm, hwKLok⟩ := hLoopK.hasWL; let N := net.nextId; have hltK : lidK < N := huKid ▸ hC.wf.idLt uK huKm; have hS1 := step_eraLam_loop_clean hC lidE eid uE uN ⟨.node lidE .p0, .node eid .p0, wE0⟩
    huEm huNm hwE0m huEid huNid huEt huNt rfl rfl hwELm hNoAux
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, he1m1, he2m1, hnd1, he12m1, hno12, hkeep1⟩; have hkeep1_ex := step_beta_clean_keep hkeep1; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net lidE eid).1 = net1 at *
  have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwKLm hwKLok) lidE eid := by
    refine ValidNBH1StepLoop.offSpine uE uN _ hfu1 hfv1 hfm1 (Or.inr (Or.inl ⟨Or.inl huEt, huNt⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hne.2.1.symm, hne.2.2.symm]
  have hwKLm1 := hkeep1_ex _ hwKLm (ep4_w hne.2.1 hne.2.1 hne.2.2 hne.2.2); have hS2 := step_eraEra_clean hC1 N (N + 1) _ _ ⟨.node N .p0, .node (N + 1) .p0, _⟩
    he1m1 he2m1 he12m1 rfl rfl rfl rfl rfl rfl hno12
  rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hnd2, hkeep2⟩; have hkeep2_ex := step_beta_clean_keep hkeep2; generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 N (N + 1)).1 = net2 at *; rw [hnid1] at hnid2
  have hV2 : ValidNBH1StepLoop net1 (singleLoopCert hC1 hwKLm1 hwKLok) N (N + 1) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu2 hfv2 hfm2 (Or.inl ⟨rfl, Or.inl rfl⟩) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, ne_self_lt hltK, ne_add_lt hltK 1]
  have hwKLm2 := hkeep2_ex _ hwKLm1 (ep4_w (ne_lt_self hltK) (ne_lt_self hltK) (ne_lt_add hltK 1) (ne_lt_add hltK 1))
  refine ⟨net2, by rw [runOpSched_step hnet1 hpn1, runOpSched_step hnet2 hpn2]; rfl, hC2, hnid2, validTrace_step hnet1 (singleLoopCert hC hwKLm hwKLok) hV1 (validTrace_step hnet2 (singleLoopCert hC1 hwKLm1 hwKLok) hV2 ⟨singleLoopCert hC2 hwKLm2 hwKLok⟩), ⟨⟨uK, hnd2 uK (hnd1 uK huKm (huKid ▸ hne.2.1) (huKid ▸ hne.2.2)) (huKid ▸ ne_lt_self hltK) (huKid ▸ ne_lt_add hltK 1), huKid, huKt⟩, ⟨wK0, hkeep2_ex _ (hkeep1_ex _ hwK0m (fun sl => ⟨endpoint_ne_of_id_ne hne.2.1, (hdstK sl).1, endpoint_ne_of_id_ne hne.2.2, (hdstK sl).2⟩)) (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_self hltK), nat_wireDst_ne_self hC.wf hwK0m sl, endpoint_ne_of_id_ne (ne_lt_add hltK 1), nat_wireDst_ne_add hC.wf hwK0m 1 sl⟩)⟩, ⟨wKL, hwKLm2, hwKLok⟩⟩, fun nd hnd h1 h2 => hnd2 nd (hnd1 nd hnd h1 h2) (ne_lt_self (hC.wf.idLt nd hnd)) (ne_lt_add (hC.wf.idLt nd hnd) 1), fun e he hall => let hlt := hC.wf.wireLt e he
            hkeep2_ex e (hkeep1_ex e he hall) (fun sl => ⟨nat_wireLt_src_ne_self hlt sl, nat_wireLt_dst_ne_self hlt sl, nat_wireLt_src_ne_add hlt 1 sl, nat_wireLt_dst_ne_add hlt 1 sl⟩)⟩
private theorem macro_applyLoop_to_loop {net : OpNet} (hC : CleanOpState net) {lid1 lid2 aId : Nat} {dst : PortEndpoint} (hLoop1 : CleanLoopGadget net lid1 (.node aId .p0)) (hLoop2 : CleanLoopGadget net lid2 (.node aId .p1)) (hA : ∃ uA ∈ net.nodes, uA.id = aId ∧ uA.tag = .negTag .app) (hOut : ∃ wOut : PosHomeo, ⟨.node aId .p2, dst, wOut⟩ ∈ net.wires) (hne : lid1 ≠ lid2 ∧ lid1 ≠ aId ∧ lid2 ≠ aId) (hdst : ∀ sl, dst ≠ .node lid1 sl ∧ dst ≠ .node aId sl) : ∃ (netF : OpNet), runOpSched (fun _ => nativeBetaBridge) net [(lid1, aId)] = (netF, [none]) ∧ CleanOpState netF ∧ netF.nextId = net.nextId ∧ ValidNBH1LoopTrace net [(lid1, aId)] ∧ CleanLoopGadget netF lid2 dst ∧ (∀ nd ∈ net.nodes, nd.id ≠ lid1 → nd.id ≠ aId → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lid1 sl ∧ e.dst ≠ .node lid1 sl ∧ e.src ≠ .node aId sl ∧ e.dst ≠ .node aId sl) → e ∈ netF.wires) := by
  obtain ⟨u1, hu1m, hu1id, hu1t⟩ := hLoop1.hasL; obtain ⟨w10, hw10m⟩ := hLoop1.hasW0; obtain ⟨w1L, hw1Lm, _⟩ := hLoop1.hasWL; obtain ⟨u2, hu2m, hu2id, hu2t⟩ := hLoop2.hasL; obtain ⟨w20, hw20m⟩ := hLoop2.hasW0; obtain ⟨w2L, hw2Lm, hw2Lok⟩ := hLoop2.hasWL; obtain ⟨uA, huAm, huAid, huAt⟩ := hA; obtain ⟨wOut, hwOutm⟩ := hOut; have hS1 := step_loopBeta_clean hC lid1 aId u1 uA ⟨.node lid1 .p0, .node aId .p0, w10⟩
    hu1m huAm hw10m hu1id huAid hu1t huAt rfl rfl hw1Lm hw20m hwOutm
    (ep4_s hne.1.symm hne.2.2) ⟨(hdst .p1).1, (hdst .p2).1, (hdst .p1).2, (hdst .p2).2⟩
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hnd1, ⟨wNew, hwNew, _⟩, hkeep1⟩; have hkeep1_ex := step_beta_clean_keep hkeep1; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net lid1 aId).1 = net1 at *
  have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hw2Lm hw2Lok) lid1 aId := by
    refine ValidNBH1StepLoop.offSpine u1 uA _ hfu1 hfv1 hfm1 (Or.inr (Or.inr ⟨hu1t, huAt⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hne.1, hne.2.2.symm]
  have hw2Lm1 := hkeep1_ex _ hw2Lm (ep4_w hne.1.symm hne.1.symm hne.2.2 hne.2.2); refine ⟨net1, by rw [runOpSched_step hnet1 hpn1]; rfl, hC1, hnid1, validTrace_step hnet1 (singleLoopCert hC hw2Lm hw2Lok) hV1 ⟨singleLoopCert hC1 hw2Lm1 hw2Lok⟩, ⟨⟨u2, (hnd1 u2).mpr ⟨hu2m, hu2id ▸ hne.1.symm, hu2id ▸ hne.2.2⟩, hu2id, hu2t⟩, ⟨wNew, hwNew⟩, ⟨w2L, hw2Lm1, hw2Lok⟩⟩, fun nd hnd h1 h2 => (hnd1 nd).mpr ⟨hnd, h1, h2⟩, hkeep1_ex⟩
private def HasKGraph (net : OpNet) (c : Nat) (dst : PortEndpoint) : Prop := (⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ ⟨.node c .p0, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 1) .p1, .node (c + 2) .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 1) .p0, .node c .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node c .p1, .node (c + 1) .p2, iterateHomeo genx 1⟩ ∈ net.wires ∧ NoAuxWires net (c + 2)
private def HasBGraph (net : OpNet) (c : Nat) (dst : PortEndpoint) : Prop := (⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 2, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 3, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 4, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (∃ w0 : PosHomeo, ⟨.node c .p0, dst, w0⟩ ∈ net.wires) ∧ ⟨.node (c + 4) .p2, .node (c + 3) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 3) .p2, .node (c + 2) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 2) .p1, .node (c + 4) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 2) .p0, .node (c + 1) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 1) .p1, .node (c + 4) .p0, iterateHomeo genx 1⟩ ∈ net.wires ∧ ⟨.node (c + 1) .p0, .node c .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node c .p1, .node (c + 3) .p0, iterateHomeo genx 2⟩ ∈ net.wires
private def HasCGraph (net : OpNet) (c : Nat) (dst : PortEndpoint) : Prop := (⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 2, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 3, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 4, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ ⟨.node c .p0, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 4) .p2, .node (c + 3) .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 3) .p2, .node (c + 2) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 2) .p1, .node (c + 4) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 2) .p0, .node (c + 1) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 1) .p1, .node (c + 3) .p1, iterateHomeo genx 1⟩ ∈ net.wires ∧ ⟨.node (c + 1) .p0, .node c .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node c .p1, .node (c + 4) .p0, iterateHomeo genx 2⟩ ∈ net.wires
private def HasWGraph (net : OpNet) (c : Nat) (dst : PortEndpoint) : Prop := (⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 2, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 3, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (∃ uD ∈ net.nodes, uD.id = c + 4 ∧ uD.tag = .negTag .dupNeg ∧ uD.fanPt = PosRat.one) ∧ ⟨.node c .p0, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 3) .p2, .node (c + 2) .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 2) .p2, .node (c + 1) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 1) .p1, .node (c + 4) .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 4) .p1, .node (c + 3) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 4) .p2, .node (c + 2) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 1) .p0, .node c .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node c .p1, .node (c + 3) .p0, iterateHomeo genx 1⟩ ∈ net.wires
private def HasSGraph (net : OpNet) (c : Nat) (dst : PortEndpoint) : Prop := (⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 2, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 3, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 4, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 5, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (∃ uD ∈ net.nodes, uD.id = c + 6 ∧ uD.tag = .negTag .dupNeg ∧ uD.fanPt = PosRat.one) ∧ ⟨.node c .p0, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 4) .p2, .node (c + 3) .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 5) .p2, .node (c + 3) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 3) .p2, .node (c + 2) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 2) .p1, .node (c + 6) .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 6) .p1, .node (c + 4) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 6) .p2, .node (c + 5) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 2) .p0, .node (c + 1) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 1) .p1, .node (c + 5) .p0, iterateHomeo genx 1⟩ ∈ net.wires ∧ ⟨.node (c + 1) .p0, .node c .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node c .p1, .node (c + 4) .p0, iterateHomeo genx 2⟩ ∈ net.wires
private theorem opNd0 {net net' : OpNet} {b len : Nat} {tag : NodeTag} {o : Nat} {fw : PosHomeo} {bj : Nat} {tw : List FanStep} (hNd : ∀ nd ∈ net.nodes, b ≤ nd.id → nd.id < b + len → nd ∈ net'.nodes) (hm : (⟨b, tag, o, fw, bj, tw⟩ : OpNode) ∈ net.nodes) (h : 0 < len := by decide) : (⟨b, tag, o, fw, bj, tw⟩ : OpNode) ∈ net'.nodes := hNd _ hm (Nat.le_refl b) (Nat.lt_add_of_pos_right h)
private theorem opNdK {net net' : OpNet} {b len k : Nat} {tag : NodeTag} {o : Nat} {fw : PosHomeo} {bj : Nat} {tw : List FanStep} (hNd : ∀ nd ∈ net.nodes, b ≤ nd.id → nd.id < b + len → nd ∈ net'.nodes) (hm : (⟨b + k, tag, o, fw, bj, tw⟩ : OpNode) ∈ net.nodes) (h : k < len := by decide) : (⟨b + k, tag, o, fw, bj, tw⟩ : OpNode) ∈ net'.nodes := hNd _ hm (Nat.le_add_right b k) (Nat.add_lt_add_left h b)
private theorem opW0D {net net' : OpNet} {b len : Nat} {dst : PortEndpoint} {s1 : PortSlot} {w : PosHomeo} (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → b ≤ id → id < b + len → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → b ≤ id2 → id2 < b + len → e ∈ net'.wires)) (hm : (⟨.node b s1, dst, w⟩ : OpWire) ∈ net.wires) (h : 0 < len := by decide) : (⟨.node b s1, dst, w⟩ : OpWire) ∈ net'.wires := (hW _ hm b s1 rfl (Nat.le_refl b) (Nat.lt_add_of_pos_right h)).1 rfl
private theorem opWKK {net net' : OpNet} {b len k1 k2 : Nat} {dst : PortEndpoint} {s1 s2 : PortSlot} {w : PosHomeo} (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → b ≤ id → id < b + len → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → b ≤ id2 → id2 < b + len → e ∈ net'.wires)) (hm : (⟨.node (b + k1) s1, .node (b + k2) s2, w⟩ : OpWire) ∈ net.wires) (h1 : k1 < len := by decide) (h2 : k2 < len := by decide) : (⟨.node (b + k1) s1, .node (b + k2) s2, w⟩ : OpWire) ∈ net'.wires := (hW _ hm (b + k1) s1 rfl (Nat.le_add_right b k1) (Nat.add_lt_add_left h1 b)).2 (b + k2) s2 rfl (Nat.le_add_right b k2) (Nat.add_lt_add_left h2 b)
private theorem opW0K {net net' : OpNet} {b len k2 : Nat} {dst : PortEndpoint} {s1 s2 : PortSlot} {w : PosHomeo} (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → b ≤ id → id < b + len → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → b ≤ id2 → id2 < b + len → e ∈ net'.wires)) (hm : (⟨.node b s1, .node (b + k2) s2, w⟩ : OpWire) ∈ net.wires) (h1 : 0 < len := by decide) (h2 : k2 < len := by decide) : (⟨.node b s1, .node (b + k2) s2, w⟩ : OpWire) ∈ net'.wires := (hW _ hm b s1 rfl (Nat.le_refl b) (Nat.lt_add_of_pos_right h1)).2 (b + k2) s2 rfl (Nat.le_add_right b k2) (Nat.add_lt_add_left h2 b)
private theorem opWK0 {net net' : OpNet} {b len k1 : Nat} {dst : PortEndpoint} {s1 s2 : PortSlot} {w : PosHomeo} (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → b ≤ id → id < b + len → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → b ≤ id2 → id2 < b + len → e ∈ net'.wires)) (hm : (⟨.node (b + k1) s1, .node b s2, w⟩ : OpWire) ∈ net.wires) (h1 : k1 < len := by decide) (h2 : 0 < len := by decide) : (⟨.node (b + k1) s1, .node b s2, w⟩ : OpWire) ∈ net'.wires := (hW _ hm (b + k1) s1 rfl (Nat.le_add_right b k1) (Nat.add_lt_add_left h1 b)).2 b s2 rfl (Nat.le_refl b) (Nat.lt_add_of_pos_right h2)
private theorem opW00 {net net' : OpNet} {b len : Nat} {dst : PortEndpoint} {s1 s2 : PortSlot} {w : PosHomeo} (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → b ≤ id → id < b + len → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → b ≤ id2 → id2 < b + len → e ∈ net'.wires)) (hm : (⟨.node b s1, .node b s2, w⟩ : OpWire) ∈ net.wires) (h : 0 < len := by decide) : (⟨.node b s1, .node b s2, w⟩ : OpWire) ∈ net'.wires := (hW _ hm b s1 rfl (Nat.le_refl b) (Nat.lt_add_of_pos_right h)).2 b s2 rfl (Nat.le_refl b) (Nat.lt_add_of_pos_right h)
private theorem ne_b {b i j : Nat} (h : i ≠ j) : b + i ≠ b + j := fun hc => h (Nat.add_left_cancel hc)
private theorem hasKGraph_preserve {net net' : OpNet} {c : Nat} {dst : PortEndpoint} (hG : HasKGraph net c dst) (hNd : ∀ nd ∈ net.nodes, c ≤ nd.id → nd.id < c + 3 → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → c ≤ id → id < c + 3 → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → c ≤ id2 → id2 < c + 3 → e ∈ net'.wires)) (hNo : NoAuxWires net (c + 2) → NoAuxWires net' (c + 2)) : HasKGraph net' c dst := by rcases hG with ⟨n0, n1, n2, w0, w1, w2, w3, hno⟩; exact ⟨opNd0 hNd n0, opNdK hNd n1, opNdK hNd n2, opW0D hW w0, opWKK hW w1, opWK0 hW w2, opW0K hW w3, hNo hno⟩
private theorem hasBGraph_preserve {net net' : OpNet} {c : Nat} {dst : PortEndpoint} (hG : HasBGraph net c dst) (hNd : ∀ nd ∈ net.nodes, c ≤ nd.id → nd.id < c + 5 → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → c ≤ id → id < c + 5 → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → c ≤ id2 → id2 < c + 5 → e ∈ net'.wires)) : HasBGraph net' c dst := by rcases hG with ⟨n0, n1, n2, n3, n4, ⟨w0, hw0⟩, w1, w2, w3, w4, w5, w6, w7⟩; exact ⟨opNd0 hNd n0, opNdK hNd n1, opNdK hNd n2, opNdK hNd n3, opNdK hNd n4, ⟨w0, opW0D hW hw0⟩, opWKK hW w1, opWKK hW w2, opWKK hW w3, opWKK hW w4, opWKK hW w5, opWK0 hW w6, opW0K hW w7⟩
private theorem hasCGraph_preserve {net net' : OpNet} {c : Nat} {dst : PortEndpoint} (hG : HasCGraph net c dst) (hNd : ∀ nd ∈ net.nodes, c ≤ nd.id → nd.id < c + 5 → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → c ≤ id → id < c + 5 → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → c ≤ id2 → id2 < c + 5 → e ∈ net'.wires)) : HasCGraph net' c dst := by rcases hG with ⟨n0, n1, n2, n3, n4, hw0, w1, w2, w3, w4, w5, w6, w7⟩; exact ⟨opNd0 hNd n0, opNdK hNd n1, opNdK hNd n2, opNdK hNd n3, opNdK hNd n4, opW0D hW hw0, opWKK hW w1, opWKK hW w2, opWKK hW w3, opWKK hW w4, opWKK hW w5, opWK0 hW w6, opW0K hW w7⟩
private theorem hasWGraph_preserve {net net' : OpNet} {c : Nat} {dst : PortEndpoint} (hG : HasWGraph net c dst) (hNd : ∀ nd ∈ net.nodes, c ≤ nd.id → nd.id < c + 5 → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → c ≤ id → id < c + 5 → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → c ≤ id2 → id2 < c + 5 → e ∈ net'.wires)) : HasWGraph net' c dst := by rcases hG with ⟨n0, n1, n2, n3, ⟨uD, huD, huDid, huDt, huDfp⟩, hw0, w1, w2, w3, w4, w5, w6, w7⟩; exact ⟨opNd0 hNd n0, opNdK hNd n1, opNdK hNd n2, opNdK hNd n3, ⟨uD, hNd uD huD (huDid ▸ Nat.le_add_right c 4) (huDid ▸ Nat.add_lt_add_left (by decide) c), huDid, huDt, huDfp⟩, opW0D hW hw0, opWKK hW w1, opWKK hW w2, opWKK hW w3, opWKK hW w4, opWKK hW w5, opWK0 hW w6, opW0K hW w7⟩
private theorem hasSGraph_preserve {net net' : OpNet} {c : Nat} {dst : PortEndpoint} (hG : HasSGraph net c dst) (hNd : ∀ nd ∈ net.nodes, c ≤ nd.id → nd.id < c + 7 → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → c ≤ id → id < c + 7 → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → c ≤ id2 → id2 < c + 7 → e ∈ net'.wires)) : HasSGraph net' c dst := by rcases hG with ⟨n0, n1, n2, n3, n4, n5, ⟨uD, huD, huDid, huDt, huDfp⟩, hw0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩; exact ⟨opNd0 hNd n0, opNdK hNd n1, opNdK hNd n2, opNdK hNd n3, opNdK hNd n4, opNdK hNd n5, ⟨uD, hNd uD huD (huDid ▸ Nat.le_add_right c 6) (huDid ▸ Nat.add_lt_add_left (by decide) c), huDid, huDt, huDfp⟩, opW0D hW hw0, opWKK hW w1, opWKK hW w2, opWKK hW w3, opWKK hW w4, opWKK hW w5, opWKK hW w6, opWKK hW w7, opWKK hW w8, opWK0 hW w9, opW0K hW w10⟩
private theorem compileOpRec_utKComb (st : OpCompileState) :
    let c := st.nextId; let o := st.nextOrigin
    compileOpRec utKComb st = (.port (.node c .p0), [], ⟨⟨c + 2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: st.nodes, ⟨.node c .p1, .node (c + 1) .p2, iterateHomeo genx 1⟩ :: ⟨.node (c + 1) .p0, .node c .p2, PosHomeo.id⟩ ::
        ⟨.node (c + 1) .p1, .node (c + 2) .p0, PosHomeo.id⟩ :: st.wires, c + 3, o⟩) := by
  simp only [utKComb, compileOpRec, OpCompileState.addNode, OpCompileState.addWire, iterateHomeo, List.filterMap, ↓reduceIte]; rfl
private theorem compileOpRec_utBComb (st : OpCompileState) :
    let c := st.nextId; let o := st.nextOrigin
    compileOpRec utBComb st = (.port (.node c .p0), [], ⟨⟨c + 4, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 3, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 2, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: st.nodes, ⟨.node c .p1, .node (c + 3) .p0, iterateHomeo genx 2⟩ :: ⟨.node (c + 1) .p0, .node c .p2, PosHomeo.id⟩ :: ⟨.node (c + 1) .p1, .node (c + 4) .p0, iterateHomeo genx 1⟩ :: ⟨.node (c + 2) .p0, .node (c + 1) .p2, PosHomeo.id⟩ :: ⟨.node (c + 2) .p1, .node (c + 4) .p1, PosHomeo.id⟩ :: ⟨.node (c + 3) .p2, .node (c + 2) .p2, PosHomeo.id⟩ ::
        ⟨.node (c + 4) .p2, .node (c + 3) .p1, PosHomeo.id⟩ :: st.wires, c + 5, o⟩) := by
  simp only [utBComb, compileOpRec, OpCompileState.addNode, OpCompileState.addWire, iterateHomeo, List.filterMap, List.cons_append, List.nil_append, ↓reduceIte]; rfl
private theorem compileOpRec_utCComb (st : OpCompileState) :
    let c := st.nextId; let o := st.nextOrigin
    compileOpRec utCComb st = (.port (.node c .p0), [], ⟨⟨c + 4, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 3, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 2, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: st.nodes, ⟨.node c .p1, .node (c + 4) .p0, iterateHomeo genx 2⟩ :: ⟨.node (c + 1) .p0, .node c .p2, PosHomeo.id⟩ :: ⟨.node (c + 1) .p1, .node (c + 3) .p1, iterateHomeo genx 1⟩ :: ⟨.node (c + 2) .p0, .node (c + 1) .p2, PosHomeo.id⟩ :: ⟨.node (c + 2) .p1, .node (c + 4) .p1, PosHomeo.id⟩ :: ⟨.node (c + 3) .p2, .node (c + 2) .p2, PosHomeo.id⟩ ::
        ⟨.node (c + 4) .p2, .node (c + 3) .p0, PosHomeo.id⟩ :: st.wires, c + 5, o⟩) := by
  simp only [utCComb, compileOpRec, OpCompileState.addNode, OpCompileState.addWire, iterateHomeo, List.filterMap, List.cons_append, List.nil_append, ↓reduceIte]; rfl
private theorem compileOpRec_utWComb (st : OpCompileState) (hOrig : 1 ≤ st.nextOrigin) :
    let c := st.nextId; let o := st.nextOrigin
    compileOpRec utWComb st = (.port (.node c .p0), [], ⟨⟨c + 4, .negTag .dupNeg, o, PosHomeo.id, 0, []⟩ :: ⟨c + 3, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 2, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: st.nodes, ⟨.node c .p1, .node (c + 3) .p0, iterateHomeo genx 1⟩ :: ⟨.node (c + 1) .p0, .node c .p2, PosHomeo.id⟩ :: ⟨.node (c + 4) .p2, .node (c + 2) .p1, PosHomeo.id⟩ :: ⟨.node (c + 4) .p1, .node (c + 3) .p1, PosHomeo.id⟩ :: ⟨.node (c + 1) .p1, .node (c + 4) .p0, PosHomeo.id⟩ :: ⟨.node (c + 2) .p2, .node (c + 1) .p2, PosHomeo.id⟩ ::
        ⟨.node (c + 3) .p2, .node (c + 2) .p0, PosHomeo.id⟩ :: st.wires, c + 5, o + 1⟩) := by
  have hoNe : ¬ st.nextOrigin = 0 := (by omega); have hmax : max st.nextOrigin (st.nextOrigin + 1) = st.nextOrigin + 1 := Nat.max_eq_right (Nat.le_succ _); simp [utWComb, compileOpRec, OpCompileState.addNode, OpCompileState.addWire, wireVarUsesOp, iterateHomeo, hoNe, hmax, Nat.add_assoc]
private theorem compileOpRec_utSComb (st : OpCompileState) (hOrig : 1 ≤ st.nextOrigin) :
    let c := st.nextId; let o := st.nextOrigin
    compileOpRec utSComb st = (.port (.node c .p0), [], ⟨⟨c + 6, .negTag .dupNeg, o, PosHomeo.id, 0, []⟩ :: ⟨c + 5, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 4, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 3, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 2, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨c + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: st.nodes, ⟨.node c .p1, .node (c + 4) .p0, iterateHomeo genx 2⟩ :: ⟨.node (c + 1) .p0, .node c .p2, PosHomeo.id⟩ :: ⟨.node (c + 1) .p1, .node (c + 5) .p0, iterateHomeo genx 1⟩ :: ⟨.node (c + 2) .p0, .node (c + 1) .p2, PosHomeo.id⟩ :: ⟨.node (c + 6) .p2, .node (c + 5) .p1, PosHomeo.id⟩ :: ⟨.node (c + 6) .p1, .node (c + 4) .p1, PosHomeo.id⟩ :: ⟨.node (c + 2) .p1, .node (c + 6) .p0, PosHomeo.id⟩ :: ⟨.node (c + 3) .p2, .node (c + 2) .p2, PosHomeo.id⟩ :: ⟨.node (c + 5) .p2, .node (c + 3) .p1, PosHomeo.id⟩ ::
        ⟨.node (c + 4) .p2, .node (c + 3) .p0, PosHomeo.id⟩ :: st.wires, c + 7, o + 1⟩) := by
  have hoNe : ¬ st.nextOrigin = 0 := (by omega); have hmax : max st.nextOrigin (st.nextOrigin + 1) = st.nextOrigin + 1 := Nat.max_eq_right (Nat.le_succ _); simp [utSComb, compileOpRec, OpCompileState.addNode, OpCompileState.addWire, wireVarUsesOp, iterateHomeo, hoNe, hmax, Nat.add_assoc]
private theorem macro_reduceB_on_two_chains {net : OpNet} (hC : CleanOpState net) {b a1 a2 lam1 lam2 lid : Nat} {xs1 xs2 : List (Nat × Nat)} {dst dstL : PortEndpoint} (hB : HasBGraph net b (.node a1 .p0)) (hA1 : ∃ uA ∈ net.nodes, uA.id = a1 ∧ uA.tag = .negTag .app) (hA2 : ∃ uA ∈ net.nodes, uA.id = a2 ∧ uA.tag = .negTag .app) (hw12 : ∃ w12 : PosHomeo, ⟨.node a1 .p2, .node a2 .p0, w12⟩ ∈ net.wires) (hwOut : ∃ wOut : PosHomeo, ⟨.node a2 .p2, dst, wOut⟩ ∈ net.wires) (hL1 : CleanLamBetaDChain net lam1 (.node a1 .p1) xs1) (hL2 : CleanLamBetaDChain net lam2 (.node a2 .p1) xs2) (hLoop : CleanLoopGadget net lid dstL) (ha12 : a1 ≠ a2) (hBOut : ∀ k < 5, b + k ≠ a1 ∧ b + k ≠ a2 ∧ b + k ≠ lid ∧ b + k ≠ lam1 ∧ (∀ x ∈ xs1, b + k ≠ x.1 ∧ b + k ≠ x.2) ∧ b + k ≠ lam2 ∧ (∀ x ∈ xs2, b + k ≠ x.1 ∧ b + k ≠ x.2)) (hAOut : a1 ≠ lid ∧ a2 ≠ lid ∧ a1 ≠ lam1 ∧ (∀ x ∈ xs1, a1 ≠ x.1 ∧ a1 ≠ x.2) ∧ a1 ≠ lam2 ∧ (∀ x ∈ xs2, a1 ≠ x.1 ∧ a1 ≠ x.2) ∧ a2 ≠ lam1 ∧ (∀ x ∈ xs1, a2 ≠ x.1 ∧ a2 ≠ x.2) ∧ a2 ≠ lam2 ∧ (∀ x ∈ xs2, a2 ≠ x.1 ∧ a2 ≠ x.2)) (hLOut : lid ≠ lam1 ∧ (∀ x ∈ xs1, lid ≠ x.1 ∧ lid ≠ x.2) ∧ lid ≠ lam2 ∧ (∀ x ∈ xs2, lid ≠ x.1 ∧ lid ≠ x.2)) (hDisj12 : lam1 ≠ lam2 ∧ (∀ x ∈ xs1, lam2 ≠ x.1 ∧ lam2 ≠ x.2) ∧ (∀ y ∈ xs2, lam1 ≠ y.1 ∧ lam1 ≠ y.2) ∧ (∀ x ∈ xs1, ∀ y ∈ xs2, x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2)) (hDst : ∀ sl, dst ≠ .node a1 sl ∧ dst ≠ .node a2 sl ∧ (∀ k < 5, dst ≠ .node (b + k) sl) ∧ dst ≠ .node lam1 sl ∧ (∀ x ∈ xs1, dst ≠ .node x.1 sl ∧ dst ≠ .node x.2 sl) ∧ dst ≠ .node lam2 sl ∧ (∀ x ∈ xs2, dst ≠ .node x.1 sl ∧ dst ≠ .node x.2 sl))
    (hDstL : ∀ sl, dstL ≠ .node a1 sl ∧ dstL ≠ .node a2 sl ∧ (∀ k < 5, dstL ≠ .node (b + k) sl) ∧ dstL ≠ .node lam1 sl ∧ (∀ x ∈ xs1, dstL ≠ .node x.1 sl ∧ dstL ≠ .node x.2 sl) ∧ dstL ≠ .node lam2 sl ∧ (∀ x ∈ xs2, dstL ≠ .node x.1 sl ∧ dstL ≠ .node x.2 sl)) : ∃ (sched : List (Nat × Nat)) (netF : OpNet) (pns : List (Option PNKind)), runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧ pns.count (some .comm) = 0 ∧ CleanOpState netF ∧ netF.nextId = net.nextId ∧ ValidNBH1LoopTrace net sched ∧ CleanLamBetaDChain netF (b + 2) dst (xs2 ++ xs1) ∧ CleanLoopGadget netF lid dstL ∧ (∀ nd ∈ net.nodes, nd.id ≠ a1 → nd.id ≠ a2 → nd.id ≠ b → nd.id ≠ b + 1 → nd.id ≠ b + 3 → nd.id ≠ b + 4 → nd.id ≠ lam1 → nd.id ≠ lam2 → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ sl, e.src ≠ .node a1 sl ∧ e.dst ≠ .node a1 sl ∧ e.src ≠ .node a2 sl ∧ e.dst ≠ .node a2 sl ∧ e.src ≠ .node b sl ∧ e.dst ≠ .node b sl ∧ e.src ≠ .node (b + 1) sl ∧ e.dst ≠ .node (b + 1) sl ∧ e.src ≠ .node (b + 3) sl ∧ e.dst ≠ .node (b + 3) sl ∧ e.src ≠ .node (b + 4) sl ∧ e.dst ≠ .node (b + 4) sl ∧ e.src ≠ .node lam1 sl ∧ e.dst ≠ .node lam1 sl ∧ e.src ≠ .node lam2 sl ∧ e.dst ≠ .node lam2 sl) →
        e ∈ netF.wires) := by
  rcases hB with ⟨hB0, hB1, hB2, hB3, hB4, ⟨wB0, hwB0⟩, hw43, hw32, hw24, hw21, hw14, hw10, hw03⟩; obtain ⟨uA1, huA1m, huA1id, huA1t⟩ := hA1; obtain ⟨uA2, huA2m, huA2id, huA2t⟩ := hA2; obtain ⟨w12, hw12m⟩ := hw12; obtain ⟨wOut, hwOutm⟩ := hwOut; obtain ⟨wL10, hwL10m⟩ := hL1.hasW0; obtain ⟨wL20, hwL20m⟩ := hL2.hasW0; obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop.hasL; obtain ⟨wLp0, hwLp0m⟩ := hLoop.hasW0; obtain ⟨wLpL, hwLpLm, hwLpLok⟩ := hLoop.hasWL; have hB0ne := hBOut 0 (by decide); simp only [Nat.add_zero] at hB0ne; have hB1ne := hBOut 1 (by decide); have hB2ne := hBOut 2 (by decide); have hB3ne := hBOut 3 (by decide); have hB4ne := hBOut 4 (by decide); rcases hAOut with ⟨ha1L, ha2L, ha1_1, ha1_xs1, ha1_2, ha1_xs2, ha2_1, ha2_xs1, ha2_2, ha2_xs2⟩; have hS1 := step_beta_clean hC b a1 _ uA1 ⟨.node b .p0, .node a1 .p0, wB0⟩
    hB0 huA1m hwB0 rfl huA1id rfl huA1t rfl rfl hw03 hw10 hwL10m hw12m
    (ep4_s (by omega) hB3ne.1) (ep4_s (by omega) hB1ne.1)
    (ep4_s hB0ne.2.2.2.1.symm ha1_1.symm) (ep4_s hB0ne.2.1.symm ha12.symm)
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hnd1, hL1_3, hB1_a2, hkeep1⟩; have hkeep1_ex := step_beta_clean_keep hkeep1; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net b a1).1 = net1 at *
  have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpLm hwLpLok) b a1 := by
    refine ValidNBH1StepLoop.offSpine _ uA1 _ hfu1 hfv1 hfm1 (Or.inr (Or.inr ⟨rfl, huA1t⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hB0ne.2.2.1, ha1L]
  have hwLpLm1 := hkeep1_ex _ hwLpLm (ep4_w hB0ne.2.2.1.symm hB0ne.2.2.1.symm ha1L.symm ha1L.symm); have hS2 := step_beta_clean hC1 (b + 1) a2 _ uA2 ⟨.node (b + 1) .p0, .node a2 .p0, _⟩ ((hnd1 _).mpr ⟨hB1, by (try dsimp only); omega, hB1ne.1⟩) ((hnd1 uA2).mpr ⟨huA2m, huA2id ▸ hB0ne.2.1.symm, huA2id ▸ ha12.symm⟩)
    hB1_a2 rfl huA2id rfl huA2t rfl rfl
    (hkeep1_ex _ hw14 (ep4_w (by omega) (by omega) hB1ne.1 hB4ne.1))
    (hkeep1_ex _ hw21 (ep4_w (by omega) (by omega) hB2ne.1 hB1ne.1))
    (hkeep1_ex _ hwL20m (ep4_w hB0ne.2.2.2.2.2.1.symm hB0ne.2.1.symm ha1_2.symm ha12.symm))
    (hkeep1_ex _ hwOutm (fun sl => ⟨endpoint_ne_of_id_ne hB0ne.2.1.symm, (hDst sl).2.2.1 0 (by decide), endpoint_ne_of_id_ne ha12.symm, (hDst sl).1⟩))
    (ep4_s (by omega) hB4ne.2.1) (ep4_s (by omega) hB2ne.2.1)
    (ep4_s hB1ne.2.2.2.2.2.1.symm ha2_2.symm)
    ⟨(hDst .p1).2.2.1 1 (by decide), (hDst .p2).2.2.1 1 (by decide), (hDst .p1).2.1, (hDst .p2).2.1⟩
  rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hnd2, hL2_4, hB2_dst, hkeep2⟩; have hkeep2_ex := step_beta_clean_keep hkeep2; generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 (b + 1) a2).1 = net2 at *; rw [hnid1] at hnid2
  have hV2 : ValidNBH1StepLoop net1 (singleLoopCert hC1 hwLpLm1 hwLpLok) (b + 1) a2 := by
    refine ValidNBH1StepLoop.offSpine _ uA2 _ hfu2 hfv2 hfm2 (Or.inr (Or.inr ⟨rfl, huA2t⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hB1ne.2.2.1, ha2L]
  have hKeep12Nd : ∀ nd ∈ net.nodes, nd.id ≠ b → nd.id ≠ a1 → nd.id ≠ b + 1 → nd.id ≠ a2 → nd ∈ net2.nodes := fun nd hnd h1 h2 h3 h4 => (hnd2 nd).mpr ⟨(hnd1 nd).mpr ⟨hnd, h1, h2⟩, h3, h4⟩
  have hKeep12W : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node b sl ∧ e.dst ≠ .node b sl ∧ e.src ≠ .node a1 sl ∧ e.dst ≠ .node a1 sl ∧ e.src ≠ .node (b + 1) sl ∧ e.dst ≠ .node (b + 1) sl ∧ e.src ≠ .node a2 sl ∧ e.dst ≠ .node a2 sl) → e ∈ net2.wires := fun e he h => hkeep2_ex e (hkeep1_ex e he (fun sl => ⟨(h sl).1, (h sl).2.1, (h sl).2.2.1, (h sl).2.2.2.1⟩)) (fun sl => ⟨(h sl).2.2.2.2.1, (h sl).2.2.2.2.2.1, (h sl).2.2.2.2.2.2.1, (h sl).2.2.2.2.2.2.2⟩)
  have hLoop2 : CleanLoopGadget net2 lid dstL := ⟨⟨uLp, hKeep12Nd uLp huLpm (huLpid ▸ hB0ne.2.2.1.symm) (huLpid ▸ ha1L.symm) (huLpid ▸ hB1ne.2.2.1.symm) (huLpid ▸ ha2L.symm), huLpid, huLpt⟩,
     ⟨wLp0, hKeep12W _ hwLp0m (fun sl => ⟨endpoint_ne_of_id_ne hB0ne.2.2.1.symm, (hDstL sl).2.2.1 0 (by decide), endpoint_ne_of_id_ne ha1L.symm, (hDstL sl).1, endpoint_ne_of_id_ne hB1ne.2.2.1.symm, (hDstL sl).2.2.1 1 (by decide), endpoint_ne_of_id_ne ha2L.symm, (hDstL sl).2.1⟩)⟩, ⟨wLpL, hKeep12W _ hwLpLm (fun sl => ⟨endpoint_ne_of_id_ne hB0ne.2.2.1.symm, endpoint_ne_of_id_ne hB0ne.2.2.1.symm, endpoint_ne_of_id_ne ha1L.symm, endpoint_ne_of_id_ne ha1L.symm, endpoint_ne_of_id_ne hB1ne.2.2.1.symm, endpoint_ne_of_id_ne hB1ne.2.2.1.symm, endpoint_ne_of_id_ne ha2L.symm, endpoint_ne_of_id_ne ha2L.symm⟩), hwLpLok⟩⟩
  have hL1_2 : CleanLamBetaDChain net2 lam1 (.node (b + 3) .p0) xs1 := by
    obtain ⟨u1, hu1m, hu1id, hu1t⟩ := hL1.hasLam
    refine ⟨⟨u1, hKeep12Nd u1 hu1m (hu1id ▸ hB0ne.2.2.2.1.symm) (hu1id ▸ ha1_1.symm) (hu1id ▸ hB1ne.2.2.2.1.symm) (hu1id ▸ ha2_1.symm), hu1id, hu1t⟩,
            ⟨_, hkeep2_ex _ hL1_3 (ep4_w hB1ne.2.2.2.1.symm (by omega) ha2_1.symm hB3ne.2.1)⟩, hL1.notIn, ?_⟩
    exact betaDChain_remap hL1.chain (pointwiseEq_refl _)
      (fun w hw => ⟨w, hKeep12W _ hw (fun sl => by
        cases xs1 with
        | nil => simp only [betaDChainNextDst]; exact ⟨endpoint_ne_of_id_ne hB0ne.2.2.2.1.symm, endpoint_ne_of_id_ne hB0ne.2.2.2.1.symm, endpoint_ne_of_id_ne ha1_1.symm, endpoint_ne_of_id_ne ha1_1.symm, endpoint_ne_of_id_ne hB1ne.2.2.2.1.symm,
          endpoint_ne_of_id_ne hB1ne.2.2.2.1.symm, endpoint_ne_of_id_ne ha2_1.symm, endpoint_ne_of_id_ne ha2_1.symm⟩
        | cons p _ => simp only [betaDChainNextDst]; exact ⟨endpoint_ne_of_id_ne hB0ne.2.2.2.1.symm, endpoint_ne_of_id_ne (hB0ne.2.2.2.2.1 p (List.mem_cons_self ..)).1.symm, endpoint_ne_of_id_ne ha1_1.symm, endpoint_ne_of_id_ne (ha1_xs1 p (List.mem_cons_self ..)).1.symm, endpoint_ne_of_id_ne hB1ne.2.2.2.1.symm, endpoint_ne_of_id_ne (hB1ne.2.2.2.2.1 p (List.mem_cons_self ..)).1.symm, endpoint_ne_of_id_ne ha2_1.symm, endpoint_ne_of_id_ne (ha2_xs1 p (List.mem_cons_self ..)).1.symm⟩), pointwiseEq_refl w⟩)
      (fun lastSrc w _ hw ⟨x, hx, hls⟩ => ⟨w, hKeep12W _ hw (fun sl => by rw [hls]; exact ⟨endpoint_ne_of_id_ne (hB0ne.2.2.2.2.1 x hx).2.symm, endpoint_ne_of_id_ne hB0ne.2.2.2.1.symm, endpoint_ne_of_id_ne (ha1_xs1 x hx).2.symm, endpoint_ne_of_id_ne ha1_1.symm, endpoint_ne_of_id_ne (hB1ne.2.2.2.2.1 x hx).2.symm, endpoint_ne_of_id_ne hB1ne.2.2.2.1.symm, endpoint_ne_of_id_ne (ha2_xs1 x hx).2.symm, endpoint_ne_of_id_ne ha2_1.symm⟩), pointwiseEq_refl w⟩)
      (fun x hx _ => ⟨endpoint_ne_of_id_ne (hL1.notIn x hx).1, endpoint_ne_of_id_ne (hL1.notIn x hx).2⟩)
      (fun x hx _ => ⟨endpoint_ne_of_id_ne (hL1.notIn x hx).1, endpoint_ne_of_id_ne (hL1.notIn x hx).2⟩)
      (fun x hx nd hnd h => hKeep12Nd nd hnd (by rcases h with h | h <;> rw [h]; exact (hB0ne.2.2.2.2.1 x hx).1.symm; exact (hB0ne.2.2.2.2.1 x hx).2.symm) (by rcases h with h | h <;> rw [h]; exact (ha1_xs1 x hx).1.symm; exact (ha1_xs1 x hx).2.symm) (by rcases h with h | h <;> rw [h]; exact (hB1ne.2.2.2.2.1 x hx).1.symm; exact (hB1ne.2.2.2.2.1 x hx).2.symm)
        (by rcases h with h | h <;> rw [h]; exact (ha2_xs1 x hx).1.symm; exact (ha2_xs1 x hx).2.symm))
      (fun e he ⟨x, hx, _, hs⟩ ⟨y, hy, _, hd⟩ => hKeep12W e he (fun sl =>
        ⟨by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hB0ne.2.2.2.2.1 x hx).1.symm | exact (hB0ne.2.2.2.2.1 x hx).2.symm), by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hB0ne.2.2.2.2.1 y hy).1.symm | exact (hB0ne.2.2.2.2.1 y hy).2.symm), by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (ha1_xs1 x hx).1.symm | exact (ha1_xs1 x hx).2.symm), by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (ha1_xs1 y hy).1.symm | exact (ha1_xs1 y hy).2.symm), by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hB1ne.2.2.2.2.1 x hx).1.symm | exact (hB1ne.2.2.2.2.1 x hx).2.symm), by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hB1ne.2.2.2.2.1 y hy).1.symm | exact (hB1ne.2.2.2.2.1 y hy).2.symm), by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (ha2_xs1 x hx).1.symm | exact (ha2_xs1 x hx).2.symm),
         by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (ha2_xs1 y hy).1.symm | exact (ha2_xs1 y hy).2.symm)⟩))
  have hL2_2 : CleanLamBetaDChain net2 lam2 (.node (b + 4) .p0) xs2 := by
    obtain ⟨u2, hu2m, hu2id, hu2t⟩ := hL2.hasLam; refine ⟨⟨u2, hKeep12Nd u2 hu2m (hu2id ▸ hB0ne.2.2.2.2.2.1.symm) (hu2id ▸ ha1_2.symm) (hu2id ▸ hB1ne.2.2.2.2.2.1.symm) (hu2id ▸ ha2_2.symm), hu2id, hu2t⟩, ⟨_, hL2_4⟩, hL2.notIn, ?_⟩; exact betaDChain_remap hL2.chain (pointwiseEq_refl _)
      (fun w hw => ⟨w, hKeep12W _ hw (fun sl => by
        cases xs2 with
        | nil => simp only [betaDChainNextDst]; exact ⟨endpoint_ne_of_id_ne hB0ne.2.2.2.2.2.1.symm, endpoint_ne_of_id_ne hB0ne.2.2.2.2.2.1.symm, endpoint_ne_of_id_ne ha1_2.symm, endpoint_ne_of_id_ne ha1_2.symm, endpoint_ne_of_id_ne hB1ne.2.2.2.2.2.1.symm,
          endpoint_ne_of_id_ne hB1ne.2.2.2.2.2.1.symm, endpoint_ne_of_id_ne ha2_2.symm, endpoint_ne_of_id_ne ha2_2.symm⟩
        | cons p _ => simp only [betaDChainNextDst]; exact ⟨endpoint_ne_of_id_ne hB0ne.2.2.2.2.2.1.symm, endpoint_ne_of_id_ne (hB0ne.2.2.2.2.2.2 p (List.mem_cons_self ..)).1.symm, endpoint_ne_of_id_ne ha1_2.symm, endpoint_ne_of_id_ne (ha1_xs2 p (List.mem_cons_self ..)).1.symm, endpoint_ne_of_id_ne hB1ne.2.2.2.2.2.1.symm, endpoint_ne_of_id_ne (hB1ne.2.2.2.2.2.2 p (List.mem_cons_self ..)).1.symm, endpoint_ne_of_id_ne ha2_2.symm, endpoint_ne_of_id_ne (ha2_xs2 p (List.mem_cons_self ..)).1.symm⟩), pointwiseEq_refl w⟩)
      (fun lastSrc w _ hw ⟨x, hx, hls⟩ => ⟨w, hKeep12W _ hw (fun sl => by rw [hls]; exact ⟨endpoint_ne_of_id_ne (hB0ne.2.2.2.2.2.2 x hx).2.symm, endpoint_ne_of_id_ne hB0ne.2.2.2.2.2.1.symm, endpoint_ne_of_id_ne (ha1_xs2 x hx).2.symm, endpoint_ne_of_id_ne ha1_2.symm, endpoint_ne_of_id_ne (hB1ne.2.2.2.2.2.2 x hx).2.symm, endpoint_ne_of_id_ne hB1ne.2.2.2.2.2.1.symm, endpoint_ne_of_id_ne (ha2_xs2 x hx).2.symm, endpoint_ne_of_id_ne ha2_2.symm⟩), pointwiseEq_refl w⟩)
      (fun x hx _ => ⟨endpoint_ne_of_id_ne (hL2.notIn x hx).1, endpoint_ne_of_id_ne (hL2.notIn x hx).2⟩)
      (fun x hx _ => ⟨endpoint_ne_of_id_ne (hL2.notIn x hx).1, endpoint_ne_of_id_ne (hL2.notIn x hx).2⟩)
      (fun x hx nd hnd h => hKeep12Nd nd hnd (by rcases h with h | h <;> rw [h]; exact (hB0ne.2.2.2.2.2.2 x hx).1.symm; exact (hB0ne.2.2.2.2.2.2 x hx).2.symm) (by rcases h with h | h <;> rw [h]; exact (ha1_xs2 x hx).1.symm; exact (ha1_xs2 x hx).2.symm) (by rcases h with h | h <;> rw [h]; exact (hB1ne.2.2.2.2.2.2 x hx).1.symm; exact (hB1ne.2.2.2.2.2.2 x hx).2.symm)
        (by rcases h with h | h <;> rw [h]; exact (ha2_xs2 x hx).1.symm; exact (ha2_xs2 x hx).2.symm))
      (fun e he ⟨x, hx, _, hs⟩ ⟨y, hy, _, hd⟩ => hKeep12W e he (fun sl =>
        ⟨by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hB0ne.2.2.2.2.2.2 x hx).1.symm | exact (hB0ne.2.2.2.2.2.2 x hx).2.symm), by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hB0ne.2.2.2.2.2.2 y hy).1.symm | exact (hB0ne.2.2.2.2.2.2 y hy).2.symm), by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (ha1_xs2 x hx).1.symm | exact (ha1_xs2 x hx).2.symm), by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (ha1_xs2 y hy).1.symm | exact (ha1_xs2 y hy).2.symm), by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hB1ne.2.2.2.2.2.2 x hx).1.symm | exact (hB1ne.2.2.2.2.2.2 x hx).2.symm), by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (hB1ne.2.2.2.2.2.2 y hy).1.symm | exact (hB1ne.2.2.2.2.2.2 y hy).2.symm), by rcases hs with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (ha2_xs2 x hx).1.symm | exact (ha2_xs2 x hx).2.symm),
         by rcases hd with h | h <;> rw [h] <;> exact endpoint_ne_of_id_ne (by first | exact (ha2_xs2 y hy).1.symm | exact (ha2_xs2 y hy).2.symm)⟩))
  let gs : List (Nat × List (Nat × Nat) × Nat) := [(lam2, xs2, b + 4), (lam1, xs1, b + 3)]; have hB2_2 := hKeep12Nd _ hB2 (by (try dsimp only); omega) hB2ne.1 (by (try dsimp only); omega) hB2ne.2.1; have hB3_2 := hKeep12Nd _ hB3 (by (try dsimp only); omega) hB3ne.1 (by (try dsimp only); omega) hB3ne.2.1; have hB4_2 := hKeep12Nd _ hB4 (by (try dsimp only); omega) hB4ne.1 (by (try dsimp only); omega) hB4ne.2.1; have hw43_2 := hKeep12W _ hw43 (fun _ => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne hB4ne.1, endpoint_ne_of_id_ne hB3ne.1, endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne hB4ne.2.1, endpoint_ne_of_id_ne hB3ne.2.1⟩); have hw32_2 := hKeep12W _ hw32 (fun _ => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne hB3ne.1, endpoint_ne_of_id_ne hB2ne.1, endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne hB3ne.2.1, endpoint_ne_of_id_ne hB2ne.2.1⟩); have hw24_2 := hKeep12W _ hw24 (fun _ => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne hB2ne.1, endpoint_ne_of_id_ne hB4ne.1, endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne hB2ne.2.1, endpoint_ne_of_id_ne hB4ne.2.1⟩)
  have hSp2 : EvalLamBetaDSpine (fun w => PointwiseEq w PosHomeo.id) net2 (.node (b + 2) .p2) gs := by
    refine ⟨hL2_2, ⟨_, hB4_2, rfl, rfl⟩, ⟨PosHomeo.id, hw43_2, pointwiseEq_refl _⟩, ⟨hB4ne.2.2.2.2.2.1, hB4ne.2.2.2.2.2.2⟩, fun _ => ⟨endpoint_ne_of_id_ne hB3ne.2.2.2.2.2.1, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun x hx => ⟨endpoint_ne_of_id_ne (hB3ne.2.2.2.2.2.2 x hx).1, endpoint_ne_of_id_ne (hB3ne.2.2.2.2.2.2 x hx).2⟩⟩, fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact ⟨hDisj12.1.symm, hB3ne.2.2.2.2.2.1.symm, hDisj12.2.1, hB4ne.2.2.2.1, by (try dsimp only); omega, hB4ne.2.2.2.2.1, fun x hx => ⟨(hDisj12.2.2.1 x hx).1.symm, (hB3ne.2.2.2.2.2.2 x hx).1.symm, (hDisj12.2.2.1 x hx).2.symm, (hB3ne.2.2.2.2.2.2 x hx).2.symm, fun z hz => let p := hDisj12.2.2.2 z hz x hx; ⟨p.1.symm, p.2.2.1.symm, p.2.1.symm, p.2.2.2.symm⟩⟩⟩, hL1_2, ⟨_, hB3_2, rfl, rfl⟩, ⟨PosHomeo.id, hw32_2, pointwiseEq_refl _⟩, ⟨hB3ne.2.2.2.1, hB3ne.2.2.2.2.1⟩,
            fun _ => ⟨endpoint_ne_of_id_ne hB2ne.2.2.2.1, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun x hx => ⟨endpoint_ne_of_id_ne (hB2ne.2.2.2.2.1 x hx).1, endpoint_ne_of_id_ne (hB2ne.2.2.2.2.1 x hx).2⟩⟩, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  have hFlat := macro_flatten_evalLamBetaDSpine_any (P_in := PosHomeo.id) gs hC2 hLoop2 hSp2 hw24_2 (fun _ => rfl)
    (fun g hg => by simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl
                    · exact ⟨hLOut.2.2.1, hB4ne.2.2.1.symm, hLOut.2.2.2⟩
                    · exact ⟨hLOut.1, hB3ne.2.2.1.symm, hLOut.2.1⟩)
    (fun g hg sl => by simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl
                       · exact ⟨endpoint_ne_of_id_ne hB2ne.2.2.2.2.2.1, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun x hx => ⟨endpoint_ne_of_id_ne (hB2ne.2.2.2.2.2.2 x hx).1, endpoint_ne_of_id_ne (hB2ne.2.2.2.2.2.2 x hx).2⟩, endpoint_ne_of_id_ne hB2ne.2.2.2.2.2.1, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun x hx => ⟨endpoint_ne_of_id_ne (hB2ne.2.2.2.2.2.2 x hx).1, endpoint_ne_of_id_ne (hB2ne.2.2.2.2.2.2 x hx).2⟩,
                           (hDstL sl).2.2.2.2.2.1, (hDstL sl).2.2.1 4 (by decide), (hDstL sl).2.2.2.2.2.2⟩
                       · exact ⟨endpoint_ne_of_id_ne hB2ne.2.2.2.1, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun x hx => ⟨endpoint_ne_of_id_ne (hB2ne.2.2.2.2.1 x hx).1, endpoint_ne_of_id_ne (hB2ne.2.2.2.2.1 x hx).2⟩, endpoint_ne_of_id_ne hB2ne.2.2.2.1, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun x hx => ⟨endpoint_ne_of_id_ne (hB2ne.2.2.2.2.1 x hx).1, endpoint_ne_of_id_ne (hB2ne.2.2.2.2.1 x hx).2⟩,
                           (hDstL sl).2.2.2.1, (hDstL sl).2.2.1 3 (by decide), (hDstL sl).2.2.2.2.1⟩)
  rcases hFlat with ⟨schedF, netF, pnsF, hRunF, hCommF, hCF, hnidF, hTrF, hChAll, hLoopF, hndF, hkeepF⟩; have hFlatList : gs.flatMap (fun g => g.2.1) = xs2 ++ xs1 := by simp [gs]
  rw [hFlatList] at hChAll
  refine ⟨(b, a1) :: (b + 1, a2) :: schedF, netF, none :: none :: pnsF, by rw [runOpSched_step hnet1 hpn1, runOpSched_step hnet2 hpn2, hRunF], by simp only [List.count_cons, show (none == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, hCommF], hCF, hnidF.trans hnid2, validTrace_step hnet1 (singleLoopCert hC hwLpLm hwLpLok) hV1 (validTrace_step hnet2 (singleLoopCert hC1 hwLpLm1 hwLpLok) hV2 hTrF),
          ⟨⟨_, hndF _ hB2_2 (fun g hg => by
              simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl
              · exact ⟨hB2ne.2.2.2.2.2.1, by (try dsimp only); omega⟩
              · exact ⟨hB2ne.2.2.2.1, by (try dsimp only); omega⟩), rfl, rfl⟩,
           ⟨_, hkeepF _ hB2_dst (fun g hg sl => by
              simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl
              · exact ⟨endpoint_ne_of_id_ne hB2ne.2.2.2.2.2.1, (hDst sl).2.2.2.2.2.1, endpoint_ne_of_id_ne (by dsimp only; omega), (hDst sl).2.2.1 4 (by decide)⟩
              · exact ⟨endpoint_ne_of_id_ne hB2ne.2.2.2.1, (hDst sl).2.2.2.1, endpoint_ne_of_id_ne (by dsimp only; omega), (hDst sl).2.2.1 3 (by decide)⟩)⟩, fun x hx => by rcases List.mem_append.mp hx with h2 | h1; exact hB2ne.2.2.2.2.2.2 x h2; exact hB2ne.2.2.2.2.1 x h1,
           hChAll⟩, hLoopF, fun nd hnd ha1' ha2' hb0' hb1' hb3' hb4' hl1' hl2' =>
            hndF nd (hKeep12Nd nd hnd hb0' ha1' hb1' ha2') (fun g hg => by
              simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl
              · exact ⟨hl2', hb4'⟩
              · exact ⟨hl1', hb3'⟩), fun e he hall => hkeepF e (hKeep12W e he (fun sl => ⟨(hall sl).2.2.2.2.1, (hall sl).2.2.2.2.2.1, (hall sl).1, (hall sl).2.1, (hall sl).2.2.2.2.2.2.1, (hall sl).2.2.2.2.2.2.2.1, (hall sl).2.2.1, (hall sl).2.2.2.1⟩))
              (fun g hg sl => by
                simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl
                · exact ⟨(hall sl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hall sl).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, (hall sl).2.2.2.2.2.2.2.2.2.2.1, (hall sl).2.2.2.2.2.2.2.2.2.2.2.1⟩
                · exact ⟨(hall sl).2.2.2.2.2.2.2.2.2.2.2.2.1, (hall sl).2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hall sl).2.2.2.2.2.2.2.2.1, (hall sl).2.2.2.2.2.2.2.2.2.1⟩)⟩
private theorem macro_reduceSII {net : OpNet} (hC : CleanOpState net) (base lid : Nat) {dst dstL : PortEndpoint} (hA0 : (⟨base, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hA1 : (⟨base + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hS : HasSGraph net (base + 2) (.node (base + 1) .p0)) (hI1 : (⟨base + 9, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hI2 : (⟨base + 10, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hwOut : ⟨.node base .p2, dst, PosHomeo.id⟩ ∈ net.wires) (hw10 : ⟨.node (base + 1) .p2, .node base .p0, PosHomeo.id⟩ ∈ net.wires) (hwI10 : ⟨.node (base + 9) .p0, .node (base + 1) .p1, PosHomeo.id⟩ ∈ net.wires) (hwI1L : ⟨.node (base + 9) .p1, .node (base + 9) .p2, PosHomeo.id⟩ ∈ net.wires) (hwI20 : ⟨.node (base + 10) .p0, .node base .p1, PosHomeo.id⟩ ∈ net.wires) (hwI2L : ⟨.node (base + 10) .p1, .node (base + 10) .p2, PosHomeo.id⟩ ∈ net.wires) (hLoop : CleanLoopGadget net lid dstL) (hLidOut : ¬ (base ≤ lid ∧ lid < base + 11)) (hDstOut : ∀ k < 11, ∀ sl, dst ≠ .node (base + k) sl) (hDstLOut : ∀ k < 11, ∀ sl, dstL ≠ .node (base + k) sl) : ∃ (netF : OpNet), runOpSched (fun _ => nativeBetaBridge) net [(base + 2, base + 1), (base + 3, base), (base + 9, base + 6), (base + 10, base + 7)] = (netF, [none, none, none, none]) ∧ CleanOpState netF ∧ netF.nextId = net.nextId ∧ ValidNBH1LoopTrace net [(base + 2, base + 1), (base + 3, base), (base + 9, base + 6), (base + 10, base + 7)] ∧ CleanLamBetaDChain netF (base + 4) dst [(base + 8, base + 5)] ∧ CleanLoopGadget netF lid dstL ∧ (∀ nd ∈ net.nodes, ¬ (base ≤ nd.id ∧ nd.id < base + 11) → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ k < 11, ∀ sl, e.src ≠ .node (base + k) sl ∧ e.dst ≠ .node (base + k) sl) → e ∈ netF.wires) := by
  rcases hS with ⟨hS0, hS1, hS2, hS3, hS4, hS5, ⟨uD, huD, huDid, huDt, huDfp⟩, hwS0, hw65, hw75, hw54, hw48, hw86, hw87, hw43, hw37, hw32, hw26⟩; obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop.hasL; obtain ⟨wLp0, hwLp0m⟩ := hLoop.hasW0; obtain ⟨wLpL, hwLpLm, hwLpLok⟩ := hLoop.hasWL; have hLidNe : ∀ k < 11, lid ≠ base + k := fun k hk hc => hLidOut (hc ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk base⟩)
  have hS1' := step_beta_clean hC (base + 2) (base + 1) _ _ ⟨.node (base + 2) .p0, .node (base + 1) .p0, PosHomeo.id⟩
    hS0 hA1 hwS0 rfl rfl rfl rfl rfl rfl hw26 hw32 hwI10 hw10 (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
  rcases hS1' with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hnd1, hwI1_6, hw3_0, hkeep1⟩; have hk1 := step_beta_clean_keep hkeep1; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net (base + 2) (base + 1)).1 = net1 at *
  have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpLm hwLpLok) (base + 2) (base + 1) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu1 hfv1 hfm1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, (hLidNe 2 (by decide)).symm, (hLidNe 1 (by decide)).symm]
  have hwLpLm1 := hk1 _ hwLpLm (ep4_w (hLidNe 2 (by decide)) (hLidNe 2 (by decide)) (hLidNe 1 (by decide)) (hLidNe 1 (by decide))); have hS2' := step_beta_clean hC1 (base + 3) base _ _ ⟨.node (base + 3) .p0, .node base .p0, _⟩ ((hnd1 _).mpr ⟨hS1, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd1 _).mpr ⟨hA0, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) hw3_0 rfl rfl rfl rfl rfl rfl (hk1 _ hw37 (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk1 _ hw43 (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk1 _ hwI20 (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk1 _ hwOut (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 2 (by decide) sl, endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 1 (by decide) sl⟩)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) ⟨hDstOut 3 (by decide) .p1, hDstOut 3 (by decide) .p2, hDstOut 0 (by decide) .p1, hDstOut 0 (by decide) .p2⟩; rcases hS2' with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hnd2, hwI2_7, hw4_dst, hkeep2⟩
  have hk2 := step_beta_clean_keep hkeep2; generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 (base + 3) base).1 = net2 at *
  have hV2 : ValidNBH1StepLoop net1 (singleLoopCert hC1 hwLpLm1 hwLpLok) (base + 3) base := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu2 hfv2 hfm2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, (hLidNe 3 (by decide)).symm, (show lid ≠ base from by simpa using hLidNe 0 (by decide)).symm]
  have hwLpLm2 := hk2 _ hwLpLm1 (ep4_w (hLidNe 3 (by decide)) (hLidNe 3 (by decide)) (show lid ≠ base from by simpa using hLidNe 0 (by decide)) (show lid ≠ base from by simpa using hLidNe 0 (by decide))); have hS3' := step_loopBeta_clean hC2 (base + 9) (base + 6) _ _ ⟨.node (base + 9) .p0, .node (base + 6) .p0, _⟩ ((hnd2 _).mpr ⟨(hnd1 _).mpr ⟨hI1, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd2 _).mpr ⟨(hnd1 _).mpr ⟨hS4, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) (hk2 _ hwI1_6 (ep4_w (by omega) (by omega) (by omega) (by omega))) rfl rfl rfl rfl rfl rfl (hk2 _ (hk1 _ hwI1L (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk2 _ (hk1 _ hw86 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk2 _ (hk1 _ hw65 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)); rcases hS3' with ⟨hfu3, hfv3, hfm3, hpn3, hC3, hnid3, hnd3, ⟨u1, hu1w, hu1eq⟩, hkeep3⟩
  have hk3 := step_beta_clean_keep hkeep3; generalize hnet3 : (stepOpNet (fun _ => nativeBetaBridge) net2 (base + 9) (base + 6)).1 = net3 at *
  have hV3 : ValidNBH1StepLoop net2 (singleLoopCert hC2 hwLpLm2 hwLpLok) (base + 9) (base + 6) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu3 hfv3 hfm3 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, (hLidNe 9 (by decide)).symm, (hLidNe 6 (by decide)).symm]
  have hwLpLm3 := hk3 _ hwLpLm2 (ep4_w (hLidNe 9 (by decide)) (hLidNe 9 (by decide)) (hLidNe 6 (by decide)) (hLidNe 6 (by decide))); have hS4' := step_loopBeta_clean hC3 (base + 10) (base + 7) _ _ ⟨.node (base + 10) .p0, .node (base + 7) .p0, _⟩ ((hnd3 _).mpr ⟨(hnd2 _).mpr ⟨(hnd1 _).mpr ⟨hI2, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd3 _).mpr ⟨(hnd2 _).mpr ⟨(hnd1 _).mpr ⟨hS5, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) (hk3 _ hwI2_7 (ep4_w (by omega) (by omega) (by omega) (by omega))) rfl rfl rfl rfl rfl rfl (hk3 _ (hk2 _ (hk1 _ hwI2L (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk3 _ (hk2 _ (hk1 _ hw87 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk3 _ (hk2 _ (hk1 _ hw75 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)); rcases hS4' with ⟨hfu4, hfv4, hfm4, hpn4, hC4, hnid4, hnd4, ⟨u2, hu2w, hu2eq⟩, hkeep4⟩
  have hk4 := step_beta_clean_keep hkeep4; generalize hnet4 : (stepOpNet (fun _ => nativeBetaBridge) net3 (base + 10) (base + 7)).1 = net4 at *
  have hV4 : ValidNBH1StepLoop net3 (singleLoopCert hC3 hwLpLm3 hwLpLok) (base + 10) (base + 7) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu4 hfv4 hfm4 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, (hLidNe 10 (by decide)).symm, (hLidNe 7 (by decide)).symm]
  have hwLpLm4 := hk4 _ hwLpLm3 (ep4_w (hLidNe 10 (by decide)) (hLidNe 10 (by decide)) (hLidNe 7 (by decide)) (hLidNe 7 (by decide))); have hKeepAllNd : ∀ nd ∈ net.nodes, nd.id ≠ base + 2 → nd.id ≠ base + 1 → nd.id ≠ base + 3 → nd.id ≠ base → nd.id ≠ base + 9 → nd.id ≠ base + 6 → nd.id ≠ base + 10 → nd.id ≠ base + 7 → nd ∈ net4.nodes := fun nd hnd h1 h2 h3 h4 h5 h6 h7 h8 => (hnd4 nd).mpr ⟨(hnd3 nd).mpr ⟨(hnd2 nd).mpr ⟨(hnd1 nd).mpr ⟨hnd, h1, h2⟩, h3, h4⟩, h5, h6⟩, h7, h8⟩
  have hKeepAllW : ∀ e ∈ net.wires, (∀ k ∈ ([2, 1, 3, 0, 9, 6, 10, 7] : List Nat), ∀ sl, e.src ≠ .node (base + k) sl ∧ e.dst ≠ .node (base + k) sl) → e ∈ net4.wires := fun e he hall =>
      hk4 e (hk3 e (hk2 e (hk1 e he (fun sl => ⟨(hall 2 (by decide) sl).1, (hall 2 (by decide) sl).2, (hall 1 (by decide) sl).1, (hall 1 (by decide) sl).2⟩))
        (fun sl => ⟨(hall 3 (by decide) sl).1, (hall 3 (by decide) sl).2, (hall 0 (by decide) sl).1, (hall 0 (by decide) sl).2⟩))
        (fun sl => ⟨(hall 9 (by decide) sl).1, (hall 9 (by decide) sl).2, (hall 6 (by decide) sl).1, (hall 6 (by decide) sl).2⟩))
        (fun sl => ⟨(hall 10 (by decide) sl).1, (hall 10 (by decide) sl).2, (hall 7 (by decide) sl).1, (hall 7 (by decide) sl).2⟩)
  have hu1id : PointwiseEq u1 PosHomeo.id := fun t => by rw [hu1eq t]; dsimp only [PosHomeo.comp, PosHomeo.id, PosHomeo.inv]; exact (nativeBetaBridge _).fwd_bwd t
  have hu2id : PointwiseEq u2 PosHomeo.id := fun t => by rw [hu2eq t]; dsimp only [PosHomeo.comp, PosHomeo.id, PosHomeo.inv]; exact (nativeBetaBridge _).fwd_bwd t
  have hCh : BetaDChain net4 (.node (base + 4) .p1) (.node (base + 4) .p2) PosHomeo.id PosHomeo.id [(base + 8, base + 5)] :=
    ⟨(by (try dsimp only); omega), uD, hKeepAllNd uD huD (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega), huDid, huDt, _, hKeepAllNd _ hS3 (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega),
     rfl, rfl, PosHomeo.id, u1, u2, hKeepAllW _ hw48 (fun k hk _ => by have h4 : 4 ≠ k := (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide); have h8 : 8 ≠ k := (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide); exact ⟨endpoint_ne_of_id_ne (ne_b h4), endpoint_ne_of_id_ne (ne_b h8)⟩),
     hk4 _ hu1w (ep4_w (by omega) (by omega) (by omega) (by omega)), hu2w, fun t => (hu1id t).trans (hu2id t).symm, by change uD.fanPt ≤ PosRat.one; rw [huDfp]; exact PosRat.le_refl _, fun _ => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne (by (try dsimp only); omega), endpoint_ne_of_id_ne (by (try dsimp only); omega)⟩, fun _ hm => False.elim (List.not_mem_nil hm),
     ⟨PosHomeo.id, hKeepAllW _ hw54 (fun k hk _ => by have h5 : 5 ≠ k := (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide); have h4 : 4 ≠ k := (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide); exact ⟨endpoint_ne_of_id_ne (ne_b h5), endpoint_ne_of_id_ne (ne_b h4)⟩), fun t => hu1id t⟩⟩
  refine ⟨net4, by rw [runOpSched_step hnet1 hpn1, runOpSched_step hnet2 hpn2, runOpSched_step hnet3 hpn3, runOpSched_step hnet4 hpn4]; rfl, hC4, by omega, validTrace_step hnet1 (singleLoopCert hC hwLpLm hwLpLok) hV1 (validTrace_step hnet2 (singleLoopCert hC1 hwLpLm1 hwLpLok) hV2 (validTrace_step hnet3 (singleLoopCert hC2 hwLpLm2 hwLpLok) hV3 (validTrace_step hnet4 (singleLoopCert hC3 hwLpLm3 hwLpLok) hV4 ⟨singleLoopCert hC4 hwLpLm4 hwLpLok⟩))),
          ⟨⟨_, hKeepAllNd _ hS2 (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega), rfl, rfl⟩,
           ⟨_, hk4 _ (hk3 _ hw4_dst (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 9 (by decide) sl, endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 6 (by decide) sl⟩))
             (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 10 (by decide) sl, endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 7 (by decide) sl⟩)⟩,
           fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨(by (try dsimp only); omega), (by (try dsimp only); omega)⟩, hCh⟩,
          ⟨⟨uLp, hKeepAllNd uLp huLpm (huLpid ▸ hLidNe 2 (by decide)) (huLpid ▸ hLidNe 1 (by decide)) (huLpid ▸ hLidNe 3 (by decide)) (huLpid ▸ hLidNe 0 (by decide)) (huLpid ▸ hLidNe 9 (by decide)) (huLpid ▸ hLidNe 6 (by decide))
              (huLpid ▸ hLidNe 10 (by decide)) (huLpid ▸ hLidNe 7 (by decide)), huLpid, huLpt⟩, ⟨wLp0, hKeepAllW _ hwLp0m (fun k hk sl => by have hk11 : k < 11 := (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide); exact ⟨endpoint_ne_of_id_ne (hLidNe k hk11), hDstLOut k hk11 sl⟩)⟩,
           ⟨wLpL, hwLpLm4, hwLpLok⟩⟩, fun nd hnd hout =>
            let hO : ∀ k < 11, nd.id ≠ base + k := fun k hk hc => hout (hc ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk base⟩)
            hKeepAllNd nd hnd (hO 2 (by decide)) (hO 1 (by decide)) (hO 3 (by decide)) (by simpa using hO 0 (by decide)) (hO 9 (by decide)) (hO 6 (by decide)) (hO 10 (by decide)) (hO 7 (by decide)),
          fun e he hall => hKeepAllW e he (fun k hk sl => by have hk11 : k < 11 := (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide); exact hall k hk11 sl)⟩
private theorem macro_reduceCKI {net : OpNet} (hC : CleanOpState net) (base lid : Nat) {dst dstL : PortEndpoint} (hA0 : (⟨base, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hA1 : (⟨base + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hCGr : HasCGraph net (base + 2) (.node (base + 1) .p0)) (hKGr : HasKGraph net (base + 7) (.node (base + 1) .p1)) (hI : (⟨base + 10, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes) (hwOut : ⟨.node base .p2, dst, PosHomeo.id⟩ ∈ net.wires) (hw10 : ⟨.node (base + 1) .p2, .node base .p0, PosHomeo.id⟩ ∈ net.wires) (hwI0 : ⟨.node (base + 10) .p0, .node base .p1, PosHomeo.id⟩ ∈ net.wires) (hwIL : ⟨.node (base + 10) .p1, .node (base + 10) .p2, PosHomeo.id⟩ ∈ net.wires) (hLoop : CleanLoopGadget net lid dstL) (hLidOut : ¬ (base ≤ lid ∧ lid < base + 11)) (hDstOut : ∀ k < 11, ∀ sl, dst ≠ .node (base + k) sl) (hDstLOut : ∀ k < 11, ∀ sl, dstL ≠ .node (base + k) sl) : ∃ (sched : List (Nat × Nat)) (netF : OpNet) (pns : List (Option PNKind)), runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧ pns.count (some .comm) = 0 ∧ CleanOpState netF ∧ net.nextId ≤ netF.nextId ∧ ValidNBH1LoopTrace net sched ∧ CleanLamBetaDChain netF (base + 4) dst [] ∧ CleanLoopGadget netF lid dstL ∧ (∀ nd ∈ net.nodes, ¬ (base ≤ nd.id ∧ nd.id < base + 11) → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ k < 11, ∀ sl, e.src ≠ .node (base + k) sl ∧ e.dst ≠ .node (base + k) sl) → e ∈ netF.wires) := by
  rcases hCGr with ⟨hC0, hC1', hC2', hC3', hC4', hwC0, hw65, hw54, hw46, hw43, hw35, hw32, hw26⟩; rcases hKGr with ⟨hK0, hK1, hK2, hwK0, hwK89, hwK87, hwK78, hno9⟩; obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop.hasL; obtain ⟨wLp0, hwLp0m⟩ := hLoop.hasW0; obtain ⟨wLpL, hwLpLm, hwLpLok⟩ := hLoop.hasWL; have hLidNe : ∀ k < 11, lid ≠ base + k := fun k hk hc => hLidOut (hc ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk base⟩)
  have hlt9 : base + 9 < net.nextId := hC.wf.idLt _ hK2; have hS1 := step_beta_clean hC (base + 2) (base + 1) _ _ ⟨.node (base + 2) .p0, .node (base + 1) .p0, PosHomeo.id⟩
    hC0 hA1 hwC0 rfl rfl rfl rfl rfl rfl hw26 hw32 hwK0 hw10 (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hnd1, hw7_6, hw3_0, hkeep1⟩; have hk1 := step_beta_clean_keep hkeep1; generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net (base + 2) (base + 1)).1 = net1 at *
  have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpLm hwLpLok) (base + 2) (base + 1) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu1 hfv1 hfm1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, (hLidNe 2 (by decide)).symm, (hLidNe 1 (by decide)).symm]
  have hwLpLm1 := hk1 _ hwLpLm (ep4_w (hLidNe 2 (by decide)) (hLidNe 2 (by decide)) (hLidNe 1 (by decide)) (hLidNe 1 (by decide))); have hS2 := step_beta_clean hC1 (base + 3) base _ _ ⟨.node (base + 3) .p0, .node base .p0, _⟩ ((hnd1 _).mpr ⟨hC1', (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd1 _).mpr ⟨hA0, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) hw3_0 rfl rfl rfl rfl rfl rfl (hk1 _ hw35 (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk1 _ hw43 (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk1 _ hwI0 (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk1 _ hwOut (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 2 (by decide) sl, endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 1 (by decide) sl⟩)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) ⟨hDstOut 3 (by decide) .p1, hDstOut 3 (by decide) .p2, hDstOut 0 (by decide) .p1, hDstOut 0 (by decide) .p2⟩; rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hnd2, hwI_5, hw4_dst, hkeep2⟩
  have hk2 := step_beta_clean_keep hkeep2; generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 (base + 3) base).1 = net2 at *
  have hV2 : ValidNBH1StepLoop net1 (singleLoopCert hC1 hwLpLm1 hwLpLok) (base + 3) base := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu2 hfv2 hfm2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, (hLidNe 3 (by decide)).symm, (show lid ≠ base from by simpa using hLidNe 0 (by decide)).symm]
  have hwLpLm2 := hk2 _ hwLpLm1 (ep4_w (hLidNe 3 (by decide)) (hLidNe 3 (by decide)) (show lid ≠ base from by simpa using hLidNe 0 (by decide)) (show lid ≠ base from by simpa using hLidNe 0 (by decide))); have hS3 := step_beta_clean hC2 (base + 7) (base + 6) _ _ ⟨.node (base + 7) .p0, .node (base + 6) .p0, _⟩ ((hnd2 _).mpr ⟨(hnd1 _).mpr ⟨hK0, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd2 _).mpr ⟨(hnd1 _).mpr ⟨hC4', (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) (hk2 _ hw7_6 (ep4_w (by omega) (by omega) (by omega) (by omega))) rfl rfl rfl rfl rfl rfl (hk2 _ (hk1 _ hwK78 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk2 _ (hk1 _ hwK87 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk2 _ (hk1 _ hw46 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk2 _ (hk1 _ hw65 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)); rcases hS3 with ⟨hfu3, hfv3, hfm3, hpn3, hC3, hnid3, hnd3, hw4_8, hw8_5, hkeep3⟩
  have hk3 := step_beta_clean_keep hkeep3; generalize hnet3 : (stepOpNet (fun _ => nativeBetaBridge) net2 (base + 7) (base + 6)).1 = net3 at *
  have hV3 : ValidNBH1StepLoop net2 (singleLoopCert hC2 hwLpLm2 hwLpLok) (base + 7) (base + 6) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu3 hfv3 hfm3 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, (hLidNe 7 (by decide)).symm, (hLidNe 6 (by decide)).symm]
  have hwLpLm3 := hk3 _ hwLpLm2 (ep4_w (hLidNe 7 (by decide)) (hLidNe 7 (by decide)) (hLidNe 6 (by decide)) (hLidNe 6 (by decide))); have hS4 := step_beta_clean hC3 (base + 8) (base + 5) _ _ ⟨.node (base + 8) .p0, .node (base + 5) .p0, _⟩ ((hnd3 _).mpr ⟨(hnd2 _).mpr ⟨(hnd1 _).mpr ⟨hK1, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd3 _).mpr ⟨(hnd2 _).mpr ⟨(hnd1 _).mpr ⟨hC3', (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩)
    hw8_5 rfl rfl rfl rfl rfl rfl
    (hk3 _ (hk2 _ (hk1 _ hwK89 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega)))
    hw4_8 (hk3 _ hwI_5 (ep4_w (by omega) (by omega) (by omega) (by omega)))
    (hk3 _ (hk2 _ (hk1 _ hw54 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega)))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
  rcases hS4 with ⟨hfu4, hfv4, hfm4, hpn4, hC4, hnid4, hnd4, hwI_9, hw4_loop, hkeep4⟩; have hk4 := step_beta_clean_keep hkeep4; generalize hnet4 : (stepOpNet (fun _ => nativeBetaBridge) net3 (base + 8) (base + 5)).1 = net4 at *
  have hV4 : ValidNBH1StepLoop net3 (singleLoopCert hC3 hwLpLm3 hwLpLok) (base + 8) (base + 5) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu4 hfv4 hfm4 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, (hLidNe 8 (by decide)).symm, (hLidNe 5 (by decide)).symm]
  have hKeep4Nd : ∀ nd ∈ net.nodes, nd.id ≠ base + 2 → nd.id ≠ base + 1 → nd.id ≠ base + 3 → nd.id ≠ base → nd.id ≠ base + 7 → nd.id ≠ base + 6 → nd.id ≠ base + 8 → nd.id ≠ base + 5 → nd ∈ net4.nodes := fun nd hnd h1 h2 h3 h4 h5 h6 h7 h8 => (hnd4 nd).mpr ⟨(hnd3 nd).mpr ⟨(hnd2 nd).mpr ⟨(hnd1 nd).mpr ⟨hnd, h1, h2⟩, h3, h4⟩, h5, h6⟩, h7, h8⟩
  have hKeep4W : ∀ e ∈ net.wires, (∀ k ∈ ([2, 1, 3, 0, 7, 6, 8, 5] : List Nat), ∀ sl, e.src ≠ .node (base + k) sl ∧ e.dst ≠ .node (base + k) sl) → e ∈ net4.wires := fun e he hall =>
      hk4 e (hk3 e (hk2 e (hk1 e he (fun sl => ⟨(hall 2 (by decide) sl).1, (hall 2 (by decide) sl).2, (hall 1 (by decide) sl).1, (hall 1 (by decide) sl).2⟩))
        (fun sl => ⟨(hall 3 (by decide) sl).1, (hall 3 (by decide) sl).2, (hall 0 (by decide) sl).1, (hall 0 (by decide) sl).2⟩))
        (fun sl => ⟨(hall 7 (by decide) sl).1, (hall 7 (by decide) sl).2, (hall 6 (by decide) sl).1, (hall 6 (by decide) sl).2⟩))
        (fun sl => ⟨(hall 8 (by decide) sl).1, (hall 8 (by decide) sl).2, (hall 5 (by decide) sl).1, (hall 5 (by decide) sl).2⟩)
  have hRun4 : runOpSched (fun _ => nativeBetaBridge) net [(base + 2, base + 1), (base + 3, base), (base + 7, base + 6), (base + 8, base + 5)] = (net4, [none, none, none, none]) := (by rw [runOpSched_step hnet1 hpn1, runOpSched_step hnet2 hpn2, runOpSched_step hnet3 hpn3, runOpSched_step hnet4 hpn4]; rfl); have hNo9_4 : NoAuxWires net4 (base + 9) := (by have hNet4Eq : (runOpSched (fun _ => nativeBetaBridge) net [(base + 2, base + 1), (base + 3, base), (base + 7, base + 6), (base + 8, base + 5)]).1 = net4 := congrArg Prod.fst hRun4; rw [← hNet4Eq]; exact (runOpSched_preserves_noAuxWires _ hlt9 hno9 _).1); have hwLpLm4 := hk4 _ hwLpLm3 (ep4_w (hLidNe 8 (by decide)) (hLidNe 8 (by decide)) (hLidNe 5 (by decide)) (hLidNe 5 (by decide)))
  have hLoop4 : CleanLoopGadget net4 lid dstL :=
    ⟨⟨uLp, hKeep4Nd uLp huLpm (huLpid ▸ hLidNe 2 (by decide)) (huLpid ▸ hLidNe 1 (by decide)) (huLpid ▸ hLidNe 3 (by decide)) (huLpid ▸ hLidNe 0 (by decide)) (huLpid ▸ hLidNe 7 (by decide)) (huLpid ▸ hLidNe 6 (by decide))
        (huLpid ▸ hLidNe 8 (by decide)) (huLpid ▸ hLidNe 5 (by decide)), huLpid, huLpt⟩, ⟨wLp0, hKeep4W _ hwLp0m (fun k hk sl => by have hk11 : k < 11 := (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide); exact ⟨endpoint_ne_of_id_ne (hLidNe k hk11), hDstLOut k hk11 sl⟩)⟩,
     ⟨wLpL, hwLpLm4, hwLpLok⟩⟩
  have hLoopI4 : CleanLoopGadget net4 (base + 10) (.node (base + 9) .p0) :=
    ⟨⟨_, hKeep4Nd _ hI (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega), rfl, rfl⟩, ⟨_, hwI_9⟩,
     ⟨PosHomeo.id, hKeep4W _ hwIL (fun k hk _ => by have h10 : 10 ≠ k := (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide); exact ⟨endpoint_ne_of_id_ne (ne_b h10), endpoint_ne_of_id_ne (ne_b h10)⟩), h1Ok_id⟩⟩
  have hEr := macro_eraseLoop_clean hC4 hLoopI4 hLoop4 ⟨_, hKeep4Nd _ hK2 (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega), rfl, rfl⟩
    hNo9_4 ⟨(by (try dsimp only); omega), hLidNe 10 (by decide), hLidNe 9 (by decide)⟩
    (fun sl => ⟨hDstLOut 10 (by decide) sl, hDstLOut 9 (by decide) sl⟩)
  rcases hEr with ⟨netF, hRunE, hCF, hnidF, hTrE, hLoopF, hndE, hkeepE⟩
  refine ⟨[(base + 2, base + 1), (base + 3, base), (base + 7, base + 6), (base + 8, base + 5), (base + 10, base + 9), (net4.nextId, net4.nextId + 1)], netF, [none, none, none, none, none, none], runOpSched_append_pair hRun4 hRunE, rfl, hCF, by omega, validNBH1LoopTrace_append_pair hRun4 (validTrace_step hnet1 (singleLoopCert hC hwLpLm hwLpLok) hV1 (validTrace_step hnet2 (singleLoopCert hC1 hwLpLm1 hwLpLok) hV2 (validTrace_step hnet3 (singleLoopCert hC2 hwLpLm2 hwLpLok) hV3 (validTrace_step hnet4 (singleLoopCert hC3 hwLpLm3 hwLpLok) hV4 ⟨singleLoopCert hC4 hwLpLm4 hwLpLok⟩)))) hTrE,
          ⟨⟨_, hndE _ (hKeep4Nd _ hC2' (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega)) (by (try dsimp only); omega) (by (try dsimp only); omega), rfl, rfl⟩,
           ⟨_, hkeepE _ (hk4 _ (hk3 _ hw4_dst (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 7 (by decide) sl, endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 6 (by decide) sl⟩))
             (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 8 (by decide) sl, endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 5 (by decide) sl⟩))
             (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 10 (by decide) sl, endpoint_ne_of_id_ne (by (try dsimp only); omega), hDstOut 9 (by decide) sl⟩)⟩, fun _ hm => False.elim (List.not_mem_nil hm),
           ⟨_, hkeepE _ hw4_loop (ep4_w (by omega) (by omega) (by omega) (by omega)),
            fun t => by
              let w76 := PosHomeo.comp PosHomeo.id (PosHomeo.comp (nativeBetaBridge PosHomeo.id).inv (iterateHomeo genx 2)); let B1 := nativeBetaBridge w76; let w85 := PosHomeo.comp (PosHomeo.comp PosHomeo.id B1) PosHomeo.id; have hlt1 : w85.fwd PosRat.one ≤ PosRat.one := PosRat.le_of_lt (nativeBetaBridge_subOne 0 w76); change (nativeBetaBridge w85).fwd (genx.fwd (B1.bwd t)) = t; unfold nativeBetaBridge; rw [if_pos hlt1]; change B1.fwd (genX.fwd (genx.fwd (B1.bwd t))) = t
              rw [genX_genx, B1.fwd_bwd]⟩⟩, hLoopF, fun nd hnd hout =>
            let hO : ∀ k < 11, nd.id ≠ base + k := fun k hk hc => hout (hc ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk base⟩)
            hndE nd (hKeep4Nd nd hnd (hO 2 (by decide)) (hO 1 (by decide)) (hO 3 (by decide)) (by simpa using hO 0 (by decide))
              (hO 7 (by decide)) (hO 6 (by decide)) (hO 8 (by decide)) (hO 5 (by decide))) (hO 10 (by decide)) (hO 9 (by decide)), fun e he hall => hkeepE e (hKeep4W e he (fun k hk sl => by have hk11 : k < 11 := (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide); exact hall k hk11 sl))
            (fun sl => ⟨(hall 10 (by decide) sl).1, (hall 10 (by decide) sl).2, (hall 9 (by decide) sl).1, (hall 9 (by decide) sl).2⟩)⟩
/-! ============================================================================ SECTION 5: Extended 16-Constructor `S/B/C/W/K/I` Single-`L` Combinator Grammar (`CombH1Block` [10 ctors] & `CombH1Program` [6 ctors]) + Universal Structural-Induction `(H1)` Theorem & 3 Exponential Towers ============================================================================ -/
inductive CombH1Block where
  | dupD : CombH1Block
  | idBlock : CombH1Block
  | kxiGuard : CombH1Block
  | cKGuard : CombH1Block
  | sDupD : CombH1Block
  | seq (b1 b2 : CombH1Block) : CombH1Block
  | bComp (b1 b2 : CombH1Block) : CombH1Block
  | cFlipB (b1 b2 : CombH1Block) : CombH1Block
  | wDiagB (b : CombH1Block) : CombH1Block
  | churchIter (k : Nat) (b : CombH1Block) : CombH1Block
inductive CombH1Program where
  | baseI : CombH1Program
  | baseKXI : CombH1Program
  | appBlock (b : CombH1Block) (p : CombH1Program) : CombH1Program
  | appProg (p1 p2 : CombH1Program) : CombH1Program
  | sApp (b1 b2 : CombH1Block) (p : CombH1Program) : CombH1Program
  | cKApp (p2 p1 : CombH1Program) : CombH1Program
def combBlockChainLen : CombH1Block → Nat
  | .dupD => 1
  | .idBlock => 0
  | .kxiGuard => 0
  | .cKGuard => 0
  | .sDupD => 1
  | .seq b1 b2 => combBlockChainLen b1 + combBlockChainLen b2
  | .bComp b1 b2 => combBlockChainLen b1 + combBlockChainLen b2
  | .cFlipB b1 b2 => combBlockChainLen b1 + combBlockChainLen b2
  | .wDiagB b => 2 * combBlockChainLen b
  | .churchIter k b => (k + 1) * combBlockChainLen b
def combBlockCommCount : CombH1Block → Nat
  | .dupD => 0
  | .idBlock => 0
  | .kxiGuard => 0
  | .cKGuard => 0
  | .sDupD => 0
  | .seq b1 b2 => combBlockCommCount b1 + combBlockCommCount b2
  | .bComp b1 b2 => combBlockCommCount b1 + combBlockCommCount b2
  | .cFlipB b1 b2 => combBlockCommCount b1 + combBlockCommCount b2
  | .wDiagB b => combBlockCommCount b + combBlockChainLen b
  | .churchIter k b => combBlockCommCount b + k * combBlockChainLen b
def combProgCommCount : CombH1Program → Nat
  | .baseI => 0
  | .baseKXI => 0
  | .appBlock b p => combBlockCommCount b + combProgCommCount p
  | .appProg p1 p2 => combProgCommCount p1 + combProgCommCount p2
  | .sApp b1 b2 p => combBlockCommCount b1 + combBlockCommCount b2 + combProgCommCount p
  | .cKApp p2 p1 => combProgCommCount p2 + combProgCommCount p1
def compileCombBlockUTLC : CombH1Block → UTLC
  | .dupD => utDiagD
  | .idBlock => utIdI
  | .kxiGuard => utLamKXI
  | .cKGuard => .app (.app utCComb utKComb) utIdI
  | .sDupD => .app (.app utSComb utIdI) utIdI
  | .seq b1 b2 => .lam (.app (compileCombBlockUTLC b1) (.app (compileCombBlockUTLC b2) (.var 0)))
  | .bComp b1 b2 => .app (.app utBComb (compileCombBlockUTLC b1)) (compileCombBlockUTLC b2)
  | .cFlipB b1 b2 => .app (.app (.app utCComb utBComb) (compileCombBlockUTLC b1)) (compileCombBlockUTLC b2)
  | .wDiagB b => .app (.app utWComb utBComb) (compileCombBlockUTLC b)
  | .churchIter k b => .app (utChurch (k + 1)) (compileCombBlockUTLC b)
def compileCombProgUTLC : CombH1Program → UTLC
  | .baseI => utIdI
  | .baseKXI => utLamKXI
  | .appBlock b p => .app (compileCombBlockUTLC b) (compileCombProgUTLC p)
  | .appProg p1 p2 => .app (compileCombProgUTLC p1) (compileCombProgUTLC p2)
  | .sApp b1 b2 p => .app (.app (.app utSComb (compileCombBlockUTLC b1)) (compileCombBlockUTLC b2)) (compileCombProgUTLC p)
  | .cKApp p2 p1 => .app (.app (.app utCComb utKComb) (compileCombProgUTLC p2)) (compileCombProgUTLC p1)
private theorem closedAt_mono {t : UTLC} {k m : Nat} (h : t.ClosedAt k) (hkm : k ≤ m) : t.ClosedAt m := by
  induction t generalizing k m with
  | var i => exact Nat.lt_of_lt_of_le h hkm
  | lam b ih => exact ih h (Nat.succ_le_succ hkm)
  | app f a ihf iha => exact ⟨ihf h.1 hkm, iha h.2 hkm⟩
private theorem utKComb_closedAt (k : Nat) : utKComb.ClosedAt k := by simp only [utKComb, UTLC.ClosedAt]; omega
private theorem utBComb_closedAt (k : Nat) : utBComb.ClosedAt k := by simp only [utBComb, UTLC.ClosedAt]; exact ⟨by omega, ⟨by omega, by omega⟩⟩
private theorem utCComb_closedAt (k : Nat) : utCComb.ClosedAt k := by simp only [utCComb, UTLC.ClosedAt]; exact ⟨⟨by omega, by omega⟩, by omega⟩
private theorem utWComb_closedAt (k : Nat) : utWComb.ClosedAt k := by simp only [utWComb, UTLC.ClosedAt]; exact ⟨⟨by omega, by omega⟩, by omega⟩
private theorem utSComb_closedAt (k : Nat) : utSComb.ClosedAt k := by simp only [utSComb, UTLC.ClosedAt]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
theorem compileCombBlockUTLC_closedAt (b : CombH1Block) (k : Nat) : (compileCombBlockUTLC b).ClosedAt k := by
  induction b generalizing k with
  | dupD => exact ⟨Nat.zero_lt_succ k, Nat.zero_lt_succ k⟩
  | idBlock => exact Nat.zero_lt_succ k
  | kxiGuard => exact ⟨⟨Nat.succ_lt_succ (Nat.zero_lt_succ _), Nat.zero_lt_succ _⟩, Nat.zero_lt_succ _⟩
  | cKGuard => exact ⟨⟨utCComb_closedAt k, utKComb_closedAt k⟩, Nat.zero_lt_succ k⟩
  | sDupD => exact ⟨⟨utSComb_closedAt k, Nat.zero_lt_succ k⟩, Nat.zero_lt_succ k⟩
  | seq b1 b2 ih1 ih2 => exact ⟨ih1 (k + 1), ⟨ih2 (k + 1), Nat.zero_lt_succ k⟩⟩
  | bComp b1 b2 ih1 ih2 => exact ⟨⟨utBComb_closedAt k, ih1 k⟩, ih2 k⟩
  | cFlipB b1 b2 ih1 ih2 => exact ⟨⟨⟨utCComb_closedAt k, utBComb_closedAt k⟩, ih1 k⟩, ih2 k⟩
  | wDiagB b ih => exact ⟨⟨utWComb_closedAt k, utBComb_closedAt k⟩, ih k⟩
  | churchIter m b ih => exact ⟨closedAt_mono (utChurchBody_closedAt (m + 1)) (Nat.zero_le k), ih k⟩
theorem compileCombProgUTLC_closedAt (p : CombH1Program) (k : Nat) : (compileCombProgUTLC p).ClosedAt k := by
  induction p generalizing k with
  | baseI => exact Nat.zero_lt_succ k
  | baseKXI => exact ⟨⟨Nat.succ_lt_succ (Nat.zero_lt_succ _), Nat.zero_lt_succ _⟩, Nat.zero_lt_succ _⟩
  | appBlock b p ihp => exact ⟨compileCombBlockUTLC_closedAt b k, ihp k⟩
  | appProg p1 p2 ih1 ih2 => exact ⟨ih1 k, ih2 k⟩
  | sApp b1 b2 p ihp => exact ⟨⟨⟨utSComb_closedAt k, compileCombBlockUTLC_closedAt b1 k⟩, compileCombBlockUTLC_closedAt b2 k⟩, ihp k⟩
  | cKApp p2 p1 ih2 ih1 => exact ⟨⟨⟨utCComb_closedAt k, utKComb_closedAt k⟩, ih2 k⟩, ih1 k⟩
def compileCombProg (p : CombH1Program) : ClosedTerm := ⟨compileCombProgUTLC p, compileCombProgUTLC_closedAt p 0⟩
private def combBlockNodeCount : CombH1Block → Nat
  | .dupD => 3
  | .idBlock => 1
  | .kxiGuard => 7
  | .cKGuard => 11
  | .sDupD => 11
  | .seq b1 b2 => 3 + combBlockNodeCount b1 + combBlockNodeCount b2
  | .bComp b1 b2 => 7 + combBlockNodeCount b1 + combBlockNodeCount b2
  | .cFlipB b1 b2 => 13 + combBlockNodeCount b1 + combBlockNodeCount b2
  | .wDiagB b => 12 + combBlockNodeCount b
  | .churchIter k b => 4 + 2 * k + combBlockNodeCount b
private def combProgNodeCount : CombH1Program → Nat
  | .baseI => 1
  | .baseKXI => 7
  | .appBlock b p => 1 + combBlockNodeCount b + combProgNodeCount p
  | .appProg p1 p2 => 1 + combProgNodeCount p1 + combProgNodeCount p2
  | .sApp b1 b2 p => 10 + combBlockNodeCount b1 + combBlockNodeCount b2 + combProgNodeCount p
  | .cKApp p2 p1 => 11 + combProgNodeCount p2 + combProgNodeCount p1
private def combBlockOriginCount : CombH1Block → Nat
  | .dupD => 1
  | .idBlock => 0
  | .kxiGuard => 0
  | .cKGuard => 0
  | .sDupD => 1
  | .seq b1 b2 => combBlockOriginCount b1 + combBlockOriginCount b2
  | .bComp b1 b2 => combBlockOriginCount b1 + combBlockOriginCount b2
  | .cFlipB b1 b2 => combBlockOriginCount b1 + combBlockOriginCount b2
  | .wDiagB b => 1 + combBlockOriginCount b
  | .churchIter k b => k + combBlockOriginCount b
private def combProgOriginCount : CombH1Program → Nat
  | .baseI => 0
  | .baseKXI => 0
  | .appBlock b p => combBlockOriginCount b + combProgOriginCount p
  | .appProg p1 p2 => combProgOriginCount p1 + combProgOriginCount p2
  | .sApp b1 b2 p => 1 + combBlockOriginCount b1 + combBlockOriginCount b2 + combProgOriginCount p
  | .cKApp p2 p1 => combProgOriginCount p2 + combProgOriginCount p1
private def combBlockPlug (base : Nat) : CombH1Block → PortEndpoint
  | .dupD => .node base .p0
  | .idBlock => .node base .p0
  | .kxiGuard => .node base .p0
  | .cKGuard => .node base .p2
  | .sDupD => .node base .p2
  | .seq _ _ => .node base .p0
  | .bComp _ _ => .node base .p2
  | .cFlipB _ _ => .node base .p2
  | .wDiagB _ => .node base .p2
  | .churchIter _ _ => .node base .p2
private def combProgPlug (base : Nat) : CombH1Program → PortEndpoint
  | .baseI => .node base .p0
  | .baseKXI => .node base .p0
  | .appBlock _ _ => .node base .p2
  | .appProg _ _ => .node base .p2
  | .sApp _ _ _ => .node base .p2
  | .cKApp _ _ => .node base .p2
private theorem combBlockPlug_eq_node (base : Nat) (b : CombH1Block) : ∃ sl, combBlockPlug base b = .node base sl := by cases b <;> exact ⟨_, rfl⟩
private theorem combProgPlug_eq_node (base : Nat) (p : CombH1Program) : ∃ sl, combProgPlug base p = .node base sl := by cases p <;> exact ⟨_, rfl⟩
private def IsCombEraIdBlock (base : Nat) : CombH1Block → Nat → Prop
  | .dupD, _ => False
  | .idBlock, _ => False
  | .kxiGuard, eid => eid = base + 5
  | .cKGuard, eid => eid = base + 9
  | .sDupD, _ => False
  | .seq b1 b2, eid => IsCombEraIdBlock (base + 2) b1 eid ∨ IsCombEraIdBlock (base + 3 + combBlockNodeCount b1) b2 eid
  | .bComp b1 b2, eid => IsCombEraIdBlock (base + 7) b1 eid ∨ IsCombEraIdBlock (base + 7 + combBlockNodeCount b1) b2 eid
  | .cFlipB b1 b2, eid => IsCombEraIdBlock (base + 13) b1 eid ∨ IsCombEraIdBlock (base + 13 + combBlockNodeCount b1) b2 eid
  | .wDiagB b, eid => IsCombEraIdBlock (base + 12) b eid
  | .churchIter k b, eid => IsCombEraIdBlock (base + 4 + 2 * k) b eid
private def IsCombEraIdProg (base : Nat) : CombH1Program → Nat → Prop
  | .baseI, _ => False
  | .baseKXI, eid => eid = base + 5
  | .appBlock b p, eid => IsCombEraIdBlock (base + 1) b eid ∨ IsCombEraIdProg (base + 1 + combBlockNodeCount b) p eid
  | .appProg p1 p2, eid => IsCombEraIdProg (base + 1) p1 eid ∨ IsCombEraIdProg (base + 1 + combProgNodeCount p1) p2 eid
  | .sApp b1 b2 p, eid => IsCombEraIdBlock (base + 10) b1 eid ∨ IsCombEraIdBlock (base + 10 + combBlockNodeCount b1) b2 eid ∨ IsCombEraIdProg (base + 10 + combBlockNodeCount b1 + combBlockNodeCount b2) p eid
  | .cKApp p2 p1, eid => eid = base + 10 ∨ IsCombEraIdProg (base + 11) p2 eid ∨ IsCombEraIdProg (base + 11 + combProgNodeCount p2) p1 eid
private theorem isCombEraIdBlock_bounds {base : Nat} {b : CombH1Block} {eid : Nat} (h : IsCombEraIdBlock base b eid) : base < eid ∧ eid < base + combBlockNodeCount b := by
  induction b generalizing base with
  | dupD | idBlock | sDupD => cases h
  | kxiGuard | cKGuard => subst h; simp only [combBlockNodeCount]; exact ⟨by omega, by omega⟩
  | seq b1 b2 ih1 ih2 => rcases h with h1 | h2; · have := ih1 h1; simp only [combBlockNodeCount]; exact ⟨by omega, by omega⟩
                         · have := ih2 h2; simp only [combBlockNodeCount]; exact ⟨by omega, by omega⟩
  | bComp b1 b2 ih1 ih2 => rcases h with h1 | h2; · have := ih1 h1; simp only [combBlockNodeCount]; exact ⟨by omega, by omega⟩
                           · have := ih2 h2; simp only [combBlockNodeCount]; exact ⟨by omega, by omega⟩
  | cFlipB b1 b2 ih1 ih2 => rcases h with h1 | h2; · have := ih1 h1; simp only [combBlockNodeCount]; exact ⟨by omega, by omega⟩
                            · have := ih2 h2; simp only [combBlockNodeCount]; exact ⟨by omega, by omega⟩
  | wDiagB b ih => have := ih h; simp only [combBlockNodeCount]; exact ⟨by omega, by omega⟩
  | churchIter k b ih => have := ih h; simp only [combBlockNodeCount]; exact ⟨by omega, by omega⟩
private theorem isCombEraIdProg_bounds {base : Nat} {p : CombH1Program} {eid : Nat} (h : IsCombEraIdProg base p eid) : base < eid ∧ eid < base + combProgNodeCount p := by
  induction p generalizing base with
  | baseI => cases h
  | baseKXI => subst h; simp only [combProgNodeCount]; exact ⟨by omega, by omega⟩
  | appBlock b p ihp => rcases h with h1 | h2; · have := isCombEraIdBlock_bounds h1; simp only [combProgNodeCount]; exact ⟨by omega, by omega⟩
                        · have := ihp h2; simp only [combProgNodeCount]; exact ⟨by omega, by omega⟩
  | appProg p1 p2 ih1 ih2 => rcases h with h1 | h2; · have := ih1 h1; simp only [combProgNodeCount]; exact ⟨by omega, by omega⟩
                             · have := ih2 h2; simp only [combProgNodeCount]; exact ⟨by omega, by omega⟩
  | sApp b1 b2 p ihp =>
    rcases h with h1 | h2 | h3
    · have := isCombEraIdBlock_bounds h1; simp only [combProgNodeCount]; exact ⟨by omega, by omega⟩
    · have := isCombEraIdBlock_bounds h2; simp only [combProgNodeCount]; exact ⟨by omega, by omega⟩
    · have := ihp h3; simp only [combProgNodeCount]; exact ⟨by omega, by omega⟩
  | cKApp p2 p1 ih2 ih1 =>
    rcases h with rfl | h2 | h1
    · simp only [combProgNodeCount]; exact ⟨by omega, by omega⟩
    · have := ih2 h2; simp only [combProgNodeCount]; exact ⟨by omega, by omega⟩
    · have := ih1 h1; simp only [combProgNodeCount]; exact ⟨by omega, by omega⟩
private def IsCombBlockGraph (net : OpNet) (base : Nat) (dst : PortEndpoint) : CombH1Block → Prop
  | .dupD => (∃ uL ∈ net.nodes, uL.id = base ∧ uL.tag = .posTag .lam) ∧ (∃ uA ∈ net.nodes, uA.id = base + 1 ∧ uA.tag = .negTag .app) ∧ (∃ uD ∈ net.nodes, uD.id = base + 2 ∧ uD.tag = .negTag .dupNeg ∧ uD.fanPt = PosRat.one) ∧ ⟨.node base .p0, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node base .p1, .node (base + 2) .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 2) .p1, .node (base + 1) .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 2) .p2, .node (base + 1) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 1) .p2, .node base .p2, PosHomeo.id⟩ ∈ net.wires
  | .idBlock => (∃ uL ∈ net.nodes, uL.id = base ∧ uL.tag = .posTag .lam) ∧ ⟨.node base .p0, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node base .p1, .node base .p2, PosHomeo.id⟩ ∈ net.wires
  | .kxiGuard => (⟨base, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 2, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 3, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 4, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 5, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 6, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ ⟨.node base .p0, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 3) .p0, .node (base + 2) .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 3) .p1, .node (base + 4) .p2, iterateHomeo genx 1⟩ ∈ net.wires ∧ ⟨.node (base + 4) .p0, .node (base + 3) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 4) .p1, .node (base + 5) .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node base .p1, .node (base + 2) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 2) .p2, .node (base + 1) .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 6) .p0, .node (base + 1) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 6) .p1, .node (base + 6) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 1) .p2, .node base .p2, PosHomeo.id⟩ ∈ net.wires ∧ NoAuxWires net (base + 5)
  | .cKGuard => (⟨base, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ HasCGraph net (base + 2) (.node (base + 1) .p0) ∧ HasKGraph net (base + 7) (.node (base + 1) .p1) ∧ (⟨base + 10, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ ⟨.node base .p2, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 1) .p2, .node base .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 10) .p0, .node base .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 10) .p1, .node (base + 10) .p2, PosHomeo.id⟩ ∈ net.wires
  | .sDupD => (⟨base, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ HasSGraph net (base + 2) (.node (base + 1) .p0) ∧ (⟨base + 9, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 10, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ ⟨.node base .p2, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 1) .p2, .node base .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 9) .p0, .node (base + 1) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 9) .p1, .node (base + 9) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 10) .p0, .node base .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 10) .p1, .node (base + 10) .p2, PosHomeo.id⟩ ∈ net.wires
  | .seq b1 b2 =>
    let a2 := base + 2 + combBlockNodeCount b1
    (⟨base, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨a2, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ ⟨.node base .p0, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node base .p1, .node a2 .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node a2 .p2, .node (base + 1) .p1, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 1) .p2, .node base .p2, PosHomeo.id⟩ ∈ net.wires ∧ IsCombBlockGraph net (base + 2) (.node (base + 1) .p0) b1 ∧ IsCombBlockGraph net (a2 + 1) (.node a2 .p0) b2
  | .bComp b1 b2 => (⟨base, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ HasBGraph net (base + 2) (.node (base + 1) .p0) ∧ ⟨.node base .p2, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 1) .p2, .node base .p0, PosHomeo.id⟩ ∈ net.wires ∧ IsCombBlockGraph net (base + 7) (.node (base + 1) .p1) b1 ∧ IsCombBlockGraph net (base + 7 + combBlockNodeCount b1) (.node base .p1) b2
  | .cFlipB b1 b2 => (⟨base, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 2, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ HasCGraph net (base + 3) (.node (base + 2) .p0) ∧ HasBGraph net (base + 8) (.node (base + 2) .p1) ∧ ⟨.node base .p2, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 1) .p2, .node base .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 2) .p2, .node (base + 1) .p0, PosHomeo.id⟩ ∈ net.wires ∧ IsCombBlockGraph net (base + 13) (.node (base + 1) .p1) b1 ∧ IsCombBlockGraph net (base + 13 + combBlockNodeCount b1) (.node base .p1) b2
  | .wDiagB b => (⟨base, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ HasWGraph net (base + 2) (.node (base + 1) .p0) ∧ HasBGraph net (base + 7) (.node (base + 1) .p1) ∧ ⟨.node base .p2, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 1) .p2, .node base .p0, PosHomeo.id⟩ ∈ net.wires ∧ IsCombBlockGraph net (base + 12) (.node base .p1) b
  | .churchIter k b => (⟨base, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 2, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (∀ j < k + 1, ∃ uA ∈ net.nodes, uA.id = base + 3 + j ∧ uA.tag = .negTag .app) ∧ (∀ j < k, ∃ uF ∈ net.nodes, uF.id = base + 4 + k + j ∧ uF.tag = .negTag .dupNeg ∧ uF.fanPt = PosRat.one) ∧ ⟨.node base .p2, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 1) .p0, .node base .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 2) .p0, .node (base + 1) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 3) .p2, .node (base + 2) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 2) .p1, .node (base + 3 + k) .p1, PosHomeo.id⟩ ∈ net.wires ∧ (∀ j < k, ⟨.node (base + 3 + j + 1) .p2, .node (base + 3 + j) .p1, PosHomeo.id⟩ ∈ net.wires) ∧ ⟨.node (base + 1) .p1, fanChainTarget (base + 4 + k) (base + 3) k, fanChainWeight k⟩ ∈ net.wires ∧ (∀ j < k, ⟨.node (base + 4 + k + j) .p1, .node (base + 3 + j) .p0, iterateHomeo genx 1⟩ ∈ net.wires) ∧ (∀ j < k, ⟨.node (base + 4 + k + j) .p2, fanChainTarget (base + 4 + k + j + 1) (base + 3 + j + 1) (k - 1 - j), fanChainWeight (k - 1 - j)⟩ ∈ net.wires) ∧ IsCombBlockGraph net (base + 4 + 2 * k) (.node base .p1) b
private def IsCombProgGraph (net : OpNet) (base : Nat) (dst : PortEndpoint) : CombH1Program → Prop
  | .baseI => (∃ uL ∈ net.nodes, uL.id = base ∧ uL.tag = .posTag .lam) ∧ ⟨.node base .p0, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node base .p1, .node base .p2, PosHomeo.id⟩ ∈ net.wires
  | .baseKXI => IsCombBlockGraph net base dst .kxiGuard
  | .appBlock b p => (⟨base, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ ⟨.node base .p2, dst, PosHomeo.id⟩ ∈ net.wires ∧ IsCombBlockGraph net (base + 1) (.node base .p0) b ∧ IsCombProgGraph net (base + 1 + combBlockNodeCount b) (.node base .p1) p
  | .appProg p1 p2 => (⟨base, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ ⟨.node base .p2, dst, PosHomeo.id⟩ ∈ net.wires ∧ IsCombProgGraph net (base + 1) (.node base .p0) p1 ∧ IsCombProgGraph net (base + 1 + combProgNodeCount p1) (.node base .p1) p2
  | .sApp b1 b2 p => (⟨base, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 2, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ HasSGraph net (base + 3) (.node (base + 2) .p0) ∧ ⟨.node base .p2, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 1) .p2, .node base .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 2) .p2, .node (base + 1) .p0, PosHomeo.id⟩ ∈ net.wires ∧ IsCombBlockGraph net (base + 10) (.node (base + 2) .p1) b1 ∧ IsCombBlockGraph net (base + 10 + combBlockNodeCount b1) (.node (base + 1) .p1) b2 ∧ IsCombProgGraph net (base + 10 + combBlockNodeCount b1 + combBlockNodeCount b2) (.node base .p1) p
  | .cKApp p2 p1 => (⟨base, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨base + 2, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ HasCGraph net (base + 3) (.node (base + 2) .p0) ∧ HasKGraph net (base + 8) (.node (base + 2) .p1) ∧ ⟨.node base .p2, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 1) .p2, .node base .p0, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (base + 2) .p2, .node (base + 1) .p0, PosHomeo.id⟩ ∈ net.wires ∧ IsCombProgGraph net (base + 11) (.node (base + 1) .p1) p2 ∧ IsCombProgGraph net (base + 11 + combProgNodeCount p2) (.node base .p1) p1
private theorem combBlockNodeCount_pos (b : CombH1Block) : 1 ≤ combBlockNodeCount b := by cases b <;> dsimp only [combBlockNodeCount] <;> omega
private theorem combProgNodeCount_pos (p : CombH1Program) : 1 ≤ combProgNodeCount p := by cases p <;> dsimp only [combProgNodeCount] <;> omega
private theorem subPres_nd {net net' : OpNet} {b len a l : Nat} (hNd : ∀ nd ∈ net.nodes, b ≤ nd.id → nd.id < b + len → nd ∈ net'.nodes) (h1 : b ≤ a) (h2 : a + l ≤ b + len) : ∀ nd ∈ net.nodes, a ≤ nd.id → nd.id < a + l → nd ∈ net'.nodes := fun nd h ha hb => hNd nd h (Nat.le_trans h1 ha) (Nat.lt_of_lt_of_le hb h2)
private theorem subPres_w {net net' : OpNet} {b len a l dId : Nat} {dst : PortEndpoint} {dSl : PortSlot} (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → b ≤ id → id < b + len → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → b ≤ id2 → id2 < b + len → e ∈ net'.wires)) (h1 : b ≤ a) (h2 : a + l ≤ b + len) (hd1 : b ≤ dId) (hd2 : dId < b + len) : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → a ≤ id → id < a + l → (e.dst = .node dId dSl → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → a ≤ id2 → id2 < a + l → e ∈ net'.wires) := fun e h id sl hs ha hb => ⟨fun hd => (hW e h id sl hs (Nat.le_trans h1 ha) (Nat.lt_of_lt_of_le hb h2)).2 dId dSl hd hd1 hd2, fun id2 sl2 hd hc hd' => (hW e h id sl hs (Nat.le_trans h1 ha) (Nat.lt_of_lt_of_le hb h2)).2 id2 sl2 hd (Nat.le_trans h1 hc) (Nat.lt_of_lt_of_le hd' h2)⟩
private theorem subPres_no {net net' : OpNet} {b len a l : Nat} (hNo : ∀ eid, b ≤ eid → eid < b + len → NoAuxWires net eid → NoAuxWires net' eid) (h1 : b ≤ a) (h2 : a + l ≤ b + len) : ∀ eid, a ≤ eid → eid < a + l → NoAuxWires net eid → NoAuxWires net' eid := fun eid ha hb => hNo eid (Nat.le_trans h1 ha) (Nat.lt_of_lt_of_le hb h2)
private theorem isCombBlockGraph_preserve {net net' : OpNet} {base : Nat} {dst : PortEndpoint} {b : CombH1Block} (hG : IsCombBlockGraph net base dst b) (hNd : ∀ nd ∈ net.nodes, base ≤ nd.id → nd.id < base + combBlockNodeCount b → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → base ≤ id → id < base + combBlockNodeCount b → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → base ≤ id2 → id2 < base + combBlockNodeCount b → e ∈ net'.wires)) (hNo : ∀ eid, base ≤ eid → eid < base + combBlockNodeCount b → NoAuxWires net eid → NoAuxWires net' eid) : IsCombBlockGraph net' base dst b := by
  induction b generalizing base dst with
  | dupD =>
    rcases hG with ⟨⟨uL, huL, h1, h2⟩, ⟨uA, huA, h3, h4⟩, ⟨uD, huD, h5, h6, h7⟩, w0, w1, w2, w3, w4⟩
    exact ⟨⟨uL, hNd uL huL (h1 ▸ Nat.le_refl base) (h1 ▸ Nat.lt_add_of_pos_right (by decide)), h1, h2⟩, ⟨uA, hNd uA huA (h3 ▸ Nat.le_add_right base 1) (h3 ▸ Nat.add_lt_add_left (by decide) base), h3, h4⟩, ⟨uD, hNd uD huD (h5 ▸ Nat.le_add_right base 2) (h5 ▸ Nat.add_lt_add_left (by decide) base), h5, h6, h7⟩,
           opW0D hW w0, opW0K hW w1, opWKK hW w2, opWKK hW w3, opWK0 hW w4⟩
  | idBlock =>
    rcases hG with ⟨⟨uL, huL, h1, h2⟩, w0, w1⟩
    exact ⟨⟨uL, hNd uL huL (h1 ▸ Nat.le_refl base) (h1 ▸ Nat.lt_add_of_pos_right (by decide)), h1, h2⟩,
           opW0D hW w0, opW00 hW w1⟩
  | kxiGuard =>
    rcases hG with ⟨n0, n1, n2, n3, n4, n5, n6, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, hno⟩
    exact ⟨opNd0 hNd n0, opNdK hNd n1, opNdK hNd n2, opNdK hNd n3, opNdK hNd n4, opNdK hNd n5, opNdK hNd n6, opW0D hW w0, opWKK hW w1, opWKK hW w2, opWKK hW w3, opWKK hW w4, opW0K hW w5, opWKK hW w6, opWKK hW w7, opWKK hW w8, opWK0 hW w9,
           hNo (base + 5) (Nat.le_add_right base 5) (Nat.add_lt_add_left (by decide) base) hno⟩
  | cKGuard =>
    rcases hG with ⟨n0, n1, hCG, hKG, n10, w0, w1, w2, w3⟩; have hL : combBlockNodeCount .cKGuard = 11 := rfl
    exact ⟨opNd0 hNd n0, opNdK hNd n1, hasCGraph_preserve hCG (subPres_nd hNd (Nat.le_add_right base 2) (by omega)) (subPres_w hW (Nat.le_add_right base 2) (by omega) (Nat.le_add_right base 1) (by omega)), hasKGraph_preserve hKG (subPres_nd hNd (Nat.le_add_right base 7) (by omega)) (subPres_w hW (Nat.le_add_right base 7) (by omega) (Nat.le_add_right base 1) (by omega)) (hNo (base + 9) (Nat.le_add_right base 9) (by omega)),
           opNdK hNd n10, opW0D hW w0, opWK0 hW w1, opWK0 hW w2, opWKK hW w3⟩
  | sDupD =>
    rcases hG with ⟨n0, n1, hSG, n9, n10, w0, w1, w2, w3, w4, w5⟩; have hL : combBlockNodeCount .sDupD = 11 := rfl
    exact ⟨opNd0 hNd n0, opNdK hNd n1, hasSGraph_preserve hSG (subPres_nd hNd (Nat.le_add_right base 2) (by omega)) (subPres_w hW (Nat.le_add_right base 2) (by omega) (Nat.le_add_right base 1) (by omega)),
           opNdK hNd n9, opNdK hNd n10, opW0D hW w0, opWK0 hW w1, opWKK hW w2, opWKK hW w3, opWK0 hW w4, opWKK hW w5⟩
  | seq b1 b2 ih1 ih2 =>
    rcases hG with ⟨n0, n1, n2, w0, w1, w2, w3, hG1, hG2⟩; have hL : combBlockNodeCount (.seq b1 b2) = 3 + combBlockNodeCount b1 + combBlockNodeCount b2 := rfl; have ha2 : base ≤ base + 2 + combBlockNodeCount b1 ∧ base + 2 + combBlockNodeCount b1 < base + combBlockNodeCount (.seq b1 b2) := ⟨by omega, by omega⟩
    exact ⟨opNd0 hNd n0 (by omega), opNdK hNd n1 (by omega), hNd _ n2 ha2.1 ha2.2, opW0D hW w0 (by omega), (hW _ w1 base .p1 rfl (Nat.le_refl base) (by omega)).2 _ .p1 rfl ha2.1 ha2.2, (hW _ w2 _ .p2 rfl ha2.1 ha2.2).2 (base + 1) .p1 rfl (Nat.le_add_right base 1) (by omega), opWK0 hW w3 (by omega) (by omega), ih1 hG1 (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 1) (by omega)) (subPres_no hNo (by omega) (by omega)),
           ih2 hG2 (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) ha2.1 ha2.2) (subPres_no hNo (by omega) (by omega))⟩
  | bComp b1 b2 ih1 ih2 =>
    rcases hG with ⟨n0, n1, hBG, w0, w1, hG1, hG2⟩; have hL : combBlockNodeCount (.bComp b1 b2) = 7 + combBlockNodeCount b1 + combBlockNodeCount b2 := rfl
    exact ⟨opNd0 hNd n0 (by omega), opNdK hNd n1 (by omega), hasBGraph_preserve hBG (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 1) (by omega)), opW0D hW w0 (by omega), opWK0 hW w1 (by omega) (by omega), ih1 hG1 (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 1) (by omega)) (subPres_no hNo (by omega) (by omega)),
           ih2 hG2 (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_refl base) (by omega)) (subPres_no hNo (by omega) (by omega))⟩
  | cFlipB b1 b2 ih1 ih2 =>
    rcases hG with ⟨n0, n1, n2, hCG, hBG, w0, w1, w2, hG1, hG2⟩; have hL : combBlockNodeCount (.cFlipB b1 b2) = 13 + combBlockNodeCount b1 + combBlockNodeCount b2 := rfl
    exact ⟨opNd0 hNd n0 (by omega), opNdK hNd n1 (by omega), opNdK hNd n2 (by omega), hasCGraph_preserve hCG (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 2) (by omega)), hasBGraph_preserve hBG (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 2) (by omega)), opW0D hW w0 (by omega), opWK0 hW w1 (by omega) (by omega), opWKK hW w2 (by omega) (by omega), ih1 hG1 (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 1) (by omega)) (subPres_no hNo (by omega) (by omega)),
           ih2 hG2 (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_refl base) (by omega)) (subPres_no hNo (by omega) (by omega))⟩
  | wDiagB b ih =>
    rcases hG with ⟨n0, n1, hWG, hBG, w0, w1, hGb⟩; have hL : combBlockNodeCount (.wDiagB b) = 12 + combBlockNodeCount b := rfl
    exact ⟨opNd0 hNd n0 (by omega), opNdK hNd n1 (by omega), hasWGraph_preserve hWG (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 1) (by omega)), hasBGraph_preserve hBG (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 1) (by omega)), opW0D hW w0 (by omega), opWK0 hW w1 (by omega) (by omega),
           ih hGb (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_refl base) (by omega)) (subPres_no hNo (by omega) (by omega))⟩
  | churchIter k b ih =>
    rcases hG with ⟨n0, n1, n2, hApps, hFans, w0, w1, w2, w3, w4, hCh, wFF, hF1, hF2, hGb⟩; have hL : combBlockNodeCount (.churchIter k b) = 4 + 2 * k + combBlockNodeCount b := rfl
    exact ⟨opNd0 hNd n0 (by omega), opNdK hNd n1 (by omega), opNdK hNd n2 (by omega), fun j hj => by obtain ⟨u, hu, hid, ht⟩ := hApps j hj; exact ⟨u, hNd u hu (by omega) (by omega), hid, ht⟩, fun j hj => by obtain ⟨u, hu, hid, ht, hfp⟩ := hFans j hj; exact ⟨u, hNd u hu (by omega) (by omega), hid, ht, hfp⟩, opW0D hW w0 (by omega), opWK0 hW w1 (by omega) (by omega), opWKK hW w2 (by omega) (by omega), opWKK hW w3 (by omega) (by omega), (hW _ w4 (base + 2) .p1 rfl (Nat.le_add_right base 2) (by omega)).2 (base + 3 + k) .p1 rfl (by omega) (by omega), fun j hj => (hW _ (hCh j hj) (base + 3 + j + 1) .p2 rfl (by omega) (by omega)).2 (base + 3 + j) .p1 rfl (by omega) (by omega),
           by cases k with
              | zero => exact opWKK hW wFF (by omega) (by omega)
              | succ k' => exact (hW _ wFF (base + 1) .p1 rfl (Nat.le_add_right base 1) (by omega)).2 (base + 4 + (k' + 1)) .p0 rfl (by omega) (by omega), fun j hj => (hW _ (hF1 j hj) (base + 4 + k + j) .p1 rfl (by omega) (by omega)).2 (base + 3 + j) .p0 rfl (by omega) (by omega),
           fun j hj => by
             have hw := hF2 j hj
             cases hm : k - 1 - j with
             | zero => rw [hm] at hw; exact (hW _ hw (base + 4 + k + j) .p2 rfl (by omega) (by omega)).2 (base + 3 + j + 1) .p0 rfl (by omega) (by omega)
             | succ r => rw [hm] at hw; exact (hW _ hw (base + 4 + k + j) .p2 rfl (by omega) (by omega)).2 (base + 4 + k + j + 1) .p0 rfl (by omega) (by omega),
           ih hGb (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_refl base) (by omega)) (subPres_no hNo (by omega) (by omega))⟩
private theorem isCombProgGraph_preserve {net net' : OpNet} {base : Nat} {dst : PortEndpoint} {p : CombH1Program} (hG : IsCombProgGraph net base dst p) (hNd : ∀ nd ∈ net.nodes, base ≤ nd.id → nd.id < base + combProgNodeCount p → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, ∀ id sl, e.src = .node id sl → base ≤ id → id < base + combProgNodeCount p → (e.dst = dst → e ∈ net'.wires) ∧ (∀ id2 sl2, e.dst = .node id2 sl2 → base ≤ id2 → id2 < base + combProgNodeCount p → e ∈ net'.wires)) (hNo : ∀ eid, base ≤ eid → eid < base + combProgNodeCount p → NoAuxWires net eid → NoAuxWires net' eid) : IsCombProgGraph net' base dst p := by
  induction p generalizing base dst with
  | baseI => exact isCombBlockGraph_preserve (b := .idBlock) hG hNd hW hNo
  | baseKXI => exact isCombBlockGraph_preserve (b := .kxiGuard) hG hNd hW hNo
  | appBlock b p ihp =>
    rcases hG with ⟨n0, w0, hGb, hGp⟩; have hL : combProgNodeCount (.appBlock b p) = 1 + combBlockNodeCount b + combProgNodeCount p := rfl
    exact ⟨opNd0 hNd n0 (by omega), opW0D hW w0 (by omega), isCombBlockGraph_preserve hGb (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_refl base) (by omega)) (subPres_no hNo (by omega) (by omega)),
           ihp hGp (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_refl base) (by omega)) (subPres_no hNo (by omega) (by omega))⟩
  | appProg p1 p2 ih1 ih2 =>
    rcases hG with ⟨n0, w0, hG1, hG2⟩; have hL : combProgNodeCount (.appProg p1 p2) = 1 + combProgNodeCount p1 + combProgNodeCount p2 := rfl
    exact ⟨opNd0 hNd n0 (by omega), opW0D hW w0 (by omega), ih1 hG1 (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_refl base) (by omega)) (subPres_no hNo (by omega) (by omega)),
           ih2 hG2 (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_refl base) (by omega)) (subPres_no hNo (by omega) (by omega))⟩
  | sApp b1 b2 p ihp =>
    rcases hG with ⟨n0, n1, n2, hSG, w0, w1, w2, hG1, hG2, hGp⟩; have hL : combProgNodeCount (.sApp b1 b2 p) = 10 + combBlockNodeCount b1 + combBlockNodeCount b2 + combProgNodeCount p := rfl
    exact ⟨opNd0 hNd n0 (by omega), opNdK hNd n1 (by omega), opNdK hNd n2 (by omega), hasSGraph_preserve hSG (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 2) (by omega)), opW0D hW w0 (by omega), opWK0 hW w1 (by omega) (by omega), opWKK hW w2 (by omega) (by omega), isCombBlockGraph_preserve hG1 (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 2) (by omega)) (subPres_no hNo (by omega) (by omega)), isCombBlockGraph_preserve hG2 (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 1) (by omega)) (subPres_no hNo (by omega) (by omega)),
           ihp hGp (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_refl base) (by omega)) (subPres_no hNo (by omega) (by omega))⟩
  | cKApp p2 p1 ih2 ih1 =>
    rcases hG with ⟨n0, n1, n2, hCG, hKG, w0, w1, w2, hG2, hG1⟩; have hL : combProgNodeCount (.cKApp p2 p1) = 11 + combProgNodeCount p2 + combProgNodeCount p1 := rfl
    exact ⟨opNd0 hNd n0 (by omega), opNdK hNd n1 (by omega), opNdK hNd n2 (by omega), hasCGraph_preserve hCG (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 2) (by omega)), hasKGraph_preserve hKG (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 2) (by omega)) (hNo (base + 10) (Nat.le_add_right base 10) (by omega)), opW0D hW w0 (by omega), opWK0 hW w1 (by omega) (by omega), opWKK hW w2 (by omega) (by omega), ih2 hG2 (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_add_right base 1) (by omega)) (subPres_no hNo (by omega) (by omega)),
           ih1 hG1 (subPres_nd hNd (by omega) (by omega)) (subPres_w hW (by omega) (by omega) (Nat.le_refl base) (by omega)) (subPres_no hNo (by omega) (by omega))⟩
private structure CompiledSpec (t : UTLC) (st : OpCompileState) (plug : Nat → PortEndpoint) (nCnt oCnt : Nat) (eraId : Nat → Nat → Prop) (G : OpNet → Nat → PortEndpoint → Prop) : Prop where
  res_plug : (compileOpRec t st).1 = .port (plug st.nextId)
  res_env  : (compileOpRec t st).2.1 = []
  res_nid  : (compileOpRec t st).2.2.nextId = st.nextId + nCnt
  res_orig : (compileOpRec t st).2.2.nextOrigin = st.nextOrigin + oCnt
  nds_in   : ∀ nd ∈ st.nodes, nd ∈ (compileOpRec t st).2.2.nodes
  ws_in    : ∀ e ∈ st.wires, e ∈ (compileOpRec t st).2.2.wires
  nds_out  : ∀ nd ∈ (compileOpRec t st).2.2.nodes, nd ∈ st.nodes ∨ (st.nextId ≤ nd.id ∧ nd.id < st.nextId + nCnt)
  ws_out   : ∀ e ∈ (compileOpRec t st).2.2.wires, e ∈ st.wires ∨ (∃ id sl, e.src = .node id sl ∧ st.nextId ≤ id ∧ id < st.nextId + nCnt) ∧ (∃ id sl, e.dst = .node id sl ∧ st.nextId ≤ id ∧ id < st.nextId + nCnt)
  era_ok   : ∀ eid, eraId st.nextId eid → ∀ e ∈ (compileOpRec t st).2.2.wires, e ∈ st.wires ∨ (e.src ≠ .node eid .p1 ∧ e.dst ≠ .node eid .p1 ∧ e.src ≠ .node eid .p2 ∧ e.dst ≠ .node eid .p2)
  mk_graph : ∀ (net : OpNet) (dst : PortEndpoint), (∀ nd ∈ (compileOpRec t st).2.2.nodes, nd ∈ net.nodes) → (∀ e ∈ (compileOpRec t st).2.2.wires, e ∈ net.wires) → (∀ eid, eraId st.nextId eid → NoAuxWires net eid) → ⟨plug st.nextId, dst, PosHomeo.id⟩ ∈ net.wires → G net st.nextId dst
private theorem compiledSpec_app {t1 t2 : UTLC} (st : OpCompileState) {p1 p2 : Nat → PortEndpoint} {n1 o1 n2 o2 : Nat} {e1 e2 : Nat → Nat → Prop} {G1 G2 : OpNet → Nat → PortEndpoint → Prop} (hp1 : ∃ sl, p1 (st.nextId + 1) = .node (st.nextId + 1) sl) (hp2 : ∃ sl, p2 (st.nextId + 1 + n1) = .node (st.nextId + 1 + n1) sl) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2) (he1 : ∀ eid, e1 (st.nextId + 1) eid → st.nextId + 1 < eid ∧ eid < st.nextId + 1 + n1) (he2 : ∀ eid, e2 (st.nextId + 1 + n1) eid → st.nextId + 1 + n1 < eid ∧ eid < st.nextId + 1 + n1 + n2) (h1 : CompiledSpec t1 (st.addNode (.negTag .app) 0).1 p1 n1 o1 e1 G1) (h2 : CompiledSpec t2 (compileOpRec t1 (st.addNode (.negTag .app) 0).1).2.2 p2 n2 o2 e2 G2) : CompiledSpec (.app t1 t2) st (fun b => .node b .p2) (1 + n1 + n2) (o1 + o2) (fun b eid => e1 (b + 1) eid ∨ e2 (b + 1 + n1) eid) (fun net b dst => (⟨b, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ ⟨.node b .p2, dst, PosHomeo.id⟩ ∈ net.wires ∧ G1 net (b + 1) (.node b .p0) ∧ G2 net (b + 1 + n1) (.node b .p1)) := by
  let c := st.nextId; let o := st.nextOrigin; let st1 := (st.addNode (.negTag .app) 0).1; let st2 := (compileOpRec t1 st1).2.2; let st3 := (compileOpRec t2 st2).2.2; have h1nid : st1.nextId = c + 1 := rfl; have h1orig : st1.nextOrigin = o := rfl; have h2nid : st2.nextId = c + 1 + n1 := (by dsimp only [st2]; rw [h1.res_nid, h1nid]); have h2orig : st2.nextOrigin = o + o1 := (by dsimp only [st2]; rw [h1.res_orig, h1orig]); let stF := (st3.addWire (p1 (c + 1)) (.node c .p0) PosHomeo.id).addWire (p2 (c + 1 + n1)) (.node c .p1) PosHomeo.id; have hComp : compileOpRec (.app t1 t2) st = (.port (.node c .p2), [], stF) := by simp only [compileOpRec]; change (let r1 := compileOpRec t1 st1; _) = _; rw [h1.res_plug, h1.res_env, h1nid]; dsimp only; change (let r2 := compileOpRec t2 st2; _) = _; rw [h2.res_plug, h2.res_env, h2nid]; rfl
  refine ⟨by rw [hComp], by rw [hComp], by rw [hComp]; simp only [stF, OpCompileState.addWire]; rw [h2.res_nid, h2nid]; omega, by rw [hComp]; simp only [stF, OpCompileState.addWire]; rw [h2.res_orig, h2orig]; omega, fun nd hnd => by rw [hComp]; exact h2.nds_in nd (h1.nds_in nd (List.mem_cons_of_mem _ hnd)), fun e he => by rw [hComp]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h2.ws_in e (h1.ws_in e he))),
          fun nd hnd => by
            rw [hComp] at hnd; rcases h2.nds_out nd hnd with h2' | ⟨ha, hb⟩
            · rcases h1.nds_out nd h2' with h1' | ⟨ha, hb⟩
              · rcases List.mem_cons.mp h1' with rfl | h0
                · exact Or.inr ⟨Nat.le_refl _, by dsimp only; omega⟩
                · exact Or.inl h0
              · rw [h1nid] at ha hb; exact Or.inr ⟨by omega, by omega⟩
            · rw [h2nid] at ha hb; exact Or.inr ⟨by omega, by omega⟩,
          fun e he => by
            rw [hComp] at he; simp only [stF, OpCompileState.addWire, List.mem_cons] at he; rcases he with rfl | rfl | h3
            · obtain ⟨sl2, hsl2⟩ := hp2; exact Or.inr ⟨⟨c + 1 + n1, sl2, hsl2, by omega, by omega⟩, ⟨c, .p1, rfl, Nat.le_refl _, by omega⟩⟩
            · obtain ⟨sl1, hsl1⟩ := hp1; exact Or.inr ⟨⟨c + 1, sl1, hsl1, by omega, by omega⟩, ⟨c, .p0, rfl, Nat.le_refl _, by omega⟩⟩
            · rcases h2.ws_out e h3 with h2' | ⟨⟨i1, s1, hs1, ha, hb⟩, ⟨i2, s2, hd2, hc, hd⟩⟩
              · rcases h1.ws_out e h2' with h1' | ⟨⟨i1, s1, hs1, ha, hb⟩, ⟨i2, s2, hd2, hc, hd⟩⟩
                · exact Or.inl h1'
                · rw [h1nid] at ha hb hc hd; exact Or.inr ⟨⟨i1, s1, hs1, by omega, by omega⟩, ⟨i2, s2, hd2, by omega, by omega⟩⟩
              · rw [h2nid] at ha hb hc hd; exact Or.inr ⟨⟨i1, s1, hs1, by omega, by omega⟩, ⟨i2, s2, hd2, by omega, by omega⟩⟩,
          fun eid heid e he => by
            rw [hComp] at he; simp only [stF, OpCompileState.addWire, List.mem_cons] at he
            have hneOut : eid ≠ c ∧ eid ≠ c + 1 ∧ eid ≠ c + 1 + n1 := by
              rcases heid with h | h
              · have := he1 eid h; exact ⟨by omega, by omega, by omega⟩
              · have := he2 eid h; exact ⟨by omega, by omega, by omega⟩
            rcases he with rfl | rfl | h3
            · obtain ⟨sl2, hsl2⟩ := hp2; rw [hsl2]; exact Or.inr ⟨endpoint_ne_of_id_ne hneOut.2.2.symm, endpoint_ne_of_id_ne hneOut.1.symm, endpoint_ne_of_id_ne hneOut.2.2.symm, endpoint_ne_of_id_ne hneOut.1.symm⟩
            · obtain ⟨sl1, hsl1⟩ := hp1; rw [hsl1]; exact Or.inr ⟨endpoint_ne_of_id_ne hneOut.2.1.symm, endpoint_ne_of_id_ne hneOut.1.symm, endpoint_ne_of_id_ne hneOut.2.1.symm, endpoint_ne_of_id_ne hneOut.1.symm⟩
            · rcases heid with h | h
              · have pb := he1 eid h; rcases h2.ws_out e h3 with h2' | ⟨⟨i1, s1, hs1, hi1, _⟩, ⟨i2, s2, hd2, hi2, _⟩⟩
                · exact h1.era_ok eid (by rw [h1nid]; exact h) e h2'
                · rw [h2nid] at hi1 hi2; rw [hs1, hd2]; exact Or.inr ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩
              · have pb := he2 eid h; rcases h2.era_ok eid (by rw [h2nid]; exact h) e h3 with h2' | hok
                · rcases h1.ws_out e h2' with h1' | ⟨⟨i1, s1, hs1, _, hi1⟩, ⟨i2, s2, hd2, _, hi2⟩⟩
                  · exact Or.inl h1'
                  · rw [h1nid] at hi1 hi2; rw [hs1, hd2]; exact Or.inr ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩
                · exact Or.inr hok,
          fun net dst hN hW hNoAux hPlug => by
            rw [hComp] at hN hW; have hN2 : ∀ nd ∈ st2.nodes, nd ∈ net.nodes := fun nd h => hN nd (h2.nds_in nd h)
            have hW3 : ∀ e ∈ st3.wires, e ∈ net.wires := fun e h => hW e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
            have hW2 : ∀ e ∈ st2.wires, e ∈ net.wires := fun e h => hW3 e (h2.ws_in e h)
            refine ⟨hN2 _ (h1.nds_in _ (List.mem_cons_self ..)), hPlug, ?_, ?_⟩
            · have g1 := h1.mk_graph net (.node c .p0) hN2 hW2
                (fun eid heid => hNoAux eid (Or.inl (by rw [← h1nid]; exact heid)))
                (by rw [h1nid]; exact hW _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
              rwa [h1nid] at g1
            · have g2 := h2.mk_graph net (.node c .p1) hN hW3
                (fun eid heid => hNoAux eid (Or.inr (by rw [← h2nid]; exact heid)))
                (by rw [h2nid]; exact hW _ (List.mem_cons_self ..))
              rwa [h2nid] at g2⟩
private theorem compiledSpec_cast {t : UTLC} {st : OpCompileState} {plug plug' : Nat → PortEndpoint} {nCnt nCnt' oCnt oCnt' : Nat} {eraId eraId' : Nat → Nat → Prop} {G G' : OpNet → Nat → PortEndpoint → Prop} (h : CompiledSpec t st plug nCnt oCnt eraId G) (hp : plug st.nextId = plug' st.nextId) (hn : nCnt = nCnt') (ho : oCnt = oCnt') (he : ∀ eid, eraId st.nextId eid ↔ eraId' st.nextId eid) (hg : ∀ net dst, G net st.nextId dst → G' net st.nextId dst) : CompiledSpec t st plug' nCnt' oCnt' eraId' G' := ⟨hp ▸ h.res_plug, h.res_env, hn ▸ h.res_nid, ho ▸ h.res_orig, h.nds_in, h.ws_in, hn ▸ h.nds_out, hn ▸ h.ws_out, fun eid h' => h.era_ok eid ((he eid).mpr h'), fun net dst hN hW hNo hPl => hg net dst (h.mk_graph net dst hN hW (fun eid he' => hNo eid ((he eid).mp he')) (hp.symm ▸ hPl))⟩
private theorem ep_ne_of_id_or_slot {a b : Nat} {s1 s2 : PortSlot} (h : a ≠ b ∨ s1 ≠ s2) : PortEndpoint.node a s1 ≠ .node b s2 := fun hc => by injection hc with h1 h2; rcases h with h | h; exact h h1; exact h h2
private theorem mem_c0 {α : Type} {a : α} {l : List α} : a ∈ a :: l := List.mem_cons_self ..
private theorem mem_c1 {α : Type} {a b : α} {l : List α} : a ∈ b :: a :: l := List.mem_cons_of_mem _ mem_c0
private theorem mem_c2 {α : Type} {a b c : α} {l : List α} : a ∈ b :: c :: a :: l := List.mem_cons_of_mem _ mem_c1
private theorem mem_c3 {α : Type} {a b c d : α} {l : List α} : a ∈ b :: c :: d :: a :: l := List.mem_cons_of_mem _ mem_c2
private theorem mem_c4 {α : Type} {a b c d e : α} {l : List α} : a ∈ b :: c :: d :: e :: a :: l := List.mem_cons_of_mem _ mem_c3
private theorem mem_c5 {α : Type} {a b c d e f : α} {l : List α} : a ∈ b :: c :: d :: e :: f :: a :: l := List.mem_cons_of_mem _ mem_c4
private theorem mem_c6 {α : Type} {a b c d e f g : α} {l : List α} : a ∈ b :: c :: d :: e :: f :: g :: a :: l := List.mem_cons_of_mem _ mem_c5
private theorem mem_c7 {α : Type} {a b c d e f g h : α} {l : List α} : a ∈ b :: c :: d :: e :: f :: g :: h :: a :: l := List.mem_cons_of_mem _ mem_c6
private theorem mem_c8 {α : Type} {a b c d e f g h i : α} {l : List α} : a ∈ b :: c :: d :: e :: f :: g :: h :: i :: a :: l := List.mem_cons_of_mem _ mem_c7
private theorem mem_c9 {α : Type} {a b c d e f g h i j : α} {l : List α} : a ∈ b :: c :: d :: e :: f :: g :: h :: i :: j :: a :: l := List.mem_cons_of_mem _ mem_c8
private theorem compiledSpec_utIdI (st : OpCompileState) : CompiledSpec utIdI st (fun c => .node c .p0) 1 0 (fun _ _ => False) (fun net c dst => (⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ ⟨.node c .p0, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node c .p1, .node c .p2, PosHomeo.id⟩ ∈ net.wires) := by
  have hC : compileOpRec utIdI st = (.port (.node st.nextId .p0), [], ⟨⟨st.nextId, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: st.nodes,
       ⟨.node st.nextId .p1, .node st.nextId .p2, PosHomeo.id⟩ :: st.wires, st.nextId + 1, st.nextOrigin⟩) := by
    simp [utIdI, compileOpRec, OpCompileState.addNode, OpCompileState.addWire, wireVarUsesOp, iterateHomeo]
  refine ⟨by rw [hC], by rw [hC], by rw [hC], by rw [hC]; rfl, fun _ h => by rw [hC]; exact List.mem_cons_of_mem _ h, fun _ h => by rw [hC]; exact List.mem_cons_of_mem _ h, fun nd h => by rw [hC] at h; rcases List.mem_cons.mp h with rfl | h'; exact Or.inr ⟨Nat.le_refl _, by dsimp; omega⟩; exact Or.inl h', fun e h => by rw [hC] at h; rcases List.mem_cons.mp h with rfl | h'; exact Or.inr ⟨⟨st.nextId, .p1, rfl, Nat.le_refl _, by omega⟩, ⟨st.nextId, .p2, rfl, Nat.le_refl _, by omega⟩⟩; exact Or.inl h', fun _ h => False.elim h,
          fun net dst hN hW _ hPl => by rw [hC] at hN hW; exact ⟨hN _ (List.mem_cons_self ..), hPl, hW _ (List.mem_cons_self ..)⟩⟩
private theorem compiledSpec_utDiagD (st : OpCompileState) (hOrig : 1 ≤ st.nextOrigin) : CompiledSpec utDiagD st (fun c => .node c .p0) 3 1 (fun _ _ => False) (fun net c dst => IsCombBlockGraph net c dst .dupD) := by
  have hoNe : ¬ st.nextOrigin = 0 := (by omega); have hmax : max st.nextOrigin (st.nextOrigin + 1) = st.nextOrigin + 1 := Nat.max_eq_right (Nat.le_succ _)
  have hC : compileOpRec utDiagD st = (.port (.node st.nextId .p0), [], ⟨⟨st.nextId + 2, .negTag .dupNeg, st.nextOrigin, PosHomeo.id, 0, []⟩ :: ⟨st.nextId + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨st.nextId, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: st.nodes, ⟨.node (st.nextId + 2) .p2, .node (st.nextId + 1) .p1, PosHomeo.id⟩ :: ⟨.node (st.nextId + 2) .p1, .node (st.nextId + 1) .p0, PosHomeo.id⟩ :: ⟨.node st.nextId .p1, .node (st.nextId + 2) .p0, PosHomeo.id⟩ :: ⟨.node (st.nextId + 1) .p2, .node st.nextId .p2, PosHomeo.id⟩ :: st.wires,
       st.nextId + 3, st.nextOrigin + 1⟩) := by
    simp [utDiagD, compileOpRec, OpCompileState.addNode, OpCompileState.addWire, wireVarUsesOp, iterateHomeo, hoNe, hmax, Nat.add_assoc]
  refine ⟨by rw [hC], by rw [hC], by rw [hC], by rw [hC], fun _ h => by rw [hC]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)), fun _ h => by rw [hC]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))), fun nd h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, fun e h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩, fun _ h => False.elim h,
          fun net dst hN hW _ hPl => by
            rw [hC] at hN hW
            exact ⟨⟨⟨st.nextId, .posTag .lam, 0, PosHomeo.id, 0, []⟩, hN _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), rfl, rfl⟩, ⟨⟨st.nextId + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩, hN _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rfl, rfl⟩, ⟨⟨st.nextId + 2, .negTag .dupNeg, st.nextOrigin, PosHomeo.id, 0, []⟩, hN _ (List.mem_cons_self ..), rfl, rfl, rfl⟩, hPl, hW _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), hW _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hW _ (List.mem_cons_self ..), hW _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))⟩⟩
private theorem compiledSpec_utLamKXI (st : OpCompileState) : CompiledSpec utLamKXI st (fun c => .node c .p0) 7 0 (fun c eid => eid = c + 5) (fun net c dst => IsCombBlockGraph net c dst .kxiGuard) := by
  have hC : compileOpRec utLamKXI st = (.port (.node st.nextId .p0), [], ⟨⟨st.nextId + 6, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨st.nextId + 5, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: ⟨st.nextId + 4, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨st.nextId + 3, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨st.nextId + 2, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨st.nextId + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨st.nextId, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: st.nodes, ⟨.node st.nextId .p1, .node (st.nextId + 2) .p1, PosHomeo.id⟩ :: ⟨.node (st.nextId + 1) .p2, .node st.nextId .p2, PosHomeo.id⟩ :: ⟨.node (st.nextId + 6) .p0, .node (st.nextId + 1) .p1, PosHomeo.id⟩ :: ⟨.node (st.nextId + 2) .p2, .node (st.nextId + 1) .p0, PosHomeo.id⟩ :: ⟨.node (st.nextId + 6) .p1, .node (st.nextId + 6) .p2, PosHomeo.id⟩ :: ⟨.node (st.nextId + 3) .p0, .node (st.nextId + 2) .p0, PosHomeo.id⟩ :: ⟨.node (st.nextId + 3) .p1, .node (st.nextId + 4) .p2, iterateHomeo genx 1⟩ :: ⟨.node (st.nextId + 4) .p0, .node (st.nextId + 3) .p2, PosHomeo.id⟩ :: ⟨.node (st.nextId + 4) .p1, .node (st.nextId + 5) .p0, PosHomeo.id⟩ :: st.wires,
       st.nextId + 7, st.nextOrigin⟩) := by
    simp [utLamKXI, compileOpRec, OpCompileState.addNode, OpCompileState.addWire, wireVarUsesOp, iterateHomeo, Nat.add_assoc]
  refine ⟨by rw [hC], by rw [hC], by rw [hC], by rw [hC]; rfl, fun _ h => by rw [hC]; simp only [List.mem_cons]; repeat (first | exact Or.inr h | right), fun _ h => by rw [hC]; simp only [List.mem_cons]; repeat (first | exact Or.inr h | right), fun nd h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, fun e h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩,
          fun eid heid e h => by
            subst heid; rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h'
            all_goals first | exact Or.inl h' | exact Or.inr ⟨ep_ne_of_id_or_slot (by first | exact Or.inl (by omega) | exact Or.inr (by decide)), ep_ne_of_id_or_slot (by first | exact Or.inl (by omega) | exact Or.inr (by decide)), ep_ne_of_id_or_slot (by first | exact Or.inl (by omega) | exact Or.inr (by decide)),
              ep_ne_of_id_or_slot (by first | exact Or.inl (by omega) | exact Or.inr (by decide))⟩,
          fun net dst hN hW hNo hPl => by
            rw [hC] at hN hW
            exact ⟨hN _ mem_c6, hN _ mem_c5, hN _ mem_c4, hN _ mem_c3, hN _ mem_c2, hN _ mem_c1, hN _ mem_c0, hPl, hW _ mem_c5, hW _ mem_c6, hW _ mem_c7, hW _ mem_c8, hW _ mem_c0, hW _ mem_c3, hW _ mem_c2, hW _ mem_c4, hW _ mem_c1, hNo _ rfl⟩⟩
private theorem compiledSpec_utKComb (st : OpCompileState) : CompiledSpec utKComb st (fun c => .node c .p0) 3 0 (fun c eid => eid = c + 2) HasKGraph := by
  have hC := compileOpRec_utKComb st
  refine ⟨by rw [hC], by rw [hC], by rw [hC], by rw [hC]; rfl, fun _ h => by rw [hC]; simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr h)), fun _ h => by rw [hC]; simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr h)), fun nd h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, fun e h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩,
          fun eid heid e h => by
            subst heid; rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | h'
            all_goals first | exact Or.inl h' | exact Or.inr ⟨ep_ne_of_id_or_slot (by first | exact Or.inl (by omega) | exact Or.inr (by decide)), ep_ne_of_id_or_slot (by first | exact Or.inl (by omega) | exact Or.inr (by decide)), ep_ne_of_id_or_slot (by first | exact Or.inl (by omega) | exact Or.inr (by decide)),
              ep_ne_of_id_or_slot (by first | exact Or.inl (by omega) | exact Or.inr (by decide))⟩,
          fun net dst hN hW hNo hPl => by
            rw [hC] at hN hW
            exact ⟨hN _ mem_c2, hN _ mem_c1, hN _ mem_c0, hPl, hW _ mem_c2, hW _ mem_c1, hW _ mem_c0, hNo _ rfl⟩⟩
private theorem compiledSpec_utBComb (st : OpCompileState) : CompiledSpec utBComb st (fun c => .node c .p0) 5 0 (fun _ _ => False) HasBGraph := by
  have hC := compileOpRec_utBComb st
  refine ⟨by rw [hC], by rw [hC], by rw [hC], by rw [hC]; rfl, fun _ h => by rw [hC]; simp only [List.mem_cons]; repeat (first | exact Or.inr h | right), fun _ h => by rw [hC]; simp only [List.mem_cons]; repeat (first | exact Or.inr h | right), fun nd h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, fun e h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩, fun _ h => False.elim h,
          fun net dst hN hW _ hPl => by
            rw [hC] at hN hW
            exact ⟨hN _ mem_c4, hN _ mem_c3, hN _ mem_c2, hN _ mem_c1, hN _ mem_c0, ⟨PosHomeo.id, hPl⟩, hW _ mem_c6, hW _ mem_c5, hW _ mem_c4, hW _ mem_c3, hW _ mem_c2, hW _ mem_c1, hW _ mem_c0⟩⟩
private theorem compiledSpec_utCComb (st : OpCompileState) : CompiledSpec utCComb st (fun c => .node c .p0) 5 0 (fun _ _ => False) HasCGraph := by
  have hC := compileOpRec_utCComb st
  refine ⟨by rw [hC], by rw [hC], by rw [hC], by rw [hC]; rfl, fun _ h => by rw [hC]; simp only [List.mem_cons]; repeat (first | exact Or.inr h | right), fun _ h => by rw [hC]; simp only [List.mem_cons]; repeat (first | exact Or.inr h | right), fun nd h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, fun e h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩, fun _ h => False.elim h,
          fun net dst hN hW _ hPl => by
            rw [hC] at hN hW
            exact ⟨hN _ mem_c4, hN _ mem_c3, hN _ mem_c2, hN _ mem_c1, hN _ mem_c0, hPl, hW _ mem_c6, hW _ mem_c5, hW _ mem_c4, hW _ mem_c3, hW _ mem_c2, hW _ mem_c1, hW _ mem_c0⟩⟩
private theorem compiledSpec_utWComb (st : OpCompileState) (hOrig : 1 ≤ st.nextOrigin) : CompiledSpec utWComb st (fun c => .node c .p0) 5 1 (fun _ _ => False) HasWGraph := by
  have hC := compileOpRec_utWComb st hOrig
  refine ⟨by rw [hC], by rw [hC], by rw [hC], by rw [hC], fun _ h => by rw [hC]; simp only [List.mem_cons]; repeat (first | exact Or.inr h | right), fun _ h => by rw [hC]; simp only [List.mem_cons]; repeat (first | exact Or.inr h | right), fun nd h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, fun e h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩, fun _ h => False.elim h,
          fun net dst hN hW _ hPl => by
            rw [hC] at hN hW
            exact ⟨hN _ mem_c4, hN _ mem_c3, hN _ mem_c2, hN _ mem_c1, ⟨⟨st.nextId + 4, .negTag .dupNeg, st.nextOrigin, PosHomeo.id, 0, []⟩, hN _ mem_c0, rfl, rfl, rfl⟩, hPl, hW _ mem_c6, hW _ mem_c5, hW _ mem_c4, hW _ mem_c3, hW _ mem_c2, hW _ mem_c1, hW _ mem_c0⟩⟩
private theorem compiledSpec_utSComb (st : OpCompileState) (hOrig : 1 ≤ st.nextOrigin) : CompiledSpec utSComb st (fun c => .node c .p0) 7 1 (fun _ _ => False) HasSGraph := by
  have hC := compileOpRec_utSComb st hOrig
  refine ⟨by rw [hC], by rw [hC], by rw [hC], by rw [hC], fun _ h => by rw [hC]; simp only [List.mem_cons]; repeat (first | exact Or.inr h | right), fun _ h => by rw [hC]; simp only [List.mem_cons]; repeat (first | exact Or.inr h | right), fun nd h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, fun e h => by rw [hC] at h; simp only [List.mem_cons] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h' <;> first | exact Or.inl h' | exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩, fun _ h => False.elim h,
          fun net dst hN hW _ hPl => by
            rw [hC] at hN hW
            exact ⟨hN _ mem_c6, hN _ mem_c5, hN _ mem_c4, hN _ mem_c3, hN _ mem_c2, hN _ mem_c1, ⟨⟨st.nextId + 6, .negTag .dupNeg, st.nextOrigin, PosHomeo.id, 0, []⟩, hN _ mem_c0, rfl, rfl, rfl⟩, hPl, hW _ mem_c9, hW _ mem_c8, hW _ mem_c7, hW _ mem_c6, hW _ mem_c5, hW _ mem_c4, hW _ mem_c3, hW _ mem_c2, hW _ mem_c1, hW _ mem_c0⟩⟩
private theorem compiledSpec_utChurch (k : Nat) (st : OpCompileState) (hOrig : 1 ≤ st.nextOrigin) : CompiledSpec (utChurch (k + 1)) st (fun c => .node c .p0) (3 + 2 * k) k (fun _ _ => False) (fun net c dst => (⟨c, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (⟨c + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes ∧ (∀ j < k + 1, ∃ uA ∈ net.nodes, uA.id = c + 2 + j ∧ uA.tag = .negTag .app) ∧ (∀ j < k, ∃ uF ∈ net.nodes, uF.id = c + 3 + k + j ∧ uF.tag = .negTag .dupNeg ∧ uF.fanPt = PosRat.one) ∧ ⟨.node c .p0, dst, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 1) .p0, .node c .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 2) .p2, .node (c + 1) .p2, PosHomeo.id⟩ ∈ net.wires ∧ ⟨.node (c + 1) .p1, .node (c + 2 + k) .p1, PosHomeo.id⟩ ∈ net.wires ∧ (∀ j < k, ⟨.node (c + 2 + j + 1) .p2, .node (c + 2 + j) .p1, PosHomeo.id⟩ ∈ net.wires) ∧ ⟨.node c .p1, fanChainTarget (c + 3 + k) (c + 2) k, fanChainWeight k⟩ ∈ net.wires ∧ (∀ j < k, ⟨.node (c + 3 + k + j) .p1, .node (c + 2 + j) .p0, iterateHomeo genx 1⟩ ∈ net.wires) ∧ (∀ j < k, ⟨.node (c + 3 + k + j) .p2, fanChainTarget (c + 3 + k + j + 1) (c + 2 + j + 1) (k - 1 - j), fanChainWeight (k - 1 - j)⟩ ∈ net.wires)) := by
  have hCk := compileOpRec_utChurch_any k st hOrig; rcases hCk with ⟨hP, hE, hNid, hOr, hNds, hWs⟩
  refine ⟨hP, hE, by omega, hOr, fun _ h => (hNds _).mpr (Or.inl h), fun _ h => (hWs _).mpr (Or.inl h),
          fun nd h => by
            rcases (hNds nd).mp h with h0 | rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
            · exact Or.inl h0
            all_goals exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩,
          fun e h => by
            rcases (hWs e).mp h with h0 | rfl | rfl | rfl | ⟨j, hj, rfl⟩ | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
            · exact Or.inl h0
            · exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩
            · exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩
            · exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩
            · exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩
            · exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, by cases k <;> exact ⟨_, _, rfl, by omega, by omega⟩⟩
            · exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, ⟨_, _, rfl, by omega, by omega⟩⟩
            · exact Or.inr ⟨⟨_, _, rfl, by omega, by omega⟩, by cases hm : k - 1 - j <;> exact ⟨_, _, rfl, by omega, by omega⟩⟩, fun _ h => False.elim h, fun net dst hN hW _ hPl => ⟨hN _ ((hNds _).mpr (Or.inr (Or.inl rfl))), hN _ ((hNds _).mpr (Or.inr (Or.inr (Or.inl rfl)))), fun j hj => ⟨_, hN _ ((hNds _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))), rfl, rfl⟩, fun j hj => ⟨_, hN _ ((hNds _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))))), rfl, rfl, rfl⟩, hPl, hW _ ((hWs _).mpr (Or.inr (Or.inl rfl))), hW _ ((hWs _).mpr (Or.inr (Or.inr (Or.inl rfl)))), hW _ ((hWs _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), fun j hj => hW _ ((hWs _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))), hW _ ((hWs _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), fun j hj => hW _ ((hWs _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))))), fun j hj => hW _ ((hWs _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))))))))⟩⟩
private theorem compileOpRec_combBlock_any (b : CombH1Block) : ∀ (st : OpCompileState), 1 ≤ st.nextOrigin → CompiledSpec (compileCombBlockUTLC b) st (fun c => combBlockPlug c b) (combBlockNodeCount b) (combBlockOriginCount b) (fun c eid => IsCombEraIdBlock c b eid) (fun net c dst => IsCombBlockGraph net c dst b) := by
  induction b with
  | dupD => exact compiledSpec_utDiagD
  | idBlock => intro st _; exact compiledSpec_cast (compiledSpec_utIdI st) rfl rfl rfl (fun _ => Iff.rfl) (fun _ _ ⟨n0, w0, w1⟩ => ⟨⟨_, n0, rfl, rfl⟩, w0, w1⟩)
  | kxiGuard => intro st _; exact compiledSpec_utLamKXI st
  | cKGuard =>
    intro st _; let st1 := (st.addNode (.negTag .app) 0).1; have hCK := compiledSpec_app st1 ⟨.p0, rfl⟩ ⟨.p0, rfl⟩ (by decide) (by decide) (fun _ h => False.elim h) (fun eid h => by subst h; exact ⟨by omega, by omega⟩) (compiledSpec_utCComb _) (compiledSpec_utKComb _); have hAll := compiledSpec_app st ⟨.p2, rfl⟩ ⟨.p0, rfl⟩ (by decide) (by decide)
      (fun eid h => by
        rcases h with h | h
        · cases h
        · subst h; exact ⟨by omega, by omega⟩)
      (fun _ h => False.elim h) hCK (compiledSpec_utIdI _)
    refine compiledSpec_cast hAll rfl rfl rfl
      (fun eid => by
        dsimp only [IsCombEraIdBlock]; constructor <;> intro h
        · rcases h with (h | rfl) | h
          · cases h
          · omega
          · cases h
        · exact Or.inl (Or.inr (by omega)))
      (fun net dst ⟨n0, w0, ⟨n1, w1, hCG, hKG⟩, ⟨n10, w2, w3⟩⟩ => ⟨n0, n1, hCG, hKG, n10, w0, w1, w2, w3⟩)
  | sDupD =>
    intro st hOrig; let st1 := (st.addNode (.negTag .app) 0).1; have hSI := compiledSpec_app st1 ⟨.p0, rfl⟩ ⟨.p0, rfl⟩ (by decide) (by decide) (fun _ h => False.elim h) (fun _ h => False.elim h) (compiledSpec_utSComb _ hOrig) (compiledSpec_utIdI _); have hAll := compiledSpec_app st ⟨.p2, rfl⟩ ⟨.p0, rfl⟩ (by decide) (by decide) (fun _ h => by rcases h with h | h <;> cases h) (fun _ h => False.elim h) hSI (compiledSpec_utIdI _); refine compiledSpec_cast hAll rfl rfl rfl
      (fun _ => by
        dsimp only [IsCombEraIdBlock]; constructor <;> intro h
        · rcases h with (h | h) | h <;> cases h
        · cases h)
      (fun net dst ⟨n0, w0, ⟨n1, w1, hSG, ⟨n9, wI10, wI1L⟩⟩, ⟨n10, wI20, wI2L⟩⟩ =>
        ⟨n0, n1, hSG, n9, n10, w0, w1, wI10, wI1L, wI20, wI2L⟩)
  | seq b1 b2 ih1 ih2 =>
    intro st hOrig; let c := st.nextId; let o := st.nextOrigin; let st1 := (st.addNode (.posTag .lam) 0).1; let st2 := (st1.addNode (.negTag .app) 0).1; have hB1 := ih1 st2 hOrig; let st3 := (compileOpRec (compileCombBlockUTLC b1) st2).2.2; let a2 := c + 2 + combBlockNodeCount b1; have hst3_nid : st3.nextId = a2 := by dsimp only [st3, a2]; rw [hB1.res_nid]; rfl
    have hst3_orig : st3.nextOrigin = o + combBlockOriginCount b1 := (by dsimp only [st3]; rw [hB1.res_orig]; rfl); let st4 := (st3.addNode (.negTag .app) 0).1; have hst4_nid : st4.nextId = a2 + 1 := (by simp only [st4, OpCompileState.addNode, hst3_nid]); have ha2p1 : a2 + 1 = c + 3 + combBlockNodeCount b1 := (by dsimp only [a2]; omega); have hB2 := ih2 st4 (by simp only [st4, OpCompileState.addNode, ↓reduceIte]; rw [hst3_orig]; omega); let st5 := (compileOpRec (compileCombBlockUTLC b2) st4).2.2; let st6 := st5.addWire (combBlockPlug (a2 + 1) b2) (.node a2 .p0) PosHomeo.id; let st7 := (st6.addWire (combBlockPlug (c + 2) b1) (.node (c + 1) .p0) PosHomeo.id).addWire (.node a2 .p2) (.node (c + 1) .p1) PosHomeo.id; let stF := (st7.addWire (.node (c + 1) .p2) (.node c .p2) PosHomeo.id).addWire (.node c .p1) (.node a2 .p1) PosHomeo.id; have hComp : compileOpRec (compileCombBlockUTLC (.seq b1 b2)) st = (.port (.node c .p0), [], stF) := (by simp only [compileCombBlockUTLC, compileOpRec]; change (let r1 := compileOpRec (compileCombBlockUTLC b1) st2; _) = _; rw [hB1.res_plug, hB1.res_env]; dsimp only; change (let r2 := compileOpRec (compileCombBlockUTLC b2) st4; _) = _; rw [hB2.res_plug, hB2.res_env, hst4_nid]; simp only [List.nil_append, List.filterMap_cons, List.filterMap_nil, ↓reduceIte, wireVarUsesOp, iterateHomeo]; have hId3 : (st3.addNode (.negTag .app) 0).2 = a2 := hst3_nid; change (OpPlug.port (.node c .p0), [], (((st5.addWire (combBlockPlug (a2 + 1) b2) (.node (st3.addNode (.negTag .app) 0).2 .p0) PosHomeo.id).addWire (combBlockPlug (c + 2) b1) (.node (c + 1) .p0) PosHomeo.id).addWire (.node (st3.addNode (.negTag .app) 0).2 .p2) (.node (c + 1) .p1) PosHomeo.id).addWire (.node (c + 1) .p2) (.node c .p2) PosHomeo.id |>.addWire (.node c .p1) (.node (st3.addNode (.negTag .app) 0).2 .p1) PosHomeo.id) = (OpPlug.port (.node c .p0), [], stF); rw [hId3]); have hLen : combBlockNodeCount (.seq b1 b2) = 3 + combBlockNodeCount b1 + combBlockNodeCount b2 := rfl; have hOrigC : combBlockOriginCount (.seq b1 b2) = combBlockOriginCount b1 + combBlockOriginCount b2 := rfl
    refine ⟨by rw [hComp]; rfl, by rw [hComp], by rw [hComp]; simp only [stF, st7, st6, OpCompileState.addWire]; rw [hB2.res_nid, hst4_nid, hLen]; dsimp only [a2]; omega, by rw [hComp]; simp only [stF, st7, st6, OpCompileState.addWire]; rw [hB2.res_orig]; simp only [st4, OpCompileState.addNode, ↓reduceIte]; rw [hst3_orig, hOrigC]; omega, fun nd hnd => by rw [hComp]; exact hB2.nds_in nd (List.mem_cons_of_mem _ (hB1.nds_in nd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hnd)))), fun e he => by rw [hComp]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hB2.ws_in e (hB1.ws_in e he)))))),
            fun nd hnd => by
              rw [hComp] at hnd; rcases hB2.nds_out nd hnd with h4 | ⟨h1, h2⟩
              · rcases List.mem_cons.mp h4 with rfl | h3
                · exact Or.inr ⟨by dsimp only [st3]; rw [hst3_nid]; dsimp only [a2]; omega, by dsimp only [st3]; rw [hst3_nid]; dsimp only [a2]; omega⟩
                · rcases hB1.nds_out nd h3 with h2 | ⟨h1, h2⟩
                  · rcases List.mem_cons.mp h2 with rfl | h1
                    · exact Or.inr ⟨by dsimp only [st1, c, OpCompileState.addNode]; omega, by dsimp only [st1, c, OpCompileState.addNode]; omega⟩
                    · rcases List.mem_cons.mp h1 with rfl | h0
                      · exact Or.inr ⟨Nat.le_refl _, by dsimp only [c]; omega⟩
                      · exact Or.inl h0
                  · exact Or.inr ⟨by dsimp only [st2, st1, OpCompileState.addNode] at h1 h2; omega, by dsimp only [st2, st1, OpCompileState.addNode] at h1 h2; omega⟩
              · rw [hst4_nid] at h1 h2; exact Or.inr ⟨by dsimp only [a2] at h1 h2; omega, by dsimp only [a2] at h1 h2; omega⟩,
            fun e he => by
              rw [hComp] at he; simp only [stF, st7, st6, OpCompileState.addWire, List.mem_cons] at he; rcases he with rfl | rfl | rfl | rfl | rfl | h5
              · exact Or.inr ⟨⟨c, .p1, rfl, Nat.le_refl _, by omega⟩, ⟨a2, .p1, rfl, by dsimp only [a2]; omega, by dsimp only [a2]; omega⟩⟩
              · exact Or.inr ⟨⟨c + 1, .p2, rfl, by omega, by omega⟩, ⟨c, .p2, rfl, Nat.le_refl _, by omega⟩⟩
              · exact Or.inr ⟨⟨a2, .p2, rfl, by dsimp only [a2]; omega, by dsimp only [a2]; omega⟩, ⟨c + 1, .p1, rfl, by omega, by omega⟩⟩
              · obtain ⟨sl1, hsl1⟩ := combBlockPlug_eq_node (c + 2) b1; have hp1 := combBlockNodeCount_pos b1; exact Or.inr ⟨⟨c + 2, sl1, hsl1, by omega, by omega⟩, ⟨c + 1, .p0, rfl, by omega, by omega⟩⟩
              · obtain ⟨sl2, hsl2⟩ := combBlockPlug_eq_node (a2 + 1) b2; have hp2 := combBlockNodeCount_pos b2; exact Or.inr ⟨⟨a2 + 1, sl2, hsl2, by dsimp only [a2]; omega, by dsimp only [a2]; omega⟩, ⟨a2, .p0, rfl, by dsimp only [a2]; omega, by dsimp only [a2]; omega⟩⟩
              · rcases hB2.ws_out e h5 with h4 | ⟨⟨i1, s1, hs1, h1, h2⟩, ⟨i2, s2, hd2, h3', h4'⟩⟩
                · rcases hB1.ws_out e h4 with h2 | ⟨⟨i1, s1, hs1, h1, h2⟩, ⟨i2, s2, hd2, h3', h4'⟩⟩
                  · exact Or.inl h2
                  · exact Or.inr ⟨⟨i1, s1, hs1, by dsimp only [st2, st1, OpCompileState.addNode] at h1 h2; omega, by dsimp only [st2, st1, OpCompileState.addNode] at h1 h2; omega⟩,
                                  ⟨i2, s2, hd2, by dsimp only [st2, st1, OpCompileState.addNode] at h3' h4'; omega, by dsimp only [st2, st1, OpCompileState.addNode] at h3' h4'; omega⟩⟩
                · rw [hst4_nid] at h1 h2 h3' h4'
                  exact Or.inr ⟨⟨i1, s1, hs1, by dsimp only [a2] at h1 h2; omega, by dsimp only [a2] at h1 h2; omega⟩,
                                ⟨i2, s2, hd2, by dsimp only [a2] at h3' h4'; omega, by dsimp only [a2] at h3' h4'; omega⟩⟩,
            fun eid heid e he => by
              rw [hComp] at he; simp only [stF, st7, st6, OpCompileState.addWire, List.mem_cons] at he
              have hneOuter : eid ≠ c ∧ eid ≠ c + 1 ∧ eid ≠ a2 ∧ eid ≠ c + 2 ∧ eid ≠ a2 + 1 := by
                rcases heid with h1 | h2
                · have pb := isCombEraIdBlock_bounds h1; dsimp only [a2]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
                · have pb := isCombEraIdBlock_bounds h2; dsimp only [a2]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩
              rcases he with rfl | rfl | rfl | rfl | rfl | h5
              · exact Or.inr ⟨endpoint_ne_of_id_ne hneOuter.1.symm, endpoint_ne_of_id_ne hneOuter.2.2.1.symm, endpoint_ne_of_id_ne hneOuter.1.symm, endpoint_ne_of_id_ne hneOuter.2.2.1.symm⟩
              · exact Or.inr ⟨endpoint_ne_of_id_ne hneOuter.2.1.symm, endpoint_ne_of_id_ne hneOuter.1.symm, endpoint_ne_of_id_ne hneOuter.2.1.symm, endpoint_ne_of_id_ne hneOuter.1.symm⟩
              · exact Or.inr ⟨endpoint_ne_of_id_ne hneOuter.2.2.1.symm, endpoint_ne_of_id_ne hneOuter.2.1.symm, endpoint_ne_of_id_ne hneOuter.2.2.1.symm, endpoint_ne_of_id_ne hneOuter.2.1.symm⟩
              · obtain ⟨sl1, hsl1⟩ := combBlockPlug_eq_node (c + 2) b1; rw [hsl1]; exact Or.inr ⟨endpoint_ne_of_id_ne hneOuter.2.2.2.1.symm, endpoint_ne_of_id_ne hneOuter.2.1.symm, endpoint_ne_of_id_ne hneOuter.2.2.2.1.symm, endpoint_ne_of_id_ne hneOuter.2.1.symm⟩
              · obtain ⟨sl2, hsl2⟩ := combBlockPlug_eq_node (a2 + 1) b2; rw [hsl2]; exact Or.inr ⟨endpoint_ne_of_id_ne hneOuter.2.2.2.2.symm, endpoint_ne_of_id_ne hneOuter.2.2.1.symm, endpoint_ne_of_id_ne hneOuter.2.2.2.2.symm, endpoint_ne_of_id_ne hneOuter.2.2.1.symm⟩
              · rcases heid with h1 | h2
                · have pb := isCombEraIdBlock_bounds h1; rcases hB2.ws_out e h5 with h4 | ⟨⟨i1, s1, hs1, hi1, _⟩, ⟨i2, s2, hd2, hi2, _⟩⟩
                  · exact hB1.era_ok eid h1 e h4
                  · rw [hst4_nid] at hi1 hi2; rw [hs1, hd2]
                    exact Or.inr ⟨endpoint_ne_of_id_ne (by dsimp only [a2] at hi1; omega), endpoint_ne_of_id_ne (by dsimp only [a2] at hi2; omega),
                                  endpoint_ne_of_id_ne (by dsimp only [a2] at hi1; omega), endpoint_ne_of_id_ne (by dsimp only [a2] at hi2; omega)⟩
                · have pb := isCombEraIdBlock_bounds h2; rcases hB2.era_ok eid (by rw [hst4_nid, ha2p1]; exact h2) e h5 with h4 | hok
                  · rcases hB1.ws_out e h4 with h0 | ⟨⟨i1, s1, hs1, _, hi1⟩, ⟨i2, s2, hd2, _, hi2⟩⟩
                    · exact Or.inl h0
                    · rw [hs1, hd2]
                      exact Or.inr ⟨endpoint_ne_of_id_ne (by dsimp only [st2, st1, OpCompileState.addNode] at hi1; omega), endpoint_ne_of_id_ne (by dsimp only [st2, st1, OpCompileState.addNode] at hi2; omega),
                                    endpoint_ne_of_id_ne (by dsimp only [st2, st1, OpCompileState.addNode] at hi1; omega), endpoint_ne_of_id_ne (by dsimp only [st2, st1, OpCompileState.addNode] at hi2; omega)⟩
                  · exact Or.inr hok,
            fun net dst hN hW hNoAux hPlug => by
              rw [hComp] at hN hW; have hN3 : ∀ nd ∈ st3.nodes, nd ∈ net.nodes := fun nd h => hN nd (hB2.nds_in nd (List.mem_cons_of_mem _ h))
              have hW5 : ∀ e ∈ st5.wires, e ∈ net.wires := fun e h => hW e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))
              have hW3 : ∀ e ∈ st3.wires, e ∈ net.wires := fun e h => hW5 e (hB2.ws_in e h)
              refine ⟨hN3 _ (hB1.nds_in _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), hN3 _ (hB1.nds_in _ (List.mem_cons_self ..)), by have := hN _ (hB2.nds_in _ (List.mem_cons_self ..)); rwa [hst3_nid] at this, hPlug, hW _ (List.mem_cons_self ..), hW _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), hW _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hB1.mk_graph net (.node (c + 1) .p0) hN3 hW3 (fun eid heid => hNoAux eid (Or.inl heid)) (hW _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))), ?_⟩
              have h2 := hB2.mk_graph net (.node a2 .p0) hN hW5 (fun eid heid => hNoAux eid (Or.inr (by rw [hst4_nid, ha2p1] at heid; exact heid))) (by rw [hst4_nid]; exact hW _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
              rwa [hst4_nid] at h2⟩
  | bComp b1 b2 ih1 ih2 =>
    intro st hOrig; let st1 := (st.addNode (.negTag .app) 0).1; let stB := (compileOpRec utBComb (st1.addNode (.negTag .app) 0).1).2.2; have hB := compiledSpec_utBComb (st1.addNode (.negTag .app) 0).1; have h1 := ih1 stB (by dsimp only [stB]; rw [hB.res_orig]; exact hOrig); have hBb1 := compiledSpec_app st1 ⟨.p0, rfl⟩ (combBlockPlug_eq_node _ b1) (by decide) (combBlockNodeCount_pos b1) (fun _ h => False.elim h) (fun _ h => isCombEraIdBlock_bounds h) hB h1; have h2 := ih2 (compileOpRec (.app utBComb (compileCombBlockUTLC b1)) st1).2.2 (by rw [hBb1.res_orig]; simp only [st1, OpCompileState.addNode, ↓reduceIte]; omega); have hAll := compiledSpec_app st ⟨.p2, rfl⟩ (combBlockPlug_eq_node _ b2) (by omega) (combBlockNodeCount_pos b2)
      (fun eid h => by
        rcases h with h | h
        · cases h
        · have := isCombEraIdBlock_bounds h; exact ⟨by omega, by omega⟩)
      (fun _ h => isCombEraIdBlock_bounds h) hBb1 h2
    have hEq7 : st.nextId + 1 + 1 + 5 = st.nextId + 7 := (by omega); have hEq7b : st.nextId + 1 + (1 + 5 + combBlockNodeCount b1) = st.nextId + 7 + combBlockNodeCount b1 := (by omega); refine compiledSpec_cast hAll rfl (by dsimp [combBlockNodeCount]; try omega) (by dsimp [combBlockOriginCount]; try omega)
      (fun eid => by
        dsimp only [IsCombEraIdBlock]; rw [hEq7, hEq7b]; constructor <;> intro h
        · rcases h with (h | h) | h
          · cases h
          · exact Or.inl h
          · exact Or.inr h
        · rcases h with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)
      (fun net dst ⟨n0, w0, ⟨n1, w1, hBG, hG1⟩, hG2⟩ => by rw [hEq7] at hG1; rw [hEq7b] at hG2; exact ⟨n0, n1, hBG, w0, w1, hG1, hG2⟩)
  | cFlipB b1 b2 ih1 ih2 =>
    intro st hOrig; let st1 := (st.addNode (.negTag .app) 0).1; let st2 := (st1.addNode (.negTag .app) 0).1; have hCB := compiledSpec_app st2 ⟨.p0, rfl⟩ ⟨.p0, rfl⟩ (by decide) (by decide) (fun _ h => False.elim h) (fun _ h => False.elim h) (compiledSpec_utCComb _) (compiledSpec_utBComb _); have h1 := ih1 (compileOpRec (.app utCComb utBComb) st2).2.2 (by rw [hCB.res_orig]; simp only [st2, st1, OpCompileState.addNode, ↓reduceIte]; omega); have hCB1 := compiledSpec_app st1 ⟨.p2, rfl⟩ (combBlockPlug_eq_node _ b1) (by decide) (combBlockNodeCount_pos b1) (fun _ h => by rcases h with h | h <;> cases h) (fun _ h => isCombEraIdBlock_bounds h) hCB h1; have h2 := ih2 (compileOpRec (.app (.app utCComb utBComb) (compileCombBlockUTLC b1)) st1).2.2 (by rw [hCB1.res_orig]; simp only [st1, OpCompileState.addNode, ↓reduceIte]; omega); have hAll := compiledSpec_app st ⟨.p2, rfl⟩ (combBlockPlug_eq_node _ b2) (by omega) (combBlockNodeCount_pos b2)
      (fun eid h => by
        rcases h with (h | h) | h
        · cases h
        · cases h
        · have := isCombEraIdBlock_bounds h; exact ⟨by omega, by omega⟩)
      (fun _ h => isCombEraIdBlock_bounds h) hCB1 h2
    have hEq13 : st.nextId + 1 + 1 + (1 + 5 + 5) = st.nextId + 13 := (by omega); have hEq13b : st.nextId + 1 + (1 + (1 + 5 + 5) + combBlockNodeCount b1) = st.nextId + 13 + combBlockNodeCount b1 := (by omega); refine compiledSpec_cast hAll rfl (by dsimp [combBlockNodeCount]; try omega) (by dsimp [combBlockOriginCount]; try omega)
      (fun eid => by
        dsimp only [IsCombEraIdBlock]; rw [hEq13, hEq13b]; constructor <;> intro h
        · rcases h with ((h | h) | h) | h
          · cases h
          · cases h
          · exact Or.inl h
          · exact Or.inr h
        · rcases h with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)
      (fun net dst ⟨n0, w0, ⟨n1, w1, ⟨n2, w2, hCG, hBG⟩, hG1⟩, hG2⟩ => by rw [hEq13] at hG1; rw [hEq13b] at hG2; exact ⟨n0, n1, n2, hCG, hBG, w0, w1, w2, hG1, hG2⟩)
  | wDiagB b ih =>
    intro st hOrig; let st1 := (st.addNode (.negTag .app) 0).1; have hWB := compiledSpec_app st1 ⟨.p0, rfl⟩ ⟨.p0, rfl⟩ (by decide) (by decide) (fun _ h => False.elim h) (fun _ h => False.elim h) (compiledSpec_utWComb _ hOrig) (compiledSpec_utBComb _); have hb := ih (compileOpRec (.app utWComb utBComb) st1).2.2 (by rw [hWB.res_orig]; simp only [st1, OpCompileState.addNode, ↓reduceIte]; omega); have hAll := compiledSpec_app st ⟨.p2, rfl⟩ (combBlockPlug_eq_node _ b) (by decide) (combBlockNodeCount_pos b) (fun _ h => by rcases h with h | h <;> cases h) (fun _ h => isCombEraIdBlock_bounds h) hWB hb; have hEq12 : st.nextId + 1 + (1 + 5 + 5) = st.nextId + 12 := by omega
    refine compiledSpec_cast hAll rfl (by dsimp [combBlockNodeCount]; try omega) (by dsimp [combBlockOriginCount]; try omega)
      (fun eid => by
        dsimp only [IsCombEraIdBlock]; rw [hEq12]; constructor <;> intro h
        · rcases h with (h | h) | h
          · cases h
          · cases h
          · exact h
        · exact Or.inr h)
      (fun net dst ⟨n0, w0, ⟨n1, w1, hWG, hBG⟩, hGb⟩ => by rw [hEq12] at hGb; exact ⟨n0, n1, hWG, hBG, w0, w1, hGb⟩)
  | churchIter k b ih =>
    intro st hOrig; let st1 := (st.addNode (.negTag .app) 0).1; have hCk := compiledSpec_utChurch k st1 hOrig; have hb := ih (compileOpRec (utChurch (k + 1)) st1).2.2 (by rw [hCk.res_orig]; simp only [st1, OpCompileState.addNode, ↓reduceIte]; omega); have hAll := compiledSpec_app st ⟨.p0, rfl⟩ (combBlockPlug_eq_node _ b) (by omega) (combBlockNodeCount_pos b) (fun _ h => False.elim h) (fun _ h => isCombEraIdBlock_bounds h) hCk hb; have hEqSub : st.nextId + 1 + (3 + 2 * k) = st.nextId + 4 + 2 * k := by omega
    refine compiledSpec_cast hAll rfl (by dsimp [combBlockNodeCount]; try omega) (by dsimp [combBlockOriginCount]; try omega)
      (fun eid => by
        dsimp only [IsCombEraIdBlock]; rw [hEqSub]; constructor <;> intro h
        · rcases h with h | h
          · cases h
          · exact h
        · exact Or.inr h)
      (fun net dst ⟨n0, w0, ⟨n1, n2, hApps, hFans, w1, w2, w3, w4, hCh, wFF, hF1, hF2⟩, hGb⟩ => by
        rw [hEqSub] at hGb; have e2 : st.nextId + 1 + 1 = st.nextId + 2 := by omega
        have e3 : st.nextId + 1 + 2 = st.nextId + 3 := (by omega); have e4 : st.nextId + 1 + 3 = st.nextId + 4 := (by omega); rw [e2] at n2 w2 w3 w4; rw [e3] at hApps w3 w4 hCh wFF hF1 hF2; rw [e4] at hFans wFF hF1 hF2
        exact ⟨n0, n1, n2, hApps, hFans, w0, w1, w2, w3, w4, hCh, wFF, hF1, hF2, hGb⟩)
private theorem compileOpRec_combProg_any (P : CombH1Program) : ∀ (st : OpCompileState), 1 ≤ st.nextOrigin → CompiledSpec (compileCombProgUTLC P) st (fun c => combProgPlug c P) (combProgNodeCount P) (combProgOriginCount P) (fun c eid => IsCombEraIdProg c P eid) (fun net c dst => IsCombProgGraph net c dst P) := by
  induction P with
  | baseI => intro st _; exact compiledSpec_cast (compiledSpec_utIdI st) rfl rfl rfl (fun _ => Iff.rfl) (fun _ _ ⟨n0, w0, w1⟩ => ⟨⟨_, n0, rfl, rfl⟩, w0, w1⟩)
  | baseKXI => intro st _; exact compiledSpec_utLamKXI st
  | appBlock b p ihp => intro st hOrig; let st1 := (st.addNode (.negTag .app) 0).1; have hB := compileOpRec_combBlock_any b st1 hOrig; have hP := ihp (compileOpRec (compileCombBlockUTLC b) st1).2.2 (by rw [hB.res_orig]; simp only [st1, OpCompileState.addNode, ↓reduceIte]; omega); have hAll := compiledSpec_app st (combBlockPlug_eq_node _ b) (combProgPlug_eq_node _ p) (combBlockNodeCount_pos b) (combProgNodeCount_pos p) (fun _ h => isCombEraIdBlock_bounds h) (fun _ h => isCombEraIdProg_bounds h) hB hP; exact compiledSpec_cast hAll rfl rfl rfl (fun _ => Iff.rfl) (fun _ _ h => h)
  | appProg p1 p2 ih1 ih2 => intro st hOrig; let st1 := (st.addNode (.negTag .app) 0).1; have h1 := ih1 st1 hOrig; have h2 := ih2 (compileOpRec (compileCombProgUTLC p1) st1).2.2 (by rw [h1.res_orig]; simp only [st1, OpCompileState.addNode, ↓reduceIte]; omega); have hAll := compiledSpec_app st (combProgPlug_eq_node _ p1) (combProgPlug_eq_node _ p2) (combProgNodeCount_pos p1) (combProgNodeCount_pos p2) (fun _ h => isCombEraIdProg_bounds h) (fun _ h => isCombEraIdProg_bounds h) h1 h2; exact compiledSpec_cast hAll rfl rfl rfl (fun _ => Iff.rfl) (fun _ _ h => h)
  | sApp b1 b2 p ihp =>
    intro st hOrig; let st1 := (st.addNode (.negTag .app) 0).1; let st2 := (st1.addNode (.negTag .app) 0).1; have hS := compiledSpec_utSComb (st2.addNode (.negTag .app) 0).1 hOrig; have h1 := compileOpRec_combBlock_any b1 (compileOpRec utSComb (st2.addNode (.negTag .app) 0).1).2.2 (by rw [hS.res_orig]; simp only [st2, st1, OpCompileState.addNode, ↓reduceIte]; omega); have hS1 := compiledSpec_app st2 ⟨.p0, rfl⟩ (combBlockPlug_eq_node _ b1) (by decide) (combBlockNodeCount_pos b1) (fun _ h => False.elim h) (fun _ h => isCombEraIdBlock_bounds h) hS h1; have h2 := compileOpRec_combBlock_any b2 (compileOpRec (.app utSComb (compileCombBlockUTLC b1)) st2).2.2 (by rw [hS1.res_orig]; simp only [st2, st1, OpCompileState.addNode, ↓reduceIte]; omega); have hS12 := compiledSpec_app st1 ⟨.p2, rfl⟩ (combBlockPlug_eq_node _ b2) (by omega) (combBlockNodeCount_pos b2)
      (fun eid h => by
        rcases h with h | h
        · cases h
        · have := isCombEraIdBlock_bounds h; exact ⟨by omega, by omega⟩)
      (fun _ h => isCombEraIdBlock_bounds h) hS1 h2
    have hP := ihp (compileOpRec (.app (.app utSComb (compileCombBlockUTLC b1)) (compileCombBlockUTLC b2)) st1).2.2 (by rw [hS12.res_orig]; simp only [st1, OpCompileState.addNode, ↓reduceIte]; omega); have hAll := compiledSpec_app st ⟨.p2, rfl⟩ (combProgPlug_eq_node _ p) (by omega) (combProgNodeCount_pos p)
      (fun eid h => by
        rcases h with (h | h) | h
        · cases h
        · have := isCombEraIdBlock_bounds h; exact ⟨by omega, by omega⟩
        · have := isCombEraIdBlock_bounds h; exact ⟨by omega, by omega⟩)
      (fun _ h => isCombEraIdProg_bounds h) hS12 hP
    have e10 : st.nextId + 1 + 1 + 1 + 7 = st.nextId + 10 := (by omega); have e10b1 : st.nextId + 1 + 1 + (1 + 7 + combBlockNodeCount b1) = st.nextId + 10 + combBlockNodeCount b1 := (by omega); have e10b2 : st.nextId + 1 + (1 + (1 + 7 + combBlockNodeCount b1) + combBlockNodeCount b2) = st.nextId + 10 + combBlockNodeCount b1 + combBlockNodeCount b2 := (by omega); refine compiledSpec_cast hAll rfl (by dsimp [combProgNodeCount]; try omega) (by dsimp [combProgOriginCount]; try omega)
      (fun eid => by
        dsimp only [IsCombEraIdProg]; rw [e10, e10b1, e10b2]; constructor <;> intro h
        · rcases h with ((h | h) | h) | h
          · cases h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rcases h with h | h | h
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)
      (fun net dst ⟨n0, w0, ⟨n1, w1, ⟨n2, w2, hSG, hG1⟩, hG2⟩, hGp⟩ => by
        rw [e10] at hG1; rw [e10b1] at hG2; rw [e10b2] at hGp
        exact ⟨n0, n1, n2, hSG, w0, w1, w2, hG1, hG2, hGp⟩)
  | cKApp p2 p1 ih2 ih1 =>
    intro st hOrig; let st1 := (st.addNode (.negTag .app) 0).1; let st2 := (st1.addNode (.negTag .app) 0).1; have hCK := compiledSpec_app st2 ⟨.p0, rfl⟩ ⟨.p0, rfl⟩ (by decide) (by decide) (fun _ h => False.elim h) (fun eid h => by subst h; exact ⟨by omega, by omega⟩) (compiledSpec_utCComb _) (compiledSpec_utKComb _); have h2 := ih2 (compileOpRec (.app utCComb utKComb) st2).2.2 (by rw [hCK.res_orig]; simp only [st2, st1, OpCompileState.addNode, ↓reduceIte]; omega); have hCK2 := compiledSpec_app st1 ⟨.p2, rfl⟩ (combProgPlug_eq_node _ p2) (by decide) (combProgNodeCount_pos p2)
      (fun eid h => by
        rcases h with h | h
        · cases h
        · subst h; exact ⟨by omega, by omega⟩)
      (fun _ h => isCombEraIdProg_bounds h) hCK h2
    have h1 := ih1 (compileOpRec (.app (.app utCComb utKComb) (compileCombProgUTLC p2)) st1).2.2 (by rw [hCK2.res_orig]; simp only [st1, OpCompileState.addNode, ↓reduceIte]; omega); have hAll := compiledSpec_app st ⟨.p2, rfl⟩ (combProgPlug_eq_node _ p1) (by omega) (combProgNodeCount_pos p1)
      (fun eid h => by
        rcases h with (h | h) | h
        · cases h
        · subst h; exact ⟨by omega, by omega⟩
        · have := isCombEraIdProg_bounds h; exact ⟨by omega, by omega⟩)
      (fun _ h => isCombEraIdProg_bounds h) hCK2 h1
    have e10 : st.nextId + 1 + 1 + 1 + 5 + 2 = st.nextId + 10 := (by omega); have e11 : st.nextId + 1 + 1 + (1 + 5 + 3) = st.nextId + 11 := (by omega); have e11b : st.nextId + 1 + (1 + (1 + 5 + 3) + combProgNodeCount p2) = st.nextId + 11 + combProgNodeCount p2 := (by omega); refine compiledSpec_cast hAll rfl (by dsimp [combProgNodeCount]; try omega) (by dsimp [combProgOriginCount]; try omega)
      (fun eid => by
        dsimp only [IsCombEraIdProg]; rw [e10, e11, e11b]; constructor <;> intro h
        · rcases h with ((h | rfl) | h) | h
          · cases h
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rcases h with rfl | h | h
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h)
      (fun net dst ⟨n0, w0, ⟨n1, w1, ⟨n2, w2, hCG, hKG⟩, hG2⟩, hG1⟩ => by
        rw [e11] at hG2; rw [e11b] at hG1
        exact ⟨n0, n1, n2, hCG, hKG, w0, w1, w2, hG2, hG1⟩)
private theorem betaDChain_lt_nextId {net : OpNet} (hW : OpNetFreshWF net) {s d : PortEndpoint} {u v : PosHomeo} {ys : List (Nat × Nat)} (hch : BetaDChain net s d u v ys) : ∀ z ∈ ys, z.1 < net.nextId ∧ z.2 < net.nextId := by
  induction ys generalizing s d u v with
  | nil => intro _ h; cases h
  | cons p tl ih =>
    rcases hch with ⟨_, uD, huD, hidD, _, uA, huA, hidA, _, _, _, _, _, _, _, _, _, _, _, hrest⟩; intro z hz; rcases List.mem_cons.mp hz with rfl | hr
    · exact ⟨hidD ▸ hW.idLt uD huD, hidA ▸ hW.idLt uA huA⟩
    · exact ih hrest z hr
private def InBlockOrFresh (base len N id : Nat) : Prop := (base ≤ id ∧ id < base + len) ∨ N ≤ id
private theorem out_subrange {a1 b1 a2 b2 x : Nat} (h : ¬ (a1 ≤ x ∧ x < b1)) (ha : a1 ≤ a2) (hb : b2 ≤ b1) : ¬ (a2 ≤ x ∧ x < b2) := fun ⟨h1, h2⟩ => h ⟨Nat.le_trans ha h1, Nat.lt_of_lt_of_le h2 hb⟩
private theorem ne_of_out_range {a b x y : Nat} (hx : ¬ (a ≤ x ∧ x < b)) (hy1 : a ≤ y) (hy2 : y < b) : y ≠ x := fun heq => hx (heq ▸ ⟨hy1, hy2⟩)
private theorem list_flatMap_length_const {α β : Type} (l : List α) (f : α → List β) (c : Nat) (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a r ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), Nat.add_mul, Nat.one_mul, Nat.add_comm]
private theorem cleanLoopGadget_preserve {net net' : OpNet} {lid : Nat} {dst dst' : PortEndpoint} (hLoop : CleanLoopGadget net lid dst) (hw0' : ∃ w0' : PosHomeo, ⟨.node lid .p0, dst', w0'⟩ ∈ net'.wires) (hNd : ∀ nd ∈ net.nodes, nd.id = lid → nd ∈ net'.nodes) (hWL : ∀ e ∈ net.wires, e.src = .node lid .p1 → e.dst = .node lid .p2 → e ∈ net'.wires) : CleanLoopGadget net' lid dst' := by obtain ⟨u, hu, hid, ht⟩ := hLoop.hasL; obtain ⟨wL, hwL, hok⟩ := hLoop.hasWL; exact ⟨⟨u, hNd u hu hid, hid, ht⟩, hw0', ⟨wL, hWL _ hwL rfl rfl, hok⟩⟩
private theorem comb_cleanLamBetaDChain_preserve {net net' : OpNet} {lamId : Nat} {dst dst' : PortEndpoint} {xs : List (Nat × Nat)} (hL : CleanLamBetaDChain net lamId dst xs) (hw0' : ∃ w0' : PosHomeo, ⟨.node lamId .p0, dst', w0'⟩ ∈ net'.wires) (hNd : ∀ nd ∈ net.nodes, (nd.id = lamId ∨ ∃ x ∈ xs, nd.id = x.1 ∨ nd.id = x.2) → nd ∈ net'.nodes) (hW : ∀ e ∈ net.wires, (e.src = .node lamId .p1 ∨ ∃ x ∈ xs, ∃ sl, e.src = .node x.1 sl ∨ e.src = .node x.2 sl) → (e.dst = .node lamId .p2 ∨ ∃ x ∈ xs, ∃ sl, e.dst = .node x.1 sl ∨ e.dst = .node x.2 sl) → e ∈ net'.wires) : CleanLamBetaDChain net' lamId dst' xs := by
  obtain ⟨u, hu, hid, ht⟩ := hL.hasLam; refine ⟨⟨u, hNd u hu (Or.inl hid), hid, ht⟩, hw0', hL.notIn, ?_⟩; exact betaDChain_remap hL.chain (pointwiseEq_refl _)
    (fun w hw => ⟨w, hW _ hw (Or.inl rfl) (by
      cases xs with
      | nil => exact Or.inl rfl
      | cons p _ => exact Or.inr ⟨p, List.mem_cons_self .., .p0, Or.inl rfl⟩), pointwiseEq_refl w⟩)
    (fun lastSrc w _ hw ⟨x, hx, hls⟩ => ⟨w, hW _ hw (Or.inr ⟨x, hx, .p2, Or.inr hls⟩) (Or.inl rfl), pointwiseEq_refl w⟩)
    (fun x hx _ => ⟨endpoint_ne_of_id_ne (hL.notIn x hx).1, endpoint_ne_of_id_ne (hL.notIn x hx).2⟩)
    (fun x hx _ => ⟨endpoint_ne_of_id_ne (hL.notIn x hx).1, endpoint_ne_of_id_ne (hL.notIn x hx).2⟩)
    (fun x hx nd hnd h => hNd nd hnd (Or.inr ⟨x, hx, h⟩))
    (fun e he ⟨x, hx, sl1, hs⟩ ⟨y, hy, sl2, hd⟩ => hW e he (Or.inr ⟨x, hx, sl1, hs⟩) (Or.inr ⟨y, hy, sl2, hd⟩))
private theorem inBlockOrFresh_ne_of_lt {base len N id x : Nat} (hRng : InBlockOrFresh base len N x) (hNot : ¬ (base ≤ id ∧ id < base + len)) (hlt : id < N) : id ≠ x := by
  rcases hRng with h1 | h2
  · exact fun hc => hNot (hc ▸ h1)
  · omega
private theorem inBlockOrFresh_ep_ne {base len N x : Nat} {ep : PortEndpoint} (hRng : InBlockOrFresh base len N x) (hEp : ∀ id sl, ep = .node id sl → ¬ (base ≤ id ∧ id < base + len) ∧ id < N) (sl : PortSlot) : ep ≠ .node x sl := fun h => by have p := hEp x sl h; exact inBlockOrFresh_ne_of_lt hRng p.1 p.2 rfl
/- **STRUCTURAL INDUCTION COMPILER FOR ALL 10 CONSTRUCTORS OF `CombH1Block`**
    (`theorem_combBlock_to_cleanLamBetaDChain`): Reduces EVERY `IsCombBlockGraph net base dst b` (all 10 constructors: `dupD`, `idBlock`, `kxiGuard`, `cKGuard = C K I`, `sDupD = S I I`, `seq`, `bComp = B b1 b2`, `cFlipB = C B b1 b2`, `wDiagB = W B b`, `churchIter k b`) into a `CleanLamBetaDChain`
    of exact length `combBlockChainLen b`, emitting **EXACTLY `combBlockCommCount b`** live
    `some .comm` events while preserving `CleanOpState`, `ValidNBH1LoopTrace`, `hLoop`, and all external nodes & wires! -/
private def CombBlockRedSpec (b : CombH1Block) : Prop := ∀ {net : OpNet}, CleanOpState net → ∀ (base lid : Nat) (dst dstL : PortEndpoint), base + combBlockNodeCount b ≤ net.nextId → IsCombBlockGraph net base dst b → CleanLoopGadget net lid dstL → ¬ (base ≤ lid ∧ lid < base + combBlockNodeCount b) → (∀ id sl, dst = .node id sl → ¬ (base ≤ id ∧ id < base + combBlockNodeCount b)) → (∀ id sl, dstL = .node id sl → ¬ (base ≤ id ∧ id < base + combBlockNodeCount b)) → ∃ (sched : List (Nat × Nat)) (lamOut : Nat) (xsOut : List (Nat × Nat)) (netF : OpNet) (pns : List (Option PNKind)), runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧ pns.count (some .comm) = combBlockCommCount b ∧ xsOut.length = combBlockChainLen b ∧ CleanOpState netF ∧ net.nextId ≤ netF.nextId ∧ ValidNBH1LoopTrace net sched ∧ CleanLamBetaDChain netF lamOut dst xsOut ∧ InBlockOrFresh base (combBlockNodeCount b) net.nextId lamOut ∧ (∀ x ∈ xsOut, InBlockOrFresh base (combBlockNodeCount b) net.nextId x.1 ∧ InBlockOrFresh base (combBlockNodeCount b) net.nextId x.2) ∧ CleanLoopGadget netF lid dstL ∧ (∀ nd ∈ net.nodes, ¬ (base ≤ nd.id ∧ nd.id < base + combBlockNodeCount b) → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ id sl, e.src = .node id sl → ¬ (base ≤ id ∧ id < base + combBlockNodeCount b)) → (∀ id sl, e.dst = .node id sl → ¬ (base ≤ id ∧ id < base + combBlockNodeCount b)) → e ∈ netF.wires)
private theorem combBlock_red_dupD : CombBlockRedSpec .dupD := by
  intro net hC base lid dst dstL _ hG hLoop _ _ _; rcases hG with ⟨⟨uL, huL, huLid, huLt⟩, ⟨uA, huA, huAid, huAt⟩, ⟨uD, huD, huDid, huDt, huDfp⟩, hw0, hw1, hw2, hw3, hw4⟩
  obtain ⟨uLp, _, _, _⟩ := hLoop.hasL; obtain ⟨wLpL, hwLpLm, hwLpLok⟩ := hLoop.hasWL; have hCh : BetaDChain net (.node base .p1) (.node base .p2) PosHomeo.id PosHomeo.id [(base + 2, base + 1)] := ⟨by omega, uD, huD, huDid, huDt, uA, huA, huAid, huAt, PosHomeo.id, PosHomeo.id, PosHomeo.id, hw1, hw2, hw3, pointwiseEq_refl _, by rw [huDfp]; exact PosRat.le_refl _, fun _ => ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩, fun _ h => False.elim (List.not_mem_nil h), ⟨PosHomeo.id, hw4, pointwiseEq_refl _⟩⟩; exact ⟨[], base, [(base + 2, base + 1)], net, [], rfl, rfl, rfl, hC, Nat.le_refl _, ⟨singleLoopCert hC hwLpLm hwLpLok⟩, ⟨⟨uL, huL, huLid, huLt⟩, ⟨PosHomeo.id, hw0⟩, fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨by omega, by omega⟩, hCh⟩, Or.inl ⟨Nat.le_refl _, by dsimp [combBlockNodeCount]; omega⟩, fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨Or.inl ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩, Or.inl ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩⟩, hLoop, fun _ h _ => h, fun _ h _ _ => h⟩
private theorem combBlock_red_idBlock : CombBlockRedSpec .idBlock := by
  intro net hC base lid dst dstL _ hG hLoop _ _ _; rcases hG with ⟨hL, hw0, hw1⟩
  obtain ⟨wLpL, hwLpLm, hwLpLok⟩ := hLoop.hasWL; exact ⟨[], base, [], net, [], rfl, rfl, rfl, hC, Nat.le_refl _, ⟨singleLoopCert hC hwLpLm hwLpLok⟩, ⟨hL, ⟨PosHomeo.id, hw0⟩, fun _ h => False.elim (List.not_mem_nil h), ⟨PosHomeo.id, hw1, pointwiseEq_refl _⟩⟩, Or.inl ⟨Nat.le_refl _, Nat.lt_succ_self base⟩, fun _ h => False.elim (List.not_mem_nil h), hLoop, fun _ h _ => h, fun _ h _ _ => h⟩
private theorem combBlock_red_kxiGuard : CombBlockRedSpec .kxiGuard := by
  intro net hC base lid dst dstL _ hG hLoop hLidOut hDstOut hDstLOut; rcases hG with ⟨n0, n1, n2, n3, n4, n5, n6, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, hno⟩
  have hK4 := macro_reduceKXI_step4 hC base n0 n1 n2 n3 n4 n5 n6 w0 w5 w9 w6 w7 w1 w3 w2 w4 w8 hno (fun k hk sl h => hDstOut _ sl h ⟨Nat.le_add_right _ _, by dsimp [combBlockNodeCount]; omega⟩); rcases hK4 with ⟨netF, hRun, hCF, hnidF, hTr, hLpK, hwKF, hndF, hkeepF⟩
  obtain ⟨uLp, huLp, huLpid, huLpt⟩ := hLoop.hasL; obtain ⟨wLp0, hwLp0⟩ := hLoop.hasW0; obtain ⟨wLpL, hwLpL, hwLpLok⟩ := hLoop.hasWL; have hKNo : ∀ k, 1 ≤ k → k < 7 → lid ≠ base + k := fun k h1 h2 hc => hLidOut (hc ▸ ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩)
  have hKNo0 : lid ≠ base := fun hc => hLidOut (hc ▸ ⟨Nat.le_refl _, by dsimp [combBlockNodeCount]; omega⟩)
  have hLoopF : CleanLoopGadget netF lid dstL := cleanLoopGadget_preserve hLoop
      ⟨wLp0, hkeepF _ hwLp0 (fun k h1 h2 sl => ⟨endpoint_ne_of_id_ne (hKNo k h1 h2), fun h => hDstLOut _ sl h ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩⟩) (endpoint_ne_of_id_ne hKNo0) (fun h => hDstLOut _ _ h ⟨Nat.le_refl _, by dsimp [combBlockNodeCount]; omega⟩)
        (endpoint_ne_of_id_ne hKNo0) (fun h => hDstLOut _ _ h ⟨Nat.le_refl _, by dsimp [combBlockNodeCount]; omega⟩)⟩
      (fun nd hnd hid => hndF nd hnd (fun k h1 h2 => hid ▸ hKNo k h1 h2))
      (fun e he hs hd => hkeepF e he (fun k h1 h2 sl => ⟨by rw [hs]; exact endpoint_ne_of_id_ne (hKNo k h1 h2), by rw [hd]; exact endpoint_ne_of_id_ne (hKNo k h1 h2)⟩) (by rw [hs]; exact endpoint_ne_of_id_ne hKNo0) (by rw [hd]; exact endpoint_ne_of_id_ne hKNo0)
        (by rw [hs]; exact endpoint_ne_of_id_ne hKNo0) (by rw [hd]; exact endpoint_ne_of_id_ne hKNo0))
  refine ⟨[(base + 3, base + 2), (base + 4, base + 1), (base + 6, base + 5), (net.nextId, net.nextId + 1)], base, [], netF, [none, none, none, none], hRun, rfl, rfl, hCF, by omega, hTr, ⟨hLpK.hasL, hLpK.hasW0, fun _ h => False.elim (List.not_mem_nil h), hwKF⟩, Or.inl ⟨Nat.le_refl _, by dsimp [combBlockNodeCount]; omega⟩, fun _ h => False.elim (List.not_mem_nil h), hLoopF, fun nd hnd hout => hndF nd hnd (fun k h1 h2 => (ne_of_out_range hout (by omega) (by dsimp [combBlockNodeCount]; omega)).symm), fun e he hs hd => hkeepF e he (fun k h1 h2 sl => ⟨fun h => hs _ sl h ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩, fun h => hd _ sl h ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩⟩) (fun h => hs _ _ h ⟨Nat.le_refl _, by dsimp [combBlockNodeCount]; omega⟩) (fun h => hd _ _ h ⟨Nat.le_refl _, by dsimp [combBlockNodeCount]; omega⟩)
            (fun h => hs _ _ h ⟨Nat.le_refl _, by dsimp [combBlockNodeCount]; omega⟩) (fun h => hd _ _ h ⟨Nat.le_refl _, by dsimp [combBlockNodeCount]; omega⟩)⟩
private theorem combBlock_red_cKGuard : CombBlockRedSpec .cKGuard := by
  intro net hC base lid dst dstL _ hG hLoop hLidOut hDstOut hDstLOut; rcases hG with ⟨n0, n1, hCG, hKG, n10, w0, w1, w2, w3⟩
  have hR := macro_reduceCKI hC base lid n0 n1 hCG hKG n10 w0 w1 w2 w3 hLoop hLidOut (fun k hk sl h => hDstOut _ sl h ⟨Nat.le_add_right _ _, by dsimp [combBlockNodeCount]; omega⟩) (fun k hk sl h => hDstLOut _ sl h ⟨Nat.le_add_right _ _, by dsimp [combBlockNodeCount]; omega⟩); rcases hR with ⟨sched, netF, pns, hRun, hComm, hCF, hnidF, hTr, hCh, hLoopF, hndF, hkeepF⟩
  exact ⟨sched, base + 4, [], netF, pns, hRun, hComm, rfl, hCF, hnidF, hTr, hCh, Or.inl ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩, fun _ h => False.elim (List.not_mem_nil h), hLoopF,
         hndF, fun e he hs hd => hkeepF e he (fun k hk sl => ⟨fun h => hs _ sl h ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩, fun h => hd _ sl h ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩⟩)⟩
private theorem combBlock_red_sDupD : CombBlockRedSpec .sDupD := by
  intro net hC base lid dst dstL _ hG hLoop hLidOut hDstOut hDstLOut; rcases hG with ⟨n0, n1, hSG, n9, n10, w0, w1, w2, w3, w4, w5⟩
  have hR := macro_reduceSII hC base lid n0 n1 hSG n9 n10 w0 w1 w2 w3 w4 w5 hLoop hLidOut (fun k hk sl h => hDstOut _ sl h ⟨Nat.le_add_right _ _, by dsimp [combBlockNodeCount]; omega⟩) (fun k hk sl h => hDstLOut _ sl h ⟨Nat.le_add_right _ _, by dsimp [combBlockNodeCount]; omega⟩); rcases hR with ⟨netF, hRun, hCF, hnidF, hTr, hCh, hLoopF, hndF, hkeepF⟩
  exact ⟨_, base + 4, [(base + 8, base + 5)], netF, _, hRun, rfl, rfl, hCF, by omega, hTr, hCh, Or.inl ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩, fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨Or.inl ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩, Or.inl ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩⟩,
         hLoopF, hndF, fun e he hs hd => hkeepF e he (fun k hk sl => ⟨fun h => hs _ sl h ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩, fun h => hd _ sl h ⟨by omega, by dsimp [combBlockNodeCount]; omega⟩⟩)⟩
private theorem combBlock_red_seq (b1 b2 : CombH1Block) (ih1 : CombBlockRedSpec b1) (ih2 : CombBlockRedSpec b2) : CombBlockRedSpec (.seq b1 b2) := by
  intro net hC base lid dst dstL hBound hG hLoop hLidOut hDstOut hDstLOut; let lb1 := combBlockNodeCount b1; let lb2 := combBlockNodeCount b2; let a2 := base + 2 + lb1; let len := combBlockNodeCount (.seq b1 b2); have hLenEq : combBlockNodeCount (.seq b1 b2) = 3 + lb1 + lb2 := rfl; have ha2Eq : a2 = base + 2 + lb1 := rfl; rcases hG with ⟨hLamX, hApp1, hApp2, hw0, hwIn, hw21, hw1X, hG1, hG2⟩
  have hlt_lid : lid < net.nextId := (by obtain ⟨u, hu, hid, _⟩ := hLoop.hasL; exact hid ▸ hC.wf.idLt u hu); have hlt_dst : ∀ id sl, dst = .node id sl → id < net.nextId := (hC.wf.wireLt _ hw0).2; have hlt_dstL : ∀ id sl, dstL = .node id sl → id < net.nextId := (by obtain ⟨_, hw⟩ := hLoop.hasW0; exact (hC.wf.wireLt _ hw).2); have hIH1 := ih1 hC (base + 2) lid (.node (base + 1) .p0) dstL (by omega) hG1 hLoop (out_subrange hLidOut (by omega) (by omega)) (fun _ _ h => by cases h; omega)
    (fun id sl h => out_subrange (hDstLOut id sl h) (by omega) (by omega))
  rcases hIH1 with ⟨sched1, lam1, xs1, net1, pns1, hRun1, hComm1, hLen1, hC1, hnid1, hTr1, hLam1_1, hLam1Rng, hXs1Rng, hLoop1, hnd1, hkeep1⟩; have hRun1Net : (runOpSched (fun _ => nativeBetaBridge) net sched1).1 = net1 := congrArg Prod.fst hRun1; have hG2_1 : IsCombBlockGraph net1 (a2 + 1) (.node a2 .p0) b2 := isCombBlockGraph_preserve hG2 (fun nd hnd h1 h2 => hnd1 nd hnd (by omega))
      (fun e he id sl hs h1 h2 =>
        ⟨fun hd => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; (try dsimp only [a2, lb1, lb2, len] at *); omega) (fun _ _ h => by rw [hd] at h; cases h; (try dsimp only [a2, lb1, lb2, len] at *); omega),
         fun id2 sl2 hd h3 h4 => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; (try dsimp only [a2, lb1, lb2, len] at *); omega) (fun _ _ h => by rw [hd] at h; cases h; (try dsimp only [a2, lb1, lb2, len] at *); omega)⟩)
      (fun eid h1 h2 hno => by rw [← hRun1Net]; exact (runOpSched_preserves_noAuxWires _ (by omega) hno sched1).1)
  have hIH2 := ih2 hC1 (a2 + 1) lid (.node a2 .p0) dstL (by omega) hG2_1 hLoop1 (out_subrange hLidOut (by omega) (by omega)) (fun _ _ h => by cases h; (try dsimp only [a2, lb1, lb2, len] at *); omega)
    (fun id sl h => out_subrange (hDstLOut id sl h) (by omega) (by omega))
  rcases hIH2 with ⟨sched2, lam2, xs2, net2, pns2, hRun2, hComm2, hLen2, hC2, hnid2, hTr2, hLam2_2, hLam2Rng, hXs2Rng, hLoop2, hnd2, hkeep2⟩; have hOut2 : ∀ id, id < net1.nextId → ¬ (a2 + 1 ≤ id ∧ id < a2 + 1 + lb2) → id ≠ lam2 ∧ ∀ y ∈ xs2, id ≠ y.1 ∧ id ≠ y.2 := fun id hlt ho => ⟨inBlockOrFresh_ne_of_lt hLam2Rng ho hlt, fun y hy => ⟨inBlockOrFresh_ne_of_lt (hXs2Rng y hy).1 ho hlt, inBlockOrFresh_ne_of_lt (hXs2Rng y hy).2 ho hlt⟩⟩
  have hlt1_lam : lam1 < net1.nextId := (by obtain ⟨u, hu, hid, _⟩ := hLam1_1.hasLam; exact hid ▸ hC1.wf.idLt u hu); have hlt1_xs : ∀ x ∈ xs1, x.1 < net1.nextId ∧ x.2 < net1.nextId := betaDChain_lt_nextId hC1.wf hLam1_1.chain
  have hNot2_1 : ∀ x, InBlockOrFresh (base + 2) lb1 net.nextId x → ¬ (a2 + 1 ≤ x ∧ x < a2 + 1 + lb2) := fun x hx => by
    rcases hx with ⟨_, hb⟩ | hge
    · (try dsimp only [a2, lb1, lb2, len] at *); omega
    · dsimp [a2, lb1, lb2, len] at *; omega
  have hLam1_2 : CleanLamBetaDChain net2 lam1 (.node (base + 1) .p0) xs1 := by
    obtain ⟨w10, hw10⟩ := hLam1_1.hasW0; refine comb_cleanLamBetaDChain_preserve hLam1_1 ⟨w10, hkeep2 _ hw10 (fun _ _ h => by cases h; exact hNot2_1 lam1 hLam1Rng) (fun _ _ h => by cases h; (try dsimp only [a2, lb1, lb2, len] at *); omega)⟩
      (fun nd hnd h => hnd2 nd hnd (by rcases h with h | ⟨x, hx, h | h⟩ <;> rw [h]; exact hNot2_1 _ hLam1Rng; exact hNot2_1 _ (hXs1Rng x hx).1; exact hNot2_1 _ (hXs1Rng x hx).2))
      (fun e he hs hd => hkeep2 e he (fun _ _ h => by rcases hs with hs | ⟨x, hx, sl, hs | hs⟩ <;> rw [hs] at h <;> cases h; exact hNot2_1 _ hLam1Rng; exact hNot2_1 _ (hXs1Rng x hx).1; exact hNot2_1 _ (hXs1Rng x hx).2)
        (fun _ _ h => by rcases hd with hd | ⟨x, hx, sl, hd | hd⟩ <;> rw [hd] at h <;> cases h; exact hNot2_1 _ hLam1Rng; exact hNot2_1 _ (hXs1Rng x hx).1; exact hNot2_1 _ (hXs1Rng x hx).2))
  have hKeep12Nd : ∀ nd ∈ net.nodes, ¬ (base + 2 ≤ nd.id ∧ nd.id < base + 2 + lb1) → ¬ (a2 + 1 ≤ nd.id ∧ nd.id < a2 + 1 + lb2) → nd ∈ net2.nodes := fun nd hnd h1 h2 => hnd2 nd (hnd1 nd hnd h1) h2
  have hKeep12W : ∀ e ∈ net.wires, (∀ id sl, e.src = .node id sl → ¬ (base + 2 ≤ id ∧ id < base + 2 + lb1) ∧ ¬ (a2 + 1 ≤ id ∧ id < a2 + 1 + lb2)) → (∀ id sl, e.dst = .node id sl → ¬ (base + 2 ≤ id ∧ id < base + 2 + lb1) ∧ ¬ (a2 + 1 ≤ id ∧ id < a2 + 1 + lb2)) → e ∈ net2.wires := fun e he hs hd => hkeep2 e (hkeep1 e he (fun id sl h => (hs id sl h).1) (fun id sl h => (hd id sl h).1)) (fun id sl h => (hs id sl h).2) (fun id sl h => (hd id sl h).2)
  have hLamX2 := hKeep12Nd _ hLamX (by (try dsimp only); omega) (by (try dsimp only); omega); have hApp1_2 := hKeep12Nd _ hApp1 (by (try dsimp only); omega) (by (try dsimp only); omega); have hApp2_2 := hKeep12Nd _ hApp2 (by (try dsimp only); omega) (by (try dsimp only); omega); have hw0_2 := hKeep12W _ hw0 (fun _ _ h => by cases h; exact ⟨by omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩) (fun id sl h => ⟨out_subrange (hDstOut id sl h) (by omega) (by omega), out_subrange (hDstOut id sl h) (by omega) (by omega)⟩); have hwIn_2 := hKeep12W _ hwIn (fun _ _ h => by cases h; exact ⟨by omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩) (fun _ _ h => by cases h; exact ⟨by (try dsimp only [a2, lb1, lb2, len] at *); omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩); have hw21_2 := hKeep12W _ hw21 (fun _ _ h => by cases h; exact ⟨by (try dsimp only [a2, lb1, lb2, len] at *); omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩) (fun _ _ h => by cases h; exact ⟨by omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩); have hw1X_2 := hKeep12W _ hw1X (fun _ _ h => by cases h; exact ⟨by omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩) (fun _ _ h => by cases h; exact ⟨by omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩); have hOut1 : ∀ id, id < net.nextId → ¬ (base + 2 ≤ id ∧ id < base + 2 + lb1) → id ≠ lam1 ∧ ∀ x ∈ xs1, id ≠ x.1 ∧ id ≠ x.2 := fun id hlt ho => ⟨inBlockOrFresh_ne_of_lt hLam1Rng ho hlt, fun x hx => ⟨inBlockOrFresh_ne_of_lt (hXs1Rng x hx).1 ho hlt, inBlockOrFresh_ne_of_lt (hXs1Rng x hx).2 ho hlt⟩⟩
  let gs : List (Nat × List (Nat × Nat) × Nat) := [(lam2, xs2, a2), (lam1, xs1, base + 1)]
  have hSp2 : EvalLamBetaDSpine (fun w => PointwiseEq w PosHomeo.id) net2 (.node base .p2) gs := by
    refine ⟨hLam2_2, ⟨_, hApp2_2, rfl, rfl⟩, ⟨PosHomeo.id, hw21_2, pointwiseEq_refl _⟩, hOut2 a2 (by omega) (by omega), fun _ => let p := hOut2 (base + 1) (by omega) (by omega)
              ⟨endpoint_ne_of_id_ne p.1, endpoint_ne_of_id_ne (by omega), fun y hy => ⟨endpoint_ne_of_id_ne (p.2 y hy).1, endpoint_ne_of_id_ne (p.2 y hy).2⟩⟩,
            fun y hy => by
              simp only [List.mem_singleton] at hy; subst hy; have pL := hOut2 lam1 hlt1_lam (hNot2_1 lam1 hLam1Rng); have pA := hOut1 a2 (by omega) (by omega)
              exact ⟨pL.1.symm, (hOut2 (base + 1) (by omega) (by omega)).1.symm, fun x hx => let px := hOut2 x.1 (hlt1_xs x hx).1 (hNot2_1 _ (hXs1Rng x hx).1); let px2 := hOut2 x.2 (hlt1_xs x hx).2 (hNot2_1 _ (hXs1Rng x hx).2); ⟨px.1.symm, px2.1.symm⟩, pA.1, by (try dsimp only [a2, lb1, lb2, len] at *); omega, pA.2,
                     fun y hy => ⟨(pL.2 y hy).1.symm, ((hOut2 (base + 1) (by omega) (by omega)).2 y hy).1.symm, (pL.2 y hy).2.symm, ((hOut2 (base + 1) (by omega) (by omega)).2 y hy).2.symm, fun x hx => let p1 := (hOut2 x.1 (hlt1_xs x hx).1 (hNot2_1 _ (hXs1Rng x hx).1)).2 y hy
                                              let p2 := (hOut2 x.2 (hlt1_xs x hx).2 (hNot2_1 _ (hXs1Rng x hx).2)).2 y hy
                                              ⟨p1.1.symm, p2.1.symm, p1.2.symm, p2.2.symm⟩⟩⟩, hLam1_2, ⟨_, hApp1_2, rfl, rfl⟩, ⟨PosHomeo.id, hw1X_2, pointwiseEq_refl _⟩, hOut1 (base + 1) (by omega) (by omega), fun _ => let p := hOut1 base (by omega) (by omega)
              ⟨endpoint_ne_of_id_ne p.1, endpoint_ne_of_id_ne (by omega), fun x hx => ⟨endpoint_ne_of_id_ne (p.2 x hx).1, endpoint_ne_of_id_ne (p.2 x hx).2⟩⟩, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  have hFlat := macro_flatten_evalLamBetaDSpine_any (P_in := PosHomeo.id) gs hC2 hLoop2 hSp2 hwIn_2 (fun _ => rfl)
    (fun g hg => by
      simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> try dsimp only
      · have p := hOut2 lid (by have := hlt_lid; omega) (out_subrange hLidOut (by omega) (by omega)); exact ⟨p.1, (ne_of_out_range hLidOut (by omega) (by omega)).symm, p.2⟩
      · have p := hOut1 lid hlt_lid (out_subrange hLidOut (by omega) (by omega))
        exact ⟨p.1, (ne_of_out_range hLidOut (by omega) (by omega)).symm, p.2⟩)
    (fun g hg sl => by
      simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> try dsimp only
      · have p0 := hOut2 base (by omega) (by omega); have hDL : ∀ id sl', dstL = .node id sl' → ¬ (a2 + 1 ≤ id ∧ id < a2 + 1 + lb2) ∧ id < net1.nextId := fun id sl' h => ⟨out_subrange (hDstLOut id sl' h) (by omega) (by omega), by have := hlt_dstL id sl' h; omega⟩
        exact ⟨endpoint_ne_of_id_ne p0.1, endpoint_ne_of_id_ne (by omega), fun x hx => ⟨endpoint_ne_of_id_ne (p0.2 x hx).1, endpoint_ne_of_id_ne (p0.2 x hx).2⟩, endpoint_ne_of_id_ne p0.1, endpoint_ne_of_id_ne (by omega), fun x hx => ⟨endpoint_ne_of_id_ne (p0.2 x hx).1, endpoint_ne_of_id_ne (p0.2 x hx).2⟩, inBlockOrFresh_ep_ne hLam2Rng hDL sl, fun h => hDstLOut _ _ h ⟨by (try dsimp only [a2, lb1, lb2, len] at *); omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩,
               fun x hx => ⟨inBlockOrFresh_ep_ne (hXs2Rng x hx).1 hDL sl, inBlockOrFresh_ep_ne (hXs2Rng x hx).2 hDL sl⟩⟩
      · have p0 := hOut1 base (by omega) (by omega); have hDL : ∀ id sl', dstL = .node id sl' → ¬ (base + 2 ≤ id ∧ id < base + 2 + lb1) ∧ id < net.nextId := fun id sl' h => ⟨out_subrange (hDstLOut id sl' h) (by omega) (by omega), hlt_dstL id sl' h⟩
        exact ⟨endpoint_ne_of_id_ne p0.1, endpoint_ne_of_id_ne (by omega), fun x hx => ⟨endpoint_ne_of_id_ne (p0.2 x hx).1, endpoint_ne_of_id_ne (p0.2 x hx).2⟩, endpoint_ne_of_id_ne p0.1, endpoint_ne_of_id_ne (by omega), fun x hx => ⟨endpoint_ne_of_id_ne (p0.2 x hx).1, endpoint_ne_of_id_ne (p0.2 x hx).2⟩, inBlockOrFresh_ep_ne hLam1Rng hDL sl, fun h => hDstLOut _ _ h ⟨by omega, by omega⟩, fun x hx => ⟨inBlockOrFresh_ep_ne (hXs1Rng x hx).1 hDL sl, inBlockOrFresh_ep_ne (hXs1Rng x hx).2 hDL sl⟩⟩)
  rcases hFlat with ⟨schedF, netF, pnsF, hRunF, hCommF, hCF, hnidF, hTrF, hChAll, hLoopF, hndF, hkeepF⟩; have hFlatList : gs.flatMap (fun g => g.2.1) = xs2 ++ xs1 := by simp [gs]
  rw [hFlatList] at hChAll; have hD1 : ∀ id sl', dst = .node id sl' → ¬ (base + 2 ≤ id ∧ id < base + 2 + lb1) ∧ id < net.nextId := fun id sl' h => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), hlt_dst id sl' h⟩
  have hD2 : ∀ id sl', dst = .node id sl' → ¬ (a2 + 1 ≤ id ∧ id < a2 + 1 + lb2) ∧ id < net1.nextId := fun id sl' h => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), by have := hlt_dst id sl' h; omega⟩
  refine ⟨sched1 ++ (sched2 ++ schedF), base, xs2 ++ xs1, netF, pns1 ++ (pns2 ++ pnsF), runOpSched_append_pair hRun1 (runOpSched_append_pair hRun2 hRunF), by simp only [count_comm_append, hComm1, hComm2, hCommF, Nat.add_zero]; rfl, by rw [List.length_append, hLen2, hLen1]; dsimp [combBlockChainLen]; omega, hCF, by omega, validNBH1LoopTrace_append_pair hRun1 hTr1 (validNBH1LoopTrace_append_pair hRun2 hTr2 hTrF),
          ⟨⟨_, hndF _ hLamX2 (fun g hg => by
            simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> try dsimp only
            · exact ⟨(hOut2 base (by omega) (by omega)).1, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩
            · exact ⟨(hOut1 base (by omega) (by omega)).1, by (try dsimp only); omega⟩), rfl, rfl⟩,
           ⟨PosHomeo.id, hkeepF _ hw0_2 (fun g hg sl => by
              simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> try dsimp only
              · exact ⟨endpoint_ne_of_id_ne (hOut2 base (by omega) (by omega)).1, inBlockOrFresh_ep_ne hLam2Rng hD2 sl, endpoint_ne_of_id_ne (by omega), fun h => hDstOut _ _ h ⟨by (try dsimp only [a2, lb1, lb2, len] at *); omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩⟩
              · exact ⟨endpoint_ne_of_id_ne (hOut1 base (by omega) (by omega)).1, inBlockOrFresh_ep_ne hLam1Rng hD1 sl, endpoint_ne_of_id_ne (by omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩)⟩, fun x hx => by rcases List.mem_append.mp hx with h2 | h1; exact (hOut2 base (by omega) (by omega)).2 x h2; exact (hOut1 base (by omega) (by omega)).2 x h1,
           hChAll⟩, Or.inl ⟨Nat.le_refl _, by omega⟩,
          fun x hx => by
            rcases List.mem_append.mp hx with h2 | h1
            · exact ⟨by rcases (hXs2Rng x h2).1 with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by (try dsimp only [a2, lb1, lb2, len] at *); omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩; exact Or.inr (by omega),
                     by rcases (hXs2Rng x h2).2 with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by (try dsimp only [a2, lb1, lb2, len] at *); omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩; exact Or.inr (by omega)⟩
            · exact ⟨by rcases (hXs1Rng x h1).1 with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr hge,
                     by rcases (hXs1Rng x h1).2 with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr hge⟩, hLoopF, fun nd hnd hout => hndF nd (hKeep12Nd nd hnd (out_subrange hout (by omega) (by omega)) (out_subrange hout (by omega) (by omega)))
            (fun g hg => by
              simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> try dsimp only
              · exact ⟨inBlockOrFresh_ne_of_lt hLam2Rng (out_subrange hout (by omega) (by omega)) (by have := hC.wf.idLt nd hnd; omega), (ne_of_out_range hout (by omega) (by omega)).symm⟩
              · exact ⟨inBlockOrFresh_ne_of_lt hLam1Rng (out_subrange hout (by omega) (by omega)) (hC.wf.idLt nd hnd), (ne_of_out_range hout (by omega) (by omega)).symm⟩), fun e he hs hd =>
            let hlt := hC.wf.wireLt e he
            hkeepF e (hKeep12W e he (fun id sl h => ⟨out_subrange (hs id sl h) (by omega) (by omega), out_subrange (hs id sl h) (by omega) (by omega)⟩)
              (fun id sl h => ⟨out_subrange (hd id sl h) (by omega) (by omega), out_subrange (hd id sl h) (by omega) (by omega)⟩))
              (fun g hg sl => by
                simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> try dsimp only
                · exact ⟨inBlockOrFresh_ep_ne hLam2Rng (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), by have := hlt.1 id sl' h; omega⟩) sl, inBlockOrFresh_ep_ne hLam2Rng (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), by have := hlt.2 id sl' h; omega⟩) sl,
                         fun h => hs _ _ h ⟨by (try dsimp only [a2, lb1, lb2, len] at *); omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩, fun h => hd _ _ h ⟨by (try dsimp only [a2, lb1, lb2, len] at *); omega, by (try dsimp only [a2, lb1, lb2, len] at *); omega⟩⟩
                · exact ⟨inBlockOrFresh_ep_ne hLam1Rng (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), hlt.1 id sl' h⟩) sl, inBlockOrFresh_ep_ne hLam1Rng (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), hlt.2 id sl' h⟩) sl,
                         fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩)⟩
private theorem combBlock_red_bComp (b1 b2 : CombH1Block) (ih1 : CombBlockRedSpec b1) (ih2 : CombBlockRedSpec b2) : CombBlockRedSpec (.bComp b1 b2) := by
  intro net hC base lid dst dstL hBound hG hLoop hLidOut hDstOut hDstLOut; let lb1 := combBlockNodeCount b1; let lb2 := combBlockNodeCount b2; let len := combBlockNodeCount (.bComp b1 b2); have hLenEq : len = 7 + lb1 + lb2 := rfl; rcases hG with ⟨hA0, hA1, hBG, hwOut, hw10, hG1, hG2⟩
  have hlt_lid : lid < net.nextId := (by obtain ⟨u, hu, hid, _⟩ := hLoop.hasL; exact hid ▸ hC.wf.idLt u hu); have hlt_dst : ∀ id sl, dst = .node id sl → id < net.nextId := (hC.wf.wireLt _ hwOut).2; have hlt_dstL : ∀ id sl, dstL = .node id sl → id < net.nextId := (by obtain ⟨_, hw⟩ := hLoop.hasW0; exact (hC.wf.wireLt _ hw).2); have hIH1 := ih1 hC (base + 7) lid (.node (base + 1) .p1) dstL (by omega) hG1 hLoop (out_subrange hLidOut (by omega) (by omega)) (fun _ _ h => by cases h; omega)
    (fun id sl h => out_subrange (hDstLOut id sl h) (by omega) (by omega))
  rcases hIH1 with ⟨sched1, lam1, xs1, net1, pns1, hRun1, hComm1, hLen1, hC1, hnid1, hTr1, hLam1_1, hLam1Rng, hXs1Rng, hLoop1, hnd1, hkeep1⟩; have hRun1Net : (runOpSched (fun _ => nativeBetaBridge) net sched1).1 = net1 := congrArg Prod.fst hRun1; have hG2_1 : IsCombBlockGraph net1 (base + 7 + lb1) (.node base .p1) b2 := isCombBlockGraph_preserve hG2 (fun nd hnd h1 h2 => hnd1 nd hnd (by omega))
      (fun e he id sl hs h1 h2 => ⟨fun hd => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; omega) (fun _ _ h => by rw [hd] at h; cases h; omega),
        fun id2 sl2 hd h3 h4 => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; omega) (fun _ _ h => by rw [hd] at h; cases h; omega)⟩)
      (fun eid h1 h2 hno => by rw [← hRun1Net]; exact (runOpSched_preserves_noAuxWires _ (by omega) hno sched1).1)
  have hIH2 := ih2 hC1 (base + 7 + lb1) lid (.node base .p1) dstL (by omega) hG2_1 hLoop1 (out_subrange hLidOut (by omega) (by omega)) (fun _ _ h => by cases h; omega)
    (fun id sl h => out_subrange (hDstLOut id sl h) (by omega) (by omega))
  rcases hIH2 with ⟨sched2, lam2, xs2, net2, pns2, hRun2, hComm2, hLen2, hC2, hnid2, hTr2, hLam2_2, hLam2Rng, hXs2Rng, hLoop2, hnd2, hkeep2⟩; have hlt1_lam : lam1 < net1.nextId := by obtain ⟨u, hu, hid, _⟩ := hLam1_1.hasLam; exact hid ▸ hC1.wf.idLt u hu
  have hlt1_xs : ∀ x ∈ xs1, x.1 < net1.nextId ∧ x.2 < net1.nextId := betaDChain_lt_nextId hC1.wf hLam1_1.chain; have hNot2_1 : ∀ x, InBlockOrFresh (base + 7) lb1 net.nextId x → ¬ (base + 7 + lb1 ≤ x ∧ x < base + 7 + lb1 + lb2) := fun x hx => by rcases hx with ⟨_, hb⟩ | hge <;> omega
  have hLam1_2 : CleanLamBetaDChain net2 lam1 (.node (base + 1) .p1) xs1 := by
    obtain ⟨w10, hw10⟩ := hLam1_1.hasW0; refine comb_cleanLamBetaDChain_preserve hLam1_1 ⟨w10, hkeep2 _ hw10 (fun _ _ h => by cases h; exact hNot2_1 lam1 hLam1Rng) (fun _ _ h => by cases h; omega)⟩
      (fun nd hnd h => hnd2 nd hnd (by rcases h with h | ⟨x, hx, h | h⟩ <;> rw [h]; exact hNot2_1 _ hLam1Rng; exact hNot2_1 _ (hXs1Rng x hx).1; exact hNot2_1 _ (hXs1Rng x hx).2))
      (fun e he hs hd => hkeep2 e he (fun _ _ h => by rcases hs with hs | ⟨x, hx, sl, hs | hs⟩ <;> rw [hs] at h <;> cases h; exact hNot2_1 _ hLam1Rng; exact hNot2_1 _ (hXs1Rng x hx).1; exact hNot2_1 _ (hXs1Rng x hx).2)
        (fun _ _ h => by rcases hd with hd | ⟨x, hx, sl, hd | hd⟩ <;> rw [hd] at h <;> cases h; exact hNot2_1 _ hLam1Rng; exact hNot2_1 _ (hXs1Rng x hx).1; exact hNot2_1 _ (hXs1Rng x hx).2))
  have hKeep12Nd : ∀ nd ∈ net.nodes, ¬ (base + 7 ≤ nd.id ∧ nd.id < base + 7 + lb1) → ¬ (base + 7 + lb1 ≤ nd.id ∧ nd.id < base + 7 + lb1 + lb2) → nd ∈ net2.nodes := fun nd hnd h1 h2 => hnd2 nd (hnd1 nd hnd h1) h2
  have hKeep12W : ∀ e ∈ net.wires, (∀ id sl, e.src = .node id sl → ¬ (base + 7 ≤ id ∧ id < base + 7 + lb1) ∧ ¬ (base + 7 + lb1 ≤ id ∧ id < base + 7 + lb1 + lb2)) → (∀ id sl, e.dst = .node id sl → ¬ (base + 7 ≤ id ∧ id < base + 7 + lb1) ∧ ¬ (base + 7 + lb1 ≤ id ∧ id < base + 7 + lb1 + lb2)) → e ∈ net2.wires := fun e he hs hd => hkeep2 e (hkeep1 e he (fun id sl h => (hs id sl h).1) (fun id sl h => (hd id sl h).1)) (fun id sl h => (hs id sl h).2) (fun id sl h => (hd id sl h).2)
  have hBG_2 : HasBGraph net2 (base + 2) (.node (base + 1) .p0) := hasBGraph_preserve hBG (fun nd hnd h1 h2 => hKeep12Nd nd hnd (by omega) (by omega))
      (fun e he id sl hs h1 h2 => ⟨fun hd => hKeep12W e he (fun _ _ h => by rw [hs] at h; cases h; exact ⟨by omega, by omega⟩) (fun _ _ h => by rw [hd] at h; cases h; exact ⟨by omega, by omega⟩),
        fun id2 sl2 hd h3 h4 => hKeep12W e he (fun _ _ h => by rw [hs] at h; cases h; exact ⟨by omega, by omega⟩) (fun _ _ h => by rw [hd] at h; cases h; exact ⟨by omega, by omega⟩)⟩)
  have hOut1 : ∀ id, id < net.nextId → ¬ (base + 7 ≤ id ∧ id < base + 7 + lb1) → id ≠ lam1 ∧ ∀ x ∈ xs1, id ≠ x.1 ∧ id ≠ x.2 := fun id hlt ho => ⟨inBlockOrFresh_ne_of_lt hLam1Rng ho hlt, fun x hx => ⟨inBlockOrFresh_ne_of_lt (hXs1Rng x hx).1 ho hlt, inBlockOrFresh_ne_of_lt (hXs1Rng x hx).2 ho hlt⟩⟩
  have hOut2 : ∀ id, id < net1.nextId → ¬ (base + 7 + lb1 ≤ id ∧ id < base + 7 + lb1 + lb2) → id ≠ lam2 ∧ ∀ y ∈ xs2, id ≠ y.1 ∧ id ≠ y.2 := fun id hlt ho => ⟨inBlockOrFresh_ne_of_lt hLam2Rng ho hlt, fun y hy => ⟨inBlockOrFresh_ne_of_lt (hXs2Rng y hy).1 ho hlt, inBlockOrFresh_ne_of_lt (hXs2Rng y hy).2 ho hlt⟩⟩
  have hRB := macro_reduceB_on_two_chains hC2 (b := base + 2) (a1 := base + 1) (a2 := base)
    hBG_2 ⟨_, hKeep12Nd _ hA1 (by (try dsimp only); omega) (by (try dsimp only); omega), rfl, rfl⟩
    ⟨_, hKeep12Nd _ hA0 (by (try dsimp only); omega) (by (try dsimp only); omega), rfl, rfl⟩
    ⟨PosHomeo.id, hKeep12W _ hw10 (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩)⟩
    ⟨PosHomeo.id, hKeep12W _ hwOut (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩) (fun id sl h => ⟨out_subrange (hDstOut id sl h) (by omega) (by omega), out_subrange (hDstOut id sl h) (by omega) (by omega)⟩)⟩
    hLam1_2 hLam2_2 hLoop2 (by omega)
    (fun k hk =>
      let p1 := hOut1 (base + 2 + k) (by omega) (by omega); let p2 := hOut2 (base + 2 + k) (by omega) (by omega)
      ⟨by omega, by omega, ne_of_out_range hLidOut (by omega) (by omega), p1.1, p1.2, p2.1, p2.2⟩)
    ⟨ne_of_out_range hLidOut (by omega) (by omega), ne_of_out_range hLidOut (by omega) (by omega), (hOut1 (base + 1) (by omega) (by omega)).1, (hOut1 (base + 1) (by omega) (by omega)).2, (hOut2 (base + 1) (by omega) (by omega)).1, (hOut2 (base + 1) (by omega) (by omega)).2, (hOut1 base (by omega) (by omega)).1, (hOut1 base (by omega) (by omega)).2,
     (hOut2 base (by omega) (by omega)).1, (hOut2 base (by omega) (by omega)).2⟩
    ⟨(hOut1 lid hlt_lid (out_subrange hLidOut (by omega) (by omega))).1, (hOut1 lid hlt_lid (out_subrange hLidOut (by omega) (by omega))).2,
     (hOut2 lid (by omega) (out_subrange hLidOut (by omega) (by omega))).1, (hOut2 lid (by omega) (out_subrange hLidOut (by omega) (by omega))).2⟩
    ⟨(hOut2 lam1 hlt1_lam (hNot2_1 _ hLam1Rng)).1, fun x hx => ⟨(hOut2 x.1 (hlt1_xs x hx).1 (hNot2_1 _ (hXs1Rng x hx).1)).1.symm, (hOut2 x.2 (hlt1_xs x hx).2 (hNot2_1 _ (hXs1Rng x hx).2)).1.symm⟩, (hOut2 lam1 hlt1_lam (hNot2_1 _ hLam1Rng)).2, fun x hx y hy => let p1 := (hOut2 x.1 (hlt1_xs x hx).1 (hNot2_1 _ (hXs1Rng x hx).1)).2 y hy; let p2 := (hOut2 x.2 (hlt1_xs x hx).2 (hNot2_1 _ (hXs1Rng x hx).2)).2 y hy; ⟨p1.1, p1.2, p2.1, p2.2⟩⟩
    (fun sl =>
      let hD1 := fun id sl' (h : dst = .node id sl') => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), hlt_dst id sl' h⟩
      let hD2 := fun id sl' (h : dst = .node id sl') => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), by have := hlt_dst id sl' h; omega⟩
      ⟨fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun k hk h => hDstOut _ _ h ⟨by omega, by omega⟩, inBlockOrFresh_ep_ne hLam1Rng hD1 sl, fun x hx => ⟨inBlockOrFresh_ep_ne (hXs1Rng x hx).1 hD1 sl, inBlockOrFresh_ep_ne (hXs1Rng x hx).2 hD1 sl⟩, inBlockOrFresh_ep_ne hLam2Rng hD2 sl, fun y hy => ⟨inBlockOrFresh_ep_ne (hXs2Rng y hy).1 hD2 sl, inBlockOrFresh_ep_ne (hXs2Rng y hy).2 hD2 sl⟩⟩)
    (fun sl =>
      let hD1 := fun id sl' (h : dstL = .node id sl') => ⟨out_subrange (hDstLOut id sl' h) (by omega) (by omega), hlt_dstL id sl' h⟩
      let hD2 := fun id sl' (h : dstL = .node id sl') => ⟨out_subrange (hDstLOut id sl' h) (by omega) (by omega), by have := hlt_dstL id sl' h; omega⟩
      ⟨fun h => hDstLOut _ _ h ⟨by omega, by omega⟩, fun h => hDstLOut _ _ h ⟨by omega, by omega⟩, fun k hk h => hDstLOut _ _ h ⟨by omega, by omega⟩, inBlockOrFresh_ep_ne hLam1Rng hD1 sl, fun x hx => ⟨inBlockOrFresh_ep_ne (hXs1Rng x hx).1 hD1 sl, inBlockOrFresh_ep_ne (hXs1Rng x hx).2 hD1 sl⟩, inBlockOrFresh_ep_ne hLam2Rng hD2 sl, fun y hy => ⟨inBlockOrFresh_ep_ne (hXs2Rng y hy).1 hD2 sl, inBlockOrFresh_ep_ne (hXs2Rng y hy).2 hD2 sl⟩⟩)
  rcases hRB with ⟨schedB, netF, pnsB, hRunB, hCommB, hCF, hnidF, hTrB, hChF, hLoopF, hndB, hkeepB⟩
  refine ⟨sched1 ++ (sched2 ++ schedB), base + 4, xs2 ++ xs1, netF, pns1 ++ (pns2 ++ pnsB), runOpSched_append_pair hRun1 (runOpSched_append_pair hRun2 hRunB), by simp only [count_comm_append, hComm1, hComm2, hCommB, Nat.add_zero]; rfl, by rw [List.length_append, hLen2, hLen1]; dsimp [combBlockChainLen]; omega, hCF, by omega, validNBH1LoopTrace_append_pair hRun1 hTr1 (validNBH1LoopTrace_append_pair hRun2 hTr2 hTrB), hChF, Or.inl ⟨by omega, by omega⟩,
          fun x hx => by
            rcases List.mem_append.mp hx with h2 | h1
            · exact ⟨by rcases (hXs2Rng x h2).1 with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr (by omega),
                     by rcases (hXs2Rng x h2).2 with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr (by omega)⟩
            · exact ⟨by rcases (hXs1Rng x h1).1 with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr hge,
                     by rcases (hXs1Rng x h1).2 with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr hge⟩, hLoopF, fun nd hnd hout =>
            let hlt := hC.wf.idLt nd hnd
            hndB nd (hKeep12Nd nd hnd (out_subrange hout (by omega) (by omega)) (out_subrange hout (by omega) (by omega))) (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm (hOut1 nd.id hlt (out_subrange hout (by omega) (by omega))).1 (hOut2 nd.id (by omega) (out_subrange hout (by omega) (by omega))).1, fun e he hs hd =>
            let hlt := hC.wf.wireLt e he
            hkeepB e (hKeep12W e he (fun id sl h => ⟨out_subrange (hs id sl h) (by omega) (by omega), out_subrange (hs id sl h) (by omega) (by omega)⟩)
              (fun id sl h => ⟨out_subrange (hd id sl h) (by omega) (by omega), out_subrange (hd id sl h) (by omega) (by omega)⟩))
              (fun sl =>
                ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, inBlockOrFresh_ep_ne hLam1Rng (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), hlt.1 id sl' h⟩) sl, inBlockOrFresh_ep_ne hLam1Rng (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), hlt.2 id sl' h⟩) sl, inBlockOrFresh_ep_ne hLam2Rng (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), by have := hlt.1 id sl' h; omega⟩) sl,
                 inBlockOrFresh_ep_ne hLam2Rng (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), by have := hlt.2 id sl' h; omega⟩) sl⟩)⟩
private theorem combBlock_red_cFlipB (b1 b2 : CombH1Block) (ih1 : CombBlockRedSpec b1) (ih2 : CombBlockRedSpec b2) : CombBlockRedSpec (.cFlipB b1 b2) := by
  intro net hC base lid dst dstL hBound hG hLoop hLidOut hDstOut hDstLOut; let lb1 := combBlockNodeCount b1; let lb2 := combBlockNodeCount b2; let len := combBlockNodeCount (.cFlipB b1 b2); have hLenEq : len = 13 + lb1 + lb2 := rfl; rcases hG with ⟨hA0, hA1, hA2, hCG, hBG, hwOut, hw10, hw21, hG1, hG2⟩
  have hlt_lid : lid < net.nextId := (by obtain ⟨u, hu, hid, _⟩ := hLoop.hasL; exact hid ▸ hC.wf.idLt u hu); have hlt_dst : ∀ id sl, dst = .node id sl → id < net.nextId := (hC.wf.wireLt _ hwOut).2; have hlt_dstL : ∀ id sl, dstL = .node id sl → id < net.nextId := (by obtain ⟨_, hw⟩ := hLoop.hasW0; exact (hC.wf.wireLt _ hw).2); have hIH1 := ih1 hC (base + 13) lid (.node (base + 1) .p1) dstL (by omega) hG1 hLoop (out_subrange hLidOut (by omega) (by omega)) (fun _ _ h => by cases h; omega)
    (fun id sl h => out_subrange (hDstLOut id sl h) (by omega) (by omega))
  rcases hIH1 with ⟨sched1, lam1, xs1, net1, pns1, hRun1, hComm1, hLen1, hC1, hnid1, hTr1, hLam1_1, hLam1Rng, hXs1Rng, hLoop1, hnd1, hkeep1⟩; have hRun1Net : (runOpSched (fun _ => nativeBetaBridge) net sched1).1 = net1 := congrArg Prod.fst hRun1; have hG2_1 : IsCombBlockGraph net1 (base + 13 + lb1) (.node base .p1) b2 := isCombBlockGraph_preserve hG2 (fun nd hnd h1 h2 => hnd1 nd hnd (by omega))
      (fun e he id sl hs h1 h2 => ⟨fun hd => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; omega) (fun _ _ h => by rw [hd] at h; cases h; omega),
        fun id2 sl2 hd h3 h4 => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; omega) (fun _ _ h => by rw [hd] at h; cases h; omega)⟩)
      (fun eid h1 h2 hno => by rw [← hRun1Net]; exact (runOpSched_preserves_noAuxWires _ (by omega) hno sched1).1)
  have hIH2 := ih2 hC1 (base + 13 + lb1) lid (.node base .p1) dstL (by omega) hG2_1 hLoop1 (out_subrange hLidOut (by omega) (by omega)) (fun _ _ h => by cases h; omega)
    (fun id sl h => out_subrange (hDstLOut id sl h) (by omega) (by omega))
  rcases hIH2 with ⟨sched2, lam2, xs2, net2, pns2, hRun2, hComm2, hLen2, hC2, hnid2, hTr2, hLam2_2, hLam2Rng, hXs2Rng, hLoop2, hnd2, hkeep2⟩; have hlt1_lam : lam1 < net1.nextId := by obtain ⟨u, hu, hid, _⟩ := hLam1_1.hasLam; exact hid ▸ hC1.wf.idLt u hu
  have hlt1_xs : ∀ x ∈ xs1, x.1 < net1.nextId ∧ x.2 < net1.nextId := betaDChain_lt_nextId hC1.wf hLam1_1.chain; have hNot2_1 : ∀ x, InBlockOrFresh (base + 13) lb1 net.nextId x → ¬ (base + 13 + lb1 ≤ x ∧ x < base + 13 + lb1 + lb2) := fun x hx => by rcases hx with ⟨_, hb⟩ | hge <;> omega
  have hKeep12Nd : ∀ nd ∈ net.nodes, ¬ (base + 13 ≤ nd.id ∧ nd.id < base + 13 + lb1) → ¬ (base + 13 + lb1 ≤ nd.id ∧ nd.id < base + 13 + lb1 + lb2) → nd ∈ net2.nodes := fun nd hnd h1 h2 => hnd2 nd (hnd1 nd hnd h1) h2
  have hKeep12W : ∀ e ∈ net.wires, (∀ id sl, e.src = .node id sl → ¬ (base + 13 ≤ id ∧ id < base + 13 + lb1) ∧ ¬ (base + 13 + lb1 ≤ id ∧ id < base + 13 + lb1 + lb2)) → (∀ id sl, e.dst = .node id sl → ¬ (base + 13 ≤ id ∧ id < base + 13 + lb1) ∧ ¬ (base + 13 + lb1 ≤ id ∧ id < base + 13 + lb1 + lb2)) → e ∈ net2.wires := fun e he hs hd => hkeep2 e (hkeep1 e he (fun id sl h => (hs id sl h).1) (fun id sl h => (hd id sl h).1)) (fun id sl h => (hs id sl h).2) (fun id sl h => (hd id sl h).2)
  have hOut1 : ∀ id, id < net.nextId → ¬ (base + 13 ≤ id ∧ id < base + 13 + lb1) → id ≠ lam1 ∧ ∀ x ∈ xs1, id ≠ x.1 ∧ id ≠ x.2 := fun id hlt ho => ⟨inBlockOrFresh_ne_of_lt hLam1Rng ho hlt, fun x hx => ⟨inBlockOrFresh_ne_of_lt (hXs1Rng x hx).1 ho hlt, inBlockOrFresh_ne_of_lt (hXs1Rng x hx).2 ho hlt⟩⟩
  have hOut2 : ∀ id, id < net1.nextId → ¬ (base + 13 + lb1 ≤ id ∧ id < base + 13 + lb1 + lb2) → id ≠ lam2 ∧ ∀ y ∈ xs2, id ≠ y.1 ∧ id ≠ y.2 := fun id hlt ho => ⟨inBlockOrFresh_ne_of_lt hLam2Rng ho hlt, fun y hy => ⟨inBlockOrFresh_ne_of_lt (hXs2Rng y hy).1 ho hlt, inBlockOrFresh_ne_of_lt (hXs2Rng y hy).2 ho hlt⟩⟩
  have hCG_2 := hasCGraph_preserve hCG (fun nd hnd h1 h2 => hKeep12Nd nd hnd (by omega) (by omega))
    (fun e he id sl hs h1 h2 => ⟨fun hd => hKeep12W e he (fun _ _ h => by rw [hs] at h; cases h; exact ⟨by omega, by omega⟩) (fun _ _ h => by rw [hd] at h; cases h; exact ⟨by omega, by omega⟩),
      fun id2 sl2 hd h3 h4 => hKeep12W e he (fun _ _ h => by rw [hs] at h; cases h; exact ⟨by omega, by omega⟩) (fun _ _ h => by rw [hd] at h; cases h; exact ⟨by omega, by omega⟩)⟩)
  have hBG_2 := hasBGraph_preserve hBG (fun nd hnd h1 h2 => hKeep12Nd nd hnd (by omega) (by omega))
    (fun e he id sl hs h1 h2 => ⟨fun hd => hKeep12W e he (fun _ _ h => by rw [hs] at h; cases h; exact ⟨by omega, by omega⟩) (fun _ _ h => by rw [hd] at h; cases h; exact ⟨by omega, by omega⟩),
      fun id2 sl2 hd h3 h4 => hKeep12W e he (fun _ _ h => by rw [hs] at h; cases h; exact ⟨by omega, by omega⟩) (fun _ _ h => by rw [hd] at h; cases h; exact ⟨by omega, by omega⟩)⟩)
  rcases hCG_2 with ⟨hC0, hC1', hC2', hC3', hC4', hwC0, hw76, hw65, hw57, hw54, hw46, hw43, hw37⟩; rcases hBG_2 with ⟨hB0, hB1, hB2, hB3, hB4, ⟨wB0, hwB0⟩, hwB43, hwB32, hwB24, hwB21, hwB14, hwB10, hwB03⟩; obtain ⟨wL10, hwL10⟩ := hLam1_1.hasW0; obtain ⟨wL20, hwL20⟩ := hLam2_2.hasW0; obtain ⟨wLpL2, hwLpL2, hwLpLok2⟩ := hLoop2.hasWL; have hwL10_2 := hkeep2 _ hwL10 (fun _ _ h => by cases h; exact hNot2_1 lam1 hLam1Rng) (fun _ _ h => by cases h; omega); have hLidNe : ∀ k < 13, base + k ≠ lid := fun k hk => ne_of_out_range hLidOut (by omega) (by omega)
  have hS3 := step_beta_clean hC2 (base + 3) (base + 2) _ _ ⟨.node (base + 3) .p0, .node (base + 2) .p0, PosHomeo.id⟩
    hC0 (hKeep12Nd _ hA2 (by (try dsimp only); omega) (by (try dsimp only); omega)) hwC0 rfl rfl rfl rfl rfl rfl
    hw37 hw43 hwB0 (hKeep12W _ hw21 (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
  rcases hS3 with ⟨hfu3, hfv3, hfm3, hpn3, hC3, hnid3, hnd3, hwB0_7, hw4_1, hkeep3⟩; have hk3 := step_beta_clean_keep hkeep3; generalize hnet3 : (stepOpNet (fun _ => nativeBetaBridge) net2 (base + 3) (base + 2)).1 = net3 at *
  have hV3 : ValidNBH1StepLoop net2 (singleLoopCert hC2 hwLpL2 hwLpLok2) (base + 3) (base + 2) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu3 hfv3 hfm3 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLidNe 3 (by decide), hLidNe 2 (by decide)]
  have hwLpL3 := hk3 _ hwLpL2 (ep4_w (hLidNe 3 (by decide)).symm (hLidNe 3 (by decide)).symm (hLidNe 2 (by decide)).symm (hLidNe 2 (by decide)).symm); have hS4 := step_beta_clean hC3 (base + 4) (base + 1) _ _ ⟨.node (base + 4) .p0, .node (base + 1) .p0, _⟩ ((hnd3 _).mpr ⟨hC1', (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd3 _).mpr ⟨hKeep12Nd _ hA1 (by (try dsimp only); omega) (by (try dsimp only); omega), (by (try dsimp only); omega), (by (try dsimp only); omega)⟩)
    hw4_1 rfl rfl rfl rfl rfl rfl
    (hk3 _ hw46 (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk3 _ hw54 (ep4_w (by omega) (by omega) (by omega) (by omega)))
    (hk3 _ hwL10_2 (ep4_w (hOut1 (base + 3) (by omega) (by omega)).1.symm (by (try dsimp only); omega) (hOut1 (base + 2) (by omega) (by omega)).1.symm (by (try dsimp only); omega)))
    (hk3 _ (hKeep12W _ hw10 (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩)) (ep4_w (by omega) (by omega) (by omega) (by omega)))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
    (ep4_s (hOut1 (base + 4) (by omega) (by omega)).1.symm (hOut1 (base + 1) (by omega) (by omega)).1.symm) (ep4_s (by omega) (by omega))
  rcases hS4 with ⟨hfu4, hfv4, hfm4, hpn4, hC4, hnid4, hnd4, hwL1_6, hw5_0, hkeep4⟩; have hk4 := step_beta_clean_keep hkeep4; generalize hnet4 : (stepOpNet (fun _ => nativeBetaBridge) net3 (base + 4) (base + 1)).1 = net4 at *
  have hV4 : ValidNBH1StepLoop net3 (singleLoopCert hC3 hwLpL3 hwLpLok2) (base + 4) (base + 1) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu4 hfv4 hfm4 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLidNe 4 (by decide), hLidNe 1 (by decide)]
  have hwLpL4 := hk4 _ hwLpL3 (ep4_w (hLidNe 4 (by decide)).symm (hLidNe 4 (by decide)).symm (hLidNe 1 (by decide)).symm (hLidNe 1 (by decide)).symm); have hS5 := step_beta_clean hC4 (base + 5) base _ _ ⟨.node (base + 5) .p0, .node base .p0, _⟩ ((hnd4 _).mpr ⟨(hnd3 _).mpr ⟨hC2', (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd4 _).mpr ⟨(hnd3 _).mpr ⟨hKeep12Nd _ hA0 (by (try dsimp only); omega) (by (try dsimp only); omega), (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩)
    hw5_0 rfl rfl rfl rfl rfl rfl
    (hk4 _ (hk3 _ hw57 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk4 _ (hk3 _ hw65 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega)))
    (hk4 _ (hk3 _ hwL20 (ep4_w (hOut2 (base + 3) (by omega) (by omega)).1.symm (by (try dsimp only); omega) (hOut2 (base + 2) (by omega) (by omega)).1.symm (by (try dsimp only); omega)))
      (ep4_w (hOut2 (base + 4) (by omega) (by omega)).1.symm (by (try dsimp only); omega) (hOut2 (base + 1) (by omega) (by omega)).1.symm (by (try dsimp only); omega)))
    (hk4 _ (hk3 _ (hKeep12W _ hwOut (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩) (fun id sl h => ⟨out_subrange (hDstOut id sl h) (by omega) (by omega), out_subrange (hDstOut id sl h) (by omega) (by omega)⟩))
      (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩))
      (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
    (ep4_s (hOut2 (base + 5) (by omega) (by omega)).1.symm (hOut2 base (by omega) (by omega)).1.symm)
    ⟨fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩
  rcases hS5 with ⟨hfu5, hfv5, hfm5, hpn5, hC5, hnid5, hnd5, hwL2_7, hw6_dst, hkeep5⟩; have hk5 := step_beta_clean_keep hkeep5; generalize hnet5 : (stepOpNet (fun _ => nativeBetaBridge) net4 (base + 5) base).1 = net5 at *
  have hV5 : ValidNBH1StepLoop net4 (singleLoopCert hC4 hwLpL4 hwLpLok2) (base + 5) base := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu5 hfv5 hfm5 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLidNe 5 (by decide), show base ≠ lid from by simpa using hLidNe 0 (by decide)]
  have hKeep35Nd : ∀ nd ∈ net2.nodes, ¬ (base ≤ nd.id ∧ nd.id < base + 6) → nd ∈ net5.nodes := fun nd hnd ho =>
    (hnd5 nd).mpr ⟨(hnd4 nd).mpr ⟨(hnd3 nd).mpr ⟨hnd, ne_of_out_range ho (by omega) (by omega) |>.symm, ne_of_out_range ho (by omega) (by omega) |>.symm⟩,
      ne_of_out_range ho (by omega) (by omega) |>.symm, ne_of_out_range ho (by omega) (by omega) |>.symm⟩,
      ne_of_out_range ho (by omega) (by omega) |>.symm, ne_of_out_range ho (by omega) (by omega) |>.symm⟩
  have hKeep35W : ∀ e ∈ net2.wires, (∀ id sl, e.src = .node id sl → ¬ (base ≤ id ∧ id < base + 6)) → (∀ id sl, e.dst = .node id sl → ¬ (base ≤ id ∧ id < base + 6)) → e ∈ net5.wires := fun e he hs hd =>
    hk5 e (hk4 e (hk3 e he (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩))
      (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩))
      (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩)
  have hBG_5 : HasBGraph net5 (base + 8) (.node (base + 7) .p0) :=
    ⟨hKeep35Nd _ hB0 (by (try dsimp only); omega), hKeep35Nd _ hB1 (by (try dsimp only); omega), hKeep35Nd _ hB2 (by (try dsimp only); omega), hKeep35Nd _ hB3 (by (try dsimp only); omega), hKeep35Nd _ hB4 (by (try dsimp only); omega), ⟨_, hk5 _ (hk4 _ hwB0_7 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))⟩, hKeep35W _ hwB43 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega), hKeep35W _ hwB32 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega), hKeep35W _ hwB24 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega), hKeep35W _ hwB21 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega), hKeep35W _ hwB14 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega), hKeep35W _ hwB10 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega),
     hKeep35W _ hwB03 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega)⟩
  have hLoop5 : CleanLoopGadget net5 lid dstL := by
    obtain ⟨wLp0_2, hwLp0_2⟩ := hLoop2.hasW0; exact cleanLoopGadget_preserve hLoop2
      ⟨wLp0_2, hKeep35W _ hwLp0_2 (fun _ _ h => by cases h; exact out_subrange hLidOut (by omega) (by omega))
        (fun id sl h => out_subrange (hDstLOut id sl h) (by omega) (by omega))⟩
      (fun nd hnd hid => hKeep35Nd nd hnd (hid ▸ out_subrange hLidOut (by omega) (by omega)))
      (fun e he hs hd => hKeep35W e he (fun _ _ h => by rw [hs] at h; cases h; exact out_subrange hLidOut (by omega) (by omega))
        (fun _ _ h => by rw [hd] at h; cases h; exact out_subrange hLidOut (by omega) (by omega)))
  have hNot06_1 : ∀ x, InBlockOrFresh (base + 13) lb1 net.nextId x → ¬ (base ≤ x ∧ x < base + 6) := fun x hx => by rcases hx with ⟨_, _⟩ | hge <;> omega
  have hNot06_2 : ∀ x, InBlockOrFresh (base + 13 + lb1) lb2 net1.nextId x → ¬ (base ≤ x ∧ x < base + 6) := fun x hx => by rcases hx with ⟨_, _⟩ | hge <;> omega
  have hLam1_5 : CleanLamBetaDChain net5 lam1 (.node (base + 6) .p1) xs1 := comb_cleanLamBetaDChain_preserve hLam1_1 ⟨_, hk5 _ hwL1_6 (ep4_w (hOut1 (base + 5) (by omega) (by omega)).1.symm (by omega) (hOut1 base (by omega) (by omega)).1.symm (by omega))⟩
      (fun nd hnd h => hKeep35Nd nd (hnd2 nd hnd (by rcases h with h | ⟨x, hx, h | h⟩ <;> rw [h]; exact hNot2_1 _ hLam1Rng; exact hNot2_1 _ (hXs1Rng x hx).1; exact hNot2_1 _ (hXs1Rng x hx).2))
        (by rcases h with h | ⟨x, hx, h | h⟩ <;> rw [h]; exact hNot06_1 _ hLam1Rng; exact hNot06_1 _ (hXs1Rng x hx).1; exact hNot06_1 _ (hXs1Rng x hx).2))
      (fun e he hs hd => hKeep35W e (hkeep2 e he (fun _ _ h => by rcases hs with hs | ⟨x, hx, sl, hs | hs⟩ <;> rw [hs] at h <;> cases h; exact hNot2_1 _ hLam1Rng; exact hNot2_1 _ (hXs1Rng x hx).1; exact hNot2_1 _ (hXs1Rng x hx).2)
        (fun _ _ h => by rcases hd with hd | ⟨x, hx, sl, hd | hd⟩ <;> rw [hd] at h <;> cases h; exact hNot2_1 _ hLam1Rng; exact hNot2_1 _ (hXs1Rng x hx).1; exact hNot2_1 _ (hXs1Rng x hx).2))
        (fun _ _ h => by rcases hs with hs | ⟨x, hx, sl, hs | hs⟩ <;> rw [hs] at h <;> cases h; exact hNot06_1 _ hLam1Rng; exact hNot06_1 _ (hXs1Rng x hx).1; exact hNot06_1 _ (hXs1Rng x hx).2)
        (fun _ _ h => by rcases hd with hd | ⟨x, hx, sl, hd | hd⟩ <;> rw [hd] at h <;> cases h; exact hNot06_1 _ hLam1Rng; exact hNot06_1 _ (hXs1Rng x hx).1; exact hNot06_1 _ (hXs1Rng x hx).2))
  have hLam2_5 : CleanLamBetaDChain net5 lam2 (.node (base + 7) .p1) xs2 := comb_cleanLamBetaDChain_preserve hLam2_2 ⟨_, hwL2_7⟩ (fun nd hnd h => hKeep35Nd nd hnd (by rcases h with h | ⟨x, hx, h | h⟩ <;> rw [h]; exact hNot06_2 _ hLam2Rng; exact hNot06_2 _ (hXs2Rng x hx).1; exact hNot06_2 _ (hXs2Rng x hx).2))
      (fun e he hs hd => hKeep35W e he (fun _ _ h => by rcases hs with hs | ⟨x, hx, sl, hs | hs⟩ <;> rw [hs] at h <;> cases h; exact hNot06_2 _ hLam2Rng; exact hNot06_2 _ (hXs2Rng x hx).1; exact hNot06_2 _ (hXs2Rng x hx).2)
        (fun _ _ h => by rcases hd with hd | ⟨x, hx, sl, hd | hd⟩ <;> rw [hd] at h <;> cases h; exact hNot06_2 _ hLam2Rng; exact hNot06_2 _ (hXs2Rng x hx).1; exact hNot06_2 _ (hXs2Rng x hx).2))
  have hRB := macro_reduceB_on_two_chains hC5 (b := base + 8) (a1 := base + 7) (a2 := base + 6)
    hBG_5 ⟨_, hKeep35Nd _ hC4' (by (try dsimp only); omega), rfl, rfl⟩
    ⟨_, hKeep35Nd _ hC3' (by (try dsimp only); omega), rfl, rfl⟩
    ⟨PosHomeo.id, hKeep35W _ hw76 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega)⟩
    ⟨_, hw6_dst⟩ hLam2_5 hLam1_5 hLoop5 (by omega)
    (fun k hk =>
      let p1 := hOut1 (base + 8 + k) (by omega) (by omega); let p2 := hOut2 (base + 8 + k) (by omega) (by omega)
      ⟨by omega, by omega, ne_of_out_range hLidOut (by omega) (by omega), p2.1, p2.2, p1.1, p1.2⟩)
    ⟨ne_of_out_range hLidOut (by omega) (by omega), ne_of_out_range hLidOut (by omega) (by omega), (hOut2 (base + 7) (by omega) (by omega)).1, (hOut2 (base + 7) (by omega) (by omega)).2, (hOut1 (base + 7) (by omega) (by omega)).1, (hOut1 (base + 7) (by omega) (by omega)).2, (hOut2 (base + 6) (by omega) (by omega)).1, (hOut2 (base + 6) (by omega) (by omega)).2,
     (hOut1 (base + 6) (by omega) (by omega)).1, (hOut1 (base + 6) (by omega) (by omega)).2⟩
    ⟨(hOut2 lid (by omega) (out_subrange hLidOut (by omega) (by omega))).1, (hOut2 lid (by omega) (out_subrange hLidOut (by omega) (by omega))).2,
     (hOut1 lid hlt_lid (out_subrange hLidOut (by omega) (by omega))).1, (hOut1 lid hlt_lid (out_subrange hLidOut (by omega) (by omega))).2⟩
    ⟨(hOut2 lam1 hlt1_lam (hNot2_1 _ hLam1Rng)).1.symm, fun y hy => ⟨((hOut2 lam1 hlt1_lam (hNot2_1 _ hLam1Rng)).2 y hy).1, ((hOut2 lam1 hlt1_lam (hNot2_1 _ hLam1Rng)).2 y hy).2⟩, fun x hx => ⟨(hOut2 x.1 (hlt1_xs x hx).1 (hNot2_1 _ (hXs1Rng x hx).1)).1.symm, (hOut2 x.2 (hlt1_xs x hx).2 (hNot2_1 _ (hXs1Rng x hx).2)).1.symm⟩, fun y hy x hx => let p1 := (hOut2 x.1 (hlt1_xs x hx).1 (hNot2_1 _ (hXs1Rng x hx).1)).2 y hy; let p2 := (hOut2 x.2 (hlt1_xs x hx).2 (hNot2_1 _ (hXs1Rng x hx).2)).2 y hy; ⟨p1.1.symm, p2.1.symm, p1.2.symm, p2.2.symm⟩⟩
    (fun sl =>
      let hD1 := fun id sl' (h : dst = .node id sl') => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), hlt_dst id sl' h⟩
      let hD2 := fun id sl' (h : dst = .node id sl') => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), by have := hlt_dst id sl' h; omega⟩
      ⟨fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun k hk h => hDstOut _ _ h ⟨by omega, by omega⟩, inBlockOrFresh_ep_ne hLam2Rng hD2 sl, fun y hy => ⟨inBlockOrFresh_ep_ne (hXs2Rng y hy).1 hD2 sl, inBlockOrFresh_ep_ne (hXs2Rng y hy).2 hD2 sl⟩, inBlockOrFresh_ep_ne hLam1Rng hD1 sl, fun x hx => ⟨inBlockOrFresh_ep_ne (hXs1Rng x hx).1 hD1 sl, inBlockOrFresh_ep_ne (hXs1Rng x hx).2 hD1 sl⟩⟩)
    (fun sl =>
      let hD1 := fun id sl' (h : dstL = .node id sl') => ⟨out_subrange (hDstLOut id sl' h) (by omega) (by omega), hlt_dstL id sl' h⟩
      let hD2 := fun id sl' (h : dstL = .node id sl') => ⟨out_subrange (hDstLOut id sl' h) (by omega) (by omega), by have := hlt_dstL id sl' h; omega⟩
      ⟨fun h => hDstLOut _ _ h ⟨by omega, by omega⟩, fun h => hDstLOut _ _ h ⟨by omega, by omega⟩, fun k hk h => hDstLOut _ _ h ⟨by omega, by omega⟩, inBlockOrFresh_ep_ne hLam2Rng hD2 sl, fun y hy => ⟨inBlockOrFresh_ep_ne (hXs2Rng y hy).1 hD2 sl, inBlockOrFresh_ep_ne (hXs2Rng y hy).2 hD2 sl⟩, inBlockOrFresh_ep_ne hLam1Rng hD1 sl, fun x hx => ⟨inBlockOrFresh_ep_ne (hXs1Rng x hx).1 hD1 sl, inBlockOrFresh_ep_ne (hXs1Rng x hx).2 hD1 sl⟩⟩)
  rcases hRB with ⟨schedB, netF, pnsB, hRunB, hCommB, hCF, hnidF, hTrB, hChF, hLoopF, hndB, hkeepB⟩
  refine ⟨sched1 ++ (sched2 ++ ((base + 3, base + 2) :: (base + 4, base + 1) :: (base + 5, base) :: schedB)), base + 10, xs1 ++ xs2, netF, pns1 ++ (pns2 ++ (none :: none :: none :: pnsB)), runOpSched_append_pair hRun1 (runOpSched_append_pair hRun2 (by rw [runOpSched_step hnet3 hpn3, runOpSched_step hnet4 hpn4, runOpSched_step hnet5 hpn5, hRunB])), by simp only [count_comm_append, List.count_cons, show (none == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, hComm1, hComm2, hCommB, Nat.add_zero]; rfl, by rw [List.length_append, hLen1, hLen2]; rfl, hCF, by omega, validNBH1LoopTrace_append_pair hRun1 hTr1 (validNBH1LoopTrace_append_pair hRun2 hTr2 (validTrace_step hnet3 (singleLoopCert hC2 hwLpL2 hwLpLok2) hV3 (validTrace_step hnet4 (singleLoopCert hC3 hwLpL3 hwLpLok2) hV4 (validTrace_step hnet5 (singleLoopCert hC4 hwLpL4 hwLpLok2) hV5 hTrB)))), hChF, Or.inl ⟨by omega, by omega⟩,
          fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact ⟨by rcases (hXs1Rng x h1).1 with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr hge,
                     by rcases (hXs1Rng x h1).2 with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr hge⟩
            · exact ⟨by rcases (hXs2Rng x h2).1 with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr (by omega),
                     by rcases (hXs2Rng x h2).2 with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr (by omega)⟩, hLoopF, fun nd hnd hout =>
            let hlt := hC.wf.idLt nd hnd
            hndB nd (hKeep35Nd nd (hKeep12Nd nd hnd (out_subrange hout (by omega) (by omega)) (out_subrange hout (by omega) (by omega))) (out_subrange hout (by omega) (by omega))) (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm (hOut2 nd.id (by omega) (out_subrange hout (by omega) (by omega))).1 (hOut1 nd.id hlt (out_subrange hout (by omega) (by omega))).1, fun e he hs hd =>
            let hlt := hC.wf.wireLt e he
            hkeepB e (hKeep35W e (hKeep12W e he (fun id sl h => ⟨out_subrange (hs id sl h) (by omega) (by omega), out_subrange (hs id sl h) (by omega) (by omega)⟩)
              (fun id sl h => ⟨out_subrange (hd id sl h) (by omega) (by omega), out_subrange (hd id sl h) (by omega) (by omega)⟩))
              (fun id sl h => out_subrange (hs id sl h) (by omega) (by omega)) (fun id sl h => out_subrange (hd id sl h) (by omega) (by omega)))
              (fun sl =>
                ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, inBlockOrFresh_ep_ne hLam2Rng (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), by have := hlt.1 id sl' h; omega⟩) sl, inBlockOrFresh_ep_ne hLam2Rng (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), by have := hlt.2 id sl' h; omega⟩) sl, inBlockOrFresh_ep_ne hLam1Rng (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), hlt.1 id sl' h⟩) sl,
                 inBlockOrFresh_ep_ne hLam1Rng (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), hlt.2 id sl' h⟩) sl⟩)⟩
private theorem combBlock_red_wDiagB (b : CombH1Block) (ih : CombBlockRedSpec b) : CombBlockRedSpec (.wDiagB b) := by
  intro net hC base lid dst dstL hBound hG hLoop hLidOut hDstOut hDstLOut; let lb := combBlockNodeCount b; let len := combBlockNodeCount (.wDiagB b); have hLenEq : len = 12 + lb := rfl; rcases hG with ⟨hA0, hA1, hWG, hBG, hwOut, hw10, hGb⟩
  have hlt_lid : lid < net.nextId := (by obtain ⟨u, hu, hid, _⟩ := hLoop.hasL; exact hid ▸ hC.wf.idLt u hu); have hlt_dst : ∀ id sl, dst = .node id sl → id < net.nextId := (hC.wf.wireLt _ hwOut).2; have hlt_dstL : ∀ id sl, dstL = .node id sl → id < net.nextId := (by obtain ⟨_, hw⟩ := hLoop.hasW0; exact (hC.wf.wireLt _ hw).2); have hIH := ih hC (base + 12) lid (.node base .p1) dstL (by omega) hGb hLoop (out_subrange hLidOut (by omega) (by omega)) (fun _ _ h => by cases h; omega)
    (fun id sl h => out_subrange (hDstLOut id sl h) (by omega) (by omega))
  rcases hIH with ⟨sched1, lamB, xsB, net1, pns1, hRun1, hComm1, hLen1, hC1, hnid1, hTr1, hLam1, hLamRng, hXsRng, hLoop1, hnd1, hkeep1⟩; have hOutB : ∀ id, id < net.nextId → ¬ (base + 12 ≤ id ∧ id < base + 12 + lb) → id ≠ lamB ∧ ∀ x ∈ xsB, id ≠ x.1 ∧ id ≠ x.2 := fun id hlt ho => ⟨inBlockOrFresh_ne_of_lt hLamRng ho hlt, fun x hx => ⟨inBlockOrFresh_ne_of_lt (hXsRng x hx).1 ho hlt, inBlockOrFresh_ne_of_lt (hXsRng x hx).2 ho hlt⟩⟩
  have hWG1 := hasWGraph_preserve hWG (fun nd hnd h1 h2 => hnd1 nd hnd (by omega))
    (fun e he id sl hs h1 h2 => ⟨fun hd => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; omega) (fun _ _ h => by rw [hd] at h; cases h; omega),
      fun id2 sl2 hd h3 h4 => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; omega) (fun _ _ h => by rw [hd] at h; cases h; omega)⟩)
  have hBG1 := hasBGraph_preserve hBG (fun nd hnd h1 h2 => hnd1 nd hnd (by omega))
    (fun e he id sl hs h1 h2 => ⟨fun hd => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; omega) (fun _ _ h => by rw [hd] at h; cases h; omega),
      fun id2 sl2 hd h3 h4 => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; omega) (fun _ _ h => by rw [hd] at h; cases h; omega)⟩)
  rcases hWG1 with ⟨hW0, hW1, hW2, hW3, ⟨uWF, huWF, huWFid, huWFt, huWFfp⟩, hwW0, hw54, hw43, hw36, hw65, hw64, hw32, hw25⟩; rcases hBG1 with ⟨hB0, hB1, hB2, hB3, hB4, ⟨wB0, hwB0⟩, hwB43, hwB32, hwB24, hwB21, hwB14, hwB10, hwB03⟩; obtain ⟨wLam0, hwLam0⟩ := hLam1.hasW0; obtain ⟨wLpL1, hwLpL1, hwLpLok1⟩ := hLoop1.hasWL; have hLidNe : ∀ k < 12, base + k ≠ lid := fun k hk => ne_of_out_range hLidOut (by omega) (by omega)
  have hS2 := step_beta_clean hC1 (base + 2) (base + 1) _ _ ⟨.node (base + 2) .p0, .node (base + 1) .p0, PosHomeo.id⟩
    hW0 (hnd1 _ hA1 (by (try dsimp only); omega)) hwW0 rfl rfl rfl rfl rfl rfl
    hw25 hw32 hwB0 (hkeep1 _ hw10 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
  rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hnd2, hwB0_5, hw3_0, hkeep2⟩; have hk2 := step_beta_clean_keep hkeep2; generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 (base + 2) (base + 1)).1 = net2 at *
  have hV2 : ValidNBH1StepLoop net1 (singleLoopCert hC1 hwLpL1 hwLpLok1) (base + 2) (base + 1) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu2 hfv2 hfm2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLidNe 2 (by decide), hLidNe 1 (by decide)]
  have hwLpL2 := hk2 _ hwLpL1 (ep4_w (hLidNe 2 (by decide)).symm (hLidNe 2 (by decide)).symm (hLidNe 1 (by decide)).symm (hLidNe 1 (by decide)).symm); have hS3 := step_beta_clean hC2 (base + 3) base _ _ ⟨.node (base + 3) .p0, .node base .p0, _⟩ ((hnd2 _).mpr ⟨hW1, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd2 _).mpr ⟨hnd1 _ hA0 (by (try dsimp only); omega), (by (try dsimp only); omega), (by (try dsimp only); omega)⟩)
    hw3_0 rfl rfl rfl rfl rfl rfl
    (hk2 _ hw36 (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk2 _ hw43 (ep4_w (by omega) (by omega) (by omega) (by omega)))
    (hk2 _ hwLam0 (ep4_w (hOutB (base + 2) (by omega) (by omega)).1.symm (by (try dsimp only); omega) (hOutB (base + 1) (by omega) (by omega)).1.symm (by (try dsimp only); omega)))
    (hk2 _ (hkeep1 _ hwOut (fun _ _ h => by cases h; omega) (fun id sl h => out_subrange (hDstOut id sl h) (by omega) (by omega)))
      (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
    (ep4_s (hOutB (base + 3) (by omega) (by omega)).1.symm (hOutB base (by omega) (by omega)).1.symm)
    ⟨fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩
  rcases hS3 with ⟨hfu3, hfv3, hfm3, hpn3, hC3, hnid3, hnd3, hwLam_6, hw4_dst, hkeep3⟩; have hk3 := step_beta_clean_keep hkeep3; generalize hnet3 : (stepOpNet (fun _ => nativeBetaBridge) net2 (base + 3) base).1 = net3 at *
  have hV3 : ValidNBH1StepLoop net2 (singleLoopCert hC2 hwLpL2 hwLpLok1) (base + 3) base := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu3 hfv3 hfm3 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLidNe 3 (by decide), show base ≠ lid from by simpa using hLidNe 0 (by decide)]
  have hKeep23Nd : ∀ nd ∈ net1.nodes, ¬ (base ≤ nd.id ∧ nd.id < base + 4) → nd ∈ net3.nodes := fun nd hnd ho =>
    (hnd3 nd).mpr ⟨(hnd2 nd).mpr ⟨hnd, (ne_of_out_range ho (by omega) (by omega)).symm, (ne_of_out_range ho (by omega) (by omega)).symm⟩,
      (ne_of_out_range ho (by omega) (by omega)).symm, (ne_of_out_range ho (by omega) (by omega)).symm⟩
  have hKeep23W : ∀ e ∈ net1.wires, (∀ id sl, e.src = .node id sl → ¬ (base ≤ id ∧ id < base + 4)) → (∀ id sl, e.dst = .node id sl → ¬ (base ≤ id ∧ id < base + 4)) → e ∈ net3.wires := fun e he hs hd => hk3 e (hk2 e he (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩)) (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩)
  have hNot04 : ∀ x, InBlockOrFresh (base + 12) lb net.nextId x → ¬ (base ≤ x ∧ x < base + 4) := fun x hx => by rcases hx with ⟨_, _⟩ | hge <;> omega
  have hLam3 : CleanLamBetaDChain net3 lamB (.node (base + 6) .p0) xsB := comb_cleanLamBetaDChain_preserve hLam1 ⟨_, hwLam_6⟩ (fun nd hnd h => hKeep23Nd nd hnd (by rcases h with h | ⟨x, hx, h | h⟩ <;> rw [h]; exact hNot04 _ hLamRng; exact hNot04 _ (hXsRng x hx).1; exact hNot04 _ (hXsRng x hx).2))
      (fun e he hs hd => hKeep23W e he (fun _ _ h => by rcases hs with hs | ⟨x, hx, sl, hs | hs⟩ <;> rw [hs] at h <;> cases h; exact hNot04 _ hLamRng; exact hNot04 _ (hXsRng x hx).1; exact hNot04 _ (hXsRng x hx).2)
        (fun _ _ h => by rcases hd with hd | ⟨x, hx, sl, hd | hd⟩ <;> rw [hd] at h <;> cases h; exact hNot04 _ hLamRng; exact hNot04 _ (hXsRng x hx).1; exact hNot04 _ (hXsRng x hx).2))
  have hLoop3 : CleanLoopGadget net3 lid dstL := by
    obtain ⟨wLp0_1, hwLp0_1⟩ := hLoop1.hasW0; exact cleanLoopGadget_preserve hLoop1
      ⟨wLp0_1, hKeep23W _ hwLp0_1 (fun _ _ h => by cases h; exact out_subrange hLidOut (by omega) (by omega))
        (fun id sl h => out_subrange (hDstLOut id sl h) (by omega) (by omega))⟩
      (fun nd hnd hid => hKeep23Nd nd hnd (hid ▸ out_subrange hLidOut (by omega) (by omega)))
      (fun e he hs hd => hKeep23W e he (fun _ _ h => by rw [hs] at h; cases h; exact out_subrange hLidOut (by omega) (by omega))
        (fun _ _ h => by rw [hd] at h; cases h; exact out_subrange hLidOut (by omega) (by omega)))
  have hDup := macro_dupLamBetaDChain_any hC3 hLam3 hLoop3 ⟨uWF, hKeep23Nd uWF huWF (by omega), huWFid, huWFt, huWFfp⟩ ⟨PosHomeo.id, hKeep23W _ hw65 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega)⟩
    ⟨PosHomeo.id, hKeep23W _ hw64 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega)⟩
    (hOutB (base + 6) (by omega) (by omega))
    ⟨(hOutB lid hlt_lid (out_subrange hLidOut (by omega) (by omega))).1, (hLidNe 6 (by decide)).symm, (hOutB lid hlt_lid (out_subrange hLidOut (by omega) (by omega))).2⟩
    (fun _ => ⟨endpoint_ne_of_id_ne (hOutB (base + 5) (by omega) (by omega)).1, endpoint_ne_of_id_ne (by omega),
      fun x hx => ⟨endpoint_ne_of_id_ne ((hOutB (base + 5) (by omega) (by omega)).2 x hx).1, endpoint_ne_of_id_ne ((hOutB (base + 5) (by omega) (by omega)).2 x hx).2⟩⟩)
    (fun _ => ⟨endpoint_ne_of_id_ne (hOutB (base + 4) (by omega) (by omega)).1, endpoint_ne_of_id_ne (by omega),
      fun x hx => ⟨endpoint_ne_of_id_ne ((hOutB (base + 4) (by omega) (by omega)).2 x hx).1, endpoint_ne_of_id_ne ((hOutB (base + 4) (by omega) (by omega)).2 x hx).2⟩⟩)
    (fun sl =>
      let hDL := fun id sl' (h : dstL = .node id sl') => ⟨out_subrange (hDstLOut id sl' h) (by omega) (by omega), hlt_dstL id sl' h⟩
      ⟨inBlockOrFresh_ep_ne hLamRng hDL sl, fun h => hDstLOut _ _ h ⟨by omega, by omega⟩, fun x hx => ⟨inBlockOrFresh_ep_ne (hXsRng x hx).1 hDL sl, inBlockOrFresh_ep_ne (hXsRng x hx).2 hDL sl⟩⟩)
  rcases hDup with ⟨schedD, xs0, xs1, net4, pnsD, hRunD, hCommD, hLen0, hLen1', hC4, hnid4, hTrD, hL0_4, hL1_4, hXs0Ge, hXs1Ge, hDisj01, hLoop4, hndD, hkeepD⟩; have hN3eq : net3.nextId = net1.nextId := hnid3.trans hnid2; have hKeep34Nd : ∀ nd ∈ net1.nodes, ¬ (base ≤ nd.id ∧ nd.id < base + 4) → nd.id ≠ base + 6 → nd.id ≠ lamB → (∀ x ∈ xsB, nd.id ≠ x.1 ∧ nd.id ≠ x.2) → nd ∈ net4.nodes := fun nd hnd h0 h6 hl hx => hndD nd (hKeep23Nd nd hnd h0) hl h6 hx
  have hKeep34W : ∀ e ∈ net1.wires, (∀ id sl, e.src = .node id sl → ¬ (base ≤ id ∧ id < base + 4) ∧ id ≠ base + 6 ∧ id ≠ lamB ∧ ∀ x ∈ xsB, id ≠ x.1 ∧ id ≠ x.2) → (∀ id sl, e.dst = .node id sl → ¬ (base ≤ id ∧ id < base + 4) ∧ id ≠ base + 6 ∧ id ≠ lamB ∧ ∀ x ∈ xsB, id ≠ x.1 ∧ id ≠ x.2) → e ∈ net4.wires := fun e he hs hd => hkeepD e (hKeep23W e he (fun id sl h => (hs id sl h).1) (fun id sl h => (hd id sl h).1)) (fun sl => ⟨fun h => (hs _ _ h).2.2.1 rfl, fun h => (hd _ _ h).2.2.1 rfl, fun h => (hs _ _ h).2.1 rfl, fun h => (hd _ _ h).2.1 rfl, fun x hx => ⟨fun h => ((hs _ _ h).2.2.2 x hx).1 rfl, fun h => ((hd _ _ h).2.2.2 x hx).1 rfl, fun h => ((hs _ _ h).2.2.2 x hx).2 rfl, fun h => ((hd _ _ h).2.2.2 x hx).2 rfl⟩⟩)
  have hBG_4 : HasBGraph net4 (base + 7) (.node (base + 5) .p0) :=
    ⟨hKeep34Nd _ hB0 (by (try dsimp only); omega) (by (try dsimp only); omega) (hOutB (base + 7) (by omega) (by omega)).1 (hOutB (base + 7) (by omega) (by omega)).2, hKeep34Nd _ hB1 (by (try dsimp only); omega) (by (try dsimp only); omega) (hOutB (base + 8) (by omega) (by omega)).1 (hOutB (base + 8) (by omega) (by omega)).2, hKeep34Nd _ hB2 (by (try dsimp only); omega) (by (try dsimp only); omega) (hOutB (base + 9) (by omega) (by omega)).1 (hOutB (base + 9) (by omega) (by omega)).2, hKeep34Nd _ hB3 (by (try dsimp only); omega) (by (try dsimp only); omega) (hOutB (base + 10) (by omega) (by omega)).1 (hOutB (base + 10) (by omega) (by omega)).2, hKeep34Nd _ hB4 (by (try dsimp only); omega) (by (try dsimp only); omega) (hOutB (base + 11) (by omega) (by omega)).1 (hOutB (base + 11) (by omega) (by omega)).2,
     ⟨_, hkeepD _ (hk3 _ hwB0_5 (ep4_w (by omega) (by omega) (by omega) (by omega)))
       (fun _ => ⟨endpoint_ne_of_id_ne (hOutB (base + 7) (by omega) (by omega)).1, endpoint_ne_of_id_ne (hOutB (base + 5) (by omega) (by omega)).1, endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega),
         fun x hx => ⟨endpoint_ne_of_id_ne ((hOutB (base + 7) (by omega) (by omega)).2 x hx).1, endpoint_ne_of_id_ne ((hOutB (base + 5) (by omega) (by omega)).2 x hx).1,
           endpoint_ne_of_id_ne ((hOutB (base + 7) (by omega) (by omega)).2 x hx).2, endpoint_ne_of_id_ne ((hOutB (base + 5) (by omega) (by omega)).2 x hx).2⟩⟩)⟩, hKeep34W _ hwB43 (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 11) (by omega) (by omega)⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 10) (by omega) (by omega)⟩),
     hKeep34W _ hwB32 (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 10) (by omega) (by omega)⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 9) (by omega) (by omega)⟩),
     hKeep34W _ hwB24 (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 9) (by omega) (by omega)⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 11) (by omega) (by omega)⟩),
     hKeep34W _ hwB21 (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 9) (by omega) (by omega)⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 8) (by omega) (by omega)⟩),
     hKeep34W _ hwB14 (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 8) (by omega) (by omega)⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 11) (by omega) (by omega)⟩),
     hKeep34W _ hwB10 (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 8) (by omega) (by omega)⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 7) (by omega) (by omega)⟩),
     hKeep34W _ hwB03 (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 7) (by omega) (by omega)⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 10) (by omega) (by omega)⟩)⟩
  let N3 := net3.nextId; have hLtN3 : ∀ x, x < net.nextId → x < N3 := fun _ h => by dsimp [N3]; omega
  have hRB := macro_reduceB_on_two_chains hC4 (b := base + 7) (a1 := base + 5) (a2 := base + 4)
    hBG_4
    ⟨_, hKeep34Nd _ hW3 (by (try dsimp only); omega) (by (try dsimp only); omega) (hOutB (base + 5) (by omega) (by omega)).1 (hOutB (base + 5) (by omega) (by omega)).2, rfl, rfl⟩
    ⟨_, hKeep34Nd _ hW2 (by (try dsimp only); omega) (by (try dsimp only); omega) (hOutB (base + 4) (by omega) (by omega)).1 (hOutB (base + 4) (by omega) (by omega)).2, rfl, rfl⟩
    ⟨PosHomeo.id, hKeep34W _ hw54 (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 5) (by omega) (by omega)⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega, hOutB (base + 4) (by omega) (by omega)⟩)⟩
    ⟨_, hkeepD _ hw4_dst (fun sl =>
      let hD := fun id sl' (h : dst = .node id sl') => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), hlt_dst id sl' h⟩
      ⟨endpoint_ne_of_id_ne (hOutB (base + 4) (by omega) (by omega)).1, inBlockOrFresh_ep_ne hLamRng hD sl, endpoint_ne_of_id_ne (by omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩,
       fun x hx => ⟨endpoint_ne_of_id_ne ((hOutB (base + 4) (by omega) (by omega)).2 x hx).1, inBlockOrFresh_ep_ne (hXsRng x hx).1 hD sl,
         endpoint_ne_of_id_ne ((hOutB (base + 4) (by omega) (by omega)).2 x hx).2, inBlockOrFresh_ep_ne (hXsRng x hx).2 hD sl⟩⟩)⟩
    hL0_4 hL1_4 hLoop4 (by omega)
    (fun k hk => ⟨by omega, by omega, ne_of_out_range hLidOut (by omega) (by omega), by dsimp [N3]; omega, fun x hx => have := hXs0Ge x hx; ⟨by dsimp [N3] at *; omega, by dsimp [N3] at *; omega⟩, by dsimp [N3]; omega,
      fun y hy => have := hXs1Ge y hy; ⟨by dsimp [N3] at *; omega, by dsimp [N3] at *; omega⟩⟩)
    ⟨ne_of_out_range hLidOut (by omega) (by omega), ne_of_out_range hLidOut (by omega) (by omega), by dsimp [N3]; omega, fun x hx => have := hXs0Ge x hx; ⟨by dsimp [N3] at *; omega, by dsimp [N3] at *; omega⟩, by dsimp [N3]; omega, fun y hy => have := hXs1Ge y hy; ⟨by dsimp [N3] at *; omega, by dsimp [N3] at *; omega⟩, by dsimp [N3]; omega, fun x hx => have := hXs0Ge x hx; ⟨by dsimp [N3] at *; omega, by dsimp [N3] at *; omega⟩,
     by dsimp [N3]; omega, fun y hy => have := hXs1Ge y hy; ⟨by dsimp [N3] at *; omega, by dsimp [N3] at *; omega⟩⟩
    ⟨by have := hLtN3 lid hlt_lid; omega, fun x hx => have := hXs0Ge x hx; have := hLtN3 lid hlt_lid; ⟨by dsimp [N3] at *; omega, by dsimp [N3] at *; omega⟩,
     by have := hLtN3 lid hlt_lid; omega, fun y hy => have := hXs1Ge y hy; have := hLtN3 lid hlt_lid; ⟨by dsimp [N3] at *; omega, by dsimp [N3] at *; omega⟩⟩
    ⟨by omega, fun x hx => have := hXs0Ge x hx; ⟨by dsimp [N3] at *; omega, by dsimp [N3] at *; omega⟩,
     fun y hy => have := hXs1Ge y hy; ⟨by dsimp [N3] at *; omega, by dsimp [N3] at *; omega⟩, hDisj01⟩
    (fun sl => ⟨fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun k hk h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => by have := hLtN3 _ (hlt_dst _ _ h); omega, fun x hx => have := hXs0Ge x hx; ⟨fun h => by have := hLtN3 _ (hlt_dst _ _ h); dsimp [N3] at *; omega, fun h => by have := hLtN3 _ (hlt_dst _ _ h); dsimp [N3] at *; omega⟩,
      fun h => by have := hLtN3 _ (hlt_dst _ _ h); omega, fun y hy => have := hXs1Ge y hy; ⟨fun h => by have := hLtN3 _ (hlt_dst _ _ h); dsimp [N3] at *; omega, fun h => by have := hLtN3 _ (hlt_dst _ _ h); dsimp [N3] at *; omega⟩⟩)
    (fun sl => ⟨fun h => hDstLOut _ _ h ⟨by omega, by omega⟩, fun h => hDstLOut _ _ h ⟨by omega, by omega⟩, fun k hk h => hDstLOut _ _ h ⟨by omega, by omega⟩, fun h => by have := hLtN3 _ (hlt_dstL _ _ h); omega, fun x hx => have := hXs0Ge x hx; ⟨fun h => by have := hLtN3 _ (hlt_dstL _ _ h); dsimp [N3] at *; omega, fun h => by have := hLtN3 _ (hlt_dstL _ _ h); dsimp [N3] at *; omega⟩,
      fun h => by have := hLtN3 _ (hlt_dstL _ _ h); omega, fun y hy => have := hXs1Ge y hy; ⟨fun h => by have := hLtN3 _ (hlt_dstL _ _ h); dsimp [N3] at *; omega, fun h => by have := hLtN3 _ (hlt_dstL _ _ h); dsimp [N3] at *; omega⟩⟩)
  rcases hRB with ⟨schedB, netF, pnsB, hRunB, hCommB, hCF, hnidF, hTrB, hChF, hLoopF, hndB, hkeepB⟩
  refine ⟨sched1 ++ ((base + 2, base + 1) :: (base + 3, base) :: (schedD ++ schedB)), base + 9, xs1 ++ xs0, netF, pns1 ++ (none :: none :: (pnsD ++ pnsB)), runOpSched_append_pair hRun1 (by rw [runOpSched_step hnet2 hpn2, runOpSched_step hnet3 hpn3, runOpSched_append_pair hRunD hRunB]), by simp only [count_comm_append, List.count_cons, show (none == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, hComm1, hCommD, hCommB, hLen1, Nat.add_zero]; rfl, by rw [List.length_append, hLen1', hLen0, hLen1]; dsimp [combBlockChainLen]; omega, hCF, by omega, validNBH1LoopTrace_append_pair hRun1 hTr1 (validTrace_step hnet2 (singleLoopCert hC1 hwLpL1 hwLpLok1) hV2 (validTrace_step hnet3 (singleLoopCert hC2 hwLpL2 hwLpLok1) hV3 (validNBH1LoopTrace_append_pair hRunD hTrD hTrB))), hChF, Or.inl ⟨by omega, by omega⟩,
          fun x hx => by
            rcases List.mem_append.mp hx with h1 | h0
            · have := hXs1Ge x h1; exact ⟨Or.inr (by dsimp [N3] at *; omega), Or.inr (by dsimp [N3] at *; omega)⟩
            · have := hXs0Ge x h0; exact ⟨Or.inr (by dsimp [N3] at *; omega), Or.inr (by dsimp [N3] at *; omega)⟩, hLoopF, fun nd hnd hout =>
            let hlt := hC.wf.idLt nd hnd; let p := hOutB nd.id hlt (out_subrange hout (by omega) (by omega))
            hndB nd (hKeep34Nd nd (hnd1 nd hnd (out_subrange hout (by omega) (by omega))) (out_subrange hout (by omega) (by omega))
              (ne_of_out_range hout (by omega) (by omega)).symm p.1 p.2)
              (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm
              (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm
              (ne_of_out_range hout (by omega) (by omega)).symm (ne_of_out_range hout (by omega) (by omega)).symm
              (by have := hLtN3 nd.id hlt; omega) (by have := hLtN3 nd.id hlt; omega), fun e he hs hd =>
            let hlt := hC.wf.wireLt e he
            hkeepB e (hKeep34W e (hkeep1 e he (fun id sl h => out_subrange (hs id sl h) (by omega) (by omega)) (fun id sl h => out_subrange (hd id sl h) (by omega) (by omega))) (fun id sl h => ⟨out_subrange (hs id sl h) (by omega) (by omega), (ne_of_out_range (hs id sl h) (by omega) (by omega)).symm, hOutB id (hlt.1 id sl h) (out_subrange (hs id sl h) (by omega) (by omega))⟩)
              (fun id sl h => ⟨out_subrange (hd id sl h) (by omega) (by omega), (ne_of_out_range (hd id sl h) (by omega) (by omega)).symm, hOutB id (hlt.2 id sl h) (out_subrange (hd id sl h) (by omega) (by omega))⟩))
              (fun sl =>
                ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => by have := hLtN3 _ (hlt.1 _ _ h); omega, fun h => by have := hLtN3 _ (hlt.2 _ _ h); omega,
                 fun h => by have := hLtN3 _ (hlt.1 _ _ h); omega, fun h => by have := hLtN3 _ (hlt.2 _ _ h); omega⟩)⟩
private theorem combBlock_red_churchIter (k : Nat) (b : CombH1Block) (ih : CombBlockRedSpec b) : CombBlockRedSpec (.churchIter k b) := by
  intro net hC base lid dst dstL hBound hG hLoop hLidOut hDstOut hDstLOut; let subBase := base + 4 + 2 * k; let subLen := combBlockNodeCount b; let len := combBlockNodeCount (.churchIter k b); have hLenEq : len = 4 + 2 * k + subLen := rfl; have hLidNe : ∀ y, base ≤ y → y < base + len → y ≠ lid := fun y h1 h2 => ne_of_out_range hLidOut h1 h2
  have hLidOutFun : ∀ x, x = lid → ¬ (base ≤ x ∧ x < base + len) := fun x hx => hx ▸ hLidOut
  clear hLidOut; rcases hG with ⟨hAppMid, hLamF, hLamX, hApps, hFans, hwOut, hw10, hw21, hw32, hw2k, hCh, hwFF, hF1, hF2, hSub⟩
  have hlt_lid : lid < net.nextId := (by obtain ⟨u, hu, hid, _⟩ := hLoop.hasL; exact hid ▸ hC.wf.idLt u hu); have hlt_dst : ∀ id sl, dst = .node id sl → id < net.nextId := (hC.wf.wireLt _ hwOut).2; have hlt_dstL : ∀ id sl, dstL = .node id sl → id < net.nextId := (by obtain ⟨_, hw⟩ := hLoop.hasW0; exact (hC.wf.wireLt _ hw).2); have hIH := ih hC subBase lid (.node base .p1) dstL (by omega) hSub hLoop (out_subrange (hLidOutFun lid rfl) (by omega) (by omega)) (fun _ _ h => by cases h; omega)
    (fun id sl h => out_subrange (hDstLOut id sl h) (by omega) (by omega))
  rcases hIH with ⟨sched1, lamSub, xsSub, net1, pns1, hRun1, hComm1, hLen1, hC1, hnid1, hTr1, hLamSub1, hLamSubRng, hXsSubRng, hLoop1, hnd1, hkeep1⟩; have hOutSubNe : ∀ id, id < subBase → id ≠ lamSub ∧ ∀ x ∈ xsSub, id ≠ x.1 ∧ id ≠ x.2 := fun id hid => ⟨inBlockOrFresh_ne_of_lt hLamSubRng (by omega) (by omega), fun x hx => ⟨inBlockOrFresh_ne_of_lt (hXsSubRng x hx).1 (by omega) (by omega), inBlockOrFresh_ne_of_lt (hXsSubRng x hx).2 (by omega) (by omega)⟩⟩
  have hOutSubEp : ∀ (ep : PortEndpoint), (∀ id sl, ep = .node id sl → id < net.nextId ∧ ¬ (subBase ≤ id ∧ id < subBase + subLen)) → ∀ sl, ep ≠ .node lamSub sl ∧ ∀ x ∈ xsSub, ep ≠ .node x.1 sl ∧ ep ≠ .node x.2 sl := fun ep hep sl => ⟨inBlockOrFresh_ep_ne hLamSubRng (fun id sl' h => ⟨(hep id sl' h).2, (hep id sl' h).1⟩) sl, fun x hx => ⟨inBlockOrFresh_ep_ne (hXsSubRng x hx).1 (fun id sl' h => ⟨(hep id sl' h).2, (hep id sl' h).1⟩) sl, inBlockOrFresh_ep_ne (hXsSubRng x hx).2 (fun id sl' h => ⟨(hep id sl' h).2, (hep id sl' h).1⟩) sl⟩⟩
  have hKeepOuterW : ∀ e ∈ net.wires, (∀ id sl, e.src = .node id sl → id < subBase) → (∀ id sl, e.dst = .node id sl → ¬ (subBase ≤ id ∧ id < subBase + subLen)) → e ∈ net1.wires := fun e he hs hd => hkeep1 e he (fun id sl h => by have := hs id sl h; omega) hd
  obtain ⟨wSub0, hwSub0⟩ := hLamSub1.hasW0; obtain ⟨wLp0_1, hwLp0_1⟩ := hLoop1.hasW0; obtain ⟨wLpL_1, hwLpL_1, hwLpLok_1⟩ := hLoop1.hasWL; have hFT_neFB : fanChainTarget (base + 4 + k) (base + 3) k ≠ .node (base + 1) .p1 ∧ fanChainTarget (base + 4 + k) (base + 3) k ≠ .node (base + 1) .p2 ∧ fanChainTarget (base + 4 + k) (base + 3) k ≠ .node base .p1 ∧
      fanChainTarget (base + 4 + k) (base + 3) k ≠ .node base .p2 := by
    cases k <;> (simp only [fanChainTarget]; exact ep4_s (by omega) (by omega))
  have hS2 := step_beta_clean hC1 (base + 1) base _ _ ⟨.node (base + 1) .p0, .node base .p0, PosHomeo.id⟩ (hnd1 _ hLamF (by (try dsimp only); omega)) (hnd1 _ hAppMid (by (try dsimp only); omega)) (hKeepOuterW _ hw10 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega)) rfl rfl rfl rfl rfl rfl
    (hKeepOuterW _ hwFF (fun _ _ h => by cases h; omega) (fun _ _ h => by cases k <;> (simp only [fanChainTarget] at h; cases h; omega)))
    (hKeepOuterW _ hw21 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega))
    hwSub0 (hKeepOuterW _ hwOut (fun _ _ h => by cases h; omega) (fun id sl h h2 => hDstOut id sl h ⟨by omega, by omega⟩))
    hFT_neFB (ep4_s (by omega) (by omega))
    (ep4_s (hOutSubNe (base + 1) (by omega)).1.symm (hOutSubNe base (by omega)).1.symm)
    ⟨fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩,
     fun h => hDstOut _ _ h ⟨Nat.le_refl _, by omega⟩, fun h => hDstOut _ _ h ⟨Nat.le_refl _, by omega⟩⟩
  rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hnd2, hSubFT_2, hXDst_2, hkeep2⟩; have hk2 := step_beta_clean_keep hkeep2; generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 (base + 1) base).1 = net2 at *
  have hV2 : ValidNBH1StepLoop net1 (singleLoopCert hC1 hwLpL_1 hwLpLok_1) (base + 1) base := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu2 hfv2 hfm2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLidNe (base + 1) (by omega) (by omega), hLidNe base (by omega) (by omega)]
  have hLoop2 : CleanLoopGadget net2 lid dstL := cleanLoopGadget_preserve hLoop1
      ⟨wLp0_1, hk2 _ hwLp0_1 (fun sl => ⟨endpoint_ne_of_id_ne (hLidNe (base + 1) (by omega) (by omega)).symm, fun h => hDstLOut _ _ h ⟨by omega, by omega⟩,
        endpoint_ne_of_id_ne (hLidNe base (by omega) (by omega)).symm, fun h => hDstLOut _ _ h ⟨Nat.le_refl _, by omega⟩⟩)⟩
      (fun nd hnd hid => (hnd2 nd).mpr ⟨hnd, hid ▸ (hLidNe (base + 1) (by omega) (by omega)).symm, hid ▸ (hLidNe base (by omega) (by omega)).symm⟩)
      (fun e he hs hd => hk2 e he (by rw [hs, hd]; exact ep4_w (hLidNe (base + 1) (by omega) (by omega)).symm (hLidNe (base + 1) (by omega) (by omega)).symm (hLidNe base (by omega) (by omega)).symm (hLidNe base (by omega) (by omega)).symm))
  have hLamSub2 : CleanLamBetaDChain net2 lamSub (fanChainTarget (base + 4 + k) (base + 3) k) xsSub := comb_cleanLamBetaDChain_preserve hLamSub1 ⟨_, hSubFT_2⟩
      (fun nd hnd h => (hnd2 nd).mpr ⟨hnd, by rcases h with h | ⟨x, hx, h | h⟩ <;> rw [h]; exact (hOutSubNe (base + 1) (by omega)).1.symm; exact ((hOutSubNe (base + 1) (by omega)).2 x hx).1.symm; exact ((hOutSubNe (base + 1) (by omega)).2 x hx).2.symm,
        by rcases h with h | ⟨x, hx, h | h⟩ <;> rw [h]; exact (hOutSubNe base (by omega)).1.symm; exact ((hOutSubNe base (by omega)).2 x hx).1.symm; exact ((hOutSubNe base (by omega)).2 x hx).2.symm⟩)
      (fun e he hs hd => hk2 e he (fun sl =>
        ⟨by rcases hs with hs | ⟨x, hx, _, hs | hs⟩ <;> rw [hs] <;> exact endpoint_ne_of_id_ne (by first | exact (hOutSubNe (base + 1) (by omega)).1.symm | exact ((hOutSubNe (base + 1) (by omega)).2 x hx).1.symm | exact ((hOutSubNe (base + 1) (by omega)).2 x hx).2.symm), by rcases hd with hd | ⟨x, hx, _, hd | hd⟩ <;> rw [hd] <;> exact endpoint_ne_of_id_ne (by first | exact (hOutSubNe (base + 1) (by omega)).1.symm | exact ((hOutSubNe (base + 1) (by omega)).2 x hx).1.symm | exact ((hOutSubNe (base + 1) (by omega)).2 x hx).2.symm), by rcases hs with hs | ⟨x, hx, _, hs | hs⟩ <;> rw [hs] <;> exact endpoint_ne_of_id_ne (by first | exact (hOutSubNe base (by omega)).1.symm | exact ((hOutSubNe base (by omega)).2 x hx).1.symm | exact ((hOutSubNe base (by omega)).2 x hx).2.symm),
         by rcases hd with hd | ⟨x, hx, _, hd | hd⟩ <;> rw [hd] <;> exact endpoint_ne_of_id_ne (by first | exact (hOutSubNe base (by omega)).1.symm | exact ((hOutSubNe base (by omega)).2 x hx).1.symm | exact ((hOutSubNe base (by omega)).2 x hx).2.symm)⟩))
  have hPush := pushLamBetaDChain_any (WPred := fun w => PointwiseEq w PosHomeo.id) k hC2 (base + 3) (base + 4 + k) lamSub lid xsSub (.node (base + 2) .p2) dstL hLamSub2 hLoop2 (fun j hj => by obtain ⟨u, hu, hid, ht⟩ := hApps j hj; exact ⟨u, (hnd2 u).mpr ⟨hnd1 u hu (by omega), by omega, by omega⟩, hid, ht⟩)
    ⟨PosHomeo.id, hk2 _ (hKeepOuterW _ hw32 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega)) (ep4_w (by omega) (by omega) (by omega) (by omega)), pointwiseEq_refl _⟩
    (fun j hj => ⟨PosHomeo.id, hk2 _ (hKeepOuterW _ (hCh j hj) (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega)) (ep4_w (by omega) (by omega) (by omega) (by omega)), pointwiseEq_refl _⟩)
    (fun j hj => by obtain ⟨u, hu, hid, ht, hfp⟩ := hFans j hj; exact ⟨u, (hnd2 u).mpr ⟨hnd1 u hu (by omega), by omega, by omega⟩, hid, ht, hfp⟩)
    (fun j hj => ⟨iterateHomeo genx 1, hk2 _ (hKeepOuterW _ (hF1 j hj) (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega)) (ep4_w (by omega) (by omega) (by omega) (by omega))⟩)
    (fun j hj => ⟨fanChainWeight (k - 1 - j), hk2 _ (hKeepOuterW _ (hF2 j hj) (fun _ _ h => by cases h; omega)
      (fun _ _ h => by generalize hm' : k - 1 - j = r at h; cases r <;> (simp only [fanChainTarget] at h; cases h; omega)))
      (fun sl => ⟨endpoint_ne_of_id_ne (by omega), by cases hm' : k - 1 - j <;> (simp only [fanChainTarget]; exact endpoint_ne_of_id_ne (by omega)),
        endpoint_ne_of_id_ne (by omega), by cases hm' : k - 1 - j <;> (simp only [fanChainTarget]; exact endpoint_ne_of_id_ne (by omega))⟩)⟩)
    (fun j hj => ⟨(hOutSubNe (base + 3 + j) (by omega)).1, hLidNe (base + 3 + j) (by omega) (by omega), (hOutSubNe (base + 3 + j) (by omega)).2⟩)
    (fun j hj => ⟨(hOutSubNe (base + 4 + k + j) (by omega)).1, hLidNe (base + 4 + k + j) (by omega) (by omega), (hOutSubNe (base + 4 + k + j) (by omega)).2, fun i hi => by omega⟩)
    ⟨inBlockOrFresh_ne_of_lt hLamSubRng (out_subrange (hLidOutFun lid rfl) (by omega) (by omega)) hlt_lid,
     fun x hx => ⟨inBlockOrFresh_ne_of_lt (hXsSubRng x hx).1 (out_subrange (hLidOutFun lid rfl) (by omega) (by omega)) hlt_lid,
                  inBlockOrFresh_ne_of_lt (hXsSubRng x hx).2 (out_subrange (hLidOutFun lid rfl) (by omega) (by omega)) hlt_lid⟩⟩
    (fun sl => ⟨endpoint_ne_of_id_ne (hOutSubNe (base + 2) (by omega)).1, endpoint_ne_of_id_ne (hLidNe (base + 2) (by omega) (by omega)), fun x hx => ⟨endpoint_ne_of_id_ne ((hOutSubNe (base + 2) (by omega)).2 x hx).1, endpoint_ne_of_id_ne ((hOutSubNe (base + 2) (by omega)).2 x hx).2⟩,
      fun j hj => endpoint_ne_of_id_ne (by omega), fun j hj => endpoint_ne_of_id_ne (by omega)⟩)
    (fun sl => let p := hOutSubEp dstL (fun id sl' h => ⟨hlt_dstL id sl' h, fun h2 => hDstLOut id sl' h ⟨by omega, by omega⟩⟩) sl
      ⟨p.1, p.2, fun j hj h => hDstLOut _ _ h ⟨by omega, by omega⟩⟩)
  rcases hPush with ⟨schedP, gs, net3, pnsP, hRunP, hCommP, hGsLen, hC3, hnid3, hTrP, hSp3, hBot3, hLoop3, hRng3, hnd3, hkeep3⟩; rw [hnid2] at hnid3 hRng3; have hLamX3 := hnd3 _ ((hnd2 _).mpr ⟨hnd1 _ hLamX (by (try dsimp only); omega), by (try dsimp only); omega, by (try dsimp only); omega⟩) (hOutSubNe (base + 2) (by omega)).1 (hOutSubNe (base + 2) (by omega)).2 (fun j hj => by (try dsimp only); omega)
  have hXDst_3 := hkeep3 _ hXDst_2 (fun sl =>
    let p := hOutSubEp dst (fun id sl' h => ⟨hlt_dst id sl' h, fun h2 => hDstOut id sl' h ⟨by omega, by omega⟩⟩) sl
    ⟨endpoint_ne_of_id_ne (hOutSubNe (base + 2) (by omega)).1, p.1,
     fun x hx => ⟨endpoint_ne_of_id_ne ((hOutSubNe (base + 2) (by omega)).2 x hx).1, (p.2 x hx).1,
                  endpoint_ne_of_id_ne ((hOutSubNe (base + 2) (by omega)).2 x hx).2, (p.2 x hx).2⟩,
     fun j hj => ⟨endpoint_ne_of_id_ne (by omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩⟩)
  have hw2k_3 := hkeep3 _ (hk2 _ (hKeepOuterW _ hw2k (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega)) (ep4_w (by omega) (by omega) (by omega) (by omega))) (fun sl =>
    ⟨endpoint_ne_of_id_ne (hOutSubNe (base + 2) (by omega)).1, endpoint_ne_of_id_ne (hOutSubNe (base + 3 + k) (by omega)).1,
     fun x hx => ⟨endpoint_ne_of_id_ne ((hOutSubNe (base + 2) (by omega)).2 x hx).1, endpoint_ne_of_id_ne ((hOutSubNe (base + 3 + k) (by omega)).2 x hx).1,
                  endpoint_ne_of_id_ne ((hOutSubNe (base + 2) (by omega)).2 x hx).2, endpoint_ne_of_id_ne ((hOutSubNe (base + 3 + k) (by omega)).2 x hx).2⟩,
     fun j hj => ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩⟩)
  have hGsRng : ∀ g ∈ gs, InBlockOrFresh base len net.nextId g.1 ∧ g.1 ≠ base + 2 ∧ (∃ j < k + 1, g.2.2 = base + 3 + j) ∧
      (∀ x ∈ g.2.1, InBlockOrFresh base len net.nextId x.1 ∧ InBlockOrFresh base len net.nextId x.2 ∧ x.1 ≠ base + 2 ∧ x.2 ≠ base + 2) := by
    intro g hg; rcases hRng3 g hg with ⟨_, hg1, hgx, j, hj, hg2⟩
    refine ⟨?_, ?_, ⟨j, hj, hg2⟩, fun x hx => ?_⟩
    · rcases hg1 with rfl | hge
      · rcases hLamSubRng with ⟨h1, h2⟩ | hge
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr hge
      · exact Or.inr (by omega)
    · rcases hg1 with rfl | hge
      · exact (hOutSubNe (base + 2) (by omega)).1.symm
      · omega
    · rcases hgx x hx with ⟨y, hy, hx1, hx2⟩ | ⟨hge1, hge2⟩
      · exact ⟨by rcases (hXsSubRng y hy).1 with ⟨h1, h2⟩ | hge; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr (by omega), by rcases (hXsSubRng y hy).2 with ⟨h1, h2⟩ | hge; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr (by omega),
               hx1 ▸ ((hOutSubNe (base + 2) (by omega)).2 y hy).1.symm, hx2 ▸ ((hOutSubNe (base + 2) (by omega)).2 y hy).2.symm⟩
      · exact ⟨Or.inr (by omega), Or.inr (by omega), by omega, by omega⟩
  have hGsOutNe : ∀ id, id < net.nextId → ¬ (base ≤ id ∧ id < base + len) → ∀ g ∈ gs, id ≠ g.1 ∧ id ≠ g.2.2 ∧ ∀ x ∈ g.2.1, id ≠ x.1 ∧ id ≠ x.2 := fun id hlt hout g hg => by rcases hGsRng g hg with ⟨hg1, _, ⟨j, hj, hg2⟩, hgx⟩; exact ⟨inBlockOrFresh_ne_of_lt hg1 hout hlt, by rw [hg2]; exact (ne_of_out_range hout (by clear hout; omega) (by clear hout; omega)).symm, fun x hx => ⟨inBlockOrFresh_ne_of_lt (hgx x hx).1 hout hlt, inBlockOrFresh_ne_of_lt (hgx x hx).2.1 hout hlt⟩⟩
  have hwIn3 : ⟨.node (base + 2) .p1, lamBetaDSpineNextDst (.node (base + 2) .p2) gs, PosHomeo.id⟩ ∈ net3.wires := (by cases gs with | nil => exact False.elim hBot3 | cons hd _ => dsimp only at hBot3; simp only [lamBetaDSpineNextDst]; rw [hBot3]; exact hw2k_3); have hFlat := macro_flatten_evalLamBetaDSpine_any (P_in := PosHomeo.id) gs hC3 hLoop3 hSp3 hwIn3 (fun _ => rfl) (fun g hg => hGsOutNe lid hlt_lid (hLidOutFun lid rfl) g hg)
    (fun g hg sl => by
      rcases hGsRng g hg with ⟨_, hGne2, ⟨j, _, hg2⟩, hGx⟩; let hDL := fun id sl' (heq : dstL = .node id sl') => hGsOutNe id (hlt_dstL id sl' heq) (hDstLOut id sl' heq) g hg
      exact ⟨endpoint_ne_of_id_ne hGne2.symm, by rw [hg2]; exact endpoint_ne_of_id_ne (by omega), fun x hx => ⟨endpoint_ne_of_id_ne (hGx x hx).2.2.1.symm, endpoint_ne_of_id_ne (hGx x hx).2.2.2.symm⟩, endpoint_ne_of_id_ne hGne2.symm, by rw [hg2]; exact endpoint_ne_of_id_ne (by omega), fun x hx => ⟨endpoint_ne_of_id_ne (hGx x hx).2.2.1.symm, endpoint_ne_of_id_ne (hGx x hx).2.2.2.symm⟩, fun h => (hDL _ _ h).1 rfl, fun h => (hDL _ _ h).2.1 rfl, fun x hx => ⟨fun h => ((hDL _ _ h).2.2 x hx).1 rfl, fun h => ((hDL _ _ h).2.2 x hx).2 rfl⟩⟩)
  rcases hFlat with ⟨schedF, netF, pnsF, hRunF, hCommF, hCF, hnidF, hTrF, hChAll, hLoopF, hndF, hkeepF⟩
  refine ⟨sched1 ++ ((base + 1, base) :: (schedP ++ schedF)), base + 2, gs.flatMap (fun g => g.2.1), netF, pns1 ++ (none :: (pnsP ++ pnsF)), runOpSched_append_pair hRun1 (by rw [runOpSched_step hnet2 hpn2, runOpSched_append_pair hRunP hRunF]), by simp only [count_comm_append, List.count_cons, show (none == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hComm1, hCommP, hCommF, hLen1]; rfl, by rw [list_flatMap_length_const gs (fun g => g.2.1) xsSub.length (fun g hg => (hRng3 g hg).1), hGsLen, hLen1]; rfl, hCF, by omega, validNBH1LoopTrace_append_pair hRun1 hTr1 (validTrace_step hnet2 (singleLoopCert hC1 hwLpL_1 hwLpLok_1) hV2 (validNBH1LoopTrace_append_pair hRunP hTrP hTrF)), ⟨⟨_, hndF _ hLamX3 (fun g hg => by rcases hGsRng g hg with ⟨_, hGne2, ⟨j, _, hg2⟩, _⟩; exact ⟨hGne2.symm, by (try dsimp only); omega⟩), rfl, rfl⟩, ⟨_, hkeepF _ hXDst_3 (fun g hg sl => by rcases hGsRng g hg with ⟨_, hGne2, ⟨j, _, hg2⟩, _⟩; let hD := fun id sl' (heq : dst = .node id sl') => hGsOutNe id (hlt_dst id sl' heq) (hDstOut id sl' heq) g hg; exact ⟨endpoint_ne_of_id_ne hGne2.symm, fun h => (hD _ _ h).1 rfl, by rw [hg2]; exact endpoint_ne_of_id_ne (by omega), fun h => (hD _ _ h).2.1 rfl⟩)⟩, fun x hx => by rcases List.mem_flatMap.mp hx with ⟨g, hg, hxg⟩; exact ⟨(hGsRng g hg).2.2.2 x hxg |>.2.2.1.symm, (hGsRng g hg).2.2.2 x hxg |>.2.2.2.symm⟩, hChAll⟩, Or.inl ⟨by omega, by omega⟩, fun x hx => by rcases List.mem_flatMap.mp hx with ⟨g, hg, hxg⟩; exact ⟨(hGsRng g hg).2.2.2 x hxg |>.1, (hGsRng g hg).2.2.2 x hxg |>.2.1⟩, hLoopF, fun nd hnd hout =>
            let hlt := hC.wf.idLt nd hnd
            hndF nd (hnd3 nd ((hnd2 nd).mpr ⟨hnd1 nd hnd (out_subrange hout (by clear hout; omega) (by clear hout; omega)),
              (ne_of_out_range hout (by clear hout; omega) (by clear hout; omega)).symm, (ne_of_out_range hout (by clear hout; omega) (by clear hout; omega)).symm⟩)
              (inBlockOrFresh_ne_of_lt hLamSubRng (out_subrange hout (by clear hout; omega) (by clear hout; omega)) hlt)
              (fun x hx => ⟨inBlockOrFresh_ne_of_lt (hXsSubRng x hx).1 (out_subrange hout (by clear hout; omega) (by clear hout; omega)) hlt,
                            inBlockOrFresh_ne_of_lt (hXsSubRng x hx).2 (out_subrange hout (by clear hout; omega) (by clear hout; omega)) hlt⟩)
              (fun j hj => (ne_of_out_range hout (by clear hout; omega) (by clear hout; omega)).symm))
              (fun g hg => ⟨(hGsOutNe nd.id hlt hout g hg).1, (hGsOutNe nd.id hlt hout g hg).2.1⟩), fun e he hs hd =>
            let hlt := hC.wf.wireLt e he
            hkeepF e (hkeep3 e (hk2 e (hkeep1 e he (fun id sl h h2 => hs id sl h ⟨by omega, by omega⟩) (fun id sl h h2 => hd id sl h ⟨by omega, by omega⟩))
              (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨Nat.le_refl _, by omega⟩, fun h => hd _ _ h ⟨Nat.le_refl _, by omega⟩⟩))
              (fun sl =>
                let pS := hOutSubEp e.src (fun id sl' h => ⟨hlt.1 id sl' h, fun h2 => hs id sl' h ⟨by omega, by omega⟩⟩) sl; let pD := hOutSubEp e.dst (fun id sl' h => ⟨hlt.2 id sl' h, fun h2 => hd id sl' h ⟨by omega, by omega⟩⟩) sl
                ⟨pS.1, pD.1, fun x hx => ⟨(pS.2 x hx).1, (pD.2 x hx).1, (pS.2 x hx).2, (pD.2 x hx).2⟩,
                 fun j hj => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩⟩))
              (fun g hg sl => ⟨fun h => (hGsOutNe _ (hlt.1 _ _ h) (hs _ _ h) g hg).1 rfl, fun h => (hGsOutNe _ (hlt.2 _ _ h) (hd _ _ h) g hg).1 rfl, fun h => (hGsOutNe _ (hlt.1 _ _ h) (hs _ _ h) g hg).2.1 rfl, fun h => (hGsOutNe _ (hlt.2 _ _ h) (hd _ _ h) g hg).2.1 rfl⟩)⟩
private theorem theorem_combBlock_to_cleanLamBetaDChain (b : CombH1Block) : CombBlockRedSpec b := by
  induction b with
  | dupD => exact combBlock_red_dupD
  | idBlock => exact combBlock_red_idBlock
  | kxiGuard => exact combBlock_red_kxiGuard
  | cKGuard => exact combBlock_red_cKGuard
  | sDupD => exact combBlock_red_sDupD
  | seq b1 b2 ih1 ih2 => exact combBlock_red_seq b1 b2 ih1 ih2
  | bComp b1 b2 ih1 ih2 => exact combBlock_red_bComp b1 b2 ih1 ih2
  | cFlipB b1 b2 ih1 ih2 => exact combBlock_red_cFlipB b1 b2 ih1 ih2
  | wDiagB b ih => exact combBlock_red_wDiagB b ih
  | churchIter k b ih => exact combBlock_red_churchIter k b ih
/- **STRUCTURAL INDUCTION COMPILER FOR ALL 6 CONSTRUCTORS OF `CombH1Program`**
    (`theorem_combProg_to_cleanLoopGadget`): Reduces EVERY `IsCombProgGraph net base dst P` (`baseI`, `baseKXI`, `appBlock`, `appProg`, `sApp = S b1 b2 P`, `cKApp = C K P2 P1`) inside ANY clean net to a single
    `CleanLoopGadget netF finalId dst`, emitting **EXACTLY `combProgCommCount P`** live
    `some .comm` events while preserving `CleanOpState`, `ValidNBH1LoopTrace`, and external net! -/
private def CombProgRedSpec (P : CombH1Program) : Prop := ∀ {net : OpNet}, CleanOpState net → ∀ (base : Nat) (dst : PortEndpoint), base + combProgNodeCount P ≤ net.nextId → IsCombProgGraph net base dst P → (∀ id sl, dst = .node id sl → ¬ (base ≤ id ∧ id < base + combProgNodeCount P)) → ∃ (sched : List (Nat × Nat)) (finalId : Nat) (netF : OpNet) (pns : List (Option PNKind)), runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧ pns.count (some .comm) = combProgCommCount P ∧ CleanOpState netF ∧ net.nextId ≤ netF.nextId ∧ ValidNBH1LoopTrace net sched ∧ CleanLoopGadget netF finalId dst ∧ InBlockOrFresh base (combProgNodeCount P) net.nextId finalId ∧ (∀ nd ∈ net.nodes, ¬ (base ≤ nd.id ∧ nd.id < base + combProgNodeCount P) → nd ∈ netF.nodes) ∧ (∀ e ∈ net.wires, (∀ id sl, e.src = .node id sl → ¬ (base ≤ id ∧ id < base + combProgNodeCount P)) → (∀ id sl, e.dst = .node id sl → ¬ (base ≤ id ∧ id < base + combProgNodeCount P)) → e ∈ netF.wires)
private theorem combProg_red_baseI : CombProgRedSpec .baseI := by
  intro net hC base dst _ hG _; rcases hG with ⟨hL, hw0, hw1⟩
  exact ⟨[], base, net, [], rfl, rfl, hC, Nat.le_refl _, ⟨singleLoopCert hC hw1 h1Ok_id⟩, ⟨hL, ⟨PosHomeo.id, hw0⟩, ⟨PosHomeo.id, hw1, h1Ok_id⟩⟩, Or.inl ⟨Nat.le_refl _, Nat.lt_succ_self base⟩, fun _ h _ => h, fun _ h _ _ => h⟩
private theorem combProg_red_baseKXI : CombProgRedSpec .baseKXI := by
  intro net hC base dst _ hG hDstOut; rcases hG with ⟨n0, n1, n2, n3, n4, n5, n6, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, hno⟩
  have hK4 := macro_reduceKXI_step4 hC base n0 n1 n2 n3 n4 n5 n6 w0 w5 w9 w6 w7 w1 w3 w2 w4 w8 hno (fun k hk sl h => hDstOut _ sl h ⟨Nat.le_add_right _ _, by dsimp [combProgNodeCount]; omega⟩); rcases hK4 with ⟨netF, hRun4, hCF, hnidF, hTr4, hLoopF, _, hndF, hkeepF⟩
  exact ⟨[(base + 3, base + 2), (base + 4, base + 1), (base + 6, base + 5), (net.nextId, net.nextId + 1)], base, netF, [none, none, none, none], hRun4, rfl, hCF, by omega, hTr4, hLoopF, Or.inl ⟨Nat.le_refl _, by dsimp [combProgNodeCount]; omega⟩, fun nd hnd hout => hndF nd hnd (fun k h1 h2 => (ne_of_out_range hout (by omega) (by dsimp [combProgNodeCount]; omega)).symm), fun e he hs hd => hkeepF e he (fun k h1 h2 sl => ⟨fun h => hs _ sl h ⟨by omega, by dsimp [combProgNodeCount]; omega⟩, fun h => hd _ sl h ⟨by omega, by dsimp [combProgNodeCount]; omega⟩⟩) (fun h => hs _ _ h ⟨Nat.le_refl _, by dsimp [combProgNodeCount]; omega⟩) (fun h => hd _ _ h ⟨Nat.le_refl _, by dsimp [combProgNodeCount]; omega⟩)
           (fun h => hs _ _ h ⟨Nat.le_refl _, by dsimp [combProgNodeCount]; omega⟩) (fun h => hd _ _ h ⟨Nat.le_refl _, by dsimp [combProgNodeCount]; omega⟩)⟩
private theorem combProg_red_appBlock (b : CombH1Block) (p : CombH1Program) (ihp : CombProgRedSpec p) : CombProgRedSpec (.appBlock b p) := by
  intro net hC base dst hBound hG hDstOut; let lb := combBlockNodeCount b; let lp := combProgNodeCount p; let pBase := base + 1 + lb; have hLenEq : combProgNodeCount (.appBlock b p) = 1 + lb + lp := rfl; have hpBaseEq : pBase = base + 1 + lb := rfl; rcases hG with ⟨hApp0, hwOut, hGb, hGp⟩
  have hlt_dst : ∀ id sl, dst = .node id sl → id < net.nextId := (hC.wf.wireLt _ hwOut).2; have hIHp := ihp hC pBase (.node base .p1) (by dsimp [pBase]; omega) hGp (fun _ _ h => by cases h; dsimp [pBase]; omega); rcases hIHp with ⟨sched1, lid, net1, pns1, hRun1, hComm1, hC1, hnid1, hTr1, hLoop1, hLidRng, hnd1, hkeep1⟩
  have hRun1Net : (runOpSched (fun _ => nativeBetaBridge) net sched1).1 = net1 := congrArg Prod.fst hRun1; have hGb_1 : IsCombBlockGraph net1 (base + 1) (.node base .p0) b := isCombBlockGraph_preserve hGb (fun nd hnd h1 h2 => hnd1 nd hnd (by dsimp [pBase]; omega))
      (fun e he id sl hs h1 h2 => ⟨fun hd => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [pBase]; omega) (fun _ _ h => by rw [hd] at h; cases h; dsimp [pBase]; omega),
        fun id2 sl2 hd h3 h4 => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [pBase]; omega) (fun _ _ h => by rw [hd] at h; cases h; dsimp [pBase]; omega)⟩)
      (fun eid h1 h2 hno => by rw [← hRun1Net]; exact (runOpSched_preserves_noAuxWires _ (by omega) hno sched1).1)
  have hLidOutB : ¬ (base + 1 ≤ lid ∧ lid < base + 1 + lb) := fun ⟨h1, h2⟩ => by rcases hLidRng with ⟨hp1, _⟩ | hge <;> dsimp [pBase] at * <;> omega
  have hLidNe0 : lid ≠ base := (by rcases hLidRng with ⟨hp1, _⟩ | hge <;> dsimp [pBase] at * <;> omega); have hBlk := theorem_combBlock_to_cleanLamBetaDChain b hC1 (base + 1) lid (.node base .p0) (.node base .p1) (by omega) hGb_1 hLoop1 hLidOutB (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega); rcases hBlk with ⟨sched2, lamB, xsB, net2, pns2, hRun2, hComm2, _, hC2, hnid2, hTr2, hLam2, hLamRng, hXsRng, hLoop2, hnd2, hkeep2⟩
  have hlt_lid1 : lid < net1.nextId := (by obtain ⟨u, hu, hid, _⟩ := hLoop1.hasL; exact hid ▸ hC1.wf.idLt u hu); have hOutB : ∀ id, id < net1.nextId → ¬ (base + 1 ≤ id ∧ id < base + 1 + lb) → id ≠ lamB ∧ ∀ x ∈ xsB, id ≠ x.1 ∧ id ≠ x.2 := fun id hlt ho => ⟨inBlockOrFresh_ne_of_lt hLamRng ho hlt, fun x hx => ⟨inBlockOrFresh_ne_of_lt (hXsRng x hx).1 ho hlt, inBlockOrFresh_ne_of_lt (hXsRng x hx).2 ho hlt⟩⟩
  have hApp0_2 := hnd2 _ (hnd1 _ hApp0 (by (try dsimp only); omega)) (by (try dsimp only); omega); have hwOut_2 := hkeep2 _ (hkeep1 _ hwOut (fun _ _ h => by cases h; dsimp [pBase]; omega) (fun id sl h => out_subrange (hDstOut id sl h) (by dsimp [pBase]; omega) (by dsimp [pBase]; omega)))
    (fun _ _ h => by cases h; omega) (fun id sl h => out_subrange (hDstOut id sl h) (by omega) (by omega))
  have hSp2 : EvalLamBetaDSpine (fun _ => True) net2 dst [(lamB, xsB, base)] :=
    ⟨hLam2, ⟨_, hApp0_2, rfl, rfl⟩, ⟨PosHomeo.id, hwOut_2, trivial⟩, hOutB base (by omega) (by omega), fun sl => let hD := fun id sl' (h : dst = .node id sl') => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), Nat.lt_of_lt_of_le (hlt_dst id sl' h) hnid1⟩
       ⟨inBlockOrFresh_ep_ne hLamRng hD sl, fun h => hDstOut _ _ h ⟨Nat.le_refl _, by omega⟩, fun x hx => ⟨inBlockOrFresh_ep_ne (hXsRng x hx).1 hD sl, inBlockOrFresh_ep_ne (hXsRng x hx).2 hD sl⟩⟩, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  have hEval := evalLamBetaDSpine_any [(lamB, xsB, base)] hC2 lid dst hSp2 hLoop2 (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨(hOutB lid hlt_lid1 hLidOutB).1, hLidNe0, (hOutB lid hlt_lid1 hLidOutB).2⟩)
    (fun sl h => by have hlt := hlt_dst _ _ h; have hout := hDstOut _ _ h; rcases hLidRng with ⟨hp1, hp2⟩ | hge; exact hout ⟨by dsimp [pBase] at hp1; omega, by dsimp [pBase] at hp2; omega⟩; omega)
    (fun g hg sl => by
      simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); let hD : ∀ id sl', dst = .node id sl' → ¬ (base + 1 ≤ id ∧ id < base + 1 + lb) ∧ id < net1.nextId := fun id sl' h => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), Nat.lt_of_lt_of_le (hlt_dst id sl' h) hnid1⟩
      exact ⟨inBlockOrFresh_ep_ne hLamRng hD sl, fun h => hDstOut _ _ h ⟨Nat.le_refl _, by omega⟩, fun x hx => ⟨inBlockOrFresh_ep_ne (hXsRng x hx).1 hD sl, inBlockOrFresh_ep_ne (hXsRng x hx).2 hD sl⟩⟩)
  rcases hEval with ⟨sched3, finalId, netF, pns3, hRun3, hComm3, hCF, hnid3, hFinRng, hTr3, hLoopF, hnd3, hkeep3⟩
  refine ⟨sched1 ++ (sched2 ++ sched3), finalId, netF, pns1 ++ (pns2 ++ pns3), runOpSched_append_pair hRun1 (runOpSched_append_pair hRun2 hRun3), by simp only [count_comm_append, hComm1, hComm2, hComm3, Nat.add_zero, combProgCommCount]; omega, hCF, by omega, validNBH1LoopTrace_append_pair hRun1 hTr1 (validNBH1LoopTrace_append_pair hRun2 hTr2 hTr3), hLoopF, by rcases hFinRng with rfl | hge; rcases hLidRng with ⟨hp1, hp2⟩ | hge1; exact Or.inl ⟨by dsimp [pBase] at hp1; omega, by dsimp [pBase] at hp2; omega⟩; exact Or.inr hge1; exact Or.inr (by omega), fun nd hnd hout =>
            let hlt := hC.wf.idLt nd hnd; let hneLid : nd.id ≠ lid := inBlockOrFresh_ne_of_lt hLidRng (out_subrange hout (by dsimp [pBase]; omega) (by dsimp [pBase]; omega)) hlt
            hnd3 nd (hnd2 nd (hnd1 nd hnd (out_subrange hout (by dsimp [pBase]; omega) (by dsimp [pBase]; omega))) (out_subrange hout (by omega) (by omega))) hneLid (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); have p := hOutB nd.id (by omega) (out_subrange hout (by omega) (by omega)); exact ⟨p.1, (ne_of_out_range hout (Nat.le_refl _) (by omega)).symm, p.2⟩),
          fun e he hs hd =>
            let hlt := hC.wf.wireLt e he
            hkeep3 e (hkeep2 e (hkeep1 e he (fun id sl h => out_subrange (hs id sl h) (by dsimp [pBase]; omega) (by dsimp [pBase]; omega))
              (fun id sl h => out_subrange (hd id sl h) (by dsimp [pBase]; omega) (by dsimp [pBase]; omega)))
              (fun id sl h => out_subrange (hs id sl h) (by omega) (by omega)) (fun id sl h => out_subrange (hd id sl h) (by omega) (by omega)))
              (fun sl => ⟨inBlockOrFresh_ep_ne hLidRng (fun id sl' h => ⟨out_subrange (hs id sl' h) (by dsimp [pBase]; omega) (by dsimp [pBase]; omega), hlt.1 id sl' h⟩) sl, inBlockOrFresh_ep_ne hLidRng (fun id sl' h => ⟨out_subrange (hd id sl' h) (by dsimp [pBase]; omega) (by dsimp [pBase]; omega), hlt.2 id sl' h⟩) sl,
                fun g hg => by
                  simp only [List.mem_singleton] at hg; subst hg; (try dsimp only)
                  exact ⟨inBlockOrFresh_ep_ne hLamRng (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), by have := hlt.1 id sl' h; omega⟩) sl, inBlockOrFresh_ep_ne hLamRng (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), by have := hlt.2 id sl' h; omega⟩) sl, fun h => hs _ _ h ⟨Nat.le_refl _, by omega⟩, fun h => hd _ _ h ⟨Nat.le_refl _, by omega⟩,
                         fun x hx => ⟨inBlockOrFresh_ep_ne (hXsRng x hx).1 (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), by have := hlt.1 id sl' h; omega⟩) sl, inBlockOrFresh_ep_ne (hXsRng x hx).1 (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), by have := hlt.2 id sl' h; omega⟩) sl, inBlockOrFresh_ep_ne (hXsRng x hx).2 (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), by have := hlt.1 id sl' h; omega⟩) sl,
                                      inBlockOrFresh_ep_ne (hXsRng x hx).2 (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), by have := hlt.2 id sl' h; omega⟩) sl⟩⟩⟩)⟩
private theorem combProg_red_appProg (p1 p2 : CombH1Program) (ih1 : CombProgRedSpec p1) (ih2 : CombProgRedSpec p2) : CombProgRedSpec (.appProg p1 p2) := by
  intro net hC base dst hBound hG hDstOut; let lp1 := combProgNodeCount p1; let lp2 := combProgNodeCount p2; let p2Base := base + 1 + lp1; have hLenEq : combProgNodeCount (.appProg p1 p2) = 1 + lp1 + lp2 := rfl; rcases hG with ⟨hApp0, hwOut, hG1, hG2⟩
  have hlt_dst : ∀ id sl, dst = .node id sl → id < net.nextId := (hC.wf.wireLt _ hwOut).2; have hIH1 := ih1 hC (base + 1) (.node base .p0) (by omega) hG1 (fun _ _ h => by cases h; omega); rcases hIH1 with ⟨sched1, lid1, net1, pns1, hRun1, hComm1, hC1, hnid1, hTr1, hLoop1, hLid1Rng, hnd1, hkeep1⟩
  have hRun1Net : (runOpSched (fun _ => nativeBetaBridge) net sched1).1 = net1 := congrArg Prod.fst hRun1; have hG2_1 : IsCombProgGraph net1 p2Base (.node base .p1) p2 := isCombProgGraph_preserve hG2 (fun nd hnd h1 h2 => hnd1 nd hnd (by dsimp [p2Base] at h1; omega))
      (fun e he id sl hs h1 h2 => ⟨fun hd => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [p2Base] at h1; omega) (fun _ _ h => by rw [hd] at h; cases h; omega),
        fun id2 sl2 hd h3 h4 => hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [p2Base] at h1; omega) (fun _ _ h => by rw [hd] at h; cases h; dsimp [p2Base] at h3; omega)⟩)
      (fun eid h1 h2 hno => by rw [← hRun1Net]; exact (runOpSched_preserves_noAuxWires _ (by dsimp [p2Base] at h2; omega) hno sched1).1)
  have hIH2 := ih2 hC1 p2Base (.node base .p1) (by dsimp [p2Base]; omega) hG2_1 (fun _ _ h => by cases h; dsimp [p2Base]; omega); rcases hIH2 with ⟨sched2, lid2, net2, pns2, hRun2, hComm2, hC2, hnid2, hTr2, hLoop2, hLid2Rng, hnd2, hkeep2⟩
  have hlt1_lid1 : lid1 < net1.nextId := (by obtain ⟨u, hu, hid, _⟩ := hLoop1.hasL; exact hid ▸ hC1.wf.idLt u hu); have hNot2_lid1 : ¬ (p2Base ≤ lid1 ∧ lid1 < p2Base + lp2) := fun ⟨h1, h2⟩ => by rcases hLid1Rng with ⟨_, hb⟩ | hge <;> dsimp [p2Base] at * <;> omega
  have hLoop1_2 : CleanLoopGadget net2 lid1 (.node base .p0) := by
    obtain ⟨w10, hw10⟩ := hLoop1.hasW0; exact cleanLoopGadget_preserve hLoop1 ⟨w10, hkeep2 _ hw10 (fun _ _ h => by cases h; exact hNot2_lid1) (fun _ _ h => by cases h; dsimp [p2Base]; omega)⟩
      (fun nd hnd hid => hnd2 nd hnd (hid ▸ hNot2_lid1))
      (fun e he hs hd => hkeep2 e he (fun _ _ h => by rw [hs] at h; cases h; exact hNot2_lid1) (fun _ _ h => by rw [hd] at h; cases h; exact hNot2_lid1))
  have hA0_2 := hnd2 _ (hnd1 _ hApp0 (by (try dsimp only); omega)) (by (try dsimp only [p2Base]); omega); have hwOut_2 := hkeep2 _ (hkeep1 _ hwOut (fun _ _ h => by cases h; omega) (fun id sl h => out_subrange (hDstOut id sl h) (by omega) (by omega)))
    (fun _ _ h => by cases h; dsimp [p2Base]; omega) (fun id sl h => out_subrange (hDstOut id sl h) (by dsimp [p2Base]; omega) (by dsimp [p2Base]; omega))
  have hAp := macro_applyLoop_to_loop hC2 hLoop1_2 hLoop2 ⟨_, hA0_2, rfl, rfl⟩ ⟨PosHomeo.id, hwOut_2⟩
    ⟨inBlockOrFresh_ne_of_lt hLid2Rng hNot2_lid1 hlt1_lid1, (inBlockOrFresh_ne_of_lt hLid1Rng (by omega) (by omega)).symm,
     (inBlockOrFresh_ne_of_lt hLid2Rng (by dsimp [p2Base]; omega) (by omega)).symm⟩
    (fun sl => ⟨inBlockOrFresh_ep_ne hLid1Rng (fun id sl' h => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), hlt_dst id sl' h⟩) sl,
                fun h => hDstOut _ _ h ⟨Nat.le_refl _, by omega⟩⟩)
  rcases hAp with ⟨netF, hRun3, hCF, hnid3, hTr3, hLoopF, hnd3, hkeep3⟩
  refine ⟨sched1 ++ (sched2 ++ [(lid1, base)]), lid2, netF, pns1 ++ (pns2 ++ [none]), runOpSched_append_pair hRun1 (runOpSched_append_pair hRun2 hRun3), by simp only [count_comm_append, List.count_cons, List.count_nil, show (none == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, hComm1, hComm2, Nat.add_zero]; rfl, hCF, by omega, validNBH1LoopTrace_append_pair hRun1 hTr1 (validNBH1LoopTrace_append_pair hRun2 hTr2 hTr3), hLoopF, by rcases hLid2Rng with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by dsimp [p2Base] at ha; omega, by dsimp [p2Base] at hb; omega⟩; exact Or.inr (by omega), fun nd hnd hout =>
            let hlt := hC.wf.idLt nd hnd
            hnd3 nd (hnd2 nd (hnd1 nd hnd (out_subrange hout (by omega) (by omega))) (out_subrange hout (by dsimp [p2Base]; omega) (by dsimp [p2Base]; omega))) (inBlockOrFresh_ne_of_lt hLid1Rng (out_subrange hout (by omega) (by omega)) hlt) (ne_of_out_range hout (Nat.le_refl _) (by omega)).symm, fun e he hs hd =>
            let hlt := hC.wf.wireLt e he
            hkeep3 e (hkeep2 e (hkeep1 e he (fun id sl h => out_subrange (hs id sl h) (by omega) (by omega)) (fun id sl h => out_subrange (hd id sl h) (by omega) (by omega))) (fun id sl h => out_subrange (hs id sl h) (by dsimp [p2Base]; omega) (by dsimp [p2Base]; omega))
              (fun id sl h => out_subrange (hd id sl h) (by dsimp [p2Base]; omega) (by dsimp [p2Base]; omega)))
              (fun sl => ⟨inBlockOrFresh_ep_ne hLid1Rng (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), hlt.1 id sl' h⟩) sl, inBlockOrFresh_ep_ne hLid1Rng (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), hlt.2 id sl' h⟩) sl,
                fun h => hs _ _ h ⟨Nat.le_refl _, by omega⟩, fun h => hd _ _ h ⟨Nat.le_refl _, by omega⟩⟩)⟩
set_option maxHeartbeats 600000 in
private theorem combProg_red_sApp (b1 b2 : CombH1Block) (p : CombH1Program) (ihp : CombProgRedSpec p) : CombProgRedSpec (.sApp b1 b2 p) := by
  intro net hC base dst hBound hG hDstOut; let lb1 := combBlockNodeCount b1; let lb2 := combBlockNodeCount b2; let lp := combProgNodeCount p; let b1Base := base + 10; let b2Base := base + 10 + lb1; let pBase := base + 10 + lb1 + lb2; have hLenEq : combProgNodeCount (.sApp b1 b2 p) = 10 + lb1 + lb2 + lp := rfl; have hb1Eq : b1Base = base + 10 := rfl; have hb2Eq : b2Base = base + 10 + lb1 := rfl; have hpEq : pBase = base + 10 + lb1 + lb2 := rfl; rcases hG with ⟨hA0, hA1, hA2, hSG, hwOut, hw10, hw21, hGb1, hGb2, hGp⟩
  have hlt_dst : ∀ id sl, dst = .node id sl → id < net.nextId := (hC.wf.wireLt _ hwOut).2; have hIHp := ihp hC pBase (.node base .p1) (by dsimp [pBase]; omega) hGp (fun _ _ h => by cases h; dsimp [pBase]; omega); rcases hIHp with ⟨schedP, lidP, net1, pnsP, hRunP, hCommP, hC1, hnid1, hTrP, hLoop1, hLidPRng, hndP, hkeepP⟩
  have hRunPNet : (runOpSched (fun _ => nativeBetaBridge) net schedP).1 = net1 := congrArg Prod.fst hRunP; have hlt1_lidP : lidP < net1.nextId := (by obtain ⟨u, hu, hid, _⟩ := hLoop1.hasL; exact hid ▸ hC1.wf.idLt u hu); have hLidPOut1 : ¬ (b1Base ≤ lidP ∧ lidP < b1Base + lb1) := fun ⟨h1, h2⟩ => by rcases hLidPRng with ⟨hp1, _⟩ | hge <;> dsimp [b1Base, pBase] at * <;> omega
  have hLidPOut2 : ¬ (b2Base ≤ lidP ∧ lidP < b2Base + lb2) := fun ⟨h1, h2⟩ => by rcases hLidPRng with ⟨hp1, _⟩ | hge <;> dsimp [b2Base, pBase] at * <;> omega
  have hLidPOut10 : ∀ k < 10, base + k ≠ lidP := fun k hk hc => by rcases hLidPRng with ⟨hp1, _⟩ | hge <;> dsimp [pBase] at * <;> omega
  have hGb1_1 := isCombBlockGraph_preserve hGb1 (fun nd hnd h1 h2 => hndP nd hnd (by dsimp [pBase]; omega))
    (fun e he id sl hs h1 h2 => ⟨fun hd => hkeepP e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [pBase]; omega) (fun _ _ h => by rw [hd] at h; cases h; dsimp [pBase]; omega),
      fun id2 sl2 hd h3 h4 => hkeepP e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [pBase]; omega) (fun _ _ h => by rw [hd] at h; cases h; dsimp [pBase]; omega)⟩)
    (fun eid h1 h2 hno => by rw [← hRunPNet]; exact (runOpSched_preserves_noAuxWires _ (by omega) hno schedP).1)
  have hB1 := theorem_combBlock_to_cleanLamBetaDChain b1 hC1 b1Base lidP (.node (base + 2) .p1) (.node base .p1) (by dsimp [b1Base]; omega) hGb1_1 hLoop1 hLidPOut1 (fun _ _ h => by cases h; dsimp [b1Base]; omega) (fun _ _ h => by cases h; dsimp [b1Base]; omega); rcases hB1 with ⟨sched1, lam1, xs1, net2, pns1, hRun1, hComm1, _, hC2, hnid2, hTr1, hLam1_2, hLam1Rng, hXs1Rng, hLoop2, hnd1, hkeep1⟩
  have hRun1Net : (runOpSched (fun _ => nativeBetaBridge) net1 sched1).1 = net2 := congrArg Prod.fst hRun1; have hGb2_2 := isCombBlockGraph_preserve hGb2 (fun nd hnd h1 h2 => hnd1 nd (hndP nd hnd (by dsimp [pBase]; omega)) (by dsimp [b1Base]; omega))
    (fun e he id sl hs h1 h2 =>
      ⟨fun hd => hkeep1 e (hkeepP e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [pBase]; omega) (fun _ _ h => by rw [hd] at h; cases h; dsimp [pBase]; omega)) (fun _ _ h => by rw [hs] at h; cases h; dsimp [b1Base]; omega) (fun _ _ h => by rw [hd] at h; cases h; dsimp [b1Base]; omega), fun id2 sl2 hd h3 h4 => hkeep1 e (hkeepP e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [pBase]; omega) (fun _ _ h => by rw [hd] at h; cases h; dsimp [pBase]; omega))
         (fun _ _ h => by rw [hs] at h; cases h; dsimp [b1Base]; omega) (fun _ _ h => by rw [hd] at h; cases h; dsimp [b1Base]; omega)⟩)
    (fun eid h1 h2 hno => by
      have hno1 : NoAuxWires net1 eid := by rw [← hRunPNet]; exact (runOpSched_preserves_noAuxWires _ (by omega) hno schedP).1
      rw [← hRun1Net]; exact (runOpSched_preserves_noAuxWires _ (by omega) hno1 sched1).1)
  have hB2 := theorem_combBlock_to_cleanLamBetaDChain b2 hC2 b2Base lidP (.node (base + 1) .p1) (.node base .p1) (by dsimp [b2Base]; omega) hGb2_2 hLoop2 hLidPOut2 (fun _ _ h => by cases h; dsimp [b2Base]; omega) (fun _ _ h => by cases h; dsimp [b2Base]; omega); rcases hB2 with ⟨sched2, lam2, xs2, net3, pns2, hRun2, hComm2, _, hC3, hnid3, hTr2, hLam2_3, hLam2Rng, hXs2Rng, hLoop3, hnd2, hkeep2⟩
  have hKeep123Nd : ∀ nd ∈ net.nodes, ¬ (pBase ≤ nd.id ∧ nd.id < pBase + lp) → ¬ (b1Base ≤ nd.id ∧ nd.id < b1Base + lb1) → ¬ (b2Base ≤ nd.id ∧ nd.id < b2Base + lb2) → nd ∈ net3.nodes := fun nd hnd hP h1 h2 => hnd2 nd (hnd1 nd (hndP nd hnd hP) h1) h2
  have hKeep123W : ∀ e ∈ net.wires, (∀ id sl, e.src = .node id sl → ¬ (pBase ≤ id ∧ id < pBase + lp) ∧ ¬ (b1Base ≤ id ∧ id < b1Base + lb1) ∧ ¬ (b2Base ≤ id ∧ id < b2Base + lb2)) → (∀ id sl, e.dst = .node id sl → ¬ (pBase ≤ id ∧ id < pBase + lp) ∧ ¬ (b1Base ≤ id ∧ id < b1Base + lb1) ∧ ¬ (b2Base ≤ id ∧ id < b2Base + lb2)) → e ∈ net3.wires := fun e he hs hd => hkeep2 e (hkeep1 e (hkeepP e he (fun id sl h => (hs id sl h).1) (fun id sl h => (hd id sl h).1)) (fun id sl h => (hs id sl h).2.1) (fun id sl h => (hd id sl h).2.1)) (fun id sl h => (hs id sl h).2.2) (fun id sl h => (hd id sl h).2.2)
  have hSG_3 := hasSGraph_preserve hSG (fun nd hnd h1 h2 => hKeep123Nd nd hnd (by dsimp [pBase]; omega) (by dsimp [b1Base]; omega) (by dsimp [b2Base]; omega))
    (fun e he id sl hs h1 h2 =>
      ⟨fun hd => hKeep123W e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [pBase, b1Base, b2Base]; exact ⟨by omega, by omega, by omega⟩) (fun _ _ h => by rw [hd] at h; cases h; dsimp [pBase, b1Base, b2Base]; exact ⟨by omega, by omega, by omega⟩),
       fun id2 sl2 hd h3 h4 => hKeep123W e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [pBase, b1Base, b2Base]; exact ⟨by omega, by omega, by omega⟩) (fun _ _ h => by rw [hd] at h; cases h; dsimp [pBase, b1Base, b2Base]; exact ⟨by omega, by omega, by omega⟩)⟩)
  rcases hSG_3 with ⟨hS0, hS1, hS2, hS3, hS4, hS5, ⟨uSD, huSD, huSDid, huSDt, huSDfp⟩, hwS0, hw76, hw86, hw65, hw59, hw97, hw98, hw54, hw48, hw43, hw37⟩; have hOut1 : ∀ id, id < net1.nextId → ¬ (b1Base ≤ id ∧ id < b1Base + lb1) → id ≠ lam1 ∧ ∀ x ∈ xs1, id ≠ x.1 ∧ id ≠ x.2 := fun id hlt ho => ⟨inBlockOrFresh_ne_of_lt hLam1Rng ho hlt, fun x hx => ⟨inBlockOrFresh_ne_of_lt (hXs1Rng x hx).1 ho hlt, inBlockOrFresh_ne_of_lt (hXs1Rng x hx).2 ho hlt⟩⟩
  have hOut2 : ∀ id, id < net2.nextId → ¬ (b2Base ≤ id ∧ id < b2Base + lb2) → id ≠ lam2 ∧ ∀ y ∈ xs2, id ≠ y.1 ∧ id ≠ y.2 := fun id hlt ho => ⟨inBlockOrFresh_ne_of_lt hLam2Rng ho hlt, fun y hy => ⟨inBlockOrFresh_ne_of_lt (hXs2Rng y hy).1 ho hlt, inBlockOrFresh_ne_of_lt (hXs2Rng y hy).2 ho hlt⟩⟩
  have hNot2_1 : ∀ x, InBlockOrFresh b1Base lb1 net1.nextId x → ¬ (b2Base ≤ x ∧ x < b2Base + lb2) := fun x hx => by rcases hx with ⟨_, hb⟩ | hge <;> dsimp [b1Base, b2Base] at * <;> omega
  have hlt2_lam1 : lam1 < net2.nextId := (by obtain ⟨u, hu, hid, _⟩ := hLam1_2.hasLam; exact hid ▸ hC2.wf.idLt u hu); have hlt2_xs1 : ∀ x ∈ xs1, x.1 < net2.nextId ∧ x.2 < net2.nextId := betaDChain_lt_nextId hC2.wf hLam1_2.chain; obtain ⟨wL10, hwL10⟩ := hLam1_2.hasW0; obtain ⟨wL20, hwL20⟩ := hLam2_3.hasW0; obtain ⟨wLp0_3, hwLp0_3⟩ := hLoop3.hasW0; obtain ⟨wLpL_3, hwLpL_3, hwLpLok_3⟩ := hLoop3.hasWL; have hwL10_3 := hkeep2 _ hwL10 (fun _ _ h => by cases h; exact hNot2_1 lam1 hLam1Rng) (fun _ _ h => by cases h; dsimp [b2Base]; omega); have hBeta1 := step_beta_clean hC3 (base + 3) (base + 2) _ _ ⟨.node (base + 3) .p0, .node (base + 2) .p0, PosHomeo.id⟩
    hS0 (hKeep123Nd _ hA2 (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega))
    hwS0 rfl rfl rfl rfl rfl rfl hw37 hw43 hwL10_3
    (hKeep123W _ hw21 (fun _ _ h => by cases h; exact ⟨by omega, by omega, by omega⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega, by omega⟩))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
    (ep4_s (hOut1 (base + 3) (by omega) (by omega)).1.symm (hOut1 (base + 2) (by omega) (by omega)).1.symm) (ep4_s (by omega) (by omega))
  rcases hBeta1 with ⟨hfu4, hfv4, hfm4, hpn4, hC4, hnid4, hnd4, hwL1_7, hw4_1, hkeep4⟩; have hk4 := step_beta_clean_keep hkeep4; generalize hnet4 : (stepOpNet (fun _ => nativeBetaBridge) net3 (base + 3) (base + 2)).1 = net4 at *
  have hV4 : ValidNBH1StepLoop net3 (singleLoopCert hC3 hwLpL_3 hwLpLok_3) (base + 3) (base + 2) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu4 hfv4 hfm4 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLidPOut10 3 (by decide), hLidPOut10 2 (by decide)]
  have hwLpL_4 := hk4 _ hwLpL_3 (ep4_w (hLidPOut10 3 (by decide)).symm (hLidPOut10 3 (by decide)).symm (hLidPOut10 2 (by decide)).symm (hLidPOut10 2 (by decide)).symm); have hBeta2 := step_beta_clean hC4 (base + 4) (base + 1) _ _ ⟨.node (base + 4) .p0, .node (base + 1) .p0, _⟩ ((hnd4 _).mpr ⟨hS1, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd4 _).mpr ⟨hKeep123Nd _ hA1 (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega), (by (try dsimp only); omega), (by (try dsimp only); omega)⟩)
    hw4_1 rfl rfl rfl rfl rfl rfl
    (hk4 _ hw48 (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk4 _ hw54 (ep4_w (by omega) (by omega) (by omega) (by omega)))
    (hk4 _ hwL20 (ep4_w (hOut2 (base + 3) (by omega) (by omega)).1.symm (by (try dsimp only); omega) (hOut2 (base + 2) (by omega) (by omega)).1.symm (by (try dsimp only); omega)))
    (hk4 _ (hKeep123W _ hw10 (fun _ _ h => by cases h; exact ⟨by omega, by omega, by omega⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega, by omega⟩)) (ep4_w (by omega) (by omega) (by omega) (by omega)))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
    (ep4_s (hOut2 (base + 4) (by omega) (by omega)).1.symm (hOut2 (base + 1) (by omega) (by omega)).1.symm) (ep4_s (by omega) (by omega))
  rcases hBeta2 with ⟨hfu5, hfv5, hfm5, hpn5, hC5, hnid5, hnd5, hwL2_8, hw5_0, hkeep5⟩; have hk5 := step_beta_clean_keep hkeep5; generalize hnet5 : (stepOpNet (fun _ => nativeBetaBridge) net4 (base + 4) (base + 1)).1 = net5 at *
  have hV5 : ValidNBH1StepLoop net4 (singleLoopCert hC4 hwLpL_4 hwLpLok_3) (base + 4) (base + 1) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu5 hfv5 hfm5 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLidPOut10 4 (by decide), hLidPOut10 1 (by decide)]
  have hwLpL_5 := hk5 _ hwLpL_4 (ep4_w (hLidPOut10 4 (by decide)).symm (hLidPOut10 4 (by decide)).symm (hLidPOut10 1 (by decide)).symm (hLidPOut10 1 (by decide)).symm); have hBeta3 := step_beta_clean hC5 (base + 5) base _ _ ⟨.node (base + 5) .p0, .node base .p0, _⟩ ((hnd5 _).mpr ⟨(hnd4 _).mpr ⟨hS2, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd5 _).mpr ⟨(hnd4 _).mpr ⟨hKeep123Nd _ hA0 (by (try dsimp only); omega) (by (try dsimp only); omega) (by (try dsimp only); omega), (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩)
    hw5_0 rfl rfl rfl rfl rfl rfl
    (hk5 _ (hk4 _ hw59 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk5 _ (hk4 _ hw65 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega)))
    (hk5 _ (hk4 _ hwLp0_3 (ep4_w (hLidPOut10 3 (by decide)).symm (by (try dsimp only); omega) (hLidPOut10 2 (by decide)).symm (by (try dsimp only); omega)))
      (ep4_w (hLidPOut10 4 (by decide)).symm (by (try dsimp only); omega) (hLidPOut10 1 (by decide)).symm (by (try dsimp only); omega)))
    (hk5 _ (hk4 _ (hKeep123W _ hwOut (fun _ _ h => by cases h; exact ⟨by omega, by omega, by omega⟩) (fun id sl h => ⟨out_subrange (hDstOut id sl h) (by omega) (by omega), out_subrange (hDstOut id sl h) (by omega) (by omega), out_subrange (hDstOut id sl h) (by omega) (by omega)⟩))
      (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩))
      (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
    (ep4_s (hLidPOut10 5 (by decide)).symm (show base ≠ lidP from by simpa using hLidPOut10 0 (by decide)).symm)
    ⟨fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩
  rcases hBeta3 with ⟨hfu6, hfv6, hfm6, hpn6, hC6, hnid6, hnd6, hwLp_9, hw6_dst, hkeep6⟩; have hk6 := step_beta_clean_keep hkeep6; generalize hnet6 : (stepOpNet (fun _ => nativeBetaBridge) net5 (base + 5) base).1 = net6 at *
  have hV6 : ValidNBH1StepLoop net5 (singleLoopCert hC5 hwLpL_5 hwLpLok_3) (base + 5) base := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu6 hfv6 hfm6 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLidPOut10 5 (by decide), show base ≠ lidP from by simpa using hLidPOut10 0 (by decide)]
  have hKeep46Nd : ∀ nd ∈ net3.nodes, ¬ (base ≤ nd.id ∧ nd.id < base + 6) → nd ∈ net6.nodes := fun nd hnd ho =>
    (hnd6 nd).mpr ⟨(hnd5 nd).mpr ⟨(hnd4 nd).mpr ⟨hnd, (ne_of_out_range ho (by omega) (by omega)).symm, (ne_of_out_range ho (by omega) (by omega)).symm⟩,
      (ne_of_out_range ho (by omega) (by omega)).symm, (ne_of_out_range ho (by omega) (by omega)).symm⟩,
      (ne_of_out_range ho (by omega) (by omega)).symm, (ne_of_out_range ho (by omega) (by omega)).symm⟩
  have hKeep46W : ∀ e ∈ net3.wires, (∀ id sl, e.src = .node id sl → ¬ (base ≤ id ∧ id < base + 6)) → (∀ id sl, e.dst = .node id sl → ¬ (base ≤ id ∧ id < base + 6)) → e ∈ net6.wires := fun e he hs hd =>
    hk6 e (hk5 e (hk4 e he (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩))
      (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩))
      (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩)
  have hLoop6 : CleanLoopGadget net6 lidP (.node (base + 9) .p0) := cleanLoopGadget_preserve hLoop3 ⟨_, hwLp_9⟩ (fun nd hnd hid => hKeep46Nd nd hnd (fun ⟨h1, h2⟩ => by rcases hLidPRng with ⟨hp1, _⟩ | hge <;> dsimp [pBase] at * <;> omega))
      (fun e he hs hd => hKeep46W e he (fun _ _ h => by rw [hs] at h; cases h; rcases hLidPRng with ⟨hp1, _⟩ | hge <;> dsimp [pBase] at * <;> omega)
        (fun _ _ h => by rw [hd] at h; cases h; rcases hLidPRng with ⟨hp1, _⟩ | hge <;> dsimp [pBase] at * <;> omega))
  have hDupLp := macro_dupLoop_clean hC6 hLoop6 ⟨uSD, hKeep46Nd uSD huSD (by omega), huSDid, huSDt, huSDfp⟩ ⟨PosHomeo.id, hKeep46W _ hw97 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega)⟩
    ⟨PosHomeo.id, hKeep46W _ hw98 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega)⟩
    (hLidPOut10 9 (by decide)).symm
    (fun _ => ⟨endpoint_ne_of_id_ne (hLidPOut10 7 (by decide)), endpoint_ne_of_id_ne (by omega)⟩)
    (fun _ => ⟨endpoint_ne_of_id_ne (hLidPOut10 8 (by decide)), endpoint_ne_of_id_ne (by omega)⟩)
  rcases hDupLp with ⟨net7, hRunDup, hC7, hnid7, hTrDup, hL0_7, hL1_7, hndDup, hkeepDup⟩; let l0 := net6.nextId; let l1 := net6.nextId + 1; have hl0 : l0 = net6.nextId := rfl; have hl1 : l1 = net6.nextId + 1 := rfl; have hN6eq : net6.nextId = net3.nextId := by omega
  have hNot06_1 : ∀ x, InBlockOrFresh b1Base lb1 net1.nextId x → ¬ (base ≤ x ∧ x < base + 6) := fun x hx => by rcases hx with ⟨_, _⟩ | hge <;> dsimp [b1Base] at * <;> omega
  have hNot06_2 : ∀ x, InBlockOrFresh b2Base lb2 net2.nextId x → ¬ (base ≤ x ∧ x < base + 6) := fun x hx => by rcases hx with ⟨_, _⟩ | hge <;> dsimp [b2Base] at * <;> omega
  have hNeDup1 : ∀ x, InBlockOrFresh b1Base lb1 net1.nextId x → x ≠ lidP ∧ x ≠ base + 9 := fun x hx => ⟨(inBlockOrFresh_ne_of_lt hx hLidPOut1 hlt1_lidP).symm, (inBlockOrFresh_ne_of_lt hx (by dsimp [b1Base]; omega) (by omega)).symm⟩
  have hNeDup2 : ∀ x, InBlockOrFresh b2Base lb2 net2.nextId x → x ≠ lidP ∧ x ≠ base + 9 := fun x hx => ⟨(inBlockOrFresh_ne_of_lt hx hLidPOut2 (by omega)).symm, (inBlockOrFresh_ne_of_lt hx (by dsimp [b2Base]; omega) (by omega)).symm⟩
  have hLam1_7 : CleanLamBetaDChain net7 lam1 (.node (base + 7) .p0) xs1 := comb_cleanLamBetaDChain_preserve hLam1_2
      ⟨_, hkeepDup _ (hk6 _ (hk5 _ hwL1_7 (ep4_w (hOut1 (base + 4) (by omega) (by dsimp [b1Base]; omega)).1.symm (by omega) (hOut1 (base + 1) (by omega) (by dsimp [b1Base]; omega)).1.symm (by omega)))
        (ep4_w (hOut1 (base + 5) (by omega) (by dsimp [b1Base]; omega)).1.symm (by omega) (hOut1 base (by omega) (by dsimp [b1Base]; omega)).1.symm (by omega)))
        (fun _ => ⟨endpoint_ne_of_id_ne (hNeDup1 _ hLam1Rng).1, endpoint_ne_of_id_ne (hLidPOut10 7 (by decide)),
                   endpoint_ne_of_id_ne (hNeDup1 _ hLam1Rng).2, endpoint_ne_of_id_ne (by omega)⟩)⟩
      (fun nd hnd h => hndDup nd (hKeep46Nd nd (hnd2 nd hnd (by rcases h with h | ⟨x, hx, h | h⟩ <;> rw [h]; exact hNot2_1 _ hLam1Rng; exact hNot2_1 _ (hXs1Rng x hx).1; exact hNot2_1 _ (hXs1Rng x hx).2))
        (by rcases h with h | ⟨x, hx, h | h⟩ <;> rw [h]; exact hNot06_1 _ hLam1Rng; exact hNot06_1 _ (hXs1Rng x hx).1; exact hNot06_1 _ (hXs1Rng x hx).2))
        (by rcases h with h | ⟨x, hx, h | h⟩ <;> rw [h]; exact (hNeDup1 _ hLam1Rng).1; exact (hNeDup1 _ (hXs1Rng x hx).1).1; exact (hNeDup1 _ (hXs1Rng x hx).2).1)
        (by rcases h with h | ⟨x, hx, h | h⟩ <;> rw [h]; exact (hNeDup1 _ hLam1Rng).2; exact (hNeDup1 _ (hXs1Rng x hx).1).2; exact (hNeDup1 _ (hXs1Rng x hx).2).2))
      (fun e he hs hd => hkeepDup e (hKeep46W e (hkeep2 e he (fun _ _ h => by rcases hs with hs | ⟨x, hx, _, hs | hs⟩ <;> rw [hs] at h <;> cases h; exact hNot2_1 _ hLam1Rng; exact hNot2_1 _ (hXs1Rng x hx).1; exact hNot2_1 _ (hXs1Rng x hx).2)
        (fun _ _ h => by rcases hd with hd | ⟨x, hx, _, hd | hd⟩ <;> rw [hd] at h <;> cases h; exact hNot2_1 _ hLam1Rng; exact hNot2_1 _ (hXs1Rng x hx).1; exact hNot2_1 _ (hXs1Rng x hx).2))
        (fun _ _ h => by rcases hs with hs | ⟨x, hx, _, hs | hs⟩ <;> rw [hs] at h <;> cases h; exact hNot06_1 _ hLam1Rng; exact hNot06_1 _ (hXs1Rng x hx).1; exact hNot06_1 _ (hXs1Rng x hx).2)
        (fun _ _ h => by rcases hd with hd | ⟨x, hx, _, hd | hd⟩ <;> rw [hd] at h <;> cases h; exact hNot06_1 _ hLam1Rng; exact hNot06_1 _ (hXs1Rng x hx).1; exact hNot06_1 _ (hXs1Rng x hx).2))
        (fun _ => ⟨by rcases hs with hs | ⟨x, hx, _, hs | hs⟩ <;> rw [hs] <;> exact endpoint_ne_of_id_ne (by first | exact (hNeDup1 _ hLam1Rng).1 | exact (hNeDup1 _ (hXs1Rng x hx).1).1 | exact (hNeDup1 _ (hXs1Rng x hx).2).1), by rcases hd with hd | ⟨x, hx, _, hd | hd⟩ <;> rw [hd] <;> exact endpoint_ne_of_id_ne (by first | exact (hNeDup1 _ hLam1Rng).1 | exact (hNeDup1 _ (hXs1Rng x hx).1).1 | exact (hNeDup1 _ (hXs1Rng x hx).2).1), by rcases hs with hs | ⟨x, hx, _, hs | hs⟩ <;> rw [hs] <;> exact endpoint_ne_of_id_ne (by first | exact (hNeDup1 _ hLam1Rng).2 | exact (hNeDup1 _ (hXs1Rng x hx).1).2 | exact (hNeDup1 _ (hXs1Rng x hx).2).2),
          by rcases hd with hd | ⟨x, hx, _, hd | hd⟩ <;> rw [hd] <;> exact endpoint_ne_of_id_ne (by first | exact (hNeDup1 _ hLam1Rng).2 | exact (hNeDup1 _ (hXs1Rng x hx).1).2 | exact (hNeDup1 _ (hXs1Rng x hx).2).2)⟩))
  have hKeep37Nd : ∀ nd ∈ net3.nodes, ¬ (base ≤ nd.id ∧ nd.id < base + 6) → nd.id ≠ lidP → nd.id ≠ base + 9 → nd ∈ net7.nodes := fun nd hnd ho hL h9 => hndDup nd (hKeep46Nd nd hnd ho) hL h9
  have hKeep37W : ∀ e ∈ net3.wires, (∀ id sl, e.src = .node id sl → ¬ (base ≤ id ∧ id < base + 6) ∧ id ≠ lidP ∧ id ≠ base + 9) → (∀ id sl, e.dst = .node id sl → ¬ (base ≤ id ∧ id < base + 6) ∧ id ≠ lidP ∧ id ≠ base + 9) → e ∈ net7.wires := fun e he hs hd => hkeepDup e (hKeep46W e he (fun id sl h => (hs id sl h).1) (fun id sl h => (hd id sl h).1)) (fun _ => ⟨fun h => (hs _ _ h).2.1 rfl, fun h => (hd _ _ h).2.1 rfl, fun h => (hs _ _ h).2.2 rfl, fun h => (hd _ _ h).2.2 rfl⟩)
  have hSp1_7 : EvalLamBetaDSpine (fun _ => True) net7 (.node (base + 6) .p0) [(lam1, xs1, base + 7)] :=
    ⟨hLam1_7, ⟨_, hKeep37Nd _ hS4 (by (try dsimp only); omega) (hLidPOut10 7 (by decide)) (by (try dsimp only); omega), rfl, rfl⟩, ⟨PosHomeo.id, hKeep37W _ hw76 (fun _ _ h => by cases h; exact ⟨by omega, hLidPOut10 7 (by decide), by omega⟩) (fun _ _ h => by cases h; exact ⟨by omega, hLidPOut10 6 (by decide), by omega⟩), trivial⟩, hOut1 (base + 7) (by omega) (by dsimp [b1Base]; omega),
     fun _ => ⟨endpoint_ne_of_id_ne (hOut1 (base + 6) (by omega) (by dsimp [b1Base]; omega)).1, endpoint_ne_of_id_ne (by omega),
       fun x hx => ⟨endpoint_ne_of_id_ne ((hOut1 (base + 6) (by omega) (by dsimp [b1Base]; omega)).2 x hx).1, endpoint_ne_of_id_ne ((hOut1 (base + 6) (by omega) (by dsimp [b1Base]; omega)).2 x hx).2⟩⟩, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  have hEv1 := evalLamBetaDSpine_any [(lam1, xs1, base + 7)] hC7 l0 (.node (base + 6) .p0) hSp1_7 hL0_7 (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨by dsimp [l0]; omega, by dsimp [l0]; omega, fun x hx => ⟨by have := (hlt2_xs1 x hx).1; dsimp [l0]; omega, by have := (hlt2_xs1 x hx).2; dsimp [l0]; omega⟩⟩)
    (fun _ => endpoint_ne_of_id_ne (by dsimp [l0]; omega))
    (fun g hg _ => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨endpoint_ne_of_id_ne (hOut1 (base + 6) (by omega) (by dsimp [b1Base]; omega)).1, endpoint_ne_of_id_ne (by omega),
      fun x hx => ⟨endpoint_ne_of_id_ne ((hOut1 (base + 6) (by omega) (by dsimp [b1Base]; omega)).2 x hx).1, endpoint_ne_of_id_ne ((hOut1 (base + 6) (by omega) (by dsimp [b1Base]; omega)).2 x hx).2⟩⟩)
  rcases hEv1 with ⟨schedE1, f1, net8, pnsE1, hRunE1, hCommE1, hC8, hnid8, hf1Rng, hTrE1, hLf1_8, hndE1, hkeepE1⟩; have hNeEv1_2 : ∀ x, InBlockOrFresh b2Base lb2 net2.nextId x → x ≠ lam1 ∧ x ≠ base + 7 ∧ ∀ z ∈ xs1, x ≠ z.1 ∧ x ≠ z.2 := fun x hx => ⟨(inBlockOrFresh_ne_of_lt hx (hNot2_1 _ hLam1Rng) hlt2_lam1).symm, (inBlockOrFresh_ne_of_lt hx (by omega) (by omega)).symm, fun z hz => ⟨(inBlockOrFresh_ne_of_lt hx (hNot2_1 _ (hXs1Rng z hz).1) (hlt2_xs1 z hz).1).symm, (inBlockOrFresh_ne_of_lt hx (hNot2_1 _ (hXs1Rng z hz).2) (hlt2_xs1 z hz).2).symm⟩⟩
  have hNeEv1_l1 : l1 ≠ l0 ∧ l1 ≠ lam1 ∧ l1 ≠ base + 7 ∧ ∀ z ∈ xs1, l1 ≠ z.1 ∧ l1 ≠ z.2 := ⟨by omega, by omega, by omega, fun z hz => ⟨by have := (hlt2_xs1 z hz).1; omega, by have := (hlt2_xs1 z hz).2; omega⟩⟩; have hNeEv1_lt : ∀ id, id < net1.nextId → ¬ (b1Base ≤ id ∧ id < b1Base + lb1) → id ≠ base + 7 → id ≠ l0 ∧ id ≠ lam1 ∧ id ≠ base + 7 ∧ ∀ z ∈ xs1, id ≠ z.1 ∧ id ≠ z.2 := fun id hlt ho h7 => ⟨by omega, (hOut1 id hlt ho).1, h7, (hOut1 id hlt ho).2⟩
  have hLam2_8 : CleanLamBetaDChain net8 lam2 (.node (base + 8) .p0) xs2 := by
    have hlt3_lam2 : lam2 < net3.nextId := (by obtain ⟨u, hu, hid, _⟩ := hLam2_3.hasLam; exact hid ▸ hC3.wf.idLt u hu); have hlt3_xs2 : ∀ y ∈ xs2, y.1 < net3.nextId ∧ y.2 < net3.nextId := betaDChain_lt_nextId hC3.wf hLam2_3.chain; have hNeEv1_lam2 : lam2 ≠ l0 ∧ lam2 ≠ lam1 ∧ lam2 ≠ base + 7 ∧ ∀ z ∈ xs1, lam2 ≠ z.1 ∧ lam2 ≠ z.2 := ⟨by omega, (hNeEv1_2 _ hLam2Rng).1, (hNeEv1_2 _ hLam2Rng).2.1, (hNeEv1_2 _ hLam2Rng).2.2⟩
    have hNeEv1_xs2 : ∀ y ∈ xs2, (y.1 ≠ l0 ∧ y.1 ≠ lam1 ∧ y.1 ≠ base + 7 ∧ ∀ z ∈ xs1, y.1 ≠ z.1 ∧ y.1 ≠ z.2) ∧ (y.2 ≠ l0 ∧ y.2 ≠ lam1 ∧ y.2 ≠ base + 7 ∧ ∀ z ∈ xs1, y.2 ≠ z.1 ∧ y.2 ≠ z.2) := fun y hy =>
      ⟨⟨by have := (hlt3_xs2 y hy).1; omega, (hNeEv1_2 _ (hXs2Rng y hy).1).1, (hNeEv1_2 _ (hXs2Rng y hy).1).2.1, (hNeEv1_2 _ (hXs2Rng y hy).1).2.2⟩,
       ⟨by have := (hlt3_xs2 y hy).2; omega, (hNeEv1_2 _ (hXs2Rng y hy).2).1, (hNeEv1_2 _ (hXs2Rng y hy).2).2.1, (hNeEv1_2 _ (hXs2Rng y hy).2).2.2⟩⟩
    have h8ne := hNeEv1_lt (base + 8) (by omega) (by dsimp [b1Base]; omega) (by omega); refine comb_cleanLamBetaDChain_preserve hLam2_3
      ⟨_, hkeepE1 _ (hkeepDup _ (hk6 _ hwL2_8 (ep4_w (hOut2 (base + 5) (by omega) (by dsimp [b2Base]; omega)).1.symm (by omega) (hOut2 base (by omega) (by dsimp [b2Base]; omega)).1.symm (by omega)))
        (fun _ => ⟨endpoint_ne_of_id_ne (hNeDup2 _ hLam2Rng).1, endpoint_ne_of_id_ne (hLidPOut10 8 (by decide)),
                   endpoint_ne_of_id_ne (hNeDup2 _ hLam2Rng).2, endpoint_ne_of_id_ne (by omega)⟩))
        (fun _ => ⟨endpoint_ne_of_id_ne hNeEv1_lam2.1, endpoint_ne_of_id_ne h8ne.1, fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨endpoint_ne_of_id_ne hNeEv1_lam2.2.1, endpoint_ne_of_id_ne h8ne.2.1, endpoint_ne_of_id_ne hNeEv1_lam2.2.2.1, endpoint_ne_of_id_ne h8ne.2.2.1, fun z hz => ⟨endpoint_ne_of_id_ne (hNeEv1_lam2.2.2.2 z hz).1, endpoint_ne_of_id_ne (h8ne.2.2.2 z hz).1, endpoint_ne_of_id_ne (hNeEv1_lam2.2.2.2 z hz).2, endpoint_ne_of_id_ne (h8ne.2.2.2 z hz).2⟩⟩⟩)⟩
      (fun nd hnd h =>
        have hP : nd.id ≠ l0 ∧ nd.id ≠ lam1 ∧ nd.id ≠ base + 7 ∧ ∀ z ∈ xs1, nd.id ≠ z.1 ∧ nd.id ≠ z.2 := by rcases h with h | ⟨y, hy, h | h⟩ <;> rw [h]; exact hNeEv1_lam2; exact (hNeEv1_xs2 y hy).1; exact (hNeEv1_xs2 y hy).2
        hndE1 nd (hKeep37Nd nd hnd (by rcases h with h | ⟨y, hy, h | h⟩ <;> rw [h]; exact hNot06_2 _ hLam2Rng; exact hNot06_2 _ (hXs2Rng y hy).1; exact hNot06_2 _ (hXs2Rng y hy).2) (by rcases h with h | ⟨y, hy, h | h⟩ <;> rw [h]; exact (hNeDup2 _ hLam2Rng).1; exact (hNeDup2 _ (hXs2Rng y hy).1).1; exact (hNeDup2 _ (hXs2Rng y hy).2).1)
          (by rcases h with h | ⟨y, hy, h | h⟩ <;> rw [h]; exact (hNeDup2 _ hLam2Rng).2; exact (hNeDup2 _ (hXs2Rng y hy).1).2; exact (hNeDup2 _ (hXs2Rng y hy).2).2))
          hP.1 (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact hP.2))
      (fun e he hs hd =>
        have hPS : ∀ sl, e.src ≠ .node l0 sl ∧ e.src ≠ .node lam1 sl ∧ e.src ≠ .node (base + 7) sl ∧ ∀ z ∈ xs1, e.src ≠ .node z.1 sl ∧ e.src ≠ .node z.2 sl := fun _ => by
          rcases hs with hs | ⟨y, hy, _, hs | hs⟩ <;> rw [hs]
          · exact ⟨endpoint_ne_of_id_ne hNeEv1_lam2.1, endpoint_ne_of_id_ne hNeEv1_lam2.2.1, endpoint_ne_of_id_ne hNeEv1_lam2.2.2.1, fun z hz => ⟨endpoint_ne_of_id_ne (hNeEv1_lam2.2.2.2 z hz).1, endpoint_ne_of_id_ne (hNeEv1_lam2.2.2.2 z hz).2⟩⟩
          · exact ⟨endpoint_ne_of_id_ne (hNeEv1_xs2 y hy).1.1, endpoint_ne_of_id_ne (hNeEv1_xs2 y hy).1.2.1, endpoint_ne_of_id_ne (hNeEv1_xs2 y hy).1.2.2.1, fun z hz => ⟨endpoint_ne_of_id_ne ((hNeEv1_xs2 y hy).1.2.2.2 z hz).1, endpoint_ne_of_id_ne ((hNeEv1_xs2 y hy).1.2.2.2 z hz).2⟩⟩
          · exact ⟨endpoint_ne_of_id_ne (hNeEv1_xs2 y hy).2.1, endpoint_ne_of_id_ne (hNeEv1_xs2 y hy).2.2.1, endpoint_ne_of_id_ne (hNeEv1_xs2 y hy).2.2.2.1, fun z hz => ⟨endpoint_ne_of_id_ne ((hNeEv1_xs2 y hy).2.2.2.2 z hz).1, endpoint_ne_of_id_ne ((hNeEv1_xs2 y hy).2.2.2.2 z hz).2⟩⟩
        have hPD : ∀ sl, e.dst ≠ .node l0 sl ∧ e.dst ≠ .node lam1 sl ∧ e.dst ≠ .node (base + 7) sl ∧ ∀ z ∈ xs1, e.dst ≠ .node z.1 sl ∧ e.dst ≠ .node z.2 sl := fun _ => by
          rcases hd with hd | ⟨y, hy, _, hd | hd⟩ <;> rw [hd]
          · exact ⟨endpoint_ne_of_id_ne hNeEv1_lam2.1, endpoint_ne_of_id_ne hNeEv1_lam2.2.1, endpoint_ne_of_id_ne hNeEv1_lam2.2.2.1, fun z hz => ⟨endpoint_ne_of_id_ne (hNeEv1_lam2.2.2.2 z hz).1, endpoint_ne_of_id_ne (hNeEv1_lam2.2.2.2 z hz).2⟩⟩
          · exact ⟨endpoint_ne_of_id_ne (hNeEv1_xs2 y hy).1.1, endpoint_ne_of_id_ne (hNeEv1_xs2 y hy).1.2.1, endpoint_ne_of_id_ne (hNeEv1_xs2 y hy).1.2.2.1, fun z hz => ⟨endpoint_ne_of_id_ne ((hNeEv1_xs2 y hy).1.2.2.2 z hz).1, endpoint_ne_of_id_ne ((hNeEv1_xs2 y hy).1.2.2.2 z hz).2⟩⟩
          · exact ⟨endpoint_ne_of_id_ne (hNeEv1_xs2 y hy).2.1, endpoint_ne_of_id_ne (hNeEv1_xs2 y hy).2.2.1, endpoint_ne_of_id_ne (hNeEv1_xs2 y hy).2.2.2.1, fun z hz => ⟨endpoint_ne_of_id_ne ((hNeEv1_xs2 y hy).2.2.2.2 z hz).1, endpoint_ne_of_id_ne ((hNeEv1_xs2 y hy).2.2.2.2 z hz).2⟩⟩
        hkeepE1 e (hKeep37W e he (fun _ _ h => by rcases hs with hs | ⟨y, hy, _, hs | hs⟩ <;> rw [hs] at h <;> cases h; exact ⟨hNot06_2 _ hLam2Rng, hNeDup2 _ hLam2Rng⟩; exact ⟨hNot06_2 _ (hXs2Rng y hy).1, hNeDup2 _ (hXs2Rng y hy).1⟩; exact ⟨hNot06_2 _ (hXs2Rng y hy).2, hNeDup2 _ (hXs2Rng y hy).2⟩)
          (fun _ _ h => by rcases hd with hd | ⟨y, hy, _, hd | hd⟩ <;> rw [hd] at h <;> cases h; exact ⟨hNot06_2 _ hLam2Rng, hNeDup2 _ hLam2Rng⟩; exact ⟨hNot06_2 _ (hXs2Rng y hy).1, hNeDup2 _ (hXs2Rng y hy).1⟩; exact ⟨hNot06_2 _ (hXs2Rng y hy).2, hNeDup2 _ (hXs2Rng y hy).2⟩))
          (fun sl => ⟨(hPS sl).1, (hPD sl).1, fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨(hPS sl).2.1, (hPD sl).2.1, (hPS sl).2.2.1, (hPD sl).2.2.1, fun z hz => ⟨((hPS sl).2.2.2 z hz).1, ((hPD sl).2.2.2 z hz).1, ((hPS sl).2.2.2 z hz).2, ((hPD sl).2.2.2 z hz).2⟩⟩⟩))
  have hL1_8 : CleanLoopGadget net8 l1 (.node (base + 8) .p1) := by
    obtain ⟨w10, hw10⟩ := hL1_7.hasW0; have h8ne := hNeEv1_lt (base + 8) (by omega) (by dsimp [b1Base]; omega) (by omega); exact cleanLoopGadget_preserve hL1_7 ⟨w10, hkeepE1 _ hw10 (fun _ => ⟨endpoint_ne_of_id_ne hNeEv1_l1.1, endpoint_ne_of_id_ne h8ne.1, fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨endpoint_ne_of_id_ne hNeEv1_l1.2.1, endpoint_ne_of_id_ne h8ne.2.1, endpoint_ne_of_id_ne hNeEv1_l1.2.2.1, endpoint_ne_of_id_ne h8ne.2.2.1, fun z hz => ⟨endpoint_ne_of_id_ne (hNeEv1_l1.2.2.2 z hz).1, endpoint_ne_of_id_ne (h8ne.2.2.2 z hz).1, endpoint_ne_of_id_ne (hNeEv1_l1.2.2.2 z hz).2, endpoint_ne_of_id_ne (h8ne.2.2.2 z hz).2⟩⟩⟩)⟩
      (fun nd hnd hid => hndE1 nd hnd (hid ▸ hNeEv1_l1.1) (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact hid ▸ hNeEv1_l1.2))
      (fun e he hs hd => hkeepE1 e he (fun _ => by rw [hs, hd]; exact ⟨endpoint_ne_of_id_ne hNeEv1_l1.1, endpoint_ne_of_id_ne hNeEv1_l1.1, fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨endpoint_ne_of_id_ne hNeEv1_l1.2.1, endpoint_ne_of_id_ne hNeEv1_l1.2.1, endpoint_ne_of_id_ne hNeEv1_l1.2.2.1, endpoint_ne_of_id_ne hNeEv1_l1.2.2.1, fun z hz => ⟨endpoint_ne_of_id_ne (hNeEv1_l1.2.2.2 z hz).1, endpoint_ne_of_id_ne (hNeEv1_l1.2.2.2 z hz).1, endpoint_ne_of_id_ne (hNeEv1_l1.2.2.2 z hz).2, endpoint_ne_of_id_ne (hNeEv1_l1.2.2.2 z hz).2⟩⟩⟩))
  have hS5_8 : (⟨base + 8, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net8.nodes :=
    let h8ne := hNeEv1_lt (base + 8) (by omega) (by dsimp [b1Base]; omega) (by omega)
    hndE1 _ (hKeep37Nd _ hS5 (by (try dsimp only); omega) (hLidPOut10 8 (by decide)) (by (try dsimp only); omega)) h8ne.1 (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact h8ne.2)
  have hw86_8 : ⟨.node (base + 8) .p2, .node (base + 6) .p1, PosHomeo.id⟩ ∈ net8.wires :=
    let h8ne := hNeEv1_lt (base + 8) (by omega) (by dsimp [b1Base]; omega) (by omega); let h6ne := hNeEv1_lt (base + 6) (by omega) (by dsimp [b1Base]; omega) (by omega)
    hkeepE1 _ (hKeep37W _ hw86 (fun _ _ h => by cases h; exact ⟨by omega, hLidPOut10 8 (by decide), by omega⟩) (fun _ _ h => by cases h; exact ⟨by omega, hLidPOut10 6 (by decide), by omega⟩))
      (fun _ => ⟨endpoint_ne_of_id_ne h8ne.1, endpoint_ne_of_id_ne h6ne.1, fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨endpoint_ne_of_id_ne h8ne.2.1, endpoint_ne_of_id_ne h6ne.2.1, endpoint_ne_of_id_ne h8ne.2.2.1, endpoint_ne_of_id_ne h6ne.2.2.1, fun z hz => ⟨endpoint_ne_of_id_ne (h8ne.2.2.2 z hz).1, endpoint_ne_of_id_ne (h6ne.2.2.2 z hz).1, endpoint_ne_of_id_ne (h8ne.2.2.2 z hz).2, endpoint_ne_of_id_ne (h6ne.2.2.2 z hz).2⟩⟩⟩)
  have hlt3_xs2' : ∀ y ∈ xs2, y.1 < net3.nextId ∧ y.2 < net3.nextId := betaDChain_lt_nextId hC3.wf hLam2_3.chain; have hlt3_lam2' : lam2 < net3.nextId := by obtain ⟨u, hu, hid, _⟩ := hLam2_3.hasLam; exact hid ▸ hC3.wf.idLt u hu
  have hSp2_8 : EvalLamBetaDSpine (fun _ => True) net8 (.node (base + 6) .p1) [(lam2, xs2, base + 8)] := ⟨hLam2_8, ⟨_, hS5_8, rfl, rfl⟩, ⟨PosHomeo.id, hw86_8, trivial⟩, hOut2 (base + 8) (by omega) (by dsimp [b2Base]; omega),
     fun _ => ⟨endpoint_ne_of_id_ne (hOut2 (base + 6) (by omega) (by dsimp [b2Base]; omega)).1, endpoint_ne_of_id_ne (by omega),
       fun y hy => ⟨endpoint_ne_of_id_ne ((hOut2 (base + 6) (by omega) (by dsimp [b2Base]; omega)).2 y hy).1, endpoint_ne_of_id_ne ((hOut2 (base + 6) (by omega) (by dsimp [b2Base]; omega)).2 y hy).2⟩⟩, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  have hEv2 := evalLamBetaDSpine_any [(lam2, xs2, base + 8)] hC8 l1 (.node (base + 6) .p1) hSp2_8 hL1_8 (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨by dsimp [l1]; omega, by dsimp [l1]; omega, fun y hy => ⟨by have := (hlt3_xs2' y hy).1; dsimp [l1]; omega, by have := (hlt3_xs2' y hy).2; dsimp [l1]; omega⟩⟩)
    (fun _ => endpoint_ne_of_id_ne (by dsimp [l1]; omega))
    (fun g hg _ => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨endpoint_ne_of_id_ne (hOut2 (base + 6) (by omega) (by dsimp [b2Base]; omega)).1, endpoint_ne_of_id_ne (by omega),
      fun y hy => ⟨endpoint_ne_of_id_ne ((hOut2 (base + 6) (by omega) (by dsimp [b2Base]; omega)).2 y hy).1, endpoint_ne_of_id_ne ((hOut2 (base + 6) (by omega) (by dsimp [b2Base]; omega)).2 y hy).2⟩⟩)
  rcases hEv2 with ⟨schedE2, f2, net9, pnsE2, hRunE2, hCommE2, hC9, hnid9, hf2Rng, hTrE2, hLf2_9, hndE2, hkeepE2⟩
  have hf1Ne : f1 ≠ l1 ∧ f1 ≠ lam2 ∧ f1 ≠ base + 8 ∧ ∀ y ∈ xs2, f1 ≠ y.1 ∧ f1 ≠ y.2 := by
    rcases hf1Rng with rfl | hge
    · exact ⟨by dsimp [l0, l1]; omega, by dsimp [l0]; omega, by dsimp [l0]; omega, fun y hy => ⟨by have := (hlt3_xs2' y hy).1; dsimp [l0]; omega, by have := (hlt3_xs2' y hy).2; dsimp [l0]; omega⟩⟩
    · exact ⟨by dsimp [l1]; omega, by omega, by omega, fun y hy => ⟨by have := (hlt3_xs2' y hy).1; omega, by have := (hlt3_xs2' y hy).2; omega⟩⟩
  have h6ne2 := hOut2 (base + 6) (by omega) (by dsimp [b2Base]; omega)
  have hLf1_9 : CleanLoopGadget net9 f1 (.node (base + 6) .p0) := by
    obtain ⟨wf10, hwf10⟩ := hLf1_8.hasW0; exact cleanLoopGadget_preserve hLf1_8 ⟨wf10, hkeepE2 _ hwf10 (fun _ => ⟨endpoint_ne_of_id_ne hf1Ne.1, endpoint_ne_of_id_ne (by dsimp [l1]; omega), fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨endpoint_ne_of_id_ne hf1Ne.2.1, endpoint_ne_of_id_ne h6ne2.1, endpoint_ne_of_id_ne hf1Ne.2.2.1, endpoint_ne_of_id_ne (by omega), fun y hy => ⟨endpoint_ne_of_id_ne (hf1Ne.2.2.2 y hy).1, endpoint_ne_of_id_ne (h6ne2.2 y hy).1, endpoint_ne_of_id_ne (hf1Ne.2.2.2 y hy).2, endpoint_ne_of_id_ne (h6ne2.2 y hy).2⟩⟩⟩)⟩
      (fun nd hnd hid => hndE2 nd hnd (hid ▸ hf1Ne.1) (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact hid ▸ hf1Ne.2))
      (fun e he hs hd => hkeepE2 e he (fun _ => by rw [hs, hd]; exact ⟨endpoint_ne_of_id_ne hf1Ne.1, endpoint_ne_of_id_ne hf1Ne.1, fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨endpoint_ne_of_id_ne hf1Ne.2.1, endpoint_ne_of_id_ne hf1Ne.2.1, endpoint_ne_of_id_ne hf1Ne.2.2.1, endpoint_ne_of_id_ne hf1Ne.2.2.1, fun y hy => ⟨endpoint_ne_of_id_ne (hf1Ne.2.2.2 y hy).1, endpoint_ne_of_id_ne (hf1Ne.2.2.2 y hy).1, endpoint_ne_of_id_ne (hf1Ne.2.2.2 y hy).2, endpoint_ne_of_id_ne (hf1Ne.2.2.2 y hy).2⟩⟩⟩))
  have hS3_9 : (⟨base + 6, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net9.nodes :=
    let h6ne1 := hNeEv1_lt (base + 6) (by omega) (by dsimp [b1Base]; omega) (by omega)
    hndE2 _ (hndE1 _ (hKeep37Nd _ hS3 (by (try dsimp only); omega) (hLidPOut10 6 (by decide)) (by (try dsimp only); omega)) h6ne1.1
      (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact h6ne1.2))
      (by dsimp [l1]; omega) (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨h6ne2.1, by omega, h6ne2.2⟩)
  have hw6dst_9 : ∃ wOut : PosHomeo, ⟨.node (base + 6) .p2, dst, wOut⟩ ∈ net9.wires := by
    let h6ne1 := hNeEv1_lt (base + 6) (by omega) (by dsimp [b1Base]; omega) (by omega)
    refine ⟨_, hkeepE2 _ (hkeepE1 _ (hkeepDup _ hw6_dst (fun sl => ⟨endpoint_ne_of_id_ne (hLidPOut10 6 (by decide)), inBlockOrFresh_ep_ne hLidPRng (fun id sl' h => ⟨out_subrange (hDstOut id sl' h) (by dsimp [pBase]; omega) (by dsimp [pBase]; omega), hlt_dst id sl' h⟩) sl, endpoint_ne_of_id_ne (by omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩))
      (fun sl => ⟨endpoint_ne_of_id_ne h6ne1.1, fun h => by have := hlt_dst _ _ h; omega, fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); let hD1 : ∀ id sl', dst = .node id sl' → ¬ (b1Base ≤ id ∧ id < b1Base + lb1) ∧ id < net1.nextId := fun id sl' h => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), by have := hlt_dst id sl' h; omega⟩; exact ⟨endpoint_ne_of_id_ne h6ne1.2.1, inBlockOrFresh_ep_ne hLam1Rng hD1 sl, endpoint_ne_of_id_ne h6ne1.2.2.1, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun z hz => ⟨endpoint_ne_of_id_ne (h6ne1.2.2.2 z hz).1, inBlockOrFresh_ep_ne (hXs1Rng z hz).1 hD1 sl, endpoint_ne_of_id_ne (h6ne1.2.2.2 z hz).2, inBlockOrFresh_ep_ne (hXs1Rng z hz).2 hD1 sl⟩⟩⟩))
      (fun sl => ⟨endpoint_ne_of_id_ne (by omega), fun h => by have := hlt_dst _ _ h; omega, fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); let hD2 : ∀ id sl', dst = .node id sl' → ¬ (b2Base ≤ id ∧ id < b2Base + lb2) ∧ id < net2.nextId := fun id sl' h => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), by have := hlt_dst id sl' h; omega⟩; exact ⟨endpoint_ne_of_id_ne h6ne2.1, inBlockOrFresh_ep_ne hLam2Rng hD2 sl, endpoint_ne_of_id_ne (by omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun y hy => ⟨endpoint_ne_of_id_ne (h6ne2.2 y hy).1, inBlockOrFresh_ep_ne (hXs2Rng y hy).1 hD2 sl, endpoint_ne_of_id_ne (h6ne2.2 y hy).2, inBlockOrFresh_ep_ne (hXs2Rng y hy).2 hD2 sl⟩⟩⟩)⟩
  have hlt8_f1 : f1 < net8.nextId := (by obtain ⟨u, hu, hid, _⟩ := hLf1_8.hasL; exact hid ▸ hC8.wf.idLt u hu); have hf1NeF2 : f1 ≠ f2 := (by rcases hf2Rng with rfl | hge; exact hf1Ne.1; omega); have hf1Ne6 : f1 ≠ base + 6 := (by rcases hf1Rng with rfl | hge <;> omega); have hf2Ne6 : f2 ≠ base + 6 := (by rcases hf2Rng with rfl | hge <;> omega); have hAp := macro_applyLoop_to_loop hC9 hLf1_9 hLf2_9 ⟨_, hS3_9, rfl, rfl⟩ hw6dst_9 ⟨hf1NeF2, hf1Ne6, hf2Ne6⟩ (fun sl => ⟨fun h => by have := hlt_dst _ _ h; rcases hf1Rng with rfl | hge <;> omega, fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩); rcases hAp with ⟨netF, hRunAp, hCF, hnidF, hTrAp, hLoopF, hndAp, hkeepAp⟩
  refine ⟨schedP ++ (sched1 ++ (sched2 ++ ((base + 3, base + 2) :: (base + 4, base + 1) :: (base + 5, base) :: ([(lidP, base + 9), (net6.nextId + 2, net6.nextId + 3)] ++ (schedE1 ++ (schedE2 ++ [(f1, base + 6)])))))), f2, netF, pnsP ++ (pns1 ++ (pns2 ++ (none :: none :: none :: ([none, some .ann] ++ (pnsE1 ++ (pnsE2 ++ [none])))))), runOpSched_append_pair hRunP (runOpSched_append_pair hRun1 (runOpSched_append_pair hRun2
            (by rw [runOpSched_step hnet4 hpn4, runOpSched_step hnet5 hpn5, runOpSched_step hnet6 hpn6, runOpSched_append_pair hRunDup (runOpSched_append_pair hRunE1 (runOpSched_append_pair hRunE2 hRunAp))]))),
          by simp only [count_comm_append, List.count_cons, List.count_nil,
              show (none == some PNKind.comm) = false by decide, show (some PNKind.ann == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, hCommP, hComm1, hComm2, hCommE1, hCommE2, Nat.add_zero, combProgCommCount]; omega, hCF, by omega, validNBH1LoopTrace_append_pair hRunP hTrP (validNBH1LoopTrace_append_pair hRun1 hTr1 (validNBH1LoopTrace_append_pair hRun2 hTr2
            (validTrace_step hnet4 (singleLoopCert hC3 hwLpL_3 hwLpLok_3) hV4 (validTrace_step hnet5 (singleLoopCert hC4 hwLpL_4 hwLpLok_3) hV5 (validTrace_step hnet6 (singleLoopCert hC5 hwLpL_5 hwLpLok_3) hV6 (validNBH1LoopTrace_append_pair hRunDup hTrDup (validNBH1LoopTrace_append_pair hRunE1 hTrE1 (validNBH1LoopTrace_append_pair hRunE2 hTrE2 hTrAp)))))))), hLoopF, Or.inr (by rcases hf2Rng with rfl | hge <;> omega), fun nd hnd hout =>
            let hlt := hC.wf.idLt nd hnd; let h1n := hNeEv1_lt nd.id (by omega) (out_subrange hout (by omega) (by omega)) (ne_of_out_range hout (by omega) (by omega)).symm; let h2n := hOut2 nd.id (by omega) (out_subrange hout (by omega) (by omega))
            hndAp nd (hndE2 nd (hndE1 nd (hKeep37Nd nd (hKeep123Nd nd hnd (out_subrange hout (by omega) (by omega))
              (out_subrange hout (by omega) (by omega)) (out_subrange hout (by omega) (by omega)))
              (out_subrange hout (by omega) (by omega)) (inBlockOrFresh_ne_of_lt hLidPRng (out_subrange hout (by omega) (by omega)) hlt)
              (ne_of_out_range hout (by omega) (by omega)).symm)
              h1n.1 (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact h1n.2))
              (by omega) (fun g hg => by simp only [List.mem_singleton] at hg; subst hg; (try dsimp only); exact ⟨h2n.1, (ne_of_out_range hout (by omega) (by omega)).symm, h2n.2⟩))
              (by rcases hf1Rng with rfl | hge <;> omega) (ne_of_out_range hout (by omega) (by omega)).symm, fun e he hs hd =>
            let hlt := hC.wf.wireLt e he
            hkeepAp e (hkeepE2 e (hkeepE1 e (hKeep37W e (hKeep123W e he (fun id sl h => ⟨out_subrange (hs id sl h) (by omega) (by omega), out_subrange (hs id sl h) (by omega) (by omega), out_subrange (hs id sl h) (by omega) (by omega)⟩)
              (fun id sl h => ⟨out_subrange (hd id sl h) (by omega) (by omega), out_subrange (hd id sl h) (by omega) (by omega), out_subrange (hd id sl h) (by omega) (by omega)⟩))
              (fun id sl h => ⟨out_subrange (hs id sl h) (by omega) (by omega), inBlockOrFresh_ne_of_lt hLidPRng (out_subrange (hs id sl h) (by omega) (by omega)) (hlt.1 id sl h), (ne_of_out_range (hs id sl h) (by omega) (by omega)).symm⟩)
              (fun id sl h => ⟨out_subrange (hd id sl h) (by omega) (by omega), inBlockOrFresh_ne_of_lt hLidPRng (out_subrange (hd id sl h) (by omega) (by omega)) (hlt.2 id sl h), (ne_of_out_range (hd id sl h) (by omega) (by omega)).symm⟩))
              (fun sl => ⟨fun h => by have := hlt.1 _ _ h; omega, fun h => by have := hlt.2 _ _ h; omega,
                fun g hg => by
                  simp only [List.mem_singleton] at hg; subst hg; (try dsimp only)
                  exact ⟨inBlockOrFresh_ep_ne hLam1Rng (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), by have := hlt.1 id sl' h; omega⟩) sl, inBlockOrFresh_ep_ne hLam1Rng (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), by have := hlt.2 id sl' h; omega⟩) sl, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩,
                         fun z hz => ⟨inBlockOrFresh_ep_ne (hXs1Rng z hz).1 (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), by have := hlt.1 id sl' h; omega⟩) sl, inBlockOrFresh_ep_ne (hXs1Rng z hz).1 (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), by have := hlt.2 id sl' h; omega⟩) sl, inBlockOrFresh_ep_ne (hXs1Rng z hz).2 (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), by have := hlt.1 id sl' h; omega⟩) sl,
                                      inBlockOrFresh_ep_ne (hXs1Rng z hz).2 (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), by have := hlt.2 id sl' h; omega⟩) sl⟩⟩⟩))
              (fun sl => ⟨fun h => by have := hlt.1 _ _ h; omega, fun h => by have := hlt.2 _ _ h; omega,
                fun g hg => by
                  simp only [List.mem_singleton] at hg; subst hg; (try dsimp only)
                  exact ⟨inBlockOrFresh_ep_ne hLam2Rng (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), by have := hlt.1 id sl' h; omega⟩) sl, inBlockOrFresh_ep_ne hLam2Rng (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), by have := hlt.2 id sl' h; omega⟩) sl, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩,
                         fun y hy => ⟨inBlockOrFresh_ep_ne (hXs2Rng y hy).1 (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), by have := hlt.1 id sl' h; omega⟩) sl, inBlockOrFresh_ep_ne (hXs2Rng y hy).1 (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), by have := hlt.2 id sl' h; omega⟩) sl, inBlockOrFresh_ep_ne (hXs2Rng y hy).2 (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), by have := hlt.1 id sl' h; omega⟩) sl,
                                      inBlockOrFresh_ep_ne (hXs2Rng y hy).2 (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), by have := hlt.2 id sl' h; omega⟩) sl⟩⟩⟩))
              (fun _ => ⟨fun h => by have := hlt.1 _ _ h; rcases hf1Rng with rfl | hge <;> omega, fun h => by have := hlt.2 _ _ h; rcases hf1Rng with rfl | hge <;> omega,
                         fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩)⟩
private theorem combProg_red_cKApp (p2 p1 : CombH1Program) (ih2 : CombProgRedSpec p2) (ih1 : CombProgRedSpec p1) : CombProgRedSpec (.cKApp p2 p1) := by
  intro net hC base dst hBound hG hDstOut; let lp2 := combProgNodeCount p2; let lp1 := combProgNodeCount p1; let p1Base := base + 11 + lp2; have hLenEq : combProgNodeCount (.cKApp p2 p1) = 11 + lp2 + lp1 := rfl; have hp1BaseEq : p1Base = base + 11 + lp2 := rfl; rcases hG with ⟨hA0, hA1, hA2, hCG, hKG, hwOut, hw10, hw21, hGp2, hGp1⟩
  have hlt_dst : ∀ id sl, dst = .node id sl → id < net.nextId := (hC.wf.wireLt _ hwOut).2; have hIH2 := ih2 hC (base + 11) (.node (base + 1) .p1) (by omega) hGp2 (fun _ _ h => by cases h; omega); rcases hIH2 with ⟨sched2, lid2, net1, pns2, hRun2, hComm2, hC1, hnid1, hTr2, hLoop2_1, hLid2Rng, hnd2, hkeep2⟩
  have hRun2Net : (runOpSched (fun _ => nativeBetaBridge) net sched2).1 = net1 := congrArg Prod.fst hRun2; have hGp1_1 := isCombProgGraph_preserve hGp1 (fun nd hnd h1 h2 => hnd2 nd hnd (by omega))
    (fun e he id sl hs h1 h2 => ⟨fun hd => hkeep2 e he (fun _ _ h => by rw [hs] at h; cases h; omega) (fun _ _ h => by rw [hd] at h; cases h; omega),
      fun id2 sl2 hd h3 h4 => hkeep2 e he (fun _ _ h => by rw [hs] at h; cases h; omega) (fun _ _ h => by rw [hd] at h; cases h; omega)⟩)
    (fun eid h1 h2 hno => by rw [← hRun2Net]; exact (runOpSched_preserves_noAuxWires _ (by omega) hno sched2).1)
  have hIH1 := ih1 hC1 p1Base (.node base .p1) (by dsimp [p1Base]; omega) hGp1_1 (fun _ _ h => by cases h; dsimp [p1Base]; omega); rcases hIH1 with ⟨sched1, lid1, net2, pns1, hRun1, hComm1, hC2, hnid2, hTr1, hLoop1_2, hLid1Rng, hnd1, hkeep1⟩
  have hRun1Net : (runOpSched (fun _ => nativeBetaBridge) net1 sched1).1 = net2 := congrArg Prod.fst hRun1; have hKeep12Nd : ∀ nd ∈ net.nodes, ¬ (base + 11 ≤ nd.id ∧ nd.id < base + 11 + lp2) → ¬ (p1Base ≤ nd.id ∧ nd.id < p1Base + lp1) → nd ∈ net2.nodes := fun nd hnd h2 h1 => hnd1 nd (hnd2 nd hnd h2) h1
  have hKeep12W : ∀ e ∈ net.wires, (∀ id sl, e.src = .node id sl → ¬ (base + 11 ≤ id ∧ id < base + 11 + lp2) ∧ ¬ (p1Base ≤ id ∧ id < p1Base + lp1)) → (∀ id sl, e.dst = .node id sl → ¬ (base + 11 ≤ id ∧ id < base + 11 + lp2) ∧ ¬ (p1Base ≤ id ∧ id < p1Base + lp1)) → e ∈ net2.wires := fun e he hs hd => hkeep1 e (hkeep2 e he (fun id sl h => (hs id sl h).1) (fun id sl h => (hd id sl h).1)) (fun id sl h => (hs id sl h).2) (fun id sl h => (hd id sl h).2)
  have hCG_2 := hasCGraph_preserve hCG (fun nd hnd h1 h2 => hKeep12Nd nd hnd (by omega) (by dsimp [p1Base]; omega))
    (fun e he id sl hs h1 h2 => ⟨fun hd => hKeep12W e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [p1Base]; exact ⟨by omega, by omega⟩) (fun _ _ h => by rw [hd] at h; cases h; dsimp [p1Base]; exact ⟨by omega, by omega⟩),
      fun id2 sl2 hd h3 h4 => hKeep12W e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [p1Base]; exact ⟨by omega, by omega⟩) (fun _ _ h => by rw [hd] at h; cases h; dsimp [p1Base]; exact ⟨by omega, by omega⟩)⟩)
  have hKG_2 := hasKGraph_preserve hKG (fun nd hnd h1 h2 => hKeep12Nd nd hnd (by omega) (by dsimp [p1Base]; omega))
    (fun e he id sl hs h1 h2 => ⟨fun hd => hKeep12W e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [p1Base]; exact ⟨by omega, by omega⟩) (fun _ _ h => by rw [hd] at h; cases h; dsimp [p1Base]; exact ⟨by omega, by omega⟩),
      fun id2 sl2 hd h3 h4 => hKeep12W e he (fun _ _ h => by rw [hs] at h; cases h; dsimp [p1Base]; exact ⟨by omega, by omega⟩) (fun _ _ h => by rw [hd] at h; cases h; dsimp [p1Base]; exact ⟨by omega, by omega⟩)⟩)
    (fun hno => by have hno1 : NoAuxWires net1 (base + 10) := by rw [← hRun2Net]; exact (runOpSched_preserves_noAuxWires _ (by omega) hno sched2).1
                   rw [← hRun1Net]; exact (runOpSched_preserves_noAuxWires _ (by omega) hno1 sched1).1)
  rcases hCG_2 with ⟨hC0, hC1', hC2', hC3', hC4', hwC0, hw76, hw65, hw57, hw54, hw46, hw43, hw37⟩; rcases hKG_2 with ⟨hK0, hK1, hK2, hwK0, hwK9a, hwK98, hwK89, hno10_2⟩; have hlt1_lid2 : lid2 < net1.nextId := by obtain ⟨u, hu, hid, _⟩ := hLoop2_1.hasL; exact hid ▸ hC1.wf.idLt u hu
  have hNot1_lid2 : ¬ (p1Base ≤ lid2 ∧ lid2 < p1Base + lp1) := fun ⟨h1, h2⟩ => by rcases hLid2Rng with ⟨_, hb⟩ | hge <;> dsimp [p1Base] at * <;> omega
  have hLid1Ne11 : ∀ k < 11, base + k ≠ lid1 := fun k hk hc => by rcases hLid1Rng with ⟨ha, _⟩ | hge <;> dsimp [p1Base] at * <;> omega
  have hLid2Ne11 : ∀ k < 11, base + k ≠ lid2 := fun k hk hc => by rcases hLid2Rng with ⟨ha, _⟩ | hge <;> omega
  have hLid12Ne : lid2 ≠ lid1 := inBlockOrFresh_ne_of_lt hLid1Rng hNot1_lid2 hlt1_lid2; obtain ⟨wL20_1, hwL20_1⟩ := hLoop2_1.hasW0; obtain ⟨wL10_2, hwL10_2⟩ := hLoop1_2.hasW0; obtain ⟨wL1L_2, hwL1L_2, hwL1Lok_2⟩ := hLoop1_2.hasWL; have hwL20_2 := hkeep1 _ hwL20_1 (fun _ _ h => by cases h; exact hNot1_lid2) (fun _ _ h => by cases h; dsimp [p1Base]; omega); have hB1 := step_beta_clean hC2 (base + 3) (base + 2) _ _ ⟨.node (base + 3) .p0, .node (base + 2) .p0, PosHomeo.id⟩
    hC0 (hKeep12Nd _ hA2 (by (try dsimp only); omega) (by (try dsimp only); omega)) hwC0 rfl rfl rfl rfl rfl rfl
    hw37 hw43 hwK0 (hKeep12W _ hw21 (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
  rcases hB1 with ⟨hfu3, hfv3, hfm3, hpn3, hC3, hnid3, hnd3, hw8_7, hw4_1, hkeep3⟩; have hk3 := step_beta_clean_keep hkeep3; generalize hnet3 : (stepOpNet (fun _ => nativeBetaBridge) net2 (base + 3) (base + 2)).1 = net3 at *
  have hV3 : ValidNBH1StepLoop net2 (singleLoopCert hC2 hwL1L_2 hwL1Lok_2) (base + 3) (base + 2) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu3 hfv3 hfm3 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLid1Ne11 3 (by decide), hLid1Ne11 2 (by decide)]
  have hwL1L_3 := hk3 _ hwL1L_2 (ep4_w (hLid1Ne11 3 (by decide)).symm (hLid1Ne11 3 (by decide)).symm (hLid1Ne11 2 (by decide)).symm (hLid1Ne11 2 (by decide)).symm); have hB2 := step_beta_clean hC3 (base + 4) (base + 1) _ _ ⟨.node (base + 4) .p0, .node (base + 1) .p0, _⟩ ((hnd3 _).mpr ⟨hC1', (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd3 _).mpr ⟨hKeep12Nd _ hA1 (by (try dsimp only); omega) (by (try dsimp only); omega), (by (try dsimp only); omega), (by (try dsimp only); omega)⟩)
    hw4_1 rfl rfl rfl rfl rfl rfl
    (hk3 _ hw46 (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk3 _ hw54 (ep4_w (by omega) (by omega) (by omega) (by omega)))
    (hk3 _ hwL20_2 (ep4_w (hLid2Ne11 3 (by decide)).symm (by (try dsimp only); omega) (hLid2Ne11 2 (by decide)).symm (by (try dsimp only); omega)))
    (hk3 _ (hKeep12W _ hw10 (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩) (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩)) (ep4_w (by omega) (by omega) (by omega) (by omega)))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (hLid2Ne11 4 (by decide)).symm (hLid2Ne11 1 (by decide)).symm) (ep4_s (by omega) (by omega))
  rcases hB2 with ⟨hfu4, hfv4, hfm4, hpn4, hC4, hnid4, hnd4, hwL2_6, hw5_0, hkeep4⟩; have hk4 := step_beta_clean_keep hkeep4; generalize hnet4 : (stepOpNet (fun _ => nativeBetaBridge) net3 (base + 4) (base + 1)).1 = net4 at *
  have hV4 : ValidNBH1StepLoop net3 (singleLoopCert hC3 hwL1L_3 hwL1Lok_2) (base + 4) (base + 1) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu4 hfv4 hfm4 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLid1Ne11 4 (by decide), hLid1Ne11 1 (by decide)]
  have hwL1L_4 := hk4 _ hwL1L_3 (ep4_w (hLid1Ne11 4 (by decide)).symm (hLid1Ne11 4 (by decide)).symm (hLid1Ne11 1 (by decide)).symm (hLid1Ne11 1 (by decide)).symm); have hB3 := step_beta_clean hC4 (base + 5) base _ _ ⟨.node (base + 5) .p0, .node base .p0, _⟩ ((hnd4 _).mpr ⟨(hnd3 _).mpr ⟨hC2', (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd4 _).mpr ⟨(hnd3 _).mpr ⟨hKeep12Nd _ hA0 (by (try dsimp only); omega) (by (try dsimp only); omega), (by (try dsimp only); omega), (by (try dsimp only); omega)⟩, (by (try dsimp only); omega), (by (try dsimp only); omega)⟩)
    hw5_0 rfl rfl rfl rfl rfl rfl
    (hk4 _ (hk3 _ hw57 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) (hk4 _ (hk3 _ hw65 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega)))
    (hk4 _ (hk3 _ hwL10_2 (ep4_w (hLid1Ne11 3 (by decide)).symm (by (try dsimp only); omega) (hLid1Ne11 2 (by decide)).symm (by (try dsimp only); omega))) (ep4_w (hLid1Ne11 4 (by decide)).symm (by (try dsimp only); omega) (hLid1Ne11 1 (by decide)).symm (by (try dsimp only); omega)))
    (hk4 _ (hk3 _ (hKeep12W _ hwOut (fun _ _ h => by cases h; exact ⟨by omega, by omega⟩) (fun id sl h => ⟨out_subrange (hDstOut id sl h) (by omega) (by omega), out_subrange (hDstOut id sl h) (by omega) (by omega)⟩))
      (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩))
      (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega))
    (ep4_s (hLid1Ne11 5 (by decide)).symm (show base ≠ lid1 from by simpa using hLid1Ne11 0 (by decide)).symm)
    ⟨fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩
  rcases hB3 with ⟨hfu5, hfv5, hfm5, hpn5, hC5, hnid5, hnd5, hwL1_7, hw6_dst, hkeep5⟩; have hk5 := step_beta_clean_keep hkeep5; generalize hnet5 : (stepOpNet (fun _ => nativeBetaBridge) net4 (base + 5) base).1 = net5 at *
  have hV5 : ValidNBH1StepLoop net4 (singleLoopCert hC4 hwL1L_4 hwL1Lok_2) (base + 5) base := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu5 hfv5 hfm5 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLid1Ne11 5 (by decide), show base ≠ lid1 from by simpa using hLid1Ne11 0 (by decide)]
  have hwL1L_5 := hk5 _ hwL1L_4 (ep4_w (hLid1Ne11 5 (by decide)).symm (hLid1Ne11 5 (by decide)).symm (show base ≠ lid1 from by simpa using hLid1Ne11 0 (by decide)).symm (show base ≠ lid1 from by simpa using hLid1Ne11 0 (by decide)).symm)
  have hKeep35Nd : ∀ nd ∈ net2.nodes, ¬ (base ≤ nd.id ∧ nd.id < base + 6) → nd ∈ net5.nodes := fun nd hnd ho =>
    (hnd5 nd).mpr ⟨(hnd4 nd).mpr ⟨(hnd3 nd).mpr ⟨hnd, (ne_of_out_range ho (by omega) (by omega)).symm, (ne_of_out_range ho (by omega) (by omega)).symm⟩,
      (ne_of_out_range ho (by omega) (by omega)).symm, (ne_of_out_range ho (by omega) (by omega)).symm⟩,
      (ne_of_out_range ho (by omega) (by omega)).symm, (ne_of_out_range ho (by omega) (by omega)).symm⟩
  have hKeep35W : ∀ e ∈ net2.wires, (∀ id sl, e.src = .node id sl → ¬ (base ≤ id ∧ id < base + 6)) → (∀ id sl, e.dst = .node id sl → ¬ (base ≤ id ∧ id < base + 6)) → e ∈ net5.wires := fun e he hs hd =>
    hk5 e (hk4 e (hk3 e he (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩))
      (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩))
      (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩)
  have hB4 := step_beta_clean hC5 (base + 8) (base + 7) _ _ ⟨.node (base + 8) .p0, .node (base + 7) .p0, _⟩ (hKeep35Nd _ hK0 (by (try dsimp only); omega)) (hKeep35Nd _ hC4' (by (try dsimp only); omega)) (hk5 _ (hk4 _ hw8_7 (ep4_w (by omega) (by omega) (by omega) (by omega))) (ep4_w (by omega) (by omega) (by omega) (by omega))) rfl rfl rfl rfl rfl rfl (hKeep35W _ hwK89 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega))
    (hKeep35W _ hwK98 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega))
    hwL1_7 (hKeep35W _ hw76 (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega))
    (ep4_s (by omega) (by omega)) (ep4_s (by omega) (by omega)) (ep4_s (hLid1Ne11 8 (by decide)).symm (hLid1Ne11 7 (by decide)).symm) (ep4_s (by omega) (by omega))
  rcases hB4 with ⟨hfu6, hfv6, hfm6, hpn6, hC6, hnid6, hnd6, hwL1_9, hw9_6, hkeep6⟩; have hk6 := step_beta_clean_keep hkeep6; generalize hnet6 : (stepOpNet (fun _ => nativeBetaBridge) net5 (base + 8) (base + 7)).1 = net6 at *
  have hV6 : ValidNBH1StepLoop net5 (singleLoopCert hC5 hwL1L_5 hwL1Lok_2) (base + 8) (base + 7) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu6 hfv6 hfm6 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLid1Ne11 8 (by decide), hLid1Ne11 7 (by decide)]
  have hwL1L_6 := hk6 _ hwL1L_5 (ep4_w (hLid1Ne11 8 (by decide)).symm (hLid1Ne11 8 (by decide)).symm (hLid1Ne11 7 (by decide)).symm (hLid1Ne11 7 (by decide)).symm); have hB5 := step_beta_clean hC6 (base + 9) (base + 6) _ _ ⟨.node (base + 9) .p0, .node (base + 6) .p0, _⟩ ((hnd6 _).mpr ⟨hKeep35Nd _ hK1 (by (try dsimp only); omega), (by (try dsimp only); omega), (by (try dsimp only); omega)⟩) ((hnd6 _).mpr ⟨hKeep35Nd _ hC3' (by (try dsimp only); omega), (by (try dsimp only); omega), (by (try dsimp only); omega)⟩)
    hw9_6 rfl rfl rfl rfl rfl rfl
    (hk6 _ (hKeep35W _ hwK9a (fun _ _ h => by cases h; omega) (fun _ _ h => by cases h; omega)) (ep4_w (by omega) (by omega) (by omega) (by omega)))
    hwL1_9
    (hk6 _ (hk5 _ hwL2_6 (ep4_w (hLid2Ne11 5 (by decide)).symm (by (try dsimp only); omega) (show base ≠ lid2 from by simpa using hLid2Ne11 0 (by decide)).symm (by (try dsimp only); omega)))
      (ep4_w (hLid2Ne11 8 (by decide)).symm (by (try dsimp only); omega) (hLid2Ne11 7 (by decide)).symm (by (try dsimp only); omega)))
    (hk6 _ hw6_dst (fun sl => ⟨endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩, endpoint_ne_of_id_ne (by (try dsimp only); omega), fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩))
    (ep4_s (by omega) (by omega)) (ep4_s (hLid1Ne11 9 (by decide)).symm (hLid1Ne11 6 (by decide)).symm)
    (ep4_s (hLid2Ne11 9 (by decide)).symm (hLid2Ne11 6 (by decide)).symm)
    ⟨fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩, fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩
  rcases hB5 with ⟨hfu7, hfv7, hfm7, hpn7, hC7, hnid7, hnd7, hwL2_10, hwL1_dst, hkeep7⟩; have hk7 := step_beta_clean_keep hkeep7; generalize hnet7 : (stepOpNet (fun _ => nativeBetaBridge) net6 (base + 9) (base + 6)).1 = net7 at *
  have hV7 : ValidNBH1StepLoop net6 (singleLoopCert hC6 hwL1L_6 hwL1Lok_2) (base + 9) (base + 6) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu7 hfv7 hfm7 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hLid1Ne11 9 (by decide), hLid1Ne11 6 (by decide)]
  have hKeep37Nd : ∀ nd ∈ net2.nodes, ¬ (base ≤ nd.id ∧ nd.id < base + 10) → nd ∈ net7.nodes := fun nd hnd ho =>
    (hnd7 nd).mpr ⟨(hnd6 nd).mpr ⟨hKeep35Nd nd hnd (out_subrange ho (by omega) (by omega)), (ne_of_out_range ho (by omega) (by omega)).symm, (ne_of_out_range ho (by omega) (by omega)).symm⟩,
      (ne_of_out_range ho (by omega) (by omega)).symm, (ne_of_out_range ho (by omega) (by omega)).symm⟩
  have hKeep37W : ∀ e ∈ net2.wires, (∀ id sl, e.src = .node id sl → ¬ (base ≤ id ∧ id < base + 10)) → (∀ id sl, e.dst = .node id sl → ¬ (base ≤ id ∧ id < base + 10)) → e ∈ net7.wires := fun e he hs hd =>
    hk7 e (hk6 e (hKeep35W e he (fun id sl h => out_subrange (hs id sl h) (by omega) (by omega)) (fun id sl h => out_subrange (hd id sl h) (by omega) (by omega)))
      (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩))
      (fun sl => ⟨fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩, fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩)
  have hRun5 : runOpSched (fun _ => nativeBetaBridge) net2 [(base + 3, base + 2), (base + 4, base + 1), (base + 5, base), (base + 8, base + 7), (base + 9, base + 6)] =
      (net7, [none, none, none, none, none]) := by
    rw [runOpSched_step hnet3 hpn3, runOpSched_step hnet4 hpn4, runOpSched_step hnet5 hpn5, runOpSched_step hnet6 hpn6, runOpSched_step hnet7 hpn7]; rfl
  have hno10_7 : NoAuxWires net7 (base + 10) := (by have hNet7Eq : (runOpSched (fun _ => nativeBetaBridge) net2 [(base + 3, base + 2), (base + 4, base + 1), (base + 5, base), (base + 8, base + 7), (base + 9, base + 6)]).1 = net7 := congrArg Prod.fst hRun5; rw [← hNet7Eq]; exact (runOpSched_preserves_noAuxWires _ (by omega) hno10_2 _).1); have hLoop2_7 : CleanLoopGadget net7 lid2 (.node (base + 10) .p0) := cleanLoopGadget_preserve hLoop2_1 ⟨_, hwL2_10⟩ (fun nd hnd hid => hKeep37Nd nd (hnd1 nd hnd (hid ▸ hNot1_lid2)) (fun ⟨h1, h2⟩ => by rcases hLid2Rng with ⟨ha, _⟩ | hge <;> omega))
      (fun e he hs hd => hKeep37W e (hkeep1 e he (fun _ _ h => by rw [hs] at h; cases h; exact hNot1_lid2) (fun _ _ h => by rw [hd] at h; cases h; exact hNot1_lid2)) (fun _ _ h => by rw [hs] at h; cases h; rcases hLid2Rng with ⟨ha, _⟩ | hge <;> omega)
        (fun _ _ h => by rw [hd] at h; cases h; rcases hLid2Rng with ⟨ha, _⟩ | hge <;> omega))
  have hLoop1_7 : CleanLoopGadget net7 lid1 dst := cleanLoopGadget_preserve hLoop1_2 ⟨_, hwL1_dst⟩ (fun nd hnd hid => hKeep37Nd nd hnd (fun ⟨h1, h2⟩ => by rcases hLid1Rng with ⟨ha, _⟩ | hge <;> dsimp [p1Base] at * <;> omega))
      (fun e he hs hd => hKeep37W e he (fun _ _ h => by rw [hs] at h; cases h; rcases hLid1Rng with ⟨ha, _⟩ | hge <;> dsimp [p1Base] at * <;> omega)
        (fun _ _ h => by rw [hd] at h; cases h; rcases hLid1Rng with ⟨ha, _⟩ | hge <;> dsimp [p1Base] at * <;> omega))
  have hEr := macro_eraseLoop_clean hC7 hLoop2_7 hLoop1_7 ⟨_, hKeep37Nd _ hK2 (by (try dsimp only); omega), rfl, rfl⟩ hno10_7 ⟨(hLid2Ne11 10 (by decide)).symm, hLid12Ne.symm, (hLid1Ne11 10 (by decide)).symm⟩
    (fun sl => ⟨inBlockOrFresh_ep_ne hLid2Rng (fun id sl' h => ⟨out_subrange (hDstOut id sl' h) (by omega) (by omega), hlt_dst id sl' h⟩) sl,
                fun h => hDstOut _ _ h ⟨by omega, by omega⟩⟩)
  rcases hEr with ⟨netF, hRunE, hCF, hnidF, hTrE, hLoopF, hndE, hkeepE⟩
  refine ⟨sched2 ++ (sched1 ++ ([(base + 3, base + 2), (base + 4, base + 1), (base + 5, base), (base + 8, base + 7), (base + 9, base + 6)] ++ [(lid2, base + 10), (net7.nextId, net7.nextId + 1)])), lid1, netF, pns2 ++ (pns1 ++ ([none, none, none, none, none] ++ [none, none])), runOpSched_append_pair hRun2 (runOpSched_append_pair hRun1 (runOpSched_append_pair hRun5 hRunE)), by simp only [count_comm_append, List.count_cons, List.count_nil, show (none == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, hComm2, hComm1, Nat.add_zero, combProgCommCount], hCF, by omega, validNBH1LoopTrace_append_pair hRun2 hTr2 (validNBH1LoopTrace_append_pair hRun1 hTr1 (validNBH1LoopTrace_append_pair hRun5 (validTrace_step hnet3 (singleLoopCert hC2 hwL1L_2 hwL1Lok_2) hV3 (validTrace_step hnet4 (singleLoopCert hC3 hwL1L_3 hwL1Lok_2) hV4 (validTrace_step hnet5 (singleLoopCert hC4 hwL1L_4 hwL1Lok_2) hV5 (validTrace_step hnet6 (singleLoopCert hC5 hwL1L_5 hwL1Lok_2) hV6
                    (validTrace_step hnet7 (singleLoopCert hC6 hwL1L_6 hwL1Lok_2) hV7 ⟨singleLoopCert hC7 (hk7 _ hwL1L_6 (ep4_w (hLid1Ne11 9 (by decide)).symm (hLid1Ne11 9 (by decide)).symm (hLid1Ne11 6 (by decide)).symm (hLid1Ne11 6 (by decide)).symm)) hwL1Lok_2⟩))))) hTrE)), hLoopF, by rcases hLid1Rng with ⟨ha, hb⟩ | hge; exact Or.inl ⟨by dsimp [p1Base] at ha; omega, by dsimp [p1Base] at hb; omega⟩; exact Or.inr (by omega), fun nd hnd hout =>
            let hlt := hC.wf.idLt nd hnd
            hndE nd (hKeep37Nd nd (hKeep12Nd nd hnd (out_subrange hout (by omega) (by omega)) (out_subrange hout (by dsimp [p1Base]; omega) (by dsimp [p1Base]; omega)))
              (out_subrange hout (by omega) (by omega)))
              (inBlockOrFresh_ne_of_lt hLid2Rng (out_subrange hout (by omega) (by omega)) hlt)
              (ne_of_out_range hout (by omega) (by omega)).symm, fun e he hs hd =>
            let hlt := hC.wf.wireLt e he
            hkeepE e (hKeep37W e (hKeep12W e he (fun id sl h => ⟨out_subrange (hs id sl h) (by omega) (by omega), out_subrange (hs id sl h) (by dsimp [p1Base]; omega) (by dsimp [p1Base]; omega)⟩)
              (fun id sl h => ⟨out_subrange (hd id sl h) (by omega) (by omega), out_subrange (hd id sl h) (by dsimp [p1Base]; omega) (by dsimp [p1Base]; omega)⟩))
              (fun id sl h => out_subrange (hs id sl h) (by omega) (by omega)) (fun id sl h => out_subrange (hd id sl h) (by omega) (by omega)))
              (fun sl => ⟨inBlockOrFresh_ep_ne hLid2Rng (fun id sl' h => ⟨out_subrange (hs id sl' h) (by omega) (by omega), hlt.1 id sl' h⟩) sl, inBlockOrFresh_ep_ne hLid2Rng (fun id sl' h => ⟨out_subrange (hd id sl' h) (by omega) (by omega), hlt.2 id sl' h⟩) sl,
                          fun h => hs _ _ h ⟨by omega, by omega⟩, fun h => hd _ _ h ⟨by omega, by omega⟩⟩)⟩
private theorem theorem_combProg_to_cleanLoopGadget (P : CombH1Program) : CombProgRedSpec P := by
  induction P with
  | baseI => exact combProg_red_baseI
  | baseKXI => exact combProg_red_baseKXI
  | appBlock b p ihp => exact combProg_red_appBlock b p ihp
  | appProg p1 p2 ih1 ih2 => exact combProg_red_appProg p1 p2 ih1 ih2
  | sApp b1 b2 p ihp => exact combProg_red_sApp b1 b2 p ihp
  | cKApp p2 p1 ih2 ih1 => exact combProg_red_cKApp p2 p1 ih2 ih1
/-- **SECTION 5 GRAND HEADLINE (`theorem_extended_combinator_nbH1_grammar_all_obey_H1`)**: UNIVERSAL STRUCTURAL-INDUCTION `(H1)` CERTIFICATION FOR THE ENTIRE 16-CONSTRUCTOR `S/B/C/W/K/I` COMBINATOR SINGLE-`L` GRAMMAR `CombH1Program` (100% ZERO CHOICE!)! For **EVERY `P : CombH1Program`** (arbitrary combinations of `dupD`, `idBlock`, `kxiGuard`, `cKGuard = C K I`, `sDupD = S I I`, `seq`, `bComp = B b1 b2`, `cFlipB = C B b1 b2`, `wDiagB = W B b`, `churchIter`, `baseI`, `baseKXI`, `appBlock`, `appProg`, `sApp = S b1 b2 P`, and `cKApp = C K P2 P1`), `translateOpNet (compileCombProg P)` reduces on `OpNet` under `nativeBetaBridge` emitting **EXACTLY `combProgCommCount P`** live `some .comm` events while preserving `OpNetFreshWF`, `ValidNBH1LoopTrace`, `HasNBH1Typing`, and certifying Conjecture `(H1)` (`FixesGeOne`, `RightmostLe · id`, `¬ PointwiseEq · genKII`)! -/
theorem theorem_extended_combinator_nbH1_grammar_all_obey_H1 (P : CombH1Program) :
    let net0 := translateOpNet (compileCombProg P)
    ∃ (sched : List (Nat × Nat)) (finalId : Nat),
      let res := runOpSched (fun _ => nativeBetaBridge) net0 sched
      res.2.count (some .comm) = combProgCommCount P ∧ OpNetFreshWF res.1 ∧ ValidNBH1LoopTrace net0 sched ∧ HasNBH1Typing res.1 finalId ∧ (∃ wR : PosHomeo, ⟨.node finalId .p0, .root, wR⟩ ∈ res.1.wires) ∧ (∃ wL : PosHomeo, ⟨.node finalId .p1, .node finalId .p2, wL⟩ ∈ res.1.wires) ∧ (∀ e ∈ res.1.wires, e.src = .node finalId .p1 → e.dst = .node finalId .p2 →
        FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII) := by
  let st0 : OpCompileState := ⟨[], [], 0, 1⟩; let net0 := translateOpNet (compileCombProg P); have hC0 : CleanOpState net0 := theorem_translateOpNet_cleanOpState (compileCombProg P); have hComp := compileOpRec_combProg_any P st0 (by decide); let res0 := compileOpRec (compileCombProgUTLC P) st0; have hNet0Eq : net0 = ⟨res0.2.2.nodes, ⟨combProgPlug 0 P, .root, PosHomeo.id⟩ :: res0.2.2.wires, res0.2.2.nextId, res0.2.2.nextOrigin, 0⟩ := by dsimp only [net0, translateOpNet, compileCombProg, res0]; change (let r := compileOpRec (compileCombProgUTLC P) st0; _) = _; rw [hComp.res_plug]; rfl
  have hNoAux0 : ∀ eid, IsCombEraIdProg 0 P eid → NoAuxWires net0 eid := by
    intro eid heid e he; have pb := isCombEraIdProg_bounds heid; rw [hNet0Eq] at he; rcases List.mem_cons.mp he with rfl | hw
    · obtain ⟨sl0, hsl0⟩ := combProgPlug_eq_node 0 P; rw [hsl0]; exact ⟨endpoint_ne_of_id_ne (by omega), (fun h => by cases h), endpoint_ne_of_id_ne (by omega), (fun h => by cases h)⟩
    · rcases hComp.era_ok eid heid e hw with hnil | hok
      · cases hnil
      · exact hok
  have hG0 : IsCombProgGraph net0 0 .root P := (by rw [hNet0Eq]; exact hComp.mk_graph _ .root (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h) (fun eid heid => by rw [← hNet0Eq]; exact hNoAux0 eid heid) (List.mem_cons_self ..)); have hRed := theorem_combProg_to_cleanLoopGadget P hC0 0 .root (by rw [hNet0Eq]; dsimp only [res0]; rw [hComp.res_nid]; exact Nat.le_refl _) hG0 (fun _ _ h => by cases h); rcases hRed with ⟨sched, finalId, netF, pns, hRun, hComm, hCF, _, hTr, hLoopF, _, _, _⟩
  obtain ⟨wL, hwLm, hwLok⟩ := hLoopF.hasWL; have hTyp := nbH1LoopCert_to_nbH1Typing_of_loop (lid := finalId) (singleLoopCert hCF hwLm hwLok) (by simp [singleLoopCert]) (by simp [singleLoopCert]); refine ⟨sched, finalId, ?_⟩; dsimp only; rw [hRun]; exact ⟨hComm, hCF.wf, hTr, hTyp.1, hLoopF.hasW0, ⟨wL, hwLm⟩, hTyp.2⟩
def UTLC.astSize : UTLC → Nat
  | .var _ => 1
  | .lam b => 1 + b.astSize
  | .app f a => 1 + f.astSize + a.astSize
def warblerTowerBlock : Nat → CombH1Block
  | 0 => .dupD
  | d + 1 => .wDiagB (warblerTowerBlock d)
def church2TowerBlock : Nat → CombH1Block
  | 0 => .dupD
  | d + 1 => .churchIter 1 (church2TowerBlock d)
theorem warblerTowerBlock_chainLen (d : Nat) : combBlockChainLen (warblerTowerBlock d) = 2 ^ d := by induction d with | zero => rfl | succ d ih => simp [warblerTowerBlock, combBlockChainLen, ih, Nat.pow_succ, Nat.mul_comm]
theorem warblerTowerBlock_commCount (d : Nat) : combBlockCommCount (warblerTowerBlock d) = 2 ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ d ih => have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow; simp only [warblerTowerBlock, combBlockCommCount, warblerTowerBlock_chainLen, ih, Nat.pow_succ]; omega
theorem church2TowerBlock_chainLen (d : Nat) : combBlockChainLen (church2TowerBlock d) = 2 ^ d := by induction d with | zero => rfl | succ d ih => simp [church2TowerBlock, combBlockChainLen, ih, Nat.pow_succ, Nat.mul_comm]
theorem church2TowerBlock_commCount (d : Nat) : combBlockCommCount (church2TowerBlock d) = 2 ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ d ih => have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow; simp only [church2TowerBlock, combBlockCommCount, church2TowerBlock_chainLen, ih, Nat.pow_succ, Nat.one_mul]; omega
theorem warblerTowerBlock_astSize (d : Nat) : (compileCombBlockUTLC (warblerTowerBlock d)).astSize = 17 * d + 4 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [warblerTowerBlock, compileCombBlockUTLC, UTLC.astSize, utWComb, utBComb, ih]; omega
theorem church2TowerBlock_astSize (d : Nat) : (compileCombBlockUTLC (church2TowerBlock d)).astSize = 8 * d + 4 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [church2TowerBlock, compileCombBlockUTLC, UTLC.astSize, utChurch, utChurchBody, ih]; omega
/-- **COROLLARY 1 (`theorem_warbler_diagonal_exponential_comm_tower_NB_H1`)**: Brand-new ZERO-Church-numeral pure Warbler-Bluebird (`W B^d D KXI`) exponential-`COMM` tower: linear AST (`17d + 14`) → exponential `COMM = 2^d - 1` obeying Conjecture `(H1)` for ALL `d : Nat`! -/
theorem theorem_warbler_diagonal_exponential_comm_tower_NB_H1 (d : Nat) :
    let P := CombH1Program.appBlock (warblerTowerBlock d) .baseKXI
    (compileCombProg P).term.astSize = 17 * d + 14 ∧ combProgCommCount P = 2 ^ d - 1 ∧ ∃ (sched : List (Nat × Nat)) (finalId : Nat),
      let res := runOpSched (fun _ => nativeBetaBridge) (translateOpNet (compileCombProg P)) sched
      res.2.count (some .comm) = 2 ^ d - 1 ∧ OpNetFreshWF res.1 ∧ ValidNBH1LoopTrace (translateOpNet (compileCombProg P)) sched ∧ HasNBH1Typing res.1 finalId ∧ (∀ e ∈ res.1.wires, e.src = .node finalId .p1 → e.dst = .node finalId .p2 →
        FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII) := by
  have hsz : (compileCombProg (.appBlock (warblerTowerBlock d) .baseKXI)).term.astSize = 17 * d + 14 := (by simp only [compileCombProg, compileCombProgUTLC, UTLC.astSize, warblerTowerBlock_astSize, utLamKXI]; omega); have hc : combProgCommCount (.appBlock (warblerTowerBlock d) .baseKXI) = 2 ^ d - 1 := (by simp only [combProgCommCount, warblerTowerBlock_commCount, Nat.add_zero]); obtain ⟨s, f, h1, h2, h3, h4, _, _, h7⟩ := theorem_extended_combinator_nbH1_grammar_all_obey_H1 (.appBlock (warblerTowerBlock d) .baseKXI); exact ⟨hsz, hc, s, f, hc ▸ h1, h2, h3, h4, h7⟩
/-- **COROLLARY 2 (`theorem_church_exponential_comm_tower_NB_H1`)**: Recovers Sprint 66D's linear-AST (`8d + 14`) → exponential `COMM = 2^d - 1` tower (certifying `utC2x5_D_KXI` at `d = 5` with `COMM = 31` on `OpNet`!) directly from `CombH1Program`! -/
theorem theorem_church_exponential_comm_tower_NB_H1 (d : Nat) :
    let P := CombH1Program.appBlock (church2TowerBlock d) .baseKXI
    (compileCombProg P).term.astSize = 8 * d + 14 ∧ combProgCommCount P = 2 ^ d - 1 ∧ ∃ (sched : List (Nat × Nat)) (finalId : Nat),
      let res := runOpSched (fun _ => nativeBetaBridge) (translateOpNet (compileCombProg P)) sched
      res.2.count (some .comm) = 2 ^ d - 1 ∧ OpNetFreshWF res.1 ∧ ValidNBH1LoopTrace (translateOpNet (compileCombProg P)) sched ∧ HasNBH1Typing res.1 finalId ∧ (∀ e ∈ res.1.wires, e.src = .node finalId .p1 → e.dst = .node finalId .p2 →
        FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII) := by
  have hsz : (compileCombProg (.appBlock (church2TowerBlock d) .baseKXI)).term.astSize = 8 * d + 14 := (by simp only [compileCombProg, compileCombProgUTLC, UTLC.astSize, church2TowerBlock_astSize, utLamKXI]; omega); have hc : combProgCommCount (.appBlock (church2TowerBlock d) .baseKXI) = 2 ^ d - 1 := (by simp only [combProgCommCount, church2TowerBlock_commCount, Nat.add_zero]); obtain ⟨s, f, h1, h2, h3, h4, _, _, h7⟩ := theorem_extended_combinator_nbH1_grammar_all_obey_H1 (.appBlock (church2TowerBlock d) .baseKXI); exact ⟨hsz, hc, s, f, hc ▸ h1, h2, h3, h4, h7⟩
/-- **COROLLARY 3 (`theorem_starling_warbler_church_mixed_tower_NB_H1`)**: Brand-new Starling-shared mixed exponential tower `S (W B^d D) (C2^d D) KXI` firing **`COMM = 2 * (2 ^ d - 1)`** across parallel Warbler + Church branches sharing `KXI`! -/
theorem theorem_starling_warbler_church_mixed_tower_NB_H1 (d : Nat) :
    let P := CombH1Program.sApp (warblerTowerBlock d) (church2TowerBlock d) .baseKXI
    combProgCommCount P = 2 * (2 ^ d - 1) ∧ ∃ (sched : List (Nat × Nat)) (finalId : Nat),
      let res := runOpSched (fun _ => nativeBetaBridge) (translateOpNet (compileCombProg P)) sched
      res.2.count (some .comm) = 2 * (2 ^ d - 1) ∧ OpNetFreshWF res.1 ∧ ValidNBH1LoopTrace (translateOpNet (compileCombProg P)) sched ∧ HasNBH1Typing res.1 finalId ∧ (∀ e ∈ res.1.wires, e.src = .node finalId .p1 → e.dst = .node finalId .p2 →
        FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII) := by
  have hc : combProgCommCount (.sApp (warblerTowerBlock d) (church2TowerBlock d) .baseKXI) = 2 * (2 ^ d - 1) := (by simp only [combProgCommCount, warblerTowerBlock_commCount, church2TowerBlock_commCount, Nat.add_zero]; omega); obtain ⟨s, f, h1, h2, h3, h4, _, _, h7⟩ := theorem_extended_combinator_nbH1_grammar_all_obey_H1 (.sApp (warblerTowerBlock d) (church2TowerBlock d) .baseKXI); exact ⟨hc, s, f, hc ▸ h1, h2, h3, h4, h7⟩
/-! ============================================================================ SECTION 6: Pure-Kernel Zero-Postulate (`{}`!) Combinator `S8Net` Flagships & Track 67D1 Master Capstone ============================================================================ -/
/-- **PURE-KERNEL `{}` FLAGSHIP 1 (`theorem_kernel_cert_warblerDiag2_NB_H1_vs_BF`)**: Pure Warbler-Bluebird tower `W B (W B D) KXI` (`ast = 48`, `44` steps, `COMM = 3`, ZERO Church numerals!): NB exact `id` (`(H1)` PASS) vs BF loop `1/2 ↦ 3/4` (`¬(H1)` REFUTATION). -/
theorem theorem_kernel_cert_warblerDiag2_NB_H1_vs_BF : s8RunNBSingleL utWarblerDiag2_KXI 44 ptsStd4 = some (true, 3, ptsStd4, ptsStd4) ∧ s8RunBFSingleL utWarblerDiag2_KXI 44 ptsStd4 = some (true, 3, ptsStd4, (Dyad.eighth, Dyad.half, ⟨3, 2⟩, Dyad.one)) := ⟨utWarblerDiag2_nb_cert, utWarblerDiag2_bf_cert⟩
/-- **PURE-KERNEL `{}` FLAGSHIP 2 (`theorem_kernel_cert_sWbdC2d_NB_H1_vs_BF`)**: Starling-shared mixed branch `S (W B D) (C2 D) KXI` (`ast = 55`, `45` steps, `COMM = 2`): NB exact `id` (`(H1)` PASS) vs BF root `1/16 ↦ 1/128` AND loop `1/2 ↦ 3/4` (`¬(H1)` REFUTATION). -/
theorem theorem_kernel_cert_sWbdC2d_NB_H1_vs_BF : s8RunNBSingleL utS_WBD_C2D_KXI 45 ptsStd4 = some (true, 2, ptsStd4, ptsStd4) ∧ s8RunBFSingleL utS_WBD_C2D_KXI 45 ptsStd4 = some (true, 2, (⟨1, 7⟩, Dyad.quarter, Dyad.half, Dyad.one), (Dyad.eighth, Dyad.half, ⟨3, 2⟩, Dyad.one)) := ⟨utS_WBD_C2D_nb_cert, utS_WBD_C2D_bf_cert⟩
/-- **PURE-KERNEL `{}` FLAGSHIP 3 (`theorem_kernel_cert_cwC2D_NB_H1_vs_BF`)**: Cardinal-Warbler-Church depth-7 tower `C W C2 D KXI` (`ast = 39`, `77` steps, `COMM = 7`): NB root has positive shift (`1/32 ↦ 33/32`, `1 ↦ 2`) yet loop is exact `id` (`(H1)` PASS), whereas BF collapses loop to slope `1/65536` (`1/32 ↦ 131071/2097152`, `¬(H1)` REFUTATION)! -/
theorem theorem_kernel_cert_cwC2D_NB_H1_vs_BF : s8RunNBSingleL utCW_C2_D_KXI 77 ptsCW4 = some (true, 7, (⟨33, 5⟩, ⟨17, 4⟩, ⟨3, 1⟩, Dyad.two), ptsCW4) ∧ s8RunBFSingleL utCW_C2_D_KXI 77 ptsCW4 = some (true, 7, (⟨1, 2⟩, Dyad.half, ⟨131, 7⟩, Dyad.two), (⟨131071, 21⟩, Dyad.sixteenth, Dyad.half, Dyad.one)) := ⟨utCW_C2_D_KXI_nb_cert, utCW_C2_D_KXI_bf_cert⟩
/-- **TRACK 67D1 MASTER CAPSTONE (`track67d1_general_single_l_combinator_h1_master`)**: Combines: 1. Universal structural-induction `(H1)` proof across ALL **16 constructors** of `CombH1Program` (`dupD`, `idBlock`, `kxiGuard`, `cKGuard = C K I`, `sDupD = S I I`, `seq`, `bComp = B b1 b2`, `cFlipB = C B b1 b2`, `wDiagB = W B b`, `churchIter`, `baseI`, `baseKXI`, `appBlock`, `appProg`, `sApp = S b1 b2 P`, `cKApp = C K P2 P1`); 2. Three infinite exponential-`COMM` towers (pure Warbler `W B^d D KXI`, Church `C2^d D KXI`, and Starling-mixed `S (W B^d D) (C2^d D) KXI`); 3. Three pure-kernel `{}` `S8Net` flagship NB-vs-BF separation certifications (`COMM = 3, 2, 7`). -/
theorem track67d1_general_single_l_combinator_h1_master : (∀ P : CombH1Program,
      let net0 := translateOpNet (compileCombProg P)
      ∃ (sched : List (Nat × Nat)) (finalId : Nat),
        let res := runOpSched (fun _ => nativeBetaBridge) net0 sched
        res.2.count (some .comm) = combProgCommCount P ∧ OpNetFreshWF res.1 ∧ ValidNBH1LoopTrace net0 sched ∧ HasNBH1Typing res.1 finalId ∧ (∀ e ∈ res.1.wires, e.src = .node finalId .p1 → e.dst = .node finalId .p2 → FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII)) ∧ (∀ d : Nat, (compileCombProg (.appBlock (warblerTowerBlock d) .baseKXI)).term.astSize = 17 * d + 14 ∧ combProgCommCount (.appBlock (warblerTowerBlock d) .baseKXI) = 2 ^ d - 1 ∧ combProgCommCount (.sApp (warblerTowerBlock d) (church2TowerBlock d) .baseKXI) = 2 * (2 ^ d - 1)) ∧ (s8RunNBSingleL utWarblerDiag2_KXI 44 ptsStd4 = some (true, 3, ptsStd4, ptsStd4) ∧ s8RunBFSingleL utWarblerDiag2_KXI 44 ptsStd4 = some (true, 3, ptsStd4, (Dyad.eighth, Dyad.half, ⟨3, 2⟩, Dyad.one)) ∧ s8RunNBSingleL utS_WBD_C2D_KXI 45 ptsStd4 = some (true, 2, ptsStd4, ptsStd4) ∧ s8RunBFSingleL utS_WBD_C2D_KXI 45 ptsStd4 = some (true, 2, (⟨1, 7⟩, Dyad.quarter, Dyad.half, Dyad.one), (Dyad.eighth, Dyad.half, ⟨3, 2⟩, Dyad.one)) ∧ s8RunNBSingleL utCW_C2_D_KXI 77 ptsCW4 = some (true, 7, (⟨33, 5⟩, ⟨17, 4⟩, ⟨3, 1⟩, Dyad.two), ptsCW4) ∧ s8RunBFSingleL utCW_C2_D_KXI 77 ptsCW4 = some (true, 7, (⟨1, 2⟩, Dyad.half, ⟨131, 7⟩, Dyad.two), (⟨131071, 21⟩, Dyad.sixteenth, Dyad.half, Dyad.one))) :=
  ⟨fun P => by
     obtain ⟨s, f, h1, h2, h3, h4, _, _, h7⟩ := theorem_extended_combinator_nbH1_grammar_all_obey_H1 P
     exact ⟨s, f, h1, h2, h3, h4, h7⟩, fun d => ⟨(theorem_warbler_diagonal_exponential_comm_tower_NB_H1 d).1, (theorem_warbler_diagonal_exponential_comm_tower_NB_H1 d).2.1, (theorem_starling_warbler_church_mixed_tower_NB_H1 d).1⟩, ⟨utWarblerDiag2_nb_cert, utWarblerDiag2_bf_cert, utS_WBD_C2D_nb_cert, utS_WBD_C2D_bf_cert, utCW_C2_D_KXI_nb_cert, utCW_C2_D_KXI_bf_cert⟩⟩
end S8S10.GeneralSingleLCombinatorH167D1
