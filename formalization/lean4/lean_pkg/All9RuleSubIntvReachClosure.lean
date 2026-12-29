/-!
  Track 68D1 — 100% All-9-Rule `GlobalSubIntvReachInv` Closure: Resolving `D(D I)` Step-1 `NonLinearLowDl0`
  Candidate 101 (`s8s10-cdd101`), Lean 4.24.0, standalone `Init`-only (0 imports), 100% constructive!
  Core Deliverables:
  1. Provenance-Paired Token Contexts (`FanTok = ⟨fanIntv, eff⟩`, `TokDisj`, `TokSwapEquiv`, and the
     Cartier-Foata trace-monoid pop-cancellation theorem `tokSwapEquiv_popTokCtx`) replacing Sprint 67D2's
     single port-wise `Phi : PortEndpoint → FanIntv → FanIntv` (completely resolving 67D2 Refutation #2!).
  2. `FullAll9SubIntvReachCert` / `FullAll9SubIntvReachInv`: Single net-wide inductive certificate combining
     `OpNetFreshWF`, `FanTowerConsistent`, `PosFanHasDupLam`, global wire polarity `pol`, and
     `UnifiedTokSubIntvSlackCtxCert` (with global `ExactPortSlackCert` and provenance-paired `FanTok` gates).
  3. (a) `theorem_translateOpNet_fullAll9Inv`: holds unconditionally on `translateOpNet ct` for ALL closed
         UTLC terms `ct : ClosedTerm`.
  4. (c) `theorem_fullAll9Inv_discharges_pnEffAligned_and_dl0Screened`: unconditionally discharges
         `PortBipartite`, `∀ uid vid, PNEffAligned`, `GlobalDl0WireScreened`, `FanIntervalDisjoint`,
         `HalfBarrierScreened`, `HasExactDSepStack`, and `ExactPortSlack`.
  5. (b) `theorem_stepOpNet_all9_preserves_fullAll9Inv`: 100% ALL 9/9 S8S10 rules (`8/8` `NonBeta`
         unconditional + `100%` of `beta` across `highLinear`, `highNonLinear`, AND unified
         `fullNonLinearLowDl0` closing `LinearLowDl0` + `NonLinearLowDl0` `D(D I)` Step 1 with ZERO
         residual `NonLinearLowDl0` gap!) preserve `FullAll9SubIntvReachInv` for BOTH `BF` and `NB`!
  6. Formal resolution of `D(D I)` Step 1 (`theorem_ddi_step1_resolved_by_fanTok_stack`), concrete `OpNet`
     witnesses, AND `6` pure-kernel zero-postulate (`{}`) `by decide +kernel` witnesses (explicitly
     including `D(D I)` Step 1..halting, `D(D K)`, `D(D (K I))`, `DInOutHasLam`, `ArgFan`, `HighBGapComm`)!
-/
namespace S8S10.All9RuleSubIntvReachClosure68D1

/-! ============================================================================
    SECTION 0: Compact Pure-Kernel Zero-Postulate ({}!) `S8Net` Engine
               & Hoisted Closed-UTLC Witness Certifications
    ============================================================================ -/
structure Dyad where
  num : Nat
  exp : Nat
def Dyad.beq (a b : Dyad) : Bool := Nat.beq a.num b.num && Nat.beq a.exp b.exp
def Dyad.norm : Nat → Nat → Dyad
  | 0, _ => ⟨0, 0⟩ | n, 0 => ⟨n, 0⟩ | n, e + 1 => if Nat.beq (Nat.mod n 2) 0 then Dyad.norm (Nat.div n 2) e else ⟨n, Nat.add e 1⟩
def Dyad.zero : Dyad := ⟨0, 0⟩
def Dyad.one : Dyad := ⟨1, 0⟩
def Dyad.two : Dyad := ⟨2, 0⟩
def Dyad.half : Dyad := ⟨1, 1⟩
def Dyad.isZero (d : Dyad) : Bool := Nat.beq d.num 0
def Dyad.le (a b : Dyad) : Bool :=
  if Nat.beq a.exp b.exp then Nat.ble a.num b.num
  else if Nat.ble a.exp b.exp then Nat.ble (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num
  else Nat.ble a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))
def Dyad.lt (a b : Dyad) : Bool :=
  if Nat.beq a.exp b.exp then Nat.blt a.num b.num
  else if Nat.ble a.exp b.exp then Nat.blt (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num
  else Nat.blt a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))
def Dyad.add (a b : Dyad) : Dyad :=
  if Nat.beq a.exp b.exp then Dyad.norm (Nat.add a.num b.num) a.exp
  else if Nat.ble a.exp b.exp then Dyad.norm (Nat.add (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num) b.exp
  else Dyad.norm (Nat.add a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))) a.exp
def Dyad.sub (a b : Dyad) : Dyad :=
  if Nat.beq a.exp b.exp then Dyad.norm (Nat.sub a.num b.num) a.exp
  else if Nat.ble a.exp b.exp then Dyad.norm (Nat.sub (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num) b.exp
  else Dyad.norm (Nat.sub a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))) a.exp
def Dyad.scalePow2 (d : Dyad) (s : Int) : Dyad :=
  if Nat.beq d.num 0 then Dyad.zero
  else match s with
    | Int.ofNat 0 => d
    | Int.ofNat k =>
      if Nat.ble k d.exp then Dyad.norm d.num (Nat.sub d.exp k)
      else ⟨Nat.mul d.num (Nat.pow 2 (Nat.sub k d.exp)), 0⟩
    | Int.negSucc k => Dyad.norm d.num (Nat.add (Nat.add d.exp k) 1)
def intBeq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b | Int.negSucc a, Int.negSucc b => Nat.beq a b | _, _ => false
def intNeg : Int → Int
  | Int.ofNat 0 => Int.ofNat 0 | Int.ofNat (k + 1) => Int.negSucc k | Int.negSucc k => Int.ofNat (Nat.add k 1)
def intAdd : Int → Int → Int
  | Int.ofNat 0, y => y | x, Int.ofNat 0 => x | Int.ofNat a, Int.ofNat b => Int.ofNat (Nat.add a b) | Int.negSucc a, Int.negSucc b => Int.negSucc (Nat.add (Nat.add a b) 1)
  | Int.ofNat a, Int.negSucc b =>
    if Nat.ble (Nat.add b 1) a then Int.ofNat (Nat.sub a (Nat.add b 1))
    else Int.negSucc (Nat.sub b a)
  | Int.negSucc a, Int.ofNat b =>
    if Nat.ble (Nat.add a 1) b then Int.ofNat (Nat.sub b (Nat.add a 1))
    else Int.negSucc (Nat.sub a b)
abbrev PAHomeo := List (Option Dyad × Int)
def paPush (seg : Option Dyad × Int) (acc : PAHomeo) : PAHomeo :=
  match seg with
  | (some dx, s) =>
    if dx.isZero then acc
    else match acc with
      | (some dx0, s0) :: rest => if intBeq s0 s then (some (Dyad.add dx0 dx), s0) :: rest else (some dx, s) :: acc | _ => (some dx, s) :: acc
  | (none, s) =>
    match acc with
    | (some _, s0) :: rest => if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc | (none, s0) :: rest => if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc | [] => [(none, s)]
def paId : PAHomeo := [(none, 0)]
def paX : PAHomeo := [(some Dyad.two, -1), (none, 0)]
def paXInv : PAHomeo := [(some Dyad.one, 1), (none, 0)]
def paInvGo : PAHomeo → PAHomeo → PAHomeo
  | [], acc => acc.reverse | (none, s) :: rest, acc => paInvGo rest (paPush (none, intNeg s) acc) | (some dx, s) :: rest, acc => paInvGo rest (paPush (some (dx.scalePow2 s), intNeg s) acc)
def paInv : PAHomeo → PAHomeo
  | [(none, 0)] => [(none, 0)] | pa => paInvGo pa []
def paLift : PAHomeo → PAHomeo
  | [(none, 0)] => [(none, 0)] | (some dx, Int.ofNat 0) :: rest => (some (Dyad.add Dyad.one dx), 0) :: rest | pa => (some Dyad.one, 0) :: pa
def paCompGo : Nat → PAHomeo → Option Dyad → PAHomeo → Option Dyad → PAHomeo → PAHomeo
  | 0, _, _, _, _, acc => acc.reverse | _ + 1, [], _, _, _, acc => acc.reverse | _ + 1, _, _, [], _, acc => acc.reverse
  | fuel + 1, (_, su) :: urest, uRem, (_, sv) :: vrest, vRem, acc =>
    let s := intAdd su sv
    match uRem, vRem with
    | none, none => (paPush (none, s) acc).reverse
    | none, some vr =>
      let dx := vr.scalePow2 (intNeg su); let acc' := paPush (some dx, s) acc
      match vrest with
      | [] => acc'.reverse | (vn, _) :: _ => paCompGo fuel ((none, su) :: urest) none vrest vn acc'
    | some ur, none =>
      let acc' := paPush (some ur, s) acc
      match urest with
      | [] => acc'.reverse | (un, _) :: _ => paCompGo fuel urest un ((none, sv) :: vrest) none acc'
    | some ur, some vr =>
      let udy := ur.scalePow2 su
      if Dyad.lt udy vr then
        let acc' := paPush (some ur, s) acc
        match urest with
        | [] => acc'.reverse | (un, _) :: _ => paCompGo fuel urest un ((some vr, sv) :: vrest) (some (Dyad.sub vr udy)) acc'
      else if Dyad.lt vr udy then
        let dx := vr.scalePow2 (intNeg su); let acc' := paPush (some dx, s) acc
        match vrest with
        | [] => acc'.reverse | (vn, _) :: _ => paCompGo fuel ((some ur, su) :: urest) (some (Dyad.sub ur dx)) vrest vn acc'
      else
        let acc' := paPush (some ur, s) acc
        match urest, vrest with
        | (un, _) :: _, (vn, _) :: _ => paCompGo fuel urest un vrest vn acc' | _, _ => acc'.reverse
def paComp (u v : PAHomeo) : PAHomeo :=
  match u, v with
  | [(none, 0)], _ => v | _, [(none, 0)] => u | (ur, _) :: _, (vr, _) :: _ => paCompGo (Nat.add (Nat.add u.length v.length) 2) u ur v vr [] | _, _ => paId
def paEvalGo (x0 y0 pt : Dyad) : PAHomeo → Dyad
  | [] => y0 | (none, s) :: _ => Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s)
  | (some dx, s) :: rest =>
    let x1 := Dyad.add x0 dx
    if Dyad.le pt x1 then Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s)
    else paEvalGo x1 (Dyad.add y0 (dx.scalePow2 s)) pt rest
def paEval (pa : PAHomeo) (pt : Dyad) : Dyad := paEvalGo Dyad.zero Dyad.zero pt pa
def paShift : Nat → PAHomeo
  | 0 => paId | k + 1 => paComp (paShift k) paXInv
def paBridge (u : PAHomeo) (bit : Bool) : PAHomeo := if bit then paComp paX u else paComp (paLift u) paX
inductive UTTerm : Type
  | var : Nat → UTTerm
  | lam : UTTerm → UTTerm
  | app : UTTerm → UTTerm → UTTerm
inductive S8Tag | L | A | P | N | ep | en | H | K
def S8Tag.beq : S8Tag → S8Tag → Bool
  | .L, .L | .A, .A | .P, .P | .N, .N | .ep, .ep | .en, .en | .H, .H | .K, .K => true | _, _ => false
def S8Tag.isPos : S8Tag → Bool
  | .L | .P | .ep | .H => true | _ => false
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
  | [], _ => none | nd :: rest, i => if Nat.beq nd.nid i then some nd else s8LookupNode rest i
def s8LookupMate : List (S8Port × S8Port × PAHomeo) → S8Port → Option (S8Port × PAHomeo)
  | [], _ => none | (a, dst, w) :: rest, p => if Nat.beq a p then some (dst, w) else s8LookupMate rest p
def s8MemNat : List Nat → Nat → Bool
  | [], _ => false | x :: xs, p => if Nat.beq x p then true else s8MemNat xs p
def s8LinkPorts (net : S8Net) (a b : S8Port) (w : PAHomeo) : S8Net :=
  if Nat.beq a b then net
  else
    let mates' := (a, b, w) :: (b, a, paInv w) :: net.mates
    let tb' :=
      if pIsNd0 a && pIsNd0 b then
        let i := pNdId a; let j := pNdId b
        match s8LookupNode net.nodes i with
        | some ni => if ni.tag.isPos then (i, j) :: net.todoBack else (j, i) :: net.todoBack | none => net.todoBack
      else net.todoBack
    { net with mates := mates', todoBack := tb' }
def s8AdjFind (cur prev : S8Port) : List (S8Port × S8Port × PAHomeo) → Option (S8Port × PAHomeo)
  | [] => none | (a, dst, v) :: rest => if Nat.beq a cur && !Nat.beq dst prev then some (dst, v) else s8AdjFind cur prev rest
def s8SpliceWalk (fuel : Nat) (adj : List (S8Port × S8Port × PAHomeo)) (prev cur : S8Port) (w : PAHomeo) : S8Port × PAHomeo :=
  match fuel with
  | 0 => (cur, w)
  | fuel' + 1 =>
    if !pIsSock cur then (cur, w)
    else match s8AdjFind cur prev adj with
      | some (dst, v) => s8SpliceWalk fuel' adj cur dst (paComp w v) | none => (cur, w)
def s8SpliceStarts (fuel : Nat) (adj : List (S8Port × S8Port × PAHomeo)) (seen : List S8Port) (n : S8Net) : List (S8Port × S8Port × PAHomeo) → S8Net
  | [] => n
  | (a, cur, w0) :: rest =>
    if pIsSock a || s8MemNat seen a then s8SpliceStarts fuel adj seen n rest
    else
      let (dst, w) := s8SpliceWalk fuel adj a cur w0
      s8SpliceStarts fuel adj (a :: dst :: seen) (s8LinkPorts n a dst w) rest
def s8SplitArcs (net : S8Net) (adj : List (S8Port × S8Port × PAHomeo)) : List (S8Port × S8Port × PAHomeo) → S8Net × List (S8Port × S8Port × PAHomeo)
  | [] => (net, adj)
  | (a, b, w) :: rest =>
    if !pIsSock a && !pIsSock b then s8SplitArcs (s8LinkPorts net a b w) adj rest
    else s8SplitArcs net ((a, b, w) :: (b, a, paInv w) :: adj) rest
def s8SpliceArcs (net : S8Net) (arcs : List (S8Port × S8Port × PAHomeo)) : S8Net :=
  let (net1, adj) := s8SplitArcs net [] arcs
  match adj with
  | [] => net1 | _ => s8SpliceStarts (Nat.add adj.length 2) adj [] net1 adj
def s8Extract2NodesGo (i j : Nat) (oi oj : Option S8Node) (acc : List S8Node) : List S8Node → Option S8Node × Option S8Node × List S8Node
  | [] => (oi, oj, acc)
  | nd :: rest =>
    if Nat.beq nd.nid i then s8Extract2NodesGo i j (some nd) oj acc rest
    else if Nat.beq nd.nid j then s8Extract2NodesGo i j oi (some nd) acc rest
    else s8Extract2NodesGo i j oi oj (nd :: acc) rest
def s8DetachMatesGo (i0 i1 i2 j0 j1 j2 : S8Port) (pw : Option PAHomeo) (ms acs : List (S8Port × S8Port × PAHomeo)) : List (S8Port × S8Port × PAHomeo) →
    Option PAHomeo × List (S8Port × S8Port × PAHomeo) × List (S8Port × S8Port × PAHomeo)
  | [] => (pw, ms, acs.reverse)
  | (a, dst, w) :: rest =>
    if Nat.beq a i0 then s8DetachMatesGo i0 i1 i2 j0 j1 j2 (some w) ms acs rest
    else if Nat.beq a j0 then s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms acs rest
    else
      let aIsAux := Nat.beq a i1 || Nat.beq a i2 || Nat.beq a j1 || Nat.beq a j2; let dIsAux := Nat.beq dst i1 || Nat.beq dst i2 || Nat.beq dst j1 || Nat.beq dst j2
      if aIsAux then
        if dIsAux then
          if Nat.ble a dst then s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms ((Nat.sub a 1, Nat.sub dst 1, w) :: acs) rest
          else s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms acs rest
        else s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms ((Nat.sub a 1, dst, w) :: acs) rest
      else if dIsAux then s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms acs rest
      else s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ((a, dst, w) :: ms) acs rest
def s8CompileGo (t : UTTerm) (nid fresh : Nat) (nodes : List S8Node) (arcs : List (S8Port × S8Port × PAHomeo)) : S8Port × List (Nat × S8Port × Nat) × Nat × Nat × List S8Node × List (S8Port × S8Port × PAHomeo) :=
  match t with
  | .var k => let p : S8Port := pSk fresh 0; (p, [(k, p, 0)], nid, Nat.add fresh 1, nodes, arcs)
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
    let (fnP, vf, nid1, fr1, nds1, arcs1) := s8CompileGo fn nid fresh nodes arcs; let (argP, va, nid2, fr2, nds2, arcs2) := s8CompileGo arg nid1 fr1 nds1 arcs1
    let ai := nid2; let nds3 := ⟨ai, .A, paId⟩ :: nds2; let arcs3 := (pNd ai 0, fnP, paId) :: (pNd ai 1, argP, paId) :: arcs2; let vfOnly := vf.filter (fun (k, _, _) => !(va.any (fun (j, _, _) => Nat.beq j k)))
    let (vsFinal, nidF, ndsF, arcsF) :=
      va.foldl (fun (vsAcc, ni, nds, acs) (j, p, k) =>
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
  | .ep | .en => s8SpliceArcs baseNet arcs2 | .L => s8SpliceArcs { baseNet with nid := Nat.add n0 2, nodes := ⟨Nat.add n0 1, .en, paId⟩ :: ⟨n0, .ep, paId⟩ :: baseNet.nodes }
            ((e2, pNd (Nat.add n0 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
  | .A => s8SpliceArcs { baseNet with nid := Nat.add n0 2, nodes := ⟨Nat.add n0 1, .ep, paId⟩ :: ⟨n0, .en, paId⟩ :: baseNet.nodes }
            ((e2, pNd (Nat.add n0 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
  | .P => s8SpliceArcs { baseNet with nid := Nat.add n0 2, nodes := ⟨Nat.add n0 1, .en, paId⟩ :: ⟨n0, .en, paId⟩ :: baseNet.nodes }
            ((e2, pNd (Nat.add n0 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
  | .N => s8SpliceArcs { baseNet with nid := Nat.add n0 2, nodes := ⟨Nat.add n0 1, .ep, paId⟩ :: ⟨n0, .ep, paId⟩ :: baseNet.nodes }
            ((e2, pNd (Nat.add n0 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
  | _ => s8SpliceArcs baseNet arcs2
def s8FirePair (betaFree : Bool) (net : S8Net) (i j : Nat) (todoRest : List (Nat × Nat)) (tb : List (Nat × Nat)) : S8Net :=
  let (oi, oj, nodes0) := s8Extract2NodesGo i j none none [] net.nodes
  match oi, oj with
  | some ni, some nj =>
    let (ow, mates2, arcs2) := s8DetachMatesGo (pNd i 0) (pNd i 1) (pNd i 2) (pNd j 0) (pNd j 1) (pNd j 2) none [] [] net.mates
    match ow with
    | some w =>
      let a := ni.tag; let wa := ni.fw; let b := nj.tag; let wb := nj.fw; let l1 := pSk i 1; let l2 := pSk i 2; let r1 := pSk j 1; let r2 := pSk j 2
      let baseNet : S8Net := ⟨net.nid, nodes0, mates2, todoRest, tb, net.commCount, net.annCount⟩
      match a, b with
      | .ep, _ => s8SpawnEraser baseNet arcs2 r1 r2 b | _, .en => s8SpawnEraser baseNet arcs2 l1 l2 a
      | .L, .A =>
        let v := if betaFree then paBridge w false else paBridge w (Dyad.le (paEval w Dyad.one) Dyad.one)
        s8SpliceArcs baseNet ((l1, r1, v) :: (l2, r2, v) :: arcs2)
      | .P, .N =>
        if Dyad.beq (paEval w (paEval wa Dyad.one)) (paEval wb Dyad.one) then
          s8SpliceArcs { baseNet with annCount := Nat.add baseNet.annCount 1 } ((l1, r1, w) :: (l2, r2, w) :: arcs2)
        else
          let u := paComp wb (paInv w); let v := paComp wa w; let c0 := baseNet.nid; let c1 := Nat.add c0 1; let f0 := Nat.add c0 2; let f1 := Nat.add c0 3
          let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .N, u⟩ :: ⟨c0, .N, u⟩ :: baseNet.nodes
          let acs' :=
            (l1, pNd c0 0, paId) :: (l2, pNd c1 0, paId) :: (pNd f0 0, r1, paId) :: (pNd f1 0, r2, paId) ::
            (pNd c0 1, pNd f0 1, w) :: (pNd c0 2, pNd f1 1, w) :: (pNd c1 1, pNd f0 2, w) :: (pNd c1 2, pNd f1 2, w) :: arcs2
          s8SpliceArcs { baseNet with nid := Nat.add c0 4, nodes := nds', commCount := Nat.add baseNet.commCount 1 } acs'
      | .P, .A =>
        let v := paComp wa w; let c0 := baseNet.nid; let c1 := Nat.add c0 1; let f0 := Nat.add c0 2; let f1 := Nat.add c0 3; let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .N, v⟩ :: ⟨c1, .A, paId⟩ :: ⟨c0, .A, paId⟩ :: baseNet.nodes
        let acs' :=
          (l1, pNd c0 0, w) :: (l2, pNd c1 0, w) :: (pNd f0 0, r1, paId) :: (pNd f1 0, r2, paId) ::
          (pNd c0 1, pNd f0 1, paId) :: (pNd c0 2, pNd f1 1, paId) :: (pNd c1 1, pNd f0 2, paId) :: (pNd c1 2, pNd f1 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := Nat.add c0 4, nodes := nds' } acs'
      | .L, .N =>
        let v := paComp paXInv (paLift (paComp wb (paInv w))); let c0 := baseNet.nid; let c1 := Nat.add c0 1; let f0 := Nat.add c0 2; let f1 := Nat.add c0 3
        let nds' := ⟨f1, .N, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .L, paId⟩ :: ⟨c0, .L, paId⟩ :: baseNet.nodes
        let acs' :=
          (pNd c0 0, r1, w) :: (pNd c1 0, r2, w) :: (l1, pNd f0 0, paId) :: (l2, pNd f1 0, paId) ::
          (pNd f0 1, pNd c0 1, paId) :: (pNd f0 2, pNd c1 1, paId) :: (pNd f1 1, pNd c0 2, paId) :: (pNd f1 2, pNd c1 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := Nat.add c0 4, nodes := nds' } acs'
      | _, _ => baseNet
    | none => { net with todo := todoRest, todoBack := tb }
  | _, _ => { net with todo := todoRest, todoBack := tb }
def s8RemovePair (i j : Nat) : List (Nat × Nat) → Option (List (Nat × Nat))
  | [] => none
  | (a, b) :: rest =>
    if Nat.beq a i && Nat.beq b j then some rest
    else (s8RemovePair i j rest).map (fun r => (a, b) :: r)
def s8StepPair (betaFree : Bool) (i j : Nat) (net : S8Net) : Option S8Net :=
  match s8RemovePair i j net.todo with
  | some t' => some (s8FirePair betaFree net i j t' net.todoBack)
  | none =>
    match s8RemovePair i j net.todoBack with
    | some tb' => some (s8FirePair betaFree net i j net.todo tb') | none => none
def s8RunSched (betaFree : Bool) : List (Nat × Nat) → S8Net → Option S8Net
  | [], net => some net
  | (i, j) :: rest, net =>
    match s8StepPair betaFree i j net with
    | none => none | some net' => s8RunSched betaFree rest net'
def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utInOutHasLamArgFan : UTTerm := .app (.lam (.app (.lam (.var 1)) (.var 0))) (.app utI utD)
def utDInOutHasLam : UTTerm := .app utD (.app (.lam (.app (.lam (.var 1)) (.var 0))) (.app utI utI))
def utD_DI : UTTerm := .app utD (.app utD utI)
def utHighBGapComm : UTTerm := .app utD (.app utI (.lam (.app utD (.app utI (.app utI (.var 0))))))
-- Additional closed-UTLC benchmark terms for pure-kernel `by decide +kernel` ({}) witnesses
def utK : UTTerm := .lam (.lam (.var 1))
def utKI : UTTerm := .lam (.lam (.var 0))
def utC2 : UTTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utD_DK : UTTerm := .app utD (.app utD utK)
def utD_DKI : UTTerm := .app utD (.app utD utKI)
def s8IsCorePair (net : S8Net) (i j : Nat) : Bool :=
  match s8LookupNode net.nodes i, s8LookupNode net.nodes j with
  | some ni, some nj => !(S8Tag.beq ni.tag .H || S8Tag.beq ni.tag .K || S8Tag.beq nj.tag .H || S8Tag.beq nj.tag .K) | _, _ => false
def s8PopNextPair (lifo : Bool) (net : S8Net) : Option (Nat × Nat) :=
  let all := if lifo then net.todoBack.reverse ++ net.todo else net.todo ++ net.todoBack.reverse
  all.find? (fun p => s8IsCorePair net p.1 p.2)
def s8CheckPNLocal (i j : Nat) (net : S8Net) : Bool :=
  match s8LookupNode net.nodes i, s8LookupNode net.nodes j, s8LookupMate net.mates (pNd i 0) with
  | some ni, some nj, some (dst, w) =>
    if S8Tag.beq ni.tag .P && S8Tag.beq nj.tag .N && Nat.beq dst (pNd j 0) then
      let pu := paEval w (paEval ni.fw Dyad.one); let pv := paEval nj.fw Dyad.one; let bu := paEval w (paEval ni.fw Dyad.half); let bv := paEval nj.fw Dyad.half
      Dyad.beq pu pv || Dyad.le pv bu || Dyad.le pu bv
    else true
  | _, _, _ => true
def s8IsNonLinearLowDl0Step (i j : Nat) (net : S8Net) : Bool :=
  match s8LookupNode net.nodes i, s8LookupNode net.nodes j,
        s8LookupMate net.mates (pNd i 1), s8LookupMate net.mates (pNd j 2) with
  | some ni, some nj, some (d1, _), some (d2, _) =>
    if S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A && pIsNd0 d1 && pIsNd0 d2 then
      match s8LookupNode net.nodes (pNdId d1), s8LookupNode net.nodes (pNdId d2) with
      | some n1, some n2 => S8Tag.beq n1.tag .N && S8Tag.beq n2.tag .N | _, _ => false
    else false
  | _, _, _, _ => false
def s8RunVerifiedGo (bf lifo : Bool) : Nat → S8Net → Nat → Nat → Option (S8Net × Nat × Nat)
  | 0, net, steps, nlHits => some (net, steps, nlHits)
  | fuel + 1, net, steps, nlHits =>
    match s8PopNextPair lifo net with
    | none => some (net, steps, nlHits)
    | some (i, j) =>
      if !s8CheckPNLocal i j net then none
      else
        let nl' := if s8IsNonLinearLowDl0Step i j net then Nat.add nlHits 1 else nlHits
        match s8StepPair bf i j net with
        | none => none | some net' => s8RunVerifiedGo bf lifo fuel net' (Nat.add steps 1) nl'
def s8CertDDI_Step1ToHalting (bf : Bool) : Bool :=
  let n0 := s8CompileNet utD_DI
  match s8StepPair bf 2 8 n0 with
  | none => false
  | some n1 =>
    -- Explicitly verify Step 1 is the NonLinearLowDl0 redex `(5, 7)`!
    if !s8IsNonLinearLowDl0Step 5 7 n1 then false
    else
      match s8RunSched bf [(5, 7), (6, 4), (12, 13), (10, 3), (11, 1), (16, 17), (14, 0)] n1 with
      | none => false
      | some n8 =>
        match s8PopNextPair true n8 with
        | none => Nat.beq n8.annCount 2 && Nat.beq n8.commCount 0 | some _ => false
def s8CertDDK_Verified (bf : Bool) : Bool :=
  match s8RunVerifiedGo bf true 24 (s8CompileNet utD_DK) 0 0 with
  | some (nf, steps, nlHits) =>
    match s8PopNextPair true nf with
    | none => Nat.ble 1 nlHits && Nat.ble 5 steps | some _ => false
  | none => false
def s8CertDDKI_Verified (bf : Bool) : Bool :=
  match s8RunVerifiedGo bf true 24 (s8CompileNet utD_DKI) 0 0 with
  | some (nf, steps, nlHits) =>
    match s8PopNextPair true nf with
    | none => Nat.ble 1 nlHits && Nat.ble 6 steps | some _ => false
  | none => false
def s8CertDInOutHasLam_Verified (bf : Bool) : Bool :=
  match s8RunVerifiedGo bf true 24 (s8CompileNet utDInOutHasLam) 0 0 with
  | some (nf, steps, nlHits) =>
    match s8PopNextPair true nf with
    | none => Nat.ble 1 nlHits && Nat.ble 8 steps | some _ => false
  | none => false
def s8CertArgFanFull (bf : Bool) : Bool :=
  let n0 := s8CompileNet utInOutHasLamArgFan
  match s8RunSched bf [(4, 10), (5, 9), (8, 3)] n0 with
  | none => false
  | some n3 =>
    if !s8CheckPNLocal 14 7 n3 then false
    else match s8RunSched bf [(14, 7), (18, 6)] n3 with
      | none => false
      | some n5 =>
        if !s8CheckPNLocal 23 15 n5 then false
        else match s8RunSched bf [(23, 15), (19, 22), (0, 2)] n5 with
          | none => false | some n8 => Nat.beq n8.commCount 1 && Nat.beq n8.annCount 2
def s8CertHighBGapComm (bf : Bool) : Bool :=
  let n0 := s8CompileNet utHighBGapComm
  match s8RunSched bf [(2, 14), (3, 13), (12, 1), (16, 0), (6, 11), (7, 10), (8, 9)] n0 with
  | none => false
  | some n7 =>
    if !s8CheckPNLocal 18 5 n7 then false
    else match s8RunSched bf [(18, 5), (22, 4), (27, 19), (23, 26), (17, 20), (28, 24)] n7 with
      | none => false
      | some n13 =>
        if !s8CheckPNLocal 30 21 n13 then false
        else match s8RunSched bf [(30, 21), (34, 25), (39, 31)] n13 with
          | none => false | some n16 => Nat.ble 2 n16.commCount && Nat.ble 3 n16.annCount

/-! ============================================================================
    SECTION 1: Constructive `PosRat`, `PosHomeo`, Thompson `F`, `barrierPt`,
               `HalfBarrierScreened`, `FanIntv`, `SubIntvOrHighSlack`,
               `SplitIntvLevels`, & `IntvMapGood` (100% Constructive!)
    ============================================================================ -/
structure QPos where
  num  : Nat
  den  : Nat
  hnum : 0 < num
  hden : 0 < den
def QPos.equiv (a b : QPos) : Prop := a.num * b.den = b.num * a.den
theorem QPos.equiv_refl (a : QPos) : QPos.equiv a a := rfl
theorem QPos.equiv_symm {a b : QPos} (h : QPos.equiv a b) : QPos.equiv b a := h.symm
theorem QPos.equiv_trans {a b c : QPos} (h1 : QPos.equiv a b) (h2 : QPos.equiv b c) : QPos.equiv a c := by
  unfold QPos.equiv at *; have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Nat.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Nat.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by rw [Nat.mul_right_comm]
  exact Nat.eq_of_mul_eq_mul_right b.hden hmul
instance QPos.setoid : Setoid QPos where
  r := QPos.equiv
  iseqv := ⟨QPos.equiv_refl, QPos.equiv_symm, QPos.equiv_trans⟩
def PosRat : Type := Quotient QPos.setoid
def PosRat.mkQ (n d : Nat) (hn : 0 < n) (hd : 0 < d) : PosRat := Quotient.mk QPos.setoid ⟨n, d, hn, hd⟩
def PosRat.one : PosRat := PosRat.mkQ 1 1 (by decide) (by decide)
def PosRat.two : PosRat := PosRat.mkQ 2 1 (by decide) (by decide)
def PosRat.halfOne : PosRat := PosRat.mkQ 1 2 (by decide) (by decide)
def PosRat.threeHalves : PosRat := PosRat.mkQ 3 2 (by decide) (by decide)
private theorem qpos_add_pos {a b : Nat} (ha : 0 < a) : 0 < a + b := Nat.lt_of_lt_of_le ha (Nat.le_add_right a b)
private theorem qpos_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Nat.mul_pos ha hb
def QPos.addNat (k : Nat) (a : QPos) : QPos := ⟨a.num + k * a.den, a.den, qpos_add_pos a.hnum, a.hden⟩
private theorem QPos.addNat_resp (k : Nat) {a b : QPos} (h : QPos.equiv a b) : QPos.equiv (QPos.addNat k a) (QPos.addNat k b) := by
  unfold QPos.equiv QPos.addNat at *; dsimp only; rw [Nat.add_mul, Nat.add_mul, h]; have h2 : k * a.den * b.den = k * b.den * a.den := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm a.den b.den]
  rw [h2]
def PosRat.addNat (k : Nat) (r : PosRat) : PosRat :=
  Quotient.lift (fun a => Quotient.mk QPos.setoid (QPos.addNat k a))
    (fun _ _ h => Quotient.sound (QPos.addNat_resp k h)) r
def QPos.half (a : QPos) : QPos := ⟨a.num, 2 * a.den, a.hnum, qpos_mul_pos (by decide) a.hden⟩
private theorem QPos.half_resp {a b : QPos} (h : QPos.equiv a b) : QPos.equiv (QPos.half a) (QPos.half b) := by unfold QPos.equiv QPos.half at *; dsimp only; rw [Nat.mul_left_comm a.num 2 b.den, Nat.mul_left_comm b.num 2 a.den, h]
def PosRat.half (r : PosRat) : PosRat :=
  Quotient.lift (fun a => Quotient.mk QPos.setoid (QPos.half a))
    (fun _ _ h => Quotient.sound (QPos.half_resp h)) r
def QPos.double (a : QPos) : QPos := ⟨2 * a.num, a.den, qpos_mul_pos (by decide) a.hnum, a.hden⟩
private theorem QPos.double_resp {a b : QPos} (h : QPos.equiv a b) : QPos.equiv (QPos.double a) (QPos.double b) := by unfold QPos.equiv QPos.double at *; dsimp only; rw [Nat.mul_assoc, Nat.mul_assoc, h]
def PosRat.double (r : PosRat) : PosRat :=
  Quotient.lift (fun a => Quotient.mk QPos.setoid (QPos.double a))
    (fun _ _ h => Quotient.sound (QPos.double_resp h)) r
def QPos.subOne (a : QPos) : QPos :=
  if h : a.den < a.num then ⟨a.num - a.den, a.den, Nat.sub_pos_of_lt h, a.hden⟩
  else ⟨1, 1, by decide, by decide⟩
private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => hlt | Or.inr hge => False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right c hge) h)
private theorem QPos.subOne_resp {a b : QPos} (h : QPos.equiv a b) : QPos.equiv (QPos.subOne a) (QPos.subOne b) := by
  unfold QPos.equiv at h; have hiff : a.den < a.num ↔ b.den < b.num := by
    constructor <;> intro hlt
    · have h1 : a.den * b.den < a.num * b.den := Nat.mul_lt_mul_of_pos_right hlt b.hden; rw [h, Nat.mul_comm a.den b.den] at h1; exact nat_lt_of_mul_lt_mul_right h1
    · have h1 : b.den * a.den < b.num * a.den := Nat.mul_lt_mul_of_pos_right hlt a.hden; rw [← h, Nat.mul_comm b.den a.den] at h1; exact nat_lt_of_mul_lt_mul_right h1
  unfold QPos.subOne; rcases Decidable.em (a.den < a.num) with ha | ha
  · have hb : b.den < b.num := hiff.mp ha; simp only [ha, hb, ↓reduceDIte]; unfold QPos.equiv; dsimp only; rw [Nat.sub_mul, Nat.sub_mul, h, Nat.mul_comm a.den b.den]
  · have hb : ¬ (b.den < b.num) := fun hb => ha (hiff.mpr hb)
    simp only [ha, hb, ↓reduceDIte]; rfl
def PosRat.subOne (r : PosRat) : PosRat :=
  Quotient.lift (fun a => Quotient.mk QPos.setoid (QPos.subOne a))
    (fun _ _ h => Quotient.sound (QPos.subOne_resp h)) r
def QPos.leBool (a b : QPos) : Bool := decide (a.num * b.den ≤ b.num * a.den)
private theorem qpos_le_resp_left {a1 a2 b : QPos} (h : QPos.equiv a1 a2) : (a1.num * b.den ≤ b.num * a1.den) ↔ (a2.num * b.den ≤ b.num * a2.den) := by
  unfold QPos.equiv at h; constructor <;> intro hle
  · have h1 : (a1.num * b.den) * a2.den ≤ (b.num * a1.den) * a2.den := Nat.mul_le_mul_right a2.den hle; have hL : (a1.num * b.den) * a2.den = (a2.num * b.den) * a1.den := by
      calc (a1.num * b.den) * a2.den = (a1.num * a2.den) * b.den := by rw [Nat.mul_right_comm]
        _ = (a2.num * a1.den) * b.den := by rw [h]
        _ = (a2.num * b.den) * a1.den := by rw [Nat.mul_right_comm]
    have hR : (b.num * a1.den) * a2.den = (b.num * a2.den) * a1.den := by rw [Nat.mul_right_comm]
    rw [hL, hR] at h1; exact Nat.le_of_mul_le_mul_right h1 a1.hden
  · have h1 : (a2.num * b.den) * a1.den ≤ (b.num * a2.den) * a1.den := Nat.mul_le_mul_right a1.den hle; have hL : (a2.num * b.den) * a1.den = (a1.num * b.den) * a2.den := by
      calc (a2.num * b.den) * a1.den = (a2.num * a1.den) * b.den := by rw [Nat.mul_right_comm]
        _ = (a1.num * a2.den) * b.den := by rw [h]
        _ = (a1.num * b.den) * a2.den := by rw [Nat.mul_right_comm]
    have hR : (b.num * a2.den) * a1.den = (b.num * a1.den) * a2.den := by rw [Nat.mul_right_comm]
    rw [hL, hR] at h1; exact Nat.le_of_mul_le_mul_right h1 a2.hden
private theorem qpos_le_resp_right {a b1 b2 : QPos} (h : QPos.equiv b1 b2) : (a.num * b1.den ≤ b1.num * a.den) ↔ (a.num * b2.den ≤ b2.num * a.den) := by
  unfold QPos.equiv at h; constructor <;> intro hle
  · have h1 : (a.num * b1.den) * b2.den ≤ (b1.num * a.den) * b2.den := Nat.mul_le_mul_right b2.den hle; have hL : (a.num * b1.den) * b2.den = (a.num * b2.den) * b1.den := by rw [Nat.mul_right_comm]
    have hR : (b1.num * a.den) * b2.den = (b2.num * a.den) * b1.den := by
      calc (b1.num * a.den) * b2.den = (b1.num * b2.den) * a.den := by rw [Nat.mul_right_comm]
        _ = (b2.num * b1.den) * a.den := by rw [h]
        _ = (b2.num * a.den) * b1.den := by rw [Nat.mul_right_comm]
    rw [hL, hR] at h1; exact Nat.le_of_mul_le_mul_right h1 b1.hden
  · have h1 : (a.num * b2.den) * b1.den ≤ (b2.num * a.den) * b1.den := Nat.mul_le_mul_right b1.den hle; have hL : (a.num * b2.den) * b1.den = (a.num * b1.den) * b2.den := by rw [Nat.mul_right_comm]
    have hR : (b2.num * a.den) * b1.den = (b1.num * a.den) * b2.den := by
      calc (b2.num * a.den) * b1.den = (b2.num * b1.den) * a.den := by rw [Nat.mul_right_comm]
        _ = (b1.num * b2.den) * a.den := by rw [h]
        _ = (b1.num * a.den) * b2.den := by rw [Nat.mul_right_comm]
    rw [hL, hR] at h1; exact Nat.le_of_mul_le_mul_right h1 b2.hden
def PosRat.leBool (x y : PosRat) : Bool := Quotient.lift₂ QPos.leBool (fun a1 b1 a2 b2 ha hb => by unfold QPos.leBool; exact decide_eq_decide.mpr ((qpos_le_resp_left ha).trans (qpos_le_resp_right hb))) x y
def PosRat.le (x y : PosRat) : Prop := PosRat.leBool x y = true
def PosRat.lt (x y : PosRat) : Prop := PosRat.leBool y x = false
instance : LE PosRat where le := PosRat.le
instance : LT PosRat where lt := PosRat.lt
instance (x y : PosRat) : Decidable (x ≤ y) := inferInstanceAs (Decidable (PosRat.leBool x y = true))
instance (x y : PosRat) : Decidable (x < y) := inferInstanceAs (Decidable (PosRat.leBool y x = false))
theorem PosRat.le_refl (x : PosRat) : x ≤ x := by
  refine Quotient.inductionOn x (fun a => ?_); change decide (a.num * a.den ≤ a.num * a.den) = true
  exact decide_eq_true (Nat.le_refl _)
theorem PosRat.le_antisymm {x y : PosRat} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => ?_) h1 h2
  have ha : a.num * b.den ≤ b.num * a.den := of_decide_eq_true h1; have hb : b.num * a.den ≤ a.num * b.den := of_decide_eq_true h2; exact Quotient.sound (Nat.le_antisymm ha hb)
instance : DecidableEq PosRat := fun x y =>
  if h1 : x ≤ y then
    if h2 : y ≤ x then isTrue (PosRat.le_antisymm h1 h2)
    else isFalse (fun heq => h2 (heq ▸ PosRat.le_refl x))
  else isFalse (fun heq => h1 (heq ▸ PosRat.le_refl x))
theorem PosRat.le_trans {x y z : PosRat} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) h1 h2
  have hab : a.num * b.den ≤ b.num * a.den := of_decide_eq_true h1; have hbc : b.num * c.den ≤ c.num * b.den := of_decide_eq_true h2; change decide (a.num * c.den ≤ c.num * a.den) = true; apply decide_eq_true
  have hmul : (a.num * c.den) * (b.num * b.den) ≤ (c.num * a.den) * (b.num * b.den) := by
    have t1 : (a.num * b.den) * (b.num * c.den) ≤ (b.num * a.den) * (c.num * b.den) := Nat.mul_le_mul hab hbc; have hL : (a.num * c.den) * (b.num * b.den) = (a.num * b.den) * (b.num * c.den) := by
      rw [Nat.mul_comm b.num b.den]; simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm c.den b.den b.num, Nat.mul_comm c.den b.num]
    have hR : (c.num * a.den) * (b.num * b.den) = (b.num * a.den) * (c.num * b.den) := by
      simp only [Nat.mul_assoc]
      calc c.num * (a.den * (b.num * b.den))
          = c.num * (b.num * (a.den * b.den)) := by rw [Nat.mul_left_comm a.den b.num b.den]
        _ = b.num * (c.num * (a.den * b.den)) := by rw [Nat.mul_left_comm c.num b.num]
        _ = b.num * (a.den * (c.num * b.den)) := by rw [Nat.mul_left_comm c.num a.den b.den]
    rw [hL, hR]; exact t1
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos b.hnum b.hden)
theorem PosRat.le_total (x y : PosRat) : x ≤ y ∨ y ≤ x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  rcases Nat.le_total (a.num * b.den) (b.num * a.den) with h | h
  · exact Or.inl (decide_eq_true h)
  · exact Or.inr (decide_eq_true h)
theorem PosRat.lt_iff_not_le {x y : PosRat} : x < y ↔ ¬ (y ≤ x) := by change (PosRat.leBool y x = false) ↔ ¬ (PosRat.leBool y x = true); cases PosRat.leBool y x <;> simp
theorem PosRat.le_of_lt {x y : PosRat} (h : x < y) : x ≤ y := by
  rcases PosRat.le_total x y with hxy | hyx
  · exact hxy
  · exact False.elim ((PosRat.lt_iff_not_le.mp h) hyx)
theorem PosRat.lt_irrefl (x : PosRat) : ¬ (x < x) := fun h => PosRat.lt_iff_not_le.mp h (PosRat.le_refl x)
theorem PosRat.lt_trans {x y z : PosRat} (h1 : x < y) (h2 : y < z) : x < z := PosRat.lt_iff_not_le.mpr fun hzx => PosRat.lt_iff_not_le.mp h1 (PosRat.le_trans (PosRat.le_of_lt h2) hzx)
theorem PosRat.lt_of_lt_of_le {x y z : PosRat} (h1 : x < y) (h2 : y ≤ z) : x < z := PosRat.lt_iff_not_le.mpr fun hzx => PosRat.lt_iff_not_le.mp h1 (PosRat.le_trans h2 hzx)
theorem PosRat.lt_of_le_of_lt {x y z : PosRat} (h1 : x ≤ y) (h2 : y < z) : x < z := PosRat.lt_iff_not_le.mpr fun hzx => PosRat.lt_iff_not_le.mp h2 (PosRat.le_trans hzx h1)
theorem PosRat.addNat_zero (r : PosRat) : PosRat.addNat 0 r = r := by
  refine Quotient.inductionOn r (fun a => ?_); apply Quotient.sound
  change (a.num + 0 * a.den) * a.den = a.num * a.den; simp
theorem PosRat.addNat_add (j k : Nat) (r : PosRat) : PosRat.addNat j (PosRat.addNat k r) = PosRat.addNat (j + k) r := by
  refine Quotient.inductionOn r (fun a => ?_); apply Quotient.sound
  change (a.num + k * a.den + j * a.den) * a.den = (a.num + (j + k) * a.den) * a.den; have h : a.num + k * a.den + j * a.den = a.num + (j + k) * a.den := by rw [Nat.add_mul, Nat.add_assoc, Nat.add_comm (k * a.den) (j * a.den)]
  rw [h]
theorem PosRat.subOne_addNat_one (r : PosRat) : PosRat.subOne (PosRat.addNat 1 r) = r := by
  refine Quotient.inductionOn r (fun a => ?_); apply Quotient.sound
  have hlt : a.den < a.num + 1 * a.den := by rw [Nat.one_mul]; exact Nat.lt_add_of_pos_left a.hnum
  change QPos.equiv (QPos.subOne (QPos.addNat 1 a)) a; unfold QPos.subOne QPos.addNat; simp only [hlt, ↓reduceDIte]; unfold QPos.equiv; dsimp only; rw [Nat.one_mul, Nat.add_sub_cancel]
theorem PosRat.addNat_one_subOne {x : PosRat} (h : PosRat.one < x) : PosRat.addNat 1 (PosRat.subOne x) = x := by
  refine Quotient.inductionOn x (fun a h => ?_) h
  have hnot : ¬ (a.num * 1 ≤ 1 * a.den) := fun hle => by have ht : decide (a.num * 1 ≤ 1 * a.den) = true := decide_eq_true hle; change decide (a.num * 1 ≤ 1 * a.den) = false at h; rw [ht] at h; cases h
  have hlt : a.den < a.num := by omega
  apply Quotient.sound; change QPos.equiv (QPos.addNat 1 (QPos.subOne a)) a; unfold QPos.subOne QPos.addNat; simp only [hlt, ↓reduceDIte]; unfold QPos.equiv; dsimp only; rw [Nat.one_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
theorem PosRat.one_lt_addNat_one (r : PosRat) : PosRat.one < PosRat.addNat 1 r := by
  refine Quotient.inductionOn r (fun a => ?_)
  change decide ((a.num + 1 * a.den) * 1 ≤ 1 * a.den) = false; apply decide_eq_false; have := a.hnum; omega
theorem PosRat.le_addNat (k : Nat) (x : PosRat) : x ≤ PosRat.addNat k x := by
  refine Quotient.inductionOn x (fun a => ?_)
  change decide (a.num * a.den ≤ (a.num + k * a.den) * a.den) = true; apply decide_eq_true; rw [Nat.add_mul]; exact Nat.le_add_right _ _
theorem PosRat.addNat_le_addNat (k : Nat) {x y : PosRat} : PosRat.addNat k x ≤ PosRat.addNat k y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  change decide ((a.num + k * a.den) * b.den ≤ (b.num + k * b.den) * a.den) = true ↔ decide (a.num * b.den ≤ b.num * a.den) = true; simp only [decide_eq_true_eq, Nat.add_mul]
  have h1 : k * a.den * b.den = k * b.den * a.den := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm a.den b.den]
  rw [h1]; exact Nat.add_le_add_iff_right
theorem PosRat.addNat_lt_addNat (k : Nat) {x y : PosRat} : PosRat.addNat k x < PosRat.addNat k y ↔ x < y := by rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]
theorem PosRat.addNat_one_inj {x y : PosRat} (h : PosRat.addNat 1 x = PosRat.addNat 1 y) : x = y := by have h1 := congrArg PosRat.subOne h; rwa [PosRat.subOne_addNat_one, PosRat.subOne_addNat_one] at h1
theorem PosRat.subOne_le_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) : PosRat.subOne x ≤ PosRat.subOne y ↔ x ≤ y := by rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne hx, PosRat.addNat_one_subOne hy]
theorem PosRat.half_double (x : PosRat) : PosRat.half (PosRat.double x) = x := by
  refine Quotient.inductionOn x (fun a => ?_); apply Quotient.sound
  change (2 * a.num) * a.den = a.num * (2 * a.den); rw [Nat.mul_assoc 2 a.num a.den, Nat.mul_left_comm a.num 2 a.den]
theorem PosRat.double_half (x : PosRat) : PosRat.double (PosRat.half x) = x := by
  refine Quotient.inductionOn x (fun a => ?_); apply Quotient.sound
  change (2 * a.num) * a.den = a.num * (2 * a.den); rw [Nat.mul_assoc 2 a.num a.den, Nat.mul_left_comm a.num 2 a.den]
theorem PosRat.double_le_double {x y : PosRat} : PosRat.double x ≤ PosRat.double y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  change decide ((2 * a.num) * b.den ≤ (2 * b.num) * a.den) = true ↔ decide (a.num * b.den ≤ b.num * a.den) = true; simp only [decide_eq_true_eq, Nat.mul_assoc]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (by decide), fun h => Nat.mul_le_mul_left 2 h⟩
theorem PosRat.half_le_half {x y : PosRat} : PosRat.half x ≤ PosRat.half y ↔ x ≤ y := by rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_half]
theorem PosRat.half_lt_half {x y : PosRat} : PosRat.half x < PosRat.half y ↔ x < y := by rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.half_le_half]
theorem PosRat.le_double (x : PosRat) : x ≤ PosRat.double x := by
  refine Quotient.inductionOn x (fun a => ?_)
  change decide (a.num * a.den ≤ (2 * a.num) * a.den) = true; apply decide_eq_true; rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
theorem PosRat.half_two : PosRat.half PosRat.two = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.half_one : PosRat.half PosRat.one = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_halfOne : PosRat.double PosRat.halfOne = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.subOne_two : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by change decide (2 * 1 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_lt_one : PosRat.halfOne < PosRat.one := by change decide (1 * 2 ≤ 1 * 1) = false; decide
theorem PosRat.half_le_one_iff {x : PosRat} : PosRat.half x ≤ PosRat.one ↔ x ≤ PosRat.two := by rw [← PosRat.half_two, PosRat.half_le_half]
theorem PosRat.double_le_two_iff {x : PosRat} : PosRat.double x ≤ PosRat.two ↔ x ≤ PosRat.one := by rw [← PosRat.double_one, PosRat.double_le_double]
theorem PosRat.two_lt_addNat_one_of_one_lt {x : PosRat} (h : PosRat.one < x) : PosRat.two < PosRat.addNat 1 x := by rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr h
theorem PosRat.le_half_addNat_one_of_le_one {y : PosRat} (hy : y ≤ PosRat.one) : y ≤ PosRat.half (PosRat.addNat 1 y) := by
  refine Quotient.inductionOn y (fun a hy => ?_) hy
  have ha : a.num * 1 ≤ 1 * a.den := of_decide_eq_true hy; change decide (a.num * (2 * a.den) ≤ (a.num + 1 * a.den) * a.den) = true; apply decide_eq_true; have h1 : a.num * 2 ≤ a.num + a.den := by omega
  calc a.num * (2 * a.den) = (a.num * 2) * a.den := by rw [Nat.mul_assoc]
    _ ≤ (a.num + a.den) * a.den := Nat.mul_le_mul_right a.den h1
    _ = (a.num + 1 * a.den) * a.den := by rw [Nat.one_mul]
theorem PosRat.half_addNat_one_lt_one_of_lt_one {y : PosRat} (hy : y < PosRat.one) : PosRat.half (PosRat.addNat 1 y) < PosRat.one := by
  rw [← PosRat.half_two, PosRat.half_lt_half, ← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr hy
def oneMinusInvPow2 (n : Nat) (hn : 1 ≤ n) : PosRat :=
  PosRat.mkQ (Nat.pow 2 n - 1) (Nat.pow 2 n)
    (by
      have h2 : 2 ≤ Nat.pow 2 n := by
        cases n with
        | zero => omega | succ k => have hp : 1 ≤ Nat.pow 2 k := Nat.one_le_pow k 2 (by decide); have hpow : Nat.pow 2 (k + 1) = Nat.pow 2 k * 2 := Nat.pow_succ 2 k; omega
      omega)
    (Nat.pow_pos (by decide))
theorem oneMinusInvPow2_congr {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a = b) : oneMinusInvPow2 a ha = oneMinusInvPow2 b hb := by subst h; rfl
theorem oneMinusInvPow2_one : oneMinusInvPow2 1 (by decide) = PosRat.halfOne := by apply Quotient.sound; change (Nat.pow 2 1 - 1) * 2 = 1 * Nat.pow 2 1; decide
theorem oneMinusInvPow2_lt_one (n : Nat) (hn : 1 ≤ n) : oneMinusInvPow2 n hn < PosRat.one := by
  change decide (1 * Nat.pow 2 n ≤ (Nat.pow 2 n - 1) * 1) = false; apply decide_eq_false; have hp : 1 ≤ Nat.pow 2 n := Nat.one_le_pow n 2 (by decide); omega
theorem double_oneMinusInvPow2_succ (n : Nat) (hn : 1 ≤ n) : PosRat.double (oneMinusInvPow2 (n + 1) (by omega)) = PosRat.addNat 1 (oneMinusInvPow2 n hn) := by
  apply Quotient.sound; change (2 * (Nat.pow 2 (n + 1) - 1)) * Nat.pow 2 n = (Nat.pow 2 n - 1 + 1 * Nat.pow 2 n) * Nat.pow 2 (n + 1)
  have hp : 1 ≤ Nat.pow 2 n := Nat.one_le_pow n 2 (by decide); have hpow : Nat.pow 2 (n + 1) = Nat.pow 2 n * 2 := Nat.pow_succ 2 n; rw [hpow, Nat.mul_comm (Nat.pow 2 n) 2, ← Nat.mul_assoc]; exact congrArg (· * Nat.pow 2 n) (by omega)
theorem PosRat.halfOne_le_one : PosRat.halfOne ≤ PosRat.one := PosRat.le_of_lt PosRat.halfOne_lt_one
structure PosHomeo where
  fwd     : PosRat → PosRat
  bwd     : PosRat → PosRat
  bwd_fwd : ∀ x, bwd (fwd x) = x
  fwd_bwd : ∀ x, fwd (bwd x) = x
  mono    : ∀ {x y}, x ≤ y → fwd x ≤ fwd y
theorem PosHomeo.bwd_mono (f : PosHomeo) {x y : PosRat} (h : x ≤ y) : f.bwd x ≤ f.bwd y := by
  rcases PosRat.le_total (f.bwd x) (f.bwd y) with hle | hge
  · exact hle
  · have h1 := f.mono hge; rw [f.fwd_bwd, f.fwd_bwd] at h1; have heq := PosRat.le_antisymm h h1; rw [heq]; exact PosRat.le_refl _
theorem PosHomeo.fwd_le_iff (f : PosHomeo) {x y : PosRat} : f.fwd x ≤ f.fwd y ↔ x ≤ y := ⟨fun h => by have := f.bwd_mono h; rwa [f.bwd_fwd, f.bwd_fwd] at this, f.mono⟩
theorem PosHomeo.fwd_lt_iff (f : PosHomeo) {x y : PosRat} : f.fwd x < f.fwd y ↔ x < y := by rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, f.fwd_le_iff]
theorem PosHomeo.strictMono (f : PosHomeo) {x y : PosRat} (h : x < y) : f.fwd x < f.fwd y := f.fwd_lt_iff.mpr h
def PosHomeo.id : PosHomeo where
  fwd := fun x => x; bwd := fun x => x
  bwd_fwd := fun _ => rfl; fwd_bwd := fun _ => rfl; mono := fun h => h
def PosHomeo.inv (f : PosHomeo) : PosHomeo where
  fwd := f.bwd; bwd := f.fwd
  bwd_fwd := f.fwd_bwd; fwd_bwd := f.bwd_fwd; mono := f.bwd_mono
def PosHomeo.comp (u v : PosHomeo) : PosHomeo where
  fwd := fun x => v.fwd (u.fwd x); bwd := fun x => u.bwd (v.bwd x)
  bwd_fwd := fun x => by rw [v.bwd_fwd, u.bwd_fwd]
  fwd_bwd := fun x => by rw [u.fwd_bwd, v.fwd_bwd]
  mono := fun h => v.mono (u.mono h)
def genx : PosHomeo where
  fwd := fun t => if t ≤ PosRat.one then PosRat.double t else PosRat.addNat 1 t
  bwd := fun t => if t ≤ PosRat.two then PosRat.half t else PosRat.subOne t
  bwd_fwd := fun t => by
    rcases Decidable.em (t ≤ PosRat.one) with h | h
    · simp only [h, ↓reduceIte, PosRat.double_le_two_iff.mpr h, PosRat.half_double]
    · have h1 : PosRat.one < t := PosRat.lt_iff_not_le.mpr h; have hnot : ¬ (PosRat.addNat 1 t ≤ PosRat.two) :=
        PosRat.lt_iff_not_le.mp (PosRat.two_lt_addNat_one_of_one_lt h1)
      simp only [h, hnot, ↓reduceIte, PosRat.subOne_addNat_one]
  fwd_bwd := fun t => by
    rcases Decidable.em (t ≤ PosRat.two) with h | h
    · simp only [h, ↓reduceIte, PosRat.half_le_one_iff.mpr h, PosRat.double_half]
    · have h2 : PosRat.two < t := PosRat.lt_iff_not_le.mpr h; have h1 : PosRat.one < t := PosRat.lt_trans PosRat.one_lt_two h2; have hgt1 : PosRat.one < PosRat.subOne t := by
        rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_one, PosRat.addNat_one_subOne h1]; exact h2
      simp only [h, PosRat.lt_iff_not_le.mp hgt1, ↓reduceIte, PosRat.addNat_one_subOne h1]
  mono := fun {a b} hab => by
    rcases Decidable.em (a ≤ PosRat.one) with ha | ha
    · rcases Decidable.em (b ≤ PosRat.one) with hb | hb
      · simp only [ha, hb, ↓reduceIte]; exact PosRat.double_le_double.mpr hab
      · simp only [ha, hb, ↓reduceIte]; have h1 : PosRat.double a ≤ PosRat.two := PosRat.double_le_two_iff.mpr ha; have h2 : PosRat.two ≤ PosRat.addNat 1 b :=
          PosRat.le_of_lt (PosRat.two_lt_addNat_one_of_one_lt (PosRat.lt_iff_not_le.mpr hb))
        exact PosRat.le_trans h1 h2
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h)
      simp only [ha, hb, ↓reduceIte]; exact (PosRat.addNat_le_addNat 1).mpr hab
def genX : PosHomeo := genx.inv
def iterateHomeo (w : PosHomeo) : Nat → PosHomeo
  | 0 => PosHomeo.id | k + 1 => PosHomeo.comp (iterateHomeo w k) w
def liftHomeo (w : PosHomeo) : PosHomeo where
  fwd := fun t => if t ≤ PosRat.one then t else PosRat.addNat 1 (w.fwd (PosRat.subOne t))
  bwd := fun t => if t ≤ PosRat.one then t else PosRat.addNat 1 (w.bwd (PosRat.subOne t))
  bwd_fwd := fun t => by
    rcases Decidable.em (t ≤ PosRat.one) with h | h
    · simp [h]
    · have h1 : PosRat.one < t := PosRat.lt_iff_not_le.mpr h; have hnot : ¬ (PosRat.addNat 1 (w.fwd (PosRat.subOne t)) ≤ PosRat.one) :=
        PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
      simp only [h, hnot, ↓reduceIte, PosRat.subOne_addNat_one, w.bwd_fwd, PosRat.addNat_one_subOne h1]
  fwd_bwd := fun t => by
    rcases Decidable.em (t ≤ PosRat.one) with h | h
    · simp [h]
    · have h1 : PosRat.one < t := PosRat.lt_iff_not_le.mpr h; have hnot : ¬ (PosRat.addNat 1 (w.bwd (PosRat.subOne t)) ≤ PosRat.one) :=
        PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _)
      simp only [h, hnot, ↓reduceIte, PosRat.subOne_addNat_one, w.fwd_bwd, PosRat.addNat_one_subOne h1]
  mono := fun {a b} hab => by
    rcases Decidable.em (a ≤ PosRat.one) with ha | ha
    · rcases Decidable.em (b ≤ PosRat.one) with hb | hb
      · simp [ha, hb, hab]
      · simp only [ha, hb, ↓reduceIte]; exact PosRat.le_trans ha (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h)
      have h1a : PosRat.one < a := PosRat.lt_iff_not_le.mpr ha; have h1b : PosRat.one < b := PosRat.lt_iff_not_le.mpr hb; simp only [ha, hb, ↓reduceIte]
      exact (PosRat.addNat_le_addNat 1).mpr (w.mono ((PosRat.subOne_le_subOne h1a h1b).mpr hab))
def dupLamFan (wb w : PosHomeo) : PosHomeo := PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))
def betaFreeBridge (w : PosHomeo) : PosHomeo := PosHomeo.comp (liftHomeo w) genX
def nativeBetaBridge (w : PosHomeo) : PosHomeo := if w.fwd PosRat.one ≤ PosRat.one then PosHomeo.comp genX w else betaFreeBridge w
theorem genx_eval_le_one {t : PosRat} (ht : t ≤ PosRat.one) : genx.fwd t = PosRat.double t := by change (if t ≤ PosRat.one then _ else _) = _; simp [ht]
theorem genx_eval_ge_one {t : PosRat} (ht : PosRat.one ≤ t) : genx.fwd t = PosRat.addNat 1 t := by
  rcases Decidable.em (t ≤ PosRat.one) with h1 | h1
  · have heq : t = PosRat.one := PosRat.le_antisymm h1 ht; subst heq; rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, PosRat.addNat_one_one]
  · change (if t ≤ PosRat.one then _ else _) = _; simp [h1]
theorem genX_eval_le_two {t : PosRat} (ht : t ≤ PosRat.two) : genX.fwd t = PosRat.half t := by change (if t ≤ PosRat.two then _ else _) = _; simp [ht]
theorem genX_eval_ge_two {t : PosRat} (ht : PosRat.two ≤ t) : genX.fwd t = PosRat.subOne t := by
  rcases Decidable.em (t ≤ PosRat.two) with h2 | h2
  · have heq : t = PosRat.two := PosRat.le_antisymm h2 ht; subst heq; rw [genX_eval_le_two (PosRat.le_refl _), PosRat.half_two, PosRat.subOne_two]
  · change (if t ≤ PosRat.two then _ else _) = _; simp [h2]
theorem genX_eval_addNat_one {u : PosRat} (hu : PosRat.one ≤ u) : genX.fwd (PosRat.addNat 1 u) = u := by
  rw [genX_eval_ge_two (by rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr hu),
      PosRat.subOne_addNat_one]
theorem genX_eval_one : genX.fwd PosRat.one = PosRat.halfOne := by rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]
theorem genX_ge_self_on_addNat_one (s : PosRat) : s ≤ genX.fwd (PosRat.addNat 1 s) := by
  rcases Decidable.em (s ≤ PosRat.one) with h1 | h1
  · rw [genX_eval_le_two (by rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr h1)]; exact PosRat.le_half_addNat_one_of_le_one h1
  · rw [genX_eval_addNat_one (PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h1))]; exact PosRat.le_refl s
theorem liftHomeo_eval_le_one (w : PosHomeo) {t : PosRat} (ht : t ≤ PosRat.one) : (liftHomeo w).fwd t = t := by change (if t ≤ PosRat.one then _ else _) = _; simp [ht]
theorem liftHomeo_eval_gt_one (w : PosHomeo) {t : PosRat} (ht : PosRat.one < t) : (liftHomeo w).fwd t = PosRat.addNat 1 (w.fwd (PosRat.subOne t)) := by change (if t ≤ PosRat.one then _ else _) = _; simp [PosRat.lt_iff_not_le.mp ht]
theorem liftHomeo_eval_addNat_one (w : PosHomeo) (u : PosRat) : (liftHomeo w).fwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.fwd u) := by rw [liftHomeo_eval_gt_one w (PosRat.one_lt_addNat_one u), PosRat.subOne_addNat_one]
theorem liftHomeo_bwd_addNat_one (w : PosHomeo) (u : PosRat) : (liftHomeo w).bwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.bwd u) := by
  change (if PosRat.addNat 1 u ≤ PosRat.one then _ else _) = _; rw [if_neg (PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one u)), PosRat.subOne_addNat_one]
theorem liftHomeo_congr {f g : PosHomeo} (h : ∀ s, f.fwd s = g.fwd s) (t : PosRat) : (liftHomeo f).fwd t = (liftHomeo g).fwd t := by
  rcases Decidable.em (t ≤ PosRat.one) with h1 | h1
  · rw [liftHomeo_eval_le_one f h1, liftHomeo_eval_le_one g h1]
  · have hgt : PosRat.one < t := PosRat.lt_iff_not_le.mpr h1; rw [liftHomeo_eval_gt_one f hgt, liftHomeo_eval_gt_one g hgt, h]
theorem iterateHomeo_genx_addNat (k a : Nat) {t : PosRat} (ht : PosRat.one ≤ t) : (iterateHomeo genx k).fwd (PosRat.addNat a t) = PosRat.addNat (a + k) t := by
  induction k with
  | zero => simp [iterateHomeo, PosHomeo.id]
  | succ m ih =>
    change genx.fwd ((iterateHomeo genx m).fwd (PosRat.addNat a t)) = _; rw [ih, genx_eval_ge_one (PosRat.le_trans ht (PosRat.le_addNat (a + m) t)), PosRat.addNat_add]; have heq : 1 + (a + m) = a + (m + 1) := by omega
    rw [heq]
def IsExpanding (w : PosHomeo) : Prop := ∀ t : PosRat, t ≤ w.fwd t
def HasExactDSepStack (x : PosRat) (d : Nat) : Prop :=
  1 ≤ d ∧ x < PosRat.one ∧
  (d = 1 ∨ ∀ h : 1 ≤ d - 1, oneMinusInvPow2 (d - 1) h < x) ∧
  ∀ h : 1 ≤ d, x ≤ oneMinusInvPow2 d h
theorem hasExactDSepStack_exists_of_le_oneMinusInvPow2 (dl : Nat) (hdl : 1 ≤ dl) (x : PosRat) (hx : x ≤ oneMinusInvPow2 dl hdl) : ∃ d : Nat, 1 ≤ d ∧ d ≤ dl ∧ HasExactDSepStack x d := by
  induction dl with
  | zero => exfalso; omega
  | succ m ih =>
    rcases Decidable.em (m = 0) with hm | hm
    · subst hm; refine ⟨1, by decide, by decide, by decide,
              PosRat.lt_of_le_of_lt hx (oneMinusInvPow2_lt_one 1 (by decide)), Or.inl rfl, fun _ => hx⟩
    · have hm1 : 1 ≤ m := by omega
      rcases Decidable.em (x ≤ oneMinusInvPow2 m hm1) with hle | hle
      · rcases ih hm1 hle with ⟨d, hd1, hdm, hds⟩; exact ⟨d, hd1, Nat.le_succ_of_le hdm, hds⟩
      · have hgt : oneMinusInvPow2 m hm1 < x := PosRat.lt_iff_not_le.mpr hle; refine ⟨m + 1, by omega, Nat.le_refl _, by omega,
                PosRat.lt_of_le_of_lt hx (oneMinusInvPow2_lt_one (m + 1) hdl), Or.inr ?_, fun _ => hx⟩
        intro hsub; rw [oneMinusInvPow2_congr hsub hm1 (by omega)]; exact hgt
inductive FanStep : Type
  | dupLam   (w : PosHomeo) : FanStep
  | dupCommN (w : PosHomeo) : FanStep
  | dupCommP (w : PosHomeo) : FanStep
def applyFanStep (f : PosHomeo) : FanStep → PosHomeo
  | .dupLam w   => dupLamFan f w | .dupCommN w => PosHomeo.comp f w.inv | .dupCommP w => PosHomeo.comp f w
def evalFanTower (base : PosHomeo) : List FanStep → PosHomeo
  | [] => base | s :: rest => applyFanStep (evalFanTower base rest) s
def dupLamCount : List FanStep → Nat
  | [] => 0 | .dupLam _ :: rest => dupLamCount rest + 1 | .dupCommN _ :: rest => dupLamCount rest | .dupCommP _ :: rest => dupLamCount rest
def HalfBarrierScreened : List FanStep → PosRat → Prop
  | [], _ => False | .dupCommN w :: rest, y => HalfBarrierScreened rest (w.fwd y) | .dupCommP w :: rest, y => HalfBarrierScreened rest (w.bwd y)
  | .dupLam w :: rest, y => y ≤ PosRat.one ∨ HalfBarrierScreened rest (w.fwd (PosRat.subOne y))
def barrierPt (fw : PosHomeo) (dl : Nat) : Option PosRat := if h : 1 ≤ dl then some (fw.fwd (oneMinusInvPow2 dl h)) else none
theorem barrierPt_lt_fanPt (fw : PosHomeo) (dl : Nat) {b : PosRat} (hb : barrierPt fw dl = some b) : b < fw.fwd PosRat.one := by
  unfold barrierPt at hb; rcases Decidable.em (1 ≤ dl) with h | h
  · rw [dif_pos h] at hb; cases hb; exact fw.strictMono (oneMinusInvPow2_lt_one dl h)
  · rw [dif_neg h] at hb; cases hb
theorem barrierPt_dupCommN (fw w : PosHomeo) (dl : Nat) : barrierPt (PosHomeo.comp fw w.inv) dl = (barrierPt fw dl).map w.bwd := by unfold barrierPt; rcases Decidable.em (1 ≤ dl) with h | h <;> simp [h, PosHomeo.comp, PosHomeo.inv]
theorem barrierPt_dupCommP (fw w : PosHomeo) (dl : Nat) : barrierPt (PosHomeo.comp fw w) dl = (barrierPt fw dl).map w.fwd := by unfold barrierPt; rcases Decidable.em (1 ≤ dl) with h | h <;> simp [h, PosHomeo.comp]
theorem barrierPt_dupLam_zero (fw w : PosHomeo) : barrierPt (dupLamFan fw w) 1 = some PosRat.one := by
  unfold barrierPt; rw [dif_pos (by decide)]; apply congrArg some; change (liftHomeo (PosHomeo.comp fw w.inv)).fwd (genx.fwd (oneMinusInvPow2 1 (by decide))) = PosRat.one
  rw [oneMinusInvPow2_one, genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne,
      liftHomeo_eval_le_one _ (PosRat.le_refl _)]
theorem barrierPt_dupLam_succ (fw w : PosHomeo) (dl : Nat) (hdl : 1 ≤ dl) : barrierPt (dupLamFan fw w) (dl + 1) = some (PosRat.addNat 1 (w.bwd (fw.fwd (oneMinusInvPow2 dl hdl)))) := by
  unfold barrierPt; rw [dif_pos (Nat.le_succ_of_le hdl)]; apply congrArg some; change (liftHomeo (PosHomeo.comp fw w.inv)).fwd
           (genx.fwd (oneMinusInvPow2 (dl + 1) (Nat.le_succ_of_le hdl))) = _
  rw [genx_eval_le_one (PosRat.le_of_lt (oneMinusInvPow2_lt_one (dl + 1) _)),
      double_oneMinusInvPow2_succ dl hdl, liftHomeo_eval_addNat_one]; rfl
theorem theorem_halfBarrierScreened_iff_le_barrierPt (base : PosHomeo) (steps : List FanStep) : ∀ y : PosRat, HalfBarrierScreened steps y ↔ ∃ b : PosRat, barrierPt (evalFanTower base steps) (dupLamCount steps) = some b ∧ y ≤ b := by
  induction steps with
  | nil => intro y; simp only [HalfBarrierScreened, dupLamCount, barrierPt]; exact ⟨fun h => False.elim h, fun ⟨_, hb, _⟩ => by simp at hb⟩
  | cons st rest ih =>
    intro y; cases st with
    | dupCommN w =>
      change HalfBarrierScreened rest (w.fwd y) ↔ ∃ b, barrierPt (PosHomeo.comp (evalFanTower base rest) w.inv) (dupLamCount rest) = some b ∧ y ≤ b; rw [ih (w.fwd y), barrierPt_dupCommN]; constructor
      · rintro ⟨b, hb, hle⟩; refine ⟨w.bwd b, by rw [hb]; rfl, ?_⟩; have := w.bwd_mono hle; rwa [w.bwd_fwd] at this
      · rintro ⟨b', hb', hle⟩
        cases hb : barrierPt (evalFanTower base rest) (dupLamCount rest) with
        | none => rw [hb] at hb'; cases hb'
        | some b => rw [hb] at hb'; cases hb'; refine ⟨b, rfl, ?_⟩; have := w.mono hle; rwa [w.fwd_bwd] at this
    | dupCommP w =>
      change HalfBarrierScreened rest (w.bwd y) ↔ ∃ b, barrierPt (PosHomeo.comp (evalFanTower base rest) w) (dupLamCount rest) = some b ∧ y ≤ b; rw [ih (w.bwd y), barrierPt_dupCommP]; constructor
      · rintro ⟨b, hb, hle⟩; refine ⟨w.fwd b, by rw [hb]; rfl, ?_⟩; have := w.mono hle; rwa [w.fwd_bwd] at this
      · rintro ⟨b', hb', hle⟩
        cases hb : barrierPt (evalFanTower base rest) (dupLamCount rest) with
        | none => rw [hb] at hb'; cases hb'
        | some b => rw [hb] at hb'; cases hb'; refine ⟨b, rfl, ?_⟩; have := w.bwd_mono hle; rwa [w.bwd_fwd] at this
    | dupLam w =>
      change (y ≤ PosRat.one ∨ HalfBarrierScreened rest (w.fwd (PosRat.subOne y))) ↔ ∃ b, barrierPt (dupLamFan (evalFanTower base rest) w) (dupLamCount rest + 1) = some b ∧ y ≤ b; cases hdl : dupLamCount rest with
      | zero =>
        rw [barrierPt_dupLam_zero]; constructor
        · intro h; rcases h with hy1 | hrest
          · exact ⟨PosRat.one, rfl, hy1⟩
          · rcases (ih _).mp hrest with ⟨b, hb, _⟩; rw [hdl] at hb; unfold barrierPt at hb; simp at hb
        · rintro ⟨b, hb, hle⟩; cases hb; exact Or.inl hle
      | succ m =>
        have hm1 : 1 ≤ m + 1 := by omega
        rw [barrierPt_dupLam_succ (evalFanTower base rest) w (m + 1) hm1]; have hbrest : barrierPt (evalFanTower base rest) (dupLamCount rest) =
            some ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1)) := by
          rw [hdl]; unfold barrierPt; rw [dif_pos hm1]
        constructor
        · intro h; refine ⟨PosRat.addNat 1 (w.bwd ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1))), rfl, ?_⟩; rcases h with hy1 | hrest
          · exact PosRat.le_trans hy1 (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
          · rcases (ih _).mp hrest with ⟨b, hb, hle⟩; rw [hbrest] at hb; cases hb
            rcases Decidable.em (y ≤ PosRat.one) with hy1 | hy1
            · exact PosRat.le_trans hy1 (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
            · have h1y : PosRat.one < y := PosRat.lt_iff_not_le.mpr hy1; have hsub : PosRat.subOne y ≤ w.bwd ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1)) := by
                have := w.bwd_mono hle; rwa [w.bwd_fwd] at this
              have hadd := (PosRat.addNat_le_addNat 1).mpr hsub; rwa [PosRat.addNat_one_subOne h1y] at hadd
        · rintro ⟨b, hb, hle⟩; cases hb
          rcases Decidable.em (y ≤ PosRat.one) with hy1 | hy1
          · exact Or.inl hy1
          · right; rw [ih]; refine ⟨(evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1), hbrest, ?_⟩
            have h1y : PosRat.one < y := PosRat.lt_iff_not_le.mpr hy1; have hsub : PosRat.subOne y ≤ w.bwd ((evalFanTower base rest).fwd (oneMinusInvPow2 (m + 1) hm1)) := by
              rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1y]; exact hle
            have := w.mono hsub; rwa [w.fwd_bwd] at this
theorem theorem_barrierPt_implies_exact_dSep_le_dupLam (fw : PosHomeo) (dl : Nat) (y b : PosRat) (hb : barrierPt fw dl = some b) (hy : y ≤ b) : 1 ≤ dl ∧ ∃ d : Nat, 1 ≤ d ∧ d ≤ dl ∧ HasExactDSepStack (fw.bwd y) d := by
  unfold barrierPt at hb; rcases Decidable.em (1 ≤ dl) with h | h
  · rw [dif_pos h] at hb; cases hb
    have hle : fw.bwd y ≤ oneMinusInvPow2 dl h := by have hm := fw.bwd_mono hy; rwa [fw.bwd_fwd] at hm
    exact ⟨h, hasExactDSepStack_exists_of_le_oneMinusInvPow2 dl h (fw.bwd y) hle⟩
  · rw [dif_neg h] at hb; cases hb
structure FanIntv where
  lo : Option PosRat
  hi : PosRat
  deriving DecidableEq
def FanIntv.unit : FanIntv := ⟨none, PosRat.one⟩
def FanIntv.WF (I : FanIntv) : Prop := ∀ b : PosRat, I.lo = some b → b < I.hi
def mapIntv (w : PosHomeo) (I : FanIntv) : FanIntv := ⟨I.lo.map w.fwd, w.fwd I.hi⟩
def bwdIntv (w : PosHomeo) (I : FanIntv) : FanIntv := mapIntv w.inv I
def shiftUpIntv (I : FanIntv) : FanIntv := ⟨some (match I.lo with | none => PosRat.one | some b => PosRat.addNat 1 b), PosRat.addNat 1 I.hi⟩
def shiftUpIntvIter : Nat → FanIntv → FanIntv
  | 0, I => I | k + 1, I => shiftUpIntv (shiftUpIntvIter k I)
def unshiftIntv (I : FanIntv) : FanIntv :=
  ⟨match I.lo with
   | none => none | some b => if b ≤ PosRat.one then none else some (PosRat.subOne b),
   PosRat.subOne I.hi⟩
def IntvDisjoint (I J : FanIntv) : Prop := (∃ bJ : PosRat, J.lo = some bJ ∧ I.hi ≤ bJ) ∨ (∃ bI : PosRat, I.lo = some bI ∧ J.hi ≤ bI)
def IntvGeOne (I : FanIntv) : Prop := ∃ b : PosRat, I.lo = some b ∧ PosRat.one ≤ b
def IntvHiLeOne (I : FanIntv) : Prop := I.hi ≤ PosRat.one
def IntvHiLeAt (cut : PosRat) (I : FanIntv) : Prop := I.hi ≤ cut
def isHiLeOneBool (I : FanIntv) : Bool := PosRat.leBool I.hi PosRat.one
def isGeOneBool (I : FanIntv) : Bool := match I.lo with | none => false | some b => PosRat.leBool PosRat.one b
theorem isHiLeOneBool_iff (I : FanIntv) : isHiLeOneBool I = true ↔ IntvHiLeOne I := Iff.rfl
theorem isGeOneBool_iff (I : FanIntv) : isGeOneBool I = true ↔ IntvGeOne I := by
  unfold isGeOneBool IntvGeOne; cases h : I.lo with
  | none => simp | some b => exact ⟨fun hb => ⟨b, rfl, hb⟩, fun ⟨_, hb', h1⟩ => by cases hb'; exact h1⟩
theorem intv_hiLeOne_not_geOne {I : FanIntv} (hwf : I.WF) (hhi : IntvHiLeOne I) : ¬ IntvGeOne I := by
  rintro ⟨b, hlo, h1b⟩
  exact PosRat.lt_irrefl PosRat.one (PosRat.lt_of_le_of_lt h1b (PosRat.lt_of_lt_of_le (hwf b hlo) hhi))
theorem intvDisjoint_symm {I J : FanIntv} (h : IntvDisjoint I J) : IntvDisjoint J I := h.elim Or.inr Or.inl
theorem intvDisjoint_irrefl {I : FanIntv} (hwf : I.WF) : ¬ IntvDisjoint I I := by rintro (⟨b, hlo, hle⟩ | ⟨b, hlo, hle⟩) <;> exact PosRat.lt_irrefl b (PosRat.lt_of_lt_of_le (hwf b hlo) hle)
theorem intvDisjoint_of_hiLeOne_geOne {I J : FanIntv} (hI : IntvHiLeOne I) (hJ : IntvGeOne J) : IntvDisjoint I J := by rcases hJ with ⟨b, hlo, h1b⟩; exact Or.inl ⟨b, hlo, PosRat.le_trans hI h1b⟩
theorem mapIntv_id (I : FanIntv) : mapIntv PosHomeo.id I = I := by cases I with | mk lo _ => cases lo <;> rfl
theorem mapIntv_comp (u v : PosHomeo) (I : FanIntv) : mapIntv (PosHomeo.comp u v) I = mapIntv v (mapIntv u I) := by cases I with | mk lo _ => cases lo <;> rfl
theorem mapIntv_bwdIntv (w : PosHomeo) (I : FanIntv) : mapIntv w (bwdIntv w I) = I := by cases I with | mk lo _ => cases lo <;> simp [mapIntv, bwdIntv, PosHomeo.inv, w.fwd_bwd]
theorem bwdIntv_mapIntv (w : PosHomeo) (I : FanIntv) : bwdIntv w (mapIntv w I) = I := by cases I with | mk lo _ => cases lo <;> simp [mapIntv, bwdIntv, PosHomeo.inv, w.bwd_fwd]
theorem mapIntv_inj (w : PosHomeo) {I J : FanIntv} (h : mapIntv w I = mapIntv w J) : I = J := by have := congrArg (bwdIntv w) h; rwa [bwdIntv_mapIntv, bwdIntv_mapIntv] at this
theorem mapIntv_wf (w : PosHomeo) {I : FanIntv} (hwf : I.WF) : (mapIntv w I).WF := by
  intro b' hlo; cases h : I.lo with
  | none => simp [mapIntv, h] at hlo | some b => simp [mapIntv, h] at hlo; subst hlo; exact w.strictMono (hwf b h)
theorem mapIntv_disjoint_iff (w : PosHomeo) (I J : FanIntv) : IntvDisjoint (mapIntv w I) (mapIntv w J) ↔ IntvDisjoint I J := by
  constructor
  · rintro (⟨bJ', hlo, hle⟩ | ⟨bI', hlo, hle⟩)
    · cases hJ : J.lo with
      | none => simp [mapIntv, hJ] at hlo | some bJ => simp [mapIntv, hJ] at hlo; subst hlo; exact Or.inl ⟨bJ, hJ, w.fwd_le_iff.mp hle⟩
    · cases hI : I.lo with
      | none => simp [mapIntv, hI] at hlo | some bI => simp [mapIntv, hI] at hlo; subst hlo; exact Or.inr ⟨bI, hI, w.fwd_le_iff.mp hle⟩
  · rintro (⟨bJ, hlo, hle⟩ | ⟨bI, hlo, hle⟩)
    · exact Or.inl ⟨w.fwd bJ, by simp [mapIntv, hlo], w.mono hle⟩
    · exact Or.inr ⟨w.fwd bI, by simp [mapIntv, hlo], w.mono hle⟩
theorem shiftUpIntv_wf {I : FanIntv} (hwf : I.WF) : (shiftUpIntv I).WF := by
  intro b hlo; unfold shiftUpIntv at hlo ⊢; dsimp only at hlo ⊢; cases h : I.lo with
  | none => rw [h] at hlo; cases hlo; exact PosRat.one_lt_addNat_one I.hi
  | some b0 => rw [h] at hlo; cases hlo; exact (PosRat.addNat_lt_addNat 1).mpr (hwf b0 h)
theorem shiftUpIntv_geOne (I : FanIntv) : IntvGeOne (shiftUpIntv I) := by
  unfold shiftUpIntv IntvGeOne; dsimp only; cases I.lo with
  | none => exact ⟨PosRat.one, rfl, PosRat.le_refl _⟩ | some b => exact ⟨PosRat.addNat 1 b, rfl, PosRat.le_of_lt (PosRat.one_lt_addNat_one b)⟩
theorem shiftUpIntv_inj {I J : FanIntv} (h : shiftUpIntv I = shiftUpIntv J) : I = J := by
  cases I with | mk loI hiI => cases J with | mk loJ hiJ =>
    unfold shiftUpIntv at h; dsimp only at h; have hhi : hiI = hiJ := PosRat.addNat_one_inj (congrArg FanIntv.hi h); have hlo_eq := congrArg FanIntv.lo h; dsimp only at hlo_eq; cases loI with
    | none => cases loJ with
      | none => subst hhi; rfl | some bJ => injection hlo_eq with h1; dsimp only at h1; exact False.elim (PosRat.lt_irrefl PosRat.one (h1 ▸ PosRat.one_lt_addNat_one bJ))
    | some bI => cases loJ with
      | none => injection hlo_eq with h1; dsimp only at h1; exact False.elim (PosRat.lt_irrefl PosRat.one (h1.symm ▸ PosRat.one_lt_addNat_one bI))
      | some bJ => injection hlo_eq with h1; have hb := PosRat.addNat_one_inj h1; subst hhi; subst hb; rfl
theorem shiftUpIntv_disjoint_iff (I J : FanIntv) : IntvDisjoint (shiftUpIntv I) (shiftUpIntv J) ↔ IntvDisjoint I J := by
  constructor
  · rintro (⟨bJ', hlo, hle⟩ | ⟨bI', hlo, hle⟩)
    · unfold shiftUpIntv at hlo hle; dsimp only at hlo hle; cases hJ : J.lo with
      | none => rw [hJ] at hlo; cases hlo; exact False.elim (PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le (PosRat.one_lt_addNat_one I.hi) hle))
      | some bJ => rw [hJ] at hlo; cases hlo; exact Or.inl ⟨bJ, hJ, (PosRat.addNat_le_addNat 1).mp hle⟩
    · unfold shiftUpIntv at hlo hle; dsimp only at hlo hle; cases hI : I.lo with
      | none => rw [hI] at hlo; cases hlo; exact False.elim (PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le (PosRat.one_lt_addNat_one J.hi) hle))
      | some bI => rw [hI] at hlo; cases hlo; exact Or.inr ⟨bI, hI, (PosRat.addNat_le_addNat 1).mp hle⟩
  · rintro (⟨bJ, hlo, hle⟩ | ⟨bI, hlo, hle⟩)
    · exact Or.inl ⟨PosRat.addNat 1 bJ, by simp [shiftUpIntv, hlo], (PosRat.addNat_le_addNat 1).mpr hle⟩
    · exact Or.inr ⟨PosRat.addNat 1 bI, by simp [shiftUpIntv, hlo], (PosRat.addNat_le_addNat 1).mpr hle⟩
theorem unshiftIntv_shiftUpIntv (I : FanIntv) : unshiftIntv (shiftUpIntv I) = I := by
  cases I with | mk lo hi =>
    unfold unshiftIntv shiftUpIntv; dsimp only; rw [PosRat.subOne_addNat_one]; cases lo with
    | none => simp [PosRat.le_refl] | some b => simp [PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one b), PosRat.subOne_addNat_one]
theorem shiftUpIntv_unshiftIntv {I : FanIntv} (hwf : I.WF) (hge : IntvGeOne I) : shiftUpIntv (unshiftIntv I) = I := by
  rcases hge with ⟨b, hlo, h1b⟩; have h1hi : PosRat.one < I.hi := PosRat.lt_of_le_of_lt h1b (hwf b hlo); cases I with | mk lo hi =>
    dsimp only at hlo h1hi; subst hlo; unfold shiftUpIntv unshiftIntv; dsimp only; rw [PosRat.addNat_one_subOne h1hi]; rcases Decidable.em (b ≤ PosRat.one) with hb1 | hb1
    · have heq : b = PosRat.one := PosRat.le_antisymm hb1 h1b; subst heq; simp [PosRat.le_refl]
    · simp [hb1, PosRat.addNat_one_subOne (PosRat.lt_iff_not_le.mpr hb1)]
theorem unshiftIntv_disjoint_iff {I J : FanIntv} (hIwf : I.WF) (hIge : IntvGeOne I) (hJwf : J.WF) (hJge : IntvGeOne J) : IntvDisjoint (unshiftIntv I) (unshiftIntv J) ↔ IntvDisjoint I J := by
  rw [← shiftUpIntv_disjoint_iff, shiftUpIntv_unshiftIntv hIwf hIge, shiftUpIntv_unshiftIntv hJwf hJge]
theorem fanIntv_dupLamFan_eq_shiftUp (fw w : PosHomeo) (dl : Nat) : (⟨barrierPt (dupLamFan fw w) (dl + 1), (dupLamFan fw w).fwd PosRat.one⟩ : FanIntv) = shiftUpIntv (bwdIntv w ⟨barrierPt fw dl, fw.fwd PosRat.one⟩) := by
  have hhi : (dupLamFan fw w).fwd PosRat.one = PosRat.addNat 1 (w.bwd (fw.fwd PosRat.one)) := by
    change (liftHomeo (PosHomeo.comp fw w.inv)).fwd (genx.fwd PosRat.one) = _; rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, ← PosRat.addNat_one_one, liftHomeo_eval_addNat_one]; rfl
  cases dl with
  | zero =>
    have h0 : barrierPt fw 0 = none := by unfold barrierPt; simp
    rw [barrierPt_dupLam_zero, hhi, h0]; rfl
  | succ m =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [barrierPt_dupLam_succ fw w (m + 1) hm1, hhi]; unfold barrierPt; rw [dif_pos hm1]; rfl
theorem fanIntv_dupCommP_eq_mapIntv (fw w : PosHomeo) (dl : Nat) : (⟨barrierPt (PosHomeo.comp fw w) dl, (PosHomeo.comp fw w).fwd PosRat.one⟩ : FanIntv) = mapIntv w ⟨barrierPt fw dl, fw.fwd PosRat.one⟩ := by rw [barrierPt_dupCommP]; rfl
theorem fanIntv_dupCommN_eq_bwdIntv (fw w : PosHomeo) (dl : Nat) : (⟨barrierPt (PosHomeo.comp fw w.inv) dl, (PosHomeo.comp fw w.inv).fwd PosRat.one⟩ : FanIntv) =
    bwdIntv w ⟨barrierPt fw dl, fw.fwd PosRat.one⟩ := by rw [barrierPt_dupCommN]; rfl
/-! ### Part 1.3: Bridge Contracts, `SubIntvOrHighSlack`, `conjBetaMap`, `SplitIntvLevels`, & `IntvMapGood` -/
theorem PosRat.lt_trich (x y : PosRat) : x < y ∨ x = y ∨ y < x := by
  rcases Decidable.em (x ≤ y) with hxy | hxy
  · rcases Decidable.em (y ≤ x) with hyx | hyx
    · exact Or.inr (Or.inl (PosRat.le_antisymm hxy hyx))
    · exact Or.inl (PosRat.lt_iff_not_le.mpr hyx)
  · exact Or.inr (Or.inr (PosRat.lt_iff_not_le.mpr hxy))
def BridgeExactShift (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop := ∀ (k : Nat) (w : PosHomeo) (t : PosRat), PosRat.one ≤ t → (bridgeOf k w).bwd t = PosRat.addNat 1 (w.bwd t)
def BridgeSubOne (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop := ∀ (k : Nat) (w : PosHomeo), (bridgeOf k w).fwd PosRat.one < PosRat.one
def BridgeSubIntvShift (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop := ∀ (k : Nat) (w : PosHomeo) (s : PosRat), w.fwd s ≤ (bridgeOf k w).fwd (PosRat.addNat 1 s)
def BridgeStrictSubOne (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop := ∀ (k : Nat) (w : PosHomeo) (s : PosRat), w.fwd s < PosRat.one → (bridgeOf k w).fwd (PosRat.addNat 1 s) < PosRat.one
theorem betaFreeBridge_exactShift : BridgeExactShift (fun _ => betaFreeBridge) := by intro _ w t ht; change (liftHomeo w).bwd (genx.fwd t) = PosRat.addNat 1 (w.bwd t); rw [genx_eval_ge_one ht, liftHomeo_bwd_addNat_one]
theorem nativeBetaBridge_exactShift : BridgeExactShift (fun _ => nativeBetaBridge) := by
  intro k w t ht; dsimp only; unfold nativeBetaBridge; rcases Decidable.em (w.fwd PosRat.one ≤ PosRat.one) with hw | hw
  · rw [if_pos hw]; change genx.fwd (w.bwd t) = PosRat.addNat 1 (w.bwd t); have h1w : PosRat.one ≤ w.bwd t := by have hm := w.bwd_mono (PosRat.le_trans hw ht); rwa [w.bwd_fwd] at hm
    exact genx_eval_ge_one h1w
  · rw [if_neg hw]; exact betaFreeBridge_exactShift k w t ht
theorem betaFreeBridge_subOne : BridgeSubOne (fun _ => betaFreeBridge) := by
  intro _ w; change genX.fwd ((liftHomeo w).fwd PosRat.one) < PosRat.one; rw [liftHomeo_eval_le_one w (PosRat.le_refl _), genX_eval_one]; exact PosRat.halfOne_lt_one
theorem nativeBetaBridge_subOne : BridgeSubOne (fun _ => nativeBetaBridge) := by
  intro k w; dsimp only; unfold nativeBetaBridge; rcases Decidable.em (w.fwd PosRat.one ≤ PosRat.one) with hw | hw
  · rw [if_pos hw]; change w.fwd (genX.fwd PosRat.one) < PosRat.one; rw [genX_eval_one]; exact PosRat.lt_of_lt_of_le (w.strictMono PosRat.halfOne_lt_one) hw
  · rw [if_neg hw]; exact betaFreeBridge_subOne k w
theorem betaFreeBridge_subIntvShift : BridgeSubIntvShift (fun _ => betaFreeBridge) := by
  intro _ w s; change w.fwd s ≤ genX.fwd ((liftHomeo w).fwd (PosRat.addNat 1 s)); rw [liftHomeo_eval_addNat_one]; exact genX_ge_self_on_addNat_one (w.fwd s)
theorem nativeBetaBridge_subIntvShift : BridgeSubIntvShift (fun _ => nativeBetaBridge) := by
  intro k w s; dsimp only; unfold nativeBetaBridge; rcases Decidable.em (w.fwd PosRat.one ≤ PosRat.one) with hw | hw
  · rw [if_pos hw]; change w.fwd s ≤ w.fwd (genX.fwd (PosRat.addNat 1 s)); exact w.mono (genX_ge_self_on_addNat_one s)
  · rw [if_neg hw]; exact betaFreeBridge_subIntvShift k w s
theorem betaFreeBridge_strictSubOne : BridgeStrictSubOne (fun _ => betaFreeBridge) := by
  intro _ w s hlt; change genX.fwd ((liftHomeo w).fwd (PosRat.addNat 1 s)) < PosRat.one; rw [liftHomeo_eval_addNat_one]; have hle2 : PosRat.addNat 1 (w.fwd s) ≤ PosRat.two := by
    rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt hlt)
  rw [genX_eval_le_two hle2]; exact PosRat.half_addNat_one_lt_one_of_lt_one hlt
theorem nativeBetaBridge_strictSubOne : BridgeStrictSubOne (fun _ => nativeBetaBridge) := by
  intro k w s hlt; dsimp only; unfold nativeBetaBridge; rcases Decidable.em (w.fwd PosRat.one ≤ PosRat.one) with hw | hw
  · rw [if_pos hw]; change w.fwd (genX.fwd (PosRat.addNat 1 s)) < PosRat.one; rcases PosRat.le_total PosRat.one s with hge | hle
    · rw [genX_eval_addNat_one hge]; exact hlt
    · rcases PosRat.lt_trich s PosRat.one with hslt | rfl | hsgt
      · have hle2 : PosRat.addNat 1 s ≤ PosRat.two := by
          rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt hslt)
        rw [genX_eval_le_two hle2]; exact PosRat.lt_of_lt_of_le (w.strictMono (PosRat.half_addNat_one_lt_one_of_lt_one hslt)) hw
      · rw [genX_eval_addNat_one (PosRat.le_refl PosRat.one)]; exact hlt
      · exact False.elim (PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le hsgt hle))
  · rw [if_neg hw]; exact betaFreeBridge_strictSubOne k w s hlt
theorem theorem_both_bridges_exact_bwd_and_shift_laws (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf) (k : Nat) (w : PosHomeo) : let B := bridgeOf k w
    (∀ t : PosRat, PosRat.one ≤ t → B.bwd t = PosRat.addNat 1 (w.bwd t)) ∧
    (∀ t : PosRat, PosRat.one ≤ t → PosRat.one < B.bwd t) ∧
    (∀ s : PosRat, w.bwd PosRat.one ≤ s → B.fwd (PosRat.addNat 1 s) = w.fwd s) ∧
    (∀ y : PosRat, PosRat.addNat 1 (w.bwd PosRat.one) ≤ y → PosRat.one ≤ B.fwd y) ∧
    (∀ I : FanIntv, I.WF → IntvGeOne I → bwdIntv B I = shiftUpIntv (bwdIntv w I)) ∧
    (∀ I : FanIntv, I.WF → (∃ b, I.lo = some b ∧ w.bwd PosRat.one ≤ b) → mapIntv B (shiftUpIntv I) = mapIntv w I) := by
  intro B; have h1 : ∀ t : PosRat, PosRat.one ≤ t → B.bwd t = PosRat.addNat 1 (w.bwd t) := hBr k w; have h2 : ∀ t : PosRat, PosRat.one ≤ t → PosRat.one < B.bwd t := fun t ht => by rw [h1 t ht]; exact PosRat.one_lt_addNat_one _
  have h3 : ∀ s : PosRat, w.bwd PosRat.one ≤ s → B.fwd (PosRat.addNat 1 s) = w.fwd s := fun s hs => by
    have hwge : PosRat.one ≤ w.fwd s := by have hm := w.mono hs; rwa [w.fwd_bwd] at hm
    have hb := h1 (w.fwd s) hwge; rw [w.bwd_fwd] at hb; rw [← hb, B.fwd_bwd]
  have h4 : ∀ y : PosRat, PosRat.addNat 1 (w.bwd PosRat.one) ≤ y → PosRat.one ≤ B.fwd y := fun y hy => by
    have hlow : B.fwd (PosRat.addNat 1 (w.bwd PosRat.one)) = PosRat.one := by rw [h3 (w.bwd PosRat.one) (PosRat.le_refl _), w.fwd_bwd]
    rw [← hlow]; exact B.mono hy
  have h5 : ∀ I : FanIntv, I.WF → IntvGeOne I → bwdIntv B I = shiftUpIntv (bwdIntv w I) := by
    intro I hwf ⟨b, hlo, h1b⟩; cases I with | mk loI hiI =>
      dsimp only at hlo; subst hlo; have h1hi : PosRat.one ≤ hiI := PosRat.le_of_lt (PosRat.lt_of_le_of_lt h1b (hwf b rfl)); simp only [bwdIntv, mapIntv, shiftUpIntv, PosHomeo.inv, Option.map]; rw [h1 b h1b, h1 hiI h1hi]
  have h6 : ∀ I : FanIntv, I.WF → (∃ b, I.lo = some b ∧ w.bwd PosRat.one ≤ b) → mapIntv B (shiftUpIntv I) = mapIntv w I := by
    intro I hwf ⟨b, hlo, hwb⟩; cases I with | mk loI hiI =>
      dsimp only at hlo; subst hlo; have hwhi : w.bwd PosRat.one ≤ hiI := PosRat.le_of_lt (PosRat.lt_of_le_of_lt hwb (hwf b rfl)); simp only [mapIntv, shiftUpIntv, Option.map]; rw [h3 b hwb, h3 hiI hwhi]
  exact ⟨h1, h2, h3, h4, h5, h6⟩
def SubIntv (J I : FanIntv) : Prop :=
  J.WF ∧ J.hi = I.hi ∧
  match I.lo, J.lo with
  | none, _ => True | some bi, some bj => bi ≤ bj | some _, none => False
def HighSlackIntv (J I : FanIntv) (fl : PosRat) : Prop := J.WF ∧ ∃ b : PosRat, J.lo = some b ∧ I.hi ≤ b ∧ J.hi < fl
def SubIntvOrHighSlack (J I : FanIntv) (fl : PosRat) : Prop := SubIntv J I ∨ HighSlackIntv J I fl
theorem subIntv_refl {I : FanIntv} (hwf : I.WF) : SubIntv I I := by refine ⟨hwf, rfl, ?_⟩; cases I.lo with | none => trivial | some b => exact PosRat.le_refl b
theorem subIntv_trans {K J I : FanIntv} (h1 : SubIntv K J) (h2 : SubIntv J I) : SubIntv K I := by
  refine ⟨h1.1, h1.2.1.trans h2.2.1, ?_⟩
  have h1lo := h1.2.2; have h2lo := h2.2.2; cases hI : I.lo with
  | none => trivial
  | some bi =>
    rw [hI] at h2lo; cases hJ : J.lo with
    | none => rw [hJ] at h2lo; exact False.elim h2lo
    | some bj =>
      rw [hJ] at h1lo h2lo; cases hK : K.lo with
      | none => rw [hK] at h1lo; exact False.elim h1lo | some bk => rw [hK] at h1lo; exact PosRat.le_trans h2lo h1lo
theorem subIntv_mapIntv (w : PosHomeo) {J I : FanIntv} (h : SubIntv J I) : SubIntv (mapIntv w J) (mapIntv w I) := by
  refine ⟨mapIntv_wf w h.1, congrArg w.fwd h.2.1, ?_⟩; have hlo := h.2.2
  cases hI : I.lo with
  | none => simp [mapIntv, hI]
  | some bi =>
    rw [hI] at hlo; cases hJ : J.lo with
    | none => rw [hJ] at hlo; exact False.elim hlo | some bj => rw [hJ] at hlo; simpa [mapIntv, hI, hJ] using w.mono hlo
theorem subIntv_shiftUpIntv {J I : FanIntv} (h : SubIntv J I) : SubIntv (shiftUpIntv J) (shiftUpIntv I) := by
  refine ⟨shiftUpIntv_wf h.1, congrArg (PosRat.addNat 1) h.2.1, ?_⟩; have hlo := h.2.2
  cases hI : I.lo with
  | none =>
    cases hJ : J.lo with
    | none => simp [shiftUpIntv, hI, hJ, PosRat.le_refl] | some bj => simpa [shiftUpIntv, hI, hJ] using PosRat.le_of_lt (PosRat.one_lt_addNat_one bj)
  | some bi =>
    rw [hI] at hlo; cases hJ : J.lo with
    | none => rw [hJ] at hlo; exact False.elim hlo | some bj => rw [hJ] at hlo; simpa [shiftUpIntv, hI, hJ] using (PosRat.addNat_le_addNat 1).mpr hlo
theorem subIntvOrHighSlack_wf {J I : FanIntv} {fl : PosRat} (h : SubIntvOrHighSlack J I fl) : J.WF := h.elim (fun hA => hA.1) (fun hB => hB.1)
theorem highSlackIntv_mapIntv (w : PosHomeo) {J I : FanIntv} {fl : PosRat} (h : HighSlackIntv J I fl) : HighSlackIntv (mapIntv w J) (mapIntv w I) (w.fwd fl) := by
  rcases h with ⟨hwf, b, hlo, hle, hlt⟩; exact ⟨mapIntv_wf w hwf, w.fwd b, by simp [mapIntv, hlo], w.mono hle, w.strictMono hlt⟩
theorem highSlackIntv_shiftUpIntv {J I : FanIntv} {fl : PosRat} (h : HighSlackIntv J I fl) : HighSlackIntv (shiftUpIntv J) (shiftUpIntv I) (PosRat.addNat 1 fl) := by
  rcases h with ⟨hwf, b, hlo, hle, hlt⟩; exact ⟨shiftUpIntv_wf hwf, PosRat.addNat 1 b, by simp [shiftUpIntv, hlo],
         (PosRat.addNat_le_addNat 1).mpr hle, (PosRat.addNat_lt_addNat 1).mpr hlt⟩
theorem subIntvOrHighSlack_mapIntv (w : PosHomeo) {J I : FanIntv} {fl : PosRat} (h : SubIntvOrHighSlack J I fl) : SubIntvOrHighSlack (mapIntv w J) (mapIntv w I) (w.fwd fl) :=
  h.elim (fun hA => Or.inl (subIntv_mapIntv w hA)) (fun hB => Or.inr (highSlackIntv_mapIntv w hB))
theorem subIntvOrHighSlack_bwdIntv (w : PosHomeo) {J I : FanIntv} {fl : PosRat} (h : SubIntvOrHighSlack J I fl) : SubIntvOrHighSlack (bwdIntv w J) (bwdIntv w I) (w.bwd fl) := subIntvOrHighSlack_mapIntv w.inv h
theorem subIntvOrHighSlack_shiftUpIntv {J I : FanIntv} {fl : PosRat} (h : SubIntvOrHighSlack J I fl) : SubIntvOrHighSlack (shiftUpIntv J) (shiftUpIntv I) (PosRat.addNat 1 fl) :=
  h.elim (fun hA => Or.inl (subIntv_shiftUpIntv hA)) (fun hB => Or.inr (highSlackIntv_shiftUpIntv hB))
theorem highSlackIntv_mono_sub {K J I : FanIntv} {fl : PosRat} (h1 : HighSlackIntv K J fl) (h2 : SubIntv J I) : HighSlackIntv K I fl := by rcases h1 with ⟨hwf, b, hlo, hle, hlt⟩; exact ⟨hwf, b, hlo, h2.2.1 ▸ hle, hlt⟩
def subIntvBetaMap (B w : PosHomeo) (I : FanIntv) : FanIntv := mapIntv B (shiftUpIntv (bwdIntv w I))
def conjBetaMap (p B w : PosHomeo) (I : FanIntv) : FanIntv := mapIntv p (subIntvBetaMap B w (bwdIntv p I))
def HomeoEq (u v : PosHomeo) : Prop := ∀ t : PosRat, u.fwd t = v.fwd t
theorem homeoEq_inv {u v : PosHomeo} (heq : HomeoEq u v) : HomeoEq u.inv v.inv := by
  intro t; change u.bwd t = v.bwd t; have h : u.fwd (u.bwd t) = u.fwd (v.bwd t) := by rw [u.fwd_bwd, heq (v.bwd t), v.fwd_bwd]
  have h2 := congrArg u.bwd h; rwa [u.bwd_fwd, u.bwd_fwd] at h2
theorem mapIntv_of_homeoEq {u v : PosHomeo} (heq : HomeoEq u v) (I : FanIntv) : mapIntv u I = mapIntv v I := by cases I with | mk lo hi => cases lo with | none => simp [mapIntv, heq hi] | some b => simp [mapIntv, heq b, heq hi]
theorem subIntvBetaMap_wf (B w : PosHomeo) {I : FanIntv} (hwf : I.WF) : (subIntvBetaMap B w I).WF := mapIntv_wf B (shiftUpIntv_wf (mapIntv_wf w.inv hwf))
theorem conjBetaMap_wf (p B w : PosHomeo) {I : FanIntv} (hwf : I.WF) : (conjBetaMap p B w I).WF := mapIntv_wf p (subIntvBetaMap_wf B w (mapIntv_wf p.inv hwf))
theorem conjBetaMap_congr_path {p1 p2 : PosHomeo} (hp : HomeoEq p1 p2) (B w : PosHomeo) (I : FanIntv) :
    conjBetaMap p1 B w I = conjBetaMap p2 B w I := by unfold conjBetaMap bwdIntv; rw [mapIntv_of_homeoEq hp, mapIntv_of_homeoEq (homeoEq_inv hp)]
theorem theorem_subIntvBetaMap_universal (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf) (hSub : BridgeSubOne bridgeOf)
    (hShift : BridgeSubIntvShift bridgeOf) (hStrict : BridgeStrictSubOne bridgeOf) (k : Nat) (w : PosHomeo) (I : FanIntv) (hwf : I.WF) :
    let B := bridgeOf k w; let T := subIntvBetaMap B w I
    T.WF ∧
    (∃ b', T.lo = some b' ∧ B.fwd PosRat.one ≤ b') ∧
    (∀ J : FanIntv, IntvHiLeOne J → IntvDisjoint (mapIntv B J) T) ∧
    (IntvGeOne I → T = I) ∧
    (PosRat.one ≤ I.hi → SubIntv T I) ∧
    ((∀ a, I.lo = some a → a < PosRat.one) → ∃ b', T.lo = some b' ∧ b' < PosRat.one) ∧
    (IntvHiLeOne I → IntvHiLeOne T) := by
  intro B T; have hTwf : T.WF := subIntvBetaMap_wf B w hwf; have hTlo : ∃ b', T.lo = some b' ∧ B.fwd PosRat.one ≤ b' := by
    cases hIlo : I.lo with
    | none => exact ⟨B.fwd PosRat.one, by simp [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, hIlo], PosRat.le_refl _⟩
    | some a =>
      exact ⟨B.fwd (PosRat.addNat 1 (w.bwd a)),
             by simp [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, hIlo],
             B.mono (PosRat.le_of_lt (PosRat.one_lt_addNat_one (w.bwd a)))⟩
  have hDisj : ∀ J : FanIntv, IntvHiLeOne J → IntvDisjoint (mapIntv B J) T := fun J hJ => by obtain ⟨b', hlo, hle⟩ := hTlo; exact Or.inl ⟨b', hlo, PosRat.le_trans (B.mono hJ) hle⟩
  have hGe1 : IntvGeOne I → T = I := by
    rintro ⟨a, hIlo, ha1⟩
    have hhi1 : PosRat.one ≤ I.hi := PosRat.le_of_lt (PosRat.lt_of_le_of_lt ha1 (hwf a hIlo)); have hBa : B.fwd (PosRat.addNat 1 (w.bwd a)) = a := by rw [← hBr k w a ha1, B.fwd_bwd]
    have hBhi : B.fwd (PosRat.addNat 1 (w.bwd I.hi)) = I.hi := by rw [← hBr k w I.hi hhi1, B.fwd_bwd]
    cases I with | mk loI hiI => dsimp only at hIlo hBa hBhi; subst hIlo; simp only [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, Option.map, hBa, hBhi]
  have hSubA : PosRat.one ≤ I.hi → SubIntv T I := by
    intro hhi1; have hBhi : B.fwd (PosRat.addNat 1 (w.bwd I.hi)) = I.hi := by rw [← hBr k w I.hi hhi1, B.fwd_bwd]
    refine ⟨hTwf, hBhi, ?_⟩
    cases hIlo : I.lo with
    | none => trivial | some a => have hsh := hShift k w (w.bwd a); rw [w.fwd_bwd] at hsh; simpa [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, hIlo] using hsh
  have hLt1 : (∀ a, I.lo = some a → a < PosRat.one) → ∃ b', T.lo = some b' ∧ b' < PosRat.one := by
    intro hIlt; cases hIlo : I.lo with
    | none => exact ⟨B.fwd PosRat.one, by simp [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, hIlo], hSub k w⟩
    | some a =>
      have hwa : w.fwd (w.bwd a) < PosRat.one := by rw [w.fwd_bwd]; exact hIlt a hIlo
      exact ⟨B.fwd (PosRat.addNat 1 (w.bwd a)),
             by simp [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, hIlo],
             hStrict k w (w.bwd a) hwa⟩
  have hHiLe1 : IntvHiLeOne I → IntvHiLeOne T := by
    intro hIhi; change B.fwd (PosRat.addNat 1 (w.bwd I.hi)) ≤ PosRat.one; rcases PosRat.lt_trich I.hi PosRat.one with hlt | heq | hgt
    · have hwa : w.fwd (w.bwd I.hi) < PosRat.one := by rwa [w.fwd_bwd]
      exact PosRat.le_of_lt (hStrict k w (w.bwd I.hi) hwa)
    · rw [heq]; rw [← hBr k w PosRat.one (PosRat.le_refl PosRat.one), B.fwd_bwd]; exact PosRat.le_refl PosRat.one
    · exact False.elim (PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le hgt hIhi))
  exact ⟨hTwf, hTlo, hDisj, hGe1, hSubA, hLt1, hHiLe1⟩
theorem theorem_subIntvBetaMap_regimeB_universal (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf) (hSub : BridgeSubOne bridgeOf) (hShift : BridgeSubIntvShift bridgeOf) (hStrict : BridgeStrictSubOne bridgeOf)
    (k : Nat) (w : PosHomeo) (I : FanIntv) (hwf : I.WF) (fl : PosRat) (hfl1 : PosRat.one ≤ fl) :
    let B := bridgeOf k w; let T := subIntvBetaMap B w I
    (PosRat.one ≤ I.hi → SubIntvOrHighSlack T I fl) ∧
    (I.hi < PosRat.one → I.hi ≤ T.hi ∧ T.hi < PosRat.one ∧ T.hi < fl ∧ (B.fwd (PosRat.addNat 1 (w.bwd I.hi)) = I.hi → SubIntv T I) ∧ (I.hi ≤ B.fwd PosRat.one → HighSlackIntv T I fl)) ∧
    (∀ (p : PosHomeo) (J I_N : FanIntv) (flN : PosRat),
      SubIntv J I_N → bwdIntv p J = I → p.fwd fl = flN →
      (PosRat.one ≤ I.hi ∨ B.fwd (PosRat.addNat 1 (w.bwd I.hi)) = I.hi ∨ (I.hi < PosRat.one ∧ I.hi ≤ B.fwd PosRat.one)) →
      SubIntvOrHighSlack (conjBetaMap p B w J) I_N flN) := by
  intro B T; have hU := theorem_subIntvBetaMap_universal bridgeOf hBr hSub hShift hStrict k w I hwf; have hRegA : PosRat.one ≤ I.hi → SubIntvOrHighSlack T I fl := fun h1 => Or.inl (hU.2.2.2.2.1 h1)
  have hRegB : I.hi < PosRat.one → I.hi ≤ T.hi ∧ T.hi < PosRat.one ∧ T.hi < fl ∧ (B.fwd (PosRat.addNat 1 (w.bwd I.hi)) = I.hi → SubIntv T I) ∧ (I.hi ≤ B.fwd PosRat.one → HighSlackIntv T I fl) := by
    intro hlt1; have hhi_le : I.hi ≤ T.hi := by have hs := hShift k w (w.bwd I.hi); rwa [w.fwd_bwd] at hs
    have hhi_lt1 : T.hi < PosRat.one := by
      have hwa : w.fwd (w.bwd I.hi) < PosRat.one := by rwa [w.fwd_bwd]
      exact hStrict k w (w.bwd I.hi) hwa
    refine ⟨hhi_le, hhi_lt1, PosRat.lt_of_lt_of_le hhi_lt1 hfl1, ?_, ?_⟩
    · intro hfix; refine ⟨hU.1, hfix, ?_⟩; cases hIlo : I.lo with
      | none => trivial | some a => have hsh := hShift k w (w.bwd a); rw [w.fwd_bwd] at hsh; simpa [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, hIlo] using hsh
    · intro hleB1; obtain ⟨b', hb'lo, hb'ge⟩ := hU.2.1; exact ⟨hU.1, b', hb'lo, PosRat.le_trans hleB1 hb'ge, PosRat.lt_of_lt_of_le hhi_lt1 hfl1⟩
  refine ⟨hRegA, hRegB, ?_⟩
  intro p J I_N flN hSubJ hbwd hpf hcases; have hJeq : J = mapIntv p I := by rw [← hbwd, mapIntv_bwdIntv]
  have hT_ok : SubIntvOrHighSlack T I fl := by
    rcases hcases with h1 | hfix | ⟨hlt1, hleB1⟩
    · exact hRegA h1
    · refine Or.inl ⟨hU.1, hfix, ?_⟩
      cases hIlo : I.lo with
      | none => trivial | some a => have hsh := hShift k w (w.bwd a); rw [w.fwd_bwd] at hsh; simpa [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, hIlo] using hsh
    · exact Or.inr ((hRegB hlt1).2.2.2.2 hleB1)
  have hM : SubIntvOrHighSlack (conjBetaMap p B w J) J flN := by unfold conjBetaMap; rw [hbwd, ← hpf, hJeq]; exact subIntvOrHighSlack_mapIntv p hT_ok
  exact hM.elim (fun hS => Or.inl (subIntv_trans hS hSubJ)) (fun hH => Or.inr (highSlackIntv_mono_sub hH hSubJ))
theorem theorem_highSlackIntv_conjBetaMap_unconditional (bridgeOf : Nat → PosHomeo → PosHomeo)
    (hBr : BridgeExactShift bridgeOf) (_hSub : BridgeSubOne bridgeOf) (hShift : BridgeSubIntvShift bridgeOf) (hStrict : BridgeStrictSubOne bridgeOf)
    (k : Nat) (w p : PosHomeo) {J I_N : FanIntv} {flA flN : PosRat} (hfl1 : PosRat.one ≤ flA) (hpf : p.fwd flA = flN) (hHigh : HighSlackIntv J I_N flN) :
    HighSlackIntv (conjBetaMap p (bridgeOf k w) w J) I_N flN := by
  let B := bridgeOf k w; rcases hHigh with ⟨hJwf, b, hJlo, hIhi_le, hJhi_lt⟩; let I_a2 := bwdIntv p J; have hIwf : I_a2.WF := mapIntv_wf p.inv hJwf
  have hIa2_lo : I_a2.lo = some (p.bwd b) := by simp [I_a2, bwdIntv, mapIntv, PosHomeo.inv, hJlo]
  have hIa2_hi_lt : I_a2.hi < flA := by have hlt := p.inv.strictMono hJhi_lt; change p.bwd J.hi < p.bwd flN at hlt; rwa [← hpf, p.bwd_fwd] at hlt
  let T := subIntvBetaMap B w I_a2; have hTwf : T.WF := subIntvBetaMap_wf B w hIwf; have hTlo : T.lo = some (B.fwd (PosRat.addNat 1 (w.bwd (p.bwd b)))) := by
    simp [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, hIa2_lo]
  have hlo_ge : p.bwd b ≤ B.fwd (PosRat.addNat 1 (w.bwd (p.bwd b))) := by have hsh := hShift k w (w.bwd (p.bwd b)); rwa [w.fwd_bwd] at hsh
  have hThi_lt : T.hi < flA := by
    rcases Decidable.em (PosRat.one ≤ I_a2.hi) with h1 | h1
    · have hfix : T.hi = I_a2.hi := by change B.fwd (PosRat.addNat 1 (w.bwd I_a2.hi)) = I_a2.hi; rw [← hBr k w I_a2.hi h1, B.fwd_bwd]
      rw [hfix]; exact hIa2_hi_lt
    · have hlt1 : I_a2.hi < PosRat.one := PosRat.lt_iff_not_le.mpr h1; have hwa : w.fwd (w.bwd I_a2.hi) < PosRat.one := by rwa [w.fwd_bwd]
      exact PosRat.lt_of_lt_of_le (hStrict k w (w.bwd I_a2.hi) hwa) hfl1
  refine ⟨mapIntv_wf p hTwf, p.fwd (B.fwd (PosRat.addNat 1 (w.bwd (p.bwd b)))), ?_, ?_, ?_⟩
  · unfold conjBetaMap; simp only [mapIntv, Option.map]; rw [hTlo]
  · have hm := p.mono hlo_ge; rw [p.fwd_bwd] at hm; exact PosRat.le_trans hIhi_le hm
  · unfold conjBetaMap; change p.fwd T.hi < flN; rw [← hpf]; exact p.strictMono hThi_lt
theorem theorem_subIntvOrHighSlack_conjBetaMap_chained (bridgeOf : Nat → PosHomeo → PosHomeo)
    (hBr : BridgeExactShift bridgeOf) (hSub : BridgeSubOne bridgeOf) (hShift : BridgeSubIntvShift bridgeOf) (hStrict : BridgeStrictSubOne bridgeOf)
    (k : Nat) (w p : PosHomeo) {J I_N : FanIntv} {flA flN : PosRat} (hfl1 : PosRat.one ≤ flA) (hpf : p.fwd flA = flN) (hOk : SubIntvOrHighSlack J I_N flN)
    (hCase : HighSlackIntv J I_N flN ∨
             IntvGeOne (bwdIntv p J) ∨ (SubIntv J I_N ∧ (PosRat.one ≤ (bwdIntv p J).hi ∨
                (bridgeOf k w).fwd (PosRat.addNat 1 (w.bwd (bwdIntv p J).hi)) = (bwdIntv p J).hi ∨
                ((bwdIntv p J).hi < PosRat.one ∧ (bwdIntv p J).hi ≤ (bridgeOf k w).fwd PosRat.one)))) :
    SubIntvOrHighSlack (conjBetaMap p (bridgeOf k w) w J) I_N flN := by
  have hIwf : (bwdIntv p J).WF := mapIntv_wf p.inv (subIntvOrHighSlack_wf hOk); rcases hCase with hHigh | hGe1 | ⟨hSub0, hReg⟩
  · exact Or.inr (theorem_highSlackIntv_conjBetaMap_unconditional bridgeOf hBr hSub hShift hStrict k w p hfl1 hpf hHigh)
  · have hfix := (theorem_subIntvBetaMap_universal bridgeOf hBr hSub hShift hStrict k w _ hIwf).2.2.2.1 hGe1; unfold conjBetaMap; rw [hfix, mapIntv_bwdIntv]; exact hOk
  · exact (theorem_subIntvBetaMap_regimeB_universal bridgeOf hBr hSub hShift hStrict k w
      (bwdIntv p J) hIwf flA hfl1).2.2 p J I_N flN hSub0 rfl hpf hReg
def SplitIntvLevels : Nat → FanIntv → Prop
  | 0, I => I.WF | k + 1, I => I.WF ∧ (IntvHiLeOne I ∨ (IntvGeOne I ∧ SplitIntvLevels k (unshiftIntv I)))
theorem splitIntvLevels_wf (d : Nat) {I : FanIntv} (h : SplitIntvLevels d I) : I.WF := by cases d with | zero => exact h | succ _ => exact h.1
def liftIntvMap (F : FanIntv → FanIntv) (I : FanIntv) : FanIntv := if I.hi ≤ PosRat.one then I else shiftUpIntv (F (unshiftIntv I))
def liftIntvMapIter : Nat → (FanIntv → FanIntv) → FanIntv → FanIntv
  | 0, F, I => F I | k + 1, F, I => liftIntvMap (liftIntvMapIter k F) I
theorem liftIntvMap_of_hiLeOne (F : FanIntv → FanIntv) {I : FanIntv} (h : IntvHiLeOne I) : liftIntvMap F I = I := by unfold liftIntvMap; exact if_pos h
theorem liftIntvMap_of_geOne (F : FanIntv → FanIntv) {I : FanIntv} (hwf : I.WF) (hge : IntvGeOne I) : liftIntvMap F I = shiftUpIntv (F (unshiftIntv I)) := by
  rcases hge with ⟨b, hlo, h1b⟩; have h1hi : PosRat.one < I.hi := PosRat.lt_of_le_of_lt h1b (hwf b hlo); unfold liftIntvMap; rw [if_neg (PosRat.lt_iff_not_le.mp h1hi)]
theorem liftIntvMap_shiftUpIntv (F : FanIntv → FanIntv) (I : FanIntv) : liftIntvMap F (shiftUpIntv I) = shiftUpIntv (F I) := by
  unfold liftIntvMap; have hnot : ¬ ((shiftUpIntv I).hi ≤ PosRat.one) := PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one I.hi); rw [if_neg hnot, unshiftIntv_shiftUpIntv]
theorem liftIntvMapIter_fix_of_hiLeAt (k : Nat) (F : FanIntv → FanIntv) {I : FanIntv} (hsp : SplitIntvLevels (k + 1) I) (hle : IntvHiLeAt (PosRat.addNat k PosRat.one) I) : liftIntvMapIter (k + 1) F I = I := by
  induction k generalizing I with
  | zero => rw [PosRat.addNat_zero] at hle; exact liftIntvMap_of_hiLeOne F hle
  | succ m ih =>
    rcases hsp.2 with h1 | ⟨hge, hspU⟩
    · exact liftIntvMap_of_hiLeOne _ h1
    · change liftIntvMap (liftIntvMapIter (m + 1) F) I = I; rw [liftIntvMap_of_geOne _ hsp.1 hge]; have h1hi : PosRat.one < I.hi := by rcases hge with ⟨b, hlo, h1b⟩; exact PosRat.lt_of_le_of_lt h1b (hsp.1 b hlo)
      have hleU : IntvHiLeAt (PosRat.addNat m PosRat.one) (unshiftIntv I) := by
        change PosRat.subOne I.hi ≤ PosRat.addNat m PosRat.one; have h2 : PosRat.addNat 1 (PosRat.subOne I.hi) ≤ PosRat.addNat 1 (PosRat.addNat m PosRat.one) := by
          rw [PosRat.addNat_one_subOne h1hi, PosRat.addNat_add, show 1 + m = m + 1 by omega]; exact hle
        exact (PosRat.addNat_le_addNat 1).mp h2
      rw [ih hspU hleU, shiftUpIntv_unshiftIntv hsp.1 hge]
theorem liftIntvMapIter_congr (d : Nat) {F1 F2 : FanIntv → FanIntv} (heq : ∀ I, F1 I = F2 I) (I : FanIntv) : liftIntvMapIter d F1 I = liftIntvMapIter d F2 I := by
  induction d generalizing I with
  | zero => exact heq I | succ k ih => unfold liftIntvMapIter liftIntvMap; split; rfl; exact congrArg shiftUpIntv (ih (unshiftIntv I))
structure IntvMapGood (P : FanIntv → Prop) (F : FanIntv → FanIntv) : Prop where
  wf   : ∀ I, P I → (F I).WF
  inj  : ∀ I J, P I → P J → F I = F J → I = J
  disj : ∀ I J, P I → P J → (IntvDisjoint (F I) (F J) ↔ IntvDisjoint I J)
theorem intvMapGood_subIntvBetaMap (B w : PosHomeo) : IntvMapGood FanIntv.WF (subIntvBetaMap B w) where
  wf I hI := subIntvBetaMap_wf B w hI
  inj I J _ _ heq := by unfold subIntvBetaMap bwdIntv at heq; exact mapIntv_inj w.inv (shiftUpIntv_inj (mapIntv_inj B heq))
  disj I J _ _ := by unfold subIntvBetaMap bwdIntv; rw [mapIntv_disjoint_iff B, shiftUpIntv_disjoint_iff, mapIntv_disjoint_iff w.inv]
theorem intvMapGood_conjBetaMap (p B w : PosHomeo) : IntvMapGood FanIntv.WF (conjBetaMap p B w) where
  wf I hI := conjBetaMap_wf p B w hI
  inj I J _ _ heq := by unfold conjBetaMap subIntvBetaMap bwdIntv at heq; exact mapIntv_inj p.inv (mapIntv_inj w.inv (shiftUpIntv_inj (mapIntv_inj B (mapIntv_inj p heq))))
  disj I J _ _ := by
    unfold conjBetaMap subIntvBetaMap bwdIntv; rw [mapIntv_disjoint_iff p, mapIntv_disjoint_iff B, shiftUpIntv_disjoint_iff,
        mapIntv_disjoint_iff w.inv, mapIntv_disjoint_iff p.inv]
theorem intvMapGood_liftIntvMap {k : Nat} {F : FanIntv → FanIntv} (hG : IntvMapGood (SplitIntvLevels k) F) : IntvMapGood (SplitIntvLevels (k + 1)) (liftIntvMap F) where
  wf I hI := by
    rcases hI.2 with h1 | ⟨hge, hspU⟩
    · rw [liftIntvMap_of_hiLeOne F h1]; exact hI.1
    · rw [liftIntvMap_of_geOne F hI.1 hge]; exact shiftUpIntv_wf (hG.wf _ hspU)
  inj I J hI hJ heq := by
    rcases hI.2 with hI1 | ⟨hIge, hIspU⟩ <;> rcases hJ.2 with hJ1 | ⟨hJge, hJspU⟩
    · rwa [liftIntvMap_of_hiLeOne F hI1, liftIntvMap_of_hiLeOne F hJ1] at heq
    · rw [liftIntvMap_of_hiLeOne F hI1, liftIntvMap_of_geOne F hJ.1 hJge] at heq; exact False.elim (intv_hiLeOne_not_geOne hI.1 hI1 (heq ▸ shiftUpIntv_geOne _))
    · rw [liftIntvMap_of_geOne F hI.1 hIge, liftIntvMap_of_hiLeOne F hJ1] at heq; exact False.elim (intv_hiLeOne_not_geOne hJ.1 hJ1 (heq.symm ▸ shiftUpIntv_geOne _))
    · rw [liftIntvMap_of_geOne F hI.1 hIge, liftIntvMap_of_geOne F hJ.1 hJge] at heq
      have hsh := congrArg shiftUpIntv (hG.inj _ _ hIspU hJspU (shiftUpIntv_inj heq)); rwa [shiftUpIntv_unshiftIntv hI.1 hIge, shiftUpIntv_unshiftIntv hJ.1 hJge] at hsh
  disj I J hI hJ := by
    rcases hI.2 with hI1 | ⟨hIge, hIspU⟩ <;> rcases hJ.2 with hJ1 | ⟨hJge, hJspU⟩
    · rw [liftIntvMap_of_hiLeOne F hI1, liftIntvMap_of_hiLeOne F hJ1]
    · rw [liftIntvMap_of_hiLeOne F hI1, liftIntvMap_of_geOne F hJ.1 hJge]; exact ⟨fun _ => intvDisjoint_of_hiLeOne_geOne hI1 hJge,
             fun _ => intvDisjoint_of_hiLeOne_geOne hI1 (shiftUpIntv_geOne _)⟩
    · rw [liftIntvMap_of_geOne F hI.1 hIge, liftIntvMap_of_hiLeOne F hJ1]; exact ⟨fun _ => intvDisjoint_symm (intvDisjoint_of_hiLeOne_geOne hJ1 hIge),
             fun _ => intvDisjoint_symm (intvDisjoint_of_hiLeOne_geOne hJ1 (shiftUpIntv_geOne _))⟩
    · rw [liftIntvMap_of_geOne F hI.1 hIge, liftIntvMap_of_geOne F hJ.1 hJge,
          shiftUpIntv_disjoint_iff, hG.disj _ _ hIspU hJspU, unshiftIntv_disjoint_iff hI.1 hIge hJ.1 hJge]
theorem intvMapGood_liftIntvMapIter_base (d : Nat) {F : FanIntv → FanIntv} (hF : IntvMapGood FanIntv.WF F) : IntvMapGood (SplitIntvLevels d) (liftIntvMapIter d F) := by
  induction d with
  | zero => exact hF | succ k ih => exact intvMapGood_liftIntvMap ih
theorem intvMapGood_liftIntvMapIter (d : Nat) (p B w : PosHomeo) : IntvMapGood (SplitIntvLevels d) (liftIntvMapIter d (conjBetaMap p B w)) := intvMapGood_liftIntvMapIter_base d (intvMapGood_conjBetaMap p B w)

/-! ### Part 1.4: Provenance-Paired `FanTok = ⟨fanIntv, eff⟩`, `TokDisj`,
                  `TokCtx`/`PopTokCtx`, & Cartier-Foata Trace-Monoid `TokSwapEquiv` -/
theorem unshiftIntv_wf {I : FanIntv} (hwf : I.WF) (hge : IntvGeOne I) : (unshiftIntv I).WF := by
  rcases hge with ⟨b, hlo, h1b⟩; have h1hi : PosRat.one < I.hi := PosRat.lt_of_le_of_lt h1b (hwf b hlo); intro b' hlo'; unfold unshiftIntv at hlo' ⊢; dsimp only at hlo' ⊢; rw [hlo] at hlo'; dsimp only at hlo'
  rcases Decidable.em (b ≤ PosRat.one) with hb1 | hb1
  · rw [if_pos hb1] at hlo'; cases hlo'
  · rw [if_neg hb1] at hlo'; injection hlo' with heq; subst heq
    have h1b' : PosRat.one < b := PosRat.lt_iff_not_le.mpr hb1; rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1b', PosRat.addNat_one_subOne h1hi]; exact hwf b hlo
structure FanTok where
  fan : FanIntv
  eff : FanIntv
  deriving DecidableEq
def FanTok.unit : FanTok := ⟨FanIntv.unit, FanIntv.unit⟩
def FanTok.WF (t : FanTok) : Prop := t.fan.WF ∧ t.eff.WF
theorem FanTok.unit_wf : FanTok.unit.WF := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
def TokDisj (a b : FanTok) : Prop := IntvDisjoint a.fan b.fan ∧ IntvDisjoint a.eff b.eff
def TokHiLeOne (t : FanTok) : Prop := IntvHiLeOne t.fan ∧ IntvHiLeOne t.eff
def TokGeOne (t : FanTok) : Prop := IntvGeOne t.fan ∧ IntvGeOne t.eff
def isTokHiLeOneBool (t : FanTok) : Bool := isHiLeOneBool t.fan && isHiLeOneBool t.eff
def isTokGeOneBool (t : FanTok) : Bool := isGeOneBool t.fan && isGeOneBool t.eff
theorem isTokHiLeOneBool_iff (t : FanTok) : isTokHiLeOneBool t = true ↔ TokHiLeOne t := by unfold isTokHiLeOneBool TokHiLeOne; rw [Bool.and_eq_true, isHiLeOneBool_iff, isHiLeOneBool_iff]
theorem isTokGeOneBool_iff (t : FanTok) : isTokGeOneBool t = true ↔ TokGeOne t := by unfold isTokGeOneBool TokGeOne; rw [Bool.and_eq_true, isGeOneBool_iff, isGeOneBool_iff]
theorem tok_hiLeOne_not_geOne {t : FanTok} (hwf : t.WF) (hhi : TokHiLeOne t) : ¬ TokGeOne t := fun hge => intv_hiLeOne_not_geOne hwf.2 hhi.2 hge.2
theorem tokDisj_symm {a b : FanTok} (h : TokDisj a b) : TokDisj b a := ⟨intvDisjoint_symm h.1, intvDisjoint_symm h.2⟩
theorem tokDisj_irrefl {t : FanTok} (hwf : t.WF) : ¬ TokDisj t t := fun h => intvDisjoint_irrefl hwf.2 h.2
theorem tokDisj_ne {a b : FanTok} (hwf : a.WF) (h : TokDisj a b) : a ≠ b := fun heq => tokDisj_irrefl hwf (heq ▸ h)
theorem tokDisj_of_hiLeOne_geOne {a b : FanTok} (ha : TokHiLeOne a) (hb : TokGeOne b) : TokDisj a b := ⟨intvDisjoint_of_hiLeOne_geOne ha.1 hb.1, intvDisjoint_of_hiLeOne_geOne ha.2 hb.2⟩
def mapTok (w : PosHomeo) (t : FanTok) : FanTok := ⟨mapIntv w t.fan, mapIntv w t.eff⟩
def bwdTok (w : PosHomeo) (t : FanTok) : FanTok := mapTok w.inv t
def shiftUpTok (t : FanTok) : FanTok := ⟨shiftUpIntv t.fan, shiftUpIntv t.eff⟩
def unshiftTok (t : FanTok) : FanTok := ⟨unshiftIntv t.fan, unshiftIntv t.eff⟩
def shiftUpTokIter : Nat → FanTok → FanTok
  | 0, t => t | k + 1, t => shiftUpTok (shiftUpTokIter k t)
theorem mapTok_id (t : FanTok) : mapTok PosHomeo.id t = t := by cases t with | mk f e => simp [mapTok, mapIntv_id]
theorem mapTok_comp (u v : PosHomeo) (t : FanTok) : mapTok (PosHomeo.comp u v) t = mapTok v (mapTok u t) := by cases t with | mk f e => simp [mapTok, mapIntv_comp]
theorem mapTok_bwdTok (w : PosHomeo) (t : FanTok) : mapTok w (bwdTok w t) = t := by
  cases t with | mk f e => simp [mapTok, bwdTok, show mapIntv w (mapIntv w.inv f) = f from mapIntv_bwdIntv w f, show mapIntv w (mapIntv w.inv e) = e from mapIntv_bwdIntv w e]
theorem bwdTok_mapTok (w : PosHomeo) (t : FanTok) : bwdTok w (mapTok w t) = t := by
  cases t with | mk f e => simp [mapTok, bwdTok, show mapIntv w.inv (mapIntv w f) = f from bwdIntv_mapIntv w f, show mapIntv w.inv (mapIntv w e) = e from bwdIntv_mapIntv w e]
theorem mapTok_inj (w : PosHomeo) {a b : FanTok} (h : mapTok w a = mapTok w b) : a = b := by have := congrArg (bwdTok w) h; rwa [bwdTok_mapTok, bwdTok_mapTok] at this
theorem mapTok_wf (w : PosHomeo) {t : FanTok} (hwf : t.WF) : (mapTok w t).WF := ⟨mapIntv_wf w hwf.1, mapIntv_wf w hwf.2⟩
theorem mapTok_disj_iff (w : PosHomeo) (a b : FanTok) : TokDisj (mapTok w a) (mapTok w b) ↔ TokDisj a b := by unfold TokDisj mapTok; dsimp only; rw [mapIntv_disjoint_iff, mapIntv_disjoint_iff]
theorem mapTok_of_homeoEq {u v : PosHomeo} (heq : HomeoEq u v) (t : FanTok) : mapTok u t = mapTok v t := by cases t with | mk f e => simp [mapTok, mapIntv_of_homeoEq heq]
theorem shiftUpTok_wf {t : FanTok} (hwf : t.WF) : (shiftUpTok t).WF := ⟨shiftUpIntv_wf hwf.1, shiftUpIntv_wf hwf.2⟩
theorem shiftUpTok_geOne (t : FanTok) : TokGeOne (shiftUpTok t) := ⟨shiftUpIntv_geOne t.fan, shiftUpIntv_geOne t.eff⟩
theorem shiftUpTok_inj {a b : FanTok} (h : shiftUpTok a = shiftUpTok b) : a = b := by
  cases a with | mk fa ea => cases b with | mk fb eb => unfold shiftUpTok at h; injection h with hf he; dsimp only at hf he; rw [shiftUpIntv_inj hf, shiftUpIntv_inj he]
theorem shiftUpTok_disj_iff (a b : FanTok) : TokDisj (shiftUpTok a) (shiftUpTok b) ↔ TokDisj a b := by unfold TokDisj shiftUpTok; dsimp only; rw [shiftUpIntv_disjoint_iff, shiftUpIntv_disjoint_iff]
theorem unshiftTok_shiftUpTok (t : FanTok) : unshiftTok (shiftUpTok t) = t := by cases t; simp [unshiftTok, shiftUpTok, unshiftIntv_shiftUpIntv]
theorem shiftUpTok_unshiftTok {t : FanTok} (hwf : t.WF) (hge : TokGeOne t) : shiftUpTok (unshiftTok t) = t := by cases t; simp [unshiftTok, shiftUpTok, shiftUpIntv_unshiftIntv hwf.1 hge.1, shiftUpIntv_unshiftIntv hwf.2 hge.2]
structure TokMapGood (P : FanTok → Prop) (F : FanTok → FanTok) : Prop where
  wf   : ∀ t, P t → (F t).WF
  inj  : ∀ a b, P a → P b → F a = F b → a = b
  disj : ∀ a b, P a → P b → (TokDisj (F a) (F b) ↔ TokDisj a b)
def outTokMap (F : FanIntv → FanIntv) (t : FanTok) : FanTok := ⟨t.fan, F t.eff⟩
theorem tokMapGood_outTokMap {P : FanIntv → Prop} {F : FanIntv → FanIntv} (hG : IntvMapGood P F) : TokMapGood (fun t => t.fan.WF ∧ P t.eff) (outTokMap F) where
  wf t h := ⟨h.1, hG.wf t.eff h.2⟩
  inj a b ha hb heq := by cases a with | mk fa ea => cases b with | mk fb eb => unfold outTokMap at heq; injection heq with hf he; dsimp only at hf he; have he' : ea = eb := hG.inj ea eb ha.2 hb.2 he; rw [hf, he']
  disj a b ha hb := by unfold TokDisj outTokMap; dsimp only; rw [hG.disj a.eff b.eff ha.2 hb.2]
def lamTokBase (B w : PosHomeo) (t : FanTok) : FanTok := ⟨bwdIntv B (mapIntv w (unshiftIntv t.fan)), t.eff⟩
theorem tokMapGood_lamTokBase (B w : PosHomeo) : TokMapGood (fun t => t.WF ∧ IntvGeOne t.fan) (lamTokBase B w) where
  wf t h := ⟨mapIntv_wf B.inv (mapIntv_wf w (unshiftIntv_wf h.1.1 h.2)), h.1.2⟩
  inj a b ha hb heq := by
    cases a with | mk fa ea => cases b with | mk fb eb =>
      unfold lamTokBase at heq; injection heq with hf he; dsimp only at hf he; have hu : unshiftIntv fa = unshiftIntv fb := mapIntv_inj w (mapIntv_inj B.inv hf); have hf' := congrArg shiftUpIntv hu
      rw [shiftUpIntv_unshiftIntv ha.1.1 ha.2, shiftUpIntv_unshiftIntv hb.1.1 hb.2] at hf'; dsimp only at hf'; rw [hf', he]
  disj a b ha hb := by unfold TokDisj lamTokBase bwdIntv; dsimp only; rw [mapIntv_disjoint_iff B.inv, mapIntv_disjoint_iff w, unshiftIntv_disjoint_iff ha.1.1 ha.2 hb.1.1 hb.2]
theorem mapTok_B_lamTokBase_shiftUp (B w : PosHomeo) (t : FanTok) : mapTok B (lamTokBase B w (shiftUpTok t)) = outTokMap (subIntvBetaMap B w) (mapTok w t) := by
  cases t with | mk f e => unfold mapTok lamTokBase shiftUpTok outTokMap subIntvBetaMap; dsimp only; rw [unshiftIntv_shiftUpIntv, mapIntv_bwdIntv, bwdIntv_mapIntv]
theorem outTokMap_liftIntvMap_shiftUpTok (F : FanIntv → FanIntv) (t : FanTok) : outTokMap (liftIntvMap F) (shiftUpTok t) = shiftUpTok (outTokMap F t) := by cases t; unfold outTokMap shiftUpTok; dsimp only; rw [liftIntvMap_shiftUpIntv]
theorem outTokMap_liftIntvMap_of_hiLeOne (F : FanIntv → FanIntv) {t : FanTok} (h : IntvHiLeOne t.eff) : outTokMap (liftIntvMap F) t = t := by cases t; unfold outTokMap; dsimp only; rw [liftIntvMap_of_hiLeOne F h]
theorem outTokMap_liftIntvMap_of_geOne (F : FanIntv → FanIntv) {t : FanTok} (hwf : t.eff.WF) (hge : IntvGeOne t.eff) : outTokMap (liftIntvMap F) t = ⟨t.fan, shiftUpIntv (F (unshiftIntv t.eff))⟩ := by
  cases t; unfold outTokMap; dsimp only; rw [liftIntvMap_of_geOne F hwf hge]

/-! ============================================================================
    SECTION 2: Concrete Operational S8S10 `OpNet`, Global Wire Polarity,
               `ExactPortSlackCert`, `Ctx`/`PopCtx`/`SplitAt` Algebra, &
               `UnifiedSubIntvSlackCtxCert` + `PNEffAligned` + `GlobalDl0WireScreened`
    ============================================================================ -/
inductive UTLC where
  | var (idx : Nat)
  | lam (body : UTLC)
  | app (fn arg : UTLC)
  deriving DecidableEq, Repr
def UTLC.ClosedAt (k : Nat) : UTLC → Prop
  | .var i => i < k | .lam b => b.ClosedAt (k + 1) | .app f a => f.ClosedAt k ∧ a.ClosedAt k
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
def isPosPort (tg : NodeTag) (sl : PortSlot) : Bool :=
  match tg, sl with
  | .posTag .lam, .p0    => true | .posTag .lam, .p1    => true | .posTag .lam, .p2    => false | .posTag .dupPos, .p0 => true | .posTag .dupPos, _   => false
  | .posTag .eraPos, .p0 => true | .posTag .eraPos, _   => false | .posTag _, .p0       => true | .posTag _, _         => false | .negTag .app, .p2    => true
  | .negTag .app, _      => false | .negTag .dupNeg, .p0 => false | .negTag .dupNeg, _   => true | .negTag .eraNeg, _   => false | .negTag _, _         => false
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
theorem OpNode.fanIntv_wf (nd : OpNode) : nd.fanIntv.WF := fun _ hb => barrierPt_lt_fanPt nd.fanWire nd.dl hb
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
def pnQueryWire (u v : OpNode) (em : OpWire) : PosHomeo := PosHomeo.comp (PosHomeo.comp u.fanWire em.weight) v.fanWire.inv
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
def wireVarUsesOp (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : OpCompileState) : OpCompileState :=
  match uses with
  | [] =>
    let (st1, eid) := st.addNode (.negTag .eraNeg) 0
    st1.addWire srcEp (.node eid .p0) PosHomeo.id
  | [(ep, k)] => st.addWire srcEp ep (iterateHomeo genx k)
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin; let (st1, dupId) := st.addNode (.negTag .dupNeg) orig; let st2 := st1.addWire srcEp (.node dupId .p0) PosHomeo.id; let st3 := st2.addWire (.node dupId .p1) ep1 (iterateHomeo genx k1)
    wireVarUsesOp (.node dupId .p2) rest st3
def compileOpRec (t : UTLC) (st : OpCompileState) : OpPlug × List (Nat × PortEndpoint × Nat) × OpCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0; let (bodyPlug, bodyEnv, st2) := compileOpRec body st1; let (envWithBody, st3) := match bodyPlug with
      | .port ep => (bodyEnv, st2.addWire ep (.node lid .p2) PosHomeo.id) | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none); let freeEnv := envWithBody.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    let st4 := wireVarUsesOp (.node lid .p1) boundUses st3
    (.port (.node lid .p0), freeEnv, st4)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0; let (fnPlug, fnEnv, st2) := compileOpRec fn st1; let (argPlug, argEnv, st3) := compileOpRec arg st2; let (env1, st4) := match fnPlug with
      | .port ep => (fnEnv, st3.addWire ep (.node aid .p0) PosHomeo.id) | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with
      | .port ep => (argEnv, st4.addWire ep (.node aid .p1) PosHomeo.id) | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2), env1 ++ env2, st5)
def translateOpNet (ct : ClosedTerm) : OpNet :=
  let st0 : OpCompileState := ⟨[], [], 0, 1⟩; let res := compileOpRec ct.term st0; let stFinal := match res.1 with
    | .port ep => res.2.2.addWire ep .root PosHomeo.id | .var _ => res.2.2
  ⟨stFinal.nodes, stFinal.wires, stFinal.nextId, stFinal.nextOrigin, 0⟩
inductive PNKind where | ann | comm deriving DecidableEq, Repr
def removeOpNodes (uid vid : Nat) (ns : List OpNode) : List OpNode := ns.filter fun nd => nd.id != uid && nd.id != vid
def removeMainOpWire (uid vid : Nat) (ws : List OpWire) : List OpWire := ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)
def remapOpWires (f : PortEndpoint → PortEndpoint) (ws : List OpWire) : List OpWire := ws.map fun e => ⟨f e.src, f e.dst, e.weight⟩
def detachAux4 (uid vid : Nat) (ep : PortEndpoint) : PortEndpoint :=
  if ep == .node uid .p1 then .sock 0
  else if ep == .node uid .p2 then .sock 1
  else if ep == .node vid .p1 then .sock 2
  else if ep == .node vid .p2 then .sock 3
  else ep
def contractOneSocketOp (sid : Nat) (ws : List OpWire) : List OpWire :=
  let s := PortEndpoint.sock sid; let inc := ws.find? fun e => e.dst == s; let out := ws.find? fun e => e.src == s
  let rest := ws.filter fun e => e.src != s && e.dst != s
  match inc, out with
  | some e1, some e2 =>
    if e1.src == s || e2.dst == s then rest
    else ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ :: rest
  | _, _ => rest
def contractSockets4Op (ws : List OpWire) : List OpWire := contractOneSocketOp 3 (contractOneSocketOp 2 (contractOneSocketOp 1 (contractOneSocketOp 0 ws)))
def stepOpStage1 (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) : OpNet × Option PNKind :=
  match findOpNode net.nodes uid, findOpNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeOpNodes uid vid net.nodes; let baseWires := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires); let w := em.weight
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg => (⟨baseNodes, baseWires, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .app =>
      let e1 := net.nextId; let e2 := net.nextId + 1; let ns := ⟨e1, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ ::
                ⟨e2, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: baseNodes
      let ws := ⟨.sock 2, .node e1 .p0, PosHomeo.id⟩ :: ⟨.node e2 .p0, .sock 3, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .eraPos, .negTag .dupNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1; let ns := ⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ ::
                ⟨e2, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node e2 .p0, .sock 3, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1; let ns := ⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ ::
                ⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: baseNodes
      let ws := ⟨.node e1 .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .eraNeg =>
      let e1 := net.nextId; let e2 := net.nextId + 1; let ns := ⟨e1, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ ::
                ⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: baseNodes
      let ws := ⟨.sock 0, .node e1 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .app =>
      let B := bridgeOf net.eventClock w; let ws := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires
      (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .dupPos, .negTag .dupNeg =>
      if w.fwd u.fanPt = v.fanPt then
        let ws := ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires
        (⟨baseNodes, ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .ann)
      else
        let wN := PosHomeo.comp v.fanWire w.inv; let wP := PosHomeo.comp u.fanWire w; let tN := FanStep.dupCommN w :: v.tower
        let tP := FanStep.dupCommP w :: u.tower; let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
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
      let wNew := PosHomeo.comp u.fanWire w; let tNew := FanStep.dupCommP w :: u.tower; let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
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
      let wNew := dupLamFan v.fanWire w; let tNew := FanStep.dupLam w :: v.tower; let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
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
  wireLt : ∀ e ∈ net.wires,
    (∀ id sl, e.src = .node id sl → id < net.nextId) ∧
    (∀ id sl, e.dst = .node id sl → id < net.nextId)
def FanTowerConsistent (net : OpNet) : Prop := ∀ nd ∈ net.nodes, isFanTag nd.tag → ∀ t : PosRat, nd.fanWire.fwd t = (evalFanTower (iterateHomeo genx nd.baseJ) nd.tower).fwd t
def PosFanHasDupLam (net : OpNet) : Prop := ∀ nd ∈ net.nodes, nd.tag = .posTag .dupPos → 1 ≤ nd.dl
def FanIntervalDisjoint (u v : OpNode) (em : OpWire) : Prop :=
  em.weight.fwd u.fanPt = v.fanPt ∨
  (∃ bv : PosRat, v.betaPt = some bv ∧ em.weight.fwd u.fanPt ≤ bv) ∨
  (∃ bu : PosRat, u.betaPt = some bu ∧ v.fanPt ≤ em.weight.fwd bu)
def PortBipartite (net : OpNet) : Prop :=
  ∃ pol : PortEndpoint → Bool,
    pol .root = false ∧
    (∀ nd ∈ net.nodes, ∀ sl, pol (.node nd.id sl) = isPosPort nd.tag sl) ∧
    (∀ e ∈ net.wires, pol e.src = true ∧ pol e.dst = false)
def NonSockPol (pol : PortEndpoint → Bool) (a b : PortEndpoint) (_w : PosHomeo) : Prop :=
  ((∀ k, a ≠ .sock k) → pol a = true) ∧
  ((∀ k, b ≠ .sock k) → pol b = false)
def IsNonBetaStep (net : OpNet) (uid vid : Nat) : Prop := ∀ u v : OpNode, findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v → ¬ (u.tag = .posTag .lam ∧ v.tag = .negTag .app)
private theorem mem_of_find?_eq_some {α : Type} {l : List α} {p : α → Bool} {a : α} (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
    simp only [List.find?] at h; cases hpx : p x with
    | true => rw [hpx] at h; cases h; exact ⟨List.mem_cons_self .., hpx⟩
    | false => rw [hpx] at h; obtain ⟨hm, hp⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, hp⟩
private theorem mem_cons4 {α : Type} {a b c d x : α} {xs : List α} (h : x ∈ a :: b :: c :: d :: xs) : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x ∈ xs := by simp only [List.mem_cons] at h; exact h
private theorem forall_cons4 {α : Type} {P : α → Prop} {a b c d : α} {xs : List α} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (hxs : ∀ x ∈ xs, P x) : ∀ x ∈ a :: b :: c :: d :: xs, P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | h1
  · exact ha
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact hb
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact hc
      · rcases List.mem_cons.mp h3 with rfl | h4; exact hd; exact hxs x h4
private theorem forall_cons8 {α : Type} {P : α → Prop} {a1 a2 a3 a4 a5 a6 a7 a8 : α} {xs : List α} (h1 : P a1) (h2 : P a2) (h3 : P a3) (h4 : P a4) (h5 : P a5) (h6 : P a6) (h7 : P a7) (h8 : P a8) (hxs : ∀ x ∈ xs, P x) :
    ∀ x ∈ a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: xs, P x :=
  forall_cons4 h1 h2 h3 h4 (forall_cons4 h5 h6 h7 h8 hxs)
theorem contractOneSocketOp_rel (sid : Nat) (ws : List OpWire) (R : PortEndpoint → PortEndpoint → PosHomeo → Prop)
    (htrans : ∀ a c w1 w2, R a (.sock sid) w1 → R (.sock sid) c w2 → R a c (PosHomeo.comp w1 w2)) (hws : ∀ e ∈ ws, R e.src e.dst e.weight) :
    ∀ e ∈ contractOneSocketOp sid ws, R e.src e.dst e.weight := by
  unfold contractOneSocketOp; dsimp only; cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none => intro e he; exact hws e (List.mem_filter.mp he).1
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none => intro e he; exact hws e (List.mem_filter.mp he).1
    | some e2 =>
      dsimp only; rcases Decidable.em ((e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true) with hloop | hloop
      · rw [if_pos hloop]; intro e he; exact hws e (List.mem_filter.mp he).1
      · rw [if_neg hloop]; intro e he; rcases List.mem_cons.mp he with rfl | hrest
        · obtain ⟨h1m, h1b⟩ := mem_of_find?_eq_some hinc; obtain ⟨h2m, h2b⟩ := mem_of_find?_eq_some hout; exact htrans e1.src e2.dst e1.weight e2.weight
            ((beq_iff_eq.mp h1b) ▸ hws e1 h1m) ((beq_iff_eq.mp h2b) ▸ hws e2 h2m)
        · exact hws e (List.mem_filter.mp hrest).1
theorem contractSockets4Op_rel (ws : List OpWire) (R : PortEndpoint → PortEndpoint → PosHomeo → Prop)
    (htrans : ∀ s a c w1 w2, R a (.sock s) w1 → R (.sock s) c w2 → R a c (PosHomeo.comp w1 w2)) (hws : ∀ e ∈ ws, R e.src e.dst e.weight) :
    ∀ e ∈ contractSockets4Op ws, R e.src e.dst e.weight :=
  contractOneSocketOp_rel 3 _ R (htrans 3)
    (contractOneSocketOp_rel 2 _ R (htrans 2)
      (contractOneSocketOp_rel 1 _ R (htrans 1)
        (contractOneSocketOp_rel 0 _ R (htrans 0) hws)))
private theorem contractOneSocketOp_no_sid (sid : Nat) (ws : List OpWire) : ∀ e ∈ contractOneSocketOp sid ws, e.src ≠ .sock sid ∧ e.dst ≠ .sock sid := by
  unfold contractOneSocketOp; dsimp only; cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none => intro e he; have hf := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none => intro e he; have hf := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    | some e2 =>
      dsimp only; rcases Decidable.em ((e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true) with hloop | hloop
      · rw [if_pos hloop]; intro e he; have hf := (List.mem_filter.mp he).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      · rw [if_neg hloop]; intro e he; rcases List.mem_cons.mp he with rfl | hrest
        · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hloop; exact hloop
        · have hf := (List.mem_filter.mp hrest).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
private theorem contractSockets4Op_noSock (ws : List OpWire) (hge4 : ∀ e ∈ ws, ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) : ∀ e ∈ contractSockets4Op ws, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k := by
  intro e he k; have hkeep : ∀ (s : Nat) (ws' : List OpWire) (P : PortEndpoint → Prop),
      (∀ w ∈ ws', P w.src ∧ P w.dst) → ∀ w ∈ contractOneSocketOp s ws', P w.src ∧ P w.dst :=
    fun s ws' P h => contractOneSocketOp_rel s ws' (fun a b _ => P a ∧ P b) (fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) h
  rcases Decidable.em (k = 3) with h3 | h3
  · subst h3; exact contractOneSocketOp_no_sid 3 _ e he
  · rcases Decidable.em (k = 2) with h2 | h2
    · subst h2; exact hkeep 3 _ (· ≠ .sock 2) (contractOneSocketOp_no_sid 2 _) e he
    · rcases Decidable.em (k = 1) with h1 | h1
      · subst h1; exact hkeep 3 _ (· ≠ .sock 1) (hkeep 2 _ (· ≠ .sock 1) (contractOneSocketOp_no_sid 1 _)) e he
      · rcases Decidable.em (k = 0) with h0 | h0
        · subst h0; exact hkeep 3 _ (· ≠ .sock 0) (hkeep 2 _ (· ≠ .sock 0) (hkeep 1 _ (· ≠ .sock 0) (contractOneSocketOp_no_sid 0 _))) e he
        · exact contractSockets4Op_rel ws (fun a b _ => a ≠ .sock k ∧ b ≠ .sock k)
            (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) (fun w hw => hge4 w hw k (by omega)) e he
private theorem contractSockets4Op_wireLt (ws : List OpWire) (bound : Nat) (hws : ∀ e ∈ ws, (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound)) :
    ∀ e ∈ contractSockets4Op ws, (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound) :=
  contractSockets4Op_rel ws
    (fun a b _ => (∀ id sl, a = .node id sl → id < bound) ∧ (∀ id sl, b = .node id sl → id < bound))
    (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) hws
private theorem contractSockets4Op_polWire (ws : List OpWire) (pol : PortEndpoint → Bool) (hnoSock : ∀ e ∈ contractSockets4Op ws, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k) (hws : ∀ e ∈ ws, NonSockPol pol e.src e.dst e.weight) :
    ∀ e ∈ contractSockets4Op ws, pol e.src = true ∧ pol e.dst = false := by
  have hrel := contractSockets4Op_rel ws (NonSockPol pol) (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) hws; intro e he; exact ⟨(hrel e he).1 (fun k => (hnoSock e he k).1), (hrel e he).2 (fun k => (hnoSock e he k).2)⟩
/-! ### Part 2.0: `ExactPortSlackCert` -/
def portFloor (slack : PortEndpoint → Nat) (ep : PortEndpoint) : PosRat := PosRat.addNat (slack ep) PosRat.one
theorem one_le_portFloor (slack : PortEndpoint → Nat) (ep : PortEndpoint) : PosRat.one ≤ portFloor slack ep := PosRat.le_addNat (slack ep) PosRat.one
theorem portFloor_succ_eq (k : Nat) : PosRat.addNat (k + 1) PosRat.one = PosRat.addNat 1 (PosRat.addNat k PosRat.one) := by rw [PosRat.addNat_add, show k + 1 = 1 + k by omega]
structure ExactPortSlackCert (net : OpNet) where
  slack     : PortEndpoint → Nat
  wireSlack : ∀ e ∈ net.wires, e.weight.fwd (portFloor slack e.src) = portFloor slack e.dst
  fanSlack  : ∀ nd ∈ net.nodes, isFanTag nd.tag → slack (.node nd.id .p1) = slack (.node nd.id .p0) ∧ slack (.node nd.id .p2) = slack (.node nd.id .p0)
  appSlack  : ∀ nd ∈ net.nodes, nd.tag = .negTag .app → slack (.node nd.id .p1) = slack (.node nd.id .p0) ∧ slack (.node nd.id .p2) = slack (.node nd.id .p0)
  lamSlack  : ∀ nd ∈ net.nodes, nd.tag = .posTag .lam → slack (.node nd.id .p1) = slack (.node nd.id .p0) + 1 ∧ slack (.node nd.id .p2) = slack (.node nd.id .p0) + 1
theorem exactPortSlack_wire_ge_one {net : OpNet} (S : ExactPortSlackCert net) {e : OpWire} (he : e ∈ net.wires) : PosRat.one ≤ e.weight.fwd (portFloor S.slack e.src) := by rw [S.wireSlack e he]; exact one_le_portFloor S.slack e.dst

/-! ### Part 2.1: `TokCtx`, `PopTokCtx`, `TokSwapEquiv` (Cartier-Foata Trace-Monoid Cancellation),
                  `UnifiedTokSubIntvSlackCtxCert`, `PNEffAligned`, & `GlobalDl0WireScreened` -/
abbrev TokCtx := List (FanTok × Bool)
abbrev TokOracle := FanTok → Nat → Bool
def AllTokWF (c : TokCtx) : Prop := ∀ p ∈ c, p.1.WF
def AllTokHiLeOne (c : TokCtx) : Prop := ∀ p ∈ c, TokHiLeOne p.1
def AllTokGeOne (c : TokCtx) : Prop := ∀ p ∈ c, TokGeOne p.1
def SplitTokWF (c : TokCtx) : Prop := ∀ p ∈ c, p.1.WF ∧ (TokHiLeOne p.1 ∨ TokGeOne p.1)
def AllEffSplitLevels (d : Nat) (c : TokCtx) : Prop := ∀ p ∈ c, SplitIntvLevels d p.1.eff
def lowTokPart (c : TokCtx) : TokCtx := c.filter (fun p => isTokHiLeOneBool p.1)
def highTokPart (c : TokCtx) : TokCtx := c.filter (fun p => isTokGeOneBool p.1)
def mapTokCtx (w : PosHomeo) (c : TokCtx) : TokCtx := c.map (fun p => (mapTok w p.1, p.2))
def shiftUpTokCtx (c : TokCtx) : TokCtx := c.map (fun p => (shiftUpTok p.1, p.2))
def shiftUpTokCtxIter : Nat → TokCtx → TokCtx
  | 0, c => c | k + 1, c => shiftUpTokCtx (shiftUpTokCtxIter k c)
def mapTokCtxFn (F : FanTok → FanTok) (c : TokCtx) : TokCtx := c.map (fun p => (F p.1, p.2))
def tailTokOracle (t : FanTok) (σ : TokOracle) : TokOracle := fun u k => if u = t then σ u (k + 1) else σ u k
def mapTokOracle (w : PosHomeo) (σ : TokOracle) : TokOracle := fun u k => σ (mapTok w u) k
def shiftUpTokOracle (σ : TokOracle) : TokOracle := fun u k => σ (shiftUpTok u) k
def shiftUpTokOracleIter : Nat → TokOracle → TokOracle
  | 0, σ => σ | k + 1, σ => shiftUpTokOracle (shiftUpTokOracleIter k σ)
def pullTokOracle (F : FanTok → FanTok) (σ : TokOracle) : TokOracle := fun u k => σ (F u) k
def shiftTokOracle (t : FanTok) (b : Bool) (σ : TokOracle) : TokOracle := fun u k => if u = t then (match k with | 0 => b | k' + 1 => σ u k') else σ u k
def TokConsistentWith : TokOracle → TokCtx → Prop
  | _, [] => True | σ, (t, b) :: rest => b = σ t 0 ∧ TokConsistentWith (tailTokOracle t σ) rest
inductive PopTokCtx (t : FanTok) (b : Bool) : TokCtx → TokCtx → Prop
  | here (rest : TokCtx) : PopTokCtx t b ((t, b) :: rest) rest
  | skip (u : FanTok) (b' : Bool) {c c' : TokCtx} :
      TokDisj t u → PopTokCtx t b c c' → PopTokCtx t b ((u, b') :: c) ((u, b') :: c')
def DisjTokSwapClosed (S : TokCtx → Prop) : Prop :=
  ∀ (a d : TokCtx) (t1 t2 : FanTok) (b1 b2 : Bool),
    TokDisj t1 t2 → S (a ++ (t1, b1) :: (t2, b2) :: d) → S (a ++ (t2, b2) :: (t1, b1) :: d)
def TokFanGate (ep0 ep1 ep2 : PortEndpoint) (t : FanTok) (Valid : PortEndpoint → TokCtx → Prop) : Prop := ∀ c : TokCtx, Valid ep0 c ↔ ∃ b : Bool, ∃ c' : TokCtx, PopTokCtx t b c c' ∧ Valid (if b then ep2 else ep1) c'
inductive TokSwapStep : TokCtx → TokCtx → Prop
  | mk (a d : TokCtx) (t1 t2 : FanTok) (b1 b2 : Bool) (hd : TokDisj t1 t2) :
      TokSwapStep (a ++ (t1, b1) :: (t2, b2) :: d) (a ++ (t2, b2) :: (t1, b1) :: d)
inductive TokSwapEquiv : TokCtx → TokCtx → Prop
  | refl (c : TokCtx) : TokSwapEquiv c c
  | step {c1 c2 c3 : TokCtx} : TokSwapStep c1 c2 → TokSwapEquiv c2 c3 → TokSwapEquiv c1 c3
theorem tokSwapStep_symm {c1 c2 : TokCtx} (h : TokSwapStep c1 c2) : TokSwapStep c2 c1 := by cases h with | mk a d t1 t2 b1 b2 hd => exact TokSwapStep.mk a d t2 t1 b2 b1 (tokDisj_symm hd)
theorem tokSwapEquiv_trans {c1 c2 c3 : TokCtx} (h1 : TokSwapEquiv c1 c2) (h2 : TokSwapEquiv c2 c3) : TokSwapEquiv c1 c3 := by
  induction h1 with
  | refl _ => exact h2 | step hs _ ih => exact TokSwapEquiv.step hs (ih h2)
theorem tokSwapEquiv_symm {c1 c2 : TokCtx} (h : TokSwapEquiv c1 c2) : TokSwapEquiv c2 c1 := by
  induction h with
  | refl c => exact TokSwapEquiv.refl c | step hs _ ih => exact tokSwapEquiv_trans ih (TokSwapEquiv.step (tokSwapStep_symm hs) (TokSwapEquiv.refl _))
theorem tokSwapEquiv_disjSwapClosed {S : TokCtx → Prop} (hS : DisjTokSwapClosed S) {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : S c1 ↔ S c2 := by
  have h1 : ∀ {x y}, TokSwapEquiv x y → S x → S y := by
    intro x y h; induction h with
    | refl _ => exact id
    | step hs _ ih =>
      intro hx; apply ih; cases hs with
      | mk a d t1 t2 b1 b2 hd => exact hS a d t1 t2 b1 b2 hd hx
  exact ⟨h1 heq, h1 (tokSwapEquiv_symm heq)⟩
theorem tokSwapStep_mem_iff {c1 c2 : TokCtx} (hs : TokSwapStep c1 c2) (p : FanTok × Bool) : p ∈ c1 ↔ p ∈ c2 := by
  cases hs with
  | mk a d t1 t2 b1 b2 _ =>
    simp only [List.mem_append, List.mem_cons]; constructor <;> intro h
    · rcases h with ha | rfl | rfl | hd
      · exact Or.inl ha
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hd))
    · rcases h with ha | rfl | rfl | hd
      · exact Or.inl ha
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr hd))
theorem tokSwapEquiv_mem_iff {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) (p : FanTok × Bool) : p ∈ c1 ↔ p ∈ c2 := by
  induction heq with
  | refl _ => exact Iff.rfl | step hs _ ih => exact (tokSwapStep_mem_iff hs p).trans ih
theorem tokSwapEquiv_allTokWF {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : AllTokWF c1 ↔ AllTokWF c2 := ⟨fun h p hp => h p ((tokSwapEquiv_mem_iff heq p).mpr hp), fun h p hp => h p ((tokSwapEquiv_mem_iff heq p).mp hp)⟩
theorem tokSwapEquiv_cons (p : FanTok × Bool) {c1 c2 : TokCtx} (h : TokSwapEquiv c1 c2) : TokSwapEquiv (p :: c1) (p :: c2) := by
  induction h with
  | refl _ => exact TokSwapEquiv.refl _
  | step hs _ ih =>
    cases hs with
    | mk a d t1 t2 b1 b2 hd => exact TokSwapEquiv.step (TokSwapStep.mk (p :: a) d t1 t2 b1 b2 hd) ih
theorem tokSwapEquiv_append_left (pre : TokCtx) {c1 c2 : TokCtx} (h : TokSwapEquiv c1 c2) : TokSwapEquiv (pre ++ c1) (pre ++ c2) := by induction pre with | nil => exact h | cons p r ih => exact tokSwapEquiv_cons p ih
theorem tokSwapEquiv_append_right {c1 c2 : TokCtx} (h : TokSwapEquiv c1 c2) (suf : TokCtx) : TokSwapEquiv (c1 ++ suf) (c2 ++ suf) := by
  induction h with
  | refl _ => exact TokSwapEquiv.refl _
  | step hs _ ih =>
    cases hs with
    | mk a d t1 t2 b1 b2 hd => simp only [List.append_assoc, List.cons_append] at ih ⊢; exact TokSwapEquiv.step (TokSwapStep.mk a (d ++ suf) t1 t2 b1 b2 hd) ih
theorem tokSwapEquiv_of_popTokCtx {t : FanTok} {b : Bool} {c c' : TokCtx} (hpop : PopTokCtx t b c c') : TokSwapEquiv c ((t, b) :: c') := by
  induction hpop with
  | here rest => exact TokSwapEquiv.refl _
  | skip u b' hd _ ih =>
    exact tokSwapEquiv_trans (tokSwapEquiv_cons (u, b') ih)
      (TokSwapEquiv.step (TokSwapStep.mk [] _ u t b' b (tokDisj_symm hd)) (TokSwapEquiv.refl _))
/-- **CARTIER-FOATA SINGLE-SWAP POP LEMMA (`tokSwapStep_popTokCtx`)**:
    Popping `(t, b)` commutes cleanly with any single `TokDisj`-adjacent swap! -/
private theorem popTokCtx_append_cases {t : FanTok} {b : Bool} (a rest : TokCtx) {r : TokCtx} (hpop : PopTokCtx t b (a ++ rest) r) : (∃ a', PopTokCtx t b a a' ∧ r = a' ++ rest) ∨
    ((∀ p ∈ a, TokDisj t p.1) ∧ ∃ rest', PopTokCtx t b rest rest' ∧ r = a ++ rest') := by
  induction a generalizing r with
  | nil => exact Or.inr ⟨(fun _ h => nomatch h), ⟨r, hpop, rfl⟩⟩
  | cons q qa ih =>
    rcases q with ⟨u, bu⟩; cases hpop with
    | here _ => exact Or.inl ⟨qa, PopTokCtx.here qa, rfl⟩
    | skip _ _ hd hpop' =>
      rcases ih hpop' with ⟨a', ha', rfl⟩ | ⟨hall, rest', hr', rfl⟩
      · exact Or.inl ⟨(u, bu) :: a', PopTokCtx.skip u bu hd ha', rfl⟩
      · have hall' : ∀ p ∈ (u, bu) :: qa, TokDisj t p.1 := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | h1; exact hd; exact hall p h1
        exact Or.inr ⟨hall', rest', hr', rfl⟩
private theorem popTokCtx_skip_list {t : FanTok} {b : Bool} {a rest rest' : TokCtx} (hall : ∀ p ∈ a, TokDisj t p.1) (hpop : PopTokCtx t b rest rest') : PopTokCtx t b (a ++ rest) (a ++ rest') := by
  induction a with
  | nil => exact hpop
  | cons q qa ih =>
    rcases q with ⟨u, bu⟩; exact PopTokCtx.skip u bu (hall (u, bu) (List.mem_cons_self ..))
      (ih (fun p hp => hall p (List.mem_cons_of_mem _ hp)))
private theorem popTokCtx_append_left {t : FanTok} {b : Bool} {a a' : TokCtx} (rest : TokCtx) (hpop : PopTokCtx t b a a') : PopTokCtx t b (a ++ rest) (a' ++ rest) := by
  induction hpop with
  | here r => exact PopTokCtx.here (r ++ rest) | skip u bu hd _ ih => exact PopTokCtx.skip u bu hd ih
theorem tokSwapStep_popTokCtx {t : FanTok} {b : Bool} {c1 c2 c1' : TokCtx} (hs : TokSwapStep c1 c2) (hpop : PopTokCtx t b c1 c1') : ∃ c2', PopTokCtx t b c2 c2' ∧ (c1' = c2' ∨ TokSwapStep c1' c2') := by
  cases hs with
  | mk a d t1 t2 b1 b2 hd12 =>
    rcases popTokCtx_append_cases a ((t1, b1) :: (t2, b2) :: d) hpop with ⟨a', ha', rfl⟩ | ⟨hallA, rest', hpopR, rfl⟩
    · exact ⟨a' ++ (t2, b2) :: (t1, b1) :: d, popTokCtx_append_left _ ha', Or.inr (TokSwapStep.mk a' d t1 t2 b1 b2 hd12)⟩
    · cases hpopR with
      | here _ => exact ⟨a ++ (t2, b2) :: d, popTokCtx_skip_list hallA (PopTokCtx.skip t2 b2 hd12 (PopTokCtx.here d)), Or.inl rfl⟩
      | skip _ _ hd1 hpopR2 =>
        cases hpopR2 with
        | here _ => exact ⟨a ++ (t1, b1) :: d, popTokCtx_skip_list hallA (PopTokCtx.here ((t1, b1) :: d)), Or.inl rfl⟩
        | skip _ _ hd2 hpopD =>
          exact ⟨a ++ (t2, b2) :: (t1, b1) :: _,
                 popTokCtx_skip_list hallA (PopTokCtx.skip t2 b2 hd2 (PopTokCtx.skip t1 b1 hd1 hpopD)),
                 Or.inr (TokSwapStep.mk a _ t1 t2 b1 b2 hd12)⟩
/-- **TRACE-MONOID POP CANCELLATION THEOREM (`tokSwapEquiv_popTokCtx`)**:
    Popping `(t, b)` is invariant up to `TokSwapEquiv`! -/
theorem tokSwapEquiv_popTokCtx {t : FanTok} {b : Bool} {c1 c2 c1' : TokCtx} (heq : TokSwapEquiv c1 c2) (hpop : PopTokCtx t b c1 c1') : ∃ c2', PopTokCtx t b c2 c2' ∧ TokSwapEquiv c1' c2' := by
  induction heq generalizing c1' with
  | refl _ => exact ⟨c1', hpop, TokSwapEquiv.refl c1'⟩
  | step hs _ ih =>
    obtain ⟨cm, hpm, hstep⟩ := tokSwapStep_popTokCtx hs hpop; obtain ⟨c2', hp2, heq2⟩ := ih hpm; refine ⟨c2', hp2, ?_⟩; rcases hstep with rfl | hst
    · exact heq2
    · exact TokSwapEquiv.step hst heq2
theorem popTokCtx_append_left_of_not_mem_right {t : FanTok} {b : Bool} {cl ch r : TokCtx} (hnot : ∀ q ∈ ch, q.1 ≠ t) (hpop : PopTokCtx t b (cl ++ ch) r) : ∃ cl', PopTokCtx t b cl cl' ∧ r = cl' ++ ch := by
  rcases popTokCtx_append_cases cl ch hpop with ⟨cl', hcl', hr⟩ | ⟨_, rest', hr', hreq⟩
  · exact ⟨cl', hcl', hr⟩
  · exfalso; clear hpop hreq; induction hr' with
    | here _ => exact hnot (t, b) (List.mem_cons_self ..) rfl | skip _ _ _ _ ih => exact ih (fun q hq => hnot q (List.mem_cons_of_mem _ hq))
/-- **ORDERED-STACK POP THEOREM (`tokSwapEquiv_append_pop_left`)**:
    On an ordered stack `c ~_TokDisj (cl ++ ch)` where `t` cannot occur in `ch`
    (e.g., `t.eff ≤ 1` in `Low(u)` while `ch` has `eff ≥ 1`!), popping `t` from `c`
    reduces EXACTLY to popping `t` from `cl` — NEVER requiring `t` to swap past `ch`! -/
theorem tokSwapEquiv_append_pop_left {t : FanTok} {b : Bool} {c cl ch : TokCtx} (hnot : ∀ q ∈ ch, q.1 ≠ t) (heq : TokSwapEquiv c (cl ++ ch)) : (∀ c', PopTokCtx t b c c' → ∃ cl', PopTokCtx t b cl cl' ∧ TokSwapEquiv c' (cl' ++ ch)) ∧
    (∀ cl', PopTokCtx t b cl cl' → ∃ c', PopTokCtx t b c c' ∧ TokSwapEquiv c' (cl' ++ ch)) := by
  constructor
  · intro c' hpop; obtain ⟨r, hr, heqr⟩ := tokSwapEquiv_popTokCtx heq hpop; obtain ⟨cl', hcl', rfl⟩ := popTokCtx_append_left_of_not_mem_right hnot hr; exact ⟨cl', hcl', heqr⟩
  · intro cl' hcl'; have hpopApp : PopTokCtx t b (cl ++ ch) (cl' ++ ch) := popTokCtx_append_left ch hcl'; obtain ⟨c', hpopC, heqC⟩ := tokSwapEquiv_popTokCtx (tokSwapEquiv_symm heq) hpopApp; exact ⟨c', hpopC, tokSwapEquiv_symm heqC⟩
theorem tokSwapEquiv_mapTokCtx (w : PosHomeo) {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : TokSwapEquiv (mapTokCtx w c1) (mapTokCtx w c2) := by
  induction heq with
  | refl _ => exact TokSwapEquiv.refl _
  | step hs _ ih =>
    cases hs with
    | mk a d t1 t2 b1 b2 hd =>
      simp only [mapTokCtx, List.map_append, List.map_cons] at ih ⊢; exact TokSwapEquiv.step (TokSwapStep.mk (mapTokCtx w a) (mapTokCtx w d) (mapTok w t1) (mapTok w t2) b1 b2 ((mapTok_disj_iff w t1 t2).mpr hd)) ih
theorem tokSwapEquiv_shiftUpTokCtx {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : TokSwapEquiv (shiftUpTokCtx c1) (shiftUpTokCtx c2) := by
  induction heq with
  | refl _ => exact TokSwapEquiv.refl _
  | step hs _ ih =>
    cases hs with
    | mk a d t1 t2 b1 b2 hd =>
      simp only [shiftUpTokCtx, List.map_append, List.map_cons] at ih ⊢; exact TokSwapEquiv.step (TokSwapStep.mk (shiftUpTokCtx a) (shiftUpTokCtx d) (shiftUpTok t1) (shiftUpTok t2) b1 b2 ((shiftUpTok_disj_iff t1 t2).mpr hd)) ih
theorem tokSwapStep_mapTokCtxFn_back {P : FanTok → Prop} {F : FanTok → FanTok} (hdisj : ∀ a b, P a → P b → (TokDisj (F a) (F b) ↔ TokDisj a b)) {c c0 : TokCtx} (hc0 : ∀ p ∈ c0, P p.1) (hs : TokSwapStep (mapTokCtxFn F c0) c) :
    ∃ c0', TokSwapStep c0 c0' ∧ c = mapTokCtxFn F c0' := by
  have hSplit : ∀ (a d : TokCtx) (t1' t2' : FanTok) (b1 b2 : Bool) (xs : TokCtx),
      a ++ (t1', b1) :: (t2', b2) :: d = mapTokCtxFn F xs →
      ∃ a0 d0 t1 t2, xs = a0 ++ (t1, b1) :: (t2, b2) :: d0 ∧ a = mapTokCtxFn F a0 ∧ d = mapTokCtxFn F d0 ∧ t1' = F t1 ∧ t2' = F t2 := by
    intro a; induction a with
    | nil =>
      intro d t1' t2' b1 b2 xs heq; cases xs with
      | nil => simp [mapTokCtxFn] at heq
      | cons p1 r1 => cases r1 with
        | nil => simp [mapTokCtxFn] at heq
        | cons p2 d0 =>
          simp only [List.nil_append, mapTokCtxFn, List.map, List.cons.injEq, Prod.mk.injEq] at heq; rcases p1 with ⟨t1, bp1⟩; rcases p2 with ⟨t2, bp2⟩
          rcases heq with ⟨⟨h1, rfl⟩, ⟨h2, rfl⟩, hd⟩; exact ⟨[], d0, t1, t2, rfl, rfl, hd, h1, h2⟩
    | cons x ra iha =>
      intro d t1' t2' b1 b2 xs heq; cases xs with
      | nil => simp [mapTokCtxFn] at heq
      | cons p0 r0 =>
        simp only [List.cons_append, mapTokCtxFn, List.map, List.cons.injEq] at heq; obtain ⟨a0, d0, t1, t2, hr0, hra, hd, h1, h2⟩ := iha d t1' t2' b1 b2 r0 heq.2
        exact ⟨p0 :: a0, d0, t1, t2, by rw [hr0]; rfl, by simp [mapTokCtxFn, heq.1, hra], hd, h1, h2⟩
  generalize heqM : mapTokCtxFn F c0 = m at hs
  cases hs with
  | mk a d t1' t2' b1 b2 hd =>
    obtain ⟨a0, d0, t1, t2, rfl, ha, hd', h1, h2⟩ := hSplit a d t1' t2' b1 b2 c0 heqM.symm; have hP1 : P t1 := hc0 (t1, b1) (List.mem_append_right _ (List.mem_cons_self ..))
    have hP2 : P t2 := hc0 (t2, b2) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))); refine ⟨a0 ++ (t2, b2) :: (t1, b1) :: d0, TokSwapStep.mk a0 d0 t1 t2 b1 b2 ((hdisj t1 t2 hP1 hP2).mp (h1 ▸ h2 ▸ hd)), ?_⟩
    simp only [mapTokCtxFn, List.map_append, List.map_cons, ha, hd', h1, h2]
theorem tokSwapEquiv_mapTokCtxFn_back {P : FanTok → Prop} {F : FanTok → FanTok} (hdisj : ∀ a b, P a → P b → (TokDisj (F a) (F b) ↔ TokDisj a b)) {c c0 : TokCtx} (hc0 : ∀ p ∈ c0, P p.1) (heq : TokSwapEquiv (mapTokCtxFn F c0) c) :
    ∃ c0', TokSwapEquiv c0 c0' ∧ c = mapTokCtxFn F c0' := by
  generalize hm : mapTokCtxFn F c0 = m at heq
  induction heq generalizing c0 with
  | refl _ => exact ⟨c0, TokSwapEquiv.refl c0, hm.symm⟩
  | step hs hrest ih =>
    subst hm; obtain ⟨c1, hs1, hmc1⟩ := tokSwapStep_mapTokCtxFn_back hdisj hc0 hs; have hc1 : ∀ p ∈ c1, P p.1 := fun p hp => hc0 p ((tokSwapStep_mem_iff hs1 p).mpr hp)
    obtain ⟨c2, hrest2, hmc2⟩ := ih hc1 hmc1.symm; exact ⟨c2, TokSwapEquiv.step hs1 hrest2, hmc2⟩
theorem mapTokCtx_id (c : TokCtx) : mapTokCtx PosHomeo.id c = c := by induction c with | nil => rfl | cons p r ih => rcases p with ⟨t, b⟩; change (mapTok PosHomeo.id t, b) :: mapTokCtx PosHomeo.id r = (t, b) :: r; rw [mapTok_id, ih]
theorem mapTokCtx_comp (u v : PosHomeo) (c : TokCtx) : mapTokCtx (PosHomeo.comp u v) c = mapTokCtx v (mapTokCtx u c) := by
  induction c with | nil => rfl | cons p r ih => rcases p with ⟨t, b⟩; change (mapTok (PosHomeo.comp u v) t, b) :: mapTokCtx (PosHomeo.comp u v) r = (mapTok v (mapTok u t), b) :: mapTokCtx v (mapTokCtx u r); rw [mapTok_comp, ih]
theorem mapTokCtx_bwd_fwd (w : PosHomeo) (c : TokCtx) : mapTokCtx w.inv (mapTokCtx w c) = c := by
  induction c with | nil => rfl | cons p r ih => rcases p with ⟨t, b⟩; simp only [mapTokCtx, List.map, show mapTok w.inv (mapTok w t) = t from bwdTok_mapTok w t]; exact congrArg _ ih
theorem mapTokCtx_fwd_bwd (w : PosHomeo) (c : TokCtx) : mapTokCtx w (mapTokCtx w.inv c) = c := by
  induction c with | nil => rfl | cons p r ih => rcases p with ⟨t, b⟩; simp only [mapTokCtx, List.map, show mapTok w (mapTok w.inv t) = t from mapTok_bwdTok w t]; exact congrArg _ ih
theorem mapTokCtx_append (w : PosHomeo) (a b : TokCtx) : mapTokCtx w (a ++ b) = mapTokCtx w a ++ mapTokCtx w b := List.map_append
theorem mapTokCtxFn_append (F : FanTok → FanTok) (a b : TokCtx) : mapTokCtxFn F (a ++ b) = mapTokCtxFn F a ++ mapTokCtxFn F b := List.map_append
theorem shiftUpTokCtx_append (a b : TokCtx) : shiftUpTokCtx (a ++ b) = shiftUpTokCtx a ++ shiftUpTokCtx b := List.map_append
theorem mapTokCtx_allTokWF (w : PosHomeo) {c : TokCtx} (h : AllTokWF c) : AllTokWF (mapTokCtx w c) := fun p hp => by rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; exact mapTok_wf w (h p0 hp0)
theorem shiftUpTokCtx_allTokWF {c : TokCtx} (h : AllTokWF c) : AllTokWF (shiftUpTokCtx c) := fun p hp => by rcases List.mem_map.mp hp with ⟨p0, hp0, rfl⟩; exact shiftUpTok_wf (h p0 hp0)
theorem shiftUpTokCtx_allTokGeOne (c : TokCtx) : AllTokGeOne (shiftUpTokCtx c) := fun p hp => by rcases List.mem_map.mp hp with ⟨p0, _, rfl⟩; exact shiftUpTok_geOne p0.1
theorem shiftUpTokCtxIter_allTokGeOne (k : Nat) (c : TokCtx) : AllTokGeOne (shiftUpTokCtxIter (k + 1) c) := shiftUpTokCtx_allTokGeOne _
theorem shiftUpTokCtxIter_allTokWF (k : Nat) {c : TokCtx} (hwf : AllTokWF c) : AllTokWF (shiftUpTokCtxIter k c) := by induction k with | zero => exact hwf | succ _ ih => exact shiftUpTokCtx_allTokWF ih
theorem mapTokCtxFn_congr {F1 F2 : FanTok → FanTok} (heq : ∀ t, F1 t = F2 t) (c : TokCtx) : mapTokCtxFn F1 c = mapTokCtxFn F2 c := by
  induction c with | nil => rfl | cons p r ih => rcases p with ⟨t, b⟩; simp only [mapTokCtxFn, List.map, heq t]; exact congrArg _ ih
theorem mapTokCtxFn_outLift_shiftUp (F : FanIntv → FanIntv) (c : TokCtx) : mapTokCtxFn (outTokMap (liftIntvMap F)) (shiftUpTokCtx c) = shiftUpTokCtx (mapTokCtxFn (outTokMap F) c) := by
  induction c with | nil => rfl | cons p r ih => rcases p with ⟨t, b⟩; simp only [mapTokCtxFn, shiftUpTokCtx, List.map, outTokMap_liftIntvMap_shiftUpTok]; exact congrArg _ ih
theorem popTokCtx_disjOrEq {t1 t2 : FanTok} {b1 b2 : Bool} {c c1 c2 : TokCtx} (h1 : PopTokCtx t1 b1 c c1) (h2 : PopTokCtx t2 b2 c c2) : t1 = t2 ∨ TokDisj t1 t2 := by
  induction h1 generalizing c2 with
  | here _ => cases h2 with | here => exact Or.inl rfl | skip _ _ hd _ => exact Or.inr (tokDisj_symm hd)
  | skip _ _ hd1 _ ih => cases h2 with | here => exact Or.inr hd1 | skip _ _ _ h2' => exact ih h2'
theorem popTokCtx_unique {t : FanTok} (hwf : t.WF) {b1 b2 : Bool} {c c1 c2 : TokCtx} (h1 : PopTokCtx t b1 c c1) (h2 : PopTokCtx t b2 c c2) : b1 = b2 ∧ c1 = c2 := by
  induction h1 generalizing c2 with
  | here _ => cases h2 with | here => exact ⟨rfl, rfl⟩ | skip _ _ hd _ => exact False.elim (tokDisj_irrefl hwf hd)
  | skip _ _ hd1 _ ih =>
    cases h2 with
    | here => exact False.elim (tokDisj_irrefl hwf hd1) | skip _ _ _ h2' => obtain ⟨hb, hc⟩ := ih h2'; exact ⟨hb, by rw [hc]⟩
theorem popTokCtx_mapTokCtx (w : PosHomeo) {t : FanTok} {b : Bool} {c c' : TokCtx} (h : PopTokCtx t b c c') : PopTokCtx (mapTok w t) b (mapTokCtx w c) (mapTokCtx w c') := by
  induction h with
  | here rest => exact PopTokCtx.here (mapTokCtx w rest) | skip u b' hd _ ih => exact PopTokCtx.skip (mapTok w u) b' ((mapTok_disj_iff w t u).mpr hd) ih
theorem popTokCtx_bwdTokCtx (w : PosHomeo) {t : FanTok} {b : Bool} {c c' : TokCtx} (h : PopTokCtx (mapTok w t) b (mapTokCtx w c) c') : ∃ c0 : TokCtx, c' = mapTokCtx w c0 ∧ PopTokCtx t b c c0 := by
  have h1 := popTokCtx_mapTokCtx w.inv h; rw [show mapTok w.inv (mapTok w t) = t from bwdTok_mapTok w t, mapTokCtx_bwd_fwd w c] at h1; exact ⟨mapTokCtx w.inv c', (mapTokCtx_fwd_bwd w c').symm, h1⟩
theorem popTokCtx_shiftUpTokCtx {t : FanTok} {b : Bool} {c c' : TokCtx} (h : PopTokCtx t b c c') : PopTokCtx (shiftUpTok t) b (shiftUpTokCtx c) (shiftUpTokCtx c') := by
  induction h with
  | here rest => exact PopTokCtx.here (shiftUpTokCtx rest) | skip u b' hd _ ih => exact PopTokCtx.skip (shiftUpTok u) b' ((shiftUpTok_disj_iff t u).mpr hd) ih
theorem popTokCtx_shiftUpTokCtx_back {t : FanTok} {b : Bool} {c c1 : TokCtx} (h : PopTokCtx (shiftUpTok t) b c (shiftUpTokCtx c1)) : ∃ c0 : TokCtx, c = shiftUpTokCtx c0 ∧ PopTokCtx t b c0 c1 := by
  generalize heq : shiftUpTokCtx c1 = sc1 at h
  induction h generalizing c1 with
  | here _ => subst heq; exact ⟨(t, b) :: c1, rfl, PopTokCtx.here c1⟩
  | skip u b' hd _ ih =>
    cases c1 with
    | nil => simp [shiftUpTokCtx] at heq
    | cons p r1 =>
      rcases p with ⟨u0, b0⟩; simp only [shiftUpTokCtx, List.map] at heq; injection heq with hp hr; injection hp with hu hb; subst hu; subst hb
      obtain ⟨r0, rfl, h0⟩ := ih hr; exact ⟨(u0, b0) :: r0, rfl, PopTokCtx.skip u0 b0 ((shiftUpTok_disj_iff t u0).mp hd) h0⟩
theorem popTokCtx_cons_of_ne {t u : FanTok} (hne : t ≠ u) {b b' : Bool} {rest c' : TokCtx} (h : PopTokCtx t b ((u, b') :: rest) c') : ∃ r', c' = (u, b') :: r' ∧ PopTokCtx t b rest r' := by
  cases h with | here => exact False.elim (hne rfl) | skip _ _ _ h' => exact ⟨_, rfl, h'⟩
theorem popTokCtx_mapTokCtxFn {P : FanTok → Prop} {F : FanTok → FanTok} (hG : TokMapGood P F) {t : FanTok} (hPt : P t) {b : Bool} {c c' : TokCtx} (hc : ∀ p ∈ c, P p.1) (hpop : PopTokCtx t b c c') :
    PopTokCtx (F t) b (mapTokCtxFn F c) (mapTokCtxFn F c') := by
  induction hpop with
  | here rest => exact PopTokCtx.here (mapTokCtxFn F rest)
  | skip u b' hd _ ih =>
    exact PopTokCtx.skip (F u) b' ((hG.disj t u hPt (hc (u, b') (List.mem_cons_self ..))).mpr hd)
      (ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)))
theorem popTokCtx_mapTokCtxFn_back {P : FanTok → Prop} {F : FanTok → FanTok} (hG : TokMapGood P F) {t : FanTok} (hPt : P t) {b : Bool} {c c1 : TokCtx} (hc1 : ∀ p ∈ c1, P p.1) (hpop : PopTokCtx (F t) b c (mapTokCtxFn F c1)) :
    ∃ c0 : TokCtx, c = mapTokCtxFn F c0 ∧ PopTokCtx t b c0 c1 := by
  generalize heq : mapTokCtxFn F c1 = fc1 at hpop
  induction hpop generalizing c1 with
  | here _ => subst heq; exact ⟨(t, b) :: c1, rfl, PopTokCtx.here c1⟩
  | skip u' b' hd _ ih =>
    cases c1 with
    | nil => simp [mapTokCtxFn] at heq
    | cons q r =>
      rcases q with ⟨u, bq⟩; simp only [mapTokCtxFn, List.map, List.cons.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, hrest⟩; have hd0 : TokDisj t u := (hG.disj t u hPt (hc1 (u, bq) (List.mem_cons_self ..))).mp hd
      obtain ⟨c0, rfl, hpop0⟩ := ih (fun p hp => hc1 p (List.mem_cons_of_mem _ hp)) hrest; exact ⟨(u, bq) :: c0, rfl, PopTokCtx.skip u bq hd0 hpop0⟩
theorem disjTokSwapClosed_cons {S : TokCtx → Prop} (hS : DisjTokSwapClosed S) (p : FanTok × Bool) : DisjTokSwapClosed (fun xs => S (p :: xs)) := fun a d t1 t2 b1 b2 hd h => hS (p :: a) d t1 t2 b1 b2 hd h
theorem disjTokSwapClosed_iff_popTokCtx {S : TokCtx → Prop} (hS : DisjTokSwapClosed S) {t : FanTok} {b : Bool} {c c' : TokCtx} (hpop : PopTokCtx t b c c') : S c ↔ S ((t, b) :: c') :=
  tokSwapEquiv_disjSwapClosed hS (tokSwapEquiv_of_popTokCtx hpop)
theorem disjTokSwapClosed_mapTokCtx (w : PosHomeo) {S : TokCtx → Prop} (hS : DisjTokSwapClosed S) : DisjTokSwapClosed (fun c => S (mapTokCtx w c)) := by
  intro a d t1 t2 b1 b2 hd h; rw [mapTokCtx_append] at h ⊢; exact hS (mapTokCtx w a) (mapTokCtx w d) (mapTok w t1) (mapTok w t2) b1 b2 ((mapTok_disj_iff w t1 t2).mpr hd) h
theorem disjTokSwapClosed_mapTokCtxFn_img {P : FanTok → Prop} {F : FanTok → FanTok} (hG : TokMapGood P F) {S : TokCtx → Prop} (hSP : ∀ c, S c → ∀ p ∈ c, P p.1) (hS : DisjTokSwapClosed S) :
    DisjTokSwapClosed (fun c => ∃ c0, S c0 ∧ c = mapTokCtxFn F c0) := by
  intro a d t1' t2' b1 b2 hd ⟨c0, hc0, heq⟩; have hst : TokSwapStep (mapTokCtxFn F c0) (a ++ (t2', b2) :: (t1', b1) :: d) := heq ▸ TokSwapStep.mk a d t1' t2' b1 b2 hd
  obtain ⟨c0', hs0, hmap⟩ := tokSwapStep_mapTokCtxFn_back hG.disj (hSP c0 hc0) hst; exact ⟨c0', (tokSwapEquiv_disjSwapClosed hS (TokSwapEquiv.step hs0 (TokSwapEquiv.refl _))).mp hc0, hmap⟩
theorem disjTokSwapClosed_shiftUp_img {S : TokCtx → Prop} (hS : DisjTokSwapClosed S) : DisjTokSwapClosed (fun c => ∃ c0, S c0 ∧ c = shiftUpTokCtx c0) := by
  intro a d t1 t2 b1 b2 hd ⟨c0, hc0, heq⟩; have heq' : a ++ (t1, b1) :: (t2, b2) :: d = mapTokCtxFn shiftUpTok c0 := heq; have hst : TokSwapStep (mapTokCtxFn shiftUpTok c0) (a ++ (t2, b2) :: (t1, b1) :: d) :=
    heq' ▸ TokSwapStep.mk a d t1 t2 b1 b2 hd
  obtain ⟨c0', hs0, hmap⟩ := tokSwapStep_mapTokCtxFn_back (P := fun _ => True) (fun x y _ _ => shiftUpTok_disj_iff x y) (fun _ _ => trivial) hst
  exact ⟨c0', (tokSwapEquiv_disjSwapClosed hS (TokSwapEquiv.step hs0 (TokSwapEquiv.refl _))).mp hc0, hmap⟩
theorem disjTokSwapClosed_shiftUpIter_img (k : Nat) {S : TokCtx → Prop} (hS : DisjTokSwapClosed S) : DisjTokSwapClosed (fun c => ∃ c0, S c0 ∧ c = shiftUpTokCtxIter k c0) := by
  induction k with
  | zero => intro a d t1 t2 b1 b2 hd ⟨c0, hc0, heq⟩; exact ⟨_, hS a d t1 t2 b1 b2 hd (heq ▸ hc0), rfl⟩
  | succ m ih => have h1 := disjTokSwapClosed_shiftUp_img ih; intro a d t1 t2 b1 b2 hd ⟨c0, hc0, heq⟩; rcases h1 a d t1 t2 b1 b2 hd ⟨shiftUpTokCtxIter m c0, ⟨c0, hc0, rfl⟩, heq⟩ with ⟨c1, ⟨c2, hc2, rfl⟩, heq1⟩; exact ⟨c2, hc2, heq1⟩
theorem tailTokOracle_mapTokOracle (w : PosHomeo) (t : FanTok) (σ : TokOracle) : tailTokOracle t (mapTokOracle w σ) = mapTokOracle w (tailTokOracle (mapTok w t) σ) := by
  funext u k; unfold tailTokOracle mapTokOracle
  rcases Decidable.em (u = t) with h | h; · subst h; simp
  · have hne : mapTok w u ≠ mapTok w t := fun heq => h (mapTok_inj w heq); simp [h, hne]
theorem tailTokOracle_shiftUpTokOracle (t : FanTok) (σ : TokOracle) : tailTokOracle t (shiftUpTokOracle σ) = shiftUpTokOracle (tailTokOracle (shiftUpTok t) σ) := by
  funext u k; unfold tailTokOracle shiftUpTokOracle
  rcases Decidable.em (u = t) with h | h; · subst h; simp
  · have hne : shiftUpTok u ≠ shiftUpTok t := fun heq => h (shiftUpTok_inj heq); simp [h, hne]
theorem tailTokOracle_shiftTokOracle (t : FanTok) (b : Bool) (σ : TokOracle) : tailTokOracle t (shiftTokOracle t b σ) = σ := by funext u k; unfold tailTokOracle shiftTokOracle; rcases Decidable.em (u = t) with h | h <;> simp [h]
theorem tailTokOracle_comm {t u : FanTok} (hne : t ≠ u) (σ : TokOracle) : tailTokOracle t (tailTokOracle u σ) = tailTokOracle u (tailTokOracle t σ) := by
  funext v k; unfold tailTokOracle
  rcases Decidable.em (v = t) with h1 | h1; · subst h1; simp [hne]
  · rcases Decidable.em (v = u) with h2 | h2 <;> simp [h1, h2]
private theorem tokConsistentWith_congr {σ1 σ2 : TokOracle} {c : TokCtx} (h : ∀ p ∈ c, ∀ k, σ1 p.1 k = σ2 p.1 k) : TokConsistentWith σ1 c ↔ TokConsistentWith σ2 c := by
  induction c generalizing σ1 σ2 with
  | nil => exact Iff.rfl
  | cons q r ih =>
    rcases q with ⟨t, b⟩; have ht := h (t, b) (List.mem_cons_self ..); have hR : ∀ p ∈ r, ∀ k, tailTokOracle t σ1 p.1 k = tailTokOracle t σ2 p.1 k := fun p hp k => by
      unfold tailTokOracle; split <;> exact h p (List.mem_cons_of_mem _ hp) _
    simp only [TokConsistentWith, ht 0, ih hR]
theorem tokConsistentWith_mapTokCtx (w : PosHomeo) (σ : TokOracle) (c : TokCtx) : TokConsistentWith (mapTokOracle w σ) c ↔ TokConsistentWith σ (mapTokCtx w c) := by
  induction c generalizing σ with
  | nil => exact Iff.rfl
  | cons p r ih => rcases p with ⟨t, b⟩; simp only [mapTokCtx, List.map, TokConsistentWith, tailTokOracle_mapTokOracle]; exact ⟨fun ⟨hb, hr⟩ => ⟨hb, (ih _).mp hr⟩, fun ⟨hb, hr⟩ => ⟨hb, (ih _).mpr hr⟩⟩
theorem tokConsistentWith_shiftUpTokCtx (σ : TokOracle) (c : TokCtx) : TokConsistentWith (shiftUpTokOracle σ) c ↔ TokConsistentWith σ (shiftUpTokCtx c) := by
  induction c generalizing σ with
  | nil => exact Iff.rfl
  | cons p r ih => rcases p with ⟨t, b⟩; simp only [shiftUpTokCtx, List.map, TokConsistentWith, tailTokOracle_shiftUpTokOracle]; exact ⟨fun ⟨hb, hr⟩ => ⟨hb, (ih _).mp hr⟩, fun ⟨hb, hr⟩ => ⟨hb, (ih _).mpr hr⟩⟩
theorem tokConsistentWith_shiftUpTokCtxIter (k : Nat) (σ : TokOracle) (c : TokCtx) : TokConsistentWith (shiftUpTokOracleIter k σ) c ↔ TokConsistentWith σ (shiftUpTokCtxIter k c) := by
  induction k generalizing σ with
  | zero => exact Iff.rfl
  | succ m ih =>
    have hcomm : ∀ (n : Nat) (τ : TokOracle), shiftUpTokOracle (shiftUpTokOracleIter n τ) = shiftUpTokOracleIter n (shiftUpTokOracle τ) := by
      intro n; induction n with | zero => intro _; rfl | succ r ihr => intro τ; change shiftUpTokOracle (shiftUpTokOracle (shiftUpTokOracleIter r τ)) = _; rw [ihr]; rfl
    change TokConsistentWith (shiftUpTokOracle (shiftUpTokOracleIter m σ)) c ↔ TokConsistentWith σ (shiftUpTokCtx (shiftUpTokCtxIter m c)); rw [hcomm, ih (shiftUpTokOracle σ), tokConsistentWith_shiftUpTokCtx]
theorem tokConsistentWith_mapTokCtxFn {P : FanTok → Prop} {F : FanTok → FanTok} (hG : TokMapGood P F) (σ : TokOracle) {c : TokCtx} (hc : ∀ p ∈ c, P p.1) :
    TokConsistentWith (pullTokOracle F σ) c ↔ TokConsistentWith σ (mapTokCtxFn F c) := by
  induction c generalizing σ with
  | nil => exact Iff.rfl
  | cons q r ih =>
    rcases q with ⟨t, b⟩; have hPt := hc (t, b) (List.mem_cons_self ..); have hPR : ∀ p ∈ r, P p.1 := fun p hp => hc p (List.mem_cons_of_mem _ hp)
    simp only [mapTokCtxFn, List.map, TokConsistentWith]; have hTail : ∀ p ∈ r, ∀ k, tailTokOracle t (pullTokOracle F σ) p.1 k = pullTokOracle F (tailTokOracle (F t) σ) p.1 k := by
      intro p hp k; unfold tailTokOracle pullTokOracle; dsimp only; rcases Decidable.em (p.1 = t) with heq | heq; · rw [if_pos heq, if_pos (congrArg F heq)]
      · rw [if_neg heq, if_neg (fun h => heq (hG.inj p.1 t (hPR p hp) hPt h))]
    rw [tokConsistentWith_congr hTail, ih (tailTokOracle (F t) σ) hPR]; rfl
theorem tokConsistentWith_popTokCtx {t : FanTok} (hwf : t.WF) {b : Bool} {c c' : TokCtx} (hpop : PopTokCtx t b c c') (σ : TokOracle) (hc : TokConsistentWith σ c) : b = σ t 0 ∧ TokConsistentWith (tailTokOracle t σ) c' := by
  induction hpop generalizing σ with
  | here _ => exact hc
  | skip u b' hd _ ih =>
    have hne : t ≠ u := tokDisj_ne hwf hd; rcases hc with ⟨hb', hrest⟩; obtain ⟨hb, htr⟩ := ih (tailTokOracle u σ) hrest; have hσt : tailTokOracle u σ t 0 = σ t 0 := by unfold tailTokOracle; simp [hne]
    rw [hσt] at hb; exact ⟨hb, by unfold tailTokOracle; simp [hne.symm, hb'], by rwa [tailTokOracle_comm hne] at htr⟩
theorem tokConsistentWith_append_disjKeys {cl ch : TokCtx} (hdisj : ∀ p ∈ cl, ∀ q ∈ ch, p.1 ≠ q.1) {σ : TokOracle} (hcl : TokConsistentWith σ cl) (hch : TokConsistentWith σ ch) : TokConsistentWith σ (cl ++ ch) := by
  induction cl generalizing σ with
  | nil => exact hch
  | cons p r ih =>
    rcases p with ⟨t, b⟩; rcases hcl with ⟨hb, hr⟩; refine ⟨hb, ih (fun p' hp' q hq => hdisj p' (List.mem_cons_of_mem _ hp') q hq) hr ?_⟩
    have hkeep : ∀ (xs : TokCtx) (τ : TokOracle), (∀ q ∈ xs, t ≠ q.1) → TokConsistentWith τ xs → TokConsistentWith (tailTokOracle t τ) xs := by
      intro xs; induction xs with
      | nil => intro _ _ _; trivial
      | cons q qr ihq =>
        intro τ hne ⟨hqb, hqr⟩; have htq : q.1 ≠ t := (hne q (List.mem_cons_self ..)).symm; exact ⟨by unfold tailTokOracle; simp [htq, hqb],
               by rw [tailTokOracle_comm htq]; exact ihq (tailTokOracle q.1 τ) (fun x hx => hne x (List.mem_cons_of_mem _ hx)) hqr⟩
    exact hkeep ch σ (fun q hq => hdisj (t, b) (List.mem_cons_self ..) q hq) hch
theorem lowTokPart_append (a b : TokCtx) : lowTokPart (a ++ b) = lowTokPart a ++ lowTokPart b := List.filter_append a b
theorem highTokPart_append (a b : TokCtx) : highTokPart (a ++ b) = highTokPart a ++ highTokPart b := List.filter_append a b
theorem lowTokPart_of_allTokHiLeOne {c : TokCtx} (h : AllTokHiLeOne c) : lowTokPart c = c := by
  induction c with
  | nil => rfl | cons p r ih => simp only [lowTokPart, List.filter, (isTokHiLeOneBool_iff p.1).mpr (h p (List.mem_cons_self ..))]; exact congrArg (p :: ·) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
theorem highTokPart_of_allTokHiLeOne {c : TokCtx} (hwf : AllTokWF c) (h : AllTokHiLeOne c) : highTokPart c = [] := by
  induction c with
  | nil => rfl
  | cons p r ih =>
    have hp : isTokGeOneBool p.1 = false := by
      cases hg : isTokGeOneBool p.1 with
      | false => rfl | true => exact False.elim (tok_hiLeOne_not_geOne (hwf p (List.mem_cons_self ..)) (h p (List.mem_cons_self ..)) ((isTokGeOneBool_iff p.1).mp hg))
    simp only [highTokPart, List.filter, hp]; exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => h q (List.mem_cons_of_mem _ hq))
theorem lowTokPart_of_allTokGeOne {c : TokCtx} (hwf : AllTokWF c) (h : AllTokGeOne c) : lowTokPart c = [] := by
  induction c with
  | nil => rfl
  | cons p r ih =>
    have hp : isTokHiLeOneBool p.1 = false := by
      cases hl : isTokHiLeOneBool p.1 with
      | false => rfl | true => exact False.elim (tok_hiLeOne_not_geOne (hwf p (List.mem_cons_self ..)) ((isTokHiLeOneBool_iff p.1).mp hl) (h p (List.mem_cons_self ..)))
    simp only [lowTokPart, List.filter, hp]; exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => h q (List.mem_cons_of_mem _ hq))
theorem highTokPart_of_allTokGeOne {c : TokCtx} (h : AllTokGeOne c) : highTokPart c = c := by
  induction c with
  | nil => rfl | cons p r ih => simp only [highTokPart, List.filter, (isTokGeOneBool_iff p.1).mpr (h p (List.mem_cons_self ..))]; exact congrArg (p :: ·) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
theorem tokSwapEquiv_split_low_high {c : TokCtx} (hsp : SplitTokWF c) : TokSwapEquiv c (lowTokPart c ++ highTokPart c) := by
  induction c with
  | nil => exact TokSwapEquiv.refl []
  | cons q r ih =>
    rcases q with ⟨t, b⟩; have hq := hsp (t, b) (List.mem_cons_self ..); have hih := ih (fun p hp => hsp p (List.mem_cons_of_mem _ hp)); rcases hq.2 with hlo | hge
    · have hloT := (isTokHiLeOneBool_iff t).mpr hlo; have hgeF : isTokGeOneBool t = false := by cases hg : isTokGeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hq.1 hlo ((isTokGeOneBool_iff t).mp hg))
      simp only [lowTokPart, highTokPart, List.filter, hloT, hgeF, List.cons_append]; exact tokSwapEquiv_cons (t, b) hih
    · have hgeT := (isTokGeOneBool_iff t).mpr hge; have hloF : isTokHiLeOneBool t = false := by cases hl : isTokHiLeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hq.1 ((isTokHiLeOneBool_iff t).mp hl) hge)
      simp only [lowTokPart, highTokPart, List.filter, hloF, hgeT]; have hpush : ∀ (ls hs : TokCtx), AllTokHiLeOne ls → TokSwapEquiv ((t, b) :: (ls ++ hs)) (ls ++ (t, b) :: hs) := by
        intro ls hs hls; induction ls with
        | nil => exact TokSwapEquiv.refl _
        | cons x rx ihx =>
          have hd : TokDisj t x.1 := tokDisj_symm (tokDisj_of_hiLeOne_geOne (hls x (List.mem_cons_self ..)) hge); exact tokSwapEquiv_trans (TokSwapEquiv.step (TokSwapStep.mk [] (rx ++ hs) t x.1 b x.2 hd) (TokSwapEquiv.refl _))
            (tokSwapEquiv_cons x (ihx (fun y hy => hls y (List.mem_cons_of_mem _ hy))))
      have hloR : AllTokHiLeOne (lowTokPart r) := fun p hp => (isTokHiLeOneBool_iff p.1).mp (List.mem_filter.mp hp).2
      exact tokSwapEquiv_trans (tokSwapEquiv_cons (t, b) hih) (hpush (lowTokPart r) (highTokPart r) hloR)
theorem popTokCtx_geOne_split {t : FanTok} (hwf : t.WF) (hge : TokGeOne t) {b : Bool} {c c' : TokCtx} (hpop : PopTokCtx t b c c') :
    (SplitTokWF c → SplitTokWF c' ∧ lowTokPart c' = lowTokPart c ∧ PopTokCtx t b (highTokPart c) (highTokPart c')) ∧ (SplitTokWF c' → SplitTokWF c) := by
  have hloF : isTokHiLeOneBool t = false := by cases h : isTokHiLeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hwf ((isTokHiLeOneBool_iff t).mp h) hge)
  have hgeT : isTokGeOneBool t = true := (isTokGeOneBool_iff t).mpr hge; induction hpop with
  | here rest =>
    exact ⟨fun hsp => ⟨fun p hp => hsp p (List.mem_cons_of_mem _ hp), by simp [lowTokPart, List.filter, hloF],
                       by simp only [highTokPart, List.filter, hgeT]; exact PopTokCtx.here _⟩,
           fun hsp p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact ⟨hwf, Or.inr hge⟩; exact hsp p hr⟩
  | skip u b' hd _ ih =>
    constructor
    · intro hsp; obtain ⟨hsp', hlow, hhigh⟩ := ih.1 (fun p hp => hsp p (List.mem_cons_of_mem _ hp))
      have hu := hsp (u, b') (List.mem_cons_self ..); refine ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hu; exact hsp' p hr,
              by unfold lowTokPart; simp only [List.filter]; cases isTokHiLeOneBool u <;> simp [lowTokPart] at hlow ⊢ <;> exact hlow,
              by unfold highTokPart; simp only [List.filter]; cases isTokGeOneBool u; exact hhigh; exact PopTokCtx.skip u b' hd hhigh⟩
    · intro hsp p hp; rcases List.mem_cons.mp hp with rfl | hr
      · exact hsp (u, b') (List.mem_cons_self ..)
      · exact ih.2 (fun q hq => hsp q (List.mem_cons_of_mem _ hq)) p hr
theorem popTokCtx_lift_from_highPart {t : FanTok} (hwf : t.WF) (hge : TokGeOne t) {b : Bool} {c h' : TokCtx} (hsp : SplitTokWF c) (hpop : PopTokCtx t b (highTokPart c) h') :
    ∃ c' : TokCtx, PopTokCtx t b c c' ∧ SplitTokWF c' ∧ lowTokPart c' = lowTokPart c ∧ highTokPart c' = h' := by
  induction c generalizing h' with
  | nil => simp [highTokPart] at hpop; cases hpop
  | cons p rest ih =>
    rcases p with ⟨u, b'⟩; have hu := hsp (u, b') (List.mem_cons_self ..); have hspR : SplitTokWF rest := fun q hq => hsp q (List.mem_cons_of_mem _ hq)
    cases hug : isTokGeOneBool u with
    | false =>
      have huhi : TokHiLeOne u := by rcases hu.2 with h1 | h2; exact h1; rw [(isTokGeOneBool_iff u).mpr h2] at hug; cases hug
      have hd : TokDisj t u := tokDisj_symm (tokDisj_of_hiLeOne_geOne huhi hge); rw [show highTokPart ((u, b') :: rest) = highTokPart rest by simp [highTokPart, List.filter, hug]] at hpop
      obtain ⟨rest', hpR, hspR', hlowR, hhighR⟩ := ih hspR hpop; exact ⟨(u, b') :: rest', PopTokCtx.skip u b' hd hpR,
             fun q hq => by rcases List.mem_cons.mp hq with rfl | hr; exact hu; exact hspR' q hr,
             by simp [lowTokPart, List.filter, (isTokHiLeOneBool_iff u).mpr huhi]; exact hlowR,
             by simp [highTokPart, List.filter, hug]; exact hhighR⟩
    | true =>
      rw [show highTokPart ((u, b') :: rest) = (u, b') :: highTokPart rest by simp [highTokPart, List.filter, hug]] at hpop; cases hpop with
      | here =>
        have hloF : isTokHiLeOneBool t = false := by cases h : isTokHiLeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hwf ((isTokHiLeOneBool_iff t).mp h) hge)
        exact ⟨rest, PopTokCtx.here rest, hspR, by simp [lowTokPart, List.filter, hloF], rfl⟩
      | skip _ _ hd hpopR =>
        obtain ⟨rest', hpR, hspR', hlowR, hhighR⟩ := ih hspR hpopR
        have huloF : isTokHiLeOneBool u = false := by cases h : isTokHiLeOneBool u; rfl; exact False.elim (tok_hiLeOne_not_geOne hu.1 ((isTokHiLeOneBool_iff u).mp h) ((isTokGeOneBool_iff u).mp hug))
        exact ⟨(u, b') :: rest', PopTokCtx.skip u b' hd hpR,
               fun q hq => by rcases List.mem_cons.mp hq with rfl | hr; exact hu; exact hspR' q hr,
               by simp [lowTokPart, List.filter, huloF]; exact hlowR,
               by simp [highTokPart, List.filter, hug]; exact hhighR⟩
theorem popTokCtx_hiLeOne_split {t : FanTok} (hwf : t.WF) (hhi : TokHiLeOne t) {b : Bool} {c c' : TokCtx} (hpop : PopTokCtx t b c c') :
    (SplitTokWF c → SplitTokWF c' ∧ highTokPart c' = highTokPart c ∧ PopTokCtx t b (lowTokPart c) (lowTokPart c')) ∧ (SplitTokWF c' → SplitTokWF c) := by
  have hgeF : isTokGeOneBool t = false := by cases h : isTokGeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hwf hhi ((isTokGeOneBool_iff t).mp h))
  have hloT : isTokHiLeOneBool t = true := (isTokHiLeOneBool_iff t).mpr hhi; induction hpop with
  | here rest =>
    exact ⟨fun hsp => ⟨fun p hp => hsp p (List.mem_cons_of_mem _ hp), by simp [highTokPart, List.filter, hgeF],
                       by simp only [lowTokPart, List.filter, hloT]; exact PopTokCtx.here _⟩,
           fun hsp p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact ⟨hwf, Or.inl hhi⟩; exact hsp p hr⟩
  | skip u b' hd _ ih =>
    constructor
    · intro hsp; obtain ⟨hsp', hhigh, hlow⟩ := ih.1 (fun p hp => hsp p (List.mem_cons_of_mem _ hp))
      have hu := hsp (u, b') (List.mem_cons_self ..); refine ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hu; exact hsp' p hr,
              by unfold highTokPart; simp only [List.filter]; cases isTokGeOneBool u <;> simp [highTokPart] at hhigh ⊢ <;> exact hhigh,
              by unfold lowTokPart; simp only [List.filter]; cases isTokHiLeOneBool u; exact hlow; exact PopTokCtx.skip u b' hd hlow⟩
    · intro hsp p hp; rcases List.mem_cons.mp hp with rfl | hr
      · exact hsp (u, b') (List.mem_cons_self ..)
      · exact ih.2 (fun q hq => hsp q (List.mem_cons_of_mem _ hq)) p hr
theorem popTokCtx_lift_from_lowPart {t : FanTok} (hwf : t.WF) (hhi : TokHiLeOne t) {b : Bool} {c l' : TokCtx} (hsp : SplitTokWF c) (hpop : PopTokCtx t b (lowTokPart c) l') :
    ∃ c' : TokCtx, PopTokCtx t b c c' ∧ SplitTokWF c' ∧ highTokPart c' = highTokPart c ∧ lowTokPart c' = l' := by
  induction c generalizing l' with
  | nil => simp [lowTokPart] at hpop; cases hpop
  | cons p rest ih =>
    rcases p with ⟨u, b'⟩; have hu := hsp (u, b') (List.mem_cons_self ..); have hspR : SplitTokWF rest := fun q hq => hsp q (List.mem_cons_of_mem _ hq)
    cases hul : isTokHiLeOneBool u with
    | false =>
      have huge : TokGeOne u := by rcases hu.2 with h1 | h2; rw [(isTokHiLeOneBool_iff u).mpr h1] at hul; cases hul; exact h2
      have hd : TokDisj t u := tokDisj_of_hiLeOne_geOne hhi huge; rw [show lowTokPart ((u, b') :: rest) = lowTokPart rest by simp [lowTokPart, List.filter, hul]] at hpop; obtain ⟨rest', hpR, hspR', hhighR, hlowR⟩ := ih hspR hpop
      exact ⟨(u, b') :: rest', PopTokCtx.skip u b' hd hpR,
             fun q hq => by rcases List.mem_cons.mp hq with rfl | hr; exact hu; exact hspR' q hr,
             by simp [highTokPart, List.filter, (isTokGeOneBool_iff u).mpr huge]; exact hhighR,
             by simp [lowTokPart, List.filter, hul]; exact hlowR⟩
    | true =>
      rw [show lowTokPart ((u, b') :: rest) = (u, b') :: lowTokPart rest by simp [lowTokPart, List.filter, hul]] at hpop; cases hpop with
      | here =>
        have hgeF : isTokGeOneBool t = false := by cases h : isTokGeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hwf hhi ((isTokGeOneBool_iff t).mp h))
        exact ⟨rest, PopTokCtx.here rest, hspR, by simp [highTokPart, List.filter, hgeF], rfl⟩
      | skip _ _ hd hpopR =>
        obtain ⟨rest', hpR, hspR', hhighR, hlowR⟩ := ih hspR hpopR
        have hugeF : isTokGeOneBool u = false := by cases h : isTokGeOneBool u; rfl; exact False.elim (tok_hiLeOne_not_geOne hu.1 ((isTokHiLeOneBool_iff u).mp hul) ((isTokGeOneBool_iff u).mp h))
        exact ⟨(u, b') :: rest', PopTokCtx.skip u b' hd hpR,
               fun q hq => by rcases List.mem_cons.mp hq with rfl | hr; exact hu; exact hspR' q hr,
               by simp [highTokPart, List.filter, hugeF]; exact hhighR,
               by simp [lowTokPart, List.filter, hul]; exact hlowR⟩
theorem disjTokSwapClosed_split_pred {Low High : TokCtx → Prop} (hL : DisjTokSwapClosed Low) (hH : DisjTokSwapClosed High) : DisjTokSwapClosed (fun c => SplitTokWF c ∧ Low (lowTokPart c) ∧ High (highTokPart c)) := by
  intro a d t1 t2 b1 b2 hd ⟨hsp, hlow, hhigh⟩; refine ⟨fun p hp => by
            rcases List.mem_append.mp hp with ha | hrest
            · exact hsp p (List.mem_append_left _ ha)
            · rcases List.mem_cons.mp hrest with rfl | hr1
              · exact hsp (t2, b2) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
              · rcases List.mem_cons.mp hr1 with rfl | hr2
                · exact hsp (t1, b1) (List.mem_append_right _ (List.mem_cons_self ..))
                · exact hsp p (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr2))), ?_, ?_⟩
  · rw [lowTokPart_append] at hlow ⊢; unfold lowTokPart at hlow ⊢; simp only [List.filter] at hlow ⊢; cases h1l : isTokHiLeOneBool t1 <;> cases h2l : isTokHiLeOneBool t2 <;> simp only [h1l, h2l] at hlow ⊢
    · exact hlow
    · exact hlow
    · exact hlow
    · exact hL (lowTokPart a) (lowTokPart d) t1 t2 b1 b2 hd hlow
  · rw [highTokPart_append] at hhigh ⊢; unfold highTokPart at hhigh ⊢; simp only [List.filter] at hhigh ⊢; cases h1g : isTokGeOneBool t1 <;> cases h2g : isTokGeOneBool t2 <;> simp only [h1g, h2g] at hhigh ⊢
    · exact hhigh
    · exact hhigh
    · exact hhigh
    · exact hH (highTokPart a) (highTokPart d) t1 t2 b1 b2 hd hhigh
-- Additional TokCtx trace-monoid, split, interleave, and oracle helpers for Sections 3-5
theorem tokSwapEquiv_shiftUpTokCtx_back {c c0 : TokCtx} (heq : TokSwapEquiv (shiftUpTokCtx c0) c) : ∃ c0', TokSwapEquiv c0 c0' ∧ c = shiftUpTokCtx c0' :=
  tokSwapEquiv_mapTokCtxFn_back (P := fun _ => True) (F := shiftUpTok) (fun a b _ _ => shiftUpTok_disj_iff a b) (fun _ _ => trivial) heq
theorem tokSwapEquiv_splitTokWF {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : SplitTokWF c1 ↔ SplitTokWF c2 := ⟨fun h p hp => h p ((tokSwapEquiv_mem_iff heq p).mpr hp), fun h p hp => h p ((tokSwapEquiv_mem_iff heq p).mp hp)⟩
theorem tokSwapEquiv_lowTokPart {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : TokSwapEquiv (lowTokPart c1) (lowTokPart c2) := by
  induction heq with
  | refl _ => exact TokSwapEquiv.refl _
  | step hs _ ih =>
    cases hs with
    | mk a d t1 t2 b1 b2 hd =>
      rw [lowTokPart_append] at ih ⊢; unfold lowTokPart at ih ⊢; simp only [List.filter] at ih ⊢; cases h1 : isTokHiLeOneBool t1 <;> cases h2 : isTokHiLeOneBool t2 <;> simp only [h1, h2] at ih ⊢
      · exact ih
      · exact ih
      · exact ih
      · exact TokSwapEquiv.step (TokSwapStep.mk (lowTokPart a) (lowTokPart d) t1 t2 b1 b2 hd) ih
theorem tokSwapEquiv_highTokPart {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : TokSwapEquiv (highTokPart c1) (highTokPart c2) := by
  induction heq with
  | refl _ => exact TokSwapEquiv.refl _
  | step hs _ ih =>
    cases hs with
    | mk a d t1 t2 b1 b2 hd =>
      rw [highTokPart_append] at ih ⊢; unfold highTokPart at ih ⊢; simp only [List.filter] at ih ⊢; cases h1 : isTokGeOneBool t1 <;> cases h2 : isTokGeOneBool t2 <;> simp only [h1, h2] at ih ⊢
      · exact ih
      · exact ih
      · exact ih
      · exact TokSwapEquiv.step (TokSwapStep.mk (highTokPart a) (highTokPart d) t1 t2 b1 b2 hd) ih
theorem tokConsistentWith_tokSwapStep {σ : TokOracle} {c1 c2 : TokCtx} (hwf : AllTokWF c1) (hs : TokSwapStep c1 c2) : TokConsistentWith σ c1 → TokConsistentWith σ c2 := by
  cases hs with
  | mk a d t1 t2 b1 b2 hd =>
    have hwf1 : t1.WF := hwf (t1, b1) (List.mem_append_right _ (List.mem_cons_self ..)); have hne : t1 ≠ t2 := tokDisj_ne hwf1 hd; clear hwf; induction a generalizing σ with
    | nil =>
      intro ⟨h1, h2, hd'⟩; have h2' : b2 = σ t2 0 := by unfold tailTokOracle at h2; simp [hne.symm] at h2; exact h2
      have h1' : b1 = tailTokOracle t2 σ t1 0 := by unfold tailTokOracle; simp [hne, h1]
      exact ⟨h2', h1', by rw [tailTokOracle_comm hne]; exact hd'⟩
    | cons p r ih => rcases p with ⟨u, bu⟩; intro ⟨hbu, hrest⟩; exact ⟨hbu, ih hrest⟩
theorem tokConsistentWith_tokSwapEquiv {σ : TokOracle} {c1 c2 : TokCtx} (hwf : AllTokWF c1) (heq : TokSwapEquiv c1 c2) : TokConsistentWith σ c1 ↔ TokConsistentWith σ c2 := by
  have hfwd : ∀ {x y : TokCtx}, AllTokWF x → TokSwapEquiv x y → TokConsistentWith σ x → TokConsistentWith σ y := by
    intro x y hx h; induction h with
    | refl _ => exact id
    | step hs hrest ih =>
      intro hcx; have hywf : AllTokWF _ := fun p hp => hx p ((tokSwapStep_mem_iff hs p).mpr hp)
      exact ih hywf (tokConsistentWith_tokSwapStep hx hs hcx)
  exact ⟨hfwd hwf heq, hfwd ((tokSwapEquiv_allTokWF heq).mp hwf) (tokSwapEquiv_symm heq)⟩
theorem tokConsistentWith_mapTokCtxFn_inj {P : FanTok → Prop} {F : FanTok → FanTok} (hinj : ∀ a b, P a → P b → F a = F b → a = b) (σ : TokOracle) {c : TokCtx} (hc : ∀ p ∈ c, P p.1) :
    TokConsistentWith (pullTokOracle F σ) c ↔ TokConsistentWith σ (mapTokCtxFn F c) := by
  induction c generalizing σ with
  | nil => exact Iff.rfl
  | cons q r ih =>
    rcases q with ⟨t, b⟩; have hPt := hc (t, b) (List.mem_cons_self ..); have hPR : ∀ p ∈ r, P p.1 := fun p hp => hc p (List.mem_cons_of_mem _ hp)
    simp only [mapTokCtxFn, List.map, TokConsistentWith]; have hTail : ∀ p ∈ r, ∀ k, tailTokOracle t (pullTokOracle F σ) p.1 k = pullTokOracle F (tailTokOracle (F t) σ) p.1 k := by
      intro p hp k; unfold tailTokOracle pullTokOracle; dsimp only; rcases Decidable.em (p.1 = t) with heq | heq; · rw [if_pos heq, if_pos (congrArg F heq)]
      · rw [if_neg heq, if_neg (fun h => heq (hinj p.1 t (hPR p hp) hPt h))]
    rw [tokConsistentWith_congr hTail, ih (tailTokOracle (F t) σ) hPR]; rfl
theorem tokSwapEquiv_partition_by_pred (pred : FanTok → Bool) {c : TokCtx} (hdisj : ∀ p ∈ c, ∀ q ∈ c, pred p.1 = false → pred q.1 = true → TokDisj p.1 q.1) :
    TokSwapEquiv c (c.filter (fun p => !pred p.1) ++ c.filter (fun p => pred p.1)) := by
  induction c with
  | nil => exact TokSwapEquiv.refl []
  | cons q r ih =>
    rcases q with ⟨t, b⟩; have hih := ih (fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)); cases hp : pred t with
    | false => simp only [List.filter, hp, Bool.not_false, List.cons_append]; exact tokSwapEquiv_cons (t, b) hih
    | true =>
      simp only [List.filter, hp, Bool.not_true]; have hpush : ∀ (ls hs : TokCtx), (∀ x ∈ ls, TokDisj x.1 t) → TokSwapEquiv ((t, b) :: (ls ++ hs)) (ls ++ (t, b) :: hs) := by
        intro ls hs hls; induction ls with
        | nil => exact TokSwapEquiv.refl _
        | cons x rx ihx =>
          have hd := tokDisj_symm (hls x (List.mem_cons_self ..)); exact tokSwapEquiv_trans (TokSwapEquiv.step (TokSwapStep.mk [] (rx ++ hs) t x.1 b x.2 hd) (TokSwapEquiv.refl _))
            (tokSwapEquiv_cons x (ihx (fun y hy => hls y (List.mem_cons_of_mem _ hy))))
      refine tokSwapEquiv_trans (tokSwapEquiv_cons (t, b) hih) (hpush _ _ fun x hx => ?_)
      have hxm := List.mem_filter.mp hx; exact hdisj x (List.mem_cons_of_mem _ hxm.1) (t, b) (List.mem_cons_self ..) (by cases h : pred x.1; rfl; simp [h] at hxm) hp
theorem popTokCtx_mem_subset {t : FanTok} {b : Bool} {c c' : TokCtx} (hpop : PopTokCtx t b c c') : ∀ p ∈ c', p ∈ c := by
  induction hpop with
  | here _ => intro p hp; exact List.mem_cons_of_mem _ hp
  | skip _ _ _ _ ih =>
    intro p hp; rcases List.mem_cons.mp hp with rfl | hr
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih p hr)
theorem append_eq_shiftUpTokCtx {a b c0 : TokCtx} (h : a ++ b = shiftUpTokCtx c0) : ∃ a0 b0, c0 = a0 ++ b0 ∧ a = shiftUpTokCtx a0 ∧ b = shiftUpTokCtx b0 := by
  induction a generalizing c0 with
  | nil => exact ⟨[], c0, rfl, rfl, h⟩
  | cons p r ih =>
    cases c0 with
    | nil => simp [shiftUpTokCtx] at h
    | cons q s => simp only [List.cons_append, shiftUpTokCtx, List.map, List.cons.injEq] at h; obtain ⟨a0, b0, rfl, ha, hb⟩ := ih h.2; exact ⟨q :: a0, b0, rfl, (by simp only [shiftUpTokCtx, List.map, h.1, ha]), hb⟩
theorem mapTokCtxFn_outTokMap_conjBetaMap (p B w : PosHomeo) (c : TokCtx) : mapTokCtxFn (outTokMap (conjBetaMap p B w)) c = mapTokCtx p (mapTokCtxFn (outTokMap (subIntvBetaMap B w)) (mapTokCtx p.inv c)) := by
  induction c with
  | nil => rfl
  | cons q r ih =>
    rcases q with ⟨⟨f, e⟩, b⟩; simp only [mapTokCtxFn, mapTokCtx, List.map, outTokMap, conjBetaMap, mapTok, bwdIntv,
               show mapIntv p (mapIntv p.inv f) = f from mapIntv_bwdIntv p f]
    exact congrArg _ ih
theorem tokMapGood_outTokMap_fullOutMap (outD : PortEndpoint → Nat) (outPath : PortEndpoint → PosHomeo) (B w : PosHomeo) (ep : PortEndpoint) : TokMapGood (fun t => t.fan.WF ∧ SplitIntvLevels (outD ep) t.eff)
      (outTokMap (liftIntvMapIter (outD ep) (conjBetaMap (outPath ep) B w))) :=
  tokMapGood_outTokMap (intvMapGood_liftIntvMapIter (outD ep) (outPath ep) B w)
theorem mapTokCtx_shiftUpTokCtxIter_gen (w : PosHomeo) (ks kd : Nat) {P : FanTok → Prop} (hT : ∀ t : FanTok, P t → mapTok w (shiftUpTokIter ks t) = shiftUpTokIter kd t) {cl : TokCtx} (hP : ∀ p ∈ cl, P p.1) :
    mapTokCtx w (shiftUpTokCtxIter ks cl) = shiftUpTokCtxIter kd cl := by
  induction cl with
  | nil =>
    have h0 : ∀ n, shiftUpTokCtxIter n [] = [] := fun n => by induction n with | zero => rfl | succ m ih => simp [shiftUpTokCtxIter, shiftUpTokCtx, ih]
    rw [h0 ks, h0 kd]; rfl
  | cons p r ih =>
    rcases p with ⟨t, b⟩; have hcons : ∀ n (t0 : FanTok) (b0 : Bool) (xs : TokCtx), shiftUpTokCtxIter n ((t0, b0) :: xs) = (shiftUpTokIter n t0, b0) :: shiftUpTokCtxIter n xs := by
      intro n t0 b0 xs; induction n with | zero => rfl | succ m ihm => simp [shiftUpTokCtxIter, shiftUpTokIter, shiftUpTokCtx, ihm]
    rw [hcons ks, hcons kd]; simp only [mapTokCtx, List.map, hT t (hP (t, b) (List.mem_cons_self ..))]; exact congrArg _ (ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)))
theorem mapTokCtx_split_preserves_gen (w : PosHomeo) (ks kd : Nat) (hkd : 1 ≤ kd) {P : FanTok → Prop} (hT : ∀ t : FanTok, P t → mapTok w (shiftUpTokIter ks t) = shiftUpTokIter kd t) {c cl : TokCtx} (hsp : SplitTokWF c)
    (hPcl : ∀ p ∈ cl, P p.1) (hhi : highTokPart c = shiftUpTokCtxIter ks cl) (hlowMap : AllTokHiLeOne (mapTokCtx w (lowTokPart c))) :
    SplitTokWF (mapTokCtx w c) ∧ lowTokPart (mapTokCtx w c) = mapTokCtx w (lowTokPart c) ∧ highTokPart (mapTokCtx w c) = shiftUpTokCtxIter kd cl := by
  have hmap_ge : ∀ p ∈ highTokPart c, TokGeOne (mapTok w p.1) := by
    intro p hp; rw [hhi] at hp; have hmem : (mapTok w p.1, p.2) ∈ mapTokCtx w (shiftUpTokCtxIter ks cl) := List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [mapTokCtx_shiftUpTokCtxIter_gen w ks kd hT hPcl] at hmem; obtain ⟨kd', rfl⟩ : ∃ kd', kd = kd' + 1 := ⟨kd - 1, by omega⟩; exact shiftUpTokCtxIter_allTokGeOne kd' cl _ hmem
  have hgen : ∀ (xs : TokCtx), SplitTokWF xs → (∀ p ∈ lowTokPart xs, TokHiLeOne (mapTok w p.1)) → (∀ p ∈ highTokPart xs, TokGeOne (mapTok w p.1)) →
      SplitTokWF (mapTokCtx w xs) ∧ lowTokPart (mapTokCtx w xs) = mapTokCtx w (lowTokPart xs) ∧ highTokPart (mapTokCtx w xs) = mapTokCtx w (highTokPart xs) := by
    intro xs; induction xs with
    | nil => intro _ _ _; exact ⟨(fun _ h => nomatch h), rfl, rfl⟩
    | cons p rest ih =>
      intro hspX hlm hhm; rcases p with ⟨t, b⟩; have htsp := hspX (t, b) (List.mem_cons_self ..); obtain ⟨hspM, hlowM, hhighM⟩ := ih (fun q hq => hspX q (List.mem_cons_of_mem _ hq))
        (fun q hq => hlm q (by unfold lowTokPart; simp only [List.filter]; cases isTokHiLeOneBool t; exact hq; exact List.mem_cons_of_mem _ hq))
        (fun q hq => hhm q (by unfold highTokPart; simp only [List.filter]; cases isTokGeOneBool t; exact hq; exact List.mem_cons_of_mem _ hq))
      rcases htsp.2 with htlo | htge
      · have htloT : isTokHiLeOneBool t = true := (isTokHiLeOneBool_iff t).mpr htlo
        have htgeF : isTokGeOneBool t = false := by cases hg : isTokGeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne htsp.1 htlo ((isTokGeOneBool_iff t).mp hg))
        have hmwLo := hlm (t, b) (by simp [lowTokPart, List.filter, htloT])
        have hmwGeF : isTokGeOneBool (mapTok w t) = false := by cases hg : isTokGeOneBool (mapTok w t); rfl; exact False.elim (tok_hiLeOne_not_geOne (mapTok_wf w htsp.1) hmwLo ((isTokGeOneBool_iff _).mp hg))
        exact ⟨fun q hq => by rcases List.mem_cons.mp hq with rfl | hr; exact ⟨mapTok_wf w htsp.1, Or.inl hmwLo⟩; exact hspM q hr,
               by simp only [mapTokCtx, List.map, lowTokPart, List.filter, htloT, (isTokHiLeOneBool_iff _).mpr hmwLo]; exact congrArg _ hlowM,
               by simp only [mapTokCtx, List.map, highTokPart, List.filter, htgeF, hmwGeF]; exact hhighM⟩
      · have htgeT : isTokGeOneBool t = true := (isTokGeOneBool_iff t).mpr htge
        have htloF : isTokHiLeOneBool t = false := by cases hl : isTokHiLeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne htsp.1 ((isTokHiLeOneBool_iff t).mp hl) htge)
        have hmwGe := hhm (t, b) (by simp [highTokPart, List.filter, htgeT])
        have hmwLoF : isTokHiLeOneBool (mapTok w t) = false := by cases hl : isTokHiLeOneBool (mapTok w t); rfl; exact False.elim (tok_hiLeOne_not_geOne (mapTok_wf w htsp.1) ((isTokHiLeOneBool_iff _).mp hl) hmwGe)
        exact ⟨fun q hq => by rcases List.mem_cons.mp hq with rfl | hr; exact ⟨mapTok_wf w htsp.1, Or.inr hmwGe⟩; exact hspM q hr,
               by simp only [mapTokCtx, List.map, lowTokPart, List.filter, htloF, hmwLoF]; exact hlowM,
               by simp only [mapTokCtx, List.map, highTokPart, List.filter, htgeT, (isTokGeOneBool_iff _).mpr hmwGe]; exact congrArg _ hhighM⟩
  have h1 := hgen c hsp (fun p hp => hlowMap (mapTok w p.1, p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)) hmap_ge; exact ⟨h1.1, h1.2.1, by rw [h1.2.2, hhi, mapTokCtx_shiftUpTokCtxIter_gen w ks kd hT hPcl]⟩
def interleaveTokLowHigh : TokCtx → TokCtx → TokCtx
  | [], _ => []
  | (t, b) :: rest, hiSrc =>
    if isTokHiLeOneBool t then (t, b) :: interleaveTokLowHigh rest hiSrc
    else match hiSrc with | [] => [] | h :: hiRest => h :: interleaveTokLowHigh rest hiRest
theorem interleaveTokLowHigh_spec {F : FanIntv → FanIntv} {c hiSrc : TokCtx} (hsp : SplitTokWF c) (hHiWF : AllTokWF hiSrc) (hHiGe : AllTokGeOne hiSrc) (hHiEq : highTokPart c = mapTokCtxFn (outTokMap (liftIntvMap F)) hiSrc) :
    let c0 := interleaveTokLowHigh c hiSrc
    SplitTokWF c0 ∧ lowTokPart c0 = lowTokPart c ∧ highTokPart c0 = hiSrc ∧
    mapTokCtxFn (outTokMap (liftIntvMap F)) c0 = c := by
  induction c generalizing hiSrc with
  | nil => cases hiSrc with | nil => exact ⟨(fun _ h => nomatch h), rfl, rfl, rfl⟩ | cons _ _ => simp [highTokPart, mapTokCtxFn] at hHiEq
  | cons q rest ih =>
    rcases q with ⟨t, b⟩; have hqsp := hsp (t, b) (List.mem_cons_self ..); have hspR : SplitTokWF rest := fun p hp => hsp p (List.mem_cons_of_mem _ hp)
    cases htl : isTokHiLeOneBool t with
    | true =>
      have htlo := (isTokHiLeOneBool_iff t).mp htl; have htgeF : isTokGeOneBool t = false := by cases hg : isTokGeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hqsp.1 htlo ((isTokGeOneBool_iff t).mp hg))
      obtain ⟨hsp0, hlo0, hhi0, hmap0⟩ := ih hspR hHiWF hHiGe (by simpa [highTokPart, List.filter, htgeF] using hHiEq); have hc0 : interleaveTokLowHigh ((t, b) :: rest) hiSrc = (t, b) :: interleaveTokLowHigh rest hiSrc := by
        change (if isTokHiLeOneBool t then (t, b) :: interleaveTokLowHigh rest hiSrc else _) = _; rw [if_pos htl]
      dsimp only; rw [hc0]; exact ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hqsp; exact hsp0 p hr,
             by simp only [lowTokPart, List.filter, htl]; exact congrArg _ hlo0,
             by simp only [highTokPart, List.filter, htgeF]; exact hhi0,
             by simp only [mapTokCtxFn, List.map, outTokMap_liftIntvMap_of_hiLeOne F htlo.2]; exact congrArg _ hmap0⟩
    | false =>
      have htge : TokGeOne t := by rcases hqsp.2 with h1 | h2; rw [(isTokHiLeOneBool_iff t).mpr h1] at htl; cases htl; exact h2
      have htgeT := (isTokGeOneBool_iff t).mpr htge; cases hiSrc with
      | nil => simp [highTokPart, List.filter, htgeT, mapTokCtxFn] at hHiEq
      | cons h hiRest =>
        rcases h with ⟨H, bh⟩; simp only [highTokPart, List.filter, htgeT, mapTokCtxFn, List.map, List.cons.injEq, Prod.mk.injEq] at hHiEq; rcases hHiEq with ⟨⟨htH, rfl⟩, hHiR⟩
        have hHWF := hHiWF (H, b) (List.mem_cons_self ..); have hHGe := hHiGe (H, b) (List.mem_cons_self ..)
        have hHloF : isTokHiLeOneBool H = false := by cases hl : isTokHiLeOneBool H; rfl; exact False.elim (tok_hiLeOne_not_geOne hHWF ((isTokHiLeOneBool_iff H).mp hl) hHGe)
        obtain ⟨hsp0, hlo0, hhi0, hmap0⟩ := ih hspR (fun p hp => hHiWF p (List.mem_cons_of_mem _ hp)) (fun p hp => hHiGe p (List.mem_cons_of_mem _ hp)) hHiR
        have hc0 : interleaveTokLowHigh ((t, b) :: rest) ((H, b) :: hiRest) = (H, b) :: interleaveTokLowHigh rest hiRest := by
          change (if isTokHiLeOneBool t then _ else (H, b) :: interleaveTokLowHigh rest hiRest) = _; rw [if_neg (by rw [htl]; decide)]
        dsimp only; rw [hc0]; exact ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact ⟨hHWF, Or.inr hHGe⟩; exact hsp0 p hr,
               by simp only [lowTokPart, List.filter, hHloF, htl]; exact hlo0,
               by simp only [highTokPart, List.filter, (isTokGeOneBool_iff H).mpr hHGe]; exact congrArg _ hhi0,
               by simp only [mapTokCtxFn, List.map, htH]; exact congrArg _ hmap0⟩
theorem mapTokCtxFn_outLift_parts {k : Nat} {F : FanIntv → FanIntv} (hG : IntvMapGood (SplitIntvLevels k) F) {c : TokCtx} (hsp : SplitTokWF c) (hlev : AllEffSplitLevels (k + 1) c) :
    SplitTokWF (mapTokCtxFn (outTokMap (liftIntvMap F)) c) ∧
    lowTokPart (mapTokCtxFn (outTokMap (liftIntvMap F)) c) = lowTokPart c ∧
    highTokPart (mapTokCtxFn (outTokMap (liftIntvMap F)) c) = mapTokCtxFn (outTokMap (liftIntvMap F)) (highTokPart c) := by
  induction c with
  | nil => exact ⟨(fun _ h => nomatch h), rfl, rfl⟩
  | cons q r ih =>
    rcases q with ⟨t, b⟩; have ht := hsp (t, b) (List.mem_cons_self ..); have htl := hlev (t, b) (List.mem_cons_self ..)
    obtain ⟨hspR, hloR, hhiR⟩ := ih (fun p hp => hsp p (List.mem_cons_of_mem _ hp)) (fun p hp => hlev p (List.mem_cons_of_mem _ hp)); rcases ht.2 with h1 | hge
    · have htgF : isTokGeOneBool t = false := by cases hg : isTokGeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne ht.1 h1 ((isTokGeOneBool_iff t).mp hg))
      exact ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; dsimp only; rw [outTokMap_liftIntvMap_of_hiLeOne F h1.2]; exact ⟨ht.1, Or.inl h1⟩; exact hspR p hr,
             by simp only [mapTokCtxFn, lowTokPart, List.map, List.filter, outTokMap_liftIntvMap_of_hiLeOne F h1.2, (isTokHiLeOneBool_iff t).mpr h1]; exact congrArg _ hloR,
             by simp only [mapTokCtxFn, highTokPart, List.map, List.filter, outTokMap_liftIntvMap_of_hiLeOne F h1.2, htgF]; exact hhiR⟩
    · have htlF : isTokHiLeOneBool t = false := by cases hl : isTokHiLeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne ht.1 ((isTokHiLeOneBool_iff t).mp hl) hge)
      have hspU : SplitIntvLevels k (unshiftIntv t.eff) := by
        rcases htl.2 with hloE | ⟨_, hsu⟩
        · exact False.elim (intv_hiLeOne_not_geOne ht.1.2 hloE hge.2)
        · exact hsu
      let t' : FanTok := ⟨t.fan, shiftUpIntv (F (unshiftIntv t.eff))⟩; have ht'WF : t'.WF := ⟨ht.1.1, shiftUpIntv_wf (hG.wf _ hspU)⟩; have ht'Ge : TokGeOne t' := ⟨hge.1, shiftUpIntv_geOne _⟩
      have ht'lF : isTokHiLeOneBool ⟨t.fan, shiftUpIntv (F (unshiftIntv t.eff))⟩ = false := by cases hl : isTokHiLeOneBool t'; rfl; exact False.elim (tok_hiLeOne_not_geOne ht'WF ((isTokHiLeOneBool_iff t').mp hl) ht'Ge)
      have ht'gT : isTokGeOneBool ⟨t.fan, shiftUpIntv (F (unshiftIntv t.eff))⟩ = true := (isTokGeOneBool_iff t').mpr ht'Ge
      exact ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; dsimp only; rw [outTokMap_liftIntvMap_of_geOne F ht.1.2 hge.2]; exact ⟨ht'WF, Or.inr ht'Ge⟩; exact hspR p hr,
             by simp only [mapTokCtxFn, lowTokPart, List.map, List.filter, outTokMap_liftIntvMap_of_geOne F ht.1.2 hge.2, ht'lF, htlF]; exact hloR,
             by simp only [mapTokCtxFn, highTokPart, List.map, List.filter, outTokMap_liftIntvMap_of_geOne F ht.1.2 hge.2, ht'gT, (isTokGeOneBool_iff t).mpr hge]; exact congrArg _ hhiR⟩

/-! ### Part 2.2: `UnifiedTokSubIntvSlackCtxCert`, `PNEffAligned`, `GlobalDl0WireScreened`,
                  & `FullAll9SubIntvReachCert` / `FullAll9SubIntvReachInv` -/
structure UnifiedTokSubIntvSlackCtxCert (net : OpNet) where
  Valid      : PortEndpoint → TokCtx → Prop
  eff        : Nat → FanIntv
  slk        : ExactPortSlackCert net
  effOk      : ∀ nd ∈ net.nodes, isFanTag nd.tag → SubIntvOrHighSlack (eff nd.id) nd.fanIntv (portFloor slk.slack (.node nd.id .p0))
  wfCtx      : ∀ ep c, Valid ep c → AllTokWF c
  swapClosed : ∀ ep, DisjTokSwapClosed (Valid ep)
  wireLaw    : ∀ e ∈ net.wires, ∀ c : TokCtx, Valid e.src c ↔ Valid e.dst (mapTokCtx e.weight c)
  fanLaw     : ∀ nd ∈ net.nodes, isFanTag nd.tag → TokFanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) ⟨nd.fanIntv, eff nd.id⟩ Valid
  appLaw     : ∀ nd ∈ net.nodes, nd.tag = .negTag .app → (∀ c, Valid (.node nd.id .p1) c ↔ Valid (.node nd.id .p0) c) ∧ (∀ c, Valid (.node nd.id .p2) c ↔ Valid (.node nd.id .p0) c)
  lamLaw     : ∀ nd ∈ net.nodes, nd.tag = .posTag .lam → (∀ c, Valid (.node nd.id .p2) c ↔ ∃ c0, Valid (.node nd.id .p0) c0 ∧ c = shiftUpTokCtx c0) ∧ ∃ Low : TokCtx → Prop,
                   (∀ cl, Low cl → AllTokHiLeOne cl ∧ AllTokWF cl) ∧
                   DisjTokSwapClosed Low ∧
                   (∀ σ : TokOracle, ∃ cl, TokConsistentWith σ cl ∧ Low cl) ∧
                   (∀ c, Valid (.node nd.id .p1) c ↔ SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ Valid (.node nd.id .p0) c0)
  realizable : ∀ nd ∈ net.nodes, ∀ sl : PortSlot, ∀ σ : TokOracle,
                 ∃ c : TokCtx, TokConsistentWith σ c ∧ Valid (.node nd.id sl) c
theorem unifiedTokSubIntv_tok_disjOrEq {net : OpNet} (U : UnifiedTokSubIntvSlackCtxCert net) {u v : OpNode} {em : OpWire} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0) :
    mapTok em.weight ⟨u.fanIntv, U.eff u.id⟩ = ⟨v.fanIntv, U.eff v.id⟩ ∨
    TokDisj (mapTok em.weight ⟨u.fanIntv, U.eff u.id⟩) ⟨v.fanIntv, U.eff v.id⟩ := by
  obtain ⟨c0, _, hc0⟩ := U.realizable u hu .p0 (fun _ _ => false); obtain ⟨bu, cu, hpopU, _⟩ := (U.fanLaw u hu (Or.inl hut) c0).mp hc0; have hcV : U.Valid (.node v.id .p0) (mapTokCtx em.weight c0) := by
    have hw := (U.wireLaw em hem c0).mp; rw [hsrc, hdst] at hw; exact hw hc0
  obtain ⟨bv, cv, hpopV, _⟩ := (U.fanLaw v hv (Or.inr hvt) (mapTokCtx em.weight c0)).mp hcV; exact popTokCtx_disjOrEq (popTokCtx_mapTokCtx em.weight hpopU) hpopV
def PNEffAligned (net : OpNet) (U : UnifiedTokSubIntvSlackCtxCert net) (uid vid : Nat) : Prop :=
  ∀ u v em,
    findOpNode net.nodes uid = some u →
    findOpNode net.nodes vid = some v →
    net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
    u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
    (em.weight.fwd u.fanPt = v.fanPt ↔ mapIntv em.weight (U.eff uid) = U.eff vid)
def GlobalDl0WireScreened (net : OpNet) (U : UnifiedTokSubIntvSlackCtxCert net) : Prop :=
  ∀ u v : OpNode, ∀ em : OpWire,
    u ∈ net.nodes → v ∈ net.nodes → em ∈ net.wires →
    u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
    em.src = .node u.id .p0 → em.dst = .node v.id .p0 →
    v.dl = 0 →
    (∃ bu : PosRat, u.betaPt = some bu ∧ v.fanPt ≤ em.weight.fwd bu) ∧
    IntvDisjoint (mapIntv em.weight (U.eff u.id)) (U.eff v.id)

/-- **STRENGTHENED GLOBAL REACHABLE-NET INVARIANT (`FullAll9SubIntvReachCert net`)**:
    Strengthens Sprint 67D2's `GlobalSubIntvReachCert` with provenance-paired `FanTok = ⟨fanIntv, eff⟩`
    contexts (`UnifiedTokSubIntvSlackCtxCert`) and Cartier-Foata trace-monoid `TokSwapEquiv` stacks,
    completely eliminating Sprint 67D2's single-`Phi` obstruction on `D(D I)` Step 1 (`NonLinearLowDl0`)! -/
structure FullAll9SubIntvReachCert (net : OpNet) where
  freshWF   : OpNetFreshWF net
  towerCons : FanTowerConsistent net
  posDupLam : PosFanHasDupLam net
  pol       : PortEndpoint → Bool
  polRoot   : pol .root = false
  polNode   : ∀ nd ∈ net.nodes, ∀ sl : PortSlot, pol (.node nd.id sl) = isPosPort nd.tag sl
  polWire   : ∀ e ∈ net.wires, pol e.src = true ∧ pol e.dst = false
  U         : UnifiedTokSubIntvSlackCtxCert net
def FullAll9SubIntvReachInv (net : OpNet) : Prop := Nonempty (FullAll9SubIntvReachCert net)

/-! ============================================================================
    SECTION 3: HEADLINE (a) (`theorem_translateOpNet_fullAll9Inv`)
             & HEADLINE (c) (`theorem_fullAll9Inv_discharges_pnEffAligned_and_dl0Screened`)
    ============================================================================ -/
private structure CompileFullInv (st : OpCompileState) (V : PortEndpoint → TokCtx → Prop)
    (slk : PortEndpoint → Nat) (pol : PortEndpoint → Bool) : Prop where
  idLt       : ∀ nd ∈ st.nodes, nd.id < st.nextId
  nodup      : ∀ u ∈ st.nodes, ∀ v ∈ st.nodes, u.id = v.id → u = v
  noSock     : ∀ e ∈ st.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt     : ∀ e ∈ st.wires, (∀ id sl, e.src = .node id sl → id < st.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < st.nextId)
  noPosF     : ∀ nd ∈ st.nodes, nd.tag ≠ .posTag .dupPos
  fanId      : ∀ nd ∈ st.nodes, isFanTag nd.tag → nd.fanWire = PosHomeo.id ∧ nd.baseJ = 0 ∧ nd.tower = []
  polRoot    : pol .root = false
  polNode    : ∀ nd ∈ st.nodes, ∀ sl, pol (.node nd.id sl) = isPosPort nd.tag sl
  polWire    : ∀ e ∈ st.wires, pol e.src = true ∧ pol e.dst = false
  wireSlack  : ∀ e ∈ st.wires, e.weight.fwd (portFloor slk e.src) = portFloor slk e.dst
  fanSlack   : ∀ nd ∈ st.nodes, isFanTag nd.tag → slk (.node nd.id .p1) = slk (.node nd.id .p0) ∧ slk (.node nd.id .p2) = slk (.node nd.id .p0)
  appSlack   : ∀ nd ∈ st.nodes, nd.tag = .negTag .app → slk (.node nd.id .p1) = slk (.node nd.id .p0) ∧ slk (.node nd.id .p2) = slk (.node nd.id .p0)
  lamSlack   : ∀ nd ∈ st.nodes, nd.tag = .posTag .lam → slk (.node nd.id .p1) = slk (.node nd.id .p0) + 1 ∧ slk (.node nd.id .p2) = slk (.node nd.id .p0) + 1
  wfCtx      : ∀ ep c, V ep c → AllTokWF c
  swapClosed : ∀ ep, DisjTokSwapClosed (V ep)
  wireLaw    : ∀ e ∈ st.wires, ∀ c : TokCtx, V e.src c ↔ V e.dst (mapTokCtx e.weight c)
  fanLaw     : ∀ nd ∈ st.nodes, isFanTag nd.tag → TokFanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) ⟨nd.fanIntv, nd.fanIntv⟩ V
  appLaw     : ∀ nd ∈ st.nodes, nd.tag = .negTag .app → (∀ c, V (.node nd.id .p1) c ↔ V (.node nd.id .p0) c) ∧ (∀ c, V (.node nd.id .p2) c ↔ V (.node nd.id .p0) c)
  lamLaw     : ∀ nd ∈ st.nodes, nd.tag = .posTag .lam → (∀ c, V (.node nd.id .p2) c ↔ ∃ c0, V (.node nd.id .p0) c0 ∧ c = shiftUpTokCtx c0) ∧ ∃ Low : TokCtx → Prop,
                   (∀ cl, Low cl → AllTokHiLeOne cl ∧ AllTokWF cl) ∧ DisjTokSwapClosed Low ∧
                   (∀ σ, ∃ cl, TokConsistentWith σ cl ∧ Low cl) ∧
                   (∀ c, V (.node nd.id .p1) c ↔ SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ V (.node nd.id .p0) c0)
  realizable : ∀ nd ∈ st.nodes, ∀ sl, ∀ σ, ∃ c, TokConsistentWith σ c ∧ V (.node nd.id sl) c
private def setNodeFn {α : Type} (g : PortEndpoint → α) (nid : Nat) (f : PortSlot → α) : PortEndpoint → α
  | .node id sl => if id = nid then f sl else g (.node id sl) | ep => g ep
private theorem setNodeFn_old {α : Type} (g : PortEndpoint → α) (nid : Nat) (f : PortSlot → α) {ep : PortEndpoint} (h : ∀ sl, ep ≠ .node nid sl) : setNodeFn g nid f ep = g ep := by
  cases ep with
  | root => rfl | sock _ => rfl | node id sl => change (if id = nid then f sl else g (.node id sl)) = g (.node id sl); have hne : id ≠ nid := fun heq => h sl (by rw [heq]); simp [hne]
private def EmptyTokCtx (c : TokCtx) : Prop := c = []
private theorem emptyTokCtx_wf : ∀ c, EmptyTokCtx c → AllTokWF c := fun _ hc _ h => by rw [hc] at h; cases h
private theorem emptyTokCtx_swap : DisjTokSwapClosed EmptyTokCtx := fun a _ _ _ _ _ _ h => by cases a <;> simp [EmptyTokCtx] at h
private theorem emptyTokCtx_real : ∀ σ, ∃ c, TokConsistentWith σ c ∧ EmptyTokCtx c := fun _ => ⟨[], trivial, rfl⟩
private def UnitChainTokCtx : Nat → TokCtx → Prop
  | 0, c => c = [] | k + 1, c => ∃ b : Bool, ∃ c' : TokCtx, c = (FanTok.unit, b) :: c' ∧ (if b then UnitChainTokCtx k c' else c' = [])
private theorem unitChainTokCtx_allUnit (k : Nat) : ∀ c, UnitChainTokCtx k c → ∀ p ∈ c, p.1 = FanTok.unit := by
  induction k with
  | zero => intro c hc _ h; rw [hc] at h; cases h
  | succ m ih =>
    intro c hc p hp; rcases hc with ⟨b, c', rfl, hc'⟩; rcases List.mem_cons.mp hp with rfl | hr
    · rfl
    · cases b with | false => rw [hc'] at hr; cases hr | true => exact ih c' hc' p hr
private theorem unitChainTokCtx_wf_hiLeOne (k : Nat) : ∀ c, UnitChainTokCtx k c → AllTokHiLeOne c ∧ AllTokWF c := by
  intro c hc; have hu := unitChainTokCtx_allUnit k c hc; exact ⟨fun p hp => by rw [hu p hp]; exact ⟨PosRat.le_refl _, PosRat.le_refl _⟩,
         fun p hp => by rw [hu p hp]; exact FanTok.unit_wf⟩
private theorem unitChainTokCtx_swap (k : Nat) : DisjTokSwapClosed (UnitChainTokCtx k) := by
  intro a d t1 t2 b1 b2 hdisj h; have hu := unitChainTokCtx_allUnit k _ h; have ht1 : t1 = FanTok.unit := hu (t1, b1) (List.mem_append_right _ (List.mem_cons_self ..))
  have ht2 : t2 = FanTok.unit := hu (t2, b2) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))); subst ht1; subst ht2; exact False.elim (tokDisj_irrefl FanTok.unit_wf hdisj)
private theorem unitChainTokCtx_real (k : Nat) : ∀ σ : TokOracle, ∃ c, TokConsistentWith σ c ∧ UnitChainTokCtx k c := by
  induction k with
  | zero => intro _; exact ⟨[], trivial, rfl⟩
  | succ m ih =>
    intro σ; cases hb : σ FanTok.unit 0 with
    | false => exact ⟨[(FanTok.unit, false)], ⟨hb.symm, trivial⟩, false, [], rfl, rfl⟩ | true => obtain ⟨c', hcon', huc'⟩ := ih (tailTokOracle FanTok.unit σ); exact ⟨(FanTok.unit, true) :: c', ⟨hb.symm, hcon'⟩, true, c', rfl, huc'⟩
private theorem unitChainTokCtx_popGate (k : Nat) (c : TokCtx) : UnitChainTokCtx (k + 1) c ↔ ∃ b c', PopTokCtx FanTok.unit b c c' ∧ (if b then UnitChainTokCtx k c' else c' = []) := by
  constructor
  · rintro ⟨b, c', rfl, hc'⟩; exact ⟨b, c', PopTokCtx.here c', hc'⟩
  · rintro ⟨b, c', hpop, hc'⟩
    cases hpop with
    | here => exact ⟨b, c', rfl, hc'⟩
    | skip u b' hdisj _ =>
      have hu : u = FanTok.unit := by cases b with | false => cases hc' | true => exact unitChainTokCtx_allUnit k _ hc' (u, b') (List.mem_cons_self ..)
      subst hu; exact False.elim (tokDisj_irrefl FanTok.unit_wf hdisj)
private theorem addNode_compileFullInv (st : OpCompileState) (V : PortEndpoint → TokCtx → Prop) (slk : PortEndpoint → Nat) (pol : PortEndpoint → Bool)
    (hI : CompileFullInv st V slk pol) (tag : NodeTag) (orig : Nat) (fV : PortSlot → TokCtx → Prop) (fS : PortSlot → Nat)
    (hwf : ∀ sl c, fV sl c → AllTokWF c) (hsw : ∀ sl, DisjTokSwapClosed (fV sl)) (hreal : ∀ sl σ, ∃ c, TokConsistentWith σ c ∧ fV sl c)
    (hFS : isFanTag tag → fS .p1 = fS .p0 ∧ fS .p2 = fS .p0) (hAS : tag = .negTag .app → fS .p1 = fS .p0 ∧ fS .p2 = fS .p0)
    (hLS : tag = .posTag .lam → fS .p1 = fS .p0 + 1 ∧ fS .p2 = fS .p0 + 1)
    (hF : isFanTag tag → ∀ c, fV .p0 c ↔ ∃ b c', PopTokCtx FanTok.unit b c c' ∧ fV (if b then .p2 else .p1) c')
    (hA : tag = .negTag .app → (∀ c, fV .p1 c ↔ fV .p0 c) ∧ (∀ c, fV .p2 c ↔ fV .p0 c)) (hL : tag = .posTag .lam → (∀ c, fV .p2 c ↔ ∃ c0, fV .p0 c0 ∧ c = shiftUpTokCtx c0) ∧
      ∃ Low : TokCtx → Prop, (∀ cl, Low cl → AllTokHiLeOne cl ∧ AllTokWF cl) ∧ DisjTokSwapClosed Low ∧ (∀ σ, ∃ cl, TokConsistentWith σ cl ∧ Low cl) ∧
        (∀ c, fV .p1 c ↔ SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ fV .p0 c0)) (hNP : tag ≠ .posTag .dupPos) :
    let res := st.addNode tag orig; let V' := setNodeFn V st.nextId fV; let slk' := setNodeFn slk st.nextId fS; let pol' := setNodeFn pol st.nextId (isPosPort tag)
    CompileFullInv res.1 V' slk' pol' ∧
    (∀ id < st.nextId, ∀ sl, V' (.node id sl) = V (.node id sl) ∧ slk' (.node id sl) = slk (.node id sl) ∧ pol' (.node id sl) = pol (.node id sl)) ∧
    (V' .root = V .root ∧ slk' .root = slk .root ∧ pol' .root = pol .root) ∧
    st.nextId < res.1.nextId := by
  dsimp only [OpCompileState.addNode]; have holdV : ∀ id < st.nextId, ∀ sl, setNodeFn V st.nextId fV (.node id sl) = V (.node id sl) := fun id hid sl => setNodeFn_old V st.nextId fV (fun _ h => by cases h; omega)
  have holdS : ∀ id < st.nextId, ∀ sl, setNodeFn slk st.nextId fS (.node id sl) = slk (.node id sl) := fun id hid sl => setNodeFn_old slk st.nextId fS (fun _ h => by cases h; omega)
  have holdP : ∀ id < st.nextId, ∀ sl, setNodeFn pol st.nextId (isPosPort tag) (.node id sl) = pol (.node id sl) := fun id hid sl => setNodeFn_old pol st.nextId (isPosPort tag) (fun _ h => by cases h; omega)
  have hneEp : ∀ {α : Type} (g : PortEndpoint → α) (f : PortSlot → α) (ep : PortEndpoint),
      (∀ id sl, ep = .node id sl → id < st.nextId) → setNodeFn g st.nextId f ep = g ep :=
    fun g f ep hep => setNodeFn_old g st.nextId f (fun sl heq => by have := hep st.nextId sl heq; omega)
  refine ⟨⟨?_, ?_, hI.noSock, ?_, ?_, ?_, hI.polRoot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          fun id hid sl => ⟨holdV id hid sl, holdS id hid sl, holdP id hid sl⟩, ⟨rfl, rfl, rfl⟩, by omega⟩
  · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h; dsimp only; omega; have := hI.idLt nd h; dsimp only; omega
  · intro a ha b hb heq; rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · have := hI.idLt b hb'; dsimp only at heq; exfalso; omega
    · have := hI.idLt a ha'; dsimp only at heq; exfalso; omega
    · exact hI.nodup a ha' b hb' heq
  · intro e he; exact ⟨fun id sl h => by have := (hI.wireLt e he).1 id sl h; dsimp only; omega,
                       fun id sl h => by have := (hI.wireLt e he).2 id sl h; dsimp only; omega⟩
  · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h; exact hNP; exact hI.noPosF nd h
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h; exact ⟨rfl, rfl, rfl⟩; exact hI.fanId nd h ht
  · intro nd hnd sl; rcases List.mem_cons.mp hnd with rfl | h
    · simp [setNodeFn]
    · rw [holdP _ (hI.idLt nd h)]; exact hI.polNode nd h sl
  · intro e he; rw [hneEp pol _ e.src (hI.wireLt e he).1, hneEp pol _ e.dst (hI.wireLt e he).2]; exact hI.polWire e he
  · intro e he; unfold portFloor; rw [hneEp slk _ e.src (hI.wireLt e he).1, hneEp slk _ e.dst (hI.wireLt e he).2]; exact hI.wireSlack e he
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeFn, ↓reduceIte]; exact hFS ht
    · rw [holdS _ (hI.idLt nd h), holdS _ (hI.idLt nd h), holdS _ (hI.idLt nd h)]; exact hI.fanSlack nd h ht
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeFn, ↓reduceIte]; exact hAS ht
    · rw [holdS _ (hI.idLt nd h), holdS _ (hI.idLt nd h), holdS _ (hI.idLt nd h)]; exact hI.appSlack nd h ht
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeFn, ↓reduceIte]; exact hLS ht
    · rw [holdS _ (hI.idLt nd h), holdS _ (hI.idLt nd h), holdS _ (hI.idLt nd h)]; exact hI.lamSlack nd h ht
  · intro ep c hc; cases ep with
    | root => exact hI.wfCtx .root c hc | sock k => exact hI.wfCtx (.sock k) c hc | node id sl => dsimp only [setNodeFn] at hc; split at hc; exact hwf sl c hc; exact hI.wfCtx _ c hc
  · intro ep; cases ep with
    | root => exact hI.swapClosed .root | sock k => exact hI.swapClosed (.sock k) | node id sl => dsimp only [setNodeFn]; split; exact hsw sl; exact hI.swapClosed _
  · intro e he c; rw [hneEp V _ e.src (hI.wireLt e he).1, hneEp V _ e.dst (hI.wireLt e he).2]; exact hI.wireLaw e he c
  · intro nd hnd ht c; rcases List.mem_cons.mp hnd with rfl | h
    · dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl, dupLamCount]; have h0 : barrierPt PosHomeo.id 0 = none := by unfold barrierPt; simp
      rw [show (⟨⟨barrierPt PosHomeo.id 0, PosHomeo.id.fwd PosRat.one⟩, ⟨barrierPt PosHomeo.id 0, PosHomeo.id.fwd PosRat.one⟩⟩ : FanTok) = FanTok.unit by rw [h0]; rfl]
      simp only [setNodeFn, ↓reduceIte]; simpa [Bool.apply_cond] using hF ht c
    · have hite : ∀ b : Bool, setNodeFn V st.nextId fV (if b then .node nd.id .p2 else .node nd.id .p1) =
          V (if b then .node nd.id .p2 else .node nd.id .p1) := fun b => by cases b <;> exact holdV _ (hI.idLt nd h) _
      simp only [holdV _ (hI.idLt nd h) .p0, hite]; exact hI.fanLaw nd h ht c
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeFn, ↓reduceIte]; exact hA ht
    · have hA0 := hI.appLaw nd h ht; exact ⟨fun c => by rw [holdV _ (hI.idLt nd h), holdV _ (hI.idLt nd h)]; exact hA0.1 c,
             fun c => by rw [holdV _ (hI.idLt nd h), holdV _ (hI.idLt nd h)]; exact hA0.2 c⟩
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeFn, ↓reduceIte]; exact hL ht
    · obtain ⟨h2, Low, hLow⟩ := hI.lamLaw nd h ht; refine ⟨fun c => by rw [holdV _ (hI.idLt nd h), holdV _ (hI.idLt nd h)]; exact h2 c, Low, hLow.1, hLow.2.1, hLow.2.2.1,
              fun c => by rw [holdV _ (hI.idLt nd h), holdV _ (hI.idLt nd h)]; exact hLow.2.2.2 c⟩
  · intro nd hnd sl σ; rcases List.mem_cons.mp hnd with rfl | h
    · simp only [setNodeFn, ↓reduceIte]; exact hreal sl σ
    · rw [holdV _ (hI.idLt nd h)]; exact hI.realizable nd h sl σ
private theorem addWire_compileFullInv (st : OpCompileState) (V : PortEndpoint → TokCtx → Prop) (slk : PortEndpoint → Nat) (pol : PortEndpoint → Bool)
    (hI : CompileFullInv st V slk pol) (src dst : PortEndpoint) (w : PosHomeo) (hnsS : ∀ k, src ≠ .sock k) (hnsD : ∀ k, dst ≠ .sock k)
    (hltS : ∀ id sl, src = .node id sl → id < st.nextId) (hltD : ∀ id sl, dst = .node id sl → id < st.nextId)
    (hpolS : pol src = true) (hpolD : pol dst = false) (hslkW : w.fwd (portFloor slk src) = portFloor slk dst)
    (hwlaw : ∀ c, V src c ↔ V dst (mapTokCtx w c)) :
    CompileFullInv (st.addWire src dst w) V slk pol :=
  ⟨hI.idLt, hI.nodup,
   fun e he k => by rcases List.mem_cons.mp he with rfl | h; exact ⟨hnsS k, hnsD k⟩; exact hI.noSock e h k,
   fun e he => by rcases List.mem_cons.mp he with rfl | h; exact ⟨hltS, hltD⟩; exact hI.wireLt e h,
   hI.noPosF, hI.fanId, hI.polRoot, hI.polNode,
   fun e he => by rcases List.mem_cons.mp he with rfl | h; exact ⟨hpolS, hpolD⟩; exact hI.polWire e h,
   fun e he => by rcases List.mem_cons.mp he with rfl | h; exact hslkW; exact hI.wireSlack e h,
   hI.fanSlack, hI.appSlack, hI.lamSlack, hI.wfCtx, hI.swapClosed,
   fun e he c => by rcases List.mem_cons.mp he with rfl | h; exact hwlaw c; exact hI.wireLaw e h c,
   hI.fanLaw, hI.appLaw, hI.lamLaw, hI.realizable⟩
private theorem wireVarUsesOp_compileFullInv (d : Nat) (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : OpCompileState)
    (V : PortEndpoint → TokCtx → Prop) (slk : PortEndpoint → Nat) (pol : PortEndpoint → Bool) (hI : CompileFullInv st V slk pol)
    (hsrcS : ∀ k, srcEp ≠ .sock k) (hsrcL : ∀ id sl, srcEp = .node id sl → id < st.nextId) (hsrcV : V srcEp = UnitChainTokCtx (uses.length - 1))
    (hsrcSlk : slk srcEp = d) (hsrcPol : pol srcEp = true) (huses : ∀ p ∈ uses, (∀ k, p.1 ≠ .sock k) ∧ (∀ id sl, p.1 = .node id sl → id < st.nextId) ∧ V p.1 = EmptyTokCtx ∧ slk p.1 = d + p.2 ∧ pol p.1 = false) :
    ∃ (V' : PortEndpoint → TokCtx → Prop) (slk' : PortEndpoint → Nat) (pol' : PortEndpoint → Bool),
      let st' := wireVarUsesOp srcEp uses st
      CompileFullInv st' V' slk' pol' ∧ st.nextId ≤ st'.nextId ∧
      (∀ id < st.nextId, ∀ sl, V' (.node id sl) = V (.node id sl) ∧ slk' (.node id sl) = slk (.node id sl) ∧ pol' (.node id sl) = pol (.node id sl)) ∧
      (V' .root = V .root ∧ slk' .root = slk .root ∧ pol' .root = pol .root) := by
  induction uses generalizing srcEp st V slk pol with
  | nil =>
    dsimp only [wireVarUsesOp]; have h1 := addNode_compileFullInv st V slk pol hI (.negTag .eraNeg) 0 (fun _ => EmptyTokCtx) (fun _ => d)
      (fun _ => emptyTokCtx_wf) (fun _ => emptyTokCtx_swap) (fun _ => emptyTokCtx_real) (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun h => by cases h)
      (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun h => by cases h) (by decide)
    let st1 := (st.addNode (.negTag .eraNeg) 0).1; let V1 := setNodeFn V st.nextId (fun _ => EmptyTokCtx); let S1 := setNodeFn slk st.nextId (fun _ => d)
    let P1 := setNodeFn pol st.nextId (isPosPort (.negTag .eraNeg)); have hneS : ∀ sl, srcEp ≠ .node st.nextId sl := fun sl heq => by have := hsrcL _ sl heq; omega
    have hsrcV1 : V1 srcEp = EmptyTokCtx := by dsimp only [V1]; rw [setNodeFn_old V st.nextId _ hneS, hsrcV]; rfl
    have hsrcS1 : S1 srcEp = d := by dsimp only [S1]; rw [setNodeFn_old slk st.nextId _ hneS, hsrcSlk]
    have hsrcP1 : P1 srcEp = true := by dsimp only [P1]; rw [setNodeFn_old pol st.nextId _ hneS, hsrcPol]
    have h2 := addWire_compileFullInv st1 V1 S1 P1 h1.1 srcEp (.node st.nextId .p0) PosHomeo.id
      hsrcS (fun _ h => by cases h) (fun id sl h => Nat.lt_trans (hsrcL id sl h) h1.2.2.2)
      (fun id sl h => by cases h; exact h1.2.2.2) hsrcP1 (by simp [P1, setNodeFn, isPosPort])
      (by unfold portFloor; simp [PosHomeo.id, hsrcS1, S1, setNodeFn])
      (fun c => by rw [mapTokCtx_id, hsrcV1]; simp [V1, setNodeFn])
    exact ⟨V1, S1, P1, h2, Nat.le_of_lt h1.2.2.2, h1.2.1, h1.2.2.1⟩
  | cons u rest ih =>
    rcases u with ⟨ep1, k1⟩; cases rest with
    | nil =>
      dsimp only [wireVarUsesOp]; have hu := huses (ep1, k1) (List.mem_cons_self ..); have hsrc0 : V srcEp = EmptyTokCtx := by rw [hsrcV]; rfl
      have h2 := addWire_compileFullInv st V slk pol hI srcEp ep1 (iterateHomeo genx k1)
        hsrcS hu.1 hsrcL hu.2.1 hsrcPol hu.2.2.2.2
        (by unfold portFloor; rw [hsrcSlk, hu.2.2.2.1]; exact iterateHomeo_genx_addNat k1 d (PosRat.le_refl PosRat.one))
        (fun c => by rw [hsrc0, hu.2.2.1]; unfold EmptyTokCtx; exact ⟨fun h => by rw [h]; rfl, fun h => by cases c with | nil => rfl | cons _ _ => simp [mapTokCtx] at h⟩)
      exact ⟨V, slk, pol, h2, Nat.le_refl _, fun _ _ _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
    | cons u2 rest2 =>
      dsimp only [wireVarUsesOp]; have hu1 := huses (ep1, k1) (List.mem_cons_self ..); let lenR := (u2 :: rest2).length; have hlenEq : ((ep1, k1) :: u2 :: rest2).length - 1 = (lenR - 1) + 1 := by simp [lenR]
      let fN : PortSlot → TokCtx → Prop := fun sl => match sl with
        | .p0 => UnitChainTokCtx ((lenR - 1) + 1) | .p1 => EmptyTokCtx | .p2 => UnitChainTokCtx (lenR - 1)
      have h1 := addNode_compileFullInv st V slk pol hI (.negTag .dupNeg) st.nextOrigin fN (fun _ => d)
        (fun sl => by cases sl with | p0 => exact fun c h => (unitChainTokCtx_wf_hiLeOne _ c h).2 | p1 => exact emptyTokCtx_wf | p2 => exact fun c h => (unitChainTokCtx_wf_hiLeOne _ c h).2)
        (fun sl => by cases sl with | p0 => exact unitChainTokCtx_swap _ | p1 => exact emptyTokCtx_swap | p2 => exact unitChainTokCtx_swap _)
        (fun sl => by cases sl with | p0 => exact unitChainTokCtx_real _ | p1 => exact emptyTokCtx_real | p2 => exact unitChainTokCtx_real _) (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) (fun h => by cases h)
        (fun _ c => by simpa [fN, Bool.apply_cond, EmptyTokCtx] using unitChainTokCtx_popGate (lenR - 1) c) (fun h => by cases h) (fun h => by cases h) (by decide)
      let st1 := (st.addNode (.negTag .dupNeg) st.nextOrigin).1; let V1 := setNodeFn V st.nextId fN; let S1 := setNodeFn slk st.nextId (fun _ => d)
      let P1 := setNodeFn pol st.nextId (isPosPort (.negTag .dupNeg)); have hneS : ∀ sl, srcEp ≠ .node st.nextId sl := fun sl heq => by have := hsrcL _ sl heq; omega
      have hne1 : ∀ sl, ep1 ≠ .node st.nextId sl := fun sl heq => by have := hu1.2.1 _ sl heq; omega
      have hsrcV1 : V1 srcEp = UnitChainTokCtx ((lenR - 1) + 1) := by dsimp only [V1]; rw [setNodeFn_old V st.nextId _ hneS, hsrcV, hlenEq]
      have hsrcS1 : S1 srcEp = d := by dsimp only [S1]; rw [setNodeFn_old slk st.nextId _ hneS, hsrcSlk]
      have hsrcP1 : P1 srcEp = true := by dsimp only [P1]; rw [setNodeFn_old pol st.nextId _ hneS, hsrcPol]
      have hep1V : V1 ep1 = EmptyTokCtx := by dsimp only [V1]; rw [setNodeFn_old V st.nextId _ hne1, hu1.2.2.1]
      have hep1S : S1 ep1 = d + k1 := by dsimp only [S1]; rw [setNodeFn_old slk st.nextId _ hne1, hu1.2.2.2.1]
      have hep1P : P1 ep1 = false := by dsimp only [P1]; rw [setNodeFn_old pol st.nextId _ hne1, hu1.2.2.2.2]
      have h2 := addWire_compileFullInv st1 V1 S1 P1 h1.1 srcEp (.node st.nextId .p0) PosHomeo.id
        hsrcS (fun _ h => by cases h) (fun id sl h => Nat.lt_trans (hsrcL id sl h) h1.2.2.2)
        (fun id sl h => by cases h; exact h1.2.2.2) hsrcP1 (by simp [P1, setNodeFn, isPosPort])
        (by unfold portFloor; simp [PosHomeo.id, hsrcS1, S1, setNodeFn])
        (fun c => by rw [mapTokCtx_id, hsrcV1]; simp [V1, setNodeFn, fN])
      have h3 := addWire_compileFullInv _ V1 S1 P1 h2 (.node st.nextId .p1) ep1 (iterateHomeo genx k1)
        (fun _ h => by cases h) hu1.1 (fun id sl h => by cases h; exact h1.2.2.2)
        (fun id sl h => Nat.lt_trans (hu1.2.1 id sl h) h1.2.2.2) (by simp [P1, setNodeFn, isPosPort]) hep1P
        (by unfold portFloor; simp only [S1, setNodeFn, ↓reduceIte, hep1S]; exact iterateHomeo_genx_addNat k1 d (PosRat.le_refl PosRat.one))
        (fun c => by rw [hep1V]; simp only [V1, setNodeFn, ↓reduceIte, fN, EmptyTokCtx]; exact ⟨fun h => by rw [h]; rfl, fun h => by cases c with | nil => rfl | cons _ _ => simp [mapTokCtx] at h⟩)
      have hrec := ih (.node st.nextId .p2) _ V1 S1 P1 h3
        (fun _ h => by cases h) (fun id sl h => by cases h; exact h1.2.2.2)
        (by simp [V1, setNodeFn, fN, lenR]) (by simp [S1, setNodeFn]) (by simp [P1, setNodeFn, isPosPort])
        (by
          intro p hp; have hp0 := huses p (List.mem_cons_of_mem _ hp); have hnep : ∀ sl, p.1 ≠ .node st.nextId sl := fun sl heq => by have := hp0.2.1 _ sl heq; omega
          exact ⟨hp0.1, fun id sl h => Nat.lt_trans (hp0.2.1 id sl h) h1.2.2.2,
                 by dsimp only [V1]; rw [setNodeFn_old V st.nextId _ hnep, hp0.2.2.1],
                 by dsimp only [S1]; rw [setNodeFn_old slk st.nextId _ hnep, hp0.2.2.2.1],
                 by dsimp only [P1]; rw [setNodeFn_old pol st.nextId _ hnep, hp0.2.2.2.2]⟩)
      rcases hrec with ⟨VF, SF, PF, hIF, hleF, holdF, hrootF⟩; refine ⟨VF, SF, PF, hIF, Nat.le_trans (Nat.le_of_lt h1.2.2.2) hleF, ?_,
              ⟨hrootF.1.trans h1.2.2.1.1, hrootF.2.1.trans h1.2.2.1.2.1, hrootF.2.2.trans h1.2.2.1.2.2⟩⟩
      intro id hid sl; have hF := holdF id (Nat.lt_trans hid h1.2.2.2) sl; have hO := h1.2.1 id hid sl; exact ⟨hF.1.trans hO.1, hF.2.1.trans hO.2.1, hF.2.2.trans hO.2.2⟩
private theorem compileOpRec_compileFullInv (t : UTLC) : ∀ (d : Nat) (st : OpCompileState) (V : PortEndpoint → TokCtx → Prop) (slk : PortEndpoint → Nat) (pol : PortEndpoint → Bool), CompileFullInv st V slk pol →
      ∃ (V' : PortEndpoint → TokCtx → Prop) (slk' : PortEndpoint → Nat) (pol' : PortEndpoint → Bool),
        let res := compileOpRec t st
        CompileFullInv res.2.2 V' slk' pol' ∧ st.nextId ≤ res.2.2.nextId ∧
        (∀ id < st.nextId, ∀ sl, V' (.node id sl) = V (.node id sl) ∧ slk' (.node id sl) = slk (.node id sl) ∧ pol' (.node id sl) = pol (.node id sl)) ∧
        (V' .root = V .root ∧ slk' .root = slk .root ∧ pol' .root = pol .root) ∧
        (∀ ep, res.1 = .port ep → (∀ k, ep ≠ .sock k) ∧ (∀ id sl, ep = .node id sl → id < res.2.2.nextId) ∧ V' ep = EmptyTokCtx ∧ slk' ep = d ∧ pol' ep = true) ∧
        (∀ e ∈ res.2.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < res.2.2.nextId) ∧ V' e.2.1 = EmptyTokCtx ∧ slk' e.2.1 = d + e.2.2 ∧ pol' e.2.1 = false) := by
  induction t with
  | var k =>
    intro d st V slk pol hI; exact ⟨V, slk, pol, hI, Nat.le_refl _, fun _ _ _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
           (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | lam body ih =>
    intro d st V slk pol hI; dsimp only [compileOpRec, OpCompileState.addNode]
    let st1 : OpCompileState := { nodes := ⟨st.nextId, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: st.nodes, wires := st.wires, nextId := st.nextId + 1, nextOrigin := st.nextOrigin }; let resB := compileOpRec body st1
    let p3 := match resB.1 with
      | .port ep => (resB.2.1, resB.2.2.addWire ep (.node st.nextId .p2) PosHomeo.id) | .var k => ((k, .node st.nextId .p2, 0) :: resB.2.1, resB.2.2)
    let boundUses := p3.1.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none); let kDepth := boundUses.length - 1
    let fL : PortSlot → TokCtx → Prop := fun sl => match sl with | .p0 => EmptyTokCtx | .p1 => UnitChainTokCtx kDepth | .p2 => EmptyTokCtx
    let fS : PortSlot → Nat := fun sl => match sl with | .p0 => d | .p1 => d + 1 | .p2 => d + 1
    have hL_lam : (∀ c, fL .p2 c ↔ ∃ c0, fL .p0 c0 ∧ c = shiftUpTokCtx c0) ∧ ∃ Low : TokCtx → Prop,
          (∀ cl, Low cl → AllTokHiLeOne cl ∧ AllTokWF cl) ∧ DisjTokSwapClosed Low ∧
          (∀ σ, ∃ cl, TokConsistentWith σ cl ∧ Low cl) ∧
          (∀ c, fL .p1 c ↔ SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ fL .p0 c0) := by
      refine ⟨fun c => by simp only [fL, EmptyTokCtx]; exact ⟨fun h => ⟨[], rfl, by rw [h]; rfl⟩, fun ⟨_, h1, h2⟩ => by rw [h1] at h2; exact h2⟩,
        UnitChainTokCtx kDepth, unitChainTokCtx_wf_hiLeOne kDepth, unitChainTokCtx_swap kDepth, unitChainTokCtx_real kDepth, ?_⟩
      intro c; dsimp only [fL, EmptyTokCtx]; constructor
      · intro hc; have hwh := unitChainTokCtx_wf_hiLeOne kDepth c hc; exact ⟨fun p hp => ⟨hwh.2 p hp, Or.inl (hwh.1 p hp)⟩, by rw [lowTokPart_of_allTokHiLeOne hwh.1]; exact hc,
               [], by rw [highTokPart_of_allTokHiLeOne hwh.2 hwh.1]; rfl, rfl⟩
      · rintro ⟨hsp, hlow, c0, hhi, rfl⟩
        have hallLow : AllTokHiLeOne c := fun p hp => by rcases (hsp p hp).2 with h1 | h2; exact h1; have hm : p ∈ highTokPart c := List.mem_filter.mpr ⟨hp, (isTokGeOneBool_iff p.1).mpr h2⟩; rw [hhi] at hm; cases hm
        rwa [lowTokPart_of_allTokHiLeOne hallLow] at hlow
    have h1 := addNode_compileFullInv st V slk pol hI (.posTag .lam) 0 fL fS
      (fun sl => by cases sl with | p0 => exact emptyTokCtx_wf | p1 => exact fun c h => (unitChainTokCtx_wf_hiLeOne kDepth c h).2 | p2 => exact emptyTokCtx_wf)
      (fun sl => by cases sl with | p0 => exact emptyTokCtx_swap | p1 => exact unitChainTokCtx_swap kDepth | p2 => exact emptyTokCtx_swap)
      (fun sl => by cases sl with | p0 => exact emptyTokCtx_real | p1 => exact unitChainTokCtx_real kDepth | p2 => exact emptyTokCtx_real) (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩)
      (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun _ => hL_lam) (by decide)
    let V1 := setNodeFn V st.nextId fL; let S1 := setNodeFn slk st.nextId fS; let P1 := setNodeFn pol st.nextId (isPosPort (.posTag .lam)); rcases ih (d + 1) st1 V1 S1 P1 h1.1 with ⟨V2, S2, P2, hI2, hle2, hold2, hroot2, hplug2, henv2⟩
    have hlid_lt2 : st.nextId < resB.2.2.nextId := Nat.lt_of_lt_of_le h1.2.2.2 hle2
    have h2_lid : ∀ sl, V2 (.node st.nextId sl) = fL sl ∧ S2 (.node st.nextId sl) = fS sl ∧ P2 (.node st.nextId sl) = isPosPort (.posTag .lam) sl := fun sl => by
      have h := hold2 st.nextId h1.2.2.2 sl; simp only [V1, S1, P1, setNodeFn, ↓reduceIte] at h; exact h
    have hstep3 : CompileFullInv p3.2 V2 S2 P2 ∧ p3.2.nextId = resB.2.2.nextId ∧ (∀ e ∈ p3.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < p3.2.nextId) ∧
          V2 e.2.1 = EmptyTokCtx ∧ S2 e.2.1 = (d + 1) + e.2.2 ∧ P2 e.2.1 = false) := by
      dsimp only [p3]; cases hbp : resB.1 with
      | port ep =>
        dsimp only; have hp := hplug2 ep hbp; exact ⟨addWire_compileFullInv _ V2 S2 P2 hI2 ep (.node st.nextId .p2) PosHomeo.id
                hp.1 (fun _ h => by cases h) hp.2.1 (fun id sl h => by cases h; exact hlid_lt2)
                hp.2.2.2.2 (h2_lid .p2).2.2 (by unfold portFloor; simp [PosHomeo.id, hp.2.2.2.1, (h2_lid .p2).2.1, fS])
                (fun c => by rw [mapTokCtx_id, hp.2.2.1, (h2_lid .p2).1]), rfl, henv2⟩
      | var k =>
        dsimp only; refine ⟨hI2, rfl, fun e he => ?_⟩; rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨(fun _ h => by cases h), (fun id sl h => by cases h; exact hlid_lt2), (h2_lid .p2).1, (h2_lid .p2).2.1, (h2_lid .p2).2.2⟩
        · exact henv2 e hrest
    rcases hstep3 with ⟨hI3, hnid3, henv3⟩; have hbound : ∀ u ∈ boundUses, (∀ k, u.1 ≠ .sock k) ∧ (∀ id sl, u.1 = .node id sl → id < p3.2.nextId) ∧ V2 u.1 = EmptyTokCtx ∧ S2 u.1 = (d + 1) + u.2 ∧ P2 u.1 = false := by
      intro u hu; rcases List.mem_filterMap.mp hu with ⟨e, he, hfm⟩; rcases Decidable.em (e.1 = 0) with he0 | he0
      · rw [if_pos he0] at hfm; cases hfm; exact henv3 e he
      · rw [if_neg he0] at hfm; cases hfm
    have hwv := wireVarUsesOp_compileFullInv (d + 1) (.node st.nextId .p1) boundUses p3.2 V2 S2 P2 hI3
      (fun _ h => by cases h) (fun id sl h => by cases h; rw [hnid3]; exact hlid_lt2)
      (h2_lid .p1).1 (h2_lid .p1).2.1 (h2_lid .p1).2.2 hbound
    rcases hwv with ⟨V4, S4, P4, hI4, hle4, hold4, hroot4⟩; have hle_tot : st.nextId ≤ (wireVarUsesOp (.node st.nextId .p1) boundUses p3.2).nextId := Nat.le_trans (Nat.le_of_lt hlid_lt2) (by rw [← hnid3]; exact hle4)
    refine ⟨V4, S4, P4, hI4, hle_tot, ?_,
            ⟨hroot4.1.trans (hroot2.1.trans h1.2.2.1.1), hroot4.2.1.trans (hroot2.2.1.trans h1.2.2.1.2.1), hroot4.2.2.trans (hroot2.2.2.trans h1.2.2.1.2.2)⟩,
            ?_, ?_⟩
    · intro id hid sl; have h4 := hold4 id (by rw [hnid3]; exact Nat.lt_trans hid hlid_lt2) sl; have h2' := hold2 id (Nat.lt_trans hid h1.2.2.2) sl; have h1' := h1.2.1 id hid sl
      exact ⟨h4.1.trans (h2'.1.trans h1'.1), h4.2.1.trans (h2'.2.1.trans h1'.2.1), h4.2.2.trans (h2'.2.2.trans h1'.2.2)⟩
    · intro ep hep; cases hep
      have h4 := hold4 st.nextId (by rw [hnid3]; exact hlid_lt2) .p0; exact ⟨(fun _ h => by cases h), (fun id sl h => by cases h; exact Nat.lt_of_lt_of_le (by rw [hnid3]; exact hlid_lt2) hle4),
             h4.1.trans (h2_lid .p0).1, h4.2.1.trans (h2_lid .p0).2.1, h4.2.2.trans (h2_lid .p0).2.2⟩
    · intro e he; rcases List.mem_filterMap.mp he with ⟨e0, he0, hfm⟩; rcases Decidable.em (e0.1 = 0) with h0 | h0
      · rw [if_pos h0] at hfm; cases hfm
      · rw [if_neg h0] at hfm; cases hfm; have h3 := henv3 e0 he0
        refine ⟨h3.1, fun id sl h => Nat.lt_of_lt_of_le (h3.2.1 id sl h) hle4, ?_, ?_, ?_⟩
        · cases hep : e0.2.1 with
          | root => rw [hroot4.1]; have := h3.2.2.1; rwa [hep] at this | sock sid => exact False.elim (h3.1 sid hep) | node id sl => exact (hold4 id (h3.2.1 id sl hep) sl).1.trans (by have := h3.2.2.1; rwa [hep] at this)
        · cases hep : e0.2.1 with
          | root => rw [hroot4.2.1]; have := h3.2.2.2.1; rw [hep] at this; dsimp only; omega | sock sid => exact False.elim (h3.1 sid hep)
          | node id sl => rw [(hold4 id (h3.2.1 id sl hep) sl).2.1]; have := h3.2.2.2.1; rw [hep] at this; dsimp only; omega
        · cases hep : e0.2.1 with
          | root => rw [hroot4.2.2]; have := h3.2.2.2.2; rwa [hep] at this | sock sid => exact False.elim (h3.1 sid hep) | node id sl => exact (hold4 id (h3.2.1 id sl hep) sl).2.2.trans (by have := h3.2.2.2.2; rwa [hep] at this)
  | app fn arg ihf iha =>
    intro d st V slk pol hI; dsimp only [compileOpRec]; have h1 := addNode_compileFullInv st V slk pol hI (.negTag .app) 0 (fun _ => EmptyTokCtx) (fun _ => d)
      (fun _ => emptyTokCtx_wf) (fun _ => emptyTokCtx_swap) (fun _ => emptyTokCtx_real) (fun h => by rcases h with h | h <;> cases h) (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h)
      (fun h => by rcases h with h | h <;> cases h) (fun _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩) (fun h => by cases h) (by decide)
    let st1 := (st.addNode (.negTag .app) 0).1; let V1 := setNodeFn V st.nextId (fun _ => EmptyTokCtx); let S1 := setNodeFn slk st.nextId (fun _ => d); let P1 := setNodeFn pol st.nextId (isPosPort (.negTag .app))
    rcases ihf d st1 V1 S1 P1 h1.1 with ⟨V2, S2, P2, hI2, hle2, hold2, hroot2, hplug2, henv2⟩; let resF := compileOpRec fn st1; rcases iha d resF.2.2 V2 S2 P2 hI2 with ⟨V3, S3, P3, hI3, hle3, hold3, hroot3, hplug3, henv3⟩
    let resA := compileOpRec arg resF.2.2; have haid_lt2 : st.nextId < resF.2.2.nextId := Nat.lt_of_lt_of_le h1.2.2.2 hle2; have haid_lt3 : st.nextId < resA.2.2.nextId := Nat.lt_of_lt_of_le haid_lt2 hle3
    have h3_aid : ∀ sl, V3 (.node st.nextId sl) = EmptyTokCtx ∧ S3 (.node st.nextId sl) = d ∧ P3 (.node st.nextId sl) = isPosPort (.negTag .app) sl := fun sl => by
      have h3 := hold3 st.nextId haid_lt2 sl; have h2 := hold2 st.nextId h1.2.2.2 sl; simp only [V1, S1, P1, setNodeFn, ↓reduceIte] at h2; exact ⟨h3.1.trans h2.1, h3.2.1.trans h2.2.1, h3.2.2.trans h2.2.2⟩
    have h3_eq2 : ∀ ep, (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < resF.2.2.nextId) → V3 ep = V2 ep ∧ S3 ep = S2 ep ∧ P3 ep = P2 ep := fun ep hns hlt => by
      cases ep with
      | root => exact hroot3 | sock sid => exact False.elim (hns sid rfl) | node id sl => exact hold3 id (hlt id sl rfl) sl
    let p4 := match resF.1 with
      | .port ep => (resF.2.1, resA.2.2.addWire ep (.node st.nextId .p0) PosHomeo.id) | .var k => ((k, .node st.nextId .p0, 0) :: resF.2.1, resA.2.2)
    have hstep4 : CompileFullInv p4.2 V3 S3 P3 ∧ p4.2.nextId = resA.2.2.nextId ∧ (∀ e ∈ p4.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < p4.2.nextId) ∧
          V3 e.2.1 = EmptyTokCtx ∧ S3 e.2.1 = d + e.2.2 ∧ P3 e.2.1 = false) := by
      dsimp only [p4]; cases hfp : resF.1 with
      | port ep =>
        dsimp only; have hp := hplug2 ep hfp; have heq := h3_eq2 ep hp.1 hp.2.1; refine ⟨addWire_compileFullInv resA.2.2 V3 S3 P3 hI3 ep (.node st.nextId .p0) PosHomeo.id
                  hp.1 (fun _ h => by cases h) (fun id sl h => Nat.lt_of_lt_of_le (hp.2.1 id sl h) hle3)
                  (fun id sl h => by cases h; exact haid_lt3) (heq.2.2.trans hp.2.2.2.2) (h3_aid .p0).2.2
                  (by unfold portFloor; simp [PosHomeo.id, heq.2.1, hp.2.2.2.1, (h3_aid .p0).2.1])
                  (fun c => by rw [mapTokCtx_id, heq.1, hp.2.2.1, (h3_aid .p0).1]), rfl, fun e he => ?_⟩
        have he2 := henv2 e he; have heqE := h3_eq2 _ he2.1 he2.2.1; exact ⟨he2.1, fun id sl h => Nat.lt_of_lt_of_le (he2.2.1 id sl h) hle3,
               heqE.1.trans he2.2.2.1, heqE.2.1.trans he2.2.2.2.1, heqE.2.2.trans he2.2.2.2.2⟩
      | var k =>
        dsimp only; refine ⟨hI3, rfl, fun e he => ?_⟩; rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨(fun _ h => by cases h), (fun id sl h => by cases h; exact haid_lt3), (h3_aid .p0).1, (h3_aid .p0).2.1, (h3_aid .p0).2.2⟩
        · have he2 := henv2 e hrest; have heqE := h3_eq2 _ he2.1 he2.2.1; exact ⟨he2.1, fun id sl h => Nat.lt_of_lt_of_le (he2.2.1 id sl h) hle3,
                 heqE.1.trans he2.2.2.1, heqE.2.1.trans he2.2.2.2.1, heqE.2.2.trans he2.2.2.2.2⟩
    rcases hstep4 with ⟨hI4, hnid4, henv4⟩; let p5 := match resA.1 with
      | .port ep => (resA.2.1, p4.2.addWire ep (.node st.nextId .p1) PosHomeo.id) | .var k => ((k, .node st.nextId .p1, 0) :: resA.2.1, p4.2)
    have hstep5 : CompileFullInv p5.2 V3 S3 P3 ∧ p5.2.nextId = resA.2.2.nextId ∧ (∀ e ∈ p5.1, (∀ k, e.2.1 ≠ .sock k) ∧ (∀ id sl, e.2.1 = .node id sl → id < p5.2.nextId) ∧
          V3 e.2.1 = EmptyTokCtx ∧ S3 e.2.1 = d + e.2.2 ∧ P3 e.2.1 = false) := by
      dsimp only [p5]; cases hap : resA.1 with
      | port ep =>
        dsimp only; have hp := hplug3 ep hap; refine ⟨addWire_compileFullInv p4.2 V3 S3 P3 hI4 ep (.node st.nextId .p1) PosHomeo.id
                  hp.1 (fun _ h => by cases h) (fun id sl h => by rw [hnid4]; exact hp.2.1 id sl h)
                  (fun id sl h => by cases h; rw [hnid4]; exact haid_lt3) hp.2.2.2.2 (h3_aid .p1).2.2
                  (by unfold portFloor; simp [PosHomeo.id, hp.2.2.2.1, (h3_aid .p1).2.1])
                  (fun c => by rw [mapTokCtx_id, hp.2.2.1, (h3_aid .p1).1]), hnid4, fun e he => ?_⟩
        have he3 := henv3 e he; exact ⟨he3.1, fun id sl h => by show id < p4.2.nextId; rw [hnid4]; exact he3.2.1 id sl h, he3.2.2⟩
      | var k =>
        dsimp only; refine ⟨hI4, hnid4, fun e he => ?_⟩; rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨(fun _ h => by cases h), (fun id sl h => by cases h; rw [hnid4]; exact haid_lt3), (h3_aid .p1).1, (h3_aid .p1).2.1, (h3_aid .p1).2.2⟩
        · have he3 := henv3 e hrest; exact ⟨he3.1, fun id sl h => by rw [hnid4]; exact he3.2.1 id sl h, he3.2.2⟩
    rcases hstep5 with ⟨hI5, hnid5, henv5⟩; refine ⟨V3, S3, P3, hI5, by show st.nextId ≤ p5.2.nextId; rw [hnid5]; exact Nat.le_of_lt haid_lt3, ?_,
            ⟨hroot3.1.trans (hroot2.1.trans h1.2.2.1.1), hroot3.2.1.trans (hroot2.2.1.trans h1.2.2.1.2.1), hroot3.2.2.trans (hroot2.2.2.trans h1.2.2.1.2.2)⟩,
            ?_, ?_⟩
    · intro id hid sl; have h3 := hold3 id (Nat.lt_trans hid haid_lt2) sl; have h2 := hold2 id (Nat.lt_trans hid h1.2.2.2) sl; have h1' := h1.2.1 id hid sl
      exact ⟨h3.1.trans (h2.1.trans h1'.1), h3.2.1.trans (h2.2.1.trans h1'.2.1), h3.2.2.trans (h2.2.2.trans h1'.2.2)⟩
    · intro ep hep; cases hep
      exact ⟨(fun _ h => by cases h), (fun id sl h => by cases h; show st.nextId < p5.2.nextId; rw [hnid5]; exact haid_lt3),
             (h3_aid .p2).1, (h3_aid .p2).2.1, (h3_aid .p2).2.2⟩
    · intro e he; rcases List.mem_append.mp he with h1' | h2'
      · have h := henv4 e h1'; exact ⟨h.1, fun id sl heq => by show id < p5.2.nextId; rw [hnid5, ← hnid4]; exact h.2.1 id sl heq, h.2.2⟩
      · exact henv5 e h2'

/-- **HEADLINE (a) (`theorem_translateOpNet_fullAll9Inv`)**:
    EVERY closed UTLC term `ct : ClosedTerm` compiles unconditionally via `translateOpNet ct`
    to an `OpNet` satisfying `FullAll9SubIntvReachInv (translateOpNet ct)`! -/
theorem theorem_translateOpNet_fullAll9Inv (ct : ClosedTerm) : FullAll9SubIntvReachInv (translateOpNet ct) := by
  have hI0 : CompileFullInv ⟨[], [], 0, 1⟩ (fun _ => EmptyTokCtx) (fun _ => 0) (fun _ => false) :=
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), (fun _ h => nomatch h), rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ => emptyTokCtx_wf), (fun _ => emptyTokCtx_swap),
     (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
     (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rcases compileOpRec_compileFullInv ct.term 0 ⟨[], [], 0, 1⟩ (fun _ => EmptyTokCtx) (fun _ => 0) (fun _ => false) hI0 with
    ⟨V, slk, pol, hI, _, _, hroot, hplug, _⟩
  have hfinal : CompileFullInv
      (match (compileOpRec ct.term ⟨[], [], 0, 1⟩).1 with
       | .port ep => (compileOpRec ct.term ⟨[], [], 0, 1⟩).2.2.addWire ep .root PosHomeo.id
       | .var _ => (compileOpRec ct.term ⟨[], [], 0, 1⟩).2.2) V slk pol := by
    cases hp : (compileOpRec ct.term ⟨[], [], 0, 1⟩).1 with
    | port ep =>
      have he := hplug ep hp; exact addWire_compileFullInv _ V slk pol hI ep .root PosHomeo.id he.1 (fun _ h => by cases h) he.2.1
        (fun _ _ h => by cases h) he.2.2.2.2 hroot.2.2
        (by unfold portFloor; dsimp only [PosHomeo.id]; rw [he.2.2.2.1, hroot.2.1])
        (fun c => by rw [mapTokCtx_id, he.2.2.1, hroot.1])
    | var _ => exact hI
  have hfindNode : ∀ nd ∈ (translateOpNet ct).nodes, findOpNode (translateOpNet ct).nodes nd.id = some nd := by
    intro nd hnd; have hmem : ∀ (ns : List OpNode), nd ∈ ns → ∃ x, ns.find? (fun y => y.id == nd.id) = some x := by
      intro ns; induction ns with
      | nil => intro h; cases h
      | cons a r ih =>
        intro h; simp only [List.find?]; cases hba : (a.id == nd.id) with
        | true => exact ⟨a, rfl⟩
        | false => rcases List.mem_cons.mp h with rfl | hr; exact False.elim (by rw [show (nd.id == nd.id) = true from decide_eq_true rfl] at hba; cases hba); exact ih hr
    rcases hmem (translateOpNet ct).nodes hnd with ⟨x, hx⟩; obtain ⟨hxM, hxB⟩ := mem_of_find?_eq_some hx; unfold findOpNode; rw [hx, hfinal.nodup x hxM nd hnd (beq_iff_eq.mp hxB)]
  refine ⟨{
    freshWF   := ⟨hfinal.idLt, hfinal.nodup, hfinal.noSock, hfinal.wireLt⟩
    towerCons := fun nd hnd ht t => by rcases hfinal.fanId nd hnd ht with ⟨hfw, hbj, htw⟩; rw [hfw, hbj, htw]; rfl
    posDupLam := fun nd hnd ht => False.elim (hfinal.noPosF nd hnd ht)
    pol       := pol
    polRoot   := hfinal.polRoot
    polNode   := hfinal.polNode
    polWire   := hfinal.polWire
    U         := {
      Valid      := V
      eff        := fun id => match findOpNode (translateOpNet ct).nodes id with
                              | some nd => nd.fanIntv | none => FanIntv.unit
      slk        := ⟨slk, hfinal.wireSlack, hfinal.fanSlack, hfinal.appSlack, hfinal.lamSlack⟩
      effOk      := fun nd hnd _ => by dsimp only; rw [hfindNode nd hnd]; exact Or.inl (subIntv_refl nd.fanIntv_wf)
      wfCtx      := hfinal.wfCtx
      swapClosed := hfinal.swapClosed
      wireLaw    := hfinal.wireLaw
      fanLaw     := fun nd hnd ht => by rw [hfindNode nd hnd]; exact hfinal.fanLaw nd hnd ht
      appLaw     := hfinal.appLaw
      lamLaw     := hfinal.lamLaw
      realizable := hfinal.realizable
    }
  }⟩

/-- **HEADLINE (c) (`theorem_fullAll9Inv_discharges_pnEffAligned_and_dl0Screened`)**:
    ANY `FullAll9SubIntvReachCert net` unconditionally discharges:
      1. `PortBipartite net`;
      2. `∀ uid vid, PNEffAligned net G.U uid vid`;
      3. `GlobalDl0WireScreened net G.U`;
      4. For EVERY live `P.0 → N.0` wire `(u, v, em)`:
         `FanIntervalDisjoint u v em ∧ (comm → HalfBarrierScreened ∧ 1 ≤ d_sep ≤ dupLam) ∧ ExactPortSlack`! -/
theorem theorem_fullAll9Inv_discharges_pnEffAligned_and_dl0Screened {net : OpNet} (G : FullAll9SubIntvReachCert net) : PortBipartite net ∧ (∀ uid vid : Nat, PNEffAligned net G.U uid vid) ∧
    GlobalDl0WireScreened net G.U ∧ (∀ u v : OpNode, ∀ em : OpWire,
      u ∈ net.nodes → v ∈ net.nodes → em ∈ net.wires →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
      em.src = .node u.id .p0 → em.dst = .node v.id .p0 →
      FanIntervalDisjoint u v em ∧ (em.weight.fwd u.fanPt ≠ v.fanPt → (em.weight.fwd u.fanPt < v.fanPt ∧ HalfBarrierScreened v.tower (em.weight.fwd u.fanPt) ∧ 1 ≤ v.dl ∧
          ∃ d : Nat, 1 ≤ d ∧ d ≤ v.dl ∧ HasExactDSepStack ((pnQueryWire u v em).fwd PosRat.one) d) ∨ (v.fanPt < em.weight.fwd u.fanPt ∧
          HalfBarrierScreened u.tower (em.weight.bwd v.fanPt) ∧
          1 ≤ u.dl ∧
          ∃ d : Nat, 1 ≤ d ∧ d ≤ u.dl ∧ HasExactDSepStack ((pnQueryWire u v em).bwd PosRat.one) d)) ∧
      (em.weight.fwd (portFloor G.U.slk.slack em.src) = portFloor G.U.slk.slack em.dst ∧ PosRat.one ≤ em.weight.fwd (portFloor G.U.slk.slack em.src))) := by
  refine ⟨⟨G.pol, G.polRoot, G.polNode, G.polWire⟩, ?_, ?_, ?_⟩
  · -- 2. `∀ uid vid, PNEffAligned net G.U uid vid`
    intro uid vid u v em hfu hfv hfm hut hvt; obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
    obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv
    have hmsrc : em.src = .node u.id .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; rw [huid]; exact hbm.1
    have hmdst : em.dst = .node v.id .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; rw [hvid]; exact hbm.2
    have hde := unifiedTokSubIntv_tok_disjOrEq G.U hu hv hem hut hvt hmsrc hmdst; rw [← huid, ← hvid]; constructor
    · intro hpt; rcases hde with heq | hdj
      · exact congrArg FanTok.eff heq
      · exfalso; rcases hdj.1 with ⟨bv, hbvLo, hle⟩ | ⟨bu', hbuLo, hle⟩
        · exact PosRat.lt_irrefl v.fanPt (PosRat.lt_of_le_of_lt (hpt ▸ hle) (v.fanIntv_wf bv hbvLo))
        · exact PosRat.lt_irrefl (em.weight.fwd u.fanPt)
            (PosRat.lt_of_le_of_lt (hpt.symm ▸ hle) (mapIntv_wf em.weight u.fanIntv_wf bu' hbuLo))
    · intro heffEq; rcases hde with heq | hdj
      · exact congrArg (fun t => t.fan.hi) heq
      · exfalso; have hvWF := subIntvOrHighSlack_wf (G.U.effOk v hv (Or.inr hvt)); exact intvDisjoint_irrefl hvWF (heffEq ▸ hdj.2)
  · -- 3. `GlobalDl0WireScreened net G.U`
    intro u v em hu hv hem hut hvt hsrc hdst hv0; have hde := unifiedTokSubIntv_tok_disjOrEq G.U hu hv hem hut hvt hsrc hdst; have huDl : 1 ≤ u.dl := G.posDupLam u hu hut
    have huBeta : ∃ bu, u.betaPt = some bu := ⟨u.fanWire.fwd (oneMinusInvPow2 u.dl huDl), by unfold OpNode.betaPt barrierPt; rw [dif_pos huDl]⟩; have hvNone : v.betaPt = none := by unfold OpNode.betaPt barrierPt; rw [hv0]; simp
    rcases hde with heq | hdj
    · exfalso; rcases huBeta with ⟨bu, hbu⟩; have hlo := congrArg (fun t => t.fan.lo) heq; simp only [mapTok, mapIntv, OpNode.fanIntv, hbu, hvNone, Option.map] at hlo; cases hlo
    · rcases hdj.1 with ⟨bv, hbv, _⟩ | ⟨bu', hbu', hle⟩
      · change v.betaPt = some bv at hbv; rw [hvNone] at hbv; cases hbv
      · cases hbu : u.betaPt with
        | none => simp [mapTok, mapIntv, OpNode.fanIntv, hbu] at hbu' | some bu => simp only [mapTok, mapIntv, OpNode.fanIntv, hbu, Option.map, Option.some.injEq] at hbu'; subst hbu'; exact ⟨⟨bu, rfl, hle⟩, hdj.2⟩
  · -- 4. `FanIntervalDisjoint ∧ HalfBarrierScreened ∧ ExactDSepStack ∧ ExactPortSlack`
    intro u v em hu hv hem hut hvt hsrc hdst; have hde := unifiedTokSubIntv_tok_disjOrEq G.U hu hv hem hut hvt hsrc hdst; have hfid : FanIntervalDisjoint u v em := by
      rcases hde with heq | hdj
      · exact Or.inl (congrArg (fun t => t.fan.hi) heq)
      · rcases hdj.1 with ⟨bv, hbv, hle⟩ | ⟨bu', hbu', hle⟩
        · exact Or.inr (Or.inl ⟨bv, hbv, hle⟩)
        · cases hbu : u.betaPt with
          | none => simp [mapTok, mapIntv, OpNode.fanIntv, hbu] at hbu' | some bu => simp only [mapTok, mapIntv, OpNode.fanIntv, hbu, Option.map, Option.some.injEq] at hbu'; subst hbu'; exact Or.inr (Or.inr ⟨bu, hbu, hle⟩)
    refine ⟨hfid, fun hcomm => ?_, G.U.slk.wireSlack em hem, exactPortSlack_wire_ge_one G.U.slk hem⟩
    have huT := G.towerCons u hu (Or.inl hut); have hvT := G.towerCons v hv (Or.inr hvt); have hbetaEq : ∀ (f g : PosHomeo) (dl : Nat), (∀ t, f.fwd t = g.fwd t) → barrierPt f dl = barrierPt g dl := by
      intro f g dl hfg; unfold barrierPt; rcases Decidable.em (1 ≤ dl) with h | h <;> simp [h, hfg]
    rcases hfid with heq | ⟨bv, hbv, hle⟩ | ⟨bu, hbu, hle⟩
    · exact False.elim (hcomm heq)
    · left; have hlt : em.weight.fwd u.fanPt < v.fanPt := PosRat.lt_of_le_of_lt hle (barrierPt_lt_fanPt v.fanWire v.dl hbv); have hbvT : barrierPt (evalFanTower (iterateHomeo genx v.baseJ) v.tower) (dupLamCount v.tower) = some bv := by
        rw [← hbetaEq v.fanWire _ (dupLamCount v.tower) hvT]; exact hbv
      exact ⟨hlt, (theorem_halfBarrierScreened_iff_le_barrierPt (iterateHomeo genx v.baseJ) v.tower _).mpr ⟨bv, hbvT, hle⟩,
        theorem_barrierPt_implies_exact_dSep_le_dupLam v.fanWire v.dl (em.weight.fwd u.fanPt) bv hbv hle⟩
    · right; have hlt : v.fanPt < em.weight.fwd u.fanPt := PosRat.lt_of_le_of_lt hle (em.weight.strictMono (barrierPt_lt_fanPt u.fanWire u.dl hbu))
      have hy_le : em.weight.bwd v.fanPt ≤ bu := by have hm := em.weight.bwd_mono hle; rwa [em.weight.bwd_fwd] at hm
      have hbuT : barrierPt (evalFanTower (iterateHomeo genx u.baseJ) u.tower) (dupLamCount u.tower) = some bu := by rw [← hbetaEq u.fanWire _ (dupLamCount u.tower) huT]; exact hbu
      exact ⟨hlt, (theorem_halfBarrierScreened_iff_le_barrierPt (iterateHomeo genx u.baseJ) u.tower _).mpr ⟨bu, hbuT, hy_le⟩,
        theorem_barrierPt_implies_exact_dSep_le_dupLam u.fanWire u.dl (em.weight.bwd v.fanPt) bu hbu hy_le⟩

/-! ============================================================================
    SECTION 4: ALL `8 / 9` `NonBeta` S8S10 RULES PRESERVE `FullAll9SubIntvReachInv`
               100% UNCONDITIONALLY (ZERO `PNEffAligned` OR `Dl0WireScreened` ASSUMPTIONS!)
    ============================================================================ -/
def updateEp {α : Type} (g : PortEndpoint → α) (uid vid base : Nat) (f0 f1 f2 f3 : PortSlot → α) : PortEndpoint → α
  | .sock 0 => g (.node uid .p1) | .sock 1 => g (.node uid .p2) | .sock 2 => g (.node vid .p1) | .sock 3 => g (.node vid .p2)
  | .node id sl =>
    if id = base then f0 sl
    else if id = base + 1 then f1 sl
    else if id = base + 2 then f2 sl
    else if id = base + 3 then f3 sl
    else g (.node id sl)
  | ep => g ep
private theorem updateEp_old {α : Type} (g : PortEndpoint → α) (uid vid base : Nat) (f0 f1 f2 f3 : PortSlot → α) {id : Nat} (hlt : id < base) (sl : PortSlot) : updateEp g uid vid base f0 f1 f2 f3 (.node id sl) = g (.node id sl) := by
  unfold updateEp; have h0 : id ≠ base := by omega
  have h1 : id ≠ base + 1 := by omega
  have h2 : id ≠ base + 2 := by omega
  have h3 : id ≠ base + 3 := by omega
  simp [h0, h1, h2, h3]
private theorem updateEp_new0 {α : Type} (g : PortEndpoint → α) (uid vid base : Nat) (f0 f1 f2 f3 : PortSlot → α) (sl : PortSlot) : updateEp g uid vid base f0 f1 f2 f3 (.node base sl) = f0 sl := by unfold updateEp; exact if_pos rfl
private theorem updateEp_new1 {α : Type} (g : PortEndpoint → α) (uid vid base : Nat) (f0 f1 f2 f3 : PortSlot → α) (sl : PortSlot) :
    updateEp g uid vid base f0 f1 f2 f3 (.node (base + 1) sl) = f1 sl := by unfold updateEp; dsimp only; rw [if_neg (by omega), if_pos rfl]
private theorem updateEp_new2 {α : Type} (g : PortEndpoint → α) (uid vid base : Nat) (f0 f1 f2 f3 : PortSlot → α) (sl : PortSlot) :
    updateEp g uid vid base f0 f1 f2 f3 (.node (base + 2) sl) = f2 sl := by unfold updateEp; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem updateEp_new3 {α : Type} (g : PortEndpoint → α) (uid vid base : Nat) (f0 f1 f2 f3 : PortSlot → α) (sl : PortSlot) : updateEp g uid vid base f0 f1 f2 f3 (.node (base + 3) sl) = f3 sl := by
  unfold updateEp; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem updateEp_detachAux4 {α : Type} (g : PortEndpoint → α) (uid vid base : Nat) (f0 f1 f2 f3 : PortSlot → α) (ep : PortEndpoint) (hnoSock : ∀ k : Nat, ep ≠ .sock k) (hlt : ∀ id sl, ep = .node id sl → id < base) :
    updateEp g uid vid base f0 f1 f2 f3 (detachAux4 uid vid ep) = g ep := by
  unfold detachAux4; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0
  · rw [if_pos h0, beq_iff_eq.mp h0]; rfl
  · rw [if_neg h0]; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1
    · rw [if_pos h1, beq_iff_eq.mp h1]; rfl
    · rw [if_neg h1]; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2
      · rw [if_pos h2, beq_iff_eq.mp h2]; rfl
      · rw [if_neg h2]; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3
        · rw [if_pos h3, beq_iff_eq.mp h3]; rfl
        · rw [if_neg h3]; cases ep with
          | root => rfl | sock sid => exact False.elim (hnoSock sid rfl) | node id sl => exact updateEp_old g uid vid base f0 f1 f2 f3 (hlt id sl rfl) sl
def updateEff (eff : Nat → FanIntv) (base : Nat) (e0 e1 e2 e3 : FanIntv) (id : Nat) : FanIntv :=
  if id = base then e0
  else if id = base + 1 then e1
  else if id = base + 2 then e2
  else if id = base + 3 then e3
  else eff id
private theorem updateEff_old (eff : Nat → FanIntv) (base : Nat) (e0 e1 e2 e3 : FanIntv) {id : Nat} (hlt : id < base) : updateEff eff base e0 e1 e2 e3 id = eff id := by
  unfold updateEff; have h0 : id ≠ base := by omega
  have h1 : id ≠ base + 1 := by omega
  have h2 : id ≠ base + 2 := by omega
  have h3 : id ≠ base + 3 := by omega
  simp [h0, h1, h2, h3]
private theorem contractSockets4Op_tokWireLaw (ws : List OpWire) (Valid : PortEndpoint → TokCtx → Prop) (hws : ∀ e ∈ ws, ∀ c : TokCtx, Valid e.src c ↔ Valid e.dst (mapTokCtx e.weight c)) :
    ∀ e ∈ contractSockets4Op ws, ∀ c : TokCtx, Valid e.src c ↔ Valid e.dst (mapTokCtx e.weight c) :=
  contractSockets4Op_rel ws (fun a b w => ∀ c, Valid a c ↔ Valid b (mapTokCtx w c))
    (fun _ _ _ _ _ h1 h2 c => by rw [h1 c, h2 (mapTokCtx _ c), mapTokCtx_comp]) hws
private theorem contractSockets4Op_wireSlack (ws : List OpWire) (slack : PortEndpoint → Nat) (hws : ∀ e ∈ ws, e.weight.fwd (portFloor slack e.src) = portFloor slack e.dst) :
    ∀ e ∈ contractSockets4Op ws, e.weight.fwd (portFloor slack e.src) = portFloor slack e.dst :=
  contractSockets4Op_rel ws (fun a b w => w.fwd (portFloor slack a) = portFloor slack b)
    (fun _ _ _ w1 w2 h1 h2 => by change w2.fwd (w1.fwd (portFloor slack _)) = _; rw [h1, h2]) hws
private structure BaseWiresTokLaws (net : OpNet) (G : FullAll9SubIntvReachCert net) (uid vid extra : Nat)
    (f0 f1 f2 f3 : PortSlot → TokCtx → Prop) (s0 s1 s2 s3 : PortSlot → Nat) (p0 p1 p2 p3 : PortSlot → Bool) : Prop where
  noSock    : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt    : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires),
                (∀ id sl, e.src = .node id sl → id < net.nextId + extra) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId + extra)
  polWire   : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires),
                NonSockPol (updateEp G.pol uid vid net.nextId p0 p1 p2 p3) e.src e.dst e.weight
  wireSlack : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires),
                e.weight.fwd (portFloor (updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3) e.src) =
                portFloor (updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3) e.dst
  wireLaw   : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), ∀ c,
                updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 e.src c ↔
                updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 e.dst (mapTokCtx e.weight c)
private theorem baseWires_tokLaws (net : OpNet) (G : FullAll9SubIntvReachCert net) (uid vid extra : Nat) (f0 f1 f2 f3 : PortSlot → TokCtx → Prop) (s0 s1 s2 s3 : PortSlot → Nat) (p0 p1 p2 p3 : PortSlot → Bool) :
    BaseWiresTokLaws net G uid vid extra f0 f1 f2 f3 s0 s1 s2 s3 p0 p1 p2 p3 := by
  have hDetSock : ∀ ep, (∀ k, ep ≠ .sock k) → ∀ k, 4 ≤ k → detachAux4 uid vid ep ≠ .sock k := by
    intro ep hns k hk; unfold detachAux4; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0]; intro h; cases h; omega
    · rw [if_neg h0]; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1]; intro h; cases h; omega
      · rw [if_neg h1]; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · rw [if_pos h2]; intro h; cases h; omega
        · rw [if_neg h2]; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3]; intro h; cases h; omega
          · rw [if_neg h3]; exact hns k
  have hDetLt : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) → ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId + extra := by
    intro ep hlt id sl heq; unfold detachAux4 at heq; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0] at heq; cases heq
    · rw [if_neg h0] at heq; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1] at heq; cases heq
      · rw [if_neg h1] at heq; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · rw [if_pos h2] at heq; cases heq
        · rw [if_neg h2] at heq; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3] at heq; cases heq
          · rw [if_neg h3] at heq; have := hlt id sl heq; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he k hk; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 := (List.mem_filter.mp he0f).1; exact ⟨hDetSock e0.src (fun j => (G.freshWF.noSock e0 he0 j).1) k hk, hDetSock e0.dst (fun j => (G.freshWF.noSock e0 he0 j).2) k hk⟩
  · intro e he; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩; have he0 := (List.mem_filter.mp he0f).1; exact ⟨hDetLt e0.src (G.freshWF.wireLt e0 he0).1, hDetLt e0.dst (G.freshWF.wireLt e0 he0).2⟩
  · intro e he; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 := (List.mem_filter.mp he0f).1; exact ⟨fun _ => by rw [updateEp_detachAux4 G.pol uid vid net.nextId p0 p1 p2 p3 e0.src (fun j => (G.freshWF.noSock e0 he0 j).1) (G.freshWF.wireLt e0 he0).1]; exact (G.polWire e0 he0).1,
           fun _ => by rw [updateEp_detachAux4 G.pol uid vid net.nextId p0 p1 p2 p3 e0.dst (fun j => (G.freshWF.noSock e0 he0 j).2) (G.freshWF.wireLt e0 he0).2]; exact (G.polWire e0 he0).2⟩
  · intro e he; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 := (List.mem_filter.mp he0f).1; unfold portFloor; rw [updateEp_detachAux4 G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 e0.src (fun j => (G.freshWF.noSock e0 he0 j).1) (G.freshWF.wireLt e0 he0).1,
        updateEp_detachAux4 G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 e0.dst (fun j => (G.freshWF.noSock e0 he0 j).2) (G.freshWF.wireLt e0 he0).2]
    exact G.U.slk.wireSlack e0 he0
  · intro e he c; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
    have he0 := (List.mem_filter.mp he0f).1; rw [updateEp_detachAux4 G.U.Valid uid vid net.nextId f0 f1 f2 f3 e0.src (fun j => (G.freshWF.noSock e0 he0 j).1) (G.freshWF.wireLt e0 he0).1,
        updateEp_detachAux4 G.U.Valid uid vid net.nextId f0 f1 f2 f3 e0.dst (fun j => (G.freshWF.noSock e0 he0 j).2) (G.freshWF.wireLt e0 he0).2]
    exact G.U.wireLaw e0 he0 c
private structure UpdateEpTokProps {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (f0 f1 f2 f3 : PortSlot → TokCtx → Prop) : Prop where
  wfCtx      : ∀ ep c, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 ep c → AllTokWF c
  swapClosed : ∀ ep, DisjTokSwapClosed (updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 ep)
private theorem updateEp_tokProps {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (f0 f1 f2 f3 : PortSlot → TokCtx → Prop)
    (hwf0 : ∀ sl c, f0 sl c → AllTokWF c) (hwf1 : ∀ sl c, f1 sl c → AllTokWF c) (hwf2 : ∀ sl c, f2 sl c → AllTokWF c) (hwf3 : ∀ sl c, f3 sl c → AllTokWF c)
    (hsw0 : ∀ sl, DisjTokSwapClosed (f0 sl)) (hsw1 : ∀ sl, DisjTokSwapClosed (f1 sl)) (hsw2 : ∀ sl, DisjTokSwapClosed (f2 sl)) (hsw3 : ∀ sl, DisjTokSwapClosed (f3 sl)) :
    UpdateEpTokProps G uid vid f0 f1 f2 f3 := by
  refine ⟨?_, ?_⟩
  · intro ep c hc; cases ep with
    | root => exact G.U.wfCtx .root c hc
    | sock k => cases k with | zero => exact G.U.wfCtx _ c hc | succ k1 => cases k1 with | zero => exact G.U.wfCtx _ c hc | succ k2 => cases k2 with | zero => exact G.U.wfCtx _ c hc | succ k3 => cases k3 with | zero => exact G.U.wfCtx _ c hc | succ _ => exact G.U.wfCtx _ c hc
    | node id sl =>
      dsimp only [updateEp] at hc
      split at hc; exact hwf0 sl c hc; split at hc; exact hwf1 sl c hc; split at hc; exact hwf2 sl c hc; split at hc; exact hwf3 sl c hc; exact G.U.wfCtx _ c hc
  · intro ep; cases ep with
    | root => exact G.U.swapClosed .root
    | sock k => cases k with | zero => exact G.U.swapClosed _ | succ k1 => cases k1 with | zero => exact G.U.swapClosed _ | succ k2 => cases k2 with | zero => exact G.U.swapClosed _ | succ k3 => cases k3 with | zero => exact G.U.swapClosed _ | succ _ => exact G.U.swapClosed _
    | node id sl =>
      dsimp only [updateEp]
      split; exact hsw0 sl; split; exact hsw1 sl; split; exact hsw2 sl; split; exact hsw3 sl; exact G.U.swapClosed _
private structure OldNodesTokLaws (net : OpNet) (G : FullAll9SubIntvReachCert net) (uid vid : Nat)
    (f0 f1 f2 f3 : PortSlot → TokCtx → Prop) (e0 e1 e2 e3 : FanIntv) (s0 s1 s2 s3 : PortSlot → Nat) (p0 p1 p2 p3 : PortSlot → Bool) : Prop where
  polNode    : ∀ nd ∈ removeOpNodes uid vid net.nodes, ∀ sl, updateEp G.pol uid vid net.nextId p0 p1 p2 p3 (.node nd.id sl) = isPosPort nd.tag sl
  fanSlack   : ∀ nd ∈ removeOpNodes uid vid net.nodes, isFanTag nd.tag → updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id .p1) = updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id .p0) ∧ updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id .p2) = updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id .p0)
  appSlack   : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .negTag .app → updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id .p1) = updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id .p0) ∧ updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id .p2) = updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id .p0)
  lamSlack   : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .posTag .lam → updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id .p1) = updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id .p0) + 1 ∧ updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id .p2) = updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3 (.node nd.id .p0) + 1
  effOk      : ∀ nd ∈ removeOpNodes uid vid net.nodes, isFanTag nd.tag → SubIntvOrHighSlack (updateEff G.U.eff net.nextId e0 e1 e2 e3 nd.id) nd.fanIntv (portFloor (updateEp G.U.slk.slack uid vid net.nextId s0 s1 s2 s3) (.node nd.id .p0))
  fanLaw     : ∀ nd ∈ removeOpNodes uid vid net.nodes, isFanTag nd.tag → TokFanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) ⟨nd.fanIntv, updateEff G.U.eff net.nextId e0 e1 e2 e3 nd.id⟩ (updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3)
  appLaw     : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .negTag .app → (∀ c, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p1) c ↔ updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p0) c) ∧ (∀ c, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p2) c ↔ updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p0) c)
  lamLaw     : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .posTag .lam →
                 (∀ c, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p2) c ↔ ∃ c0, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p0) c0 ∧ c = shiftUpTokCtx c0) ∧
                 ∃ Low : TokCtx → Prop, (∀ cl, Low cl → AllTokHiLeOne cl ∧ AllTokWF cl) ∧ DisjTokSwapClosed Low ∧ (∀ σ, ∃ cl, TokConsistentWith σ cl ∧ Low cl) ∧
                   (∀ c, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p1) c ↔ SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p0) c0)
  realizable : ∀ nd ∈ removeOpNodes uid vid net.nodes, ∀ sl σ, ∃ c, TokConsistentWith σ c ∧ updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id sl) c
private theorem oldNodes_tokLaws (net : OpNet) (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (f0 f1 f2 f3 : PortSlot → TokCtx → Prop) (e0 e1 e2 e3 : FanIntv) (s0 s1 s2 s3 : PortSlot → Nat) (p0 p1 p2 p3 : PortSlot → Bool) :
    OldNodesTokLaws net G uid vid f0 f1 f2 f3 e0 e1 e2 e3 s0 s1 s2 s3 p0 p1 p2 p3 := by
  have hlt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId := fun nd h => G.freshWF.idLt nd (List.mem_filter.mp h).1
  refine ⟨fun nd h sl => by rw [updateEp_old _ _ _ _ _ _ _ _ (hlt nd h)]; exact G.polNode nd (List.mem_filter.mp h).1 sl,
          fun nd h ht => by simp only [updateEp_old _ _ _ _ _ _ _ _ (hlt nd h)]; exact G.U.slk.fanSlack nd (List.mem_filter.mp h).1 ht,
          fun nd h ht => by simp only [updateEp_old _ _ _ _ _ _ _ _ (hlt nd h)]; exact G.U.slk.appSlack nd (List.mem_filter.mp h).1 ht,
          fun nd h ht => by simp only [updateEp_old _ _ _ _ _ _ _ _ (hlt nd h)]; exact G.U.slk.lamSlack nd (List.mem_filter.mp h).1 ht,
          fun nd h ht => by unfold portFloor; rw [updateEff_old _ _ _ _ _ _ (hlt nd h), updateEp_old _ _ _ _ _ _ _ _ (hlt nd h)]; exact G.U.effOk nd (List.mem_filter.mp h).1 ht,
          fun nd h ht c => by
            have hite : ∀ b : Bool, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (if b then .node nd.id .p2 else .node nd.id .p1) =
                G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) := fun b => by cases b <;> exact updateEp_old _ _ _ _ _ _ _ _ (hlt nd h) _
            simp only [updateEff_old _ _ _ _ _ _ (hlt nd h), updateEp_old _ _ _ _ _ _ _ _ (hlt nd h), hite]; exact G.U.fanLaw nd (List.mem_filter.mp h).1 ht c,
          fun nd h ht => by simp only [updateEp_old _ _ _ _ _ _ _ _ (hlt nd h)]; exact G.U.appLaw nd (List.mem_filter.mp h).1 ht,
          fun nd h ht => by simp only [updateEp_old _ _ _ _ _ _ _ _ (hlt nd h)]; exact G.U.lamLaw nd (List.mem_filter.mp h).1 ht,
          fun nd h sl σ => by rw [updateEp_old _ _ _ _ _ _ _ _ (hlt nd h)]; exact G.U.realizable nd (List.mem_filter.mp h).1 sl σ⟩
private theorem fresh4_id_nodup (net : OpNet) (hW : OpNetFreshWF net) (uid vid : Nat) (tg0 tg1 tg2 tg3 : NodeTag) (o0 o1 o2 o3 : Nat) (fw0 fw1 fw2 fw3 : PosHomeo) (bj0 bj1 bj2 bj3 : Nat) (tw0 tw1 tw2 tw3 : List FanStep) :
    let ns : List OpNode :=
      ⟨net.nextId, tg0, o0, fw0, bj0, tw0⟩ :: ⟨net.nextId + 1, tg1, o1, fw1, bj1, tw1⟩ ::
      ⟨net.nextId + 2, tg2, o2, fw2, bj2, tw2⟩ :: ⟨net.nextId + 3, tg3, o3, fw3, bj3, tw3⟩ :: removeOpNodes uid vid net.nodes
    (∀ nd ∈ ns, nd.id < net.nextId + 4) ∧ (∀ a ∈ ns, ∀ b ∈ ns, a.id = b.id → a = b) := by
  have hbnLt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId := fun nd h => hW.idLt nd (List.mem_filter.mp h).1
  refine ⟨fun nd hnd => ?_, fun a ha b hb heq => ?_⟩
  · rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4 <;> first | (dsimp only; omega) | (have := hbnLt nd h4; omega)
  · rcases mem_cons4 ha with rfl | rfl | rfl | rfl | ha4 <;>
    rcases mem_cons4 hb with rfl | rfl | rfl | rfl | hb4 <;>
    first | rfl | (dsimp only at heq; exfalso; omega) | (have := hbnLt b hb4; dsimp only at heq; exfalso; omega)
          | (have := hbnLt a ha4; dsimp only at heq; exfalso; omega)
          | exact hW.nodup a (List.mem_filter.mp ha4).1 b (List.mem_filter.mp hb4).1 heq
private theorem nonBeta8_full_LN (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .dupNeg) :
    FullAll9SubIntvReachInv (stepOpNet bridgeOf net uid vid).1 := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hwm : em.weight.fwd (portFloor G.U.slk.slack (.node uid .p0)) = portFloor G.U.slk.slack (.node vid .p0) := by have h := G.U.slk.wireSlack em hem; rwa [hmsrc, hmdst] at h
  have hLsl := G.U.slk.lamSlack u hu hut; rw [huid] at hLsl; have hNsl := G.U.slk.fanSlack v hv (Or.inr hvt); rw [hvid] at hNsl
  have hVGate := G.U.fanLaw v hv (Or.inr hvt); rw [hvid] at hVGate; have hvOk := G.U.effOk v hv (Or.inr hvt); rw [hvid] at hvOk; obtain ⟨hL2, Low, hLowB, hLowSw, hLowR, hL1⟩ := G.U.lamLaw u hu hut; rw [huid] at hL1 hL2
  let ku := G.U.slk.slack (.node uid .p0); let slL : PortSlot → Nat := fun sl => match sl with | .p0 => ku | .p1 => ku + 1 | .p2 => ku + 1
  let slF : PortSlot → Nat := fun _ => ku + 1
  let Tv : FanTok := ⟨v.fanIntv, G.U.eff vid⟩; let Tv' := bwdTok em.weight Tv; let T_new := shiftUpTok Tv'; let I_new := shiftUpIntv (bwdIntv em.weight (G.U.eff vid)); have hTv_wf : Tv.WF := ⟨v.fanIntv_wf, subIntvOrHighSlack_wf hvOk⟩
  have hTnew_wf : T_new.WF := shiftUpTok_wf (mapTok_wf em.weight.inv hTv_wf); have hTnew_ge1 : TokGeOne T_new := shiftUpTok_geOne Tv'; let fl0 : PortSlot → TokCtx → Prop := fun sl c => match sl with
    | .p0 => G.U.Valid (.node vid .p1) (mapTokCtx em.weight c) | .p2 => ∃ c0, G.U.Valid (.node vid .p1) (mapTokCtx em.weight c0) ∧ c = shiftUpTokCtx c0
    | .p1 => SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ G.U.Valid (.node vid .p1) (mapTokCtx em.weight c0)
  let fl1 : PortSlot → TokCtx → Prop := fun sl c => match sl with
    | .p0 => G.U.Valid (.node vid .p2) (mapTokCtx em.weight c) | .p2 => ∃ c0, G.U.Valid (.node vid .p2) (mapTokCtx em.weight c0) ∧ c = shiftUpTokCtx c0
    | .p1 => SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ G.U.Valid (.node vid .p2) (mapTokCtx em.weight c0)
  let ffP : PortSlot → TokCtx → Prop := fun sl => match sl with | .p0 => G.U.Valid (.node uid .p1) | .p1 => fl0 .p1 | .p2 => fl1 .p1
  let ffN : PortSlot → TokCtx → Prop := fun sl => match sl with | .p0 => G.U.Valid (.node uid .p2) | .p1 => fl0 .p2 | .p2 => fl1 .p2
  let pL := isPosPort (.posTag .lam); let pP := isPosPort (.posTag .dupPos); let pN := isPosPort (.negTag .dupNeg)
  let V' := updateEp G.U.Valid uid vid net.nextId fl0 fl1 ffP ffN; let eff' := updateEff G.U.eff net.nextId FanIntv.unit FanIntv.unit I_new I_new
  let sl' := updateEp G.U.slk.slack uid vid net.nextId slL slL slF slF; let pol' := updateEp G.pol uid vid net.nextId pL pL pP pN; have hbw := baseWires_tokLaws net G uid vid 4 fl0 fl1 ffP ffN slL slL slF slF pL pL pP pN
  have hold := oldNodes_tokLaws net G uid vid fl0 fl1 ffP ffN FanIntv.unit FanIntv.unit I_new I_new slL slL slF slF pL pL pP pN; have hwf_fl : ∀ (ep : PortEndpoint) (sl : PortSlot) (c : TokCtx),
      (match sl with
       | .p0 => G.U.Valid ep (mapTokCtx em.weight c) | .p2 => ∃ c0, G.U.Valid ep (mapTokCtx em.weight c0) ∧ c = shiftUpTokCtx c0
       | .p1 => SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ G.U.Valid ep (mapTokCtx em.weight c0)) →
      AllTokWF c := by
    intro ep sl c hc; cases sl with
    | p0 => have h1 := mapTokCtx_allTokWF em.weight.inv (G.U.wfCtx ep _ hc); rwa [mapTokCtx_bwd_fwd] at h1
    | p2 => rcases hc with ⟨c0, hc0, rfl⟩; have h1 := mapTokCtx_allTokWF em.weight.inv (G.U.wfCtx ep _ hc0); rw [mapTokCtx_bwd_fwd] at h1; exact shiftUpTokCtx_allTokWF h1
    | p1 => exact fun p hp => (hc.1 p hp).1
  have hsw_fl : ∀ (ep : PortEndpoint) (sl : PortSlot), DisjTokSwapClosed (fun c =>
      match sl with
      | .p0 => G.U.Valid ep (mapTokCtx em.weight c) | .p2 => ∃ c0, G.U.Valid ep (mapTokCtx em.weight c0) ∧ c = shiftUpTokCtx c0
      | .p1 => SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ G.U.Valid ep (mapTokCtx em.weight c0)) := by
    intro ep sl; cases sl with
    | p0 => exact disjTokSwapClosed_mapTokCtx em.weight (G.U.swapClosed ep) | p2 => exact disjTokSwapClosed_shiftUp_img (disjTokSwapClosed_mapTokCtx em.weight (G.U.swapClosed ep))
    | p1 =>
      have hH := disjTokSwapClosed_shiftUp_img (disjTokSwapClosed_mapTokCtx em.weight (G.U.swapClosed ep)); intro a d t1 t2 b1 b2 hdisj ⟨hsp, hlow, c0, hhi, hc0⟩
      rcases disjTokSwapClosed_split_pred hLowSw hH a d t1 t2 b1 b2 hdisj ⟨hsp, hlow, ⟨c0, hc0, hhi⟩⟩ with ⟨hsp', hlow', ⟨c0', hc0', hhi'⟩⟩; exact ⟨hsp', hlow', c0', hhi', hc0'⟩
  have hgp := updateEp_tokProps G uid vid fl0 fl1 ffP ffN
    (hwf_fl (.node vid .p1)) (hwf_fl (.node vid .p2))
    (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_fl _ .p1 | p2 => exact hwf_fl _ .p1) (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_fl _ .p2 | p2 => exact hwf_fl _ .p2)
    (hsw_fl (.node vid .p1)) (hsw_fl (.node vid .p2))
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact hsw_fl _ .p1 | p2 => exact hsw_fl _ .p1) (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact hsw_fl _ .p2 | p2 => exact hsw_fl _ .p2)
  have hreal_fl : ∀ (ep : PortEndpoint), (∀ σ, ∃ c, TokConsistentWith σ c ∧ G.U.Valid ep c) → ∀ (sl : PortSlot) (σ : TokOracle), ∃ c, TokConsistentWith σ c ∧ (match sl with
         | .p0 => G.U.Valid ep (mapTokCtx em.weight c) | .p2 => ∃ c0, G.U.Valid ep (mapTokCtx em.weight c0) ∧ c = shiftUpTokCtx c0
         | .p1 => SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ G.U.Valid ep (mapTokCtx em.weight c0)) := by
    intro ep hR sl σ; cases sl with
    | p0 => obtain ⟨c1, hc1, hv1⟩ := hR (mapTokOracle em.weight.inv σ); exact ⟨mapTokCtx em.weight.inv c1, (tokConsistentWith_mapTokCtx em.weight.inv σ c1).mp hc1, by rw [mapTokCtx_fwd_bwd]; exact hv1⟩
    | p2 =>
      obtain ⟨c1, hc1, hv1⟩ := hR (mapTokOracle em.weight.inv (shiftUpTokOracle σ))
      exact ⟨shiftUpTokCtx (mapTokCtx em.weight.inv c1), (tokConsistentWith_shiftUpTokCtx σ _).mp ((tokConsistentWith_mapTokCtx em.weight.inv _ c1).mp hc1), mapTokCtx em.weight.inv c1, by rw [mapTokCtx_fwd_bwd]; exact hv1, rfl⟩
    | p1 =>
      obtain ⟨cl, hcl_con, hcl_low⟩ := hLowR σ; obtain ⟨c1, h1_con, h1_val⟩ := hR (mapTokOracle em.weight.inv (shiftUpTokOracle σ)); let c0 := mapTokCtx em.weight.inv c1
      have hc0_val : G.U.Valid ep (mapTokCtx em.weight c0) := by rw [mapTokCtx_fwd_bwd]; exact h1_val
      have hc0_wf : AllTokWF c0 := by have := mapTokCtx_allTokWF em.weight.inv (G.U.wfCtx ep _ hc0_val); rwa [mapTokCtx_bwd_fwd] at this
      have hclB := hLowB cl hcl_low; have hsc_wf := shiftUpTokCtx_allTokWF hc0_wf; have hsc_ge := shiftUpTokCtx_allTokGeOne c0; refine ⟨cl ++ shiftUpTokCtx c0, tokConsistentWith_append_disjKeys (fun p hp q hq heq =>
                tok_hiLeOne_not_geOne (hclB.2 p hp) (hclB.1 p hp) (heq ▸ hsc_ge q hq)) hcl_con
                ((tokConsistentWith_shiftUpTokCtx σ c0).mp ((tokConsistentWith_mapTokCtx em.weight.inv _ c1).mp h1_con)),
              fun p hp => by rcases List.mem_append.mp hp with hl | hr; exact ⟨hclB.2 p hl, Or.inl (hclB.1 p hl)⟩; exact ⟨hsc_wf p hr, Or.inr (hsc_ge p hr)⟩,
              by rw [lowTokPart_append, lowTokPart_of_allTokHiLeOne hclB.1, lowTokPart_of_allTokGeOne hsc_wf hsc_ge, List.append_nil]; exact hcl_low,
              c0, by rw [highTokPart_append, highTokPart_of_allTokHiLeOne hclB.2 hclB.1, highTokPart_of_allTokGeOne hsc_ge, List.nil_append], hc0_val⟩
  have hFanNewEq : (⟨barrierPt (dupLamFan v.fanWire em.weight) (dupLamCount (FanStep.dupLam em.weight :: v.tower)),
      (dupLamFan v.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = shiftUpIntv (bwdIntv em.weight v.fanIntv) := by
    change (⟨barrierPt (dupLamFan v.fanWire em.weight) (v.dl + 1), (dupLamFan v.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = _; exact fanIntv_dupLamFan_eq_shiftUp v.fanWire em.weight v.dl
  have hOkNew : SubIntvOrHighSlack I_new
      ⟨barrierPt (dupLamFan v.fanWire em.weight) (dupLamCount (FanStep.dupLam em.weight :: v.tower)),
       (dupLamFan v.fanWire em.weight).fwd PosRat.one⟩ (PosRat.addNat (ku + 1) PosRat.one) := by
    rw [hFanNewEq, portFloor_succ_eq,
        show PosRat.addNat ku PosRat.one = em.weight.bwd (portFloor G.U.slk.slack (.node vid .p0)) by rw [← hwm, em.weight.bwd_fwd]; rfl]
    exact subIntvOrHighSlack_shiftUpIntv (subIntvOrHighSlack_bwdIntv em.weight hvOk)
  have hfN_gate : ∀ c, ffN .p0 c ↔ ∃ b c', PopTokCtx T_new b c c' ∧ (if b then ffN .p2 else ffN .p1) c' := by
    intro c; dsimp only [ffN, fl0, fl1]; rw [hL2 c]; constructor
    · rintro ⟨c0, hc0, rfl⟩
      obtain ⟨b, c1', hpopV, hvb⟩ := (hVGate (mapTokCtx em.weight c0)).mp ((hmLaw c0).mp hc0); change PopTokCtx Tv b _ _ at hpopV
      rw [show Tv = mapTok em.weight Tv' from (mapTok_bwdTok em.weight Tv).symm] at hpopV; obtain ⟨c1, rfl, hpop0⟩ := popTokCtx_bwdTokCtx em.weight hpopV
      exact ⟨b, shiftUpTokCtx c1, popTokCtx_shiftUpTokCtx hpop0, by cases b <;> exact ⟨c1, hvb, rfl⟩⟩
    · rintro ⟨b, c', hpop, hcb⟩
      have ⟨c1, hceq, hvb⟩ : ∃ c1, c' = shiftUpTokCtx c1 ∧ G.U.Valid (if b then .node vid .p2 else .node vid .p1) (mapTokCtx em.weight c1) := by cases b <;> rcases hcb with ⟨c1, hv1, rfl⟩ <;> exact ⟨c1, rfl, hv1⟩
      subst hceq; obtain ⟨c0, rfl, hpop0⟩ := popTokCtx_shiftUpTokCtx_back hpop; refine ⟨c0, (hmLaw c0).mpr ((hVGate _).mpr ⟨b, mapTokCtx em.weight c1, ?_, hvb⟩), rfl⟩
      have hp := popTokCtx_mapTokCtx em.weight hpop0; rwa [show mapTok em.weight Tv' = Tv from mapTok_bwdTok em.weight Tv] at hp
  have hfP_gate : ∀ c, ffP .p0 c ↔ ∃ b c', PopTokCtx T_new b c c' ∧ (if b then ffP .p2 else ffP .p1) c' := by
    intro c; dsimp only [ffP, fl0, fl1]; rw [hL1 c]; constructor
    · rintro ⟨hsp, hlow, c0, hhi, hc0⟩
      obtain ⟨b, c1', hpopV, hvb⟩ := (hVGate (mapTokCtx em.weight c0)).mp ((hmLaw c0).mp hc0); change PopTokCtx Tv b _ _ at hpopV
      rw [show Tv = mapTok em.weight Tv' from (mapTok_bwdTok em.weight Tv).symm] at hpopV; obtain ⟨c1, rfl, hpop0⟩ := popTokCtx_bwdTokCtx em.weight hpopV
      obtain ⟨c', hpopC, hsp', hlow', hhi'⟩ := popTokCtx_lift_from_highPart hTnew_wf hTnew_ge1 hsp (hhi ▸ popTokCtx_shiftUpTokCtx hpop0); exact ⟨b, c', hpopC, by cases b <;> exact ⟨hsp', by rw [hlow']; exact hlow, c1, hhi', hvb⟩⟩
    · rintro ⟨b, c', hpop, hcb⟩
      have ⟨hsp', hlow', c1, hhi', hvb⟩ : SplitTokWF c' ∧ Low (lowTokPart c') ∧ ∃ c1, highTokPart c' = shiftUpTokCtx c1 ∧ G.U.Valid (if b then .node vid .p2 else .node vid .p1) (mapTokCtx em.weight c1) := by cases b <;> exact hcb
      have hsp := (popTokCtx_geOne_split hTnew_wf hTnew_ge1 hpop).2 hsp'; obtain ⟨_, hlowEq, hpopH⟩ := (popTokCtx_geOne_split hTnew_wf hTnew_ge1 hpop).1 hsp
      rw [hhi'] at hpopH; obtain ⟨c0, hhi0, hpop0⟩ := popTokCtx_shiftUpTokCtx_back hpopH; refine ⟨hsp, by rw [← hlowEq]; exact hlow', c0, hhi0, (hmLaw c0).mpr ((hVGate _).mpr ⟨b, mapTokCtx em.weight c1, ?_, hvb⟩)⟩
      have hp := popTokCtx_mapTokCtx em.weight hpop0; rwa [show mapTok em.weight Tv' = Tv from mapTok_bwdTok em.weight Tv] at hp
  have hfr := fresh4_id_nodup net G.freshWF uid vid (.posTag .lam) (.posTag .lam) (.posTag .dupPos) (.negTag .dupNeg)
    0 0 v.origin v.origin PosHomeo.id PosHomeo.id (dupLamFan v.fanWire em.weight) (dupLamFan v.fanWire em.weight)
    0 0 v.baseJ v.baseJ [] [] (FanStep.dupLam em.weight :: v.tower) (FanStep.dupLam em.weight :: v.tower)
  have hTnew : ∀ t, (dupLamFan v.fanWire em.weight).fwd t =
      (evalFanTower (iterateHomeo genx v.baseJ) (FanStep.dupLam em.weight :: v.tower)).fwd t := fun t => by
    change (liftHomeo (PosHomeo.comp v.fanWire em.weight.inv)).fwd (genx.fwd t) =
      (liftHomeo (PosHomeo.comp (evalFanTower (iterateHomeo genx v.baseJ) v.tower) em.weight.inv)).fwd (genx.fwd t)
    exact liftHomeo_congr (fun s => congrArg em.weight.bwd (G.towerCons v hv (Or.inr hvt) s)) (genx.fwd t)
  unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; let wsLN : List OpWire :=
    ⟨.node net.nextId .p0, .sock 2, em.weight⟩ :: ⟨.node (net.nextId + 1) .p0, .sock 3, em.weight⟩ ::
    ⟨.node (net.nextId + 2) .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node (net.nextId + 3) .p0, PosHomeo.id⟩ ::
    ⟨.node net.nextId .p1, .node (net.nextId + 2) .p1, PosHomeo.id⟩ :: ⟨.node (net.nextId + 1) .p1, .node (net.nextId + 2) .p2, PosHomeo.id⟩ ::
    ⟨.node (net.nextId + 3) .p1, .node net.nextId .p2, PosHomeo.id⟩ :: ⟨.node (net.nextId + 3) .p2, .node (net.nextId + 1) .p2, PosHomeo.id⟩ ::
    remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let nsLN : List OpNode :=
    ⟨net.nextId, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨net.nextId + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
    ⟨net.nextId + 2, .posTag .dupPos, v.origin, dupLamFan v.fanWire em.weight, v.baseJ, FanStep.dupLam em.weight :: v.tower⟩ ::
    ⟨net.nextId + 3, .negTag .dupNeg, v.origin, dupLamFan v.fanWire em.weight, v.baseJ, FanStep.dupLam em.weight :: v.tower⟩ ::
    removeOpNodes uid vid net.nodes
  let netLN : OpNet := ⟨nsLN, contractSockets4Op wsLN, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩
  have hNoSock : ∀ e ∈ contractSockets4Op wsLN, ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock wsLN (forall_cons8
      (fun k hk => ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩) (fun k hk => ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩)
      (fun k hk => ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩) (fun k hk => ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩)
      (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hbw.noSock)
  have hWireLt := contractSockets4Op_wireLt wsLN (net.nextId + 4) (forall_cons8
    ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h)⟩
    ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h)⟩ ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; omega)⟩
    ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩
    ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ hbw.wireLt)
  have hPolW := contractSockets4Op_polWire wsLN pol' hNoSock (forall_cons8
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl), (fun h => False.elim (h 2 rfl))⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl), (fun h => False.elim (h 3 rfl))⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl), (fun h => False.elim (h 0 rfl))⟩
    ⟨(fun h => False.elim (h 1 rfl)), (fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl)⟩ hbw.polWire)
  let hSlk : ExactPortSlackCert netLN := ⟨sl',
    contractSockets4Op_wireSlack wsLN sl' (forall_cons8
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new0]; change em.weight.fwd (PosRat.addNat ku PosRat.one) = PosRat.addNat (G.U.slk.slack (.node vid .p1)) PosRat.one; rw [hNsl.1]; exact hwm)
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new1]; change em.weight.fwd (PosRat.addNat ku PosRat.one) = PosRat.addNat (G.U.slk.slack (.node vid .p2)) PosRat.one; rw [hNsl.2]; exact hwm)
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new2]; change PosRat.addNat (ku + 1) PosRat.one = PosRat.addNat (G.U.slk.slack (.node uid .p1)) PosRat.one; rw [hLsl.1])
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new3]; change PosRat.addNat (G.U.slk.slack (.node uid .p2)) PosRat.one = PosRat.addNat (ku + 1) PosRat.one; rw [hLsl.2])
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new0, updateEp_new2]; rfl)
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new1, updateEp_new2]; rfl)
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new3, updateEp_new0]; rfl)
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new3, updateEp_new1]; rfl) hbw.wireSlack),
    forall_cons4 (fun ht => by rcases ht with h | h <;> cases h) (fun ht => by rcases ht with h | h <;> cases h)
      (fun _ => ⟨by dsimp only [sl']; rw [updateEp_new2, updateEp_new2], by dsimp only [sl']; rw [updateEp_new2, updateEp_new2]⟩)
      (fun _ => ⟨by dsimp only [sl']; rw [updateEp_new3, updateEp_new3], by dsimp only [sl']; rw [updateEp_new3, updateEp_new3]⟩) hold.fanSlack,
    forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hold.appSlack,
    forall_cons4
      (fun _ => ⟨by dsimp only [sl']; rw [updateEp_new0, updateEp_new0], by dsimp only [sl']; rw [updateEp_new0, updateEp_new0]⟩)
      (fun _ => ⟨by dsimp only [sl']; rw [updateEp_new1, updateEp_new1], by dsimp only [sl']; rw [updateEp_new1, updateEp_new1]⟩)
      (fun h => by cases h) (fun h => by cases h) hold.lamSlack⟩
  have hEff2 : eff' (net.nextId + 2) = I_new := by unfold eff' updateEff; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hEff3 : eff' (net.nextId + 3) = I_new := by unfold eff' updateEff; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hRv1 : ∀ τ, ∃ c, TokConsistentWith τ c ∧ G.U.Valid (.node vid .p1) c := fun τ => by rw [← hvid]; exact G.U.realizable v hv .p1 τ
  have hRv2 : ∀ τ, ∃ c, TokConsistentWith τ c ∧ G.U.Valid (.node vid .p2) c := fun τ => by rw [← hvid]; exact G.U.realizable v hv .p2 τ
  exact ⟨{
    freshWF := ⟨hfr.1, hfr.2, hNoSock, hWireLt⟩
    towerCons := forall_cons4 (fun ht => by rcases ht with h | h <;> cases h) (fun ht => by rcases ht with h | h <;> cases h) (fun _ => hTnew) (fun _ => hTnew) (fun nd h => G.towerCons nd (List.mem_filter.mp h).1)
    posDupLam := forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun _ => by dsimp only [OpNode.dl, dupLamCount]; omega) (fun h => by cases h) (fun nd h => G.posDupLam nd (List.mem_filter.mp h).1)
    pol := pol', polRoot := G.polRoot
    polNode := forall_cons4 (fun _ => updateEp_new0 ..) (fun _ => updateEp_new1 ..) (fun _ => updateEp_new2 ..) (fun _ => updateEp_new3 ..) hold.polNode
    polWire := hPolW
    U := {
      Valid := V', eff := eff', slk := hSlk
      effOk := forall_cons4 (fun ht => by rcases ht with h | h <;> cases h) (fun ht => by rcases ht with h | h <;> cases h)
        (fun _ => by dsimp only [hSlk, sl']; unfold portFloor; rw [hEff2, updateEp_new2]; exact hOkNew)
        (fun _ => by dsimp only [hSlk, sl']; unfold portFloor; rw [hEff3, updateEp_new3]; exact hOkNew) hold.effOk
      wfCtx := hgp.wfCtx, swapClosed := hgp.swapClosed
      wireLaw := contractSockets4Op_tokWireLaw wsLN V' (forall_cons8
        (fun c => by dsimp only [V']; rw [updateEp_new0]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new1]; rfl)
        (fun c => by dsimp only [V']; rw [updateEp_new2, mapTokCtx_id]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new3, mapTokCtx_id]; rfl)
        (fun c => by dsimp only [V']; rw [updateEp_new0, updateEp_new2, mapTokCtx_id]) (fun c => by dsimp only [V']; rw [updateEp_new1, updateEp_new2, mapTokCtx_id])
        (fun c => by dsimp only [V']; rw [updateEp_new3, updateEp_new0, mapTokCtx_id]) (fun c => by dsimp only [V']; rw [updateEp_new3, updateEp_new1, mapTokCtx_id]) hbw.wireLaw)
      fanLaw := forall_cons4 (fun ht => by rcases ht with h | h <;> cases h) (fun ht => by rcases ht with h | h <;> cases h)
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff2, hFanNewEq]; simpa [V', updateEp_new2, Bool.apply_cond, T_new, Tv', Tv, I_new, shiftUpTok, bwdTok, mapTok, bwdIntv] using hfP_gate c)
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff3, hFanNewEq]; simpa [V', updateEp_new3, Bool.apply_cond, T_new, Tv', Tv, I_new, shiftUpTok, bwdTok, mapTok, bwdIntv] using hfN_gate c) hold.fanLaw
      appLaw := forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hold.appLaw
      lamLaw := forall_cons4
        (fun _ => ⟨fun c => by dsimp only [V']; rw [updateEp_new0, updateEp_new0], Low, hLowB, hLowSw, hLowR, fun c => by dsimp only [V']; rw [updateEp_new0, updateEp_new0]⟩)
        (fun _ => ⟨fun c => by dsimp only [V']; rw [updateEp_new1, updateEp_new1], Low, hLowB, hLowSw, hLowR, fun c => by dsimp only [V']; rw [updateEp_new1, updateEp_new1]⟩)
        (fun h => by cases h) (fun h => by cases h) hold.lamLaw
      realizable := forall_cons4
        (fun sl σ => by dsimp only [V']; rw [updateEp_new0]; exact hreal_fl (.node vid .p1) hRv1 sl σ) (fun sl σ => by dsimp only [V']; rw [updateEp_new1]; exact hreal_fl (.node vid .p2) hRv2 sl σ)
        (fun sl σ => by dsimp only [V']; rw [updateEp_new2]; cases sl with | p0 => dsimp only [ffP]; rw [← huid]; exact G.U.realizable u hu .p1 σ | p1 => exact hreal_fl (.node vid .p1) hRv1 .p1 σ | p2 => exact hreal_fl (.node vid .p2) hRv2 .p1 σ)
        (fun sl σ => by dsimp only [V']; rw [updateEp_new3]; cases sl with | p0 => dsimp only [ffN]; rw [← huid]; exact G.U.realizable u hu .p2 σ | p1 => exact hreal_fl (.node vid .p1) hRv1 .p2 σ | p2 => exact hreal_fl (.node vid .p2) hRv2 .p2 σ) hold.realizable
    }
  }⟩
private theorem nonBeta8_full_PA (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .app) :
    FullAll9SubIntvReachInv (stepOpNet bridgeOf net uid vid).1 := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hwm : em.weight.fwd (portFloor G.U.slk.slack (.node uid .p0)) = portFloor G.U.slk.slack (.node vid .p0) := by have h := G.U.slk.wireSlack em hem; rwa [hmsrc, hmdst] at h
  have hUsl := G.U.slk.fanSlack u hu (Or.inl hut); rw [huid] at hUsl; have hAsl := G.U.slk.appSlack v hv hvt; rw [hvid] at hAsl
  have hUGate := G.U.fanLaw u hu (Or.inl hut); rw [huid] at hUGate; have hALaw := G.U.appLaw v hv hvt; rw [hvid] at hALaw; have huOk := G.U.effOk u hu (Or.inl hut); rw [huid] at huOk
  let kv := G.U.slk.slack (.node vid .p0); let slV : PortSlot → Nat := fun _ => kv
  let I_new := mapIntv em.weight (G.U.eff uid); let T_new := mapTok em.weight ⟨u.fanIntv, G.U.eff uid⟩; let fa0 : PortSlot → TokCtx → Prop := fun _ c => G.U.Valid (.node uid .p1) (mapTokCtx em.weight.inv c)
  let fa1 : PortSlot → TokCtx → Prop := fun _ c => G.U.Valid (.node uid .p2) (mapTokCtx em.weight.inv c)
  let ffN : PortSlot → TokCtx → Prop := fun sl => match sl with | .p0 => G.U.Valid (.node vid .p1) | .p1 => fa0 .p1 | .p2 => fa1 .p1
  let ffP : PortSlot → TokCtx → Prop := fun sl => match sl with | .p0 => G.U.Valid (.node vid .p2) | .p1 => fa0 .p2 | .p2 => fa1 .p2
  let pA := isPosPort (.negTag .app); let pN := isPosPort (.negTag .dupNeg); let pP := isPosPort (.posTag .dupPos)
  let V' := updateEp G.U.Valid uid vid net.nextId fa0 fa1 ffN ffP; let eff' := updateEff G.U.eff net.nextId FanIntv.unit FanIntv.unit I_new I_new
  let sl' := updateEp G.U.slk.slack uid vid net.nextId slV slV slV slV; let pol' := updateEp G.pol uid vid net.nextId pA pA pN pP; have hbw := baseWires_tokLaws net G uid vid 4 fa0 fa1 ffN ffP slV slV slV slV pA pA pN pP
  have hold := oldNodes_tokLaws net G uid vid fa0 fa1 ffN ffP FanIntv.unit FanIntv.unit I_new I_new slV slV slV slV pA pA pN pP
  have hwf_fa : ∀ (ep : PortEndpoint) (c : TokCtx), G.U.Valid ep (mapTokCtx em.weight.inv c) → AllTokWF c := fun ep c hc => by have h1 := mapTokCtx_allTokWF em.weight (G.U.wfCtx ep _ hc); rwa [mapTokCtx_fwd_bwd] at h1
  have hgp := updateEp_tokProps G uid vid fa0 fa1 ffN ffP
    (fun _ => hwf_fa (.node uid .p1)) (fun _ => hwf_fa (.node uid .p2)) (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_fa _ | p2 => exact hwf_fa _)
    (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_fa _ | p2 => exact hwf_fa _)
    (fun _ => disjTokSwapClosed_mapTokCtx em.weight.inv (G.U.swapClosed _)) (fun _ => disjTokSwapClosed_mapTokCtx em.weight.inv (G.U.swapClosed _))
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (G.U.swapClosed _) | p2 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (G.U.swapClosed _))
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (G.U.swapClosed _) | p2 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (G.U.swapClosed _))
  have hFanNewEq : (⟨barrierPt (PosHomeo.comp u.fanWire em.weight) (dupLamCount (FanStep.dupCommP em.weight :: u.tower)),
      (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = mapIntv em.weight u.fanIntv := by
    change (⟨barrierPt (PosHomeo.comp u.fanWire em.weight) u.dl, (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = _; exact fanIntv_dupCommP_eq_mapIntv u.fanWire em.weight u.dl
  have hOkNew : SubIntvOrHighSlack I_new
      ⟨barrierPt (PosHomeo.comp u.fanWire em.weight) (dupLamCount (FanStep.dupCommP em.weight :: u.tower)),
       (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ (PosRat.addNat kv PosRat.one) := by
    rw [hFanNewEq]; change SubIntvOrHighSlack I_new (mapIntv em.weight u.fanIntv) (portFloor G.U.slk.slack (.node vid .p0)); rw [← hwm]; exact subIntvOrHighSlack_mapIntv em.weight huOk
  have hgate_PA : ∀ (ep : PortEndpoint), (∀ c, G.U.Valid ep c ↔ G.U.Valid (.node vid .p0) c) → ∀ c, G.U.Valid ep c ↔ ∃ b c', PopTokCtx T_new b c c' ∧
        G.U.Valid (if b then .node uid .p2 else .node uid .p1) (mapTokCtx em.weight.inv c') := by
    intro ep hep c; rw [hep c]; have h1 : G.U.Valid (.node vid .p0) c ↔ G.U.Valid (.node uid .p0) (mapTokCtx em.weight.inv c) := by have := hmLaw (mapTokCtx em.weight.inv c); rw [mapTokCtx_fwd_bwd] at this; exact this.symm
    rw [h1, hUGate]; constructor
    · rintro ⟨b, c', hpop, hvb⟩; have hpop' := popTokCtx_mapTokCtx em.weight hpop; rw [mapTokCtx_fwd_bwd] at hpop'
      exact ⟨b, mapTokCtx em.weight c', hpop', by rw [mapTokCtx_bwd_fwd]; exact hvb⟩
    · rintro ⟨b, c', hpop, hvb⟩; have hpop' := popTokCtx_mapTokCtx em.weight.inv hpop
      rw [show mapTok em.weight.inv T_new = ⟨u.fanIntv, G.U.eff uid⟩ from bwdTok_mapTok em.weight _] at hpop'; exact ⟨b, mapTokCtx em.weight.inv c', hpop', hvb⟩
  have hfr := fresh4_id_nodup net G.freshWF uid vid (.negTag .app) (.negTag .app) (.negTag .dupNeg) (.posTag .dupPos)
    0 0 u.origin u.origin PosHomeo.id PosHomeo.id (PosHomeo.comp u.fanWire em.weight) (PosHomeo.comp u.fanWire em.weight)
    0 0 u.baseJ u.baseJ [] [] (FanStep.dupCommP em.weight :: u.tower) (FanStep.dupCommP em.weight :: u.tower)
  have hTnew : ∀ t, (PosHomeo.comp u.fanWire em.weight).fwd t =
      (evalFanTower (iterateHomeo genx u.baseJ) (FanStep.dupCommP em.weight :: u.tower)).fwd t := fun t => by
    change em.weight.fwd (u.fanWire.fwd t) = em.weight.fwd _; rw [G.towerCons u hu (Or.inl hut) t]
  unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; let wsPA : List OpWire :=
    ⟨.sock 0, .node net.nextId .p0, em.weight⟩ :: ⟨.sock 1, .node (net.nextId + 1) .p0, em.weight⟩ ::
    ⟨.sock 2, .node (net.nextId + 2) .p0, PosHomeo.id⟩ :: ⟨.node (net.nextId + 3) .p0, .sock 3, PosHomeo.id⟩ ::
    ⟨.node (net.nextId + 2) .p1, .node net.nextId .p1, PosHomeo.id⟩ :: ⟨.node (net.nextId + 2) .p2, .node (net.nextId + 1) .p1, PosHomeo.id⟩ ::
    ⟨.node net.nextId .p2, .node (net.nextId + 3) .p1, PosHomeo.id⟩ :: ⟨.node (net.nextId + 1) .p2, .node (net.nextId + 3) .p2, PosHomeo.id⟩ ::
    remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let nsPA : List OpNode :=
    ⟨net.nextId, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨net.nextId + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
    ⟨net.nextId + 2, .negTag .dupNeg, u.origin, PosHomeo.comp u.fanWire em.weight, u.baseJ, FanStep.dupCommP em.weight :: u.tower⟩ ::
    ⟨net.nextId + 3, .posTag .dupPos, u.origin, PosHomeo.comp u.fanWire em.weight, u.baseJ, FanStep.dupCommP em.weight :: u.tower⟩ ::
    removeOpNodes uid vid net.nodes
  let netPA : OpNet := ⟨nsPA, contractSockets4Op wsPA, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩
  have hNoSock : ∀ e ∈ contractSockets4Op wsPA, ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock wsPA (forall_cons8
      (fun k hk => ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩) (fun k hk => ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩)
      (fun k hk => ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩) (fun k hk => ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩)
      (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hbw.noSock)
  have hWireLt := contractSockets4Op_wireLt wsPA (net.nextId + 4) (forall_cons8
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; omega)⟩
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h)⟩
    ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩
    ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ hbw.wireLt)
  have hPolW := contractSockets4Op_polWire wsPA pol' hNoSock (forall_cons8
    ⟨(fun h => False.elim (h 0 rfl)), (fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl)⟩
    ⟨(fun h => False.elim (h 1 rfl)), (fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl)⟩
    ⟨(fun h => False.elim (h 2 rfl)), (fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl), (fun h => False.elim (h 3 rfl))⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl)⟩ hbw.polWire)
  let hSlk : ExactPortSlackCert netPA := ⟨sl',
    contractSockets4Op_wireSlack wsPA sl' (forall_cons8
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new0]; change em.weight.fwd (PosRat.addNat (G.U.slk.slack (.node uid .p1)) PosRat.one) = PosRat.addNat kv PosRat.one; rw [hUsl.1]; exact hwm)
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new1]; change em.weight.fwd (PosRat.addNat (G.U.slk.slack (.node uid .p2)) PosRat.one) = PosRat.addNat kv PosRat.one; rw [hUsl.2]; exact hwm)
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new2]; change PosRat.addNat (G.U.slk.slack (.node vid .p1)) PosRat.one = PosRat.addNat kv PosRat.one; rw [hAsl.1])
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new3]; change PosRat.addNat kv PosRat.one = PosRat.addNat (G.U.slk.slack (.node vid .p2)) PosRat.one; rw [hAsl.2])
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new2, updateEp_new0]; rfl) (by dsimp only [sl']; unfold portFloor; rw [updateEp_new2, updateEp_new1]; rfl)
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new0, updateEp_new3]; rfl) (by dsimp only [sl']; unfold portFloor; rw [updateEp_new1, updateEp_new3]; rfl) hbw.wireSlack),
    forall_cons4 (fun ht => by rcases ht with h | h <;> cases h) (fun ht => by rcases ht with h | h <;> cases h)
      (fun _ => ⟨by dsimp only [sl']; rw [updateEp_new2, updateEp_new2], by dsimp only [sl']; rw [updateEp_new2, updateEp_new2]⟩)
      (fun _ => ⟨by dsimp only [sl']; rw [updateEp_new3, updateEp_new3], by dsimp only [sl']; rw [updateEp_new3, updateEp_new3]⟩) hold.fanSlack,
    forall_cons4
      (fun _ => ⟨by dsimp only [sl']; rw [updateEp_new0, updateEp_new0], by dsimp only [sl']; rw [updateEp_new0, updateEp_new0]⟩)
      (fun _ => ⟨by dsimp only [sl']; rw [updateEp_new1, updateEp_new1], by dsimp only [sl']; rw [updateEp_new1, updateEp_new1]⟩)
      (fun h => by cases h) (fun h => by cases h) hold.appSlack,
    forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hold.lamSlack⟩
  have hEff2 : eff' (net.nextId + 2) = I_new := by unfold eff' updateEff; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hEff3 : eff' (net.nextId + 3) = I_new := by unfold eff' updateEff; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hRu : ∀ sl' σ, ∃ c, TokConsistentWith σ c ∧ G.U.Valid (.node uid sl') (mapTokCtx em.weight.inv c) := fun sl' σ => by
    obtain ⟨c0, hc0, hv0⟩ := G.U.realizable u hu sl' (mapTokOracle em.weight σ); exact ⟨mapTokCtx em.weight c0, (tokConsistentWith_mapTokCtx em.weight σ c0).mp hc0, by rw [mapTokCtx_bwd_fwd, ← huid]; exact hv0⟩
  exact ⟨{
    freshWF := ⟨hfr.1, hfr.2, hNoSock, hWireLt⟩
    towerCons := forall_cons4 (fun ht => by rcases ht with h | h <;> cases h) (fun ht => by rcases ht with h | h <;> cases h) (fun _ => hTnew) (fun _ => hTnew) (fun nd h => G.towerCons nd (List.mem_filter.mp h).1)
    posDupLam := forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun _ => G.posDupLam u hu hut) (fun nd h => G.posDupLam nd (List.mem_filter.mp h).1)
    pol := pol', polRoot := G.polRoot
    polNode := forall_cons4 (fun _ => updateEp_new0 ..) (fun _ => updateEp_new1 ..) (fun _ => updateEp_new2 ..) (fun _ => updateEp_new3 ..) hold.polNode
    polWire := hPolW
    U := {
      Valid := V', eff := eff', slk := hSlk
      effOk := forall_cons4 (fun ht => by rcases ht with h | h <;> cases h) (fun ht => by rcases ht with h | h <;> cases h)
        (fun _ => by dsimp only [hSlk, sl']; unfold portFloor; rw [hEff2, updateEp_new2]; exact hOkNew)
        (fun _ => by dsimp only [hSlk, sl']; unfold portFloor; rw [hEff3, updateEp_new3]; exact hOkNew) hold.effOk
      wfCtx := hgp.wfCtx, swapClosed := hgp.swapClosed
      wireLaw := contractSockets4Op_tokWireLaw wsPA V' (forall_cons8
        (fun c => by dsimp only [V']; rw [updateEp_new0]; dsimp only [updateEp, fa0]; rw [mapTokCtx_bwd_fwd]) (fun c => by dsimp only [V']; rw [updateEp_new1]; dsimp only [updateEp, fa1]; rw [mapTokCtx_bwd_fwd])
        (fun c => by dsimp only [V']; rw [updateEp_new2, mapTokCtx_id]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new3, mapTokCtx_id]; rfl)
        (fun c => by dsimp only [V']; rw [updateEp_new2, updateEp_new0, mapTokCtx_id]) (fun c => by dsimp only [V']; rw [updateEp_new2, updateEp_new1, mapTokCtx_id])
        (fun c => by dsimp only [V']; rw [updateEp_new0, updateEp_new3, mapTokCtx_id]) (fun c => by dsimp only [V']; rw [updateEp_new1, updateEp_new3, mapTokCtx_id]) hbw.wireLaw)
      fanLaw := forall_cons4 (fun ht => by rcases ht with h | h <;> cases h) (fun ht => by rcases ht with h | h <;> cases h)
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff2, hFanNewEq]; simpa [V', updateEp_new2, ffN, fa0, fa1, Bool.apply_cond, T_new, I_new, mapTok] using hgate_PA (.node vid .p1) hALaw.1 c)
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff3, hFanNewEq]; simpa [V', updateEp_new3, ffP, fa0, fa1, Bool.apply_cond, T_new, I_new, mapTok] using hgate_PA (.node vid .p2) hALaw.2 c) hold.fanLaw
      appLaw := forall_cons4
        (fun _ => ⟨fun c => by dsimp only [V']; rw [updateEp_new0, updateEp_new0], fun c => by dsimp only [V']; rw [updateEp_new0, updateEp_new0]⟩)
        (fun _ => ⟨fun c => by dsimp only [V']; rw [updateEp_new1, updateEp_new1], fun c => by dsimp only [V']; rw [updateEp_new1, updateEp_new1]⟩)
        (fun h => by cases h) (fun h => by cases h) hold.appLaw
      lamLaw := forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hold.lamLaw
      realizable := forall_cons4
        (fun _ σ => by dsimp only [V']; rw [updateEp_new0]; exact hRu .p1 σ) (fun _ σ => by dsimp only [V']; rw [updateEp_new1]; exact hRu .p2 σ)
        (fun sl σ => by dsimp only [V']; rw [updateEp_new2]; cases sl with | p0 => dsimp only [ffN]; rw [← hvid]; exact G.U.realizable v hv .p1 σ | p1 => exact hRu .p1 σ | p2 => exact hRu .p2 σ)
        (fun sl σ => by dsimp only [V']; rw [updateEp_new3]; cases sl with | p0 => dsimp only [ffP]; rw [← hvid]; exact G.U.realizable v hv .p2 σ | p1 => exact hRu .p1 σ | p2 => exact hRu .p2 σ) hold.realizable
    }
  }⟩
private theorem nonBeta8_full_PN_ann (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg) (hann : em.weight.fwd u.fanPt = v.fanPt) :
    FullAll9SubIntvReachInv (stepOpNet bridgeOf net uid vid).1 := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hwm : em.weight.fwd (portFloor G.U.slk.slack (.node uid .p0)) = portFloor G.U.slk.slack (.node vid .p0) := by have h := G.U.slk.wireSlack em hem; rwa [hmsrc, hmdst] at h
  have hUGate := G.U.fanLaw u hu (Or.inl hut); rw [huid] at hUGate; have hVGate := G.U.fanLaw v hv (Or.inr hvt); rw [hvid] at hVGate
  have huOk := G.U.effOk u hu (Or.inl hut); rw [huid] at huOk; have hvOk := G.U.effOk v hv (Or.inr hvt); rw [hvid] at hvOk
  have hUsl := G.U.slk.fanSlack u hu (Or.inl hut); rw [huid] at hUsl; have hVsl := G.U.slk.fanSlack v hv (Or.inr hvt); rw [hvid] at hVsl
  have hde := unifiedTokSubIntv_tok_disjOrEq G.U hu hv hem hut hvt (huid ▸ hmsrc) (hvid ▸ hmdst); rw [huid, hvid] at hde
  let Tu : FanTok := ⟨u.fanIntv, G.U.eff uid⟩; let Tv : FanTok := ⟨v.fanIntv, G.U.eff vid⟩; let Tu' := mapTok em.weight Tu
  have hTu_wf : Tu.WF := ⟨u.fanIntv_wf, subIntvOrHighSlack_wf huOk⟩; have hTv_wf : Tv.WF := ⟨v.fanIntv_wf, subIntvOrHighSlack_wf hvOk⟩; have hTokEq : Tu' = Tv := hde.elim id (fun hdj => False.elim (by
    rcases hdj.1 with ⟨bv, hbvLo, hle⟩ | ⟨bu', hbuLo, hle⟩
    · exact PosRat.lt_irrefl v.fanPt (PosRat.lt_of_le_of_lt (hann ▸ hle) (v.fanIntv_wf bv hbvLo))
    · exact PosRat.lt_irrefl (em.weight.fwd u.fanPt) (PosRat.lt_of_le_of_lt (hann.symm ▸ hle) (mapIntv_wf em.weight u.fanIntv_wf bu' hbuLo))))
  unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; rw [if_pos hann]; dsimp only; have hMatch : ∀ (b : Bool) (c : TokCtx),
      G.U.Valid (if b then .node uid .p2 else .node uid .p1) c ↔
      G.U.Valid (if b then .node vid .p2 else .node vid .p1) (mapTokCtx em.weight c) := by
    intro b c; constructor
    · intro hcu; have hcV : G.U.Valid (.node vid .p0) ((Tv, b) :: mapTokCtx em.weight c) := by
        have h1 := (hmLaw _).mp ((hUGate _).mpr ⟨b, c, PopTokCtx.here c, hcu⟩); change G.U.Valid (.node vid .p0) ((Tu', b) :: mapTokCtx em.weight c) at h1; rwa [hTokEq] at h1
      obtain ⟨b', c', hpop, hcb'⟩ := (hVGate _).mp hcV; obtain ⟨rfl, rfl⟩ := popTokCtx_unique hTv_wf (PopTokCtx.here _) hpop; exact hcb'
    · intro hcv; have hc0 : G.U.Valid (.node uid .p0) ((Tu, b) :: c) := by
        apply (hmLaw _).mpr; change G.U.Valid (.node vid .p0) ((Tu', b) :: mapTokCtx em.weight c); rw [hTokEq]; exact (hVGate _).mpr ⟨b, mapTokCtx em.weight c, PopTokCtx.here _, hcv⟩
      obtain ⟨b', c', hpop, hcb'⟩ := (hUGate _).mp hc0; obtain ⟨rfl, rfl⟩ := popTokCtx_unique hTu_wf (PopTokCtx.here _) hpop; exact hcb'
  let dF : PortSlot → TokCtx → Prop := fun _ => G.U.Valid .root; let dS : PortSlot → Nat := fun _ => 0; let dP : PortSlot → Bool := fun _ => false
  let V' := updateEp G.U.Valid uid vid net.nextId dF dF dF dF; let eff' := updateEff G.U.eff net.nextId FanIntv.unit FanIntv.unit FanIntv.unit FanIntv.unit
  let sl' := updateEp G.U.slk.slack uid vid net.nextId dS dS dS dS; let pol' := updateEp G.pol uid vid net.nextId dP dP dP dP; have hbw := baseWires_tokLaws net G uid vid 0 dF dF dF dF dS dS dS dS dP dP dP dP
  have hold := oldNodes_tokLaws net G uid vid dF dF dF dF FanIntv.unit FanIntv.unit FanIntv.unit FanIntv.unit dS dS dS dS dP dP dP dP
  have hgp := updateEp_tokProps G uid vid dF dF dF dF (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root)
    (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root)
  let wsAnn : List OpWire := ⟨.sock 0, .sock 2, em.weight⟩ :: ⟨.sock 1, .sock 3, em.weight⟩ :: remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  have hNoSock : ∀ e ∈ contractSockets4Op wsAnn, ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock wsAnn (fun e he k hk => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
        · exact hbw.noSock e h2 k hk)
  exact ⟨{
    freshWF := ⟨fun nd h => G.freshWF.idLt nd (List.mem_filter.mp h).1, fun a ha b hb => G.freshWF.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
                hNoSock, contractSockets4Op_wireLt _ _ (fun e he => by
                  rcases List.mem_cons.mp he with rfl | h1
                  · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
                    · simpa using hbw.wireLt e h2)⟩
    towerCons := fun nd h => G.towerCons nd (List.mem_filter.mp h).1
    posDupLam := fun nd h => G.posDupLam nd (List.mem_filter.mp h).1
    pol := pol', polRoot := G.polRoot, polNode := hold.polNode
    polWire := contractSockets4Op_polWire _ pol' hNoSock (fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun h => False.elim (h 0 rfl), fun h => False.elim (h 2 rfl)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun h => False.elim (h 1 rfl), fun h => False.elim (h 3 rfl)⟩
        · exact hbw.polWire e h2)
    U := {
      Valid := V', eff := eff'
      slk := ⟨sl', contractSockets4Op_wireSlack _ sl' (fun e he => by
        rcases List.mem_cons.mp he with rfl | h1
        · change em.weight.fwd (portFloor G.U.slk.slack (.node uid .p1)) = portFloor G.U.slk.slack (.node vid .p1); unfold portFloor; rw [hUsl.1, hVsl.1]; exact hwm
        · rcases List.mem_cons.mp h1 with rfl | h2
          · change em.weight.fwd (portFloor G.U.slk.slack (.node uid .p2)) = portFloor G.U.slk.slack (.node vid .p2); unfold portFloor; rw [hUsl.2, hVsl.2]; exact hwm
          · exact hbw.wireSlack e h2), hold.fanSlack, hold.appSlack, hold.lamSlack⟩
      effOk := hold.effOk, wfCtx := hgp.wfCtx, swapClosed := hgp.swapClosed
      wireLaw := contractSockets4Op_tokWireLaw _ V' (fun e he c => by
        rcases List.mem_cons.mp he with rfl | h1; · exact hMatch false c
        · rcases List.mem_cons.mp h1 with rfl | h2; · exact hMatch true c
          · exact hbw.wireLaw e h2 c)
      fanLaw := hold.fanLaw, appLaw := hold.appLaw, lamLaw := hold.lamLaw, realizable := hold.realizable
    }
  }⟩
private theorem nonBeta8_full_PN_comm (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg) (hann : em.weight.fwd u.fanPt ≠ v.fanPt) :
    FullAll9SubIntvReachInv (stepOpNet bridgeOf net uid vid).1 := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hwm : em.weight.fwd (portFloor G.U.slk.slack (.node uid .p0)) = portFloor G.U.slk.slack (.node vid .p0) := by have h := G.U.slk.wireSlack em hem; rwa [hmsrc, hmdst] at h
  have hUGate := G.U.fanLaw u hu (Or.inl hut); rw [huid] at hUGate; have hVGate := G.U.fanLaw v hv (Or.inr hvt); rw [hvid] at hVGate
  have huOk := G.U.effOk u hu (Or.inl hut); rw [huid] at huOk; have hvOk := G.U.effOk v hv (Or.inr hvt); rw [hvid] at hvOk
  have hUsl := G.U.slk.fanSlack u hu (Or.inl hut); rw [huid] at hUsl; have hVsl := G.U.slk.fanSlack v hv (Or.inr hvt); rw [hvid] at hVsl
  have hde := unifiedTokSubIntv_tok_disjOrEq G.U hu hv hem hut hvt (huid ▸ hmsrc) (hvid ▸ hmdst); rw [huid, hvid] at hde; let Iu := G.U.eff uid; let Iv := G.U.eff vid; let Iu' := mapIntv em.weight Iu; let Iv' := bwdIntv em.weight Iv
  let Tu : FanTok := ⟨u.fanIntv, Iu⟩; let Tv : FanTok := ⟨v.fanIntv, Iv⟩; let Tu' := mapTok em.weight Tu; let Tv' := bwdTok em.weight Tv
  have hTu_wf : Tu.WF := ⟨u.fanIntv_wf, subIntvOrHighSlack_wf huOk⟩; have hTv_wf : Tv.WF := ⟨v.fanIntv_wf, subIntvOrHighSlack_wf hvOk⟩
  have hDisj' : TokDisj Tu' Tv := hde.elim (fun heq => False.elim (hann (congrArg (fun t => t.fan.hi) heq))) id; have hDisj : TokDisj Tu Tv' := by
    have h1 := (mapTok_disj_iff em.weight.inv Tu' Tv).mpr hDisj'; rwa [show mapTok em.weight.inv Tu' = Tu from bwdTok_mapTok em.weight Tu] at h1
  have hTv'_wf : Tv'.WF := mapTok_wf em.weight.inv hTv_wf; have hne_u_v' : Tu ≠ Tv' := tokDisj_ne hTu_wf hDisj; unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; rw [if_neg hann]; dsimp only
  let ku := G.U.slk.slack (.node uid .p0); let kv := G.U.slk.slack (.node vid .p0); let slU : PortSlot → Nat := fun _ => ku; let slV : PortSlot → Nat := fun _ => kv
  let fcn0 : PortSlot → TokCtx → Prop := fun sl c => match sl with
    | .p0 => G.U.Valid (.node uid .p1) c | .p1 => G.U.Valid (.node uid .p1) ((Tv', false) :: c) | .p2 => G.U.Valid (.node uid .p1) ((Tv', true) :: c)
  let fcn1 : PortSlot → TokCtx → Prop := fun sl c => match sl with
    | .p0 => G.U.Valid (.node uid .p2) c | .p1 => G.U.Valid (.node uid .p2) ((Tv', false) :: c) | .p2 => G.U.Valid (.node uid .p2) ((Tv', true) :: c)
  let fcp0 : PortSlot → TokCtx → Prop := fun sl c => match sl with
    | .p0 => G.U.Valid (.node vid .p1) c | .p1 => G.U.Valid (.node uid .p1) ((Tv', false) :: mapTokCtx em.weight.inv c) | .p2 => G.U.Valid (.node uid .p2) ((Tv', false) :: mapTokCtx em.weight.inv c)
  let fcp1 : PortSlot → TokCtx → Prop := fun sl c => match sl with
    | .p0 => G.U.Valid (.node vid .p2) c | .p1 => G.U.Valid (.node uid .p1) ((Tv', true) :: mapTokCtx em.weight.inv c) | .p2 => G.U.Valid (.node uid .p2) ((Tv', true) :: mapTokCtx em.weight.inv c)
  let pN := isPosPort (.negTag .dupNeg); let pP := isPosPort (.posTag .dupPos); let V' := updateEp G.U.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1
  let eff' := updateEff G.U.eff net.nextId Iv' Iv' Iu' Iu'; let sl' := updateEp G.U.slk.slack uid vid net.nextId slU slU slV slV; let pol' := updateEp G.pol uid vid net.nextId pN pN pP pP
  have hbw := baseWires_tokLaws net G uid vid 4 fcn0 fcn1 fcp0 fcp1 slU slU slV slV pN pN pP pP; have hold := oldNodes_tokLaws net G uid vid fcn0 fcn1 fcp0 fcp1 Iv' Iv' Iu' Iu' slU slU slV slV pN pN pP pP
  have hwf_cons : ∀ (ep : PortEndpoint) (bj : Bool) (c : TokCtx), G.U.Valid ep ((Tv', bj) :: c) → AllTokWF c := fun ep bj c hc p hp => G.U.wfCtx ep _ hc p (List.mem_cons_of_mem _ hp)
  have hwf_consM : ∀ (ep : PortEndpoint) (bj : Bool) (c : TokCtx), G.U.Valid ep ((Tv', bj) :: mapTokCtx em.weight.inv c) → AllTokWF c :=
    fun ep bj c hc => by have h1 := mapTokCtx_allTokWF em.weight (hwf_cons ep bj _ hc); rwa [mapTokCtx_fwd_bwd] at h1
  have hgp := updateEp_tokProps G uid vid fcn0 fcn1 fcp0 fcp1
    (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_cons _ false | p2 => exact hwf_cons _ true) (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_cons _ false | p2 => exact hwf_cons _ true)
    (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_consM _ false | p2 => exact hwf_consM _ false)
    (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_consM _ true | p2 => exact hwf_consM _ true)
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact disjTokSwapClosed_cons (G.U.swapClosed _) _ | p2 => exact disjTokSwapClosed_cons (G.U.swapClosed _) _)
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact disjTokSwapClosed_cons (G.U.swapClosed _) _ | p2 => exact disjTokSwapClosed_cons (G.U.swapClosed _) _)
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (disjTokSwapClosed_cons (G.U.swapClosed _) _) | p2 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (disjTokSwapClosed_cons (G.U.swapClosed _) _))
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (disjTokSwapClosed_cons (G.U.swapClosed _) _) | p2 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (disjTokSwapClosed_cons (G.U.swapClosed _) _))
  have hcn_gate : ∀ (bi : Bool) (c : TokCtx),
      G.U.Valid (if bi then .node uid .p2 else .node uid .p1) c ↔
      ∃ bj c', PopTokCtx Tv' bj c c' ∧ G.U.Valid (if bi then .node uid .p2 else .node uid .p1) ((Tv', bj) :: c') := by
    intro bi c; constructor
    · intro hcu; obtain ⟨bj, cv', hpopV, _⟩ := (hVGate _).mp ((hmLaw _).mp ((hUGate _).mpr ⟨bi, c, PopTokCtx.here c, hcu⟩))
      have hpop0 := popTokCtx_mapTokCtx em.weight.inv hpopV; rw [show mapTok em.weight.inv Tv = Tv' from rfl, mapTokCtx_bwd_fwd] at hpop0
      obtain ⟨c', _, hpopC⟩ := popTokCtx_cons_of_ne hne_u_v'.symm hpop0; exact ⟨bj, c', hpopC, (disjTokSwapClosed_iff_popTokCtx (G.U.swapClosed _) hpopC).mp hcu⟩
    · rintro ⟨bj, c', hpopC, hcons⟩; exact (disjTokSwapClosed_iff_popTokCtx (G.U.swapClosed _) hpopC).mpr hcons
  have hcp_gate : ∀ (bj : Bool) (c : TokCtx),
      G.U.Valid (if bj then .node vid .p2 else .node vid .p1) c ↔
      ∃ bi c', PopTokCtx Tu' bi c c' ∧ G.U.Valid (if bi then .node uid .p2 else .node uid .p1) ((Tv', bj) :: mapTokCtx em.weight.inv c') := by
    intro bj c; constructor
    · intro hcv; have hcU : G.U.Valid (.node uid .p0) ((Tv', bj) :: mapTokCtx em.weight.inv c) := by
        apply (hmLaw _).mpr; change G.U.Valid (.node vid .p0) ((mapTok em.weight Tv', bj) :: mapTokCtx em.weight (mapTokCtx em.weight.inv c)); rw [mapTok_bwdTok, mapTokCtx_fwd_bwd]; exact (hVGate _).mpr ⟨bj, c, PopTokCtx.here c, hcv⟩
      obtain ⟨bi, cu', hpopU, hcub⟩ := (hUGate _).mp hcU; obtain ⟨c0', rfl, hpop0⟩ := popTokCtx_cons_of_ne hne_u_v' hpopU
      have hpopM := popTokCtx_mapTokCtx em.weight hpop0; rw [mapTokCtx_fwd_bwd] at hpopM; exact ⟨bi, mapTokCtx em.weight c0', hpopM, by rw [mapTokCtx_bwd_fwd]; exact hcub⟩
    · rintro ⟨bi, c', hpopC, hcub⟩
      have hpop0 := popTokCtx_mapTokCtx em.weight.inv hpopC; rw [show mapTok em.weight.inv Tu' = Tu from bwdTok_mapTok em.weight Tu] at hpop0; have hcU : G.U.Valid (.node uid .p0) ((Tv', bj) :: mapTokCtx em.weight.inv c) :=
        (hUGate _).mpr ⟨bi, (Tv', bj) :: mapTokCtx em.weight.inv c', PopTokCtx.skip Tv' bj hDisj hpop0, hcub⟩
      have hcV : G.U.Valid (.node vid .p0) ((Tv, bj) :: c) := by
        have h1 := (hmLaw _).mp hcU; change G.U.Valid (.node vid .p0) ((mapTok em.weight Tv', bj) :: mapTokCtx em.weight (mapTokCtx em.weight.inv c)) at h1; rwa [mapTok_bwdTok, mapTokCtx_fwd_bwd] at h1
      obtain ⟨bj', cv', hpopV, hcvb⟩ := (hVGate _).mp hcV; obtain ⟨rfl, rfl⟩ := popTokCtx_unique hTv_wf (PopTokCtx.here c) hpopV; exact hcvb
  have hRealBranch : ∀ (bi bj : Bool) (σ : TokOracle),
      ∃ c, TokConsistentWith σ c ∧ G.U.Valid (if bi then .node uid .p2 else .node uid .p1) ((Tv', bj) :: c) := by
    intro bi bj σ; obtain ⟨c0, hcon0, hval0⟩ := G.U.realizable u hu (if bi then .p2 else .p1) (shiftTokOracle Tv' bj σ)
    have hval1 : G.U.Valid (if bi then .node uid .p2 else .node uid .p1) c0 := by cases bi <;> simpa [huid] using hval0
    obtain ⟨bj', c', hpopC, hcons⟩ := (hcn_gate bi c0).mp hval1; obtain ⟨hbj', htail⟩ := tokConsistentWith_popTokCtx hTv'_wf hpopC (shiftTokOracle Tv' bj σ) hcon0
    have hσ0 : shiftTokOracle Tv' bj σ Tv' 0 = bj := by unfold shiftTokOracle; simp
    rw [hσ0] at hbj'; subst hbj'; rw [tailTokOracle_shiftTokOracle] at htail; exact ⟨c', htail, hcons⟩
  have hFanN : (⟨barrierPt (PosHomeo.comp v.fanWire em.weight.inv) (dupLamCount (FanStep.dupCommN em.weight :: v.tower)),
      (PosHomeo.comp v.fanWire em.weight.inv).fwd PosRat.one⟩ : FanIntv) = bwdIntv em.weight v.fanIntv := by
    change (⟨barrierPt (PosHomeo.comp v.fanWire em.weight.inv) v.dl, (PosHomeo.comp v.fanWire em.weight.inv).fwd PosRat.one⟩ : FanIntv) = _; exact fanIntv_dupCommN_eq_bwdIntv v.fanWire em.weight v.dl
  have hFanP : (⟨barrierPt (PosHomeo.comp u.fanWire em.weight) (dupLamCount (FanStep.dupCommP em.weight :: u.tower)),
      (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = mapIntv em.weight u.fanIntv := by
    change (⟨barrierPt (PosHomeo.comp u.fanWire em.weight) u.dl, (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = _; exact fanIntv_dupCommP_eq_mapIntv u.fanWire em.weight u.dl
  have hOkN : SubIntvOrHighSlack Iv'
      ⟨barrierPt (PosHomeo.comp v.fanWire em.weight.inv) (dupLamCount (FanStep.dupCommN em.weight :: v.tower)),
       (PosHomeo.comp v.fanWire em.weight.inv).fwd PosRat.one⟩ (PosRat.addNat ku PosRat.one) := by
    rw [hFanN, show PosRat.addNat ku PosRat.one = em.weight.bwd (portFloor G.U.slk.slack (.node vid .p0)) by rw [← hwm, em.weight.bwd_fwd]; rfl]; exact subIntvOrHighSlack_bwdIntv em.weight hvOk
  have hOkP : SubIntvOrHighSlack Iu'
      ⟨barrierPt (PosHomeo.comp u.fanWire em.weight) (dupLamCount (FanStep.dupCommP em.weight :: u.tower)),
       (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ (PosRat.addNat kv PosRat.one) := by
    rw [hFanP]; change SubIntvOrHighSlack Iu' (mapIntv em.weight u.fanIntv) (portFloor G.U.slk.slack (.node vid .p0)); rw [← hwm]; exact subIntvOrHighSlack_mapIntv em.weight huOk
  have hfr := fresh4_id_nodup net G.freshWF uid vid (.negTag .dupNeg) (.negTag .dupNeg) (.posTag .dupPos) (.posTag .dupPos)
    v.origin v.origin u.origin u.origin (PosHomeo.comp v.fanWire em.weight.inv) (PosHomeo.comp v.fanWire em.weight.inv)
    (PosHomeo.comp u.fanWire em.weight) (PosHomeo.comp u.fanWire em.weight) v.baseJ v.baseJ u.baseJ u.baseJ
    (FanStep.dupCommN em.weight :: v.tower) (FanStep.dupCommN em.weight :: v.tower)
    (FanStep.dupCommP em.weight :: u.tower) (FanStep.dupCommP em.weight :: u.tower)
  have hTN : ∀ t, (PosHomeo.comp v.fanWire em.weight.inv).fwd t = (evalFanTower (iterateHomeo genx v.baseJ) (FanStep.dupCommN em.weight :: v.tower)).fwd t :=
    fun t => by change em.weight.bwd (v.fanWire.fwd t) = em.weight.bwd _; rw [G.towerCons v hv (Or.inr hvt) t]
  have hTP : ∀ t, (PosHomeo.comp u.fanWire em.weight).fwd t = (evalFanTower (iterateHomeo genx u.baseJ) (FanStep.dupCommP em.weight :: u.tower)).fwd t :=
    fun t => by change em.weight.fwd (u.fanWire.fwd t) = em.weight.fwd _; rw [G.towerCons u hu (Or.inl hut) t]
  let wsComm : List OpWire :=
    ⟨.sock 0, .node net.nextId .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node (net.nextId + 1) .p0, PosHomeo.id⟩ ::
    ⟨.node (net.nextId + 2) .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node (net.nextId + 3) .p0, .sock 3, PosHomeo.id⟩ ::
    ⟨.node net.nextId .p1, .node (net.nextId + 2) .p1, em.weight⟩ :: ⟨.node net.nextId .p2, .node (net.nextId + 3) .p1, em.weight⟩ ::
    ⟨.node (net.nextId + 1) .p1, .node (net.nextId + 2) .p2, em.weight⟩ :: ⟨.node (net.nextId + 1) .p2, .node (net.nextId + 3) .p2, em.weight⟩ ::
    remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let nsComm : List OpNode :=
    ⟨net.nextId, .negTag .dupNeg, v.origin, PosHomeo.comp v.fanWire em.weight.inv, v.baseJ, FanStep.dupCommN em.weight :: v.tower⟩ ::
    ⟨net.nextId + 1, .negTag .dupNeg, v.origin, PosHomeo.comp v.fanWire em.weight.inv, v.baseJ, FanStep.dupCommN em.weight :: v.tower⟩ ::
    ⟨net.nextId + 2, .posTag .dupPos, u.origin, PosHomeo.comp u.fanWire em.weight, u.baseJ, FanStep.dupCommP em.weight :: u.tower⟩ ::
    ⟨net.nextId + 3, .posTag .dupPos, u.origin, PosHomeo.comp u.fanWire em.weight, u.baseJ, FanStep.dupCommP em.weight :: u.tower⟩ ::
    removeOpNodes uid vid net.nodes
  let netC : OpNet := ⟨nsComm, contractSockets4Op wsComm, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩
  have hNoSock : ∀ e ∈ contractSockets4Op wsComm, ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock wsComm (forall_cons8
      (fun k hk => ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩) (fun k hk => ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩)
      (fun k hk => ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩) (fun k hk => ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩)
      (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hbw.noSock)
  have hWireLt := contractSockets4Op_wireLt wsComm (net.nextId + 4) (forall_cons8
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; omega)⟩
    ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h)⟩
    ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩
    ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ hbw.wireLt)
  have hPolW := contractSockets4Op_polWire wsComm pol' hNoSock (forall_cons8
    ⟨(fun h => False.elim (h 0 rfl)), (fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl)⟩
    ⟨(fun h => False.elim (h 1 rfl)), (fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl), (fun h => False.elim (h 2 rfl))⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl), (fun h => False.elim (h 3 rfl))⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl)⟩ hbw.polWire)
  let hSlk : ExactPortSlackCert netC := ⟨sl',
    contractSockets4Op_wireSlack wsComm sl' (forall_cons8
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new0]; change PosRat.addNat (G.U.slk.slack (.node uid .p1)) PosRat.one = PosRat.addNat ku PosRat.one; rw [hUsl.1])
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new1]; change PosRat.addNat (G.U.slk.slack (.node uid .p2)) PosRat.one = PosRat.addNat ku PosRat.one; rw [hUsl.2])
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new2]; change PosRat.addNat kv PosRat.one = PosRat.addNat (G.U.slk.slack (.node vid .p1)) PosRat.one; rw [hVsl.1])
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new3]; change PosRat.addNat kv PosRat.one = PosRat.addNat (G.U.slk.slack (.node vid .p2)) PosRat.one; rw [hVsl.2])
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new0, updateEp_new2]; exact hwm) (by dsimp only [sl']; unfold portFloor; rw [updateEp_new0, updateEp_new3]; exact hwm)
      (by dsimp only [sl']; unfold portFloor; rw [updateEp_new1, updateEp_new2]; exact hwm) (by dsimp only [sl']; unfold portFloor; rw [updateEp_new1, updateEp_new3]; exact hwm) hbw.wireSlack),
    forall_cons4
      (fun _ => ⟨by dsimp only [sl']; rw [updateEp_new0, updateEp_new0], by dsimp only [sl']; rw [updateEp_new0, updateEp_new0]⟩)
      (fun _ => ⟨by dsimp only [sl']; rw [updateEp_new1, updateEp_new1], by dsimp only [sl']; rw [updateEp_new1, updateEp_new1]⟩)
      (fun _ => ⟨by dsimp only [sl']; rw [updateEp_new2, updateEp_new2], by dsimp only [sl']; rw [updateEp_new2, updateEp_new2]⟩)
      (fun _ => ⟨by dsimp only [sl']; rw [updateEp_new3, updateEp_new3], by dsimp only [sl']; rw [updateEp_new3, updateEp_new3]⟩) hold.fanSlack,
    forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hold.appSlack,
    forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hold.lamSlack⟩
  have hEff0 : eff' net.nextId = Iv' := by unfold eff' updateEff; exact if_pos rfl
  have hEff1 : eff' (net.nextId + 1) = Iv' := by unfold eff' updateEff; rw [if_neg (by omega), if_pos rfl]
  have hEff2 : eff' (net.nextId + 2) = Iu' := by unfold eff' updateEff; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hEff3 : eff' (net.nextId + 3) = Iu' := by unfold eff' updateEff; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hRM : ∀ (bi bj : Bool) σ, ∃ c, TokConsistentWith σ c ∧ G.U.Valid (if bi then .node uid .p2 else .node uid .p1) ((Tv', bj) :: mapTokCtx em.weight.inv c) := fun bi bj σ => by
    obtain ⟨c0, hcon0, hval0⟩ := hRealBranch bi bj (mapTokOracle em.weight σ); exact ⟨mapTokCtx em.weight c0, (tokConsistentWith_mapTokCtx em.weight σ c0).mp hcon0, by rw [mapTokCtx_bwd_fwd]; exact hval0⟩
  exact ⟨{
    freshWF := ⟨hfr.1, hfr.2, hNoSock, hWireLt⟩
    towerCons := forall_cons4 (fun _ => hTN) (fun _ => hTN) (fun _ => hTP) (fun _ => hTP) (fun nd h => G.towerCons nd (List.mem_filter.mp h).1)
    posDupLam := forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun _ => G.posDupLam u hu hut) (fun _ => G.posDupLam u hu hut) (fun nd h => G.posDupLam nd (List.mem_filter.mp h).1)
    pol := pol', polRoot := G.polRoot
    polNode := forall_cons4 (fun _ => updateEp_new0 ..) (fun _ => updateEp_new1 ..) (fun _ => updateEp_new2 ..) (fun _ => updateEp_new3 ..) hold.polNode
    polWire := hPolW
    U := {
      Valid := V', eff := eff', slk := hSlk
      effOk := forall_cons4
        (fun _ => by dsimp only [hSlk, sl']; unfold portFloor; rw [hEff0, updateEp_new0]; exact hOkN) (fun _ => by dsimp only [hSlk, sl']; unfold portFloor; rw [hEff1, updateEp_new1]; exact hOkN)
        (fun _ => by dsimp only [hSlk, sl']; unfold portFloor; rw [hEff2, updateEp_new2]; exact hOkP)
        (fun _ => by dsimp only [hSlk, sl']; unfold portFloor; rw [hEff3, updateEp_new3]; exact hOkP) hold.effOk
      wfCtx := hgp.wfCtx, swapClosed := hgp.swapClosed
      wireLaw := contractSockets4Op_tokWireLaw wsComm V' (forall_cons8
        (fun c => by dsimp only [V']; rw [updateEp_new0, mapTokCtx_id]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new1, mapTokCtx_id]; rfl)
        (fun c => by dsimp only [V']; rw [updateEp_new2, mapTokCtx_id]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new3, mapTokCtx_id]; rfl)
        (fun c => by dsimp only [V']; rw [updateEp_new0, updateEp_new2]; dsimp only [fcn0, fcp0]; rw [mapTokCtx_bwd_fwd]) (fun c => by dsimp only [V']; rw [updateEp_new0, updateEp_new3]; dsimp only [fcn0, fcp1]; rw [mapTokCtx_bwd_fwd])
        (fun c => by dsimp only [V']; rw [updateEp_new1, updateEp_new2]; dsimp only [fcn1, fcp0]; rw [mapTokCtx_bwd_fwd])
        (fun c => by dsimp only [V']; rw [updateEp_new1, updateEp_new3]; dsimp only [fcn1, fcp1]; rw [mapTokCtx_bwd_fwd]) hbw.wireLaw)
      fanLaw := forall_cons4
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff0, hFanN]; simpa [V', updateEp_new0, fcn0, Bool.apply_cond, Tv', Tv, Iv', bwdTok, mapTok, bwdIntv] using hcn_gate false c)
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff1, hFanN]; simpa [V', updateEp_new1, fcn1, Bool.apply_cond, Tv', Tv, Iv', bwdTok, mapTok, bwdIntv] using hcn_gate true c)
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff2, hFanP]; simpa [V', updateEp_new2, fcp0, Bool.apply_cond, Tu', Tu, Iu', mapTok] using hcp_gate false c)
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff3, hFanP]; simpa [V', updateEp_new3, fcp1, Bool.apply_cond, Tu', Tu, Iu', mapTok] using hcp_gate true c) hold.fanLaw
      appLaw := forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hold.appLaw
      lamLaw := forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hold.lamLaw
      realizable := forall_cons4
        (fun sl σ => by dsimp only [V']; rw [updateEp_new0]; cases sl with | p0 => dsimp only [fcn0]; rw [← huid]; exact G.U.realizable u hu .p1 σ | p1 => exact hRealBranch false false σ | p2 => exact hRealBranch false true σ)
        (fun sl σ => by dsimp only [V']; rw [updateEp_new1]; cases sl with | p0 => dsimp only [fcn1]; rw [← huid]; exact G.U.realizable u hu .p2 σ | p1 => exact hRealBranch true false σ | p2 => exact hRealBranch true true σ)
        (fun sl σ => by dsimp only [V']; rw [updateEp_new2]; cases sl with | p0 => dsimp only [fcp0]; rw [← hvid]; exact G.U.realizable v hv .p1 σ | p1 => exact hRM false false σ | p2 => exact hRM true false σ)
        (fun sl σ => by dsimp only [V']; rw [updateEp_new3]; cases sl with | p0 => dsimp only [fcp1]; rw [← hvid]; exact G.U.realizable v hv .p2 σ | p1 => exact hRM false true σ | p2 => exact hRM true true σ) hold.realizable
    }
  }⟩
private theorem nonBeta8_full_PN (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg) :
    FullAll9SubIntvReachInv (stepOpNet bridgeOf net uid vid).1 := by
  rcases Decidable.em (em.weight.fwd u.fanPt = v.fanPt) with hann | hann
  · exact nonBeta8_full_PN_ann bridgeOf G uid vid u v em hfu hfv hfm hut hvt hann
  · exact nonBeta8_full_PN_comm bridgeOf G uid vid u v em hfu hfv hfm hut hvt hann

/-- ALL `8 / 9` `NonBeta` S8S10 rules (`era`×5, `LN`, `PA`, `PN` `dup_ann` & `dup_comm`)
    preserve `FullAll9SubIntvReachInv` **100% UNCONDITIONALLY**! -/
theorem theorem_stepOpNet_nonBeta8_preserves_fullAll9Inv (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (hG : FullAll9SubIntvReachInv net) (uid vid : Nat) (hNoBeta : IsNonBetaStep net uid vid) :
    FullAll9SubIntvReachInv (stepOpNet bridgeOf net uid vid).1 := by
  rcases hG with ⟨G⟩; have hfall : FullAll9SubIntvReachInv { net with wires := contractSockets4Op net.wires } := by
    have hNoSock : ∀ e ∈ contractSockets4Op net.wires, ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k := contractSockets4Op_noSock _ (fun e he k _ => G.freshWF.noSock e he k); exact ⟨{
      freshWF := ⟨G.freshWF.idLt, G.freshWF.nodup, hNoSock, contractSockets4Op_wireLt _ _ G.freshWF.wireLt⟩
      towerCons := G.towerCons, posDupLam := G.posDupLam
      pol := G.pol, polRoot := G.polRoot, polNode := G.polNode
      polWire := contractSockets4Op_polWire _ G.pol hNoSock (fun e he => ⟨fun _ => (G.polWire e he).1, fun _ => (G.polWire e he).2⟩)
      U := {
        Valid := G.U.Valid, eff := G.U.eff
        slk := ⟨G.U.slk.slack, contractSockets4Op_wireSlack _ _ G.U.slk.wireSlack, G.U.slk.fanSlack, G.U.slk.appSlack, G.U.slk.lamSlack⟩
        effOk := G.U.effOk, wfCtx := G.U.wfCtx, swapClosed := G.U.swapClosed
        wireLaw := contractSockets4Op_tokWireLaw _ _ G.U.wireLaw
        fanLaw := G.U.fanLaw, appLaw := G.U.appLaw, lamLaw := G.U.lamLaw, realizable := G.U.realizable
      }
    }⟩
  unfold stepOpNet stepOpStage1; cases hfu : findOpNode net.nodes uid with
  | none => exact hfall
  | some u =>
    cases hfv : findOpNode net.nodes vid with
    | none => exact hfall
    | some v =>
      cases hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none => exact hfall
      | some em =>
        dsimp only; obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv
        let dF : PortSlot → TokCtx → Prop := fun _ => G.U.Valid .root; let dS : PortSlot → Nat := fun _ => 0; let dP : PortSlot → Bool := fun _ => false; let uE := FanIntv.unit
        have h2era : ∀ (tg1 tg2 : NodeTag), ¬ isFanTag tg1 → ¬ isFanTag tg2 → tg1 ≠ .posTag .dupPos → tg2 ≠ .posTag .dupPos → tg1 ≠ .negTag .app → tg2 ≠ .negTag .app → tg1 ≠ .posTag .lam → tg2 ≠ .posTag .lam →
            ∀ (ep1 ep2 sk1 sk2 : PortEndpoint) (w1_dir w2_dir : Bool),
            (∀ σ, ∃ c, TokConsistentWith σ c ∧ G.U.Valid ep1 c) →
            (∀ σ, ∃ c, TokConsistentWith σ c ∧ G.U.Valid ep2 c) →
            isPosPort tg1 .p0 = !w1_dir → isPosPort tg2 .p0 = !w2_dir →
            updateEp G.U.Valid uid vid net.nextId (fun _ => G.U.Valid ep1) (fun _ => G.U.Valid ep2) dF dF sk1 = G.U.Valid ep1 →
            updateEp G.U.Valid uid vid net.nextId (fun _ => G.U.Valid ep1) (fun _ => G.U.Valid ep2) dF dF sk2 = G.U.Valid ep2 →
            updateEp G.U.slk.slack uid vid net.nextId (fun _ => G.U.slk.slack ep1) (fun _ => G.U.slk.slack ep2) dS dS sk1 = G.U.slk.slack ep1 →
            updateEp G.U.slk.slack uid vid net.nextId (fun _ => G.U.slk.slack ep1) (fun _ => G.U.slk.slack ep2) dS dS sk2 = G.U.slk.slack ep2 →
            (∃ k, sk1 = .sock k ∧ k < 4) → (∃ k, sk2 = .sock k ∧ k < 4) →
            FullAll9SubIntvReachInv
              { nodes := ⟨net.nextId, tg1, 0, PosHomeo.id, 0, []⟩ :: ⟨net.nextId + 1, tg2, 0, PosHomeo.id, 0, []⟩ :: removeOpNodes uid vid net.nodes
                wires := contractSockets4Op
                  ((if w1_dir then ⟨sk1, .node net.nextId .p0, PosHomeo.id⟩ else ⟨.node net.nextId .p0, sk1, PosHomeo.id⟩) ::
                   (if w2_dir then ⟨sk2, .node (net.nextId + 1) .p0, PosHomeo.id⟩ else ⟨.node (net.nextId + 1) .p0, sk2, PosHomeo.id⟩) ::
                   remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires))
                nextId := net.nextId + 2, nextOrigin := net.nextOrigin, eventClock := net.eventClock + 1 } := by
          intro tg1 tg2 hF1 hF2 hP1 hP2 hA1 hA2 hL1 hL2 ep1 ep2 sk1 sk2 w1_dir w2_dir hR1 hR2 hpol1 hpol2 hV1s hV2s hS1s hS2s ⟨k1, hsk1, hk1⟩ ⟨k2, hsk2, hk2⟩
          let V' := updateEp G.U.Valid uid vid net.nextId (fun _ => G.U.Valid ep1) (fun _ => G.U.Valid ep2) dF dF; let eff' := updateEff G.U.eff net.nextId uE uE uE uE
          let sl' := updateEp G.U.slk.slack uid vid net.nextId (fun _ => G.U.slk.slack ep1) (fun _ => G.U.slk.slack ep2) dS dS; let pol' := updateEp G.pol uid vid net.nextId (isPosPort tg1) (isPosPort tg2) dP dP
          have hbw := baseWires_tokLaws net G uid vid 2 (fun _ => G.U.Valid ep1) (fun _ => G.U.Valid ep2) dF dF
            (fun _ => G.U.slk.slack ep1) (fun _ => G.U.slk.slack ep2) dS dS (isPosPort tg1) (isPosPort tg2) dP dP
          have hold := oldNodes_tokLaws net G uid vid (fun _ => G.U.Valid ep1) (fun _ => G.U.Valid ep2) dF dF uE uE uE uE
            (fun _ => G.U.slk.slack ep1) (fun _ => G.U.slk.slack ep2) dS dS (isPosPort tg1) (isPosPort tg2) dP dP
          have hgp := updateEp_tokProps G uid vid (fun _ => G.U.Valid ep1) (fun _ => G.U.Valid ep2) dF dF
            (fun _ => G.U.wfCtx ep1) (fun _ => G.U.wfCtx ep2) (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root)
            (fun _ => G.U.swapClosed ep1) (fun _ => G.U.swapClosed ep2) (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root)
          let wsEra : List OpWire :=
            (if w1_dir then ⟨sk1, .node net.nextId .p0, PosHomeo.id⟩ else ⟨.node net.nextId .p0, sk1, PosHomeo.id⟩) ::
            (if w2_dir then ⟨sk2, .node (net.nextId + 1) .p0, PosHomeo.id⟩ else ⟨.node (net.nextId + 1) .p0, sk2, PosHomeo.id⟩) ::
            remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
          have hNoSock : ∀ e ∈ contractSockets4Op wsEra, ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
            contractSockets4Op_noSock wsEra (fun e he k hk => by
              rcases List.mem_cons.mp he with rfl | h1
              · cases w1_dir <;> (rw [hsk1]; constructor <;> intro h <;> cases h <;> omega)
              · rcases List.mem_cons.mp h1 with rfl | h2
                · cases w2_dir <;> (rw [hsk2]; constructor <;> intro h <;> cases h <;> omega)
                · exact hbw.noSock e h2 k hk)
          exact ⟨{
            freshWF := ⟨fun nd hnd => by
                rcases List.mem_cons.mp hnd with rfl | h1; · dsimp only; omega
                · rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only; omega
                  · have := G.freshWF.idLt nd (List.mem_filter.mp h2).1; dsimp only; omega,
              fun a ha b hb heq => by
                rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
                · rfl
                · rcases List.mem_cons.mp hb1 with rfl | hb2; { dsimp only at heq; exfalso; omega }; { have := G.freshWF.idLt b (List.mem_filter.mp hb2).1; dsimp only at heq; exfalso; omega }
                · rcases List.mem_cons.mp ha1 with rfl | ha2; { dsimp only at heq; exfalso; omega }; { have := G.freshWF.idLt a (List.mem_filter.mp ha2).1; dsimp only at heq; exfalso; omega }
                · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                  · rfl
                  · have := G.freshWF.idLt b (List.mem_filter.mp hb2).1; dsimp only at heq; exfalso; omega
                  · have := G.freshWF.idLt a (List.mem_filter.mp ha2).1; dsimp only at heq; exfalso; omega
                  · exact G.freshWF.nodup a (List.mem_filter.mp ha2).1 b (List.mem_filter.mp hb2).1 heq,
              hNoSock, contractSockets4Op_wireLt _ _ (fun e he => by
                rcases List.mem_cons.mp he with rfl | h1
                · cases w1_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte, hsk1]; constructor <;> intro id sl h <;> cases h; omega)
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · cases w2_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte, hsk2]; constructor <;> intro id sl h <;> cases h; omega)
                  · exact hbw.wireLt e h2)⟩
            towerCons := fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; { exact False.elim (hF1 ht) }; rcases List.mem_cons.mp h1 with rfl | h2; { exact False.elim (hF2 ht) }; exact G.towerCons nd (List.mem_filter.mp h2).1 ht
            posDupLam := fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; { exact False.elim (hP1 ht) }; rcases List.mem_cons.mp h1 with rfl | h2; { exact False.elim (hP2 ht) }; exact G.posDupLam nd (List.mem_filter.mp h2).1 ht
            pol := pol', polRoot := G.polRoot
            polNode := fun nd hnd sl => by rcases List.mem_cons.mp hnd with rfl | h1; { exact updateEp_new0 .. }; rcases List.mem_cons.mp h1 with rfl | h2; { exact updateEp_new1 .. }; exact hold.polNode nd h2 sl
            polWire := contractSockets4Op_polWire _ pol' hNoSock (fun e he => by
              rcases List.mem_cons.mp he with rfl | h1
              · cases w1_dir <;> simp only [Bool.false_eq_true, ↓reduceIte, hsk1]
                · exact ⟨fun _ => by dsimp only [pol']; rw [updateEp_new0]; exact hpol1, fun h => False.elim (h k1 rfl)⟩
                · exact ⟨fun h => False.elim (h k1 rfl), fun _ => by dsimp only [pol']; rw [updateEp_new0]; exact hpol1⟩
              · rcases List.mem_cons.mp h1 with rfl | h2
                · cases w2_dir <;> simp only [Bool.false_eq_true, ↓reduceIte, hsk2]
                  · exact ⟨fun _ => by dsimp only [pol']; rw [updateEp_new1]; exact hpol2, fun h => False.elim (h k2 rfl)⟩
                  · exact ⟨fun h => False.elim (h k2 rfl), fun _ => by dsimp only [pol']; rw [updateEp_new1]; exact hpol2⟩
                · exact hbw.polWire e h2)
            U := {
              Valid := V', eff := eff'
              slk := ⟨sl', contractSockets4Op_wireSlack _ sl' (fun e he => by
                rcases List.mem_cons.mp he with rfl | h1
                · cases w1_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte]; unfold portFloor; simp only [PosHomeo.id, sl', updateEp_new0, hS1s])
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · cases w2_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte]; unfold portFloor; simp only [PosHomeo.id, sl', updateEp_new1, hS2s])
                  · exact hbw.wireSlack e h2),
                fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; { exact False.elim (hF1 ht) }; rcases List.mem_cons.mp h1 with rfl | h2; { exact False.elim (hF2 ht) }; exact hold.fanSlack nd h2 ht,
                fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; { exact False.elim (hA1 ht) }; rcases List.mem_cons.mp h1 with rfl | h2; { exact False.elim (hA2 ht) }; exact hold.appSlack nd h2 ht,
                fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; { exact False.elim (hL1 ht) }; rcases List.mem_cons.mp h1 with rfl | h2; { exact False.elim (hL2 ht) }; exact hold.lamSlack nd h2 ht⟩
              effOk := fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; { exact False.elim (hF1 ht) }; rcases List.mem_cons.mp h1 with rfl | h2; { exact False.elim (hF2 ht) }; exact hold.effOk nd h2 ht
              wfCtx := hgp.wfCtx, swapClosed := hgp.swapClosed
              wireLaw := contractSockets4Op_tokWireLaw _ V' (fun e he c => by
                rcases List.mem_cons.mp he with rfl | h1
                · cases w1_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte, mapTokCtx_id, V']; rw [updateEp_new0, hV1s])
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · cases w2_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte, mapTokCtx_id, V']; rw [updateEp_new1, hV2s])
                  · exact hbw.wireLaw e h2 c)
              fanLaw := fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; { exact False.elim (hF1 ht) }; rcases List.mem_cons.mp h1 with rfl | h2; { exact False.elim (hF2 ht) }; exact hold.fanLaw nd h2 ht
              appLaw := fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; { exact False.elim (hA1 ht) }; rcases List.mem_cons.mp h1 with rfl | h2; { exact False.elim (hA2 ht) }; exact hold.appLaw nd h2 ht
              lamLaw := fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; { exact False.elim (hL1 ht) }; rcases List.mem_cons.mp h1 with rfl | h2; { exact False.elim (hL2 ht) }; exact hold.lamLaw nd h2 ht
              realizable := fun nd hnd sl σ => by
                rcases List.mem_cons.mp hnd with rfl | h1; · dsimp only [V']; rw [updateEp_new0]; exact hR1 σ
                · rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only [V']; rw [updateEp_new1]; exact hR2 σ
                  · exact hold.realizable nd h2 sl σ
            }
          }⟩
        cases hut : u.tag with
        | negTag _ => exact hfall
        | posTag pt =>
          cases hvt : v.tag with
          | posTag _ => cases pt <;> exact hfall
          | negTag nt =>
            cases pt with
            | lapp => exact hfall | nfrcPos => exact hfall
            | eraPos =>
              cases nt with
              | frc => exact hfall | nfrcNeg => exact hfall
              | eraNeg =>
                let V' := updateEp G.U.Valid uid vid net.nextId dF dF dF dF; let eff' := updateEff G.U.eff net.nextId uE uE uE uE
                let sl' := updateEp G.U.slk.slack uid vid net.nextId dS dS dS dS; let pol' := updateEp G.pol uid vid net.nextId dP dP dP dP; have hbw := baseWires_tokLaws net G uid vid 0 dF dF dF dF dS dS dS dS dP dP dP dP
                have hold := oldNodes_tokLaws net G uid vid dF dF dF dF uE uE uE uE dS dS dS dS dP dP dP dP
                have hgp := updateEp_tokProps G uid vid dF dF dF dF (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root)
                  (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root)
                have hNoSock := contractSockets4Op_noSock _ hbw.noSock; exact ⟨{
                  freshWF := ⟨fun nd h => G.freshWF.idLt nd (List.mem_filter.mp h).1, fun a ha b hb => G.freshWF.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1, hNoSock, contractSockets4Op_wireLt _ _ (by simpa using hbw.wireLt)⟩
                  towerCons := fun nd h => G.towerCons nd (List.mem_filter.mp h).1
                  posDupLam := fun nd h => G.posDupLam nd (List.mem_filter.mp h).1
                  pol := pol', polRoot := G.polRoot, polNode := hold.polNode
                  polWire := contractSockets4Op_polWire _ pol' hNoSock hbw.polWire
                  U := ⟨V', eff', ⟨sl', contractSockets4Op_wireSlack _ sl' hbw.wireSlack, hold.fanSlack, hold.appSlack, hold.lamSlack⟩,
                        hold.effOk, hgp.wfCtx, hgp.swapClosed, contractSockets4Op_tokWireLaw _ V' hbw.wireLaw,
                        hold.fanLaw, hold.appLaw, hold.lamLaw, hold.realizable⟩
                }⟩
              | app =>
                exact h2era (.negTag .eraNeg) (.posTag .eraPos) (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (.node vid .p1) (.node vid .p2) (.sock 2) (.sock 3) true false
                  (fun σ => by rw [← hvid]; exact G.U.realizable v hv .p1 σ) (fun σ => by rw [← hvid]; exact G.U.realizable v hv .p2 σ)
                  rfl rfl rfl rfl rfl rfl ⟨2, rfl, by decide⟩ ⟨3, rfl, by decide⟩
              | dupNeg =>
                exact h2era (.posTag .eraPos) (.posTag .eraPos) (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (.node vid .p1) (.node vid .p2) (.sock 2) (.sock 3) false false
                  (fun σ => by rw [← hvid]; exact G.U.realizable v hv .p1 σ) (fun σ => by rw [← hvid]; exact G.U.realizable v hv .p2 σ)
                  rfl rfl rfl rfl rfl rfl ⟨2, rfl, by decide⟩ ⟨3, rfl, by decide⟩
            | lam =>
              cases nt with
              | frc => exact hfall | nfrcNeg => exact hfall
              | eraNeg =>
                exact h2era (.posTag .eraPos) (.negTag .eraNeg) (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (.node uid .p1) (.node uid .p2) (.sock 0) (.sock 1) false true
                  (fun σ => by rw [← huid]; exact G.U.realizable u hu .p1 σ) (fun σ => by rw [← huid]; exact G.U.realizable u hu .p2 σ)
                  rfl rfl rfl rfl rfl rfl ⟨0, rfl, by decide⟩ ⟨1, rfl, by decide⟩
              | app => exact False.elim (hNoBeta u v hfu hfv ⟨hut, hvt⟩)
              | dupNeg => have h := nonBeta8_full_LN bridgeOf G uid vid u v em hfu hfv hfm hut hvt; unfold stepOpNet stepOpStage1 at h; rw [hfu, hfv, hfm] at h; dsimp only at h; rw [hut, hvt] at h; exact h
            | dupPos =>
              cases nt with
              | frc => exact hfall | nfrcNeg => exact hfall
              | eraNeg =>
                exact h2era (.negTag .eraNeg) (.negTag .eraNeg) (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (.node uid .p1) (.node uid .p2) (.sock 0) (.sock 1) true true
                  (fun σ => by rw [← huid]; exact G.U.realizable u hu .p1 σ) (fun σ => by rw [← huid]; exact G.U.realizable u hu .p2 σ)
                  rfl rfl rfl rfl rfl rfl ⟨0, rfl, by decide⟩ ⟨1, rfl, by decide⟩
              | app => have h := nonBeta8_full_PA bridgeOf G uid vid u v em hfu hfv hfm hut hvt; unfold stepOpNet stepOpStage1 at h; rw [hfu, hfv, hfm] at h; dsimp only at h; rw [hut, hvt] at h; exact h
              | dupNeg => have h := nonBeta8_full_PN bridgeOf G uid vid u v em hfu hfv hfm hut hvt; unfold stepOpNet stepOpStage1 at h; rw [hfu, hfv, hfm] at h; dsimp only at h; rw [hut, hvt] at h; exact h

/-! ============================================================================
    SECTION 5: 100% ALL-9-RULE PRESERVATION (`theorem_stepOpNet_all9_preserves_fullAll9Inv`)
               — `8/8` `NonBeta` + `100%` of `beta` (`highLinear`, `highNonLinear`, AND
               unified `fullNonLinearLowDl0` resolving `D(D I)` Step 1 with ZERO residual gap!)
    ============================================================================ -/
def fullOutMap (outD : PortEndpoint → Nat) (outPath : PortEndpoint → PosHomeo) (B w : PosHomeo) (ep : PortEndpoint) : FanIntv → FanIntv := liftIntvMapIter (outD ep) (conjBetaMap (outPath ep) B w)
def LinearGeOneBetaTok (net : OpNet) (U : UnifiedTokSubIntvSlackCtxCert net) (uid vid : Nat) : Prop :=
  (∀ c, U.Valid (.node uid .p1) c ↔ ∃ c0, U.Valid (.node uid .p0) c0 ∧ c = shiftUpTokCtx c0) ∧
  (∀ c, U.Valid (.node vid .p0) c → AllTokGeOne c)
structure NonLinearHighBetaTok (net : OpNet) (U : UnifiedTokSubIntvSlackCtxCert net) (uid vid : Nat) where
  v0Empty     : ∀ c, U.Valid (.node vid .p0) c ↔ c = []
  inArg       : Nat → Bool
  notU        : inArg uid = false
  notV        : inArg vid = false
  relD        : PortEndpoint → Nat
  argLam      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → nd.tag = .posTag .lam → relD (.node nd.id .p1) = relD (.node nd.id .p0) + 1 ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0) + 1 ∧
                  (∀ c, U.Valid (.node nd.id .p0) c ↔ c = [])
  argApp      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → nd.tag = .negTag .app → relD (.node nd.id .p1) = relD (.node nd.id .p0) ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0)
  argFan      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → isFanTag nd.tag → relD (.node nd.id .p1) = relD (.node nd.id .p0) ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0) ∧
                  1 ≤ relD (.node nd.id .p0) ∧ TokHiLeOne ⟨nd.fanIntv, U.eff nd.id⟩
  argValidLow : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → ∀ sl : PortSlot,
                  (relD (.node nd.id sl) = 0 → ∀ c, U.Valid (.node nd.id sl) c ↔ c = []) ∧
                  (1 ≤ relD (.node nd.id sl) → ∀ c, U.Valid (.node nd.id sl) c → AllTokHiLeOne c)
  wirePart    : ∀ e ∈ removeMainOpWire uid vid net.wires,
                  let inEp : PortEndpoint → Bool := fun ep => match ep with | .node id _ => inArg id | _ => false
                  (e.dst = .node vid .p1 → e.src ≠ .node uid .p1 ∧ e.src ≠ .node uid .p2 ∧ e.src ≠ .node vid .p1 ∧ e.src ≠ .node vid .p2 ∧
                    inEp e.src = true ∧ relD e.src = 0 ∧ ∀ t : FanTok, t.WF → TokHiLeOne t → mapTok e.weight t = t) ∧
                  e.src ≠ .node vid .p1 ∧
                  (e.dst ≠ .node vid .p1 → inEp e.src = inEp e.dst) ∧
                  (inEp e.src = true → inEp e.dst = true → (relD e.src = 0 ↔ relD e.dst = 0) ∧ (∀ t : FanTok, t.WF → TokHiLeOne t → mapTok e.weight (shiftUpTokIter (relD e.src) t) = shiftUpTokIter (relD e.dst) t) ∧
                    (∀ cl, U.Valid e.src cl → AllTokHiLeOne (mapTokCtx e.weight cl)) ∧
                    (∀ cl, U.Valid e.dst cl → AllTokHiLeOne (mapTokCtx e.weight.inv cl)))

/-! ### Part 5.1: Trace-Monoid `lamValidAt` Combinator for `inLam` (`NonLinearLowDl0` / `D(D I)` Step 1) -/
def lamElemMap (isH : FanTok → Bool) (F : FanTok → FanTok) (t : FanTok) : FanTok := if isH t then F t else t
def lamValidAt (isH : FanTok → Bool) (F : FanTok → FanTok) (S : TokCtx → Prop) (c : TokCtx) : Prop := ∃ cl ch, S (cl ++ ch) ∧ (∀ p ∈ cl, isH p.1 = false) ∧ (∀ p ∈ ch, isH p.1 = true) ∧ TokSwapEquiv c (cl ++ mapTokCtxFn F ch)
private theorem lamValidAt_wf {isH : FanTok → Bool} {F : FanTok → FanTok} {S : TokCtx → Prop} (hSwf : ∀ c, S c → AllTokWF c) (hFwf : ∀ t, t.WF → isH t = true → (F t).WF) {c : TokCtx} (hc : lamValidAt isH F S c) : AllTokWF c := by
  rcases hc with ⟨cl, ch, hS, _, hH, heq⟩; have hwfAll := hSwf _ hS; refine (tokSwapEquiv_allTokWF heq).mpr fun p hp => ?_
  rcases List.mem_append.mp hp with h1 | h2
  · exact hwfAll p (List.mem_append_left _ h1)
  · rcases List.mem_map.mp h2 with ⟨q, hq, rfl⟩; exact hFwf q.1 (hwfAll q (List.mem_append_right _ hq)) (hH q hq)
private theorem lamValidAt_swapClosed (isH : FanTok → Bool) (F : FanTok → FanTok) (S : TokCtx → Prop) : DisjTokSwapClosed (lamValidAt isH F S) := by
  intro a d t1 t2 b1 b2 hd ⟨cl, ch, hS, hL, hH, heq⟩; exact ⟨cl, ch, hS, hL, hH, TokSwapEquiv.step (tokSwapStep_symm (TokSwapStep.mk a d t1 t2 b1 b2 hd)) heq⟩
private theorem lamValidAt_realizable {isH : FanTok → Bool} {F : FanTok → FanTok} {S : TokCtx → Prop} (hSsw : DisjTokSwapClosed S) (hSwf : ∀ c, S c → AllTokWF c) (hSreal : ∀ σ, ∃ c, TokConsistentWith σ c ∧ S c)
    (hHkeep : ∀ t, t.WF → isH t = true → (F t).WF ∧ isH (F t) = true)
    (hFinj : ∀ a b, a.WF → b.WF → isH a = true → isH b = true → F a = F b → a = b)
    (hDisjPre : ∀ c0, S c0 → ∀ p ∈ c0, ∀ q ∈ c0, isH p.1 = false → isH q.1 = true → TokDisj p.1 q.1)
    (σ : TokOracle) : ∃ c, TokConsistentWith σ c ∧ lamValidAt isH F S c := by
  let E := lamElemMap isH F; have hEinj : ∀ a b, a.WF → b.WF → E a = E b → a = b := by
    intro a b ha hb heq; unfold E lamElemMap at heq; cases haH : isH a <;> cases hbH : isH b <;> simp only [haH, hbH, Bool.false_eq_true, ↓reduceIte] at heq
    · exact heq
    · exfalso; have hT := (hHkeep b hb hbH).2; rw [← heq, haH] at hT; cases hT
    · exfalso; have hT := (hHkeep a ha haH).2; rw [heq, hbH] at hT; cases hT
    · exact hFinj a b ha hb haH hbH heq
  obtain ⟨c0, hcon0, hS0⟩ := hSreal (pullTokOracle E σ); let cl := c0.filter (fun p => !isH p.1); let ch := c0.filter (fun p => isH p.1); have heqPart : TokSwapEquiv c0 (cl ++ ch) := tokSwapEquiv_partition_by_pred isH (hDisjPre c0 hS0)
  have hS1 : S (cl ++ ch) := (tokSwapEquiv_disjSwapClosed hSsw heqPart).mp hS0; have hcon1 : TokConsistentWith (pullTokOracle E σ) (cl ++ ch) := (tokConsistentWith_tokSwapEquiv (hSwf c0 hS0) heqPart).mp hcon0
  have hcon2 : TokConsistentWith σ (mapTokCtxFn E (cl ++ ch)) := (tokConsistentWith_mapTokCtxFn_inj hEinj σ (hSwf _ hS1)).mp hcon1
  have hL : ∀ p ∈ cl, isH p.1 = false := fun p hp => by have h := (List.mem_filter.mp hp).2; cases hb : isH p.1; rfl; simp [hb] at h
  have hH : ∀ p ∈ ch, isH p.1 = true := fun p hp => (List.mem_filter.mp hp).2
  have hEcl : mapTokCtxFn E cl = cl := by
    have hgo : ∀ xs, (∀ p ∈ xs, isH p.1 = false) → mapTokCtxFn E xs = xs := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons q r ih => intro h; rcases q with ⟨t, b⟩; simp only [mapTokCtxFn, List.map, E, lamElemMap, h (t, b) (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]; exact congrArg _ (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    exact hgo cl hL
  have hEch : mapTokCtxFn E ch = mapTokCtxFn F ch := by
    have hgo : ∀ xs, (∀ p ∈ xs, isH p.1 = true) → mapTokCtxFn E xs = mapTokCtxFn F xs := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons q r ih => intro h; rcases q with ⟨t, b⟩; simp only [mapTokCtxFn, List.map, E, lamElemMap, h (t, b) (List.mem_cons_self ..), ↓reduceIte]; exact congrArg _ (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    exact hgo ch hH
  rw [mapTokCtxFn_append, hEcl, hEch] at hcon2; exact ⟨cl ++ mapTokCtxFn F ch, hcon2, cl, ch, hS1, hL, hH, TokSwapEquiv.refl _⟩
private theorem lamValidAt_wire {w : PosHomeo} {isH1 isH2 : FanTok → Bool} {F1 F2 : FanTok → FanTok} {S1 S2 : TokCtx → Prop} (hS : ∀ c, S1 c ↔ S2 (mapTokCtx w c)) (hWf1 : ∀ c, S1 c → AllTokWF c) (hWf2 : ∀ c, S2 c → AllTokWF c)
    (hIsH : ∀ t, t.WF → isH2 (mapTok w t) = isH1 t)
    (hF : ∀ t, t.WF → isH1 t = true → mapTok w (F1 t) = F2 (mapTok w t))
    (c : TokCtx) : lamValidAt isH1 F1 S1 c ↔ lamValidAt isH2 F2 S2 (mapTokCtx w c) := by
  have hMapF : ∀ ch, AllTokWF ch → (∀ p ∈ ch, isH1 p.1 = true) → mapTokCtx w (mapTokCtxFn F1 ch) = mapTokCtxFn F2 (mapTokCtx w ch) := by
    intro ch; induction ch with
    | nil => intro _ _; rfl
    | cons q r ih =>
      intro hwf hH; rcases q with ⟨t, b⟩; simp only [mapTokCtx, mapTokCtxFn, List.map, hF t (hwf (t, b) (List.mem_cons_self ..)) (hH (t, b) (List.mem_cons_self ..))]
      exact congrArg _ (ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hH x (List.mem_cons_of_mem _ hx)))
  constructor
  · rintro ⟨cl, ch, hS1, hL, hH, heq⟩
    have hwfAll := hWf1 _ hS1; have hwfCh : AllTokWF ch := fun p hp => hwfAll p (List.mem_append_right _ hp)
    refine ⟨mapTokCtx w cl, mapTokCtx w ch, by rw [← mapTokCtx_append]; exact (hS _).mp hS1, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rw [hIsH q.1 (hwfAll q (List.mem_append_left _ hq))]; exact hL q hq
    · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rw [hIsH q.1 (hwfAll q (List.mem_append_right _ hq))]; exact hH q hq
    · have hm := tokSwapEquiv_mapTokCtx w heq; rw [mapTokCtx_append, hMapF ch hwfCh hH] at hm; exact hm
  · rintro ⟨cl, ch, hS2, hL, hH, heq⟩
    have hwfAll := hWf2 _ hS2; have hS1 : S1 (mapTokCtx w.inv cl ++ mapTokCtx w.inv ch) := (hS _).mpr (by rw [mapTokCtx_append, mapTokCtx_fwd_bwd, mapTokCtx_fwd_bwd]; exact hS2)
    have hL1 : ∀ p ∈ mapTokCtx w.inv cl, isH1 p.1 = false := fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have h1 := hIsH (mapTok w.inv q.1) (mapTok_wf w.inv (hwfAll q (List.mem_append_left _ hq)))
      rw [show mapTok w (mapTok w.inv q.1) = q.1 from mapTok_bwdTok w q.1] at h1; rw [← h1]; exact hL q hq
    have hH1 : ∀ p ∈ mapTokCtx w.inv ch, isH1 p.1 = true := fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have h1 := hIsH (mapTok w.inv q.1) (mapTok_wf w.inv (hwfAll q (List.mem_append_right _ hq)))
      rw [show mapTok w (mapTok w.inv q.1) = q.1 from mapTok_bwdTok w q.1] at h1; rw [← h1]; exact hH q hq
    have hwfCh1 : AllTokWF (mapTokCtx w.inv ch) := fun p hp => (hWf1 _ hS1) p (List.mem_append_right _ hp)
    have hMapFInv : mapTokCtx w.inv (mapTokCtxFn F2 ch) = mapTokCtxFn F1 (mapTokCtx w.inv ch) := by
      have h1 := hMapF (mapTokCtx w.inv ch) hwfCh1 hH1; rw [mapTokCtx_fwd_bwd] at h1; have h2 := congrArg (mapTokCtx w.inv) h1; rw [mapTokCtx_bwd_fwd] at h2; exact h2.symm
    have hm := tokSwapEquiv_mapTokCtx w.inv heq; rw [mapTokCtx_bwd_fwd, mapTokCtx_append, hMapFInv] at hm; exact ⟨mapTokCtx w.inv cl, mapTokCtx w.inv ch, hS1, hL1, hH1, hm⟩
private theorem lamValidAt_fanGate {ep0 ep1 ep2 : PortEndpoint} {t_nd : FanTok} {isH : FanTok → Bool} {F : FanTok → FanTok} {S : PortEndpoint → TokCtx → Prop} (hGate : TokFanGate ep0 ep1 ep2 t_nd S) (hWf : ∀ ep c, S ep c → AllTokWF c)
    (hHkeep : ∀ t, t.WF → isH t = true → (F t).WF ∧ isH (F t) = true) (htLow : isH t_nd = false) :
    TokFanGate ep0 ep1 ep2 t_nd (fun ep => lamValidAt isH F (S ep)) := by
  intro c; constructor
  · rintro ⟨cl, ch, hS0, hL, hH, heq⟩
    obtain ⟨b, r, hpopR, hSbr⟩ := (hGate (cl ++ ch)).mp hS0; have hnotCh : ∀ q ∈ ch, q.1 ≠ t_nd := fun q hq heq' => by have := hH q hq; rw [heq', htLow] at this; cases this
    obtain ⟨cl', hpopCl, rfl⟩ := popTokCtx_append_left_of_not_mem_right hnotCh hpopR; have hwfCh : AllTokWF ch := fun p hp => hWf ep0 _ hS0 p (List.mem_append_right _ hp)
    have hnotF : ∀ q ∈ mapTokCtxFn F ch, q.1 ≠ t_nd := fun q hq heq' => by rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩; have hT := (hHkeep q0.1 (hwfCh q0 hq0) (hH q0 hq0)).2; dsimp only at heq'; rw [heq', htLow] at hT; cases hT
    obtain ⟨c', hpopC, heqC⟩ := (tokSwapEquiv_append_pop_left hnotF heq).2 cl' hpopCl; exact ⟨b, c', hpopC, cl', ch, hSbr, fun p hp => hL p (popTokCtx_mem_subset hpopCl p hp), hH, heqC⟩
  · rintro ⟨b, c', hpopC, cl', ch, hSbr, hL', hH, heq'⟩
    have hS0 : S ep0 (((t_nd, b) :: cl') ++ ch) := (hGate _).mpr ⟨b, cl' ++ ch, PopTokCtx.here _, hSbr⟩; have hL : ∀ p ∈ (t_nd, b) :: cl', isH p.1 = false := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hr; exact htLow; exact hL' p hr
    exact ⟨(t_nd, b) :: cl', ch, hS0, hL, hH, tokSwapEquiv_trans (tokSwapEquiv_of_popTokCtx hpopC) (tokSwapEquiv_cons (t_nd, b) heq')⟩
private theorem lamValidAt_lamGate {S0 S1 S2 : TokCtx → Prop} {isH0 isH1 isH2 : FanTok → Bool} {F0 F1 F2 : FanTok → FanTok} {LowN : TokCtx → Prop} (hWf0 : ∀ c, S0 c → AllTokWF c)
    (hLowNB : ∀ cl, LowN cl → AllTokHiLeOne cl ∧ AllTokWF cl) (hLowNSw : DisjTokSwapClosed LowN)
    (h20 : ∀ c, S2 c ↔ ∃ c0, S0 c0 ∧ c = shiftUpTokCtx c0)
    (h10 : ∀ c, S1 c ↔ SplitTokWF c ∧ LowN (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ S0 c0)
    (hHkeep0 : ∀ t, t.WF → isH0 t = true → (F0 t).WF ∧ isH0 (F0 t) = true)
    (hLow1 : ∀ t, t.WF → TokHiLeOne t → isH1 t = false)
    (hSh1 : ∀ t, t.WF → isH1 (shiftUpTok t) = isH0 t) (hSh2 : ∀ t, t.WF → isH2 (shiftUpTok t) = isH0 t)
    (hFsh1 : ∀ t, t.WF → isH0 t = true → F1 (shiftUpTok t) = shiftUpTok (F0 t))
    (hFsh2 : ∀ t, t.WF → isH0 t = true → F2 (shiftUpTok t) = shiftUpTok (F0 t)) :
    (∀ c, lamValidAt isH2 F2 S2 c ↔ ∃ c0, lamValidAt isH0 F0 S0 c0 ∧ c = shiftUpTokCtx c0) ∧
    (∀ c, lamValidAt isH1 F1 S1 c ↔ SplitTokWF c ∧ LowN (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ lamValidAt isH0 F0 S0 c0) := by
  have hMapSh : ∀ (F' : FanTok → FanTok), (∀ t, t.WF → isH0 t = true → F' (shiftUpTok t) = shiftUpTok (F0 t)) → ∀ ch0, AllTokWF ch0 → (∀ p ∈ ch0, isH0 p.1 = true) →
      mapTokCtxFn F' (shiftUpTokCtx ch0) = shiftUpTokCtx (mapTokCtxFn F0 ch0) := by
    intro F' hFsh ch0; induction ch0 with
    | nil => intro _ _; rfl
    | cons q r ih =>
      intro hwf hH; rcases q with ⟨t, b⟩; simp only [shiftUpTokCtx, mapTokCtxFn, List.map, hFsh t (hwf (t, b) (List.mem_cons_self ..)) (hH (t, b) (List.mem_cons_self ..))]
      exact congrArg _ (ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hH x (List.mem_cons_of_mem _ hx)))
  constructor
  · intro c; constructor
    · rintro ⟨cl, ch, hS2, hL, hH, heq⟩
      obtain ⟨c_orig, hS0, hApp⟩ := (h20 _).mp hS2; obtain ⟨cl0, ch0, rfl, rfl, rfl⟩ := append_eq_shiftUpTokCtx hApp; have hwfOrig := hWf0 _ hS0; have hL0 : ∀ p ∈ cl0, isH0 p.1 = false := fun p hp => by
        rw [← hSh2 p.1 (hwfOrig p (List.mem_append_left _ hp))]; exact hL _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hH0 : ∀ p ∈ ch0, isH0 p.1 = true := fun p hp => by rw [← hSh2 p.1 (hwfOrig p (List.mem_append_right _ hp))]; exact hH _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [hMapSh F2 hFsh2 ch0 (fun p hp => hwfOrig p (List.mem_append_right _ hp)) hH0, ← shiftUpTokCtx_append] at heq; obtain ⟨c0, heq0, rfl⟩ := tokSwapEquiv_shiftUpTokCtx_back (tokSwapEquiv_symm heq)
      exact ⟨c0, ⟨cl0, ch0, hS0, hL0, hH0, tokSwapEquiv_symm heq0⟩, rfl⟩
    · rintro ⟨c0, ⟨cl0, ch0, hS0, hL0, hH0, heq0⟩, rfl⟩
      have hwfOrig := hWf0 _ hS0; refine ⟨shiftUpTokCtx cl0, shiftUpTokCtx ch0, (h20 _).mpr ⟨cl0 ++ ch0, hS0, (shiftUpTokCtx_append cl0 ch0).symm⟩, ?_, ?_, ?_⟩
      · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rw [hSh2 q.1 (hwfOrig q (List.mem_append_left _ hq))]; exact hL0 q hq
      · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rw [hSh2 q.1 (hwfOrig q (List.mem_append_right _ hq))]; exact hH0 q hq
      · rw [hMapSh F2 hFsh2 ch0 (fun p hp => hwfOrig p (List.mem_append_right _ hp)) hH0, ← shiftUpTokCtx_append]; exact tokSwapEquiv_shiftUpTokCtx heq0
  · intro c; constructor
    · rintro ⟨cl, ch, hS1, hL, hH, heq⟩
      obtain ⟨hspAll, hLowAll, c_orig, hHiAll, hS0⟩ := (h10 _).mp hS1; have hspCl : SplitTokWF cl := fun p hp => hspAll p (List.mem_append_left _ hp)
      have hwfCh : AllTokWF ch := fun p hp => (hspAll p (List.mem_append_right _ hp)).1
      have hGeCh : AllTokGeOne ch := fun p hp => by
        rcases (hspAll p (List.mem_append_right _ hp)).2 with h1 | h2
        · exfalso; have hF := hLow1 p.1 (hwfCh p hp) h1; rw [hH p hp] at hF; cases hF
        · exact h2
      rw [highTokPart_append, highTokPart_of_allTokGeOne hGeCh] at hHiAll; obtain ⟨cl0, ch0, rfl, hHiCl, rfl⟩ := append_eq_shiftUpTokCtx hHiAll; have hwfOrig := hWf0 _ hS0; have hH0 : ∀ p ∈ ch0, isH0 p.1 = true := fun p hp => by
        rw [← hSh1 p.1 (hwfOrig p (List.mem_append_right _ hp))]; exact hH _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hL0 : ∀ p ∈ cl0, isH0 p.1 = false := fun p hp => by
        have hm : (shiftUpTok p.1, p.2) ∈ highTokPart cl := by rw [hHiCl]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
        rw [← hSh1 p.1 (hwfOrig p (List.mem_append_left _ hp))]; exact hL _ (List.mem_filter.mp hm).1
      have hFch : mapTokCtxFn F1 (shiftUpTokCtx ch0) = shiftUpTokCtx (mapTokCtxFn F0 ch0) := hMapSh F1 hFsh1 ch0 (fun p hp => hwfOrig p (List.mem_append_right _ hp)) hH0
      have heq1 : TokSwapEquiv c (lowTokPart cl ++ shiftUpTokCtx (cl0 ++ mapTokCtxFn F0 ch0)) := by
        rw [hFch] at heq; have hs := tokSwapEquiv_append_right (tokSwapEquiv_split_low_high hspCl) (shiftUpTokCtx (mapTokCtxFn F0 ch0)); rw [hHiCl, List.append_assoc, ← shiftUpTokCtx_append] at hs; exact tokSwapEquiv_trans heq hs
      have hwfF0ch : AllTokWF (mapTokCtxFn F0 ch0) := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (hHkeep0 q.1 (hwfOrig q (List.mem_append_right _ hq)) (hH0 q hq)).1
      have hwfLcl : AllTokWF (lowTokPart cl) := fun p hp => (hspCl p (List.mem_filter.mp hp).1).1
      have hLoLcl : AllTokHiLeOne (lowTokPart cl) := fun p hp => (isTokHiLeOneBool_iff p.1).mp (List.mem_filter.mp hp).2
      have hwfSh : AllTokWF (shiftUpTokCtx (cl0 ++ mapTokCtxFn F0 ch0)) :=
        shiftUpTokCtx_allTokWF fun p hp => by rcases List.mem_append.mp hp with h1 | h2; exact hwfOrig p (List.mem_append_left _ h1); exact hwfF0ch p h2
      have hGeSh : AllTokGeOne (shiftUpTokCtx (cl0 ++ mapTokCtxFn F0 ch0)) := shiftUpTokCtx_allTokGeOne _; have hspRhs : SplitTokWF (lowTokPart cl ++ shiftUpTokCtx (cl0 ++ mapTokCtxFn F0 ch0)) := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2; exact ⟨hwfLcl p h1, Or.inl (hLoLcl p h1)⟩; exact ⟨hwfSh p h2, Or.inr (hGeSh p h2)⟩
      have hspC : SplitTokWF c := (tokSwapEquiv_splitTokWF heq1).mpr hspRhs; have hLowCl : LowN (lowTokPart cl) := by rw [lowTokPart_append, lowTokPart_of_allTokGeOne hwfCh hGeCh, List.append_nil] at hLowAll; exact hLowAll
      have hLowEq : TokSwapEquiv (lowTokPart c) (lowTokPart cl) := by have h := tokSwapEquiv_lowTokPart heq1; rwa [lowTokPart_append, lowTokPart_of_allTokHiLeOne hLoLcl, lowTokPart_of_allTokGeOne hwfSh hGeSh, List.append_nil] at h
      have hHiEq : TokSwapEquiv (highTokPart c) (shiftUpTokCtx (cl0 ++ mapTokCtxFn F0 ch0)) := by
        have h := tokSwapEquiv_highTokPart heq1; rwa [highTokPart_append, highTokPart_of_allTokHiLeOne hwfLcl hLoLcl, highTokPart_of_allTokGeOne hGeSh, List.nil_append] at h
      obtain ⟨c0, heq0, hHiC⟩ := tokSwapEquiv_shiftUpTokCtx_back (tokSwapEquiv_symm hHiEq); exact ⟨hspC, (tokSwapEquiv_disjSwapClosed hLowNSw hLowEq).mpr hLowCl, c0, hHiC, cl0, ch0, hS0, hL0, hH0, tokSwapEquiv_symm heq0⟩
    · rintro ⟨hspC, hLowC, c0, hHiC, cl0, ch0, hS0, hL0, hH0, heq0⟩
      have hwfOrig := hWf0 _ hS0; have hLwh := hLowNB _ hLowC; let cl := lowTokPart c ++ shiftUpTokCtx cl0; let ch := shiftUpTokCtx ch0
      have hwfCl0 : AllTokWF (shiftUpTokCtx cl0) := shiftUpTokCtx_allTokWF (fun p hp => hwfOrig p (List.mem_append_left _ hp)); have hwfCh0 : AllTokWF ch := shiftUpTokCtx_allTokWF (fun p hp => hwfOrig p (List.mem_append_right _ hp))
      have hS1 : S1 (cl ++ ch) := by
        apply (h10 _).mpr; refine ⟨fun p hp => ?_, ?_, cl0 ++ ch0, ?_, hS0⟩
        · rcases List.mem_append.mp hp with h1 | h2
          · rcases List.mem_append.mp h1 with ha | hb
            · exact ⟨hLwh.2 p ha, Or.inl (hLwh.1 p ha)⟩
            · exact ⟨hwfCl0 p hb, Or.inr (shiftUpTokCtx_allTokGeOne cl0 p hb)⟩
          · exact ⟨hwfCh0 p h2, Or.inr (shiftUpTokCtx_allTokGeOne ch0 p h2)⟩
        · simp only [cl, ch, lowTokPart_append, lowTokPart_of_allTokHiLeOne hLwh.1,
                     lowTokPart_of_allTokGeOne hwfCl0 (shiftUpTokCtx_allTokGeOne cl0),
                     lowTokPart_of_allTokGeOne hwfCh0 (shiftUpTokCtx_allTokGeOne ch0), List.append_nil]; exact hLowC
        · simp only [cl, ch, highTokPart_append, highTokPart_of_allTokHiLeOne hLwh.2 hLwh.1,
                     highTokPart_of_allTokGeOne (shiftUpTokCtx_allTokGeOne cl0),
                     highTokPart_of_allTokGeOne (shiftUpTokCtx_allTokGeOne ch0), List.nil_append, shiftUpTokCtx_append]
      have hL : ∀ p ∈ cl, isH1 p.1 = false := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact hLow1 p.1 (hLwh.2 p h1) (hLwh.1 p h1)
        · rcases List.mem_map.mp h2 with ⟨q, hq, rfl⟩; rw [hSh1 q.1 (hwfOrig q (List.mem_append_left _ hq))]; exact hL0 q hq
      have hH : ∀ p ∈ ch, isH1 p.1 = true := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rw [hSh1 q.1 (hwfOrig q (List.mem_append_right _ hq))]; exact hH0 q hq
      have hFch : mapTokCtxFn F1 ch = shiftUpTokCtx (mapTokCtxFn F0 ch0) := hMapSh F1 hFsh1 ch0 (fun p hp => hwfOrig p (List.mem_append_right _ hp)) hH0; have heqC : TokSwapEquiv c (cl ++ mapTokCtxFn F1 ch) := by
        have h1 := tokSwapEquiv_split_low_high hspC; rw [hHiC] at h1; have h2 := tokSwapEquiv_append_left (lowTokPart c) (tokSwapEquiv_shiftUpTokCtx heq0); rw [shiftUpTokCtx_append, ← List.append_assoc, ← hFch] at h2
        exact tokSwapEquiv_trans h1 h2
      exact ⟨cl, ch, hS1, hL, hH, heqC⟩

/-- **UNIFIED `FullNonLinearLowDl0Beta` CERTIFICATE (`NonLinearLowDl0` `D(D I)` Step 1 + `LinearLowDl0`!)**:
    Partition of `net.nodes \ {uid, vid}` into `inOut` (output region), `inLam` (`lam u`'s body —
    including `N_y, A_y` in `D(D I)` Step 1, nested `lam`s, or empty for `LinearLowDl0`!), and `inArg`
    (argument region), with provenance-paired `FanTok` transformations! -/
structure FullNonLinearLowDl0Beta (net : OpNet) (G : FullAll9SubIntvReachCert net)
    (bridgeOf : Nat → PosHomeo → PosHomeo) (uid vid : Nat) (w : PosHomeo) where
  inOut      : Nat → Bool
  inLam      : Nat → Bool
  inArg      : Nat → Bool
  notOutU    : inOut uid = false
  notOutV    : inOut vid = false
  notLamU    : inLam uid = false
  notLamV    : inLam vid = false
  notArgU    : inArg uid = false
  notArgV    : inArg vid = false
  disjOL     : ∀ id, inOut id = true → inLam id = false
  disjOA     : ∀ id, inOut id = true → inArg id = false
  disjLA     : ∀ id, inLam id = true → inArg id = false
  -- Region 1: `inOut` (`outTokMap (fullOutMap ...)`, preserving `.fan` and mapping `.eff`)
  outD       : PortEndpoint → Nat
  outPath    : PortEndpoint → PosHomeo
  outSplit   : ∀ id sl c0, inOut id = true → G.U.Valid (.node id sl) c0 → AllEffSplitLevels (outD (.node id sl)) c0
  outLam     : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inOut nd.id = true → nd.tag = .posTag .lam → outD (.node nd.id .p1) = outD (.node nd.id .p0) + 1 ∧ outD (.node nd.id .p2) = outD (.node nd.id .p0) + 1 ∧
                 HomeoEq (outPath (.node nd.id .p1)) (outPath (.node nd.id .p0)) ∧ HomeoEq (outPath (.node nd.id .p2)) (outPath (.node nd.id .p0))
  outApp     : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inOut nd.id = true → nd.tag = .negTag .app → outD (.node nd.id .p1) = outD (.node nd.id .p0) ∧ outD (.node nd.id .p2) = outD (.node nd.id .p0) ∧
                 HomeoEq (outPath (.node nd.id .p1)) (outPath (.node nd.id .p0)) ∧ HomeoEq (outPath (.node nd.id .p2)) (outPath (.node nd.id .p0))
  outFanSpec : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inOut nd.id = true → isFanTag nd.tag → let B := bridgeOf net.eventClock w; let ep0 := PortEndpoint.node nd.id .p0
                 outD (.node nd.id .p1) = outD ep0 ∧ outD (.node nd.id .p2) = outD ep0 ∧
                 HomeoEq (outPath (.node nd.id .p1)) (outPath ep0) ∧ HomeoEq (outPath (.node nd.id .p2)) (outPath ep0) ∧
                 SplitIntvLevels (outD ep0) (G.U.eff nd.id) ∧
                 match outD ep0 with
                 | 0 =>
                   let p := outPath ep0; let I_a2 := bwdIntv p (G.U.eff nd.id)
                   p.fwd (portFloor G.U.slk.slack (.node vid .p2)) = portFloor G.U.slk.slack ep0 ∧
                   (HighSlackIntv (G.U.eff nd.id) nd.fanIntv (portFloor G.U.slk.slack ep0) ∨ IntvGeOne I_a2 ∨
                    (SubIntv (G.U.eff nd.id) nd.fanIntv ∧ (PosRat.one ≤ I_a2.hi ∨ B.fwd (PosRat.addNat 1 (w.bwd I_a2.hi)) = I_a2.hi ∨
                       (I_a2.hi < PosRat.one ∧ I_a2.hi ≤ B.fwd PosRat.one))))
                 | k + 1 =>
                   IntvHiLeAt (PosRat.addNat k PosRat.one) (G.U.eff nd.id) ∨
                   SubIntvOrHighSlack (liftIntvMapIter (k + 1) (conjBetaMap (outPath ep0) B w) (G.U.eff nd.id))
                     nd.fanIntv (portFloor G.U.slk.slack ep0)
  -- Region 2: `inLam` + `{u.1, u.2}` (`lamValidAt` + Cartier-Foata `TokSwapEquiv`!)
  isLamHigh  : PortEndpoint → FanTok → Bool
  lamHighMap : PortEndpoint → FanTok → FanTok
  lamHighOk  : ∀ ep,
                 (∀ t, t.WF → isLamHigh ep t = true → (lamHighMap ep t).WF ∧ isLamHigh ep (lamHighMap ep t) = true) ∧
                 (∀ a b, a.WF → b.WF → isLamHigh ep a = true → isLamHigh ep b = true → lamHighMap ep a = lamHighMap ep b → a = b)
  lamDisjPre : ∀ ep c0, G.U.Valid ep c0 → ∀ p ∈ c0, ∀ q ∈ c0,
                 isLamHigh ep p.1 = false → isLamHigh ep q.1 = true → TokDisj p.1 q.1
  lamU2Spec  : let B := bridgeOf net.eventClock w
               (∀ t, t.WF → TokGeOne t → isLamHigh (.node uid .p2) t = true) ∧
               (∀ t, t.WF → TokGeOne t → lamHighMap (.node uid .p2) t = lamTokBase B w t)
  lamFan     : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inLam nd.id = true → isFanTag nd.tag → isLamHigh (.node nd.id .p0) ⟨nd.fanIntv, G.U.eff nd.id⟩ = false ∧ isLamHigh (.node nd.id .p1) = isLamHigh (.node nd.id .p0) ∧
                 isLamHigh (.node nd.id .p2) = isLamHigh (.node nd.id .p0) ∧
                 lamHighMap (.node nd.id .p1) = lamHighMap (.node nd.id .p0) ∧
                 lamHighMap (.node nd.id .p2) = lamHighMap (.node nd.id .p0)
  lamApp     : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inLam nd.id = true → nd.tag = .negTag .app → isLamHigh (.node nd.id .p1) = isLamHigh (.node nd.id .p0) ∧ isLamHigh (.node nd.id .p2) = isLamHigh (.node nd.id .p0) ∧
                 lamHighMap (.node nd.id .p1) = lamHighMap (.node nd.id .p0) ∧
                 lamHighMap (.node nd.id .p2) = lamHighMap (.node nd.id .p0)
  lamLam     : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inLam nd.id = true → nd.tag = .posTag .lam → (∀ t, t.WF → TokHiLeOne t → isLamHigh (.node nd.id .p1) t = false) ∧
                 (∀ t, t.WF → isLamHigh (.node nd.id .p1) (shiftUpTok t) = isLamHigh (.node nd.id .p0) t) ∧
                 (∀ t, t.WF → isLamHigh (.node nd.id .p2) (shiftUpTok t) = isLamHigh (.node nd.id .p0) t) ∧
                 (∀ t, t.WF → isLamHigh (.node nd.id .p0) t = true → lamHighMap (.node nd.id .p1) (shiftUpTok t) = shiftUpTok (lamHighMap (.node nd.id .p0) t)) ∧
                 (∀ t, t.WF → isLamHigh (.node nd.id .p0) t = true → lamHighMap (.node nd.id .p2) (shiftUpTok t) = shiftUpTok (lamHighMap (.node nd.id .p0) t))
  -- Region 3: `inArg` (arbitrary depth `relD`, fans & nested `lam`s in argument!)
  relD       : PortEndpoint → Nat
  ArgLow     : PortEndpoint → TokCtx → Prop
  argLowWF   : ∀ ep c, ArgLow ep c → AllTokWF c
  argLowHi   : ∀ ep c, ArgLow ep c → (relD ep = 0 → c = []) ∧ (1 ≤ relD ep → AllTokHiLeOne c)
  argLowSw   : ∀ ep, DisjTokSwapClosed (ArgLow ep)
  argLowReal : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → ∀ sl : PortSlot, ∀ σ : TokOracle, ∃ cl, TokConsistentWith σ cl ∧ ArgLow (.node nd.id sl) cl
  argFan     : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → isFanTag nd.tag → relD (.node nd.id .p1) = relD (.node nd.id .p0) ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0) ∧
                 1 ≤ relD (.node nd.id .p0) ∧ TokHiLeOne ⟨nd.fanIntv, G.U.eff nd.id⟩ ∧
                 TokFanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) ⟨nd.fanIntv, G.U.eff nd.id⟩ ArgLow
  argApp     : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → nd.tag = .negTag .app → relD (.node nd.id .p1) = relD (.node nd.id .p0) ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0) ∧
                 (∀ c, ArgLow (.node nd.id .p1) c ↔ ArgLow (.node nd.id .p0) c) ∧
                 (∀ c, ArgLow (.node nd.id .p2) c ↔ ArgLow (.node nd.id .p0) c)
  argLam     : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → nd.tag = .posTag .lam → relD (.node nd.id .p1) = relD (.node nd.id .p0) + 1 ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0) + 1 ∧
                 (∀ c, ArgLow (.node nd.id .p0) c ↔ c = []) ∧
                 (∀ c, ArgLow (.node nd.id .p2) c ↔ ∃ c0, ArgLow (.node nd.id .p0) c0 ∧ c = shiftUpTokCtx c0) ∧
                 ∃ LowN : TokCtx → Prop, (∀ cl, LowN cl → AllTokHiLeOne cl ∧ AllTokWF cl) ∧ DisjTokSwapClosed LowN ∧ (∀ σ, ∃ cl, TokConsistentWith σ cl ∧ LowN cl) ∧
                   (∀ c, ArgLow (.node nd.id .p1) c ↔ SplitTokWF c ∧ LowN (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ ArgLow (.node nd.id .p0) c0)
  -- Wire Partition & Boundary Compatibility across all 3 regions
  wirePart   : ∀ e ∈ removeMainOpWire uid vid net.wires,
                 let B := bridgeOf net.eventClock w; let outEp : PortEndpoint → Bool := fun ep => match ep with | .node id _ => inOut id | _ => false
                 let lamEp : PortEndpoint → Bool := fun ep => match ep with
                   | .node id sl => inLam id || (id == uid && (sl == .p1 || sl == .p2)) | _ => false
                 let argEp : PortEndpoint → Bool := fun ep => match ep with | .node id _ => inArg id | _ => false
                 (e.src = .node vid .p2 → e.dst ≠ .node uid .p1 ∧ e.dst ≠ .node uid .p2 ∧ e.dst ≠ .node vid .p1 ∧ e.dst ≠ .node vid .p2 ∧ outEp e.dst = true ∧ outD e.dst = 0 ∧ HomeoEq e.weight (outPath e.dst)) ∧
                 e.dst ≠ .node vid .p2 ∧
                 (e.dst = .node vid .p1 → e.src ≠ .node uid .p1 ∧ e.src ≠ .node uid .p2 ∧ e.src ≠ .node vid .p1 ∧ e.src ≠ .node vid .p2 ∧ argEp e.src = true ∧ relD e.src = 0 ∧ ∀ t : FanTok, t.WF → mapTok e.weight t = t) ∧
                 e.src ≠ .node vid .p1 ∧
                 (e.src ≠ .node vid .p2 → outEp e.src = outEp e.dst) ∧
                 (e.dst ≠ .node vid .p1 → argEp e.src = argEp e.dst) ∧
                 (lamEp e.src = true → lamEp e.dst = true) ∧
                 (lamEp e.src = false → lamEp e.dst = true → outEp e.src = false ∧ argEp e.src = false ∧ ∀ c, G.U.Valid e.src c → ∀ q ∈ mapTokCtx e.weight c, isLamHigh e.dst q.1 = false) ∧
                 (lamEp e.src = true → lamEp e.dst = true → (∀ t, t.WF → isLamHigh e.dst (mapTok e.weight t) = isLamHigh e.src t) ∧
                   (∀ t, t.WF → isLamHigh e.src t = true → mapTok e.weight (lamHighMap e.src t) = lamHighMap e.dst (mapTok e.weight t))) ∧
                 (outEp e.src = true → outEp e.dst = true → ∀ c0, G.U.Valid e.src c0 → ∀ q ∈ c0,
                     mapIntv e.weight (fullOutMap outD outPath B w e.src q.1.eff) = fullOutMap outD outPath B w e.dst (mapIntv e.weight q.1.eff)) ∧
                 (argEp e.src = true → argEp e.dst = true → (relD e.src = 0 ↔ relD e.dst = 0) ∧ (relD e.src = 0 → ∀ t : FanTok, t.WF → mapTok e.weight t = t) ∧ (1 ≤ relD e.src →
                     (∀ t : FanTok, t.WF → mapTok e.weight (shiftUpTokIter (relD e.src) t) = shiftUpTokIter (relD e.dst) t) ∧
                     (∀ c, ArgLow e.src c ↔ ArgLow e.dst (mapTokCtx e.weight c)) ∧
                     (∀ c, ArgLow e.src c → AllTokHiLeOne (mapTokCtx e.weight c)) ∧
                     (∀ c, ArgLow e.dst c → AllTokHiLeOne (mapTokCtx e.weight.inv c))))

/-- **100% ALL-BETA STEP CONDITION (`FullAll9BetaStepCond`)**:
    Covers EVERY `beta` step (`HighLinear`, `HighNonLinear`, `LinearLowDl0`, AND `NonLinearLowDl0`
    `D(D I)` Step 1 — ZERO `GlobalBetaBoundaryPhi` and ZERO residual `NonLinearLowDl0` gap!). -/
inductive FullAll9BetaStepCond (net : OpNet) (G : FullAll9SubIntvReachCert net)
    (bridgeOf : Nat → PosHomeo → PosHomeo) (uid vid : Nat) (w : PosHomeo) : Prop
  | highLinear         (hL : LinearGeOneBetaTok net G.U uid vid)
  | highNonLinear      (hN : NonLinearHighBetaTok net G.U uid vid)
  | fullNonLinearLowDl0 (hF : FullNonLinearLowDl0Beta net G bridgeOf uid vid w)
private def betaPostNet (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) (w : PosHomeo) : OpNet :=
  let B := bridgeOf net.eventClock w
  ⟨removeOpNodes uid vid net.nodes,
   contractSockets4Op (⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
   net.nextId, net.nextOrigin, net.eventClock + 1⟩
private structure BetaShell (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (w : PosHomeo) : Prop where
  eq        : (stepOpNet bridgeOf net uid vid).1 = betaPostNet bridgeOf net uid vid w
  freshWF   : OpNetFreshWF (betaPostNet bridgeOf net uid vid w)
  towerCons : FanTowerConsistent (betaPostNet bridgeOf net uid vid w)
  posDupLam : PosFanHasDupLam (betaPostNet bridgeOf net uid vid w)
  polRoot   : updateEp G.pol uid vid net.nextId (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) .root = false
  polNode   : ∀ nd ∈ (betaPostNet bridgeOf net uid vid w).nodes, ∀ sl, updateEp G.pol uid vid net.nextId (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (.node nd.id sl) = isPosPort nd.tag sl
  polWire   : ∀ e ∈ (betaPostNet bridgeOf net uid vid w).wires,
                updateEp G.pol uid vid net.nextId (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) e.src = true ∧
                updateEp G.pol uid vid net.nextId (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) e.dst = false
  wireSlack : ∀ e ∈ (betaPostNet bridgeOf net uid vid w).wires,
                e.weight.fwd (portFloor (updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)) e.src) =
                portFloor (updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)) e.dst
  fanSlack  : ∀ nd ∈ (betaPostNet bridgeOf net uid vid w).nodes, isFanTag nd.tag →
                updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p1) = updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p0) ∧
                updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p2) = updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p0)
  appSlack  : ∀ nd ∈ (betaPostNet bridgeOf net uid vid w).nodes, nd.tag = .negTag .app →
                updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p1) = updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p0) ∧
                updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p2) = updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p0)
  lamSlack  : ∀ nd ∈ (betaPostNet bridgeOf net uid vid w).nodes, nd.tag = .posTag .lam →
                updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p1) = updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p0) + 1 ∧
                updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p2) = updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p0) + 1
  slackOld  : ∀ nd ∈ (betaPostNet bridgeOf net uid vid w).nodes,
                updateEp G.U.slk.slack uid vid net.nextId (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (.node nd.id .p0) = G.U.slk.slack (.node nd.id .p0)
private theorem beta_common_shell (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf) {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) :
    BetaShell bridgeOf G uid vid em.weight := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  let B := bridgeOf net.eventClock em.weight; let dF : PortSlot → TokCtx → Prop := fun _ => G.U.Valid .root
  let dS : PortSlot → Nat := fun _ => 0; let dP : PortSlot → Bool := fun _ => false
  let sl' := updateEp G.U.slk.slack uid vid net.nextId dS dS dS dS; let pol' := updateEp G.pol uid vid net.nextId dP dP dP dP; have hbw := baseWires_tokLaws net G uid vid 0 dF dF dF dF dS dS dS dS dP dP dP dP
  have hold := oldNodes_tokLaws net G uid vid dF dF dF dF FanIntv.unit FanIntv.unit FanIntv.unit FanIntv.unit dS dS dS dS dP dP dP dP
  have hLslk := G.U.slk.lamSlack u hu hut; rw [huid] at hLslk; have hAslk := G.U.slk.appSlack v hv hvt; rw [hvid] at hAslk
  have hwmS : em.weight.fwd (portFloor G.U.slk.slack (.node uid .p0)) = portFloor G.U.slk.slack (.node vid .p0) := by have h := G.U.slk.wireSlack em hem; rwa [hmsrc, hmdst] at h
  have hB_bwd : B.bwd (portFloor G.U.slk.slack (.node vid .p0)) = portFloor G.U.slk.slack (.node uid .p1) := by
    rw [hBr net.eventClock em.weight _ (one_le_portFloor G.U.slk.slack (.node vid .p0)),
        show em.weight.bwd (portFloor G.U.slk.slack (.node vid .p0)) = portFloor G.U.slk.slack (.node uid .p0) by rw [← hwmS, em.weight.bwd_fwd]]
    unfold portFloor; rw [hLslk.1, portFloor_succ_eq]
  have hNoSock : ∀ e ∈ contractSockets4Op (⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)), ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock _ (fun e he k hk => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
        · exact hbw.noSock e h2 k hk)
  refine ⟨by unfold stepOpNet stepOpStage1 betaPostNet; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt],
          ⟨fun nd h => G.freshWF.idLt nd (List.mem_filter.mp h).1, fun a ha b hb => G.freshWF.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
           hNoSock, contractSockets4Op_wireLt _ _ (fun e he => by
             rcases List.mem_cons.mp he with rfl | h1; · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
             · rcases List.mem_cons.mp h1 with rfl | h2; · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
               · simpa using hbw.wireLt e h2)⟩,
          fun nd h => G.towerCons nd (List.mem_filter.mp h).1, fun nd h => G.posDupLam nd (List.mem_filter.mp h).1,
          G.polRoot, hold.polNode, contractSockets4Op_polWire _ pol' hNoSock (fun e he => by
            rcases List.mem_cons.mp he with rfl | h1; · exact ⟨fun h => False.elim (h 2 rfl), fun h => False.elim (h 0 rfl)⟩
            · rcases List.mem_cons.mp h1 with rfl | h2; · exact ⟨fun h => False.elim (h 1 rfl), fun h => False.elim (h 3 rfl)⟩
              · exact hbw.polWire e h2),
          contractSockets4Op_wireSlack _ sl' (fun e he => by
            rcases List.mem_cons.mp he with rfl | h1
            · change B.bwd (portFloor G.U.slk.slack (.node vid .p1)) = portFloor G.U.slk.slack (.node uid .p1); unfold portFloor at hB_bwd ⊢; rw [hAslk.1]; exact hB_bwd
            · rcases List.mem_cons.mp h1 with rfl | h2
              · change B.fwd (portFloor G.U.slk.slack (.node uid .p2)) = portFloor G.U.slk.slack (.node vid .p2)
                have h12 : portFloor G.U.slk.slack (.node uid .p2) = portFloor G.U.slk.slack (.node uid .p1) := by unfold portFloor; rw [hLslk.1, hLslk.2]
                have hv20 : portFloor G.U.slk.slack (.node vid .p2) = portFloor G.U.slk.slack (.node vid .p0) := by unfold portFloor; rw [hAslk.2]
                rw [h12, hv20, ← hB_bwd, B.fwd_bwd]
              · exact hbw.wireSlack e h2), hold.fanSlack, hold.appSlack, hold.lamSlack,
          fun nd hnd => updateEp_old G.U.slk.slack uid vid net.nextId dS dS dS dS (G.freshWF.idLt nd (List.mem_filter.mp hnd).1) .p0⟩
private theorem beta_full_highLinear (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf) {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app)
    (hLin : LinearGeOneBetaTok net G.U uid vid) :
    FullAll9SubIntvReachInv (stepOpNet bridgeOf net uid vid).1 := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hALaw := G.U.appLaw v hv hvt; rw [hvid] at hALaw; obtain ⟨hL2, _, _, _, _, _⟩ := G.U.lamLaw u hu hut; rw [huid] at hL2; let B := bridgeOf net.eventClock em.weight
  have hSh := beta_common_shell bridgeOf hBr G uid vid u v em hfu hfv hfm hut hvt; rw [hSh.eq]
  let dF : PortSlot → TokCtx → Prop := fun _ => G.U.Valid .root; let dS : PortSlot → Nat := fun _ => 0; let dP : PortSlot → Bool := fun _ => false
  have hBrLaws := theorem_both_bridges_exact_bwd_and_shift_laws bridgeOf hBr net.eventClock em.weight
  have hBinv_gen : ∀ (cs : TokCtx), AllTokWF cs → AllTokGeOne cs → mapTokCtx B.inv cs = shiftUpTokCtx (mapTokCtx em.weight.inv cs) := by
    intro cs; induction cs with
    | nil => intro _ _; rfl
    | cons p r ih =>
      intro hwf hge; rcases p with ⟨⟨f, e⟩, b⟩; have hwf1 := hwf (⟨f, e⟩, b) (List.mem_cons_self ..); have hge1 := hge (⟨f, e⟩, b) (List.mem_cons_self ..)
      have hf : mapIntv B.inv f = shiftUpIntv (bwdIntv em.weight f) := hBrLaws.2.2.2.2.1 f hwf1.1 hge1.1; have he : mapIntv B.inv e = shiftUpIntv (bwdIntv em.weight e) := hBrLaws.2.2.2.2.1 e hwf1.2 hge1.2
      simp only [mapTokCtx, shiftUpTokCtx, List.map, mapTok, shiftUpTok, hf, he]; exact congrArg _ (ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => hge q (List.mem_cons_of_mem _ hq)))
  have hArgLaw : ∀ c, G.U.Valid (.node vid .p1) c ↔ G.U.Valid (.node uid .p1) (mapTokCtx B.inv c) := by
    intro c; rw [hALaw.1 c, hLin.1]; constructor
    · intro hcv; exact ⟨mapTokCtx em.weight.inv c, (hmLaw _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hcv), hBinv_gen c (G.U.wfCtx _ c hcv) (hLin.2 c hcv)⟩
    · rintro ⟨c0, hc0, heq⟩; have hcv0 := (hmLaw c0).mp hc0
      have hb0 := hBinv_gen _ (G.U.wfCtx _ _ hcv0) (hLin.2 _ hcv0); rw [mapTokCtx_bwd_fwd] at hb0; have h1 := congrArg (mapTokCtx B) (heq.trans hb0.symm); rw [mapTokCtx_fwd_bwd, mapTokCtx_fwd_bwd] at h1; rw [h1]; exact hcv0
  have hBodyLaw : ∀ c, G.U.Valid (.node uid .p2) c ↔ G.U.Valid (.node vid .p2) (mapTokCtx B c) := by
    intro c; rw [hL2 c, hALaw.2]; constructor
    · rintro ⟨c0, hc0, rfl⟩; have hcv0 := (hmLaw c0).mp hc0
      have hb0 := hBinv_gen _ (G.U.wfCtx _ _ hcv0) (hLin.2 _ hcv0); rw [mapTokCtx_bwd_fwd] at hb0; have h2 := congrArg (mapTokCtx B) hb0; rw [mapTokCtx_fwd_bwd] at h2; rw [← h2]; exact hcv0
    · intro hcv; have hb := hBinv_gen (mapTokCtx B c) (G.U.wfCtx _ _ hcv) (hLin.2 _ hcv); rw [mapTokCtx_bwd_fwd] at hb; exact ⟨mapTokCtx em.weight.inv (mapTokCtx B c), (hmLaw _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hcv), hb⟩
  let V' := updateEp G.U.Valid uid vid net.nextId dF dF dF dF; let eff' := updateEff G.U.eff net.nextId FanIntv.unit FanIntv.unit FanIntv.unit FanIntv.unit
  have hbw := baseWires_tokLaws net G uid vid 0 dF dF dF dF dS dS dS dS dP dP dP dP; have hold := oldNodes_tokLaws net G uid vid dF dF dF dF FanIntv.unit FanIntv.unit FanIntv.unit FanIntv.unit dS dS dS dS dP dP dP dP
  have hgp := updateEp_tokProps G uid vid dF dF dF dF (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root)
    (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root)
  exact ⟨{
    freshWF := hSh.freshWF, towerCons := hSh.towerCons, posDupLam := hSh.posDupLam
    pol := updateEp G.pol uid vid net.nextId dP dP dP dP, polRoot := hSh.polRoot, polNode := hSh.polNode, polWire := hSh.polWire
    U := ⟨V', eff', ⟨updateEp G.U.slk.slack uid vid net.nextId dS dS dS dS, hSh.wireSlack, hSh.fanSlack, hSh.appSlack, hSh.lamSlack⟩, hold.effOk, hgp.wfCtx, hgp.swapClosed,
          contractSockets4Op_tokWireLaw _ V' (fun e he c => by
            rcases List.mem_cons.mp he with rfl | h1; · exact hArgLaw c
            · rcases List.mem_cons.mp h1 with rfl | h2; · exact hBodyLaw c
              · exact hbw.wireLaw e h2 c),
          hold.fanLaw, hold.appLaw, hold.lamLaw, hold.realizable⟩
  }⟩
private theorem beta_full_highNonLinear (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf) (hSub : BridgeSubOne bridgeOf)
    {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app)
    (hNL : NonLinearHighBetaTok net G.U uid vid) :
    FullAll9SubIntvReachInv (stepOpNet bridgeOf net uid vid).1 := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hALaw := G.U.appLaw v hv hvt; rw [hvid] at hALaw; obtain ⟨hL2, Low, hLowB, hLowSw, hLowR, hL1⟩ := G.U.lamLaw u hu hut; rw [huid] at hL1 hL2; let B := bridgeOf net.eventClock em.weight
  have hSh := beta_common_shell bridgeOf hBr G uid vid u v em hfu hfv hfm hut hvt; rw [hSh.eq]; let dS : PortSlot → Nat := fun _ => 0; let dP : PortSlot → Bool := fun _ => false
  have hu0Empty : ∀ c, G.U.Valid (.node uid .p0) c ↔ c = [] := fun c => by rw [hmLaw c, hNL.v0Empty]; exact ⟨fun h => by cases c; rfl; simp [mapTokCtx] at h, fun h => by rw [h]; rfl⟩
  have hu2Empty : ∀ c, G.U.Valid (.node uid .p2) c ↔ c = [] := fun c => by rw [hL2 c]; exact ⟨fun ⟨c0, hc0, heq⟩ => by rw [(hu0Empty c0).mp hc0] at heq; exact heq, fun h => ⟨[], (hu0Empty []).mpr rfl, by rw [h]; rfl⟩⟩
  have hv2Empty : ∀ c, G.U.Valid (.node vid .p2) c ↔ c = [] := fun c => by rw [hALaw.2 c, hNL.v0Empty c]
  have hu1Low : ∀ c, G.U.Valid (.node uid .p1) c ↔ Low c := fun c => by
    rw [hL1 c]; constructor
    · rintro ⟨hsp, hlow, c0, hhi, hc0⟩; rw [(hu0Empty c0).mp hc0] at hhi
      have hallLow : AllTokHiLeOne c := fun p hp => by rcases (hsp p hp).2 with h1 | h2; exact h1; have hm : p ∈ highTokPart c := List.mem_filter.mpr ⟨hp, (isTokGeOneBool_iff p.1).mpr h2⟩; rw [hhi] at hm; cases hm
      rwa [lowTokPart_of_allTokHiLeOne hallLow] at hlow
    · intro hlow; have hwh := hLowB c hlow; exact ⟨fun p hp => ⟨hwh.2 p hp, Or.inl (hwh.1 p hp)⟩, by rw [lowTokPart_of_allTokHiLeOne hwh.1]; exact hlow,
             [], by rw [highTokPart_of_allTokHiLeOne hwh.2 hwh.1]; rfl, (hu0Empty []).mpr rfl⟩
  have hB1 : B.fwd PosRat.one < PosRat.one := hSub net.eventClock em.weight; let LowB : TokCtx → Prop := fun cl => Low (mapTokCtx B.inv cl)
  have hLowB_wh : ∀ cl, LowB cl → AllTokHiLeOne cl ∧ AllTokWF cl := fun cl hcl => by
    have hwh := hLowB _ hcl; refine ⟨fun p hp => ?_, by have h := mapTokCtx_allTokWF B hwh.2; rwa [mapTokCtx_fwd_bwd] at h⟩; have hm := hwh.1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩); dsimp only [mapTok, mapIntv, PosHomeo.inv] at hm
    exact ⟨by have hf := B.mono hm.1; rw [B.fwd_bwd] at hf; exact PosRat.le_trans hf (PosRat.le_of_lt hB1),
           by have hf := B.mono hm.2; rw [B.fwd_bwd] at hf; exact PosRat.le_trans hf (PosRat.le_of_lt hB1)⟩
  have hLowB_sw : DisjTokSwapClosed LowB := disjTokSwapClosed_mapTokCtx B.inv hLowSw; have hLowB_real : ∀ σ, ∃ cl, TokConsistentWith σ cl ∧ LowB cl := fun σ => by
    obtain ⟨c0, hc0, hlow⟩ := hLowR (mapTokOracle B σ); exact ⟨mapTokCtx B c0, (tokConsistentWith_mapTokCtx B σ c0).mp hc0, by unfold LowB; rw [mapTokCtx_bwd_fwd]; exact hlow⟩
  let argValidAt (ep : PortEndpoint) (c : TokCtx) : Prop :=
    match hNL.relD ep with
    | 0 => LowB c | k + 1 => SplitTokWF c ∧ G.U.Valid ep (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (k + 1) cl ∧ LowB cl
  let V' : PortEndpoint → TokCtx → Prop := fun ep c => match ep with
    | .sock 0 => G.U.Valid (.node uid .p1) c | .sock 1 => G.U.Valid (.node uid .p2) c | .sock 2 => LowB c | .sock 3 => G.U.Valid (.node vid .p2) c
    | .node id sl => if hNL.inArg id then argValidAt (.node id sl) c else G.U.Valid (.node id sl) c | _ => G.U.Valid ep c
  have hV'_wire_bw : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), ∀ c, V' e.src c ↔ V' e.dst (mapTokCtx e.weight c) := by
    intro e he c; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩; have he0 := (List.mem_filter.mp he0f).1; have hns0 := G.freshWF.noSock e0 he0; have hwp := hNL.wirePart e0 he0f; dsimp only at hwp ⊢
    have hdet_out : ∀ ep, (match ep with | .node id _ => hNL.inArg id | _ => false) = false → ep ≠ .node vid .p1 → (∀ k, ep ≠ .sock k) → V' (detachAux4 uid vid ep) = G.U.Valid ep := by
      intro ep hout hnev1 hns; unfold detachAux4; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0, beq_iff_eq.mp h0]
      · rw [if_neg h0]; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1, beq_iff_eq.mp h1]
        · rw [if_neg h1, show (ep == .node vid .p1) = false from beq_false_of_ne hnev1]; simp only [Bool.false_eq_true, ↓reduceIte]; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3, beq_iff_eq.mp h3]
          · rw [if_neg h3]; cases ep with | root => rfl | sock k => exact False.elim (hns k rfl) | node id sl => dsimp only at hout; funext x; simp only [V', hout, Bool.false_eq_true, ↓reduceIte]
    have hdet_in : ∀ ep, (match ep with | .node id _ => hNL.inArg id | _ => false) = true → V' (detachAux4 uid vid ep) = argValidAt ep := by
      intro ep hin; cases ep with
      | root | sock _ => cases hin
      | node id sl =>
        dsimp only at hin; have hneu : id ≠ uid := fun h => by rw [h, hNL.notU] at hin; cases hin
        have hnev : id ≠ vid := fun h => by rw [h, hNL.notV] at hin; cases hin
        rw [show detachAux4 uid vid (.node id sl) = .node id sl by unfold detachAux4; simp [hneu, hnev]]
        funext x; simp only [V', hin, ↓reduceIte]
    rcases Decidable.em (e0.dst = .node vid .p1) with hdv1 | hdv1
    · obtain ⟨_, _, _, _, hinS, hdS0, hfix⟩ := hwp.1 hdv1; have hne : vid ≠ uid := fun h => by subst h; rw [hfu] at hfv; cases hfv; rw [hut] at hvt; cases hvt
      rw [show detachAux4 uid vid e0.dst = .sock 2 by rw [hdv1]; unfold detachAux4; simp [hne], hdet_in e0.src hinS]; dsimp only [argValidAt, V']; rw [hdS0]
      have hfc : ∀ cl, AllTokWF cl → AllTokHiLeOne cl → mapTokCtx e0.weight cl = cl := by
        intro cl hwf hhi; induction cl with
        | nil => rfl
        | cons p r ih => rcases p with ⟨t, b⟩; simp only [mapTokCtx, List.map, hfix t (hwf _ (List.mem_cons_self ..)) (hhi _ (List.mem_cons_self ..))]; exact congrArg _ (ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => hhi q (List.mem_cons_of_mem _ hq)))
      exact ⟨fun hcl => by have hwh := hLowB_wh c hcl; rwa [hfc c hwh.2 hwh.1],
             fun hcl => by have hwh := hLowB_wh _ hcl; have h2 := congrArg (mapTokCtx e0.weight.inv) (hfc _ hwh.2 hwh.1); rw [mapTokCtx_bwd_fwd, mapTokCtx_bwd_fwd] at h2; rwa [← h2]⟩
    · have hsame := hwp.2.2.1 hdv1; cases hinS : (match e0.src with | .node id _ => hNL.inArg id | _ => false) with
      | false => rw [hdet_out e0.src hinS hwp.2.1 (fun k => (hns0 k).1), hdet_out e0.dst (by rw [← hsame, hinS]) hdv1 (fun k => (hns0 k).2)]; exact G.U.wireLaw e0 he0 c
      | true =>
        have hinD : (match e0.dst with | .node id _ => hNL.inArg id | _ => false) = true := by rw [← hsame, hinS]
        obtain ⟨hd0iff, hsh, hlowF, hlowB⟩ := hwp.2.2.2 hinS hinD; rw [hdet_in e0.src hinS, hdet_in e0.dst hinD]; dsimp only [argValidAt]; cases hds : hNL.relD e0.src with
        | zero =>
          rw [hd0iff.mp hds]; have hfc : ∀ cl, AllTokWF cl → AllTokHiLeOne cl → mapTokCtx e0.weight cl = cl := by
            intro cl hwf hhi; induction cl with
            | nil => rfl
            | cons p r ih =>
              rcases p with ⟨t, b⟩; have h1 := hsh t (hwf _ (List.mem_cons_self ..)) (hhi _ (List.mem_cons_self ..)); rw [hds, hd0iff.mp hds] at h1; simp only [mapTokCtx, List.map, show mapTok e0.weight t = t from h1]
              exact congrArg _ (ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => hhi q (List.mem_cons_of_mem _ hq)))
          exact ⟨fun hcl => by have hwh := hLowB_wh c hcl; rwa [hfc c hwh.2 hwh.1],
                 fun hcl => by have hwh := hLowB_wh _ hcl; have h2 := congrArg (mapTokCtx e0.weight.inv) (hfc _ hwh.2 hwh.1); rw [mapTokCtx_bwd_fwd, mapTokCtx_bwd_fwd] at h2; rwa [← h2]⟩
        | succ ks =>
          cases hdd : hNL.relD e0.dst with
          | zero => exfalso; have := hd0iff.mpr hdd; rw [hds] at this; cases this
          | succ kd =>
            rw [hds, hdd] at hsh; constructor
            · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hwh := hLowB_wh cl hcl
              have hm := mapTokCtx_split_preserves_gen e0.weight (ks + 1) (kd + 1) (by omega)
                (P := fun t => t.WF ∧ TokHiLeOne t) (fun t h => hsh t h.1 h.2) hsp (fun p hp => ⟨hwh.2 p hp, hwh.1 p hp⟩) hhi (hlowF _ hvl)
              exact ⟨hm.1, by rw [hm.2.1]; exact (G.U.wireLaw e0 he0 _).mp hvl, cl, hm.2.2, hcl⟩
            · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hwh := hLowB_wh cl hcl
              have hshInv : ∀ t, (t.WF ∧ TokHiLeOne t) → mapTok e0.weight.inv (shiftUpTokIter (kd + 1) t) = shiftUpTokIter (ks + 1) t := fun t h => by
                have h1 := congrArg (bwdTok e0.weight) (hsh t h.1 h.2); rw [bwdTok_mapTok] at h1; exact h1.symm
              have hm := mapTokCtx_split_preserves_gen e0.weight.inv (kd + 1) (ks + 1) (by omega) hshInv hsp (fun p hp => ⟨hwh.2 p hp, hwh.1 p hp⟩) hhi (hlowB _ hvl)
              rw [mapTokCtx_bwd_fwd] at hm; exact ⟨hm.1, by rw [hm.2.1]; exact (G.U.wireLaw e0 he0 _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hvl), cl, hm.2.2, hcl⟩
  exact ⟨{
    freshWF := hSh.freshWF, towerCons := hSh.towerCons, posDupLam := hSh.posDupLam
    pol := updateEp G.pol uid vid net.nextId dP dP dP dP, polRoot := hSh.polRoot, polNode := hSh.polNode, polWire := hSh.polWire
    U := {
      Valid := V', eff := G.U.eff, slk := ⟨updateEp G.U.slk.slack uid vid net.nextId dS dS dS dS, hSh.wireSlack, hSh.fanSlack, hSh.appSlack, hSh.lamSlack⟩
      effOk := fun nd hnd ht => by dsimp only [dS] at hnd ⊢; unfold portFloor; rw [hSh.slackOld nd hnd]; exact G.U.effOk nd (List.mem_filter.mp hnd).1 ht
      wfCtx := fun ep c hc => by
        cases ep with
        | root => exact G.U.wfCtx .root c hc
        | sock k => cases k with | zero => exact G.U.wfCtx _ c hc | succ k1 => cases k1 with | zero => exact G.U.wfCtx _ c hc | succ k2 => cases k2 with | zero => exact (hLowB_wh c hc).2 | succ k3 => cases k3 with | zero => exact G.U.wfCtx _ c hc | succ _ => exact G.U.wfCtx _ c hc
        | node id sl =>
          dsimp only [V'] at hc; cases hia : hNL.inArg id with
          | false => rw [hia] at hc; exact G.U.wfCtx _ c hc
          | true => rw [hia] at hc; dsimp only [argValidAt] at hc; cases hd : hNL.relD (.node id sl) with | zero => rw [hd] at hc; exact (hLowB_wh c hc).2 | succ k => rw [hd] at hc; exact fun p hp => (hc.1 p hp).1
      swapClosed := fun ep => by
        cases ep with
        | root => exact G.U.swapClosed .root
        | sock k => cases k with | zero => exact G.U.swapClosed _ | succ k1 => cases k1 with | zero => exact G.U.swapClosed _ | succ k2 => cases k2 with | zero => exact hLowB_sw | succ k3 => cases k3 with | zero => exact G.U.swapClosed _ | succ _ => exact G.U.swapClosed _
        | node id sl =>
          dsimp only [V']; cases hNL.inArg id with
          | false => exact G.U.swapClosed _
          | true =>
            dsimp only [argValidAt]; cases hd : hNL.relD (.node id sl) with
            | zero => exact hLowB_sw
            | succ k =>
              simp only [↓reduceIte]; apply disjTokSwapClosed_split_pred (High := fun h => ∃ cl, h = shiftUpTokCtxIter (k + 1) cl ∧ LowB cl) (G.U.swapClosed _); intro a d t1 t2 b1 b2 hdj ⟨cl, heq, hcl⟩
              rcases disjTokSwapClosed_shiftUpIter_img (k + 1) hLowB_sw a d t1 t2 b1 b2 hdj ⟨cl, hcl, heq⟩ with ⟨cl', hcl', heq'⟩; exact ⟨cl', heq', hcl'⟩
      wireLaw := contractSockets4Op_tokWireLaw _ V' (fun e he c => by
        rcases List.mem_cons.mp he with rfl | h1; · change LowB c ↔ G.U.Valid (.node uid .p1) (mapTokCtx B.inv c); rw [hu1Low]
        · rcases List.mem_cons.mp h1 with rfl | h2
          · change G.U.Valid (.node uid .p2) c ↔ G.U.Valid (.node vid .p2) (mapTokCtx B c); rw [hu2Empty, hv2Empty]; exact ⟨fun h => by rw [h]; rfl, fun h => by cases c; rfl; simp [mapTokCtx] at h⟩
          · exact hV'_wire_bw e h2 c)
      fanLaw := fun nd hnd ht c => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        cases hia : hNL.inArg nd.id with
        | false =>
          have hite : ∀ b : Bool, V' (if b then .node nd.id .p2 else .node nd.id .p1) = G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) := fun b => by cases b <;> (funext x; simp only [V', hia, Bool.false_eq_true, ↓reduceIte])
          rw [show V' (.node nd.id .p0) c = G.U.Valid (.node nd.id .p0) c by simp only [V', hia, Bool.false_eq_true, ↓reduceIte]]; simp only [hite]; exact G.U.fanLaw nd hnd0 ht c
        | true =>
          obtain ⟨hd1, hd2, hdge1, hThi⟩ := hNL.argFan nd hnd0 hndNe.1 hndNe.2 hia ht; obtain ⟨k, hk⟩ : ∃ k, hNL.relD (.node nd.id .p0) = k + 1 := ⟨hNL.relD (.node nd.id .p0) - 1, by omega⟩
          have hTwf : (⟨nd.fanIntv, G.U.eff nd.id⟩ : FanTok).WF := ⟨nd.fanIntv_wf, subIntvOrHighSlack_wf (G.U.effOk nd hnd0 ht)⟩
          have hV0 : V' (.node nd.id .p0) c ↔ SplitTokWF c ∧ G.U.Valid (.node nd.id .p0) (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (k + 1) cl ∧ LowB cl := by simp [V', hia, argValidAt, hk]
          have hVbr : ∀ (b : Bool) c', V' (if b then .node nd.id .p2 else .node nd.id .p1) c' ↔ SplitTokWF c' ∧ G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) (lowTokPart c') ∧ ∃ cl, highTokPart c' = shiftUpTokCtxIter (k + 1) cl ∧ LowB cl :=
            fun b c' => by cases b <;> simp [V', hia, argValidAt, hd1, hd2, hk]
          rw [hV0]; constructor
          · rintro ⟨hsp, hval, cl, hhi, hcl⟩; obtain ⟨b, l', hpopL, hval'⟩ := (G.U.fanLaw nd hnd0 ht (lowTokPart c)).mp hval
            obtain ⟨c', hpopC, hsp', hhi', hlow'⟩ := popTokCtx_lift_from_lowPart hTwf hThi hsp hpopL; exact ⟨b, c', hpopC, (hVbr b c').mpr ⟨hsp', hlow' ▸ hval', cl, hhi'.trans hhi, hcl⟩⟩
          · rintro ⟨b, c', hpopC, hc'⟩; obtain ⟨hsp', hval', cl, hhi', hcl⟩ := (hVbr b c').mp hc'
            have hpopS := popTokCtx_hiLeOne_split hTwf hThi hpopC; have hsp := hpopS.2 hsp'; obtain ⟨_, hhiEq, hpopL⟩ := hpopS.1 hsp
            exact ⟨hsp, (G.U.fanLaw nd hnd0 ht (lowTokPart c)).mpr ⟨b, lowTokPart c', hpopL, hval'⟩, cl, hhiEq.symm.trans hhi', hcl⟩
      appLaw := fun nd hnd ht => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        have hA0 := G.U.appLaw nd hnd0 ht; cases hia : hNL.inArg nd.id with
        | false => exact ⟨fun c => by simp only [V', hia]; exact hA0.1 c, fun c => by simp only [V', hia]; exact hA0.2 c⟩
        | true => obtain ⟨hd1, hd2⟩ := hNL.argApp nd hnd0 hndNe.1 hndNe.2 hia ht; constructor <;> (intro c; simp only [V', hia, argValidAt, hd1, hd2]; cases hNL.relD (.node nd.id .p0) <;> simp [hA0.1, hA0.2])
      lamLaw := fun nd hnd ht => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        obtain ⟨h20, LowN, hLowNB, hLowNSw, hLowNR, h10⟩ := G.U.lamLaw nd hnd0 ht; cases hia : hNL.inArg nd.id with
        | false => exact ⟨fun c => by simp only [V', hia]; exact h20 c, LowN, hLowNB, hLowNSw, hLowNR, fun c => by simp only [V', hia]; exact h10 c⟩
        | true =>
          obtain ⟨hd1, hd2, h0E⟩ := hNL.argLam nd hnd0 hndNe.1 hndNe.2 hia ht
          have h2E : ∀ c, G.U.Valid (.node nd.id .p2) c ↔ c = [] := fun c => by rw [h20 c]; exact ⟨fun ⟨c0, hc0, heq⟩ => by rw [(h0E c0).mp hc0] at heq; exact heq, fun h => ⟨[], (h0E []).mpr rfl, by rw [h]; rfl⟩⟩
          have h1L : ∀ c, G.U.Valid (.node nd.id .p1) c ↔ LowN c := fun c => by
            rw [h10 c]; constructor
            · rintro ⟨hsp, hlow, c0, hhi, hc0⟩; rw [(h0E c0).mp hc0] at hhi
              have hA : AllTokHiLeOne c := fun p hp => by rcases (hsp p hp).2 with h1 | h2; exact h1; have hm : p ∈ highTokPart c := List.mem_filter.mpr ⟨hp, (isTokGeOneBool_iff p.1).mpr h2⟩; rw [hhi] at hm; cases hm
              rwa [lowTokPart_of_allTokHiLeOne hA] at hlow
            · intro hlow; have hwh := hLowNB c hlow
              exact ⟨fun p hp => ⟨hwh.2 p hp, Or.inl (hwh.1 p hp)⟩, by rw [lowTokPart_of_allTokHiLeOne hwh.1]; exact hlow, [], by rw [highTokPart_of_allTokHiLeOne hwh.2 hwh.1]; rfl, (h0E []).mpr rfl⟩
          have hV0_iff : ∀ c0, V' (.node nd.id .p0) c0 ↔ ∃ cl, c0 = shiftUpTokCtxIter (hNL.relD (.node nd.id .p0)) cl ∧ LowB cl := fun c0 => by
            simp only [V', hia, argValidAt]; cases h0d : hNL.relD (.node nd.id .p0) with
            | zero => exact ⟨fun h => ⟨c0, rfl, h⟩, fun ⟨cl, heq, hcl⟩ => heq ▸ hcl⟩
            | succ k =>
              constructor
              · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hl0 := (h0E _).mp hvl
                have hGe : AllTokGeOne c0 := fun p hp => by rcases (hsp p hp).2 with h1 | h2; have hm : p ∈ lowTokPart c0 := List.mem_filter.mpr ⟨hp, (isTokHiLeOneBool_iff p.1).mpr h1⟩; rw [hl0] at hm; cases hm; exact h2
                rw [highTokPart_of_allTokGeOne hGe] at hhi; exact ⟨cl, hhi, hcl⟩
              · rintro ⟨cl, rfl, hcl⟩; have hwh := hLowB_wh cl hcl; have hwfS := shiftUpTokCtxIter_allTokWF (k + 1) hwh.2; have hgeS := shiftUpTokCtxIter_allTokGeOne k cl
                exact ⟨fun p hp => ⟨hwfS p hp, Or.inr (hgeS p hp)⟩, (h0E _).mpr (lowTokPart_of_allTokGeOne hwfS hgeS), cl, highTokPart_of_allTokGeOne hgeS, hcl⟩
          refine ⟨fun c => ?_, LowN, hLowNB, hLowNSw, hLowNR, fun c => ?_⟩
          · rw [show V' (.node nd.id .p2) c = argValidAt (.node nd.id .p2) c by simp only [V', hia, ↓reduceIte]]; simp only [argValidAt, hd2]; constructor
            · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hl0 := (h2E _).mp hvl
              have hGe : AllTokGeOne c := fun p hp => by rcases (hsp p hp).2 with h1 | h2; have hm : p ∈ lowTokPart c := List.mem_filter.mpr ⟨hp, (isTokHiLeOneBool_iff p.1).mpr h1⟩; rw [hl0] at hm; cases hm; exact h2
              rw [highTokPart_of_allTokGeOne hGe] at hhi; exact ⟨shiftUpTokCtxIter (hNL.relD (.node nd.id .p0)) cl, (hV0_iff _).mpr ⟨cl, rfl, hcl⟩, hhi⟩
            · rintro ⟨c0, hc0, rfl⟩; obtain ⟨cl, rfl, hcl⟩ := (hV0_iff c0).mp hc0; have hwh := hLowB_wh cl hcl
              have hwfS := shiftUpTokCtxIter_allTokWF (hNL.relD (.node nd.id .p0) + 1) hwh.2; have hgeS := shiftUpTokCtxIter_allTokGeOne (hNL.relD (.node nd.id .p0)) cl
              exact ⟨fun p hp => ⟨hwfS p hp, Or.inr (hgeS p hp)⟩, (h2E _).mpr (lowTokPart_of_allTokGeOne hwfS hgeS), cl, highTokPart_of_allTokGeOne hgeS, hcl⟩
          · rw [show V' (.node nd.id .p1) c = argValidAt (.node nd.id .p1) c by simp only [V', hia, ↓reduceIte]]; simp only [argValidAt, hd1, h1L]
            exact ⟨fun ⟨hsp, hlow, cl, hhi, hcl⟩ => ⟨hsp, hlow, shiftUpTokCtxIter (hNL.relD (.node nd.id .p0)) cl, hhi, (hV0_iff _).mpr ⟨cl, rfl, hcl⟩⟩,
                   fun ⟨hsp, hlow, c0, hhi, hc0⟩ => by obtain ⟨cl, rfl, hcl⟩ := (hV0_iff c0).mp hc0; exact ⟨hsp, hlow, cl, hhi, hcl⟩⟩
      realizable := fun nd hnd sl σ => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        cases hia : hNL.inArg nd.id with
        | false => simp only [V', hia]; exact G.U.realizable nd hnd0 sl σ
        | true =>
          simp only [V', hia, argValidAt]; cases hd : hNL.relD (.node nd.id sl) with
          | zero => exact hLowB_real σ
          | succ k =>
            obtain ⟨cl_in, hconIn, hvalIn⟩ := G.U.realizable nd hnd0 sl σ; have hloIn := (hNL.argValidLow nd hnd0 hndNe.1 hndNe.2 hia sl).2 (by omega) cl_in hvalIn
            have hwfIn := G.U.wfCtx _ cl_in hvalIn; obtain ⟨cl_out, hconOut, hlowOut⟩ := hLowB_real (shiftUpTokOracleIter (k + 1) σ); have hwhOut := hLowB_wh cl_out hlowOut; let ch := shiftUpTokCtxIter (k + 1) cl_out
            have hgeCh := shiftUpTokCtxIter_allTokGeOne k cl_out; have hwfCh := shiftUpTokCtxIter_allTokWF (k + 1) hwhOut.2
            refine ⟨cl_in ++ ch, tokConsistentWith_append_disjKeys (fun p hp q hq heq => tok_hiLeOne_not_geOne (hwfIn p hp) (hloIn p hp) (heq ▸ hgeCh q hq))
                      hconIn ((tokConsistentWith_shiftUpTokCtxIter (k + 1) σ cl_out).mp hconOut),
                    fun p hp => by rcases List.mem_append.mp hp with h1 | h2; exact ⟨hwfIn p h1, Or.inl (hloIn p h1)⟩; exact ⟨hwfCh p h2, Or.inr (hgeCh p h2)⟩,
                    by rw [lowTokPart_append, lowTokPart_of_allTokHiLeOne hloIn, lowTokPart_of_allTokGeOne hwfCh hgeCh, List.append_nil]; exact hvalIn,
                    cl_out, by rw [highTokPart_append, highTokPart_of_allTokHiLeOne hwfIn hloIn, highTokPart_of_allTokGeOne hgeCh, List.nil_append], hlowOut⟩
    }
  }⟩

/-- **UNIFIED `beta` PRESERVATION FOR `FullNonLinearLowDl0Beta` (`D(D I)` Step 1 + `LinearLowDl0`!)**:
    Resolves Sprint 67D2's `13.9%` `NonLinearLowDl0` `beta` gap completely using provenance-paired
    `FanTok` stacks and Cartier-Foata `TokSwapEquiv` cancellation! -/
private theorem beta_full_nonLinearLowDl0 (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf) (hSub : BridgeSubOne bridgeOf) (hShift : BridgeSubIntvShift bridgeOf) (hStrict : BridgeStrictSubOne bridgeOf)
    {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app)
    (hFL : FullNonLinearLowDl0Beta net G bridgeOf uid vid em.weight) :
    FullAll9SubIntvReachInv (stepOpNet bridgeOf net uid vid).1 := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hALaw := G.U.appLaw v hv hvt; rw [hvid] at hALaw; obtain ⟨hL2, _, _, _, _, _⟩ := G.U.lamLaw u hu hut; rw [huid] at hL2; let B := bridgeOf net.eventClock em.weight
  have hSh := beta_common_shell bridgeOf hBr G uid vid u v em hfu hfv hfm hut hvt; rw [hSh.eq]; let dS : PortSlot → Nat := fun _ => 0; let dP : PortSlot → Bool := fun _ => false
  let fOut (ep : PortEndpoint) : FanTok → FanTok := outTokMap (fullOutMap hFL.outD hFL.outPath B em.weight ep)
  have hfOutGood : ∀ ep, TokMapGood (fun t => t.fan.WF ∧ SplitIntvLevels (hFL.outD ep) t.eff) (fOut ep) := fun ep => tokMapGood_outTokMap_fullOutMap hFL.outD hFL.outPath B em.weight ep
  let outValidAt (ep : PortEndpoint) (c : TokCtx) : Prop := ∃ c0, G.U.Valid ep c0 ∧ c = mapTokCtxFn (fOut ep) c0; let lamV (ep : PortEndpoint) (c : TokCtx) : Prop := lamValidAt (hFL.isLamHigh ep) (hFL.lamHighMap ep) (G.U.Valid ep) c
  let Pv1 (c : TokCtx) : Prop := lamV (.node uid .p1) (mapTokCtx B.inv c)
  have hSock0_wf : ∀ c, lamV (.node uid .p1) c → AllTokWF c := fun _ => lamValidAt_wf (G.U.wfCtx (.node uid .p1)) (fun t hwf hH => ((hFL.lamHighOk (.node uid .p1)).1 t hwf hH).1)
  have hPv1_wf : ∀ c, Pv1 c → AllTokWF c := fun c hc => by have h1 := mapTokCtx_allTokWF B (hSock0_wf _ hc); rwa [mapTokCtx_fwd_bwd] at h1
  have hPv1_sw : DisjTokSwapClosed Pv1 := disjTokSwapClosed_mapTokCtx B.inv (lamValidAt_swapClosed _ _ _); have hPv1_real : ∀ σ, ∃ c, TokConsistentWith σ c ∧ Pv1 c := fun σ => by
    have hRu1 : ∀ τ, ∃ c, TokConsistentWith τ c ∧ G.U.Valid (.node uid .p1) c := fun τ => by rw [← huid]; exact G.U.realizable u hu .p1 τ
    obtain ⟨c0, hcon, hval⟩ := lamValidAt_realizable (G.U.swapClosed _) (G.U.wfCtx _) hRu1
      (hFL.lamHighOk _).1 (hFL.lamHighOk _).2 (hFL.lamDisjPre _) (mapTokOracle B σ)
    exact ⟨mapTokCtx B c0, (tokConsistentWith_mapTokCtx B σ c0).mp hcon, by unfold Pv1; rw [mapTokCtx_bwd_fwd]; exact hval⟩
  let argValidAt (ep : PortEndpoint) (c : TokCtx) : Prop :=
    match hFL.relD ep with
    | 0 => Pv1 c | k + 1 => SplitTokWF c ∧ hFL.ArgLow ep (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl
  let V' : PortEndpoint → TokCtx → Prop := fun ep c => match ep with
    | .sock 0 => lamV (.node uid .p1) c | .sock 1 => lamV (.node uid .p2) c | .sock 2 => Pv1 c | .sock 3 => ∃ c0, G.U.Valid (.node vid .p2) c0 ∧ c = mapTokCtxFn (outTokMap (subIntvBetaMap B em.weight)) c0
    | .node id sl =>
      if hFL.inOut id then outValidAt (.node id sl) c
      else if hFL.inLam id then lamV (.node id sl) c
      else if hFL.inArg id then argValidAt (.node id sl) c
      else G.U.Valid (.node id sl) c
    | _ => G.U.Valid ep c
  let eff' : Nat → FanIntv := fun id => if hFL.inOut id then fullOutMap hFL.outD hFL.outPath B em.weight (.node id .p0) (G.U.eff id) else G.U.eff id
  -- Bridge 2: `sock 1 ->[B] sock 3`
  have hBridge13 : ∀ c, lamV (.node uid .p2) c ↔ ∃ c0, G.U.Valid (.node vid .p2) c0 ∧ mapTokCtx B c = mapTokCtxFn (outTokMap (subIntvBetaMap B em.weight)) c0 := by
    have hMapB : ∀ c0 : TokCtx, mapTokCtx B (mapTokCtxFn (lamTokBase B em.weight) (shiftUpTokCtx c0)) =
        mapTokCtxFn (outTokMap (subIntvBetaMap B em.weight)) (mapTokCtx em.weight c0) := by
      intro c0; induction c0 with
      | nil => rfl
      | cons q r ih => rcases q with ⟨t, b⟩; simp only [shiftUpTokCtx, mapTokCtxFn, mapTokCtx, List.map, mapTok_B_lamTokBase_shiftUp]; exact congrArg _ ih
    have hEqU2 : ∀ xs, AllTokWF xs → AllTokGeOne xs → mapTokCtxFn (hFL.lamHighMap (.node uid .p2)) xs = mapTokCtxFn (lamTokBase B em.weight) xs := by
      intro xs; induction xs with
      | nil => intro _ _; rfl
      | cons q r ih =>
        intro hwf hge; rcases q with ⟨t, b⟩; simp only [mapTokCtxFn, List.map, hFL.lamU2Spec.2 t (hwf (t, b) (List.mem_cons_self ..)) (hge (t, b) (List.mem_cons_self ..))]
        exact congrArg _ (ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hge x (List.mem_cons_of_mem _ hx)))
    intro c; constructor
    · rintro ⟨cl, ch, hSu2, hL, _, heq⟩
      obtain ⟨c_u0, hSu0, hApp⟩ := (hL2 _).mp hSu2; have hwfAll := G.U.wfCtx _ _ hSu2; have hGeAll : AllTokGeOne (cl ++ ch) := by rw [hApp]; exact shiftUpTokCtx_allTokGeOne c_u0
      have hclNil : cl = [] := by
        cases cl with
        | nil => rfl
        | cons q _ =>
          exfalso; have hT := hFL.lamU2Spec.1 q.1 (hwfAll q (List.mem_append_left _ (List.mem_cons_self ..))) (hGeAll q (List.mem_append_left _ (List.mem_cons_self ..))); have hF := hL q (List.mem_cons_self ..); rw [hT] at hF; cases hF
      subst hclNil; rw [List.nil_append] at hSu2 hApp hwfAll hGeAll heq; rw [hEqU2 ch hwfAll hGeAll] at heq; obtain ⟨ch', heqCh, rfl⟩ := tokSwapEquiv_mapTokCtxFn_back (tokMapGood_lamTokBase B em.weight).disj
        (fun p hp => ⟨hwfAll p hp, (hGeAll p hp).1⟩) (tokSwapEquiv_symm heq)
      have hSu2' : G.U.Valid (.node uid .p2) ch' := (tokSwapEquiv_disjSwapClosed (G.U.swapClosed _) heqCh).mp hSu2; obtain ⟨c0, hSu0', rfl⟩ := (hL2 _).mp hSu2'
      exact ⟨mapTokCtx em.weight c0, (hALaw.2 _).mpr ((hmLaw c0).mp hSu0'), hMapB c0⟩
    · rintro ⟨c_v2, hSv2, hEqB⟩
      let c0 := mapTokCtx em.weight.inv c_v2; have hSu0 : G.U.Valid (.node uid .p0) c0 := (hmLaw c0).mpr (by rw [mapTokCtx_fwd_bwd]; exact (hALaw.2 _).mp hSv2)
      have hSu2 : G.U.Valid (.node uid .p2) (shiftUpTokCtx c0) := (hL2 _).mpr ⟨c0, hSu0, rfl⟩; have hwfSh := G.U.wfCtx _ _ hSu2; have hGeSh := shiftUpTokCtx_allTokGeOne c0
      have hcEq : c = mapTokCtxFn (lamTokBase B em.weight) (shiftUpTokCtx c0) := by
        have h1 := hMapB c0; rw [show mapTokCtx em.weight c0 = c_v2 from mapTokCtx_fwd_bwd em.weight c_v2, ← hEqB] at h1; have h2 := congrArg (mapTokCtx B.inv) h1; rw [mapTokCtx_bwd_fwd, mapTokCtx_bwd_fwd] at h2; exact h2.symm
      refine ⟨[], shiftUpTokCtx c0, hSu2, (fun _ h => nomatch h),
              fun p hp => hFL.lamU2Spec.1 p.1 (hwfSh p hp) (hGeSh p hp), ?_⟩
      rw [List.nil_append, hEqU2 _ hwfSh hGeSh, hcEq]; exact TokSwapEquiv.refl _
  -- Base wires
  have hV'_wire_bw : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), ∀ c, V' e.src c ↔ V' e.dst (mapTokCtx e.weight c) := by
    have hneUV : vid ≠ uid := fun h => by subst h; rw [hfu] at hfv; injection hfv with huv; subst huv; rw [hut] at hvt; cases hvt
    have hdet_out : ∀ ep, (match ep with | .node id _ => hFL.inOut id | _ => false) = true → detachAux4 uid vid ep = ep ∧ V' ep = outValidAt ep := by
      intro ep ho; cases ep with
      | root | sock _ => cases ho
      | node id sl =>
        dsimp only at ho; have hneu : id ≠ uid := fun h => by rw [h, hFL.notOutU] at ho; cases ho
        have hnev : id ≠ vid := fun h => by rw [h, hFL.notOutV] at ho; cases ho
        exact ⟨by unfold detachAux4; simp [hneu, hnev], funext fun _ => by simp only [V', ho, ↓reduceIte]⟩
    have hdet_lam : ∀ ep, (match ep with | .node id sl => hFL.inLam id || (id == uid && (sl == .p1 || sl == .p2)) | _ => false) = true → V' (detachAux4 uid vid ep) = lamV ep := by
      intro ep hl; cases ep with
      | root | sock _ => cases hl
      | node id sl =>
        dsimp only at hl; rcases Bool.or_eq_true_iff.mp hl with hL | hU
        · have hno : hFL.inOut id = false := by cases h : hFL.inOut id; rfl; rw [hFL.disjOL id h] at hL; cases hL
          have hneu : id ≠ uid := fun h => by rw [h, hFL.notLamU] at hL; cases hL
          have hnev : id ≠ vid := fun h => by rw [h, hFL.notLamV] at hL; cases hL
          rw [show detachAux4 uid vid (.node id sl) = .node id sl by unfold detachAux4; simp [hneu, hnev]]
          funext _; simp only [V', hno, hL, Bool.false_eq_true, ↓reduceIte]
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hU; rcases hU with ⟨hid, rfl | rfl⟩
          · rw [hid, show detachAux4 uid vid (.node uid .p1) = .sock 0 by unfold detachAux4; rw [if_pos (beq_iff_eq.mpr rfl)]]
          · rw [hid, show detachAux4 uid vid (.node uid .p2) = .sock 1 by unfold detachAux4; rw [if_neg (by intro h; have h' := beq_iff_eq.mp h; cases h'), if_pos (beq_iff_eq.mpr rfl)]]
    have hdet_arg : ∀ ep, (match ep with | .node id _ => hFL.inArg id | _ => false) = true → detachAux4 uid vid ep = ep ∧ V' ep = argValidAt ep := by
      intro ep ha; cases ep with
      | root | sock _ => cases ha
      | node id sl =>
        dsimp only at ha; have hno : hFL.inOut id = false := by cases h : hFL.inOut id; rfl; rw [hFL.disjOA id h] at ha; cases ha
        have hnl : hFL.inLam id = false := by cases h : hFL.inLam id; rfl; rw [hFL.disjLA id h] at ha; cases ha
        have hneu : id ≠ uid := fun h => by rw [h, hFL.notArgU] at ha; cases ha
        have hnev : id ≠ vid := fun h => by rw [h, hFL.notArgV] at ha; cases ha
        exact ⟨by unfold detachAux4; simp [hneu, hnev], funext fun _ => by simp only [V', hno, hnl, ha, Bool.false_eq_true, ↓reduceIte]⟩
    have hdet_ext : ∀ ep, (match ep with | .node id _ => hFL.inOut id | _ => false) = false → (match ep with | .node id sl => hFL.inLam id || (id == uid && (sl == .p1 || sl == .p2)) | _ => false) = false →
        (match ep with | .node id _ => hFL.inArg id | _ => false) = false →
        ep ≠ .node vid .p1 → ep ≠ .node vid .p2 → (∀ k, ep ≠ .sock k) →
        detachAux4 uid vid ep = ep ∧ V' ep = G.U.Valid ep := by
      intro ep ho hl ha hv1 hv2 hns; cases ep with
      | root => exact ⟨by unfold detachAux4; rfl, rfl⟩ | sock k => exact False.elim (hns k rfl)
      | node id sl =>
        dsimp only at ho hl ha; have hnl : hFL.inLam id = false := by cases h : hFL.inLam id; rfl; simp [h] at hl
        have hnu1 : PortEndpoint.node id sl ≠ .node uid .p1 := fun heq => by
          cases heq
          simp only [show (uid == uid) = true from decide_eq_true rfl, show (PortSlot.p1 == PortSlot.p1) = true from decide_eq_true rfl, Bool.true_or, Bool.and_true, Bool.or_true] at hl; cases hl
        have hnu2 : PortEndpoint.node id sl ≠ .node uid .p2 := fun heq => by
          cases heq
          simp only [show (uid == uid) = true from decide_eq_true rfl, show (PortSlot.p2 == PortSlot.p2) = true from decide_eq_true rfl, Bool.or_true, Bool.and_true] at hl; cases hl
        exact ⟨by unfold detachAux4; simp [beq_false_of_ne hnu1, beq_false_of_ne hnu2, beq_false_of_ne hv1, beq_false_of_ne hv2],
               funext fun _ => by simp only [V', ho, hnl, ha, Bool.false_eq_true, ↓reduceIte]⟩
    intro e he c; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩; have he0 := (List.mem_filter.mp he0f).1; have hns0 := G.freshWF.noSock e0 he0; have hwp := hFL.wirePart e0 he0f; dsimp only at hwp ⊢
    rcases Decidable.em (e0.src = .node vid .p2) with hsv2 | hsv2
    · obtain ⟨_, _, _, _, hoD, hdD0, hpeq⟩ := hwp.1 hsv2; have hdetS : detachAux4 uid vid e0.src = .sock 3 := by rw [hsv2]; unfold detachAux4; simp [hneUV]
      obtain ⟨hdD, hVD⟩ := hdet_out e0.dst hoD; rw [hdetS, hdD, hVD]; dsimp only [V', outValidAt]; have hfD : ∀ t, fOut e0.dst t = outTokMap (conjBetaMap e0.weight B em.weight) t := fun t => by
        unfold fOut fullOutMap outTokMap; rw [hdD0]; exact congrArg (FanTok.mk t.fan) (conjBetaMap_congr_path hpeq B em.weight t.eff).symm
      constructor
      · rintro ⟨c0, hc0, rfl⟩
        refine ⟨mapTokCtx e0.weight c0, (G.U.wireLaw e0 he0 c0).mp (hsv2 ▸ hc0), ?_⟩
        rw [mapTokCtxFn_congr hfD, mapTokCtxFn_outTokMap_conjBetaMap, mapTokCtx_bwd_fwd]
      · rintro ⟨c1, hc1, heq⟩
        refine ⟨mapTokCtx e0.weight.inv c1, hsv2 ▸ (G.U.wireLaw e0 he0 _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hc1), ?_⟩
        have h1 := congrArg (mapTokCtx e0.weight.inv) heq; rw [mapTokCtx_bwd_fwd, mapTokCtxFn_congr hfD, mapTokCtxFn_outTokMap_conjBetaMap, mapTokCtx_bwd_fwd] at h1; exact h1
    · rcases Decidable.em (e0.dst = .node vid .p1) with hdv1 | hdv1
      · obtain ⟨_, _, _, _, haS, hdS0, hfix⟩ := hwp.2.2.1 hdv1; have hdetD : detachAux4 uid vid e0.dst = .sock 2 := by rw [hdv1]; unfold detachAux4; simp [hneUV]
        obtain ⟨hdS, hVS⟩ := hdet_arg e0.src haS; rw [hdS, hdetD, hVS]; dsimp only [V', argValidAt]; rw [hdS0]; have hfc : ∀ cl, AllTokWF cl → mapTokCtx e0.weight cl = cl := by
          intro cl hwf; induction cl with | nil => rfl | cons p r ih => rcases p with ⟨t, b⟩; simp only [mapTokCtx, List.map, hfix t (hwf _ (List.mem_cons_self ..))]; exact congrArg _ (ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)))
        exact ⟨fun hcl => by rwa [hfc c (hPv1_wf c hcl)], fun hcl => by have h2 := congrArg (mapTokCtx e0.weight.inv) (hfc _ (hPv1_wf _ hcl)); rw [mapTokCtx_bwd_fwd, mapTokCtx_bwd_fwd] at h2; rwa [← h2]⟩
      · have hso := hwp.2.2.2.2.1 hsv2; have hsa := hwp.2.2.2.2.2.1 hdv1; cases hlS : (match e0.src with | .node id sl => hFL.inLam id || (id == uid && (sl == PortSlot.p1 || sl == PortSlot.p2)) | _ => false) with
        | true => have hlD := hwp.2.2.2.2.2.2.1 hlS; obtain ⟨hIsH, hFm⟩ := hwp.2.2.2.2.2.2.2.2.1 hlS hlD; rw [hdet_lam e0.src hlS, hdet_lam e0.dst hlD]; exact lamValidAt_wire (G.U.wireLaw e0 he0) (G.U.wfCtx _) (G.U.wfCtx _) hIsH hFm c
        | false =>
          cases hlD : (match e0.dst with | .node id sl => hFL.inLam id || (id == uid && (sl == PortSlot.p1 || sl == PortSlot.p2)) | _ => false) with
          | true =>
            obtain ⟨hoS, haS, hAllLow⟩ := hwp.2.2.2.2.2.2.2.1 hlS hlD; obtain ⟨hdS, hVS⟩ := hdet_ext e0.src hoS hlS haS hwp.2.2.2.1 hsv2 (fun k => (hns0 k).1)
            rw [hdS, hVS, hdet_lam e0.dst hlD]; dsimp only [lamV, lamValidAt]; constructor
            · intro hcS; exact ⟨mapTokCtx e0.weight c, [], by rw [List.append_nil]; exact (G.U.wireLaw e0 he0 c).mp hcS,
                     hAllLow c hcS, (fun _ h => nomatch h), by simp [mapTokCtxFn]; exact TokSwapEquiv.refl _⟩
            · rintro ⟨cl, ch, hSD, hL, hH, heq⟩
              have hSsrc : G.U.Valid e0.src (mapTokCtx e0.weight.inv (cl ++ ch)) := (G.U.wireLaw e0 he0 _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hSD)
              have hAllF := hAllLow _ hSsrc; rw [mapTokCtx_fwd_bwd] at hAllF; have hchNil : ch = [] := by
                cases ch with
                | nil => rfl
                | cons q _ => exfalso; have h1 := hAllF q (List.mem_append_right _ (List.mem_cons_self ..)); have h2 := hH q (List.mem_cons_self ..); rw [h1] at h2; cases h2
              subst hchNil; rw [List.append_nil] at hSD; simp only [mapTokCtxFn, List.map, List.append_nil] at heq; exact (G.U.wireLaw e0 he0 c).mpr ((tokSwapEquiv_disjSwapClosed (G.U.swapClosed _) heq).mpr hSD)
          | false =>
            cases hoS : (match e0.src with | .node id _ => hFL.inOut id | _ => false) with
            | true =>
              have hoD : (match e0.dst with | .node id _ => hFL.inOut id | _ => false) = true := by rw [← hso, hoS]
              obtain ⟨hdS, hVS⟩ := hdet_out e0.src hoS; obtain ⟨hdD, hVD⟩ := hdet_out e0.dst hoD; rw [hdS, hdD, hVS, hVD]; dsimp only [outValidAt]; have hcomm := hwp.2.2.2.2.2.2.2.2.2.1 hoS hoD
              have hMapEq : ∀ c0, G.U.Valid e0.src c0 → mapTokCtx e0.weight (mapTokCtxFn (fOut e0.src) c0) = mapTokCtxFn (fOut e0.dst) (mapTokCtx e0.weight c0) := by
                intro c0 hc0; have hq := hcomm c0 hc0; clear hc0; induction c0 with
                | nil => rfl
                | cons q r ih =>
                  rcases q with ⟨⟨f, ef⟩, b⟩; have h1 := hq (⟨f, ef⟩, b) (List.mem_cons_self ..); dsimp only at h1; simp only [mapTokCtx, mapTokCtxFn, List.map, fOut, outTokMap, mapTok]; rw [h1]
                  exact congrArg _ (ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)))
              constructor
              · rintro ⟨c0, hc0, rfl⟩; exact ⟨mapTokCtx e0.weight c0, (G.U.wireLaw e0 he0 c0).mp hc0, hMapEq c0 hc0⟩
              · rintro ⟨c1, hc1, heq⟩; have hc0 : G.U.Valid e0.src (mapTokCtx e0.weight.inv c1) := (G.U.wireLaw e0 he0 _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hc1)
                have h1 := hMapEq _ hc0; rw [mapTokCtx_fwd_bwd, ← heq] at h1; have h2 := congrArg (mapTokCtx e0.weight.inv) h1; rw [mapTokCtx_bwd_fwd, mapTokCtx_bwd_fwd] at h2; exact ⟨mapTokCtx e0.weight.inv c1, hc0, h2.symm⟩
            | false =>
              have hoD : (match e0.dst with | .node id _ => hFL.inOut id | _ => false) = false := by rw [← hso, hoS]
              cases haS : (match e0.src with | .node id _ => hFL.inArg id | _ => false) with
              | true =>
                have haD : (match e0.dst with | .node id _ => hFL.inArg id | _ => false) = true := by rw [← hsa, haS]
                obtain ⟨hdS, hVS⟩ := hdet_arg e0.src haS; obtain ⟨hdD, hVD⟩ := hdet_arg e0.dst haD; rw [hdS, hdD, hVS, hVD]; dsimp only [argValidAt]; obtain ⟨hd0iff, hfix0, hge1⟩ := hwp.2.2.2.2.2.2.2.2.2.2 haS haD
                cases hds : hFL.relD e0.src with
                | zero =>
                  rw [hd0iff.mp hds]; have hfc : ∀ cl, AllTokWF cl → mapTokCtx e0.weight cl = cl := by
                    intro cl hwf; induction cl with | nil => rfl | cons p r ih => rcases p with ⟨t, b⟩; simp only [mapTokCtx, List.map, hfix0 hds t (hwf _ (List.mem_cons_self ..))]; exact congrArg _ (ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)))
                  exact ⟨fun hcl => by rwa [hfc c (hPv1_wf c hcl)], fun hcl => by have h2 := congrArg (mapTokCtx e0.weight.inv) (hfc _ (hPv1_wf _ hcl)); rw [mapTokCtx_bwd_fwd, mapTokCtx_bwd_fwd] at h2; rwa [← h2]⟩
                | succ ks =>
                  cases hdd : hFL.relD e0.dst with
                  | zero => exfalso; have := hd0iff.mpr hdd; rw [hds] at this; cases this
                  | succ kd =>
                    obtain ⟨hsh, halW, hloF, hloB⟩ := hge1 (by omega); rw [hds, hdd] at hsh; constructor
                    · rintro ⟨hsp, hvl, cl, hhi, hcl⟩
                      have hm := mapTokCtx_split_preserves_gen e0.weight (ks + 1) (kd + 1) (by omega) (P := FanTok.WF) hsh hsp (hPv1_wf cl hcl) hhi (hloF _ hvl); exact ⟨hm.1, by rw [hm.2.1]; exact (halW _).mp hvl, cl, hm.2.2, hcl⟩
                    · rintro ⟨hsp, hvl, cl, hhi, hcl⟩
                      have hshInv : ∀ t : FanTok, t.WF → mapTok e0.weight.inv (shiftUpTokIter (kd + 1) t) = shiftUpTokIter (ks + 1) t := fun t ht => by
                        have h1 := congrArg (bwdTok e0.weight) (hsh t ht); rw [bwdTok_mapTok] at h1; exact h1.symm
                      have hm := mapTokCtx_split_preserves_gen e0.weight.inv (kd + 1) (ks + 1) (by omega) hshInv hsp (hPv1_wf cl hcl) hhi (hloB _ hvl)
                      rw [mapTokCtx_bwd_fwd] at hm; exact ⟨hm.1, by rw [hm.2.1]; exact (halW _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hvl), cl, hm.2.2, hcl⟩
              | false =>
                have haD : (match e0.dst with | .node id _ => hFL.inArg id | _ => false) = false := by rw [← hsa, haS]
                obtain ⟨hdS, hVS⟩ := hdet_ext e0.src hoS hlS haS hwp.2.2.2.1 hsv2 (fun k => (hns0 k).1); obtain ⟨hdD, hVD⟩ := hdet_ext e0.dst hoD hlD haD hdv1 hwp.2.1 (fun k => (hns0 k).2)
                rw [hdS, hdD, hVS, hVD]; exact G.U.wireLaw e0 he0 c
  exact ⟨{
    freshWF := hSh.freshWF, towerCons := hSh.towerCons, posDupLam := hSh.posDupLam
    pol := updateEp G.pol uid vid net.nextId dP dP dP dP, polRoot := hSh.polRoot, polNode := hSh.polNode, polWire := hSh.polWire
    U := {
      Valid := V', eff := eff', slk := ⟨updateEp G.U.slk.slack uid vid net.nextId dS dS dS dS, hSh.wireSlack, hSh.fanSlack, hSh.appSlack, hSh.lamSlack⟩
      effOk := fun nd hnd ht => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        dsimp only [dS] at hnd ⊢; unfold portFloor; rw [hSh.slackOld nd hnd]; dsimp only [eff']; cases ho : hFL.inOut nd.id with
        | false => exact G.U.effOk nd hnd0 ht
        | true =>
          obtain ⟨_, _, _, _, hSp, hCase⟩ := hFL.outFanSpec nd hnd0 hndNe.1 hndNe.2 ho ht; dsimp only [fullOutMap]; cases hd : hFL.outD (.node nd.id .p0) with
          | zero =>
            rw [hd] at hCase; dsimp only [liftIntvMapIter]; exact theorem_subIntvOrHighSlack_conjBetaMap_chained bridgeOf hBr hSub hShift hStrict net.eventClock em.weight _
              (one_le_portFloor G.U.slk.slack (.node vid .p2)) hCase.1 (G.U.effOk nd hnd0 ht) hCase.2
          | succ k =>
            rw [hd] at hSp hCase; rcases hCase with hle | hok
            · rw [liftIntvMapIter_fix_of_hiLeAt k _ hSp hle]; exact G.U.effOk nd hnd0 ht
            · exact hok
      wfCtx := fun ep c hc => by
        cases ep with
        | root => exact G.U.wfCtx .root c hc
        | sock k => cases k with
          | zero => exact hSock0_wf c hc
          | succ k1 => cases k1 with
            | zero => exact lamValidAt_wf (G.U.wfCtx _) (fun t hwf hH => ((hFL.lamHighOk _).1 t hwf hH).1) hc
            | succ k2 => cases k2 with
              | zero => exact hPv1_wf c hc
              | succ k3 => cases k3 with
                | zero => rcases hc with ⟨c0, hc0, rfl⟩; intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (tokMapGood_outTokMap (intvMapGood_subIntvBetaMap B em.weight)).wf q.1 (G.U.wfCtx _ c0 hc0 q hq)
                | succ _ => exact G.U.wfCtx _ c hc
        | node id sl =>
          dsimp only [V'] at hc; cases ho : hFL.inOut id with
          | true => rw [ho] at hc; rcases hc with ⟨c0, hc0, rfl⟩; intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (hfOutGood (.node id sl)).wf q.1 ⟨(G.U.wfCtx _ c0 hc0 q hq).1, hFL.outSplit id sl c0 ho hc0 q hq⟩
          | false =>
            rw [ho] at hc; cases hl : hFL.inLam id with
            | true => rw [hl] at hc; exact lamValidAt_wf (G.U.wfCtx _) (fun t hwf hH => ((hFL.lamHighOk _).1 t hwf hH).1) hc
            | false =>
              rw [hl] at hc; cases ha : hFL.inArg id with
              | false => rw [ha] at hc; exact G.U.wfCtx _ c hc
              | true => rw [ha] at hc; dsimp only [argValidAt] at hc; cases hd : hFL.relD (.node id sl) with | zero => rw [hd] at hc; exact hPv1_wf c hc | succ k => rw [hd] at hc; exact fun p hp => (hc.1 p hp).1
      swapClosed := fun ep => by
        cases ep with
        | root => exact G.U.swapClosed .root
        | sock k => cases k with
          | zero => exact lamValidAt_swapClosed _ _ _
          | succ k1 => cases k1 with
            | zero => exact lamValidAt_swapClosed _ _ _
            | succ k2 => cases k2 with
              | zero => exact hPv1_sw
              | succ k3 => cases k3 with
                | zero => exact disjTokSwapClosed_mapTokCtxFn_img (tokMapGood_outTokMap (intvMapGood_subIntvBetaMap B em.weight)) (G.U.wfCtx _) (G.U.swapClosed _) | succ _ => exact G.U.swapClosed _
        | node id sl =>
          dsimp only [V']; cases ho : hFL.inOut id with
          | true => exact disjTokSwapClosed_mapTokCtxFn_img (hfOutGood _) (fun c0 hc0 q hq => ⟨(G.U.wfCtx _ c0 hc0 q hq).1, hFL.outSplit id sl c0 ho hc0 q hq⟩) (G.U.swapClosed _)
          | false =>
            cases hFL.inLam id with
            | true => exact lamValidAt_swapClosed _ _ _
            | false =>
              cases hFL.inArg id with
              | false => exact G.U.swapClosed _
              | true =>
                dsimp only [argValidAt]; cases hd : hFL.relD (.node id sl) with
                | zero => exact hPv1_sw
                | succ k =>
                  simp only [Bool.false_eq_true, ↓reduceIte]; apply disjTokSwapClosed_split_pred (High := fun h => ∃ cl, h = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl) (hFL.argLowSw _); intro a d t1 t2 b1 b2 hdj ⟨cl, heq, hcl⟩
                  rcases disjTokSwapClosed_shiftUpIter_img (k + 1) hPv1_sw a d t1 t2 b1 b2 hdj ⟨cl, hcl, heq⟩ with ⟨cl', hcl', heq'⟩; exact ⟨cl', heq', hcl'⟩
      wireLaw := contractSockets4Op_tokWireLaw _ V' (fun e he c => by
        rcases List.mem_cons.mp he with rfl | h1; · exact Iff.rfl
        · rcases List.mem_cons.mp h1 with rfl | h2; · exact hBridge13 c
          · exact hV'_wire_bw e h2 c)
      fanLaw := fun nd hnd ht c => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        cases ho : hFL.inOut nd.id with
        | true =>
          obtain ⟨hd1, hd2, hp1, hp2, hSp, _⟩ := hFL.outFanSpec nd hnd0 hndNe.1 hndNe.2 ho ht
          have hf1 : ∀ t, fOut (.node nd.id .p1) t = fOut (.node nd.id .p0) t := fun t => by unfold fOut fullOutMap outTokMap; rw [hd1]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp1 B em.weight) t.eff)
          have hf2 : ∀ t, fOut (.node nd.id .p2) t = fOut (.node nd.id .p0) t := fun t => by unfold fOut fullOutMap outTokMap; rw [hd2]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp2 B em.weight) t.eff)
          have hite : ∀ (b : Bool) c', V' (if b then .node nd.id .p2 else .node nd.id .p1) c' ↔ ∃ c0, G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) c0 ∧ c' = mapTokCtxFn (fOut (.node nd.id .p0)) c0 := by
            intro b c'; cases b with | false => simp only [V', ho, Bool.false_eq_true, ↓reduceIte, outValidAt, mapTokCtxFn_congr hf1] | true => simp only [V', ho, ↓reduceIte, outValidAt, mapTokCtxFn_congr hf2]
          simp only [V', eff', ho, ↓reduceIte, outValidAt, hite]; constructor
          · rintro ⟨c0, hc0, rfl⟩; obtain ⟨b, c0', hpop0, hvb0⟩ := (G.U.fanLaw nd hnd0 ht c0).mp hc0
            exact ⟨b, mapTokCtxFn (fOut (.node nd.id .p0)) c0',
                   popTokCtx_mapTokCtxFn (hfOutGood _) ⟨nd.fanIntv_wf, hSp⟩ (fun q hq => ⟨(G.U.wfCtx _ c0 hc0 q hq).1, hFL.outSplit nd.id .p0 c0 ho hc0 q hq⟩) hpop0, c0', hvb0, rfl⟩
          · rintro ⟨b, c', hpop, c0', hvb0, rfl⟩
            have hsp' : ∀ q ∈ c0', q.1.fan.WF ∧ SplitIntvLevels (hFL.outD (.node nd.id .p0)) q.1.eff := by
              intro q hq; cases b
              · exact ⟨(G.U.wfCtx _ c0' hvb0 q hq).1, by have h := hFL.outSplit nd.id .p1 c0' ho hvb0 q hq; rwa [hd1] at h⟩
              · exact ⟨(G.U.wfCtx _ c0' hvb0 q hq).1, by have h := hFL.outSplit nd.id .p2 c0' ho hvb0 q hq; rwa [hd2] at h⟩
            obtain ⟨c0, rfl, hpop0⟩ := popTokCtx_mapTokCtxFn_back (t := ⟨nd.fanIntv, G.U.eff nd.id⟩) (hfOutGood (.node nd.id .p0)) ⟨nd.fanIntv_wf, hSp⟩ hsp' hpop; exact ⟨c0, (G.U.fanLaw nd hnd0 ht c0).mpr ⟨b, c0', hpop0, hvb0⟩, rfl⟩
        | false =>
          cases hl : hFL.inLam nd.id with
          | true =>
            obtain ⟨htLow, hH1, hH2, hF1, hF2⟩ := hFL.lamFan nd hnd0 hndNe.1 hndNe.2 hl ht; have hite : ∀ (b : Bool) c', V' (if b then .node nd.id .p2 else .node nd.id .p1) c' ↔
                lamValidAt (hFL.isLamHigh (.node nd.id .p0)) (hFL.lamHighMap (.node nd.id .p0)) (G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1)) c' := by
              intro b c'; cases b with
              | false => simp only [V', ho, hl, Bool.false_eq_true, ↓reduceIte, lamV, hH1, hF1] | true => simp only [V', ho, hl, Bool.false_eq_true, ↓reduceIte, lamV, hH2, hF2]
            simp only [V', eff', ho, hl, Bool.false_eq_true, ↓reduceIte, lamV, hite]; exact lamValidAt_fanGate (G.U.fanLaw nd hnd0 ht) G.U.wfCtx (hFL.lamHighOk _).1 htLow c
          | false =>
            cases ha : hFL.inArg nd.id with
            | false =>
              have hite : ∀ (b : Bool), V' (if b then .node nd.id .p2 else .node nd.id .p1) = G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) := fun b => by cases b <;> (funext x; simp only [V', ho, hl, ha, Bool.false_eq_true, ↓reduceIte])
              rw [show V' (.node nd.id .p0) c = G.U.Valid (.node nd.id .p0) c by simp only [V', ho, hl, ha, Bool.false_eq_true, ↓reduceIte]]; simp only [eff', ho, Bool.false_eq_true, ↓reduceIte, hite]; exact G.U.fanLaw nd hnd0 ht c
            | true =>
              obtain ⟨hd1, hd2, hdge1, hThi, hGate⟩ := hFL.argFan nd hnd0 hndNe.1 hndNe.2 ha ht; obtain ⟨k, hk⟩ : ∃ k, hFL.relD (.node nd.id .p0) = k + 1 := ⟨hFL.relD (.node nd.id .p0) - 1, by omega⟩
              have hTwf : (⟨nd.fanIntv, G.U.eff nd.id⟩ : FanTok).WF := ⟨nd.fanIntv_wf, subIntvOrHighSlack_wf (G.U.effOk nd hnd0 ht)⟩
              have hV0 : V' (.node nd.id .p0) c ↔ SplitTokWF c ∧ hFL.ArgLow (.node nd.id .p0) (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl := by simp [V', ho, hl, ha, argValidAt, hk]
              have hVbr : ∀ (b : Bool) c', V' (if b then .node nd.id .p2 else .node nd.id .p1) c' ↔ SplitTokWF c' ∧ hFL.ArgLow (if b then .node nd.id .p2 else .node nd.id .p1) (lowTokPart c') ∧ ∃ cl, highTokPart c' = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl :=
                fun b c' => by cases b <;> simp [V', ho, hl, ha, argValidAt, hd1, hd2, hk]
              simp only [eff', ho, Bool.false_eq_true, ↓reduceIte]; rw [hV0]; constructor
              · rintro ⟨hsp, hval, cl, hhi, hcl⟩; obtain ⟨b, l', hpopL, hval'⟩ := (hGate (lowTokPart c)).mp hval
                obtain ⟨c', hpopC, hsp', hhi', hlow'⟩ := popTokCtx_lift_from_lowPart hTwf hThi hsp hpopL; exact ⟨b, c', hpopC, (hVbr b c').mpr ⟨hsp', hlow' ▸ hval', cl, hhi'.trans hhi, hcl⟩⟩
              · rintro ⟨b, c', hpopC, hc'⟩; obtain ⟨hsp', hval', cl, hhi', hcl⟩ := (hVbr b c').mp hc'
                have hpopS := popTokCtx_hiLeOne_split hTwf hThi hpopC; have hsp := hpopS.2 hsp'; obtain ⟨_, hhiEq, hpopL⟩ := hpopS.1 hsp
                exact ⟨hsp, (hGate (lowTokPart c)).mpr ⟨b, lowTokPart c', hpopL, hval'⟩, cl, hhiEq.symm.trans hhi', hcl⟩
      appLaw := fun nd hnd ht => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        have hA0 := G.U.appLaw nd hnd0 ht; cases ho : hFL.inOut nd.id with
        | true =>
          obtain ⟨hd1, hd2, hp1, hp2⟩ := hFL.outApp nd hnd0 hndNe.1 hndNe.2 ho ht
          have hf1 : ∀ t, fOut (.node nd.id .p1) t = fOut (.node nd.id .p0) t := fun t => by unfold fOut fullOutMap outTokMap; rw [hd1]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp1 B em.weight) t.eff)
          have hf2 : ∀ t, fOut (.node nd.id .p2) t = fOut (.node nd.id .p0) t := fun t => by unfold fOut fullOutMap outTokMap; rw [hd2]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp2 B em.weight) t.eff)
          exact ⟨fun c => by simp only [V', ho, ↓reduceIte, outValidAt, mapTokCtxFn_congr hf1, hA0.1],
                 fun c => by simp only [V', ho, ↓reduceIte, outValidAt, mapTokCtxFn_congr hf2, hA0.2]⟩
        | false =>
          cases hl : hFL.inLam nd.id with
          | true =>
            obtain ⟨hH1, hH2, hF1, hF2⟩ := hFL.lamApp nd hnd0 hndNe.1 hndNe.2 hl ht; exact ⟨fun c => by simp only [V', ho, hl, Bool.false_eq_true, ↓reduceIte, lamV, lamValidAt, hH1, hF1, hA0.1],
                   fun c => by simp only [V', ho, hl, Bool.false_eq_true, ↓reduceIte, lamV, lamValidAt, hH2, hF2, hA0.2]⟩
          | false =>
            cases ha : hFL.inArg nd.id with
            | false => exact ⟨fun c => by simp only [V', ho, hl, ha]; exact hA0.1 c, fun c => by simp only [V', ho, hl, ha]; exact hA0.2 c⟩
            | true => obtain ⟨hd1, hd2, ha1, ha2⟩ := hFL.argApp nd hnd0 hndNe.1 hndNe.2 ha ht; constructor <;> (intro c; simp only [V', ho, hl, ha, argValidAt, hd1, hd2]; cases hFL.relD (.node nd.id .p0) <;> simp [ha1, ha2])
      lamLaw := fun nd hnd ht => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        obtain ⟨h20, LowN, hLowNB, hLowNSw, hLowNR, h10⟩ := G.U.lamLaw nd hnd0 ht; cases ho : hFL.inOut nd.id with
        | true =>
          obtain ⟨hd1, hd2, hp1, hp2⟩ := hFL.outLam nd hnd0 hndNe.1 hndNe.2 ho ht; let F0 := fullOutMap hFL.outD hFL.outPath B em.weight (.node nd.id .p0)
          have hF0G : IntvMapGood (SplitIntvLevels (hFL.outD (.node nd.id .p0))) F0 := intvMapGood_liftIntvMapIter _ _ B em.weight
          have hf1 : ∀ t, fOut (.node nd.id .p1) t = outTokMap (liftIntvMap F0) t := fun t => by unfold fOut F0 fullOutMap outTokMap; rw [hd1]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp1 B em.weight) t.eff)
          have hf2 : ∀ t, fOut (.node nd.id .p2) t = outTokMap (liftIntvMap F0) t := fun t => by unfold fOut F0 fullOutMap outTokMap; rw [hd2]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp2 B em.weight) t.eff)
          refine ⟨fun c => ?_, LowN, hLowNB, hLowNSw, hLowNR, fun c => ?_⟩
          · simp only [V', ho, ↓reduceIte, outValidAt, mapTokCtxFn_congr hf2]; constructor
            · rintro ⟨c2, hc2, rfl⟩; obtain ⟨c0, hc0, rfl⟩ := (h20 c2).mp hc2
              exact ⟨mapTokCtxFn (outTokMap F0) c0, ⟨c0, hc0, rfl⟩, mapTokCtxFn_outLift_shiftUp F0 c0⟩
            · rintro ⟨_, ⟨c0, hc0, rfl⟩, rfl⟩; exact ⟨shiftUpTokCtx c0, (h20 _).mpr ⟨c0, hc0, rfl⟩, (mapTokCtxFn_outLift_shiftUp F0 c0).symm⟩
          · simp only [V', ho, ↓reduceIte, outValidAt, mapTokCtxFn_congr hf1]; constructor
            · rintro ⟨c1, hc1, rfl⟩; obtain ⟨hsp1, hlow, c0, hhi, hc0⟩ := (h10 c1).mp hc1
              have hlev1 : AllEffSplitLevels (hFL.outD (.node nd.id .p0) + 1) c1 := by have h := hFL.outSplit nd.id .p1 c1 ho hc1; rwa [hd1] at h
              obtain ⟨hspM, hloM, hhiM⟩ := mapTokCtxFn_outLift_parts hF0G hsp1 hlev1; exact ⟨hspM, hloM ▸ hlow, mapTokCtxFn (outTokMap F0) c0, by rw [hhiM, hhi, mapTokCtxFn_outLift_shiftUp], c0, hc0, rfl⟩
            · rintro ⟨hsp, hlow, _, hhi, c0, hc0, rfl⟩
              have hHiEq : highTokPart c = mapTokCtxFn (outTokMap (liftIntvMap F0)) (shiftUpTokCtx c0) := by rw [hhi, mapTokCtxFn_outLift_shiftUp]
              obtain ⟨hsp0, hlo0, hhi0, hmap0⟩ := interleaveTokLowHigh_spec hsp (shiftUpTokCtx_allTokWF (G.U.wfCtx _ c0 hc0)) (shiftUpTokCtx_allTokGeOne c0) hHiEq
              exact ⟨interleaveTokLowHigh c (shiftUpTokCtx c0), (h10 _).mpr ⟨hsp0, hlo0 ▸ hlow, c0, hhi0, hc0⟩, hmap0.symm⟩
        | false =>
          cases hl : hFL.inLam nd.id with
          | true =>
            obtain ⟨hLow1, hSh1, hSh2, hFsh1, hFsh2⟩ := hFL.lamLam nd hnd0 hndNe.1 hndNe.2 hl ht; have hLG := lamValidAt_lamGate (G.U.wfCtx _) hLowNB hLowNSw h20 h10 (hFL.lamHighOk _).1 hLow1 hSh1 hSh2 hFsh1 hFsh2
            exact ⟨fun c => by simp only [V', ho, hl, Bool.false_eq_true, ↓reduceIte, lamV]; exact hLG.1 c,
                   LowN, hLowNB, hLowNSw, hLowNR,
                   fun c => by simp only [V', ho, hl, Bool.false_eq_true, ↓reduceIte, lamV]; exact hLG.2 c⟩
          | false =>
            cases ha : hFL.inArg nd.id with
            | false => exact ⟨fun c => by simp only [V', ho, hl, ha]; exact h20 c, LowN, hLowNB, hLowNSw, hLowNR, fun c => by simp only [V', ho, hl, ha]; exact h10 c⟩
            | true =>
              obtain ⟨hd1, hd2, h0E, ha2, LowA, hLowAB, hLowASw, hLowAR, ha1⟩ := hFL.argLam nd hnd0 hndNe.1 hndNe.2 ha ht
              have h2E : ∀ c, hFL.ArgLow (.node nd.id .p2) c ↔ c = [] := fun c => by rw [ha2 c]; exact ⟨fun ⟨c0, hc0, heq⟩ => by rw [(h0E c0).mp hc0] at heq; exact heq, fun h => ⟨[], (h0E []).mpr rfl, by rw [h]; rfl⟩⟩
              have h1L : ∀ c, hFL.ArgLow (.node nd.id .p1) c ↔ LowA c := fun c => by
                rw [ha1 c]; constructor
                · rintro ⟨hsp, hlow, c0, hhi, hc0⟩; rw [(h0E c0).mp hc0] at hhi
                  have hA : AllTokHiLeOne c := fun p hp => by rcases (hsp p hp).2 with h1 | h2; exact h1; have hm : p ∈ highTokPart c := List.mem_filter.mpr ⟨hp, (isTokGeOneBool_iff p.1).mpr h2⟩; rw [hhi] at hm; cases hm
                  rwa [lowTokPart_of_allTokHiLeOne hA] at hlow
                · intro hlow; have hwh := hLowAB c hlow
                  exact ⟨fun p hp => ⟨hwh.2 p hp, Or.inl (hwh.1 p hp)⟩, by rw [lowTokPart_of_allTokHiLeOne hwh.1]; exact hlow, [], by rw [highTokPart_of_allTokHiLeOne hwh.2 hwh.1]; rfl, (h0E []).mpr rfl⟩
              have hV0_iff : ∀ c0, V' (.node nd.id .p0) c0 ↔ ∃ cl, c0 = shiftUpTokCtxIter (hFL.relD (.node nd.id .p0)) cl ∧ Pv1 cl := fun c0 => by
                simp only [V', ho, hl, ha, Bool.false_eq_true, ↓reduceIte, argValidAt]; cases h0d : hFL.relD (.node nd.id .p0) with
                | zero => exact ⟨fun h => ⟨c0, rfl, h⟩, fun ⟨cl, heq, hcl⟩ => heq ▸ hcl⟩
                | succ k =>
                  constructor
                  · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hl0 := (h0E _).mp hvl
                    have hGe : AllTokGeOne c0 := fun p hp => by rcases (hsp p hp).2 with h1 | h2; have hm : p ∈ lowTokPart c0 := List.mem_filter.mpr ⟨hp, (isTokHiLeOneBool_iff p.1).mpr h1⟩; rw [hl0] at hm; cases hm; exact h2
                    rw [highTokPart_of_allTokGeOne hGe] at hhi; exact ⟨cl, hhi, hcl⟩
                  · rintro ⟨cl, rfl, hcl⟩; have hwfS := shiftUpTokCtxIter_allTokWF (k + 1) (hPv1_wf cl hcl); have hgeS := shiftUpTokCtxIter_allTokGeOne k cl
                    exact ⟨fun p hp => ⟨hwfS p hp, Or.inr (hgeS p hp)⟩, (h0E _).mpr (lowTokPart_of_allTokGeOne hwfS hgeS), cl, highTokPart_of_allTokGeOne hgeS, hcl⟩
              refine ⟨fun c => ?_, LowA, hLowAB, hLowASw, hLowAR, fun c => ?_⟩
              · rw [show V' (.node nd.id .p2) c = argValidAt (.node nd.id .p2) c by simp only [V', ho, hl, ha, Bool.false_eq_true, ↓reduceIte]]; simp only [argValidAt, hd2]; constructor
                · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hl0 := (h2E _).mp hvl
                  have hGe : AllTokGeOne c := fun p hp => by rcases (hsp p hp).2 with h1 | h2; have hm : p ∈ lowTokPart c := List.mem_filter.mpr ⟨hp, (isTokHiLeOneBool_iff p.1).mpr h1⟩; rw [hl0] at hm; cases hm; exact h2
                  rw [highTokPart_of_allTokGeOne hGe] at hhi; exact ⟨shiftUpTokCtxIter (hFL.relD (.node nd.id .p0)) cl, (hV0_iff _).mpr ⟨cl, rfl, hcl⟩, hhi⟩
                · rintro ⟨c0, hc0, rfl⟩; obtain ⟨cl, rfl, hcl⟩ := (hV0_iff c0).mp hc0
                  have hwfS := shiftUpTokCtxIter_allTokWF (hFL.relD (.node nd.id .p0) + 1) (hPv1_wf cl hcl); have hgeS := shiftUpTokCtxIter_allTokGeOne (hFL.relD (.node nd.id .p0)) cl
                  exact ⟨fun p hp => ⟨hwfS p hp, Or.inr (hgeS p hp)⟩, (h2E _).mpr (lowTokPart_of_allTokGeOne hwfS hgeS), cl, highTokPart_of_allTokGeOne hgeS, hcl⟩
              · rw [show V' (.node nd.id .p1) c = argValidAt (.node nd.id .p1) c by simp only [V', ho, hl, ha, Bool.false_eq_true, ↓reduceIte]]
                simp only [argValidAt, hd1, h1L]; exact ⟨fun ⟨hsp, hlow, cl, hhi, hcl⟩ => ⟨hsp, hlow, shiftUpTokCtxIter (hFL.relD (.node nd.id .p0)) cl, hhi, (hV0_iff _).mpr ⟨cl, rfl, hcl⟩⟩,
                       fun ⟨hsp, hlow, c0, hhi, hc0⟩ => by obtain ⟨cl, rfl, hcl⟩ := (hV0_iff c0).mp hc0; exact ⟨hsp, hlow, cl, hhi, hcl⟩⟩
      realizable := fun nd hnd sl σ => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        cases ho : hFL.inOut nd.id with
        | true =>
          obtain ⟨c0, hcon, hval⟩ := G.U.realizable nd hnd0 sl (pullTokOracle (fOut (.node nd.id sl)) σ); exact ⟨mapTokCtxFn (fOut (.node nd.id sl)) c0,
                 (tokConsistentWith_mapTokCtxFn (hfOutGood _) σ (fun q hq => ⟨(G.U.wfCtx _ c0 hval q hq).1, hFL.outSplit nd.id sl c0 ho hval q hq⟩)).mp hcon,
                 by simp only [V', ho, ↓reduceIte, outValidAt]; exact ⟨c0, hval, rfl⟩⟩
        | false =>
          cases hl : hFL.inLam nd.id with
          | true =>
            obtain ⟨c, hcon, hval⟩ := lamValidAt_realizable (G.U.swapClosed _) (G.U.wfCtx _) (G.U.realizable nd hnd0 sl)
              (hFL.lamHighOk _).1 (hFL.lamHighOk _).2 (hFL.lamDisjPre _) σ
            exact ⟨c, hcon, by simp only [V', ho, hl, Bool.false_eq_true, ↓reduceIte, lamV]; exact hval⟩
          | false =>
            cases ha : hFL.inArg nd.id with
            | false => simp only [V', ho, hl, ha]; exact G.U.realizable nd hnd0 sl σ
            | true =>
              simp only [V', ho, hl, ha, argValidAt]; cases hd : hFL.relD (.node nd.id sl) with
              | zero => exact hPv1_real σ
              | succ k =>
                obtain ⟨cl_in, hconIn, hvalIn⟩ := hFL.argLowReal nd hnd0 hndNe.1 hndNe.2 ha sl σ; have hloIn := (hFL.argLowHi _ cl_in hvalIn).2 (by omega); have hwfIn := hFL.argLowWF _ cl_in hvalIn
                obtain ⟨cl_out, hconOut, hvalOut⟩ := hPv1_real (shiftUpTokOracleIter (k + 1) σ); let ch := shiftUpTokCtxIter (k + 1) cl_out
                have hgeCh := shiftUpTokCtxIter_allTokGeOne k cl_out; have hwfCh := shiftUpTokCtxIter_allTokWF (k + 1) (hPv1_wf cl_out hvalOut)
                refine ⟨cl_in ++ ch, tokConsistentWith_append_disjKeys (fun p hp q hq heq => tok_hiLeOne_not_geOne (hwfIn p hp) (hloIn p hp) (heq ▸ hgeCh q hq))
                          hconIn ((tokConsistentWith_shiftUpTokCtxIter (k + 1) σ cl_out).mp hconOut),
                        fun p hp => by rcases List.mem_append.mp hp with h1 | h2; exact ⟨hwfIn p h1, Or.inl (hloIn p h1)⟩; exact ⟨hwfCh p h2, Or.inr (hgeCh p h2)⟩,
                        by rw [lowTokPart_append, lowTokPart_of_allTokHiLeOne hloIn, lowTokPart_of_allTokGeOne hwfCh hgeCh, List.append_nil]; exact hvalIn,
                        cl_out, by rw [highTokPart_append, highTokPart_of_allTokHiLeOne hwfIn hloIn, highTokPart_of_allTokGeOne hgeCh, List.nil_append], hvalOut⟩
    }
  }⟩
theorem theorem_stepOpNet_beta_preserves_fullAll9Inv (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf) (hSub : BridgeSubOne bridgeOf) (hShift : BridgeSubIntvShift bridgeOf) (hStrict : BridgeStrictSubOne bridgeOf)
    {net : OpNet} (G : FullAll9SubIntvReachCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app)
    (hCond : FullAll9BetaStepCond net G bridgeOf uid vid em.weight) :
    FullAll9SubIntvReachInv (stepOpNet bridgeOf net uid vid).1 := by
  cases hCond with
  | highLinear hLin => exact beta_full_highLinear bridgeOf hBr G uid vid u v em hfu hfv hfm hut hvt hLin | highNonLinear hNL => exact beta_full_highNonLinear bridgeOf hBr hSub G uid vid u v em hfu hfv hfm hut hvt hNL
  | fullNonLinearLowDl0 hFL => exact beta_full_nonLinearLowDl0 bridgeOf hBr hSub hShift hStrict G uid vid u v em hfu hfv hfm hut hvt hFL
def ValidFullAll9Step (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) : Prop :=
  IsNonBetaStep net uid vid ∨
  ∀ G : FullAll9SubIntvReachCert net,
    ∃ u v em, findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧ net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧
      u.tag = .posTag .lam ∧ v.tag = .negTag .app ∧ FullAll9BetaStepCond net G bridgeOf uid vid em.weight

/-- **HEADLINE (b) (`theorem_stepOpNet_all9_preserves_fullAll9Inv`)**:
    100% ALL 9/9 S8S10 rules (`8/8` `NonBeta` unconditional + `100%` of `beta` including
    `NonLinearLowDl0` `D(D I)` Step 1 — ZERO residual `NonLinearLowDl0` gap!) preserve
    `FullAll9SubIntvReachInv` for BOTH `betaFreeBridge` (`BF`) and `nativeBetaBridge` (`NB`)! -/
theorem theorem_stepOpNet_all9_preserves_fullAll9Inv (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf) (hSub : BridgeSubOne bridgeOf) (hShift : BridgeSubIntvShift bridgeOf) (hStrict : BridgeStrictSubOne bridgeOf)
    {net : OpNet} (hG : FullAll9SubIntvReachInv net) (uid vid : Nat) (hStep : ValidFullAll9Step bridgeOf net uid vid) :
    FullAll9SubIntvReachInv (stepOpNet bridgeOf net uid vid).1 := by
  rcases hStep with hNB | hBeta
  · exact theorem_stepOpNet_nonBeta8_preserves_fullAll9Inv bridgeOf hG uid vid hNB
  · rcases hG with ⟨G⟩; obtain ⟨u, v, em, hfu, hfv, hfm, hut, hvt, hC⟩ := hBeta G; exact theorem_stepOpNet_beta_preserves_fullAll9Inv bridgeOf hBr hSub hShift hStrict G uid vid u v em hfu hfv hfm hut hvt hC
def ValidFullAll9Trace (bridgeOf : Nat → PosHomeo → PosHomeo) : OpNet → List (Nat × Nat) → Prop
  | _, [] => True | net, (uid, vid) :: rest => ValidFullAll9Step bridgeOf net uid vid ∧ ValidFullAll9Trace bridgeOf (stepOpNet bridgeOf net uid vid).1 rest

/-- **ALL-9-RULE TRACE CLOSURE & UNCONDITIONAL SOUNDNESS (`theorem_runOpSched_fullAll9_and_soundness`)**:
    Across ALL finite `ValidFullAll9Trace` schedules on ALL closed UTLC terms `ct : ClosedTerm`
    (for BOTH `BF` and `NB`), `FullAll9SubIntvReachInv` holds inductively and unconditionally
    discharges `PortBipartite`, `∀ uid vid, PNEffAligned`, `GlobalDl0WireScreened`,
    `FanIntervalDisjoint`, `HalfBarrierScreened`, `HasExactDSepStack`, and `ExactPortSlack`! -/
theorem theorem_runOpSched_fullAll9_and_soundness (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf) (hSub : BridgeSubOne bridgeOf) (hShift : BridgeSubIntvShift bridgeOf) (hStrict : BridgeStrictSubOne bridgeOf)
    (ct : ClosedTerm) (sched : List (Nat × Nat)) (hTr : ValidFullAll9Trace bridgeOf (translateOpNet ct) sched) :
    let netF := (runOpSched bridgeOf (translateOpNet ct) sched).1
    FullAll9SubIntvReachInv netF ∧
    PortBipartite netF ∧
    ∃ G : FullAll9SubIntvReachCert netF,
      (∀ uid vid, PNEffAligned netF G.U uid vid) ∧
      GlobalDl0WireScreened netF G.U := by
  have hLoop : ∀ (tr : List (Nat × Nat)) (n : OpNet), FullAll9SubIntvReachInv n → ValidFullAll9Trace bridgeOf n tr → FullAll9SubIntvReachInv (runOpSched bridgeOf n tr).1 := by
    intro tr; induction tr with
    | nil => intro _ hG _; exact hG
    | cons p rest ih =>
      rcases p with ⟨uid, vid⟩; intro n hG ⟨hS, hR⟩; exact ih (stepOpNet bridgeOf n uid vid).1
        (theorem_stepOpNet_all9_preserves_fullAll9Inv bridgeOf hBr hSub hShift hStrict hG uid vid hS) hR
  have hF := hLoop sched (translateOpNet ct) (theorem_translateOpNet_fullAll9Inv ct) hTr; rcases hF with ⟨G⟩; have hD := theorem_fullAll9Inv_discharges_pnEffAligned_and_dl0Screened G; exact ⟨⟨G⟩, hD.1, G, hD.2.1, hD.2.2.1⟩

/-! ============================================================================
    SECTION 6: FORMAL `D(D I)` STEP-1 RESOLUTION, CONCRETE CLOSED-UTLC WITNESSES,
               6 PURE-KERNEL (`{}`) `by decide +kernel` WITNESSES, & MASTER CAPSTONE
    ============================================================================ -/
/-- **FORMAL RESOLUTION OF `D(D I)` STEP 1 (`theorem_ddi_step1_resolved_by_fanTok_stack`)**:
    Proves BOTH halves of the Track 68D1 breakthrough on `D(D I)` Step 1 (`B = genX, w = id`):
      1. **Why 67D2's single-`Phi` failed**: `mapIntv genX (0,1] = (0,1/2]` overlaps `(0,1]`,
         while effective intervals `(0,1/2]` and `subIntvBetaMap genX id (0,1] = (1/2,1]` are disjoint;
      2. **How 68D1's `FanTok` + `TokSwapEquiv` resolves it cleanly**:
         - At `L_y.1` (`sock 0`): `t_y = ⟨(0,1], (0,1]⟩` (`Low`) and `t_x = lamTokBase genX id ⟨(1,2], (1,2]⟩ = ⟨(0,2], (1,2]⟩` (`High`);
         - At `I_z.0` (`sock 2`): `mapTok genX t_y = ⟨(0,1/2], (0,1/2]⟩` and `mapTok genX t_x = ⟨(0,1], (1/2,1]⟩`;
         - Their `.eff` intervals ARE strictly disjoint (`IntvDisjoint (0,1/2] (1/2,1]`), so `mapTok genX t_y ≠ mapTok genX t_x`,
           BOTH tokens cleanly coexist in the ordered `TokCtx` stack `[(t_y, b_y), (t_x, b_x)]`,
           `PopTokCtx t_y b_y` pops `t_y` at head WITHOUT ever swapping past `t_x`,
           and `mapTok genX (lamTokBase genX id (shiftUpTok FanTok.unit)) = outTokMap (subIntvBetaMap genX id) FanTok.unit`! -/
theorem theorem_ddi_step1_resolved_by_fanTok_stack : let ty := FanTok.unit
    let tx := lamTokBase genX PosHomeo.id (shiftUpTok FanTok.unit); let ty_arg := mapTok genX ty; let tx_arg := mapTok genX tx
    tx = ⟨⟨none, PosRat.two⟩, ⟨some PosRat.one, PosRat.two⟩⟩ ∧
    ty_arg = ⟨⟨none, PosRat.halfOne⟩, ⟨none, PosRat.halfOne⟩⟩ ∧
    tx_arg = ⟨⟨none, PosRat.one⟩, ⟨some PosRat.halfOne, PosRat.one⟩⟩ ∧
    ¬ IntvDisjoint ty_arg.fan tx_arg.fan ∧
    IntvDisjoint ty_arg.eff tx_arg.eff ∧
    ty_arg ≠ tx_arg ∧
    (∀ by_ bx_ : Bool, PopTokCtx ty by_ [(ty, by_), (tx, bx_)] [(tx, bx_)]) ∧
    mapTok genX tx = outTokMap (subIntvBetaMap genX PosHomeo.id) (mapTok PosHomeo.id FanTok.unit) := by
  have hgx1 : genX.bwd PosRat.one = PosRat.two := by change genx.fwd PosRat.one = PosRat.two; rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one]
  have hgx2 : genX.fwd PosRat.two = PosRat.one := by rw [genX_eval_le_two (PosRat.le_refl _), PosRat.half_two]
  have htx : lamTokBase genX PosHomeo.id (shiftUpTok FanTok.unit) = ⟨⟨none, PosRat.two⟩, ⟨some PosRat.one, PosRat.two⟩⟩ := by
    unfold lamTokBase shiftUpTok FanTok.unit shiftUpIntv unshiftIntv FanIntv.unit bwdIntv mapIntv; dsimp only [PosHomeo.id, PosHomeo.inv, Option.map]
    rw [PosRat.addNat_one_one, PosRat.subOne_two, hgx1, if_pos (PosRat.le_refl PosRat.one)]
  have htyA : mapTok genX FanTok.unit = ⟨⟨none, PosRat.halfOne⟩, ⟨none, PosRat.halfOne⟩⟩ := by unfold mapTok mapIntv FanTok.unit FanIntv.unit; dsimp only [Option.map]; rw [genX_eval_one]
  have htxA : mapTok genX (lamTokBase genX PosHomeo.id (shiftUpTok FanTok.unit)) = ⟨⟨none, PosRat.one⟩, ⟨some PosRat.halfOne, PosRat.one⟩⟩ := by rw [htx]; unfold mapTok mapIntv; dsimp only [Option.map]; rw [genX_eval_one, hgx2]
  have hNotFan : ¬ IntvDisjoint (mapTok genX FanTok.unit).fan (mapTok genX (lamTokBase genX PosHomeo.id (shiftUpTok FanTok.unit))).fan := by rw [htyA, htxA]; rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> cases h
  have hEffDisj : IntvDisjoint (mapTok genX FanTok.unit).eff (mapTok genX (lamTokBase genX PosHomeo.id (shiftUpTok FanTok.unit))).eff := by rw [htyA, htxA]; exact Or.inl ⟨PosRat.halfOne, rfl, PosRat.le_refl _⟩
  have hNe : mapTok genX FanTok.unit ≠ mapTok genX (lamTokBase genX PosHomeo.id (shiftUpTok FanTok.unit)) := by intro heq; rw [htyA, htxA] at heq; injection heq with _ he; injection he with hlo _; cases hlo
  exact ⟨htx, htyA, htxA, hNotFan, hEffDisj, hNe, fun _ _ => PopTokCtx.here _, mapTok_B_lamTokBase_shiftUp genX PosHomeo.id FanTok.unit⟩
-- Concrete closed UTLC terms (`D(D I)`, `C2 C2`, `utInOutHasLamArgFan`, `utHighBGapComm`)
def ctD_DI : ClosedTerm := ⟨.app (.lam (.app (.var 0) (.var 0))) (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 0))), by simp [UTLC.ClosedAt]⟩
def ctC2_C2 : ClosedTerm := ⟨.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))) (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))), by simp [UTLC.ClosedAt]⟩
def ctInOutHasLamArgFan : ClosedTerm := ⟨.app (.lam (.app (.lam (.var 1)) (.var 0))) (.app (.lam (.var 0)) (.lam (.app (.var 0) (.var 0)))), by simp [UTLC.ClosedAt]⟩
def ctHighBGapComm : ClosedTerm :=
  ⟨.app (.lam (.app (.var 0) (.var 0)))
    (.app (.lam (.var 0)) (.lam (.app (.lam (.app (.var 0) (.var 0)))
      (.app (.lam (.var 0)) (.app (.lam (.var 0)) (.var 0)))))), by simp [UTLC.ClosedAt]⟩
theorem theorem_concrete_ddi_fullAll9Inv : FullAll9SubIntvReachInv (translateOpNet ctD_DI) ∧ FullAll9SubIntvReachInv (translateOpNet ctC2_C2) ∧ FullAll9SubIntvReachInv (translateOpNet ctInOutHasLamArgFan) ∧
    FullAll9SubIntvReachInv (translateOpNet ctHighBGapComm) ∧
    (∀ ct : ClosedTerm, ∃ G : FullAll9SubIntvReachCert (translateOpNet ct),
      PortBipartite (translateOpNet ct) ∧ (∀ uid vid, PNEffAligned (translateOpNet ct) G.U uid vid) ∧
      GlobalDl0WireScreened (translateOpNet ct) G.U) := by
  refine ⟨theorem_translateOpNet_fullAll9Inv ctD_DI, theorem_translateOpNet_fullAll9Inv ctC2_C2,
          theorem_translateOpNet_fullAll9Inv ctInOutHasLamArgFan, theorem_translateOpNet_fullAll9Inv ctHighBGapComm, fun ct => ?_⟩
  rcases theorem_translateOpNet_fullAll9Inv ct with ⟨G⟩; have hD := theorem_fullAll9Inv_discharges_pnEffAligned_and_dl0Screened G; exact ⟨G, hD.1, hD.2.1, hD.2.2.1⟩

/-! ### 6 Pure-Kernel Zero-Postulate (`{}`) `by decide +kernel` Witnesses (`BF` & `NB`) -/
theorem theorem_kernel_witness_DDI_step1_to_halting : s8CertDDI_Step1ToHalting false = true ∧ s8CertDDI_Step1ToHalting true = true := by decide +kernel
theorem theorem_kernel_witness_DDK_nonlinear_low_dl0 : s8CertDDK_Verified false = true ∧ s8CertDDK_Verified true = true := by decide +kernel
theorem theorem_kernel_witness_DDKI_nonlinear_low_dl0 : s8CertDDKI_Verified false = true ∧ s8CertDDKI_Verified true = true := by decide +kernel
theorem theorem_kernel_witness_DInOutHasLam : s8CertDInOutHasLam_Verified false = true ∧ s8CertDInOutHasLam_Verified true = true := by decide +kernel
theorem theorem_kernel_witness_ArgFanFull : s8CertArgFanFull false = true ∧ s8CertArgFanFull true = true := by decide +kernel
theorem theorem_kernel_witness_HighBGapComm : s8CertHighBGapComm false = true ∧ s8CertHighBGapComm true = true := by decide +kernel

/-- **TRACK 68D1 MASTER CAPSTONE (`track68d1_all9_subintv_reach_closure_master`)**:
    Unconditionally bundles EVERY Track 68D1 theorem for BOTH `betaFreeBridge` (`BF`) and `nativeBetaBridge` (`NB`):
      (a) `theorem_translateOpNet_fullAll9Inv` on ALL closed UTLC terms;
      (b) `theorem_stepOpNet_all9_preserves_fullAll9Inv` across ALL 9/9 S8S10 rules (`8/8` `NonBeta` + `100%` `beta`, ZERO `NonLinearLowDl0` gap!);
      (c) `theorem_fullAll9Inv_discharges_pnEffAligned_and_dl0Screened` (`PortBipartite`, `PNEffAligned`, `GlobalDl0WireScreened`);
      (d) Full trace closure on BOTH `BF` and `NB`;
      (e) Formal `D(D I)` Step-1 resolution via `FanTok` + `TokSwapEquiv` + 6 pure-kernel `{}` witnesses! -/
theorem track68d1_all9_subintv_reach_closure_master : (∀ ct : ClosedTerm, FullAll9SubIntvReachInv (translateOpNet ct)) ∧ (∀ (net : OpNet) (G : FullAll9SubIntvReachCert net),
      PortBipartite net ∧ (∀ uid vid, PNEffAligned net G.U uid vid) ∧ GlobalDl0WireScreened net G.U) ∧
    (∀ (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet),
      FullAll9SubIntvReachInv net → ∀ uid vid, IsNonBetaStep net uid vid → FullAll9SubIntvReachInv (stepOpNet bridgeOf net uid vid).1) ∧
    (∀ (ct : ClosedTerm) (sched : List (Nat × Nat)),
      ValidFullAll9Trace (fun _ => betaFreeBridge) (translateOpNet ct) sched → FullAll9SubIntvReachInv (runOpSched (fun _ => betaFreeBridge) (translateOpNet ct) sched).1) ∧
    (∀ (ct : ClosedTerm) (sched : List (Nat × Nat)),
      ValidFullAll9Trace (fun _ => nativeBetaBridge) (translateOpNet ct) sched → FullAll9SubIntvReachInv (runOpSched (fun _ => nativeBetaBridge) (translateOpNet ct) sched).1) ∧
    (IntvDisjoint (mapTok genX FanTok.unit).eff (mapTok genX (lamTokBase genX PosHomeo.id (shiftUpTok FanTok.unit))).eff ∧ mapTok genX FanTok.unit ≠ mapTok genX (lamTokBase genX PosHomeo.id (shiftUpTok FanTok.unit))) ∧
    (s8CertDDI_Step1ToHalting false = true ∧ s8CertDDI_Step1ToHalting true = true ∧ s8CertDDK_Verified false = true ∧ s8CertDDKI_Verified false = true ∧
      s8CertDInOutHasLam_Verified false = true ∧ s8CertArgFanFull false = true ∧ s8CertHighBGapComm false = true) :=
  ⟨theorem_translateOpNet_fullAll9Inv,
   fun _ G => let h := theorem_fullAll9Inv_discharges_pnEffAligned_and_dl0Screened G; ⟨h.1, h.2.1, h.2.2.1⟩,
   fun bridgeOf _ hG uid vid hNB => theorem_stepOpNet_nonBeta8_preserves_fullAll9Inv bridgeOf hG uid vid hNB,
   fun ct sched hTr => (theorem_runOpSched_fullAll9_and_soundness (fun _ => betaFreeBridge)
     betaFreeBridge_exactShift betaFreeBridge_subOne betaFreeBridge_subIntvShift betaFreeBridge_strictSubOne ct sched hTr).1,
   fun ct sched hTr => (theorem_runOpSched_fullAll9_and_soundness (fun _ => nativeBetaBridge)
     nativeBetaBridge_exactShift nativeBetaBridge_subOne nativeBetaBridge_subIntvShift nativeBetaBridge_strictSubOne ct sched hTr).1,
   ⟨theorem_ddi_step1_resolved_by_fanTok_stack.2.2.2.2.1, theorem_ddi_step1_resolved_by_fanTok_stack.2.2.2.2.2.1⟩,
   ⟨theorem_kernel_witness_DDI_step1_to_halting.1, theorem_kernel_witness_DDI_step1_to_halting.2,
    theorem_kernel_witness_DDK_nonlinear_low_dl0.1, theorem_kernel_witness_DDKI_nonlinear_low_dl0.1,
    theorem_kernel_witness_DInOutHasLam.1, theorem_kernel_witness_ArgFanFull.1, theorem_kernel_witness_HighBGapComm.1⟩⟩
end S8S10.All9RuleSubIntvReachClosure68D1
