/-!
  Track 69D1 — Universal Net-Level `NB` Conjecture `(H1)` Invariant Closure via `68D1` Cartier-Foata `FanTok` Stacks
  Candidate 101 (`s8s10-cdd101`), Lean 4.24.0, standalone `Init`-only (0 imports), 100% constructive!
  Core Deliverables:
  1. Constructive `RightmostLe` bi-invariance on Thompson `F` (`PosHomeo`) and the universal `NB` bridge laws:
       - `theorem_nativeBetaBridge_rightmostLe_genX_comp`: `RightmostLe (nativeBetaBridge w) (genX ; w)` for ALL `w`
         (covering BOTH `w(1) ≤ 1` and `w(1) > 1`!),
       - `theorem_nativeBetaBridge_eq_genX_comp_ge_two`: `(nativeBetaBridge w).fwd t = (genX ; w).fwd t` for ALL `t ≥ 2`,
       - `theorem_conj_nativeBetaBridge_h1Ok`: `H1Ok W → H1Ok (B.inv ; W ; B)` for `B = nativeBetaBridge w`,
       - Headline (d) `theorem_nb_vs_bf_bridge_separation`: constructive `NB` vs `BF` separation witness showing
         WHERE `BF`'s `[w] ; X_0` breaks `GlobalNBH1NetInv` on `w(1) ≤ 1` (`w = genX`, yielding `genKII >_rm id`)
         while `NB`'s `X_0 ; w` preserves it!
  2. `GlobalNBH1NetCert` / `GlobalNBH1NetInv`: Extends `68D1`'s `FullAll9SubIntvReachCert` (Cartier-Foata `FanTok` stacks & `TokSwapEquiv` pop cancellation) with `NBH1FlowInv` (`FanStepEdge` / `FanPathAvoid`):
       - (I1) `1 ≤ W(1)` on every `FanTok`-valid flow path from `L.1` avoiding `L.2`,
       - (I2) `2 ≤ W(1)` on every `FanTok`-valid flow path from `L.1` to any inner `u.2` (`u ≠ L`),
       - (I3) `FixesGeOne W ∧ RightmostLe W PosHomeo.id ∧ TokSwapEquiv c2 (highTokPart c1)` on every `L.1 → L.2` path!
  3. (a) `theorem_translateOpNet_globalNBH1NetInv`: holds unconditionally on `translateOpNet ct` for ALL `ct : ClosedTerm`!
  4. (b) `theorem_stepOpNet_all9_NB_preserves_globalNBH1NetInv`: ALL `9 / 9` concrete `NB` `OpNet` rules (`8 / 8` `NonBeta` 100% unconditional + `beta` across `HighLinear`, `HighNonLinear`, `FullNonLinearLowDl0` on BOTH `w(1) ≤ 1` and `w(1) > 1` branches via `MidPathAvoid` strong induction!) preserve `GlobalNBH1NetInv`!
  5. (c) `theorem_singleL_nf_obeys_H1` & `theorem_runOpSched_all9_NB_globalH1_closure`: unconditionally deduces
         Conjecture `(H1)` (`FixesGeOne w ∧ RightmostLe w PosHomeo.id ∧ ¬ PointwiseEq w genKII`) on ANY single-`L`
         normal form (and any closed `L.1 → L.2` loop wire), transcending `67D1`'s 16-constructor syntactic grammar!
  6. `7` pure-kernel `{}`-dependency `by decide +kernel` `S8Net` witnesses certifying `NB` `(H1)` PASS vs `BF`
     refutation (`KXI`, `D(D I)`, `D KXI`, `WB D KXI [COMM=1]`, `LT_half_C1 [lt@1/2]`, `S509_Mini [lt@1/2 vs BF gt@1]`, `LT1_Mini [lt@1 strict]`)!
-/
namespace S8S10.UniversalNBH1NetInvariant69D1

/-! ============================================================================
    SECTION 0: Compact Pure-Kernel ({}!) `S8Net` Engine & 7 Flagship Witnesses
    ============================================================================ -/
structure Dyad where
  num : Nat
  exp : Nat
  deriving DecidableEq
def Dyad.beq (a b : Dyad) : Bool := Nat.beq a.num b.num && Nat.beq a.exp b.exp
def Dyad.norm : Nat → Nat → Dyad | 0, _ => ⟨0, 0⟩ | n, 0 => ⟨n, 0⟩ | n, e + 1 => if Nat.beq (Nat.mod n 2) 0 then Dyad.norm (Nat.div n 2) e else ⟨n, Nat.add e 1⟩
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
def Dyad.scalePow2 (d : Dyad) (s : Int) : Dyad := if Nat.beq d.num 0 then Dyad.zero else match s with | Int.ofNat 0 => d | Int.ofNat k => if Nat.ble k d.exp then Dyad.norm d.num (Nat.sub d.exp k) else ⟨Nat.mul d.num (Nat.pow 2 (Nat.sub k d.exp)), 0⟩ | Int.negSucc k => Dyad.norm d.num (Nat.add (Nat.add d.exp k) 1)
def intBeq : Int → Int → Bool | Int.ofNat a, Int.ofNat b => Nat.beq a b | Int.negSucc a, Int.negSucc b => Nat.beq a b | _, _ => false
def intNeg : Int → Int | Int.ofNat 0 => Int.ofNat 0 | Int.ofNat (k + 1) => Int.negSucc k | Int.negSucc k => Int.ofNat (Nat.add k 1)
def intAdd : Int → Int → Int | Int.ofNat 0, y => y | x, Int.ofNat 0 => x | Int.ofNat a, Int.ofNat b => Int.ofNat (Nat.add a b) | Int.negSucc a, Int.negSucc b => Int.negSucc (Nat.add (Nat.add a b) 1) | Int.ofNat a, Int.negSucc b => if Nat.ble (Nat.add b 1) a then Int.ofNat (Nat.sub a (Nat.add b 1)) else Int.negSucc (Nat.sub b a) | Int.negSucc a, Int.ofNat b => if Nat.ble (Nat.add a 1) b then Int.ofNat (Nat.sub b (Nat.add a 1)) else Int.negSucc (Nat.sub a b)
abbrev PAHomeo := List (Option Dyad × Int)
def paPush (seg : Option Dyad × Int) (acc : PAHomeo) : PAHomeo :=
  match seg with
  | (some dx, s) => if dx.isZero then acc else match acc with | (some dx0, s0) :: rest => if intBeq s0 s then (some (Dyad.add dx0 dx), s0) :: rest else (some dx, s) :: acc | _ => (some dx, s) :: acc
  | (none, s) =>
    match acc with | (some _, s0) :: rest => if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc | (none, s0) :: rest => if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc | [] => [(none, s)]
def paId : PAHomeo := [(none, 0)]
def paX : PAHomeo := [(some Dyad.two, -1), (none, 0)]
def paXInv : PAHomeo := [(some Dyad.one, 1), (none, 0)]
def paInvGo : PAHomeo → PAHomeo → PAHomeo | [], acc => acc.reverse | (none, s) :: rest, acc => paInvGo rest (paPush (none, intNeg s) acc) | (some dx, s) :: rest, acc => paInvGo rest (paPush (some (dx.scalePow2 s), intNeg s) acc)
def paInv : PAHomeo → PAHomeo | [(none, 0)] => [(none, 0)] | pa => paInvGo pa []
def paLift : PAHomeo → PAHomeo | [(none, 0)] => [(none, 0)] | (some dx, Int.ofNat 0) :: rest => (some (Dyad.add Dyad.one dx), 0) :: rest | pa => (some Dyad.one, 0) :: pa
def paCompGo : Nat → PAHomeo → Option Dyad → PAHomeo → Option Dyad → PAHomeo → PAHomeo
  | 0, _, _, _, _, acc => acc.reverse | _ + 1, [], _, _, _, acc => acc.reverse | _ + 1, _, _, [], _, acc => acc.reverse
  | fuel + 1, (_, su) :: urest, uRem, (_, sv) :: vrest, vRem, acc =>
    let s := intAdd su sv
    match uRem, vRem with
    | none, none => (paPush (none, s) acc).reverse
    | none, some vr =>
      let dx := vr.scalePow2 (intNeg su); let acc' := paPush (some dx, s) acc
      match vrest with | [] => acc'.reverse | (vn, _) :: _ => paCompGo fuel ((none, su) :: urest) none vrest vn acc'
    | some ur, none =>
      let acc' := paPush (some ur, s) acc
      match urest with | [] => acc'.reverse | (un, _) :: _ => paCompGo fuel urest un ((none, sv) :: vrest) none acc'
    | some ur, some vr =>
      let udy := ur.scalePow2 su
      if Dyad.lt udy vr then
        let acc' := paPush (some ur, s) acc
        match urest with | [] => acc'.reverse | (un, _) :: _ => paCompGo fuel urest un ((some vr, sv) :: vrest) (some (Dyad.sub vr udy)) acc'
      else if Dyad.lt vr udy then
        let dx := vr.scalePow2 (intNeg su); let acc' := paPush (some dx, s) acc
        match vrest with | [] => acc'.reverse | (vn, _) :: _ => paCompGo fuel ((some ur, su) :: urest) (some (Dyad.sub ur dx)) vrest vn acc'
      else
        let acc' := paPush (some ur, s) acc
        match urest, vrest with | (un, _) :: _, (vn, _) :: _ => paCompGo fuel urest un vrest vn acc' | _, _ => acc'.reverse
def paComp (u v : PAHomeo) : PAHomeo :=
  match u, v with | [(none, 0)], _ => v | _, [(none, 0)] => u | (ur, _) :: _, (vr, _) :: _ => paCompGo (Nat.add (Nat.add u.length v.length) 2) u ur v vr [] | _, _ => paId
def paEvalGo (x0 y0 pt : Dyad) : PAHomeo → Dyad
  | [] => y0 | (none, s) :: _ => Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s)
  | (some dx, s) :: rest =>
    let x1 := Dyad.add x0 dx
    if Dyad.le pt x1 then Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s) else paEvalGo x1 (Dyad.add y0 (dx.scalePow2 s)) pt rest
def paEval (pa : PAHomeo) (pt : Dyad) : Dyad := paEvalGo Dyad.zero Dyad.zero pt pa
def paShift : Nat → PAHomeo | 0 => paId | k + 1 => paComp (paShift k) paXInv
def paBridge (u : PAHomeo) (bit : Bool) : PAHomeo := if bit then paComp paX u else paComp (paLift u) paX
inductive UTTerm : Type | var : Nat → UTTerm | lam : UTTerm → UTTerm | app : UTTerm → UTTerm → UTTerm
inductive S8Tag | L | A | P | N | ep | en | H | K
def S8Tag.beq : S8Tag → S8Tag → Bool | .L, .L | .A, .A | .P, .P | .N, .N | .ep, .ep | .en, .en | .H, .H | .K, .K => true | _, _ => false
def S8Tag.isPos : S8Tag → Bool | .L | .P | .ep | .H => true | _ => false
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
def s8LookupNode : List S8Node → Nat → Option S8Node | [], _ => none | nd :: rest, i => if Nat.beq nd.nid i then some nd else s8LookupNode rest i
def s8LookupMate : List (S8Port × S8Port × PAHomeo) → S8Port → Option (S8Port × PAHomeo) | [], _ => none | (a, dst, w) :: rest, p => if Nat.beq a p then some (dst, w) else s8LookupMate rest p
def s8MemNat : List Nat → Nat → Bool | [], _ => false | x :: xs, p => if Nat.beq x p then true else s8MemNat xs p
def s8LinkPorts (net : S8Net) (a b : S8Port) (w : PAHomeo) : S8Net :=
  if Nat.beq a b then net
  else
    let mates' := (a, b, w) :: (b, a, paInv w) :: net.mates
    let tb' :=
      if pIsNd0 a && pIsNd0 b then
        let i := pNdId a; let j := pNdId b
        match s8LookupNode net.nodes i with | some ni => if ni.tag.isPos then (i, j) :: net.todoBack else (j, i) :: net.todoBack | none => net.todoBack
      else net.todoBack
    { net with mates := mates', todoBack := tb' }
def s8AdjFind (cur prev : S8Port) : List (S8Port × S8Port × PAHomeo) → Option (S8Port × PAHomeo) | [] => none | (a, dst, v) :: rest => if Nat.beq a cur && !Nat.beq dst prev then some (dst, v) else s8AdjFind cur prev rest
def s8SpliceWalk (fuel : Nat) (adj : List (S8Port × S8Port × PAHomeo)) (prev cur : S8Port) (w : PAHomeo) : S8Port × PAHomeo :=
  match fuel with
  | 0 => (cur, w)
  | fuel' + 1 => if !pIsSock cur then (cur, w) else match s8AdjFind cur prev adj with | some (dst, v) => s8SpliceWalk fuel' adj cur dst (paComp w v) | none => (cur, w)
def s8SpliceStarts (fuel : Nat) (adj : List (S8Port × S8Port × PAHomeo)) (seen : List S8Port) (n : S8Net) : List (S8Port × S8Port × PAHomeo) → S8Net | [] => n | (a, cur, w0) :: rest => if pIsSock a || s8MemNat seen a then s8SpliceStarts fuel adj seen n rest else let (dst, w) := s8SpliceWalk fuel adj a cur w0; s8SpliceStarts fuel adj (a :: dst :: seen) (s8LinkPorts n a dst w) rest
def s8SplitArcs (net : S8Net) (adj : List (S8Port × S8Port × PAHomeo)) : List (S8Port × S8Port × PAHomeo) → S8Net × List (S8Port × S8Port × PAHomeo) | [] => (net, adj) | (a, b, w) :: rest => if !pIsSock a && !pIsSock b then s8SplitArcs (s8LinkPorts net a b w) adj rest else s8SplitArcs net ((a, b, w) :: (b, a, paInv w) :: adj) rest
def s8SpliceArcs (net : S8Net) (arcs : List (S8Port × S8Port × PAHomeo)) : S8Net :=
  let (net1, adj) := s8SplitArcs net [] arcs
  match adj with | [] => net1 | _ => s8SpliceStarts (Nat.add adj.length 2) adj [] net1 adj
def s8Extract2NodesGo (i j : Nat) (oi oj : Option S8Node) (acc : List S8Node) : List S8Node → Option S8Node × Option S8Node × List S8Node | [] => (oi, oj, acc) | nd :: rest => if Nat.beq nd.nid i then s8Extract2NodesGo i j (some nd) oj acc rest else if Nat.beq nd.nid j then s8Extract2NodesGo i j oi (some nd) acc rest else s8Extract2NodesGo i j oi oj (nd :: acc) rest
def s8DetachMatesGo (i0 i1 i2 j0 j1 j2 : S8Port) (pw : Option PAHomeo) (ms acs : List (S8Port × S8Port × PAHomeo)) : List (S8Port × S8Port × PAHomeo) → Option PAHomeo × List (S8Port × S8Port × PAHomeo) × List (S8Port × S8Port × PAHomeo)
  | [] => (pw, ms, acs.reverse)
  | (a, dst, w) :: rest =>
    if Nat.beq a i0 then s8DetachMatesGo i0 i1 i2 j0 j1 j2 (some w) ms acs rest else if Nat.beq a j0 then s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms acs rest
    else
      let aIsAux := Nat.beq a i1 || Nat.beq a i2 || Nat.beq a j1 || Nat.beq a j2; let dIsAux := Nat.beq dst i1 || Nat.beq dst i2 || Nat.beq dst j1 || Nat.beq dst j2
      if aIsAux then
        if dIsAux then
          if Nat.ble a dst then s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms ((Nat.sub a 1, Nat.sub dst 1, w) :: acs) rest else s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms acs rest
        else s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms ((Nat.sub a 1, dst, w) :: acs) rest
      else if dIsAux then s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ms acs rest else s8DetachMatesGo i0 i1 i2 j0 j1 j2 pw ((a, dst, w) :: ms) acs rest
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
    let (fnP, vf, nid1, fr1, nds1, arcs1) := s8CompileGo fn nid fresh nodes arcs; let (argP, va, nid2, fr2, nds2, arcs2) := s8CompileGo arg nid1 fr1 nds1 arcs1; let ai := nid2; let nds3 := ⟨ai, .A, paId⟩ :: nds2; let arcs3 := (pNd ai 0, fnP, paId) :: (pNd ai 1, argP, paId) :: arcs2; let vfOnly := vf.filter (fun (k, _, _) => !(va.any (fun (j, _, _) => Nat.beq j k)))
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
  | .ep | .en => s8SpliceArcs baseNet arcs2 | .H => s8SpliceArcs { baseNet with nid := Nat.add n0 1, nodes := ⟨n0, .en, paId⟩ :: baseNet.nodes } ((e1, pNd n0 0, paId) :: arcs2) | .K => s8SpliceArcs { baseNet with nid := Nat.add n0 1, nodes := ⟨n0, .ep, paId⟩ :: baseNet.nodes } ((e1, pNd n0 0, paId) :: arcs2) | .L => s8SpliceArcs { baseNet with nid := Nat.add n0 2, nodes := ⟨Nat.add n0 1, .en, paId⟩ :: ⟨n0, .ep, paId⟩ :: baseNet.nodes } ((e2, pNd (Nat.add n0 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
  | .A => s8SpliceArcs { baseNet with nid := Nat.add n0 2, nodes := ⟨Nat.add n0 1, .ep, paId⟩ :: ⟨n0, .en, paId⟩ :: baseNet.nodes } ((e2, pNd (Nat.add n0 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2) | .P => s8SpliceArcs { baseNet with nid := Nat.add n0 2, nodes := ⟨Nat.add n0 1, .en, paId⟩ :: ⟨n0, .en, paId⟩ :: baseNet.nodes } ((e2, pNd (Nat.add n0 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
  | .N => s8SpliceArcs { baseNet with nid := Nat.add n0 2, nodes := ⟨Nat.add n0 1, .ep, paId⟩ :: ⟨n0, .ep, paId⟩ :: baseNet.nodes } ((e2, pNd (Nat.add n0 1) 0, paId) :: (e1, pNd n0 0, paId) :: arcs2)
def s8SpawnH (baseNet : S8Net) (arcs2 : List (S8Port × S8Port × PAHomeo)) (l1 r1 r2 : S8Port) (b : S8Tag) (wb w : PAHomeo) : S8Net :=
  let h := baseNet.nid; let nds0 := ⟨h, b, wb⟩ :: baseNet.nodes; let acs0 := (l1, pNd h 0, w) :: arcs2
  match b with
  | .ep | .en => s8SpliceArcs { baseNet with nid := Nat.add h 1, nodes := nds0 } acs0 | .H => let v1 := Nat.add h 1; s8SpliceArcs { baseNet with nid := Nat.add h 2, nodes := ⟨v1, .K, paId⟩ :: nds0 } ((pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0) | .K => let v1 := Nat.add h 1; s8SpliceArcs { baseNet with nid := Nat.add h 2, nodes := ⟨v1, .H, paId⟩ :: nds0 } ((pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .L => let v1 := Nat.add h 1; let v2 := Nat.add h 2; s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := ⟨v2, .K, paId⟩ :: ⟨v1, .H, paId⟩ :: nds0 } ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0) | .A => let v1 := Nat.add h 1; let v2 := Nat.add h 2; s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := ⟨v2, .H, paId⟩ :: ⟨v1, .K, paId⟩ :: nds0 } ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .P => let v1 := Nat.add h 1; let v2 := Nat.add h 2; s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := ⟨v2, .K, paId⟩ :: ⟨v1, .K, paId⟩ :: nds0 } ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0) | .N => let v1 := Nat.add h 1; let v2 := Nat.add h 2; s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := ⟨v2, .H, paId⟩ :: ⟨v1, .H, paId⟩ :: nds0 } ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
def s8FirePair (betaFree : Bool) (net : S8Net) (i j : Nat) (todoRest : List (Nat × Nat)) (tb : List (Nat × Nat)) : S8Net :=
  let (oi, oj, nodes0) := s8Extract2NodesGo i j none none [] net.nodes
  match oi, oj with
  | some ni, some nj =>
    let (ow, mates2, arcs2) := s8DetachMatesGo (pNd i 0) (pNd i 1) (pNd i 2) (pNd j 0) (pNd j 1) (pNd j 2) none [] [] net.mates
    match ow with
    | some w =>
      let a := ni.tag; let wa := ni.fw; let b := nj.tag; let wb := nj.fw; let l1 := pSk i 1; let l2 := pSk i 2; let r1 := pSk j 1; let r2 := pSk j 2; let baseNet : S8Net := ⟨net.nid, nodes0, mates2, todoRest, tb, net.commCount, net.annCount⟩
      match a, b with
      | .ep, _ => s8SpawnEraser baseNet arcs2 r1 r2 b | _, .en => s8SpawnEraser baseNet arcs2 l1 l2 a | .L, .A => let v := if betaFree then paBridge w false else paBridge w (Dyad.le (paEval w Dyad.one) Dyad.one); s8SpliceArcs baseNet ((l1, r1, v) :: (l2, r2, v) :: arcs2) | .H, .K => s8SpliceArcs baseNet ((l1, r1, w) :: arcs2)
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
def s8Step (betaFree : Bool) (net : S8Net) : Option S8Net :=
  match net.todo with
  | (i, j) :: rest => some (s8FirePair betaFree net i j rest net.todoBack)
  | [] => match net.todoBack.reverse with | [] => none | (i, j) :: rest => some (s8FirePair betaFree net i j rest [])
def s8RunToNF (betaFree : Bool) : Nat → S8Net → Option S8Net
  | 0, net => if net.todo.isEmpty && net.todoBack.isEmpty then some net else none
  | fuel + 1, net => match s8Step betaFree net with | none => some net | some net' => s8RunToNF betaFree fuel net'
def s8SingleLInspect (pts : Dyad × Dyad × Dyad × Dyad) (net : S8Net) : Option (Bool × Nat × (Dyad × Dyad × Dyad × Dyad) × (Dyad × Dyad × Dyad × Dyad)) :=
  match net.nodes with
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
def s8RunNBSingleL (t : UTTerm) (fuel : Nat) (pts : Dyad × Dyad × Dyad × Dyad) := (s8RunToNF false fuel (s8CompileNet t)).bind (s8SingleLInspect pts)
def s8RunBFSingleL (t : UTTerm) (fuel : Nat) (pts : Dyad × Dyad × Dyad × Dyad) := (s8RunToNF true fuel (s8CompileNet t)).bind (s8SingleLInspect pts)
def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))
def utB : UTTerm := .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))
def utW : UTTerm := .lam (.lam (.app (.app (.var 1) (.var 0)) (.var 0)))
def utC1 : UTTerm := .lam (.lam (.app (.var 1) (.var 0)))
def utC2 : UTTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utKXI : UTTerm := .lam (.app (.app utK (.var 0)) utI)
def utD_DI : UTTerm := .app utD (.app utD utI)
def utD_KXI : UTTerm := .app utD utKXI
def utWB (b : UTTerm) : UTTerm := .app (.app utW utB) b
def utWB_D_KXI : UTTerm := .app (utWB utD) utKXI
def utLT_half_C1 : UTTerm := .lam (.app (.app utC1 (.lam (.app (.var 0) utI))) (.app utK (.var 0)))
def utS509_Mini : UTTerm := .lam (.app (.app (.app utC2 (.lam (.lam (.app (.var 1) utI)))) (.app utK (.var 0))) utI)
def utLT1_Mini : UTTerm := .lam (.app (.lam (.app (.var 0) utI)) (.lam (.app (.app utK (.var 1)) (.var 0))))
def ptsStd4 : Dyad × Dyad × Dyad × Dyad := (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one)
def s8Cert_KXI_NB_vs_BF : Bool :=
  (s8RunNBSingleL utKXI 20 ptsStd4 == some (true, 0, ptsStd4, ptsStd4)) &&
  (s8RunBFSingleL utKXI 20 ptsStd4 == some (true, 0, ptsStd4, (Dyad.eighth, Dyad.half, ⟨3, 2⟩, Dyad.one)))
def s8Cert_DDI_NB_vs_BF : Bool :=
  (s8RunNBSingleL utD_DI 30 ptsStd4 == some (true, 0, ptsStd4, ptsStd4)) &&
  (s8RunBFSingleL utD_DI 30 ptsStd4 == some (true, 0, ptsStd4, ptsStd4))
def s8Cert_D_KXI_NB_vs_BF : Bool :=
  (s8RunNBSingleL utD_KXI 30 ptsStd4 == some (true, 0, ptsStd4, ptsStd4)) &&
  (s8RunBFSingleL utD_KXI 30 ptsStd4 == some (true, 0, (⟨1, 5⟩, Dyad.quarter, Dyad.half, Dyad.one), (Dyad.eighth, Dyad.half, ⟨3, 2⟩, Dyad.one)))
def s8Cert_WB_D_KXI_NB_vs_BF : Bool :=
  (s8RunNBSingleL utWB_D_KXI 40 ptsStd4 == some (true, 1, ptsStd4, ptsStd4)) &&
  (s8RunBFSingleL utWB_D_KXI 40 ptsStd4 == some (true, 1, (⟨1, 6⟩, Dyad.quarter, Dyad.half, Dyad.one), (Dyad.eighth, Dyad.half, ⟨3, 2⟩, Dyad.one)))
def s8Cert_LT_half_C1_NB_vs_BF : Bool :=
  (s8RunNBSingleL utLT_half_C1 20 ptsStd4 == some (true, 0, ptsStd4, (⟨1, 6⟩, Dyad.sixteenth, Dyad.half, Dyad.one))) &&
  (s8RunBFSingleL utLT_half_C1 20 ptsStd4 == some (true, 0, ptsStd4, (⟨1, 5⟩, Dyad.eighth, Dyad.half, Dyad.one)))
def s8Cert_S509_Mini_NB_vs_BF : Bool :=
  (s8RunNBSingleL utS509_Mini 40 ptsStd4 == some (true, 0, ptsStd4, (⟨1, 8⟩, ⟨1, 6⟩, Dyad.half, Dyad.one))) &&
  (s8RunBFSingleL utS509_Mini 40 ptsStd4 == some (true, 0, ptsStd4, (⟨1, 5⟩, Dyad.eighth, ⟨3, 2⟩, Dyad.one)))
def s8Cert_LT1_Mini_NB_vs_BF : Bool :=
  (s8RunNBSingleL utLT1_Mini 20 ptsStd4 == some (true, 0, ptsStd4, (⟨1, 5⟩, Dyad.eighth, Dyad.quarter, Dyad.one))) &&
  (s8RunBFSingleL utLT1_Mini 20 ptsStd4 == some (true, 0, ptsStd4, (Dyad.sixteenth, ⟨3, 4⟩, Dyad.quarter, Dyad.one)))

/-! ============================================================================
    SECTION 1: Constructive `PosRat`, `PosHomeo`, Thompson `F`, `RightmostLe`
               Bi-Invariance, Universal `NB` Bridge Laws, Headline (d) `NB` vs
               `BF` Separation, `FanIntv`, & Provenance-Paired `FanTok`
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
def PosRat.threeQuarters : PosRat := PosRat.mkQ 3 4 (by decide) (by decide)
private theorem qpos_add_pos {a b : Nat} (ha : 0 < a) : 0 < a + b := Nat.lt_of_lt_of_le ha (Nat.le_add_right a b)
private theorem qpos_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := Nat.mul_pos ha hb
private theorem nat_mul_swap4 (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by rw [Nat.mul_assoc a b, Nat.mul_left_comm b c d, ← Nat.mul_assoc a c]
def QPos.addNat (k : Nat) (a : QPos) : QPos := ⟨a.num + k * a.den, a.den, qpos_add_pos a.hnum, a.hden⟩
private theorem QPos.addNat_resp (k : Nat) {a b : QPos} (h : QPos.equiv a b) : QPos.equiv (QPos.addNat k a) (QPos.addNat k b) := by
  unfold QPos.equiv QPos.addNat at *; dsimp only; rw [Nat.add_mul, Nat.add_mul, h]; have h2 : k * a.den * b.den = k * b.den * a.den := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm a.den b.den]
  rw [h2]
def PosRat.addNat (k : Nat) (r : PosRat) : PosRat := Quotient.lift (fun a => Quotient.mk QPos.setoid (QPos.addNat k a)) (fun _ _ h => Quotient.sound (QPos.addNat_resp k h)) r
def QPos.half (a : QPos) : QPos := ⟨a.num, 2 * a.den, a.hnum, qpos_mul_pos (by decide) a.hden⟩
private theorem QPos.half_resp {a b : QPos} (h : QPos.equiv a b) : QPos.equiv (QPos.half a) (QPos.half b) := by unfold QPos.equiv QPos.half at *; dsimp only; rw [Nat.mul_left_comm a.num 2 b.den, Nat.mul_left_comm b.num 2 a.den, h]
def PosRat.half (r : PosRat) : PosRat := Quotient.lift (fun a => Quotient.mk QPos.setoid (QPos.half a)) (fun _ _ h => Quotient.sound (QPos.half_resp h)) r
def QPos.double (a : QPos) : QPos := ⟨2 * a.num, a.den, qpos_mul_pos (by decide) a.hnum, a.hden⟩
private theorem QPos.double_resp {a b : QPos} (h : QPos.equiv a b) : QPos.equiv (QPos.double a) (QPos.double b) := by unfold QPos.equiv QPos.double at *; dsimp only; rw [Nat.mul_assoc, Nat.mul_assoc, h]
def PosRat.double (r : PosRat) : PosRat := Quotient.lift (fun a => Quotient.mk QPos.setoid (QPos.double a)) (fun _ _ h => Quotient.sound (QPos.double_resp h)) r
def QPos.subOne (a : QPos) : QPos := if h : a.den < a.num then ⟨a.num - a.den, a.den, Nat.sub_pos_of_lt h, a.hden⟩ else ⟨1, 1, by decide, by decide⟩
private theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : a * c < b * c) : a < b :=
  match Nat.lt_or_ge a b with | Or.inl hlt => hlt | Or.inr hge => False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right c hge) h)
private theorem QPos.subOne_resp {a b : QPos} (h : QPos.equiv a b) : QPos.equiv (QPos.subOne a) (QPos.subOne b) := by
  unfold QPos.equiv at h; have hiff : a.den < a.num ↔ b.den < b.num := by constructor <;> intro hlt; { have h1 : a.den * b.den < a.num * b.den := Nat.mul_lt_mul_of_pos_right hlt b.hden; rw [h, Nat.mul_comm a.den b.den] at h1; exact nat_lt_of_mul_lt_mul_right h1 }; { have h1 : b.den * a.den < b.num * a.den := Nat.mul_lt_mul_of_pos_right hlt a.hden; rw [← h, Nat.mul_comm b.den a.den] at h1; exact nat_lt_of_mul_lt_mul_right h1 }
  unfold QPos.subOne; rcases Decidable.em (a.den < a.num) with ha | ha
  { have hb : b.den < b.num := hiff.mp ha; simp only [ha, hb, ↓reduceDIte]; unfold QPos.equiv; dsimp only; rw [Nat.sub_mul, Nat.sub_mul, h, Nat.mul_comm a.den b.den] }; { have hb : ¬ (b.den < b.num) := fun hb => ha (hiff.mpr hb); simp only [ha, hb, ↓reduceDIte]; rfl }
def PosRat.subOne (r : PosRat) : PosRat := Quotient.lift (fun a => Quotient.mk QPos.setoid (QPos.subOne a)) (fun _ _ h => Quotient.sound (QPos.subOne_resp h)) r
def QPos.mid (a b : QPos) : QPos := ⟨a.num * b.den + b.num * a.den, 2 * (a.den * b.den), qpos_add_pos (qpos_mul_pos a.hnum b.hden), qpos_mul_pos (by decide) (qpos_mul_pos a.hden b.hden)⟩
private theorem QPos.mid_resp {a1 a2 b1 b2 : QPos} (ha : QPos.equiv a1 a2) (hb : QPos.equiv b1 b2) : QPos.equiv (QPos.mid a1 b1) (QPos.mid a2 b2) := by
  unfold QPos.equiv QPos.mid at *; dsimp only; rw [Nat.add_mul, Nat.add_mul]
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
def PosRat.mid (x y : PosRat) : PosRat := Quotient.lift₂ (fun a b => Quotient.mk QPos.setoid (QPos.mid a b)) (fun _ _ _ _ ha hb => Quotient.sound (QPos.mid_resp ha hb)) x y
def QPos.leBool (a b : QPos) : Bool := decide (a.num * b.den ≤ b.num * a.den)
private theorem qpos_le_resp_left {a1 a2 b : QPos} (h : QPos.equiv a1 a2) : (a1.num * b.den ≤ b.num * a1.den) ↔ (a2.num * b.den ≤ b.num * a2.den) := by
  unfold QPos.equiv at h; constructor <;> intro hle
  · have h1 := Nat.mul_le_mul_right a2.den hle
    have hL : (a1.num * b.den) * a2.den = (a2.num * b.den) * a1.den := by
      calc (a1.num * b.den) * a2.den = (a1.num * a2.den) * b.den := by rw [Nat.mul_right_comm]
        _ = (a2.num * a1.den) * b.den := by rw [h]
        _ = (a2.num * b.den) * a1.den := by rw [Nat.mul_right_comm]
    rw [hL, Nat.mul_right_comm b.num a1.den a2.den] at h1; exact Nat.le_of_mul_le_mul_right h1 a1.hden
  · have h1 := Nat.mul_le_mul_right a1.den hle
    have hL : (a2.num * b.den) * a1.den = (a1.num * b.den) * a2.den := by
      calc (a2.num * b.den) * a1.den = (a2.num * a1.den) * b.den := by rw [Nat.mul_right_comm]
        _ = (a1.num * a2.den) * b.den := by rw [h]
        _ = (a1.num * b.den) * a2.den := by rw [Nat.mul_right_comm]
    rw [hL, Nat.mul_right_comm b.num a2.den a1.den] at h1; exact Nat.le_of_mul_le_mul_right h1 a2.hden
private theorem qpos_le_resp_right {a b1 b2 : QPos} (h : QPos.equiv b1 b2) : (a.num * b1.den ≤ b1.num * a.den) ↔ (a.num * b2.den ≤ b2.num * a.den) := by
  unfold QPos.equiv at h; constructor <;> intro hle
  · have h1 := Nat.mul_le_mul_right b2.den hle
    have hR : (b1.num * a.den) * b2.den = (b2.num * a.den) * b1.den := by
      calc (b1.num * a.den) * b2.den = (b1.num * b2.den) * a.den := by rw [Nat.mul_right_comm]
        _ = (b2.num * b1.den) * a.den := by rw [h]
        _ = (b2.num * a.den) * b1.den := by rw [Nat.mul_right_comm]
    rw [Nat.mul_right_comm a.num b1.den b2.den, hR] at h1; exact Nat.le_of_mul_le_mul_right h1 b1.hden
  · have h1 := Nat.mul_le_mul_right b1.den hle
    have hR : (b2.num * a.den) * b1.den = (b1.num * a.den) * b2.den := by
      calc (b2.num * a.den) * b1.den = (b2.num * b1.den) * a.den := by rw [Nat.mul_right_comm]
        _ = (b1.num * b2.den) * a.den := by rw [h]
        _ = (b1.num * a.den) * b2.den := by rw [Nat.mul_right_comm]
    rw [Nat.mul_right_comm a.num b2.den b1.den, hR] at h1; exact Nat.le_of_mul_le_mul_right h1 b2.hden
def PosRat.leBool (x y : PosRat) : Bool := Quotient.lift₂ QPos.leBool (fun _ _ _ _ ha hb => by unfold QPos.leBool; exact decide_eq_decide.mpr ((qpos_le_resp_left ha).trans (qpos_le_resp_right hb))) x y
def PosRat.le (x y : PosRat) : Prop := PosRat.leBool x y = true
def PosRat.lt (x y : PosRat) : Prop := PosRat.leBool y x = false
instance : LE PosRat where le := PosRat.le
instance : LT PosRat where lt := PosRat.lt
instance (x y : PosRat) : Decidable (x ≤ y) := inferInstanceAs (Decidable (PosRat.leBool x y = true))
instance (x y : PosRat) : Decidable (x < y) := inferInstanceAs (Decidable (PosRat.leBool y x = false))
def PosRat.max (x y : PosRat) : PosRat := if x ≤ y then y else x
theorem PosRat.le_refl (x : PosRat) : x ≤ x := Quotient.inductionOn x fun _ => decide_eq_true (Nat.le_refl _)
theorem PosRat.le_antisymm {x y : PosRat} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := Quotient.inductionOn₂ x y (fun _ _ h1 h2 => Quotient.sound (Nat.le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2))) h1 h2
instance : DecidableEq PosRat := fun x y =>
  if h1 : x ≤ y then
    if h2 : y ≤ x then isTrue (PosRat.le_antisymm h1 h2) else isFalse (fun heq => h2 (heq ▸ PosRat.le_refl x))
  else isFalse (fun heq => h1 (heq ▸ PosRat.le_refl x))
theorem PosRat.le_trans {x y z : PosRat} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) h1 h2; have hab := of_decide_eq_true h1; have hbc := of_decide_eq_true h2; change decide (a.num * c.den ≤ c.num * a.den) = true; apply decide_eq_true; have hm1 := Nat.mul_le_mul_right c.den hab; have hm2 := Nat.mul_le_mul_right a.den hbc; rw [Nat.mul_right_comm a.num b.den c.den, Nat.mul_right_comm b.num a.den c.den] at hm1; rw [Nat.mul_right_comm c.num b.den a.den] at hm2; exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm1 hm2) b.hden
theorem PosRat.le_total (x y : PosRat) : x ≤ y ∨ y ≤ x := Quotient.inductionOn₂ x y fun a b => (Nat.le_total (a.num * b.den) (b.num * a.den)).elim (fun h => Or.inl (decide_eq_true h)) (fun h => Or.inr (decide_eq_true h))
theorem PosRat.lt_iff_not_le {x y : PosRat} : x < y ↔ ¬ (y ≤ x) := by change (PosRat.leBool y x = false) ↔ ¬ (PosRat.leBool y x = true); cases PosRat.leBool y x <;> simp
theorem PosRat.le_of_lt {x y : PosRat} (h : x < y) : x ≤ y := (PosRat.le_total x y).elim id (fun hyx => False.elim (PosRat.lt_iff_not_le.mp h hyx))
theorem PosRat.lt_irrefl (x : PosRat) : ¬ (x < x) := fun h => PosRat.lt_iff_not_le.mp h (PosRat.le_refl x)
theorem PosRat.lt_trans {x y z : PosRat} (h1 : x < y) (h2 : y < z) : x < z := PosRat.lt_iff_not_le.mpr fun hzx => PosRat.lt_iff_not_le.mp h1 (PosRat.le_trans (PosRat.le_of_lt h2) hzx)
theorem PosRat.lt_of_lt_of_le {x y z : PosRat} (h1 : x < y) (h2 : y ≤ z) : x < z := PosRat.lt_iff_not_le.mpr fun hzx => PosRat.lt_iff_not_le.mp h1 (PosRat.le_trans h2 hzx)
theorem PosRat.lt_of_le_of_lt {x y z : PosRat} (h1 : x ≤ y) (h2 : y < z) : x < z := PosRat.lt_iff_not_le.mpr fun hzx => PosRat.lt_iff_not_le.mp h2 (PosRat.le_trans hzx h1)
theorem PosRat.lt_trich (x y : PosRat) : x < y ∨ x = y ∨ y < x := by
  rcases Decidable.em (x ≤ y) with hxy | hxy
  · rcases Decidable.em (y ≤ x) with hyx | hyx
    { exact Or.inr (Or.inl (PosRat.le_antisymm hxy hyx)) }; { exact Or.inl (PosRat.lt_iff_not_le.mpr hyx) }
  · exact Or.inr (Or.inr (PosRat.lt_iff_not_le.mpr hxy))
theorem PosRat.left_le_max (x y : PosRat) : x ≤ PosRat.max x y := by unfold PosRat.max; rcases Decidable.em (x ≤ y) with h | h <;> simp [h, PosRat.le_refl]
theorem PosRat.right_le_max (x y : PosRat) : y ≤ PosRat.max x y := by
  unfold PosRat.max; rcases Decidable.em (x ≤ y) with h | h
  { simp [h, PosRat.le_refl] }; { simp [h]; exact PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h) }
theorem PosRat.max_lt_iff {x y z : PosRat} : PosRat.max x y < z ↔ x < z ∧ y < z := by
  unfold PosRat.max; rcases Decidable.em (x ≤ y) with h | h
  { simp only [h, ↓reduceIte]; exact ⟨fun hyz => ⟨PosRat.lt_of_le_of_lt h hyz, hyz⟩, fun h' => h'.2⟩ }; { simp only [h, ↓reduceIte]; have hyx := PosRat.le_of_lt (PosRat.lt_iff_not_le.mpr h); exact ⟨fun hxz => ⟨hxz, PosRat.lt_of_le_of_lt hyx hxz⟩, fun h' => h'.1⟩ }
theorem PosRat.lt_mid {x y : PosRat} (h : x < y) : x < PosRat.mid x y ∧ PosRat.mid x y < y := by
  refine Quotient.inductionOn₂ x y (fun a b h => ?_) h; have hnot : ¬ (b.num * a.den ≤ a.num * b.den) := fun hle => by have ht : decide (b.num * a.den ≤ a.num * b.den) = true := decide_eq_true hle; change decide (b.num * a.den ≤ a.num * b.den) = false at h; rw [ht] at h; cases h
  have hlt : a.num * b.den < b.num * a.den := Nat.lt_of_not_le hnot; constructor
  · change decide ((a.num * b.den + b.num * a.den) * a.den ≤ a.num * (2 * (a.den * b.den))) = false; apply decide_eq_false
    have hmul : a.num * (2 * (a.den * b.den)) = (2 * (a.num * b.den)) * a.den := by
      calc a.num * (2 * (a.den * b.den)) = 2 * (a.num * (a.den * b.den)) := Nat.mul_left_comm _ _ _
        _ = 2 * (a.num * (b.den * a.den)) := by rw [Nat.mul_comm a.den b.den]
        _ = 2 * ((a.num * b.den) * a.den) := by rw [Nat.mul_assoc]
        _ = (2 * (a.num * b.den)) * a.den := (Nat.mul_assoc _ _ _).symm
    rw [hmul]; intro hle; have h1 := Nat.le_of_mul_le_mul_right hle a.hden; omega
  · change decide (b.num * (2 * (a.den * b.den)) ≤ (a.num * b.den + b.num * a.den) * b.den) = false; apply decide_eq_false
    have hmul : b.num * (2 * (a.den * b.den)) = (2 * (b.num * a.den)) * b.den := by
      calc b.num * (2 * (a.den * b.den)) = 2 * (b.num * (a.den * b.den)) := Nat.mul_left_comm _ _ _
        _ = 2 * ((b.num * a.den) * b.den) := by rw [Nat.mul_assoc]
        _ = (2 * (b.num * a.den)) * b.den := (Nat.mul_assoc _ _ _).symm
    rw [hmul]; intro hle; have h1 := Nat.le_of_mul_le_mul_right hle b.hden; omega
theorem PosRat.addNat_zero (r : PosRat) : PosRat.addNat 0 r = r := Quotient.inductionOn r fun a => Quotient.sound (by change (a.num + 0 * a.den) * a.den = a.num * a.den; simp)
theorem PosRat.addNat_add (j k : Nat) (r : PosRat) : PosRat.addNat j (PosRat.addNat k r) = PosRat.addNat (j + k) r :=
  Quotient.inductionOn r fun a => Quotient.sound (by
    change (a.num + k * a.den + j * a.den) * a.den = (a.num + (j + k) * a.den) * a.den; have h : a.num + k * a.den + j * a.den = a.num + (j + k) * a.den := by rw [Nat.add_mul, Nat.add_assoc, Nat.add_comm (k * a.den) (j * a.den)]
    rw [h])
theorem PosRat.subOne_addNat_one (r : PosRat) : PosRat.subOne (PosRat.addNat 1 r) = r := by
  refine Quotient.inductionOn r fun a => Quotient.sound ?_; have hlt : a.den < a.num + 1 * a.den := by rw [Nat.one_mul]; exact Nat.lt_add_of_pos_left a.hnum
  change QPos.equiv (QPos.subOne (QPos.addNat 1 a)) a; unfold QPos.subOne QPos.addNat; simp only [hlt, ↓reduceDIte]; unfold QPos.equiv; dsimp only; rw [Nat.one_mul, Nat.add_sub_cancel]
theorem PosRat.addNat_one_subOne {x : PosRat} (h : PosRat.one < x) : PosRat.addNat 1 (PosRat.subOne x) = x := by
  refine Quotient.inductionOn x (fun a h => ?_) h; have hnot : ¬ (a.num * 1 ≤ 1 * a.den) := fun hle => by have ht := decide_eq_true hle; change decide (a.num * 1 ≤ 1 * a.den) = false at h; rw [ht] at h; cases h
  have hlt : a.den < a.num := (by omega); apply Quotient.sound; change QPos.equiv (QPos.addNat 1 (QPos.subOne a)) a; unfold QPos.subOne QPos.addNat; simp only [hlt, ↓reduceDIte]; unfold QPos.equiv; dsimp only; rw [Nat.one_mul, Nat.sub_add_cancel (Nat.le_of_lt hlt)]
theorem PosRat.one_lt_addNat_one (r : PosRat) : PosRat.one < PosRat.addNat 1 r := Quotient.inductionOn r fun a => by change decide ((a.num + 1 * a.den) * 1 ≤ 1 * a.den) = false; apply decide_eq_false; have := a.hnum; omega
theorem PosRat.le_addNat (k : Nat) (x : PosRat) : x ≤ PosRat.addNat k x := Quotient.inductionOn x fun a => by change decide (a.num * a.den ≤ (a.num + k * a.den) * a.den) = true; apply decide_eq_true; rw [Nat.add_mul]; exact Nat.le_add_right _ _
theorem PosRat.addNat_le_addNat (k : Nat) {x y : PosRat} : PosRat.addNat k x ≤ PosRat.addNat k y ↔ x ≤ y := by
  refine Quotient.inductionOn₂ x y fun a b => ?_; change decide ((a.num + k * a.den) * b.den ≤ (b.num + k * b.den) * a.den) = true ↔ decide (a.num * b.den ≤ b.num * a.den) = true; simp only [decide_eq_true_eq, Nat.add_mul]; have h1 : k * a.den * b.den = k * b.den * a.den := by rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm a.den b.den]
  rw [h1]; exact Nat.add_le_add_iff_right
theorem PosRat.addNat_lt_addNat (k : Nat) {x y : PosRat} : PosRat.addNat k x < PosRat.addNat k y ↔ x < y := by rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]
theorem PosRat.addNat_one_inj {x y : PosRat} (h : PosRat.addNat 1 x = PosRat.addNat 1 y) : x = y := by have h1 := congrArg PosRat.subOne h; rwa [PosRat.subOne_addNat_one, PosRat.subOne_addNat_one] at h1
theorem PosRat.subOne_le_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) : PosRat.subOne x ≤ PosRat.subOne y ↔ x ≤ y := by rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne hx, PosRat.addNat_one_subOne hy]
theorem PosRat.half_double (x : PosRat) : PosRat.half (PosRat.double x) = x := Quotient.inductionOn x fun a => Quotient.sound (by change (2 * a.num) * a.den = a.num * (2 * a.den); rw [Nat.mul_assoc, Nat.mul_left_comm])
theorem PosRat.double_half (x : PosRat) : PosRat.double (PosRat.half x) = x := Quotient.inductionOn x fun a => Quotient.sound (by change (2 * a.num) * a.den = a.num * (2 * a.den); rw [Nat.mul_assoc, Nat.mul_left_comm])
theorem PosRat.double_le_double {x y : PosRat} : PosRat.double x ≤ PosRat.double y ↔ x ≤ y := by refine Quotient.inductionOn₂ x y fun a b => ?_; change decide ((2 * a.num) * b.den ≤ (2 * b.num) * a.den) = true ↔ decide (a.num * b.den ≤ b.num * a.den) = true; simp only [decide_eq_true_eq, Nat.mul_assoc]; exact ⟨fun h => Nat.le_of_mul_le_mul_left h (by decide), Nat.mul_le_mul_left 2⟩
theorem PosRat.double_lt_double {x y : PosRat} : PosRat.double x < PosRat.double y ↔ x < y := by rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.double_le_double]
theorem PosRat.half_le_half {x y : PosRat} : PosRat.half x ≤ PosRat.half y ↔ x ≤ y := by rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_half]
theorem PosRat.half_two : PosRat.half PosRat.two = PosRat.one := Quotient.sound (by change _ = _; decide)
theorem PosRat.half_one : PosRat.half PosRat.one = PosRat.halfOne := Quotient.sound (by change _ = _; decide)
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := Quotient.sound (by change _ = _; decide)
theorem PosRat.double_halfOne : PosRat.double PosRat.halfOne = PosRat.one := Quotient.sound (by change _ = _; decide)
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := Quotient.sound (by change _ = _; decide)
theorem PosRat.subOne_two : PosRat.subOne PosRat.two = PosRat.one := Quotient.sound (by change _ = _; decide)
theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by change decide (2 * 1 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_lt_one : PosRat.halfOne < PosRat.one := by change decide (1 * 2 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_le_one : PosRat.halfOne ≤ PosRat.one := PosRat.le_of_lt PosRat.halfOne_lt_one
theorem PosRat.halfOne_lt_threeQuarters : PosRat.halfOne < PosRat.threeQuarters := by change decide (3 * 2 ≤ 1 * 4) = false; decide
theorem PosRat.half_le_one_iff {x : PosRat} : PosRat.half x ≤ PosRat.one ↔ x ≤ PosRat.two := by rw [← PosRat.half_two, PosRat.half_le_half]
theorem PosRat.double_le_two_iff {x : PosRat} : PosRat.double x ≤ PosRat.two ↔ x ≤ PosRat.one := by rw [← PosRat.double_one, PosRat.double_le_double]
theorem PosRat.two_lt_addNat_one_of_one_lt {x : PosRat} (h : PosRat.one < x) : PosRat.two < PosRat.addNat 1 x := by rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr h
theorem PosRat.one_lt_double_of_halfOne_lt {t : PosRat} (h : PosRat.halfOne < t) : PosRat.one < PosRat.double t := by rw [← PosRat.double_halfOne]; exact PosRat.double_lt_double.mpr h
theorem PosRat.subOne_lt_half_of_lt_two {t : PosRat} (h1 : PosRat.one < t) (h2 : t < PosRat.two) : PosRat.subOne t < PosRat.half t := by
  refine Quotient.inductionOn t (fun a h1 h2 => ?_) h1 h2; have hn1 : ¬ (a.num * 1 ≤ 1 * a.den) := fun hle => by have ht := decide_eq_true hle; change decide (a.num * 1 ≤ 1 * a.den) = false at h1; rw [ht] at h1; cases h1
  have hn2 : ¬ (2 * a.den ≤ a.num * 1) := fun hle => by have ht := decide_eq_true hle; change decide (2 * a.den ≤ a.num * 1) = false at h2; rw [ht] at h2; cases h2
  have hlt1 : a.den < a.num := (by omega); have hlt2 : a.num < 2 * a.den := by omega
  change decide (a.num * (QPos.subOne a).den ≤ (QPos.subOne a).num * (2 * a.den)) = false; unfold QPos.subOne; simp only [hlt1, ↓reduceDIte]; apply decide_eq_false; intro hle; have hmul : (a.num - a.den) * (2 * a.den) = (2 * (a.num - a.den)) * a.den := by rw [← Nat.mul_assoc, Nat.mul_comm (a.num - a.den) 2]
  rw [hmul] at hle; have hle' := Nat.le_of_mul_le_mul_right hle a.hden; omega
def oneMinusInvPow2 (n : Nat) (hn : 1 ≤ n) : PosRat :=
  PosRat.mkQ (Nat.pow 2 n - 1) (Nat.pow 2 n)
    (by cases n with | zero => omega | succ k => have hp : 1 ≤ Nat.pow 2 k := Nat.one_le_pow k 2 (by decide); have hpow : Nat.pow 2 (k + 1) = Nat.pow 2 k * 2 := Nat.pow_succ 2 k; omega)
    (Nat.pow_pos (by decide))
theorem oneMinusInvPow2_one : oneMinusInvPow2 1 (by decide) = PosRat.halfOne := Quotient.sound (by change _ = _; decide)
theorem oneMinusInvPow2_lt_one (n : Nat) (hn : 1 ≤ n) : oneMinusInvPow2 n hn < PosRat.one := by change decide (1 * Nat.pow 2 n ≤ (Nat.pow 2 n - 1) * 1) = false; apply decide_eq_false; have hp : 1 ≤ Nat.pow 2 n := Nat.one_le_pow n 2 (by decide); omega
theorem double_oneMinusInvPow2_succ (n : Nat) (hn : 1 ≤ n) : PosRat.double (oneMinusInvPow2 (n + 1) (by omega)) = PosRat.addNat 1 (oneMinusInvPow2 n hn) := by apply Quotient.sound; change (2 * (Nat.pow 2 (n + 1) - 1)) * Nat.pow 2 n = (Nat.pow 2 n - 1 + 1 * Nat.pow 2 n) * Nat.pow 2 (n + 1); have hp : 1 ≤ Nat.pow 2 n := Nat.one_le_pow n 2 (by decide); have hpow : Nat.pow 2 (n + 1) = Nat.pow 2 n * 2 := Nat.pow_succ 2 n; rw [hpow, Nat.mul_comm (Nat.pow 2 n) 2, ← Nat.mul_assoc]; exact congrArg (· * Nat.pow 2 n) (by omega)
structure PosHomeo where
  fwd     : PosRat → PosRat
  bwd     : PosRat → PosRat
  bwd_fwd : ∀ x, bwd (fwd x) = x
  fwd_bwd : ∀ x, fwd (bwd x) = x
  mono    : ∀ {x y}, x ≤ y → fwd x ≤ fwd y
theorem PosHomeo.bwd_mono (f : PosHomeo) {x y : PosRat} (h : x ≤ y) : f.bwd x ≤ f.bwd y := by
  rcases PosRat.le_total (f.bwd x) (f.bwd y) with hle | hge
  { exact hle }; { have h1 := f.mono hge; rw [f.fwd_bwd, f.fwd_bwd] at h1; rw [PosRat.le_antisymm h h1]; exact PosRat.le_refl _ }
theorem PosHomeo.fwd_le_iff (f : PosHomeo) {x y : PosRat} : f.fwd x ≤ f.fwd y ↔ x ≤ y := ⟨fun h => by have := f.bwd_mono h; rwa [f.bwd_fwd, f.bwd_fwd] at this, f.mono⟩
theorem PosHomeo.fwd_lt_iff (f : PosHomeo) {x y : PosRat} : f.fwd x < f.fwd y ↔ x < y := by rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, f.fwd_le_iff]
theorem PosHomeo.strictMono (f : PosHomeo) {x y : PosRat} (h : x < y) : f.fwd x < f.fwd y := f.fwd_lt_iff.mpr h
theorem PosHomeo.bwd_strictMono (f : PosHomeo) {x y : PosRat} (h : x < y) : f.bwd x < f.bwd y := by rw [← f.fwd_lt_iff, f.fwd_bwd, f.fwd_bwd]; exact h
def PosHomeo.id : PosHomeo where
  fwd x := x; bwd x := x; bwd_fwd _ := rfl; fwd_bwd _ := rfl; mono h := h
def PosHomeo.inv (f : PosHomeo) : PosHomeo where
  fwd := f.bwd; bwd := f.fwd; bwd_fwd := f.fwd_bwd; fwd_bwd := f.bwd_fwd; mono := f.bwd_mono
def PosHomeo.comp (u v : PosHomeo) : PosHomeo where
  fwd x := v.fwd (u.fwd x); bwd x := u.bwd (v.bwd x)
  bwd_fwd x := by rw [v.bwd_fwd, u.bwd_fwd]
  fwd_bwd x := by rw [u.fwd_bwd, v.fwd_bwd]
  mono h := v.mono (u.mono h)
def genx : PosHomeo where
  fwd t := if t ≤ PosRat.one then PosRat.double t else PosRat.addNat 1 t
  bwd t := if t ≤ PosRat.two then PosRat.half t else PosRat.subOne t
  bwd_fwd t := by
    rcases Decidable.em (t ≤ PosRat.one) with h | h
    { simp only [h, ↓reduceIte, PosRat.double_le_two_iff.mpr h, PosRat.half_double] }; { have h1 := PosRat.lt_iff_not_le.mpr h; have hnot := PosRat.lt_iff_not_le.mp (PosRat.two_lt_addNat_one_of_one_lt h1); simp only [h, hnot, ↓reduceIte, PosRat.subOne_addNat_one] }
  fwd_bwd t := by
    rcases Decidable.em (t ≤ PosRat.two) with h | h
    · simp only [h, ↓reduceIte, PosRat.half_le_one_iff.mpr h, PosRat.double_half]
    · have h2 := PosRat.lt_iff_not_le.mpr h; have h1 := PosRat.lt_trans PosRat.one_lt_two h2; have hgt1 : PosRat.one < PosRat.subOne t := by rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_one, PosRat.addNat_one_subOne h1]; exact h2
      simp only [h, PosRat.lt_iff_not_le.mp hgt1, ↓reduceIte, PosRat.addNat_one_subOne h1]
  mono {a b} hab := by
    rcases Decidable.em (a ≤ PosRat.one) with ha | ha
    · rcases Decidable.em (b ≤ PosRat.one) with hb | hb
      { simp only [ha, hb, ↓reduceIte]; exact PosRat.double_le_double.mpr hab }; { simp only [ha, hb, ↓reduceIte]; exact PosRat.le_trans (PosRat.double_le_two_iff.mpr ha) (PosRat.le_of_lt (PosRat.two_lt_addNat_one_of_one_lt (PosRat.lt_iff_not_le.mpr hb))) }
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h); simp only [ha, hb, ↓reduceIte]; exact (PosRat.addNat_le_addNat 1).mpr hab
def genX : PosHomeo := genx.inv
def iterateHomeo (w : PosHomeo) : Nat → PosHomeo | 0 => PosHomeo.id | k + 1 => PosHomeo.comp (iterateHomeo w k) w
def liftHomeo (w : PosHomeo) : PosHomeo where
  fwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.fwd (PosRat.subOne t))
  bwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.bwd (PosRat.subOne t))
  bwd_fwd t := by
    rcases Decidable.em (t ≤ PosRat.one) with h | h
    { simp [h] }; { have h1 := PosRat.lt_iff_not_le.mpr h; have hnot := PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one (w.fwd (PosRat.subOne t))); simp only [h, hnot, ↓reduceIte, PosRat.subOne_addNat_one, w.bwd_fwd, PosRat.addNat_one_subOne h1] }
  fwd_bwd t := by
    rcases Decidable.em (t ≤ PosRat.one) with h | h
    { simp [h] }; { have h1 := PosRat.lt_iff_not_le.mpr h; have hnot := PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one (w.bwd (PosRat.subOne t))); simp only [h, hnot, ↓reduceIte, PosRat.subOne_addNat_one, w.fwd_bwd, PosRat.addNat_one_subOne h1] }
  mono {a b} hab := by
    rcases Decidable.em (a ≤ PosRat.one) with ha | ha
    · rcases Decidable.em (b ≤ PosRat.one) with hb | hb
      { simp [ha, hb, hab] }; { simp only [ha, hb, ↓reduceIte]; exact PosRat.le_trans ha (PosRat.le_of_lt (PosRat.one_lt_addNat_one _)) }
    · have hb : ¬ (b ≤ PosRat.one) := fun h => ha (PosRat.le_trans hab h); simp only [ha, hb, ↓reduceIte]; exact (PosRat.addNat_le_addNat 1).mpr (w.mono ((PosRat.subOne_le_subOne (PosRat.lt_iff_not_le.mpr ha) (PosRat.lt_iff_not_le.mpr hb)).mpr hab))
def dupLamFan (wb w : PosHomeo) : PosHomeo := PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))
def betaFreeBridge (w : PosHomeo) : PosHomeo := PosHomeo.comp (liftHomeo w) genX
def nativeBetaBridge (w : PosHomeo) : PosHomeo := if w.fwd PosRat.one ≤ PosRat.one then PosHomeo.comp genX w else betaFreeBridge w
def nbBridgeOf : Nat → PosHomeo → PosHomeo := fun _ => nativeBetaBridge
def genKII : PosHomeo := PosHomeo.comp (PosHomeo.comp (iterateHomeo genx 2) (liftHomeo genX)) genX
def PointwiseEq (u v : PosHomeo) : Prop := ∀ t : PosRat, u.fwd t = v.fwd t
theorem homeoEq_refl (u : PosHomeo) : PointwiseEq u u := fun _ => rfl
theorem homeoEq_symm {u v : PosHomeo} (h : PointwiseEq u v) : PointwiseEq v u := fun t => (h t).symm
theorem homeoEq_inv {u v : PosHomeo} (heq : PointwiseEq u v) : PointwiseEq u.inv v.inv := by
  intro t; change u.bwd t = v.bwd t; have h : u.fwd (u.bwd t) = u.fwd (v.bwd t) := by rw [u.fwd_bwd, heq (v.bwd t), v.fwd_bwd]
  have h2 := congrArg u.bwd h; rwa [u.bwd_fwd, u.bwd_fwd] at h2
theorem genx_eval_le_one {t : PosRat} (ht : t ≤ PosRat.one) : genx.fwd t = PosRat.double t := by change (if t ≤ PosRat.one then _ else _) = _; simp [ht]
theorem genx_eval_ge_one {t : PosRat} (ht : PosRat.one ≤ t) : genx.fwd t = PosRat.addNat 1 t := by
  rcases Decidable.em (t ≤ PosRat.one) with h1 | h1
  { have heq := PosRat.le_antisymm h1 ht; subst heq; rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, PosRat.addNat_one_one] }; { change (if t ≤ PosRat.one then _ else _) = _; simp [h1] }
theorem genX_eval_le_two {t : PosRat} (ht : t ≤ PosRat.two) : genX.fwd t = PosRat.half t := by change (if t ≤ PosRat.two then _ else _) = _; simp [ht]
theorem genX_eval_ge_two {t : PosRat} (ht : PosRat.two ≤ t) : genX.fwd t = PosRat.subOne t := by
  rcases Decidable.em (t ≤ PosRat.two) with h2 | h2
  { have heq := PosRat.le_antisymm h2 ht; subst heq; rw [genX_eval_le_two (PosRat.le_refl _), PosRat.half_two, PosRat.subOne_two] }; { change (if t ≤ PosRat.two then _ else _) = _; simp [h2] }
theorem genX_eval_addNat_one {u : PosRat} (hu : PosRat.one ≤ u) : genX.fwd (PosRat.addNat 1 u) = u := by rw [genX_eval_ge_two (by rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr hu), PosRat.subOne_addNat_one]
theorem genX_eval_one : genX.fwd PosRat.one = PosRat.halfOne := by rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]
theorem genX_genx (t : PosRat) : genX.fwd (genx.fwd t) = t := genx.bwd_fwd t
theorem liftHomeo_eval_le_one (w : PosHomeo) {t : PosRat} (ht : t ≤ PosRat.one) : (liftHomeo w).fwd t = t := by change (if t ≤ PosRat.one then _ else _) = _; simp [ht]
theorem liftHomeo_eval_gt_one (w : PosHomeo) {t : PosRat} (ht : PosRat.one < t) : (liftHomeo w).fwd t = PosRat.addNat 1 (w.fwd (PosRat.subOne t)) := by change (if t ≤ PosRat.one then _ else _) = _; simp [PosRat.lt_iff_not_le.mp ht]
theorem liftHomeo_eval_addNat_one (w : PosHomeo) (u : PosRat) : (liftHomeo w).fwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.fwd u) := by rw [liftHomeo_eval_gt_one w (PosRat.one_lt_addNat_one u), PosRat.subOne_addNat_one]
theorem liftHomeo_bwd_addNat_one (w : PosHomeo) (u : PosRat) : (liftHomeo w).bwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.bwd u) := by change (if PosRat.addNat 1 u ≤ PosRat.one then _ else _) = _; rw [if_neg (PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one u)), PosRat.subOne_addNat_one]
theorem iterateHomeo_genx_addNat (k a : Nat) {t : PosRat} (ht : PosRat.one ≤ t) : (iterateHomeo genx k).fwd (PosRat.addNat a t) = PosRat.addNat (a + k) t := by
  induction k with | zero => simp [iterateHomeo, PosHomeo.id] | succ m ih => change genx.fwd ((iterateHomeo genx m).fwd (PosRat.addNat a t)) = _; rw [ih, genx_eval_ge_one (PosRat.le_trans ht (PosRat.le_addNat (a + m) t)), PosRat.addNat_add]; exact congrArg (fun n => PosRat.addNat n t) (by omega)
theorem iterateHomeo_genx_add (j k : Nat) (t : PosRat) : (iterateHomeo genx (j + k)).fwd t = (iterateHomeo genx k).fwd ((iterateHomeo genx j).fwd t) := by
  induction k with | zero => rfl | succ m ih => change genx.fwd ((iterateHomeo genx (j + m)).fwd t) = genx.fwd ((iterateHomeo genx m).fwd ((iterateHomeo genx j).fwd t)); rw [ih]
theorem iterateHomeo_genx_succ_genX (k : Nat) (t : PosRat) : genX.fwd ((iterateHomeo genx (k + 1)).fwd t) = (iterateHomeo genx k).fwd t := genX_genx _
theorem iterateHomeo_genx_one_ge_one (k : Nat) : PosRat.one ≤ (iterateHomeo genx k).fwd PosRat.one := by have h := iterateHomeo_genx_addNat k 0 (PosRat.le_refl PosRat.one); rw [PosRat.addNat_zero, Nat.zero_add] at h; rw [h]; exact PosRat.le_addNat k PosRat.one
theorem iterateHomeo_genx_one_ge_two (k : Nat) (hk : 1 ≤ k) : PosRat.two ≤ (iterateHomeo genx k).fwd PosRat.one := by obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩; have h := iterateHomeo_genx_addNat (m + 1) 0 (PosRat.le_refl PosRat.one); rw [PosRat.addNat_zero, Nat.zero_add] at h; rw [h, show m + 1 = m + 1 from rfl, ← PosRat.addNat_add m 1 PosRat.one, PosRat.addNat_one_one]; exact PosRat.le_addNat m PosRat.two
/-! ### Part 1.1: `FixesGeOne`, `RightmostLt`/`RightmostLe` Bi-Invariance, `H1Ok`,
                  Universal `NB` Bridge Laws, & Headline (d) `NB` vs `BF` Separation -/
def FixesGeOne (w : PosHomeo) : Prop := ∀ t : PosRat, PosRat.one ≤ t → w.fwd t = t
def RightmostLt (u v : PosHomeo) (r : PosRat) : Prop := (∀ t : PosRat, r ≤ t → u.fwd t = v.fwd t) ∧ ∃ a : PosRat, a < r ∧ ∀ t : PosRat, a < t → t < r → u.fwd t < v.fwd t
def RightmostLe (u v : PosHomeo) : Prop := PointwiseEq u v ∨ ∃ r : PosRat, RightmostLt u v r
def H1Ok (w : PosHomeo) : Prop := FixesGeOne w ∧ RightmostLe w PosHomeo.id
theorem rightmostLe_refl (u : PosHomeo) : RightmostLe u u := Or.inl (fun _ => rfl)
theorem rightmostLt_congr {u1 u2 v1 v2 : PosHomeo} {r : PosRat} (hu : PointwiseEq u1 u2) (hv : PointwiseEq v1 v2) (h : RightmostLt u1 v1 r) : RightmostLt u2 v2 r := ⟨fun t ht => by rw [← hu t, ← hv t]; exact h.1 t ht, let ⟨a, har, hlt⟩ := h.2; ⟨a, har, fun t h1 h2 => by rw [← hu t, ← hv t]; exact hlt t h1 h2⟩⟩
theorem rightmostLe_congr {u1 u2 v1 v2 : PosHomeo} (hu : PointwiseEq u1 u2) (hv : PointwiseEq v1 v2) (h : RightmostLe u1 v1) : RightmostLe u2 v2 := h.elim (fun heq => Or.inl fun t => by rw [← hu t, ← hv t]; exact heq t) (fun ⟨r, hr⟩ => Or.inr ⟨r, rightmostLt_congr hu hv hr⟩)
theorem rightmostLe_trans {u v w : PosHomeo} (h1 : RightmostLe u v) (h2 : RightmostLe v w) : RightmostLe u w := by
  rcases h1 with heq1 | ⟨r1, hge1, a1, ha1, hlt1⟩
  · exact rightmostLe_congr (homeoEq_symm heq1) (homeoEq_refl w) h2
  · rcases h2 with heq2 | ⟨r2, hge2, a2, ha2, hlt2⟩
    · exact rightmostLe_congr (homeoEq_refl u) heq2 (Or.inr ⟨r1, hge1, a1, ha1, hlt1⟩)
    · rcases PosRat.lt_trich r1 r2 with hr | rfl | hr
      · right; refine ⟨r2, fun t ht => (hge1 t (PosRat.le_trans (PosRat.le_of_lt hr) ht)).trans (hge2 t ht), PosRat.max r1 a2, PosRat.max_lt_iff.mpr ⟨hr, ha2⟩, fun t hlo hhi => ?_⟩
        rw [hge1 t (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max r1 a2) hlo))]; exact hlt2 t (PosRat.lt_of_le_of_lt (PosRat.right_le_max r1 a2) hlo) hhi
      · right; refine ⟨r1, fun t ht => (hge1 t ht).trans (hge2 t ht), PosRat.max a1 a2, PosRat.max_lt_iff.mpr ⟨ha1, ha2⟩, fun t hlo hhi => ?_⟩
        exact PosRat.lt_trans (hlt1 t (PosRat.lt_of_le_of_lt (PosRat.left_le_max a1 a2) hlo) hhi) (hlt2 t (PosRat.lt_of_le_of_lt (PosRat.right_le_max a1 a2) hlo) hhi)
      · right; refine ⟨r1, fun t ht => (hge1 t ht).trans (hge2 t (PosRat.le_trans (PosRat.le_of_lt hr) ht)), PosRat.max r2 a1, PosRat.max_lt_iff.mpr ⟨hr, ha1⟩, fun t hlo hhi => ?_⟩
        rw [← hge2 t (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max r2 a1) hlo))]; exact hlt1 t (PosRat.lt_of_le_of_lt (PosRat.right_le_max r2 a1) hlo) hhi
theorem rightmostLt_comp_left (g : PosHomeo) {u v : PosHomeo} {r : PosRat} (h : RightmostLt u v r) : RightmostLt (PosHomeo.comp g u) (PosHomeo.comp g v) (g.bwd r) := by
  rcases h with ⟨hge, a, har, hlt⟩
  refine ⟨fun t ht => ?_, g.bwd a, g.bwd_strictMono har, fun t h1 h2 => ?_⟩; { change u.fwd (g.fwd t) = v.fwd (g.fwd t); apply hge; have hm := g.mono ht; rwa [g.fwd_bwd] at hm }; { change u.fwd (g.fwd t) < v.fwd (g.fwd t); apply hlt; { have hm := g.strictMono h1; rwa [g.fwd_bwd] at hm }; { have hm := g.strictMono h2; rwa [g.fwd_bwd] at hm } }
theorem rightmostLt_comp_right (g : PosHomeo) {u v : PosHomeo} {r : PosRat} (h : RightmostLt u v r) : RightmostLt (PosHomeo.comp u g) (PosHomeo.comp v g) r := by
  rcases h with ⟨hge, a, har, hlt⟩
  exact ⟨fun t ht => congrArg g.fwd (hge t ht), a, har, fun t h1 h2 => g.strictMono (hlt t h1 h2)⟩
theorem rightmostLe_comp_left (g : PosHomeo) {u v : PosHomeo} (h : RightmostLe u v) : RightmostLe (PosHomeo.comp g u) (PosHomeo.comp g v) := h.elim (fun heq => Or.inl fun t => heq (g.fwd t)) (fun ⟨r, hr⟩ => Or.inr ⟨g.bwd r, rightmostLt_comp_left g hr⟩)
theorem rightmostLe_comp_right (g : PosHomeo) {u v : PosHomeo} (h : RightmostLe u v) : RightmostLe (PosHomeo.comp u g) (PosHomeo.comp v g) := h.elim (fun heq => Or.inl fun t => congrArg g.fwd (heq t)) (fun ⟨r, hr⟩ => Or.inr ⟨r, rightmostLt_comp_right g hr⟩)
theorem rightmostLe_comp {u1 u2 v1 v2 : PosHomeo} (hu : RightmostLe u1 u2) (hv : RightmostLe v1 v2) : RightmostLe (PosHomeo.comp u1 v1) (PosHomeo.comp u2 v2) := rightmostLe_trans (rightmostLe_comp_right v1 hu) (rightmostLe_comp_left u2 hv)
theorem not_rightmostLe_of_rightmostLt_rev {u v : PosHomeo} {r : PosRat} (hrev : RightmostLt v u r) : ¬ RightmostLe u v := by
  intro hle; rcases hrev with ⟨hge, a, har, hlt⟩
  rcases hle with heq | ⟨r', hge', a', ha'r', hlt'⟩
  · have hm := PosRat.lt_mid har; have h1 := hlt (PosRat.mid a r) hm.1 hm.2; rw [heq (PosRat.mid a r)] at h1; exact PosRat.lt_irrefl _ h1
  · rcases PosRat.lt_trich r r' with hrr' | rfl | hr'r
    · let lo := PosRat.max r a'; have hm := PosRat.lt_mid (PosRat.max_lt_iff.mpr ⟨hrr', ha'r'⟩); have h1 := hlt' (PosRat.mid lo r') (PosRat.lt_of_le_of_lt (PosRat.right_le_max r a') hm.1) hm.2; rw [hge (PosRat.mid lo r') (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max r a') hm.1))] at h1; exact PosRat.lt_irrefl _ h1
    · let lo := PosRat.max a a'; have hm := PosRat.lt_mid (PosRat.max_lt_iff.mpr ⟨har, ha'r'⟩); exact PosRat.lt_irrefl _ (PosRat.lt_trans (hlt (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.left_le_max a a') hm.1) hm.2) (hlt' (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.right_le_max a a') hm.1) hm.2))
    · let lo := PosRat.max r' a; have hm := PosRat.lt_mid (PosRat.max_lt_iff.mpr ⟨hr'r, har⟩); have h1 := hlt (PosRat.mid lo r) (PosRat.lt_of_le_of_lt (PosRat.right_le_max r' a) hm.1) hm.2; rw [hge' (PosRat.mid lo r) (PosRat.le_of_lt (PosRat.lt_of_le_of_lt (PosRat.left_le_max r' a) hm.1))] at h1; exact PosRat.lt_irrefl _ h1
theorem h1Ok_id : H1Ok PosHomeo.id := ⟨fun _ _ => rfl, Or.inl (fun _ => rfl)⟩
theorem h1Ok_of_pointwiseEq {u v : PosHomeo} (heq : PointwiseEq u v) (hu : H1Ok u) : H1Ok v := ⟨fun t ht => by rw [← heq t]; exact hu.1 t ht, rightmostLe_congr heq (homeoEq_refl _) hu.2⟩
def BridgeExactShift (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop := ∀ (k : Nat) (w : PosHomeo) (t : PosRat), PosRat.one ≤ t → (bridgeOf k w).bwd t = PosRat.addNat 1 (w.bwd t)
def BridgeSubOne (bridgeOf : Nat → PosHomeo → PosHomeo) : Prop := ∀ (k : Nat) (w : PosHomeo), (bridgeOf k w).fwd PosRat.one < PosRat.one
theorem betaFreeBridge_exactShift : BridgeExactShift (fun _ => betaFreeBridge) := by intro _ w t ht; change (liftHomeo w).bwd (genx.fwd t) = PosRat.addNat 1 (w.bwd t); rw [genx_eval_ge_one ht, liftHomeo_bwd_addNat_one]
theorem nativeBetaBridge_exactShift : BridgeExactShift nbBridgeOf := by
  intro k w t ht; dsimp only [nbBridgeOf]; unfold nativeBetaBridge; rcases Decidable.em (w.fwd PosRat.one ≤ PosRat.one) with hw | hw
  · rw [if_pos hw]; change genx.fwd (w.bwd t) = PosRat.addNat 1 (w.bwd t); have h1w : PosRat.one ≤ w.bwd t := by have hm := w.bwd_mono (PosRat.le_trans hw ht); rwa [w.bwd_fwd] at hm
    exact genx_eval_ge_one h1w
  · rw [if_neg hw]; exact betaFreeBridge_exactShift k w t ht
theorem betaFreeBridge_subOne : BridgeSubOne (fun _ => betaFreeBridge) := by intro _ w; change genX.fwd ((liftHomeo w).fwd PosRat.one) < PosRat.one; rw [liftHomeo_eval_le_one w (PosRat.le_refl _), genX_eval_one]; exact PosRat.halfOne_lt_one
theorem nativeBetaBridge_subOne : BridgeSubOne nbBridgeOf := by
  intro k w; dsimp only [nbBridgeOf]; unfold nativeBetaBridge; rcases Decidable.em (w.fwd PosRat.one ≤ PosRat.one) with hw | hw
  { rw [if_pos hw]; change w.fwd (genX.fwd PosRat.one) < PosRat.one; rw [genX_eval_one]; exact PosRat.lt_of_lt_of_le (w.strictMono PosRat.halfOne_lt_one) hw }; { rw [if_neg hw]; exact betaFreeBridge_subOne k w }
/-- **UNIVERSAL `NB` BRIDGE LAW 1**: For EVERY `w : PosHomeo` (BOTH `w(1) ≤ 1` and `1 < w(1)`!),
    `(nativeBetaBridge w).fwd t = (genX ; w).fwd t` for ALL `t ≥ 2`! -/
theorem theorem_nativeBetaBridge_eq_genX_comp_ge_two (w : PosHomeo) {t : PosRat} (ht : PosRat.two ≤ t) : (nativeBetaBridge w).fwd t = (PosHomeo.comp genX w).fwd t := by
  unfold nativeBetaBridge; rcases Decidable.em (w.fwd PosRat.one ≤ PosRat.one) with hw | hw
  · rw [if_pos hw]
  · rw [if_neg hw]; have h1w : PosRat.one < w.fwd PosRat.one := PosRat.lt_iff_not_le.mpr hw; have h1t : PosRat.one < t := PosRat.lt_of_lt_of_le PosRat.one_lt_two ht; have hsub1 : PosRat.one ≤ PosRat.subOne t := by rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_one, PosRat.addNat_one_subOne h1t]; exact ht
    have hwsub : PosRat.one ≤ w.fwd (PosRat.subOne t) := PosRat.le_trans (PosRat.le_of_lt h1w) (w.mono hsub1); change genX.fwd ((liftHomeo w).fwd t) = w.fwd (genX.fwd t); rw [liftHomeo_eval_gt_one w h1t, genX_eval_addNat_one hwsub, genX_eval_ge_two ht]
/-- **UNIVERSAL `NB` BRIDGE LAW 2**: For EVERY `w : PosHomeo` (BOTH `w(1) ≤ 1` and `1 < w(1)`!),
    `RightmostLe (nativeBetaBridge w) (PosHomeo.comp genX w)`!
    - When `w(1) ≤ 1`: exact pointwise equality `nativeBetaBridge w = genX ; w`.
    - When `1 < w(1)`: strict `RightmostLt` at breakpoint `r = 2`, since on `(1 + w.bwd 1, 2)`, `B(t) = w(t - 1) < w(t / 2) = (genX ; w)(t)` because `t - 1 < t / 2`! -/
theorem theorem_nativeBetaBridge_rightmostLe_genX_comp (w : PosHomeo) : RightmostLe (nativeBetaBridge w) (PosHomeo.comp genX w) := by
  unfold nativeBetaBridge; rcases Decidable.em (w.fwd PosRat.one ≤ PosRat.one) with hw | hw
  · rw [if_pos hw]; exact Or.inl (fun _ => rfl)
  · rw [if_neg hw]; right; refine ⟨PosRat.two, ?_, PosRat.addNat 1 (w.bwd PosRat.one), ?_, ?_⟩
    · intro t ht; have h := theorem_nativeBetaBridge_eq_genX_comp_ge_two w ht; unfold nativeBetaBridge at h; rwa [if_neg hw] at h
    · have h1w : PosRat.one < w.fwd PosRat.one := PosRat.lt_iff_not_le.mpr hw; have hbw : w.bwd PosRat.one < PosRat.one := by rw [← w.fwd_lt_iff, w.fwd_bwd]; exact h1w
      rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_lt_addNat 1).mpr hbw
    · intro t hlo hhi; have h1t : PosRat.one < t := PosRat.lt_trans (PosRat.one_lt_addNat_one _) hlo; have hsub_ge : w.bwd PosRat.one ≤ PosRat.subOne t := by rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne h1t]; exact PosRat.le_of_lt hlo
      have hwsub_ge1 : PosRat.one ≤ w.fwd (PosRat.subOne t) := (by have hm := w.mono hsub_ge; rwa [w.fwd_bwd] at hm); change genX.fwd ((liftHomeo w).fwd t) < w.fwd (genX.fwd t); rw [liftHomeo_eval_gt_one w h1t, genX_eval_addNat_one hwsub_ge1, genX_eval_le_two (PosRat.le_of_lt hhi)]; exact w.strictMono (PosRat.subOne_lt_half_of_lt_two h1t hhi)
/-- **UNIVERSAL `NB` BRIDGE CONJUGATION LAW**: For EVERY `w, W : PosHomeo`, if `H1Ok W`,
    then `H1Ok (B.inv ; W ; B)` where `B = nativeBetaBridge w`! -/
theorem theorem_conj_nativeBetaBridge_h1Ok (w W : PosHomeo) (hW : H1Ok W) : H1Ok (PosHomeo.comp (PosHomeo.comp (nativeBetaBridge w).inv W) (nativeBetaBridge w)) := by
  let B := nativeBetaBridge w; refine ⟨fun t ht => ?_, ?_⟩
  · change B.fwd (W.fwd (B.bwd t)) = t; have hgt : PosRat.one < B.bwd t := by have hsh : B.bwd t = PosRat.addNat 1 (w.bwd t) := nativeBetaBridge_exactShift 0 w t ht; rw [hsh]; exact PosRat.one_lt_addNat_one _
    rw [hW.1 (B.bwd t) (PosRat.le_of_lt hgt), B.fwd_bwd]
  · have h1 := rightmostLe_comp_right B (rightmostLe_comp_left B.inv hW.2); exact rightmostLe_congr (homeoEq_refl _) (fun t => by change B.fwd (B.bwd t) = t; exact B.fwd_bwd t) h1
/-- **HEADLINE (d): CONSTRUCTIVE `NB` vs `BF` BRIDGE SEPARATION WITNESS**:
    Pinpoints the EXACT mechanism separating `nativeBetaBridge` (`NB`) from `betaFreeBridge` (`BF`)
    on `w(1) ≤ 1`:
    1. On ANY `w` with `w(1) ≤ 1` and `RightmostLe w id`: `NB` chooses `genX ; w`, so `genx ; NB(w) = w ≤_rm id`!
    2. On `w = genX` (where `genX(1) = 1/2 ≤ 1`, occurring in `KXI = λx. K x I`):
       - `NB` produces `genx^2 ; NB(genX) = id` (`H1Ok` holds!), and `NB(genX)(2) = 1/2 = (genX ; genX)(2)`.
       - `BF` produces `genx^2 ; BF(genX) = genKII` with `id <_rm genKII` at `r = 1`, `¬ RightmostLe genKII id`,
         `¬ H1Ok genKII`, AND `(genX ; genX)(2) = 1/2 < 3/4 = BF(genX)(2)`, directly breaking `RightmostLe B (genX ; w)`! -/
theorem theorem_nb_vs_bf_bridge_separation : (∀ w : PosHomeo, w.fwd PosRat.one ≤ PosRat.one → RightmostLe w PosHomeo.id → PointwiseEq (PosHomeo.comp genx (nativeBetaBridge w)) w ∧ RightmostLe (PosHomeo.comp genx (nativeBetaBridge w)) PosHomeo.id) ∧ (genX.fwd PosRat.one ≤ PosRat.one ∧ PointwiseEq (PosHomeo.comp (iterateHomeo genx 2) (nativeBetaBridge genX)) PosHomeo.id ∧ H1Ok (PosHomeo.comp (iterateHomeo genx 2) (nativeBetaBridge genX)) ∧ (nativeBetaBridge genX).fwd PosRat.two = PosRat.halfOne) ∧
    (PointwiseEq (PosHomeo.comp (iterateHomeo genx 2) (betaFreeBridge genX)) genKII ∧ RightmostLt PosHomeo.id genKII PosRat.one ∧ ¬ RightmostLe genKII PosHomeo.id ∧ ¬ H1Ok genKII ∧ (PosHomeo.comp genX genX).fwd PosRat.two < (betaFreeBridge genX).fwd PosRat.two) := by
  have hnb : ∀ w : PosHomeo, w.fwd PosRat.one ≤ PosRat.one → RightmostLe w PosHomeo.id → PointwiseEq (PosHomeo.comp genx (nativeBetaBridge w)) w ∧ RightmostLe (PosHomeo.comp genx (nativeBetaBridge w)) PosHomeo.id := by
    intro w hw1 hrm; have heq : PointwiseEq (PosHomeo.comp genx (nativeBetaBridge w)) w := fun t => by unfold nativeBetaBridge; rw [if_pos hw1]; change w.fwd (genX.fwd (genx.fwd t)) = w.fwd t; rw [genX_genx]
    exact ⟨heq, rightmostLe_congr (homeoEq_symm heq) (homeoEq_refl _) hrm⟩
  have hgenX1 : genX.fwd PosRat.one ≤ PosRat.one := (by rw [genX_eval_one]; exact PosRat.halfOne_le_one); have hnb_genX : PointwiseEq (PosHomeo.comp (iterateHomeo genx 2) (nativeBetaBridge genX)) PosHomeo.id := fun t => by unfold nativeBetaBridge; rw [if_pos hgenX1]; change genX.fwd (genX.fwd (genx.fwd (genx.fwd t))) = t; rw [genX_genx, genX_genx]
  have hnb_two : (nativeBetaBridge genX).fwd PosRat.two = PosRat.halfOne := (by unfold nativeBetaBridge; rw [if_pos hgenX1]; change genX.fwd (genX.fwd PosRat.two) = PosRat.halfOne; rw [genX_eval_le_two (PosRat.le_refl _), PosRat.half_two, genX_eval_one]); have hkii_fix : FixesGeOne genKII := fun t ht => by change genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))) = t; rw [genx_eval_ge_one ht, genx_eval_ge_one (PosRat.le_of_lt (PosRat.one_lt_addNat_one t)), liftHomeo_eval_addNat_one, genX_eval_addNat_one ht, genX_eval_addNat_one ht]
  have hkii_gt : RightmostLt PosHomeo.id genKII PosRat.one := by
    refine ⟨fun t ht => (hkii_fix t ht).symm, PosRat.halfOne, PosRat.halfOne_lt_one, fun t hht ht1 => ?_⟩; change t < genX.fwd ((liftHomeo genX).fwd (genx.fwd (genx.fwd t))); have h1dt := PosRat.one_lt_double_of_halfOne_lt hht; have hdt2 := PosRat.double_le_two_iff.mpr (PosRat.le_of_lt ht1); rw [genx_eval_le_one (PosRat.le_of_lt ht1), genx_eval_ge_one (PosRat.le_of_lt h1dt), liftHomeo_eval_addNat_one, genX_eval_le_two hdt2, PosRat.half_double]
    have h1t2 : PosRat.addNat 1 t ≤ PosRat.two := (by rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr (PosRat.le_of_lt ht1)); rw [genX_eval_le_two h1t2, ← PosRat.double_lt_double, PosRat.double_half]; refine Quotient.inductionOn t (fun a ht1 => ?_) ht1; have hnot : ¬ (1 * a.den ≤ a.num * 1) := fun hle => by have ht := decide_eq_true hle; change decide (1 * a.den ≤ a.num * 1) = false at ht1; rw [ht] at ht1; cases ht1
    change decide ((a.num + 1 * a.den) * a.den ≤ (2 * a.num) * a.den) = false; apply decide_eq_false; intro hle; have := Nat.le_of_mul_le_mul_right hle a.hden; omega
  have hnotRM : ¬ RightmostLe genKII PosHomeo.id := not_rightmostLe_of_rightmostLt_rev hkii_gt
  have hbf_two : (PosHomeo.comp genX genX).fwd PosRat.two < (betaFreeBridge genX).fwd PosRat.two := by
    have hL : (PosHomeo.comp genX genX).fwd PosRat.two = PosRat.halfOne := by change genX.fwd (genX.fwd PosRat.two) = PosRat.halfOne; rw [genX_eval_le_two (PosRat.le_refl _), PosRat.half_two, genX_eval_one]
    have hR : (betaFreeBridge genX).fwd PosRat.two = PosRat.threeQuarters := (by change genX.fwd ((liftHomeo genX).fwd PosRat.two) = PosRat.threeQuarters; rw [← PosRat.addNat_one_one, liftHomeo_eval_addNat_one, genX_eval_one, genX_eval_le_two (by rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr PosRat.halfOne_le_one)]; exact Quotient.sound (by change _ = _; decide)); rw [hL, hR]; exact PosRat.halfOne_lt_threeQuarters
  exact ⟨hnb, ⟨hgenX1, hnb_genX, h1Ok_of_pointwiseEq (homeoEq_symm hnb_genX) h1Ok_id, hnb_two⟩, ⟨fun _ => rfl, hkii_gt, hnotRM, fun h => hnotRM h.2, hbf_two⟩⟩
theorem h1Ok_ne_genKII {w : PosHomeo} (hw : H1Ok w) : ¬ PointwiseEq w genKII := fun heq => theorem_nb_vs_bf_bridge_separation.2.2.2.2.1 (h1Ok_of_pointwiseEq heq hw).2
/-! ### Part 1.2: `FanStep`, `barrierPt`, `FanIntv`, `subIntvBetaMap`, `IntvMapGood`,
                  & Provenance-Paired `FanTok = ⟨fanIntv, eff⟩` -/
inductive FanStep : Type
  | dupLam   (w : PosHomeo) : FanStep
  | dupCommN (w : PosHomeo) : FanStep
  | dupCommP (w : PosHomeo) : FanStep
def dupLamCount : List FanStep → Nat | [] => 0 | .dupLam _ :: rest => dupLamCount rest + 1 | .dupCommN _ :: rest => dupLamCount rest | .dupCommP _ :: rest => dupLamCount rest
def barrierPt (fw : PosHomeo) (dl : Nat) : Option PosRat := if h : 1 ≤ dl then some (fw.fwd (oneMinusInvPow2 dl h)) else none
theorem barrierPt_lt_fanPt (fw : PosHomeo) (dl : Nat) {b : PosRat} (hb : barrierPt fw dl = some b) : b < fw.fwd PosRat.one := by
  unfold barrierPt at hb; rcases Decidable.em (1 ≤ dl) with h | h
  { rw [dif_pos h] at hb; cases hb; exact fw.strictMono (oneMinusInvPow2_lt_one dl h) }; { rw [dif_neg h] at hb; cases hb }
theorem barrierPt_dupCommN (fw w : PosHomeo) (dl : Nat) : barrierPt (PosHomeo.comp fw w.inv) dl = (barrierPt fw dl).map w.bwd := by unfold barrierPt; rcases Decidable.em (1 ≤ dl) with h | h <;> simp [h, PosHomeo.comp, PosHomeo.inv]
theorem barrierPt_dupCommP (fw w : PosHomeo) (dl : Nat) : barrierPt (PosHomeo.comp fw w) dl = (barrierPt fw dl).map w.fwd := by unfold barrierPt; rcases Decidable.em (1 ≤ dl) with h | h <;> simp [h, PosHomeo.comp]
theorem barrierPt_dupLam_zero (fw w : PosHomeo) : barrierPt (dupLamFan fw w) 1 = some PosRat.one := by unfold barrierPt; rw [dif_pos (by decide)]; apply congrArg some; change (liftHomeo (PosHomeo.comp fw w.inv)).fwd (genx.fwd (oneMinusInvPow2 1 (by decide))) = PosRat.one; rw [oneMinusInvPow2_one, genx_eval_le_one PosRat.halfOne_le_one, PosRat.double_halfOne, liftHomeo_eval_le_one _ (PosRat.le_refl _)]
theorem barrierPt_dupLam_succ (fw w : PosHomeo) (dl : Nat) (hdl : 1 ≤ dl) : barrierPt (dupLamFan fw w) (dl + 1) = some (PosRat.addNat 1 (w.bwd (fw.fwd (oneMinusInvPow2 dl hdl)))) := by unfold barrierPt; rw [dif_pos (Nat.le_succ_of_le hdl)]; apply congrArg some; change (liftHomeo (PosHomeo.comp fw w.inv)).fwd (genx.fwd (oneMinusInvPow2 (dl + 1) (Nat.le_succ_of_le hdl))) = _; rw [genx_eval_le_one (PosRat.le_of_lt (oneMinusInvPow2_lt_one (dl + 1) _)), double_oneMinusInvPow2_succ dl hdl, liftHomeo_eval_addNat_one]; rfl
structure FanIntv where
  lo : Option PosRat
  hi : PosRat
  deriving DecidableEq
def FanIntv.unit : FanIntv := ⟨none, PosRat.one⟩
def FanIntv.WF (I : FanIntv) : Prop := ∀ b : PosRat, I.lo = some b → b < I.hi
def mapIntv (w : PosHomeo) (I : FanIntv) : FanIntv := ⟨I.lo.map w.fwd, w.fwd I.hi⟩
def bwdIntv (w : PosHomeo) (I : FanIntv) : FanIntv := mapIntv w.inv I
def shiftUpIntv (I : FanIntv) : FanIntv := ⟨some (match I.lo with | none => PosRat.one | some b => PosRat.addNat 1 b), PosRat.addNat 1 I.hi⟩
def unshiftIntv (I : FanIntv) : FanIntv := ⟨match I.lo with | none => none | some b => if b ≤ PosRat.one then none else some (PosRat.subOne b), PosRat.subOne I.hi⟩
def IntvDisjoint (I J : FanIntv) : Prop := (∃ bJ : PosRat, J.lo = some bJ ∧ I.hi ≤ bJ) ∨ (∃ bI : PosRat, I.lo = some bI ∧ J.hi ≤ bI)
def IntvGeOne (I : FanIntv) : Prop := ∃ b : PosRat, I.lo = some b ∧ PosRat.one ≤ b
def IntvHiLeOne (I : FanIntv) : Prop := I.hi ≤ PosRat.one
def isHiLeOneBool (I : FanIntv) : Bool := PosRat.leBool I.hi PosRat.one
def isGeOneBool (I : FanIntv) : Bool := match I.lo with | none => false | some b => PosRat.leBool PosRat.one b
theorem isHiLeOneBool_iff (I : FanIntv) : isHiLeOneBool I = true ↔ IntvHiLeOne I := Iff.rfl
theorem isGeOneBool_iff (I : FanIntv) : isGeOneBool I = true ↔ IntvGeOne I := by unfold isGeOneBool IntvGeOne; cases I.lo with | none => simp | some b => exact ⟨fun hb => ⟨b, rfl, hb⟩, fun ⟨_, hb', h1⟩ => by cases hb'; exact h1⟩
theorem intv_hiLeOne_not_geOne {I : FanIntv} (hwf : I.WF) (hhi : IntvHiLeOne I) : ¬ IntvGeOne I := by rintro ⟨b, hlo, h1b⟩; exact PosRat.lt_irrefl PosRat.one (PosRat.lt_of_le_of_lt h1b (PosRat.lt_of_lt_of_le (hwf b hlo) hhi))
theorem intvDisjoint_symm {I J : FanIntv} (h : IntvDisjoint I J) : IntvDisjoint J I := h.elim Or.inr Or.inl
theorem intvDisjoint_irrefl {I : FanIntv} (hwf : I.WF) : ¬ IntvDisjoint I I := by rintro (⟨b, hlo, hle⟩ | ⟨b, hlo, hle⟩) <;> exact PosRat.lt_irrefl b (PosRat.lt_of_lt_of_le (hwf b hlo) hle)
theorem intvDisjoint_of_hiLeOne_geOne {I J : FanIntv} (hI : IntvHiLeOne I) (hJ : IntvGeOne J) : IntvDisjoint I J := by rcases hJ with ⟨b, hlo, h1b⟩; exact Or.inl ⟨b, hlo, PosRat.le_trans hI h1b⟩
theorem mapIntv_id (I : FanIntv) : mapIntv PosHomeo.id I = I := by cases I with | mk lo _ => cases lo <;> rfl
theorem mapIntv_comp (u v : PosHomeo) (I : FanIntv) : mapIntv (PosHomeo.comp u v) I = mapIntv v (mapIntv u I) := by cases I with | mk lo _ => cases lo <;> rfl
theorem mapIntv_bwdIntv (w : PosHomeo) (I : FanIntv) : mapIntv w (bwdIntv w I) = I := by cases I with | mk lo _ => cases lo <;> simp [mapIntv, bwdIntv, PosHomeo.inv, w.fwd_bwd]
theorem bwdIntv_mapIntv (w : PosHomeo) (I : FanIntv) : bwdIntv w (mapIntv w I) = I := by cases I with | mk lo _ => cases lo <;> simp [mapIntv, bwdIntv, PosHomeo.inv, w.bwd_fwd]
theorem mapIntv_inj (w : PosHomeo) {I J : FanIntv} (h : mapIntv w I = mapIntv w J) : I = J := by have := congrArg (bwdIntv w) h; rwa [bwdIntv_mapIntv, bwdIntv_mapIntv] at this
theorem mapIntv_wf (w : PosHomeo) {I : FanIntv} (hwf : I.WF) : (mapIntv w I).WF := by intro b' hlo; cases h : I.lo with | none => simp [mapIntv, h] at hlo | some b => simp [mapIntv, h] at hlo; subst hlo; exact w.strictMono (hwf b h)
theorem mapIntv_of_homeoEq {u v : PosHomeo} (heq : PointwiseEq u v) (I : FanIntv) : mapIntv u I = mapIntv v I := by cases I with | mk lo hi => cases lo with | none => simp [mapIntv, heq hi] | some b => simp [mapIntv, heq b, heq hi]
theorem mapIntv_disjoint_iff (w : PosHomeo) (I J : FanIntv) : IntvDisjoint (mapIntv w I) (mapIntv w J) ↔ IntvDisjoint I J := by
  constructor
  · rintro (⟨bJ', hlo, hle⟩ | ⟨bI', hlo, hle⟩)
    · cases hJ : J.lo with | none => simp [mapIntv, hJ] at hlo | some bJ => simp [mapIntv, hJ] at hlo; subst hlo; exact Or.inl ⟨bJ, hJ, w.fwd_le_iff.mp hle⟩
    · cases hI : I.lo with | none => simp [mapIntv, hI] at hlo | some bI => simp [mapIntv, hI] at hlo; subst hlo; exact Or.inr ⟨bI, hI, w.fwd_le_iff.mp hle⟩
  · rintro (⟨bJ, hlo, hle⟩ | ⟨bI, hlo, hle⟩); { exact Or.inl ⟨w.fwd bJ, by simp [mapIntv, hlo], w.mono hle⟩ }; { exact Or.inr ⟨w.fwd bI, by simp [mapIntv, hlo], w.mono hle⟩ }
theorem shiftUpIntv_wf {I : FanIntv} (hwf : I.WF) : (shiftUpIntv I).WF := by intro b hlo; unfold shiftUpIntv at hlo ⊢; dsimp only at hlo ⊢; cases h : I.lo with | none => rw [h] at hlo; cases hlo; exact PosRat.one_lt_addNat_one I.hi | some b0 => rw [h] at hlo; cases hlo; exact (PosRat.addNat_lt_addNat 1).mpr (hwf b0 h)
theorem shiftUpIntv_geOne (I : FanIntv) : IntvGeOne (shiftUpIntv I) := by unfold shiftUpIntv IntvGeOne; dsimp only; cases I.lo with | none => exact ⟨PosRat.one, rfl, PosRat.le_refl _⟩ | some b => exact ⟨PosRat.addNat 1 b, rfl, PosRat.le_of_lt (PosRat.one_lt_addNat_one b)⟩
theorem shiftUpIntv_inj {I J : FanIntv} (h : shiftUpIntv I = shiftUpIntv J) : I = J := by
  cases I with | mk loI hiI => cases J with | mk loJ hiJ =>
    unfold shiftUpIntv at h; dsimp only at h; have hhi := PosRat.addNat_one_inj (congrArg FanIntv.hi h); have hlo_eq := congrArg FanIntv.lo h; dsimp only at hlo_eq; cases loI with
    | none => cases loJ with | none => subst hhi; rfl | some bJ => injection hlo_eq with h1; dsimp only at h1; exact False.elim (PosRat.lt_irrefl PosRat.one (h1 ▸ PosRat.one_lt_addNat_one bJ))
    | some bI => cases loJ with
      | none => injection hlo_eq with h1; dsimp only at h1; exact False.elim (PosRat.lt_irrefl PosRat.one (h1.symm ▸ PosRat.one_lt_addNat_one bI))
      | some bJ => injection hlo_eq with h1; have hb := PosRat.addNat_one_inj h1; subst hhi; subst hb; rfl
theorem shiftUpIntv_disjoint_iff (I J : FanIntv) : IntvDisjoint (shiftUpIntv I) (shiftUpIntv J) ↔ IntvDisjoint I J := by
  constructor
  · rintro (⟨bJ', hlo, hle⟩ | ⟨bI', hlo, hle⟩)
    · unfold shiftUpIntv at hlo hle; dsimp only at hlo hle; cases hJ : J.lo with | none => rw [hJ] at hlo; cases hlo; exact False.elim (PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le (PosRat.one_lt_addNat_one I.hi) hle)) | some bJ => rw [hJ] at hlo; cases hlo; exact Or.inl ⟨bJ, hJ, (PosRat.addNat_le_addNat 1).mp hle⟩
    · unfold shiftUpIntv at hlo hle; dsimp only at hlo hle; cases hI : I.lo with | none => rw [hI] at hlo; cases hlo; exact False.elim (PosRat.lt_irrefl PosRat.one (PosRat.lt_of_lt_of_le (PosRat.one_lt_addNat_one J.hi) hle)) | some bI => rw [hI] at hlo; cases hlo; exact Or.inr ⟨bI, hI, (PosRat.addNat_le_addNat 1).mp hle⟩
  · rintro (⟨bJ, hlo, hle⟩ | ⟨bI, hlo, hle⟩); { exact Or.inl ⟨PosRat.addNat 1 bJ, by simp [shiftUpIntv, hlo], (PosRat.addNat_le_addNat 1).mpr hle⟩ }; { exact Or.inr ⟨PosRat.addNat 1 bI, by simp [shiftUpIntv, hlo], (PosRat.addNat_le_addNat 1).mpr hle⟩ }
theorem unshiftIntv_shiftUpIntv (I : FanIntv) : unshiftIntv (shiftUpIntv I) = I := by
  cases I with | mk lo hi =>
    unfold unshiftIntv shiftUpIntv; dsimp only; rw [PosRat.subOne_addNat_one]; cases lo with | none => simp [PosRat.le_refl] | some b => simp [PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one b), PosRat.subOne_addNat_one]
theorem shiftUpIntv_unshiftIntv {I : FanIntv} (hwf : I.WF) (hge : IntvGeOne I) : shiftUpIntv (unshiftIntv I) = I := by
  rcases hge with ⟨b, hlo, h1b⟩; have h1hi := PosRat.lt_of_le_of_lt h1b (hwf b hlo); cases I with | mk lo hi =>
    dsimp only at hlo h1hi; subst hlo; unfold shiftUpIntv unshiftIntv; dsimp only; rw [PosRat.addNat_one_subOne h1hi]; rcases Decidable.em (b ≤ PosRat.one) with hb1 | hb1
    { have heq := PosRat.le_antisymm hb1 h1b; subst heq; simp [PosRat.le_refl] }; { simp [hb1, PosRat.addNat_one_subOne (PosRat.lt_iff_not_le.mpr hb1)] }
theorem unshiftIntv_wf {I : FanIntv} (hwf : I.WF) (hge : IntvGeOne I) : (unshiftIntv I).WF := by
  rcases hge with ⟨b, hlo, h1b⟩; have h1hi := PosRat.lt_of_le_of_lt h1b (hwf b hlo); intro b' hlo'; unfold unshiftIntv at hlo' ⊢; dsimp only at hlo' ⊢; rw [hlo] at hlo'; dsimp only at hlo'
  rcases Decidable.em (b ≤ PosRat.one) with hb1 | hb1
  · rw [if_pos hb1] at hlo'; cases hlo'
  · rw [if_neg hb1] at hlo'; injection hlo' with heq; subst heq; rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne (PosRat.lt_iff_not_le.mpr hb1), PosRat.addNat_one_subOne h1hi]; exact hwf b hlo
theorem unshiftIntv_disjoint_iff {I J : FanIntv} (hIwf : I.WF) (hIge : IntvGeOne I) (hJwf : J.WF) (hJge : IntvGeOne J) : IntvDisjoint (unshiftIntv I) (unshiftIntv J) ↔ IntvDisjoint I J := by rw [← shiftUpIntv_disjoint_iff, shiftUpIntv_unshiftIntv hIwf hIge, shiftUpIntv_unshiftIntv hJwf hJge]
theorem fanIntv_dupLamFan_eq_shiftUp (fw w : PosHomeo) (dl : Nat) : (⟨barrierPt (dupLamFan fw w) (dl + 1), (dupLamFan fw w).fwd PosRat.one⟩ : FanIntv) = shiftUpIntv (bwdIntv w ⟨barrierPt fw dl, fw.fwd PosRat.one⟩) := by
  have hhi : (dupLamFan fw w).fwd PosRat.one = PosRat.addNat 1 (w.bwd (fw.fwd PosRat.one)) := (by change (liftHomeo (PosHomeo.comp fw w.inv)).fwd (genx.fwd PosRat.one) = _; rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, ← PosRat.addNat_one_one, liftHomeo_eval_addNat_one]; rfl); cases dl with
  | zero => have h0 : barrierPt fw 0 = none := by unfold barrierPt; simp
            rw [barrierPt_dupLam_zero, hhi, h0]; rfl
  | succ m => have hm1 : 1 ≤ m + 1 := by omega
              rw [barrierPt_dupLam_succ fw w (m + 1) hm1, hhi]; unfold barrierPt; rw [dif_pos hm1]; rfl
theorem fanIntv_dupCommP_eq_mapIntv (fw w : PosHomeo) (dl : Nat) : (⟨barrierPt (PosHomeo.comp fw w) dl, (PosHomeo.comp fw w).fwd PosRat.one⟩ : FanIntv) = mapIntv w ⟨barrierPt fw dl, fw.fwd PosRat.one⟩ := by rw [barrierPt_dupCommP]; rfl
theorem fanIntv_dupCommN_eq_bwdIntv (fw w : PosHomeo) (dl : Nat) : (⟨barrierPt (PosHomeo.comp fw w.inv) dl, (PosHomeo.comp fw w.inv).fwd PosRat.one⟩ : FanIntv) = bwdIntv w ⟨barrierPt fw dl, fw.fwd PosRat.one⟩ := by rw [barrierPt_dupCommN]; rfl
theorem theorem_both_bridges_exact_bwd_and_shift_laws (bridgeOf : Nat → PosHomeo → PosHomeo) (hBr : BridgeExactShift bridgeOf) (k : Nat) (w : PosHomeo) : let B := bridgeOf k w
    (∀ t : PosRat, PosRat.one ≤ t → B.bwd t = PosRat.addNat 1 (w.bwd t)) ∧
    (∀ t : PosRat, PosRat.one ≤ t → PosRat.one < B.bwd t) ∧
    (∀ I : FanIntv, I.WF → IntvGeOne I → bwdIntv B I = shiftUpIntv (bwdIntv w I)) := by
  intro B; have h1 := hBr k w; refine ⟨h1, fun t ht => by rw [h1 t ht]; exact PosRat.one_lt_addNat_one _, fun I hwf ⟨b, hlo, h1b⟩ => ?_⟩; cases I with | mk loI hiI =>
    dsimp only at hlo; subst hlo; have h1hi := PosRat.le_of_lt (PosRat.lt_of_le_of_lt h1b (hwf b rfl)); simp only [bwdIntv, mapIntv, shiftUpIntv, PosHomeo.inv, Option.map]; rw [h1 b h1b, h1 hiI h1hi]
def subIntvBetaMap (B w : PosHomeo) (I : FanIntv) : FanIntv := mapIntv B (shiftUpIntv (bwdIntv w I))
def conjBetaMap (p B w : PosHomeo) (I : FanIntv) : FanIntv := mapIntv p (subIntvBetaMap B w (bwdIntv p I))
theorem subIntvBetaMap_wf (B w : PosHomeo) {I : FanIntv} (hwf : I.WF) : (subIntvBetaMap B w I).WF := mapIntv_wf B (shiftUpIntv_wf (mapIntv_wf w.inv hwf))
theorem conjBetaMap_wf (p B w : PosHomeo) {I : FanIntv} (hwf : I.WF) : (conjBetaMap p B w I).WF := mapIntv_wf p (subIntvBetaMap_wf B w (mapIntv_wf p.inv hwf))
theorem conjBetaMap_congr_path {p1 p2 : PosHomeo} (hp : PointwiseEq p1 p2) (B w : PosHomeo) (I : FanIntv) : conjBetaMap p1 B w I = conjBetaMap p2 B w I := by unfold conjBetaMap bwdIntv; rw [mapIntv_of_homeoEq hp, mapIntv_of_homeoEq (homeoEq_inv hp)]
def SplitIntvLevels : Nat → FanIntv → Prop | 0, I => I.WF | k + 1, I => I.WF ∧ (IntvHiLeOne I ∨ (IntvGeOne I ∧ SplitIntvLevels k (unshiftIntv I)))
def liftIntvMap (F : FanIntv → FanIntv) (I : FanIntv) : FanIntv := if I.hi ≤ PosRat.one then I else shiftUpIntv (F (unshiftIntv I))
def liftIntvMapIter : Nat → (FanIntv → FanIntv) → FanIntv → FanIntv | 0, F, I => F I | k + 1, F, I => liftIntvMap (liftIntvMapIter k F) I
theorem liftIntvMap_of_hiLeOne (F : FanIntv → FanIntv) {I : FanIntv} (h : IntvHiLeOne I) : liftIntvMap F I = I := by unfold liftIntvMap; exact if_pos h
theorem liftIntvMap_of_geOne (F : FanIntv → FanIntv) {I : FanIntv} (hwf : I.WF) (hge : IntvGeOne I) : liftIntvMap F I = shiftUpIntv (F (unshiftIntv I)) := by rcases hge with ⟨b, hlo, h1b⟩; unfold liftIntvMap; rw [if_neg (PosRat.lt_iff_not_le.mp (PosRat.lt_of_le_of_lt h1b (hwf b hlo)))]
theorem liftIntvMap_shiftUpIntv (F : FanIntv → FanIntv) (I : FanIntv) : liftIntvMap F (shiftUpIntv I) = shiftUpIntv (F I) := by unfold liftIntvMap; have hnot : ¬ ((shiftUpIntv I).hi ≤ PosRat.one) := PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one I.hi); rw [if_neg hnot, unshiftIntv_shiftUpIntv]
theorem liftIntvMapIter_congr (d : Nat) {F1 F2 : FanIntv → FanIntv} (heq : ∀ I, F1 I = F2 I) (I : FanIntv) : liftIntvMapIter d F1 I = liftIntvMapIter d F2 I := by
  induction d generalizing I with | zero => exact heq I | succ k ih => unfold liftIntvMapIter liftIntvMap; split; rfl; exact congrArg shiftUpIntv (ih (unshiftIntv I))
structure IntvMapGood (P : FanIntv → Prop) (F : FanIntv → FanIntv) : Prop where
  wf   : ∀ I, P I → (F I).WF
  inj  : ∀ I J, P I → P J → F I = F J → I = J
  disj : ∀ I J, P I → P J → (IntvDisjoint (F I) (F J) ↔ IntvDisjoint I J)
theorem intvMapGood_conjBetaMap (p B w : PosHomeo) : IntvMapGood FanIntv.WF (conjBetaMap p B w) where
  wf I hI := conjBetaMap_wf p B w hI
  inj I J _ _ heq := by unfold conjBetaMap subIntvBetaMap bwdIntv at heq; exact mapIntv_inj p.inv (mapIntv_inj w.inv (shiftUpIntv_inj (mapIntv_inj B (mapIntv_inj p heq))))
  disj I J _ _ := by unfold conjBetaMap subIntvBetaMap bwdIntv; rw [mapIntv_disjoint_iff p, mapIntv_disjoint_iff B, shiftUpIntv_disjoint_iff, mapIntv_disjoint_iff w.inv, mapIntv_disjoint_iff p.inv]
theorem intvMapGood_liftIntvMap {k : Nat} {F : FanIntv → FanIntv} (hG : IntvMapGood (SplitIntvLevels k) F) : IntvMapGood (SplitIntvLevels (k + 1)) (liftIntvMap F) where
  wf I hI := by rcases hI.2 with h1 | ⟨hge, hspU⟩; rw [liftIntvMap_of_hiLeOne F h1]; exact hI.1; rw [liftIntvMap_of_geOne F hI.1 hge]; exact shiftUpIntv_wf (hG.wf _ hspU)
  inj I J hI hJ heq := by
    rcases hI.2 with hI1 | ⟨hIge, hIspU⟩ <;> rcases hJ.2 with hJ1 | ⟨hJge, hJspU⟩
    { rwa [liftIntvMap_of_hiLeOne F hI1, liftIntvMap_of_hiLeOne F hJ1] at heq }; { rw [liftIntvMap_of_hiLeOne F hI1, liftIntvMap_of_geOne F hJ.1 hJge] at heq; exact False.elim (intv_hiLeOne_not_geOne hI.1 hI1 (heq ▸ shiftUpIntv_geOne _)) }; { rw [liftIntvMap_of_geOne F hI.1 hIge, liftIntvMap_of_hiLeOne F hJ1] at heq; exact False.elim (intv_hiLeOne_not_geOne hJ.1 hJ1 (heq.symm ▸ shiftUpIntv_geOne _)) }
    · rw [liftIntvMap_of_geOne F hI.1 hIge, liftIntvMap_of_geOne F hJ.1 hJge] at heq; have hsh := congrArg shiftUpIntv (hG.inj _ _ hIspU hJspU (shiftUpIntv_inj heq)); rwa [shiftUpIntv_unshiftIntv hI.1 hIge, shiftUpIntv_unshiftIntv hJ.1 hJge] at hsh
  disj I J hI hJ := by
    rcases hI.2 with hI1 | ⟨hIge, hIspU⟩ <;> rcases hJ.2 with hJ1 | ⟨hJge, hJspU⟩
    { rw [liftIntvMap_of_hiLeOne F hI1, liftIntvMap_of_hiLeOne F hJ1] }; { rw [liftIntvMap_of_hiLeOne F hI1, liftIntvMap_of_geOne F hJ.1 hJge]; exact ⟨fun _ => intvDisjoint_of_hiLeOne_geOne hI1 hJge, fun _ => intvDisjoint_of_hiLeOne_geOne hI1 (shiftUpIntv_geOne _)⟩ }; { rw [liftIntvMap_of_geOne F hI.1 hIge, liftIntvMap_of_hiLeOne F hJ1]; exact ⟨fun _ => intvDisjoint_symm (intvDisjoint_of_hiLeOne_geOne hJ1 hIge), fun _ => intvDisjoint_symm (intvDisjoint_of_hiLeOne_geOne hJ1 (shiftUpIntv_geOne _))⟩ }
    · rw [liftIntvMap_of_geOne F hI.1 hIge, liftIntvMap_of_geOne F hJ.1 hJge, shiftUpIntv_disjoint_iff, hG.disj _ _ hIspU hJspU, unshiftIntv_disjoint_iff hI.1 hIge hJ.1 hJge]
theorem intvMapGood_liftIntvMapIter (d : Nat) (p B w : PosHomeo) : IntvMapGood (SplitIntvLevels d) (liftIntvMapIter d (conjBetaMap p B w)) := by
  induction d with | zero => exact intvMapGood_conjBetaMap p B w | succ k ih => exact intvMapGood_liftIntvMap ih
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
def shiftUpTokIter : Nat → FanTok → FanTok | 0, t => t | k + 1, t => shiftUpTok (shiftUpTokIter k t)
theorem mapTok_id (t : FanTok) : mapTok PosHomeo.id t = t := by cases t; simp [mapTok, mapIntv_id]
theorem mapTok_comp (u v : PosHomeo) (t : FanTok) : mapTok (PosHomeo.comp u v) t = mapTok v (mapTok u t) := by cases t; simp [mapTok, mapIntv_comp]
theorem mapTok_bwdTok (w : PosHomeo) (t : FanTok) : mapTok w (bwdTok w t) = t := by
  cases t with | mk f e => simp [mapTok, bwdTok, show mapIntv w (mapIntv w.inv f) = f from mapIntv_bwdIntv w f, show mapIntv w (mapIntv w.inv e) = e from mapIntv_bwdIntv w e]
theorem bwdTok_mapTok (w : PosHomeo) (t : FanTok) : bwdTok w (mapTok w t) = t := by
  cases t with | mk f e => simp [mapTok, bwdTok, show mapIntv w.inv (mapIntv w f) = f from bwdIntv_mapIntv w f, show mapIntv w.inv (mapIntv w e) = e from bwdIntv_mapIntv w e]
theorem mapTok_inj (w : PosHomeo) {a b : FanTok} (h : mapTok w a = mapTok w b) : a = b := by have := congrArg (bwdTok w) h; rwa [bwdTok_mapTok, bwdTok_mapTok] at this
theorem mapTok_wf (w : PosHomeo) {t : FanTok} (hwf : t.WF) : (mapTok w t).WF := ⟨mapIntv_wf w hwf.1, mapIntv_wf w hwf.2⟩
theorem mapTok_disj_iff (w : PosHomeo) (a b : FanTok) : TokDisj (mapTok w a) (mapTok w b) ↔ TokDisj a b := by unfold TokDisj mapTok; dsimp only; rw [mapIntv_disjoint_iff, mapIntv_disjoint_iff]
theorem shiftUpTok_wf {t : FanTok} (hwf : t.WF) : (shiftUpTok t).WF := ⟨shiftUpIntv_wf hwf.1, shiftUpIntv_wf hwf.2⟩
theorem shiftUpTok_geOne (t : FanTok) : TokGeOne (shiftUpTok t) := ⟨shiftUpIntv_geOne t.fan, shiftUpIntv_geOne t.eff⟩
theorem shiftUpTok_inj {a b : FanTok} (h : shiftUpTok a = shiftUpTok b) : a = b := by
  cases a; cases b; unfold shiftUpTok at h; injection h with hf he; dsimp only at hf he; rw [shiftUpIntv_inj hf, shiftUpIntv_inj he]
theorem shiftUpTok_disj_iff (a b : FanTok) : TokDisj (shiftUpTok a) (shiftUpTok b) ↔ TokDisj a b := by unfold TokDisj shiftUpTok; dsimp only; rw [shiftUpIntv_disjoint_iff, shiftUpIntv_disjoint_iff]
theorem shiftUpTok_unshiftTok {t : FanTok} (hwf : t.WF) (hge : TokGeOne t) : shiftUpTok (unshiftTok t) = t := by cases t; simp [unshiftTok, shiftUpTok, shiftUpIntv_unshiftIntv hwf.1 hge.1, shiftUpIntv_unshiftIntv hwf.2 hge.2]
structure TokMapGood (P : FanTok → Prop) (F : FanTok → FanTok) : Prop where
  wf   : ∀ t, P t → (F t).WF
  inj  : ∀ a b, P a → P b → F a = F b → a = b
  disj : ∀ a b, P a → P b → (TokDisj (F a) (F b) ↔ TokDisj a b)
def outTokMap (F : FanIntv → FanIntv) (t : FanTok) : FanTok := ⟨t.fan, F t.eff⟩
theorem tokMapGood_outTokMap {P : FanIntv → Prop} {F : FanIntv → FanIntv} (hG : IntvMapGood P F) : TokMapGood (fun t => t.fan.WF ∧ P t.eff) (outTokMap F) where
  wf t h := ⟨h.1, hG.wf t.eff h.2⟩
  inj a b ha hb heq := by cases a with | mk fa ea => cases b with | mk fb eb => unfold outTokMap at heq; injection heq with hf he; dsimp only at hf he; have he' := hG.inj ea eb ha.2 hb.2 he; rw [hf, he']
  disj a b ha hb := by unfold TokDisj outTokMap; dsimp only; rw [hG.disj a.eff b.eff ha.2 hb.2]
def lamTokBase (B w : PosHomeo) (t : FanTok) : FanTok := ⟨bwdIntv B (mapIntv w (unshiftIntv t.fan)), t.eff⟩
theorem tokMapGood_lamTokBase (B w : PosHomeo) : TokMapGood (fun t => t.WF ∧ IntvGeOne t.fan) (lamTokBase B w) where
  wf t h := ⟨mapIntv_wf B.inv (mapIntv_wf w (unshiftIntv_wf h.1.1 h.2)), h.1.2⟩
  inj a b ha hb heq := by
    cases a; cases b; unfold lamTokBase at heq; injection heq with hf he; dsimp only at hf he
    have hf' := congrArg shiftUpIntv (mapIntv_inj w (mapIntv_inj B.inv hf)); rw [shiftUpIntv_unshiftIntv ha.1.1 ha.2, shiftUpIntv_unshiftIntv hb.1.1 hb.2] at hf'; dsimp only at hf'; rw [hf', he]
  disj a b ha hb := by unfold TokDisj lamTokBase bwdIntv; dsimp only; rw [mapIntv_disjoint_iff B.inv, mapIntv_disjoint_iff w, unshiftIntv_disjoint_iff ha.1.1 ha.2 hb.1.1 hb.2]
theorem mapTok_B_lamTokBase_shiftUp (B w : PosHomeo) (t : FanTok) : mapTok B (lamTokBase B w (shiftUpTok t)) = outTokMap (subIntvBetaMap B w) (mapTok w t) := by
  cases t; unfold mapTok lamTokBase shiftUpTok outTokMap subIntvBetaMap; dsimp only; rw [unshiftIntv_shiftUpIntv, mapIntv_bwdIntv, bwdIntv_mapIntv]
theorem outTokMap_liftIntvMap_shiftUpTok (F : FanIntv → FanIntv) (t : FanTok) : outTokMap (liftIntvMap F) (shiftUpTok t) = shiftUpTok (outTokMap F t) := by cases t; unfold outTokMap shiftUpTok; dsimp only; rw [liftIntvMap_shiftUpIntv]
theorem outTokMap_liftIntvMap_of_hiLeOne (F : FanIntv → FanIntv) {t : FanTok} (h : IntvHiLeOne t.eff) : outTokMap (liftIntvMap F) t = t := by cases t; unfold outTokMap; dsimp only; rw [liftIntvMap_of_hiLeOne F h]
theorem outTokMap_liftIntvMap_of_geOne (F : FanIntv → FanIntv) {t : FanTok} (hwf : t.eff.WF) (hge : IntvGeOne t.eff) : outTokMap (liftIntvMap F) t = ⟨t.fan, shiftUpIntv (F (unshiftIntv t.eff))⟩ := by
  cases t; unfold outTokMap; dsimp only; rw [liftIntvMap_of_geOne F hwf hge]

/-! ============================================================================
    SECTION 2: Concrete Operational S8S10 `OpNet`, `contractSockets4Op`,
               Cartier-Foata `TokCtx`/`TokSwapEquiv`, `FanTokNetCert`,
               `FanStepEdge`/`FanPathAvoid`, & `GlobalNBH1NetInv`
    ============================================================================ -/
inductive UTLC where
  | var (idx : Nat)
  | lam (body : UTLC)
  | app (fn arg : UTLC)
  deriving DecidableEq, Repr
def UTLC.ClosedAt (k : Nat) : UTLC → Prop | .var i => i < k | .lam b => b.ClosedAt (k + 1) | .app f a => f.ClosedAt k ∧ a.ClosedAt k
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
  match tg, sl with | .posTag .lam, .p0    => true | .posTag .lam, .p1    => true | .posTag .lam, .p2    => false | .posTag .dupPos, .p0 => true | .posTag .dupPos, _   => false | .posTag .eraPos, .p0 => true | .posTag .eraPos, _   => false | .posTag _, .p0       => true | .posTag _, _         => false | .negTag .app, .p2    => true | .negTag .app, _      => false | .negTag .dupNeg, .p0 => false | .negTag .dupNeg, _   => true | .negTag .eraNeg, _   => false | .negTag _, _         => false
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
inductive OpPlug where | port (ep : PortEndpoint) | var (dbIdx : Nat)
structure OpCompileState where
  nodes      : List OpNode
  wires      : List OpWire
  nextId     : Nat
  nextOrigin : Nat
def OpCompileState.addNode (st : OpCompileState) (tag : NodeTag) (orig : Nat) : OpCompileState × Nat :=
  let nid := st.nextId; let nd : OpNode := ⟨nid, tag, orig, PosHomeo.id, 0, []⟩
  (⟨nd :: st.nodes, st.wires, nid + 1, if orig = 0 then st.nextOrigin else max st.nextOrigin (orig + 1)⟩, nid)
def OpCompileState.addWire (st : OpCompileState) (src dst : PortEndpoint) (w : PosHomeo) : OpCompileState := { st with wires := ⟨src, dst, w⟩ :: st.wires }
def wireVarUsesOp (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : OpCompileState) : OpCompileState :=
  match uses with
  | [] => let (st1, eid) := st.addNode (.negTag .eraNeg) 0; st1.addWire srcEp (.node eid .p0) PosHomeo.id | [(ep, k)] => st.addWire srcEp ep (iterateHomeo genx k)
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin; let (st1, dupId) := st.addNode (.negTag .dupNeg) orig; let st2 := st1.addWire srcEp (.node dupId .p0) PosHomeo.id; let st3 := st2.addWire (.node dupId .p1) ep1 (iterateHomeo genx k1)
    wireVarUsesOp (.node dupId .p2) rest st3
def compileOpRec (t : UTLC) (st : OpCompileState) : OpPlug × List (Nat × PortEndpoint × Nat) × OpCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0; let (bodyPlug, bodyEnv, st2) := compileOpRec body st1
    let (envWithBody, st3) := match bodyPlug with | .port ep => (bodyEnv, st2.addWire ep (.node lid .p2) PosHomeo.id) | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    let boundUses := envWithBody.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none); let freeEnv := envWithBody.filterMap (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1))
    (.port (.node lid .p0), freeEnv, wireVarUsesOp (.node lid .p1) boundUses st3)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0; let (fnPlug, fnEnv, st2) := compileOpRec fn st1; let (argPlug, argEnv, st3) := compileOpRec arg st2
    let (env1, st4) := match fnPlug with | .port ep => (fnEnv, st3.addWire ep (.node aid .p0) PosHomeo.id) | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with | .port ep => (argEnv, st4.addWire ep (.node aid .p1) PosHomeo.id) | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2), env1 ++ env2, st5)
def translateOpNet (ct : ClosedTerm) : OpNet :=
  let st0 : OpCompileState := ⟨[], [], 0, 1⟩; let res := compileOpRec ct.term st0
  let stFinal := match res.1 with | .port ep => res.2.2.addWire ep .root PosHomeo.id | .var _ => res.2.2
  ⟨stFinal.nodes, stFinal.wires, stFinal.nextId, stFinal.nextOrigin, 0⟩
inductive PNKind where | ann | comm deriving DecidableEq, Repr
def removeOpNodes (uid vid : Nat) (ns : List OpNode) : List OpNode := ns.filter fun nd => nd.id != uid && nd.id != vid
def removeMainOpWire (uid vid : Nat) (ws : List OpWire) : List OpWire := ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)
def remapOpWires (f : PortEndpoint → PortEndpoint) (ws : List OpWire) : List OpWire := ws.map fun e => ⟨f e.src, f e.dst, e.weight⟩
def detachAux4 (uid vid : Nat) (ep : PortEndpoint) : PortEndpoint := if ep == .node uid .p1 then .sock 0 else if ep == .node uid .p2 then .sock 1 else if ep == .node vid .p1 then .sock 2 else if ep == .node vid .p2 then .sock 3 else ep
def contractOneSocketOp (sid : Nat) (ws : List OpWire) : List OpWire :=
  let s := PortEndpoint.sock sid; let inc := ws.find? fun e => e.dst == s; let out := ws.find? fun e => e.src == s; let rest := ws.filter fun e => e.src != s && e.dst != s
  match inc, out with | some e1, some e2 => if e1.src == s || e2.dst == s then rest else ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ :: rest | _, _ => rest
def contractSockets4Op (ws : List OpWire) : List OpWire := contractOneSocketOp 3 (contractOneSocketOp 2 (contractOneSocketOp 1 (contractOneSocketOp 0 ws)))
def stepOpStage1 (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) : OpNet × Option PNKind :=
  match findOpNode net.nodes uid, findOpNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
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
        (⟨baseNodes, ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .ann)
      else
        let wN := PosHomeo.comp v.fanWire w.inv; let wP := PosHomeo.comp u.fanWire w; let tN := FanStep.dupCommN w :: v.tower; let tP := FanStep.dupCommP w :: u.tower; let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
        let ns := ⟨cn0, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ :: ⟨cn1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ::
                  ⟨cp0, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ :: ⟨cp1, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ :: baseNodes
        let ws := ⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩ ::
                  ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩ ::
                  ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ ::
                  ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ :: baseWires
        (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .comm)
    | .posTag .dupPos, .negTag .app =>
      let wNew := PosHomeo.comp u.fanWire w; let tNew := FanStep.dupCommP w :: u.tower; let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
      let ns := ⟨a0, .negTag .app, 0, PosHomeo.id, 0, []⟩ :: ⟨a1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
                ⟨fN, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ :: ⟨fP, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩ :: baseNodes
      let ws := ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ ::
                ⟨.sock 2, .node fN .p0, PosHomeo.id⟩ :: ⟨.node fP .p0, .sock 3, PosHomeo.id⟩ ::
                ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩ :: ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩ ::
                ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩ :: ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none)
    | .posTag .lam, .negTag .dupNeg =>
      let wNew := dupLamFan v.fanWire w; let tNew := FanStep.dupLam w :: v.tower; let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
      let ns := ⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
                ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ :: ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ :: baseNodes
      let ws := ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ ::
                ⟨.node fP .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node fN .p0, PosHomeo.id⟩ ::
                ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ :: ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ ::
                ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ :: ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ :: baseWires
      (⟨ns, ws, net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none)
    | _, _ => (net, none)
  | _, _, _ => (net, none)
def stepOpNet (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) : OpNet × Option PNKind :=
  let (st1, pn) := stepOpStage1 bridgeOf net uid vid
  ({ st1 with wires := contractSockets4Op st1.wires }, pn)
def runOpSched (bridgeOf : Nat → PosHomeo → PosHomeo) : OpNet → List (Nat × Nat) → OpNet × List (Option PNKind) | net, [] => (net, []) | net, (uid, vid) :: rest => let (net1, pn) := stepOpNet bridgeOf net uid vid; let (netF, pns) := runOpSched bridgeOf net1 rest; (netF, pn :: pns)
structure OpNetFreshWF (net : OpNet) : Prop where
  idLt   : ∀ nd ∈ net.nodes, nd.id < net.nextId
  nodup  : ∀ u ∈ net.nodes, ∀ v ∈ net.nodes, u.id = v.id → u = v
  noSock : ∀ e ∈ net.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt : ∀ e ∈ net.wires, (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId)
def NonSockPol (pol : PortEndpoint → Bool) (a b : PortEndpoint) (_w : PosHomeo) : Prop := ((∀ k, a ≠ .sock k) → pol a = true) ∧ ((∀ k, b ≠ .sock k) → pol b = false)
def IsNonBetaStep (net : OpNet) (uid vid : Nat) : Prop := ∀ u v : OpNode, findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v → ¬ (u.tag = .posTag .lam ∧ v.tag = .negTag .app)
private theorem mem_of_find?_eq_some {α : Type} {l : List α} {p : α → Bool} {a : α} (h : l.find? p = some a) : a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih => simp only [List.find?] at h; cases hpx : p x with | true => rw [hpx] at h; cases h; exact ⟨List.mem_cons_self .., hpx⟩ | false => rw [hpx] at h; obtain ⟨hm, hp⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, hp⟩
private theorem forall_cons4 {α : Type} {P : α → Prop} {a b c d : α} {xs : List α} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (hxs : ∀ x ∈ xs, P x) : ∀ x ∈ a :: b :: c :: d :: xs, P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | h1
  · exact ha
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact hb
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact hc
      · rcases List.mem_cons.mp h3 with rfl | h4; exact hd; exact hxs x h4
private theorem forall_cons8 {α : Type} {P : α → Prop} {a1 a2 a3 a4 a5 a6 a7 a8 : α} {xs : List α} (h1 : P a1) (h2 : P a2) (h3 : P a3) (h4 : P a4) (h5 : P a5) (h6 : P a6) (h7 : P a7) (h8 : P a8) (hxs : ∀ x ∈ xs, P x) : ∀ x ∈ a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: xs, P x := forall_cons4 h1 h2 h3 h4 (forall_cons4 h5 h6 h7 h8 hxs)
theorem contractOneSocketOp_rel (sid : Nat) (ws : List OpWire) (R : PortEndpoint → PortEndpoint → PosHomeo → Prop) (htrans : ∀ a c w1 w2, R a (.sock sid) w1 → R (.sock sid) c w2 → R a c (PosHomeo.comp w1 w2)) (hws : ∀ e ∈ ws, R e.src e.dst e.weight) : ∀ e ∈ contractOneSocketOp sid ws, R e.src e.dst e.weight := by
  unfold contractOneSocketOp; dsimp only; cases hinc : ws.find? (fun e => e.dst == PortEndpoint.sock sid) with
  | none => intro e he; exact hws e (List.mem_filter.mp he).1
  | some e1 =>
    cases hout : ws.find? (fun e => e.src == PortEndpoint.sock sid) with
    | none => intro e he; exact hws e (List.mem_filter.mp he).1
    | some e2 =>
      dsimp only; rcases Decidable.em ((e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true) with hloop | hloop
      · rw [if_pos hloop]; intro e he; exact hws e (List.mem_filter.mp he).1
      · rw [if_neg hloop]; intro e he; rcases List.mem_cons.mp he with rfl | hrest
        { obtain ⟨h1m, h1b⟩ := mem_of_find?_eq_some hinc; obtain ⟨h2m, h2b⟩ := mem_of_find?_eq_some hout; exact htrans e1.src e2.dst e1.weight e2.weight ((beq_iff_eq.mp h1b) ▸ hws e1 h1m) ((beq_iff_eq.mp h2b) ▸ hws e2 h2m) }; { exact hws e (List.mem_filter.mp hrest).1 }
theorem contractSockets4Op_rel (ws : List OpWire) (R : PortEndpoint → PortEndpoint → PosHomeo → Prop) (htrans : ∀ s a c w1 w2, R a (.sock s) w1 → R (.sock s) c w2 → R a c (PosHomeo.comp w1 w2)) (hws : ∀ e ∈ ws, R e.src e.dst e.weight) : ∀ e ∈ contractSockets4Op ws, R e.src e.dst e.weight := contractOneSocketOp_rel 3 _ R (htrans 3) (contractOneSocketOp_rel 2 _ R (htrans 2) (contractOneSocketOp_rel 1 _ R (htrans 1) (contractOneSocketOp_rel 0 _ R (htrans 0) hws)))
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
        { simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hloop; exact hloop }; { have hf := (List.mem_filter.mp hrest).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf }
private theorem contractSockets4Op_noSock (ws : List OpWire) (hge4 : ∀ e ∈ ws, ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k) : ∀ e ∈ contractSockets4Op ws, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k := by
  intro e he k; have hkeep : ∀ (s : Nat) (ws' : List OpWire) (P : PortEndpoint → Prop), (∀ w ∈ ws', P w.src ∧ P w.dst) → ∀ w ∈ contractOneSocketOp s ws', P w.src ∧ P w.dst := fun s ws' P h => contractOneSocketOp_rel s ws' (fun a b _ => P a ∧ P b) (fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) h; rcases Decidable.em (k = 3) with h3 | h3
  · subst h3; exact contractOneSocketOp_no_sid 3 _ e he
  · rcases Decidable.em (k = 2) with h2 | h2
    · subst h2; exact hkeep 3 _ (· ≠ .sock 2) (contractOneSocketOp_no_sid 2 _) e he
    · rcases Decidable.em (k = 1) with h1 | h1
      · subst h1; exact hkeep 3 _ (· ≠ .sock 1) (hkeep 2 _ (· ≠ .sock 1) (contractOneSocketOp_no_sid 1 _)) e he
      · rcases Decidable.em (k = 0) with h0 | h0
        { subst h0; exact hkeep 3 _ (· ≠ .sock 0) (hkeep 2 _ (· ≠ .sock 0) (hkeep 1 _ (· ≠ .sock 0) (contractOneSocketOp_no_sid 0 _))) e he }; { exact contractSockets4Op_rel ws (fun a b _ => a ≠ .sock k ∧ b ≠ .sock k) (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) (fun w hw => hge4 w hw k (by omega)) e he }
private theorem contractSockets4Op_wireLt (ws : List OpWire) (bound : Nat) (hws : ∀ e ∈ ws, (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound)) : ∀ e ∈ contractSockets4Op ws, (∀ id sl, e.src = .node id sl → id < bound) ∧ (∀ id sl, e.dst = .node id sl → id < bound) := contractSockets4Op_rel ws (fun a b _ => (∀ id sl, a = .node id sl → id < bound) ∧ (∀ id sl, b = .node id sl → id < bound)) (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) hws
private theorem contractSockets4Op_polWire (ws : List OpWire) (pol : PortEndpoint → Bool) (hnoSock : ∀ e ∈ contractSockets4Op ws, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k) (hws : ∀ e ∈ ws, NonSockPol pol e.src e.dst e.weight) : ∀ e ∈ contractSockets4Op ws, pol e.src = true ∧ pol e.dst = false := by have hrel := contractSockets4Op_rel ws (NonSockPol pol) (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩) hws; intro e he; exact ⟨(hrel e he).1 (fun k => (hnoSock e he k).1), (hrel e he).2 (fun k => (hnoSock e he k).2)⟩
/-! ### Part 2.1: Cartier-Foata `TokCtx`, `PopTokCtx`, & `TokSwapEquiv` Trace-Monoid Algebra -/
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
def shiftUpTokCtxIter : Nat → TokCtx → TokCtx | 0, c => c | k + 1, c => shiftUpTokCtx (shiftUpTokCtxIter k c)
private theorem shiftUpTokCtxIter_nil (k : Nat) : shiftUpTokCtxIter k [] = [] := by
  induction k with | zero => rfl | succ _ ih => exact congrArg shiftUpTokCtx ih
def mapTokCtxFn (F : FanTok → FanTok) (c : TokCtx) : TokCtx := c.map (fun p => (F p.1, p.2))
def tailTokOracle (t : FanTok) (σ : TokOracle) : TokOracle := fun u k => if u = t then σ u (k + 1) else σ u k
def mapTokOracle (w : PosHomeo) (σ : TokOracle) : TokOracle := fun u k => σ (mapTok w u) k
def shiftUpTokOracle (σ : TokOracle) : TokOracle := fun u k => σ (shiftUpTok u) k
def shiftUpTokOracleIter : Nat → TokOracle → TokOracle | 0, σ => σ | k + 1, σ => shiftUpTokOracle (shiftUpTokOracleIter k σ)
def pullTokOracle (F : FanTok → FanTok) (σ : TokOracle) : TokOracle := fun u k => σ (F u) k
def shiftTokOracle (t : FanTok) (b : Bool) (σ : TokOracle) : TokOracle := fun u k => if u = t then (match k with | 0 => b | k' + 1 => σ u k') else σ u k
def TokConsistentWith : TokOracle → TokCtx → Prop | _, [] => True | σ, (t, b) :: rest => b = σ t 0 ∧ TokConsistentWith (tailTokOracle t σ) rest
inductive PopTokCtx (t : FanTok) (b : Bool) : TokCtx → TokCtx → Prop
  | here (rest : TokCtx) : PopTokCtx t b ((t, b) :: rest) rest
  | skip (u : FanTok) (b' : Bool) {c c' : TokCtx} : TokDisj t u → PopTokCtx t b c c' → PopTokCtx t b ((u, b') :: c) ((u, b') :: c')
def DisjTokSwapClosed (S : TokCtx → Prop) : Prop := ∀ (a d : TokCtx) (t1 t2 : FanTok) (b1 b2 : Bool), TokDisj t1 t2 → S (a ++ (t1, b1) :: (t2, b2) :: d) → S (a ++ (t2, b2) :: (t1, b1) :: d)
def TokFanGate (ep0 ep1 ep2 : PortEndpoint) (t : FanTok) (Valid : PortEndpoint → TokCtx → Prop) : Prop := ∀ c : TokCtx, Valid ep0 c ↔ ∃ b : Bool, ∃ c' : TokCtx, PopTokCtx t b c c' ∧ Valid (if b then ep2 else ep1) c'
inductive TokSwapStep : TokCtx → TokCtx → Prop
  | mk (a d : TokCtx) (t1 t2 : FanTok) (b1 b2 : Bool) (hd : TokDisj t1 t2) : TokSwapStep (a ++ (t1, b1) :: (t2, b2) :: d) (a ++ (t2, b2) :: (t1, b1) :: d)
inductive TokSwapEquiv : TokCtx → TokCtx → Prop
  | refl (c : TokCtx) : TokSwapEquiv c c
  | step {c1 c2 c3 : TokCtx} : TokSwapStep c1 c2 → TokSwapEquiv c2 c3 → TokSwapEquiv c1 c3
theorem tokSwapStep_symm {c1 c2 : TokCtx} (h : TokSwapStep c1 c2) : TokSwapStep c2 c1 := by cases h with | mk a d t1 t2 b1 b2 hd => exact TokSwapStep.mk a d t2 t1 b2 b1 (tokDisj_symm hd)
theorem tokSwapEquiv_trans {c1 c2 c3 : TokCtx} (h1 : TokSwapEquiv c1 c2) (h2 : TokSwapEquiv c2 c3) : TokSwapEquiv c1 c3 := by
  induction h1 with | refl _ => exact h2 | step hs _ ih => exact TokSwapEquiv.step hs (ih h2)
theorem tokSwapEquiv_symm {c1 c2 : TokCtx} (h : TokSwapEquiv c1 c2) : TokSwapEquiv c2 c1 := by
  induction h with | refl c => exact TokSwapEquiv.refl c | step hs _ ih => exact tokSwapEquiv_trans ih (TokSwapEquiv.step (tokSwapStep_symm hs) (TokSwapEquiv.refl _))
theorem tokSwapEquiv_disjSwapClosed {S : TokCtx → Prop} (hS : DisjTokSwapClosed S) {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : S c1 ↔ S c2 := by
  have h1 : ∀ {x y}, TokSwapEquiv x y → S x → S y := by intro x y h; induction h with | refl _ => exact id | step hs _ ih => intro hx; apply ih; cases hs with | mk a d t1 t2 b1 b2 hd => exact hS a d t1 t2 b1 b2 hd hx
  exact ⟨h1 heq, h1 (tokSwapEquiv_symm heq)⟩
theorem tokSwapStep_mem_iff {c1 c2 : TokCtx} (hs : TokSwapStep c1 c2) (p : FanTok × Bool) : p ∈ c1 ↔ p ∈ c2 := by
  cases hs with | mk a d t1 t2 b1 b2 _ => simp only [List.mem_append, List.mem_cons]; constructor <;> intro h <;> (rcases h with ha | rfl | rfl | hd; exact Or.inl ha; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr hd)))
theorem tokSwapEquiv_mem_iff {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) (p : FanTok × Bool) : p ∈ c1 ↔ p ∈ c2 := by
  induction heq with | refl _ => exact Iff.rfl | step hs _ ih => exact (tokSwapStep_mem_iff hs p).trans ih
theorem tokSwapEquiv_allTokWF {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : AllTokWF c1 ↔ AllTokWF c2 := ⟨fun h p hp => h p ((tokSwapEquiv_mem_iff heq p).mpr hp), fun h p hp => h p ((tokSwapEquiv_mem_iff heq p).mp hp)⟩
theorem tokSwapEquiv_cons (p : FanTok × Bool) {c1 c2 : TokCtx} (h : TokSwapEquiv c1 c2) : TokSwapEquiv (p :: c1) (p :: c2) := by
  induction h with | refl _ => exact TokSwapEquiv.refl _ | step hs _ ih => cases hs with | mk a d t1 t2 b1 b2 hd => exact TokSwapEquiv.step (TokSwapStep.mk (p :: a) d t1 t2 b1 b2 hd) ih
theorem tokSwapEquiv_append_left (pre : TokCtx) {c1 c2 : TokCtx} (h : TokSwapEquiv c1 c2) : TokSwapEquiv (pre ++ c1) (pre ++ c2) := by induction pre with | nil => exact h | cons p r ih => exact tokSwapEquiv_cons p ih
theorem tokSwapEquiv_append_right {c1 c2 : TokCtx} (h : TokSwapEquiv c1 c2) (suf : TokCtx) : TokSwapEquiv (c1 ++ suf) (c2 ++ suf) := by
  induction h with | refl _ => exact TokSwapEquiv.refl _ | step hs _ ih => cases hs with | mk a d t1 t2 b1 b2 hd => simp only [List.append_assoc, List.cons_append] at ih ⊢; exact TokSwapEquiv.step (TokSwapStep.mk a (d ++ suf) t1 t2 b1 b2 hd) ih
theorem tokSwapEquiv_of_popTokCtx {t : FanTok} {b : Bool} {c c' : TokCtx} (hpop : PopTokCtx t b c c') : TokSwapEquiv c ((t, b) :: c') := by
  induction hpop with | here rest => exact TokSwapEquiv.refl _ | skip u b' hd _ ih => exact tokSwapEquiv_trans (tokSwapEquiv_cons (u, b') ih) (TokSwapEquiv.step (TokSwapStep.mk [] _ u t b' b (tokDisj_symm hd)) (TokSwapEquiv.refl _))
private theorem popTokCtx_append_cases {t : FanTok} {b : Bool} (a rest : TokCtx) {r : TokCtx} (hpop : PopTokCtx t b (a ++ rest) r) : (∃ a', PopTokCtx t b a a' ∧ r = a' ++ rest) ∨ ((∀ p ∈ a, TokDisj t p.1) ∧ ∃ rest', PopTokCtx t b rest rest' ∧ r = a ++ rest') := by
  induction a generalizing r with
  | nil => exact Or.inr ⟨(fun _ h => nomatch h), ⟨r, hpop, rfl⟩⟩
  | cons q qa ih =>
    rcases q with ⟨u, bu⟩; cases hpop with
    | here _ => exact Or.inl ⟨qa, PopTokCtx.here qa, rfl⟩
    | skip _ _ hd hpop' =>
      rcases ih hpop' with ⟨a', ha', rfl⟩ | ⟨hall, rest', hr', rfl⟩
      { exact Or.inl ⟨(u, bu) :: a', PopTokCtx.skip u bu hd ha', rfl⟩ }; { exact Or.inr ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | h1; exact hd; exact hall p h1, rest', hr', rfl⟩ }
private theorem popTokCtx_skip_list {t : FanTok} {b : Bool} {a rest rest' : TokCtx} (hall : ∀ p ∈ a, TokDisj t p.1) (hpop : PopTokCtx t b rest rest') : PopTokCtx t b (a ++ rest) (a ++ rest') := by
  induction a with | nil => exact hpop | cons q qa ih => rcases q with ⟨u, bu⟩; exact PopTokCtx.skip u bu (hall (u, bu) (List.mem_cons_self ..)) (ih (fun p hp => hall p (List.mem_cons_of_mem _ hp)))
private theorem popTokCtx_append_left {t : FanTok} {b : Bool} {a a' : TokCtx} (rest : TokCtx) (hpop : PopTokCtx t b a a') : PopTokCtx t b (a ++ rest) (a' ++ rest) := by
  induction hpop with | here r => exact PopTokCtx.here (r ++ rest) | skip u bu hd _ ih => exact PopTokCtx.skip u bu hd ih
theorem tokSwapStep_popTokCtx {t : FanTok} {b : Bool} {c1 c2 c1' : TokCtx} (hs : TokSwapStep c1 c2) (hpop : PopTokCtx t b c1 c1') : ∃ c2', PopTokCtx t b c2 c2' ∧ (c1' = c2' ∨ TokSwapStep c1' c2') := by
  cases hs with
  | mk a d t1 t2 b1 b2 hd12 =>
    rcases popTokCtx_append_cases a ((t1, b1) :: (t2, b2) :: d) hpop with ⟨a', ha', rfl⟩ | ⟨hallA, rest', hpopR, rfl⟩
    · exact ⟨a' ++ (t2, b2) :: (t1, b1) :: d, popTokCtx_append_left _ ha', Or.inr (TokSwapStep.mk a' d t1 t2 b1 b2 hd12)⟩
    · cases hpopR with
      | here _ => exact ⟨a ++ (t2, b2) :: d, popTokCtx_skip_list hallA (PopTokCtx.skip t2 b2 hd12 (PopTokCtx.here d)), Or.inl rfl⟩
      | skip _ _ hd1 hpopR2 =>
        cases hpopR2 with | here _ => exact ⟨a ++ (t1, b1) :: d, popTokCtx_skip_list hallA (PopTokCtx.here ((t1, b1) :: d)), Or.inl rfl⟩ | skip _ _ hd2 hpopD => exact ⟨a ++ (t2, b2) :: (t1, b1) :: _, popTokCtx_skip_list hallA (PopTokCtx.skip t2 b2 hd2 (PopTokCtx.skip t1 b1 hd1 hpopD)), Or.inr (TokSwapStep.mk a _ t1 t2 b1 b2 hd12)⟩
theorem tokSwapEquiv_popTokCtx {t : FanTok} {b : Bool} {c1 c2 c1' : TokCtx} (heq : TokSwapEquiv c1 c2) (hpop : PopTokCtx t b c1 c1') : ∃ c2', PopTokCtx t b c2 c2' ∧ TokSwapEquiv c1' c2' := by
  induction heq generalizing c1' with
  | refl _ => exact ⟨c1', hpop, TokSwapEquiv.refl c1'⟩
  | step hs _ ih => obtain ⟨cm, hpm, hstep⟩ := tokSwapStep_popTokCtx hs hpop; obtain ⟨c2', hp2, heq2⟩ := ih hpm; refine ⟨c2', hp2, ?_⟩; rcases hstep with rfl | hst; exact heq2; exact TokSwapEquiv.step hst heq2
theorem popTokCtx_append_left_of_not_mem_right {t : FanTok} {b : Bool} {cl ch r : TokCtx} (hnot : ∀ q ∈ ch, q.1 ≠ t) (hpop : PopTokCtx t b (cl ++ ch) r) : ∃ cl', PopTokCtx t b cl cl' ∧ r = cl' ++ ch := by
  rcases popTokCtx_append_cases cl ch hpop with ⟨cl', hcl', hr⟩ | ⟨_, rest', hr', hreq⟩
  · exact ⟨cl', hcl', hr⟩
  · exfalso; clear hpop hreq; induction hr' with | here _ => exact hnot (t, b) (List.mem_cons_self ..) rfl | skip _ _ _ _ ih => exact ih (fun q hq => hnot q (List.mem_cons_of_mem _ hq))
theorem tokSwapEquiv_append_pop_left {t : FanTok} {b : Bool} {c cl ch : TokCtx} (hnot : ∀ q ∈ ch, q.1 ≠ t) (heq : TokSwapEquiv c (cl ++ ch)) : (∀ c', PopTokCtx t b c c' → ∃ cl', PopTokCtx t b cl cl' ∧ TokSwapEquiv c' (cl' ++ ch)) ∧ (∀ cl', PopTokCtx t b cl cl' → ∃ c', PopTokCtx t b c c' ∧ TokSwapEquiv c' (cl' ++ ch)) := by
  constructor; { intro c' hpop; obtain ⟨r, hr, heqr⟩ := tokSwapEquiv_popTokCtx heq hpop; obtain ⟨cl', hcl', rfl⟩ := popTokCtx_append_left_of_not_mem_right hnot hr; exact ⟨cl', hcl', heqr⟩ }; { intro cl' hcl'; obtain ⟨c', hpopC, heqC⟩ := tokSwapEquiv_popTokCtx (tokSwapEquiv_symm heq) (popTokCtx_append_left ch hcl'); exact ⟨c', hpopC, tokSwapEquiv_symm heqC⟩ }
theorem tokSwapEquiv_mapTokCtx (w : PosHomeo) {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : TokSwapEquiv (mapTokCtx w c1) (mapTokCtx w c2) := by
  induction heq with | refl _ => exact TokSwapEquiv.refl _ | step hs _ ih => cases hs with | mk a d t1 t2 b1 b2 hd =>
    simp only [mapTokCtx, List.map_append, List.map_cons] at ih ⊢; exact TokSwapEquiv.step (TokSwapStep.mk (mapTokCtx w a) (mapTokCtx w d) (mapTok w t1) (mapTok w t2) b1 b2 ((mapTok_disj_iff w t1 t2).mpr hd)) ih
theorem tokSwapEquiv_shiftUpTokCtx {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : TokSwapEquiv (shiftUpTokCtx c1) (shiftUpTokCtx c2) := by
  induction heq with | refl _ => exact TokSwapEquiv.refl _ | step hs _ ih => cases hs with | mk a d t1 t2 b1 b2 hd =>
    simp only [shiftUpTokCtx, List.map_append, List.map_cons] at ih ⊢; exact TokSwapEquiv.step (TokSwapStep.mk (shiftUpTokCtx a) (shiftUpTokCtx d) (shiftUpTok t1) (shiftUpTok t2) b1 b2 ((shiftUpTok_disj_iff t1 t2).mpr hd)) ih
theorem tokSwapEquiv_shiftUpTokCtxIter (k : Nat) {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : TokSwapEquiv (shiftUpTokCtxIter k c1) (shiftUpTokCtxIter k c2) := by
  induction k with | zero => exact heq | succ _ ih => exact tokSwapEquiv_shiftUpTokCtx ih
theorem tokSwapStep_mapTokCtxFn_back {P : FanTok → Prop} {F : FanTok → FanTok} (hdisj : ∀ a b, P a → P b → (TokDisj (F a) (F b) ↔ TokDisj a b)) {c c0 : TokCtx} (hc0 : ∀ p ∈ c0, P p.1) (hs : TokSwapStep (mapTokCtxFn F c0) c) : ∃ c0', TokSwapStep c0 c0' ∧ c = mapTokCtxFn F c0' := by
  have hSplit : ∀ (a d : TokCtx) (t1' t2' : FanTok) (b1 b2 : Bool) (xs : TokCtx), a ++ (t1', b1) :: (t2', b2) :: d = mapTokCtxFn F xs → ∃ a0 d0 t1 t2, xs = a0 ++ (t1, b1) :: (t2, b2) :: d0 ∧ a = mapTokCtxFn F a0 ∧ d = mapTokCtxFn F d0 ∧ t1' = F t1 ∧ t2' = F t2 := by
    intro a; induction a with
    | nil =>
      intro d t1' t2' b1 b2 xs heq; cases xs with | nil => simp [mapTokCtxFn] at heq | cons p1 r1 => cases r1 with | nil => simp [mapTokCtxFn] at heq | cons p2 d0 =>
        simp only [List.nil_append, mapTokCtxFn, List.map, List.cons.injEq, Prod.mk.injEq] at heq; rcases p1 with ⟨t1, bp1⟩; rcases p2 with ⟨t2, bp2⟩
        rcases heq with ⟨⟨h1, rfl⟩, ⟨h2, rfl⟩, hd⟩; exact ⟨[], d0, t1, t2, rfl, rfl, hd, h1, h2⟩
    | cons x ra iha =>
      intro d t1' t2' b1 b2 xs heq; cases xs with | nil => simp [mapTokCtxFn] at heq | cons p0 r0 =>
        simp only [List.cons_append, mapTokCtxFn, List.map, List.cons.injEq] at heq; obtain ⟨a0, d0, t1, t2, hr0, hra, hd, h1, h2⟩ := iha d t1' t2' b1 b2 r0 heq.2; exact ⟨p0 :: a0, d0, t1, t2, by rw [hr0]; rfl, by simp [mapTokCtxFn, heq.1, hra], hd, h1, h2⟩
  generalize heqM : mapTokCtxFn F c0 = m at hs; cases hs with | mk a d t1' t2' b1 b2 hd => obtain ⟨a0, d0, t1, t2, rfl, ha, hd', h1, h2⟩ := hSplit a d t1' t2' b1 b2 c0 heqM.symm; have hP1 := hc0 (t1, b1) (List.mem_append_right _ (List.mem_cons_self ..)); have hP2 := hc0 (t2, b2) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))); refine ⟨a0 ++ (t2, b2) :: (t1, b1) :: d0, TokSwapStep.mk a0 d0 t1 t2 b1 b2 ((hdisj t1 t2 hP1 hP2).mp (h1 ▸ h2 ▸ hd)), ?_⟩; simp only [mapTokCtxFn, List.map_append, List.map_cons, ha, hd', h1, h2]
theorem tokSwapEquiv_mapTokCtxFn_back {P : FanTok → Prop} {F : FanTok → FanTok} (hdisj : ∀ a b, P a → P b → (TokDisj (F a) (F b) ↔ TokDisj a b)) {c c0 : TokCtx} (hc0 : ∀ p ∈ c0, P p.1) (heq : TokSwapEquiv (mapTokCtxFn F c0) c) : ∃ c0', TokSwapEquiv c0 c0' ∧ c = mapTokCtxFn F c0' := by
  generalize hm : mapTokCtxFn F c0 = m at heq; induction heq generalizing c0 with | refl _ => exact ⟨c0, TokSwapEquiv.refl c0, hm.symm⟩ | step hs _ ih => subst hm; obtain ⟨c1, hs1, hmc1⟩ := tokSwapStep_mapTokCtxFn_back hdisj hc0 hs; obtain ⟨c2, hrest2, hmc2⟩ := ih (fun p hp => hc0 p ((tokSwapStep_mem_iff hs1 p).mpr hp)) hmc1.symm; exact ⟨c2, TokSwapEquiv.step hs1 hrest2, hmc2⟩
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
  | skip _ _ hd1 _ ih => cases h2 with | here => exact False.elim (tokDisj_irrefl hwf hd1) | skip _ _ _ h2' => obtain ⟨hb, hc⟩ := ih h2'; exact ⟨hb, by rw [hc]⟩
theorem popTokCtx_mapTokCtx (w : PosHomeo) {t : FanTok} {b : Bool} {c c' : TokCtx} (h : PopTokCtx t b c c') : PopTokCtx (mapTok w t) b (mapTokCtx w c) (mapTokCtx w c') := by
  induction h with | here rest => exact PopTokCtx.here (mapTokCtx w rest) | skip u b' hd _ ih => exact PopTokCtx.skip (mapTok w u) b' ((mapTok_disj_iff w t u).mpr hd) ih
theorem popTokCtx_bwdTokCtx (w : PosHomeo) {t : FanTok} {b : Bool} {c c' : TokCtx} (h : PopTokCtx (mapTok w t) b (mapTokCtx w c) c') : ∃ c0 : TokCtx, c' = mapTokCtx w c0 ∧ PopTokCtx t b c c0 := by have h1 := popTokCtx_mapTokCtx w.inv h; rw [show mapTok w.inv (mapTok w t) = t from bwdTok_mapTok w t, mapTokCtx_bwd_fwd w c] at h1; exact ⟨mapTokCtx w.inv c', (mapTokCtx_fwd_bwd w c').symm, h1⟩
theorem popTokCtx_shiftUpTokCtx {t : FanTok} {b : Bool} {c c' : TokCtx} (h : PopTokCtx t b c c') : PopTokCtx (shiftUpTok t) b (shiftUpTokCtx c) (shiftUpTokCtx c') := by
  induction h with | here rest => exact PopTokCtx.here (shiftUpTokCtx rest) | skip u b' hd _ ih => exact PopTokCtx.skip (shiftUpTok u) b' ((shiftUpTok_disj_iff t u).mpr hd) ih
theorem popTokCtx_shiftUpTokCtx_back {t : FanTok} {b : Bool} {c c1 : TokCtx} (h : PopTokCtx (shiftUpTok t) b c (shiftUpTokCtx c1)) : ∃ c0 : TokCtx, c = shiftUpTokCtx c0 ∧ PopTokCtx t b c0 c1 := by
  generalize heq : shiftUpTokCtx c1 = sc1 at h; induction h generalizing c1 with
  | here _ => subst heq; exact ⟨(t, b) :: c1, rfl, PopTokCtx.here c1⟩
  | skip u b' hd _ ih =>
    cases c1 with | nil => simp [shiftUpTokCtx] at heq | cons p r1 =>
      rcases p with ⟨u0, b0⟩; simp only [shiftUpTokCtx, List.map] at heq; injection heq with hp hr; injection hp with hu hb; subst hu; subst hb
      obtain ⟨r0, rfl, h0⟩ := ih hr; exact ⟨(u0, b0) :: r0, rfl, PopTokCtx.skip u0 b0 ((shiftUpTok_disj_iff t u0).mp hd) h0⟩
theorem popTokCtx_cons_of_ne {t u : FanTok} (hne : t ≠ u) {b b' : Bool} {rest c' : TokCtx} (h : PopTokCtx t b ((u, b') :: rest) c') : ∃ r', c' = (u, b') :: r' ∧ PopTokCtx t b rest r' := by
  cases h with | here => exact False.elim (hne rfl) | skip _ _ _ h' => exact ⟨_, rfl, h'⟩
theorem popTokCtx_mapTokCtxFn {P : FanTok → Prop} {F : FanTok → FanTok} (hG : TokMapGood P F) {t : FanTok} (hPt : P t) {b : Bool} {c c' : TokCtx} (hc : ∀ p ∈ c, P p.1) (hpop : PopTokCtx t b c c') : PopTokCtx (F t) b (mapTokCtxFn F c) (mapTokCtxFn F c') := by
  induction hpop with | here rest => exact PopTokCtx.here (mapTokCtxFn F rest) | skip u b' hd _ ih =>
    exact PopTokCtx.skip (F u) b' ((hG.disj t u hPt (hc (u, b') (List.mem_cons_self ..))).mpr hd) (ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)))
theorem popTokCtx_mapTokCtxFn_back {P : FanTok → Prop} {F : FanTok → FanTok} (hG : TokMapGood P F) {t : FanTok} (hPt : P t) {b : Bool} {c c1 : TokCtx} (hc1 : ∀ p ∈ c1, P p.1) (hpop : PopTokCtx (F t) b c (mapTokCtxFn F c1)) : ∃ c0 : TokCtx, c = mapTokCtxFn F c0 ∧ PopTokCtx t b c0 c1 := by
  generalize heq : mapTokCtxFn F c1 = fc1 at hpop; induction hpop generalizing c1 with
  | here _ => subst heq; exact ⟨(t, b) :: c1, rfl, PopTokCtx.here c1⟩
  | skip u' b' hd _ ih =>
    cases c1 with | nil => simp [mapTokCtxFn] at heq | cons q r =>
      rcases q with ⟨u, bq⟩; simp only [mapTokCtxFn, List.map, List.cons.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, hrest⟩
      obtain ⟨c0, rfl, hpop0⟩ := ih (fun p hp => hc1 p (List.mem_cons_of_mem _ hp)) hrest; exact ⟨(u, bq) :: c0, rfl, PopTokCtx.skip u bq ((hG.disj t u hPt (hc1 (u, bq) (List.mem_cons_self ..))).mp hd) hpop0⟩
theorem popTokCtx_mem_subset {t : FanTok} {b : Bool} {c c' : TokCtx} (hpop : PopTokCtx t b c c') : ∀ p ∈ c', p ∈ c := by
  induction hpop with | here _ => intro p hp; exact List.mem_cons_of_mem _ hp | skip _ _ _ _ ih => intro p hp; rcases List.mem_cons.mp hp with rfl | hr; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (ih p hr)
theorem disjTokSwapClosed_cons {S : TokCtx → Prop} (hS : DisjTokSwapClosed S) (p : FanTok × Bool) : DisjTokSwapClosed (fun xs => S (p :: xs)) := fun a d t1 t2 b1 b2 hd h => hS (p :: a) d t1 t2 b1 b2 hd h
theorem disjTokSwapClosed_iff_popTokCtx {S : TokCtx → Prop} (hS : DisjTokSwapClosed S) {t : FanTok} {b : Bool} {c c' : TokCtx} (hpop : PopTokCtx t b c c') : S c ↔ S ((t, b) :: c') := tokSwapEquiv_disjSwapClosed hS (tokSwapEquiv_of_popTokCtx hpop)
theorem disjTokSwapClosed_mapTokCtx (w : PosHomeo) {S : TokCtx → Prop} (hS : DisjTokSwapClosed S) : DisjTokSwapClosed (fun c => S (mapTokCtx w c)) := by intro a d t1 t2 b1 b2 hd h; rw [mapTokCtx_append] at h ⊢; exact hS (mapTokCtx w a) (mapTokCtx w d) (mapTok w t1) (mapTok w t2) b1 b2 ((mapTok_disj_iff w t1 t2).mpr hd) h
theorem disjTokSwapClosed_mapTokCtxFn_img {P : FanTok → Prop} {F : FanTok → FanTok} (hG : TokMapGood P F) {S : TokCtx → Prop} (hSP : ∀ c, S c → ∀ p ∈ c, P p.1) (hS : DisjTokSwapClosed S) : DisjTokSwapClosed (fun c => ∃ c0, S c0 ∧ c = mapTokCtxFn F c0) := by intro a d t1' t2' b1 b2 hd ⟨c0, hc0, heq⟩; obtain ⟨c0', hs0, hmap⟩ := tokSwapStep_mapTokCtxFn_back hG.disj (hSP c0 hc0) (heq ▸ TokSwapStep.mk a d t1' t2' b1 b2 hd); exact ⟨c0', (tokSwapEquiv_disjSwapClosed hS (TokSwapEquiv.step hs0 (TokSwapEquiv.refl _))).mp hc0, hmap⟩
theorem disjTokSwapClosed_shiftUp_img {S : TokCtx → Prop} (hS : DisjTokSwapClosed S) : DisjTokSwapClosed (fun c => ∃ c0, S c0 ∧ c = shiftUpTokCtx c0) := by
  intro a d t1 t2 b1 b2 hd ⟨c0, hc0, heq⟩; have heq' : a ++ (t1, b1) :: (t2, b2) :: d = mapTokCtxFn shiftUpTok c0 := heq; obtain ⟨c0', hs0, hmap⟩ := tokSwapStep_mapTokCtxFn_back (P := fun _ => True) (fun x y _ _ => shiftUpTok_disj_iff x y) (fun _ _ => trivial) (heq' ▸ TokSwapStep.mk a d t1 t2 b1 b2 hd); exact ⟨c0', (tokSwapEquiv_disjSwapClosed hS (TokSwapEquiv.step hs0 (TokSwapEquiv.refl _))).mp hc0, hmap⟩
theorem disjTokSwapClosed_shiftUpIter_img (k : Nat) {S : TokCtx → Prop} (hS : DisjTokSwapClosed S) : DisjTokSwapClosed (fun c => ∃ c0, S c0 ∧ c = shiftUpTokCtxIter k c0) := by
  induction k with
  | zero => intro a d t1 t2 b1 b2 hd ⟨c0, hc0, heq⟩; exact ⟨_, hS a d t1 t2 b1 b2 hd (heq ▸ hc0), rfl⟩
  | succ m ih => have h1 := disjTokSwapClosed_shiftUp_img ih; intro a d t1 t2 b1 b2 hd ⟨c0, hc0, heq⟩; rcases h1 a d t1 t2 b1 b2 hd ⟨shiftUpTokCtxIter m c0, ⟨c0, hc0, rfl⟩, heq⟩ with ⟨c1, ⟨c2, hc2, rfl⟩, heq1⟩; exact ⟨c2, hc2, heq1⟩
theorem tailTokOracle_mapTokOracle (w : PosHomeo) (t : FanTok) (σ : TokOracle) : tailTokOracle t (mapTokOracle w σ) = mapTokOracle w (tailTokOracle (mapTok w t) σ) := by
  funext u k; unfold tailTokOracle mapTokOracle; rcases Decidable.em (u = t) with h | h; · subst h; simp
  · have hne : mapTok w u ≠ mapTok w t := fun heq => h (mapTok_inj w heq); simp [h, hne]
theorem tailTokOracle_shiftUpTokOracle (t : FanTok) (σ : TokOracle) : tailTokOracle t (shiftUpTokOracle σ) = shiftUpTokOracle (tailTokOracle (shiftUpTok t) σ) := by
  funext u k; unfold tailTokOracle shiftUpTokOracle; rcases Decidable.em (u = t) with h | h; · subst h; simp
  · have hne : shiftUpTok u ≠ shiftUpTok t := fun heq => h (shiftUpTok_inj heq); simp [h, hne]
theorem tailTokOracle_shiftTokOracle (t : FanTok) (b : Bool) (σ : TokOracle) : tailTokOracle t (shiftTokOracle t b σ) = σ := by funext u k; unfold tailTokOracle shiftTokOracle; rcases Decidable.em (u = t) with h | h <;> simp [h]
theorem tailTokOracle_comm {t u : FanTok} (hne : t ≠ u) (σ : TokOracle) : tailTokOracle t (tailTokOracle u σ) = tailTokOracle u (tailTokOracle t σ) := by
  funext v k; unfold tailTokOracle; rcases Decidable.em (v = t) with h1 | h1; · subst h1; simp [hne]
  · rcases Decidable.em (v = u) with h2 | h2 <;> simp [h1, h2]
private theorem tokConsistentWith_congr {σ1 σ2 : TokOracle} {c : TokCtx} (h : ∀ p ∈ c, ∀ k, σ1 p.1 k = σ2 p.1 k) : TokConsistentWith σ1 c ↔ TokConsistentWith σ2 c := by
  induction c generalizing σ1 σ2 with
  | nil => exact Iff.rfl
  | cons q r ih =>
    rcases q with ⟨t, b⟩; have ht := h (t, b) (List.mem_cons_self ..)
    have hR : ∀ p ∈ r, ∀ k, tailTokOracle t σ1 p.1 k = tailTokOracle t σ2 p.1 k := fun p hp k => by unfold tailTokOracle; split <;> exact h p (List.mem_cons_of_mem _ hp) _
    simp only [TokConsistentWith, ht 0, ih hR]
theorem tokConsistentWith_mapTokCtx (w : PosHomeo) (σ : TokOracle) (c : TokCtx) : TokConsistentWith (mapTokOracle w σ) c ↔ TokConsistentWith σ (mapTokCtx w c) := by
  induction c generalizing σ with | nil => exact Iff.rfl | cons p r ih => rcases p with ⟨t, b⟩; simp only [mapTokCtx, List.map, TokConsistentWith, tailTokOracle_mapTokOracle]; exact ⟨fun ⟨hb, hr⟩ => ⟨hb, (ih _).mp hr⟩, fun ⟨hb, hr⟩ => ⟨hb, (ih _).mpr hr⟩⟩
theorem tokConsistentWith_shiftUpTokCtx (σ : TokOracle) (c : TokCtx) : TokConsistentWith (shiftUpTokOracle σ) c ↔ TokConsistentWith σ (shiftUpTokCtx c) := by
  induction c generalizing σ with | nil => exact Iff.rfl | cons p r ih => rcases p with ⟨t, b⟩; simp only [shiftUpTokCtx, List.map, TokConsistentWith, tailTokOracle_shiftUpTokOracle]; exact ⟨fun ⟨hb, hr⟩ => ⟨hb, (ih _).mp hr⟩, fun ⟨hb, hr⟩ => ⟨hb, (ih _).mpr hr⟩⟩
theorem tokConsistentWith_shiftUpTokCtxIter (k : Nat) (σ : TokOracle) (c : TokCtx) : TokConsistentWith (shiftUpTokOracleIter k σ) c ↔ TokConsistentWith σ (shiftUpTokCtxIter k c) := by
  induction k generalizing σ with
  | zero => exact Iff.rfl
  | succ m ih =>
    have hcomm : ∀ (n : Nat) (τ : TokOracle), shiftUpTokOracle (shiftUpTokOracleIter n τ) = shiftUpTokOracleIter n (shiftUpTokOracle τ) := by intro n; induction n with | zero => intro _; rfl | succ r ihr => intro τ; change shiftUpTokOracle (shiftUpTokOracle (shiftUpTokOracleIter r τ)) = _; rw [ihr]; rfl
    change TokConsistentWith (shiftUpTokOracle (shiftUpTokOracleIter m σ)) c ↔ TokConsistentWith σ (shiftUpTokCtx (shiftUpTokCtxIter m c)); rw [hcomm, ih (shiftUpTokOracle σ), tokConsistentWith_shiftUpTokCtx]
theorem tokConsistentWith_mapTokCtxFn {P : FanTok → Prop} {F : FanTok → FanTok} (hG : TokMapGood P F) (σ : TokOracle) {c : TokCtx} (hc : ∀ p ∈ c, P p.1) : TokConsistentWith (pullTokOracle F σ) c ↔ TokConsistentWith σ (mapTokCtxFn F c) := by
  induction c generalizing σ with
  | nil => exact Iff.rfl
  | cons q r ih =>
    rcases q with ⟨t, b⟩; have hPt := hc (t, b) (List.mem_cons_self ..); have hPR : ∀ p ∈ r, P p.1 := fun p hp => hc p (List.mem_cons_of_mem _ hp)
    simp only [mapTokCtxFn, List.map, TokConsistentWith]
    have hTail : ∀ p ∈ r, ∀ k, tailTokOracle t (pullTokOracle F σ) p.1 k = pullTokOracle F (tailTokOracle (F t) σ) p.1 k := fun p hp k => by unfold tailTokOracle pullTokOracle; dsimp only; rcases Decidable.em (p.1 = t) with heq | heq; rw [if_pos heq, if_pos (congrArg F heq)]; rw [if_neg heq, if_neg (fun h => heq (hG.inj p.1 t (hPR p hp) hPt h))]
    rw [tokConsistentWith_congr hTail, ih (tailTokOracle (F t) σ) hPR]; rfl
theorem tokConsistentWith_popTokCtx {t : FanTok} (hwf : t.WF) {b : Bool} {c c' : TokCtx} (hpop : PopTokCtx t b c c') (σ : TokOracle) (hc : TokConsistentWith σ c) : b = σ t 0 ∧ TokConsistentWith (tailTokOracle t σ) c' := by
  induction hpop generalizing σ with
  | here _ => exact hc
  | skip u b' hd _ ih =>
    have hne := tokDisj_ne hwf hd; rcases hc with ⟨hb', hrest⟩; obtain ⟨hb, htr⟩ := ih (tailTokOracle u σ) hrest
    have hσt : tailTokOracle u σ t 0 = σ t 0 := (by unfold tailTokOracle; simp [hne]); rw [hσt] at hb; exact ⟨hb, by unfold tailTokOracle; simp [hne.symm, hb'], by rwa [tailTokOracle_comm hne] at htr⟩
theorem tokConsistentWith_append_disjKeys {cl ch : TokCtx} (hdisj : ∀ p ∈ cl, ∀ q ∈ ch, p.1 ≠ q.1) {σ : TokOracle} (hcl : TokConsistentWith σ cl) (hch : TokConsistentWith σ ch) : TokConsistentWith σ (cl ++ ch) := by
  induction cl generalizing σ with
  | nil => exact hch
  | cons p r ih =>
    rcases p with ⟨t, b⟩; rcases hcl with ⟨hb, hr⟩; refine ⟨hb, ih (fun p' hp' q hq => hdisj p' (List.mem_cons_of_mem _ hp') q hq) hr ?_⟩
    have hkeep : ∀ (xs : TokCtx) (τ : TokOracle), (∀ q ∈ xs, t ≠ q.1) → TokConsistentWith τ xs → TokConsistentWith (tailTokOracle t τ) xs := by
      intro xs; induction xs with | nil => intro _ _ _; trivial | cons q qr ihq =>
        intro τ hne ⟨hqb, hqr⟩; have htq := (hne q (List.mem_cons_self ..)).symm; exact ⟨by unfold tailTokOracle; simp [htq, hqb], by rw [tailTokOracle_comm htq]; exact ihq (tailTokOracle q.1 τ) (fun x hx => hne x (List.mem_cons_of_mem _ hx)) hqr⟩
    exact hkeep ch σ (fun q hq => hdisj (t, b) (List.mem_cons_self ..) q hq) hch
theorem lowTokPart_append (a b : TokCtx) : lowTokPart (a ++ b) = lowTokPart a ++ lowTokPart b := List.filter_append a b
theorem highTokPart_append (a b : TokCtx) : highTokPart (a ++ b) = highTokPart a ++ highTokPart b := List.filter_append a b
theorem lowTokPart_of_allTokHiLeOne {c : TokCtx} (h : AllTokHiLeOne c) : lowTokPart c = c := by
  induction c with | nil => rfl | cons p r ih => simp only [lowTokPart, List.filter, (isTokHiLeOneBool_iff p.1).mpr (h p (List.mem_cons_self ..))]; exact congrArg (p :: ·) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
theorem highTokPart_of_allTokHiLeOne {c : TokCtx} (hwf : AllTokWF c) (h : AllTokHiLeOne c) : highTokPart c = [] := by
  induction c with | nil => rfl | cons p r ih => have hp : isTokGeOneBool p.1 = false := (by cases hg : isTokGeOneBool p.1; rfl; exact False.elim (tok_hiLeOne_not_geOne (hwf p (List.mem_cons_self ..)) (h p (List.mem_cons_self ..)) ((isTokGeOneBool_iff p.1).mp hg))); simp only [highTokPart, List.filter, hp]; exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => h q (List.mem_cons_of_mem _ hq))
theorem lowTokPart_of_allTokGeOne {c : TokCtx} (hwf : AllTokWF c) (h : AllTokGeOne c) : lowTokPart c = [] := by
  induction c with | nil => rfl | cons p r ih => have hp : isTokHiLeOneBool p.1 = false := (by cases hl : isTokHiLeOneBool p.1; rfl; exact False.elim (tok_hiLeOne_not_geOne (hwf p (List.mem_cons_self ..)) ((isTokHiLeOneBool_iff p.1).mp hl) (h p (List.mem_cons_self ..)))); simp only [lowTokPart, List.filter, hp]; exact ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => h q (List.mem_cons_of_mem _ hq))
theorem highTokPart_of_allTokGeOne {c : TokCtx} (h : AllTokGeOne c) : highTokPart c = c := by
  induction c with | nil => rfl | cons p r ih => simp only [highTokPart, List.filter, (isTokGeOneBool_iff p.1).mpr (h p (List.mem_cons_self ..))]; exact congrArg (p :: ·) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))
theorem tokSwapEquiv_split_low_high {c : TokCtx} (hsp : SplitTokWF c) : TokSwapEquiv c (lowTokPart c ++ highTokPart c) := by
  induction c with
  | nil => exact TokSwapEquiv.refl []
  | cons q r ih =>
    rcases q with ⟨t, b⟩; have hq := hsp (t, b) (List.mem_cons_self ..); have hih := ih (fun p hp => hsp p (List.mem_cons_of_mem _ hp)); rcases hq.2 with hlo | hge
    · have hgeF : isTokGeOneBool t = false := (by cases hg : isTokGeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hq.1 hlo ((isTokGeOneBool_iff t).mp hg))); simp only [lowTokPart, highTokPart, List.filter, (isTokHiLeOneBool_iff t).mpr hlo, hgeF, List.cons_append]; exact tokSwapEquiv_cons (t, b) hih
    · have hloF : isTokHiLeOneBool t = false := (by cases hl : isTokHiLeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hq.1 ((isTokHiLeOneBool_iff t).mp hl) hge)); simp only [lowTokPart, highTokPart, List.filter, hloF, (isTokGeOneBool_iff t).mpr hge]
      have hpush : ∀ (ls hs : TokCtx), AllTokHiLeOne ls → TokSwapEquiv ((t, b) :: (ls ++ hs)) (ls ++ (t, b) :: hs) := by
        intro ls hs hls; induction ls with | nil => exact TokSwapEquiv.refl _ | cons x rx ihx =>
          exact tokSwapEquiv_trans (TokSwapEquiv.step (TokSwapStep.mk [] (rx ++ hs) t x.1 b x.2 (tokDisj_symm (tokDisj_of_hiLeOne_geOne (hls x (List.mem_cons_self ..)) hge))) (TokSwapEquiv.refl _)) (tokSwapEquiv_cons x (ihx (fun y hy => hls y (List.mem_cons_of_mem _ hy))))
      exact tokSwapEquiv_trans (tokSwapEquiv_cons (t, b) hih) (hpush (lowTokPart r) (highTokPart r) (fun p hp => (isTokHiLeOneBool_iff p.1).mp (List.mem_filter.mp hp).2))
theorem popTokCtx_geOne_split {t : FanTok} (hwf : t.WF) (hge : TokGeOne t) {b : Bool} {c c' : TokCtx} (hpop : PopTokCtx t b c c') : (SplitTokWF c → SplitTokWF c' ∧ lowTokPart c' = lowTokPart c ∧ PopTokCtx t b (highTokPart c) (highTokPart c')) ∧ (SplitTokWF c' → SplitTokWF c) := by
  have hloF : isTokHiLeOneBool t = false := (by cases h : isTokHiLeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hwf ((isTokHiLeOneBool_iff t).mp h) hge)); induction hpop with
  | here rest => exact ⟨fun hsp => ⟨fun p hp => hsp p (List.mem_cons_of_mem _ hp), by simp [lowTokPart, List.filter, hloF], by simp only [highTokPart, List.filter, (isTokGeOneBool_iff t).mpr hge]; exact PopTokCtx.here _⟩,
                        fun hsp p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact ⟨hwf, Or.inr hge⟩; exact hsp p hr⟩
  | skip u b' hd _ ih =>
    constructor
    · intro hsp; obtain ⟨hsp', hlow, hhigh⟩ := ih.1 (fun p hp => hsp p (List.mem_cons_of_mem _ hp)); have hu := hsp (u, b') (List.mem_cons_self ..); exact ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hu; exact hsp' p hr, by unfold lowTokPart; simp only [List.filter]; cases isTokHiLeOneBool u <;> simp [lowTokPart] at hlow ⊢ <;> exact hlow, by unfold highTokPart; simp only [List.filter]; cases isTokGeOneBool u; exact hhigh; exact PopTokCtx.skip u b' hd hhigh⟩
    · intro hsp p hp; rcases List.mem_cons.mp hp with rfl | hr; exact hsp (u, b') (List.mem_cons_self ..); exact ih.2 (fun q hq => hsp q (List.mem_cons_of_mem _ hq)) p hr
theorem popTokCtx_lift_from_highPart {t : FanTok} (hwf : t.WF) (hge : TokGeOne t) {b : Bool} {c h' : TokCtx} (hsp : SplitTokWF c) (hpop : PopTokCtx t b (highTokPart c) h') : ∃ c' : TokCtx, PopTokCtx t b c c' ∧ SplitTokWF c' ∧ lowTokPart c' = lowTokPart c ∧ highTokPart c' = h' := by
  induction c generalizing h' with
  | nil => simp [highTokPart] at hpop; cases hpop
  | cons p rest ih =>
    rcases p with ⟨u, b'⟩; have hu := hsp (u, b') (List.mem_cons_self ..); have hspR : SplitTokWF rest := fun q hq => hsp q (List.mem_cons_of_mem _ hq)
    cases hug : isTokGeOneBool u with
    | false =>
      have huhi : TokHiLeOne u := by rcases hu.2 with h1 | h2; exact h1; rw [(isTokGeOneBool_iff u).mpr h2] at hug; cases hug
      rw [show highTokPart ((u, b') :: rest) = highTokPart rest by simp [highTokPart, List.filter, hug]] at hpop; obtain ⟨rest', hpR, hspR', hlowR, hhighR⟩ := ih hspR hpop; exact ⟨(u, b') :: rest', PopTokCtx.skip u b' (tokDisj_symm (tokDisj_of_hiLeOne_geOne huhi hge)) hpR, fun q hq => by rcases List.mem_cons.mp hq with rfl | hr; exact hu; exact hspR' q hr, by simp [lowTokPart, List.filter, (isTokHiLeOneBool_iff u).mpr huhi]; exact hlowR, by simp [highTokPart, List.filter, hug]; exact hhighR⟩
    | true =>
      rw [show highTokPart ((u, b') :: rest) = (u, b') :: highTokPart rest by simp [highTokPart, List.filter, hug]] at hpop; cases hpop with
      | here => have hloF : isTokHiLeOneBool t = false := (by cases h : isTokHiLeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hwf ((isTokHiLeOneBool_iff t).mp h) hge)); exact ⟨rest, PopTokCtx.here rest, hspR, by simp [lowTokPart, List.filter, hloF], rfl⟩
      | skip _ _ hd hpopR =>
        obtain ⟨rest', hpR, hspR', hlowR, hhighR⟩ := ih hspR hpopR; have huloF : isTokHiLeOneBool u = false := by cases h : isTokHiLeOneBool u; rfl; exact False.elim (tok_hiLeOne_not_geOne hu.1 ((isTokHiLeOneBool_iff u).mp h) ((isTokGeOneBool_iff u).mp hug))
        exact ⟨(u, b') :: rest', PopTokCtx.skip u b' hd hpR, fun q hq => by rcases List.mem_cons.mp hq with rfl | hr; exact hu; exact hspR' q hr, by simp [lowTokPart, List.filter, huloF]; exact hlowR, by simp [highTokPart, List.filter, hug]; exact hhighR⟩
theorem popTokCtx_hiLeOne_split {t : FanTok} (hwf : t.WF) (hhi : TokHiLeOne t) {b : Bool} {c c' : TokCtx} (hpop : PopTokCtx t b c c') : (SplitTokWF c → SplitTokWF c' ∧ highTokPart c' = highTokPart c ∧ PopTokCtx t b (lowTokPart c) (lowTokPart c')) ∧ (SplitTokWF c' → SplitTokWF c) := by
  have hgeF : isTokGeOneBool t = false := (by cases h : isTokGeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hwf hhi ((isTokGeOneBool_iff t).mp h))); induction hpop with
  | here rest => exact ⟨fun hsp => ⟨fun p hp => hsp p (List.mem_cons_of_mem _ hp), by simp [highTokPart, List.filter, hgeF], by simp only [lowTokPart, List.filter, (isTokHiLeOneBool_iff t).mpr hhi]; exact PopTokCtx.here _⟩,
                        fun hsp p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact ⟨hwf, Or.inl hhi⟩; exact hsp p hr⟩
  | skip u b' hd _ ih =>
    constructor
    · intro hsp; obtain ⟨hsp', hhigh, hlow⟩ := ih.1 (fun p hp => hsp p (List.mem_cons_of_mem _ hp)); have hu := hsp (u, b') (List.mem_cons_self ..); exact ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hu; exact hsp' p hr, by unfold highTokPart; simp only [List.filter]; cases isTokGeOneBool u <;> simp [highTokPart] at hhigh ⊢ <;> exact hhigh, by unfold lowTokPart; simp only [List.filter]; cases isTokHiLeOneBool u; exact hlow; exact PopTokCtx.skip u b' hd hlow⟩
    · intro hsp p hp; rcases List.mem_cons.mp hp with rfl | hr; exact hsp (u, b') (List.mem_cons_self ..); exact ih.2 (fun q hq => hsp q (List.mem_cons_of_mem _ hq)) p hr
theorem popTokCtx_lift_from_lowPart {t : FanTok} (hwf : t.WF) (hhi : TokHiLeOne t) {b : Bool} {c l' : TokCtx} (hsp : SplitTokWF c) (hpop : PopTokCtx t b (lowTokPart c) l') : ∃ c' : TokCtx, PopTokCtx t b c c' ∧ SplitTokWF c' ∧ highTokPart c' = highTokPart c ∧ lowTokPart c' = l' := by
  induction c generalizing l' with
  | nil => simp [lowTokPart] at hpop; cases hpop
  | cons p rest ih =>
    rcases p with ⟨u, b'⟩; have hu := hsp (u, b') (List.mem_cons_self ..); have hspR : SplitTokWF rest := fun q hq => hsp q (List.mem_cons_of_mem _ hq)
    cases hul : isTokHiLeOneBool u with
    | false =>
      have huge : TokGeOne u := by rcases hu.2 with h1 | h2; rw [(isTokHiLeOneBool_iff u).mpr h1] at hul; cases hul; exact h2
      rw [show lowTokPart ((u, b') :: rest) = lowTokPart rest by simp [lowTokPart, List.filter, hul]] at hpop; obtain ⟨rest', hpR, hspR', hhighR, hlowR⟩ := ih hspR hpop; exact ⟨(u, b') :: rest', PopTokCtx.skip u b' (tokDisj_of_hiLeOne_geOne hhi huge) hpR, fun q hq => by rcases List.mem_cons.mp hq with rfl | hr; exact hu; exact hspR' q hr, by simp [highTokPart, List.filter, (isTokGeOneBool_iff u).mpr huge]; exact hhighR, by simp [lowTokPart, List.filter, hul]; exact hlowR⟩
    | true =>
      rw [show lowTokPart ((u, b') :: rest) = (u, b') :: lowTokPart rest by simp [lowTokPart, List.filter, hul]] at hpop; cases hpop with
      | here => have hgeF : isTokGeOneBool t = false := (by cases h : isTokGeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hwf hhi ((isTokGeOneBool_iff t).mp h))); exact ⟨rest, PopTokCtx.here rest, hspR, by simp [highTokPart, List.filter, hgeF], rfl⟩
      | skip _ _ hd hpopR =>
        obtain ⟨rest', hpR, hspR', hhighR, hlowR⟩ := ih hspR hpopR; have hugeF : isTokGeOneBool u = false := by cases h : isTokGeOneBool u; rfl; exact False.elim (tok_hiLeOne_not_geOne hu.1 ((isTokHiLeOneBool_iff u).mp hul) ((isTokGeOneBool_iff u).mp h))
        exact ⟨(u, b') :: rest', PopTokCtx.skip u b' hd hpR, fun q hq => by rcases List.mem_cons.mp hq with rfl | hr; exact hu; exact hspR' q hr, by simp [highTokPart, List.filter, hugeF]; exact hhighR, by simp [lowTokPart, List.filter, hul]; exact hlowR⟩
theorem disjTokSwapClosed_split_pred {Low High : TokCtx → Prop} (hL : DisjTokSwapClosed Low) (hH : DisjTokSwapClosed High) : DisjTokSwapClosed (fun c => SplitTokWF c ∧ Low (lowTokPart c) ∧ High (highTokPart c)) := by
  intro a d t1 t2 b1 b2 hd ⟨hsp, hlow, hhigh⟩; refine ⟨fun p hp => by
    rcases List.mem_append.mp hp with ha | hrest; exact hsp p (List.mem_append_left _ ha)
    rcases List.mem_cons.mp hrest with rfl | hr1; exact hsp (t2, b2) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    rcases List.mem_cons.mp hr1 with rfl | hr2; exact hsp (t1, b1) (List.mem_append_right _ (List.mem_cons_self ..))
    exact hsp p (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr2))), ?_, ?_⟩
  · rw [lowTokPart_append] at hlow ⊢; unfold lowTokPart at hlow ⊢; simp only [List.filter] at hlow ⊢
    cases h1l : isTokHiLeOneBool t1 <;> cases h2l : isTokHiLeOneBool t2 <;> simp only [h1l, h2l] at hlow ⊢; { exact hlow }; { exact hlow }; { exact hlow }; { exact hL (lowTokPart a) (lowTokPart d) t1 t2 b1 b2 hd hlow }
  · rw [highTokPart_append] at hhigh ⊢; unfold highTokPart at hhigh ⊢; simp only [List.filter] at hhigh ⊢
    cases h1g : isTokGeOneBool t1 <;> cases h2g : isTokGeOneBool t2 <;> simp only [h1g, h2g] at hhigh ⊢; { exact hhigh }; { exact hhigh }; { exact hhigh }; { exact hH (highTokPart a) (highTokPart d) t1 t2 b1 b2 hd hhigh }
theorem tokSwapEquiv_shiftUpTokCtx_back {c c0 : TokCtx} (heq : TokSwapEquiv (shiftUpTokCtx c0) c) : ∃ c0', TokSwapEquiv c0 c0' ∧ c = shiftUpTokCtx c0' := tokSwapEquiv_mapTokCtxFn_back (P := fun _ => True) (F := shiftUpTok) (fun a b _ _ => shiftUpTok_disj_iff a b) (fun _ _ => trivial) heq
theorem tokSwapEquiv_splitTokWF {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : SplitTokWF c1 ↔ SplitTokWF c2 := ⟨fun h p hp => h p ((tokSwapEquiv_mem_iff heq p).mpr hp), fun h p hp => h p ((tokSwapEquiv_mem_iff heq p).mp hp)⟩
theorem tokSwapEquiv_lowTokPart {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : TokSwapEquiv (lowTokPart c1) (lowTokPart c2) := by
  induction heq with | refl _ => exact TokSwapEquiv.refl _ | step hs _ ih => cases hs with | mk a d t1 t2 b1 b2 hd =>
    rw [lowTokPart_append] at ih ⊢; unfold lowTokPart at ih ⊢; simp only [List.filter] at ih ⊢; cases h1 : isTokHiLeOneBool t1 <;> cases h2 : isTokHiLeOneBool t2 <;> simp only [h1, h2] at ih ⊢; { exact ih }; { exact ih }; { exact ih }; { exact TokSwapEquiv.step (TokSwapStep.mk (lowTokPart a) (lowTokPart d) t1 t2 b1 b2 hd) ih }
theorem tokSwapEquiv_highTokPart {c1 c2 : TokCtx} (heq : TokSwapEquiv c1 c2) : TokSwapEquiv (highTokPart c1) (highTokPart c2) := by
  induction heq with | refl _ => exact TokSwapEquiv.refl _ | step hs _ ih => cases hs with | mk a d t1 t2 b1 b2 hd =>
    rw [highTokPart_append] at ih ⊢; unfold highTokPart at ih ⊢; simp only [List.filter] at ih ⊢; cases h1 : isTokGeOneBool t1 <;> cases h2 : isTokGeOneBool t2 <;> simp only [h1, h2] at ih ⊢; { exact ih }; { exact ih }; { exact ih }; { exact TokSwapEquiv.step (TokSwapStep.mk (highTokPart a) (highTokPart d) t1 t2 b1 b2 hd) ih }
theorem tokConsistentWith_tokSwapStep {σ : TokOracle} {c1 c2 : TokCtx} (hwf : AllTokWF c1) (hs : TokSwapStep c1 c2) : TokConsistentWith σ c1 → TokConsistentWith σ c2 := by
  cases hs with
  | mk a d t1 t2 b1 b2 hd =>
    have hne := tokDisj_ne (hwf (t1, b1) (List.mem_append_right _ (List.mem_cons_self ..))) hd; clear hwf; induction a generalizing σ with
    | nil => intro ⟨h1, h2, hd'⟩; have h2' : b2 = σ t2 0 := by unfold tailTokOracle at h2; simp [hne.symm] at h2; exact h2
             exact ⟨h2', by unfold tailTokOracle; simp [hne, h1], by rw [tailTokOracle_comm hne]; exact hd'⟩
    | cons p r ih => rcases p with ⟨u, bu⟩; intro ⟨hbu, hrest⟩; exact ⟨hbu, ih hrest⟩
theorem tokConsistentWith_tokSwapEquiv {σ : TokOracle} {c1 c2 : TokCtx} (hwf : AllTokWF c1) (heq : TokSwapEquiv c1 c2) : TokConsistentWith σ c1 ↔ TokConsistentWith σ c2 := by
  have hfwd : ∀ {x y : TokCtx}, AllTokWF x → TokSwapEquiv x y → TokConsistentWith σ x → TokConsistentWith σ y := by intro x y hx h; induction h with | refl _ => exact id | step hs _ ih => intro hcx; exact ih (fun p hp => hx p ((tokSwapStep_mem_iff hs p).mpr hp)) (tokConsistentWith_tokSwapStep hx hs hcx)
  exact ⟨hfwd hwf heq, hfwd ((tokSwapEquiv_allTokWF heq).mp hwf) (tokSwapEquiv_symm heq)⟩
theorem tokConsistentWith_mapTokCtxFn_inj {P : FanTok → Prop} {F : FanTok → FanTok} (hinj : ∀ a b, P a → P b → F a = F b → a = b) (σ : TokOracle) {c : TokCtx} (hc : ∀ p ∈ c, P p.1) : TokConsistentWith (pullTokOracle F σ) c ↔ TokConsistentWith σ (mapTokCtxFn F c) := by
  induction c generalizing σ with
  | nil => exact Iff.rfl
  | cons q r ih =>
    rcases q with ⟨t, b⟩; have hPt := hc (t, b) (List.mem_cons_self ..); have hPR : ∀ p ∈ r, P p.1 := fun p hp => hc p (List.mem_cons_of_mem _ hp)
    simp only [mapTokCtxFn, List.map, TokConsistentWith]
    have hTail : ∀ p ∈ r, ∀ k, tailTokOracle t (pullTokOracle F σ) p.1 k = pullTokOracle F (tailTokOracle (F t) σ) p.1 k := fun p hp k => by unfold tailTokOracle pullTokOracle; dsimp only; rcases Decidable.em (p.1 = t) with heq | heq; rw [if_pos heq, if_pos (congrArg F heq)]; rw [if_neg heq, if_neg (fun h => heq (hinj p.1 t (hPR p hp) hPt h))]
    rw [tokConsistentWith_congr hTail, ih (tailTokOracle (F t) σ) hPR]; rfl
theorem tokSwapEquiv_partition_by_pred (pred : FanTok → Bool) {c : TokCtx} (hdisj : ∀ p ∈ c, ∀ q ∈ c, pred p.1 = false → pred q.1 = true → TokDisj p.1 q.1) : TokSwapEquiv c (c.filter (fun p => !pred p.1) ++ c.filter (fun p => pred p.1)) := by
  induction c with
  | nil => exact TokSwapEquiv.refl []
  | cons q r ih =>
    rcases q with ⟨t, b⟩; have hih := ih (fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)); cases hp : pred t with
    | false => simp only [List.filter, hp, Bool.not_false, List.cons_append]; exact tokSwapEquiv_cons (t, b) hih
    | true =>
      simp only [List.filter, hp, Bool.not_true]
      have hpush : ∀ (ls hs : TokCtx), (∀ x ∈ ls, TokDisj x.1 t) → TokSwapEquiv ((t, b) :: (ls ++ hs)) (ls ++ (t, b) :: hs) := by
        intro ls hs hls; induction ls with | nil => exact TokSwapEquiv.refl _ | cons x rx ihx =>
          exact tokSwapEquiv_trans (TokSwapEquiv.step (TokSwapStep.mk [] (rx ++ hs) t x.1 b x.2 (tokDisj_symm (hls x (List.mem_cons_self ..)))) (TokSwapEquiv.refl _)) (tokSwapEquiv_cons x (ihx (fun y hy => hls y (List.mem_cons_of_mem _ hy))))
      refine tokSwapEquiv_trans (tokSwapEquiv_cons (t, b) hih) (hpush _ _ fun x hx => ?_); have hxm := List.mem_filter.mp hx; exact hdisj x (List.mem_cons_of_mem _ hxm.1) (t, b) (List.mem_cons_self ..) (by cases h : pred x.1; rfl; simp [h] at hxm) hp
theorem append_eq_shiftUpTokCtx {a b c0 : TokCtx} (h : a ++ b = shiftUpTokCtx c0) : ∃ a0 b0, c0 = a0 ++ b0 ∧ a = shiftUpTokCtx a0 ∧ b = shiftUpTokCtx b0 := by
  induction a generalizing c0 with
  | nil => exact ⟨[], c0, rfl, rfl, h⟩
  | cons p r ih => cases c0 with | nil => simp [shiftUpTokCtx] at h | cons q s => simp only [List.cons_append, shiftUpTokCtx, List.map, List.cons.injEq] at h; obtain ⟨a0, b0, rfl, ha, hb⟩ := ih h.2; exact ⟨q :: a0, b0, rfl, by simp only [shiftUpTokCtx, List.map, h.1, ha], hb⟩
theorem mapTokCtxFn_outTokMap_conjBetaMap (p B w : PosHomeo) (c : TokCtx) : mapTokCtxFn (outTokMap (conjBetaMap p B w)) c = mapTokCtx p (mapTokCtxFn (outTokMap (subIntvBetaMap B w)) (mapTokCtx p.inv c)) := by
  induction c with | nil => rfl | cons q r ih => rcases q with ⟨⟨f, e⟩, b⟩; simp only [mapTokCtxFn, mapTokCtx, List.map, outTokMap, conjBetaMap, mapTok, bwdIntv, show mapIntv p (mapIntv p.inv f) = f from mapIntv_bwdIntv p f]; exact congrArg _ ih
theorem tokMapGood_outTokMap_fullOutMap (outD : PortEndpoint → Nat) (outPath : PortEndpoint → PosHomeo) (B w : PosHomeo) (ep : PortEndpoint) : TokMapGood (fun t => t.fan.WF ∧ SplitIntvLevels (outD ep) t.eff) (outTokMap (liftIntvMapIter (outD ep) (conjBetaMap (outPath ep) B w))) := tokMapGood_outTokMap (intvMapGood_liftIntvMapIter (outD ep) (outPath ep) B w)
theorem mapTokCtx_shiftUpTokCtxIter_gen (w : PosHomeo) (ks kd : Nat) {P : FanTok → Prop} (hT : ∀ t : FanTok, P t → mapTok w (shiftUpTokIter ks t) = shiftUpTokIter kd t) {cl : TokCtx} (hP : ∀ p ∈ cl, P p.1) : mapTokCtx w (shiftUpTokCtxIter ks cl) = shiftUpTokCtxIter kd cl := by
  induction cl with
  | nil => have h0 : ∀ n, shiftUpTokCtxIter n [] = [] := fun n => by induction n with | zero => rfl | succ _ ih => simp [shiftUpTokCtxIter, shiftUpTokCtx, ih]
           rw [h0 ks, h0 kd]; rfl
  | cons p r ih =>
    rcases p with ⟨t, b⟩; have hcons : ∀ n (t0 : FanTok) (b0 : Bool) (xs : TokCtx), shiftUpTokCtxIter n ((t0, b0) :: xs) = (shiftUpTokIter n t0, b0) :: shiftUpTokCtxIter n xs := by intro n t0 b0 xs; induction n with | zero => rfl | succ _ ihm => simp [shiftUpTokCtxIter, shiftUpTokIter, shiftUpTokCtx, ihm]
    rw [hcons ks, hcons kd]; simp only [mapTokCtx, List.map, hT t (hP (t, b) (List.mem_cons_self ..))]; exact congrArg _ (ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)))
theorem mapTokCtx_split_preserves_gen (w : PosHomeo) (ks kd : Nat) (hkd : 1 ≤ kd) {P : FanTok → Prop} (hT : ∀ t : FanTok, P t → mapTok w (shiftUpTokIter ks t) = shiftUpTokIter kd t) {c cl : TokCtx} (hsp : SplitTokWF c) (hPcl : ∀ p ∈ cl, P p.1) (hhi : highTokPart c = shiftUpTokCtxIter ks cl) (hlowMap : AllTokHiLeOne (mapTokCtx w (lowTokPart c))) : SplitTokWF (mapTokCtx w c) ∧ lowTokPart (mapTokCtx w c) = mapTokCtx w (lowTokPart c) ∧ highTokPart (mapTokCtx w c) = shiftUpTokCtxIter kd cl := by
  have hmap_ge : ∀ p ∈ highTokPart c, TokGeOne (mapTok w p.1) := by intro p hp; rw [hhi] at hp; have hmem : (mapTok w p.1, p.2) ∈ mapTokCtx w (shiftUpTokCtxIter ks cl) := List.mem_map.mpr ⟨p, hp, rfl⟩; rw [mapTokCtx_shiftUpTokCtxIter_gen w ks kd hT hPcl] at hmem; obtain ⟨kd', rfl⟩ : ∃ kd', kd = kd' + 1 := ⟨kd - 1, by omega⟩; exact shiftUpTokCtxIter_allTokGeOne kd' cl _ hmem
  have hgen : ∀ (xs : TokCtx), SplitTokWF xs → (∀ p ∈ lowTokPart xs, TokHiLeOne (mapTok w p.1)) → (∀ p ∈ highTokPart xs, TokGeOne (mapTok w p.1)) → SplitTokWF (mapTokCtx w xs) ∧ lowTokPart (mapTokCtx w xs) = mapTokCtx w (lowTokPart xs) ∧ highTokPart (mapTokCtx w xs) = mapTokCtx w (highTokPart xs) := by
    intro xs; induction xs with
    | nil => intro _ _ _; exact ⟨(fun _ h => nomatch h), rfl, rfl⟩
    | cons p rest ih =>
      intro hspX hlm hhm; rcases p with ⟨t, b⟩; have htsp := hspX (t, b) (List.mem_cons_self ..)
      obtain ⟨hspM, hlowM, hhighM⟩ := ih (fun q hq => hspX q (List.mem_cons_of_mem _ hq))
        (fun q hq => hlm q (by unfold lowTokPart; simp only [List.filter]; cases isTokHiLeOneBool t; exact hq; exact List.mem_cons_of_mem _ hq))
        (fun q hq => hhm q (by unfold highTokPart; simp only [List.filter]; cases isTokGeOneBool t; exact hq; exact List.mem_cons_of_mem _ hq))
      rcases htsp.2 with htlo | htge
      · have htloT := (isTokHiLeOneBool_iff t).mpr htlo; have htgeF : isTokGeOneBool t = false := by cases hg : isTokGeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne htsp.1 htlo ((isTokGeOneBool_iff t).mp hg))
        have hmwLo := hlm (t, b) (by simp [lowTokPart, List.filter, htloT]); have hmwGeF : isTokGeOneBool (mapTok w t) = false := by cases hg : isTokGeOneBool (mapTok w t); rfl; exact False.elim (tok_hiLeOne_not_geOne (mapTok_wf w htsp.1) hmwLo ((isTokGeOneBool_iff _).mp hg))
        exact ⟨fun q hq => by rcases List.mem_cons.mp hq with rfl | hr; exact ⟨mapTok_wf w htsp.1, Or.inl hmwLo⟩; exact hspM q hr, by simp only [mapTokCtx, List.map, lowTokPart, List.filter, htloT, (isTokHiLeOneBool_iff _).mpr hmwLo]; exact congrArg _ hlowM, by simp only [mapTokCtx, List.map, highTokPart, List.filter, htgeF, hmwGeF]; exact hhighM⟩
      · have htgeT := (isTokGeOneBool_iff t).mpr htge; have htloF : isTokHiLeOneBool t = false := by cases hl : isTokHiLeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne htsp.1 ((isTokHiLeOneBool_iff t).mp hl) htge)
        have hmwGe := hhm (t, b) (by simp [highTokPart, List.filter, htgeT]); have hmwLoF : isTokHiLeOneBool (mapTok w t) = false := by cases hl : isTokHiLeOneBool (mapTok w t); rfl; exact False.elim (tok_hiLeOne_not_geOne (mapTok_wf w htsp.1) ((isTokHiLeOneBool_iff _).mp hl) hmwGe)
        exact ⟨fun q hq => by rcases List.mem_cons.mp hq with rfl | hr; exact ⟨mapTok_wf w htsp.1, Or.inr hmwGe⟩; exact hspM q hr, by simp only [mapTokCtx, List.map, lowTokPart, List.filter, htloF, hmwLoF]; exact hlowM, by simp only [mapTokCtx, List.map, highTokPart, List.filter, htgeT, (isTokGeOneBool_iff _).mpr hmwGe]; exact congrArg _ hhighM⟩
  have h1 := hgen c hsp (fun p hp => hlowMap (mapTok w p.1, p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)) hmap_ge; exact ⟨h1.1, h1.2.1, by rw [h1.2.2, hhi, mapTokCtx_shiftUpTokCtxIter_gen w ks kd hT hPcl]⟩
def interleaveTokLowHigh : TokCtx → TokCtx → TokCtx | [], _ => [] | (t, b) :: rest, hiSrc => if isTokHiLeOneBool t then (t, b) :: interleaveTokLowHigh rest hiSrc else match hiSrc with | [] => [] | h :: hiRest => h :: interleaveTokLowHigh rest hiRest
theorem interleaveTokLowHigh_spec {F : FanIntv → FanIntv} {c hiSrc : TokCtx} (hsp : SplitTokWF c) (hHiWF : AllTokWF hiSrc) (hHiGe : AllTokGeOne hiSrc) (hHiEq : highTokPart c = mapTokCtxFn (outTokMap (liftIntvMap F)) hiSrc) :
    let c0 := interleaveTokLowHigh c hiSrc; SplitTokWF c0 ∧ lowTokPart c0 = lowTokPart c ∧ highTokPart c0 = hiSrc ∧ mapTokCtxFn (outTokMap (liftIntvMap F)) c0 = c := by
  induction c generalizing hiSrc with
  | nil => cases hiSrc with | nil => exact ⟨(fun _ h => nomatch h), rfl, rfl, rfl⟩ | cons _ _ => simp [highTokPart, mapTokCtxFn] at hHiEq
  | cons q rest ih =>
    rcases q with ⟨t, b⟩; have hqsp := hsp (t, b) (List.mem_cons_self ..); have hspR : SplitTokWF rest := fun p hp => hsp p (List.mem_cons_of_mem _ hp)
    cases htl : isTokHiLeOneBool t with
    | true =>
      have htlo := (isTokHiLeOneBool_iff t).mp htl; have htgeF : isTokGeOneBool t = false := by cases hg : isTokGeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne hqsp.1 htlo ((isTokGeOneBool_iff t).mp hg))
      obtain ⟨hsp0, hlo0, hhi0, hmap0⟩ := ih hspR hHiWF hHiGe (by simpa [highTokPart, List.filter, htgeF] using hHiEq); have hc0 : interleaveTokLowHigh ((t, b) :: rest) hiSrc = (t, b) :: interleaveTokLowHigh rest hiSrc := by change (if isTokHiLeOneBool t then (t, b) :: interleaveTokLowHigh rest hiSrc else _) = _; rw [if_pos htl]
      dsimp only; rw [hc0]; exact ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact hqsp; exact hsp0 p hr, by simp only [lowTokPart, List.filter, htl]; exact congrArg _ hlo0, by simp only [highTokPart, List.filter, htgeF]; exact hhi0, by simp only [mapTokCtxFn, List.map, outTokMap_liftIntvMap_of_hiLeOne F htlo.2]; exact congrArg _ hmap0⟩
    | false =>
      have htge : TokGeOne t := by rcases hqsp.2 with h1 | h2; rw [(isTokHiLeOneBool_iff t).mpr h1] at htl; cases htl; exact h2
      cases hiSrc with
      | nil => simp [highTokPart, List.filter, (isTokGeOneBool_iff t).mpr htge, mapTokCtxFn] at hHiEq
      | cons h hiRest =>
        rcases h with ⟨H, bh⟩; simp only [highTokPart, List.filter, (isTokGeOneBool_iff t).mpr htge, mapTokCtxFn, List.map, List.cons.injEq, Prod.mk.injEq] at hHiEq; rcases hHiEq with ⟨⟨htH, rfl⟩, hHiR⟩
        have hHWF := hHiWF (H, b) (List.mem_cons_self ..); have hHGe := hHiGe (H, b) (List.mem_cons_self ..); have hHloF : isTokHiLeOneBool H = false := by cases hl : isTokHiLeOneBool H; rfl; exact False.elim (tok_hiLeOne_not_geOne hHWF ((isTokHiLeOneBool_iff H).mp hl) hHGe)
        obtain ⟨hsp0, hlo0, hhi0, hmap0⟩ := ih hspR (fun p hp => hHiWF p (List.mem_cons_of_mem _ hp)) (fun p hp => hHiGe p (List.mem_cons_of_mem _ hp)) hHiR; have hc0 : interleaveTokLowHigh ((t, b) :: rest) ((H, b) :: hiRest) = (H, b) :: interleaveTokLowHigh rest hiRest := by change (if isTokHiLeOneBool t then _ else (H, b) :: interleaveTokLowHigh rest hiRest) = _; rw [if_neg (by rw [htl]; decide)]
        dsimp only; rw [hc0]; exact ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact ⟨hHWF, Or.inr hHGe⟩; exact hsp0 p hr, by simp only [lowTokPart, List.filter, hHloF, htl]; exact hlo0, by simp only [highTokPart, List.filter, (isTokGeOneBool_iff H).mpr hHGe]; exact congrArg _ hhi0, by simp only [mapTokCtxFn, List.map, htH]; exact congrArg _ hmap0⟩
theorem mapTokCtxFn_outLift_parts {k : Nat} {F : FanIntv → FanIntv} (hG : IntvMapGood (SplitIntvLevels k) F) {c : TokCtx} (hsp : SplitTokWF c) (hlev : AllEffSplitLevels (k + 1) c) : SplitTokWF (mapTokCtxFn (outTokMap (liftIntvMap F)) c) ∧ lowTokPart (mapTokCtxFn (outTokMap (liftIntvMap F)) c) = lowTokPart c ∧ highTokPart (mapTokCtxFn (outTokMap (liftIntvMap F)) c) = mapTokCtxFn (outTokMap (liftIntvMap F)) (highTokPart c) := by
  induction c with
  | nil => exact ⟨(fun _ h => nomatch h), rfl, rfl⟩
  | cons q r ih =>
    rcases q with ⟨t, b⟩; have ht := hsp (t, b) (List.mem_cons_self ..); have htl := hlev (t, b) (List.mem_cons_self ..)
    obtain ⟨hspR, hloR, hhiR⟩ := ih (fun p hp => hsp p (List.mem_cons_of_mem _ hp)) (fun p hp => hlev p (List.mem_cons_of_mem _ hp)); rcases ht.2 with h1 | hge
    · have htgF : isTokGeOneBool t = false := by cases hg : isTokGeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne ht.1 h1 ((isTokGeOneBool_iff t).mp hg))
      exact ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; dsimp only; rw [outTokMap_liftIntvMap_of_hiLeOne F h1.2]; exact ⟨ht.1, Or.inl h1⟩; exact hspR p hr, by simp only [mapTokCtxFn, lowTokPart, List.map, List.filter, outTokMap_liftIntvMap_of_hiLeOne F h1.2, (isTokHiLeOneBool_iff t).mpr h1]; exact congrArg _ hloR, by simp only [mapTokCtxFn, highTokPart, List.map, List.filter, outTokMap_liftIntvMap_of_hiLeOne F h1.2, htgF]; exact hhiR⟩
    · have htlF : isTokHiLeOneBool t = false := by cases hl : isTokHiLeOneBool t; rfl; exact False.elim (tok_hiLeOne_not_geOne ht.1 ((isTokHiLeOneBool_iff t).mp hl) hge)
      have hspU : SplitIntvLevels k (unshiftIntv t.eff) := by rcases htl.2 with hloE | ⟨_, hsu⟩; exact False.elim (intv_hiLeOne_not_geOne ht.1.2 hloE hge.2); exact hsu
      let t' : FanTok := ⟨t.fan, shiftUpIntv (F (unshiftIntv t.eff))⟩; have ht'WF : t'.WF := ⟨ht.1.1, shiftUpIntv_wf (hG.wf _ hspU)⟩; have ht'Ge : TokGeOne t' := ⟨hge.1, shiftUpIntv_geOne _⟩; have ht'lF : isTokHiLeOneBool ⟨t.fan, shiftUpIntv (F (unshiftIntv t.eff))⟩ = false := by cases hl : isTokHiLeOneBool t'; rfl; exact False.elim (tok_hiLeOne_not_geOne ht'WF ((isTokHiLeOneBool_iff t').mp hl) ht'Ge)
      have ht'gT : isTokGeOneBool ⟨t.fan, shiftUpIntv (F (unshiftIntv t.eff))⟩ = true := (isTokGeOneBool_iff t').mpr ht'Ge
      exact ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; dsimp only; rw [outTokMap_liftIntvMap_of_geOne F ht.1.2 hge.2]; exact ⟨ht'WF, Or.inr ht'Ge⟩; exact hspR p hr, by simp only [mapTokCtxFn, lowTokPart, List.map, List.filter, outTokMap_liftIntvMap_of_geOne F ht.1.2 hge.2, ht'lF, htlF]; exact hloR, by simp only [mapTokCtxFn, highTokPart, List.map, List.filter, outTokMap_liftIntvMap_of_geOne F ht.1.2 hge.2, ht'gT, (isTokGeOneBool_iff t).mpr hge]; exact congrArg _ hhiR⟩
/-! ### Part 2.2: `UnifiedTokCtxCert`, `FanTokNetCert`, `FanStepEdge`, `FanPathAvoid`,
                  `NBH1FlowInv`, & `GlobalNBH1NetCert` / `GlobalNBH1NetInv` -/
structure UnifiedTokCtxCert (net : OpNet) where
  Valid      : PortEndpoint → TokCtx → Prop
  eff        : Nat → FanIntv
  effWF      : ∀ nd ∈ net.nodes, isFanTag nd.tag → (eff nd.id).WF
  wfCtx      : ∀ ep c, Valid ep c → AllTokWF c
  swapClosed : ∀ ep, DisjTokSwapClosed (Valid ep)
  wireLaw    : ∀ e ∈ net.wires, ∀ c : TokCtx, Valid e.src c ↔ Valid e.dst (mapTokCtx e.weight c)
  fanLaw     : ∀ nd ∈ net.nodes, isFanTag nd.tag → TokFanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) ⟨nd.fanIntv, eff nd.id⟩ Valid
  appLaw     : ∀ nd ∈ net.nodes, nd.tag = .negTag .app → (∀ c, Valid (.node nd.id .p1) c ↔ Valid (.node nd.id .p0) c) ∧ (∀ c, Valid (.node nd.id .p2) c ↔ Valid (.node nd.id .p0) c)
  lamLaw     : ∀ nd ∈ net.nodes, nd.tag = .posTag .lam → (∀ c, Valid (.node nd.id .p2) c ↔ ∃ c0, Valid (.node nd.id .p0) c0 ∧ c = shiftUpTokCtx c0) ∧ ∃ Low : TokCtx → Prop, (∀ cl, Low cl → AllTokHiLeOne cl ∧ AllTokWF cl) ∧ DisjTokSwapClosed Low ∧ (∀ σ : TokOracle, ∃ cl, TokConsistentWith σ cl ∧ Low cl) ∧ (∀ c, Valid (.node nd.id .p1) c ↔ SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ Valid (.node nd.id .p0) c0)
  realizable : ∀ nd ∈ net.nodes, ∀ sl : PortSlot, ∀ σ : TokOracle, ∃ c : TokCtx, TokConsistentWith σ c ∧ Valid (.node nd.id sl) c
theorem unifiedTok_tok_disjOrEq {net : OpNet} (U : UnifiedTokCtxCert net) {u v : OpNode} {em : OpWire} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires) (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg) (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0) : mapTok em.weight ⟨u.fanIntv, U.eff u.id⟩ = ⟨v.fanIntv, U.eff v.id⟩ ∨ TokDisj (mapTok em.weight ⟨u.fanIntv, U.eff u.id⟩) ⟨v.fanIntv, U.eff v.id⟩ := by
  obtain ⟨c0, _, hc0⟩ := U.realizable u hu .p0 (fun _ _ => false); obtain ⟨bu, cu, hpopU, _⟩ := (U.fanLaw u hu (Or.inl hut) c0).mp hc0; have hcV : U.Valid (.node v.id .p0) (mapTokCtx em.weight c0) := by have hw := (U.wireLaw em hem c0).mp; rw [hsrc, hdst] at hw; exact hw hc0
  obtain ⟨bv, cv, hpopV, _⟩ := (U.fanLaw v hv (Or.inr hvt) (mapTokCtx em.weight c0)).mp hcV; exact popTokCtx_disjOrEq (popTokCtx_mapTokCtx em.weight hpopU) hpopV
structure FanTokNetCert (net : OpNet) where
  freshWF : OpNetFreshWF net
  pol     : PortEndpoint → Bool
  polRoot : pol .root = false
  polNode : ∀ nd ∈ net.nodes, ∀ sl : PortSlot, pol (.node nd.id sl) = isPosPort nd.tag sl
  polWire : ∀ e ∈ net.wires, pol e.src = true ∧ pol e.dst = false
  U       : UnifiedTokCtxCert net
/-- **CARTIER-FOATA `FanTok`-ANNOTATED NET FLOW STEP (`FanStepEdge`)**:
    Single forward flow step on `net` preserving `G.U.Valid` across wires, `TokSwapEquiv`
    re-orderings, `app`, `lam` exit (`genX`), and matched `dupPos`/`dupNeg` fan gates! -/
inductive FanStepEdge (net : OpNet) (G : FanTokNetCert net) : PortEndpoint → TokCtx → PortEndpoint → TokCtx → PosHomeo → Prop
  | wire (e : OpWire) (he : e ∈ net.wires) (c : TokCtx) (hval : G.U.Valid e.src c) : FanStepEdge net G e.src c e.dst (mapTokCtx e.weight c) e.weight
  | swap (ep : PortEndpoint) {c1 c2 : TokCtx} (hval : G.U.Valid ep c1) (hsw : TokSwapEquiv c1 c2) : FanStepEdge net G ep c1 ep c2 PosHomeo.id
  | app0 (nd : OpNode) (hnd : nd ∈ net.nodes) (ht : nd.tag = .negTag .app) (c : TokCtx) (hval : G.U.Valid (.node nd.id .p0) c) : FanStepEdge net G (.node nd.id .p0) c (.node nd.id .p2) c PosHomeo.id
  | app1 (nd : OpNode) (hnd : nd ∈ net.nodes) (ht : nd.tag = .negTag .app) (c : TokCtx) (hval : G.U.Valid (.node nd.id .p1) c) : FanStepEdge net G (.node nd.id .p1) c (.node nd.id .p2) c PosHomeo.id
  | lamOut (nd : OpNode) (hnd : nd ∈ net.nodes) (ht : nd.tag = .posTag .lam) (c0 : TokCtx) (hval : G.U.Valid (.node nd.id .p0) c0) : FanStepEdge net G (.node nd.id .p2) (shiftUpTokCtx c0) (.node nd.id .p0) c0 genX
  | dupPos (nd : OpNode) (hnd : nd ∈ net.nodes) (ht : nd.tag = .posTag .dupPos) (b : Bool) {c1 c2 : TokCtx} (hpop : PopTokCtx ⟨nd.fanIntv, G.U.eff nd.id⟩ b c2 c1) (hval : G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) c1) : FanStepEdge net G (if b then .node nd.id .p2 else .node nd.id .p1) c1 (.node nd.id .p0) c2 PosHomeo.id
  | dupNeg (nd : OpNode) (hnd : nd ∈ net.nodes) (ht : nd.tag = .negTag .dupNeg) (b : Bool) {c1 c2 : TokCtx} (hpop : PopTokCtx ⟨nd.fanIntv, G.U.eff nd.id⟩ b c1 c2) (hval : G.U.Valid (.node nd.id .p0) c1) : FanStepEdge net G (.node nd.id .p0) c1 (if b then .node nd.id .p2 else .node nd.id .p1) c2 PosHomeo.id
theorem fanStepEdge_valid_dst {net : OpNet} {G : FanTokNetCert net} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {w : PosHomeo} (hs : FanStepEdge net G ep1 c1 ep2 c2 w) : G.U.Valid ep2 c2 := by
  cases hs with
  | wire e he _ hv => exact (G.U.wireLaw e he _).mp hv | swap _ hv hsw => exact (tokSwapEquiv_disjSwapClosed (G.U.swapClosed _) hsw).mp hv | app0 nd hnd ht _ hv => exact (G.U.appLaw nd hnd ht).2 _ |>.mpr hv | app1 nd hnd ht _ hv => exact (G.U.appLaw nd hnd ht).2 _ |>.mpr ((G.U.appLaw nd hnd ht).1 _ |>.mp hv) | lamOut _ _ _ _ hv => exact hv | dupPos nd hnd ht b hpop hv => exact (G.U.fanLaw nd hnd (Or.inl ht) _).mpr ⟨b, _, hpop, hv⟩
  | dupNeg nd hnd ht b hpop hv => obtain ⟨b', c2', hpop', hv'⟩ := (G.U.fanLaw nd hnd (Or.inr ht) _).mp hv; obtain ⟨rfl, rfl⟩ := popTokCtx_unique ⟨nd.fanIntv_wf, G.U.effWF nd hnd (Or.inr ht)⟩ hpop hpop'; exact hv'
inductive FanPathAvoid (net : OpNet) (G : FanTokNetCert net) (stopEp : PortEndpoint) : PortEndpoint → TokCtx → PortEndpoint → TokCtx → PosHomeo → Prop
  | refl (ep : PortEndpoint) (c : TokCtx) : FanPathAvoid net G stopEp ep c ep c PosHomeo.id
  | step {ep1 ep2 ep3 : PortEndpoint} {c1 c2 c3 : TokCtx} {w W : PosHomeo} : ep1 ≠ stopEp → FanStepEdge net G ep1 c1 ep2 c2 w → FanPathAvoid net G stopEp ep2 c2 ep3 c3 W → FanPathAvoid net G stopEp ep1 c1 ep3 c3 (PosHomeo.comp w W)
theorem fanPathAvoid_trans {net : OpNet} {G : FanTokNetCert net} {stopEp ep1 ep2 ep3 : PortEndpoint} {c1 c2 c3 : TokCtx} {W1 W2 : PosHomeo} (p1 : FanPathAvoid net G stopEp ep1 c1 ep2 c2 W1) (p2 : FanPathAvoid net G stopEp ep2 c2 ep3 c3 W2) : ∃ W3, PointwiseEq W3 (PosHomeo.comp W1 W2) ∧ FanPathAvoid net G stopEp ep1 c1 ep3 c3 W3 := by
  induction p1 with | refl _ _ => exact ⟨W2, fun _ => rfl, p2⟩ | step hne hs _ ih => obtain ⟨W3, heq, hp⟩ := ih p2; exact ⟨PosHomeo.comp _ W3, fun t => heq _, FanPathAvoid.step hne hs hp⟩
theorem fanPathAvoid_valid_dst {net : OpNet} {G : FanTokNetCert net} {stopEp ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} (hv1 : G.U.Valid ep1 c1) (hp : FanPathAvoid net G stopEp ep1 c1 ep2 c2 W) : G.U.Valid ep2 c2 := by
  induction hp with | refl _ _ => exact hv1 | step _ hs _ ih => exact ih (fanStepEdge_valid_dst hs)
/-- **UNIVERSAL NET-LEVEL `NB` `(H1)` FLOW INVARIANT (`NBH1FlowInv`)**:
    For EVERY `lam` node `L` in `net` and EVERY `FanTok`-valid flow path starting at `(L.1, c1)`
    avoiding `L.2`:
      - **(I1)** `1 ≤ W(1)` at every reachable port `ep`,
      - **(I2)** `2 ≤ W(1)` at every inner lambda's body port `u.2` (`u ≠ L`),
      - **(I3)** `H1Ok W ∧ TokSwapEquiv c2 (highTokPart c1)` on every `L.1 → L.2` path! -/
structure NBH1FlowInv (net : OpNet) (G : FanTokNetCert net) : Prop where
  geOne    : ∀ L ∈ net.nodes, L.tag = .posTag .lam → ∀ c1 ep c2 W, G.U.Valid (.node L.id .p1) c1 → FanPathAvoid net G (.node L.id .p2) (.node L.id .p1) c1 ep c2 W → PosRat.one ≤ W.fwd PosRat.one
  innerTwo : ∀ L ∈ net.nodes, L.tag = .posTag .lam → ∀ u ∈ net.nodes, u.tag = .posTag .lam → u.id ≠ L.id → ∀ c1 c2 W, G.U.Valid (.node L.id .p1) c1 → FanPathAvoid net G (.node L.id .p2) (.node L.id .p1) c1 (.node u.id .p2) c2 W → PosRat.two ≤ W.fwd PosRat.one
  lamLoop  : ∀ L ∈ net.nodes, L.tag = .posTag .lam → ∀ c1 c2 W, G.U.Valid (.node L.id .p1) c1 → FanPathAvoid net G (.node L.id .p2) (.node L.id .p1) c1 (.node L.id .p2) c2 W → H1Ok W ∧ TokSwapEquiv c2 (highTokPart c1)
structure GlobalNBH1NetCert (net : OpNet) where
  all9 : FanTokNetCert net
  nbH1 : NBH1FlowInv net all9
def GlobalNBH1NetInv (net : OpNet) : Prop := Nonempty (GlobalNBH1NetCert net)

/-! ============================================================================
    SECTION 3: HEADLINE (a) (`theorem_translateOpNet_globalNBH1NetInv`)
             & HEADLINE (c) (`theorem_globalNBH1NetInv_discharges_H1_on_any_loop` & `theorem_singleL_nf_obeys_H1`)
    ============================================================================ -/
private def inIdBox (lo hi : Nat) : PortEndpoint → Bool | .node id _ => decide (lo ≤ id && id < hi) | _ => false
private structure CompileFullInv (st : OpCompileState) (V : PortEndpoint → TokCtx → Prop) (slk : PortEndpoint → Nat) (pol : PortEndpoint → Bool) : Prop where
  idLt       : ∀ nd ∈ st.nodes, nd.id < st.nextId
  nodup      : ∀ u ∈ st.nodes, ∀ v ∈ st.nodes, u.id = v.id → u = v
  noSock     : ∀ e ∈ st.wires, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt     : ∀ e ∈ st.wires, (∀ id sl, e.src = .node id sl → id < st.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < st.nextId)
  polRoot    : pol .root = false
  polNode    : ∀ nd ∈ st.nodes, ∀ sl, pol (.node nd.id sl) = isPosPort nd.tag sl
  polWire    : ∀ e ∈ st.wires, pol e.src = true ∧ pol e.dst = false
  wireGenx   : ∀ e ∈ st.wires, slk e.src ≤ slk e.dst ∧ PointwiseEq e.weight (iterateHomeo genx (slk e.dst - slk e.src))
  fanSlack   : ∀ nd ∈ st.nodes, isFanTag nd.tag → slk (.node nd.id .p1) = slk (.node nd.id .p0) ∧ slk (.node nd.id .p2) = slk (.node nd.id .p0)
  appSlack   : ∀ nd ∈ st.nodes, nd.tag = .negTag .app → slk (.node nd.id .p1) = slk (.node nd.id .p0) ∧ slk (.node nd.id .p2) = slk (.node nd.id .p0)
  lamSlack   : ∀ nd ∈ st.nodes, nd.tag = .posTag .lam → slk (.node nd.id .p1) = slk (.node nd.id .p0) + 1 ∧ slk (.node nd.id .p2) = slk (.node nd.id .p0) + 1
  lamEmpty2  : ∀ nd ∈ st.nodes, nd.tag = .posTag .lam → (∀ c, V (.node nd.id .p2) c → c = []) ∧ (∀ c, V (.node nd.id .p1) c → AllTokHiLeOne c)
  wfCtx      : ∀ ep c, V ep c → AllTokWF c
  swapClosed : ∀ ep, DisjTokSwapClosed (V ep)
  wireLaw    : ∀ e ∈ st.wires, ∀ c : TokCtx, V e.src c ↔ V e.dst (mapTokCtx e.weight c)
  fanLaw     : ∀ nd ∈ st.nodes, isFanTag nd.tag → TokFanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) ⟨nd.fanIntv, nd.fanIntv⟩ V
  appLaw     : ∀ nd ∈ st.nodes, nd.tag = .negTag .app → (∀ c, V (.node nd.id .p1) c ↔ V (.node nd.id .p0) c) ∧ (∀ c, V (.node nd.id .p2) c ↔ V (.node nd.id .p0) c)
  lamLaw     : ∀ nd ∈ st.nodes, nd.tag = .posTag .lam → (∀ c, V (.node nd.id .p2) c ↔ ∃ c0, V (.node nd.id .p0) c0 ∧ c = shiftUpTokCtx c0) ∧ ∃ Low : TokCtx → Prop, (∀ cl, Low cl → AllTokHiLeOne cl ∧ AllTokWF cl) ∧ DisjTokSwapClosed Low ∧ (∀ σ, ∃ cl, TokConsistentWith σ cl ∧ Low cl) ∧ (∀ c, V (.node nd.id .p1) c ↔ SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ V (.node nd.id .p0) c0)
  realizable : ∀ nd ∈ st.nodes, ∀ sl, ∀ σ, ∃ c, TokConsistentWith σ c ∧ V (.node nd.id sl) c
private def updateEp {α : Type} (g : PortEndpoint → α) (uid vid nId : Nat) (f0 f1 f2 f3 : PortSlot → α) : PortEndpoint → α | .sock 0 => g (.node uid .p1) | .sock 1 => g (.node uid .p2) | .sock 2 => g (.node vid .p1) | .sock 3 => g (.node vid .p2) | .node id sl => if id = nId then f0 sl else if id = nId + 1 then f1 sl else if id = nId + 2 then f2 sl else if id = nId + 3 then f3 sl else g (.node id sl) | ep => g ep
private def updateEff (eff : Nat → FanIntv) (nId : Nat) (e0 e1 e2 e3 : FanIntv) (id : Nat) : FanIntv := if id = nId then e0 else if id = nId + 1 then e1 else if id = nId + 2 then e2 else if id = nId + 3 then e3 else eff id
private structure BaseWiresTokLaws (net : OpNet) (G : FanTokNetCert net) (uid vid boundInc : Nat) (f0 f1 f2 f3 : PortSlot → TokCtx → Prop) (p0 p1 p2 p3 : PortSlot → Bool) : Prop where
  noSock  : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), ∀ k, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k
  wireLt  : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), (∀ id sl, e.src = .node id sl → id < net.nextId + boundInc) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId + boundInc)
  polWire : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), NonSockPol (updateEp G.pol uid vid net.nextId p0 p1 p2 p3) e.src e.dst e.weight
  wireLaw : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), ∀ c, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 e.src c ↔ updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 e.dst (mapTokCtx e.weight c)
private structure UpdateEpTokProps {net : OpNet} (G : FanTokNetCert net) (uid vid : Nat) (f0 f1 f2 f3 : PortSlot → TokCtx → Prop) : Prop where
  wfCtx      : ∀ ep c, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 ep c → AllTokWF c
  swapClosed : ∀ ep, DisjTokSwapClosed (updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 ep)
private structure OldNodesTokLaws (net : OpNet) (G : FanTokNetCert net) (uid vid : Nat) (f0 f1 f2 f3 : PortSlot → TokCtx → Prop) (e0 e1 e2 e3 : FanIntv) (p0 p1 p2 p3 : PortSlot → Bool) : Prop where
  polNode    : ∀ nd ∈ removeOpNodes uid vid net.nodes, ∀ sl, updateEp G.pol uid vid net.nextId p0 p1 p2 p3 (.node nd.id sl) = isPosPort nd.tag sl
  effWF      : ∀ nd ∈ removeOpNodes uid vid net.nodes, isFanTag nd.tag → (updateEff G.U.eff net.nextId e0 e1 e2 e3 nd.id).WF
  fanLaw     : ∀ nd ∈ removeOpNodes uid vid net.nodes, isFanTag nd.tag → TokFanGate (.node nd.id .p0) (.node nd.id .p1) (.node nd.id .p2) ⟨nd.fanIntv, updateEff G.U.eff net.nextId e0 e1 e2 e3 nd.id⟩ (updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3)
  appLaw     : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .negTag .app → (∀ c, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p1) c ↔ updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p0) c) ∧ (∀ c, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p2) c ↔ updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p0) c)
  lamLaw     : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .posTag .lam → (∀ c, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p2) c ↔ ∃ c0, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p0) c0 ∧ c = shiftUpTokCtx c0) ∧ ∃ Low : TokCtx → Prop, (∀ cl, Low cl → AllTokHiLeOne cl ∧ AllTokWF cl) ∧ DisjTokSwapClosed Low ∧ (∀ σ, ∃ cl, TokConsistentWith σ cl ∧ Low cl) ∧
                   (∀ c, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p1) c ↔ SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id .p0) c0)
  realizable : ∀ nd ∈ removeOpNodes uid vid net.nodes, ∀ sl σ, ∃ c, TokConsistentWith σ c ∧ updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (.node nd.id sl) c
private inductive FanPathAvoidP (net : OpNet) (G : FanTokNetCert net) (stopP : PortEndpoint → Bool) : PortEndpoint → TokCtx → PortEndpoint → TokCtx → PosHomeo → Prop
  | refl (ep : PortEndpoint) (c : TokCtx) : FanPathAvoidP net G stopP ep c ep c PosHomeo.id
  | step {ep1 ep2 ep3 : PortEndpoint} {c1 c2 c3 : TokCtx} {w W : PosHomeo} : stopP ep1 = false → FanStepEdge net G ep1 c1 ep2 c2 w → FanPathAvoidP net G stopP ep2 c2 ep3 c3 W → FanPathAvoidP net G stopP ep1 c1 ep3 c3 (PosHomeo.comp w W)
private def betaPostNet (bridgeOf : Nat → PosHomeo → PosHomeo) (net : OpNet) (uid vid : Nat) (w : PosHomeo) : OpNet :=
  let B := bridgeOf net.eventClock w
  ⟨removeOpNodes uid vid net.nodes, contractSockets4Op (⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)), net.nextId, net.nextOrigin, net.eventClock + 1⟩
private structure BetaShell (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (G : FanTokNetCert net) (uid vid : Nat) (w : PosHomeo) : Prop where
  eq      : (stepOpNet bridgeOf net uid vid).1 = betaPostNet bridgeOf net uid vid w
  freshWF : OpNetFreshWF (betaPostNet bridgeOf net uid vid w)
  polRoot : updateEp G.pol uid vid net.nextId (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) .root = false
  polNode : ∀ nd ∈ (betaPostNet bridgeOf net uid vid w).nodes, ∀ sl, updateEp G.pol uid vid net.nextId (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) (.node nd.id sl) = isPosPort nd.tag sl
  polWire : ∀ e ∈ (betaPostNet bridgeOf net uid vid w).wires, updateEp G.pol uid vid net.nextId (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) e.src = true ∧ updateEp G.pol uid vid net.nextId (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) e.dst = false
private inductive MidStepEdge (net : OpNet) (G : FanTokNetCert net) (uid vid : Nat) (B : PosHomeo) (V' : PortEndpoint → TokCtx → Prop) (eff' : Nat → FanIntv) (allowV : Bool) : PortEndpoint → TokCtx → PortEndpoint → TokCtx → PosHomeo → Type
  | baseWire (e : OpWire) (he : e ∈ removeMainOpWire uid vid net.wires) (c : TokCtx) (hv : V' (detachAux4 uid vid e.src) c) : MidStepEdge net G uid vid B V' eff' allowV (detachAux4 uid vid e.src) c (detachAux4 uid vid e.dst) (mapTokCtx e.weight c) e.weight
  | bridge1 (c : TokCtx) (hv : V' (.sock 1) c) : MidStepEdge net G uid vid B V' eff' allowV (.sock 1) c (.sock 3) (mapTokCtx B c) B
  | bridge2 (c : TokCtx) (hv : V' (.sock 2) c) : MidStepEdge net G uid vid B V' eff' allowV (.sock 2) c (.sock 0) (mapTokCtx B.inv c) B.inv
  | vApp1 (hAllow : allowV = true) (c1 c2 : TokCtx) (hv : V' (.sock 2) c1) (hsw : TokSwapEquiv c1 c2) : MidStepEdge net G uid vid B V' eff' allowV (.sock 2) c1 (.sock 3) c2 PosHomeo.id
  | swap (ep : PortEndpoint) {c1 c2 : TokCtx} (hv : V' ep c1) (hsw : TokSwapEquiv c1 c2) : MidStepEdge net G uid vid B V' eff' allowV ep c1 ep c2 PosHomeo.id
  | app0 (nd : OpNode) (hnd : nd ∈ removeOpNodes uid vid net.nodes) (ht : nd.tag = .negTag .app) (c : TokCtx) (hv : V' (.node nd.id .p0) c) : MidStepEdge net G uid vid B V' eff' allowV (.node nd.id .p0) c (.node nd.id .p2) c PosHomeo.id
  | app1 (nd : OpNode) (hnd : nd ∈ removeOpNodes uid vid net.nodes) (ht : nd.tag = .negTag .app) (c : TokCtx) (hv : V' (.node nd.id .p1) c) : MidStepEdge net G uid vid B V' eff' allowV (.node nd.id .p1) c (.node nd.id .p2) c PosHomeo.id
  | lamOut (nd : OpNode) (hnd : nd ∈ removeOpNodes uid vid net.nodes) (ht : nd.tag = .posTag .lam) (c : TokCtx) (hv : V' (.node nd.id .p0) c) : MidStepEdge net G uid vid B V' eff' allowV (.node nd.id .p2) (shiftUpTokCtx c) (.node nd.id .p0) c genX
  | dupPos (nd : OpNode) (hnd : nd ∈ removeOpNodes uid vid net.nodes) (ht : nd.tag = .posTag .dupPos) (b : Bool) {c1 c2 : TokCtx} (hpop : PopTokCtx ⟨nd.fanIntv, eff' nd.id⟩ b c2 c1) (hv : V' (if b then .node nd.id .p2 else .node nd.id .p1) c1) : MidStepEdge net G uid vid B V' eff' allowV (if b then .node nd.id .p2 else .node nd.id .p1) c1 (.node nd.id .p0) c2 PosHomeo.id
  | dupNeg (nd : OpNode) (hnd : nd ∈ removeOpNodes uid vid net.nodes) (ht : nd.tag = .negTag .dupNeg) (b : Bool) {c1 c2 : TokCtx} (hpop : PopTokCtx ⟨nd.fanIntv, eff' nd.id⟩ b c1 c2) (hv : V' (.node nd.id .p0) c1) : MidStepEdge net G uid vid B V' eff' allowV (.node nd.id .p0) c1 (if b then .node nd.id .p2 else .node nd.id .p1) c2 PosHomeo.id
private inductive MidPathAvoid (net : OpNet) (G : FanTokNetCert net) (uid vid : Nat) (B : PosHomeo) (V' : PortEndpoint → TokCtx → Prop) (eff' : Nat → FanIntv) (allowV : Bool) (stopEp : PortEndpoint) : Nat → PortEndpoint → TokCtx → PortEndpoint → TokCtx → PosHomeo → Prop
  | refl (ep : PortEndpoint) (c : TokCtx) : MidPathAvoid net G uid vid B V' eff' allowV stopEp 0 ep c ep c PosHomeo.id
  | step {n : Nat} {ep1 ep2 ep3 : PortEndpoint} {c1 c2 c3 : TokCtx} {w W : PosHomeo} (hne : ep1 ≠ stopEp) (hs : MidStepEdge net G uid vid B V' eff' allowV ep1 c1 ep2 c2 w) (hrest : MidPathAvoid net G uid vid B V' eff' allowV stopEp n ep2 c2 ep3 c3 W) : MidPathAvoid net G uid vid B V' eff' allowV stopEp (n + 1) ep1 c1 ep3 c3 (PosHomeo.comp w W)
private def MidStepIsB2 {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} {allowV : Bool} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {w : PosHomeo} : MidStepEdge net G uid vid B V' eff' allowV ep1 c1 ep2 c2 w → Prop
  | .bridge2 _ _ => True | .baseWire _ _ _ _ => False | .bridge1 _ _ => False | .vApp1 _ _ _ _ _ => False | .swap _ _ _ => False | .app0 _ _ _ _ _ => False | .app1 _ _ _ _ _ => False | .lamOut _ _ _ _ _ => False | .dupPos _ _ _ _ _ _ => False | .dupNeg _ _ _ _ _ _ => False
private inductive MidPathNoB2 (net : OpNet) (G : FanTokNetCert net) (uid vid : Nat) (B : PosHomeo) (V' : PortEndpoint → TokCtx → Prop) (eff' : Nat → FanIntv) (allowV : Bool) (stopEp : PortEndpoint) : Nat → PortEndpoint → TokCtx → PortEndpoint → TokCtx → PosHomeo → Prop
  | refl (ep : PortEndpoint) (c : TokCtx) : MidPathNoB2 net G uid vid B V' eff' allowV stopEp 0 ep c ep c PosHomeo.id
  | step {n : Nat} {ep1 ep2 ep3 : PortEndpoint} {c1 c2 c3 : TokCtx} {w W : PosHomeo} (hne : ep1 ≠ stopEp) (hs : MidStepEdge net G uid vid B V' eff' allowV ep1 c1 ep2 c2 w) (hnb : ¬ MidStepIsB2 hs) (hrest : MidPathNoB2 net G uid vid B V' eff' allowV stopEp n ep2 c2 ep3 c3 W) : MidPathNoB2 net G uid vid B V' eff' allowV stopEp (n + 1) ep1 c1 ep3 c3 (PosHomeo.comp w W)
private inductive MidPathAvoid2 (net : OpNet) (G : FanTokNetCert net) (uid vid : Nat) (B : PosHomeo) (V' : PortEndpoint → TokCtx → Prop) (eff' : Nat → FanIntv) (allowV : Bool) (stop1 stop2 : PortEndpoint) : Nat → PortEndpoint → TokCtx → PortEndpoint → TokCtx → PosHomeo → Prop
  | refl (ep : PortEndpoint) (c : TokCtx) : MidPathAvoid2 net G uid vid B V' eff' allowV stop1 stop2 0 ep c ep c PosHomeo.id
  | step {n : Nat} {ep1 ep2 ep3 : PortEndpoint} {c1 c2 c3 : TokCtx} {w W : PosHomeo} (hne1 : ep1 ≠ stop1) (hne2 : ep1 ≠ stop2) (hs : MidStepEdge net G uid vid B V' eff' allowV ep1 c1 ep2 c2 w) (hnb : ¬ MidStepIsB2 hs) (hrest : MidPathAvoid2 net G uid vid B V' eff' allowV stop1 stop2 n ep2 c2 ep3 c3 W) : MidPathAvoid2 net G uid vid B V' eff' allowV stop1 stop2 (n + 1) ep1 c1 ep3 c3 (PosHomeo.comp w W)
structure LinearGeOneBetaTok (net : OpNet) (G : FanTokNetCert net) (uid vid : Nat) : Prop where
  u1Shift          : ∀ c, G.U.Valid (.node uid .p1) c ↔ ∃ c0, G.U.Valid (.node uid .p0) c0 ∧ c = shiftUpTokCtx c0
  v0GeOne          : ∀ c, G.U.Valid (.node vid .p0) c → AllTokGeOne c
  noScopeExtrusion : ∀ L ∈ removeOpNodes uid vid net.nodes, L.tag = .posTag .lam → ∀ c1 cv1 cu1 c2 W1 W2, G.U.Valid (.node L.id .p1) c1 → G.U.Valid (.node uid .p1) cu1 → FanPathAvoid net G (.node L.id .p2) (.node L.id .p1) c1 (.node vid .p1) cv1 W1 → FanPathAvoid net G (.node uid .p2) (.node uid .p1) cu1 (.node L.id .p2) c2 W2 → False
structure NonLinearHighBetaTok (net : OpNet) (G : FanTokNetCert net) (uid vid : Nat) where
  v0Empty     : ∀ c, G.U.Valid (.node vid .p0) c ↔ c = []
  inArg       : Nat → Bool
  notU        : inArg uid = false
  notV        : inArg vid = false
  relD        : PortEndpoint → Nat
  argLam      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → nd.tag = .posTag .lam → relD (.node nd.id .p1) = relD (.node nd.id .p0) + 1 ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0) + 1 ∧ (∀ c, G.U.Valid (.node nd.id .p0) c ↔ c = [])
  argApp      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → nd.tag = .negTag .app → relD (.node nd.id .p1) = relD (.node nd.id .p0) ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0)
  argFan      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → isFanTag nd.tag → relD (.node nd.id .p1) = relD (.node nd.id .p0) ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0) ∧ 1 ≤ relD (.node nd.id .p0) ∧ TokHiLeOne ⟨nd.fanIntv, G.U.eff nd.id⟩
  argValidLow : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → ∀ sl : PortSlot, (relD (.node nd.id sl) = 0 → ∀ c, G.U.Valid (.node nd.id sl) c ↔ c = []) ∧ (1 ≤ relD (.node nd.id sl) → ∀ c, G.U.Valid (.node nd.id sl) c → AllTokHiLeOne c)
  wirePart    : ∀ e ∈ removeMainOpWire uid vid net.wires,
                  let inEp : PortEndpoint → Bool := fun ep => match ep with | .node id _ => inArg id | _ => false
                  (e.dst = .node vid .p1 → e.src ≠ .node uid .p1 ∧ e.src ≠ .node uid .p2 ∧ e.src ≠ .node vid .p1 ∧ e.src ≠ .node vid .p2 ∧ inEp e.src = true ∧ relD e.src = 0 ∧ ∀ t : FanTok, t.WF → TokHiLeOne t → mapTok e.weight t = t) ∧
                  e.src ≠ .node vid .p1 ∧
                  (e.dst ≠ .node vid .p1 → inEp e.src = inEp e.dst) ∧
                  (inEp e.src = true → inEp e.dst = true → (relD e.src = 0 ↔ relD e.dst = 0) ∧ (∀ t : FanTok, t.WF → TokHiLeOne t → mapTok e.weight (shiftUpTokIter (relD e.src) t) = shiftUpTokIter (relD e.dst) t) ∧ (∀ cl, G.U.Valid e.src cl → AllTokHiLeOne (mapTokCtx e.weight cl)) ∧ (∀ cl, G.U.Valid e.dst cl → AllTokHiLeOne (mapTokCtx e.weight.inv cl)))
def fullOutMap (outD : PortEndpoint → Nat) (outPath : PortEndpoint → PosHomeo) (B w : PosHomeo) (ep : PortEndpoint) : FanIntv → FanIntv := liftIntvMapIter (outD ep) (conjBetaMap (outPath ep) B w)
def lamElemMap (isH : FanTok → Bool) (F : FanTok → FanTok) (t : FanTok) : FanTok := if isH t then F t else t
def lamValidAt (isH : FanTok → Bool) (F : FanTok → FanTok) (S : TokCtx → Prop) (c : TokCtx) : Prop := ∃ cl ch, S (cl ++ ch) ∧ (∀ p ∈ cl, isH p.1 = false) ∧ (∀ p ∈ ch, isH p.1 = true) ∧ TokSwapEquiv c (cl ++ mapTokCtxFn F ch)
structure FullNonLinearLowDl0Beta (net : OpNet) (G : FanTokNetCert net) (uid vid : Nat) (w : PosHomeo) where
  inOut       : Nat → Bool
  inLam       : Nat → Bool
  inArg       : Nat → Bool
  notOutU     : inOut uid = false
  notOutV     : inOut vid = false
  notLamU     : inLam uid = false
  notLamV     : inLam vid = false
  notArgU     : inArg uid = false
  notArgV     : inArg vid = false
  disjOL      : ∀ id, inOut id = true → inLam id = false
  disjOA      : ∀ id, inOut id = true → inArg id = false
  disjLA      : ∀ id, inLam id = true → inArg id = false
  outD        : PortEndpoint → Nat
  outPath     : PortEndpoint → PosHomeo
  outSplit    : ∀ id sl c0, inOut id = true → G.U.Valid (.node id sl) c0 → AllEffSplitLevels (outD (.node id sl)) c0
  outLam      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inOut nd.id = true → nd.tag = .posTag .lam → outD (.node nd.id .p1) = outD (.node nd.id .p0) + 1 ∧ outD (.node nd.id .p2) = outD (.node nd.id .p0) + 1 ∧ PointwiseEq (outPath (.node nd.id .p1)) (outPath (.node nd.id .p0)) ∧ PointwiseEq (outPath (.node nd.id .p2)) (outPath (.node nd.id .p0))
  outApp      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inOut nd.id = true → nd.tag = .negTag .app → outD (.node nd.id .p1) = outD (.node nd.id .p0) ∧ outD (.node nd.id .p2) = outD (.node nd.id .p0) ∧ PointwiseEq (outPath (.node nd.id .p1)) (outPath (.node nd.id .p0)) ∧ PointwiseEq (outPath (.node nd.id .p2)) (outPath (.node nd.id .p0))
  outFan      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inOut nd.id = true → isFanTag nd.tag → outD (.node nd.id .p1) = outD (.node nd.id .p0) ∧ outD (.node nd.id .p2) = outD (.node nd.id .p0) ∧ PointwiseEq (outPath (.node nd.id .p1)) (outPath (.node nd.id .p0)) ∧ PointwiseEq (outPath (.node nd.id .p2)) (outPath (.node nd.id .p0)) ∧ SplitIntvLevels (outD (.node nd.id .p0)) (G.U.eff nd.id)
  isLamHigh   : PortEndpoint → FanTok → Bool
  lamHighMap  : PortEndpoint → FanTok → FanTok
  lamHighOk   : ∀ ep, (∀ t, t.WF → isLamHigh ep t = true → (lamHighMap ep t).WF ∧ isLamHigh ep (lamHighMap ep t) = true) ∧ (∀ a b, a.WF → b.WF → isLamHigh ep a = true → isLamHigh ep b = true → lamHighMap ep a = lamHighMap ep b → a = b)
  lamDisjPre  : ∀ ep c0, G.U.Valid ep c0 → ∀ p ∈ c0, ∀ q ∈ c0, isLamHigh ep p.1 = false → isLamHigh ep q.1 = true → TokDisj p.1 q.1
  lamDisjMap  : ∀ ep a b, a.WF → b.WF → TokDisj a b → TokDisj (lamElemMap (isLamHigh ep) (lamHighMap ep) a) (lamElemMap (isLamHigh ep) (lamHighMap ep) b)
  lamU2Spec   : let B := nativeBetaBridge w
                (∀ t, t.WF → TokGeOne t → isLamHigh (.node uid .p2) t = true) ∧
                (∀ t, t.WF → TokGeOne t → lamHighMap (.node uid .p2) t = lamTokBase B w t)
  lamFan      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inLam nd.id = true → isFanTag nd.tag → isLamHigh (.node nd.id .p0) ⟨nd.fanIntv, G.U.eff nd.id⟩ = false ∧ isLamHigh (.node nd.id .p1) = isLamHigh (.node nd.id .p0) ∧ isLamHigh (.node nd.id .p2) = isLamHigh (.node nd.id .p0) ∧ lamHighMap (.node nd.id .p1) = lamHighMap (.node nd.id .p0) ∧ lamHighMap (.node nd.id .p2) = lamHighMap (.node nd.id .p0)
  lamApp      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inLam nd.id = true → nd.tag = .negTag .app → isLamHigh (.node nd.id .p1) = isLamHigh (.node nd.id .p0) ∧ isLamHigh (.node nd.id .p2) = isLamHigh (.node nd.id .p0) ∧ lamHighMap (.node nd.id .p1) = lamHighMap (.node nd.id .p0) ∧ lamHighMap (.node nd.id .p2) = lamHighMap (.node nd.id .p0)
  lamLam      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inLam nd.id = true → nd.tag = .posTag .lam → (∀ t, t.WF → TokHiLeOne t → isLamHigh (.node nd.id .p1) t = false) ∧ (∀ t, t.WF → isLamHigh (.node nd.id .p1) (shiftUpTok t) = isLamHigh (.node nd.id .p0) t) ∧ (∀ t, t.WF → isLamHigh (.node nd.id .p2) (shiftUpTok t) = isLamHigh (.node nd.id .p0) t) ∧ (∀ t, t.WF → isLamHigh (.node nd.id .p0) t = true → lamHighMap (.node nd.id .p1) (shiftUpTok t) = shiftUpTok (lamHighMap (.node nd.id .p0) t)) ∧
                  (∀ t, t.WF → isLamHigh (.node nd.id .p0) t = true → lamHighMap (.node nd.id .p2) (shiftUpTok t) = shiftUpTok (lamHighMap (.node nd.id .p0) t))
  relD        : PortEndpoint → Nat
  ArgLow      : PortEndpoint → TokCtx → Prop
  argLowWF    : ∀ ep c, ArgLow ep c → AllTokWF c
  argLowHi    : ∀ ep c, ArgLow ep c → (relD ep = 0 → c = []) ∧ (1 ≤ relD ep → AllTokHiLeOne c)
  argLowSw    : ∀ ep, DisjTokSwapClosed (ArgLow ep)
  argLowReal  : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → ∀ sl : PortSlot, ∀ σ : TokOracle, ∃ cl, TokConsistentWith σ cl ∧ ArgLow (.node nd.id sl) cl
  argFan      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → isFanTag nd.tag → relD (.node nd.id .p1) = relD (.node nd.id .p0) ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0) ∧ 1 ≤ relD (.node nd.id .p0) ∧ TokHiLeOne ⟨nd.fanIntv, G.U.eff nd.id⟩ ∧ (∀ c, ArgLow (.node nd.id .p0) c ↔ ∃ b c', PopTokCtx ⟨nd.fanIntv, G.U.eff nd.id⟩ b c c' ∧ ArgLow (if b then .node nd.id .p2 else .node nd.id .p1) c')
  argApp      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → nd.tag = .negTag .app → relD (.node nd.id .p1) = relD (.node nd.id .p0) ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0) ∧ (∀ c, ArgLow (.node nd.id .p1) c ↔ ArgLow (.node nd.id .p0) c) ∧ (∀ c, ArgLow (.node nd.id .p2) c ↔ ArgLow (.node nd.id .p0) c)
  argLam      : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → nd.tag = .posTag .lam → relD (.node nd.id .p1) = relD (.node nd.id .p0) + 1 ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0) + 1 ∧ (∀ c, ArgLow (.node nd.id .p0) c ↔ c = []) ∧ (∀ c, ArgLow (.node nd.id .p2) c ↔ ∃ c0, ArgLow (.node nd.id .p0) c0 ∧ c = shiftUpTokCtx c0) ∧ ∃ LowN : TokCtx → Prop, (∀ cl, LowN cl → AllTokHiLeOne cl ∧ AllTokWF cl) ∧ DisjTokSwapClosed LowN ∧ (∀ σ, ∃ cl, TokConsistentWith σ cl ∧ LowN cl) ∧
                    (∀ c, ArgLow (.node nd.id .p1) c ↔ SplitTokWF c ∧ LowN (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ ArgLow (.node nd.id .p0) c0)
  argValidPre : ∀ id sl, inArg id = true → ∀ c0, G.U.Valid (.node vid .p1) c0 → ∀ cl, ArgLow (.node id sl) cl → G.U.Valid (.node id sl) (match relD (.node id sl) with | 0 => c0 | k + 1 => cl ++ shiftUpTokCtxIter (k + 1) c0)
  wirePart    : ∀ e ∈ removeMainOpWire uid vid net.wires,
                  let B := nativeBetaBridge w
                  let outEp : PortEndpoint → Bool := fun ep => match ep with | .node id _ => inOut id | _ => false
                  let lamEp : PortEndpoint → Bool := fun ep => match ep with | .node id sl => inLam id || (id == uid && (sl == .p1 || sl == .p2)) | _ => false
                  let argEp : PortEndpoint → Bool := fun ep => match ep with | .node id _ => inArg id | _ => false
                  (e.src = .node vid .p2 → e.dst ≠ .node uid .p1 ∧ e.dst ≠ .node uid .p2 ∧ e.dst ≠ .node vid .p1 ∧ e.dst ≠ .node vid .p2 ∧ outEp e.dst = true ∧ outD e.dst = 0 ∧ PointwiseEq e.weight (outPath e.dst)) ∧
                  e.dst ≠ .node vid .p2 ∧
                  (e.dst = .node vid .p1 → e.src ≠ .node uid .p1 ∧ e.src ≠ .node uid .p2 ∧ e.src ≠ .node vid .p1 ∧ e.src ≠ .node vid .p2 ∧ argEp e.src = true ∧ relD e.src = 0 ∧ ∀ t : FanTok, t.WF → mapTok e.weight t = t) ∧
                  e.src ≠ .node vid .p1 ∧
                  (e.src ≠ .node vid .p2 → outEp e.src = outEp e.dst) ∧
                  (e.dst ≠ .node vid .p1 → argEp e.src = argEp e.dst) ∧
                  (lamEp e.src = true → lamEp e.dst = true) ∧
                  (lamEp e.src = false → lamEp e.dst = true → outEp e.src = false ∧ argEp e.src = false ∧ ∀ c, G.U.Valid e.src c → ∀ q ∈ mapTokCtx e.weight c, isLamHigh e.dst q.1 = false) ∧
                  (lamEp e.src = true → lamEp e.dst = true → (∀ t, t.WF → isLamHigh e.dst (mapTok e.weight t) = isLamHigh e.src t) ∧ (∀ t, t.WF → isLamHigh e.src t = true → mapTok e.weight (lamHighMap e.src t) = lamHighMap e.dst (mapTok e.weight t))) ∧
                  (outEp e.src = true → outEp e.dst = true → ∀ c0, G.U.Valid e.src c0 → ∀ q ∈ c0, mapIntv e.weight (fullOutMap outD outPath B w e.src q.1.eff) = fullOutMap outD outPath B w e.dst (mapIntv e.weight q.1.eff)) ∧
                  (argEp e.src = true → argEp e.dst = true → (relD e.src = 0 ↔ relD e.dst = 0) ∧ (relD e.src = 0 → ∀ t : FanTok, t.WF → mapTok e.weight t = t) ∧ (1 ≤ relD e.src → (∀ t : FanTok, t.WF → mapTok e.weight (shiftUpTokIter (relD e.src) t) = shiftUpTokIter (relD e.dst) t) ∧ (∀ c, ArgLow e.src c ↔ ArgLow e.dst (mapTokCtx e.weight c)) ∧ (∀ c, ArgLow e.src c → AllTokHiLeOne (mapTokCtx e.weight c)) ∧ (∀ c, ArgLow e.dst c → AllTokHiLeOne (mapTokCtx e.weight.inv c))))
inductive All9NBBetaStepCond (net : OpNet) (G : FanTokNetCert net) (uid vid : Nat) (w : PosHomeo) : Prop
  | highLinear          (hL : LinearGeOneBetaTok net G uid vid)
  | highNonLinear       (hN : NonLinearHighBetaTok net G uid vid)
  | fullNonLinearLowDl0 (hF : FullNonLinearLowDl0Beta net G uid vid w)
private def WireSim {net : OpNet} (G : FanTokNetCert net) (stopEp : PortEndpoint) (V' : PortEndpoint → TokCtx → Prop) (simEp : PortEndpoint → PortEndpoint) (simCtx : PortEndpoint → TokCtx → TokCtx) (a b : PortEndpoint) (w : PosHomeo) : Prop :=
  (∀ c, V' a c → V' b (mapTokCtx w c)) ∧
  (∀ c, V' a c → ∃ W, PointwiseEq W w ∧ FanPathAvoid net G stopEp (simEp a) (simCtx a c) (simEp b) (simCtx b (mapTokCtx w c)) W)
private def lnWs (net : OpNet) (uid vid : Nat) (w : PosHomeo) : List OpWire :=
  ⟨.node net.nextId .p0, .sock 2, w⟩ :: ⟨.node (net.nextId + 1) .p0, .sock 3, w⟩ ::
  ⟨.node (net.nextId + 2) .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node (net.nextId + 3) .p0, PosHomeo.id⟩ ::
  ⟨.node net.nextId .p1, .node (net.nextId + 2) .p1, PosHomeo.id⟩ :: ⟨.node (net.nextId + 1) .p1, .node (net.nextId + 2) .p2, PosHomeo.id⟩ ::
  ⟨.node (net.nextId + 3) .p1, .node net.nextId .p2, PosHomeo.id⟩ :: ⟨.node (net.nextId + 3) .p2, .node (net.nextId + 1) .p2, PosHomeo.id⟩ ::
  remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
private def lnPostNet (net : OpNet) (uid vid : Nat) (v : OpNode) (w : PosHomeo) : OpNet := ⟨⟨net.nextId, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨net.nextId + 1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: ⟨net.nextId + 2, .posTag .dupPos, v.origin, dupLamFan v.fanWire w, v.baseJ, FanStep.dupLam w :: v.tower⟩ :: ⟨net.nextId + 3, .negTag .dupNeg, v.origin, dupLamFan v.fanWire w, v.baseJ, FanStep.dupLam w :: v.tower⟩ :: removeOpNodes uid vid net.nodes, contractSockets4Op (lnWs net uid vid w), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩
private def lnSimEp (uid vid nId : Nat) : PortEndpoint → PortEndpoint
  | .sock 0 => .node uid .p1 | .sock 1 => .node uid .p2 | .sock 2 => .node vid .p1 | .sock 3 => .node vid .p2
  | .node id sl => if id = nId ∨ id = nId + 1 then .node uid sl
                   else if id = nId + 2 then .node uid .p1 else if id = nId + 3 then .node uid .p2 else .node id sl
  | ep => ep
private def lnSimCtx (nId : Nat) (Tv' T_new : FanTok) : PortEndpoint → TokCtx → TokCtx
  | .node id sl, c => if id = nId then match sl with | .p0 => (Tv', false) :: c | _ => (T_new, false) :: c else if id = nId + 1 then match sl with | .p0 => (Tv', true) :: c | _ => (T_new, true) :: c else if id = nId + 2 then match sl with | .p0 => c | .p1 => (T_new, false) :: c | .p2 => (T_new, true) :: c else if id = nId + 3 then match sl with | .p0 => c | .p1 => (T_new, false) :: c | .p2 => (T_new, true) :: c else c
  | _, c => c
private def LNWireSpec (uid nId : Nat) (a b : PortEndpoint) (w : PosHomeo) : Prop :=
  (a = .node (nId + 3) .p1 → b = .node nId .p2 ∧ w = PosHomeo.id) ∧
  (a = .node (nId + 3) .p2 → b = .node (nId + 1) .p2 ∧ w = PosHomeo.id) ∧
  b ≠ .node (nId + 3) .p1 ∧ b ≠ .node (nId + 3) .p2 ∧ b ≠ .node uid .p2 ∧
  (b = .node nId .p2 → a = .node (nId + 3) .p1) ∧
  (b = .node (nId + 1) .p2 → a = .node (nId + 3) .p2) ∧
  (∀ s, a = .sock s → b ≠ .node nId .p2 ∧ b ≠ .node (nId + 1) .p2) ∧
  (∀ s, b = .sock s → a ≠ .node (nId + 3) .p1 ∧ a ≠ .node (nId + 3) .p2)
private def betaSimEp (uid vid : Nat) : PortEndpoint → PortEndpoint | .sock 0 => .node uid .p1 | .sock 1 => .node uid .p2 | .sock 2 => .node vid .p1 | .sock 3 => .node vid .p2 | ep => ep
private def epInPred (P : Nat → Bool) : PortEndpoint → Bool | .node id _ => P id | _ => false
private def epIsLam (inLam : Nat → Bool) : PortEndpoint → Bool | .sock 0 => true | .sock 1 => true | .node id _ => inLam id | _ => false
private def lamSimEp (uid : Nat) : PortEndpoint → PortEndpoint | .sock 0 => .node uid .p1 | .sock 1 => .node uid .p2 | ep => ep
private def outSimEp (vid : Nat) : PortEndpoint → PortEndpoint | .sock 3 => .node vid .p2 | ep => ep
private def argSimEp (vid : Nat) : PortEndpoint → PortEndpoint | .sock 2 => .node vid .p1 | ep => ep
private def epIsExt (inOut inLam inArg : Nat → Bool) : PortEndpoint → Bool | .node id _ => !inOut id && !inLam id && !inArg id | .root => true | _ => false
private def argPullCtx (relD : PortEndpoint → Nat) (c0 : TokCtx) : PortEndpoint → TokCtx → TokCtx
  | .sock 2, _ => c0
  | ep, c => match relD ep with | 0 => c0 | k + 1 => lowTokPart c ++ shiftUpTokCtxIter (k + 1) c0
private def argClRel (relD : PortEndpoint → Nat) (ep : PortEndpoint) (c cl : TokCtx) : Prop :=
  match relD ep with | 0 => c = cl | k + 1 => highTokPart c = shiftUpTokCtxIter (k + 1) cl
private def fullNL_V' {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {w : PosHomeo} (hFL : FullNonLinearLowDl0Beta net G uid vid w) : PortEndpoint → TokCtx → Prop :=
  let B := nativeBetaBridge w; let fOut (ep : PortEndpoint) : FanTok → FanTok := outTokMap (fullOutMap hFL.outD hFL.outPath B w ep); let lamV (ep : PortEndpoint) (c : TokCtx) : Prop := lamValidAt (hFL.isLamHigh ep) (hFL.lamHighMap ep) (G.U.Valid ep) c; let Pv1 (c : TokCtx) : Prop := lamV (.node uid .p1) (mapTokCtx B.inv c)
  fun ep c => match ep with
    | .sock 0 => lamV (.node uid .p1) c | .sock 1 => lamV (.node uid .p2) c | .sock 2 => Pv1 c | .sock 3 => ∃ c0, G.U.Valid (.node vid .p2) c0 ∧ c = mapTokCtxFn (outTokMap (subIntvBetaMap B w)) c0
    | .node id sl =>
      if hFL.inOut id then ∃ c0, G.U.Valid (.node id sl) c0 ∧ c = mapTokCtxFn (fOut (.node id sl)) c0 else if hFL.inLam id then lamV (.node id sl) c
      else if hFL.inArg id then
        match hFL.relD (.node id sl) with | 0 => Pv1 c | k + 1 => SplitTokWF c ∧ hFL.ArgLow (.node id sl) (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl
      else G.U.Valid (.node id sl) c
    | _ => G.U.Valid ep c
private def fullNL_eff' {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {w : PosHomeo} (hFL : FullNonLinearLowDl0Beta net G uid vid w) (id : Nat) : FanIntv := if hFL.inOut id then fullOutMap hFL.outD hFL.outPath (nativeBetaBridge w) w (.node id .p0) (G.U.eff id) else G.U.eff id
private def outTokFn (outD : PortEndpoint → Nat) (outPath : PortEndpoint → PosHomeo) (B w : PosHomeo) : PortEndpoint → FanTok → FanTok | .sock 3 => outTokMap (subIntvBetaMap B w) | ep => outTokMap (fullOutMap outD outPath B w ep)
private def lamOutSimEp (uid vid : Nat) : PortEndpoint → PortEndpoint | .sock 0 => .node uid .p1 | .sock 1 => .node uid .p2 | .sock 3 => .node vid .p2 | ep => ep
/-- Exact step admissibility predicate for `NB` S8S10 reductions:
    - All `8 / 9` `NonBeta` rules (`era`×5, `LN`, `PA`, `PN_ann`, `PN_comm`) are **100% UNCONDITIONAL**!
    - The `beta` rule (`L ⋈ A`) holds on BOTH `w(1) ≤ 1` and `w(1) > 1` branches whenever ANY of the three
      `68D1`-style `FanTok` region decompositions (`HighLinear`, `HighNonLinear`, `FullNonLinearLowDl0`) holds. -/
def ValidAll9NBStep (net : OpNet) (uid vid : Nat) : Prop :=
  IsNonBetaStep net uid vid ∨
  ∃ (C : GlobalNBH1NetCert net) (u v : OpNode) (em : OpWire),
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧
    net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧
    u.tag = .posTag .lam ∧ v.tag = .negTag .app ∧
    All9NBBetaStepCond net C.all9 uid vid em.weight
def ValidAll9NBSched : OpNet → List (Nat × Nat) → Prop | _, [] => True | net, (uid, vid) :: rest => ValidAll9NBStep net uid vid ∧ ValidAll9NBSched (stepOpNet nbBridgeOf net uid vid).1 rest
def ctI : ClosedTerm := ⟨.lam (.var 0), by simp [UTLC.ClosedAt]⟩
def ctD : ClosedTerm := ⟨.lam (.app (.var 0) (.var 0)), by simp [UTLC.ClosedAt]⟩
def ctKXI : ClosedTerm := ⟨.lam (.app (.app (.lam (.lam (.var 1))) (.var 0)) (.lam (.var 0))), by simp [UTLC.ClosedAt]⟩
def ctD_DI : ClosedTerm := ⟨.app (.lam (.app (.var 0) (.var 0))) (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 0))), by simp [UTLC.ClosedAt]⟩
def ctC2_C2 : ClosedTerm :=
  let c2 := UTLC.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
  ⟨.app c2 c2, by simp [UTLC.ClosedAt, c2]⟩
def ctS509_KXI : ClosedTerm :=
  let c2 := UTLC.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))); let d := UTLC.lam (.app (.var 0) (.var 0)); let k := UTLC.lam (.lam (.var 1)); let i := UTLC.lam (.var 0)
  ⟨.lam (.app (.app (.app c2 (.lam (.lam (.app (.var 1) (.app d (.lam (.var 1))))))) (.app k (.var 0))) i), by simp [UTLC.ClosedAt, c2, d, k, i]⟩
private def setNodeFn {α : Type} (g : PortEndpoint → α) (nid : Nat) (f : PortSlot → α) : PortEndpoint → α | .node id sl => if id = nid then f sl else g (.node id sl) | ep => g ep
private theorem setNodeFn_old {α : Type} (g : PortEndpoint → α) (nid : Nat) (f : PortSlot → α) {ep : PortEndpoint} (h : ∀ sl, ep ≠ .node nid sl) : setNodeFn g nid f ep = g ep := by
  cases ep with | root => rfl | sock _ => rfl | node id sl => change (if id = nid then f sl else g (.node id sl)) = g (.node id sl); have hne : id ≠ nid := fun heq => h sl (by rw [heq]); simp [hne]
private def EmptyTokCtx (c : TokCtx) : Prop := c = []
private theorem emptyTokCtx_wf : ∀ c, EmptyTokCtx c → AllTokWF c := fun _ hc _ h => by rw [hc] at h; cases h
private theorem emptyTokCtx_swap : DisjTokSwapClosed EmptyTokCtx := fun a _ _ _ _ _ _ h => by cases a <;> simp [EmptyTokCtx] at h
private theorem emptyTokCtx_real : ∀ σ, ∃ c, TokConsistentWith σ c ∧ EmptyTokCtx c := fun _ => ⟨[], trivial, rfl⟩
private def UnitChainTokCtx : Nat → TokCtx → Prop | 0, c => c = [] | k + 1, c => ∃ b : Bool, ∃ c' : TokCtx, c = (FanTok.unit, b) :: c' ∧ (if b then UnitChainTokCtx k c' else c' = [])
private theorem unitChainTokCtx_allUnit (k : Nat) : ∀ c, UnitChainTokCtx k c → ∀ p ∈ c, p.1 = FanTok.unit := by
  induction k with | zero => intro c hc _ h; rw [hc] at h; cases h | succ _ ih =>
    intro c hc p hp; rcases hc with ⟨b, c', rfl, hc'⟩; rcases List.mem_cons.mp hp with rfl | hr; rfl; cases b with | false => rw [hc'] at hr; cases hr | true => exact ih c' hc' p hr
private theorem unitChainTokCtx_wf_hiLeOne (k : Nat) : ∀ c, UnitChainTokCtx k c → AllTokHiLeOne c ∧ AllTokWF c := fun c hc => ⟨fun p hp => by rw [unitChainTokCtx_allUnit k c hc p hp]; exact ⟨PosRat.le_refl _, PosRat.le_refl _⟩, fun p hp => by rw [unitChainTokCtx_allUnit k c hc p hp]; exact FanTok.unit_wf⟩
private theorem unitChainTokCtx_swap (k : Nat) : DisjTokSwapClosed (UnitChainTokCtx k) := by intro a d t1 t2 b1 b2 hdisj h; have hu := unitChainTokCtx_allUnit k _ h; have ht1 := hu (t1, b1) (List.mem_append_right _ (List.mem_cons_self ..)); have ht2 := hu (t2, b2) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))); subst ht1; subst ht2; exact False.elim (tokDisj_irrefl FanTok.unit_wf hdisj)
private theorem unitChainTokCtx_real (k : Nat) : ∀ σ : TokOracle, ∃ c, TokConsistentWith σ c ∧ UnitChainTokCtx k c := by
  induction k with
  | zero => intro _; exact ⟨[], trivial, rfl⟩
  | succ _ ih => intro σ; cases hb : σ FanTok.unit 0 with | false => exact ⟨[(FanTok.unit, false)], ⟨hb.symm, trivial⟩, false, [], rfl, rfl⟩ | true => obtain ⟨c', hcon', huc'⟩ := ih (tailTokOracle FanTok.unit σ); exact ⟨(FanTok.unit, true) :: c', ⟨hb.symm, hcon'⟩, true, c', rfl, huc'⟩
private theorem unitChainTokCtx_popGate (k : Nat) (c : TokCtx) : UnitChainTokCtx (k + 1) c ↔ ∃ b c', PopTokCtx FanTok.unit b c c' ∧ (if b then UnitChainTokCtx k c' else c' = []) := by
  constructor
  · rintro ⟨b, c', rfl, hc'⟩; exact ⟨b, c', PopTokCtx.here c', hc'⟩
  · rintro ⟨b, c', hpop, hc'⟩; cases hpop with
    | here => exact ⟨b, c', rfl, hc'⟩
    | skip u b' hdisj _ => have hu : u = FanTok.unit := by cases b with | false => cases hc' | true => exact unitChainTokCtx_allUnit k _ hc' (u, b') (List.mem_cons_self ..)
                           subst hu; exact False.elim (tokDisj_irrefl FanTok.unit_wf hdisj)
private theorem addNode_compileFullInv (st : OpCompileState) (V : PortEndpoint → TokCtx → Prop) (slk : PortEndpoint → Nat) (pol : PortEndpoint → Bool) (hI : CompileFullInv st V slk pol) (tag : NodeTag) (orig : Nat) (fV : PortSlot → TokCtx → Prop) (fS : PortSlot → Nat) (hwf : ∀ sl c, fV sl c → AllTokWF c) (hsw : ∀ sl, DisjTokSwapClosed (fV sl)) (hreal : ∀ sl σ, ∃ c, TokConsistentWith σ c ∧ fV sl c)
    (hFS : isFanTag tag → fS .p1 = fS .p0 ∧ fS .p2 = fS .p0) (hAS : tag = .negTag .app → fS .p1 = fS .p0 ∧ fS .p2 = fS .p0) (hLS : tag = .posTag .lam → fS .p1 = fS .p0 + 1 ∧ fS .p2 = fS .p0 + 1) (hLE2 : tag = .posTag .lam → (∀ c, fV .p2 c → c = []) ∧ (∀ c, fV .p1 c → AllTokHiLeOne c)) (hF : isFanTag tag → ∀ c, fV .p0 c ↔ ∃ b c', PopTokCtx FanTok.unit b c c' ∧ fV (if b then .p2 else .p1) c') (hA : tag = .negTag .app → (∀ c, fV .p1 c ↔ fV .p0 c) ∧ (∀ c, fV .p2 c ↔ fV .p0 c))
    (hL : tag = .posTag .lam → (∀ c, fV .p2 c ↔ ∃ c0, fV .p0 c0 ∧ c = shiftUpTokCtx c0) ∧ ∃ Low : TokCtx → Prop, (∀ cl, Low cl → AllTokHiLeOne cl ∧ AllTokWF cl) ∧ DisjTokSwapClosed Low ∧ (∀ σ, ∃ cl, TokConsistentWith σ cl ∧ Low cl) ∧ (∀ c, fV .p1 c ↔ SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ fV .p0 c0)) :
    let res := st.addNode tag orig; let V' := setNodeFn V st.nextId fV; let slk' := setNodeFn slk st.nextId fS; let pol' := setNodeFn pol st.nextId (isPosPort tag)
    CompileFullInv res.1 V' slk' pol' ∧
    (∀ id < st.nextId, ∀ sl, V' (.node id sl) = V (.node id sl) ∧ slk' (.node id sl) = slk (.node id sl) ∧ pol' (.node id sl) = pol (.node id sl)) ∧
    (V' .root = V .root ∧ slk' .root = slk .root ∧ pol' .root = pol .root) ∧ st.nextId < res.1.nextId := by
  dsimp only [OpCompileState.addNode]; have holdV : ∀ id < st.nextId, ∀ sl, setNodeFn V st.nextId fV (.node id sl) = V (.node id sl) := fun id hid sl => setNodeFn_old V st.nextId fV (fun _ h => by cases h; omega); have holdS : ∀ id < st.nextId, ∀ sl, setNodeFn slk st.nextId fS (.node id sl) = slk (.node id sl) := fun id hid sl => setNodeFn_old slk st.nextId fS (fun _ h => by cases h; omega)
  have holdP : ∀ id < st.nextId, ∀ sl, setNodeFn pol st.nextId (isPosPort tag) (.node id sl) = pol (.node id sl) := fun id hid sl => setNodeFn_old pol st.nextId (isPosPort tag) (fun _ h => by cases h; omega); have hneEp : ∀ {α : Type} (g : PortEndpoint → α) (f : PortSlot → α) (ep : PortEndpoint), (∀ id sl, ep = .node id sl → id < st.nextId) → setNodeFn g st.nextId f ep = g ep := fun g f ep hep => setNodeFn_old g st.nextId f (fun sl heq => by have := hep st.nextId sl heq; omega)
  refine ⟨⟨?_, ?_, hI.noSock, ?_, hI.polRoot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun id hid sl => ⟨holdV id hid sl, holdS id hid sl, holdP id hid sl⟩, ⟨rfl, rfl, rfl⟩, by omega⟩
  · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h; dsimp only; omega; have := hI.idLt nd h; dsimp only; omega
  · intro a ha b hb heq; rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    { rfl }; { have := hI.idLt b hb'; dsimp only at heq; exfalso; omega }; { have := hI.idLt a ha'; dsimp only at heq; exfalso; omega }; { exact hI.nodup a ha' b hb' heq }
  · intro e he; exact ⟨fun id sl h => by have := (hI.wireLt e he).1 id sl h; dsimp only; omega, fun id sl h => by have := (hI.wireLt e he).2 id sl h; dsimp only; omega⟩
  · intro nd hnd sl; rcases List.mem_cons.mp hnd with rfl | h; simp [setNodeFn]; rw [holdP _ (hI.idLt nd h)]; exact hI.polNode nd h sl
  { intro e he; rw [hneEp pol _ e.src (hI.wireLt e he).1, hneEp pol _ e.dst (hI.wireLt e he).2]; exact hI.polWire e he }; { intro e he; rw [hneEp slk _ e.src (hI.wireLt e he).1, hneEp slk _ e.dst (hI.wireLt e he).2]; exact hI.wireGenx e he }
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h; simp only [setNodeFn, ↓reduceIte]; exact hFS ht; rw [holdS _ (hI.idLt nd h), holdS _ (hI.idLt nd h), holdS _ (hI.idLt nd h)]; exact hI.fanSlack nd h ht
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h; simp only [setNodeFn, ↓reduceIte]; exact hAS ht; rw [holdS _ (hI.idLt nd h), holdS _ (hI.idLt nd h), holdS _ (hI.idLt nd h)]; exact hI.appSlack nd h ht
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h; simp only [setNodeFn, ↓reduceIte]; exact hLS ht; rw [holdS _ (hI.idLt nd h), holdS _ (hI.idLt nd h), holdS _ (hI.idLt nd h)]; exact hI.lamSlack nd h ht
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h; simp only [setNodeFn, ↓reduceIte]; exact hLE2 ht; rw [holdV _ (hI.idLt nd h), holdV _ (hI.idLt nd h)]; exact hI.lamEmpty2 nd h ht
  · intro ep c hc; cases ep with | root => exact hI.wfCtx .root c hc | sock k => exact hI.wfCtx (.sock k) c hc | node id sl => dsimp only [setNodeFn] at hc; split at hc; exact hwf sl c hc; exact hI.wfCtx _ c hc
  · intro ep; cases ep with | root => exact hI.swapClosed .root | sock k => exact hI.swapClosed (.sock k) | node id sl => dsimp only [setNodeFn]; split; exact hsw sl; exact hI.swapClosed _
  · intro e he c; rw [hneEp V _ e.src (hI.wireLt e he).1, hneEp V _ e.dst (hI.wireLt e he).2]; exact hI.wireLaw e he c
  · intro nd hnd ht c; rcases List.mem_cons.mp hnd with rfl | h
    · dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl, dupLamCount]; have h0 : barrierPt PosHomeo.id 0 = none := by unfold barrierPt; simp
      rw [show (⟨⟨barrierPt PosHomeo.id 0, PosHomeo.id.fwd PosRat.one⟩, ⟨barrierPt PosHomeo.id 0, PosHomeo.id.fwd PosRat.one⟩⟩ : FanTok) = FanTok.unit by rw [h0]; rfl]; simp only [setNodeFn, ↓reduceIte]; simpa [Bool.apply_cond] using hF ht c
    · have hite : ∀ b : Bool, setNodeFn V st.nextId fV (if b then .node nd.id .p2 else .node nd.id .p1) = V (if b then .node nd.id .p2 else .node nd.id .p1) := fun b => by cases b <;> exact holdV _ (hI.idLt nd h) _
      simp only [holdV _ (hI.idLt nd h) .p0, hite]; exact hI.fanLaw nd h ht c
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    { simp only [setNodeFn, ↓reduceIte]; exact hA ht }; { have hA0 := hI.appLaw nd h ht; exact ⟨fun c => by rw [holdV _ (hI.idLt nd h), holdV _ (hI.idLt nd h)]; exact hA0.1 c, fun c => by rw [holdV _ (hI.idLt nd h), holdV _ (hI.idLt nd h)]; exact hA0.2 c⟩ }
  · intro nd hnd ht; rcases List.mem_cons.mp hnd with rfl | h
    { simp only [setNodeFn, ↓reduceIte]; exact hL ht }; { obtain ⟨h2, Low, hLow⟩ := hI.lamLaw nd h ht; refine ⟨fun c => by rw [holdV _ (hI.idLt nd h), holdV _ (hI.idLt nd h)]; exact h2 c, Low, hLow.1, hLow.2.1, hLow.2.2.1, fun c => by rw [holdV _ (hI.idLt nd h), holdV _ (hI.idLt nd h)]; exact hLow.2.2.2 c⟩ }
  · intro nd hnd sl σ; rcases List.mem_cons.mp hnd with rfl | h; simp only [setNodeFn, ↓reduceIte]; exact hreal sl σ; rw [holdV _ (hI.idLt nd h)]; exact hI.realizable nd h sl σ
private theorem addWire_compileFullInv (st : OpCompileState) (V : PortEndpoint → TokCtx → Prop) (slk : PortEndpoint → Nat) (pol : PortEndpoint → Bool) (hI : CompileFullInv st V slk pol) (src dst : PortEndpoint) (w : PosHomeo) (hnsS : ∀ k, src ≠ .sock k) (hnsD : ∀ k, dst ≠ .sock k) (hltS : ∀ id sl, src = .node id sl → id < st.nextId) (hltD : ∀ id sl, dst = .node id sl → id < st.nextId) (hpolS : pol src = true) (hpolD : pol dst = false) (hgenx : slk src ≤ slk dst ∧ PointwiseEq w (iterateHomeo genx (slk dst - slk src)))
    (hwlaw : ∀ c, V src c ↔ V dst (mapTokCtx w c)) : CompileFullInv (st.addWire src dst w) V slk pol :=
  ⟨hI.idLt, hI.nodup, fun e he k => by rcases List.mem_cons.mp he with rfl | h; exact ⟨hnsS k, hnsD k⟩; exact hI.noSock e h k, fun e he => by rcases List.mem_cons.mp he with rfl | h; exact ⟨hltS, hltD⟩; exact hI.wireLt e h, hI.polRoot, hI.polNode, fun e he => by rcases List.mem_cons.mp he with rfl | h; exact ⟨hpolS, hpolD⟩; exact hI.polWire e h, fun e he => by rcases List.mem_cons.mp he with rfl | h; exact hgenx; exact hI.wireGenx e h, hI.fanSlack, hI.appSlack, hI.lamSlack, hI.lamEmpty2, hI.wfCtx, hI.swapClosed,
   fun e he c => by rcases List.mem_cons.mp he with rfl | h; exact hwlaw c; exact hI.wireLaw e h c, hI.fanLaw, hI.appLaw, hI.lamLaw, hI.realizable⟩
private theorem wireVarUsesOp_compileFullInv (lo loW d : Nat) (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : OpCompileState) (V : PortEndpoint → TokCtx → Prop) (slk : PortEndpoint → Nat) (pol : PortEndpoint → Bool) (hI : CompileFullInv st V slk pol) (hlo : lo < loW) (hloW : loW ≤ st.nextId) (hsrcNd : ∃ id sl, srcEp = .node id sl ∧ (id = lo ∨ loW ≤ id) ∧ id < st.nextId) (hsrcV : V srcEp = UnitChainTokCtx (uses.length - 1)) (hsrcSlk : slk srcEp = d) (hsrcPol : pol srcEp = true)
    (huses : ∀ p ∈ uses, (∃ id sl, p.1 = .node id sl ∧ lo ≤ id ∧ id < st.nextId) ∧ V p.1 = EmptyTokCtx ∧ slk p.1 = d + p.2 ∧ pol p.1 = false) : ∃ (V' : PortEndpoint → TokCtx → Prop) (slk' : PortEndpoint → Nat) (pol' : PortEndpoint → Bool),
      let st' := wireVarUsesOp srcEp uses st
      CompileFullInv st' V' slk' pol' ∧ st.nextId ≤ st'.nextId ∧
      (∀ id < st.nextId, ∀ sl, V' (.node id sl) = V (.node id sl) ∧ slk' (.node id sl) = slk (.node id sl) ∧ pol' (.node id sl) = pol (.node id sl)) ∧
      (V' .root = V .root ∧ slk' .root = slk .root ∧ pol' .root = pol .root) ∧
      (∀ id, st.nextId ≤ id → id < st'.nextId → slk' (.node id .p0) = d ∧ slk' (.node id .p1) = d ∧ slk' (.node id .p2) = d) ∧
      (∀ nd ∈ st'.nodes, nd ∈ st.nodes ∨ (st.nextId ≤ nd.id ∧ nd.tag ≠ .posTag .lam)) ∧
      (∀ e ∈ st'.wires, e ∈ st.wires ∨ (∃ id sl, e.src = .node id sl ∧ (id = lo ∨ loW ≤ id) ∧ id < st'.nextId) ∧
        (∃ id sl, e.dst = .node id sl ∧ lo ≤ id ∧ id < st'.nextId)) := by
  induction uses generalizing srcEp st V slk pol with
  | nil =>
    dsimp only [wireVarUsesOp]; rcases hsrcNd with ⟨sid, ssl, rfl, hsidOr, hsidLt⟩
    have h1 := addNode_compileFullInv st V slk pol hI (.negTag .eraNeg) 0 (fun _ => EmptyTokCtx) (fun _ => d)
      (fun _ => emptyTokCtx_wf) (fun _ => emptyTokCtx_swap) (fun _ => emptyTokCtx_real) (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun h => by cases h)
    let st1 := (st.addNode (.negTag .eraNeg) 0).1; let V1 := setNodeFn V st.nextId (fun _ => EmptyTokCtx); let S1 := setNodeFn slk st.nextId (fun _ => d); let P1 := setNodeFn pol st.nextId (isPosPort (.negTag .eraNeg)); have hsrcV1 : V1 (.node sid ssl) = EmptyTokCtx := by dsimp only [V1]; rw [(h1.2.1 sid hsidLt ssl).1, hsrcV]; rfl
    have hsrcS1 : S1 (.node sid ssl) = d := (by dsimp only [S1]; rw [(h1.2.1 sid hsidLt ssl).2.1, hsrcSlk]); have hsrcP1 : P1 (.node sid ssl) = true := by dsimp only [P1]; rw [(h1.2.1 sid hsidLt ssl).2.2, hsrcPol]
    have h2 := addWire_compileFullInv st1 V1 S1 P1 h1.1 (.node sid ssl) (.node st.nextId .p0) PosHomeo.id (fun _ h => by cases h) (fun _ h => by cases h)
      (fun id sl h => by cases h; exact Nat.lt_trans hsidLt h1.2.2.2) (fun id sl h => by cases h; exact h1.2.2.2) hsrcP1 (by simp [P1, setNodeFn, isPosPort])
      ⟨by simp [hsrcS1, S1, setNodeFn], by simp [hsrcS1, S1, setNodeFn]; exact homeoEq_refl _⟩ (fun c => by rw [mapTokCtx_id, hsrcV1]; simp [V1, setNodeFn])
    refine ⟨V1, S1, P1, h2, Nat.le_of_lt h1.2.2.2, h1.2.1, h1.2.2.1, ?_, ?_, ?_⟩
    · intro id hge hlt; have hid : id = st.nextId := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hge; subst hid; exact ⟨by simp [S1, setNodeFn], by simp [S1, setNodeFn], by simp [S1, setNodeFn]⟩
    · intro nd hnd; rcases List.mem_cons.mp hnd with rfl | h; exact Or.inr ⟨Nat.le_refl _, fun hc => by cases hc⟩; exact Or.inl h
    · intro e he; rcases List.mem_cons.mp he with rfl | h
      { exact Or.inr ⟨⟨sid, ssl, rfl, hsidOr, Nat.lt_trans hsidLt h1.2.2.2⟩, ⟨st.nextId, .p0, rfl, Nat.le_trans (Nat.le_of_lt hlo) hloW, h1.2.2.2⟩⟩ }; { exact Or.inl h }
  | cons u rest ih =>
    rcases u with ⟨ep1, k1⟩; rcases hsrcNd with ⟨sid, ssl, rfl, hsidOr, hsidLt⟩
    cases rest with
    | nil =>
      dsimp only [wireVarUsesOp]; have hu := huses (ep1, k1) (List.mem_cons_self ..); rcases hu.1 with ⟨id1, sl1, rfl, h1lo, h1lt⟩
      have hsrc0 : V (.node sid ssl) = EmptyTokCtx := by rw [hsrcV]; rfl
      have h2 := addWire_compileFullInv st V slk pol hI (.node sid ssl) (.node id1 sl1) (iterateHomeo genx k1) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun id sl h => by cases h; exact hsidLt) (fun id sl h => by cases h; exact h1lt) hsrcPol hu.2.2.2
        ⟨by rw [hsrcSlk, hu.2.2.1]; exact Nat.le_add_right _ _, by rw [hsrcSlk, hu.2.2.1, Nat.add_sub_cancel_left]; exact homeoEq_refl _⟩
        (fun c => by rw [hsrc0, hu.2.1]; unfold EmptyTokCtx; exact ⟨fun h => by rw [h]; rfl, fun h => by cases c with | nil => rfl | cons _ _ => simp [mapTokCtx] at h⟩)
      exact ⟨V, slk, pol, h2, Nat.le_refl _, fun _ _ _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun id hge hlt => False.elim (Nat.not_lt_of_ge hge hlt), fun _ h => Or.inl h, fun e he => by rcases List.mem_cons.mp he with rfl | h0; exact Or.inr ⟨⟨sid, ssl, rfl, hsidOr, hsidLt⟩, ⟨id1, sl1, rfl, h1lo, h1lt⟩⟩; exact Or.inl h0⟩
    | cons u2 rest2 =>
      dsimp only [wireVarUsesOp]; have hu1 := huses (ep1, k1) (List.mem_cons_self ..); rcases hu1.1 with ⟨id1, sl1, rfl, h1lo, h1lt⟩
      let lenR := (u2 :: rest2).length; have hlenEq : ((PortEndpoint.node id1 sl1, k1) :: u2 :: rest2).length - 1 = (lenR - 1) + 1 := by simp [lenR]
      let fN : PortSlot → TokCtx → Prop := fun sl => match sl with | .p0 => UnitChainTokCtx ((lenR - 1) + 1) | .p1 => EmptyTokCtx | .p2 => UnitChainTokCtx (lenR - 1)
      have h1 := addNode_compileFullInv st V slk pol hI (.negTag .dupNeg) st.nextOrigin fN (fun _ => d)
        (fun sl => by cases sl with | p0 => exact fun c h => (unitChainTokCtx_wf_hiLeOne _ c h).2 | p1 => exact emptyTokCtx_wf | p2 => exact fun c h => (unitChainTokCtx_wf_hiLeOne _ c h).2)
        (fun sl => by cases sl with | p0 => exact unitChainTokCtx_swap _ | p1 => exact emptyTokCtx_swap | p2 => exact unitChainTokCtx_swap _)
        (fun sl => by cases sl with | p0 => exact unitChainTokCtx_real _ | p1 => exact emptyTokCtx_real | p2 => exact unitChainTokCtx_real _)
        (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        (fun _ c => by simpa [fN, Bool.apply_cond, EmptyTokCtx] using unitChainTokCtx_popGate (lenR - 1) c) (fun h => by cases h) (fun h => by cases h)
      let st1 := (st.addNode (.negTag .dupNeg) st.nextOrigin).1; let V1 := setNodeFn V st.nextId fN; let S1 := setNodeFn slk st.nextId (fun _ => d); let P1 := setNodeFn pol st.nextId (isPosPort (.negTag .dupNeg)); have hsrcV1 : V1 (.node sid ssl) = UnitChainTokCtx ((lenR - 1) + 1) := by dsimp only [V1]; rw [(h1.2.1 sid hsidLt ssl).1, hsrcV, hlenEq]
      have hsrcS1 : S1 (.node sid ssl) = d := (by dsimp only [S1]; rw [(h1.2.1 sid hsidLt ssl).2.1, hsrcSlk]); have hsrcP1 : P1 (.node sid ssl) = true := by dsimp only [P1]; rw [(h1.2.1 sid hsidLt ssl).2.2, hsrcPol]
      have hep1V : V1 (.node id1 sl1) = EmptyTokCtx := (by dsimp only [V1]; rw [(h1.2.1 id1 h1lt sl1).1, hu1.2.1]); have hep1S : S1 (.node id1 sl1) = d + k1 := by dsimp only [S1]; rw [(h1.2.1 id1 h1lt sl1).2.1, hu1.2.2.1]
      have hep1P : P1 (.node id1 sl1) = false := by dsimp only [P1]; rw [(h1.2.1 id1 h1lt sl1).2.2, hu1.2.2.2]
      have h2 := addWire_compileFullInv st1 V1 S1 P1 h1.1 (.node sid ssl) (.node st.nextId .p0) PosHomeo.id (fun _ h => by cases h) (fun _ h => by cases h)
        (fun id sl h => by cases h; exact Nat.lt_trans hsidLt h1.2.2.2) (fun id sl h => by cases h; exact h1.2.2.2) hsrcP1 (by simp [P1, setNodeFn, isPosPort])
        ⟨by simp [hsrcS1, S1, setNodeFn], by simp [hsrcS1, S1, setNodeFn]; exact homeoEq_refl _⟩ (fun c => by rw [mapTokCtx_id, hsrcV1]; simp [V1, setNodeFn, fN])
      have h3 := addWire_compileFullInv _ V1 S1 P1 h2 (.node st.nextId .p1) (.node id1 sl1) (iterateHomeo genx k1) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun id sl h => by cases h; exact h1.2.2.2) (fun id sl h => by cases h; exact Nat.lt_trans h1lt h1.2.2.2) (by simp [P1, setNodeFn, isPosPort]) hep1P
        ⟨by simp only [S1, setNodeFn, ↓reduceIte, hep1S]; exact Nat.le_add_right _ _, by simp only [S1, setNodeFn, ↓reduceIte, hep1S, Nat.add_sub_cancel_left]; exact homeoEq_refl _⟩
        (fun c => by rw [hep1V]; simp only [V1, setNodeFn, ↓reduceIte, fN, EmptyTokCtx]; exact ⟨fun h => by rw [h]; rfl, fun h => by cases c with | nil => rfl | cons _ _ => simp [mapTokCtx] at h⟩)
      have hrec := ih (.node st.nextId .p2) _ V1 S1 P1 h3 (Nat.le_trans hloW (Nat.le_of_lt h1.2.2.2))
        ⟨st.nextId, .p2, rfl, Or.inr hloW, h1.2.2.2⟩
        (by simp [V1, setNodeFn, fN, lenR]) (by simp [S1, setNodeFn]) (by simp [P1, setNodeFn, isPosPort])
        (by
          intro p hp; have hp0 := huses p (List.mem_cons_of_mem _ hp); rcases hp0.1 with ⟨idp, slp, hep, hplo, hplt⟩
          exact ⟨⟨idp, slp, hep, hplo, Nat.lt_trans hplt h1.2.2.2⟩, by rw [hep]; dsimp only [V1]; rw [(h1.2.1 idp hplt slp).1, ← hep]; exact hp0.2.1, by rw [hep]; dsimp only [S1]; rw [(h1.2.1 idp hplt slp).2.1, ← hep]; exact hp0.2.2.1, by rw [hep]; dsimp only [P1]; rw [(h1.2.1 idp hplt slp).2.2, ← hep]; exact hp0.2.2.2⟩)
      rcases hrec with ⟨VF, SF, PF, hIF, hleF, holdF, hrootF, hidsF, hndsF, hwrsF⟩
      refine ⟨VF, SF, PF, hIF, Nat.le_trans (Nat.le_of_lt h1.2.2.2) hleF, ?_, ⟨hrootF.1.trans h1.2.2.1.1, hrootF.2.1.trans h1.2.2.1.2.1, hrootF.2.2.trans h1.2.2.1.2.2⟩, ?_, ?_, ?_⟩
      · intro id hid sl; have hF := holdF id (Nat.lt_trans hid h1.2.2.2) sl; have hO := h1.2.1 id hid sl; exact ⟨hF.1.trans hO.1, hF.2.1.trans hO.2.1, hF.2.2.trans hO.2.2⟩
      · intro id hge hlt; rcases Decidable.em (id = st.nextId) with rfl | hne
        { exact ⟨by rw [(holdF st.nextId h1.2.2.2 .p0).2.1]; simp [S1, setNodeFn], by rw [(holdF st.nextId h1.2.2.2 .p1).2.1]; simp [S1, setNodeFn], by rw [(holdF st.nextId h1.2.2.2 .p2).2.1]; simp [S1, setNodeFn]⟩ }; { exact hidsF id (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge (Ne.symm hne))) hlt }
      · intro nd hnd; rcases hndsF nd hnd with hnd3 | hndNew
        · rcases List.mem_cons.mp hnd3 with rfl | hnd0; exact Or.inr ⟨Nat.le_refl _, fun hc => by cases hc⟩; exact Or.inl hnd0
        · exact Or.inr ⟨Nat.le_trans (Nat.le_of_lt h1.2.2.2) hndNew.1, hndNew.2⟩
      · intro e he; rcases hwrsF e he with he3 | heNew
        · rcases List.mem_cons.mp he3 with rfl | he2
          · exact Or.inr ⟨⟨st.nextId, .p1, rfl, Or.inr hloW, Nat.lt_of_lt_of_le h1.2.2.2 hleF⟩, ⟨id1, sl1, rfl, h1lo, Nat.lt_of_lt_of_le (Nat.lt_trans h1lt h1.2.2.2) hleF⟩⟩
          · rcases List.mem_cons.mp he2 with rfl | he0
            { exact Or.inr ⟨⟨sid, ssl, rfl, hsidOr, Nat.lt_of_lt_of_le (Nat.lt_trans hsidLt h1.2.2.2) hleF⟩, ⟨st.nextId, .p0, rfl, Nat.le_trans (Nat.le_of_lt hlo) hloW, Nat.lt_of_lt_of_le h1.2.2.2 hleF⟩⟩ }; { exact Or.inl he0 }
        · exact Or.inr heNew
private theorem compileOpRec_compileFullInv (t : UTLC) : ∀ (d : Nat) (st : OpCompileState) (V : PortEndpoint → TokCtx → Prop) (slk : PortEndpoint → Nat) (pol : PortEndpoint → Bool), CompileFullInv st V slk pol → ∃ (V' : PortEndpoint → TokCtx → Prop) (slk' : PortEndpoint → Nat) (pol' : PortEndpoint → Bool),
        let res := compileOpRec t st
        CompileFullInv res.2.2 V' slk' pol' ∧ st.nextId ≤ res.2.2.nextId ∧
        (∀ id < st.nextId, ∀ sl, V' (.node id sl) = V (.node id sl) ∧ slk' (.node id sl) = slk (.node id sl) ∧ pol' (.node id sl) = pol (.node id sl)) ∧
        (V' .root = V .root ∧ slk' .root = slk .root ∧ pol' .root = pol .root) ∧
        (∀ ep, res.1 = .port ep → (ep = .node st.nextId .p0 ∨ ep = .node st.nextId .p2) ∧ st.nextId < res.2.2.nextId ∧ V' ep = EmptyTokCtx ∧ slk' ep = d ∧ pol' ep = true) ∧
        (∀ e ∈ res.2.1, (∃ id sl, e.2.1 = .node id sl ∧ st.nextId ≤ id ∧ id < res.2.2.nextId) ∧ V' e.2.1 = EmptyTokCtx ∧ slk' e.2.1 = d + e.2.2 ∧ pol' e.2.1 = false) ∧
        (∀ id, st.nextId ≤ id → id < res.2.2.nextId → d ≤ slk' (.node id .p0) ∧ d ≤ slk' (.node id .p1) ∧ d ≤ slk' (.node id .p2)) ∧
        (∀ nd ∈ res.2.2.nodes, nd ∈ st.nodes ∨ st.nextId ≤ nd.id) ∧
        (∀ e ∈ res.2.2.wires, e ∈ st.wires ∨ (∃ id sl, e.src = .node id sl ∧ st.nextId ≤ id ∧ id < res.2.2.nextId) ∧ (∃ id sl, e.dst = .node id sl ∧ st.nextId ≤ id ∧ id < res.2.2.nextId)) ∧
        (∀ L ∈ res.2.2.nodes, st.nextId ≤ L.id → L.tag = .posTag .lam → ∃ hi, L.id < hi ∧ hi ≤ res.2.2.nextId ∧ (∀ e ∈ res.2.2.wires, inIdBox L.id hi e.src = true → e.src ≠ .node L.id .p0 → inIdBox L.id hi e.dst = true ∧ e.dst ≠ .node L.id .p0) ∧
            (∀ id, L.id < id → id < hi → slk' (.node L.id .p1) ≤ slk' (.node id .p0) ∧ slk' (.node L.id .p1) ≤ slk' (.node id .p1) ∧ slk' (.node L.id .p1) ≤ slk' (.node id .p2))) := by
  induction t with
  | var k => intro d st V slk pol hI; exact ⟨V, slk, pol, hI, Nat.le_refl _, fun _ _ _ => ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2)), (fun _ h => Or.inl h), (fun _ h => Or.inl h), fun L hL hge _ => False.elim (Nat.not_lt_of_ge hge (hI.idLt L hL))⟩
  | lam body ih =>
    intro d st V slk pol hI; dsimp only [compileOpRec, OpCompileState.addNode]; let st1 : OpCompileState := { nodes := ⟨st.nextId, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: st.nodes, wires := st.wires, nextId := st.nextId + 1, nextOrigin := st.nextOrigin }; let resB := compileOpRec body st1
    let p3 := match resB.1 with | .port ep => (resB.2.1, resB.2.2.addWire ep (.node st.nextId .p2) PosHomeo.id) | .var k => ((k, .node st.nextId .p2, 0) :: resB.2.1, resB.2.2)
    let boundUses := p3.1.filterMap (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none); let kDepth := boundUses.length - 1
    let fL : PortSlot → TokCtx → Prop := fun sl => match sl with | .p0 => EmptyTokCtx | .p1 => UnitChainTokCtx kDepth | .p2 => EmptyTokCtx
    let fS : PortSlot → Nat := fun sl => match sl with | .p0 => d | .p1 => d + 1 | .p2 => d + 1
    have hL_lam : (∀ c, fL .p2 c ↔ ∃ c0, fL .p0 c0 ∧ c = shiftUpTokCtx c0) ∧ ∃ Low : TokCtx → Prop, (∀ cl, Low cl → AllTokHiLeOne cl ∧ AllTokWF cl) ∧ DisjTokSwapClosed Low ∧ (∀ σ, ∃ cl, TokConsistentWith σ cl ∧ Low cl) ∧ (∀ c, fL .p1 c ↔ SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ fL .p0 c0) := by
      refine ⟨fun c => by simp only [fL, EmptyTokCtx]; exact ⟨fun h => ⟨[], rfl, by rw [h]; rfl⟩, fun ⟨_, h1, h2⟩ => by rw [h1] at h2; exact h2⟩, UnitChainTokCtx kDepth, unitChainTokCtx_wf_hiLeOne kDepth, unitChainTokCtx_swap kDepth, unitChainTokCtx_real kDepth, fun c => ?_⟩; dsimp only [fL, EmptyTokCtx]; constructor
      · intro hc; have hwh := unitChainTokCtx_wf_hiLeOne kDepth c hc; exact ⟨fun p hp => ⟨hwh.2 p hp, Or.inl (hwh.1 p hp)⟩, by rw [lowTokPart_of_allTokHiLeOne hwh.1]; exact hc, [], by rw [highTokPart_of_allTokHiLeOne hwh.2 hwh.1]; rfl, rfl⟩
      · rintro ⟨hsp, hlow, c0, hhi, rfl⟩
        have hallLow : AllTokHiLeOne c := fun p hp => by rcases (hsp p hp).2 with h1 | h2; exact h1; have hm : p ∈ highTokPart c := List.mem_filter.mpr ⟨hp, (isTokGeOneBool_iff p.1).mpr h2⟩; rw [hhi] at hm; cases hm
        rwa [lowTokPart_of_allTokHiLeOne hallLow] at hlow
    have h1 := addNode_compileFullInv st V slk pol hI (.posTag .lam) 0 fL fS
      (fun sl => by cases sl with | p0 => exact emptyTokCtx_wf | p1 => exact fun c h => (unitChainTokCtx_wf_hiLeOne kDepth c h).2 | p2 => exact emptyTokCtx_wf)
      (fun sl => by cases sl with | p0 => exact emptyTokCtx_swap | p1 => exact unitChainTokCtx_swap kDepth | p2 => exact emptyTokCtx_swap)
      (fun sl => by cases sl with | p0 => exact emptyTokCtx_real | p1 => exact unitChainTokCtx_real kDepth | p2 => exact emptyTokCtx_real)
      (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩)
      (fun _ => ⟨fun _ h => h, fun c h => (unitChainTokCtx_wf_hiLeOne kDepth c h).1⟩)
      (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h) (fun _ => hL_lam)
    let V1 := setNodeFn V st.nextId fL; let S1 := setNodeFn slk st.nextId fS; let P1 := setNodeFn pol st.nextId (isPosPort (.posTag .lam)); rcases ih (d + 1) st1 V1 S1 P1 h1.1 with ⟨V2, S2, P2, hI2, hle2, hold2, hroot2, hplug2, henv2, hids2, hnds2, hwrs2, hbox2⟩
    have hlid_lt2 : st.nextId < resB.2.2.nextId := Nat.lt_of_lt_of_le h1.2.2.2 hle2; have h2_lid : ∀ sl, V2 (.node st.nextId sl) = fL sl ∧ S2 (.node st.nextId sl) = fS sl ∧ P2 (.node st.nextId sl) = isPosPort (.posTag .lam) sl := fun sl => by have h := hold2 st.nextId h1.2.2.2 sl; simp only [V1, S1, P1, setNodeFn, ↓reduceIte] at h; exact h
    have hstep3 : CompileFullInv p3.2 V2 S2 P2 ∧ p3.2.nextId = resB.2.2.nextId ∧ p3.2.nodes = resB.2.2.nodes ∧ (∀ e ∈ p3.1, (∃ id sl, e.2.1 = .node id sl ∧ st.nextId ≤ id ∧ id < p3.2.nextId) ∧ V2 e.2.1 = EmptyTokCtx ∧ S2 e.2.1 = (d + 1) + e.2.2 ∧ P2 e.2.1 = false) ∧ (∀ e ∈ p3.2.wires, e ∈ resB.2.2.wires ∨ (e.src = .node (st.nextId + 1) .p0 ∨ e.src = .node (st.nextId + 1) .p2) ∧ e.dst = .node st.nextId .p2) := by
      dsimp only [p3]; cases hbp : resB.1 with
      | port ep =>
        dsimp only; have hp := hplug2 ep hbp
        have hnsE : ∀ k, ep ≠ .sock k := fun k h => by rcases hp.1 with rfl | rfl <;> cases h
        have hltE : ∀ id sl, ep = .node id sl → id < resB.2.2.nextId := fun id sl h => by rcases hp.1 with rfl | rfl <;> (cases h; exact hp.2.1)
        refine ⟨addWire_compileFullInv _ V2 S2 P2 hI2 ep (.node st.nextId .p2) PosHomeo.id hnsE (fun _ h => by cases h) hltE (fun id sl h => by cases h; exact hlid_lt2) hp.2.2.2.2 (h2_lid .p2).2.2 ⟨by rw [hp.2.2.2.1, (h2_lid .p2).2.1]; exact Nat.le_refl _, by rw [hp.2.2.2.1, (h2_lid .p2).2.1, Nat.sub_self]; exact homeoEq_refl _⟩ (fun c => by rw [mapTokCtx_id, hp.2.2.1, (h2_lid .p2).1]), rfl, rfl, fun e he => ?_, fun e he => ?_⟩
        · have he2 := henv2 e he; rcases he2.1 with ⟨id, sl, heq, hlo', hlt'⟩; dsimp only [st1] at hlo'; exact ⟨⟨id, sl, heq, Nat.le_trans (Nat.le_succ _) hlo', hlt'⟩, he2.2⟩
        · rcases List.mem_cons.mp he with rfl | h0; exact Or.inr ⟨hp.1, rfl⟩; exact Or.inl h0
      | var k =>
        dsimp only; refine ⟨hI2, rfl, rfl, fun e he => ?_, fun e he => Or.inl he⟩; rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨⟨st.nextId, .p2, rfl, Nat.le_refl _, hlid_lt2⟩, (h2_lid .p2).1, (h2_lid .p2).2.1, (h2_lid .p2).2.2⟩
        · have he2 := henv2 e hrest; rcases he2.1 with ⟨id, sl, heq, hlo', hlt'⟩; dsimp only [st1] at hlo'; exact ⟨⟨id, sl, heq, Nat.le_trans (Nat.le_succ _) hlo', hlt'⟩, he2.2⟩
    rcases hstep3 with ⟨hI3, hnid3, hnds3, henv3, hwrs3⟩
    have hbound : ∀ u ∈ boundUses, (∃ id sl, u.1 = .node id sl ∧ st.nextId ≤ id ∧ id < p3.2.nextId) ∧ V2 u.1 = EmptyTokCtx ∧ S2 u.1 = (d + 1) + u.2 ∧ P2 u.1 = false := by
      intro u hu; rcases List.mem_filterMap.mp hu with ⟨e, he, hfm⟩; rcases Decidable.em (e.1 = 0) with he0 | he0
      { rw [if_pos he0] at hfm; cases hfm; exact henv3 e he }; { rw [if_neg he0] at hfm; cases hfm }
    have hwv := wireVarUsesOp_compileFullInv st.nextId p3.2.nextId (d + 1) (.node st.nextId .p1) boundUses p3.2 V2 S2 P2 hI3
      (by rw [hnid3]; exact hlid_lt2) (Nat.le_refl _) ⟨st.nextId, .p1, rfl, Or.inl rfl, by rw [hnid3]; exact hlid_lt2⟩
      (h2_lid .p1).1 (h2_lid .p1).2.1 (h2_lid .p1).2.2 hbound
    rcases hwv with ⟨V4, S4, P4, hI4, hle4, hold4, hroot4, hids4, hnds4, hwrs4⟩
    have hle_tot : st.nextId ≤ (wireVarUsesOp (.node st.nextId .p1) boundUses p3.2).nextId := Nat.le_trans (Nat.le_of_lt hlid_lt2) (by rw [← hnid3]; exact hle4)
    have hBoxW4 : ∀ e ∈ (wireVarUsesOp (.node st.nextId .p1) boundUses p3.2).wires, e ∈ st.wires ∨ (∃ id sl, e.src = .node id sl ∧ st.nextId ≤ id ∧ id < (wireVarUsesOp (.node st.nextId .p1) boundUses p3.2).nextId) ∧ (∃ id sl, e.dst = .node id sl ∧ st.nextId ≤ id ∧ id < (wireVarUsesOp (.node st.nextId .p1) boundUses p3.2).nextId) := by
      intro e he; rcases hwrs4 e he with he3 | ⟨⟨idS, slS, hS, hSOr, hSLt⟩, hD⟩
      · rcases hwrs3 e he3 with he2 | ⟨hS3, hD3⟩
        · rcases hwrs2 e he2 with he0 | ⟨⟨idS, slS, hS, hSlo, hSlt⟩, ⟨idD, slD, hD, hDlo, hDlt⟩⟩
          { exact Or.inl he0 }; { dsimp only [st1] at hSlo hDlo; exact Or.inr ⟨⟨idS, slS, hS, Nat.le_trans (Nat.le_succ _) hSlo, Nat.lt_of_lt_of_le (by rw [hnid3]; exact hSlt) hle4⟩, ⟨idD, slD, hD, Nat.le_trans (Nat.le_succ _) hDlo, Nat.lt_of_lt_of_le (by rw [hnid3]; exact hDlt) hle4⟩⟩ }
        · have h1lt : st.nextId + 1 < (wireVarUsesOp (.node st.nextId .p1) boundUses p3.2).nextId := by
            have := hI3.wireLt e he3; rcases hS3 with hS3 | hS3; exact Nat.lt_of_lt_of_le (this.1 _ _ hS3) hle4; exact Nat.lt_of_lt_of_le (this.1 _ _ hS3) hle4
          exact Or.inr ⟨by rcases hS3 with hS3 | hS3; exact ⟨st.nextId + 1, .p0, hS3, Nat.le_succ _, h1lt⟩; exact ⟨st.nextId + 1, .p2, hS3, Nat.le_succ _, h1lt⟩, ⟨st.nextId, .p2, hD3, Nat.le_refl _, Nat.lt_of_lt_of_le (by rw [hnid3]; exact hlid_lt2) hle4⟩⟩
      · exact Or.inr ⟨⟨idS, slS, hS, hSOr.elim (fun h => h ▸ Nat.le_refl _) (fun h => Nat.le_trans (Nat.le_of_lt hlid_lt2) (hnid3 ▸ h)), hSLt⟩, hD⟩
    refine ⟨V4, S4, P4, hI4, hle_tot, ?_, ⟨hroot4.1.trans (hroot2.1.trans h1.2.2.1.1), hroot4.2.1.trans (hroot2.2.1.trans h1.2.2.1.2.1), hroot4.2.2.trans (hroot2.2.2.trans h1.2.2.1.2.2)⟩, ?_, ?_, ?_, ?_, hBoxW4, ?_⟩
    { intro id hid sl; have h4 := hold4 id (by rw [hnid3]; exact Nat.lt_trans hid hlid_lt2) sl; have h2' := hold2 id (Nat.lt_trans hid h1.2.2.2) sl; have h1' := h1.2.1 id hid sl; exact ⟨h4.1.trans (h2'.1.trans h1'.1), h4.2.1.trans (h2'.2.1.trans h1'.2.1), h4.2.2.trans (h2'.2.2.trans h1'.2.2)⟩ }; { intro ep hep; cases hep; have h4 := hold4 st.nextId (by rw [hnid3]; exact hlid_lt2) .p0; exact ⟨Or.inl rfl, Nat.lt_of_lt_of_le (by rw [hnid3]; exact hlid_lt2) hle4, h4.1.trans (h2_lid .p0).1, h4.2.1.trans (h2_lid .p0).2.1, h4.2.2.trans (h2_lid .p0).2.2⟩ }
    · intro e he; rcases List.mem_filterMap.mp he with ⟨e0, he0, hfm⟩; rcases Decidable.em (e0.1 = 0) with h0 | h0
      · rw [if_pos h0] at hfm; cases hfm
      · rw [if_neg h0] at hfm; cases hfm; have h3 := henv3 e0 he0; rcases h3.1 with ⟨id, sl, hep, hlo', hlt'⟩
        refine ⟨⟨id, sl, hep, hlo', Nat.lt_of_lt_of_le hlt' hle4⟩, ?_, ?_, ?_⟩; { rw [hep, (hold4 id hlt' sl).1, ← hep]; exact h3.2.1 }; { rw [hep, (hold4 id hlt' sl).2.1, ← hep, h3.2.2.1, Nat.add_assoc, Nat.add_comm 1] }; { rw [hep, (hold4 id hlt' sl).2.2, ← hep]; exact h3.2.2.2 }
    · intro id hge hlt; rcases Decidable.em (id = st.nextId) with rfl | hne
      · have h40 := (hold4 st.nextId (by rw [hnid3]; exact hlid_lt2) .p0).2.1; have h41 := (hold4 st.nextId (by rw [hnid3]; exact hlid_lt2) .p1).2.1; have h42 := (hold4 st.nextId (by rw [hnid3]; exact hlid_lt2) .p2).2.1; rw [h40, h41, h42, (h2_lid .p0).2.1, (h2_lid .p1).2.1, (h2_lid .p2).2.1]; exact ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_succ _⟩
      · rcases Decidable.em (id < p3.2.nextId) with hlt3 | hge3
        { have hb := hids2 id (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge (Ne.symm hne))) (by rw [← hnid3]; exact hlt3); rw [(hold4 id hlt3 .p0).2.1, (hold4 id hlt3 .p1).2.1, (hold4 id hlt3 .p2).2.1]; exact ⟨Nat.le_trans (Nat.le_succ _) hb.1, Nat.le_trans (Nat.le_succ _) hb.2.1, Nat.le_trans (Nat.le_succ _) hb.2.2⟩ }; { have hw := hids4 id (Nat.le_of_not_lt hge3) hlt; exact ⟨hw.1 ▸ Nat.le_succ _, hw.2.1 ▸ Nat.le_succ _, hw.2.2 ▸ Nat.le_succ _⟩ }
    · intro nd hnd; rcases hnds4 nd hnd with hnd3 | hndNew
      · rw [hnds3] at hnd3; rcases hnds2 nd hnd3 with hnd1 | hndB
        · rcases List.mem_cons.mp hnd1 with rfl | hnd0; exact Or.inr (Nat.le_refl _); exact Or.inl hnd0
        · dsimp only [st1] at hndB; exact Or.inr (Nat.le_trans (Nat.le_succ _) hndB)
      · exact Or.inr (Nat.le_trans (Nat.le_of_lt hlid_lt2) (hnid3 ▸ hndNew.1))
    · intro L hL hLge hLt; rcases hnds4 L hL with hL3 | hLnew
      · rw [hnds3] at hL3; rcases Decidable.em (L.id = st.nextId) with hLid | hLne
        · refine ⟨(wireVarUsesOp (.node st.nextId .p1) boundUses p3.2).nextId, by rw [hLid]; exact Nat.lt_of_lt_of_le (by rw [hnid3]; exact hlid_lt2) hle4, Nat.le_refl _, ?_, ?_⟩
          · intro e he hin hne0; rcases hBoxW4 e he with he0 | ⟨_, ⟨idD, slD, hD, hDlo, hDlt⟩⟩
            · exfalso; cases hS : e.src with
              | root => rw [hS] at hin; cases hin | sock _ => rw [hS] at hin; cases hin
              | node idS slS => rw [hS] at hin; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin; exact Nat.not_lt_of_ge (hLid ▸ hin.1) ((hI.wireLt e he0).1 idS slS hS)
            · refine ⟨by rw [hD, hLid]; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true]; exact ⟨hDlo, hDlt⟩, ?_⟩; intro hEq0; have hpolD := (hI4.polWire e he).2; rw [hEq0] at hpolD; have hpolL := hI4.polNode L hL .p0; rw [hLt] at hpolL; rw [hpolL] at hpolD; cases hpolD
          · intro id h1' h2'; rw [hLid] at h1'; have h4L1 := (hold4 st.nextId (by rw [hnid3]; exact hlid_lt2) .p1).2.1; rw [hLid, h4L1, (h2_lid .p1).2.1]; dsimp only [fS]
            rcases Decidable.em (id < p3.2.nextId) with hlt3 | hge3
            { rw [(hold4 id hlt3 .p0).2.1, (hold4 id hlt3 .p1).2.1, (hold4 id hlt3 .p2).2.1]; exact hids2 id (Nat.succ_le_of_lt h1') (by rw [← hnid3]; exact hlt3) }; { have hw := hids4 id (Nat.le_of_not_lt hge3) h2'; exact ⟨hw.1 ▸ Nat.le_refl _, hw.2.1 ▸ Nat.le_refl _, hw.2.2 ▸ Nat.le_refl _⟩ }
        · have hLgt : st1.nextId ≤ L.id := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hLge (Ne.symm hLne)); obtain ⟨hi, hLhi, hhiLt, hWb, hSb⟩ := hbox2 L hL3 hLgt hLt; refine ⟨hi, hLhi, Nat.le_trans (by rw [hnid3]; exact hhiLt) hle4, ?_, ?_⟩
          · intro e he hin hne0; rcases hwrs4 e he with he3 | ⟨⟨idS, slS, hS, hSOr, _⟩, _⟩
            · rcases hwrs3 e he3 with he2 | ⟨hS3, _⟩
              · exact hWb e he2 hin hne0
              · exfalso; rcases hS3 with hS3 | hS3
                · rw [hS3] at hin; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin; exact hne0 (by rw [hS3, Nat.le_antisymm hin.1 hLgt])
                · rw [hS3] at hin; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin
                  have hLeq : L.id = st.nextId + 1 := Nat.le_antisymm hin.1 hLgt; have hpolS := (hI3.polWire e he3).1; rw [hS3] at hpolS; have hpolL := hI2.polNode L hL3 .p2; rw [hLt, hLeq] at hpolL; rw [hpolL] at hpolS; cases hpolS
            · exfalso; rw [hS] at hin; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin
              rcases hSOr with rfl | hge
              { exact Nat.not_lt_of_ge (Nat.le_trans hLgt hin.1) (Nat.lt_succ_self _) }; { exact Nat.not_lt_of_ge (Nat.le_trans hhiLt (hnid3 ▸ hge)) hin.2 }
          · intro id h1' h2'; have hltL := hI2.idLt L hL3; have hltN : id < p3.2.nextId := by rw [hnid3]; exact Nat.lt_of_lt_of_le h2' hhiLt
            rw [(hold4 L.id (by rw [hnid3]; exact hltL) .p1).2.1, (hold4 id hltN .p0).2.1, (hold4 id hltN .p1).2.1, (hold4 id hltN .p2).2.1]; exact hSb id h1' h2'
      · exact False.elim (hLnew.2 hLt)
  | app fn arg ihf iha =>
    intro d st V slk pol hI; dsimp only [compileOpRec]
    have h1 := addNode_compileFullInv st V slk pol hI (.negTag .app) 0 (fun _ => EmptyTokCtx) (fun _ => d)
      (fun _ => emptyTokCtx_wf) (fun _ => emptyTokCtx_swap) (fun _ => emptyTokCtx_real)
      (fun h => by rcases h with h | h <;> cases h) (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) (fun h => by cases h)
      (fun h => by rcases h with h | h <;> cases h) (fun _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩) (fun h => by cases h)
    let st1 := (st.addNode (.negTag .app) 0).1; let V1 := setNodeFn V st.nextId (fun _ => EmptyTokCtx); let S1 := setNodeFn slk st.nextId (fun _ => d); let P1 := setNodeFn pol st.nextId (isPosPort (.negTag .app)); have hst1Id : st1.nextId = st.nextId + 1 := rfl; rcases ihf d st1 V1 S1 P1 h1.1 with ⟨V2, S2, P2, hI2, hle2, hold2, hroot2, hplug2, henv2, hids2, hnds2, hwrs2, hbox2⟩
    let resF := compileOpRec fn st1; rcases iha d resF.2.2 V2 S2 P2 hI2 with ⟨V3, S3, P3, hI3, hle3, hold3, hroot3, hplug3, henv3, hids3, hnds3, hwrs3, hbox3⟩
    let resA := compileOpRec arg resF.2.2; have haid_lt2 : st.nextId < resF.2.2.nextId := Nat.lt_of_lt_of_le h1.2.2.2 hle2; have haid_lt3 : st.nextId < resA.2.2.nextId := Nat.lt_of_lt_of_le haid_lt2 hle3
    have h3_aid : ∀ sl, V3 (.node st.nextId sl) = EmptyTokCtx ∧ S3 (.node st.nextId sl) = d ∧ P3 (.node st.nextId sl) = isPosPort (.negTag .app) sl := fun sl => by have h3 := hold3 st.nextId haid_lt2 sl; have h2 := hold2 st.nextId h1.2.2.2 sl; simp only [V1, S1, P1, setNodeFn, ↓reduceIte] at h2; exact ⟨h3.1.trans h2.1, h3.2.1.trans h2.2.1, h3.2.2.trans h2.2.2⟩
    let p4 := match resF.1 with | .port ep => (resF.2.1, resA.2.2.addWire ep (.node st.nextId .p0) PosHomeo.id) | .var k => ((k, .node st.nextId .p0, 0) :: resF.2.1, resA.2.2)
    have hstep4 : CompileFullInv p4.2 V3 S3 P3 ∧ p4.2.nextId = resA.2.2.nextId ∧ p4.2.nodes = resA.2.2.nodes ∧ (∀ e ∈ p4.1, (∃ id sl, e.2.1 = .node id sl ∧ st.nextId ≤ id ∧ id < p4.2.nextId) ∧ V3 e.2.1 = EmptyTokCtx ∧ S3 e.2.1 = d + e.2.2 ∧ P3 e.2.1 = false) ∧ (∀ e ∈ p4.2.wires, e ∈ resA.2.2.wires ∨ (e.src = .node (st.nextId + 1) .p0 ∨ e.src = .node (st.nextId + 1) .p2) ∧ e.dst = .node st.nextId .p0 ∧ st.nextId + 1 < resF.2.2.nextId) := by
      dsimp only [p4]; cases hfp : resF.1 with
      | port ep =>
        dsimp only; have hp := hplug2 ep hfp; rw [hst1Id] at hp
        have h3ep : V3 ep = EmptyTokCtx ∧ S3 ep = d ∧ P3 ep = true := by
          rcases hp.1 with rfl | rfl
          { have h3 := hold3 (st.nextId + 1) hp.2.1 .p0; exact ⟨h3.1.trans hp.2.2.1, h3.2.1.trans hp.2.2.2.1, h3.2.2.trans hp.2.2.2.2⟩ }; { have h3 := hold3 (st.nextId + 1) hp.2.1 .p2; exact ⟨h3.1.trans hp.2.2.1, h3.2.1.trans hp.2.2.2.1, h3.2.2.trans hp.2.2.2.2⟩ }
        refine ⟨addWire_compileFullInv resA.2.2 V3 S3 P3 hI3 ep (.node st.nextId .p0) PosHomeo.id (fun k h => by rcases hp.1 with rfl | rfl <;> cases h) (fun _ h => by cases h) (fun id sl h => by rcases hp.1 with rfl | rfl <;> (cases h; exact Nat.lt_of_lt_of_le hp.2.1 hle3)) (fun id sl h => by cases h; exact haid_lt3) h3ep.2.2 (h3_aid .p0).2.2 ⟨by rw [h3ep.2.1, (h3_aid .p0).2.1]; exact Nat.le_refl _, by rw [h3ep.2.1, (h3_aid .p0).2.1, Nat.sub_self]; exact homeoEq_refl _⟩
                  (fun c => by rw [mapTokCtx_id, h3ep.1, (h3_aid .p0).1]), rfl, rfl, fun e he => ?_, fun e he => ?_⟩
        · have he2 := henv2 e he; rcases he2.1 with ⟨id, sl, hep, hlo', hlt'⟩; rw [hst1Id] at hlo'; have h3e := hold3 id hlt' sl
          exact ⟨⟨id, sl, hep, Nat.le_trans (Nat.le_succ _) hlo', Nat.lt_of_lt_of_le hlt' hle3⟩, by rw [hep, h3e.1, ← hep]; exact he2.2.1, by rw [hep, h3e.2.1, ← hep]; exact he2.2.2.1, by rw [hep, h3e.2.2, ← hep]; exact he2.2.2.2⟩
        · rcases List.mem_cons.mp he with rfl | h0; exact Or.inr ⟨hp.1, rfl, hp.2.1⟩; exact Or.inl h0
      | var k =>
        dsimp only; refine ⟨hI3, rfl, rfl, fun e he => ?_, fun e he => Or.inl he⟩; rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨⟨st.nextId, .p0, rfl, Nat.le_refl _, haid_lt3⟩, (h3_aid .p0).1, (h3_aid .p0).2.1, (h3_aid .p0).2.2⟩
        · have he2 := henv2 e hrest; rcases he2.1 with ⟨id, sl, hep, hlo', hlt'⟩; rw [hst1Id] at hlo'; have h3e := hold3 id hlt' sl
          exact ⟨⟨id, sl, hep, Nat.le_trans (Nat.le_succ _) hlo', Nat.lt_of_lt_of_le hlt' hle3⟩, by rw [hep, h3e.1, ← hep]; exact he2.2.1, by rw [hep, h3e.2.1, ← hep]; exact he2.2.2.1, by rw [hep, h3e.2.2, ← hep]; exact he2.2.2.2⟩
    rcases hstep4 with ⟨hI4, hnid4, hnds4, henv4, hwrs4⟩
    let p5 := match resA.1 with | .port ep => (resA.2.1, p4.2.addWire ep (.node st.nextId .p1) PosHomeo.id) | .var k => ((k, .node st.nextId .p1, 0) :: resA.2.1, p4.2)
    have hstep5 : CompileFullInv p5.2 V3 S3 P3 ∧ p5.2.nextId = resA.2.2.nextId ∧ p5.2.nodes = resA.2.2.nodes ∧ (∀ e ∈ p5.1, (∃ id sl, e.2.1 = .node id sl ∧ st.nextId ≤ id ∧ id < p5.2.nextId) ∧ V3 e.2.1 = EmptyTokCtx ∧ S3 e.2.1 = d + e.2.2 ∧ P3 e.2.1 = false) ∧ (∀ e ∈ p5.2.wires, e ∈ p4.2.wires ∨ (e.src = .node resF.2.2.nextId .p0 ∨ e.src = .node resF.2.2.nextId .p2) ∧ e.dst = .node st.nextId .p1) := by
      dsimp only [p5]; cases hap : resA.1 with
      | port ep =>
        dsimp only; have hp := hplug3 ep hap
        refine ⟨addWire_compileFullInv p4.2 V3 S3 P3 hI4 ep (.node st.nextId .p1) PosHomeo.id (fun k h => by rcases hp.1 with rfl | rfl <;> cases h) (fun _ h => by cases h) (fun id sl h => by rw [hnid4]; rcases hp.1 with rfl | rfl <;> (cases h; exact hp.2.1)) (fun id sl h => by cases h; rw [hnid4]; exact haid_lt3) hp.2.2.2.2 (h3_aid .p1).2.2 ⟨by rw [hp.2.2.2.1, (h3_aid .p1).2.1]; exact Nat.le_refl _, by rw [hp.2.2.2.1, (h3_aid .p1).2.1, Nat.sub_self]; exact homeoEq_refl _⟩
                  (fun c => by rw [mapTokCtx_id, hp.2.2.1, (h3_aid .p1).1]), hnid4, hnds4, fun e he => ?_, fun e he => ?_⟩
        · have he3 := henv3 e he; rcases he3.1 with ⟨id, sl, hep, hlo', hlt'⟩; exact ⟨⟨id, sl, hep, Nat.le_trans (Nat.le_of_lt haid_lt2) hlo', by show id < p4.2.nextId; rw [hnid4]; exact hlt'⟩, he3.2⟩
        · rcases List.mem_cons.mp he with rfl | h0; exact Or.inr ⟨hp.1, rfl⟩; exact Or.inl h0
      | var k =>
        dsimp only; refine ⟨hI4, hnid4, hnds4, fun e he => ?_, fun e he => Or.inl he⟩; rcases List.mem_cons.mp he with rfl | hrest
        · exact ⟨⟨st.nextId, .p1, rfl, Nat.le_refl _, by rw [hnid4]; exact haid_lt3⟩, (h3_aid .p1).1, (h3_aid .p1).2.1, (h3_aid .p1).2.2⟩
        · have he3 := henv3 e hrest; rcases he3.1 with ⟨id, sl, hep, hlo', hlt'⟩; exact ⟨⟨id, sl, hep, Nat.le_trans (Nat.le_of_lt haid_lt2) hlo', by rw [hnid4]; exact hlt'⟩, he3.2⟩
    rcases hstep5 with ⟨hI5, hnid5, hnds5, henv5, hwrs5⟩
    refine ⟨V3, S3, P3, hI5, by show st.nextId ≤ p5.2.nextId; rw [hnid5]; exact Nat.le_of_lt haid_lt3, ?_, ⟨hroot3.1.trans (hroot2.1.trans h1.2.2.1.1), hroot3.2.1.trans (hroot2.2.1.trans h1.2.2.1.2.1), hroot3.2.2.trans (hroot2.2.2.trans h1.2.2.1.2.2)⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    { intro id hid sl; have h3 := hold3 id (Nat.lt_trans hid haid_lt2) sl; have h2 := hold2 id (Nat.lt_trans hid h1.2.2.2) sl; have h1' := h1.2.1 id hid sl; exact ⟨h3.1.trans (h2.1.trans h1'.1), h3.2.1.trans (h2.2.1.trans h1'.2.1), h3.2.2.trans (h2.2.2.trans h1'.2.2)⟩ }; { intro ep hep; cases hep; exact ⟨Or.inr rfl, by show st.nextId < p5.2.nextId; rw [hnid5]; exact haid_lt3, (h3_aid .p2).1, (h3_aid .p2).2.1, (h3_aid .p2).2.2⟩ }
    · intro e he; rcases List.mem_append.mp he with h1' | h2'
      · have h := henv4 e h1'; rcases h.1 with ⟨id, sl, hep, hlo', hlt'⟩; exact ⟨⟨id, sl, hep, hlo', by show id < p5.2.nextId; rw [hnid5, ← hnid4]; exact hlt'⟩, h.2⟩
      · exact henv5 e h2'
    · intro id hge hlt; rcases Decidable.em (id = st.nextId) with rfl | hne
      · exact ⟨by rw [(h3_aid .p0).2.1]; exact Nat.le_refl _, by rw [(h3_aid .p1).2.1]; exact Nat.le_refl _, by rw [(h3_aid .p2).2.1]; exact Nat.le_refl _⟩
      · rcases Decidable.em (id < resF.2.2.nextId) with hltF | hgeF
        { rw [(hold3 id hltF .p0).2.1, (hold3 id hltF .p1).2.1, (hold3 id hltF .p2).2.1]; exact hids2 id (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hge (Ne.symm hne))) hltF }; { exact hids3 id (Nat.le_of_not_lt hgeF) (by have : id < p5.2.nextId := hlt; rw [hnid5] at this; exact this) }
    · intro nd hnd; have hnd5 : nd ∈ p5.2.nodes := hnd; rw [hnds5] at hnd5; rcases hnds3 nd hnd5 with hndF | hndA
      · rcases hnds2 nd hndF with hnd1 | hndFn
        · rcases List.mem_cons.mp hnd1 with rfl | hnd0; exact Or.inr (Nat.le_refl _); exact Or.inl hnd0
        · rw [hst1Id] at hndFn; exact Or.inr (Nat.le_trans (Nat.le_succ _) hndFn)
      · exact Or.inr (Nat.le_trans (Nat.le_of_lt haid_lt2) hndA)
    · intro e he; rcases hwrs5 e he with he4 | ⟨hS5, hD5⟩
      · rcases hwrs4 e he4 with he3 | ⟨hS4, hD4, _⟩
        · rcases hwrs3 e he3 with he2 | ⟨⟨idS, slS, hS, hSlo, hSlt⟩, ⟨idD, slD, hD, hDlo, hDlt⟩⟩
          · rcases hwrs2 e he2 with he0 | ⟨⟨idS, slS, hS, hSlo, hSlt⟩, ⟨idD, slD, hD, hDlo, hDlt⟩⟩
            { exact Or.inl he0 }; { rw [hst1Id] at hSlo hDlo; exact Or.inr ⟨⟨idS, slS, hS, Nat.le_trans (Nat.le_succ _) hSlo, by show idS < p5.2.nextId; rw [hnid5]; exact Nat.lt_of_lt_of_le hSlt hle3⟩, ⟨idD, slD, hD, Nat.le_trans (Nat.le_succ _) hDlo, by show idD < p5.2.nextId; rw [hnid5]; exact Nat.lt_of_lt_of_le hDlt hle3⟩⟩ }
          · exact Or.inr ⟨⟨idS, slS, hS, Nat.le_trans (Nat.le_of_lt haid_lt2) hSlo, by show idS < p5.2.nextId; rw [hnid5]; exact hSlt⟩, ⟨idD, slD, hD, Nat.le_trans (Nat.le_of_lt haid_lt2) hDlo, by show idD < p5.2.nextId; rw [hnid5]; exact hDlt⟩⟩
        · have hltS : st.nextId + 1 < p5.2.nextId := by
            have := hI5.wireLt e he; rcases hS4 with hS4 | hS4; exact this.1 _ _ hS4; exact this.1 _ _ hS4
          exact Or.inr ⟨by rcases hS4 with hS4 | hS4; exact ⟨st.nextId + 1, .p0, hS4, Nat.le_succ _, hltS⟩; exact ⟨st.nextId + 1, .p2, hS4, Nat.le_succ _, hltS⟩, ⟨st.nextId, .p0, hD4, Nat.le_refl _, by show st.nextId < p5.2.nextId; rw [hnid5]; exact haid_lt3⟩⟩
      · have hltS : resF.2.2.nextId < p5.2.nextId := by
          have := hI5.wireLt e he; rcases hS5 with hS5 | hS5; exact this.1 _ _ hS5; exact this.1 _ _ hS5
        exact Or.inr ⟨by rcases hS5 with hS5 | hS5; exact ⟨resF.2.2.nextId, .p0, hS5, Nat.le_of_lt haid_lt2, hltS⟩; exact ⟨resF.2.2.nextId, .p2, hS5, Nat.le_of_lt haid_lt2, hltS⟩, ⟨st.nextId, .p1, hD5, Nat.le_refl _, by show st.nextId < p5.2.nextId; rw [hnid5]; exact haid_lt3⟩⟩
    · intro L hL hLge hLt; have hL5 : L ∈ p5.2.nodes := hL; rw [hnds5] at hL5; rcases hnds3 L hL5 with hLF | hLA
      · have hLgt : st1.nextId ≤ L.id := by
          rcases hnds2 L hLF with hL1 | hLFn
          · rcases List.mem_cons.mp hL1 with rfl | hL0; cases hLt; exact False.elim (Nat.not_lt_of_ge hLge (hI.idLt L hL0))
          · exact hLFn
        obtain ⟨hi, hLhi, hhiLt, hWf, hSf⟩ := hbox2 L hLF hLgt hLt; refine ⟨hi, hLhi, by show hi ≤ p5.2.nextId; rw [hnid5]; exact Nat.le_trans hhiLt hle3, ?_, ?_⟩
        · intro e he hin hne0; rcases hwrs5 e he with he4 | ⟨hS5, _⟩
          · rcases hwrs4 e he4 with he3 | ⟨hS4, _, _⟩
            · rcases hwrs3 e he3 with he2 | ⟨⟨idS, slS, hS, hSlo, _⟩, _⟩
              { exact hWf e he2 hin hne0 }; { exfalso; rw [hS] at hin; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin; exact Nat.not_lt_of_ge (Nat.le_trans hhiLt hSlo) hin.2 }
            · exfalso; rcases hS4 with hS4 | hS4
              · rw [hS4] at hin; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin; exact hne0 (by rw [hS4, Nat.le_antisymm hin.1 hLgt])
              · rw [hS4] at hin; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin
                have hLeq : L.id = st.nextId + 1 := Nat.le_antisymm hin.1 hLgt; have hpolS := (hI5.polWire e he).1; rw [hS4] at hpolS; have hpolL := hI5.polNode L hL .p2; rw [hLt, hLeq] at hpolL; rw [hpolL] at hpolS; cases hpolS
          · exfalso; rcases hS5 with hS5 | hS5 <;> (rw [hS5] at hin; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin; exact Nat.not_lt_of_ge hhiLt hin.2)
        · intro id h1' h2'; have hltL := hI2.idLt L hLF; have hltN : id < resF.2.2.nextId := Nat.lt_of_lt_of_le h2' hhiLt; rw [(hold3 L.id hltL .p1).2.1, (hold3 id hltN .p0).2.1, (hold3 id hltN .p1).2.1, (hold3 id hltN .p2).2.1]; exact hSf id h1' h2'
      · obtain ⟨hi, hLhi, hhiLt, hWa, hSa⟩ := hbox3 L hL5 hLA hLt; refine ⟨hi, hLhi, by show hi ≤ p5.2.nextId; rw [hnid5]; exact hhiLt, ?_, ?_⟩
        · intro e he hin hne0; rcases hwrs5 e he with he4 | ⟨hS5, _⟩
          · rcases hwrs4 e he4 with he3 | ⟨hS4, _, hltF4⟩
            · exact hWa e he3 hin hne0
            · exfalso; rcases hS4 with hS4 | hS4 <;> (rw [hS4] at hin; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin; exact Nat.not_lt_of_ge (Nat.le_trans hLA hin.1) hltF4)
          · exfalso; rcases hS5 with hS5 | hS5
            · rw [hS5] at hin; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin; exact hne0 (by rw [hS5, Nat.le_antisymm hin.1 hLA])
            · rw [hS5] at hin; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin
              have hLeq : L.id = resF.2.2.nextId := Nat.le_antisymm hin.1 hLA; have hpolS := (hI5.polWire e he).1; rw [hS5] at hpolS; have hpolL := hI5.polNode L hL .p2; rw [hLt, hLeq] at hpolL; rw [hpolL] at hpolS; cases hpolS
        · intro id h1' h2'; exact hSa id h1' h2'
/-- **HEADLINE (a) (`theorem_translateOpNet_globalNBH1NetInv`)**:
    EVERY arbitrary closed UTLC term `ct : ClosedTerm` compiles unconditionally via
    `translateOpNet ct` to an `OpNet` satisfying `GlobalNBH1NetInv (translateOpNet ct)`
    (BOTH `68D1`'s Cartier-Foata `FanTok` stacks AND `NBH1FlowInv` `(I1)/(I2)/(I3)`!)! -/
theorem theorem_translateOpNet_globalNBH1NetInv (ct : ClosedTerm) : GlobalNBH1NetInv (translateOpNet ct) := by
  have hI0 : CompileFullInv ⟨[], [], 0, 1⟩ (fun _ => EmptyTokCtx) (fun _ => 0) (fun _ => false) := ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ => emptyTokCtx_wf), (fun _ => emptyTokCtx_swap), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  rcases compileOpRec_compileFullInv ct.term 0 ⟨[], [], 0, 1⟩ (fun _ => EmptyTokCtx) (fun _ => 0) (fun _ => false) hI0 with
    ⟨V, slk, pol, hI, _, _, hroot, hplug, _, _, _, _, hbox⟩
  have hfinal : CompileFullInv (match (compileOpRec ct.term ⟨[], [], 0, 1⟩).1 with | .port ep => (compileOpRec ct.term ⟨[], [], 0, 1⟩).2.2.addWire ep .root PosHomeo.id | .var _ => (compileOpRec ct.term ⟨[], [], 0, 1⟩).2.2) V slk pol ∧ ∀ L ∈ (translateOpNet ct).nodes, L.tag = .posTag .lam → ∃ hi, L.id < hi ∧ hi ≤ (translateOpNet ct).nextId ∧ (∀ e ∈ (translateOpNet ct).wires, inIdBox L.id hi e.src = true → e.src ≠ .node L.id .p0 → inIdBox L.id hi e.dst = true ∧ e.dst ≠ .node L.id .p0) ∧
          (∀ id, L.id < id → id < hi → slk (.node L.id .p1) ≤ slk (.node id .p0) ∧ slk (.node L.id .p1) ≤ slk (.node id .p1) ∧ slk (.node L.id .p1) ≤ slk (.node id .p2)) := by
    unfold translateOpNet; dsimp only; cases hp : (compileOpRec ct.term ⟨[], [], 0, 1⟩).1 with
    | port ep =>
      have he := hplug ep hp
      have hC := addWire_compileFullInv _ V slk pol hI ep .root PosHomeo.id (fun k h => by rcases he.1 with rfl | rfl <;> cases h) (fun _ h => by cases h)
        (fun id sl h => by rcases he.1 with rfl | rfl <;> (cases h; exact he.2.1)) (fun _ _ h => by cases h) he.2.2.2.2 hroot.2.2
        ⟨by rw [he.2.2.2.1, hroot.2.1]; exact Nat.le_refl _, by rw [he.2.2.2.1, hroot.2.1, Nat.sub_self]; exact homeoEq_refl _⟩
        (fun c => by rw [mapTokCtx_id, he.2.2.1, hroot.1])
      refine ⟨hC, fun L hL hLt => ?_⟩; obtain ⟨hi, hLhi, hhiLt, hW, hS⟩ := hbox L hL (Nat.zero_le _) hLt; refine ⟨hi, hLhi, hhiLt, fun e hew hin hne0 => ?_, hS⟩; rcases List.mem_cons.mp hew with rfl | he0
      · exfalso; rcases he.1 with rfl | rfl
        · simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin; exact hne0 (by rw [Nat.eq_zero_of_le_zero hin.1])
        · simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hin
          have hpolS := (hC.polWire ⟨.node 0 .p2, .root, PosHomeo.id⟩ (List.mem_cons_self ..)).1; have hpolL := hI.polNode L hL .p2; rw [hLt, Nat.eq_zero_of_le_zero hin.1] at hpolL; rw [hpolL] at hpolS; cases hpolS
      · exact hW e he0 hin hne0
    | var _ => exact ⟨hI, fun L hL hLt => hbox L hL (Nat.zero_le _) hLt⟩
  rcases hfinal with ⟨hC, hBoxes⟩
  have hfindNode : ∀ nd ∈ (translateOpNet ct).nodes, findOpNode (translateOpNet ct).nodes nd.id = some nd := by
    intro nd hnd; have hmem : ∀ (ns : List OpNode), nd ∈ ns → ∃ x, ns.find? (fun y => y.id == nd.id) = some x := by
      intro ns; induction ns with | nil => intro h; cases h | cons a r ih =>
        intro h; simp only [List.find?]; cases hba : (a.id == nd.id) with
        | true => exact ⟨a, rfl⟩
        | false => rcases List.mem_cons.mp h with rfl | hr; exact False.elim (by rw [show (nd.id == nd.id) = true from decide_eq_true rfl] at hba; cases hba); exact ih hr
    rcases hmem (translateOpNet ct).nodes hnd with ⟨x, hx⟩; obtain ⟨hxM, hxB⟩ := mem_of_find?_eq_some hx
    unfold findOpNode; rw [hx, hC.nodup x hxM nd hnd (beq_iff_eq.mp hxB)]
  let G : FanTokNetCert (translateOpNet ct) := {
    freshWF := ⟨hC.idLt, hC.nodup, hC.noSock, hC.wireLt⟩, pol := pol, polRoot := hC.polRoot, polNode := hC.polNode, polWire := hC.polWire
    U := {
      Valid := V, eff := fun id => match findOpNode (translateOpNet ct).nodes id with | some nd => nd.fanIntv | none => FanIntv.unit
      effWF := fun nd hnd _ => by rw [hfindNode nd hnd]; exact nd.fanIntv_wf
      wfCtx := hC.wfCtx, swapClosed := hC.swapClosed, wireLaw := hC.wireLaw
      fanLaw := fun nd hnd ht => by rw [hfindNode nd hnd]; exact hC.fanLaw nd hnd ht
      appLaw := hC.appLaw, lamLaw := hC.lamLaw, realizable := hC.realizable
    }
  }
  have hStepGenx : ∀ {ep1 ep2 c1 c2 w}, FanStepEdge (translateOpNet ct) G ep1 c1 ep2 c2 w → PointwiseEq (PosHomeo.comp (iterateHomeo genx (slk ep1)) w) (iterateHomeo genx (slk ep2)) := by
    intro ep1 ep2 c1 c2 w hs; cases hs with
    | wire e he _ _ => obtain ⟨hle, heq⟩ := hC.wireGenx e he; intro t; change e.weight.fwd ((iterateHomeo genx (slk e.src)).fwd t) = (iterateHomeo genx (slk e.dst)).fwd t; rw [heq, ← iterateHomeo_genx_add (slk e.src) (slk e.dst - slk e.src), Nat.add_sub_of_le hle]
    | swap _ _ _ => exact homeoEq_refl _ | app0 nd hnd ht _ _ => rw [(hC.appSlack nd hnd ht).2]; exact homeoEq_refl _ | app1 nd hnd ht _ _ => rw [(hC.appSlack nd hnd ht).1, (hC.appSlack nd hnd ht).2]; exact homeoEq_refl _ | lamOut nd hnd ht _ _ => intro t; change genX.fwd ((iterateHomeo genx (slk (.node nd.id .p2))).fwd t) = _; rw [(hC.lamSlack nd hnd ht).2]; exact iterateHomeo_genx_succ_genX _ t
    | dupPos nd hnd ht b _ _ => cases b; simp only [Bool.false_eq_true, ↓reduceIte]; rw [(hC.fanSlack nd hnd (Or.inl ht)).1]; exact homeoEq_refl _; simp only [↓reduceIte]; rw [(hC.fanSlack nd hnd (Or.inl ht)).2]; exact homeoEq_refl _ | dupNeg nd hnd ht b _ _ => cases b; simp only [Bool.false_eq_true, ↓reduceIte]; rw [(hC.fanSlack nd hnd (Or.inr ht)).1]; exact homeoEq_refl _; simp only [↓reduceIte]; rw [(hC.fanSlack nd hnd (Or.inr ht)).2]; exact homeoEq_refl _
  have hPathGenx : ∀ {stopEp ep1 ep2 c1 c2 W}, FanPathAvoid (translateOpNet ct) G stopEp ep1 c1 ep2 c2 W → PointwiseEq (PosHomeo.comp (iterateHomeo genx (slk ep1)) W) (iterateHomeo genx (slk ep2)) := by intro stopEp ep1 ep2 c1 c2 W hp; induction hp with | refl _ _ => exact homeoEq_refl _ | step _ hs _ ih => intro t; change _ = (iterateHomeo genx _).fwd t; rw [← ih t]; exact congrArg _ (hStepGenx hs t)
  have hPathBox : ∀ (L : OpNode) (hL : L ∈ (translateOpNet ct).nodes) (hLt : L.tag = .posTag .lam) (hi : Nat), (∀ e ∈ (translateOpNet ct).wires, inIdBox L.id hi e.src = true → e.src ≠ .node L.id .p0 → inIdBox L.id hi e.dst = true ∧ e.dst ≠ .node L.id .p0) → ∀ {ep1 ep2 c1 c2 W}, FanPathAvoid (translateOpNet ct) G (.node L.id .p2) ep1 c1 ep2 c2 W → inIdBox L.id hi ep1 = true → ep1 ≠ .node L.id .p0 → inIdBox L.id hi ep2 = true ∧ ep2 ≠ .node L.id .p0 := by
    intro L hL hLt hi hW ep1 ep2 c1 c2 W hp; induction hp with
    | refl _ _ => exact fun h1 h2 => ⟨h1, h2⟩
    | step hne2 hs _ ih =>
      intro hin hne0; apply ih
      · cases hs with
        | wire e he _ _ => exact (hW e he hin hne0).1
        | swap _ _ _ => exact hin
        | app0 _ _ _ _ _ => exact hin
        | app1 _ _ _ _ _ => exact hin
        | lamOut _ _ _ _ _ => exact hin
        | dupPos _ _ _ b _ _ => cases b <;> exact hin
        | dupNeg _ _ _ b _ _ => cases b <;> exact hin
      · cases hs with
        | wire e he _ _ => exact (hW e he hin hne0).2 | swap _ _ _ => exact hne0
        | app0 _ _ _ _ => intro h; injection h with _ hsl; cases hsl
        | app1 _ _ _ _ => intro h; injection h with _ hsl; cases hsl
        | lamOut nd _ _ _ => intro h; injection h with hid _; exact hne2 (congrArg (fun x => PortEndpoint.node x .p2) hid)
        | dupPos nd hnd ht _ _ _ => intro h; injection h with hid _; have heq := hC.nodup nd hnd L hL hid; rw [heq, hLt] at ht; cases ht
        | dupNeg _ _ _ b _ _ => intro h; cases b <;> (injection h with _ hsl; cases hsl)
  have hSlkGe : ∀ (L : OpNode) (hL : L ∈ (translateOpNet ct).nodes) (hLt : L.tag = .posTag .lam) {c1 ep c2 W}, FanPathAvoid (translateOpNet ct) G (.node L.id .p2) (.node L.id .p1) c1 ep c2 W → slk (.node L.id .p1) ≤ slk ep ∧ (∀ u ∈ (translateOpNet ct).nodes, u.tag = .posTag .lam → u.id ≠ L.id → ep = .node u.id .p2 → slk (.node L.id .p1) + 1 ≤ slk ep) := by
    intro L hL hLt c1 ep c2 W hp; obtain ⟨hi, hLhi, _, hW, hS⟩ := hBoxes L hL hLt; have hIn := hPathBox L hL hLt hi hW hp (by simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true]; exact ⟨Nat.le_refl _, hLhi⟩) (fun h => by cases h)
    have hEpNode : ∀ id sl, ep = .node id sl → id = L.id ∨ (L.id < id ∧ id < hi) := by intro id sl hep; rw [hep] at hIn; simp only [inIdBox, decide_eq_true_eq, Bool.and_eq_true] at hIn; rcases Nat.eq_or_lt_of_le hIn.1.1 with hEq | hlt; exact Or.inl hEq.symm; exact Or.inr ⟨hlt, hIn.1.2⟩
    have hGe : slk (.node L.id .p1) ≤ slk ep := by
      cases hep : ep with
      | root => rw [hep] at hIn; cases hIn.1 | sock _ => rw [hep] at hIn; cases hIn.1
      | node id sl =>
        rcases hEpNode id sl hep with rfl | ⟨h1', h2'⟩
        · cases sl with | p0 => exact False.elim (hIn.2 hep) | p1 => exact Nat.le_refl _ | p2 => rw [(hC.lamSlack L hL hLt).1, (hC.lamSlack L hL hLt).2]; exact Nat.le_refl _
        · cases sl with | p0 => exact (hS id h1' h2').1 | p1 => exact (hS id h1' h2').2.1 | p2 => exact (hS id h1' h2').2.2
    refine ⟨hGe, fun u hu hut hune hep => ?_⟩; rcases hEpNode u.id .p2 hep with hEq | ⟨h1', h2'⟩
    { exact False.elim (hune hEq) }; { rw [hep, (hC.lamSlack u hu hut).2]; exact Nat.add_le_add_right (hS u.id h1' h2').1 1 }
  have hW_eq_genx : ∀ (L : OpNode) (hL : L ∈ (translateOpNet ct).nodes) (hLt : L.tag = .posTag .lam) {c1 ep c2 W}, FanPathAvoid (translateOpNet ct) G (.node L.id .p2) (.node L.id .p1) c1 ep c2 W → PointwiseEq W (iterateHomeo genx (slk ep - slk (.node L.id .p1))) := by
    intro L hL hLt c1 ep c2 W hp t; have hge := (hSlkGe L hL hLt hp).1; have hpg := hPathGenx hp ((iterateHomeo genx (slk (.node L.id .p1))).bwd t); change W.fwd ((iterateHomeo genx (slk (.node L.id .p1))).fwd ((iterateHomeo genx (slk (.node L.id .p1))).bwd t)) = _ at hpg; rw [PosHomeo.fwd_bwd] at hpg; have hsplit : slk ep = slk (.node L.id .p1) + (slk ep - slk (.node L.id .p1)) := (Nat.add_sub_of_le hge).symm; rw [hpg, hsplit, iterateHomeo_genx_add (slk (.node L.id .p1)), PosHomeo.fwd_bwd, Nat.add_sub_cancel_left]
  exact ⟨⟨G, {
    geOne := fun L hL hLt c1 ep c2 W _ hp => by rw [hW_eq_genx L hL hLt hp PosRat.one]; exact iterateHomeo_genx_one_ge_one _
    innerTwo := fun L hL hLt u hu hut hune c1 c2 W _ hp => by
      rw [hW_eq_genx L hL hLt hp PosRat.one]; have h1 := (hSlkGe L hL hLt hp).2 u hu hut hune rfl; have h1' : 1 + slk (.node L.id .p1) ≤ slk (.node u.id .p2) := by rw [Nat.add_comm]; exact h1
      exact iterateHomeo_genx_one_ge_two _ (Nat.le_sub_of_add_le h1')
    lamLoop := fun L hL hLt c1 c2 W hv1 hp => by
      have hWeq : PointwiseEq W PosHomeo.id := fun t => by rw [hW_eq_genx L hL hLt hp t, (hC.lamSlack L hL hLt).1, (hC.lamSlack L hL hLt).2, Nat.sub_self]; rfl
      have hv2 := fanPathAvoid_valid_dst hv1 hp; have hc2 : c2 = [] := (hC.lamEmpty2 L hL hLt).1 c2 hv2; have hhi1 : highTokPart c1 = [] := highTokPart_of_allTokHiLeOne (hC.wfCtx _ c1 hv1) ((hC.lamEmpty2 L hL hLt).2 c1 hv1); exact ⟨h1Ok_of_pointwiseEq (homeoEq_symm hWeq) h1Ok_id, by rw [hc2, hhi1]; exact TokSwapEquiv.refl []⟩
  }⟩⟩
/-- **HEADLINE (c) (`theorem_globalNBH1NetInv_discharges_H1_on_any_loop`)**:
    ANY `OpNet` satisfying `GlobalNBH1NetInv net` unconditionally obeys Conjecture `(H1)`
    (`FixesGeOne w ∧ RightmostLe w id ∧ ¬ PointwiseEq w genKII`) on EVERY closed `L.1 → L.2`
    loop wire! -/
theorem theorem_globalNBH1NetInv_discharges_H1_on_any_loop {net : OpNet} (hInv : GlobalNBH1NetInv net) {u : OpNode} {e : OpWire} (hu : u ∈ net.nodes) (hut : u.tag = .posTag .lam) (he : e ∈ net.wires) (hsrc : e.src = .node u.id .p1) (hdst : e.dst = .node u.id .p2) : FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII := by
  rcases hInv with ⟨C⟩
  obtain ⟨c1, _, hc1⟩ := C.all9.U.realizable u hu .p1 (fun _ _ => false); have hEdge : FanStepEdge net C.all9 (.node u.id .p1) c1 (.node u.id .p2) (mapTokCtx e.weight c1) e.weight := by rw [← hsrc, ← hdst]; exact FanStepEdge.wire e he c1 (hsrc ▸ hc1)
  have hPath := FanPathAvoid.step (fun (h : PortEndpoint.node u.id .p1 = .node u.id .p2) => by injection h with _ hsl; cases hsl) hEdge (FanPathAvoid.refl _ _); have hok := h1Ok_of_pointwiseEq (fun _ => rfl) (C.nbH1.lamLoop u hu hut c1 _ _ hc1 hPath).1; exact ⟨hok.1, hok.2, h1Ok_ne_genKII hok⟩
/-- **SINGLE-`L` NORMAL-FORM COROLLARY (`theorem_singleL_nf_obeys_H1`)**:
    Whenever ANY `NB` reduction halts in a single-`L` normal form (`net.nodes = [u]`, `u.tag = .posTag .lam`, with loop wire `u.1 →[w] u.2`), `GlobalNBH1NetInv net`
    unconditionally deduces Conjecture `(H1)` (`FixesGeOne w ∧ RightmostLe w id ∧ ¬ PointwiseEq w genKII`)! -/
theorem theorem_singleL_nf_obeys_H1 {net : OpNet} (hInv : GlobalNBH1NetInv net) {u : OpNode} {e : OpWire} (hsingle : net.nodes = [u]) (hut : u.tag = .posTag .lam) (he : e ∈ net.wires) (hsrc : e.src = .node u.id .p1) (hdst : e.dst = .node u.id .p2) : FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII := theorem_globalNBH1NetInv_discharges_H1_on_any_loop hInv (by rw [hsingle]; exact List.mem_cons_self ..) hut he hsrc hdst

/-! ============================================================================
    SECTION 4: ALL `8 / 9` `NonBeta` S8S10 RULES PRESERVE `GlobalNBH1NetInv`
               — 100% UNCONDITIONALLY (`era`×5, `LN`, `PA`, `PN` `dup_ann`/`dup_comm`)
    ============================================================================ -/
private theorem updateEp_old {α : Type} (g : PortEndpoint → α) (uid vid nId : Nat) (f0 f1 f2 f3 : PortSlot → α) {id : Nat} (hlt : id < nId) (sl : PortSlot) : updateEp g uid vid nId f0 f1 f2 f3 (.node id sl) = g (.node id sl) := by dsimp only [updateEp]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
private theorem updateEp_new0 {α : Type} (g : PortEndpoint → α) (uid vid nId : Nat) (f0 f1 f2 f3 : PortSlot → α) (sl : PortSlot) : updateEp g uid vid nId f0 f1 f2 f3 (.node nId sl) = f0 sl := by dsimp only [updateEp]; rw [if_pos rfl]
private theorem updateEp_new1 {α : Type} (g : PortEndpoint → α) (uid vid nId : Nat) (f0 f1 f2 f3 : PortSlot → α) (sl : PortSlot) : updateEp g uid vid nId f0 f1 f2 f3 (.node (nId + 1) sl) = f1 sl := by dsimp only [updateEp]; rw [if_neg (by omega), if_pos rfl]
private theorem updateEp_new2 {α : Type} (g : PortEndpoint → α) (uid vid nId : Nat) (f0 f1 f2 f3 : PortSlot → α) (sl : PortSlot) : updateEp g uid vid nId f0 f1 f2 f3 (.node (nId + 2) sl) = f2 sl := by dsimp only [updateEp]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem updateEp_new3 {α : Type} (g : PortEndpoint → α) (uid vid nId : Nat) (f0 f1 f2 f3 : PortSlot → α) (sl : PortSlot) : updateEp g uid vid nId f0 f1 f2 f3 (.node (nId + 3) sl) = f3 sl := by dsimp only [updateEp]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
private theorem updateEff_old (eff : Nat → FanIntv) (nId : Nat) (e0 e1 e2 e3 : FanIntv) {id : Nat} (hlt : id < nId) : updateEff eff nId e0 e1 e2 e3 id = eff id := by unfold updateEff; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
private theorem updateEp_detachAux4 {α : Type} (g : PortEndpoint → α) (uid vid nId : Nat) (f0 f1 f2 f3 : PortSlot → α) (ep : PortEndpoint) (hnoS : ∀ k, ep ≠ .sock k) (hlt : ∀ id sl, ep = .node id sl → id < nId) : updateEp g uid vid nId f0 f1 f2 f3 (detachAux4 uid vid ep) = g ep := by
  unfold detachAux4; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0, beq_iff_eq.mp h0]; rfl
  · rw [if_neg h0]; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1, beq_iff_eq.mp h1]; rfl
    · rw [if_neg h1]; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · rw [if_pos h2, beq_iff_eq.mp h2]; rfl
      · rw [if_neg h2]; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3, beq_iff_eq.mp h3]; rfl
        · rw [if_neg h3]; cases ep with | root => rfl | sock k => exact False.elim (hnoS k rfl) | node id sl => exact updateEp_old g uid vid nId f0 f1 f2 f3 (hlt id sl rfl) sl
private theorem contractSockets4Op_tokWireLaw (ws : List OpWire) (Valid : PortEndpoint → TokCtx → Prop) (hws : ∀ e ∈ ws, ∀ c : TokCtx, Valid e.src c ↔ Valid e.dst (mapTokCtx e.weight c)) : ∀ e ∈ contractSockets4Op ws, ∀ c : TokCtx, Valid e.src c ↔ Valid e.dst (mapTokCtx e.weight c) :=
  contractSockets4Op_rel ws (fun a b w => ∀ c, Valid a c ↔ Valid b (mapTokCtx w c))
    (fun _ a b w1 w2 h1 h2 c => by rw [h1 c, h2 (mapTokCtx w1 c), mapTokCtx_comp]) hws
private theorem baseWires_tokLaws (net : OpNet) (G : FanTokNetCert net) (uid vid boundInc : Nat) (f0 f1 f2 f3 : PortSlot → TokCtx → Prop) (p0 p1 p2 p3 : PortSlot → Bool) : BaseWiresTokLaws net G uid vid boundInc f0 f1 f2 f3 p0 p1 p2 p3 := by
  have hDetSock : ∀ ep, (∀ j, ep ≠ .sock j) → ∀ k, 4 ≤ k → detachAux4 uid vid ep ≠ .sock k := by intro ep hns k hk; unfold detachAux4; split; { intro h; cases h; omega }; split; { intro h; cases h; omega }; split; { intro h; cases h; omega }; split; { intro h; cases h; omega }; exact hns k
  have hDetLt : ∀ ep, (∀ id sl, ep = .node id sl → id < net.nextId) → ∀ id sl, detachAux4 uid vid ep = .node id sl → id < net.nextId + boundInc := (by intro ep hlt id sl h; unfold detachAux4 at h; split at h; cases h; split at h; cases h; split at h; cases h; split at h; cases h; have := hlt id sl h; omega); refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he k hk; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩; have he0 := (List.mem_filter.mp he0f).1
    exact ⟨hDetSock e0.src (fun j => (G.freshWF.noSock e0 he0 j).1) k hk, hDetSock e0.dst (fun j => (G.freshWF.noSock e0 he0 j).2) k hk⟩
  · intro e he; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩; have he0 := (List.mem_filter.mp he0f).1
    exact ⟨hDetLt e0.src (G.freshWF.wireLt e0 he0).1, hDetLt e0.dst (G.freshWF.wireLt e0 he0).2⟩
  · intro e he; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩; have he0 := (List.mem_filter.mp he0f).1
    exact ⟨fun _ => by rw [updateEp_detachAux4 G.pol uid vid net.nextId p0 p1 p2 p3 e0.src (fun j => (G.freshWF.noSock e0 he0 j).1) (G.freshWF.wireLt e0 he0).1]; exact (G.polWire e0 he0).1, fun _ => by rw [updateEp_detachAux4 G.pol uid vid net.nextId p0 p1 p2 p3 e0.dst (fun j => (G.freshWF.noSock e0 he0 j).2) (G.freshWF.wireLt e0 he0).2]; exact (G.polWire e0 he0).2⟩
  · intro e he c; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩; have he0 := (List.mem_filter.mp he0f).1
    rw [updateEp_detachAux4 G.U.Valid uid vid net.nextId f0 f1 f2 f3 e0.src (fun j => (G.freshWF.noSock e0 he0 j).1) (G.freshWF.wireLt e0 he0).1, updateEp_detachAux4 G.U.Valid uid vid net.nextId f0 f1 f2 f3 e0.dst (fun j => (G.freshWF.noSock e0 he0 j).2) (G.freshWF.wireLt e0 he0).2]; exact G.U.wireLaw e0 he0 c
private theorem updateEp_tokProps {net : OpNet} (G : FanTokNetCert net) (uid vid : Nat) (f0 f1 f2 f3 : PortSlot → TokCtx → Prop) (hwf0 : ∀ sl c, f0 sl c → AllTokWF c) (hwf1 : ∀ sl c, f1 sl c → AllTokWF c) (hwf2 : ∀ sl c, f2 sl c → AllTokWF c) (hwf3 : ∀ sl c, f3 sl c → AllTokWF c) (hsw0 : ∀ sl, DisjTokSwapClosed (f0 sl)) (hsw1 : ∀ sl, DisjTokSwapClosed (f1 sl)) (hsw2 : ∀ sl, DisjTokSwapClosed (f2 sl)) (hsw3 : ∀ sl, DisjTokSwapClosed (f3 sl)) : UpdateEpTokProps G uid vid f0 f1 f2 f3 := by
  refine ⟨?_, ?_⟩
  · intro ep c hc; cases ep with
    | root => exact G.U.wfCtx .root c hc
    | sock k => cases k with | zero => exact G.U.wfCtx _ c hc | succ k1 => cases k1 with | zero => exact G.U.wfCtx _ c hc | succ k2 => cases k2 with | zero => exact G.U.wfCtx _ c hc | succ k3 => cases k3 with | zero => exact G.U.wfCtx _ c hc | succ _ => exact G.U.wfCtx _ c hc
    | node id sl => dsimp only [updateEp] at hc; split at hc; exact hwf0 sl c hc; split at hc; exact hwf1 sl c hc; split at hc; exact hwf2 sl c hc; split at hc; exact hwf3 sl c hc; exact G.U.wfCtx _ c hc
  · intro ep; cases ep with
    | root => exact G.U.swapClosed .root
    | sock k => cases k with | zero => exact G.U.swapClosed _ | succ k1 => cases k1 with | zero => exact G.U.swapClosed _ | succ k2 => cases k2 with | zero => exact G.U.swapClosed _ | succ k3 => cases k3 with | zero => exact G.U.swapClosed _ | succ _ => exact G.U.swapClosed _
    | node id sl => dsimp only [updateEp]; split; exact hsw0 sl; split; exact hsw1 sl; split; exact hsw2 sl; split; exact hsw3 sl; exact G.U.swapClosed _
private theorem oldNodes_tokLaws (net : OpNet) (G : FanTokNetCert net) (uid vid : Nat) (f0 f1 f2 f3 : PortSlot → TokCtx → Prop) (e0 e1 e2 e3 : FanIntv) (p0 p1 p2 p3 : PortSlot → Bool) : OldNodesTokLaws net G uid vid f0 f1 f2 f3 e0 e1 e2 e3 p0 p1 p2 p3 := by
  have hlt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId := fun nd h => G.freshWF.idLt nd (List.mem_filter.mp h).1
  refine ⟨fun nd h sl => by rw [updateEp_old _ _ _ _ _ _ _ _ (hlt nd h)]; exact G.polNode nd (List.mem_filter.mp h).1 sl, fun nd h ht => by rw [updateEff_old _ _ _ _ _ _ (hlt nd h)]; exact G.U.effWF nd (List.mem_filter.mp h).1 ht,
          fun nd h ht c => by
            have hite : ∀ b : Bool, updateEp G.U.Valid uid vid net.nextId f0 f1 f2 f3 (if b then .node nd.id .p2 else .node nd.id .p1) = G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) := fun b => by cases b <;> exact updateEp_old _ _ _ _ _ _ _ _ (hlt nd h) _
            simp only [updateEff_old _ _ _ _ _ _ (hlt nd h), updateEp_old _ _ _ _ _ _ _ _ (hlt nd h), hite]; exact G.U.fanLaw nd (List.mem_filter.mp h).1 ht c,
          fun nd h ht => by simp only [updateEp_old _ _ _ _ _ _ _ _ (hlt nd h)]; exact G.U.appLaw nd (List.mem_filter.mp h).1 ht,
          fun nd h ht => by simp only [updateEp_old _ _ _ _ _ _ _ _ (hlt nd h)]; exact G.U.lamLaw nd (List.mem_filter.mp h).1 ht,
          fun nd h sl σ => by rw [updateEp_old _ _ _ _ _ _ _ _ (hlt nd h)]; exact G.U.realizable nd (List.mem_filter.mp h).1 sl σ⟩
private theorem mem_cons4 {α : Type} {x a b c d : α} {xs : List α} (h : x ∈ a :: b :: c :: d :: xs) : x = a ∨ x = b ∨ x = c ∨ x = d ∨ x ∈ xs := by
  rcases List.mem_cons.mp h with rfl | h1; exact Or.inl rfl; rcases List.mem_cons.mp h1 with rfl | h2; exact Or.inr (Or.inl rfl)
  rcases List.mem_cons.mp h2 with rfl | h3; exact Or.inr (Or.inr (Or.inl rfl)); rcases List.mem_cons.mp h3 with rfl | h4; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
private theorem fresh4_id_nodup (net : OpNet) (hW : OpNetFreshWF net) (uid vid : Nat) (tg0 tg1 tg2 tg3 : NodeTag) (o0 o1 o2 o3 : Nat) (fw0 fw1 fw2 fw3 : PosHomeo) (bj0 bj1 bj2 bj3 : Nat) (tw0 tw1 tw2 tw3 : List FanStep) :
    let ns : List OpNode :=
      ⟨net.nextId, tg0, o0, fw0, bj0, tw0⟩ :: ⟨net.nextId + 1, tg1, o1, fw1, bj1, tw1⟩ ::
      ⟨net.nextId + 2, tg2, o2, fw2, bj2, tw2⟩ :: ⟨net.nextId + 3, tg3, o3, fw3, bj3, tw3⟩ :: removeOpNodes uid vid net.nodes
    (∀ nd ∈ ns, nd.id < net.nextId + 4) ∧ (∀ a ∈ ns, ∀ b ∈ ns, a.id = b.id → a = b) := by
  have hbnLt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId := fun nd h => hW.idLt nd (List.mem_filter.mp h).1; refine ⟨fun nd hnd => ?_, fun a ha b hb heq => ?_⟩
  · rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4 <;> first | (dsimp only; omega) | (have := hbnLt nd h4; omega)
  · rcases mem_cons4 ha with rfl | rfl | rfl | rfl | ha4 <;> rcases mem_cons4 hb with rfl | rfl | rfl | rfl | hb4 <;>
    first | rfl | (dsimp only at heq; exfalso; omega) | (have := hbnLt b hb4; dsimp only at heq; exfalso; omega)
          | (have := hbnLt a ha4; dsimp only at heq; exfalso; omega) | exact hW.nodup a (List.mem_filter.mp ha4).1 b (List.mem_filter.mp hb4).1 heq
/-! ### Part 4.1: Generic Forward-Flow Simulation & `FanPathAvoidP` Splitting Toolkit -/
private theorem fanPathAvoid_split_hit {net : OpNet} {G : FanTokNetCert net} {stopEp : PortEndpoint} (hitP : PortEndpoint → Bool) {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} (hp : FanPathAvoid net G stopEp ep1 c1 ep2 c2 W) : (FanPathAvoidP net G hitP ep1 c1 ep2 c2 W ∧ hitP ep2 = false) ∨ (∃ epM cM W1 W2, PointwiseEq W (PosHomeo.comp W1 W2) ∧ hitP epM = true ∧ FanPathAvoidP net G hitP ep1 c1 epM cM W1 ∧ FanPathAvoid net G stopEp epM cM ep2 c2 W2) := by
  induction hp with
  | refl ep c =>
    cases h : hitP ep with | false => exact Or.inl ⟨FanPathAvoidP.refl ep c, rfl⟩ | true => exact Or.inr ⟨ep, c, PosHomeo.id, PosHomeo.id, fun _ => rfl, h, FanPathAvoidP.refl ep c, FanPathAvoid.refl ep c⟩
  | @step ep1 ep2 ep3 c1 c2 c3 w W hne hs hpRest ih =>
    cases h1 : hitP ep1 with
    | true => exact Or.inr ⟨ep1, c1, PosHomeo.id, PosHomeo.comp w W, fun _ => rfl, h1, FanPathAvoidP.refl ep1 c1, FanPathAvoid.step hne hs hpRest⟩
    | false =>
      rcases ih with ⟨hpP, h2F⟩ | ⟨epM, cM, W1, W2, heq, hM, hp1, hp2⟩
      { exact Or.inl ⟨FanPathAvoidP.step h1 hs hpP, h2F⟩ }; { exact Or.inr ⟨epM, cM, PosHomeo.comp w W1, W2, fun t => heq (w.fwd t), hM, FanPathAvoidP.step h1 hs hp1, hp2⟩ }
private theorem fanPathAvoidP_first_hit_edge {net : OpNet} {G : FanTokNetCert net} {hitP : PortEndpoint → Bool} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} (hp : FanPathAvoidP net G hitP ep1 c1 ep2 c2 W) (h1 : hitP ep1 = false) (h2 : hitP ep2 = true) : ∃ epPrev cPrev w, hitP epPrev = false ∧ FanStepEdge net G epPrev cPrev ep2 c2 w := by
  induction hp with
  | refl ep _ => rw [h1] at h2; cases h2
  | @step a b e ca cb ce w W ha hs hpRest ih =>
    cases hb : hitP b with
    | true =>
      cases hpRest with | refl _ _ => exact ⟨a, ca, w, ha, hs⟩ | step hbF _ _ => rw [hb] at hbF; cases hbF
    | false => exact ih hb h2
private theorem fanPathAvoidP_simulate {net net' : OpNet} {G : FanTokNetCert net} {G' : FanTokNetCert net'} {stopEp : PortEndpoint} {stopP : PortEndpoint → Bool} (simEp : PortEndpoint → PortEndpoint) (simCtx : PortEndpoint → TokCtx → TokCtx) (hStep : ∀ ep1 c1 ep2 c2 w, stopP ep1 = false → FanStepEdge net' G' ep1 c1 ep2 c2 w → ∃ W, PointwiseEq W w ∧ FanPathAvoid net G stopEp (simEp ep1) (simCtx ep1 c1) (simEp ep2) (simCtx ep2 c2) W) {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W' : PosHomeo} (hp : FanPathAvoidP net' G' stopP ep1 c1 ep2 c2 W') :
    ∃ W, PointwiseEq W W' ∧ FanPathAvoid net G stopEp (simEp ep1) (simCtx ep1 c1) (simEp ep2) (simCtx ep2 c2) W := by
  induction hp with | refl ep c => exact ⟨PosHomeo.id, fun _ => rfl, FanPathAvoid.refl _ _⟩ | step hne hs _ ih => obtain ⟨W1, heq1, hp1⟩ := hStep _ _ _ _ _ hne hs; obtain ⟨W2, heq2, hp2⟩ := ih; obtain ⟨W3, heq3, hp3⟩ := fanPathAvoid_trans hp1 hp2; exact ⟨W3, fun t => by rw [heq3 t]; change W2.fwd (W1.fwd t) = _; rw [heq1 t, heq2 _]; rfl, hp3⟩
private theorem fanPathAvoid_simulate {net net' : OpNet} {G : FanTokNetCert net} {G' : FanTokNetCert net'} {stopEp stopEp' : PortEndpoint} (simEp : PortEndpoint → PortEndpoint) (simCtx : PortEndpoint → TokCtx → TokCtx) (hStep : ∀ ep1 c1 ep2 c2 w, ep1 ≠ stopEp' → FanStepEdge net' G' ep1 c1 ep2 c2 w → ∃ W, PointwiseEq W w ∧ FanPathAvoid net G stopEp (simEp ep1) (simCtx ep1 c1) (simEp ep2) (simCtx ep2 c2) W) {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W' : PosHomeo} (hp : FanPathAvoid net' G' stopEp' ep1 c1 ep2 c2 W') :
    ∃ W, PointwiseEq W W' ∧ FanPathAvoid net G stopEp (simEp ep1) (simCtx ep1 c1) (simEp ep2) (simCtx ep2 c2) W := by
  induction hp with | refl ep c => exact ⟨PosHomeo.id, fun _ => rfl, FanPathAvoid.refl _ _⟩ | step hne hs _ ih => obtain ⟨W1, heq1, hp1⟩ := hStep _ _ _ _ _ hne hs; obtain ⟨W2, heq2, hp2⟩ := ih; obtain ⟨W3, heq3, hp3⟩ := fanPathAvoid_trans hp1 hp2; exact ⟨W3, fun t => by rw [heq3 t]; change W2.fwd (W1.fwd t) = _; rw [heq1 t, heq2 _]; rfl, hp3⟩
private theorem contractSockets4Op_wireSim {net : OpNet} (G : FanTokNetCert net) (stopEp : PortEndpoint) (V' : PortEndpoint → TokCtx → Prop) (simEp : PortEndpoint → PortEndpoint) (simCtx : PortEndpoint → TokCtx → TokCtx) (ws : List OpWire) (hws : ∀ e ∈ ws, WireSim G stopEp V' simEp simCtx e.src e.dst e.weight) : ∀ e ∈ contractSockets4Op ws, WireSim G stopEp V' simEp simCtx e.src e.dst e.weight :=
  contractSockets4Op_rel ws (WireSim G stopEp V' simEp simCtx) (fun _ a b w1 w2 h1 h2 => ⟨fun c hc => by rw [mapTokCtx_comp]; exact h2.1 _ (h1.1 c hc),
     fun c hc => by
       obtain ⟨W1, heq1, hp1⟩ := h1.2 c hc; obtain ⟨W2, heq2, hp2⟩ := h2.2 _ (h1.1 c hc); obtain ⟨W3, heq3, hp3⟩ := fanPathAvoid_trans hp1 hp2
       rw [← mapTokCtx_comp] at hp3; exact ⟨W3, fun t => by rw [heq3 t]; change W2.fwd (W1.fwd t) = _; rw [heq1 t, heq2 _]; rfl, hp3⟩⟩) hws
private theorem wire_src_ne_lam_p2 {net : OpNet} (G : FanTokNetCert net) {L : OpNode} (hL : L ∈ net.nodes) (hLt : L.tag = .posTag .lam) {e : OpWire} (he : e ∈ net.wires) : e.src ≠ .node L.id .p2 := fun heq => by have h1 := (G.polWire e he).1; rw [heq, G.polNode L hL .p2, hLt] at h1; cases h1
private theorem baseWires_wireSim {net : OpNet} (G : FanTokNetCert net) (uid vid : Nat) {L : OpNode} (hL : L ∈ net.nodes) (hLt : L.tag = .posTag .lam) (V' : PortEndpoint → TokCtx → Prop) (simEp : PortEndpoint → PortEndpoint) (simCtx : PortEndpoint → TokCtx → TokCtx) (hsimOld : ∀ ep, (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < net.nextId) → simEp (detachAux4 uid vid ep) = ep ∧ (∀ c, simCtx (detachAux4 uid vid ep) c = c) ∧ (∀ c, V' (detachAux4 uid vid ep) c ↔ G.U.Valid ep c)) :
    ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), WireSim G (.node L.id .p2) V' simEp simCtx e.src e.dst e.weight := by
  intro e he; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩; have he0 := (List.mem_filter.mp he0f).1
  have hS := hsimOld e0.src (fun k => (G.freshWF.noSock e0 he0 k).1) (G.freshWF.wireLt e0 he0).1; have hD := hsimOld e0.dst (fun k => (G.freshWF.noSock e0 he0 k).2) (G.freshWF.wireLt e0 he0).2; refine ⟨fun c hc => (hD.2.2 _).mpr ((G.U.wireLaw e0 he0 c).mp ((hS.2.2 c).mp hc)), fun c hc => ?_⟩; rw [hS.1, hS.2.1, hD.1, hD.2.1]; exact ⟨PosHomeo.comp e0.weight PosHomeo.id, fun _ => rfl, FanPathAvoid.step (wire_src_ne_lam_p2 G hL hLt he0) (FanStepEdge.wire e0 he0 c ((hS.2.2 c).mp hc)) (FanPathAvoid.refl _ _)⟩
private theorem simEp_detachAux4_std (uid vid nId : Nat) (simEp : PortEndpoint → PortEndpoint) (hs0 : simEp (.sock 0) = .node uid .p1) (hs1 : simEp (.sock 1) = .node uid .p2) (hs2 : simEp (.sock 2) = .node vid .p1) (hs3 : simEp (.sock 3) = .node vid .p2) (hroot : simEp .root = .root) (hold : ∀ id < nId, ∀ sl, simEp (.node id sl) = .node id sl) (ep : PortEndpoint) (hns : ∀ k, ep ≠ .sock k) (hlt : ∀ id sl, ep = .node id sl → id < nId) : simEp (detachAux4 uid vid ep) = ep := by
  unfold detachAux4; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0, hs0, beq_iff_eq.mp h0]
  · rw [if_neg h0]; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1, hs1, beq_iff_eq.mp h1]
    · rw [if_neg h1]; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · rw [if_pos h2, hs2, beq_iff_eq.mp h2]
      · rw [if_neg h2]; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3, hs3, beq_iff_eq.mp h3]
        · rw [if_neg h3]; cases ep with | root => exact hroot | sock k => exact False.elim (hns k rfl) | node id sl => exact hold id (hlt id sl rfl) sl
private theorem simCtx_detachAux4_std (uid vid nId : Nat) (simCtx : PortEndpoint → TokCtx → TokCtx) (hs0 : ∀ c, simCtx (.sock 0) c = c) (hs1 : ∀ c, simCtx (.sock 1) c = c) (hs2 : ∀ c, simCtx (.sock 2) c = c) (hs3 : ∀ c, simCtx (.sock 3) c = c) (hroot : ∀ c, simCtx .root c = c) (hold : ∀ id < nId, ∀ sl c, simCtx (.node id sl) c = c) (ep : PortEndpoint) (hns : ∀ k, ep ≠ .sock k) (hlt : ∀ id sl, ep = .node id sl → id < nId) (c : TokCtx) : simCtx (detachAux4 uid vid ep) c = c := by
  unfold detachAux4; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0, hs0]
  · rw [if_neg h0]; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1, hs1]
    · rw [if_neg h1]; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · rw [if_pos h2, hs2]
      · rw [if_neg h2]; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3, hs3]
        · rw [if_neg h3]; cases ep with | root => exact hroot c | sock k => exact False.elim (hns k rfl) | node id sl => exact hold id (hlt id sl rfl) sl c
private theorem nbH1_old_lam_of_sim {net net' : OpNet} (C : GlobalNBH1NetCert net) (G' : FanTokNetCert net') (uid vid : Nat) (simEp : PortEndpoint → PortEndpoint) (simCtx : PortEndpoint → TokCtx → TokCtx) (hOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl) (hOldCtx : ∀ id < net.nextId, ∀ sl c, simCtx (.node id sl) c = c) (hVold : ∀ id < net.nextId, ∀ sl c, G'.U.Valid (.node id sl) c → C.all9.U.Valid (.node id sl) c) (hOldLam : ∀ nd ∈ net'.nodes, nd.tag = .posTag .lam →
      ∃ nd0 ∈ net.nodes, nd0.tag = .posTag .lam ∧ simEp (.node nd.id .p2) = .node nd0.id .p2 ∧ (nd.id < net.nextId → nd0.id = nd.id) ∧ (net.nextId ≤ nd.id → nd0.id = uid)) (hSim : ∀ L ∈ removeOpNodes uid vid net.nodes, L.tag = .posTag .lam → ∀ ep1 c1 ep2 c2 w, ep1 ≠ .node L.id .p2 → FanStepEdge net' G' ep1 c1 ep2 c2 w → ∃ W, PointwiseEq W w ∧ FanPathAvoid net C.all9 (.node L.id .p2) (simEp ep1) (simCtx ep1 c1) (simEp ep2) (simCtx ep2 c2) W) : ∀ L ∈ removeOpNodes uid vid net.nodes, L.tag = .posTag .lam →
      (∀ c1 ep c2 W, G'.U.Valid (.node L.id .p1) c1 → FanPathAvoid net' G' (.node L.id .p2) (.node L.id .p1) c1 ep c2 W → PosRat.one ≤ W.fwd PosRat.one) ∧ (∀ u' ∈ net'.nodes, u'.tag = .posTag .lam → u'.id ≠ L.id → ∀ c1 c2 W, G'.U.Valid (.node L.id .p1) c1 → FanPathAvoid net' G' (.node L.id .p2) (.node L.id .p1) c1 (.node u'.id .p2) c2 W → PosRat.two ≤ W.fwd PosRat.one) ∧ (∀ c1 c2 W, G'.U.Valid (.node L.id .p1) c1 → FanPathAvoid net' G' (.node L.id .p2) (.node L.id .p1) c1 (.node L.id .p2) c2 W → H1Ok W ∧ TokSwapEquiv c2 (highTokPart c1)) := by
  intro L hLr hLt; have hL := (List.mem_filter.mp hLr).1; have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
  have hLlt := C.all9.freshWF.idLt L hL; refine ⟨?_, ?_, ?_⟩
  · intro c1 ep c2 W hv1 hp; obtain ⟨W0, heq, hp0⟩ := fanPathAvoid_simulate simEp simCtx (hSim L hLr hLt) hp; rw [hOldEp L.id hLlt .p1, hOldCtx L.id hLlt .p1] at hp0; rw [← heq PosRat.one]; exact C.nbH1.geOne L hL hLt c1 _ _ W0 (hVold L.id hLlt .p1 c1 hv1) hp0
  · intro u' hu' hu't hune c1 c2 W hv1 hp; obtain ⟨W0, heq, hp0⟩ := fanPathAvoid_simulate simEp simCtx (hSim L hLr hLt) hp; obtain ⟨nd0, hnd0, hnd0t, hsimU, hltEq, hgeEq⟩ := hOldLam u' hu' hu't; rw [hOldEp L.id hLlt .p1, hOldCtx L.id hLlt .p1, hsimU] at hp0
    have hnd0ne : nd0.id ≠ L.id := by rcases Decidable.em (u'.id < net.nextId) with hlt | hge; rw [hltEq hlt]; exact hune; rw [hgeEq (by omega)]; exact hLne.1.symm
    rw [← heq PosRat.one]; exact C.nbH1.innerTwo L hL hLt nd0 hnd0 hnd0t hnd0ne c1 _ W0 (hVold L.id hLlt .p1 c1 hv1) hp0
  · intro c1 c2 W hv1 hp; obtain ⟨W0, heq, hp0⟩ := fanPathAvoid_simulate simEp simCtx (hSim L hLr hLt) hp; rw [hOldEp L.id hLlt .p1, hOldCtx L.id hLlt .p1, hOldEp L.id hLlt .p2, hOldCtx L.id hLlt .p2] at hp0; obtain ⟨hok, hsw⟩ := C.nbH1.lamLoop L hL hLt c1 c2 W0 (hVold L.id hLlt .p1 c1 hv1) hp0; exact ⟨h1Ok_of_pointwiseEq heq hok, hsw⟩
private theorem sim_old_app0 {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {L nd : OpNode} {simEp : PortEndpoint → PortEndpoint} {simCtx : PortEndpoint → TokCtx → TokCtx} (hOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl) (hOldCtx : ∀ id < net.nextId, ∀ sl c, simCtx (.node id sl) c = c) (hnd : nd ∈ removeOpNodes uid vid net.nodes) (ht : nd.tag = .negTag .app) {c1 : TokCtx} (hval : G.U.Valid (.node nd.id .p0) c1) :
    ∃ W, PointwiseEq W PosHomeo.id ∧ FanPathAvoid net G (.node L.id .p2) (simEp (.node nd.id .p0)) (simCtx (.node nd.id .p0) c1) (simEp (.node nd.id .p2)) (simCtx (.node nd.id .p2) c1) W := by
  have hnd0 := (List.mem_filter.mp hnd).1; have hlt := G.freshWF.idLt nd hnd0; rw [hOldEp nd.id hlt .p0, hOldEp nd.id hlt .p2, hOldCtx nd.id hlt .p0, hOldCtx nd.id hlt .p2]; exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.app0 nd hnd0 ht c1 hval) (FanPathAvoid.refl _ _)⟩
private theorem sim_old_app1 {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {L nd : OpNode} {simEp : PortEndpoint → PortEndpoint} {simCtx : PortEndpoint → TokCtx → TokCtx} (hOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl) (hOldCtx : ∀ id < net.nextId, ∀ sl c, simCtx (.node id sl) c = c) (hnd : nd ∈ removeOpNodes uid vid net.nodes) (ht : nd.tag = .negTag .app) {c1 : TokCtx} (hval : G.U.Valid (.node nd.id .p1) c1) :
    ∃ W, PointwiseEq W PosHomeo.id ∧ FanPathAvoid net G (.node L.id .p2) (simEp (.node nd.id .p1)) (simCtx (.node nd.id .p1) c1) (simEp (.node nd.id .p2)) (simCtx (.node nd.id .p2) c1) W := by
  have hnd0 := (List.mem_filter.mp hnd).1; have hlt := G.freshWF.idLt nd hnd0; rw [hOldEp nd.id hlt .p1, hOldEp nd.id hlt .p2, hOldCtx nd.id hlt .p1, hOldCtx nd.id hlt .p2]; exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.app1 nd hnd0 ht c1 hval) (FanPathAvoid.refl _ _)⟩
private theorem sim_old_lamOut {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {L nd : OpNode} {simEp : PortEndpoint → PortEndpoint} {simCtx : PortEndpoint → TokCtx → TokCtx} (hOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl) (hOldCtx : ∀ id < net.nextId, ∀ sl c, simCtx (.node id sl) c = c) (hnd : nd ∈ removeOpNodes uid vid net.nodes) (ht : nd.tag = .posTag .lam) {c2 : TokCtx} (hne : simEp (.node nd.id .p2) ≠ .node L.id .p2) (hval : G.U.Valid (.node nd.id .p0) c2) :
    ∃ W, PointwiseEq W genX ∧ FanPathAvoid net G (.node L.id .p2) (simEp (.node nd.id .p2)) (simCtx (.node nd.id .p2) (shiftUpTokCtx c2)) (simEp (.node nd.id .p0)) (simCtx (.node nd.id .p0) c2) W := by
  have hnd0 := (List.mem_filter.mp hnd).1; have hlt := G.freshWF.idLt nd hnd0; rw [hOldEp nd.id hlt .p2, hOldEp nd.id hlt .p0, hOldCtx nd.id hlt .p2, hOldCtx nd.id hlt .p0]; exact ⟨PosHomeo.comp genX PosHomeo.id, fun _ => rfl, FanPathAvoid.step (by simpa [hOldEp nd.id hlt .p2] using hne) (FanStepEdge.lamOut nd hnd0 ht c2 hval) (FanPathAvoid.refl _ _)⟩
private theorem sim_old_dupPos {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {L nd : OpNode} {simEp : PortEndpoint → PortEndpoint} {simCtx : PortEndpoint → TokCtx → TokCtx} (hOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl) (hOldCtx : ∀ id < net.nextId, ∀ sl c, simCtx (.node id sl) c = c) (hnd : nd ∈ removeOpNodes uid vid net.nodes) (ht : nd.tag = .posTag .dupPos) (b : Bool) {c1 c2 : TokCtx} (hne : simEp (if b then .node nd.id .p2 else .node nd.id .p1) ≠ .node L.id .p2)
    (hpop : PopTokCtx ⟨nd.fanIntv, G.U.eff nd.id⟩ b c2 c1) (hval : G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) c1) : ∃ W, PointwiseEq W PosHomeo.id ∧ FanPathAvoid net G (.node L.id .p2) (simEp (if b then .node nd.id .p2 else .node nd.id .p1)) (simCtx (if b then .node nd.id .p2 else .node nd.id .p1) c1) (simEp (.node nd.id .p0)) (simCtx (.node nd.id .p0) c2) W := by
  have hnd0 := (List.mem_filter.mp hnd).1; have hlt := G.freshWF.idLt nd hnd0; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hval ⊢; rw [hOldEp nd.id hlt .p1, hOldEp nd.id hlt .p0, hOldCtx nd.id hlt .p1, hOldCtx nd.id hlt .p0]; exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.dupPos nd hnd0 ht false hpop hval) (FanPathAvoid.refl _ _)⟩
  · simp only [↓reduceIte] at hne hval ⊢; rw [hOldEp nd.id hlt .p2, hOldEp nd.id hlt .p0, hOldCtx nd.id hlt .p2, hOldCtx nd.id hlt .p0]; exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step (by simpa [hOldEp nd.id hlt .p2] using hne) (FanStepEdge.dupPos nd hnd0 ht true hpop hval) (FanPathAvoid.refl _ _)⟩
private theorem sim_old_dupNeg {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {L nd : OpNode} {simEp : PortEndpoint → PortEndpoint} {simCtx : PortEndpoint → TokCtx → TokCtx} (hOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl) (hOldCtx : ∀ id < net.nextId, ∀ sl c, simCtx (.node id sl) c = c) (hnd : nd ∈ removeOpNodes uid vid net.nodes) (ht : nd.tag = .negTag .dupNeg) (b : Bool) {c1 c2 : TokCtx} (hpop : PopTokCtx ⟨nd.fanIntv, G.U.eff nd.id⟩ b c1 c2) (hval : G.U.Valid (.node nd.id .p0) c1) :
    ∃ W, PointwiseEq W PosHomeo.id ∧ FanPathAvoid net G (.node L.id .p2) (simEp (.node nd.id .p0)) (simCtx (.node nd.id .p0) c1) (simEp (if b then .node nd.id .p2 else .node nd.id .p1)) (simCtx (if b then .node nd.id .p2 else .node nd.id .p1) c2) W := by
  have hnd0 := (List.mem_filter.mp hnd).1; have hlt := G.freshWF.idLt nd hnd0; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hval ⊢; rw [hOldEp nd.id hlt .p0, hOldEp nd.id hlt .p1, hOldCtx nd.id hlt .p0, hOldCtx nd.id hlt .p1]; exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.dupNeg nd hnd0 ht false hpop hval) (FanPathAvoid.refl _ _)⟩
  · simp only [↓reduceIte] at hval ⊢; rw [hOldEp nd.id hlt .p0, hOldEp nd.id hlt .p2, hOldCtx nd.id hlt .p0, hOldCtx nd.id hlt .p2]; exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.dupNeg nd hnd0 ht true hpop hval) (FanPathAvoid.refl _ _)⟩
private theorem sock4_ne_node {uid vid L : Nat} (hLne : L ≠ uid ∧ L ≠ vid) (simEp : PortEndpoint → PortEndpoint) (h0 : simEp (.sock 0) = .node uid .p1) (h1 : simEp (.sock 1) = .node uid .p2) (h2 : simEp (.sock 2) = .node vid .p1) (h3 : simEp (.sock 3) = .node vid .p2) (h4 : ∀ k ≥ 4, simEp (.sock k) = .sock k) (k : Nat) : simEp (.sock k) ≠ .node L .p2 := by
  match k with
  | 0 => rw [h0]; intro h; injection h with _ hs; cases hs
  | 1 => rw [h1]; intro h; injection h with hi _; exact hLne.1 hi.symm
  | 2 => rw [h2]; intro h; injection h with _ hs; cases hs
  | 3 => rw [h3]; intro h; injection h with hi _; exact hLne.2 hi.symm
  | k + 4 => rw [h4 (k + 4) (by omega)]; intro h; cases h
private theorem nbH1_noNewNodes_of_wires {net : OpNet} (C : GlobalNBH1NetCert net) (uid vid : Nat) (ws : List OpWire) (hNoSock : ∀ e ∈ contractSockets4Op ws, ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k) (hWireLt : ∀ e ∈ ws, (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId)) (hPolW : ∀ e ∈ ws, ((∀ k, e.src ≠ .sock k) → updateEp C.all9.pol uid vid net.nextId (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) e.src = true) ∧
                       ((∀ k, e.dst ≠ .sock k) → updateEp C.all9.pol uid vid net.nextId (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) e.dst = false)) (hWireLaw : ∀ e ∈ ws, ∀ c, updateEp C.all9.U.Valid uid vid net.nextId (fun _ => C.all9.U.Valid .root) (fun _ => C.all9.U.Valid .root) (fun _ => C.all9.U.Valid .root) (fun _ => C.all9.U.Valid .root) e.src c ↔
                               updateEp C.all9.U.Valid uid vid net.nextId (fun _ => C.all9.U.Valid .root) (fun _ => C.all9.U.Valid .root) (fun _ => C.all9.U.Valid .root) (fun _ => C.all9.U.Valid .root) e.dst (mapTokCtx e.weight c)) (hWireSim : ∀ L ∈ removeOpNodes uid vid net.nodes, L.tag = .posTag .lam → ∀ e ∈ contractSockets4Op ws, WireSim C.all9 (.node L.id .p2) (updateEp C.all9.U.Valid uid vid net.nextId (fun _ => C.all9.U.Valid .root) (fun _ => C.all9.U.Valid .root) (fun _ => C.all9.U.Valid .root) (fun _ => C.all9.U.Valid .root))
        (fun ep => match ep with | .sock 0 => .node uid .p1 | .sock 1 => .node uid .p2 | .sock 2 => .node vid .p1 | .sock 3 => .node vid .p2
                                 | .node id sl => if id = net.nextId ∨ id = net.nextId + 1 ∨ id = net.nextId + 2 ∨ id = net.nextId + 3 then .root else .node id sl | ep => ep)
        (fun _ c => c) e.src e.dst e.weight) :
    GlobalNBH1NetInv ⟨removeOpNodes uid vid net.nodes, contractSockets4Op ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩ := by
  let G := C.all9; let dF : PortSlot → TokCtx → Prop := fun _ => G.U.Valid .root; let dP : PortSlot → Bool := fun _ => false; let uE := FanIntv.unit; let V' := updateEp G.U.Valid uid vid net.nextId dF dF dF dF; let eff' := updateEff G.U.eff net.nextId uE uE uE uE; let pol' := updateEp G.pol uid vid net.nextId dP dP dP dP; have hold := oldNodes_tokLaws net G uid vid dF dF dF dF uE uE uE uE dP dP dP dP
  have hgp := updateEp_tokProps G uid vid dF dF dF dF (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root)
    (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root)
  let net' : OpNet := ⟨removeOpNodes uid vid net.nodes, contractSockets4Op ws, net.nextId, net.nextOrigin, net.eventClock + 1⟩
  obtain ⟨G', hG'V, hG'E⟩ : ∃ G' : FanTokNetCert net', G'.U.Valid = V' ∧ G'.U.eff = eff' := ⟨{
    freshWF := ⟨fun nd h => G.freshWF.idLt nd (List.mem_filter.mp h).1, fun a ha b hb => G.freshWF.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1, hNoSock, contractSockets4Op_wireLt _ _ hWireLt⟩, pol := pol', polRoot := G.polRoot, polNode := hold.polNode, polWire := contractSockets4Op_polWire _ pol' hNoSock hPolW, U := ⟨V', eff', hold.effWF, hgp.wfCtx, hgp.swapClosed, contractSockets4Op_tokWireLaw _ V' hWireLaw, hold.fanLaw, hold.appLaw, hold.lamLaw, hold.realizable⟩
  }, rfl, rfl⟩
  let simEp : PortEndpoint → PortEndpoint
    | .sock 0 => .node uid .p1 | .sock 1 => .node uid .p2 | .sock 2 => .node vid .p1 | .sock 3 => .node vid .p2 | .node id sl => if id = net.nextId ∨ id = net.nextId + 1 ∨ id = net.nextId + 2 ∨ id = net.nextId + 3 then .root else .node id sl | ep => ep
  let simCtx : PortEndpoint → TokCtx → TokCtx := fun _ c => c; have hSimOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl := fun id hlt sl => by dsimp only [simEp]; rw [if_neg (by omega)]
  have hSimOldCtx : ∀ id < net.nextId, ∀ sl c, simCtx (.node id sl) c = c := fun _ _ _ _ => rfl; have hVold : ∀ id < net.nextId, ∀ sl c, G'.U.Valid (.node id sl) c → G.U.Valid (.node id sl) c := fun id hlt sl c hc => by rw [hG'V] at hc; dsimp only [V'] at hc; rw [updateEp_old _ _ _ _ _ _ _ _ hlt] at hc; exact hc
  have hOldAll := nbH1_old_lam_of_sim C G' uid vid simEp simCtx hSimOldEp hSimOldCtx hVold
    (fun nd hnd hndt => by have hnd0 := (List.mem_filter.mp hnd).1; exact ⟨nd, hnd0, hndt, hSimOldEp nd.id (G.freshWF.idLt nd hnd0) .p2, fun _ => rfl, fun h => False.elim (Nat.not_le_of_gt (G.freshWF.idLt nd hnd0) h)⟩)
    (fun L hLr hLt => by
      have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      intro ep1 c1 ep2 c2 w hne hs; cases hs with
      | wire e he _ hval => exact (hWireSim L hLr hLt e he).2 c1 (by rw [hG'V] at hval; exact hval)
      | swap _ hval hsw =>
        have hsimNe : simEp ep1 ≠ .node L.id .p2 := by
          cases ep1 with | root => intro h; cases h | sock k => exact sock4_ne_node hLne simEp rfl rfl rfl rfl (fun k hk => by dsimp only [simEp]; match k with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl) k | node id sl => dsimp only [simEp]; split; (intro h; cases h); exact hne
        have hv0 : G.U.Valid (simEp ep1) c1 := by
          rw [hG'V] at hval; cases ep1 with
          | root => exact hval
          | sock k => match k with | 0 | 1 | 2 | 3 | _ + 4 => exact hval
          | node id sl =>
            dsimp only [V', updateEp, simEp] at hval ⊢; rcases Decidable.em (id = net.nextId ∨ id = net.nextId + 1 ∨ id = net.nextId + 2 ∨ id = net.nextId + 3) with h4 | h4
            · rw [if_pos h4]; rcases h4 with rfl | rfl | rfl | rfl
              { rw [if_pos rfl] at hval; exact hval }; { rw [if_neg (by omega), if_pos rfl] at hval; exact hval }; { rw [if_neg (by omega), if_neg (by omega), if_pos rfl] at hval; exact hval }; { rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl] at hval; exact hval }
            · rw [if_neg h4]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hval; exact hval
        exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step hsimNe (FanStepEdge.swap (simEp ep1) hv0 hsw) (FanPathAvoid.refl _ _)⟩
      | app0 nd hnd ht _ hval => exact sim_old_app0 hSimOldEp hSimOldCtx hnd ht (hVold nd.id (G.freshWF.idLt nd (List.mem_filter.mp hnd).1) .p0 c1 hval) | app1 nd hnd ht _ hval => exact sim_old_app1 hSimOldEp hSimOldCtx hnd ht (hVold nd.id (G.freshWF.idLt nd (List.mem_filter.mp hnd).1) .p1 c1 hval) | lamOut nd hnd ht _ hval => exact sim_old_lamOut hSimOldEp hSimOldCtx hnd ht (by rw [hSimOldEp nd.id (G.freshWF.idLt nd (List.mem_filter.mp hnd).1) .p2]; exact hne) (hVold nd.id (G.freshWF.idLt nd (List.mem_filter.mp hnd).1) .p0 c2 hval)
      | dupPos nd hnd ht b hpop hval => have hlt := G.freshWF.idLt nd (List.mem_filter.mp hnd).1; rw [hG'E] at hpop; dsimp only [eff'] at hpop; rw [updateEff_old G.U.eff net.nextId uE uE uE uE hlt] at hpop; exact sim_old_dupPos hSimOldEp hSimOldCtx hnd ht b (by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢; rw [hSimOldEp nd.id hlt]; exact hne)) hpop (by cases b <;> exact hVold nd.id hlt _ c1 hval)
      | dupNeg nd hnd ht b hpop hval =>
        have hlt := G.freshWF.idLt nd (List.mem_filter.mp hnd).1; rw [hG'E] at hpop; dsimp only [eff'] at hpop; rw [updateEff_old G.U.eff net.nextId uE uE uE uE hlt] at hpop
        exact sim_old_dupNeg hSimOldEp hSimOldCtx hnd ht b hpop (hVold nd.id hlt .p0 c1 hval))
  exact ⟨⟨G', { geOne := fun L hL hLt => (hOldAll L hL hLt).1, innerTwo := fun L hL hLt => (hOldAll L hL hLt).2.1, lamLoop := fun L hL hLt => (hOldAll L hL hLt).2.2 }⟩⟩
private theorem natBeq_refl (a : Nat) : (a == a) = true := decide_eq_true rfl
private theorem natBeq_eq {a b : Nat} (h : (a == b) = true) : a = b := of_decide_eq_true h
private theorem detachAux4_eq_node {uid vid id : Nat} {sl : PortSlot} {ep : PortEndpoint} (h : detachAux4 uid vid ep = .node id sl) : ep = .node id sl ∧ ep ≠ .node uid .p1 ∧ ep ≠ .node uid .p2 ∧ ep ≠ .node vid .p1 ∧ ep ≠ .node vid .p2 := by
  unfold detachAux4 at h; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0
  · rw [if_pos h0] at h; cases h
  · rw [if_neg h0] at h; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2
      · rw [if_pos h2] at h; cases h
      · rw [if_neg h2] at h; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3
        { rw [if_pos h3] at h; cases h }; { rw [if_neg h3] at h; exact ⟨h, fun he => h0 (beq_iff_eq.mpr he), fun he => h1 (beq_iff_eq.mpr he), fun he => h2 (beq_iff_eq.mpr he), fun he => h3 (beq_iff_eq.mpr he)⟩ }
private theorem detachAux4_of_ne4 {uid vid : Nat} {ep : PortEndpoint} (h0 : ep ≠ .node uid .p1) (h1 : ep ≠ .node uid .p2) (h2 : ep ≠ .node vid .p1) (h3 : ep ≠ .node vid .p2) : detachAux4 uid vid ep = ep := by unfold detachAux4; rw [if_neg (fun h => h0 (beq_iff_eq.mp h)), if_neg (fun h => h1 (beq_iff_eq.mp h)), if_neg (fun h => h2 (beq_iff_eq.mp h)), if_neg (fun h => h3 (beq_iff_eq.mp h))]
private theorem ln_wireSpec_holds {net : OpNet} (hWF : OpNetFreshWF net) (uid vid : Nat) (w : PosHomeo) (huidLt : uid < net.nextId) : ∀ e ∈ contractSockets4Op (lnWs net uid vid w), LNWireSpec uid net.nextId e.src e.dst e.weight := by
  apply contractSockets4Op_rel (lnWs net uid vid w) (LNWireSpec uid net.nextId)
  · intro s a b w1 w2 h1 h2; have ha := h1.2.2.2.2.2.2.2.2 s rfl; have hb := h2.2.2.2.2.2.2.2.1 s rfl; exact ⟨fun h => False.elim (ha.1 h), fun h => False.elim (ha.2 h), h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, fun h => False.elim (hb.1 h), fun h => False.elim (hb.2 h), fun _ _ => hb, fun _ _ => ha⟩
  · have hndNe : ∀ {i1 i2 : Nat} {s1 s2 : PortSlot}, (i1 ≠ i2 ∨ s1 ≠ s2) → PortEndpoint.node i1 s1 ≠ .node i2 s2 := fun h heq => by
      injection heq with hi hs; exact h.elim (fun h1 => h1 hi) (fun h2 => h2 hs)
    have haddNe : ∀ (a b : Nat), a ≠ b → net.nextId + a ≠ net.nextId + b := fun _ _ h heq => h (Nat.add_left_cancel heq); have hne0 : ∀ (k : Nat), 0 ≠ k → net.nextId ≠ net.nextId + k := fun _ h heq => h (Nat.add_left_cancel ((Nat.add_zero net.nextId).trans heq)); have hneU : ∀ k, net.nextId + k ≠ uid := fun k h => Nat.not_lt_of_ge (Nat.le_add_right net.nextId k) (h.symm ▸ huidLt); have hneU0 : net.nextId ≠ uid := fun h => Nat.not_lt_of_ge (Nat.le_refl net.nextId) (h.symm ▸ huidLt); apply forall_cons8
    · exact ⟨fun h => False.elim (hndNe (Or.inl (hne0 3 (by decide))) h), fun h => False.elim (hndNe (Or.inl (hne0 3 (by decide))) h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro _ h; cases h), fun _ _ => ⟨hndNe (Or.inl (hne0 3 (by decide))), hndNe (Or.inl (hne0 3 (by decide)))⟩⟩
    · exact ⟨fun h => False.elim (hndNe (Or.inl (haddNe 1 3 (by decide))) h), fun h => False.elim (hndNe (Or.inl (haddNe 1 3 (by decide))) h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro _ h; cases h), fun _ _ => ⟨hndNe (Or.inl (haddNe 1 3 (by decide))), hndNe (Or.inl (haddNe 1 3 (by decide)))⟩⟩
    · exact ⟨fun h => False.elim (hndNe (Or.inl (haddNe 2 3 (by decide))) h), fun h => False.elim (hndNe (Or.inl (haddNe 2 3 (by decide))) h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro _ h; cases h), fun _ _ => ⟨hndNe (Or.inl (haddNe 2 3 (by decide))), hndNe (Or.inl (haddNe 2 3 (by decide)))⟩⟩
    · exact ⟨(by intro h; cases h), (by intro h; cases h), hndNe (Or.inr (by decide)), hndNe (Or.inr (by decide)), hndNe (Or.inr (by decide)), fun h => False.elim (hndNe (Or.inl (hne0 3 (by decide)).symm) h), fun h => False.elim (hndNe (Or.inl (haddNe 3 1 (by decide))) h), fun _ _ => ⟨hndNe (Or.inl (hne0 3 (by decide)).symm), hndNe (Or.inl (haddNe 3 1 (by decide)))⟩, (by intro _ h; cases h)⟩
    · exact ⟨fun h => False.elim (hndNe (Or.inl (hne0 3 (by decide))) h), fun h => False.elim (hndNe (Or.inl (hne0 3 (by decide))) h), hndNe (Or.inl (haddNe 2 3 (by decide))), hndNe (Or.inl (haddNe 2 3 (by decide))), hndNe (Or.inl (hneU 2)), fun h => False.elim (hndNe (Or.inl (hne0 2 (by decide)).symm) h), fun h => False.elim (hndNe (Or.inl (haddNe 2 1 (by decide))) h), (by intro _ h; cases h), (by intro _ h; cases h)⟩
    · exact ⟨fun h => False.elim (hndNe (Or.inl (haddNe 1 3 (by decide))) h), fun h => False.elim (hndNe (Or.inl (haddNe 1 3 (by decide))) h), hndNe (Or.inl (haddNe 2 3 (by decide))), hndNe (Or.inl (haddNe 2 3 (by decide))), hndNe (Or.inl (hneU 2)), fun h => False.elim (hndNe (Or.inl (hne0 2 (by decide)).symm) h), fun h => False.elim (hndNe (Or.inl (haddNe 2 1 (by decide))) h), (by intro _ h; cases h), (by intro _ h; cases h)⟩
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => False.elim (hndNe (Or.inr (by decide)) h), hndNe (Or.inl (hne0 3 (by decide))), hndNe (Or.inl (hne0 3 (by decide))), hndNe (Or.inl hneU0), fun _ => rfl, fun h => False.elim (hndNe (Or.inl (hne0 1 (by decide))) h), (by intro _ h; cases h), (by intro _ h; cases h)⟩
    · exact ⟨fun h => False.elim (hndNe (Or.inr (by decide)) h), fun _ => ⟨rfl, rfl⟩, hndNe (Or.inl (haddNe 1 3 (by decide))), hndNe (Or.inl (haddNe 1 3 (by decide))), hndNe (Or.inl (hneU 1)), fun h => False.elim (hndNe (Or.inl (hne0 1 (by decide)).symm) h), fun _ => rfl, (by intro _ h; cases h), (by intro _ h; cases h)⟩
    · intro e he; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩; have he0 := (List.mem_filter.mp he0f).1
      have hltS : ∀ id sl, detachAux4 uid vid e0.src = .node id sl → id < net.nextId := fun id sl h => (hWF.wireLt e0 he0).1 id sl (detachAux4_eq_node h).1; have hltD : ∀ id sl, detachAux4 uid vid e0.dst = .node id sl → id < net.nextId := fun id sl h => (hWF.wireLt e0 he0).2 id sl (detachAux4_eq_node h).1; have hneU2 : detachAux4 uid vid e0.dst ≠ .node uid .p2 := fun h => (detachAux4_eq_node h).2.2.1 (detachAux4_eq_node h).1
      exact ⟨fun h => False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) (hltS _ _ h)), fun h => False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) (hltS _ _ h)), fun h => Nat.not_lt_of_ge (Nat.le_add_right _ _) (hltD _ _ h), fun h => Nat.not_lt_of_ge (Nat.le_add_right _ _) (hltD _ _ h), hneU2, fun h => False.elim (Nat.not_lt_of_ge (Nat.le_refl _) (hltD _ _ h)), fun h => False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) (hltD _ _ h)),
             fun _ _ => ⟨fun h => Nat.not_lt_of_ge (Nat.le_refl _) (hltD _ _ h), fun h => Nat.not_lt_of_ge (Nat.le_add_right _ _) (hltD _ _ h)⟩,
             fun _ _ => ⟨fun h => Nat.not_lt_of_ge (Nat.le_add_right _ _) (hltS _ _ h), fun h => Nat.not_lt_of_ge (Nat.le_add_right _ _) (hltS _ _ h)⟩⟩
private theorem nonBeta8_LN_cert {net : OpNet} (G : FanTokNetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v) (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .dupNeg) :
    let Tv : FanTok := ⟨v.fanIntv, G.U.eff vid⟩; let Tv' := bwdTok em.weight Tv; let T_new := shiftUpTok Tv'; let I_new := shiftUpIntv (bwdIntv em.weight (G.U.eff vid))
    ∃ (G' : FanTokNetCert (lnPostNet net uid vid v em.weight)),
      (∀ id < net.nextId, ∀ sl c, G'.U.Valid (.node id sl) c ↔ G.U.Valid (.node id sl) c) ∧
      (∀ id < net.nextId, G'.U.eff id = G.U.eff id) ∧
      G'.U.eff (net.nextId + 2) = I_new ∧ G'.U.eff (net.nextId + 3) = I_new ∧
      G'.pol (.node (net.nextId + 3) .p0) = false ∧
      (∀ ep c, G'.U.Valid ep c → G.U.Valid (lnSimEp uid vid net.nextId ep) (lnSimCtx net.nextId Tv' T_new ep c)) ∧
      (∀ c, G'.U.Valid (.node net.nextId .p0) c ↔ G.U.Valid (.node vid .p1) (mapTokCtx em.weight c)) ∧
      (∀ c, G'.U.Valid (.node (net.nextId + 1) .p0) c ↔ G.U.Valid (.node vid .p2) (mapTokCtx em.weight c)) ∧
      (∀ c, G'.U.Valid (.node (net.nextId + 2) .p0) c ↔ G.U.Valid (.node uid .p1) c) ∧
      (∀ c, G'.U.Valid (.node (net.nextId + 3) .p0) c ↔ G.U.Valid (.node uid .p2) c) ∧
      (∀ c, G'.U.Valid (.node (net.nextId + 2) .p1) c ↔ G'.U.Valid (.node net.nextId .p1) c) ∧
      (∀ c, G'.U.Valid (.node (net.nextId + 2) .p2) c ↔ G'.U.Valid (.node (net.nextId + 1) .p1) c) ∧
      (∀ c, G'.U.Valid (.node (net.nextId + 3) .p1) c ↔ G'.U.Valid (.node net.nextId .p2) c) ∧
      (∀ c, G'.U.Valid (.node (net.nextId + 3) .p2) c ↔ G'.U.Valid (.node (net.nextId + 1) .p2) c) ∧
      (∀ c, G'.U.Valid (.sock 0) c ↔ G.U.Valid (.node uid .p1) c) ∧
      (∀ c, G'.U.Valid (.sock 1) c ↔ G.U.Valid (.node uid .p2) c) ∧
      (∀ c, G'.U.Valid (.sock 2) c ↔ G.U.Valid (.node vid .p1) c) ∧
      (∀ c, G'.U.Valid (.sock 3) c ↔ G.U.Valid (.node vid .p2) c) ∧
      (∀ ep, (∀ k, ep ≠ .sock k) → (∀ id sl, ep = .node id sl → id < net.nextId) → ∀ c, G'.U.Valid (detachAux4 uid vid ep) c ↔ G.U.Valid ep c) := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv; have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := (by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2); have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hVGate := G.U.fanLaw v hv (Or.inr hvt); rw [hvid] at hVGate; have hvWF := G.U.effWF v hv (Or.inr hvt); rw [hvid] at hvWF; obtain ⟨hL2, Low, hLowB, hLowSw, hLowR, hL1⟩ := G.U.lamLaw u hu hut; rw [huid] at hL1 hL2; let Tv : FanTok := ⟨v.fanIntv, G.U.eff vid⟩; let Tv' := bwdTok em.weight Tv; let T_new := shiftUpTok Tv'; let I_new := shiftUpIntv (bwdIntv em.weight (G.U.eff vid))
  have hTv_wf : Tv.WF := ⟨v.fanIntv_wf, hvWF⟩; have hTnew_wf : T_new.WF := shiftUpTok_wf (mapTok_wf em.weight.inv hTv_wf); have hTnew_ge1 : TokGeOne T_new := shiftUpTok_geOne Tv'
  let fl0 : PortSlot → TokCtx → Prop := fun sl c => match sl with | .p0 => G.U.Valid (.node vid .p1) (mapTokCtx em.weight c) | .p2 => ∃ c0, G.U.Valid (.node vid .p1) (mapTokCtx em.weight c0) ∧ c = shiftUpTokCtx c0 | .p1 => SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ G.U.Valid (.node vid .p1) (mapTokCtx em.weight c0)
  let fl1 : PortSlot → TokCtx → Prop := fun sl c => match sl with | .p0 => G.U.Valid (.node vid .p2) (mapTokCtx em.weight c) | .p2 => ∃ c0, G.U.Valid (.node vid .p2) (mapTokCtx em.weight c0) ∧ c = shiftUpTokCtx c0 | .p1 => SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ G.U.Valid (.node vid .p2) (mapTokCtx em.weight c0)
  let ffP : PortSlot → TokCtx → Prop := fun sl => match sl with | .p0 => G.U.Valid (.node uid .p1) | .p1 => fl0 .p1 | .p2 => fl1 .p1
  let ffN : PortSlot → TokCtx → Prop := fun sl => match sl with | .p0 => G.U.Valid (.node uid .p2) | .p1 => fl0 .p2 | .p2 => fl1 .p2
  let pL := isPosPort (.posTag .lam); let pP := isPosPort (.posTag .dupPos); let pN := isPosPort (.negTag .dupNeg); let V' := updateEp G.U.Valid uid vid net.nextId fl0 fl1 ffP ffN; let eff' := updateEff G.U.eff net.nextId FanIntv.unit FanIntv.unit I_new I_new; let pol' := updateEp G.pol uid vid net.nextId pL pL pP pN; have hbw := baseWires_tokLaws net G uid vid 4 fl0 fl1 ffP ffN pL pL pP pN; have hold := oldNodes_tokLaws net G uid vid fl0 fl1 ffP ffN FanIntv.unit FanIntv.unit I_new I_new pL pL pP pN
  have hwf_fl : ∀ (ep : PortEndpoint) (sl : PortSlot) (c : TokCtx), (match sl with | .p0 => G.U.Valid ep (mapTokCtx em.weight c) | .p2 => ∃ c0, G.U.Valid ep (mapTokCtx em.weight c0) ∧ c = shiftUpTokCtx c0 | .p1 => SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ G.U.Valid ep (mapTokCtx em.weight c0)) → AllTokWF c := by
    intro ep sl c hc; cases sl with
    | p0 => have h1 := mapTokCtx_allTokWF em.weight.inv (G.U.wfCtx ep _ hc); rwa [mapTokCtx_bwd_fwd] at h1
    | p2 => rcases hc with ⟨c0, hc0, rfl⟩; have h1 := mapTokCtx_allTokWF em.weight.inv (G.U.wfCtx ep _ hc0); rw [mapTokCtx_bwd_fwd] at h1; exact shiftUpTokCtx_allTokWF h1
    | p1 => exact fun p hp => (hc.1 p hp).1
  have hsw_fl : ∀ (ep : PortEndpoint) (sl : PortSlot), DisjTokSwapClosed (fun c => match sl with | .p0 => G.U.Valid ep (mapTokCtx em.weight c) | .p2 => ∃ c0, G.U.Valid ep (mapTokCtx em.weight c0) ∧ c = shiftUpTokCtx c0 | .p1 => SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ G.U.Valid ep (mapTokCtx em.weight c0)) := by
    intro ep sl; cases sl with
    | p0 => exact disjTokSwapClosed_mapTokCtx em.weight (G.U.swapClosed ep) | p2 => exact disjTokSwapClosed_shiftUp_img (disjTokSwapClosed_mapTokCtx em.weight (G.U.swapClosed ep))
    | p1 => have hH := disjTokSwapClosed_shiftUp_img (disjTokSwapClosed_mapTokCtx em.weight (G.U.swapClosed ep)); intro a d t1 t2 b1 b2 hdisj ⟨hsp, hlow, c0, hhi, hc0⟩; rcases disjTokSwapClosed_split_pred hLowSw hH a d t1 t2 b1 b2 hdisj ⟨hsp, hlow, ⟨c0, hc0, hhi⟩⟩ with ⟨hsp', hlow', ⟨c0', hc0', hhi'⟩⟩; exact ⟨hsp', hlow', c0', hhi', hc0'⟩
  have hgp := updateEp_tokProps G uid vid fl0 fl1 ffP ffN (hwf_fl (.node vid .p1)) (hwf_fl (.node vid .p2))
    (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_fl _ .p1 | p2 => exact hwf_fl _ .p1) (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_fl _ .p2 | p2 => exact hwf_fl _ .p2)
    (hsw_fl (.node vid .p1)) (hsw_fl (.node vid .p2)) (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact hsw_fl _ .p1 | p2 => exact hsw_fl _ .p1) (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact hsw_fl _ .p2 | p2 => exact hsw_fl _ .p2)
  have hreal_fl : ∀ (ep : PortEndpoint), (∀ σ, ∃ c, TokConsistentWith σ c ∧ G.U.Valid ep c) → ∀ (sl : PortSlot) (σ : TokOracle), ∃ c, TokConsistentWith σ c ∧ (match sl with | .p0 => G.U.Valid ep (mapTokCtx em.weight c) | .p2 => ∃ c0, G.U.Valid ep (mapTokCtx em.weight c0) ∧ c = shiftUpTokCtx c0 | .p1 => SplitTokWF c ∧ Low (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ G.U.Valid ep (mapTokCtx em.weight c0)) := by
    intro ep hR sl σ; cases sl with
    | p0 => obtain ⟨c1, hc1, hv1⟩ := hR (mapTokOracle em.weight.inv σ); exact ⟨mapTokCtx em.weight.inv c1, (tokConsistentWith_mapTokCtx em.weight.inv σ c1).mp hc1, by rw [mapTokCtx_fwd_bwd]; exact hv1⟩ | p2 => obtain ⟨c1, hc1, hv1⟩ := hR (mapTokOracle em.weight.inv (shiftUpTokOracle σ)); exact ⟨shiftUpTokCtx (mapTokCtx em.weight.inv c1), (tokConsistentWith_shiftUpTokCtx σ _).mp ((tokConsistentWith_mapTokCtx em.weight.inv _ c1).mp hc1), mapTokCtx em.weight.inv c1, by rw [mapTokCtx_fwd_bwd]; exact hv1, rfl⟩
    | p1 =>
      obtain ⟨cl, hcl_con, hcl_low⟩ := hLowR σ; obtain ⟨c1, h1_con, h1_val⟩ := hR (mapTokOracle em.weight.inv (shiftUpTokOracle σ)); let c0 := mapTokCtx em.weight.inv c1; have hc0_val : G.U.Valid ep (mapTokCtx em.weight c0) := by rw [mapTokCtx_fwd_bwd]; exact h1_val
      have hc0_wf : AllTokWF c0 := (by have := mapTokCtx_allTokWF em.weight.inv (G.U.wfCtx ep _ hc0_val); rwa [mapTokCtx_bwd_fwd] at this); have hclB := hLowB cl hcl_low; have hsc_wf := shiftUpTokCtx_allTokWF hc0_wf; have hsc_ge := shiftUpTokCtx_allTokGeOne c0
      refine ⟨cl ++ shiftUpTokCtx c0, tokConsistentWith_append_disjKeys (fun p hp q hq heq => tok_hiLeOne_not_geOne (hclB.2 p hp) (hclB.1 p hp) (heq ▸ hsc_ge q hq)) hcl_con ((tokConsistentWith_shiftUpTokCtx σ c0).mp ((tokConsistentWith_mapTokCtx em.weight.inv _ c1).mp h1_con)), fun p hp => by rcases List.mem_append.mp hp with hl | hr; exact ⟨hclB.2 p hl, Or.inl (hclB.1 p hl)⟩; exact ⟨hsc_wf p hr, Or.inr (hsc_ge p hr)⟩, by rw [lowTokPart_append, lowTokPart_of_allTokHiLeOne hclB.1, lowTokPart_of_allTokGeOne hsc_wf hsc_ge, List.append_nil]; exact hcl_low,
              c0, by rw [highTokPart_append, highTokPart_of_allTokHiLeOne hclB.2 hclB.1, highTokPart_of_allTokGeOne hsc_ge, List.nil_append], hc0_val⟩
  have hFanNewEq : (⟨barrierPt (dupLamFan v.fanWire em.weight) (dupLamCount (FanStep.dupLam em.weight :: v.tower)), (dupLamFan v.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = shiftUpIntv (bwdIntv em.weight v.fanIntv) := by change (⟨barrierPt (dupLamFan v.fanWire em.weight) (v.dl + 1), (dupLamFan v.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = _; exact fanIntv_dupLamFan_eq_shiftUp v.fanWire em.weight v.dl
  have hfN_gate : ∀ c, ffN .p0 c ↔ ∃ b c', PopTokCtx T_new b c c' ∧ (if b then ffN .p2 else ffN .p1) c' := by
    intro c; dsimp only [ffN, fl0, fl1]; rw [hL2 c]; constructor
    · rintro ⟨c0, hc0, rfl⟩; obtain ⟨b, c1', hpopV, hvb⟩ := (hVGate (mapTokCtx em.weight c0)).mp ((hmLaw c0).mp hc0); change PopTokCtx Tv b _ _ at hpopV; rw [show Tv = mapTok em.weight Tv' from (mapTok_bwdTok em.weight Tv).symm] at hpopV; obtain ⟨c1, rfl, hpop0⟩ := popTokCtx_bwdTokCtx em.weight hpopV; exact ⟨b, shiftUpTokCtx c1, popTokCtx_shiftUpTokCtx hpop0, by cases b <;> exact ⟨c1, hvb, rfl⟩⟩
    · rintro ⟨b, c', hpop, hcb⟩; have ⟨c1, hceq, hvb⟩ : ∃ c1, c' = shiftUpTokCtx c1 ∧ G.U.Valid (if b then .node vid .p2 else .node vid .p1) (mapTokCtx em.weight c1) := by cases b <;> rcases hcb with ⟨c1, hv1, rfl⟩ <;> exact ⟨c1, rfl, hv1⟩
      subst hceq; obtain ⟨c0, rfl, hpop0⟩ := popTokCtx_shiftUpTokCtx_back hpop; refine ⟨c0, (hmLaw c0).mpr ((hVGate _).mpr ⟨b, mapTokCtx em.weight c1, ?_, hvb⟩), rfl⟩; have hp := popTokCtx_mapTokCtx em.weight hpop0; rwa [show mapTok em.weight Tv' = Tv from mapTok_bwdTok em.weight Tv] at hp
  have hfP_gate : ∀ c, ffP .p0 c ↔ ∃ b c', PopTokCtx T_new b c c' ∧ (if b then ffP .p2 else ffP .p1) c' := by
    intro c; dsimp only [ffP, fl0, fl1]; rw [hL1 c]; constructor
    · rintro ⟨hsp, hlow, c0, hhi, hc0⟩; obtain ⟨b, c1', hpopV, hvb⟩ := (hVGate (mapTokCtx em.weight c0)).mp ((hmLaw c0).mp hc0); change PopTokCtx Tv b _ _ at hpopV; rw [show Tv = mapTok em.weight Tv' from (mapTok_bwdTok em.weight Tv).symm] at hpopV; obtain ⟨c1, rfl, hpop0⟩ := popTokCtx_bwdTokCtx em.weight hpopV; obtain ⟨c', hpopC, hsp', hlow', hhi'⟩ := popTokCtx_lift_from_highPart hTnew_wf hTnew_ge1 hsp (hhi ▸ popTokCtx_shiftUpTokCtx hpop0); exact ⟨b, c', hpopC, by cases b <;> exact ⟨hsp', by rw [hlow']; exact hlow, c1, hhi', hvb⟩⟩
    · rintro ⟨b, c', hpop, hcb⟩; have ⟨hsp', hlow', c1, hhi', hvb⟩ : SplitTokWF c' ∧ Low (lowTokPart c') ∧ ∃ c1, highTokPart c' = shiftUpTokCtx c1 ∧ G.U.Valid (if b then .node vid .p2 else .node vid .p1) (mapTokCtx em.weight c1) := by cases b <;> exact hcb
      have hsp := (popTokCtx_geOne_split hTnew_wf hTnew_ge1 hpop).2 hsp'; obtain ⟨_, hlowEq, hpopH⟩ := (popTokCtx_geOne_split hTnew_wf hTnew_ge1 hpop).1 hsp; rw [hhi'] at hpopH; obtain ⟨c0, hhi0, hpop0⟩ := popTokCtx_shiftUpTokCtx_back hpopH; refine ⟨hsp, by rw [← hlowEq]; exact hlow', c0, hhi0, (hmLaw c0).mpr ((hVGate _).mpr ⟨b, mapTokCtx em.weight c1, ?_, hvb⟩)⟩; have hp := popTokCtx_mapTokCtx em.weight hpop0; rwa [show mapTok em.weight Tv' = Tv from mapTok_bwdTok em.weight Tv] at hp
  have hfr := fresh4_id_nodup net G.freshWF uid vid (.posTag .lam) (.posTag .lam) (.posTag .dupPos) (.negTag .dupNeg) 0 0 v.origin v.origin PosHomeo.id PosHomeo.id (dupLamFan v.fanWire em.weight) (dupLamFan v.fanWire em.weight) 0 0 v.baseJ v.baseJ [] [] (FanStep.dupLam em.weight :: v.tower) (FanStep.dupLam em.weight :: v.tower)
  have hNoSock : ∀ e ∈ contractSockets4Op (lnWs net uid vid em.weight), ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock (lnWs net uid vid em.weight) (forall_cons8 (fun k hk => ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩) (fun k hk => ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩) (fun k hk => ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩) (fun k hk => ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hbw.noSock)
  have hWireLt := contractSockets4Op_wireLt (lnWs net uid vid em.weight) (net.nextId + 4) (forall_cons8 ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h)⟩ ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩
    ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ hbw.wireLt)
  have hPolW := contractSockets4Op_polWire (lnWs net uid vid em.weight) pol' hNoSock (forall_cons8 ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl), (fun h => False.elim (h 2 rfl))⟩ ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl), (fun h => False.elim (h 3 rfl))⟩ ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl), (fun h => False.elim (h 0 rfl))⟩ ⟨(fun h => False.elim (h 1 rfl)), (fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl)⟩ ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl)⟩ ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl)⟩ hbw.polWire)
  have hEff2 : eff' (net.nextId + 2) = I_new := (by unfold eff' updateEff; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]); have hEff3 : eff' (net.nextId + 3) = I_new := by unfold eff' updateEff; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hRv1 : ∀ τ, ∃ c, TokConsistentWith τ c ∧ G.U.Valid (.node vid .p1) c := fun τ => by rw [← hvid]; exact G.U.realizable v hv .p1 τ
  have hRv2 : ∀ τ, ∃ c, TokConsistentWith τ c ∧ G.U.Valid (.node vid .p2) c := fun τ => by rw [← hvid]; exact G.U.realizable v hv .p2 τ
  have hSimV : ∀ ep c, V' ep c → G.U.Valid (lnSimEp uid vid net.nextId ep) (lnSimCtx net.nextId Tv' T_new ep c) := by
    intro ep c hc; cases ep with
    | root => exact hc
    | sock k => match k with | 0 | 1 | 2 | 3 | _ + 4 => exact hc
    | node id sl =>
      rcases Decidable.em (id = net.nextId) with rfl | h0
      · dsimp only [V'] at hc; rw [updateEp_new0] at hc; dsimp only [lnSimEp, lnSimCtx]; rw [if_pos (Or.inl rfl), if_pos rfl]; cases sl with
        | p0 => have h1 : G.U.Valid (.node vid .p0) ((Tv, false) :: mapTokCtx em.weight c) := (hVGate _).mpr ⟨false, mapTokCtx em.weight c, PopTokCtx.here _, hc⟩
                exact (hmLaw _).mpr (by change G.U.Valid (.node vid .p0) ((mapTok em.weight Tv', false) :: mapTokCtx em.weight c); rw [mapTok_bwdTok]; exact h1)
        | p1 => exact (hfP_gate _).mpr ⟨false, c, PopTokCtx.here c, hc⟩ | p2 => exact (hfN_gate _).mpr ⟨false, c, PopTokCtx.here c, hc⟩
      · rcases Decidable.em (id = net.nextId + 1) with rfl | h1
        · dsimp only [V'] at hc; rw [updateEp_new1] at hc; dsimp only [lnSimEp, lnSimCtx]; rw [if_pos (Or.inr rfl), if_neg h0, if_pos rfl]; cases sl with
          | p0 => have h1' : G.U.Valid (.node vid .p0) ((Tv, true) :: mapTokCtx em.weight c) := (hVGate _).mpr ⟨true, mapTokCtx em.weight c, PopTokCtx.here _, hc⟩
                  exact (hmLaw _).mpr (by change G.U.Valid (.node vid .p0) ((mapTok em.weight Tv', true) :: mapTokCtx em.weight c); rw [mapTok_bwdTok]; exact h1')
          | p1 => exact (hfP_gate _).mpr ⟨true, c, PopTokCtx.here c, hc⟩ | p2 => exact (hfN_gate _).mpr ⟨true, c, PopTokCtx.here c, hc⟩
        · rcases Decidable.em (id = net.nextId + 2) with rfl | h2
          · dsimp only [V'] at hc; rw [updateEp_new2] at hc; dsimp only [lnSimEp, lnSimCtx]; rw [if_neg (by omega), if_pos rfl, if_neg h0, if_neg h1, if_pos rfl]; cases sl with | p0 => exact hc | p1 => exact (hfP_gate _).mpr ⟨false, c, PopTokCtx.here c, hc⟩ | p2 => exact (hfP_gate _).mpr ⟨true, c, PopTokCtx.here c, hc⟩
          · rcases Decidable.em (id = net.nextId + 3) with rfl | h3
            · dsimp only [V'] at hc; rw [updateEp_new3] at hc; dsimp only [lnSimEp, lnSimCtx]; rw [if_neg (by omega), if_neg h2, if_pos rfl, if_neg h0, if_neg h1, if_neg h2, if_pos rfl]; cases sl with | p0 => exact hc | p1 => exact (hfN_gate _).mpr ⟨false, c, PopTokCtx.here c, hc⟩ | p2 => exact (hfN_gate _).mpr ⟨true, c, PopTokCtx.here c, hc⟩
            · dsimp only [V', updateEp, lnSimEp, lnSimCtx] at hc ⊢; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3] at hc; rw [if_neg (by omega), if_neg h2, if_neg h3, if_neg h0, if_neg h1, if_neg h2, if_neg h3]; exact hc
  refine ⟨{
    freshWF := ⟨hfr.1, hfr.2, hNoSock, hWireLt⟩, pol := pol', polRoot := G.polRoot, polNode := forall_cons4 (fun _ => updateEp_new0 ..) (fun _ => updateEp_new1 ..) (fun _ => updateEp_new2 ..) (fun _ => updateEp_new3 ..) hold.polNode, polWire := hPolW
    U := {
      Valid := V', eff := eff', effWF := forall_cons4 (fun ht => by rcases ht with h | h <;> cases h) (fun ht => by rcases ht with h | h <;> cases h) (fun _ => by rw [hEff2]; exact hTnew_wf.2) (fun _ => by rw [hEff3]; exact hTnew_wf.2) hold.effWF, wfCtx := hgp.wfCtx, swapClosed := hgp.swapClosed
      wireLaw := contractSockets4Op_tokWireLaw (lnWs net uid vid em.weight) V' (forall_cons8 (fun c => by dsimp only [V']; rw [updateEp_new0]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new1]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new2, mapTokCtx_id]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new3, mapTokCtx_id]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new0, updateEp_new2, mapTokCtx_id]) (fun c => by dsimp only [V']; rw [updateEp_new1, updateEp_new2, mapTokCtx_id])
        (fun c => by dsimp only [V']; rw [updateEp_new3, updateEp_new0, mapTokCtx_id]) (fun c => by dsimp only [V']; rw [updateEp_new3, updateEp_new1, mapTokCtx_id]) hbw.wireLaw)
      fanLaw := forall_cons4 (fun ht => by rcases ht with h | h <;> cases h) (fun ht => by rcases ht with h | h <;> cases h)
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff2, hFanNewEq]; dsimp only [V']; rw [updateEp_new2]; exact (hfP_gate c).trans (exists_congr fun b => exists_congr fun c' => and_congr Iff.rfl (by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [updateEp_new2]))))
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff3, hFanNewEq]; dsimp only [V']; rw [updateEp_new3]; exact (hfN_gate c).trans (exists_congr fun b => exists_congr fun c' => and_congr Iff.rfl (by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [updateEp_new3])))) hold.fanLaw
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
  }, fun id hlt sl c => by dsimp only [V']; rw [updateEp_old _ _ _ _ _ _ _ _ hlt],
     fun id hlt => updateEff_old G.U.eff net.nextId FanIntv.unit FanIntv.unit I_new I_new hlt,
     hEff2, hEff3, by dsimp only [pol']; rw [updateEp_new3]; rfl, hSimV,
     fun c => by dsimp only [V']; rw [updateEp_new0], fun c => by dsimp only [V']; rw [updateEp_new1],
     fun c => by dsimp only [V']; rw [updateEp_new2], fun c => by dsimp only [V']; rw [updateEp_new3],
     fun c => by dsimp only [V']; rw [updateEp_new2, updateEp_new0], fun c => by dsimp only [V']; rw [updateEp_new2, updateEp_new1],
     fun c => by dsimp only [V']; rw [updateEp_new3, updateEp_new0], fun c => by dsimp only [V']; rw [updateEp_new3, updateEp_new1],
     fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
     fun ep hns hlt c => by dsimp only [V']; rw [updateEp_detachAux4 G.U.Valid uid vid net.nextId fl0 fl1 ffP ffN ep hns hlt]⟩
private theorem nonBeta8_global_LN (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (C : GlobalNBH1NetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v) (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .dupNeg) : GlobalNBH1NetInv (stepOpNet bridgeOf net uid vid).1 := by
  let G := C.all9; obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv; have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := (by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2); have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hvWF := G.U.effWF v hv (Or.inr hvt); rw [hvid] at hvWF; let Tv : FanTok := ⟨v.fanIntv, G.U.eff vid⟩; let Tv' := bwdTok em.weight Tv; let T_new := shiftUpTok Tv'; let I_new := shiftUpIntv (bwdIntv em.weight (G.U.eff vid)); have hTnew_wf : T_new.WF := shiftUpTok_wf (mapTok_wf em.weight.inv ⟨v.fanIntv_wf, hvWF⟩); have hTnew_ge1 : TokGeOne T_new := shiftUpTok_geOne Tv'
  have hFanNewEq : (⟨barrierPt (dupLamFan v.fanWire em.weight) (dupLamCount (FanStep.dupLam em.weight :: v.tower)), (dupLamFan v.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = shiftUpIntv (bwdIntv em.weight v.fanIntv) := by change (⟨barrierPt (dupLamFan v.fanWire em.weight) (v.dl + 1), (dupLamFan v.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = _; exact fanIntv_dupLamFan_eq_shiftUp v.fanWire em.weight v.dl
  have hEqNet : (stepOpNet bridgeOf net uid vid).1 = lnPostNet net uid vid v em.weight := (by unfold stepOpNet stepOpStage1 lnPostNet lnWs; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]); rw [hEqNet]; obtain ⟨G', hVold, hEold, hEff2, hEff3, hPolFN0, hSimValid, hVp0, hVp1, hVp2, hVp3, hV21, hV22, hV31, hV32, hVs0, hVs1, hVs2, hVs3, hVdet⟩ := nonBeta8_LN_cert G uid vid u v em hfu hfv hfm hut hvt; let simEp := lnSimEp uid vid net.nextId; let simCtx := lnSimCtx net.nextId Tv' T_new
  have hSimOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl := fun id hlt sl => by dsimp only [simEp, lnSimEp]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hSimOldCtx : ∀ id < net.nextId, ∀ sl c, simCtx (.node id sl) c = c := fun id hlt sl c => by dsimp only [simCtx, lnSimCtx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hSimSwap : ∀ ep c1 c2, TokSwapEquiv c1 c2 → TokSwapEquiv (simCtx ep c1) (simCtx ep c2) := by
    intro ep c1 c2 hsw; cases ep with | root | sock _ => exact hsw | node id sl =>
      dsimp only [simCtx, lnSimCtx]; split; (cases sl <;> exact tokSwapEquiv_cons _ hsw); split; (cases sl <;> exact tokSwapEquiv_cons _ hsw)
      split; (cases sl; exact hsw; exact tokSwapEquiv_cons _ hsw; exact tokSwapEquiv_cons _ hsw); split; (cases sl; exact hsw; exact tokSwapEquiv_cons _ hsw; exact tokSwapEquiv_cons _ hsw); exact hsw
  have hEp0 : ∀ sl, lnSimEp uid vid net.nextId (.node net.nextId sl) = .node uid sl := fun _ => by dsimp only [lnSimEp]; rw [if_pos (Or.inl rfl)]
  have hEp1 : ∀ sl, lnSimEp uid vid net.nextId (.node (net.nextId + 1) sl) = .node uid sl := fun _ => by dsimp only [lnSimEp]; rw [if_pos (Or.inr rfl)]
  have hEp2 : ∀ sl, lnSimEp uid vid net.nextId (.node (net.nextId + 2) sl) = .node uid .p1 := fun _ => by dsimp only [lnSimEp]; rw [if_neg (by omega), if_pos rfl]
  have hEp3 : ∀ sl, lnSimEp uid vid net.nextId (.node (net.nextId + 3) sl) = .node uid .p2 := fun _ => by dsimp only [lnSimEp]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hCx0 : ∀ sl c, lnSimCtx net.nextId Tv' T_new (.node net.nextId sl) c = match sl with | .p0 => (Tv', false) :: c | _ => (T_new, false) :: c := fun _ _ => by dsimp only [lnSimCtx]; rw [if_pos rfl]
  have hCx1 : ∀ sl c, lnSimCtx net.nextId Tv' T_new (.node (net.nextId + 1) sl) c = match sl with | .p0 => (Tv', true) :: c | _ => (T_new, true) :: c := fun _ _ => by dsimp only [lnSimCtx]; rw [if_neg (by omega), if_pos rfl]
  have hCx2 : ∀ sl c, lnSimCtx net.nextId Tv' T_new (.node (net.nextId + 2) sl) c = match sl with | .p0 => c | .p1 => (T_new, false) :: c | .p2 => (T_new, true) :: c := fun _ _ => by dsimp only [lnSimCtx]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hCx3 : ∀ sl c, lnSimCtx net.nextId Tv' T_new (.node (net.nextId + 3) sl) c = match sl with | .p0 => c | .p1 => (T_new, false) :: c | .p2 => (T_new, true) :: c := fun _ _ => by dsimp only [lnSimCtx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hWireSimGen : ∀ (L : OpNode) (hL : L ∈ net.nodes) (hLt : L.tag = .posTag .lam), L.id ≠ vid → ∀ e ∈ contractSockets4Op (lnWs net uid vid em.weight), WireSim G (.node L.id .p2) G'.U.Valid simEp simCtx e.src e.dst e.weight := by
    intro L hL hLt hLnev; apply contractSockets4Op_wireSim G (.node L.id .p2) G'.U.Valid simEp simCtx (lnWs net uid vid em.weight); apply forall_cons8
    · refine ⟨fun c hc => (hVs2 _).mpr ((hVp0 c).mp hc), fun c hc => ?_⟩; have hvu0 : G.U.Valid (.node uid .p0) ((Tv', false) :: c) := by have h := hSimValid (.node net.nextId .p0) c hc; rwa [hEp0, hCx0] at h
      have hvv0 : G.U.Valid (.node vid .p0) ((Tv, false) :: mapTokCtx em.weight c) := by have h := (hmLaw _).mp hvu0; change G.U.Valid (.node vid .p0) ((mapTok em.weight Tv', false) :: mapTokCtx em.weight c) at h; rwa [mapTok_bwdTok] at h
      have hstep1 : FanStepEdge net G (.node uid .p0) ((Tv', false) :: c) (.node vid .p0) ((Tv, false) :: mapTokCtx em.weight c) em.weight := by have he := FanStepEdge.wire em hem ((Tv', false) :: c) (hmsrc ▸ hvu0); rw [hmsrc, hmdst] at he; change FanStepEdge net G _ _ _ ((mapTok em.weight Tv', false) :: mapTokCtx em.weight c) _ at he; rwa [mapTok_bwdTok] at he
      have hstep2 : FanStepEdge net G (.node vid .p0) ((Tv, false) :: mapTokCtx em.weight c) (.node vid .p1) (mapTokCtx em.weight c) PosHomeo.id := (by dsimp only [Tv]; rw [← hvid]; exact FanStepEdge.dupNeg v hv hvt false (PopTokCtx.here (mapTokCtx em.weight c)) (hvid ▸ hvv0)); refine ⟨PosHomeo.comp em.weight (PosHomeo.comp PosHomeo.id PosHomeo.id), fun _ => rfl, ?_⟩; simp only [simEp, simCtx, hEp0, hCx0]; exact FanPathAvoid.step (fun h => by cases h) hstep1 (FanPathAvoid.step (fun h => by cases h) hstep2 (FanPathAvoid.refl _ _))
    · refine ⟨fun c hc => (hVs3 _).mpr ((hVp1 c).mp hc), fun c hc => ?_⟩; have hvu0 : G.U.Valid (.node uid .p0) ((Tv', true) :: c) := by have h := hSimValid (.node (net.nextId + 1) .p0) c hc; rwa [hEp1, hCx1] at h
      have hvv0 : G.U.Valid (.node vid .p0) ((Tv, true) :: mapTokCtx em.weight c) := by have h := (hmLaw _).mp hvu0; change G.U.Valid (.node vid .p0) ((mapTok em.weight Tv', true) :: mapTokCtx em.weight c) at h; rwa [mapTok_bwdTok] at h
      have hstep1 : FanStepEdge net G (.node uid .p0) ((Tv', true) :: c) (.node vid .p0) ((Tv, true) :: mapTokCtx em.weight c) em.weight := by have he := FanStepEdge.wire em hem ((Tv', true) :: c) (hmsrc ▸ hvu0); rw [hmsrc, hmdst] at he; change FanStepEdge net G _ _ _ ((mapTok em.weight Tv', true) :: mapTokCtx em.weight c) _ at he; rwa [mapTok_bwdTok] at he
      have hstep2 : FanStepEdge net G (.node vid .p0) ((Tv, true) :: mapTokCtx em.weight c) (.node vid .p2) (mapTokCtx em.weight c) PosHomeo.id := (by dsimp only [Tv]; rw [← hvid]; exact FanStepEdge.dupNeg v hv hvt true (PopTokCtx.here (mapTokCtx em.weight c)) (hvid ▸ hvv0)); refine ⟨PosHomeo.comp em.weight (PosHomeo.comp PosHomeo.id PosHomeo.id), fun _ => rfl, ?_⟩; simp only [simEp, simCtx, hEp1, hCx1]; exact FanPathAvoid.step (fun h => by cases h) hstep1 (FanPathAvoid.step (fun h => by cases h) hstep2 (FanPathAvoid.refl _ _))
    { exact ⟨fun c hc => by rw [mapTokCtx_id]; exact (hVs0 c).mpr ((hVp2 c).mp hc), fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [simEp, simCtx, hEp2, hCx2, mapTokCtx_id]; exact FanPathAvoid.refl (.node uid .p1) c⟩⟩ }; { exact ⟨fun c hc => by rw [mapTokCtx_id]; exact (hVp3 c).mpr ((hVs1 c).mp hc), fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [simEp, simCtx, hEp3, hCx3, mapTokCtx_id]; exact FanPathAvoid.refl (.node uid .p2) c⟩⟩ }
    { exact ⟨fun c hc => by rw [mapTokCtx_id]; exact (hV21 c).mpr hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [simEp, simCtx, hEp0, hEp2, hCx0, hCx2, mapTokCtx_id]; exact FanPathAvoid.refl (.node uid .p1) ((T_new, false) :: c)⟩⟩ }; { exact ⟨fun c hc => by rw [mapTokCtx_id]; exact (hV22 c).mpr hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [simEp, simCtx, hEp1, hEp2, hCx1, hCx2, mapTokCtx_id]; exact FanPathAvoid.refl (.node uid .p1) ((T_new, true) :: c)⟩⟩ }
    { exact ⟨fun c hc => by rw [mapTokCtx_id]; exact (hV31 c).mp hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [simEp, simCtx, hEp3, hEp0, hCx3, hCx0, mapTokCtx_id]; exact FanPathAvoid.refl (.node uid .p2) ((T_new, false) :: c)⟩⟩ }; { exact ⟨fun c hc => by rw [mapTokCtx_id]; exact (hV32 c).mp hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [simEp, simCtx, hEp3, hEp1, hCx3, hCx1, mapTokCtx_id]; exact FanPathAvoid.refl (.node uid .p2) ((T_new, true) :: c)⟩⟩ }
    · exact baseWires_wireSim G uid vid hL hLt G'.U.Valid simEp simCtx (fun ep hns hlt => ⟨simEp_detachAux4_std uid vid net.nextId simEp rfl rfl rfl rfl rfl hSimOldEp ep hns hlt, simCtx_detachAux4_std uid vid net.nextId simCtx (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hSimOldCtx ep hns hlt, hVdet ep hns hlt⟩)
  have hStepSim : ∀ (L : OpNode) (hL : L ∈ net.nodes) (hLt : L.tag = .posTag .lam), L.id ≠ vid → ∀ ep1 c1 ep2 c2 w, simEp ep1 ≠ .node L.id .p2 → FanStepEdge (lnPostNet net uid vid v em.weight) G' ep1 c1 ep2 c2 w → ∃ W, PointwiseEq W w ∧ FanPathAvoid net G (.node L.id .p2) (simEp ep1) (simCtx ep1 c1) (simEp ep2) (simCtx ep2 c2) W := by
    intro L hL hLt hLnev ep1 c1 ep2 c2 w hneL hs; cases hs with
    | wire e he _ hval => exact (hWireSimGen L hL hLt hLnev e he).2 c1 hval | swap _ hval hsw => exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step hneL (FanStepEdge.swap (simEp ep1) (hSimValid ep1 _ hval) (hSimSwap ep1 _ _ hsw)) (FanPathAvoid.refl _ _)⟩
    | app0 nd hnd ht _ hval => rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht; cases ht; exact sim_old_app0 hSimOldEp hSimOldCtx h4 ht ((hVold nd.id (G.freshWF.idLt nd (List.mem_filter.mp h4).1) .p0 c1).mp hval)
    | app1 nd hnd ht _ hval => rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht; cases ht; exact sim_old_app1 hSimOldEp hSimOldCtx h4 ht ((hVold nd.id (G.freshWF.idLt nd (List.mem_filter.mp h4).1) .p1 c1).mp hval)
    | lamOut nd hnd ht _ hval =>
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
      · have hvu0 : G.U.Valid (.node u.id .p0) ((Tv', false) :: c2) := (by rw [huid]; have h := hSimValid (.node net.nextId .p0) c2 hval; rwa [hEp0, hCx0] at h); have hneU2 : PortEndpoint.node u.id .p2 ≠ .node L.id .p2 := by rw [huid]; dsimp only [simEp] at hneL; rwa [hEp0] at hneL
        refine ⟨PosHomeo.comp genX PosHomeo.id, fun _ => rfl, ?_⟩; simp only [simEp, simCtx, hEp0, hCx0]; rw [← huid]; exact FanPathAvoid.step hneU2 (FanStepEdge.lamOut u hu hut ((Tv', false) :: c2) hvu0) (FanPathAvoid.refl _ _)
      · have hvu0 : G.U.Valid (.node u.id .p0) ((Tv', true) :: c2) := (by rw [huid]; have h := hSimValid (.node (net.nextId + 1) .p0) c2 hval; rwa [hEp1, hCx1] at h); have hneU2 : PortEndpoint.node u.id .p2 ≠ .node L.id .p2 := by rw [huid]; dsimp only [simEp] at hneL; rwa [hEp1] at hneL
        refine ⟨PosHomeo.comp genX PosHomeo.id, fun _ => rfl, ?_⟩; simp only [simEp, simCtx, hEp1, hCx1]; rw [← huid]; exact FanPathAvoid.step hneU2 (FanStepEdge.lamOut u hu hut ((Tv', true) :: c2) hvu0) (FanPathAvoid.refl _ _)
      · cases ht
      · cases ht
      · exact sim_old_lamOut hSimOldEp hSimOldCtx h4 ht hneL ((hVold nd.id (G.freshWF.idLt nd (List.mem_filter.mp h4).1) .p0 c2).mp hval)
    | dupPos nd hnd ht b hpop hval =>
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht
      · have htok : (⟨OpNode.fanIntv ⟨net.nextId + 2, .posTag .dupPos, v.origin, dupLamFan v.fanWire em.weight, v.baseJ, FanStep.dupLam em.weight :: v.tower⟩, G'.U.eff (net.nextId + 2)⟩ : FanTok) = T_new := (by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff2, hFanNewEq]; rfl); have hsw := tokSwapEquiv_symm (tokSwapEquiv_of_popTokCtx (htok ▸ hpop))
        cases b
        · have hvS := hSimValid (.node (net.nextId + 2) .p1) _ hval; rw [hEp2, hCx2] at hvS; dsimp only at hvS; refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [simEp, simCtx, Bool.false_eq_true, ↓reduceIte, hEp2, hCx2]; exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.swap (.node uid .p1) hvS hsw) (FanPathAvoid.refl _ _)
        · have hvS := hSimValid (.node (net.nextId + 2) .p2) _ hval; rw [hEp2, hCx2] at hvS; dsimp only at hvS; refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [simEp, simCtx, ↓reduceIte, hEp2, hCx2]; exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.swap (.node uid .p1) hvS hsw) (FanPathAvoid.refl _ _)
      · cases ht
      · have hlt := G.freshWF.idLt nd (List.mem_filter.mp h4).1; rw [hEold nd.id hlt] at hpop; exact sim_old_dupPos hSimOldEp hSimOldCtx h4 ht b hneL hpop (by cases b <;> exact (hVold nd.id hlt _ c1).mp hval)
    | dupNeg nd hnd ht b hpop hval =>
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht
      · have htok : (⟨OpNode.fanIntv ⟨net.nextId + 3, .negTag .dupNeg, v.origin, dupLamFan v.fanWire em.weight, v.baseJ, FanStep.dupLam em.weight :: v.tower⟩, G'.U.eff (net.nextId + 3)⟩ : FanTok) = T_new := (by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff3, hFanNewEq]; rfl); have hsw := tokSwapEquiv_of_popTokCtx (htok ▸ hpop); have hvS := hSimValid (.node (net.nextId + 3) .p0) _ hval; rw [hEp3, hCx3] at hvS; dsimp only at hvS
        have hneU2 : PortEndpoint.node uid .p2 ≠ .node L.id .p2 := (by dsimp only [simEp] at hneL; rwa [hEp3] at hneL); cases b
        { refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [simEp, simCtx, Bool.false_eq_true, ↓reduceIte, hEp3, hCx3]; exact FanPathAvoid.step hneU2 (FanStepEdge.swap (.node uid .p2) hvS hsw) (FanPathAvoid.refl _ _) }; { refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [simEp, simCtx, ↓reduceIte, hEp3, hCx3]; exact FanPathAvoid.step hneU2 (FanStepEdge.swap (.node uid .p2) hvS hsw) (FanPathAvoid.refl _ _) }
      · have hlt := G.freshWF.idLt nd (List.mem_filter.mp h4).1; rw [hEold nd.id hlt] at hpop; exact sim_old_dupNeg hSimOldEp hSimOldCtx h4 ht b hpop ((hVold nd.id hlt .p0 c1).mp hval)
  have hOldAll := nbH1_old_lam_of_sim C G' uid vid simEp simCtx hSimOldEp hSimOldCtx (fun id hlt sl c hc => (hVold id hlt sl c).mp hc)
    (fun nd hnd hndt => by
      rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
      { exact ⟨u, hu, hut, by dsimp only [simEp]; rw [hEp0, huid], fun h => by dsimp only at h; omega, fun _ => huid⟩ }; { exact ⟨u, hu, hut, by dsimp only [simEp]; rw [hEp1, huid], fun h => by dsimp only at h; omega, fun _ => huid⟩ }
      · cases hndt
      · cases hndt
      · have hnd0 := (List.mem_filter.mp h4).1; exact ⟨nd, hnd0, hndt, hSimOldEp nd.id (G.freshWF.idLt nd hnd0) .p2, fun _ => rfl, fun h => False.elim (Nat.not_le_of_gt (G.freshWF.idLt nd hnd0) h)⟩)
    (fun L hLr hLt ep1 c1 ep2 c2 w hne hs => by
      have hL := (List.mem_filter.mp hLr).1; have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      have hsimNe : simEp ep1 ≠ .node L.id .p2 := by intro heq; cases ep1 with | root => cases heq | sock k => exact sock4_ne_node hLne simEp rfl rfl rfl rfl (fun k hk => by rcases k with _ | _ | _ | _ | k; omega; omega; omega; omega; rfl) k heq | node id sl => dsimp only [simEp, lnSimEp] at heq; split at heq; (injection heq with hi _; exact hLne.1 hi.symm); split at heq; cases heq; split at heq; (injection heq with hi _; exact hLne.1 hi.symm); exact hne heq
      exact hStepSim L hL hLt hLne.2 ep1 c1 ep2 c2 w hsimNe hs)
  have hLNWire := ln_wireSpec_holds G.freshWF uid vid em.weight (huid ▸ G.freshWF.idLt u hu)
  let hitP : PortEndpoint → Bool
    | .root => false | .sock _ => true | .node id sl => (id == net.nextId + 3) || (id == net.nextId && sl == .p2) || (id == net.nextId + 1 && sl == .p2) || (id == uid && sl == .p2)
  have hHitSim : ∀ ep, hitP ep = false → simEp ep ≠ .node u.id .p2 := by
    intro ep hF heq; rw [huid] at heq; cases ep with
    | root => cases heq | sock _ => cases hF
    | node id sl =>
      dsimp only [simEp, lnSimEp] at heq; dsimp only [hitP] at hF; rcases Decidable.em (id = net.nextId) with rfl | h0
      · rw [if_pos (Or.inl rfl)] at heq; cases sl; cases heq; cases heq; rw [natBeq_refl net.nextId] at hF; simp only [show (PortSlot.p2 == PortSlot.p2) = true from rfl, Bool.true_and, Bool.or_true, Bool.true_or] at hF; cases hF
      · rcases Decidable.em (id = net.nextId + 1) with rfl | h1
        · rw [if_pos (Or.inr rfl)] at heq; cases sl; cases heq; cases heq; rw [natBeq_refl (net.nextId + 1)] at hF; simp only [show (PortSlot.p2 == PortSlot.p2) = true from rfl, Bool.true_and, Bool.or_true, Bool.true_or] at hF; cases hF
        · rcases Decidable.em (id = net.nextId + 2) with rfl | h2
          · rw [if_neg (by omega), if_pos rfl] at heq; cases heq
          · rcases Decidable.em (id = net.nextId + 3) with rfl | h3
            · rw [natBeq_refl (net.nextId + 3)] at hF; simp only [Bool.true_or] at hF; cases hF
            · rw [if_neg (by omega), if_neg h2, if_neg h3] at heq; injection heq with hi hsl; subst hi; subst hsl
              rw [natBeq_refl id] at hF; simp only [show (PortSlot.p2 == PortSlot.p2) = true from rfl, Bool.true_and, Bool.or_true] at hF; cases hF
  have hEntryFN0 : ∀ ep1 c1 ep2 c2 w, hitP ep1 = false → hitP ep2 = true → FanStepEdge (lnPostNet net uid vid v em.weight) G' ep1 c1 ep2 c2 w → ep2 = .node (net.nextId + 3) .p0 := by
    have hhitCases : ∀ (id : Nat) (sl : PortSlot), hitP (.node id sl) = true → id = net.nextId + 3 ∨ (id = net.nextId ∧ sl = .p2) ∨ (id = net.nextId + 1 ∧ sl = .p2) ∨ (id = uid ∧ sl = .p2) := by
      intro id sl h; dsimp only [hitP] at h; rcases Bool.or_eq_true_iff.mp h with h1 | h4
      · rcases Bool.or_eq_true_iff.mp h1 with h2 | h3
        · rcases Bool.or_eq_true_iff.mp h2 with h0 | h0
          · exact Or.inl (natBeq_eq h0)
          · rcases Bool.and_eq_true_iff.mp h0 with ⟨ha, hb⟩; exact Or.inr (Or.inl ⟨natBeq_eq ha, beq_iff_eq.mp hb⟩)
        · rcases Bool.and_eq_true_iff.mp h3 with ⟨ha, hb⟩; exact Or.inr (Or.inr (Or.inl ⟨natBeq_eq ha, beq_iff_eq.mp hb⟩))
      · rcases Bool.and_eq_true_iff.mp h4 with ⟨ha, hb⟩; exact Or.inr (Or.inr (Or.inr ⟨natBeq_eq ha, beq_iff_eq.mp hb⟩))
    have hnotHitOld : ∀ (id : Nat) (sl : PortSlot), id < net.nextId → id ≠ uid → hitP (.node id sl) = true → False := by intro id sl hlt hne h2; rcases hhitCases id sl h2 with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | omega | exact hne h
    have hnotHitP0 : ∀ (id : Nat), id ≠ net.nextId + 3 → hitP (.node id .p0) = true → False := by intro id hne h2; rcases hhitCases id .p0 h2 with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | exact hne h | cases h
    intro ep1 c1 ep2 c2 w h1 h2 hs; cases hs with
    | wire e he _ _ =>
      have hw := hLNWire e he; have hns := G'.freshWF.noSock e he; cases hd : e.dst with
      | root => rw [hd] at h2; cases h2 | sock k => exact False.elim ((hns k).2 hd)
      | node id sl =>
        rw [hd] at h2; rcases hhitCases id sl h2 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases sl with | p0 => rfl | p1 => exact False.elim (hw.2.2.1 hd) | p2 => exact False.elim (hw.2.2.2.1 hd)
        { have hs' := hw.2.2.2.2.2.1 hd; rw [hs'] at h1; dsimp only [hitP] at h1; rw [natBeq_refl (net.nextId + 3)] at h1; simp only [Bool.true_or] at h1; cases h1 }; { have hs' := hw.2.2.2.2.2.2.1 hd; rw [hs'] at h1; dsimp only [hitP] at h1; rw [natBeq_refl (net.nextId + 3)] at h1; simp only [Bool.true_or] at h1; cases h1 }; { exact False.elim (hw.2.2.2.2.1 hd) }
    | swap _ _ _ => rw [h1] at h2; cases h2
    | app0 nd hnd ht _ _ => rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht; cases ht; have hnd0 := (List.mem_filter.mp h4).1; have hf := Bool.and_eq_true_iff.mp (List.mem_filter.mp h4).2; exact False.elim (hnotHitOld nd.id .p2 (G.freshWF.idLt nd hnd0) (fun h => by rw [h] at hf; simp only [bne, natBeq_refl, Bool.not_true] at hf; cases hf.1) h2)
    | app1 nd hnd ht _ _ => rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht; cases ht; have hnd0 := (List.mem_filter.mp h4).1; have hf := Bool.and_eq_true_iff.mp (List.mem_filter.mp h4).2; exact False.elim (hnotHitOld nd.id .p2 (G.freshWF.idLt nd hnd0) (fun h => by rw [h] at hf; simp only [bne, natBeq_refl, Bool.not_true] at hf; cases hf.1) h2)
    | lamOut nd hnd ht _ _ => rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; exact False.elim (hnotHitP0 net.nextId (by omega) h2); exact False.elim (hnotHitP0 (net.nextId + 1) (by omega) h2); cases ht; cases ht; exact False.elim (hnotHitP0 nd.id (by have := G.freshWF.idLt nd (List.mem_filter.mp h4).1; omega) h2)
    | dupPos nd hnd ht _ _ _ => rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; exact False.elim (hnotHitP0 (net.nextId + 2) (by omega) h2); cases ht; exact False.elim (hnotHitP0 nd.id (by have := G.freshWF.idLt nd (List.mem_filter.mp h4).1; omega) h2)
    | dupNeg nd hnd ht b _ _ => rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht; (dsimp only [hitP] at h1; rw [natBeq_refl (net.nextId + 3)] at h1; simp only [Bool.true_or] at h1; cases h1); have hnd0 := (List.mem_filter.mp h4).1; have hf := Bool.and_eq_true_iff.mp (List.mem_filter.mp h4).2; cases b <;> exact False.elim (hnotHitOld nd.id _ (G.freshWF.idLt nd hnd0) (fun h => by rw [h] at hf; simp only [bne, natBeq_refl, Bool.not_true] at hf; cases hf.1) h2)
  have hAfterFN12 : ∀ (b0 : Bool) (cBase : TokCtx) {cOut ep c2 W2}, TokSwapEquiv cOut cBase → FanPathAvoid (lnPostNet net uid vid v em.weight) G' (if b0 then .node (net.nextId + 1) .p2 else .node net.nextId .p2) (if b0 then .node (net.nextId + 3) .p2 else .node (net.nextId + 3) .p1) cOut ep c2 W2 → PointwiseEq W2 PosHomeo.id ∧ (ep = (if b0 then .node (net.nextId + 3) .p2 else .node (net.nextId + 3) .p1) ∨ (ep = (if b0 then .node (net.nextId + 1) .p2 else .node net.nextId .p2) ∧ TokSwapEquiv c2 cBase)) := by
    intro b0 cBase cOut ep c2 W2 hsw hp; generalize hst : (if b0 then PortEndpoint.node (net.nextId + 3) .p2 else .node (net.nextId + 3) .p1) = stEp at hp
    revert hsw; induction hp with
    | refl ep' c' => intro _; subst hst; exact ⟨fun _ => rfl, Or.inl rfl⟩
    | @step a b e ca cb ce w W hne hs hpRest ih =>
      intro hsw; cases hs with
      | swap _ _ hswS => obtain ⟨hW, hcase⟩ := ih hst (tokSwapEquiv_trans (tokSwapEquiv_symm hswS) hsw); exact ⟨fun t => hW t, hcase⟩
      | wire ew hew _ _ =>
        have hw := hLNWire ew hew; have hdst : ew.dst = (if b0 then .node (net.nextId + 1) .p2 else .node net.nextId .p2) ∧ ew.weight = PosHomeo.id := by cases b0; exact hw.1 hst.symm; exact hw.2.1 hst.symm
        rcases hdst with ⟨hdstEq, hwEq⟩; cases hpRest with | refl _ _ => rw [hwEq, mapTokCtx_id]; exact ⟨fun _ => rfl, Or.inr ⟨hdstEq, hsw⟩⟩ | step hneStop _ _ => exact False.elim (hneStop hdstEq)
      | app0 nd hnd ht _ _ => exfalso; cases b0 <;> (injection hst with _ hsl; cases hsl) | app1 nd hnd ht _ _ => exfalso; cases b0; (injection hst with hi _; rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht; cases ht; have := G.freshWF.idLt nd (List.mem_filter.mp h4).1; omega); (injection hst with _ hsl; cases hsl)
      | lamOut nd hnd ht _ _ => exfalso; cases b0; (injection hst with _ hsl; cases hsl); (injection hst with hi _; rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; (dsimp only at hi; omega); (dsimp only at hi; omega); cases ht; cases ht; have := G.freshWF.idLt nd (List.mem_filter.mp h4).1; omega)
      | dupPos nd hnd ht bp _ _ => exfalso; cases b0 <;> cases bp <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hst; injection hst with hi hsl; first | (cases hsl; done) | (rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; (dsimp only at hi; omega); cases ht; have := G.freshWF.idLt nd (List.mem_filter.mp h4).1; omega)) | dupNeg nd hnd ht _ _ _ => exfalso; cases b0 <;> (injection hst with _ hsl; cases hsl)
  have hAfterFN0 : ∀ (b0 : Bool) (cBase : TokCtx) {cFN ep c2 W2}, TokSwapEquiv cFN ((T_new, b0) :: cBase) → FanPathAvoid (lnPostNet net uid vid v em.weight) G' (if b0 then .node (net.nextId + 1) .p2 else .node net.nextId .p2) (.node (net.nextId + 3) .p0) cFN ep c2 W2 → PointwiseEq W2 PosHomeo.id ∧ (ep = .node (net.nextId + 3) .p0 ∨ ep = (if b0 then .node (net.nextId + 3) .p2 else .node (net.nextId + 3) .p1) ∨ (ep = (if b0 then .node (net.nextId + 1) .p2 else .node net.nextId .p2) ∧ TokSwapEquiv c2 cBase)) := by
    intro b0 cBase cFN ep c2 W2 hsw hp; generalize hst : PortEndpoint.node (net.nextId + 3) .p0 = stEp at hp
    revert hsw; induction hp with
    | refl _ _ => intro _; subst hst; exact ⟨fun _ => rfl, Or.inl rfl⟩
    | @step a b e ca cb ce w W hne hs hpRest ih =>
      intro hsw; cases hs with
      | swap _ _ hswS => obtain ⟨hW, hcase⟩ := ih hst (tokSwapEquiv_trans (tokSwapEquiv_symm hswS) hsw); exact ⟨fun t => hW t, hcase⟩ | wire ew hew _ _ => exfalso; have hp1 := (G'.polWire ew hew).1; rw [← hst, hPolFN0] at hp1; cases hp1
      | app0 nd hnd ht _ _ => exfalso; injection hst with hi _; rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht; cases ht; have := G.freshWF.idLt nd (List.mem_filter.mp h4).1; omega
      | app1 nd hnd ht _ _ => exfalso; injection hst with _ hsl; cases hsl
      | lamOut nd hnd ht _ _ => exfalso; injection hst with _ hsl; cases hsl
      | dupPos nd hnd ht bp _ _ => exfalso; cases bp <;> (injection hst with _ hsl; cases hsl)
      | dupNeg nd hnd ht bPop hpop _ =>
        injection hst with hi _; rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht
        · have htok : (⟨OpNode.fanIntv ⟨net.nextId + 3, .negTag .dupNeg, v.origin, dupLamFan v.fanWire em.weight, v.baseJ, FanStep.dupLam em.weight :: v.tower⟩, G'.U.eff (net.nextId + 3)⟩ : FanTok) = T_new := (by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff3, hFanNewEq]; rfl); obtain ⟨cBase', hpopBase, hswOut⟩ := tokSwapEquiv_popTokCtx hsw (htok ▸ hpop); obtain ⟨hbEq, hEqOut⟩ := popTokCtx_unique hTnew_wf (PopTokCtx.here cBase) hpopBase; subst hbEq; subst hEqOut
          obtain ⟨hW, hcase⟩ := hAfterFN12 b0 cBase hswOut hpRest; exact ⟨fun t => hW t, hcase.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))⟩
        · exfalso; have := G.freshWF.idLt nd (List.mem_filter.mp h4).1; omega
  have hNewLam : ∀ (b0 : Bool), let lid := if b0 then net.nextId + 1 else net.nextId
      (∀ c1 ep c2 W, G'.U.Valid (.node lid .p1) c1 → FanPathAvoid (lnPostNet net uid vid v em.weight) G' (.node lid .p2) (.node lid .p1) c1 ep c2 W → PosRat.one ≤ W.fwd PosRat.one) ∧
      (∀ u' ∈ (lnPostNet net uid vid v em.weight).nodes, u'.tag = .posTag .lam → u'.id ≠ lid → ∀ c1 c2 W, G'.U.Valid (.node lid .p1) c1 → FanPathAvoid (lnPostNet net uid vid v em.weight) G' (.node lid .p2) (.node lid .p1) c1 (.node u'.id .p2) c2 W → PosRat.two ≤ W.fwd PosRat.one) ∧
      (∀ c1 c2 W, G'.U.Valid (.node lid .p1) c1 → FanPathAvoid (lnPostNet net uid vid v em.weight) G' (.node lid .p2) (.node lid .p1) c1 (.node lid .p2) c2 W → H1Ok W ∧ TokSwapEquiv c2 (highTokPart c1)) := by
    intro b0; dsimp only; have hvU1 : ∀ c1, G'.U.Valid (.node (if b0 then net.nextId + 1 else net.nextId) .p1) c1 → G.U.Valid (.node u.id .p1) ((T_new, b0) :: c1) := fun c1 hc1 => by rw [huid]; cases b0; { have h := hSimValid (.node net.nextId .p1) c1 hc1; rwa [hEp0, hCx0] at h }; { have h := hSimValid (.node (net.nextId + 1) .p1) c1 hc1; rwa [hEp1, hCx1] at h }
    have hsimStart : simEp (.node (if b0 then net.nextId + 1 else net.nextId) .p1) = .node u.id .p1 ∧ ∀ c1, simCtx (.node (if b0 then net.nextId + 1 else net.nextId) .p1) c1 = (T_new, b0) :: c1 := by
      cases b0; exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte, simEp, hEp0, huid], fun c1 => by simp only [Bool.false_eq_true, ↓reduceIte, simCtx, hCx0]⟩; exact ⟨by simp only [↓reduceIte, simEp, hEp1, huid], fun c1 => by simp only [↓reduceIte, simCtx, hCx1]⟩
    have hhitStart : hitP (.node (if b0 then net.nextId + 1 else net.nextId) .p1) = false := by
      cases b0 <;> (dsimp only [hitP]; simp only [Bool.false_eq_true, ↓reduceIte, show (PortSlot.p1 == PortSlot.p2) = false from rfl, Bool.and_false, Bool.or_false]; exact decide_eq_false (by omega))
    have huNev : u.id ≠ vid := fun heq => by rw [huid] at heq; subst heq; rw [hfu] at hfv; injection hfv with huv; subst huv; rw [hut] at hvt; cases hvt
    have hPullP : ∀ {ep c1 c2 W}, FanPathAvoidP (lnPostNet net uid vid v em.weight) G' hitP (.node (if b0 then net.nextId + 1 else net.nextId) .p1) c1 ep c2 W → ∃ W0, PointwiseEq W0 W ∧ FanPathAvoid net G (.node u.id .p2) (.node u.id .p1) ((T_new, b0) :: c1) (simEp ep) (simCtx ep c2) W0 := by intro ep c1 c2 W hpP; obtain ⟨W0, heq, hp0⟩ := fanPathAvoidP_simulate simEp simCtx (fun ep1 c1' ep2 c2' w hF hs => hStepSim u hu hut huNev ep1 c1' ep2 c2' w (hHitSim ep1 hF) hs) hpP; rw [hsimStart.1, hsimStart.2] at hp0; exact ⟨W0, heq, hp0⟩
    have hHitCore : ∀ {c1 ep c2 W}, G'.U.Valid (.node (if b0 then net.nextId + 1 else net.nextId) .p1) c1 → (∃ epM cM W1 W2, PointwiseEq W (PosHomeo.comp W1 W2) ∧ hitP epM = true ∧ FanPathAvoidP (lnPostNet net uid vid v em.weight) G' hitP (.node (if b0 then net.nextId + 1 else net.nextId) .p1) c1 epM cM W1 ∧ FanPathAvoid (lnPostNet net uid vid v em.weight) G' (.node (if b0 then net.nextId + 1 else net.nextId) .p2) epM cM ep c2 W2) → H1Ok W ∧ (ep = .node (net.nextId + 3) .p0 ∨ ep = (if b0 then .node (net.nextId + 3) .p2 else .node (net.nextId + 3) .p1) ∨
          (ep = (if b0 then .node (net.nextId + 1) .p2 else .node net.nextId .p2) ∧ TokSwapEquiv c2 (highTokPart c1))) := by
      rintro c1 ep c2 W hv1 ⟨epM, cM, W1, W2, hWeq, hM, hp1, hp2⟩; obtain ⟨epPrev, cPrev, wPrev, hPF, hsPrev⟩ := fanPathAvoidP_first_hit_edge hp1 hhitStart hM; have hepM : epM = .node (net.nextId + 3) .p0 := hEntryFN0 epPrev cPrev epM cM wPrev hPF hM hsPrev; subst hepM; obtain ⟨W1', heq1, hp1'⟩ := hPullP hp1; simp only [simEp, simCtx, hEp3, hCx3] at hp1'; rw [← huid] at hp1'; obtain ⟨hok1, hsw1⟩ := C.nbH1.lamLoop u hu hut ((T_new, b0) :: c1) cM W1' (hvU1 c1 hv1) hp1'
      rw [show highTokPart ((T_new, b0) :: c1) = (T_new, b0) :: highTokPart c1 by simp only [highTokPart, List.filter, (isTokGeOneBool_iff T_new).mpr hTnew_ge1]] at hsw1; have hp2' : FanPathAvoid (lnPostNet net uid vid v em.weight) G' (if b0 then .node (net.nextId + 1) .p2 else .node net.nextId .p2) (.node (net.nextId + 3) .p0) cM ep c2 W2 := by cases b0 <;> exact hp2
      obtain ⟨hW2, hcase⟩ := hAfterFN0 b0 (highTokPart c1) hsw1 hp2'; exact ⟨h1Ok_of_pointwiseEq (fun t => by rw [hWeq t]; change W1'.fwd t = W2.fwd (W1.fwd t); rw [heq1 t, hW2 _]; rfl) hok1, hcase⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c1 ep c2 W hv1 hp; rcases fanPathAvoid_split_hit hitP hp with ⟨hpP, _⟩ | hHit
      { obtain ⟨W0, heq, hp0⟩ := hPullP hpP; rw [← heq PosRat.one]; exact C.nbH1.geOne u hu hut _ _ _ W0 (hvU1 c1 hv1) hp0 }; { have hok := (hHitCore hv1 hHit).1; rw [hok.1 PosRat.one (PosRat.le_refl _)]; exact PosRat.le_refl _ }
    · intro u' hu' hu't hune c1 c2 W hv1 hp; rcases fanPathAvoid_split_hit hitP hp with ⟨hpP, h2F⟩ | hHit
      · rcases mem_cons4 hu' with rfl | rfl | rfl | rfl | h4
        { dsimp only [hitP] at h2F; rw [natBeq_refl net.nextId] at h2F; simp only [show (PortSlot.p2 == PortSlot.p2) = true from rfl, Bool.true_and, Bool.or_true, Bool.true_or] at h2F; cases h2F }; { dsimp only [hitP] at h2F; rw [natBeq_refl (net.nextId + 1)] at h2F; simp only [show (PortSlot.p2 == PortSlot.p2) = true from rfl, Bool.true_and, Bool.or_true, Bool.true_or] at h2F; cases h2F }
        · cases hu't
        · cases hu't
        · have hu0 := (List.mem_filter.mp h4).1; have hlt := G.freshWF.idLt u' hu0; have hf := Bool.and_eq_true_iff.mp (List.mem_filter.mp h4).2; obtain ⟨W0, heq, hp0⟩ := hPullP hpP; rw [hSimOldEp u'.id hlt .p2] at hp0; rw [← heq PosRat.one]; exact C.nbH1.innerTwo u hu hut u' hu0 hu't (by rw [huid]; exact fun h => by rw [h] at hf; simp only [bne, natBeq_refl, Bool.not_true] at hf; cases hf.1) _ _ W0 (hvU1 c1 hv1) hp0
      · exfalso; rcases (hHitCore hv1 hHit).2 with h0 | h1 | ⟨h2, _⟩
        · injection h0 with _ hsl; cases hsl
        · cases b0 <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h1; injection h1 with hid _; rcases mem_cons4 hu' with rfl | rfl | rfl | rfl | h4; (dsimp only at hid; omega); (dsimp only at hid; omega); cases hu't; cases hu't; have := G.freshWF.idLt u' (List.mem_filter.mp h4).1; omega)
        · cases b0 <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h2 hune; injection h2 with hid _; exact hune hid)
    · intro c1 c2 W hv1 hp; rcases fanPathAvoid_split_hit hitP hp with ⟨_, h2F⟩ | hHit
      · exfalso; cases b0 <;> (dsimp only [hitP] at h2F; simp only [Bool.false_eq_true, ↓reduceIte] at h2F; rw [natBeq_refl] at h2F; simp only [show (PortSlot.p2 == PortSlot.p2) = true from rfl, Bool.true_and, Bool.or_true, Bool.true_or] at h2F; cases h2F)
      · obtain ⟨hok, hcase⟩ := hHitCore hv1 hHit; rcases hcase with h0 | h1 | ⟨_, hsw⟩
        · exfalso; injection h0 with _ hsl; cases hsl
        { exfalso; cases b0 <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h1; injection h1 with hid _; omega) }; { exact ⟨hok, hsw⟩ }
  exact ⟨⟨G', {
    geOne := fun L hL hLt => by rcases mem_cons4 hL with rfl | rfl | rfl | rfl | h4; exact (hNewLam false).1; exact (hNewLam true).1; cases hLt; cases hLt; exact (hOldAll L h4 hLt).1
    innerTwo := fun L hL hLt => by rcases mem_cons4 hL with rfl | rfl | rfl | rfl | h4; exact (hNewLam false).2.1; exact (hNewLam true).2.1; cases hLt; cases hLt; exact (hOldAll L h4 hLt).2.1
    lamLoop := fun L hL hLt => by rcases mem_cons4 hL with rfl | rfl | rfl | rfl | h4; exact (hNewLam false).2.2; exact (hNewLam true).2.2; cases hLt; cases hLt; exact (hOldAll L h4 hLt).2.2
  }⟩⟩
private theorem nonBeta8_global_PA (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (C : GlobalNBH1NetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v) (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em) (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .app) : GlobalNBH1NetInv (stepOpNet bridgeOf net uid vid).1 := by
  let G := C.all9; obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv; have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := (by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2); have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hUGate := G.U.fanLaw u hu (Or.inl hut); rw [huid] at hUGate; have hALaw := G.U.appLaw v hv hvt; rw [hvid] at hALaw; have huWF := G.U.effWF u hu (Or.inl hut); rw [huid] at huWF; let I_new := mapIntv em.weight (G.U.eff uid); let Tu : FanTok := ⟨u.fanIntv, G.U.eff uid⟩; let T_new := mapTok em.weight Tu; let fa0 : PortSlot → TokCtx → Prop := fun _ c => G.U.Valid (.node uid .p1) (mapTokCtx em.weight.inv c); let fa1 : PortSlot → TokCtx → Prop := fun _ c => G.U.Valid (.node uid .p2) (mapTokCtx em.weight.inv c)
  let ffN : PortSlot → TokCtx → Prop := fun sl => match sl with | .p0 => G.U.Valid (.node vid .p1) | .p1 => fa0 .p1 | .p2 => fa1 .p1
  let ffP : PortSlot → TokCtx → Prop := fun sl => match sl with | .p0 => G.U.Valid (.node vid .p2) | .p1 => fa0 .p2 | .p2 => fa1 .p2
  let pA := isPosPort (.negTag .app); let pN := isPosPort (.negTag .dupNeg); let pP := isPosPort (.posTag .dupPos); let V' := updateEp G.U.Valid uid vid net.nextId fa0 fa1 ffN ffP; let eff' := updateEff G.U.eff net.nextId FanIntv.unit FanIntv.unit I_new I_new; let pol' := updateEp G.pol uid vid net.nextId pA pA pN pP; have hbw := baseWires_tokLaws net G uid vid 4 fa0 fa1 ffN ffP pA pA pN pP; have hold := oldNodes_tokLaws net G uid vid fa0 fa1 ffN ffP FanIntv.unit FanIntv.unit I_new I_new pA pA pN pP
  have hwf_fa : ∀ (ep : PortEndpoint) (c : TokCtx), G.U.Valid ep (mapTokCtx em.weight.inv c) → AllTokWF c := fun ep c hc => by have h1 := mapTokCtx_allTokWF em.weight (G.U.wfCtx ep _ hc); rwa [mapTokCtx_fwd_bwd] at h1
  have hgp := updateEp_tokProps G uid vid fa0 fa1 ffN ffP (fun _ => hwf_fa (.node uid .p1)) (fun _ => hwf_fa (.node uid .p2))
    (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_fa _ | p2 => exact hwf_fa _)
    (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_fa _ | p2 => exact hwf_fa _)
    (fun _ => disjTokSwapClosed_mapTokCtx em.weight.inv (G.U.swapClosed _)) (fun _ => disjTokSwapClosed_mapTokCtx em.weight.inv (G.U.swapClosed _))
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (G.U.swapClosed _) | p2 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (G.U.swapClosed _))
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (G.U.swapClosed _) | p2 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (G.U.swapClosed _))
  have hFanNewEq : (⟨barrierPt (PosHomeo.comp u.fanWire em.weight) (dupLamCount (FanStep.dupCommP em.weight :: u.tower)), (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = mapIntv em.weight u.fanIntv := by change (⟨barrierPt (PosHomeo.comp u.fanWire em.weight) u.dl, (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = _; exact fanIntv_dupCommP_eq_mapIntv u.fanWire em.weight u.dl
  have hgate_PA : ∀ (ep : PortEndpoint), (∀ c, G.U.Valid ep c ↔ G.U.Valid (.node vid .p0) c) → ∀ c, G.U.Valid ep c ↔ ∃ b c', PopTokCtx T_new b c c' ∧ G.U.Valid (if b then .node uid .p2 else .node uid .p1) (mapTokCtx em.weight.inv c') := by
    intro ep hep c; rw [hep c]; have h1 : G.U.Valid (.node vid .p0) c ↔ G.U.Valid (.node uid .p0) (mapTokCtx em.weight.inv c) := by have := hmLaw (mapTokCtx em.weight.inv c); rw [mapTokCtx_fwd_bwd] at this; exact this.symm
    rw [h1, hUGate]; constructor; { rintro ⟨b, c', hpop, hvb⟩; have hpop' := popTokCtx_mapTokCtx em.weight hpop; rw [mapTokCtx_fwd_bwd] at hpop'; exact ⟨b, mapTokCtx em.weight c', hpop', by rw [mapTokCtx_bwd_fwd]; exact hvb⟩ }; { rintro ⟨b, c', hpop, hvb⟩; have hpop' := popTokCtx_mapTokCtx em.weight.inv hpop; rw [show mapTok em.weight.inv T_new = Tu from bwdTok_mapTok em.weight Tu] at hpop'; exact ⟨b, mapTokCtx em.weight.inv c', hpop', hvb⟩ }
  have hfr := fresh4_id_nodup net G.freshWF uid vid (.negTag .app) (.negTag .app) (.negTag .dupNeg) (.posTag .dupPos)
    0 0 u.origin u.origin PosHomeo.id PosHomeo.id (PosHomeo.comp u.fanWire em.weight) (PosHomeo.comp u.fanWire em.weight)
    0 0 u.baseJ u.baseJ [] [] (FanStep.dupCommP em.weight :: u.tower) (FanStep.dupCommP em.weight :: u.tower)
  unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only
  let wsPA : List OpWire :=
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
    contractSockets4Op_noSock wsPA (forall_cons8 (fun k hk => ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩) (fun k hk => ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩) (fun k hk => ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩) (fun k hk => ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hbw.noSock)
  have hWireLt := contractSockets4Op_wireLt wsPA (net.nextId + 4) (forall_cons8 ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩
    ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ hbw.wireLt)
  have hPolW := contractSockets4Op_polWire wsPA pol' hNoSock (forall_cons8 ⟨(fun h => False.elim (h 0 rfl)), (fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl)⟩ ⟨(fun h => False.elim (h 1 rfl)), (fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl)⟩ ⟨(fun h => False.elim (h 2 rfl)), (fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl)⟩ ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl), (fun h => False.elim (h 3 rfl))⟩ ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl)⟩ hbw.polWire)
  have hEff2 : eff' (net.nextId + 2) = I_new := (by unfold eff' updateEff; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]); have hEff3 : eff' (net.nextId + 3) = I_new := by unfold eff' updateEff; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hRu : ∀ sl σ, ∃ c, TokConsistentWith σ c ∧ G.U.Valid (.node uid sl) (mapTokCtx em.weight.inv c) := fun sl σ => by obtain ⟨c0, hc0, hv0⟩ := G.U.realizable u hu sl (mapTokOracle em.weight σ); rw [huid] at hv0; exact ⟨mapTokCtx em.weight c0, (tokConsistentWith_mapTokCtx em.weight σ c0).mp hc0, by rw [mapTokCtx_bwd_fwd]; exact hv0⟩
  obtain ⟨G', hG'V, hG'E⟩ : ∃ G' : FanTokNetCert netPA, G'.U.Valid = V' ∧ G'.U.eff = eff' := ⟨{
    freshWF := ⟨hfr.1, hfr.2, hNoSock, hWireLt⟩, pol := pol', polRoot := G.polRoot, polNode := forall_cons4 (fun _ => updateEp_new0 ..) (fun _ => updateEp_new1 ..) (fun _ => updateEp_new2 ..) (fun _ => updateEp_new3 ..) hold.polNode, polWire := hPolW
    U := {
      Valid := V', eff := eff'
      effWF := forall_cons4 (fun ht => by rcases ht with h | h <;> cases h) (fun ht => by rcases ht with h | h <;> cases h)
        (fun _ => by rw [hEff2]; exact mapIntv_wf em.weight huWF) (fun _ => by rw [hEff3]; exact mapIntv_wf em.weight huWF) hold.effWF
      wfCtx := hgp.wfCtx, swapClosed := hgp.swapClosed
      wireLaw := contractSockets4Op_tokWireLaw wsPA V' (forall_cons8 (fun c => by dsimp only [V']; rw [updateEp_new0]; dsimp only [fa0]; rw [mapTokCtx_bwd_fwd]; exact Iff.rfl) (fun c => by dsimp only [V']; rw [updateEp_new1]; dsimp only [fa1]; rw [mapTokCtx_bwd_fwd]; exact Iff.rfl) (fun c => by dsimp only [V']; rw [updateEp_new2, mapTokCtx_id]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new3, mapTokCtx_id]; rfl)
        (fun c => by dsimp only [V']; rw [updateEp_new2, updateEp_new0, mapTokCtx_id]) (fun c => by dsimp only [V']; rw [updateEp_new2, updateEp_new1, mapTokCtx_id])
        (fun c => by dsimp only [V']; rw [updateEp_new0, updateEp_new3, mapTokCtx_id]) (fun c => by dsimp only [V']; rw [updateEp_new1, updateEp_new3, mapTokCtx_id]) hbw.wireLaw)
      fanLaw := forall_cons4 (fun ht => by rcases ht with h | h <;> cases h) (fun ht => by rcases ht with h | h <;> cases h)
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff2, hFanNewEq]; dsimp only [V']; rw [updateEp_new2]; exact (hgate_PA (.node vid .p1) hALaw.1 c).trans (exists_congr fun b => exists_congr fun c' => and_congr Iff.rfl (by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [updateEp_new2]))))
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff3, hFanNewEq]; dsimp only [V']; rw [updateEp_new3]; exact (hgate_PA (.node vid .p2) hALaw.2 c).trans (exists_congr fun b => exists_congr fun c' => and_congr Iff.rfl (by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [updateEp_new3])))) hold.fanLaw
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
  }, rfl, rfl⟩
  let simEp : PortEndpoint → PortEndpoint
    | .sock 0 => .node uid .p1 | .sock 1 => .node uid .p2 | .sock 2 => .node vid .p1 | .sock 3 => .node vid .p2
    | .node id sl => if id = net.nextId ∨ id = net.nextId + 1 then .node vid sl
                     else if id = net.nextId + 2 then .node vid .p1 else if id = net.nextId + 3 then .node vid .p2 else .node id sl
    | ep => ep
  let simCtx : PortEndpoint → TokCtx → TokCtx
    | .node id sl, c => if id = net.nextId then (T_new, false) :: c else if id = net.nextId + 1 then (T_new, true) :: c else if id = net.nextId + 2 then match sl with | .p0 => c | .p1 => (T_new, false) :: c | .p2 => (T_new, true) :: c else if id = net.nextId + 3 then match sl with | .p0 => c | .p1 => (T_new, false) :: c | .p2 => (T_new, true) :: c else c
    | _, c => c
  have hSimOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl := fun id hlt sl => by dsimp only [simEp]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hSimOldCtx : ∀ id < net.nextId, ∀ sl c, simCtx (.node id sl) c = c := fun id hlt sl c => by dsimp only [simCtx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hEp0 : ∀ sl, simEp (.node net.nextId sl) = .node vid sl := fun _ => by dsimp only [simEp]; rw [if_pos (Or.inl rfl)]
  have hEp1 : ∀ sl, simEp (.node (net.nextId + 1) sl) = .node vid sl := fun _ => by dsimp only [simEp]; rw [if_pos (Or.inr rfl)]
  have hEp2 : ∀ sl, simEp (.node (net.nextId + 2) sl) = .node vid .p1 := fun _ => by dsimp only [simEp]; rw [if_neg (by omega), if_pos rfl]
  have hEp3 : ∀ sl, simEp (.node (net.nextId + 3) sl) = .node vid .p2 := fun _ => by dsimp only [simEp]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hCx0 : ∀ sl c, simCtx (.node net.nextId sl) c = (T_new, false) :: c := fun _ _ => by dsimp only [simCtx]; rw [if_pos rfl]
  have hCx1 : ∀ sl c, simCtx (.node (net.nextId + 1) sl) c = (T_new, true) :: c := fun _ _ => by dsimp only [simCtx]; rw [if_neg (by omega), if_pos rfl]
  have hCx2 : ∀ sl c, simCtx (.node (net.nextId + 2) sl) c = match sl with | .p0 => c | .p1 => (T_new, false) :: c | .p2 => (T_new, true) :: c := fun _ _ => by dsimp only [simCtx]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hCx3 : ∀ sl c, simCtx (.node (net.nextId + 3) sl) c = match sl with | .p0 => c | .p1 => (T_new, false) :: c | .p2 => (T_new, true) :: c := fun _ _ => by dsimp only [simCtx]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hValApp : ∀ (b : Bool) (sl : PortSlot) (c : TokCtx), G.U.Valid (if b then .node uid .p2 else .node uid .p1) (mapTokCtx em.weight.inv c) → G.U.Valid (.node vid sl) ((T_new, b) :: c) := by intro b sl c hc; have h0 : G.U.Valid (.node vid .p0) ((T_new, b) :: c) := (hgate_PA (.node vid .p0) (fun _ => Iff.rfl) _).mpr ⟨b, c, PopTokCtx.here c, hc⟩; cases sl with | p0 => exact h0 | p1 => exact (hALaw.1 _).mpr h0 | p2 => exact (hALaw.2 _).mpr h0
  have hSimValid : ∀ ep c, V' ep c → G.U.Valid (simEp ep) (simCtx ep c) := by
    intro ep c hc; cases ep with
    | root => exact hc
    | sock k => match k with | 0 | 1 | 2 | 3 | _ + 4 => exact hc
    | node id sl =>
      rcases Decidable.em (id = net.nextId) with rfl | h0; · dsimp only [V'] at hc; rw [updateEp_new0] at hc; rw [hEp0, hCx0]; exact hValApp false sl c hc
      · rcases Decidable.em (id = net.nextId + 1) with rfl | h1; · dsimp only [V'] at hc; rw [updateEp_new1] at hc; rw [hEp1, hCx1]; exact hValApp true sl c hc
        · rcases Decidable.em (id = net.nextId + 2) with rfl | h2; · dsimp only [V'] at hc; rw [updateEp_new2] at hc; rw [hEp2, hCx2]; cases sl with | p0 => exact hc | p1 => exact hValApp false .p1 c hc | p2 => exact hValApp true .p1 c hc
          · rcases Decidable.em (id = net.nextId + 3) with rfl | h3; · dsimp only [V'] at hc; rw [updateEp_new3] at hc; rw [hEp3, hCx3]; cases sl with | p0 => exact hc | p1 => exact hValApp false .p2 c hc | p2 => exact hValApp true .p2 c hc
            · dsimp only [V', updateEp, simEp, simCtx] at hc ⊢; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3] at hc; rw [if_neg (by omega), if_neg h2, if_neg h3, if_neg h0, if_neg h1, if_neg h2, if_neg h3]; exact hc
  have hSimSwap : ∀ ep c1 c2, TokSwapEquiv c1 c2 → TokSwapEquiv (simCtx ep c1) (simCtx ep c2) := by
    intro ep c1 c2 hsw; cases ep with | root | sock _ => exact hsw | node id sl =>
      dsimp only [simCtx]; split; exact tokSwapEquiv_cons _ hsw; split; exact tokSwapEquiv_cons _ hsw
      split; (cases sl; exact hsw; exact tokSwapEquiv_cons _ hsw; exact tokSwapEquiv_cons _ hsw); split; (cases sl; exact hsw; exact tokSwapEquiv_cons _ hsw; exact tokSwapEquiv_cons _ hsw); exact hsw
  have hOldAll := nbH1_old_lam_of_sim C G' uid vid simEp simCtx hSimOldEp hSimOldCtx
    (fun id hlt sl c hc => by rw [hG'V] at hc; dsimp only [V'] at hc; rw [updateEp_old _ _ _ _ _ _ _ _ hlt] at hc; exact hc)
    (fun nd hnd hndt => by rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases hndt; cases hndt; cases hndt; cases hndt; have hnd0 := (List.mem_filter.mp h4).1; exact ⟨nd, hnd0, hndt, hSimOldEp nd.id (G.freshWF.idLt nd hnd0) .p2, fun _ => rfl, fun h => False.elim (Nat.not_le_of_gt (G.freshWF.idLt nd hnd0) h)⟩)
    (fun L hLr hLt => by
      have hL := (List.mem_filter.mp hLr).1; have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      have hWireSim : ∀ e ∈ contractSockets4Op wsPA, WireSim G (.node L.id .p2) V' simEp simCtx e.src e.dst e.weight := by
        apply contractSockets4Op_wireSim G (.node L.id .p2) V' simEp simCtx wsPA; apply forall_cons8
        · refine ⟨fun c hc => by dsimp only [V']; rw [updateEp_new0]; dsimp only [fa0]; rw [mapTokCtx_bwd_fwd]; exact hc, fun c hc => ?_⟩; have hstep1 : FanStepEdge net G (.node uid .p1) c (.node uid .p0) ((Tu, false) :: c) PosHomeo.id := by dsimp only [Tu]; rw [← huid]; exact FanStepEdge.dupPos u hu hut false (PopTokCtx.here c) (huid ▸ hc)
          have hstep2 : FanStepEdge net G (.node uid .p0) ((Tu, false) :: c) (.node vid .p0) ((T_new, false) :: mapTokCtx em.weight c) em.weight := (by have he := FanStepEdge.wire em hem ((Tu, false) :: c) (hmsrc ▸ (hUGate _).mpr ⟨false, c, PopTokCtx.here c, hc⟩); rwa [hmsrc, hmdst] at he); refine ⟨PosHomeo.comp PosHomeo.id (PosHomeo.comp em.weight PosHomeo.id), fun _ => rfl, ?_⟩; dsimp only; simp only [hEp0, hCx0]; exact FanPathAvoid.step (fun h => by cases h) hstep1 (FanPathAvoid.step (fun h => by cases h) hstep2 (FanPathAvoid.refl _ _))
        · refine ⟨fun c hc => by dsimp only [V']; rw [updateEp_new1]; dsimp only [fa1]; rw [mapTokCtx_bwd_fwd]; exact hc, fun c hc => ?_⟩; have hstep1 : FanStepEdge net G (.node uid .p2) c (.node uid .p0) ((Tu, true) :: c) PosHomeo.id := by dsimp only [Tu]; rw [← huid]; exact FanStepEdge.dupPos u hu hut true (PopTokCtx.here c) (huid ▸ hc)
          have hstep2 : FanStepEdge net G (.node uid .p0) ((Tu, true) :: c) (.node vid .p0) ((T_new, true) :: mapTokCtx em.weight c) em.weight := by have he := FanStepEdge.wire em hem ((Tu, true) :: c) (hmsrc ▸ (hUGate _).mpr ⟨true, c, PopTokCtx.here c, hc⟩); rwa [hmsrc, hmdst] at he
          refine ⟨PosHomeo.comp PosHomeo.id (PosHomeo.comp em.weight PosHomeo.id), fun _ => rfl, ?_⟩; dsimp only; simp only [hEp1, hCx1]; exact FanPathAvoid.step (fun h => by injection h with hi _; exact hLne.1 hi.symm) hstep1 (FanPathAvoid.step (fun h => by cases h) hstep2 (FanPathAvoid.refl _ _))
        { exact ⟨fun c hc => by dsimp only [V']; rw [updateEp_new2, mapTokCtx_id]; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [hEp2, hCx2, mapTokCtx_id]; exact FanPathAvoid.refl (.node vid .p1) c⟩⟩ }; { exact ⟨fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new3] at hc; rw [mapTokCtx_id]; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [hEp3, hCx3, mapTokCtx_id]; exact FanPathAvoid.refl (.node vid .p2) c⟩⟩ }
        · exact ⟨fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new2] at hc; rw [updateEp_new0, mapTokCtx_id]; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [hEp2, hEp0, hCx2, hCx0, mapTokCtx_id]; exact FanPathAvoid.refl (.node vid .p1) ((T_new, false) :: c)⟩⟩
        · exact ⟨fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new2] at hc; rw [updateEp_new1, mapTokCtx_id]; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [hEp2, hEp1, hCx2, hCx1, mapTokCtx_id]; exact FanPathAvoid.refl (.node vid .p1) ((T_new, true) :: c)⟩⟩
        · exact ⟨fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new0] at hc; rw [updateEp_new3, mapTokCtx_id]; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [hEp0, hEp3, hCx0, hCx3, mapTokCtx_id]; exact FanPathAvoid.refl (.node vid .p2) ((T_new, false) :: c)⟩⟩
        · exact ⟨fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new1] at hc; rw [updateEp_new3, mapTokCtx_id]; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [hEp1, hEp3, hCx1, hCx3, mapTokCtx_id]; exact FanPathAvoid.refl (.node vid .p2) ((T_new, true) :: c)⟩⟩
        · exact baseWires_wireSim G uid vid hL hLt V' simEp simCtx (fun ep hns hlt => ⟨simEp_detachAux4_std uid vid net.nextId simEp rfl rfl rfl rfl rfl hSimOldEp ep hns hlt, simCtx_detachAux4_std uid vid net.nextId simCtx (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hSimOldCtx ep hns hlt, fun c => by dsimp only [V']; rw [updateEp_detachAux4 G.U.Valid uid vid net.nextId fa0 fa1 ffN ffP ep hns hlt]⟩)
      intro ep1 c1 ep2 c2 w hne hs
      have hsimNe : simEp ep1 ≠ .node L.id .p2 := by intro heq; cases ep1 with | root => cases heq | sock k => exact sock4_ne_node hLne simEp rfl rfl rfl rfl (fun k hk => by rcases k with _ | _ | _ | _ | k; omega; omega; omega; omega; rfl) k heq | node id sl => dsimp only [simEp] at heq; split at heq; (injection heq with hi _; exact hLne.2 hi.symm); split at heq; cases heq; split at heq; (injection heq with hi _; exact hLne.2 hi.symm); exact hne heq
      cases hs with
      | wire e he _ hval => exact (hWireSim e he).2 c1 (by rw [hG'V] at hval; exact hval) | swap _ hval hsw => exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step hsimNe (FanStepEdge.swap (simEp ep1) (hSimValid ep1 _ (by rw [hG'V] at hval; exact hval)) (hSimSwap ep1 _ _ hsw)) (FanPathAvoid.refl _ _)⟩
      | app0 nd hnd ht _ hval =>
        rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
        · have hvS := hSimValid (.node net.nextId .p0) c1 (by rw [hG'V] at hval; exact hval); simp only [hEp0, hCx0] at hvS; refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [hEp0, hCx0]; rw [← hvid]; exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.app0 v hv hvt ((T_new, false) :: c1) (by rw [hvid]; exact hvS)) (FanPathAvoid.refl _ _)
        · have hvS := hSimValid (.node (net.nextId + 1) .p0) c1 (by rw [hG'V] at hval; exact hval); simp only [hEp1, hCx1] at hvS; refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [hEp1, hCx1]; rw [← hvid]; exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.app0 v hv hvt ((T_new, true) :: c1) (by rw [hvid]; exact hvS)) (FanPathAvoid.refl _ _)
        · cases ht
        · cases ht
        · exact sim_old_app0 hSimOldEp hSimOldCtx h4 ht (by rw [hG'V] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ (G.freshWF.idLt nd (List.mem_filter.mp h4).1)] at hval; exact hval)
      | app1 nd hnd ht _ hval =>
        rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
        · have hvS := hSimValid (.node net.nextId .p1) c1 (by rw [hG'V] at hval; exact hval); simp only [hEp0, hCx0] at hvS; refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [hEp0, hCx0]; rw [← hvid]; exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.app1 v hv hvt ((T_new, false) :: c1) (by rw [hvid]; exact hvS)) (FanPathAvoid.refl _ _)
        · have hvS := hSimValid (.node (net.nextId + 1) .p1) c1 (by rw [hG'V] at hval; exact hval); simp only [hEp1, hCx1] at hvS; refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [hEp1, hCx1]; rw [← hvid]; exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.app1 v hv hvt ((T_new, true) :: c1) (by rw [hvid]; exact hvS)) (FanPathAvoid.refl _ _)
        · cases ht
        · cases ht
        · exact sim_old_app1 hSimOldEp hSimOldCtx h4 ht (by rw [hG'V] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ (G.freshWF.idLt nd (List.mem_filter.mp h4).1)] at hval; exact hval)
      | lamOut nd hnd ht _ hval => rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht; cases ht; exact sim_old_lamOut hSimOldEp hSimOldCtx h4 ht hsimNe (by rw [hG'V] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ (G.freshWF.idLt nd (List.mem_filter.mp h4).1)] at hval; exact hval)
      | dupPos nd hnd ht b hpop hval =>
        rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht
        · rw [hG'E] at hpop; rw [hG'V] at hval; have htok : (⟨OpNode.fanIntv ⟨net.nextId + 3, .posTag .dupPos, u.origin, PosHomeo.comp u.fanWire em.weight, u.baseJ, FanStep.dupCommP em.weight :: u.tower⟩, eff' (net.nextId + 3)⟩ : FanTok) = T_new := by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff3, hFanNewEq]; rfl
          have hsw := tokSwapEquiv_symm (tokSwapEquiv_of_popTokCtx (htok ▸ hpop))
          have hneV2 : PortEndpoint.node vid .p2 ≠ .node L.id .p2 := fun h => by injection h with hi _; exact hLne.2 hi.symm
          cases b
          · have hvS := hSimValid (.node (net.nextId + 3) .p1) _ hval; simp only [hEp3, hCx3] at hvS; refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte, hEp3, hCx3]; exact FanPathAvoid.step hneV2 (FanStepEdge.swap (.node vid .p2) hvS hsw) (FanPathAvoid.refl _ _)
          · have hvS := hSimValid (.node (net.nextId + 3) .p2) _ hval; simp only [hEp3, hCx3] at hvS; refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [↓reduceIte, hEp3, hCx3]; exact FanPathAvoid.step hneV2 (FanStepEdge.swap (.node vid .p2) hvS hsw) (FanPathAvoid.refl _ _)
        · have hlt := G.freshWF.idLt nd (List.mem_filter.mp h4).1; rw [hG'E] at hpop; dsimp only [eff'] at hpop; rw [updateEff_old G.U.eff net.nextId FanIntv.unit FanIntv.unit I_new I_new hlt] at hpop; exact sim_old_dupPos hSimOldEp hSimOldCtx h4 ht b hsimNe hpop (by rw [hG'V] at hval; cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ hlt] at hval; exact hval))
      | dupNeg nd hnd ht b hpop hval =>
        rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht
        · rw [hG'E] at hpop; rw [hG'V] at hval; have htok : (⟨OpNode.fanIntv ⟨net.nextId + 2, .negTag .dupNeg, u.origin, PosHomeo.comp u.fanWire em.weight, u.baseJ, FanStep.dupCommP em.weight :: u.tower⟩, eff' (net.nextId + 2)⟩ : FanTok) = T_new := by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff2, hFanNewEq]; rfl
          have hsw := tokSwapEquiv_of_popTokCtx (htok ▸ hpop); have hvS := hSimValid (.node (net.nextId + 2) .p0) _ hval; simp only [hEp2, hCx2] at hvS; cases b
          { refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte, hEp2, hCx2]; exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.swap (.node vid .p1) hvS hsw) (FanPathAvoid.refl _ _) }; { refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [↓reduceIte, hEp2, hCx2]; exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.swap (.node vid .p1) hvS hsw) (FanPathAvoid.refl _ _) }
        · cases ht
        · have hlt := G.freshWF.idLt nd (List.mem_filter.mp h4).1; rw [hG'E] at hpop; dsimp only [eff'] at hpop; rw [updateEff_old G.U.eff net.nextId FanIntv.unit FanIntv.unit I_new I_new hlt] at hpop
          exact sim_old_dupNeg hSimOldEp hSimOldCtx h4 ht b hpop (by rw [hG'V] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ hlt] at hval; exact hval))
  exact ⟨⟨G', {
    geOne := fun L hL hLt => by rcases mem_cons4 hL with rfl | rfl | rfl | rfl | h4; cases hLt; cases hLt; cases hLt; cases hLt; exact (hOldAll L h4 hLt).1
    innerTwo := fun L hL hLt => by rcases mem_cons4 hL with rfl | rfl | rfl | rfl | h4; cases hLt; cases hLt; cases hLt; cases hLt; exact (hOldAll L h4 hLt).2.1
    lamLoop := fun L hL hLt => by rcases mem_cons4 hL with rfl | rfl | rfl | rfl | h4; cases hLt; cases hLt; cases hLt; cases hLt; exact (hOldAll L h4 hLt).2.2
  }⟩⟩
private theorem nonBeta8_global_PN_ann (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (C : GlobalNBH1NetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v) (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em) (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg) (hann : em.weight.fwd u.fanPt = v.fanPt) : GlobalNBH1NetInv (stepOpNet bridgeOf net uid vid).1 := by
  let G := C.all9; obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv; have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := (by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2); have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hUGate := G.U.fanLaw u hu (Or.inl hut); rw [huid] at hUGate; have hVGate := G.U.fanLaw v hv (Or.inr hvt); rw [hvid] at hVGate; have huWF := G.U.effWF u hu (Or.inl hut); rw [huid] at huWF; have hvWF := G.U.effWF v hv (Or.inr hvt); rw [hvid] at hvWF; have hde := unifiedTok_tok_disjOrEq G.U hu hv hem hut hvt (huid ▸ hmsrc) (hvid ▸ hmdst); rw [huid, hvid] at hde; let Tu : FanTok := ⟨u.fanIntv, G.U.eff uid⟩; let Tv : FanTok := ⟨v.fanIntv, G.U.eff vid⟩; let Tu' := mapTok em.weight Tu
  have hTu_wf : Tu.WF := ⟨u.fanIntv_wf, huWF⟩; have hTv_wf : Tv.WF := ⟨v.fanIntv_wf, hvWF⟩
  have hTokEq : Tu' = Tv := hde.elim id (fun hdj => False.elim (by
    rcases hdj.1 with ⟨bv, hbvLo, hle⟩ | ⟨bu', hbuLo, hle⟩
    · exact PosRat.lt_irrefl v.fanPt (PosRat.lt_of_le_of_lt (hann ▸ hle) (v.fanIntv_wf bv hbvLo))
    · exact PosRat.lt_irrefl (em.weight.fwd u.fanPt) (PosRat.lt_of_le_of_lt (hann.symm ▸ hle) (mapIntv_wf em.weight u.fanIntv_wf bu' hbuLo))))
  unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; rw [if_pos hann]; dsimp only
  have hMatch : ∀ (b : Bool) (c : TokCtx), G.U.Valid (if b then .node uid .p2 else .node uid .p1) c ↔ G.U.Valid (if b then .node vid .p2 else .node vid .p1) (mapTokCtx em.weight c) := by
    intro b c; constructor
    · intro hcu; have hcV : G.U.Valid (.node vid .p0) ((Tv, b) :: mapTokCtx em.weight c) := by
        have h1 := (hmLaw _).mp ((hUGate _).mpr ⟨b, c, PopTokCtx.here c, hcu⟩); change G.U.Valid (.node vid .p0) ((Tu', b) :: mapTokCtx em.weight c) at h1; rwa [hTokEq] at h1
      obtain ⟨b', c', hpop, hcb'⟩ := (hVGate _).mp hcV; obtain ⟨rfl, rfl⟩ := popTokCtx_unique hTv_wf (PopTokCtx.here _) hpop; exact hcb'
    · intro hcv; have hc0 : G.U.Valid (.node uid .p0) ((Tu, b) :: c) := by
        apply (hmLaw _).mpr; change G.U.Valid (.node vid .p0) ((Tu', b) :: mapTokCtx em.weight c); rw [hTokEq]; exact (hVGate _).mpr ⟨b, mapTokCtx em.weight c, PopTokCtx.here _, hcv⟩
      obtain ⟨b', c', hpop, hcb'⟩ := (hUGate _).mp hc0; obtain ⟨rfl, rfl⟩ := popTokCtx_unique hTu_wf (PopTokCtx.here _) hpop; exact hcb'
  let dF : PortSlot → TokCtx → Prop := fun _ => G.U.Valid .root; let dP : PortSlot → Bool := fun _ => false; let V' := updateEp G.U.Valid uid vid net.nextId dF dF dF dF; have hbw := baseWires_tokLaws net G uid vid 0 dF dF dF dF dP dP dP dP; let wsAnn : List OpWire := ⟨.sock 0, .sock 2, em.weight⟩ :: ⟨.sock 1, .sock 3, em.weight⟩ :: remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let simEp : PortEndpoint → PortEndpoint
    | .sock 0 => .node uid .p1 | .sock 1 => .node uid .p2 | .sock 2 => .node vid .p1 | .sock 3 => .node vid .p2 | .node id sl => if id = net.nextId ∨ id = net.nextId + 1 ∨ id = net.nextId + 2 ∨ id = net.nextId + 3 then .root else .node id sl | ep => ep
  have hSimOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl := fun id hlt sl => by dsimp only [simEp]; rw [if_neg (by omega)]
  exact nbH1_noNewNodes_of_wires C uid vid wsAnn
    (contractSockets4Op_noSock wsAnn (fun e he k hk => by
      rcases List.mem_cons.mp he with rfl | h1; · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2; · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
        · exact hbw.noSock e h2 k hk))
    (fun e he => by rcases List.mem_cons.mp he with rfl | h1; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩; rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩; simpa using hbw.wireLt e h2)
    (fun e he => by rcases List.mem_cons.mp he with rfl | h1; exact ⟨fun h => False.elim (h 0 rfl), fun h => False.elim (h 2 rfl)⟩; rcases List.mem_cons.mp h1 with rfl | h2; exact ⟨fun h => False.elim (h 1 rfl), fun h => False.elim (h 3 rfl)⟩; exact hbw.polWire e h2)
    (fun e he c => by rcases List.mem_cons.mp he with rfl | h1; exact hMatch false c; rcases List.mem_cons.mp h1 with rfl | h2; exact hMatch true c; exact hbw.wireLaw e h2 c)
    (fun L hLr hLt => by
      have hL := (List.mem_filter.mp hLr).1; have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      apply contractSockets4Op_wireSim G (.node L.id .p2) V' simEp (fun _ c => c) wsAnn; intro e he; rcases List.mem_cons.mp he with rfl | h1
      · refine ⟨fun c hc => (hMatch false c).mp hc, fun c hc => ?_⟩; have h1s : FanStepEdge net G (.node uid .p1) c (.node uid .p0) ((Tu, false) :: c) PosHomeo.id := by simpa [huid, Tu] using FanStepEdge.dupPos u hu hut false (PopTokCtx.here c) (huid ▸ hc)
        have h2s : FanStepEdge net G (.node uid .p0) ((Tu, false) :: c) (.node vid .p0) ((Tv, false) :: mapTokCtx em.weight c) em.weight := by have he0 := FanStepEdge.wire em hem ((Tu, false) :: c) (hmsrc ▸ (hUGate _).mpr ⟨false, c, PopTokCtx.here c, hc⟩); rw [hmsrc, hmdst] at he0; simpa [mapTokCtx, show mapTok em.weight Tu = Tv from hTokEq] using he0
        have h3s : FanStepEdge net G (.node vid .p0) ((Tv, false) :: mapTokCtx em.weight c) (.node vid .p1) (mapTokCtx em.weight c) PosHomeo.id := by have hv0 : G.U.Valid (.node vid .p0) ((Tv, false) :: mapTokCtx em.weight c) := (by have h := (hmLaw _).mp ((hUGate _).mpr ⟨false, c, PopTokCtx.here c, hc⟩); have hTe : mapTok em.weight ⟨u.fanIntv, G.U.eff uid⟩ = Tv := hTokEq; simpa [mapTokCtx, hTe] using h); simpa [hvid, Tv] using FanStepEdge.dupNeg v hv hvt false (PopTokCtx.here _) (hvid ▸ hv0)
        exact ⟨PosHomeo.comp PosHomeo.id (PosHomeo.comp em.weight (PosHomeo.comp PosHomeo.id PosHomeo.id)), fun _ => rfl, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) h1s (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) h2s (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) h3s (FanPathAvoid.refl _ _)))⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · refine ⟨fun c hc => (hMatch true c).mp hc, fun c hc => ?_⟩; have h1s : FanStepEdge net G (.node uid .p2) c (.node uid .p0) ((Tu, true) :: c) PosHomeo.id := by simpa [huid, Tu] using FanStepEdge.dupPos u hu hut true (PopTokCtx.here c) (huid ▸ hc)
          have h2s : FanStepEdge net G (.node uid .p0) ((Tu, true) :: c) (.node vid .p0) ((Tv, true) :: mapTokCtx em.weight c) em.weight := by have he0 := FanStepEdge.wire em hem ((Tu, true) :: c) (hmsrc ▸ (hUGate _).mpr ⟨true, c, PopTokCtx.here c, hc⟩); rw [hmsrc, hmdst] at he0; simpa [mapTokCtx, show mapTok em.weight Tu = Tv from hTokEq] using he0
          have h3s : FanStepEdge net G (.node vid .p0) ((Tv, true) :: mapTokCtx em.weight c) (.node vid .p2) (mapTokCtx em.weight c) PosHomeo.id := by have hv0 : G.U.Valid (.node vid .p0) ((Tv, true) :: mapTokCtx em.weight c) := (by have h := (hmLaw _).mp ((hUGate _).mpr ⟨true, c, PopTokCtx.here c, hc⟩); have hTe : mapTok em.weight ⟨u.fanIntv, G.U.eff uid⟩ = Tv := hTokEq; simpa [mapTokCtx, hTe] using h); simpa [hvid, Tv] using FanStepEdge.dupNeg v hv hvt true (PopTokCtx.here _) (hvid ▸ hv0)
          exact ⟨PosHomeo.comp PosHomeo.id (PosHomeo.comp em.weight (PosHomeo.comp PosHomeo.id PosHomeo.id)), fun _ => rfl, FanPathAvoid.step (fun h => by injection h with hi _; exact hLne.1 hi.symm) h1s (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) h2s (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) h3s (FanPathAvoid.refl _ _)))⟩
        · exact baseWires_wireSim G uid vid hL hLt V' simEp (fun _ c => c) (fun ep hns hlt => ⟨simEp_detachAux4_std uid vid net.nextId simEp rfl rfl rfl rfl rfl hSimOldEp ep hns hlt, fun _ => rfl, fun c => by dsimp only [V']; rw [updateEp_detachAux4 G.U.Valid uid vid net.nextId dF dF dF dF ep hns hlt]⟩) e h2)
private theorem nonBeta8_global_PN_comm (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (C : GlobalNBH1NetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v) (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em) (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg) (hann : em.weight.fwd u.fanPt ≠ v.fanPt) : GlobalNBH1NetInv (stepOpNet bridgeOf net uid vid).1 := by
  let G := C.all9; obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv; have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := (by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2); have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hUGate := G.U.fanLaw u hu (Or.inl hut); rw [huid] at hUGate; have hVGate := G.U.fanLaw v hv (Or.inr hvt); rw [hvid] at hVGate; have huWF := G.U.effWF u hu (Or.inl hut); rw [huid] at huWF; have hvWF := G.U.effWF v hv (Or.inr hvt); rw [hvid] at hvWF; have hde := unifiedTok_tok_disjOrEq G.U hu hv hem hut hvt (huid ▸ hmsrc) (hvid ▸ hmdst); rw [huid, hvid] at hde; let Iu := G.U.eff uid; let Iv := G.U.eff vid; let Iu' := mapIntv em.weight Iu; let Iv' := bwdIntv em.weight Iv
  let Tu : FanTok := ⟨u.fanIntv, Iu⟩; let Tv : FanTok := ⟨v.fanIntv, Iv⟩; let Tu' := mapTok em.weight Tu; let Tv' := bwdTok em.weight Tv; have hTu_wf : Tu.WF := ⟨u.fanIntv_wf, huWF⟩; have hTv_wf : Tv.WF := ⟨v.fanIntv_wf, hvWF⟩; have hDisj' : TokDisj Tu' Tv := hde.elim (fun heq => False.elim (hann (congrArg (fun t => t.fan.hi) heq))) id; have hDisj : TokDisj Tu Tv' := by have h1 := (mapTok_disj_iff em.weight.inv Tu' Tv).mpr hDisj'; rwa [show mapTok em.weight.inv Tu' = Tu from bwdTok_mapTok em.weight Tu] at h1
  have hTv'_wf : Tv'.WF := mapTok_wf em.weight.inv hTv_wf; have hne_u_v' : Tu ≠ Tv' := tokDisj_ne hTu_wf hDisj; unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; rw [if_neg hann]; dsimp only
  let fcn0 : PortSlot → TokCtx → Prop := fun sl c => match sl with | .p0 => G.U.Valid (.node uid .p1) c | .p1 => G.U.Valid (.node uid .p1) ((Tv', false) :: c) | .p2 => G.U.Valid (.node uid .p1) ((Tv', true) :: c)
  let fcn1 : PortSlot → TokCtx → Prop := fun sl c => match sl with | .p0 => G.U.Valid (.node uid .p2) c | .p1 => G.U.Valid (.node uid .p2) ((Tv', false) :: c) | .p2 => G.U.Valid (.node uid .p2) ((Tv', true) :: c)
  let fcp0 : PortSlot → TokCtx → Prop := fun sl c => match sl with | .p0 => G.U.Valid (.node vid .p1) c | .p1 => G.U.Valid (.node uid .p1) ((Tv', false) :: mapTokCtx em.weight.inv c) | .p2 => G.U.Valid (.node uid .p2) ((Tv', false) :: mapTokCtx em.weight.inv c)
  let fcp1 : PortSlot → TokCtx → Prop := fun sl c => match sl with | .p0 => G.U.Valid (.node vid .p2) c | .p1 => G.U.Valid (.node uid .p1) ((Tv', true) :: mapTokCtx em.weight.inv c) | .p2 => G.U.Valid (.node uid .p2) ((Tv', true) :: mapTokCtx em.weight.inv c)
  let pN := isPosPort (.negTag .dupNeg); let pP := isPosPort (.posTag .dupPos); let V' := updateEp G.U.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1; let eff' := updateEff G.U.eff net.nextId Iv' Iv' Iu' Iu'; let pol' := updateEp G.pol uid vid net.nextId pN pN pP pP; have hbw := baseWires_tokLaws net G uid vid 4 fcn0 fcn1 fcp0 fcp1 pN pN pP pP; have hold := oldNodes_tokLaws net G uid vid fcn0 fcn1 fcp0 fcp1 Iv' Iv' Iu' Iu' pN pN pP pP
  have hwf_cons : ∀ (ep : PortEndpoint) (bj : Bool) (c : TokCtx), G.U.Valid ep ((Tv', bj) :: c) → AllTokWF c := fun ep bj c hc p hp => G.U.wfCtx ep _ hc p (List.mem_cons_of_mem _ hp); have hwf_consM : ∀ (ep : PortEndpoint) (bj : Bool) (c : TokCtx), G.U.Valid ep ((Tv', bj) :: mapTokCtx em.weight.inv c) → AllTokWF c := fun ep bj c hc => by have h1 := mapTokCtx_allTokWF em.weight (hwf_cons ep bj _ hc); rwa [mapTokCtx_fwd_bwd] at h1
  have hgp := updateEp_tokProps G uid vid fcn0 fcn1 fcp0 fcp1
    (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_cons _ false | p2 => exact hwf_cons _ true)
    (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_cons _ false | p2 => exact hwf_cons _ true)
    (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_consM _ false | p2 => exact hwf_consM _ false)
    (fun sl => by cases sl with | p0 => exact G.U.wfCtx _ | p1 => exact hwf_consM _ true | p2 => exact hwf_consM _ true)
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact disjTokSwapClosed_cons (G.U.swapClosed _) _ | p2 => exact disjTokSwapClosed_cons (G.U.swapClosed _) _)
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact disjTokSwapClosed_cons (G.U.swapClosed _) _ | p2 => exact disjTokSwapClosed_cons (G.U.swapClosed _) _)
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (disjTokSwapClosed_cons (G.U.swapClosed _) _) | p2 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (disjTokSwapClosed_cons (G.U.swapClosed _) _))
    (fun sl => by cases sl with | p0 => exact G.U.swapClosed _ | p1 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (disjTokSwapClosed_cons (G.U.swapClosed _) _) | p2 => exact disjTokSwapClosed_mapTokCtx em.weight.inv (disjTokSwapClosed_cons (G.U.swapClosed _) _))
  have hcn_gate : ∀ (bi : Bool) (c : TokCtx), G.U.Valid (if bi then .node uid .p2 else .node uid .p1) c ↔ ∃ bj c', PopTokCtx Tv' bj c c' ∧ G.U.Valid (if bi then .node uid .p2 else .node uid .p1) ((Tv', bj) :: c') := by
    intro bi c; constructor; { intro hcu; obtain ⟨bj, cv', hpopV, _⟩ := (hVGate _).mp ((hmLaw _).mp ((hUGate _).mpr ⟨bi, c, PopTokCtx.here c, hcu⟩)); have hpop0 := popTokCtx_mapTokCtx em.weight.inv hpopV; rw [show mapTok em.weight.inv Tv = Tv' from rfl, mapTokCtx_bwd_fwd] at hpop0; obtain ⟨c', _, hpopC⟩ := popTokCtx_cons_of_ne hne_u_v'.symm hpop0; exact ⟨bj, c', hpopC, (disjTokSwapClosed_iff_popTokCtx (G.U.swapClosed _) hpopC).mp hcu⟩ }; { rintro ⟨bj, c', hpopC, hcons⟩; exact (disjTokSwapClosed_iff_popTokCtx (G.U.swapClosed _) hpopC).mpr hcons }
  have hcp_gate : ∀ (bj : Bool) (c : TokCtx), G.U.Valid (if bj then .node vid .p2 else .node vid .p1) c ↔ ∃ bi c', PopTokCtx Tu' bi c c' ∧ G.U.Valid (if bi then .node uid .p2 else .node uid .p1) ((Tv', bj) :: mapTokCtx em.weight.inv c') := by
    intro bj c; constructor
    · intro hcv; have hcU : G.U.Valid (.node uid .p0) ((Tv', bj) :: mapTokCtx em.weight.inv c) := by
        apply (hmLaw _).mpr; change G.U.Valid (.node vid .p0) ((mapTok em.weight Tv', bj) :: mapTokCtx em.weight (mapTokCtx em.weight.inv c)); rw [mapTok_bwdTok, mapTokCtx_fwd_bwd]; exact (hVGate _).mpr ⟨bj, c, PopTokCtx.here c, hcv⟩
      obtain ⟨bi, cu', hpopU, hcub⟩ := (hUGate _).mp hcU; obtain ⟨c0', rfl, hpop0⟩ := popTokCtx_cons_of_ne hne_u_v' hpopU; have hpopM := popTokCtx_mapTokCtx em.weight hpop0; rw [mapTokCtx_fwd_bwd] at hpopM; exact ⟨bi, mapTokCtx em.weight c0', hpopM, by rw [mapTokCtx_bwd_fwd]; exact hcub⟩
    · rintro ⟨bi, c', hpopC, hcub⟩; have hpop0 := popTokCtx_mapTokCtx em.weight.inv hpopC; rw [show mapTok em.weight.inv Tu' = Tu from bwdTok_mapTok em.weight Tu] at hpop0; have hcU : G.U.Valid (.node uid .p0) ((Tv', bj) :: mapTokCtx em.weight.inv c) := (hUGate _).mpr ⟨bi, (Tv', bj) :: mapTokCtx em.weight.inv c', PopTokCtx.skip Tv' bj hDisj hpop0, hcub⟩
      have hcV : G.U.Valid (.node vid .p0) ((Tv, bj) :: c) := (by have h1 := (hmLaw _).mp hcU; change G.U.Valid (.node vid .p0) ((mapTok em.weight Tv', bj) :: mapTokCtx em.weight (mapTokCtx em.weight.inv c)) at h1; rwa [mapTok_bwdTok, mapTokCtx_fwd_bwd] at h1); obtain ⟨bj', cv', hpopV, hcvb⟩ := (hVGate _).mp hcV; obtain ⟨rfl, rfl⟩ := popTokCtx_unique hTv_wf (PopTokCtx.here c) hpopV; exact hcvb
  have hRealBranch : ∀ (bi bj : Bool) (σ : TokOracle), ∃ c, TokConsistentWith σ c ∧ G.U.Valid (if bi then .node uid .p2 else .node uid .p1) ((Tv', bj) :: c) := by
    intro bi bj σ; obtain ⟨c0, hcon0, hval0⟩ := G.U.realizable u hu (if bi then .p2 else .p1) (shiftTokOracle Tv' bj σ); have hval1 : G.U.Valid (if bi then .node uid .p2 else .node uid .p1) c0 := by cases bi <;> simpa [huid] using hval0
    obtain ⟨bj', c', hpopC, hcons⟩ := (hcn_gate bi c0).mp hval1; obtain ⟨hbj', htail⟩ := tokConsistentWith_popTokCtx hTv'_wf hpopC (shiftTokOracle Tv' bj σ) hcon0; have hσ0 : shiftTokOracle Tv' bj σ Tv' 0 = bj := by unfold shiftTokOracle; simp
    rw [hσ0] at hbj'; subst hbj'; rw [tailTokOracle_shiftTokOracle] at htail; exact ⟨c', htail, hcons⟩
  have hFanN : (⟨barrierPt (PosHomeo.comp v.fanWire em.weight.inv) (dupLamCount (FanStep.dupCommN em.weight :: v.tower)), (PosHomeo.comp v.fanWire em.weight.inv).fwd PosRat.one⟩ : FanIntv) = bwdIntv em.weight v.fanIntv := by change (⟨barrierPt (PosHomeo.comp v.fanWire em.weight.inv) v.dl, (PosHomeo.comp v.fanWire em.weight.inv).fwd PosRat.one⟩ : FanIntv) = _; exact fanIntv_dupCommN_eq_bwdIntv v.fanWire em.weight v.dl
  have hFanP : (⟨barrierPt (PosHomeo.comp u.fanWire em.weight) (dupLamCount (FanStep.dupCommP em.weight :: u.tower)), (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = mapIntv em.weight u.fanIntv := by change (⟨barrierPt (PosHomeo.comp u.fanWire em.weight) u.dl, (PosHomeo.comp u.fanWire em.weight).fwd PosRat.one⟩ : FanIntv) = _; exact fanIntv_dupCommP_eq_mapIntv u.fanWire em.weight u.dl
  have hfr := fresh4_id_nodup net G.freshWF uid vid (.negTag .dupNeg) (.negTag .dupNeg) (.posTag .dupPos) (.posTag .dupPos)
    v.origin v.origin u.origin u.origin (PosHomeo.comp v.fanWire em.weight.inv) (PosHomeo.comp v.fanWire em.weight.inv)
    (PosHomeo.comp u.fanWire em.weight) (PosHomeo.comp u.fanWire em.weight) v.baseJ v.baseJ u.baseJ u.baseJ
    (FanStep.dupCommN em.weight :: v.tower) (FanStep.dupCommN em.weight :: v.tower) (FanStep.dupCommP em.weight :: u.tower) (FanStep.dupCommP em.weight :: u.tower)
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
    contractSockets4Op_noSock wsComm (forall_cons8 (fun k hk => ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩) (fun k hk => ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩) (fun k hk => ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩) (fun k hk => ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩)
      (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hbw.noSock)
  have hWireLt := contractSockets4Op_wireLt wsComm (net.nextId + 4) (forall_cons8 ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩
    ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩ hbw.wireLt)
  have hPolW := contractSockets4Op_polWire wsComm pol' hNoSock (forall_cons8 ⟨(fun h => False.elim (h 0 rfl)), (fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl)⟩ ⟨(fun h => False.elim (h 1 rfl)), (fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl)⟩ ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl), (fun h => False.elim (h 2 rfl))⟩ ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl), (fun h => False.elim (h 3 rfl))⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new0]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new2]; rfl)⟩
    ⟨(fun _ => by dsimp only [pol']; rw [updateEp_new1]; rfl), (fun _ => by dsimp only [pol']; rw [updateEp_new3]; rfl)⟩ hbw.polWire)
  have hEff0 : eff' net.nextId = Iv' := (by unfold eff' updateEff; exact if_pos rfl); have hEff1 : eff' (net.nextId + 1) = Iv' := by unfold eff' updateEff; rw [if_neg (by omega), if_pos rfl]
  have hEff2 : eff' (net.nextId + 2) = Iu' := (by unfold eff' updateEff; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]); have hEff3 : eff' (net.nextId + 3) = Iu' := by unfold eff' updateEff; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hRM : ∀ (bi bj : Bool) σ, ∃ c, TokConsistentWith σ c ∧ G.U.Valid (if bi then .node uid .p2 else .node uid .p1) ((Tv', bj) :: mapTokCtx em.weight.inv c) := fun bi bj σ => by obtain ⟨c0, hcon0, hval0⟩ := hRealBranch bi bj (mapTokOracle em.weight σ); exact ⟨mapTokCtx em.weight c0, (tokConsistentWith_mapTokCtx em.weight σ c0).mp hcon0, by rw [mapTokCtx_bwd_fwd]; exact hval0⟩
  obtain ⟨G', hG'V, hG'E⟩ : ∃ G' : FanTokNetCert netC, G'.U.Valid = V' ∧ G'.U.eff = eff' := ⟨{
    freshWF := ⟨hfr.1, hfr.2, hNoSock, hWireLt⟩, pol := pol', polRoot := G.polRoot, polNode := forall_cons4 (fun _ => updateEp_new0 ..) (fun _ => updateEp_new1 ..) (fun _ => updateEp_new2 ..) (fun _ => updateEp_new3 ..) hold.polNode, polWire := hPolW
    U := {
      Valid := V', eff := eff'
      effWF := forall_cons4 (fun _ => by rw [hEff0]; exact mapIntv_wf em.weight.inv hvWF) (fun _ => by rw [hEff1]; exact mapIntv_wf em.weight.inv hvWF)
        (fun _ => by rw [hEff2]; exact mapIntv_wf em.weight huWF) (fun _ => by rw [hEff3]; exact mapIntv_wf em.weight huWF) hold.effWF
      wfCtx := hgp.wfCtx, swapClosed := hgp.swapClosed
      wireLaw := contractSockets4Op_tokWireLaw wsComm V' (forall_cons8 (fun c => by dsimp only [V']; rw [updateEp_new0, mapTokCtx_id]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new1, mapTokCtx_id]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new2, mapTokCtx_id]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new3, mapTokCtx_id]; rfl) (fun c => by dsimp only [V']; rw [updateEp_new0, updateEp_new2]; dsimp only [fcn0, fcp0]; rw [mapTokCtx_bwd_fwd])
        (fun c => by dsimp only [V']; rw [updateEp_new0, updateEp_new3]; dsimp only [fcn0, fcp1]; rw [mapTokCtx_bwd_fwd])
        (fun c => by dsimp only [V']; rw [updateEp_new1, updateEp_new2]; dsimp only [fcn1, fcp0]; rw [mapTokCtx_bwd_fwd])
        (fun c => by dsimp only [V']; rw [updateEp_new1, updateEp_new3]; dsimp only [fcn1, fcp1]; rw [mapTokCtx_bwd_fwd]) hbw.wireLaw)
      fanLaw := forall_cons4
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff0, hFanN]; dsimp only [V']; rw [updateEp_new0]; exact (hcn_gate false c).trans (exists_congr fun b => exists_congr fun c' => and_congr Iff.rfl (by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [updateEp_new0]))))
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff1, hFanN]; dsimp only [V']; rw [updateEp_new1]; exact (hcn_gate true c).trans (exists_congr fun b => exists_congr fun c' => and_congr Iff.rfl (by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [updateEp_new1]))))
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff2, hFanP]; dsimp only [V']; rw [updateEp_new2]; exact (hcp_gate false c).trans (exists_congr fun b => exists_congr fun c' => and_congr Iff.rfl (by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [updateEp_new2]))))
        (fun _ c => by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff3, hFanP]; dsimp only [V']; rw [updateEp_new3]; exact (hcp_gate true c).trans (exists_congr fun b => exists_congr fun c' => and_congr Iff.rfl (by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; rw [updateEp_new3])))) hold.fanLaw
      appLaw := forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hold.appLaw, lamLaw := forall_cons4 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) hold.lamLaw
      realizable := forall_cons4
        (fun sl σ => by dsimp only [V']; rw [updateEp_new0]; cases sl with | p0 => dsimp only [fcn0]; rw [← huid]; exact G.U.realizable u hu .p1 σ | p1 => exact hRealBranch false false σ | p2 => exact hRealBranch false true σ)
        (fun sl σ => by dsimp only [V']; rw [updateEp_new1]; cases sl with | p0 => dsimp only [fcn1]; rw [← huid]; exact G.U.realizable u hu .p2 σ | p1 => exact hRealBranch true false σ | p2 => exact hRealBranch true true σ)
        (fun sl σ => by dsimp only [V']; rw [updateEp_new2]; cases sl with | p0 => dsimp only [fcp0]; rw [← hvid]; exact G.U.realizable v hv .p1 σ | p1 => exact hRM false false σ | p2 => exact hRM true false σ)
        (fun sl σ => by dsimp only [V']; rw [updateEp_new3]; cases sl with | p0 => dsimp only [fcp1]; rw [← hvid]; exact G.U.realizable v hv .p2 σ | p1 => exact hRM false true σ | p2 => exact hRM true true σ) hold.realizable
    }
  }, rfl, rfl⟩
  let simEp : PortEndpoint → PortEndpoint
    | .sock 0 => .node uid .p1 | .sock 1 => .node uid .p2 | .sock 2 => .node vid .p1 | .sock 3 => .node vid .p2
    | .node id sl => if id = net.nextId then .node uid .p1 else if id = net.nextId + 1 then .node uid .p2
                     else if id = net.nextId + 2 then .node vid .p1 else if id = net.nextId + 3 then .node vid .p2 else .node id sl
    | ep => ep
  let simCtx : PortEndpoint → TokCtx → TokCtx
    | .node id sl, c => if id = net.nextId ∨ id = net.nextId + 1 then match sl with | .p0 => c | .p1 => (Tv', false) :: c | .p2 => (Tv', true) :: c else if id = net.nextId + 2 ∨ id = net.nextId + 3 then match sl with | .p0 => c | .p1 => (Tu', false) :: c | .p2 => (Tu', true) :: c else c
    | _, c => c
  have hSimOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl := fun id hlt sl => by dsimp only [simEp]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hSimOldCtx : ∀ id < net.nextId, ∀ sl c, simCtx (.node id sl) c = c := fun id hlt sl c => by dsimp only [simCtx]; rw [if_neg (by omega), if_neg (by omega)]
  have hEp0 : ∀ sl, simEp (.node net.nextId sl) = .node uid .p1 := fun _ => by dsimp only [simEp]; rw [if_pos rfl]
  have hEp1 : ∀ sl, simEp (.node (net.nextId + 1) sl) = .node uid .p2 := fun _ => by dsimp only [simEp]; rw [if_neg (by omega), if_pos rfl]
  have hEp2 : ∀ sl, simEp (.node (net.nextId + 2) sl) = .node vid .p1 := fun _ => by dsimp only [simEp]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hEp3 : ∀ sl, simEp (.node (net.nextId + 3) sl) = .node vid .p2 := fun _ => by dsimp only [simEp]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hCx0 : ∀ sl c, simCtx (.node net.nextId sl) c = match sl with | .p0 => c | .p1 => (Tv', false) :: c | .p2 => (Tv', true) :: c := fun _ _ => by dsimp only [simCtx]; rw [if_pos (Or.inl rfl)]
  have hCx1 : ∀ sl c, simCtx (.node (net.nextId + 1) sl) c = match sl with | .p0 => c | .p1 => (Tv', false) :: c | .p2 => (Tv', true) :: c := fun _ _ => by dsimp only [simCtx]; rw [if_pos (Or.inr rfl)]
  have hCx2 : ∀ sl c, simCtx (.node (net.nextId + 2) sl) c = match sl with | .p0 => c | .p1 => (Tu', false) :: c | .p2 => (Tu', true) :: c := fun _ _ => by dsimp only [simCtx]; rw [if_neg (by omega), if_pos (Or.inl rfl)]
  have hCx3 : ∀ sl c, simCtx (.node (net.nextId + 3) sl) c = match sl with | .p0 => c | .p1 => (Tu', false) :: c | .p2 => (Tu', true) :: c := fun _ _ => by dsimp only [simCtx]; rw [if_neg (by omega), if_pos (Or.inr rfl)]
  have hSimSwap : ∀ ep c1 c2, TokSwapEquiv c1 c2 → TokSwapEquiv (simCtx ep c1) (simCtx ep c2) := by
    intro ep c1 c2 hsw; cases ep with | root | sock _ => exact hsw | node id sl =>
      dsimp only [simCtx]; split; (cases sl; exact hsw; exact tokSwapEquiv_cons _ hsw; exact tokSwapEquiv_cons _ hsw)
      split; (cases sl; exact hsw; exact tokSwapEquiv_cons _ hsw; exact tokSwapEquiv_cons _ hsw); exact hsw
  have hSimCP : ∀ (bi bj : Bool) (c : TokCtx), G.U.Valid (if bi then .node uid .p2 else .node uid .p1) ((Tv', bj) :: mapTokCtx em.weight.inv c) → G.U.Valid (if bj then .node vid .p2 else .node vid .p1) ((Tu', bi) :: c) := fun bi bj c hc => (hcp_gate bj ((Tu', bi) :: c)).mpr ⟨bi, c, PopTokCtx.here c, hc⟩
  have hSimValid : ∀ ep c, V' ep c → G.U.Valid (simEp ep) (simCtx ep c) := by
    intro ep c hc; cases ep with
    | root => exact hc
    | sock k => match k with | 0 | 1 | 2 | 3 | _ + 4 => exact hc
    | node id sl =>
      rcases Decidable.em (id = net.nextId) with rfl | h0; · dsimp only [V'] at hc; rw [updateEp_new0] at hc; rw [hEp0, hCx0]; cases sl <;> exact hc
      · rcases Decidable.em (id = net.nextId + 1) with rfl | h1; · dsimp only [V'] at hc; rw [updateEp_new1] at hc; rw [hEp1, hCx1]; cases sl <;> exact hc
        · rcases Decidable.em (id = net.nextId + 2) with rfl | h2; · dsimp only [V'] at hc; rw [updateEp_new2] at hc; rw [hEp2, hCx2]; cases sl with | p0 => exact hc | p1 => exact hSimCP false false c hc | p2 => exact hSimCP true false c hc
          · rcases Decidable.em (id = net.nextId + 3) with rfl | h3; · dsimp only [V'] at hc; rw [updateEp_new3] at hc; rw [hEp3, hCx3]; cases sl with | p0 => exact hc | p1 => exact hSimCP false true c hc | p2 => exact hSimCP true true c hc
            · dsimp only [V', updateEp, simEp, simCtx] at hc ⊢; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3] at hc; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg (by omega), if_neg (by omega)]; exact hc
  have hOldAll := nbH1_old_lam_of_sim C G' uid vid simEp simCtx hSimOldEp hSimOldCtx
    (fun id hlt sl c hc => by rw [hG'V] at hc; dsimp only [V'] at hc; rw [updateEp_old _ _ _ _ _ _ _ _ hlt] at hc; exact hc)
    (fun nd hnd hndt => by rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases hndt; cases hndt; cases hndt; cases hndt; have hnd0 := (List.mem_filter.mp h4).1; exact ⟨nd, hnd0, hndt, hSimOldEp nd.id (G.freshWF.idLt nd hnd0) .p2, fun _ => rfl, fun h => False.elim (Nat.not_le_of_gt (G.freshWF.idLt nd hnd0) h)⟩)
    (fun L hLr hLt => by
      have hL := (List.mem_filter.mp hLr).1; have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      have hCross : ∀ (bi bj : Bool) (c : TokCtx), G.U.Valid (if bi then .node uid .p2 else .node uid .p1) ((Tv', bj) :: c) → ∃ W, PointwiseEq W em.weight ∧ FanPathAvoid net G (.node L.id .p2) (if bi then .node uid .p2 else .node uid .p1) ((Tv', bj) :: c) (if bj then .node vid .p2 else .node vid .p1) ((Tu', bi) :: mapTokCtx em.weight c) W := by
        intro bi bj c hc
        have h1s : FanStepEdge net G (if bi then .node uid .p2 else .node uid .p1) ((Tv', bj) :: c) (.node uid .p0) ((Tu, bi) :: (Tv', bj) :: c) PosHomeo.id := by
          cases bi; { simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢; dsimp only [Tu, Iu]; rw [← huid]; exact FanStepEdge.dupPos u hu hut false (PopTokCtx.here ((Tv', bj) :: c)) (by rw [huid]; exact hc) }; { simp only [↓reduceIte] at hc ⊢; dsimp only [Tu, Iu]; rw [← huid]; exact FanStepEdge.dupPos u hu hut true (PopTokCtx.here ((Tv', bj) :: c)) (by rw [huid]; exact hc) }
        have hvu0 : G.U.Valid (.node uid .p0) ((Tu, bi) :: (Tv', bj) :: c) := (hUGate _).mpr ⟨bi, (Tv', bj) :: c, PopTokCtx.here _, hc⟩; have hvv0 : G.U.Valid (.node vid .p0) ((Tu', bi) :: (Tv, bj) :: mapTokCtx em.weight c) := by have h := (hmLaw _).mp hvu0; change G.U.Valid (.node vid .p0) ((Tu', bi) :: (mapTok em.weight Tv', bj) :: mapTokCtx em.weight c) at h; rwa [mapTok_bwdTok] at h
        have h2s : FanStepEdge net G (.node uid .p0) ((Tu, bi) :: (Tv', bj) :: c) (.node vid .p0) ((Tu', bi) :: (Tv, bj) :: mapTokCtx em.weight c) em.weight := by have he := FanStepEdge.wire em hem ((Tu, bi) :: (Tv', bj) :: c) (hmsrc ▸ hvu0); rw [hmsrc, hmdst] at he; change FanStepEdge net G _ _ _ ((Tu', bi) :: (mapTok em.weight Tv', bj) :: mapTokCtx em.weight c) _ at he; rwa [mapTok_bwdTok] at he
        have h3s : FanStepEdge net G (.node vid .p0) ((Tu', bi) :: (Tv, bj) :: mapTokCtx em.weight c) (if bj then .node vid .p2 else .node vid .p1) ((Tu', bi) :: mapTokCtx em.weight c) PosHomeo.id := by
          cases bj; { simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [Tv, Iv]; rw [← hvid]; exact FanStepEdge.dupNeg v hv hvt false (by rw [hvid]; exact PopTokCtx.skip Tu' bi (tokDisj_symm hDisj') (PopTokCtx.here (mapTokCtx em.weight c))) (by rw [hvid]; exact hvv0) }; { simp only [↓reduceIte]; dsimp only [Tv, Iv]; rw [← hvid]; exact FanStepEdge.dupNeg v hv hvt true (by rw [hvid]; exact PopTokCtx.skip Tu' bi (tokDisj_symm hDisj') (PopTokCtx.here (mapTokCtx em.weight c))) (by rw [hvid]; exact hvv0) }
        have hne1 : (if bi then PortEndpoint.node uid .p2 else .node uid .p1) ≠ .node L.id .p2 := by cases bi; intro h; injection h with _ hsl; cases hsl; intro h; injection h with hi _; exact hLne.1 hi.symm
        exact ⟨PosHomeo.comp PosHomeo.id (PosHomeo.comp em.weight (PosHomeo.comp PosHomeo.id PosHomeo.id)), fun _ => rfl, FanPathAvoid.step hne1 h1s (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) h2s (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) h3s (FanPathAvoid.refl _ _)))⟩
      have hWireSim : ∀ e ∈ contractSockets4Op wsComm, WireSim G (.node L.id .p2) V' simEp simCtx e.src e.dst e.weight := by
        apply contractSockets4Op_wireSim G (.node L.id .p2) V' simEp simCtx wsComm; apply forall_cons8; { exact ⟨fun c hc => by dsimp only [V']; rw [updateEp_new0, mapTokCtx_id]; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [hEp0, hCx0, mapTokCtx_id]; exact FanPathAvoid.refl (.node uid .p1) c⟩⟩ }; { exact ⟨fun c hc => by dsimp only [V']; rw [updateEp_new1, mapTokCtx_id]; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [hEp1, hCx1, mapTokCtx_id]; exact FanPathAvoid.refl (.node uid .p2) c⟩⟩ }
        { exact ⟨fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new2] at hc; rw [mapTokCtx_id]; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [hEp2, hCx2, mapTokCtx_id]; exact FanPathAvoid.refl (.node vid .p1) c⟩⟩ }; { exact ⟨fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new3] at hc; rw [mapTokCtx_id]; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by simp only [hEp3, hCx3, mapTokCtx_id]; exact FanPathAvoid.refl (.node vid .p2) c⟩⟩ }
        · exact ⟨fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new0] at hc; rw [updateEp_new2]; dsimp only [fcp0]; rw [mapTokCtx_bwd_fwd]; exact hc, fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new0] at hc; simp only [hEp0, hEp2, hCx0, hCx2]; exact hCross false false c hc⟩
        · exact ⟨fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new0] at hc; rw [updateEp_new3]; dsimp only [fcp1]; rw [mapTokCtx_bwd_fwd]; exact hc, fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new0] at hc; simp only [hEp0, hEp3, hCx0, hCx3]; exact hCross false true c hc⟩
        · exact ⟨fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new1] at hc; rw [updateEp_new2]; dsimp only [fcp0]; rw [mapTokCtx_bwd_fwd]; exact hc, fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new1] at hc; simp only [hEp1, hEp2, hCx1, hCx2]; exact hCross true false c hc⟩
        · exact ⟨fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new1] at hc; rw [updateEp_new3]; dsimp only [fcp1]; rw [mapTokCtx_bwd_fwd]; exact hc, fun c hc => by dsimp only [V'] at hc ⊢; rw [updateEp_new1] at hc; simp only [hEp1, hEp3, hCx1, hCx3]; exact hCross true true c hc⟩
        · exact baseWires_wireSim G uid vid hL hLt V' simEp simCtx (fun ep hns hlt => ⟨simEp_detachAux4_std uid vid net.nextId simEp rfl rfl rfl rfl rfl hSimOldEp ep hns hlt, simCtx_detachAux4_std uid vid net.nextId simCtx (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hSimOldCtx ep hns hlt, fun c => by dsimp only [V']; rw [updateEp_detachAux4 G.U.Valid uid vid net.nextId fcn0 fcn1 fcp0 fcp1 ep hns hlt]⟩)
      intro ep1 c1 ep2 c2 w hne hs
      have hsimNe : simEp ep1 ≠ .node L.id .p2 := by intro heq; cases ep1 with | root => cases heq | sock k => exact sock4_ne_node hLne simEp rfl rfl rfl rfl (fun k hk => by rcases k with _ | _ | _ | _ | k; omega; omega; omega; omega; rfl) k heq | node id sl => dsimp only [simEp] at heq; split at heq; cases heq; split at heq; (injection heq with hi _; exact hLne.1 hi.symm); split at heq; cases heq; split at heq; (injection heq with hi _; exact hLne.2 hi.symm); exact hne heq
      cases hs with
      | wire e he _ hval => exact (hWireSim e he).2 c1 (by rw [hG'V] at hval; exact hval) | swap _ hval hsw => exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step hsimNe (FanStepEdge.swap (simEp ep1) (hSimValid ep1 _ (by rw [hG'V] at hval; exact hval)) (hSimSwap ep1 _ _ hsw)) (FanPathAvoid.refl _ _)⟩
      | app0 nd hnd ht _ hval => rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht; cases ht; exact sim_old_app0 hSimOldEp hSimOldCtx h4 ht (by rw [hG'V] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ (G.freshWF.idLt nd (List.mem_filter.mp h4).1)] at hval; exact hval)
      | app1 nd hnd ht _ hval => rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht; cases ht; exact sim_old_app1 hSimOldEp hSimOldCtx h4 ht (by rw [hG'V] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ (G.freshWF.idLt nd (List.mem_filter.mp h4).1)] at hval; exact hval)
      | lamOut nd hnd ht _ hval => rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht; cases ht; cases ht; exact sim_old_lamOut hSimOldEp hSimOldCtx h4 ht hsimNe (by rw [hG'V] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ (G.freshWF.idLt nd (List.mem_filter.mp h4).1)] at hval; exact hval)
      | dupPos nd hnd ht b hpop hval =>
        rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4; cases ht; cases ht
        · rw [hG'E] at hpop; rw [hG'V] at hval; have htok : (⟨OpNode.fanIntv ⟨net.nextId + 2, .posTag .dupPos, u.origin, PosHomeo.comp u.fanWire em.weight, u.baseJ, FanStep.dupCommP em.weight :: u.tower⟩, eff' (net.nextId + 2)⟩ : FanTok) = Tu' := by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff2, hFanP]; rfl
          have hsw := tokSwapEquiv_symm (tokSwapEquiv_of_popTokCtx (htok ▸ hpop)); cases b
          · have hvS := hSimValid (.node (net.nextId + 2) .p1) _ hval; simp only [hEp2, hCx2] at hvS; refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte, hEp2, hCx2]; exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.swap (.node vid .p1) hvS hsw) (FanPathAvoid.refl _ _)
          · have hvS := hSimValid (.node (net.nextId + 2) .p2) _ hval; simp only [hEp2, hCx2] at hvS; refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [↓reduceIte, hEp2, hCx2]; exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.swap (.node vid .p1) hvS hsw) (FanPathAvoid.refl _ _)
        · rw [hG'E] at hpop; rw [hG'V] at hval; have htok : (⟨OpNode.fanIntv ⟨net.nextId + 3, .posTag .dupPos, u.origin, PosHomeo.comp u.fanWire em.weight, u.baseJ, FanStep.dupCommP em.weight :: u.tower⟩, eff' (net.nextId + 3)⟩ : FanTok) = Tu' := by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff3, hFanP]; rfl
          have hsw := tokSwapEquiv_symm (tokSwapEquiv_of_popTokCtx (htok ▸ hpop))
          have hneV2 : PortEndpoint.node vid .p2 ≠ .node L.id .p2 := fun h => by injection h with hi _; exact hLne.2 hi.symm
          cases b
          · have hvS := hSimValid (.node (net.nextId + 3) .p1) _ hval; simp only [hEp3, hCx3] at hvS; refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte, hEp3, hCx3]; exact FanPathAvoid.step hneV2 (FanStepEdge.swap (.node vid .p2) hvS hsw) (FanPathAvoid.refl _ _)
          · have hvS := hSimValid (.node (net.nextId + 3) .p2) _ hval; simp only [hEp3, hCx3] at hvS; refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [↓reduceIte, hEp3, hCx3]; exact FanPathAvoid.step hneV2 (FanStepEdge.swap (.node vid .p2) hvS hsw) (FanPathAvoid.refl _ _)
        · have hlt := G.freshWF.idLt nd (List.mem_filter.mp h4).1; rw [hG'E] at hpop; dsimp only [eff'] at hpop; rw [updateEff_old G.U.eff net.nextId Iv' Iv' Iu' Iu' hlt] at hpop; exact sim_old_dupPos hSimOldEp hSimOldCtx h4 ht b hsimNe hpop (by rw [hG'V] at hval; cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ hlt] at hval; exact hval))
      | dupNeg nd hnd ht b hpop hval =>
        rcases mem_cons4 hnd with rfl | rfl | rfl | rfl | h4
        · rw [hG'E] at hpop; rw [hG'V] at hval; have htok : (⟨OpNode.fanIntv ⟨net.nextId, .negTag .dupNeg, v.origin, PosHomeo.comp v.fanWire em.weight.inv, v.baseJ, FanStep.dupCommN em.weight :: v.tower⟩, eff' net.nextId⟩ : FanTok) = Tv' := by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff0, hFanN]; rfl
          have hsw := tokSwapEquiv_of_popTokCtx (htok ▸ hpop); have hvS := hSimValid (.node net.nextId .p0) _ hval; simp only [hEp0, hCx0] at hvS; cases b
          { refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte, hEp0, hCx0]; exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.swap (.node uid .p1) hvS hsw) (FanPathAvoid.refl _ _) }; { refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [↓reduceIte, hEp0, hCx0]; exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.swap (.node uid .p1) hvS hsw) (FanPathAvoid.refl _ _) }
        · rw [hG'E] at hpop; rw [hG'V] at hval; have htok : (⟨OpNode.fanIntv ⟨net.nextId + 1, .negTag .dupNeg, v.origin, PosHomeo.comp v.fanWire em.weight.inv, v.baseJ, FanStep.dupCommN em.weight :: v.tower⟩, eff' (net.nextId + 1)⟩ : FanTok) = Tv' := by dsimp only [OpNode.fanIntv, OpNode.betaPt, OpNode.fanPt, OpNode.dl]; rw [hEff1, hFanN]; rfl
          have hsw := tokSwapEquiv_of_popTokCtx (htok ▸ hpop); have hvS := hSimValid (.node (net.nextId + 1) .p0) _ hval; simp only [hEp1, hCx1] at hvS
          have hneU2 : PortEndpoint.node uid .p2 ≠ .node L.id .p2 := fun h => by injection h with hi _; exact hLne.1 hi.symm
          cases b; { refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte, hEp1, hCx1]; exact FanPathAvoid.step hneU2 (FanStepEdge.swap (.node uid .p2) hvS hsw) (FanPathAvoid.refl _ _) }; { refine ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, ?_⟩; simp only [↓reduceIte, hEp1, hCx1]; exact FanPathAvoid.step hneU2 (FanStepEdge.swap (.node uid .p2) hvS hsw) (FanPathAvoid.refl _ _) }
        · cases ht
        · cases ht
        · have hlt := G.freshWF.idLt nd (List.mem_filter.mp h4).1; rw [hG'E] at hpop; dsimp only [eff'] at hpop; rw [updateEff_old G.U.eff net.nextId Iv' Iv' Iu' Iu' hlt] at hpop
          exact sim_old_dupNeg hSimOldEp hSimOldCtx h4 ht b hpop (by rw [hG'V] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ hlt] at hval; exact hval))
  exact ⟨⟨G', {
    geOne := fun L hL hLt => by rcases mem_cons4 hL with rfl | rfl | rfl | rfl | h4; cases hLt; cases hLt; cases hLt; cases hLt; exact (hOldAll L h4 hLt).1
    innerTwo := fun L hL hLt => by rcases mem_cons4 hL with rfl | rfl | rfl | rfl | h4; cases hLt; cases hLt; cases hLt; cases hLt; exact (hOldAll L h4 hLt).2.1
    lamLoop := fun L hL hLt => by rcases mem_cons4 hL with rfl | rfl | rfl | rfl | h4; cases hLt; cases hLt; cases hLt; cases hLt; exact (hOldAll L h4 hLt).2.2
  }⟩⟩
private theorem nonBeta8_global_PN (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (C : GlobalNBH1NetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v) (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em) (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg) : GlobalNBH1NetInv (stepOpNet bridgeOf net uid vid).1 := by
  rcases Decidable.em (em.weight.fwd u.fanPt = v.fanPt) with hann | hann
  { exact nonBeta8_global_PN_ann bridgeOf C uid vid u v em hfu hfv hfm hut hvt hann }; { exact nonBeta8_global_PN_comm bridgeOf C uid vid u v em hfu hfv hfm hut hvt hann }
/-- **ALL `8 / 9` `NonBeta` S8S10 RULES PRESERVE `GlobalNBH1NetInv` — 100% UNCONDITIONALLY!**
    Covers `era`×5 (`+_-`, `+_A`, `+_N`, `L_-`, `P_-`), `LN`, `PA`, and `PN` (`dup_ann` & `dup_comm`),
    for EVERY `bridgeOf`! -/
theorem theorem_stepOpNet_nonBeta8_preserves_globalNBH1NetInv (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (hC : GlobalNBH1NetInv net) (uid vid : Nat) (hNoBeta : IsNonBetaStep net uid vid) : GlobalNBH1NetInv (stepOpNet bridgeOf net uid vid).1 := by
  rcases hC with ⟨C⟩; let G := C.all9
  have hfall : GlobalNBH1NetInv { net with wires := contractSockets4Op net.wires } := by
    have hNoSock : ∀ e ∈ contractSockets4Op net.wires, ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k := contractSockets4Op_noSock _ (fun e he k _ => G.freshWF.noSock e he k)
    obtain ⟨G', hG'V, hG'E⟩ : ∃ G' : FanTokNetCert { net with wires := contractSockets4Op net.wires }, G'.U.Valid = G.U.Valid ∧ G'.U.eff = G.U.eff := ⟨{
      freshWF := ⟨G.freshWF.idLt, G.freshWF.nodup, hNoSock, contractSockets4Op_wireLt _ _ G.freshWF.wireLt⟩, pol := G.pol, polRoot := G.polRoot, polNode := G.polNode, polWire := contractSockets4Op_polWire _ G.pol hNoSock (fun e he => ⟨fun _ => (G.polWire e he).1, fun _ => (G.polWire e he).2⟩), U := ⟨G.U.Valid, G.U.eff, G.U.effWF, G.U.wfCtx, G.U.swapClosed, contractSockets4Op_tokWireLaw _ _ G.U.wireLaw, G.U.fanLaw, G.U.appLaw, G.U.lamLaw, G.U.realizable⟩
    }, rfl, rfl⟩
    have hSimFall : ∀ L ∈ net.nodes, L.tag = .posTag .lam → ∀ ep1 c1 ep2 c2 w, ep1 ≠ .node L.id .p2 → FanStepEdge { net with wires := contractSockets4Op net.wires } G' ep1 c1 ep2 c2 w →
        ∃ W, PointwiseEq W w ∧ FanPathAvoid net G (.node L.id .p2) ep1 c1 ep2 c2 W := by
      intro L hL hLt; have hws : ∀ e ∈ contractSockets4Op net.wires, WireSim G (.node L.id .p2) G.U.Valid (fun ep => ep) (fun _ c => c) e.src e.dst e.weight := contractSockets4Op_wireSim G (.node L.id .p2) G.U.Valid (fun ep => ep) (fun _ c => c) net.wires (fun e he => ⟨fun c hc => (G.U.wireLaw e he c).mp hc, fun c hc => ⟨PosHomeo.comp e.weight PosHomeo.id, fun _ => rfl, FanPathAvoid.step (wire_src_ne_lam_p2 G hL hLt he) (FanStepEdge.wire e he c hc) (FanPathAvoid.refl _ _)⟩⟩)
      intro ep1 c1 ep2 c2 w hne hs; cases hs with
      | wire e he _ hval => exact (hws e he).2 c1 (by rw [hG'V] at hval; exact hval) | swap _ hval hsw => exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step hne (FanStepEdge.swap ep1 (by rw [hG'V] at hval; exact hval) hsw) (FanPathAvoid.refl _ _)⟩ | app0 nd hnd ht _ hval => exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step hne (@FanStepEdge.app0 net G nd hnd ht c1 (by rw [hG'V] at hval; exact hval)) (FanPathAvoid.refl _ _)⟩
      | app1 nd hnd ht _ hval => exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step hne (@FanStepEdge.app1 net G nd hnd ht c1 (by rw [hG'V] at hval; exact hval)) (FanPathAvoid.refl _ _)⟩ | lamOut nd hnd ht _ hval => exact ⟨PosHomeo.comp genX PosHomeo.id, fun _ => rfl, FanPathAvoid.step hne (@FanStepEdge.lamOut net G nd hnd ht c2 (by rw [hG'V] at hval; exact hval)) (FanPathAvoid.refl _ _)⟩
      | dupPos nd hnd ht b hpop hval => exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step hne (@FanStepEdge.dupPos net G nd hnd ht b _ _ (by rw [hG'E] at hpop; exact hpop) (by rw [hG'V] at hval; exact hval)) (FanPathAvoid.refl _ _)⟩ | dupNeg nd hnd ht b hpop hval => exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step hne (@FanStepEdge.dupNeg net G nd hnd ht b _ _ (by rw [hG'E] at hpop; exact hpop) (by rw [hG'V] at hval; exact hval)) (FanPathAvoid.refl _ _)⟩
    exact ⟨⟨G', {
      geOne := fun L hL hLt c1 ep c2 W hv1 hp => by obtain ⟨W0, heq, hp0⟩ := fanPathAvoid_simulate (fun ep => ep) (fun _ c => c) (hSimFall L hL hLt) hp; rw [← heq PosRat.one]; exact C.nbH1.geOne L hL hLt c1 ep c2 W0 (by rw [hG'V] at hv1; exact hv1) hp0
      innerTwo := fun L hL hLt u hu hut hune c1 c2 W hv1 hp => by obtain ⟨W0, heq, hp0⟩ := fanPathAvoid_simulate (fun ep => ep) (fun _ c => c) (hSimFall L hL hLt) hp; rw [← heq PosRat.one]; exact C.nbH1.innerTwo L hL hLt u hu hut hune c1 c2 W0 (by rw [hG'V] at hv1; exact hv1) hp0
      lamLoop := fun L hL hLt c1 c2 W hv1 hp => by obtain ⟨W0, heq, hp0⟩ := fanPathAvoid_simulate (fun ep => ep) (fun _ c => c) (hSimFall L hL hLt) hp; obtain ⟨hok, hsw⟩ := C.nbH1.lamLoop L hL hLt c1 c2 W0 (by rw [hG'V] at hv1; exact hv1) hp0; exact ⟨h1Ok_of_pointwiseEq heq hok, hsw⟩
    }⟩⟩
  unfold stepOpNet stepOpStage1; cases hfu : findOpNode net.nodes uid with
  | none => exact hfall
  | some u =>
    cases hfv : findOpNode net.nodes vid with
    | none => exact hfall
    | some v =>
      cases hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
      | none => exact hfall
      | some em =>
        dsimp only; obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv; let dF : PortSlot → TokCtx → Prop := fun _ => G.U.Valid .root; let dP : PortSlot → Bool := fun _ => false; let uE := FanIntv.unit
        have h2era : ∀ (tg1 tg2 : NodeTag), ¬ isFanTag tg1 → ¬ isFanTag tg2 → tg1 ≠ .negTag .app → tg2 ≠ .negTag .app → tg1 ≠ .posTag .lam → tg2 ≠ .posTag .lam → ∀ (ep1 ep2 sk1 sk2 : PortEndpoint) (w1_dir w2_dir : Bool), (∀ σ, ∃ c, TokConsistentWith σ c ∧ G.U.Valid ep1 c) → (∀ σ, ∃ c, TokConsistentWith σ c ∧ G.U.Valid ep2 c) → isPosPort tg1 .p0 = !w1_dir → isPosPort tg2 .p0 = !w2_dir → (∀ L ∈ removeOpNodes uid vid net.nodes, ep1 ≠ .node L.id .p2 ∧ ep2 ≠ .node L.id .p2) →
            ((sk1 = .sock 0 ∧ ep1 = .node uid .p1) ∨ (sk1 = .sock 1 ∧ ep1 = .node uid .p2) ∨ (sk1 = .sock 2 ∧ ep1 = .node vid .p1) ∨ (sk1 = .sock 3 ∧ ep1 = .node vid .p2)) → ((sk2 = .sock 0 ∧ ep2 = .node uid .p1) ∨ (sk2 = .sock 1 ∧ ep2 = .node uid .p2) ∨ (sk2 = .sock 2 ∧ ep2 = .node vid .p1) ∨ (sk2 = .sock 3 ∧ ep2 = .node vid .p2)) → GlobalNBH1NetInv ⟨⟨net.nextId, tg1, 0, PosHomeo.id, 0, []⟩ :: ⟨net.nextId + 1, tg2, 0, PosHomeo.id, 0, []⟩ :: removeOpNodes uid vid net.nodes, contractSockets4Op ((if w1_dir then ⟨sk1, .node net.nextId .p0, PosHomeo.id⟩ else ⟨.node net.nextId .p0, sk1, PosHomeo.id⟩) :: (if w2_dir then ⟨sk2, .node (net.nextId + 1) .p0, PosHomeo.id⟩ else ⟨.node (net.nextId + 1) .p0, sk2, PosHomeo.id⟩) :: remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)), net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩ := by
          intro tg1 tg2 hF1 hF2 hA1 hA2 hL1 hL2 ep1 ep2 sk1 sk2 w1_dir w2_dir hR1 hR2 hpol1 hpol2 hepNe hsk1 hsk2; let V' := updateEp G.U.Valid uid vid net.nextId (fun _ => G.U.Valid ep1) (fun _ => G.U.Valid ep2) dF dF; let eff' := updateEff G.U.eff net.nextId uE uE uE uE; let pol' := updateEp G.pol uid vid net.nextId (isPosPort tg1) (isPosPort tg2) dP dP; have hbw := baseWires_tokLaws net G uid vid 2 (fun _ => G.U.Valid ep1) (fun _ => G.U.Valid ep2) dF dF (isPosPort tg1) (isPosPort tg2) dP dP
          have hold := oldNodes_tokLaws net G uid vid (fun _ => G.U.Valid ep1) (fun _ => G.U.Valid ep2) dF dF uE uE uE uE (isPosPort tg1) (isPosPort tg2) dP dP
          have hgp := updateEp_tokProps G uid vid (fun _ => G.U.Valid ep1) (fun _ => G.U.Valid ep2) dF dF (fun _ => G.U.wfCtx ep1) (fun _ => G.U.wfCtx ep2) (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root)
            (fun _ => G.U.swapClosed ep1) (fun _ => G.U.swapClosed ep2) (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root)
          have hV1s : V' sk1 = G.U.Valid ep1 := by rcases hsk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          have hV2s : V' sk2 = G.U.Valid ep2 := by rcases hsk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          have hk1 : ∃ k, sk1 = .sock k ∧ k < 4 := by rcases hsk1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ⟨0, rfl, by decide⟩; exact ⟨1, rfl, by decide⟩; exact ⟨2, rfl, by decide⟩; exact ⟨3, rfl, by decide⟩
          have hk2 : ∃ k, sk2 = .sock k ∧ k < 4 := by rcases hsk2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ⟨0, rfl, by decide⟩; exact ⟨1, rfl, by decide⟩; exact ⟨2, rfl, by decide⟩; exact ⟨3, rfl, by decide⟩
          rcases hk1 with ⟨k1, hsk1', hk1Lt⟩; rcases hk2 with ⟨k2, hsk2', hk2Lt⟩
          let wsEra : List OpWire :=
            (if w1_dir then ⟨sk1, .node net.nextId .p0, PosHomeo.id⟩ else ⟨.node net.nextId .p0, sk1, PosHomeo.id⟩) ::
            (if w2_dir then ⟨sk2, .node (net.nextId + 1) .p0, PosHomeo.id⟩ else ⟨.node (net.nextId + 1) .p0, sk2, PosHomeo.id⟩) ::
            remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
          let netEra : OpNet := ⟨⟨net.nextId, tg1, 0, PosHomeo.id, 0, []⟩ :: ⟨net.nextId + 1, tg2, 0, PosHomeo.id, 0, []⟩ :: removeOpNodes uid vid net.nodes, contractSockets4Op wsEra, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩
          have hNoSock : ∀ e ∈ contractSockets4Op wsEra, ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
            contractSockets4Op_noSock wsEra (fun e he k hk => by
              rcases List.mem_cons.mp he with rfl | h1
              · cases w1_dir
                { exact ⟨(by intro h; cases h), (by rw [hsk1']; intro h; cases h; omega)⟩ }; { exact ⟨(by rw [hsk1']; intro h; cases h; omega), (by intro h; cases h)⟩ }
              · rcases List.mem_cons.mp h1 with rfl | h2
                · cases w2_dir
                  { exact ⟨(by intro h; cases h), (by rw [hsk2']; intro h; cases h; omega)⟩ }; { exact ⟨(by rw [hsk2']; intro h; cases h; omega), (by intro h; cases h)⟩ }
                · exact hbw.noSock e h2 k hk)
          obtain ⟨G', hG'V, hG'E⟩ : ∃ G' : FanTokNetCert netEra, G'.U.Valid = V' ∧ G'.U.eff = eff' := ⟨{
            freshWF := ⟨fun nd hnd => by dsimp only [netEra]; rcases List.mem_cons.mp hnd with rfl | h1; dsimp only; omega; rcases List.mem_cons.mp h1 with rfl | h2; dsimp only; omega; have := G.freshWF.idLt nd (List.mem_filter.mp h2).1; omega,
              fun a ha b hb heq => by
                rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
                · rfl
                · rcases List.mem_cons.mp hb1 with rfl | hb2; (dsimp only at heq; exfalso; omega); (have := G.freshWF.idLt b (List.mem_filter.mp hb2).1; dsimp only at heq; exfalso; omega)
                · rcases List.mem_cons.mp ha1 with rfl | ha2; (dsimp only at heq; exfalso; omega); (have := G.freshWF.idLt a (List.mem_filter.mp ha2).1; dsimp only at heq; exfalso; omega)
                · rcases List.mem_cons.mp ha1 with rfl | ha2 <;> rcases List.mem_cons.mp hb1 with rfl | hb2
                  { rfl }; { have := G.freshWF.idLt b (List.mem_filter.mp hb2).1; dsimp only at heq; exfalso; omega }; { have := G.freshWF.idLt a (List.mem_filter.mp ha2).1; dsimp only at heq; exfalso; omega }
                  · exact G.freshWF.nodup a (List.mem_filter.mp ha2).1 b (List.mem_filter.mp hb2).1 heq,
              hNoSock, contractSockets4Op_wireLt wsEra (net.nextId + 2) (fun e he => by
                rcases List.mem_cons.mp he with rfl | h1
                · cases w1_dir
                  { exact ⟨(by intro id sl h; cases h; omega), (by rw [hsk1']; intro id sl h; cases h)⟩ }; { exact ⟨(by rw [hsk1']; intro id sl h; cases h), (by intro id sl h; cases h; omega)⟩ }
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · cases w2_dir
                    { exact ⟨(by intro id sl h; cases h; omega), (by rw [hsk2']; intro id sl h; cases h)⟩ }; { exact ⟨(by rw [hsk2']; intro id sl h; cases h), (by intro id sl h; cases h; omega)⟩ }
                  · exact hbw.wireLt e h2)⟩
            pol := pol', polRoot := G.polRoot
            polNode := fun nd hnd sl => by rcases List.mem_cons.mp hnd with rfl | h1; exact updateEp_new0 ..; rcases List.mem_cons.mp h1 with rfl | h2; exact updateEp_new1 ..; exact hold.polNode nd h2 sl
            polWire := contractSockets4Op_polWire _ pol' hNoSock (fun e he => by
              rcases List.mem_cons.mp he with rfl | h1
              · cases w1_dir <;> simp only [Bool.false_eq_true, ↓reduceIte, hsk1']
                { exact ⟨fun _ => by dsimp only [pol']; rw [updateEp_new0]; exact hpol1, fun h => False.elim (h k1 rfl)⟩ }; { exact ⟨fun h => False.elim (h k1 rfl), fun _ => by dsimp only [pol']; rw [updateEp_new0]; exact hpol1⟩ }
              · rcases List.mem_cons.mp h1 with rfl | h2
                · cases w2_dir <;> simp only [Bool.false_eq_true, ↓reduceIte, hsk2']
                  { exact ⟨fun _ => by dsimp only [pol']; rw [updateEp_new1]; exact hpol2, fun h => False.elim (h k2 rfl)⟩ }; { exact ⟨fun h => False.elim (h k2 rfl), fun _ => by dsimp only [pol']; rw [updateEp_new1]; exact hpol2⟩ }
                · exact hbw.polWire e h2)
            U := {
              Valid := V', eff := eff'
              effWF := fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; exact False.elim (hF1 ht); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hF2 ht); exact hold.effWF nd h2 ht
              wfCtx := hgp.wfCtx, swapClosed := hgp.swapClosed
              wireLaw := contractSockets4Op_tokWireLaw _ V' (fun e he c => by
                rcases List.mem_cons.mp he with rfl | h1
                · cases w1_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte, mapTokCtx_id]; rw [hV1s]; dsimp only [V']; rw [updateEp_new0])
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · cases w2_dir <;> (simp only [Bool.false_eq_true, ↓reduceIte, mapTokCtx_id]; rw [hV2s]; dsimp only [V']; rw [updateEp_new1])
                  · exact hbw.wireLaw e h2 c)
              fanLaw := fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; exact False.elim (hF1 ht); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hF2 ht); exact hold.fanLaw nd h2 ht
              appLaw := fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; exact False.elim (hA1 ht); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hA2 ht); exact hold.appLaw nd h2 ht
              lamLaw := fun nd hnd ht => by rcases List.mem_cons.mp hnd with rfl | h1; exact False.elim (hL1 ht); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hL2 ht); exact hold.lamLaw nd h2 ht
              realizable := fun nd hnd sl σ => by
                rcases List.mem_cons.mp hnd with rfl | h1; · dsimp only [V']; rw [updateEp_new0]; exact hR1 σ
                · rcases List.mem_cons.mp h1 with rfl | h2; · dsimp only [V']; rw [updateEp_new1]; exact hR2 σ
                  · exact hold.realizable nd h2 sl σ
            }
          }, rfl, rfl⟩
          let simEp : PortEndpoint → PortEndpoint
            | .sock 0 => .node uid .p1 | .sock 1 => .node uid .p2 | .sock 2 => .node vid .p1 | .sock 3 => .node vid .p2 | .node id sl => if id = net.nextId then ep1 else if id = net.nextId + 1 then ep2 else if id = net.nextId + 2 ∨ id = net.nextId + 3 then .root else .node id sl | ep => ep
          let simCtx : PortEndpoint → TokCtx → TokCtx := fun _ c => c; have hSimOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl := fun id hlt sl => by dsimp only [simEp]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have hSimOldCtx : ∀ id < net.nextId, ∀ sl c, simCtx (.node id sl) c = c := fun _ _ _ _ => rfl
          have hSimSk1 : simEp sk1 = ep1 := by rcases hsk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          have hSimSk2 : simEp sk2 = ep2 := by rcases hsk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
          have hOldAll := nbH1_old_lam_of_sim C G' uid vid simEp simCtx hSimOldEp hSimOldCtx
            (fun id hlt sl c hc => by rw [hG'V] at hc; dsimp only [V'] at hc; rw [updateEp_old _ _ _ _ _ _ _ _ hlt] at hc; exact hc)
            (fun nd hnd hndt => by rcases List.mem_cons.mp hnd with rfl | h1; exact False.elim (hL1 hndt); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hL2 hndt); have hnd0 := (List.mem_filter.mp h2).1; exact ⟨nd, hnd0, hndt, hSimOldEp nd.id (G.freshWF.idLt nd hnd0) .p2, fun _ => rfl, fun h => False.elim (Nat.not_le_of_gt (G.freshWF.idLt nd hnd0) h)⟩)
            (fun L hLr hLt => by
              have hL := (List.mem_filter.mp hLr).1; have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
              have hWireSim : ∀ e ∈ contractSockets4Op wsEra, WireSim G (.node L.id .p2) V' simEp simCtx e.src e.dst e.weight := by
                apply contractSockets4Op_wireSim G (.node L.id .p2) V' simEp simCtx wsEra; intro e he; rcases List.mem_cons.mp he with rfl | h1
                · cases w1_dir <;> simp only [Bool.false_eq_true, ↓reduceIte]
                  { exact ⟨fun c hc => by rw [hV1s, mapTokCtx_id]; dsimp only [V'] at hc; rw [updateEp_new0] at hc; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by rw [hSimSk1]; dsimp only [simEp, simCtx]; rw [if_pos rfl, mapTokCtx_id]; exact FanPathAvoid.refl ep1 c⟩⟩ }; { exact ⟨fun c hc => by rw [hV1s] at hc; dsimp only [V']; rw [updateEp_new0, mapTokCtx_id]; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by rw [hSimSk1]; dsimp only [simEp, simCtx]; rw [if_pos rfl, mapTokCtx_id]; exact FanPathAvoid.refl ep1 c⟩⟩ }
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · cases w2_dir <;> simp only [Bool.false_eq_true, ↓reduceIte]
                    · exact ⟨fun c hc => by rw [hV2s, mapTokCtx_id]; dsimp only [V'] at hc; rw [updateEp_new1] at hc; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by rw [hSimSk2]; dsimp only [simEp, simCtx]; rw [if_neg (by omega), if_pos rfl, mapTokCtx_id]; exact FanPathAvoid.refl ep2 c⟩⟩
                    · exact ⟨fun c hc => by rw [hV2s] at hc; dsimp only [V']; rw [updateEp_new1, mapTokCtx_id]; exact hc, fun c _ => ⟨PosHomeo.id, fun _ => rfl, by rw [hSimSk2]; dsimp only [simEp, simCtx]; rw [if_neg (by omega), if_pos rfl, mapTokCtx_id]; exact FanPathAvoid.refl ep2 c⟩⟩
                  · exact baseWires_wireSim G uid vid hL hLt V' simEp simCtx (fun ep hns hlt => ⟨simEp_detachAux4_std uid vid net.nextId simEp rfl rfl rfl rfl rfl hSimOldEp ep hns hlt, fun _ => rfl, fun c => by dsimp only [V']; rw [updateEp_detachAux4 G.U.Valid uid vid net.nextId (fun _ => G.U.Valid ep1) (fun _ => G.U.Valid ep2) dF dF ep hns hlt]⟩) e h2
              intro ep1' c1 ep2' c2 w hne hs; cases hs with
              | wire e he _ hval => exact (hWireSim e he).2 c1 (by rw [hG'V] at hval; exact hval)
              | swap _ hval hsw =>
                have hsimNe : simEp ep1' ≠ .node L.id .p2 := by
                  cases ep1' with | root => intro h; cases h | sock k => exact sock4_ne_node hLne simEp rfl rfl rfl rfl (fun k hk => by dsimp only [simEp]; match k with | 0 | 1 | 2 | 3 => omega | _ + 4 => rfl) k | node id sl => dsimp only [simEp]; split; exact (hepNe L hLr).1; split; exact (hepNe L hLr).2; split; (intro h; cases h); exact hne
                have hv0 : G.U.Valid (simEp ep1') c1 := by
                  rw [hG'V] at hval; cases ep1' with
                  | root => exact hval
                  | sock k => match k with | 0 | 1 | 2 | 3 | _ + 4 => exact hval
                  | node id sl =>
                    dsimp only [V', updateEp, simEp] at hval ⊢; rcases Decidable.em (id = net.nextId) with rfl | h0; · rw [if_pos rfl] at hval ⊢; exact hval
                    · rcases Decidable.em (id = net.nextId + 1) with rfl | h1; · rw [if_neg h0, if_pos rfl] at hval ⊢; exact hval
                      · rcases Decidable.em (id = net.nextId + 2 ∨ id = net.nextId + 3) with h23 | h23
                        · rw [if_neg h0, if_neg h1, if_pos h23]; rcases h23 with rfl | rfl
                          { rw [if_neg h0, if_neg h1, if_pos rfl] at hval; exact hval }; { rw [if_neg h0, if_neg h1, if_neg (by omega), if_pos rfl] at hval; exact hval }
                        · rw [if_neg h0, if_neg h1, if_neg h23]; rw [if_neg h0, if_neg h1, if_neg (by omega), if_neg (by omega)] at hval; exact hval
                exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step hsimNe (FanStepEdge.swap (simEp ep1') hv0 hsw) (FanPathAvoid.refl _ _)⟩
              | app0 nd hnd ht _ hval => rcases List.mem_cons.mp hnd with rfl | h1; exact False.elim (hA1 ht); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hA2 ht); exact sim_old_app0 hSimOldEp hSimOldCtx h2 ht (by rw [hG'V] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ (G.freshWF.idLt nd (List.mem_filter.mp h2).1)] at hval; exact hval)
              | app1 nd hnd ht _ hval => rcases List.mem_cons.mp hnd with rfl | h1; exact False.elim (hA1 ht); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hA2 ht); exact sim_old_app1 hSimOldEp hSimOldCtx h2 ht (by rw [hG'V] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ (G.freshWF.idLt nd (List.mem_filter.mp h2).1)] at hval; exact hval)
              | lamOut nd hnd ht _ hval => rcases List.mem_cons.mp hnd with rfl | h1; exact False.elim (hL1 ht); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hL2 ht); exact sim_old_lamOut hSimOldEp hSimOldCtx h2 ht (by rw [hSimOldEp nd.id (G.freshWF.idLt nd (List.mem_filter.mp h2).1) .p2]; exact hne) (by rw [hG'V] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ (G.freshWF.idLt nd (List.mem_filter.mp h2).1)] at hval; exact hval)
              | dupPos nd hnd ht b hpop hval =>
                rcases List.mem_cons.mp hnd with rfl | h1; exact False.elim (hF1 (Or.inl ht)); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hF2 (Or.inl ht))
                have hlt := G.freshWF.idLt nd (List.mem_filter.mp h2).1; rw [hG'E] at hpop; dsimp only [eff'] at hpop; rw [updateEff_old G.U.eff net.nextId uE uE uE uE hlt] at hpop; exact sim_old_dupPos hSimOldEp hSimOldCtx h2 ht b (by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢; rw [hSimOldEp nd.id hlt]; exact hne)) hpop (by rw [hG'V] at hval; cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ hlt] at hval; exact hval))
              | dupNeg nd hnd ht b hpop hval =>
                rcases List.mem_cons.mp hnd with rfl | h1; exact False.elim (hF1 (Or.inr ht)); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hF2 (Or.inr ht))
                have hlt := G.freshWF.idLt nd (List.mem_filter.mp h2).1; rw [hG'E] at hpop; dsimp only [eff'] at hpop; rw [updateEff_old G.U.eff net.nextId uE uE uE uE hlt] at hpop
                exact sim_old_dupNeg hSimOldEp hSimOldCtx h2 ht b hpop (by rw [hG'V] at hval; dsimp only [V'] at hval; rw [updateEp_old _ _ _ _ _ _ _ _ hlt] at hval; exact hval))
          exact ⟨⟨G', {
            geOne := fun L hL hLt => by rcases List.mem_cons.mp hL with rfl | h1; exact False.elim (hL1 hLt); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hL2 hLt); exact (hOldAll L h2 hLt).1
            innerTwo := fun L hL hLt => by rcases List.mem_cons.mp hL with rfl | h1; exact False.elim (hL1 hLt); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hL2 hLt); exact (hOldAll L h2 hLt).2.1
            lamLoop := fun L hL hLt => by rcases List.mem_cons.mp hL with rfl | h1; exact False.elim (hL1 hLt); rcases List.mem_cons.mp h1 with rfl | h2; exact False.elim (hL2 hLt); exact (hOldAll L h2 hLt).2.2
          }⟩⟩
        have hNeV : ∀ L ∈ removeOpNodes uid vid net.nodes, PortEndpoint.node vid .p1 ≠ .node L.id .p2 ∧ PortEndpoint.node vid .p2 ≠ .node L.id .p2 := fun L hLr => by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact ⟨(by intro h; injection h with _ hsl; cases hsl), (by intro h; injection h with hi _; exact hf.2 hi.symm)⟩
        have hNeU : ∀ L ∈ removeOpNodes uid vid net.nodes, PortEndpoint.node uid .p1 ≠ .node L.id .p2 ∧ PortEndpoint.node uid .p2 ≠ .node L.id .p2 := fun L hLr => by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact ⟨(by intro h; injection h with _ hsl; cases hsl), (by intro h; injection h with hi _; exact hf.1 hi.symm)⟩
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
                have hbw := baseWires_tokLaws net G uid vid 0 dF dF dF dF dP dP dP dP; let V' := updateEp G.U.Valid uid vid net.nextId dF dF dF dF
                let simEp : PortEndpoint → PortEndpoint
                  | .sock 0 => .node uid .p1 | .sock 1 => .node uid .p2 | .sock 2 => .node vid .p1 | .sock 3 => .node vid .p2 | .node id sl => if id = net.nextId ∨ id = net.nextId + 1 ∨ id = net.nextId + 2 ∨ id = net.nextId + 3 then .root else .node id sl | ep => ep
                have hSimOldEp : ∀ id < net.nextId, ∀ sl, simEp (.node id sl) = .node id sl := fun id hlt sl => by dsimp only [simEp]; rw [if_neg (by omega)]
                exact nbH1_noNewNodes_of_wires C uid vid (remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires))
                  (contractSockets4Op_noSock _ hbw.noSock) (by simpa using hbw.wireLt) hbw.polWire hbw.wireLaw
                  (fun L hLr hLt => contractSockets4Op_wireSim G (.node L.id .p2) V' simEp (fun _ c => c) _ (baseWires_wireSim G uid vid (List.mem_filter.mp hLr).1 hLt V' simEp (fun _ c => c) (fun ep hns hlt => ⟨simEp_detachAux4_std uid vid net.nextId simEp rfl rfl rfl rfl rfl hSimOldEp ep hns hlt, fun _ => rfl, fun c => by dsimp only [V']; rw [updateEp_detachAux4 G.U.Valid uid vid net.nextId dF dF dF dF ep hns hlt]⟩)))
              | app => exact h2era (.negTag .eraNeg) (.posTag .eraPos) (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h) (by decide) (by decide) (by decide) (by decide) (.node vid .p1) (.node vid .p2) (.sock 2) (.sock 3) true false (fun σ => by rw [← hvid]; exact G.U.realizable v hv .p1 σ) (fun σ => by rw [← hvid]; exact G.U.realizable v hv .p2 σ) rfl rfl hNeV (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
              | dupNeg => exact h2era (.posTag .eraPos) (.posTag .eraPos) (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h) (by decide) (by decide) (by decide) (by decide) (.node vid .p1) (.node vid .p2) (.sock 2) (.sock 3) false false (fun σ => by rw [← hvid]; exact G.U.realizable v hv .p1 σ) (fun σ => by rw [← hvid]; exact G.U.realizable v hv .p2 σ) rfl rfl hNeV (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            | lam =>
              cases nt with
              | frc => exact hfall | nfrcNeg => exact hfall | eraNeg => exact h2era (.posTag .eraPos) (.negTag .eraNeg) (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h) (by decide) (by decide) (by decide) (by decide) (.node uid .p1) (.node uid .p2) (.sock 0) (.sock 1) false true (fun σ => by rw [← huid]; exact G.U.realizable u hu .p1 σ) (fun σ => by rw [← huid]; exact G.U.realizable u hu .p2 σ) rfl rfl hNeU (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩)) | app => exact False.elim (hNoBeta u v hfu hfv ⟨hut, hvt⟩)
              | dupNeg => have h := nonBeta8_global_LN bridgeOf C uid vid u v em hfu hfv hfm hut hvt; unfold stepOpNet stepOpStage1 at h; rw [hfu, hfv, hfm] at h; dsimp only at h; rw [hut, hvt] at h; exact h
            | dupPos =>
              cases nt with
              | frc => exact hfall | nfrcNeg => exact hfall | eraNeg => exact h2era (.negTag .eraNeg) (.negTag .eraNeg) (by rintro (h | h) <;> cases h) (by rintro (h | h) <;> cases h) (by decide) (by decide) (by decide) (by decide) (.node uid .p1) (.node uid .p2) (.sock 0) (.sock 1) true true (fun σ => by rw [← huid]; exact G.U.realizable u hu .p1 σ) (fun σ => by rw [← huid]; exact G.U.realizable u hu .p2 σ) rfl rfl hNeU (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩))
              | app => have h := nonBeta8_global_PA bridgeOf C uid vid u v em hfu hfv hfm hut hvt; unfold stepOpNet stepOpStage1 at h; rw [hfu, hfv, hfm] at h; dsimp only at h; rw [hut, hvt] at h; exact h | dupNeg => have h := nonBeta8_global_PN bridgeOf C uid vid u v em hfu hfv hfm hut hvt; unfold stepOpNet stepOpStage1 at h; rw [hfu, hfv, hfm] at h; dsimp only at h; rw [hut, hvt] at h; exact h

/-! ============================================================================
    SECTION 5: HEADLINE (b) — ALL `9 / 9` `NB` S8S10 RULES PRESERVE `GlobalNBH1NetInv`
               (`beta` under `nbBridgeOf` across `HighLinear`, `HighNonLinear`, and `FullNonLinearLowDl0` on BOTH `w(1) ≤ 1` and `w(1) > 1`, plus end-to-end `runOpSched` `(H1)` closure!)
    ============================================================================ -/
private theorem beta_common_shell (bridgeOf : Nat → PosHomeo → PosHomeo) {net : OpNet} (G : FanTokNetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v) (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) : BetaShell bridgeOf G uid vid em.weight := by
  let B := bridgeOf net.eventClock em.weight; let dF : PortSlot → TokCtx → Prop := fun _ => G.U.Valid .root; let dP : PortSlot → Bool := fun _ => false; let pol' := updateEp G.pol uid vid net.nextId dP dP dP dP; have hbw := baseWires_tokLaws net G uid vid 0 dF dF dF dF dP dP dP dP; have hold := oldNodes_tokLaws net G uid vid dF dF dF dF FanIntv.unit FanIntv.unit FanIntv.unit FanIntv.unit dP dP dP dP
  have hNoSock : ∀ e ∈ contractSockets4Op (⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)), ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock _ (fun e he k hk => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
        · exact hbw.noSock e h2 k hk)
  refine ⟨by unfold stepOpNet stepOpStage1 betaPostNet; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt], ⟨fun nd h => G.freshWF.idLt nd (List.mem_filter.mp h).1, fun a ha b hb => G.freshWF.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
           hNoSock, contractSockets4Op_wireLt _ net.nextId (fun e he => by
             rcases List.mem_cons.mp he with rfl | h1; · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
             · rcases List.mem_cons.mp h1 with rfl | h2; · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
               · have hw := hbw.wireLt e h2; exact ⟨fun id sl h => by have := hw.1 id sl h; omega, fun id sl h => by have := hw.2 id sl h; omega⟩)⟩,
          G.polRoot, hold.polNode, contractSockets4Op_polWire _ pol' hNoSock (fun e he => by
            rcases List.mem_cons.mp he with rfl | h1; · exact ⟨fun h => False.elim (h 2 rfl), fun h => False.elim (h 0 rfl)⟩
            · rcases List.mem_cons.mp h1 with rfl | h2; · exact ⟨fun h => False.elim (h 1 rfl), fun h => False.elim (h 3 rfl)⟩
              · exact hbw.polWire e h2)⟩
private theorem nb_bridge_pull_eq_rightmost (w W_pre W_pull : PosHomeo) (h2 : PosRat.two ≤ W_pull.fwd PosRat.one) (heq : ∀ t : PosRat, PosRat.one ≤ t → W_pre.fwd t = W_pull.fwd t) (hr : RightmostLe W_pre W_pull) : (∀ t : PosRat, PosRat.one ≤ t → (PosHomeo.comp W_pre (nativeBetaBridge w)).fwd t = (PosHomeo.comp W_pull (PosHomeo.comp genX w)).fwd t) ∧ RightmostLe (PosHomeo.comp W_pre (nativeBetaBridge w)) (PosHomeo.comp W_pull (PosHomeo.comp genX w)) := by
  refine ⟨fun t ht => ?_, rightmostLe_comp hr (theorem_nativeBetaBridge_rightmostLe_genX_comp w)⟩; change (nativeBetaBridge w).fwd (W_pre.fwd t) = (PosHomeo.comp genX w).fwd (W_pull.fwd t); rw [heq t ht]; exact theorem_nativeBetaBridge_eq_genX_comp_ge_two w (PosRat.le_trans h2 (W_pull.mono ht))
private theorem nb_bridge_bwd_gt_one (w W_pre : PosHomeo) (h1 : PosRat.one ≤ W_pre.fwd PosRat.one) : PosRat.one < (PosHomeo.comp W_pre (nativeBetaBridge w).inv).fwd PosRat.one := by change PosRat.one < (nbBridgeOf 0 w).bwd (W_pre.fwd PosRat.one); rw [nativeBetaBridge_exactShift 0 w (W_pre.fwd PosRat.one) h1]; exact PosRat.one_lt_addNat_one _
private theorem nb_conj_collapse (w W_pre W_in : PosHomeo) (h1 : PosRat.one ≤ W_pre.fwd PosRat.one) (hIn : H1Ok W_in) :
    let B := nativeBetaBridge w; let Wc := PosHomeo.comp W_pre (PosHomeo.comp B.inv (PosHomeo.comp W_in B))
    (∀ t : PosRat, PosRat.one ≤ t → Wc.fwd t = W_pre.fwd t) ∧ RightmostLe Wc W_pre := by
  intro B Wc; have hconj : H1Ok (PosHomeo.comp B.inv (PosHomeo.comp W_in B)) := theorem_conj_nativeBetaBridge_h1Ok w W_in hIn; refine ⟨fun t ht => ?_, ?_⟩; { change (PosHomeo.comp B.inv (PosHomeo.comp W_in B)).fwd (W_pre.fwd t) = W_pre.fwd t; exact hconj.1 (W_pre.fwd t) (PosRat.le_trans h1 (W_pre.mono ht)) }; { exact rightmostLe_congr (fun _ => rfl) (fun _ => rfl) (rightmostLe_comp_left W_pre hconj.2) }
private theorem tokSwapEquiv_shiftUpTokCtxIter_back : ∀ (k : Nat) {c0 c : TokCtx}, TokSwapEquiv (shiftUpTokCtxIter k c0) c → ∃ c0', TokSwapEquiv c0 c0' ∧ c = shiftUpTokCtxIter k c0' | 0, _, _, heq => ⟨_, heq, rfl⟩ | k + 1, _, _, heq => by obtain ⟨c1, heq1, rfl⟩ := tokSwapEquiv_shiftUpTokCtx_back heq; obtain ⟨c0', heq0, rfl⟩ := tokSwapEquiv_shiftUpTokCtxIter_back k heq1; exact ⟨c0', heq0, rfl⟩
private theorem midPathAvoid_trans {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} {allowV : Bool} {stopEp : PortEndpoint} {n1 n2 : Nat} {ep1 ep2 ep3 : PortEndpoint} {c1 c2 c3 : TokCtx} {W1 W2 : PosHomeo} (hp1 : MidPathAvoid net G uid vid B V' eff' allowV stopEp n1 ep1 c1 ep2 c2 W1) (hp2 : MidPathAvoid net G uid vid B V' eff' allowV stopEp n2 ep2 c2 ep3 c3 W2) :
    ∃ W, PointwiseEq W (PosHomeo.comp W1 W2) ∧ MidPathAvoid net G uid vid B V' eff' allowV stopEp (n1 + n2) ep1 c1 ep3 c3 W := by
  induction hp1 with | refl _ _ => exact ⟨W2, fun _ => rfl, by rw [Nat.zero_add]; exact hp2⟩ | @step m a b e ca cb ce w W hne hs _ ih => obtain ⟨W', heq, hp'⟩ := ih hp2; exact ⟨PosHomeo.comp w W', fun t => by change W'.fwd (w.fwd t) = W2.fwd (W.fwd (w.fwd t)); exact heq (w.fwd t), by rw [Nat.succ_add]; exact MidPathAvoid.step hne hs hp'⟩
private theorem midPathNoB2_to_midPath {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} {allowV : Bool} {stopEp : PortEndpoint} {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} (hp : MidPathNoB2 net G uid vid B V' eff' allowV stopEp n ep1 c1 ep2 c2 W) : MidPathAvoid net G uid vid B V' eff' allowV stopEp n ep1 c1 ep2 c2 W := by
  induction hp with | refl ep c => exact MidPathAvoid.refl ep c | step hne hs _ _ ih => exact MidPathAvoid.step hne hs ih
private theorem midStep_decB2 {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} {allowV : Bool} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {w : PosHomeo} (hs : MidStepEdge net G uid vid B V' eff' allowV ep1 c1 ep2 c2 w) : (¬ MidStepIsB2 hs) ∨ (ep1 = .sock 2 ∧ ep2 = .sock 0 ∧ c2 = mapTokCtx B.inv c1 ∧ w = B.inv ∧ V' (.sock 2) c1) := by
  cases hs with | bridge2 _ hv => exact Or.inr ⟨rfl, rfl, rfl, rfl, hv⟩ | _ => exact Or.inl id
private theorem midPath_split_last_b2 {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} {allowV : Bool} {stopEp : PortEndpoint} {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} (hp : MidPathAvoid net G uid vid B V' eff' allowV stopEp n ep1 c1 ep2 c2 W) : MidPathNoB2 net G uid vid B V' eff' allowV stopEp n ep1 c1 ep2 c2 W ∨ ∃ n1 n2 cPre W1 W2, n1 + 1 + n2 = n ∧ PointwiseEq W (PosHomeo.comp W1 (PosHomeo.comp B.inv W2)) ∧ V' (.sock 2) cPre ∧
      MidPathAvoid net G uid vid B V' eff' allowV stopEp n1 ep1 c1 (.sock 2) cPre W1 ∧ MidPathNoB2 net G uid vid B V' eff' allowV stopEp n2 (.sock 0) (mapTokCtx B.inv cPre) ep2 c2 W2 := by
  induction hp with
  | refl ep c => exact Or.inl (MidPathNoB2.refl ep c)
  | @step m a b e ca cb ce w W hne hs hrest ih =>
    rcases ih with hNo | ⟨n1, n2, cPre, W1, W2, hlen, hWeq, hvPre, hp1, hp2⟩
    · rcases midStep_decB2 hs with hnb | ⟨rfl, rfl, rfl, rfl, hv⟩
      { exact Or.inl (MidPathNoB2.step hne hs hnb hNo) }; { exact Or.inr ⟨0, m, ca, PosHomeo.id, W, by omega, fun _ => rfl, hv, MidPathAvoid.refl (.sock 2) ca, hNo⟩ }
    · refine Or.inr ⟨n1 + 1, n2, cPre, PosHomeo.comp w W1, W2, by omega, fun t => ?_, hvPre, MidPathAvoid.step hne hs hp1, hp2⟩; change W.fwd (w.fwd t) = W2.fwd (B.inv.fwd (W1.fwd (w.fwd t))); exact hWeq (w.fwd t)
private theorem midPath_first_b2 {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} {allowV : Bool} {stopEp : PortEndpoint} {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} (hp : MidPathAvoid net G uid vid B V' eff' allowV stopEp n ep1 c1 ep2 c2 W) : MidPathNoB2 net G uid vid B V' eff' allowV stopEp n ep1 c1 ep2 c2 W ∨ ∃ n1 cPre W1, MidPathNoB2 net G uid vid B V' eff' allowV stopEp n1 ep1 c1 (.sock 2) cPre W1 := by
  induction hp with
  | refl ep c => exact Or.inl (MidPathNoB2.refl ep c)
  | @step m a b e ca cb ce w W hne hs hrest ih =>
    rcases midStep_decB2 hs with hnb | ⟨rfl, _, _, _, _⟩
    · rcases ih with hN | ⟨n1, cP, W1, hp1⟩
      { exact Or.inl (MidPathNoB2.step hne hs hnb hN) }; { exact Or.inr ⟨n1 + 1, cP, PosHomeo.comp w W1, MidPathNoB2.step hne hs hnb hp1⟩ }
    · exact Or.inr ⟨0, ca, PosHomeo.id, MidPathNoB2.refl (.sock 2) ca⟩
private theorem midPathNoB2_split_ep {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} {allowV : Bool} {stopEp : PortEndpoint} (hitEp : PortEndpoint) {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} (hp : MidPathNoB2 net G uid vid B V' eff' allowV stopEp n ep1 c1 ep2 c2 W) : (MidPathAvoid2 net G uid vid B V' eff' allowV stopEp hitEp n ep1 c1 ep2 c2 W ∧ ep2 ≠ hitEp) ∨ ∃ n1 n2 cM W1 W2, n1 + n2 = n ∧ PointwiseEq W (PosHomeo.comp W1 W2) ∧
      MidPathAvoid2 net G uid vid B V' eff' allowV stopEp hitEp n1 ep1 c1 hitEp cM W1 ∧ MidPathNoB2 net G uid vid B V' eff' allowV stopEp n2 hitEp cM ep2 c2 W2 := by
  induction hp with
  | refl ep c =>
    rcases Decidable.em (ep = hitEp) with rfl | hne
    { exact Or.inr ⟨0, 0, c, PosHomeo.id, PosHomeo.id, rfl, fun _ => rfl, MidPathAvoid2.refl _ _, MidPathNoB2.refl _ _⟩ }; { exact Or.inl ⟨MidPathAvoid2.refl _ _, hne⟩ }
  | @step m a b e ca cb ce w W hne hs hnb hrest ih =>
    rcases Decidable.em (a = hitEp) with rfl | hneH
    · exact Or.inr ⟨0, m + 1, ca, PosHomeo.id, PosHomeo.comp w W, by omega, fun _ => rfl, MidPathAvoid2.refl _ _, MidPathNoB2.step hne hs hnb hrest⟩
    · rcases ih with ⟨hpA, hne2⟩ | ⟨n1, n2, cM, W1, W2, hlen, hWeq, hp1, hp2⟩
      { exact Or.inl ⟨MidPathAvoid2.step hne hneH hs hnb hpA, hne2⟩ }; { refine Or.inr ⟨n1 + 1, n2, cM, PosHomeo.comp w W1, W2, by omega, fun t => ?_, MidPathAvoid2.step hne hneH hs hnb hp1, hp2⟩; change W.fwd (w.fwd t) = W2.fwd (W1.fwd (w.fwd t)); exact hWeq (w.fwd t) }
private theorem detachAux4_src_ne_sock12 {net : OpNet} (G : FanTokNetCert net) {uid vid : Nat} {u v : OpNode} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) {e : OpWire} (he : e ∈ net.wires) : detachAux4 uid vid e.src ≠ .sock 1 ∧ detachAux4 uid vid e.src ≠ .sock 2 := by
  have hp := (G.polWire e he).1; have hns := G.freshWF.noSock e he; have hnu2 : e.src ≠ .node uid .p2 := fun h => by rw [h, ← huid, G.polNode u hu .p2, hut] at hp; cases hp
  have hnv1 : e.src ≠ .node vid .p1 := fun h => by rw [h, ← hvid, G.polNode v hv .p1, hvt] at hp; cases hp
  constructor <;> (intro h; unfold detachAux4 at h; split at h; cases h; split at h; exact hnu2 (beq_iff_eq.mp (by assumption)); split at h; exact hnv1 (beq_iff_eq.mp (by assumption)); split at h; cases h; exact (hns _).1 h)
private theorem midPathNoB2_from_sock1 {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {u v : OpNode} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} {allowV : Bool} {stopEp : PortEndpoint} {n : Nat} {c1 c2 : TokCtx} {ep : PortEndpoint} {W : PosHomeo} (hp : MidPathNoB2 net G uid vid B V' eff' allowV stopEp n (.sock 1) c1 ep c2 W) :
    (ep = .sock 1 ∧ PointwiseEq W PosHomeo.id ∧ TokSwapEquiv c1 c2) ∨ ∃ nTail cMid Wtail, nTail < n ∧ PointwiseEq W (PosHomeo.comp B Wtail) ∧ TokSwapEquiv c1 cMid ∧ V' (.sock 1) cMid ∧ MidPathNoB2 net G uid vid B V' eff' allowV stopEp nTail (.sock 3) (mapTokCtx B cMid) ep c2 Wtail := by
  generalize hst : PortEndpoint.sock 1 = stEp at hp; induction hp with
  | refl ep' c' => subst hst; exact Or.inl ⟨rfl, fun _ => rfl, TokSwapEquiv.refl c'⟩
  | @step m a b e ca cb ce w W hne hs hnb hrest ih =>
    cases hs with
    | swap _ _ hsw =>
      rcases ih hst with ⟨hep, hW, hsw2⟩ | ⟨nT, cM, Wt, hlt, hW, hsw2, hvM, hpT⟩
      { exact Or.inl ⟨hep, fun t => hW t, tokSwapEquiv_trans hsw hsw2⟩ }; { exact Or.inr ⟨nT, cM, Wt, by omega, fun t => hW t, tokSwapEquiv_trans hsw hsw2, hvM, hpT⟩ }
    | bridge1 _ hv => exact Or.inr ⟨m, ca, W, by omega, fun _ => rfl, TokSwapEquiv.refl ca, hv, hrest⟩ | bridge2 _ _ => exact False.elim (hnb trivial) | baseWire ew hew _ _ => exact False.elim ((detachAux4_src_ne_sock12 G hu hv huid hvid hut hvt (List.mem_filter.mp hew).1).1 hst.symm) | vApp1 _ _ _ _ _ => cases hst | app0 _ _ _ _ _ => cases hst | app1 _ _ _ _ _ => cases hst | lamOut _ _ _ _ _ => cases hst | dupPos _ _ _ bp _ _ => cases bp <;> cases hst | dupNeg _ _ _ _ _ _ => cases hst
private theorem fanPathAvoid_to_midPathAvoid {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} (allowV : Bool) (G' : FanTokNetCert (betaPostNet nbBridgeOf net uid vid w)) (hB : B = nativeBetaBridge w) (hG'V : G'.U.Valid = V') (hG'E : G'.U.eff = eff') (hBridge20 : ∀ c, V' (.sock 2) c → V' (.sock 0) (mapTokCtx B.inv c)) (hBridge13 : ∀ c, V' (.sock 1) c → V' (.sock 3) (mapTokCtx B c))
    (hBaseV : ∀ e ∈ removeMainOpWire uid vid net.wires, ∀ c, V' (detachAux4 uid vid e.src) c → V' (detachAux4 uid vid e.dst) (mapTokCtx e.weight c)) {L : OpNode} (_hL : L ∈ removeOpNodes uid vid net.nodes) (_hLt : L.tag = .posTag .lam) {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} (hp : FanPathAvoid (betaPostNet nbBridgeOf net uid vid w) G' (.node L.id .p2) ep1 c1 ep2 c2 W) : ∃ n W', PointwiseEq W' W ∧ MidPathAvoid net G uid vid B V' eff' allowV (.node L.id .p2) n ep1 c1 ep2 c2 W' := by
  subst hB
  let wsB : List OpWire := ⟨.sock 2, .sock 0, (nativeBetaBridge w).inv⟩ :: ⟨.sock 1, .sock 3, nativeBetaBridge w⟩ ::
    remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let R (a b : PortEndpoint) (ew : PosHomeo) : Prop :=
    (∀ c, V' a c → V' b (mapTokCtx ew c)) ∧
    (∀ c, V' a c → a ≠ .node L.id .p2 → ∃ n W', PointwiseEq W' ew ∧ MidPathAvoid net G uid vid (nativeBetaBridge w) V' eff' allowV (.node L.id .p2) n a c b (mapTokCtx ew c) W')
  have hWireR : ∀ e ∈ contractSockets4Op wsB, R e.src e.dst e.weight := by
    apply contractSockets4Op_rel wsB R
    · intro sid a c w1 w2 h1 h2; refine ⟨fun c0 hc0 => by rw [mapTokCtx_comp]; exact h2.1 _ (h1.1 c0 hc0), fun c0 hc0 hne => ?_⟩; obtain ⟨n1, W1, heq1, hp1⟩ := h1.2 c0 hc0 hne; obtain ⟨n2, W2, heq2, hp2⟩ := h2.2 _ (h1.1 c0 hc0) (fun h => by cases h); obtain ⟨Wtot, hWt, hpt⟩ := midPathAvoid_trans hp1 hp2; refine ⟨n1 + n2, Wtot, fun t => ?_, by rw [mapTokCtx_comp]; exact hpt⟩; rw [hWt t]; change W2.fwd (W1.fwd t) = w2.fwd (w1.fwd t); rw [heq1 t, heq2 _]
    · intro e he; rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨hBridge20, fun c hc _ => ⟨1, PosHomeo.comp (nativeBetaBridge w).inv PosHomeo.id, fun _ => rfl, MidPathAvoid.step (fun h => by cases h) (MidStepEdge.bridge2 c hc) (MidPathAvoid.refl _ _)⟩⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨hBridge13, fun c hc _ => ⟨1, PosHomeo.comp (nativeBetaBridge w) PosHomeo.id, fun _ => rfl, MidPathAvoid.step (fun h => by cases h) (MidStepEdge.bridge1 c hc) (MidPathAvoid.refl _ _)⟩⟩
        · rcases List.mem_map.mp h2 with ⟨e0, he0, rfl⟩
          exact ⟨hBaseV e0 he0, fun c hc hne => ⟨1, PosHomeo.comp e0.weight PosHomeo.id, fun _ => rfl, MidPathAvoid.step hne (MidStepEdge.baseWire e0 he0 c hc) (MidPathAvoid.refl _ _)⟩⟩
  induction hp with
  | refl ep c => exact ⟨0, PosHomeo.id, fun _ => rfl, MidPathAvoid.refl ep c⟩
  | @step a b e ca cb ce wStep Wrest hne hs _ ih =>
    obtain ⟨n2, W2, heq2, hp2⟩ := ih
    have hOne : ∃ n1 W1, PointwiseEq W1 wStep ∧ MidPathAvoid net G uid vid (nativeBetaBridge w) V' eff' allowV (.node L.id .p2) n1 a ca b cb W1 := by
      cases hs with
      | wire ew hew _ hval => exact (hWireR ew hew).2 ca (by rw [hG'V] at hval; exact hval) hne | swap _ hval hsw => exact ⟨1, PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, MidPathAvoid.step hne (MidStepEdge.swap a (by rw [hG'V] at hval; exact hval) hsw) (MidPathAvoid.refl _ _)⟩ | app0 nd hnd ht _ hval => exact ⟨1, PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, MidPathAvoid.step hne (MidStepEdge.app0 nd hnd ht ca (by rw [hG'V] at hval; exact hval)) (MidPathAvoid.refl _ _)⟩
      | app1 nd hnd ht _ hval => exact ⟨1, PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, MidPathAvoid.step hne (MidStepEdge.app1 nd hnd ht ca (by rw [hG'V] at hval; exact hval)) (MidPathAvoid.refl _ _)⟩ | lamOut nd hnd ht _ hval => exact ⟨1, PosHomeo.comp genX PosHomeo.id, fun _ => rfl, MidPathAvoid.step hne (MidStepEdge.lamOut nd hnd ht cb (by rw [hG'V] at hval; exact hval)) (MidPathAvoid.refl _ _)⟩
      | dupPos nd hnd ht bp hpop hval => exact ⟨1, PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, MidPathAvoid.step hne (MidStepEdge.dupPos nd hnd ht bp (by rw [hG'E] at hpop; exact hpop) (by rw [hG'V] at hval; exact hval)) (MidPathAvoid.refl _ _)⟩ | dupNeg nd hnd ht bp hpop hval => exact ⟨1, PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, MidPathAvoid.step hne (MidStepEdge.dupNeg nd hnd ht bp (by rw [hG'E] at hpop; exact hpop) (by rw [hG'V] at hval; exact hval)) (MidPathAvoid.refl _ _)⟩
    obtain ⟨n1, W1, heq1, hp1⟩ := hOne; obtain ⟨Wtot, hWt, hpt⟩ := midPathAvoid_trans hp1 hp2; exact ⟨n1 + n2, Wtot, fun t => by rw [hWt t]; change W2.fwd (W1.fwd t) = Wrest.fwd (wStep.fwd t); rw [heq1 t, heq2 _], hpt⟩
/-! ### Part 5.2: `NB` `beta` Regime 1 — `HighLinear` (`LinearGeOneBetaTok`, Arbitrary Nested Bridges) -/
private theorem shiftUpTokCtx_inj : ∀ {c1 c2 : TokCtx}, shiftUpTokCtx c1 = shiftUpTokCtx c2 → c1 = c2
  | [], [], _ => rfl | _ :: _, [], h => by cases h | [], _ :: _, h => by cases h
  | (t1, b1) :: r1, (t2, b2) :: r2, h => by
      dsimp only [shiftUpTokCtx, List.map] at h; injection h with hhd htl; injection hhd with ht hb
      rw [shiftUpTok_inj ht, hb, shiftUpTokCtx_inj htl]
private theorem detachAux4_ne_u2 (uid vid : Nat) (ep : PortEndpoint) : detachAux4 uid vid ep ≠ .node uid .p2 := by
  intro h; unfold detachAux4 at h; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0] at h; cases h
  · rw [if_neg h0] at h; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · rw [if_pos h2] at h; cases h
      · rw [if_neg h2] at h; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3] at h; cases h
        · rw [if_neg h3] at h; exact h1 (beq_iff_eq.mpr h)
private theorem simEp_beta_detachAux4 (uid vid : Nat) (ep : PortEndpoint) (hns : ∀ k, ep ≠ .sock k) : betaSimEp uid vid (detachAux4 uid vid ep) = ep := by
  unfold detachAux4; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0]; exact (beq_iff_eq.mp h0).symm
  · rw [if_neg h0]; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1]; exact (beq_iff_eq.mp h1).symm
    · rw [if_neg h1]; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · rw [if_pos h2]; exact (beq_iff_eq.mp h2).symm
      · rw [if_neg h2]; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3]; exact (beq_iff_eq.mp h3).symm
        · rw [if_neg h3]; cases ep with | root => rfl | node _ _ => rfl | sock k => exact False.elim (hns k rfl)
private theorem midPathNoB2_pull_direct {net : OpNet} (C : GlobalNBH1NetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires) (huid : u.id = uid) (hvid : v.id = vid) (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv}
    (hB_map : ∀ c, V' (.sock 1) c → ∃ c0, C.all9.U.Valid (.node uid .p0) c0 ∧ c = shiftUpTokCtx c0 ∧ mapTokCtx (nativeBetaBridge em.weight) c = mapTokCtx em.weight c0) (hE_old : ∀ id < net.nextId, eff' id = C.all9.U.eff id) {L : OpNode} (hLr : L ∈ removeOpNodes uid vid net.nodes) (hLt : L.tag = .posTag .lam) {cStart : TokCtx} (hvStart : C.all9.U.Valid (.node L.id .p1) cStart) {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} {Wpre_act Wpre_pull : PosHomeo}
    (hPrePath : FanPathAvoid net C.all9 (.node L.id .p2) (.node L.id .p1) cStart (betaSimEp uid vid ep1) c1 Wpre_pull) (hPreEq : ∀ t : PosRat, PosRat.one ≤ t → Wpre_act.fwd t = Wpre_pull.fwd t) (hPreR : RightmostLe Wpre_act Wpre_pull) {allowV : Bool} (hp : MidPathNoB2 net C.all9 uid vid (nativeBetaBridge em.weight) V' eff' allowV (.node L.id .p2) n ep1 c1 ep2 c2 W) : ∃ Wtot_pull, FanPathAvoid net C.all9 (.node L.id .p2) (.node L.id .p1) cStart (betaSimEp uid vid ep2) c2 Wtot_pull ∧
      (∀ t : PosRat, PosRat.one ≤ t → (PosHomeo.comp Wpre_act W).fwd t = Wtot_pull.fwd t) ∧ RightmostLe (PosHomeo.comp Wpre_act W) Wtot_pull := by
  let G := C.all9; let B := nativeBetaBridge em.weight; have hL := (List.mem_filter.mp hLr).1; have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
  have hALaw := G.U.appLaw v hv hvt; rw [hvid] at hALaw; have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hSimNeL : ∀ ep, ep ≠ .node L.id .p2 → betaSimEp uid vid ep ≠ .node L.id .p2 := fun ep hne heq => by
    cases ep with
    | root => cases heq | node _ _ => exact hne heq
    | sock k => rcases k with _ | _ | _ | _ | k; cases heq; (injection heq with hi _; exact hLne.1 hi.symm); cases heq; (injection heq with hi _; exact hLne.2 hi.symm); cases heq
  induction hp generalizing Wpre_act Wpre_pull with
  | refl ep c => exact ⟨Wpre_pull, hPrePath, hPreEq, hPreR⟩
  | @step m a b e ca cb ce wStep Wrest hne hs hnb hrest ih =>
    have hVcur : G.U.Valid (betaSimEp uid vid a) ca := fanPathAvoid_valid_dst hvStart hPrePath
    have hStep : ∃ W1_pull, FanPathAvoid net G (.node L.id .p2) (.node L.id .p1) cStart (betaSimEp uid vid b) cb W1_pull ∧ (∀ t : PosRat, PosRat.one ≤ t → (PosHomeo.comp Wpre_act wStep).fwd t = W1_pull.fwd t) ∧ RightmostLe (PosHomeo.comp Wpre_act wStep) W1_pull := by
      cases hs with
      | bridge2 _ _ => exact False.elim (hnb trivial)
      | baseWire ew hew _ _ =>
        have he0 := (List.mem_filter.mp hew).1; have hns := G.freshWF.noSock ew he0; have hS := simEp_beta_detachAux4 uid vid ew.src (fun k => (hns k).1); have hD := simEp_beta_detachAux4 uid vid ew.dst (fun k => (hns k).2)
        have hStep1 : FanPathAvoid net G (.node L.id .p2) (betaSimEp uid vid (detachAux4 uid vid ew.src)) ca (betaSimEp uid vid (detachAux4 uid vid ew.dst)) (mapTokCtx ew.weight ca) (PosHomeo.comp ew.weight PosHomeo.id) := by rw [hS, hD]; exact FanPathAvoid.step (wire_src_ne_lam_p2 G hL hLt he0) (FanStepEdge.wire ew he0 ca (by rw [hS] at hVcur; exact hVcur)) (FanPathAvoid.refl _ _)
        obtain ⟨W1p, hW1p, hP1p⟩ := fanPathAvoid_trans hPrePath hStep1; exact ⟨W1p, hP1p, fun t ht => by rw [hW1p t]; change ew.weight.fwd (Wpre_act.fwd t) = ew.weight.fwd (Wpre_pull.fwd t); rw [hPreEq t ht], rightmostLe_congr (fun _ => rfl) (fun t => (hW1p t).symm) (rightmostLe_comp_right ew.weight hPreR)⟩
      | bridge1 _ hv1 =>
        obtain ⟨c0, hcu0, rfl, hBmap⟩ := hB_map ca hv1; have h2 : PosRat.two ≤ Wpre_pull.fwd PosRat.one := C.nbH1.innerTwo L hL hLt u hu hut (by rw [huid]; exact hLne.1.symm) cStart _ Wpre_pull hvStart (by rw [huid]; exact hPrePath); have hs1 : FanStepEdge net G (.node uid .p2) (shiftUpTokCtx c0) (.node uid .p0) c0 genX := by rw [← huid]; exact FanStepEdge.lamOut u hu hut c0 (by rw [huid]; exact hcu0)
        have hs2 : FanStepEdge net G (.node uid .p0) c0 (.node vid .p0) (mapTokCtx em.weight c0) em.weight := (by rw [← hmsrc, ← hmdst]; exact FanStepEdge.wire em hem c0 (hmsrc ▸ hcu0)); have hs3 : FanStepEdge net G (.node vid .p0) (mapTokCtx em.weight c0) (.node vid .p2) (mapTokCtx em.weight c0) PosHomeo.id := by rw [← hvid]; exact FanStepEdge.app0 v hv hvt _ (by rw [hvid]; exact (hmLaw c0).mp hcu0)
        have hneU2L : PortEndpoint.node uid .p2 ≠ .node L.id .p2 := fun h => by injection h with hi _; exact hLne.1 hi.symm
        have hP3 : FanPathAvoid net G (.node L.id .p2) (.node uid .p2) (shiftUpTokCtx c0) (.node vid .p2) (mapTokCtx (nativeBetaBridge em.weight) (shiftUpTokCtx c0)) (PosHomeo.comp genX (PosHomeo.comp em.weight (PosHomeo.comp PosHomeo.id PosHomeo.id))) := by rw [hBmap]; exact FanPathAvoid.step hneU2L hs1 (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hs2 (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hs3 (FanPathAvoid.refl _ _)))
        have hPull := nb_bridge_pull_eq_rightmost em.weight Wpre_act Wpre_pull h2 hPreEq hPreR; obtain ⟨W1p, hW1p, hP1p⟩ := fanPathAvoid_trans hPrePath hP3; exact ⟨W1p, hP1p, fun t ht => by rw [hW1p t]; exact hPull.1 t ht, rightmostLe_congr (fun _ => rfl) (fun t => (hW1p t).symm) hPull.2⟩
      | vApp1 _ _ _ _ hsw =>
        have hv2 : G.U.Valid (.node vid .p2) ca := (hALaw.2 ca).mpr ((hALaw.1 ca).mp hVcur); have hs1 : FanStepEdge net G (.node vid .p1) ca (.node vid .p2) ca PosHomeo.id := by rw [← hvid]; exact FanStepEdge.app1 v hv hvt ca (by rw [hvid]; exact hVcur)
        have hs2 : FanStepEdge net G (.node vid .p2) ca (.node vid .p2) cb PosHomeo.id := FanStepEdge.swap (.node vid .p2) hv2 hsw
        have hneV2L : PortEndpoint.node vid .p2 ≠ .node L.id .p2 := fun h => by injection h with hi _; exact hLne.2 hi.symm
        obtain ⟨W1p, hW1p, hP1p⟩ := fanPathAvoid_trans hPrePath (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hs1 (FanPathAvoid.step hneV2L hs2 (FanPathAvoid.refl _ _))); exact ⟨W1p, hP1p, fun t ht => by rw [hW1p t]; exact hPreEq t ht, rightmostLe_congr (fun _ => rfl) (fun t => (hW1p t).symm) hPreR⟩
      | swap _ _ hsw => obtain ⟨W1p, hW1p, hP1p⟩ := fanPathAvoid_trans hPrePath (FanPathAvoid.step (hSimNeL a hne) (FanStepEdge.swap (betaSimEp uid vid a) hVcur hsw) (FanPathAvoid.refl _ _)); exact ⟨W1p, hP1p, fun t ht => by rw [hW1p t]; exact hPreEq t ht, rightmostLe_congr (fun _ => rfl) (fun t => (hW1p t).symm) hPreR⟩
      | app0 nd hnd ht _ _ => obtain ⟨W1p, hW1p, hP1p⟩ := fanPathAvoid_trans hPrePath (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.app0 nd (List.mem_filter.mp hnd).1 ht ca hVcur) (FanPathAvoid.refl _ _)); exact ⟨W1p, hP1p, fun t ht => by rw [hW1p t]; exact hPreEq t ht, rightmostLe_congr (fun _ => rfl) (fun t => (hW1p t).symm) hPreR⟩
      | app1 nd hnd ht _ _ => obtain ⟨W1p, hW1p, hP1p⟩ := fanPathAvoid_trans hPrePath (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.app1 nd (List.mem_filter.mp hnd).1 ht ca hVcur) (FanPathAvoid.refl _ _)); exact ⟨W1p, hP1p, fun t ht => by rw [hW1p t]; exact hPreEq t ht, rightmostLe_congr (fun _ => rfl) (fun t => (hW1p t).symm) hPreR⟩
      | lamOut nd hnd ht _ _ => have hnd0 := (List.mem_filter.mp hnd).1; obtain ⟨c0, hc0, hsh⟩ := ((G.U.lamLaw nd hnd0 ht).1 _).mp hVcur; have hcEq : cb = c0 := shiftUpTokCtx_inj hsh; obtain ⟨W1p, hW1p, hP1p⟩ := fanPathAvoid_trans hPrePath (FanPathAvoid.step hne (FanStepEdge.lamOut nd hnd0 ht cb (hcEq ▸ hc0)) (FanPathAvoid.refl _ _)); exact ⟨W1p, hP1p, fun t ht => by rw [hW1p t]; change genX.fwd (Wpre_act.fwd t) = genX.fwd (Wpre_pull.fwd t); rw [hPreEq t ht], rightmostLe_congr (fun _ => rfl) (fun t => (hW1p t).symm) (rightmostLe_comp_right genX hPreR)⟩
      | dupPos nd hnd ht bp hpop _ =>
        have hnd0 := (List.mem_filter.mp hnd).1; have hlt := G.freshWF.idLt nd hnd0; rw [hE_old nd.id hlt] at hpop; cases bp
        · obtain ⟨W1p, hW1p, hP1p⟩ := fanPathAvoid_trans hPrePath (FanPathAvoid.step hne (FanStepEdge.dupPos nd hnd0 ht false hpop hVcur) (FanPathAvoid.refl _ _)); exact ⟨W1p, hP1p, fun t ht => by rw [hW1p t]; exact hPreEq t ht, rightmostLe_congr (fun _ => rfl) (fun t => (hW1p t).symm) hPreR⟩
        · obtain ⟨W1p, hW1p, hP1p⟩ := fanPathAvoid_trans hPrePath (FanPathAvoid.step hne (FanStepEdge.dupPos nd hnd0 ht true hpop hVcur) (FanPathAvoid.refl _ _)); exact ⟨W1p, hP1p, fun t ht => by rw [hW1p t]; exact hPreEq t ht, rightmostLe_congr (fun _ => rfl) (fun t => (hW1p t).symm) hPreR⟩
      | dupNeg nd hnd ht bp hpop _ =>
        have hnd0 := (List.mem_filter.mp hnd).1; have hlt := G.freshWF.idLt nd hnd0; rw [hE_old nd.id hlt] at hpop; cases bp
        · obtain ⟨W1p, hW1p, hP1p⟩ := fanPathAvoid_trans hPrePath (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.dupNeg nd hnd0 ht false hpop hVcur) (FanPathAvoid.refl _ _)); exact ⟨W1p, hP1p, fun t ht => by rw [hW1p t]; exact hPreEq t ht, rightmostLe_congr (fun _ => rfl) (fun t => (hW1p t).symm) hPreR⟩
        · obtain ⟨W1p, hW1p, hP1p⟩ := fanPathAvoid_trans hPrePath (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.dupNeg nd hnd0 ht true hpop hVcur) (FanPathAvoid.refl _ _)); exact ⟨W1p, hP1p, fun t ht => by rw [hW1p t]; exact hPreEq t ht, rightmostLe_congr (fun _ => rfl) (fun t => (hW1p t).symm) hPreR⟩
    obtain ⟨W1_pull, hP1, hEq1, hR1⟩ := hStep; obtain ⟨Wtot, hPtot, hEqTot, hRtot⟩ := ih hP1 hEq1 hR1; exact ⟨Wtot, hPtot, fun t ht => hEqTot t ht, rightmostLe_congr (fun _ => rfl) (fun _ => rfl) hRtot⟩
private theorem midPathAvoid2_pull_u1 {net : OpNet} (G : FanTokNetCert net) (uid vid : Nat) (u v : OpNode) (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} {allowV : Bool} {stop1 : PortEndpoint} (hE_old : ∀ id < net.nextId, eff' id = G.U.eff id) {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} (hneU2 : ep1 ≠ .node uid .p2) (hV1 : G.U.Valid (betaSimEp uid vid ep1) c1)
    (hp : MidPathAvoid2 net G uid vid B V' eff' allowV stop1 (.sock 1) n ep1 c1 ep2 c2 W) : ∃ W_pull, PointwiseEq W_pull W ∧ FanPathAvoid net G (.node uid .p2) (betaSimEp uid vid ep1) c1 (betaSimEp uid vid ep2) c2 W_pull := by
  have hneUV : vid ≠ uid := fun h => by subst h; have h1 := G.freshWF.nodup u hu v hv (huid.trans hvid.symm); subst h1; rw [hut] at hvt; cases hvt
  have hALaw := G.U.appLaw v hv hvt; rw [hvid] at hALaw
  have hSimNeU2 : ∀ ep, ep ≠ .sock 1 → ep ≠ .node uid .p2 → betaSimEp uid vid ep ≠ .node uid .p2 := fun ep h1 h2 heq => by
    cases ep with
    | root => cases heq | node _ _ => exact h2 heq
    | sock k => rcases k with _ | _ | _ | _ | k; cases heq; exact h1 rfl; cases heq; (injection heq with hi _; exact hneUV hi); cases heq
  revert hneU2 hV1; induction hp with
  | refl ep c => intro _ _; exact ⟨PosHomeo.id, fun _ => rfl, FanPathAvoid.refl _ _⟩
  | @step m a b e ca cb ce wStep Wrest _ hneS1 hs hnb hrest ih =>
    intro hneU2 hV1
    have hStep1 : b ≠ .node uid .p2 ∧ ∃ W1, PointwiseEq W1 wStep ∧ FanPathAvoid net G (.node uid .p2) (betaSimEp uid vid a) ca (betaSimEp uid vid b) cb W1 := by
      cases hs with
      | bridge2 _ _ => exact False.elim (hnb trivial) | bridge1 _ _ => exact False.elim (hneS1 rfl)
      | baseWire ew hew _ _ => have he0 := (List.mem_filter.mp hew).1; have hns := G.freshWF.noSock ew he0; have hS := simEp_beta_detachAux4 uid vid ew.src (fun k => (hns k).1); have hD := simEp_beta_detachAux4 uid vid ew.dst (fun k => (hns k).2); refine ⟨detachAux4_ne_u2 uid vid ew.dst, PosHomeo.comp ew.weight PosHomeo.id, fun _ => rfl, ?_⟩; rw [hS, hD]; exact FanPathAvoid.step (by rw [← huid]; exact wire_src_ne_lam_p2 G hu hut he0) (FanStepEdge.wire ew he0 ca (by rw [hS] at hV1; exact hV1)) (FanPathAvoid.refl _ _)
      | vApp1 _ _ _ _ hsw =>
        have hv2 : G.U.Valid (.node vid .p2) ca := (hALaw.2 ca).mpr ((hALaw.1 ca).mp hV1); have hs1 : FanStepEdge net G (.node vid .p1) ca (.node vid .p2) ca PosHomeo.id := by rw [← hvid]; exact FanStepEdge.app1 v hv hvt ca (by rw [hvid]; exact hV1)
        have hs2 : FanStepEdge net G (.node vid .p2) ca (.node vid .p2) cb PosHomeo.id := FanStepEdge.swap (.node vid .p2) hv2 hsw; exact ⟨(fun h => by cases h), PosHomeo.comp PosHomeo.id (PosHomeo.comp PosHomeo.id PosHomeo.id), fun _ => rfl, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hs1 (FanPathAvoid.step (fun h => by injection h with hi _; exact hneUV hi) hs2 (FanPathAvoid.refl _ _))⟩
      | swap _ _ hsw => exact ⟨hneU2, PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step (hSimNeU2 a hneS1 hneU2) (FanStepEdge.swap (betaSimEp uid vid a) hV1 hsw) (FanPathAvoid.refl _ _)⟩
      | app0 nd hnd ht _ _ => have hndNe : nd.id ≠ uid := (by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf.1); exact ⟨(fun h => by injection h with hi _; exact hndNe hi), PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.app0 nd (List.mem_filter.mp hnd).1 ht ca hV1) (FanPathAvoid.refl _ _)⟩
      | app1 nd hnd ht _ _ => have hndNe : nd.id ≠ uid := (by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf.1); exact ⟨(fun h => by injection h with hi _; exact hndNe hi), PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.app1 nd (List.mem_filter.mp hnd).1 ht ca hV1) (FanPathAvoid.refl _ _)⟩
      | lamOut nd hnd ht _ _ => have hnd0 := (List.mem_filter.mp hnd).1; obtain ⟨c0, hc0, hsh⟩ := ((G.U.lamLaw nd hnd0 ht).1 _).mp hV1; have hcEq : cb = c0 := shiftUpTokCtx_inj hsh; exact ⟨(fun h => by injection h with _ hsl; cases hsl), PosHomeo.comp genX PosHomeo.id, fun _ => rfl, FanPathAvoid.step hneU2 (FanStepEdge.lamOut nd hnd0 ht cb (hcEq ▸ hc0)) (FanPathAvoid.refl _ _)⟩
      | dupPos nd hnd ht bp hpop _ =>
        have hnd0 := (List.mem_filter.mp hnd).1; have hlt := G.freshWF.idLt nd hnd0; rw [hE_old nd.id hlt] at hpop; have hV1' : G.U.Valid (if bp then .node nd.id .p2 else .node nd.id .p1) ca := by cases bp <;> exact hV1
        exact ⟨(fun h => by injection h with _ hsl; cases hsl), PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, by cases bp <;> exact FanPathAvoid.step hneU2 (FanStepEdge.dupPos nd hnd0 ht _ hpop hV1') (FanPathAvoid.refl _ _)⟩
      | dupNeg nd hnd ht bp hpop _ =>
        have hnd0 := (List.mem_filter.mp hnd).1; have hlt := G.freshWF.idLt nd hnd0; rw [hE_old nd.id hlt] at hpop; have hndNe : nd.id ≠ uid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf.1
        exact ⟨(by cases bp <;> (intro h; injection h with hi hs; first | exact hndNe hi | cases hs)), PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, by cases bp <;> exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (FanStepEdge.dupNeg nd hnd0 ht _ hpop hV1) (FanPathAvoid.refl _ _)⟩
    obtain ⟨hbNe, W1, hW1, hP1⟩ := hStep1; obtain ⟨W2, hW2, hP2⟩ := ih hbNe (fanPathAvoid_valid_dst hV1 hP1); obtain ⟨Wtot, hWtot, hPtot⟩ := fanPathAvoid_trans hP1 hP2; exact ⟨Wtot, fun t => by rw [hWtot t]; change W2.fwd (W1.fwd t) = Wrest.fwd (wStep.fwd t); rw [hW1 t, hW2 _], hPtot⟩
private theorem beta_nb_highLinear {net : OpNet} (C : GlobalNBH1NetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v) (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) (hLin : LinearGeOneBetaTok net C.all9 uid vid) : GlobalNBH1NetInv (stepOpNet nbBridgeOf net uid vid).1 := by
  let G := C.all9; obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv; have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := (by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2); have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hALaw := G.U.appLaw v hv hvt; rw [hvid] at hALaw; obtain ⟨hL2, _, _, _, _, _⟩ := G.U.lamLaw u hu hut; rw [huid] at hL2; let B := nativeBetaBridge em.weight; have hSh := beta_common_shell nbBridgeOf G uid vid u v em hfu hfv hfm hut hvt; rw [hSh.eq]; let dF : PortSlot → TokCtx → Prop := fun _ => G.U.Valid .root; let dP : PortSlot → Bool := fun _ => false; have hBrLaws := theorem_both_bridges_exact_bwd_and_shift_laws nbBridgeOf nativeBetaBridge_exactShift net.eventClock em.weight
  have hBinv_gen : ∀ (cs : TokCtx), AllTokWF cs → AllTokGeOne cs → mapTokCtx B.inv cs = shiftUpTokCtx (mapTokCtx em.weight.inv cs) := by
    intro cs; induction cs with
    | nil => intro _ _; rfl
    | cons p r ih =>
      intro hwf hge; rcases p with ⟨⟨f, ef⟩, b⟩; have hwf1 := hwf (⟨f, ef⟩, b) (List.mem_cons_self ..); have hge1 := hge (⟨f, ef⟩, b) (List.mem_cons_self ..)
      have hf : mapIntv B.inv f = shiftUpIntv (bwdIntv em.weight f) := hBrLaws.2.2 f hwf1.1 hge1.1; have he : mapIntv B.inv ef = shiftUpIntv (bwdIntv em.weight ef) := hBrLaws.2.2 ef hwf1.2 hge1.2; change (⟨mapIntv B.inv f, mapIntv B.inv ef⟩, b) :: mapTokCtx B.inv r = (shiftUpTok (mapTok em.weight.inv ⟨f, ef⟩), b) :: shiftUpTokCtx (mapTokCtx em.weight.inv r); rw [hf, he, ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => hge q (List.mem_cons_of_mem _ hq))]; rfl
  have hB_shift : ∀ c0, G.U.Valid (.node uid .p0) c0 → mapTokCtx B (shiftUpTokCtx c0) = mapTokCtx em.weight c0 := by intro c0 hc0; have hv0 := (hmLaw c0).mp hc0; have h1 := hBinv_gen (mapTokCtx em.weight c0) (G.U.wfCtx _ _ hv0) (hLin.v0GeOne _ hv0); rw [mapTokCtx_bwd_fwd] at h1; have h2 := congrArg (mapTokCtx B) h1; rw [mapTokCtx_fwd_bwd] at h2; exact h2.symm
  have hBridge_equiv : ∀ (epA epB : PortEndpoint), (∀ c, G.U.Valid epA c ↔ G.U.Valid (.node vid .p0) c) → (∀ c, G.U.Valid epB c ↔ ∃ c0, G.U.Valid (.node uid .p0) c0 ∧ c = shiftUpTokCtx c0) → ∀ c, G.U.Valid epA c ↔ G.U.Valid epB (mapTokCtx B.inv c) := by
    intro epA epB hA hB c; rw [hA c, hB _]; constructor; { intro hv0; refine ⟨mapTokCtx em.weight.inv c, (hmLaw _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hv0), hBinv_gen c (G.U.wfCtx _ c hv0) (hLin.v0GeOne c hv0)⟩ }; { rintro ⟨c0, hu0, heq⟩; have h1 := congrArg (mapTokCtx B) heq; rw [mapTokCtx_fwd_bwd, hB_shift c0 hu0] at h1; rw [h1]; exact (hmLaw c0).mp hu0 }
  let V' := updateEp G.U.Valid uid vid net.nextId dF dF dF dF; let eff' := updateEff G.U.eff net.nextId FanIntv.unit FanIntv.unit FanIntv.unit FanIntv.unit; have hbw := baseWires_tokLaws net G uid vid 0 dF dF dF dF dP dP dP dP; have hold := oldNodes_tokLaws net G uid vid dF dF dF dF FanIntv.unit FanIntv.unit FanIntv.unit FanIntv.unit dP dP dP dP
  have hgp := updateEp_tokProps G uid vid dF dF dF dF (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root) (fun _ => G.U.wfCtx .root)
    (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root) (fun _ => G.U.swapClosed .root)
  have hB20 : ∀ c, V' (.sock 2) c ↔ V' (.sock 0) (mapTokCtx B.inv c) := fun c => hBridge_equiv (.node vid .p1) (.node uid .p1) hALaw.1 hLin.u1Shift c; have hB13 : ∀ c, V' (.sock 1) c ↔ V' (.sock 3) (mapTokCtx B c) := fun c => by have h := hBridge_equiv (.node vid .p2) (.node uid .p2) hALaw.2 hL2 (mapTokCtx B c); rw [mapTokCtx_bwd_fwd] at h; exact h.symm
  obtain ⟨G', hG'V, hG'E⟩ : ∃ G' : FanTokNetCert (betaPostNet nbBridgeOf net uid vid em.weight), G'.U.Valid = V' ∧ G'.U.eff = eff' := ⟨{
    freshWF := hSh.freshWF, pol := updateEp G.pol uid vid net.nextId dP dP dP dP, polRoot := hSh.polRoot, polNode := hSh.polNode, polWire := hSh.polWire
    U := {
      Valid := V', eff := eff', effWF := hold.effWF, wfCtx := hgp.wfCtx, swapClosed := hgp.swapClosed
      wireLaw := contractSockets4Op_tokWireLaw _ V' (fun e he c => by
        rcases List.mem_cons.mp he with rfl | h1; · exact hB20 c
        · rcases List.mem_cons.mp h1 with rfl | h2; · exact hB13 c
          · exact hbw.wireLaw e h2 c)
      fanLaw := hold.fanLaw, appLaw := hold.appLaw, lamLaw := hold.lamLaw, realizable := hold.realizable
    }
  }, rfl, rfl⟩
  have hB_map : ∀ c, V' (.sock 1) c → ∃ c0, G.U.Valid (.node uid .p0) c0 ∧ c = shiftUpTokCtx c0 ∧ mapTokCtx B c = mapTokCtx em.weight c0 := (by intro c hc; obtain ⟨c0, hc0, rfl⟩ := (hL2 c).mp hc; exact ⟨c0, hc0, rfl, hB_shift c0 hc0⟩); have hE_old : ∀ id < net.nextId, eff' id = G.U.eff id := fun _ hlt => updateEff_old G.U.eff net.nextId FanIntv.unit FanIntv.unit FanIntv.unit FanIntv.unit hlt
  have hMidClosure : ∀ L ∈ removeOpNodes uid vid net.nodes, L.tag = .posTag .lam → ∀ n ep c1 c2 W, G.U.Valid (.node L.id .p1) c1 → MidPathAvoid net G uid vid B V' eff' true (.node L.id .p2) n (.node L.id .p1) c1 ep c2 W → PosRat.one ≤ W.fwd PosRat.one ∧ (∀ u' ∈ removeOpNodes uid vid net.nodes, u'.tag = .posTag .lam → u'.id ≠ L.id → ep = .node u'.id .p2 → PosRat.two ≤ W.fwd PosRat.one) ∧ (ep = .node L.id .p2 → H1Ok W ∧ TokSwapEquiv c2 (highTokPart c1)) := by
    intro L hLr hLt n; have hL := (List.mem_filter.mp hLr).1; have hLlt := G.freshWF.idLt L hL; have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ep c1 c2 W hv1 hp; rcases midPath_split_last_b2 hp with hNoB2 | ⟨n1, n2, cPre, W1, W2, hlen, hWeq, hvPre, hp1, hp2⟩
      · obtain ⟨Wp, hPp, hEqP, hRP⟩ := midPathNoB2_pull_direct C uid vid u v em hu hv hem huid hvid hmsrc hmdst hut hvt hB_map hE_old hLr hLt hv1
          (Wpre_act := PosHomeo.id) (Wpre_pull := PosHomeo.id) (FanPathAvoid.refl _ _) (fun _ _ => rfl) (rightmostLe_refl _) hNoB2
        have hEqP' : ∀ t : PosRat, PosRat.one ≤ t → W.fwd t = Wp.fwd t := hEqP; refine ⟨?_, ?_, ?_⟩
        { rw [hEqP' PosRat.one (PosRat.le_refl _)]; exact C.nbH1.geOne L hL hLt c1 _ c2 Wp hv1 hPp }; { intro u' hu' hu't hune hep; subst hep; rw [hEqP' PosRat.one (PosRat.le_refl _)]; exact C.nbH1.innerTwo L hL hLt u' (List.mem_filter.mp hu').1 hu't hune c1 c2 Wp hv1 hPp }; { intro hep; subst hep; obtain ⟨hokP, hswP⟩ := C.nbH1.lamLoop L hL hLt c1 c2 Wp hv1 hPp; exact ⟨⟨fun t ht => by rw [hEqP' t ht, hokP.1 t ht], rightmostLe_trans (rightmostLe_congr (fun _ => rfl) (fun _ => rfl) hRP) hokP.2⟩, hswP⟩ }
      · have h1_W1 : PosRat.one ≤ W1.fwd PosRat.one := (ih n1 (by omega) (.sock 2) c1 cPre W1 hv1 hp1).1; have hV_u1 : G.U.Valid (.node uid .p1) (mapTokCtx B.inv cPre) := (hB20 cPre).mp hvPre
        rcases midPathNoB2_split_ep (.sock 1) hp2 with ⟨hpA2, hneS1⟩ | ⟨k1, k2, cM, W2a, W2b, hklen, hW2eq, hp2a, hp2b⟩
        · obtain ⟨W2p, hW2pEq, hP2p⟩ := midPathAvoid2_pull_u1 G uid vid u v hu hv huid hvid hut hvt hE_old (ep1 := .sock 0) (fun h => by cases h) hV_u1 hpA2; have hgt1 : PosRat.one < (PosHomeo.comp W1 B.inv).fwd PosRat.one := nb_bridge_bwd_gt_one em.weight W1 h1_W1; have hWgt : W2p.fwd PosRat.one < W.fwd PosRat.one := by rw [hWeq PosRat.one]; change W2p.fwd PosRat.one < W2.fwd ((PosHomeo.comp W1 B.inv).fwd PosRat.one); rw [hW2pEq PosRat.one]; exact W2.strictMono hgt1
          refine ⟨PosRat.le_of_lt (PosRat.lt_of_le_of_lt (C.nbH1.geOne u hu hut _ _ c2 W2p (by rw [huid]; exact hV_u1) (by rw [huid]; exact hP2p)) hWgt), ?_, ?_⟩
          · intro u' hu' hu't hune hep; subst hep; have hu'NeU : u'.id ≠ u.id := by have hf := (List.mem_filter.mp hu').2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; rw [huid]; exact hf.1
            exact PosRat.le_of_lt (PosRat.lt_of_le_of_lt (C.nbH1.innerTwo u hu hut u' (List.mem_filter.mp hu').1 hu't hu'NeU _ c2 W2p (by rw [huid]; exact hV_u1) (by rw [huid]; exact hP2p)) hWgt)
          · intro hep; exfalso; subst hep
            rcases midPath_first_b2 hp with hNo | ⟨nf, cFirst, Wfirst, hpFirst⟩
            · have := midPath_first_b2 hp1; rcases this with hNo1 | ⟨nf, cFirst, Wfirst, hpFirst⟩
              · obtain ⟨Wf_p, hPf, _, _⟩ := midPathNoB2_pull_direct C uid vid u v em hu hv hem huid hvid hmsrc hmdst hut hvt hB_map hE_old hLr hLt hv1
                  (Wpre_act := PosHomeo.id) (Wpre_pull := PosHomeo.id) (FanPathAvoid.refl _ _) (fun _ _ => rfl) (rightmostLe_refl _) hNo1
                exact hLin.noScopeExtrusion L hLr hLt c1 cPre (mapTokCtx B.inv cPre) c2 Wf_p W2p hv1 hV_u1 hPf hP2p
              · obtain ⟨Wf_p, hPf, _, _⟩ := midPathNoB2_pull_direct C uid vid u v em hu hv hem huid hvid hmsrc hmdst hut hvt hB_map hE_old hLr hLt hv1
                  (Wpre_act := PosHomeo.id) (Wpre_pull := PosHomeo.id) (FanPathAvoid.refl _ _) (fun _ _ => rfl) (rightmostLe_refl _) hpFirst
                exact hLin.noScopeExtrusion L hLr hLt c1 cFirst (mapTokCtx B.inv cPre) c2 Wf_p W2p hv1 hV_u1 hPf hP2p
            · obtain ⟨Wf_p, hPf, _, _⟩ := midPathNoB2_pull_direct C uid vid u v em hu hv hem huid hvid hmsrc hmdst hut hvt hB_map hE_old hLr hLt hv1
                (Wpre_act := PosHomeo.id) (Wpre_pull := PosHomeo.id) (FanPathAvoid.refl _ _) (fun _ _ => rfl) (rightmostLe_refl _) hpFirst
              exact hLin.noScopeExtrusion L hLr hLt c1 cFirst (mapTokCtx B.inv cPre) c2 Wf_p W2p hv1 hV_u1 hPf hP2p
        · obtain ⟨W2ap, hW2apEq, hP2ap⟩ := midPathAvoid2_pull_u1 G uid vid u v hu hv huid hvid hut hvt hE_old (ep1 := .sock 0) (fun h => by cases h) hV_u1 hp2a; obtain ⟨hokIn, hswIn⟩ := C.nbH1.lamLoop u hu hut (mapTokCtx B.inv cPre) cM W2ap (by rw [huid]; exact hV_u1) (by rw [huid]; exact hP2ap); have hokW2a : H1Ok W2a := h1Ok_of_pointwiseEq hW2apEq hokIn; have hhiU1 : highTokPart (mapTokCtx B.inv cPre) = mapTokCtx B.inv cPre := by obtain ⟨c0, _, hEq⟩ := (hLin.u1Shift _).mp hV_u1; rw [hEq]; exact highTokPart_of_allTokGeOne (shiftUpTokCtx_allTokGeOne c0)
          rw [hhiU1] at hswIn; rcases midPathNoB2_from_sock1 hu hv huid hvid hut hvt hp2b with ⟨rfl, hW2bId, _⟩ | ⟨nT, cMid, Wt, hnTlt, hW2bEq, hswMid, _, hpT⟩
          · refine ⟨?_, (fun _ _ _ _ h => by cases h), (fun h => by cases h)⟩; have hgt1 : PosRat.one < (PosHomeo.comp W1 B.inv).fwd PosRat.one := nb_bridge_bwd_gt_one em.weight W1 h1_W1; rw [hWeq PosRat.one]; change PosRat.one ≤ W2.fwd ((PosHomeo.comp W1 B.inv).fwd PosRat.one); rw [hW2eq _]; change PosRat.one ≤ W2b.fwd (W2a.fwd ((PosHomeo.comp W1 B.inv).fwd PosRat.one)); rw [hW2bId _, hokW2a.1 _ (PosRat.le_of_lt hgt1)]; exact PosRat.le_of_lt hgt1
          · have hswV2 : TokSwapEquiv cPre (mapTokCtx B cMid) := by
              have h1 := tokSwapEquiv_mapTokCtx B (tokSwapEquiv_trans (tokSwapEquiv_symm hswIn) hswMid); rw [mapTokCtx_fwd_bwd] at h1; exact h1
            have hpShort1 : MidPathAvoid net G uid vid B V' eff' true (.node L.id .p2) (nT + 1) (.sock 2) cPre ep c2 (PosHomeo.comp PosHomeo.id Wt) := MidPathAvoid.step (fun h => by cases h) (MidStepEdge.vApp1 rfl cPre (mapTokCtx B cMid) hvPre hswV2) (midPathNoB2_to_midPath hpT); obtain ⟨Wshort, hWshortEq, hpShort⟩ := midPathAvoid_trans hp1 hpShort1; have hlenLt : n1 + (nT + 1) < n := by omega
            obtain ⟨hS1, hS2, hS3⟩ := ih (n1 + (nT + 1)) hlenLt ep c1 c2 Wshort hv1 hpShort; have hCol := nb_conj_collapse em.weight W1 W2a h1_W1 hokW2a; have hWeqS : ∀ t : PosRat, PosRat.one ≤ t → W.fwd t = Wshort.fwd t := fun t ht => by rw [hWeq t, hWshortEq t]; change W2.fwd (B.inv.fwd (W1.fwd t)) = Wt.fwd (W1.fwd t); rw [hW2eq _]; change W2b.fwd (W2a.fwd (B.inv.fwd (W1.fwd t))) = Wt.fwd (W1.fwd t); rw [hW2bEq _]; change Wt.fwd ((PosHomeo.comp W1 (PosHomeo.comp B.inv (PosHomeo.comp W2a B))).fwd t) = Wt.fwd (W1.fwd t); rw [hCol.1 t ht]
            have hWR : RightmostLe W Wshort :=
              rightmostLe_congr (fun t => by rw [hWeq t]; change (PosHomeo.comp (PosHomeo.comp W1 (PosHomeo.comp B.inv (PosHomeo.comp W2a B))) Wt).fwd t = W2.fwd (B.inv.fwd (W1.fwd t)); rw [hW2eq _]; change Wt.fwd (B.fwd (W2a.fwd (B.inv.fwd (W1.fwd t)))) = W2b.fwd (W2a.fwd (B.inv.fwd (W1.fwd t))); rw [hW2bEq _]; rfl)
                (fun t => by rw [hWshortEq t]; rfl) (rightmostLe_comp_right Wt hCol.2)
            refine ⟨by rw [hWeqS PosRat.one (PosRat.le_refl _)]; exact hS1, fun u' hu' hu't hune hep => by rw [hWeqS PosRat.one (PosRat.le_refl _)]; exact hS2 u' hu' hu't hune hep, fun hep => by obtain ⟨hokS, hswS⟩ := hS3 hep; exact ⟨⟨fun t ht => by rw [hWeqS t ht, hokS.1 t ht], rightmostLe_trans hWR hokS.2⟩, hswS⟩⟩
  have hBaseV : ∀ e ∈ removeMainOpWire uid vid net.wires, ∀ c, V' (detachAux4 uid vid e.src) c → V' (detachAux4 uid vid e.dst) (mapTokCtx e.weight c) := fun e he c hc => (hbw.wireLaw ⟨detachAux4 uid vid e.src, detachAux4 uid vid e.dst, e.weight⟩ (List.mem_map.mpr ⟨e, he, rfl⟩) c).mp hc
  exact ⟨⟨G', {
    geOne := fun L hLr hLt c1 ep c2 W hv1 hp => by
      have hLlt := G.freshWF.idLt L (List.mem_filter.mp hLr).1; have hv1' : G.U.Valid (.node L.id .p1) c1 := by rw [hG'V] at hv1; dsimp only [V'] at hv1; rw [updateEp_old _ _ _ _ _ _ _ _ hLlt] at hv1; exact hv1
      obtain ⟨n, W', hWeq, hMp⟩ := fanPathAvoid_to_midPathAvoid true G' rfl hG'V hG'E (fun c => (hB20 c).mp) (fun c => (hB13 c).mp) hBaseV hLr hLt hp; rw [← hWeq PosRat.one]; exact (hMidClosure L hLr hLt n ep c1 c2 W' hv1' hMp).1
    innerTwo := fun L hLr hLt u' hu' hu't hune c1 c2 W hv1 hp => by
      have hLlt := G.freshWF.idLt L (List.mem_filter.mp hLr).1; have hv1' : G.U.Valid (.node L.id .p1) c1 := by rw [hG'V] at hv1; dsimp only [V'] at hv1; rw [updateEp_old _ _ _ _ _ _ _ _ hLlt] at hv1; exact hv1
      obtain ⟨n, W', hWeq, hMp⟩ := fanPathAvoid_to_midPathAvoid true G' rfl hG'V hG'E (fun c => (hB20 c).mp) (fun c => (hB13 c).mp) hBaseV hLr hLt hp; rw [← hWeq PosRat.one]; exact (hMidClosure L hLr hLt n (.node u'.id .p2) c1 c2 W' hv1' hMp).2.1 u' hu' hu't hune rfl
    lamLoop := fun L hLr hLt c1 c2 W hv1 hp => by
      have hLlt := G.freshWF.idLt L (List.mem_filter.mp hLr).1; have hv1' : G.U.Valid (.node L.id .p1) c1 := by rw [hG'V] at hv1; dsimp only [V'] at hv1; rw [updateEp_old _ _ _ _ _ _ _ _ hLlt] at hv1; exact hv1
      obtain ⟨n, W', hWeq, hMp⟩ := fanPathAvoid_to_midPathAvoid true G' rfl hG'V hG'E (fun c => (hB20 c).mp) (fun c => (hB13 c).mp) hBaseV hLr hLt hp; obtain ⟨hok, hsw⟩ := (hMidClosure L hLr hLt n (.node L.id .p2) c1 c2 W' hv1' hMp).2.2 rfl; exact ⟨h1Ok_of_pointwiseEq hWeq hok, hsw⟩
  }⟩⟩
/-! ### Part 5.3: Shared `inArg` Pullback & `NB` `beta` Regime 2 — `HighNonLinear` -/
private theorem midPath_outside_arg_noB2 {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} {allowV : Bool} {stopEp : PortEndpoint} (inArg : Nat → Bool) (notArgU : inArg uid = false) (notArgV : inArg vid = false) (hArgW : ∀ e ∈ removeMainOpWire uid vid net.wires, (e.dst = .node vid .p1 → epInPred inArg e.src = true) ∧ e.src ≠ .node vid .p1 ∧ (e.dst ≠ .node vid .p1 → epInPred inArg e.src = epInPred inArg e.dst)) {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo}
    (hOut1 : epInPred inArg ep1 = false) (hne2 : ep1 ≠ .sock 2) (hp : MidPathAvoid net G uid vid B V' eff' allowV stopEp n ep1 c1 ep2 c2 W) : epInPred inArg ep2 = false ∧ ep2 ≠ .sock 2 ∧ MidPathNoB2 net G uid vid B V' eff' allowV stopEp n ep1 c1 ep2 c2 W := by
  have hDetArgF : ∀ ep, (∀ k, ep ≠ .sock k) → epInPred inArg (detachAux4 uid vid ep) = epInPred inArg ep := fun ep hns => by
    unfold detachAux4; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0, beq_iff_eq.mp h0]; exact notArgU.symm
    · rw [if_neg h0]; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1, beq_iff_eq.mp h1]; exact notArgU.symm
      · rw [if_neg h1]; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · rw [if_pos h2, beq_iff_eq.mp h2]; exact notArgV.symm
        · rw [if_neg h2]; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3, beq_iff_eq.mp h3]; exact notArgV.symm
          · rw [if_neg h3]
  have hDetNeS2 : ∀ ep, (∀ k, ep ≠ .sock k) → ep ≠ .node vid .p1 → detachAux4 uid vid ep ≠ .sock 2 := fun ep hns hne h => by
    unfold detachAux4 at h; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0] at h; cases h
    · rw [if_neg h0] at h; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1] at h; cases h
      · rw [if_neg h1] at h; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · exact hne (beq_iff_eq.mp h2)
        · rw [if_neg h2] at h; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3] at h; cases h
          · rw [if_neg h3] at h; exact hns 2 h
  revert hOut1 hne2; induction hp with
  | refl ep c => intro hOut1 hne2; exact ⟨hOut1, hne2, MidPathNoB2.refl ep c⟩
  | @step m a b e ca cb ce wStep Wrest hne hs _ ih =>
    intro hOut1 hne2
    have hStep : epInPred inArg b = false ∧ b ≠ .sock 2 ∧ ¬ MidStepIsB2 hs := by
      cases hs with
      | bridge2 _ _ => exact False.elim (hne2 rfl) | vApp1 _ _ _ _ _ => exact False.elim (hne2 rfl) | bridge1 _ _ => exact ⟨rfl, (fun h => by cases h), (fun h => h)⟩ | swap _ _ _ => exact ⟨hOut1, hne2, (fun h => h)⟩ | app0 _ _ _ _ _ => exact ⟨hOut1, (fun h => by cases h), (fun h => h)⟩ | app1 _ _ _ _ _ => exact ⟨hOut1, (fun h => by cases h), (fun h => h)⟩ | lamOut _ _ _ _ _ => exact ⟨hOut1, (fun h => by cases h), (fun h => h)⟩ | dupPos _ _ _ bp _ _ => cases bp <;> exact ⟨hOut1, (fun h => by cases h), (fun h => h)⟩
      | dupNeg _ _ _ bp _ _ => cases bp <;> exact ⟨hOut1, (fun h => by cases h), (fun h => h)⟩
      | baseWire ew hew _ _ =>
        have hns := G.freshWF.noSock ew (List.mem_filter.mp hew).1; have hS := hDetArgF ew.src (fun k => (hns k).1); rw [hOut1] at hS; have hwp := hArgW ew hew; have hdv1 : ew.dst ≠ .node vid .p1 := fun h => by have := hwp.1 h; rw [← hS] at this; cases this
        have hD := hDetArgF ew.dst (fun k => (hns k).2); rw [← hwp.2.2 hdv1, ← hS] at hD; exact ⟨hD, hDetNeS2 ew.dst (fun k => (hns k).2) hdv1, (fun h => h)⟩
    obtain ⟨hbOut, hbNe2, hnb⟩ := hStep; obtain ⟨heOut, heNe2, hpRest⟩ := ih hbOut hbNe2; exact ⟨heOut, heNe2, MidPathNoB2.step hne hs hnb hpRest⟩
private theorem midPathAvoid_split_ep {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} {allowV : Bool} {stopEp : PortEndpoint} (hitEp : PortEndpoint) {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} (hp : MidPathAvoid net G uid vid B V' eff' allowV stopEp n ep1 c1 ep2 c2 W) (hNoB2Before : ∀ ep c ep' c' w (hs : MidStepEdge net G uid vid B V' eff' allowV ep c ep' c' w), ep ≠ hitEp → ¬ MidStepIsB2 hs) :
    (MidPathAvoid2 net G uid vid B V' eff' allowV stopEp hitEp n ep1 c1 ep2 c2 W ∧ ep2 ≠ hitEp) ∨ ∃ n1 n2 cM W1 W2, n1 + n2 = n ∧ PointwiseEq W (PosHomeo.comp W1 W2) ∧ MidPathAvoid2 net G uid vid B V' eff' allowV stopEp hitEp n1 ep1 c1 hitEp cM W1 ∧ MidPathAvoid net G uid vid B V' eff' allowV stopEp n2 hitEp cM ep2 c2 W2 := by
  induction hp with
  | refl ep c =>
    rcases Decidable.em (ep = hitEp) with rfl | hne
    { exact Or.inr ⟨0, 0, c, PosHomeo.id, PosHomeo.id, rfl, fun _ => rfl, MidPathAvoid2.refl _ _, MidPathAvoid.refl _ _⟩ }; { exact Or.inl ⟨MidPathAvoid2.refl _ _, hne⟩ }
  | @step m a b e ca cb ce wStep Wrest hne hs hrest ih =>
    rcases Decidable.em (a = hitEp) with rfl | hneH
    · exact Or.inr ⟨0, m + 1, ca, PosHomeo.id, PosHomeo.comp wStep Wrest, by omega, fun _ => rfl, MidPathAvoid2.refl _ _, MidPathAvoid.step hne hs hrest⟩
    · have hnb := hNoB2Before a ca b cb wStep hs hneH
      rcases ih with ⟨hpA, hne2⟩ | ⟨n1, n2, cM, W1, W2, hlen, hWeq, hp1, hp2⟩
      { exact Or.inl ⟨MidPathAvoid2.step hne hneH hs hnb hpA, hne2⟩ }; { refine Or.inr ⟨n1 + 1, n2, cM, PosHomeo.comp wStep W1, W2, by omega, fun t => ?_, MidPathAvoid2.step hne hneH hs hnb hp1, hp2⟩; change Wrest.fwd (wStep.fwd t) = W2.fwd (W1.fwd (wStep.fwd t)); exact hWeq (wStep.fwd t) }
private theorem midPathAvoid_from_sock2 {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {u v : OpNode} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (huid : u.id = uid) (hvid : v.id = vid) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} {stopEp : PortEndpoint} {n : Nat} {c1 c2 : TokCtx} {ep : PortEndpoint} {W : PosHomeo} (hp : MidPathAvoid net G uid vid B V' eff' false stopEp n (.sock 2) c1 ep c2 W) : (ep = .sock 2 ∧ PointwiseEq W PosHomeo.id ∧ TokSwapEquiv c1 c2) ∨
    (∃ nT cMid Wt, nT < n ∧ PointwiseEq W (PosHomeo.comp B.inv Wt) ∧ TokSwapEquiv c1 cMid ∧ V' (.sock 2) cMid ∧ MidPathAvoid net G uid vid B V' eff' false stopEp nT (.sock 0) (mapTokCtx B.inv cMid) ep c2 Wt) := by
  generalize hst : PortEndpoint.sock 2 = stEp at hp; induction hp with
  | refl ep' c' => subst hst; exact Or.inl ⟨rfl, fun _ => rfl, TokSwapEquiv.refl c'⟩
  | @step m a b e ca cb ce wStep Wrest hne hs hrest ih =>
    cases hs with
    | swap _ _ hsw =>
      rcases ih hst with ⟨hep, hW, hsw2⟩ | ⟨nT, cM, Wt, hlt, hW, hsw2, hvM, hpT⟩
      { exact Or.inl ⟨hep, fun t => hW t, tokSwapEquiv_trans hsw hsw2⟩ }; { exact Or.inr ⟨nT, cM, Wt, by omega, fun t => hW t, tokSwapEquiv_trans hsw hsw2, hvM, hpT⟩ }
    | bridge2 _ hv2 => exact Or.inr ⟨m, ca, Wrest, by omega, fun _ => rfl, TokSwapEquiv.refl ca, hv2, hrest⟩ | vApp1 ha _ _ _ _ => cases ha | baseWire ew hew _ _ => exact False.elim ((detachAux4_src_ne_sock12 G hu hv huid hvid hut hvt (List.mem_filter.mp hew).1).2 hst.symm) | bridge1 _ _ => cases hst | app0 _ _ _ _ _ => cases hst | app1 _ _ _ _ _ => cases hst | lamOut _ _ _ _ _ => cases hst | dupPos _ _ _ bp _ _ => cases bp <;> cases hst | dupNeg _ _ _ _ _ _ => cases hst
private theorem arg_stay_pull {net : OpNet} (G : FanTokNetCert net) (uid vid : Nat) (hneUV : vid ≠ uid) {B : PosHomeo} {V' : PortEndpoint → TokCtx → Prop} {eff' : Nat → FanIntv} (inArg : Nat → Bool) (notArgU : inArg uid = false) (notArgV : inArg vid = false) (relD : PortEndpoint → Nat) (ArgLow : PortEndpoint → TokCtx → Prop) (Pv1 : TokCtx → Prop) (Pcl : FanTok → Prop) (hPv1P : ∀ c, Pv1 c → ∀ q ∈ c, Pcl q.1) (hV_arg : ∀ id sl, inArg id = true → ∀ c, V' (.node id sl) c ↔ match relD (.node id sl) with
        | 0 => Pv1 c | k + 1 => SplitTokWF c ∧ ArgLow (.node id sl) (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl)
    (hV_swap : ∀ ep, DisjTokSwapClosed (V' ep))
    (hV_wire : ∀ e ∈ removeMainOpWire uid vid net.wires, ∀ c, V' (detachAux4 uid vid e.src) c → V' (detachAux4 uid vid e.dst) (mapTokCtx e.weight c))
    (hV_app : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .negTag .app → ∀ c, (V' (.node nd.id .p0) c → V' (.node nd.id .p2) c) ∧ (V' (.node nd.id .p1) c → V' (.node nd.id .p2) c))
    (hV_fan : ∀ nd ∈ removeOpNodes uid vid net.nodes, isFanTag nd.tag → ∀ b c1 c2, (nd.tag = .posTag .dupPos → PopTokCtx ⟨nd.fanIntv, eff' nd.id⟩ b c2 c1 → V' (if b then .node nd.id .p2 else .node nd.id .p1) c1 → V' (.node nd.id .p0) c2) ∧ (nd.tag = .negTag .dupNeg → PopTokCtx ⟨nd.fanIntv, eff' nd.id⟩ b c1 c2 → V' (.node nd.id .p0) c1 → V' (if b then .node nd.id .p2 else .node nd.id .p1) c2))
    (hE_arg : ∀ nd ∈ removeOpNodes uid vid net.nodes, inArg nd.id = true → eff' nd.id = G.U.eff nd.id)
    (hArgLam : ∀ nd ∈ removeOpNodes uid vid net.nodes, inArg nd.id = true → nd.tag = .posTag .lam → relD (.node nd.id .p1) = relD (.node nd.id .p0) + 1 ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0) + 1 ∧ (∀ c, ArgLow (.node nd.id .p0) c ↔ c = []) ∧ (∀ c, ArgLow (.node nd.id .p2) c ↔ c = []))
    (hArgApp : ∀ nd ∈ removeOpNodes uid vid net.nodes, inArg nd.id = true → nd.tag = .negTag .app → relD (.node nd.id .p1) = relD (.node nd.id .p0) ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0))
    (hArgFan : ∀ nd ∈ removeOpNodes uid vid net.nodes, inArg nd.id = true → isFanTag nd.tag → relD (.node nd.id .p1) = relD (.node nd.id .p0) ∧ relD (.node nd.id .p2) = relD (.node nd.id .p0) ∧ 1 ≤ relD (.node nd.id .p0) ∧ TokHiLeOne ⟨nd.fanIntv, G.U.eff nd.id⟩)
    (hArgW : ∀ e ∈ removeMainOpWire uid vid net.wires, (e.dst = .node vid .p1 → epInPred inArg e.src = true ∧ relD e.src = 0 ∧ ∀ t : FanTok, Pcl t → mapTok e.weight t = t) ∧ e.src ≠ .node vid .p1 ∧ (e.dst ≠ .node vid .p1 → epInPred inArg e.src = epInPred inArg e.dst) ∧ (epInPred inArg e.src = true → epInPred inArg e.dst = true → (relD e.src = 0 ↔ relD e.dst = 0) ∧ (∀ t : FanTok, Pcl t → mapTok e.weight (shiftUpTokIter (relD e.src) t) = shiftUpTokIter (relD e.dst) t) ∧ (1 ≤ relD e.src → ∀ cl, ArgLow e.src cl → AllTokHiLeOne (mapTokCtx e.weight cl))))
    (c0 : TokCtx)
    (hArgPreW : ∀ e ∈ removeMainOpWire uid vid net.wires, epInPred inArg e.src = true → (e.dst = .node vid .p1 → mapTokCtx e.weight c0 = c0) ∧ (epInPred inArg e.dst = true → mapTokCtx e.weight (shiftUpTokCtxIter (relD e.src) c0) = shiftUpTokCtxIter (relD e.dst) c0))
    {L : OpNode} (hLr : L ∈ removeOpNodes uid vid net.nodes) (hLt : L.tag = .posTag .lam)
    {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo}
    (hIn1 : epInPred inArg ep1 = true)
    (hV1 : V' ep1 c1)
    (hG1 : G.U.Valid ep1 (argPullCtx relD c0 ep1 c1))
    {allowV : Bool}
    (hp : MidPathAvoid2 net G uid vid B V' eff' allowV (.node L.id .p2) (.sock 2) n ep1 c1 ep2 c2 W) :
    (epInPred inArg ep2 = true ∨ ep2 = .sock 2) ∧
    (∃ Wp, PointwiseEq Wp W ∧ FanPathAvoid net G (.node L.id .p2) ep1 (argPullCtx relD c0 ep1 c1) (argSimEp vid ep2) (argPullCtx relD c0 ep2 c2) Wp) ∧
    (∀ cl1, argClRel relD ep1 c1 cl1 → epInPred inArg ep2 = true → ∃ cl2, argClRel relD ep2 c2 cl2 ∧ TokSwapEquiv cl2 cl1) := by
  have hL := (List.mem_filter.mp hLr).1; have hNeUV : ∀ id, inArg id = true → id ≠ uid ∧ id ≠ vid := fun id hi => ⟨(fun h => by rw [h, notArgU] at hi; cases hi), (fun h => by rw [h, notArgV] at hi; cases hi)⟩
  have hDetArg : ∀ ep, epInPred inArg ep = true → detachAux4 uid vid ep = ep := fun ep hi => by
    cases ep with | root | sock _ => cases hi | node id sl => dsimp only [epInPred] at hi; have hne := hNeUV id hi; unfold detachAux4; simp [hne.1, hne.2]
  have hDetArgInv : ∀ ep, (∀ k, ep ≠ .sock k) → epInPred inArg (detachAux4 uid vid ep) = true → detachAux4 uid vid ep = ep ∧ epInPred inArg ep = true := by
    intro ep hns hi; unfold detachAux4 at hi ⊢; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0] at hi; cases hi
    · rw [if_neg h0] at hi ⊢; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1] at hi; cases hi
      · rw [if_neg h1] at hi ⊢; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · rw [if_pos h2] at hi; cases hi
        · rw [if_neg h2] at hi ⊢; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3] at hi; cases hi
          · rw [if_neg h3] at hi ⊢; exact ⟨rfl, hi⟩
  have hDetV1 : detachAux4 uid vid (.node vid .p1) = .sock 2 := by unfold detachAux4; rw [if_neg (by intro h; have h' := beq_iff_eq.mp h; injection h' with hi _; exact hneUV hi), if_neg (by intro h; have h' := beq_iff_eq.mp h; injection h' with _ hs; cases hs), if_pos (beq_iff_eq.mpr rfl)]
  have hMapFix : ∀ (w : PosHomeo) (cs : TokCtx), (∀ t : FanTok, Pcl t → mapTok w t = t) → (∀ q ∈ cs, Pcl q.1) → mapTokCtx w cs = cs := by
    intro w cs hfix hP; induction cs with
    | nil => rfl
    | cons q r ih => rcases q with ⟨t, b⟩; simp only [mapTokCtx, List.map, hfix t (hP (t, b) (List.mem_cons_self ..))]; exact congrArg _ (ih (fun x hx => hP x (List.mem_cons_of_mem _ hx)))
  have hArgPullEq : ∀ ep, epInPred inArg ep = true → ∀ c, argPullCtx relD c0 ep c = match relD ep with | 0 => c0 | k + 1 => lowTokPart c ++ shiftUpTokCtxIter (k + 1) c0 := fun ep hIn c => by
    cases ep with | root | sock _ => cases hIn | node _ _ => rfl
  revert hIn1 hV1 hG1; induction hp with
  | refl ep c =>
    intro hIn1 _ _
    have hepNotS2 : argSimEp vid ep = ep := by cases ep with | root => rfl | node _ _ => rfl | sock _ => cases hIn1
    refine ⟨Or.inl hIn1, ⟨PosHomeo.id, fun _ => rfl, by rw [hepNotS2]; exact FanPathAvoid.refl _ _⟩, fun cl1 hcl1 _ => ⟨cl1, hcl1, TokSwapEquiv.refl cl1⟩⟩
  | @step m a b e ca cb ce wStep Wrest hne1 hne2 hs hnb hrest ih =>
    intro hIn1 hV1 hG1; cases hs with
    | bridge1 _ _ => cases hIn1 | bridge2 _ _ => exact False.elim (hnb trivial) | vApp1 _ _ _ _ _ => cases hIn1
    | swap _ _ hsw =>
      have hV2 : V' a cb := (tokSwapEquiv_disjSwapClosed (hV_swap a) hsw).mp hV1
      have hP1eq : argPullCtx relD c0 a ca = match relD a with | 0 => c0 | k + 1 => lowTokPart ca ++ shiftUpTokCtxIter (k + 1) c0 := hArgPullEq a hIn1 ca
      have hP2eq : argPullCtx relD c0 a cb = match relD a with | 0 => c0 | k + 1 => lowTokPart cb ++ shiftUpTokCtxIter (k + 1) c0 := hArgPullEq a hIn1 cb
      have hStep1 : ∃ W1, PointwiseEq W1 PosHomeo.id ∧ FanPathAvoid net G (.node L.id .p2) a (argPullCtx relD c0 a ca) a (argPullCtx relD c0 a cb) W1 := by rw [hP1eq, hP2eq]; rw [hP1eq] at hG1; cases hd : relD a with | zero => exact ⟨PosHomeo.id, fun _ => rfl, FanPathAvoid.refl _ _⟩ | succ k => rw [hd] at hG1; exact ⟨PosHomeo.comp PosHomeo.id PosHomeo.id, fun _ => rfl, FanPathAvoid.step hne1 (FanStepEdge.swap a hG1 (tokSwapEquiv_append_right (tokSwapEquiv_lowTokPart hsw) _)) (FanPathAvoid.refl _ _)⟩
      obtain ⟨W1, hW1, hP1⟩ := hStep1; obtain ⟨hInE, ⟨W2, hW2, hP2⟩, hCl2⟩ := ih hIn1 hV2 (fanPathAvoid_valid_dst hG1 hP1); obtain ⟨Wtot, hWtot, hPtot⟩ := fanPathAvoid_trans hP1 hP2; refine ⟨hInE, ⟨Wtot, fun t => by rw [hWtot t]; change W2.fwd (W1.fwd t) = Wrest.fwd t; rw [hW1 t, hW2 _]; rfl, hPtot⟩, fun cl1 hcl1 hinE => ?_⟩
      have hclMid : ∃ clm, argClRel relD a cb clm ∧ TokSwapEquiv clm cl1 := by dsimp only [argClRel] at hcl1 ⊢; cases hd : relD a with | zero => rw [hd] at hcl1; subst hcl1; exact ⟨cb, rfl, tokSwapEquiv_symm hsw⟩ | succ k => rw [hd] at hcl1; have hhi := tokSwapEquiv_highTokPart hsw; rw [hcl1] at hhi; obtain ⟨clm, hswM, hEqM⟩ := tokSwapEquiv_shiftUpTokCtxIter_back (k + 1) hhi; exact ⟨clm, hEqM, tokSwapEquiv_symm hswM⟩
      obtain ⟨clm, hclm, hswM⟩ := hclMid; obtain ⟨cl2, hcl2, hsw2⟩ := hCl2 clm hclm hinE; exact ⟨cl2, hcl2, tokSwapEquiv_trans hsw2 hswM⟩
    | baseWire ew hew _ hvS =>
      have he0 := (List.mem_filter.mp hew).1; have hns := G.freshWF.noSock ew he0; obtain ⟨hDetS, hInS⟩ := hDetArgInv ew.src (fun k => (hns k).1) hIn1; have hwp := hArgW ew hew; have hpreW := hArgPreW ew hew hInS; rcases Decidable.em (ew.dst = .node vid .p1) with hdv1 | hdv1
      · have hdS0 := (hwp.1 hdv1).2.1; have hDetD : detachAux4 uid vid ew.dst = .sock 2 := by rw [hdv1]; exact hDetV1
        rw [hDetD] at hrest; cases hrest with
        | step _ hneS2 _ _ _ => exact False.elim (hneS2 rfl)
        | refl _ _ =>
          have hG1' : G.U.Valid ew.src c0 := (by rw [hDetS, hArgPullEq ew.src hInS ca, hdS0] at hG1; exact hG1); have hEdge1 : FanStepEdge net G ew.src c0 (.node vid .p1) c0 ew.weight := by rw [← hdv1]; have h := FanStepEdge.wire ew he0 c0 hG1'; rwa [hpreW.1 hdv1] at h
          have hP1 : FanPathAvoid net G (.node L.id .p2) ew.src c0 (.node vid .p1) c0 (PosHomeo.comp ew.weight PosHomeo.id) := FanPathAvoid.step (wire_src_ne_lam_p2 G hL hLt he0) hEdge1 (FanPathAvoid.refl _ _); refine ⟨Or.inr rfl, ⟨PosHomeo.comp ew.weight PosHomeo.id, fun _ => rfl, ?_⟩, fun _ _ h => by cases h⟩; rw [hDetS, hArgPullEq ew.src hInS ca, hdS0]; exact hP1
      · have hInD : epInPred inArg ew.dst = true := (by rw [← hwp.2.2.1 hdv1]; exact hInS); have hDetD := hDetArg ew.dst hInD; have hV2 : V' (detachAux4 uid vid ew.dst) (mapTokCtx ew.weight ca) := hV_wire ew hew ca hvS; obtain ⟨hd0iff, hShW, hLoW⟩ := hwp.2.2.2 hInS hInD; have hV1' : V' ew.src ca := by rwa [hDetS] at hV1
        have hG1' : G.U.Valid ew.src (match relD ew.src with | 0 => c0 | k + 1 => lowTokPart ca ++ shiftUpTokCtxIter (k + 1) c0) := by rwa [hDetS, hArgPullEq ew.src hInS ca] at hG1
        have hStep1 : FanStepEdge net G ew.src (match relD ew.src with | 0 => c0 | k + 1 => lowTokPart ca ++ shiftUpTokCtxIter (k + 1) c0) ew.dst (match relD ew.dst with | 0 => c0 | k + 1 => lowTokPart (mapTokCtx ew.weight ca) ++ shiftUpTokCtxIter (k + 1) c0) ew.weight ∧ (∀ cl1, argClRel relD ew.src ca cl1 → argClRel relD ew.dst (mapTokCtx ew.weight ca) cl1) := by
          cases hds : relD ew.src with
          | zero =>
            have hdd := hd0iff.mp hds; rw [hds] at hG1'; rw [hdd]; have hwC0 : mapTokCtx ew.weight c0 = c0 := by have h := hpreW.2 hInD; rw [hds, hdd] at h; exact h
            have hEdge : FanStepEdge net G ew.src c0 ew.dst c0 ew.weight := (by have h := FanStepEdge.wire ew he0 c0 hG1'; rwa [hwC0] at h); refine ⟨hEdge, fun cl1 hcl1 => ?_⟩
            dsimp only [argClRel] at hcl1 ⊢; rw [hds] at hcl1; rw [hdd]; cases hsEp : ew.src with
            | root | sock _ => rw [hsEp] at hInS; cases hInS
            | node idS slS =>
              rw [hsEp] at hInS hV1' hds; have hPv := (hV_arg idS slS hInS ca).mp hV1'; rw [hds] at hPv; have hfix : ∀ t : FanTok, Pcl t → mapTok ew.weight t = t := fun t ht => by have h := hShW t ht; rw [hsEp, hds, hdd] at h; exact h
              rw [hMapFix ew.weight ca hfix (hPv1P ca hPv)]; exact hcl1
          | succ ks =>
            cases hdd : relD ew.dst with
            | zero => exfalso; have := hd0iff.mpr hdd; rw [hds] at this; cases this
            | succ kd =>
              rw [hds] at hG1'; cases hsEp : ew.src with
              | root | sock _ => rw [hsEp] at hInS; cases hInS
              | node idS slS =>
                rw [hsEp] at hInS hV1' hds hG1'; have hPv := (hV_arg idS slS hInS ca).mp hV1'; rw [hds] at hPv; obtain ⟨hsp, hAL, cl0, hhi0, hPvCl0⟩ := hPv; have hshE : ∀ t : FanTok, Pcl t → mapTok ew.weight (shiftUpTokIter (ks + 1) t) = shiftUpTokIter (kd + 1) t := fun t ht => by have h := hShW t ht; rw [hsEp, hds, hdd] at h; exact h
                have hm := mapTokCtx_split_preserves_gen ew.weight (ks + 1) (kd + 1) (by omega) hshE hsp (hPv1P cl0 hPvCl0) hhi0 (hLoW (by rw [hsEp, hds]; omega) _ (by rw [← hsEp] at hAL; exact hAL)); have hwC0 : mapTokCtx ew.weight (shiftUpTokCtxIter (ks + 1) c0) = shiftUpTokCtxIter (kd + 1) c0 := by have h := hpreW.2 hInD; rw [hsEp, hds, hdd] at h; exact h
                have hEdge : FanStepEdge net G (.node idS slS) (lowTokPart ca ++ shiftUpTokCtxIter (ks + 1) c0) ew.dst (lowTokPart (mapTokCtx ew.weight ca) ++ shiftUpTokCtxIter (kd + 1) c0) ew.weight := (by rw [hm.2.1, ← hwC0, ← mapTokCtx_append, ← hsEp]; exact FanStepEdge.wire ew he0 _ (by rw [hsEp]; exact hG1')); refine ⟨hEdge, fun cl1 hcl1 => ?_⟩; dsimp only [argClRel] at hcl1 ⊢; rw [hds] at hcl1; rw [hdd]; rw [hhi0] at hcl1
                have hgo : ∀ k {x y : TokCtx}, shiftUpTokCtxIter k x = shiftUpTokCtxIter k y → x = y := by intro k; induction k with | zero => intro _ _ h; exact h | succ k' ihk => intro x y h; exact ihk (shiftUpTokCtx_inj h)
                rw [← hgo (ks + 1) hcl1]; exact hm.2.2
        obtain ⟨hEdge, hCl1⟩ := hStep1; have hG2 : G.U.Valid (detachAux4 uid vid ew.dst) (argPullCtx relD c0 (detachAux4 uid vid ew.dst) (mapTokCtx ew.weight ca)) := by rw [hDetD, hArgPullEq ew.dst hInD]; exact fanStepEdge_valid_dst hEdge
        obtain ⟨hInE, ⟨W2, hW2, hP2⟩, hCl2⟩ := ih (by rw [hDetD]; exact hInD) hV2 hG2; refine ⟨hInE, ⟨PosHomeo.comp ew.weight W2, fun t => by change W2.fwd (ew.weight.fwd t) = Wrest.fwd (ew.weight.fwd t); rw [hW2 _], ?_⟩, fun cl1 hcl1 hinE => ?_⟩; { rw [hDetS, hArgPullEq ew.src hInS ca]; rw [hDetD, hArgPullEq ew.dst hInD] at hP2; exact FanPathAvoid.step (wire_src_ne_lam_p2 G hL hLt he0) hEdge hP2 }; { rw [hDetS] at hcl1; exact hCl2 cl1 (by rw [hDetD]; exact hCl1 cl1 hcl1) hinE }
    | app0 nd hnd ht _ _ =>
      have hV2 := (hV_app nd hnd ht ca).1 hV1; have hdEq := (hArgApp nd hnd hIn1 ht).2; have hEdge : FanStepEdge net G (.node nd.id .p0) (argPullCtx relD c0 (.node nd.id .p0) ca) (.node nd.id .p2) (argPullCtx relD c0 (.node nd.id .p2) ca) PosHomeo.id := by dsimp only [argPullCtx]; rw [hdEq]; exact FanStepEdge.app0 nd (List.mem_filter.mp hnd).1 ht _ hG1
      obtain ⟨hInE, ⟨W2, hW2, hP2⟩, hCl2⟩ := ih hIn1 hV2 (fanStepEdge_valid_dst hEdge); exact ⟨hInE, ⟨PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hEdge hP2⟩, fun cl1 hcl1 hinE => hCl2 cl1 (by dsimp only [argClRel] at hcl1 ⊢; rw [hdEq]; exact hcl1) hinE⟩
    | app1 nd hnd ht _ _ =>
      have hV2 := (hV_app nd hnd ht ca).2 hV1; have hd1 := (hArgApp nd hnd hIn1 ht).1; have hd2 := (hArgApp nd hnd hIn1 ht).2; have hEdge : FanStepEdge net G (.node nd.id .p1) (argPullCtx relD c0 (.node nd.id .p1) ca) (.node nd.id .p2) (argPullCtx relD c0 (.node nd.id .p2) ca) PosHomeo.id := by dsimp only [argPullCtx]; rw [hd2, ← hd1]; exact FanStepEdge.app1 nd (List.mem_filter.mp hnd).1 ht _ hG1
      obtain ⟨hInE, ⟨W2, hW2, hP2⟩, hCl2⟩ := ih hIn1 hV2 (fanStepEdge_valid_dst hEdge); exact ⟨hInE, ⟨PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hEdge hP2⟩, fun cl1 hcl1 hinE => hCl2 cl1 (by dsimp only [argClRel] at hcl1 ⊢; rw [hd2, ← hd1]; exact hcl1) hinE⟩
    | lamOut nd hnd ht _ hv0 =>
      have hnd0 := (List.mem_filter.mp hnd).1; obtain ⟨_, hd2, hAL0, hAL2⟩ := hArgLam nd hnd hIn1 ht; have hV2' := (hV_arg nd.id .p2 hIn1 (shiftUpTokCtx cb)).mp hV1; rw [hd2] at hV2'; have hlo2 : lowTokPart (shiftUpTokCtx cb) = [] := (hAL2 _).mp hV2'.2.1; have hG1' : G.U.Valid (.node nd.id .p2) (shiftUpTokCtxIter (relD (.node nd.id .p0) + 1) c0) := by dsimp only [argPullCtx] at hG1; rw [hd2] at hG1; dsimp only at hG1; rw [hlo2, List.nil_append] at hG1; exact hG1
      have hG0 : G.U.Valid (.node nd.id .p0) (shiftUpTokCtxIter (relD (.node nd.id .p0)) c0) := (by obtain ⟨c0', hc0', hsh⟩ := ((G.U.lamLaw nd hnd0 ht).1 _).mp hG1'; rw [shiftUpTokCtx_inj hsh]; exact hc0'); have hV0' := (hV_arg nd.id .p0 hIn1 cb).mp hv0
      have hDstEq : argPullCtx relD c0 (.node nd.id .p0) cb = shiftUpTokCtxIter (relD (.node nd.id .p0)) c0 := by dsimp only [argPullCtx]; cases h0d : relD (.node nd.id .p0) with | zero => rfl | succ k => rw [h0d] at hV0'; dsimp only; rw [(hAL0 _).mp hV0'.2.1, List.nil_append]
      have hSrcEq : argPullCtx relD c0 (.node nd.id .p2) (shiftUpTokCtx cb) = shiftUpTokCtx (shiftUpTokCtxIter (relD (.node nd.id .p0)) c0) := (by dsimp only [argPullCtx]; rw [hd2]; dsimp only; rw [hlo2, List.nil_append]; rfl); have hEdge : FanStepEdge net G (.node nd.id .p2) (argPullCtx relD c0 (.node nd.id .p2) (shiftUpTokCtx cb)) (.node nd.id .p0) (argPullCtx relD c0 (.node nd.id .p0) cb) genX := by rw [hSrcEq, hDstEq]; exact FanStepEdge.lamOut nd hnd0 ht _ hG0
      obtain ⟨hInE, ⟨W2, hW2, hP2⟩, hCl2⟩ := ih hIn1 hv0 (fanStepEdge_valid_dst hEdge); refine ⟨hInE, ⟨PosHomeo.comp genX W2, fun t => by change W2.fwd (genX.fwd t) = Wrest.fwd (genX.fwd t); rw [hW2 _], FanPathAvoid.step hne1 hEdge hP2⟩, fun cl1 hcl1 hinE => ?_⟩; dsimp only [argClRel] at hcl1; rw [hd2] at hcl1; dsimp only at hcl1; rw [highTokPart_of_allTokGeOne (shiftUpTokCtx_allTokGeOne cb)] at hcl1; have hcEq : cb = shiftUpTokCtxIter (relD (.node nd.id .p0)) cl1 := shiftUpTokCtx_inj hcl1
      have hcl0 : argClRel relD (.node nd.id .p0) cb cl1 := by dsimp only [argClRel]; cases h0d : relD (.node nd.id .p0) with | zero => rw [h0d] at hcEq; exact hcEq | succ k => rw [h0d] at hcEq; rw [hcEq, highTokPart_of_allTokGeOne (shiftUpTokCtxIter_allTokGeOne k cl1)]
      exact hCl2 cl1 hcl0 hinE
    | dupPos nd hnd ht bp hpop hvBr =>
      have hnd0 := (List.mem_filter.mp hnd).1; have hV2 := (hV_fan nd hnd (Or.inl ht) bp _ _).1 ht hpop hV1; have hInNd : inArg nd.id = true := by cases bp <;> exact hIn1
      obtain ⟨hd1, hd2, hdge1, hThi⟩ := hArgFan nd hnd hInNd (Or.inl ht); obtain ⟨k, hk⟩ : ∃ k, relD (.node nd.id .p0) = k + 1 := ⟨relD (.node nd.id .p0) - 1, by omega⟩; have hTwf : (⟨nd.fanIntv, G.U.eff nd.id⟩ : FanTok).WF := ⟨nd.fanIntv_wf, G.U.effWF nd hnd0 (Or.inl ht)⟩; rw [hE_arg nd hnd hInNd] at hpop; have hdBr : relD (if bp then .node nd.id .p2 else .node nd.id .p1) = k + 1 := by cases bp <;> simp only [Bool.false_eq_true, ↓reduceIte, hd1, hd2, hk]
      have hsp1 : SplitTokWF ca := (by cases bp; exact ((hV_arg nd.id .p1 hInNd ca).mp hV1 |> fun h => by rw [hd1, hk] at h; exact h.1); exact ((hV_arg nd.id .p2 hInNd ca).mp hV1 |> fun h => by rw [hd2, hk] at h; exact h.1)); have hsp2 := (popTokCtx_hiLeOne_split hTwf hThi hpop).2 hsp1; obtain ⟨_, hhiEq, hpopL⟩ := (popTokCtx_hiLeOne_split hTwf hThi hpop).1 hsp2; have hSrcEq : argPullCtx relD c0 (if bp then .node nd.id .p2 else .node nd.id .p1) ca = lowTokPart ca ++ shiftUpTokCtxIter (k + 1) c0 := by rw [hArgPullEq _ hIn1 ca, hdBr]
      have hDstEq : argPullCtx relD c0 (.node nd.id .p0) cb = lowTokPart cb ++ shiftUpTokCtxIter (k + 1) c0 := (by dsimp only [argPullCtx]; rw [hk]); have hEdge : FanStepEdge net G (if bp then .node nd.id .p2 else .node nd.id .p1) (argPullCtx relD c0 (if bp then .node nd.id .p2 else .node nd.id .p1) ca) (.node nd.id .p0) (argPullCtx relD c0 (.node nd.id .p0) cb) PosHomeo.id := by rw [hSrcEq, hDstEq]; exact FanStepEdge.dupPos nd hnd0 ht bp (popTokCtx_append_left _ hpopL) (by rw [hSrcEq] at hG1; exact hG1)
      obtain ⟨hInE, ⟨W2, hW2, hP2⟩, hCl2⟩ := ih hInNd hV2 (fanStepEdge_valid_dst hEdge); refine ⟨hInE, ⟨PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, FanPathAvoid.step hne1 hEdge hP2⟩, fun cl1 hcl1 hinE => ?_⟩; dsimp only [argClRel] at hcl1; rw [hdBr] at hcl1; exact hCl2 cl1 (by dsimp only [argClRel]; rw [hk, ← hhiEq]; exact hcl1) hinE
    | dupNeg nd hnd ht bp hpop _ =>
      have hnd0 := (List.mem_filter.mp hnd).1; have hV2 := (hV_fan nd hnd (Or.inr ht) bp _ _).2 ht hpop hV1; obtain ⟨hd1, hd2, hdge1, hThi⟩ := hArgFan nd hnd hIn1 (Or.inr ht); obtain ⟨k, hk⟩ : ∃ k, relD (.node nd.id .p0) = k + 1 := ⟨relD (.node nd.id .p0) - 1, by omega⟩; have hTwf : (⟨nd.fanIntv, G.U.eff nd.id⟩ : FanTok).WF := ⟨nd.fanIntv_wf, G.U.effWF nd hnd0 (Or.inr ht)⟩; rw [hE_arg nd hnd hIn1] at hpop; have hdBr : relD (if bp then .node nd.id .p2 else .node nd.id .p1) = k + 1 := by cases bp <;> simp only [Bool.false_eq_true, ↓reduceIte, hd1, hd2, hk]
      have hsp1 : SplitTokWF ca := (by have h := (hV_arg nd.id .p0 hIn1 ca).mp hV1; rw [hk] at h; exact h.1); obtain ⟨_, hhiEq, hpopL⟩ := (popTokCtx_hiLeOne_split hTwf hThi hpop).1 hsp1; have hIn2 : epInPred inArg (if bp then .node nd.id .p2 else .node nd.id .p1) = true := by cases bp <;> exact hIn1
      have hSrcEq : argPullCtx relD c0 (.node nd.id .p0) ca = lowTokPart ca ++ shiftUpTokCtxIter (k + 1) c0 := (by dsimp only [argPullCtx]; rw [hk]); have hDstEq : argPullCtx relD c0 (if bp then .node nd.id .p2 else .node nd.id .p1) cb = lowTokPart cb ++ shiftUpTokCtxIter (k + 1) c0 := by rw [hArgPullEq _ hIn2 cb, hdBr]
      have hEdge : FanStepEdge net G (.node nd.id .p0) (argPullCtx relD c0 (.node nd.id .p0) ca) (if bp then .node nd.id .p2 else .node nd.id .p1) (argPullCtx relD c0 (if bp then .node nd.id .p2 else .node nd.id .p1) cb) PosHomeo.id := by rw [hSrcEq, hDstEq]; exact FanStepEdge.dupNeg nd hnd0 ht bp (popTokCtx_append_left _ hpopL) (by rw [hSrcEq] at hG1; exact hG1)
      obtain ⟨hInE, ⟨W2, hW2, hP2⟩, hCl2⟩ := ih hIn2 hV2 (fanStepEdge_valid_dst hEdge); refine ⟨hInE, ⟨PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, FanPathAvoid.step hne1 hEdge hP2⟩, fun cl1 hcl1 hinE => ?_⟩; dsimp only [argClRel] at hcl1; rw [hk] at hcl1; exact hCl2 cl1 (by dsimp only [argClRel]; rw [hdBr, hhiEq]; exact hcl1) hinE
private theorem beta_nb_highNonLinear {net : OpNet} (C : GlobalNBH1NetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v) (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) (hNL : NonLinearHighBetaTok net C.all9 uid vid) : GlobalNBH1NetInv (stepOpNet nbBridgeOf net uid vid).1 := by
  let G := C.all9; obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv; have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := (by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2); have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hALaw := G.U.appLaw v hv hvt; rw [hvid] at hALaw; obtain ⟨hL2, LowU, hLowUB, hLowUSw, hLowUR, hL1⟩ := G.U.lamLaw u hu hut; rw [huid] at hL1 hL2; let B := nativeBetaBridge em.weight; have hSh := beta_common_shell nbBridgeOf G uid vid u v em hfu hfv hfm hut hvt; rw [hSh.eq]
  have hneUV : vid ≠ uid := fun h => by subst h; rw [hfu] at hfv; injection hfv with huv; subst huv; rw [hut] at hvt; cases hvt
  have hu0E : ∀ c, G.U.Valid (.node uid .p0) c ↔ c = [] := fun c => by rw [hmLaw c, hNL.v0Empty]; exact ⟨(fun h => by cases c with | nil => rfl | cons _ _ => cases h), (fun h => by rw [h]; rfl)⟩
  have hu2E : ∀ c, G.U.Valid (.node uid .p2) c ↔ c = [] := fun c => by rw [hL2 c]; exact ⟨(fun ⟨c0, hc0, heq⟩ => by rw [(hu0E c0).mp hc0] at heq; exact heq), (fun h => ⟨[], (hu0E []).mpr rfl, by rw [h]; rfl⟩)⟩
  have hv2E : ∀ c, G.U.Valid (.node vid .p2) c ↔ c = [] := fun c => by rw [hALaw.2 c, hNL.v0Empty]
  have hu1Hi : ∀ c, G.U.Valid (.node uid .p1) c → AllTokHiLeOne c := by
    intro c hc; obtain ⟨hsp, _, c0, hhi, hc0⟩ := (hL1 c).mp hc; rw [(hu0E c0).mp hc0] at hhi
    intro p hp; rcases (hsp p hp).2 with h1 | h2; exact h1
    have hm : p ∈ highTokPart c := List.mem_filter.mpr ⟨hp, (isTokGeOneBool_iff p.1).mpr h2⟩; rw [hhi] at hm; cases hm
  let Pv1 (c : TokCtx) : Prop := G.U.Valid (.node uid .p1) (mapTokCtx B.inv c); have hPv1_wf : ∀ c, Pv1 c → AllTokWF c := fun c hc => by have h1 := mapTokCtx_allTokWF B (G.U.wfCtx _ _ hc); rwa [mapTokCtx_fwd_bwd] at h1
  have hPv1_hi : ∀ c, Pv1 c → AllTokHiLeOne c := by intro c hc p hp; have hB1 : B.fwd PosRat.one < PosRat.one := nativeBetaBridge_subOne net.eventClock em.weight; have hinv : (mapTok B.inv p.1, p.2) ∈ mapTokCtx B.inv c := List.mem_map.mpr ⟨p, hp, rfl⟩; have hlo := hu1Hi _ hc _ hinv; have h1 : B.fwd (B.bwd p.1.fan.hi) ≤ PosRat.one := PosRat.le_trans (B.mono hlo.1) (PosRat.le_of_lt hB1); rw [B.fwd_bwd] at h1; have h2 : B.fwd (B.bwd p.1.eff.hi) ≤ PosRat.one := PosRat.le_trans (B.mono hlo.2) (PosRat.le_of_lt hB1); rw [B.fwd_bwd] at h2; exact ⟨h1, h2⟩
  have hPv1_sw : DisjTokSwapClosed Pv1 := disjTokSwapClosed_mapTokCtx B.inv (G.U.swapClosed _); have hPv1_real : ∀ σ, ∃ c, TokConsistentWith σ c ∧ Pv1 c := fun σ => by obtain ⟨c0, hcon, hval⟩ := G.U.realizable u hu .p1 (mapTokOracle B σ); rw [huid] at hval; exact ⟨mapTokCtx B c0, (tokConsistentWith_mapTokCtx B σ c0).mp hcon, by unfold Pv1; rw [mapTokCtx_bwd_fwd]; exact hval⟩
  let argValidAt (ep : PortEndpoint) (c : TokCtx) : Prop :=
    match hNL.relD ep with | 0 => Pv1 c | k + 1 => SplitTokWF c ∧ G.U.Valid ep (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl
  let V' : PortEndpoint → TokCtx → Prop := fun ep c => match ep with | .sock 0 => G.U.Valid (.node uid .p1) c | .sock 1 => G.U.Valid (.node uid .p2) c | .sock 2 => Pv1 c | .sock 3 => G.U.Valid (.node vid .p2) c | .node id sl => if hNL.inArg id then argValidAt (.node id sl) c else G.U.Valid (.node id sl) c | _ => G.U.Valid ep c
  have hV_bw : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), ∀ c, V' e.src c ↔ V' e.dst (mapTokCtx e.weight c) := by
    have hdet_arg : ∀ ep, (match ep with | .node id _ => hNL.inArg id | _ => false) = true → detachAux4 uid vid ep = ep ∧ V' ep = argValidAt ep := by
      intro ep ha; cases ep with | root | sock _ => cases ha | node id sl =>
        dsimp only at ha; have hneu : id ≠ uid := fun h => by rw [h, hNL.notU] at ha; cases ha
        have hnev : id ≠ vid := fun h => by rw [h, hNL.notV] at ha; cases ha
        exact ⟨by unfold detachAux4; simp [hneu, hnev], funext fun _ => by simp only [V', ha, ↓reduceIte]⟩
    have hdet_out : ∀ ep, (match ep with | .node id _ => hNL.inArg id | _ => false) = false → ep ≠ .node vid .p1 → (∀ k, ep ≠ .sock k) → V' (detachAux4 uid vid ep) = G.U.Valid ep := by
      intro ep ho hnv1 hns; cases ep with
      | root => unfold detachAux4; rfl | sock k => exact False.elim (hns k rfl)
      | node id sl =>
        dsimp only at ho; unfold detachAux4; rcases Decidable.em ((PortEndpoint.node id sl == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0, beq_iff_eq.mp h0]
        · rw [if_neg h0]; rcases Decidable.em ((PortEndpoint.node id sl == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1, beq_iff_eq.mp h1]
          · rw [if_neg h1]; rcases Decidable.em ((PortEndpoint.node id sl == .node vid .p1) = true) with h2 | h2; · exact False.elim (hnv1 (beq_iff_eq.mp h2))
            · rw [if_neg h2]; rcases Decidable.em ((PortEndpoint.node id sl == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3, beq_iff_eq.mp h3]
              · rw [if_neg h3]; funext _; simp only [V', ho, Bool.false_eq_true, ↓reduceIte]
    intro e he c; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩; have he0 := (List.mem_filter.mp he0f).1; have hns := G.freshWF.noSock e0 he0; have hwp := hNL.wirePart e0 he0f; dsimp only at hwp ⊢
    rcases Decidable.em (e0.dst = .node vid .p1) with hdv1 | hdv1
    · obtain ⟨_, _, _, _, haS, hdS0, hfix⟩ := hwp.1 hdv1; have hdetD : detachAux4 uid vid e0.dst = .sock 2 := by rw [hdv1]; unfold detachAux4; simp [hneUV]
      obtain ⟨hdS, hVS⟩ := hdet_arg e0.src haS; rw [hdS, hdetD, hVS]; dsimp only [V', argValidAt]; rw [hdS0]
      have hfc : ∀ cl, AllTokWF cl → AllTokHiLeOne cl → mapTokCtx e0.weight cl = cl := by intro cl hwf hhi; induction cl with | nil => rfl | cons p r ih => rcases p with ⟨t, b⟩; simp only [mapTokCtx, List.map, hfix t (hwf _ (List.mem_cons_self ..)) (hhi _ (List.mem_cons_self ..))]; exact congrArg _ (ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => hhi q (List.mem_cons_of_mem _ hq)))
      exact ⟨fun hcl => by rwa [hfc c (hPv1_wf c hcl) (hPv1_hi c hcl)], fun hcl => by have h2 := congrArg (mapTokCtx e0.weight.inv) (hfc _ (hPv1_wf _ hcl) (hPv1_hi _ hcl)); rw [mapTokCtx_bwd_fwd, mapTokCtx_bwd_fwd] at h2; rwa [← h2]⟩
    · have hsa := hwp.2.2.1 hdv1; cases haS : (match e0.src with | .node id _ => hNL.inArg id | _ => false) with
      | false => have haD : (match e0.dst with | .node id _ => hNL.inArg id | _ => false) = false := (by rw [← hsa, haS]); rw [hdet_out e0.src haS hwp.2.1 (fun k => (hns k).1), hdet_out e0.dst haD hdv1 (fun k => (hns k).2)]; exact G.U.wireLaw e0 he0 c
      | true =>
        have haD : (match e0.dst with | .node id _ => hNL.inArg id | _ => false) = true := (by rw [← hsa, haS]); obtain ⟨hdS, hVS⟩ := hdet_arg e0.src haS; obtain ⟨hdD, hVD⟩ := hdet_arg e0.dst haD; rw [hdS, hdD, hVS, hVD]; dsimp only [argValidAt]; obtain ⟨hd0iff, hsh, hloF, hloB⟩ := hwp.2.2.2 haS haD; cases hds : hNL.relD e0.src with
        | zero =>
          have hdd := hd0iff.mp hds; rw [hdd]
          have hfc : ∀ cl, AllTokWF cl → AllTokHiLeOne cl → mapTokCtx e0.weight cl = cl := by intro cl hwf hhi; induction cl with | nil => rfl | cons p r ih => rcases p with ⟨t, b⟩; have hf := hsh t (hwf _ (List.mem_cons_self ..)) (hhi _ (List.mem_cons_self ..)); rw [hds, hdd] at hf; dsimp only [shiftUpTokIter] at hf; simp only [mapTokCtx, List.map, hf]; exact congrArg _ (ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)) (fun q hq => hhi q (List.mem_cons_of_mem _ hq)))
          exact ⟨fun hcl => by rwa [hfc c (hPv1_wf c hcl) (hPv1_hi c hcl)], fun hcl => by have h2 := congrArg (mapTokCtx e0.weight.inv) (hfc _ (hPv1_wf _ hcl) (hPv1_hi _ hcl)); rw [mapTokCtx_bwd_fwd, mapTokCtx_bwd_fwd] at h2; rwa [← h2]⟩
        | succ ks =>
          cases hdd : hNL.relD e0.dst with
          | zero => exfalso; have := hd0iff.mpr hdd; rw [hds] at this; cases this
          | succ kd =>
            have hsh' : ∀ t : FanTok, t.WF ∧ TokHiLeOne t → mapTok e0.weight (shiftUpTokIter (ks + 1) t) = shiftUpTokIter (kd + 1) t := fun t ht => by have h := hsh t ht.1 ht.2; rw [hds, hdd] at h; exact h
            constructor
            · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hm := mapTokCtx_split_preserves_gen e0.weight (ks + 1) (kd + 1) (by omega) hsh' hsp (fun q hq => ⟨hPv1_wf cl hcl q hq, hPv1_hi cl hcl q hq⟩) hhi (hloF _ hvl); exact ⟨hm.1, by rw [hm.2.1]; exact (G.U.wireLaw e0 he0 _).mp hvl, cl, hm.2.2, hcl⟩
            · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hshInv : ∀ t : FanTok, t.WF ∧ TokHiLeOne t → mapTok e0.weight.inv (shiftUpTokIter (kd + 1) t) = shiftUpTokIter (ks + 1) t := fun t ht => by have h1 := congrArg (bwdTok e0.weight) (hsh' t ht); rw [bwdTok_mapTok] at h1; exact h1.symm
              have hm := mapTokCtx_split_preserves_gen e0.weight.inv (kd + 1) (ks + 1) (by omega) hshInv hsp (fun q hq => ⟨hPv1_wf cl hcl q hq, hPv1_hi cl hcl q hq⟩) hhi (hloB _ hvl); rw [mapTokCtx_bwd_fwd] at hm; exact ⟨hm.1, by rw [hm.2.1]; exact (G.U.wireLaw e0 he0 _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hvl), cl, hm.2.2, hcl⟩
  let dP : PortSlot → Bool := fun _ => false; have hB13 : ∀ c, V' (.sock 1) c ↔ V' (.sock 3) (mapTokCtx B c) := fun c => by dsimp only [V']; rw [hu2E c, hv2E]; exact ⟨fun h => by rw [h]; rfl, fun h => by cases c with | nil => rfl | cons _ _ => cases h⟩
  obtain ⟨G', hG'V, hG'E⟩ : ∃ G' : FanTokNetCert (betaPostNet nbBridgeOf net uid vid em.weight), G'.U.Valid = V' ∧ G'.U.eff = G.U.eff := ⟨{
    freshWF := hSh.freshWF, pol := updateEp G.pol uid vid net.nextId dP dP dP dP, polRoot := hSh.polRoot, polNode := hSh.polNode, polWire := hSh.polWire
    U := {
      Valid := V', eff := G.U.eff, effWF := fun nd hnd ht => G.U.effWF nd (List.mem_filter.mp hnd).1 ht
      wfCtx := fun ep c hc => by
        cases ep with
        | root => exact G.U.wfCtx .root c hc
        | sock k =>
          rcases k with _ | _ | _ | _ | k
          { exact G.U.wfCtx _ c hc }; { exact G.U.wfCtx _ c hc }; { exact hPv1_wf c hc }; { exact G.U.wfCtx _ c hc }; { exact G.U.wfCtx _ c hc }
        | node id sl =>
          dsimp only [V'] at hc; cases ha : hNL.inArg id with
          | false => rw [ha] at hc; exact G.U.wfCtx _ c hc
          | true => rw [ha] at hc; dsimp only [argValidAt] at hc; cases hd : hNL.relD (.node id sl) with | zero => rw [hd] at hc; exact hPv1_wf c hc | succ k => rw [hd] at hc; exact fun p hp => (hc.1 p hp).1
      swapClosed := fun ep => by
        cases ep with
        | root => exact G.U.swapClosed .root
        | sock k =>
          rcases k with _ | _ | _ | _ | k
          { exact G.U.swapClosed _ }; { exact G.U.swapClosed _ }; { exact hPv1_sw }; { exact G.U.swapClosed _ }; { exact G.U.swapClosed _ }
        | node id sl =>
          dsimp only [V']; cases hNL.inArg id with
          | false => exact G.U.swapClosed _
          | true =>
            dsimp only [argValidAt]; cases hd : hNL.relD (.node id sl) with
            | zero => exact hPv1_sw
            | succ k =>
              apply disjTokSwapClosed_split_pred (High := fun h => ∃ cl, h = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl) (G.U.swapClosed _)
              rintro a d t1 t2 b1 b2 hdj ⟨cl, heq, hcl⟩; rcases disjTokSwapClosed_shiftUpIter_img (k + 1) hPv1_sw a d t1 t2 b1 b2 hdj ⟨cl, hcl, heq⟩ with ⟨cl', hcl', heq'⟩; exact ⟨cl', heq', hcl'⟩
      wireLaw := contractSockets4Op_tokWireLaw _ V' (fun e he c => by
        rcases List.mem_cons.mp he with rfl | h1; · exact Iff.rfl
        · rcases List.mem_cons.mp h1 with rfl | h2; · exact hB13 c
          · exact hV_bw e h2 c)
      fanLaw := fun nd hnd ht c => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        cases ha : hNL.inArg nd.id with
        | false =>
          have hite : ∀ (b : Bool), V' (if b then .node nd.id .p2 else .node nd.id .p1) = G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) := fun b => by cases b <;> (funext x; simp only [V', ha, Bool.false_eq_true, ↓reduceIte])
          rw [show V' (.node nd.id .p0) c = G.U.Valid (.node nd.id .p0) c by simp only [V', ha, Bool.false_eq_true, ↓reduceIte]]; simp only [hite]; exact G.U.fanLaw nd hnd0 ht c
        | true =>
          obtain ⟨hd1, hd2, hdge1, hThi⟩ := hNL.argFan nd hnd0 hndNe.1 hndNe.2 ha ht; obtain ⟨k, hk⟩ : ∃ k, hNL.relD (.node nd.id .p0) = k + 1 := ⟨hNL.relD (.node nd.id .p0) - 1, by omega⟩; have hTwf : (⟨nd.fanIntv, G.U.eff nd.id⟩ : FanTok).WF := ⟨nd.fanIntv_wf, G.U.effWF nd hnd0 ht⟩; have hV0 : V' (.node nd.id .p0) c ↔ SplitTokWF c ∧ G.U.Valid (.node nd.id .p0) (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl := by simp only [V', ha, ↓reduceIte, argValidAt, hk]
          have hVbr : ∀ (b : Bool) c', V' (if b then .node nd.id .p2 else .node nd.id .p1) c' ↔ SplitTokWF c' ∧ G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) (lowTokPart c') ∧ ∃ cl, highTokPart c' = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl := fun b c' => by cases b <;> simp only [V', ha, Bool.false_eq_true, ↓reduceIte, argValidAt, hd1, hd2, hk]
          rw [hV0]; constructor
          · rintro ⟨hsp, hval, cl, hhi, hcl⟩; obtain ⟨b, l', hpopL, hval'⟩ := (G.U.fanLaw nd hnd0 ht (lowTokPart c)).mp hval; obtain ⟨c', hpopC, hsp', hhi', hlow'⟩ := popTokCtx_lift_from_lowPart hTwf hThi hsp hpopL; exact ⟨b, c', hpopC, (hVbr b c').mpr ⟨hsp', hlow' ▸ hval', cl, hhi'.trans hhi, hcl⟩⟩
          · rintro ⟨b, c', hpopC, hc'⟩; obtain ⟨hsp', hval', cl, hhi', hcl⟩ := (hVbr b c').mp hc'; have hpopS := popTokCtx_hiLeOne_split hTwf hThi hpopC; have hsp := hpopS.2 hsp'; obtain ⟨_, hhiEq, hpopL⟩ := hpopS.1 hsp; exact ⟨hsp, (G.U.fanLaw nd hnd0 ht (lowTokPart c)).mpr ⟨b, lowTokPart c', hpopL, hval'⟩, cl, hhiEq.symm.trans hhi', hcl⟩
      appLaw := fun nd hnd ht => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        have hA0 := G.U.appLaw nd hnd0 ht; cases ha : hNL.inArg nd.id with | false => exact ⟨fun c => by simp only [V', ha, Bool.false_eq_true, ↓reduceIte]; exact hA0.1 c, fun c => by simp only [V', ha, Bool.false_eq_true, ↓reduceIte]; exact hA0.2 c⟩ | true => obtain ⟨hd1, hd2⟩ := hNL.argApp nd hnd0 hndNe.1 hndNe.2 ha ht; constructor <;> (intro c; simp only [V', ha, ↓reduceIte, argValidAt, hd1, hd2]; cases hNL.relD (.node nd.id .p0) <;> simp only [hA0.1, hA0.2])
      lamLaw := fun nd hnd ht => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        obtain ⟨h20, LowN, hLowNB, hLowNSw, hLowNR, h10⟩ := G.U.lamLaw nd hnd0 ht; cases ha : hNL.inArg nd.id with
        | false => exact ⟨fun c => by simp only [V', ha, Bool.false_eq_true, ↓reduceIte]; exact h20 c, LowN, hLowNB, hLowNSw, hLowNR, fun c => by simp only [V', ha, Bool.false_eq_true, ↓reduceIte]; exact h10 c⟩
        | true =>
          obtain ⟨hd1, hd2, h0E⟩ := hNL.argLam nd hnd0 hndNe.1 hndNe.2 ha ht; have h2E : ∀ c, G.U.Valid (.node nd.id .p2) c ↔ c = [] := fun c => by rw [h20 c]; exact ⟨fun ⟨c0, hc0, heq⟩ => by rw [(h0E c0).mp hc0] at heq; exact heq, fun h => ⟨[], (h0E []).mpr rfl, by rw [h]; rfl⟩⟩
          have h1L : ∀ c, G.U.Valid (.node nd.id .p1) c ↔ LowN c := fun c => by
            rw [h10 c]; constructor
            · rintro ⟨hsp, hlow, c0, hhi, hc0⟩; rw [(h0E c0).mp hc0] at hhi
              have hA : AllTokHiLeOne c := fun p hp => by rcases (hsp p hp).2 with h1 | h2; exact h1; have hm : p ∈ highTokPart c := List.mem_filter.mpr ⟨hp, (isTokGeOneBool_iff p.1).mpr h2⟩; rw [hhi] at hm; cases hm
              rwa [lowTokPart_of_allTokHiLeOne hA] at hlow
            · intro hlow; have hwh := hLowNB c hlow; exact ⟨fun p hp => ⟨hwh.2 p hp, Or.inl (hwh.1 p hp)⟩, by rw [lowTokPart_of_allTokHiLeOne hwh.1]; exact hlow, [], by rw [highTokPart_of_allTokHiLeOne hwh.2 hwh.1]; rfl, (h0E []).mpr rfl⟩
          have hV0_iff : ∀ c0, V' (.node nd.id .p0) c0 ↔ ∃ cl, c0 = shiftUpTokCtxIter (hNL.relD (.node nd.id .p0)) cl ∧ Pv1 cl := fun c0 => by
            simp only [V', ha, ↓reduceIte, argValidAt]; cases h0d : hNL.relD (.node nd.id .p0) with
            | zero => exact ⟨fun h => ⟨c0, rfl, h⟩, fun ⟨cl, heq, hcl⟩ => heq ▸ hcl⟩
            | succ k =>
              constructor
              · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hl0 := (h0E _).mp hvl
                have hGe : AllTokGeOne c0 := fun p hp => by rcases (hsp p hp).2 with h1 | h2; have hm : p ∈ lowTokPart c0 := List.mem_filter.mpr ⟨hp, (isTokHiLeOneBool_iff p.1).mpr h1⟩; rw [hl0] at hm; cases hm; exact h2
                rw [highTokPart_of_allTokGeOne hGe] at hhi; exact ⟨cl, hhi, hcl⟩
              · rintro ⟨cl, rfl, hcl⟩; have hwfS := shiftUpTokCtxIter_allTokWF (k + 1) (hPv1_wf cl hcl); have hgeS := shiftUpTokCtxIter_allTokGeOne k cl; exact ⟨fun p hp => ⟨hwfS p hp, Or.inr (hgeS p hp)⟩, (h0E _).mpr (lowTokPart_of_allTokGeOne hwfS hgeS), cl, highTokPart_of_allTokGeOne hgeS, hcl⟩
          refine ⟨fun c => ?_, LowN, hLowNB, hLowNSw, hLowNR, fun c => ?_⟩
          · rw [show V' (.node nd.id .p2) c = argValidAt (.node nd.id .p2) c by simp only [V', ha, ↓reduceIte]]; simp only [argValidAt, hd2]; constructor
            · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hl0 := (h2E _).mp hvl
              have hGe : AllTokGeOne c := fun p hp => by rcases (hsp p hp).2 with h1 | h2; have hm : p ∈ lowTokPart c := List.mem_filter.mpr ⟨hp, (isTokHiLeOneBool_iff p.1).mpr h1⟩; rw [hl0] at hm; cases hm; exact h2
              rw [highTokPart_of_allTokGeOne hGe] at hhi; exact ⟨shiftUpTokCtxIter (hNL.relD (.node nd.id .p0)) cl, (hV0_iff _).mpr ⟨cl, rfl, hcl⟩, hhi⟩
            · rintro ⟨c0, hc0, rfl⟩; obtain ⟨cl, rfl, hcl⟩ := (hV0_iff c0).mp hc0; have hwfS := shiftUpTokCtxIter_allTokWF (hNL.relD (.node nd.id .p0) + 1) (hPv1_wf cl hcl); have hgeS := shiftUpTokCtxIter_allTokGeOne (hNL.relD (.node nd.id .p0)) cl; exact ⟨fun p hp => ⟨hwfS p hp, Or.inr (hgeS p hp)⟩, (h2E _).mpr (lowTokPart_of_allTokGeOne hwfS hgeS), cl, highTokPart_of_allTokGeOne hgeS, hcl⟩
          · rw [show V' (.node nd.id .p1) c = argValidAt (.node nd.id .p1) c by simp only [V', ha, ↓reduceIte]]; simp only [argValidAt, hd1, h1L]; exact ⟨fun ⟨hsp, hlow, cl, hhi, hcl⟩ => ⟨hsp, hlow, shiftUpTokCtxIter (hNL.relD (.node nd.id .p0)) cl, hhi, (hV0_iff _).mpr ⟨cl, rfl, hcl⟩⟩, fun ⟨hsp, hlow, c0, hhi, hc0⟩ => by obtain ⟨cl, rfl, hcl⟩ := (hV0_iff c0).mp hc0; exact ⟨hsp, hlow, cl, hhi, hcl⟩⟩
      realizable := fun nd hnd sl σ => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        cases ha : hNL.inArg nd.id with
        | false => simp only [V', ha, Bool.false_eq_true, ↓reduceIte]; exact G.U.realizable nd hnd0 sl σ
        | true =>
          simp only [V', ha, ↓reduceIte, argValidAt]; cases hd : hNL.relD (.node nd.id sl) with
          | zero => exact hPv1_real σ
          | succ k =>
            obtain ⟨cl_in, hconIn, hvalIn⟩ := G.U.realizable nd hnd0 sl σ; have hloIn := (hNL.argValidLow nd hnd0 hndNe.1 hndNe.2 ha sl).2 (by omega) cl_in hvalIn; have hwfIn := G.U.wfCtx _ cl_in hvalIn; obtain ⟨cl_out, hconOut, hvalOut⟩ := hPv1_real (shiftUpTokOracleIter (k + 1) σ); let ch := shiftUpTokCtxIter (k + 1) cl_out; have hgeCh := shiftUpTokCtxIter_allTokGeOne k cl_out; have hwfCh := shiftUpTokCtxIter_allTokWF (k + 1) (hPv1_wf cl_out hvalOut)
            refine ⟨cl_in ++ ch, tokConsistentWith_append_disjKeys (fun p hp q hq heq => tok_hiLeOne_not_geOne (hwfIn p hp) (hloIn p hp) (heq ▸ hgeCh q hq)) hconIn ((tokConsistentWith_shiftUpTokCtxIter (k + 1) σ cl_out).mp hconOut), fun p hp => by rcases List.mem_append.mp hp with h1 | h2; exact ⟨hwfIn p h1, Or.inl (hloIn p h1)⟩; exact ⟨hwfCh p h2, Or.inr (hgeCh p h2)⟩, by rw [lowTokPart_append, lowTokPart_of_allTokHiLeOne hloIn, lowTokPart_of_allTokGeOne hwfCh hgeCh, List.append_nil]; exact hvalIn,
                    cl_out, by rw [highTokPart_append, highTokPart_of_allTokHiLeOne hwfIn hloIn, highTokPart_of_allTokGeOne hgeCh, List.nil_append], hvalOut⟩
    }
  }, rfl, rfl⟩
  have hBaseV : ∀ e ∈ removeMainOpWire uid vid net.wires, ∀ c, V' (detachAux4 uid vid e.src) c → V' (detachAux4 uid vid e.dst) (mapTokCtx e.weight c) := fun e he c hc => (hV_bw ⟨detachAux4 uid vid e.src, detachAux4 uid vid e.dst, e.weight⟩ (List.mem_map.mpr ⟨e, he, rfl⟩) c).mp hc; have hB_map : ∀ c, V' (.sock 1) c → ∃ c0, G.U.Valid (.node uid .p0) c0 ∧ c = shiftUpTokCtx c0 ∧ mapTokCtx B c = mapTokCtx em.weight c0 := by intro c hc; have hcNil := (hu2E c).mp hc; exact ⟨[], (hu0E []).mpr rfl, hcNil, by rw [hcNil]; rfl⟩
  have hArgW_short : ∀ e ∈ removeMainOpWire uid vid net.wires, (e.dst = .node vid .p1 → epInPred hNL.inArg e.src = true) ∧ e.src ≠ .node vid .p1 ∧ (e.dst ≠ .node vid .p1 → epInPred hNL.inArg e.src = epInPred hNL.inArg e.dst) := fun e he => let h := hNL.wirePart e he; ⟨fun hd => (h.1 hd).2.2.2.2.1, h.2.1, h.2.2.1⟩
  have hAllL : ∀ L ∈ removeOpNodes uid vid net.nodes, L.tag = .posTag .lam → ∀ ep c1 c2 W, G'.U.Valid (.node L.id .p1) c1 → FanPathAvoid (betaPostNet nbBridgeOf net uid vid em.weight) G' (.node L.id .p2) (.node L.id .p1) c1 ep c2 W → PosRat.one ≤ W.fwd PosRat.one ∧ (∀ u' ∈ removeOpNodes uid vid net.nodes, u'.tag = .posTag .lam → u'.id ≠ L.id → ep = .node u'.id .p2 → PosRat.two ≤ W.fwd PosRat.one) ∧ (ep = .node L.id .p2 → H1Ok W ∧ TokSwapEquiv c2 (highTokPart c1)) := by
    intro L hLr hLt ep c1 c2 W hv1 hp; have hL := (List.mem_filter.mp hLr).1; have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    obtain ⟨n, W', hWeq, hMp⟩ := fanPathAvoid_to_midPathAvoid false G' rfl hG'V hG'E (fun _ h => h) (fun c => (hB13 c).mp) hBaseV hLr hLt hp; rw [hG'V] at hv1; cases hLa : hNL.inArg L.id with
    | false =>
      have hv1G : G.U.Valid (.node L.id .p1) c1 := (by dsimp only [V'] at hv1; rw [if_neg (by rw [hLa]; decide)] at hv1; exact hv1); obtain ⟨_, _, hNoB2⟩ := midPath_outside_arg_noB2 hNL.inArg hNL.notU hNL.notV hArgW_short (by dsimp only [epInPred]; exact hLa) (fun h => by cases h) hMp
      obtain ⟨Wp, hPp, hEqP, hRP⟩ := midPathNoB2_pull_direct C uid vid u v em hu hv hem huid hvid hmsrc hmdst hut hvt hB_map (fun _ _ => rfl) hLr hLt hv1G
        (Wpre_act := PosHomeo.id) (Wpre_pull := PosHomeo.id) (FanPathAvoid.refl _ _) (fun _ _ => rfl) (rightmostLe_refl _) hNoB2
      have hEqP' : ∀ t : PosRat, PosRat.one ≤ t → W'.fwd t = Wp.fwd t := hEqP
      refine ⟨by rw [← hWeq PosRat.one, hEqP' PosRat.one (PosRat.le_refl _)]; exact C.nbH1.geOne L hL hLt c1 _ c2 Wp hv1G hPp, fun u' hu' hu't hune hep => by subst hep; rw [← hWeq PosRat.one, hEqP' PosRat.one (PosRat.le_refl _)]; exact C.nbH1.innerTwo L hL hLt u' (List.mem_filter.mp hu').1 hu't hune c1 c2 Wp hv1G hPp, fun hep => by subst hep; obtain ⟨hokP, hswP⟩ := C.nbH1.lamLoop L hL hLt c1 c2 Wp hv1G hPp; exact ⟨h1Ok_of_pointwiseEq hWeq ⟨fun t ht => by rw [hEqP' t ht, hokP.1 t ht], rightmostLe_trans (rightmostLe_congr (fun _ => rfl) (fun _ => rfl) hRP) hokP.2⟩, hswP⟩⟩
    | true =>
      obtain ⟨hd1, hd2, hL0E⟩ := hNL.argLam L hL hLne.1 hLne.2 hLa hLt; have hv1A : SplitTokWF c1 ∧ G.U.Valid (.node L.id .p1) (lowTokPart c1) ∧ ∃ cl, highTokPart c1 = shiftUpTokCtxIter (hNL.relD (.node L.id .p0) + 1) cl ∧ Pv1 cl := by dsimp only [V'] at hv1; rw [if_pos hLa] at hv1; dsimp only [argValidAt] at hv1; rw [hd1] at hv1; exact hv1
      have hG1 : G.U.Valid (.node L.id .p1) (argPullCtx hNL.relD [] (.node L.id .p1) c1) := by dsimp only [argPullCtx]; rw [hd1]; dsimp only; rw [shiftUpTokCtxIter_nil, List.append_nil]; exact hv1A.2.1
      have hV_arg : ∀ id sl, hNL.inArg id = true → ∀ c, V' (.node id sl) c ↔ match hNL.relD (.node id sl) with | 0 => Pv1 c | k + 1 => SplitTokWF c ∧ G.U.Valid (.node id sl) (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl :=
        fun id sl hi c => by simp only [V', hi, ↓reduceIte, argValidAt]
      have hV_app : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .negTag .app → ∀ c, (V' (.node nd.id .p0) c → V' (.node nd.id .p2) c) ∧ (V' (.node nd.id .p1) c → V' (.node nd.id .p2) c) := fun nd hnd ht c => by have h := G'.U.appLaw nd hnd ht; rw [hG'V] at h; exact ⟨(h.2 c).mpr, fun h1 => (h.2 c).mpr ((h.1 c).mp h1)⟩
      have hV_fan : ∀ nd ∈ removeOpNodes uid vid net.nodes, isFanTag nd.tag → ∀ b c1' c2', (nd.tag = .posTag .dupPos → PopTokCtx ⟨nd.fanIntv, G.U.eff nd.id⟩ b c2' c1' → V' (if b then .node nd.id .p2 else .node nd.id .p1) c1' → V' (.node nd.id .p0) c2') ∧ (nd.tag = .negTag .dupNeg → PopTokCtx ⟨nd.fanIntv, G.U.eff nd.id⟩ b c1' c2' → V' (.node nd.id .p0) c1' → V' (if b then .node nd.id .p2 else .node nd.id .p1) c2') := by
        intro nd hnd ht b c1' c2'; have h := G'.U.fanLaw nd hnd ht; rw [hG'V, hG'E] at h; refine ⟨fun _ hpop h1 => (h c2').mpr ⟨b, c1', hpop, h1⟩, fun _ hpop h1 => ?_⟩; obtain ⟨b', c2'', hpop', h2'⟩ := (h c1').mp h1; have hTwf : (⟨nd.fanIntv, G.U.eff nd.id⟩ : FanTok).WF := ⟨nd.fanIntv_wf, G.U.effWF nd (List.mem_filter.mp hnd).1 ht⟩; obtain ⟨rfl, rfl⟩ := popTokCtx_unique hTwf hpop hpop'; exact h2'
      have hArgLam' : ∀ nd ∈ removeOpNodes uid vid net.nodes, hNL.inArg nd.id = true → nd.tag = .posTag .lam → hNL.relD (.node nd.id .p1) = hNL.relD (.node nd.id .p0) + 1 ∧ hNL.relD (.node nd.id .p2) = hNL.relD (.node nd.id .p0) + 1 ∧ (∀ c, G.U.Valid (.node nd.id .p0) c ↔ c = []) ∧ (∀ c, G.U.Valid (.node nd.id .p2) c ↔ c = []) := by
        intro nd hnd hi ht; have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        obtain ⟨h1, h2, h0E⟩ := hNL.argLam nd hnd0 hndNe.1 hndNe.2 hi ht; refine ⟨h1, h2, h0E, fun c => by rw [(G.U.lamLaw nd hnd0 ht).1 c]; exact ⟨(fun ⟨c0, hc0, heq⟩ => by rw [(h0E c0).mp hc0] at heq; exact heq), (fun h => ⟨[], (h0E []).mpr rfl, by rw [h]; rfl⟩)⟩⟩
      have hNoB2Before : ∀ ep0 c0 ep0' c0' w0 (hs : MidStepEdge net G uid vid B V' G.U.eff false ep0 c0 ep0' c0' w0), ep0 ≠ .sock 2 → ¬ MidStepIsB2 hs := fun _ _ _ _ _ hs hne hb => by cases hs with | bridge2 _ _ => exact hne rfl | _ => exact hb
      rcases midPathAvoid_split_ep (.sock 2) hMp hNoB2Before with ⟨hpA2, hneS2⟩ | ⟨n1, n2, cM, W1, W2, _, hW12, hp1, hp2⟩
      · obtain ⟨hInE, ⟨Wp, hWpEq, hPp⟩, hClE⟩ := arg_stay_pull G uid vid hneUV hNL.inArg hNL.notU hNL.notV hNL.relD G.U.Valid Pv1 (fun t => t.WF ∧ TokHiLeOne t)
          (fun c hc q hq => ⟨hPv1_wf c hc q hq, hPv1_hi c hc q hq⟩) hV_arg (fun ep => by rw [← hG'V]; exact G'.U.swapClosed ep) hBaseV hV_app hV_fan (fun _ _ _ => rfl)
          hArgLam' (fun nd hnd hi ht => let hnd0 := (List.mem_filter.mp hnd).1; let hf := (List.mem_filter.mp hnd).2; by simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hNL.argApp nd hnd0 hf.1 hf.2 hi ht)
          (fun nd hnd hi ht => let hnd0 := (List.mem_filter.mp hnd).1; let hf := (List.mem_filter.mp hnd).2; by simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hNL.argFan nd hnd0 hf.1 hf.2 hi ht)
          (fun e he => let h := hNL.wirePart e he; ⟨fun hd => ⟨(h.1 hd).2.2.2.2.1, (h.1 hd).2.2.2.2.2.1, fun t ht => (h.1 hd).2.2.2.2.2.2 t ht.1 ht.2⟩, h.2.1, h.2.2.1, fun hs hd => ⟨(h.2.2.2 hs hd).1, fun t ht => (h.2.2.2 hs hd).2.1 t ht.1 ht.2, fun _ cl hcl => (h.2.2.2 hs hd).2.2.1 cl hcl⟩⟩)
          [] (fun _ _ _ => ⟨fun _ => rfl, fun _ => by rw [shiftUpTokCtxIter_nil, shiftUpTokCtxIter_nil]; rfl⟩) hLr hLt (by dsimp only [epInPred]; exact hLa) hv1 hG1 hpA2
        have hEqW : PointwiseEq Wp W := fun t => (hWpEq t).trans (hWeq t); rw [show argPullCtx hNL.relD [] (.node L.id .p1) c1 = lowTokPart c1 by dsimp only [argPullCtx]; rw [hd1]; dsimp only; rw [shiftUpTokCtxIter_nil, List.append_nil]] at hPp; refine ⟨by rw [← hEqW PosRat.one]; exact C.nbH1.geOne L hL hLt (lowTokPart c1) _ _ Wp hv1A.2.1 hPp, fun u' hu' hu't hune hep => by subst hep; rw [← hEqW PosRat.one]; exact C.nbH1.innerTwo L hL hLt u' (List.mem_filter.mp hu').1 hu't hune (lowTokPart c1) _ Wp hv1A.2.1 hPp, fun hep => ?_⟩; subst hep
        have hlo2Nil : argPullCtx hNL.relD [] (.node L.id .p2) c2 = [] := by dsimp only [argPullCtx]; rw [hd2]; dsimp only; rw [shiftUpTokCtxIter_nil, List.append_nil]; have hv2 := fanPathAvoid_valid_dst (by rw [hG'V]; exact hv1) hp; rw [hG'V] at hv2; dsimp only [V'] at hv2; rw [if_pos hLa] at hv2; dsimp only [argValidAt] at hv2; rw [hd2] at hv2; exact ((hArgLam' L hLr hLa hLt).2.2.2 _).mp hv2.2.1
        rw [hlo2Nil] at hPp; obtain ⟨hokP, _⟩ := C.nbH1.lamLoop L hL hLt (lowTokPart c1) [] Wp hv1A.2.1 hPp; obtain ⟨cl1, hhi1, _⟩ := hv1A.2.2; obtain ⟨cl2, hhi2, hswCl⟩ := hClE cl1 (by dsimp only [argClRel]; rw [hd1]; exact hhi1) (by dsimp only [epInPred]; exact hLa)
        have hc2EqHi : c2 = highTokPart c2 := by
          have hv2 := fanPathAvoid_valid_dst (by rw [hG'V]; exact hv1) hp; rw [hG'V] at hv2; dsimp only [V'] at hv2; rw [if_pos hLa] at hv2; dsimp only [argValidAt] at hv2; rw [hd2] at hv2; have hlo2 : lowTokPart c2 = [] := ((hArgLam' L hLr hLa hLt).2.2.2 _).mp hv2.2.1
          have hGe2 : AllTokGeOne c2 := fun p hp => by rcases (hv2.1 p hp).2 with h1 | h2; have hm : p ∈ lowTokPart c2 := List.mem_filter.mpr ⟨hp, (isTokHiLeOneBool_iff p.1).mpr h1⟩; rw [hlo2] at hm; cases hm; exact h2
          exact (highTokPart_of_allTokGeOne hGe2).symm
        dsimp only [argClRel] at hhi2; rw [hd2] at hhi2; exact ⟨h1Ok_of_pointwiseEq hEqW hokP, by rw [hc2EqHi, hhi2, hhi1]; exact tokSwapEquiv_shiftUpTokCtxIter _ hswCl⟩
      · obtain ⟨_, ⟨W1p, hW1pEq, hP1p⟩, _⟩ := arg_stay_pull G uid vid hneUV hNL.inArg hNL.notU hNL.notV hNL.relD G.U.Valid Pv1 (fun t => t.WF ∧ TokHiLeOne t)
          (fun c hc q hq => ⟨hPv1_wf c hc q hq, hPv1_hi c hc q hq⟩) hV_arg (fun ep => by rw [← hG'V]; exact G'.U.swapClosed ep) hBaseV hV_app hV_fan (fun _ _ _ => rfl)
          hArgLam' (fun nd hnd hi ht => let hnd0 := (List.mem_filter.mp hnd).1; let hf := (List.mem_filter.mp hnd).2; by simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hNL.argApp nd hnd0 hf.1 hf.2 hi ht)
          (fun nd hnd hi ht => let hnd0 := (List.mem_filter.mp hnd).1; let hf := (List.mem_filter.mp hnd).2; by simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hNL.argFan nd hnd0 hf.1 hf.2 hi ht)
          (fun e he => let h := hNL.wirePart e he; ⟨fun hd => ⟨(h.1 hd).2.2.2.2.1, (h.1 hd).2.2.2.2.2.1, fun t ht => (h.1 hd).2.2.2.2.2.2 t ht.1 ht.2⟩, h.2.1, h.2.2.1, fun hs hd => ⟨(h.2.2.2 hs hd).1, fun t ht => (h.2.2.2 hs hd).2.1 t ht.1 ht.2, fun _ cl hcl => (h.2.2.2 hs hd).2.2.1 cl hcl⟩⟩)
          [] (fun _ _ _ => ⟨fun _ => rfl, fun _ => by rw [shiftUpTokCtxIter_nil, shiftUpTokCtxIter_nil]; rfl⟩) hLr hLt (by dsimp only [epInPred]; exact hLa) hv1 hG1 hp1
        rw [show argPullCtx hNL.relD [] (.node L.id .p1) c1 = lowTokPart c1 by dsimp only [argPullCtx]; rw [hd1]; dsimp only; rw [shiftUpTokCtxIter_nil, List.append_nil]] at hP1p; have h1_W1 : PosRat.one ≤ W1.fwd PosRat.one := by rw [← hW1pEq PosRat.one]; exact C.nbH1.geOne L hL hLt (lowTokPart c1) _ [] W1p hv1A.2.1 hP1p
        rcases midPathAvoid_from_sock2 hu hv huid hvid hut hvt hp2 with ⟨rfl, hW2Id, _⟩ | ⟨nT, cMid, Wt, _, hW2Eq, _, hvMid, hpT⟩
        · exact ⟨(by rw [← hWeq PosRat.one, hW12 PosRat.one]; change PosRat.one ≤ W2.fwd (W1.fwd PosRat.one); rw [hW2Id _]; exact h1_W1), (fun _ _ _ _ h => by cases h), (fun h => by cases h)⟩
        · obtain ⟨hOutE, _, hNoB2T⟩ := midPath_outside_arg_noB2 hNL.inArg hNL.notU hNL.notV hArgW_short rfl (fun h => by cases h) hpT; have hneLE : ep ≠ .node L.id .p2 := fun h => by rw [h] at hOutE; dsimp only [epInPred] at hOutE; rw [hLa] at hOutE; cases hOutE
          have hV_u1 : G.U.Valid (.node uid .p1) (mapTokCtx B.inv cMid) := hvMid; rcases midPathNoB2_split_ep (.sock 1) hNoB2T with ⟨hpA, _⟩ | ⟨_, _, cS1, Wta, Wtb, _, hWtEq, hpTa, hpTb⟩
          · obtain ⟨Wtp, hWtpEq, hPtp⟩ := midPathAvoid2_pull_u1 G uid vid u v hu hv huid hvid hut hvt (fun _ _ => rfl) (ep1 := .sock 0) (fun h => by cases h) hV_u1 hpA; have hgt1 : PosRat.one < (PosHomeo.comp W1 B.inv).fwd PosRat.one := nb_bridge_bwd_gt_one em.weight W1 h1_W1; have hWgt : Wtp.fwd PosRat.one < W.fwd PosRat.one := by rw [← hWeq PosRat.one, hW12 PosRat.one]; change Wtp.fwd PosRat.one < W2.fwd (W1.fwd PosRat.one); rw [hW2Eq _, hWtpEq PosRat.one]; exact Wt.strictMono hgt1
            refine ⟨PosRat.le_of_lt (PosRat.lt_of_le_of_lt (C.nbH1.geOne u hu hut _ _ c2 Wtp (by rw [huid]; exact hV_u1) (by rw [huid]; exact hPtp)) hWgt), fun u' hu' hu't hune hep => by subst hep; have hu'NeU : u'.id ≠ u.id := (by have hf := (List.mem_filter.mp hu').2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; rw [huid]; exact hf.1); exact PosRat.le_of_lt (PosRat.lt_of_le_of_lt (C.nbH1.innerTwo u hu hut u' (List.mem_filter.mp hu').1 hu't hu'NeU _ c2 Wtp (by rw [huid]; exact hV_u1) (by rw [huid]; exact hPtp)) hWgt), fun hep => False.elim (hneLE hep)⟩
          · obtain ⟨Wtap, hWtapEq, hPtap⟩ := midPathAvoid2_pull_u1 G uid vid u v hu hv huid hvid hut hvt (fun _ _ => rfl) (ep1 := .sock 0) (fun h => by cases h) hV_u1 hpTa; obtain ⟨hokIn, _⟩ := C.nbH1.lamLoop u hu hut _ cS1 Wtap (by rw [huid]; exact hV_u1) (by rw [huid]; exact hPtap); have hokWta : H1Ok Wta := h1Ok_of_pointwiseEq hWtapEq hokIn
            rcases midPathNoB2_from_sock1 hu hv huid hvid hut hvt hpTb with ⟨rfl, hWtbId, _⟩ | ⟨_, cM1, Wtail, _, hWtbEq, _, hvM1, hpTail⟩
            · have hgt1 : PosRat.one < (PosHomeo.comp W1 B.inv).fwd PosRat.one := nb_bridge_bwd_gt_one em.weight W1 h1_W1; refine ⟨?_, (fun _ _ _ _ h => by cases h), (fun h => by cases h)⟩; rw [← hWeq PosRat.one, hW12 PosRat.one]; change PosRat.one ≤ W2.fwd (W1.fwd PosRat.one); rw [hW2Eq _]; change PosRat.one ≤ Wt.fwd (B.inv.fwd (W1.fwd PosRat.one)); rw [hWtEq _]; change PosRat.one ≤ Wtb.fwd (Wta.fwd (B.inv.fwd (W1.fwd PosRat.one))); rw [hWtbId _]; change PosRat.one ≤ Wta.fwd ((PosHomeo.comp W1 B.inv).fwd PosRat.one)
              rw [hokWta.1 _ (PosRat.le_of_lt hgt1)]; exact PosRat.le_of_lt hgt1
            · have hCol := nb_conj_collapse em.weight W1 Wta h1_W1 hokWta; have hcM1Nil : cM1 = [] := (hu2E cM1).mp hvM1; have hApp1 : FanPathAvoid net G (.node L.id .p2) (.node vid .p1) [] (.node vid .p2) [] (PosHomeo.comp PosHomeo.id PosHomeo.id) := FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (by rw [← hvid]; exact FanStepEdge.app1 v hv hvt [] (by rw [hvid]; exact (hALaw.1 []).mpr ((hNL.v0Empty []).mpr rfl))) (FanPathAvoid.refl _ _); obtain ⟨Wp_v2, hWp_v2, hP_v2⟩ := fanPathAvoid_trans hP1p hApp1
              have hP_v2' : FanPathAvoid net G (.node L.id .p2) (.node L.id .p1) (lowTokPart c1) (.node vid .p2) (mapTokCtx B cM1) Wp_v2 := by rw [hcM1Nil]; exact hP_v2
              obtain ⟨WtotP, hPtot, hEqTot, _⟩ := midPathNoB2_pull_direct C uid vid u v em hu hv hem huid hvid hmsrc hmdst hut hvt hB_map (fun _ _ => rfl) hLr hLt hv1A.2.1
                (ep1 := .sock 3) (Wpre_act := PosHomeo.comp W1 (PosHomeo.comp B.inv (PosHomeo.comp Wta B))) (Wpre_pull := Wp_v2)
                hP_v2' (fun t ht => by rw [hCol.1 t ht, hWp_v2 t]; exact (hW1pEq t).symm)
                (rightmostLe_congr (fun _ => rfl) (fun t => by rw [hWp_v2 t]; exact (hW1pEq t).symm) hCol.2) hpTail
              have hWmatch : W.fwd PosRat.one = WtotP.fwd PosRat.one := by rw [← hWeq PosRat.one, hW12 PosRat.one]; change W2.fwd (W1.fwd PosRat.one) = WtotP.fwd PosRat.one; rw [hW2Eq _]; change Wt.fwd (B.inv.fwd (W1.fwd PosRat.one)) = WtotP.fwd PosRat.one; rw [hWtEq _]; change Wtb.fwd (Wta.fwd (B.inv.fwd (W1.fwd PosRat.one))) = WtotP.fwd PosRat.one; rw [hWtbEq _]; exact hEqTot PosRat.one (PosRat.le_refl _)
              exact ⟨by rw [hWmatch]; exact C.nbH1.geOne L hL hLt (lowTokPart c1) _ c2 WtotP hv1A.2.1 hPtot, fun u' hu' hu't hune hep => by subst hep; rw [hWmatch]; exact C.nbH1.innerTwo L hL hLt u' (List.mem_filter.mp hu').1 hu't hune (lowTokPart c1) c2 WtotP hv1A.2.1 hPtot, fun hep => False.elim (hneLE hep)⟩
  exact ⟨⟨G', {
    geOne := fun L hLr hLt c1 ep c2 W hv1 hp => (hAllL L hLr hLt ep c1 c2 W hv1 hp).1, innerTwo := fun L hLr hLt u' hu' hu't hune c1 c2 W hv1 hp => (hAllL L hLr hLt (.node u'.id .p2) c1 c2 W hv1 hp).2.1 u' hu' hu't hune rfl, lamLoop := fun L hLr hLt c1 c2 W hv1 hp => (hAllL L hLr hLt (.node L.id .p2) c1 c2 W hv1 hp).2.2 rfl
  }⟩⟩
/-! ### Part 5.4: `NB` `beta` Regime 3 — `FullNonLinearLowDl0` (4-Region `inOut`/`inLam`/`inArg`/`ext`) -/
private theorem intvMapGood_subIntvBetaMap (B w : PosHomeo) : IntvMapGood FanIntv.WF (subIntvBetaMap B w) where
  wf I hI := subIntvBetaMap_wf B w hI
  inj I J _ _ heq := by unfold subIntvBetaMap bwdIntv at heq; exact mapIntv_inj w.inv (shiftUpIntv_inj (mapIntv_inj B heq))
  disj I J _ _ := by unfold subIntvBetaMap bwdIntv; rw [mapIntv_disjoint_iff B, shiftUpIntv_disjoint_iff, mapIntv_disjoint_iff w.inv]
private theorem tokSwapEquiv_mapTokCtxFn_dir {P : FanTok → Prop} {F : FanTok → FanTok} (hdisj : ∀ a b, P a → P b → TokDisj a b → TokDisj (F a) (F b)) {c1 c2 : TokCtx} (hc1 : ∀ p ∈ c1, P p.1) (heq : TokSwapEquiv c1 c2) : TokSwapEquiv (mapTokCtxFn F c1) (mapTokCtxFn F c2) := by
  induction heq with
  | refl _ => exact TokSwapEquiv.refl _
  | @step x y z hs _ ih =>
    have hy : ∀ p ∈ y, P p.1 := fun p hp => hc1 p ((tokSwapEquiv_mem_iff (TokSwapEquiv.step hs (TokSwapEquiv.refl _)) p).mpr hp); cases hs with
    | mk a d t1 t2 b1 b2 hdj =>
      have h1 : P t1 := hc1 (t1, b1) (List.mem_append_right _ (List.mem_cons_self ..)); have h2 : P t2 := hc1 (t2, b2) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))); have hstep : TokSwapStep (mapTokCtxFn F (a ++ (t1, b1) :: (t2, b2) :: d)) (mapTokCtxFn F (a ++ (t2, b2) :: (t1, b1) :: d)) := by simp only [mapTokCtxFn, List.map_append, List.map]; exact TokSwapStep.mk _ _ (F t1) (F t2) b1 b2 (hdisj t1 t2 h1 h2 hdj)
      exact TokSwapEquiv.step hstep (ih hy)
private theorem popTokCtx_mapTokCtxFn_fwd {P : FanTok → Prop} {F : FanTok → FanTok} (hG : TokMapGood P F) {t : FanTok} (hPt : P t) {b : Bool} {c c2 : TokCtx} (hc : ∀ p ∈ c, P p.1) (hpop : PopTokCtx (F t) b (mapTokCtxFn F c) c2) : ∃ c0', c2 = mapTokCtxFn F c0' ∧ PopTokCtx t b c c0' := by
  generalize hfc : mapTokCtxFn F c = fc at hpop; induction hpop generalizing c with
  | here rest =>
    cases c with | nil => cases hfc | cons p r =>
      rcases p with ⟨u, bu⟩; simp only [mapTokCtxFn, List.map, List.cons.injEq, Prod.mk.injEq] at hfc
      rcases hfc with ⟨⟨hFu, rfl⟩, rfl⟩; have huEq : u = t := hG.inj u t (hc (u, bu) (List.mem_cons_self ..)) hPt hFu
      subst huEq; exact ⟨r, rfl, PopTokCtx.here r⟩
  | skip u' b' hd _ ih =>
    cases c with | nil => cases hfc | cons p r =>
      rcases p with ⟨u, bu⟩; simp only [mapTokCtxFn, List.map, List.cons.injEq, Prod.mk.injEq] at hfc
      rcases hfc with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨r', rfl, hpr⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) rfl; exact ⟨(u, bu) :: r', rfl, PopTokCtx.skip u bu ((hG.disj t u hPt (hc (u, bu) (List.mem_cons_self ..))).mp hd) hpr⟩
private theorem lamValidAt_wf {isH : FanTok → Bool} {F : FanTok → FanTok} {S : TokCtx → Prop} (hSwf : ∀ c, S c → AllTokWF c) (hFwf : ∀ t, t.WF → isH t = true → (F t).WF) {c : TokCtx} (hc : lamValidAt isH F S c) : AllTokWF c := by
  rcases hc with ⟨cl, ch, hS, _, hH, heq⟩; have hwfAll := hSwf _ hS; refine (tokSwapEquiv_allTokWF heq).mpr fun p hp => ?_
  rcases List.mem_append.mp hp with h1 | h2
  · exact hwfAll p (List.mem_append_left _ h1)
  · rcases List.mem_map.mp h2 with ⟨q, hq, rfl⟩; exact hFwf q.1 (hwfAll q (List.mem_append_right _ hq)) (hH q hq)
private theorem lamValidAt_swapClosed (isH : FanTok → Bool) (F : FanTok → FanTok) (S : TokCtx → Prop) : DisjTokSwapClosed (lamValidAt isH F S) := by intro a d t1 t2 b1 b2 hd ⟨cl, ch, hS, hL, hH, heq⟩; exact ⟨cl, ch, hS, hL, hH, TokSwapEquiv.step (tokSwapStep_symm (TokSwapStep.mk a d t1 t2 b1 b2 hd)) heq⟩
private theorem lamValidAt_realizable {isH : FanTok → Bool} {F : FanTok → FanTok} {S : TokCtx → Prop} (hSsw : DisjTokSwapClosed S) (hSwf : ∀ c, S c → AllTokWF c) (hSreal : ∀ σ, ∃ c, TokConsistentWith σ c ∧ S c) (hHkeep : ∀ t, t.WF → isH t = true → (F t).WF ∧ isH (F t) = true) (hFinj : ∀ a b, a.WF → b.WF → isH a = true → isH b = true → F a = F b → a = b) (hDisjPre : ∀ c0, S c0 → ∀ p ∈ c0, ∀ q ∈ c0, isH p.1 = false → isH q.1 = true → TokDisj p.1 q.1) (σ : TokOracle) : ∃ c, TokConsistentWith σ c ∧ lamValidAt isH F S c := by
  let E := lamElemMap isH F; have hEinj : ∀ a b, a.WF → b.WF → E a = E b → a = b := by intro a b ha hb heq; unfold E lamElemMap at heq; cases haH : isH a <;> cases hbH : isH b <;> simp only [haH, hbH, Bool.false_eq_true, ↓reduceIte] at heq; { exact heq }; { exfalso; have hT := (hHkeep b hb hbH).2; rw [← heq, haH] at hT; cases hT }; { exfalso; have hT := (hHkeep a ha haH).2; rw [heq, hbH] at hT; cases hT }; { exact hFinj a b ha hb haH hbH heq }
  obtain ⟨c0, hcon0, hS0⟩ := hSreal (pullTokOracle E σ); let cl := c0.filter (fun p => !isH p.1); let ch := c0.filter (fun p => isH p.1); have heqPart : TokSwapEquiv c0 (cl ++ ch) := tokSwapEquiv_partition_by_pred isH (hDisjPre c0 hS0); have hS1 : S (cl ++ ch) := (tokSwapEquiv_disjSwapClosed hSsw heqPart).mp hS0; have hcon1 : TokConsistentWith (pullTokOracle E σ) (cl ++ ch) := (tokConsistentWith_tokSwapEquiv (hSwf c0 hS0) heqPart).mp hcon0
  have hcon2 : TokConsistentWith σ (mapTokCtxFn E (cl ++ ch)) := (tokConsistentWith_mapTokCtxFn_inj hEinj σ (hSwf _ hS1)).mp hcon1; have hL : ∀ p ∈ cl, isH p.1 = false := fun p hp => by have h := (List.mem_filter.mp hp).2; cases hb : isH p.1; rfl; simp [hb] at h
  have hH : ∀ p ∈ ch, isH p.1 = true := fun p hp => (List.mem_filter.mp hp).2
  have hEcl : mapTokCtxFn E cl = cl := by
    have hgo : ∀ xs, (∀ p ∈ xs, isH p.1 = false) → mapTokCtxFn E xs = xs := by intro xs; induction xs with | nil => intro _; rfl | cons q r ih => intro h; rcases q with ⟨t, b⟩; simp only [mapTokCtxFn, List.map, E, lamElemMap, h (t, b) (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]; exact congrArg _ (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    exact hgo cl hL
  have hEch : mapTokCtxFn E ch = mapTokCtxFn F ch := by
    have hgo : ∀ xs, (∀ p ∈ xs, isH p.1 = true) → mapTokCtxFn E xs = mapTokCtxFn F xs := by intro xs; induction xs with | nil => intro _; rfl | cons q r ih => intro h; rcases q with ⟨t, b⟩; simp only [mapTokCtxFn, List.map, E, lamElemMap, h (t, b) (List.mem_cons_self ..), ↓reduceIte]; exact congrArg _ (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    exact hgo ch hH
  rw [mapTokCtxFn_append, hEcl, hEch] at hcon2; exact ⟨cl ++ mapTokCtxFn F ch, hcon2, cl, ch, hS1, hL, hH, TokSwapEquiv.refl _⟩
private theorem lamValidAt_wire {w : PosHomeo} {isH1 isH2 : FanTok → Bool} {F1 F2 : FanTok → FanTok} {S1 S2 : TokCtx → Prop} (hS : ∀ c, S1 c ↔ S2 (mapTokCtx w c)) (hWf1 : ∀ c, S1 c → AllTokWF c) (hWf2 : ∀ c, S2 c → AllTokWF c) (hIsH : ∀ t, t.WF → isH2 (mapTok w t) = isH1 t) (hF : ∀ t, t.WF → isH1 t = true → mapTok w (F1 t) = F2 (mapTok w t)) (c : TokCtx) : lamValidAt isH1 F1 S1 c ↔ lamValidAt isH2 F2 S2 (mapTokCtx w c) := by
  have hMapF : ∀ ch, AllTokWF ch → (∀ p ∈ ch, isH1 p.1 = true) → mapTokCtx w (mapTokCtxFn F1 ch) = mapTokCtxFn F2 (mapTokCtx w ch) := by
    intro ch; induction ch with | nil => intro _ _; rfl | cons q r ih =>
      intro hwf hH; rcases q with ⟨t, b⟩; simp only [mapTokCtx, mapTokCtxFn, List.map, hF t (hwf (t, b) (List.mem_cons_self ..)) (hH (t, b) (List.mem_cons_self ..))]
      exact congrArg _ (ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hH x (List.mem_cons_of_mem _ hx)))
  constructor
  · rintro ⟨cl, ch, hS1, hL, hH, heq⟩; have hwfAll := hWf1 _ hS1; have hwfCh : AllTokWF ch := fun p hp => hwfAll p (List.mem_append_right _ hp); refine ⟨mapTokCtx w cl, mapTokCtx w ch, by rw [← mapTokCtx_append]; exact (hS _).mp hS1, ?_, ?_, ?_⟩
    · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rw [hIsH q.1 (hwfAll q (List.mem_append_left _ hq))]; exact hL q hq
    · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rw [hIsH q.1 (hwfAll q (List.mem_append_right _ hq))]; exact hH q hq
    · have hm := tokSwapEquiv_mapTokCtx w heq; rw [mapTokCtx_append, hMapF ch hwfCh hH] at hm; exact hm
  · rintro ⟨cl, ch, hS2, hL, hH, heq⟩; have hwfAll := hWf2 _ hS2; have hS1 : S1 (mapTokCtx w.inv cl ++ mapTokCtx w.inv ch) := (hS _).mpr (by rw [mapTokCtx_append, mapTokCtx_fwd_bwd, mapTokCtx_fwd_bwd]; exact hS2)
    have hL1 : ∀ p ∈ mapTokCtx w.inv cl, isH1 p.1 = false := fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have h1 := hIsH (mapTok w.inv q.1) (mapTok_wf w.inv (hwfAll q (List.mem_append_left _ hq)))
      rw [show mapTok w (mapTok w.inv q.1) = q.1 from mapTok_bwdTok w q.1] at h1; rw [← h1]; exact hL q hq
    have hH1 : ∀ p ∈ mapTokCtx w.inv ch, isH1 p.1 = true := fun p hp => by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have h1 := hIsH (mapTok w.inv q.1) (mapTok_wf w.inv (hwfAll q (List.mem_append_right _ hq)))
      rw [show mapTok w (mapTok w.inv q.1) = q.1 from mapTok_bwdTok w q.1] at h1; rw [← h1]; exact hH q hq
    have hwfCh1 : AllTokWF (mapTokCtx w.inv ch) := fun p hp => (hWf1 _ hS1) p (List.mem_append_right _ hp); have hMapFInv : mapTokCtx w.inv (mapTokCtxFn F2 ch) = mapTokCtxFn F1 (mapTokCtx w.inv ch) := by have h1 := hMapF (mapTokCtx w.inv ch) hwfCh1 hH1; rw [mapTokCtx_fwd_bwd] at h1; have h2 := congrArg (mapTokCtx w.inv) h1; rw [mapTokCtx_bwd_fwd] at h2; exact h2.symm
    have hm := tokSwapEquiv_mapTokCtx w.inv heq; rw [mapTokCtx_bwd_fwd, mapTokCtx_append, hMapFInv] at hm; exact ⟨mapTokCtx w.inv cl, mapTokCtx w.inv ch, hS1, hL1, hH1, hm⟩
private theorem lamValidAt_fanGate {ep0 ep1 ep2 : PortEndpoint} {t_nd : FanTok} {isH : FanTok → Bool} {F : FanTok → FanTok} {S : PortEndpoint → TokCtx → Prop} (hGate : ∀ c, S ep0 c ↔ ∃ b c', PopTokCtx t_nd b c c' ∧ S (if b then ep2 else ep1) c') (hWf : ∀ ep c, S ep c → AllTokWF c) (hHkeep : ∀ t, t.WF → isH t = true → (F t).WF ∧ isH (F t) = true) (htLow : isH t_nd = false) (c : TokCtx) : lamValidAt isH F (S ep0) c ↔ ∃ b c', PopTokCtx t_nd b c c' ∧ lamValidAt isH F (S (if b then ep2 else ep1)) c' := by
  constructor
  · rintro ⟨cl, ch, hS0, hL, hH, heq⟩; obtain ⟨b, r, hpopR, hSbr⟩ := (hGate (cl ++ ch)).mp hS0; have hnotCh : ∀ q ∈ ch, q.1 ≠ t_nd := fun q hq heq' => by have := hH q hq; rw [heq', htLow] at this; cases this
    obtain ⟨cl', hpopCl, rfl⟩ := popTokCtx_append_left_of_not_mem_right hnotCh hpopR; have hwfCh : AllTokWF ch := fun p hp => hWf ep0 _ hS0 p (List.mem_append_right _ hp)
    have hnotF : ∀ q ∈ mapTokCtxFn F ch, q.1 ≠ t_nd := fun q hq heq' => by rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩; have hT := (hHkeep q0.1 (hwfCh q0 hq0) (hH q0 hq0)).2; dsimp only at heq'; rw [heq', htLow] at hT; cases hT
    obtain ⟨c', hpopC, heqC⟩ := (tokSwapEquiv_append_pop_left hnotF heq).2 cl' hpopCl; exact ⟨b, c', hpopC, cl', ch, hSbr, fun p hp => hL p (popTokCtx_mem_subset hpopCl p hp), hH, heqC⟩
  · rintro ⟨b, c', hpopC, cl', ch, hSbr, hL', hH, heq'⟩; have hS0 : S ep0 (((t_nd, b) :: cl') ++ ch) := (hGate _).mpr ⟨b, cl' ++ ch, PopTokCtx.here _, hSbr⟩
    have hL : ∀ p ∈ (t_nd, b) :: cl', isH p.1 = false := fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact htLow; exact hL' p hr
    exact ⟨(t_nd, b) :: cl', ch, hS0, hL, hH, tokSwapEquiv_trans (tokSwapEquiv_of_popTokCtx hpopC) (tokSwapEquiv_cons (t_nd, b) heq')⟩
private theorem lamValidAt_lamGate {S0 S1 S2 : TokCtx → Prop} {isH0 isH1 isH2 : FanTok → Bool} {F0 F1 F2 : FanTok → FanTok} {LowN : TokCtx → Prop} (hWf0 : ∀ c, S0 c → AllTokWF c) (hLowNB : ∀ cl, LowN cl → AllTokHiLeOne cl ∧ AllTokWF cl) (hLowNSw : DisjTokSwapClosed LowN) (h20 : ∀ c, S2 c ↔ ∃ c0, S0 c0 ∧ c = shiftUpTokCtx c0) (h10 : ∀ c, S1 c ↔ SplitTokWF c ∧ LowN (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ S0 c0) (hHkeep0 : ∀ t, t.WF → isH0 t = true → (F0 t).WF ∧ isH0 (F0 t) = true) (hLow1 : ∀ t, t.WF → TokHiLeOne t → isH1 t = false)
    (hSh1 : ∀ t, t.WF → isH1 (shiftUpTok t) = isH0 t) (hSh2 : ∀ t, t.WF → isH2 (shiftUpTok t) = isH0 t) (hFsh1 : ∀ t, t.WF → isH0 t = true → F1 (shiftUpTok t) = shiftUpTok (F0 t)) (hFsh2 : ∀ t, t.WF → isH0 t = true → F2 (shiftUpTok t) = shiftUpTok (F0 t)) : (∀ c, lamValidAt isH2 F2 S2 c ↔ ∃ c0, lamValidAt isH0 F0 S0 c0 ∧ c = shiftUpTokCtx c0) ∧ (∀ c, lamValidAt isH1 F1 S1 c ↔ SplitTokWF c ∧ LowN (lowTokPart c) ∧ ∃ c0, highTokPart c = shiftUpTokCtx c0 ∧ lamValidAt isH0 F0 S0 c0) := by
  have hMapSh : ∀ (F' : FanTok → FanTok), (∀ t, t.WF → isH0 t = true → F' (shiftUpTok t) = shiftUpTok (F0 t)) → ∀ ch0, AllTokWF ch0 → (∀ p ∈ ch0, isH0 p.1 = true) → mapTokCtxFn F' (shiftUpTokCtx ch0) = shiftUpTokCtx (mapTokCtxFn F0 ch0) := by
    intro F' hFsh ch0; induction ch0 with | nil => intro _ _; rfl | cons q r ih =>
      intro hwf hH; rcases q with ⟨t, b⟩; simp only [shiftUpTokCtx, mapTokCtxFn, List.map, hFsh t (hwf (t, b) (List.mem_cons_self ..)) (hH (t, b) (List.mem_cons_self ..))]
      exact congrArg _ (ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hH x (List.mem_cons_of_mem _ hx)))
  constructor
  · intro c; constructor
    · rintro ⟨cl, ch, hS2, hL, hH, heq⟩; obtain ⟨c_orig, hS0, hApp⟩ := (h20 _).mp hS2; obtain ⟨cl0, ch0, rfl, rfl, rfl⟩ := append_eq_shiftUpTokCtx hApp; have hwfOrig := hWf0 _ hS0; have hL0 : ∀ p ∈ cl0, isH0 p.1 = false := fun p hp => by rw [← hSh2 p.1 (hwfOrig p (List.mem_append_left _ hp))]; exact hL _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hH0 : ∀ p ∈ ch0, isH0 p.1 = true := fun p hp => by rw [← hSh2 p.1 (hwfOrig p (List.mem_append_right _ hp))]; exact hH _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [hMapSh F2 hFsh2 ch0 (fun p hp => hwfOrig p (List.mem_append_right _ hp)) hH0, ← shiftUpTokCtx_append] at heq; obtain ⟨c0, heq0, rfl⟩ := tokSwapEquiv_shiftUpTokCtx_back (tokSwapEquiv_symm heq); exact ⟨c0, ⟨cl0, ch0, hS0, hL0, hH0, tokSwapEquiv_symm heq0⟩, rfl⟩
    · rintro ⟨c0, ⟨cl0, ch0, hS0, hL0, hH0, heq0⟩, rfl⟩; have hwfOrig := hWf0 _ hS0; refine ⟨shiftUpTokCtx cl0, shiftUpTokCtx ch0, (h20 _).mpr ⟨cl0 ++ ch0, hS0, (shiftUpTokCtx_append cl0 ch0).symm⟩, ?_, ?_, ?_⟩
      · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rw [hSh2 q.1 (hwfOrig q (List.mem_append_left _ hq))]; exact hL0 q hq
      · intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rw [hSh2 q.1 (hwfOrig q (List.mem_append_right _ hq))]; exact hH0 q hq
      · rw [hMapSh F2 hFsh2 ch0 (fun p hp => hwfOrig p (List.mem_append_right _ hp)) hH0, ← shiftUpTokCtx_append]; exact tokSwapEquiv_shiftUpTokCtx heq0
  · intro c; constructor
    · rintro ⟨cl, ch, hS1, hL, hH, heq⟩; obtain ⟨hspAll, hLowAll, c_orig, hHiAll, hS0⟩ := (h10 _).mp hS1; have hspCl : SplitTokWF cl := fun p hp => hspAll p (List.mem_append_left _ hp); have hwfCh : AllTokWF ch := fun p hp => (hspAll p (List.mem_append_right _ hp)).1
      have hGeCh : AllTokGeOne ch := fun p hp => by rcases (hspAll p (List.mem_append_right _ hp)).2 with h1 | h2; exfalso; have hF := hLow1 p.1 (hwfCh p hp) h1; rw [hH p hp] at hF; cases hF; exact h2
      rw [highTokPart_append, highTokPart_of_allTokGeOne hGeCh] at hHiAll; obtain ⟨cl0, ch0, rfl, hHiCl, rfl⟩ := append_eq_shiftUpTokCtx hHiAll; have hwfOrig := hWf0 _ hS0; have hH0 : ∀ p ∈ ch0, isH0 p.1 = true := fun p hp => by rw [← hSh1 p.1 (hwfOrig p (List.mem_append_right _ hp))]; exact hH _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hL0 : ∀ p ∈ cl0, isH0 p.1 = false := fun p hp => by have hm : (shiftUpTok p.1, p.2) ∈ highTokPart cl := (by rw [hHiCl]; exact List.mem_map.mpr ⟨p, hp, rfl⟩); rw [← hSh1 p.1 (hwfOrig p (List.mem_append_left _ hp))]; exact hL _ (List.mem_filter.mp hm).1
      have hFch : mapTokCtxFn F1 (shiftUpTokCtx ch0) = shiftUpTokCtx (mapTokCtxFn F0 ch0) := hMapSh F1 hFsh1 ch0 (fun p hp => hwfOrig p (List.mem_append_right _ hp)) hH0; have heq1 : TokSwapEquiv c (lowTokPart cl ++ shiftUpTokCtx (cl0 ++ mapTokCtxFn F0 ch0)) := by rw [hFch] at heq; have hs := tokSwapEquiv_append_right (tokSwapEquiv_split_low_high hspCl) (shiftUpTokCtx (mapTokCtxFn F0 ch0)); rw [hHiCl, List.append_assoc, ← shiftUpTokCtx_append] at hs; exact tokSwapEquiv_trans heq hs
      have hwfF0ch : AllTokWF (mapTokCtxFn F0 ch0) := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (hHkeep0 q.1 (hwfOrig q (List.mem_append_right _ hq)) (hH0 q hq)).1
      have hwfLcl : AllTokWF (lowTokPart cl) := fun p hp => (hspCl p (List.mem_filter.mp hp).1).1; have hLoLcl : AllTokHiLeOne (lowTokPart cl) := fun p hp => (isTokHiLeOneBool_iff p.1).mp (List.mem_filter.mp hp).2
      have hwfSh : AllTokWF (shiftUpTokCtx (cl0 ++ mapTokCtxFn F0 ch0)) := shiftUpTokCtx_allTokWF fun p hp => by rcases List.mem_append.mp hp with h1 | h2; exact hwfOrig p (List.mem_append_left _ h1); exact hwfF0ch p h2
      have hGeSh : AllTokGeOne (shiftUpTokCtx (cl0 ++ mapTokCtxFn F0 ch0)) := shiftUpTokCtx_allTokGeOne _
      have hspRhs : SplitTokWF (lowTokPart cl ++ shiftUpTokCtx (cl0 ++ mapTokCtxFn F0 ch0)) := fun p hp => by rcases List.mem_append.mp hp with h1 | h2; exact ⟨hwfLcl p h1, Or.inl (hLoLcl p h1)⟩; exact ⟨hwfSh p h2, Or.inr (hGeSh p h2)⟩
      have hspC : SplitTokWF c := (tokSwapEquiv_splitTokWF heq1).mpr hspRhs; have hLowCl : LowN (lowTokPart cl) := by rw [lowTokPart_append, lowTokPart_of_allTokGeOne hwfCh hGeCh, List.append_nil] at hLowAll; exact hLowAll
      have hLowEq : TokSwapEquiv (lowTokPart c) (lowTokPart cl) := (by have h := tokSwapEquiv_lowTokPart heq1; rwa [lowTokPart_append, lowTokPart_of_allTokHiLeOne hLoLcl, lowTokPart_of_allTokGeOne hwfSh hGeSh, List.append_nil] at h); have hHiEq : TokSwapEquiv (highTokPart c) (shiftUpTokCtx (cl0 ++ mapTokCtxFn F0 ch0)) := by have h := tokSwapEquiv_highTokPart heq1; rwa [highTokPart_append, highTokPart_of_allTokHiLeOne hwfLcl hLoLcl, highTokPart_of_allTokGeOne hGeSh, List.nil_append] at h
      obtain ⟨c0, heq0, hHiC⟩ := tokSwapEquiv_shiftUpTokCtx_back (tokSwapEquiv_symm hHiEq); exact ⟨hspC, (tokSwapEquiv_disjSwapClosed hLowNSw hLowEq).mpr hLowCl, c0, hHiC, cl0, ch0, hS0, hL0, hH0, tokSwapEquiv_symm heq0⟩
    · rintro ⟨hspC, hLowC, c0, hHiC, cl0, ch0, hS0, hL0, hH0, heq0⟩; have hwfOrig := hWf0 _ hS0; have hLwh := hLowNB _ hLowC; let cl := lowTokPart c ++ shiftUpTokCtx cl0; let ch := shiftUpTokCtx ch0; have hwfCl0 : AllTokWF (shiftUpTokCtx cl0) := shiftUpTokCtx_allTokWF (fun p hp => hwfOrig p (List.mem_append_left _ hp)); have hwfCh0 : AllTokWF ch := shiftUpTokCtx_allTokWF (fun p hp => hwfOrig p (List.mem_append_right _ hp))
      have hS1 : S1 (cl ++ ch) := (h10 _).mpr ⟨fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · rcases List.mem_append.mp h1 with ha | hb; exact ⟨hLwh.2 p ha, Or.inl (hLwh.1 p ha)⟩; exact ⟨hwfCl0 p hb, Or.inr (shiftUpTokCtx_allTokGeOne cl0 p hb)⟩
          · exact ⟨hwfCh0 p h2, Or.inr (shiftUpTokCtx_allTokGeOne ch0 p h2)⟩,
        by simp only [cl, ch, lowTokPart_append, lowTokPart_of_allTokHiLeOne hLwh.1, lowTokPart_of_allTokGeOne hwfCl0 (shiftUpTokCtx_allTokGeOne cl0), lowTokPart_of_allTokGeOne hwfCh0 (shiftUpTokCtx_allTokGeOne ch0), List.append_nil]; exact hLowC,
        cl0 ++ ch0, by simp only [cl, ch, highTokPart_append, highTokPart_of_allTokHiLeOne hLwh.2 hLwh.1, highTokPart_of_allTokGeOne (shiftUpTokCtx_allTokGeOne cl0), highTokPart_of_allTokGeOne (shiftUpTokCtx_allTokGeOne ch0), List.nil_append, shiftUpTokCtx_append], hS0⟩
      have hL : ∀ p ∈ cl, isH1 p.1 = false := fun p hp => by rcases List.mem_append.mp hp with h1 | h2; exact hLow1 p.1 (hLwh.2 p h1) (hLwh.1 p h1); rcases List.mem_map.mp h2 with ⟨q, hq, rfl⟩; rw [hSh1 q.1 (hwfOrig q (List.mem_append_left _ hq))]; exact hL0 q hq
      have hH : ∀ p ∈ ch, isH1 p.1 = true := fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rw [hSh1 q.1 (hwfOrig q (List.mem_append_right _ hq))]; exact hH0 q hq
      have hFch : mapTokCtxFn F1 ch = shiftUpTokCtx (mapTokCtxFn F0 ch0) := hMapSh F1 hFsh1 ch0 (fun p hp => hwfOrig p (List.mem_append_right _ hp)) hH0; have heqC : TokSwapEquiv c (cl ++ mapTokCtxFn F1 ch) := by have h1 := tokSwapEquiv_split_low_high hspC; rw [hHiC] at h1; have h2 := tokSwapEquiv_append_left (lowTokPart c) (tokSwapEquiv_shiftUpTokCtx heq0); rw [shiftUpTokCtx_append, ← List.append_assoc, ← hFch] at h2; exact tokSwapEquiv_trans h1 h2
      exact ⟨cl, ch, hS1, hL, hH, heqC⟩
private theorem beta_nb_nonLinearLowDl0_cert {net : OpNet} (G : FanTokNetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v) (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) (hFL : FullNonLinearLowDl0Beta net G uid vid em.weight) : ∃ G' : FanTokNetCert (betaPostNet nbBridgeOf net uid vid em.weight), G'.U.Valid = fullNL_V' hFL ∧ G'.U.eff = fullNL_eff' hFL ∧
      (∀ c, fullNL_V' hFL (.sock 1) c → fullNL_V' hFL (.sock 3) (mapTokCtx (nativeBetaBridge em.weight) c)) ∧ (∀ e ∈ removeMainOpWire uid vid net.wires, ∀ c, fullNL_V' hFL (detachAux4 uid vid e.src) c → fullNL_V' hFL (detachAux4 uid vid e.dst) (mapTokCtx e.weight c)) := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv; have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := (by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2); have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hALaw := G.U.appLaw v hv hvt; rw [hvid] at hALaw; obtain ⟨hL2, _, _, _, _, _⟩ := G.U.lamLaw u hu hut; rw [huid] at hL2; let B := nativeBetaBridge em.weight; have hSh := beta_common_shell nbBridgeOf G uid vid u v em hfu hfv hfm hut hvt; let dP : PortSlot → Bool := fun _ => false; let fOut (ep : PortEndpoint) : FanTok → FanTok := outTokMap (fullOutMap hFL.outD hFL.outPath B em.weight ep)
  have hfOutGood : ∀ ep, TokMapGood (fun t => t.fan.WF ∧ SplitIntvLevels (hFL.outD ep) t.eff) (fOut ep) := fun ep => tokMapGood_outTokMap_fullOutMap hFL.outD hFL.outPath B em.weight ep; let lamV (ep : PortEndpoint) (c : TokCtx) : Prop := lamValidAt (hFL.isLamHigh ep) (hFL.lamHighMap ep) (G.U.Valid ep) c; let Pv1 (c : TokCtx) : Prop := lamV (.node uid .p1) (mapTokCtx B.inv c); have hSock0_wf : ∀ c, lamV (.node uid .p1) c → AllTokWF c := fun _ => lamValidAt_wf (G.U.wfCtx (.node uid .p1)) (fun t hwf hH => ((hFL.lamHighOk (.node uid .p1)).1 t hwf hH).1)
  have hPv1_wf : ∀ c, Pv1 c → AllTokWF c := fun c hc => by have h1 := mapTokCtx_allTokWF B (hSock0_wf _ hc); rwa [mapTokCtx_fwd_bwd] at h1
  have hPv1_sw : DisjTokSwapClosed Pv1 := disjTokSwapClosed_mapTokCtx B.inv (lamValidAt_swapClosed _ _ _)
  have hPv1_real : ∀ σ, ∃ c, TokConsistentWith σ c ∧ Pv1 c := fun σ => by
    have hRu1 : ∀ τ, ∃ c, TokConsistentWith τ c ∧ G.U.Valid (.node uid .p1) c := fun τ => by rw [← huid]; exact G.U.realizable u hu .p1 τ
    obtain ⟨c0, hcon, hval⟩ := lamValidAt_realizable (G.U.swapClosed _) (G.U.wfCtx _) hRu1 (hFL.lamHighOk _).1 (hFL.lamHighOk _).2 (hFL.lamDisjPre _) (mapTokOracle B σ); exact ⟨mapTokCtx B c0, (tokConsistentWith_mapTokCtx B σ c0).mp hcon, by unfold Pv1; rw [mapTokCtx_bwd_fwd]; exact hval⟩
  let V' := fullNL_V' hFL; let eff' := fullNL_eff' hFL
  have hBridge13 : ∀ c, lamV (.node uid .p2) c ↔ ∃ c0, G.U.Valid (.node vid .p2) c0 ∧ mapTokCtx B c = mapTokCtxFn (outTokMap (subIntvBetaMap B em.weight)) c0 := by
    have hMapB : ∀ c0 : TokCtx, mapTokCtx B (mapTokCtxFn (lamTokBase B em.weight) (shiftUpTokCtx c0)) = mapTokCtxFn (outTokMap (subIntvBetaMap B em.weight)) (mapTokCtx em.weight c0) := by intro c0; induction c0 with | nil => rfl | cons q r ih => rcases q with ⟨t, b⟩; simp only [shiftUpTokCtx, mapTokCtxFn, mapTokCtx, List.map, mapTok_B_lamTokBase_shiftUp]; exact congrArg _ ih
    have hEqU2 : ∀ xs, AllTokWF xs → AllTokGeOne xs → mapTokCtxFn (hFL.lamHighMap (.node uid .p2)) xs = mapTokCtxFn (lamTokBase B em.weight) xs := by
      intro xs; induction xs with | nil => intro _ _; rfl | cons q r ih =>
        intro hwf hge; rcases q with ⟨t, b⟩; simp only [mapTokCtxFn, List.map, hFL.lamU2Spec.2 t (hwf (t, b) (List.mem_cons_self ..)) (hge (t, b) (List.mem_cons_self ..))]
        exact congrArg _ (ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hge x (List.mem_cons_of_mem _ hx)))
    intro c; constructor
    · rintro ⟨cl, ch, hSu2, hL, _, heq⟩; obtain ⟨c_u0, _, hApp⟩ := (hL2 _).mp hSu2; have hwfAll := G.U.wfCtx _ _ hSu2; have hGeAll : AllTokGeOne (cl ++ ch) := by rw [hApp]; exact shiftUpTokCtx_allTokGeOne c_u0
      have hclNil : cl = [] := by cases cl with | nil => rfl | cons q _ => exfalso; have hT := hFL.lamU2Spec.1 q.1 (hwfAll q (List.mem_append_left _ (List.mem_cons_self ..))) (hGeAll q (List.mem_append_left _ (List.mem_cons_self ..))); have hF := hL q (List.mem_cons_self ..); rw [hT] at hF; cases hF
      subst hclNil; rw [List.nil_append] at hSu2 hwfAll hGeAll heq; rw [hEqU2 ch hwfAll hGeAll] at heq; obtain ⟨ch', heqCh, rfl⟩ := tokSwapEquiv_mapTokCtxFn_back (tokMapGood_lamTokBase B em.weight).disj (fun p hp => ⟨hwfAll p hp, (hGeAll p hp).1⟩) (tokSwapEquiv_symm heq); have hSu2' : G.U.Valid (.node uid .p2) ch' := (tokSwapEquiv_disjSwapClosed (G.U.swapClosed _) heqCh).mp hSu2; obtain ⟨c0, hSu0', rfl⟩ := (hL2 _).mp hSu2'; exact ⟨mapTokCtx em.weight c0, (hALaw.2 _).mpr ((hmLaw c0).mp hSu0'), hMapB c0⟩
    · rintro ⟨c_v2, hSv2, hEqB⟩; let c0 := mapTokCtx em.weight.inv c_v2; have hSu0 : G.U.Valid (.node uid .p0) c0 := (hmLaw c0).mpr (by rw [mapTokCtx_fwd_bwd]; exact (hALaw.2 _).mp hSv2); have hSu2 : G.U.Valid (.node uid .p2) (shiftUpTokCtx c0) := (hL2 _).mpr ⟨c0, hSu0, rfl⟩; have hwfSh := G.U.wfCtx _ _ hSu2; have hGeSh := shiftUpTokCtx_allTokGeOne c0
      have hcEq : c = mapTokCtxFn (lamTokBase B em.weight) (shiftUpTokCtx c0) := (by have h1 := hMapB c0; rw [show mapTokCtx em.weight c0 = c_v2 from mapTokCtx_fwd_bwd em.weight c_v2, ← hEqB] at h1; have h2 := congrArg (mapTokCtx B.inv) h1; rw [mapTokCtx_bwd_fwd, mapTokCtx_bwd_fwd] at h2; exact h2.symm); refine ⟨[], shiftUpTokCtx c0, hSu2, (fun _ h => nomatch h), fun p hp => hFL.lamU2Spec.1 p.1 (hwfSh p hp) (hGeSh p hp), ?_⟩; rw [List.nil_append, hEqU2 _ hwfSh hGeSh, hcEq]; exact TokSwapEquiv.refl _
  have hV'_wire_bw : ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), ∀ c, V' e.src c ↔ V' e.dst (mapTokCtx e.weight c) := by
    have hneUV : vid ≠ uid := fun h => by subst h; rw [hfu] at hfv; injection hfv with huv; subst huv; rw [hut] at hvt; cases hvt
    have hdet_out : ∀ ep, (match ep with | .node id _ => hFL.inOut id | _ => false) = true → detachAux4 uid vid ep = ep ∧ V' ep = fun c => ∃ c0, G.U.Valid ep c0 ∧ c = mapTokCtxFn (fOut ep) c0 := by
      intro ep ho; cases ep with | root | sock _ => cases ho | node id sl =>
        dsimp only at ho; have hneu : id ≠ uid := fun h => by rw [h, hFL.notOutU] at ho; cases ho
        have hnev : id ≠ vid := fun h => by rw [h, hFL.notOutV] at ho; cases ho
        exact ⟨by unfold detachAux4; simp [hneu, hnev], funext fun _ => by simp only [V', fullNL_V', ho, ↓reduceIte, fOut, B]⟩
    have hdet_lam : ∀ ep, (match ep with | .node id sl => hFL.inLam id || (id == uid && (sl == .p1 || sl == .p2)) | _ => false) = true → V' (detachAux4 uid vid ep) = lamV ep := by
      intro ep hl; cases ep with | root | sock _ => cases hl | node id sl =>
        dsimp only at hl; rcases Bool.or_eq_true_iff.mp hl with hL | hU
        · have hno : hFL.inOut id = false := (by cases h : hFL.inOut id; rfl; rw [hFL.disjOL id h] at hL; cases hL); have hneu : id ≠ uid := fun h => by rw [h, hFL.notLamU] at hL; cases hL
          have hnev : id ≠ vid := fun h => by rw [h, hFL.notLamV] at hL; cases hL
          rw [show detachAux4 uid vid (.node id sl) = .node id sl by unfold detachAux4; simp [hneu, hnev]]; funext _; simp only [V', fullNL_V', hno, hL, Bool.false_eq_true, ↓reduceIte, lamV]
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hU; rcases hU with ⟨hid, rfl | rfl⟩
          { rw [hid, show detachAux4 uid vid (.node uid .p1) = .sock 0 by unfold detachAux4; rw [if_pos (beq_iff_eq.mpr rfl)]]; rfl }; { rw [hid, show detachAux4 uid vid (.node uid .p2) = .sock 1 by unfold detachAux4; rw [if_neg (by intro h; have h' := beq_iff_eq.mp h; cases h'), if_pos (beq_iff_eq.mpr rfl)]]; rfl }
    have hdet_arg : ∀ ep, (match ep with | .node id _ => hFL.inArg id | _ => false) = true → detachAux4 uid vid ep = ep ∧ V' ep = fun c => match hFL.relD ep with | 0 => Pv1 c | k + 1 => SplitTokWF c ∧ hFL.ArgLow ep (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl := by
      intro ep ha; cases ep with | root | sock _ => cases ha | node id sl =>
        dsimp only at ha; have hno : hFL.inOut id = false := by cases h : hFL.inOut id; rfl; rw [hFL.disjOA id h] at ha; cases ha
        have hnl : hFL.inLam id = false := (by cases h : hFL.inLam id; rfl; rw [hFL.disjLA id h] at ha; cases ha); have hneu : id ≠ uid := fun h => by rw [h, hFL.notArgU] at ha; cases ha
        have hnev : id ≠ vid := fun h => by rw [h, hFL.notArgV] at ha; cases ha
        exact ⟨by unfold detachAux4; simp [hneu, hnev], funext fun _ => by simp only [V', fullNL_V', hno, hnl, ha, Bool.false_eq_true, ↓reduceIte, Pv1, lamV, B]⟩
    have hdet_ext : ∀ ep, (match ep with | .node id _ => hFL.inOut id | _ => false) = false → (match ep with | .node id sl => hFL.inLam id || (id == uid && (sl == .p1 || sl == .p2)) | _ => false) = false → (match ep with | .node id _ => hFL.inArg id | _ => false) = false → ep ≠ .node vid .p1 → ep ≠ .node vid .p2 → (∀ k, ep ≠ .sock k) → detachAux4 uid vid ep = ep ∧ V' ep = G.U.Valid ep := by
      intro ep ho hl ha hv1 hv2 hns; cases ep with | root => exact ⟨by unfold detachAux4; rfl, rfl⟩ | sock k => exact False.elim (hns k rfl) | node id sl =>
        dsimp only at ho hl ha; have hnl : hFL.inLam id = false := by cases h : hFL.inLam id; rfl; simp [h] at hl
        have hnu1 : PortEndpoint.node id sl ≠ .node uid .p1 := fun heq => by cases heq; simp only [show (uid == uid) = true from decide_eq_true rfl, show (PortSlot.p1 == PortSlot.p1) = true from decide_eq_true rfl, Bool.true_or, Bool.and_true, Bool.or_true] at hl; cases hl
        have hnu2 : PortEndpoint.node id sl ≠ .node uid .p2 := fun heq => by cases heq; simp only [show (uid == uid) = true from decide_eq_true rfl, show (PortSlot.p2 == PortSlot.p2) = true from decide_eq_true rfl, Bool.or_true, Bool.and_true] at hl; cases hl
        exact ⟨by unfold detachAux4; simp [beq_false_of_ne hnu1, beq_false_of_ne hnu2, beq_false_of_ne hv1, beq_false_of_ne hv2], funext fun _ => by simp only [V', fullNL_V', ho, hnl, ha, Bool.false_eq_true, ↓reduceIte]⟩
    intro e he c; rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩; have he0 := (List.mem_filter.mp he0f).1; have hns0 := G.freshWF.noSock e0 he0; have hwp := hFL.wirePart e0 he0f; dsimp only at hwp ⊢
    rcases Decidable.em (e0.src = .node vid .p2) with hsv2 | hsv2
    · obtain ⟨_, _, _, _, hoD, hdD0, hpeq⟩ := hwp.1 hsv2; have hdetS : detachAux4 uid vid e0.src = .sock 3 := by rw [hsv2]; unfold detachAux4; simp [hneUV]
      obtain ⟨hdD, hVD⟩ := hdet_out e0.dst hoD; rw [hdetS, hdD, hVD]; dsimp only [V', fullNL_V']; have hfD : ∀ t, fOut e0.dst t = outTokMap (conjBetaMap e0.weight B em.weight) t := fun t => by unfold fOut fullOutMap outTokMap; rw [hdD0]; exact congrArg (FanTok.mk t.fan) (conjBetaMap_congr_path hpeq B em.weight t.eff).symm
      constructor; { rintro ⟨c0, hc0, rfl⟩; refine ⟨mapTokCtx e0.weight c0, (G.U.wireLaw e0 he0 c0).mp (hsv2 ▸ hc0), ?_⟩; rw [mapTokCtxFn_congr hfD, mapTokCtxFn_outTokMap_conjBetaMap, mapTokCtx_bwd_fwd] }; { rintro ⟨c1, hc1, heq⟩; refine ⟨mapTokCtx e0.weight.inv c1, hsv2 ▸ (G.U.wireLaw e0 he0 _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hc1), ?_⟩; have h1 := congrArg (mapTokCtx e0.weight.inv) heq; rw [mapTokCtx_bwd_fwd, mapTokCtxFn_congr hfD, mapTokCtxFn_outTokMap_conjBetaMap, mapTokCtx_bwd_fwd] at h1; exact h1 }
    · rcases Decidable.em (e0.dst = .node vid .p1) with hdv1 | hdv1
      · obtain ⟨_, _, _, _, haS, hdS0, hfix⟩ := hwp.2.2.1 hdv1; have hdetD : detachAux4 uid vid e0.dst = .sock 2 := by rw [hdv1]; unfold detachAux4; simp [hneUV]
        obtain ⟨hdS, hVS⟩ := hdet_arg e0.src haS; rw [hdS, hdetD, hVS]; dsimp only [V', fullNL_V']; rw [hdS0]
        have hfc : ∀ cl, AllTokWF cl → mapTokCtx e0.weight cl = cl := by intro cl hwf; induction cl with | nil => rfl | cons p r ih => rcases p with ⟨t, b⟩; simp only [mapTokCtx, List.map, hfix t (hwf _ (List.mem_cons_self ..))]; exact congrArg _ (ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)))
        exact ⟨fun hcl => by rwa [hfc c (hPv1_wf c hcl)], fun hcl => by have h2 := congrArg (mapTokCtx e0.weight.inv) (hfc _ (hPv1_wf _ hcl)); rw [mapTokCtx_bwd_fwd, mapTokCtx_bwd_fwd] at h2; rwa [← h2]⟩
      · have hso := hwp.2.2.2.2.1 hsv2; have hsa := hwp.2.2.2.2.2.1 hdv1
        cases hlS : (match e0.src with | .node id sl => hFL.inLam id || (id == uid && (sl == PortSlot.p1 || sl == PortSlot.p2)) | _ => false) with
        | true => have hlD := hwp.2.2.2.2.2.2.1 hlS; obtain ⟨hIsH, hFm⟩ := hwp.2.2.2.2.2.2.2.2.1 hlS hlD; rw [hdet_lam e0.src hlS, hdet_lam e0.dst hlD]; exact lamValidAt_wire (G.U.wireLaw e0 he0) (G.U.wfCtx _) (G.U.wfCtx _) hIsH hFm c
        | false =>
          cases hlD : (match e0.dst with | .node id sl => hFL.inLam id || (id == uid && (sl == PortSlot.p1 || sl == PortSlot.p2)) | _ => false) with
          | true =>
            obtain ⟨hoS, haS, hAllLow⟩ := hwp.2.2.2.2.2.2.2.1 hlS hlD; obtain ⟨hdS, hVS⟩ := hdet_ext e0.src hoS hlS haS hwp.2.2.2.1 hsv2 (fun k => (hns0 k).1); rw [hdS, hVS, hdet_lam e0.dst hlD]; dsimp only [lamV, lamValidAt]; constructor
            · intro hcS; exact ⟨mapTokCtx e0.weight c, [], by rw [List.append_nil]; exact (G.U.wireLaw e0 he0 c).mp hcS, hAllLow c hcS, (fun _ h => nomatch h), by simp [mapTokCtxFn]; exact TokSwapEquiv.refl _⟩
            · rintro ⟨cl, ch, hSD, hL, hH, heq⟩; have hSsrc : G.U.Valid e0.src (mapTokCtx e0.weight.inv (cl ++ ch)) := (G.U.wireLaw e0 he0 _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hSD); have hAllF := hAllLow _ hSsrc; rw [mapTokCtx_fwd_bwd] at hAllF
              have hchNil : ch = [] := by cases ch with | nil => rfl | cons q _ => exfalso; have h1 := hAllF q (List.mem_append_right _ (List.mem_cons_self ..)); have h2 := hH q (List.mem_cons_self ..); rw [h1] at h2; cases h2
              subst hchNil; rw [List.append_nil] at hSD; simp only [mapTokCtxFn, List.map, List.append_nil] at heq; exact (G.U.wireLaw e0 he0 c).mpr ((tokSwapEquiv_disjSwapClosed (G.U.swapClosed _) heq).mpr hSD)
          | false =>
            cases hoS : (match e0.src with | .node id _ => hFL.inOut id | _ => false) with
            | true =>
              have hoD : (match e0.dst with | .node id _ => hFL.inOut id | _ => false) = true := (by rw [← hso, hoS]); obtain ⟨hdS, hVS⟩ := hdet_out e0.src hoS; obtain ⟨hdD, hVD⟩ := hdet_out e0.dst hoD; rw [hdS, hdD, hVS, hVD]; have hcomm := hwp.2.2.2.2.2.2.2.2.2.1 hoS hoD
              have hMapEq : ∀ c0, G.U.Valid e0.src c0 → mapTokCtx e0.weight (mapTokCtxFn (fOut e0.src) c0) = mapTokCtxFn (fOut e0.dst) (mapTokCtx e0.weight c0) := by
                intro c0 hc0; have hq := hcomm c0 hc0; clear hc0; induction c0 with | nil => rfl | cons q r ih =>
                  rcases q with ⟨⟨f, ef⟩, b⟩; have h1 := hq (⟨f, ef⟩, b) (List.mem_cons_self ..); dsimp only at h1; simp only [mapTokCtx, mapTokCtxFn, List.map, fOut, outTokMap, mapTok]; rw [h1]; exact congrArg _ (ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)))
              constructor; { rintro ⟨c0, hc0, rfl⟩; exact ⟨mapTokCtx e0.weight c0, (G.U.wireLaw e0 he0 c0).mp hc0, hMapEq c0 hc0⟩ }; { rintro ⟨c1, hc1, heq⟩; have hc0 : G.U.Valid e0.src (mapTokCtx e0.weight.inv c1) := (G.U.wireLaw e0 he0 _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hc1); have h1 := hMapEq _ hc0; rw [mapTokCtx_fwd_bwd, ← heq] at h1; have h2 := congrArg (mapTokCtx e0.weight.inv) h1; rw [mapTokCtx_bwd_fwd, mapTokCtx_bwd_fwd] at h2; exact ⟨mapTokCtx e0.weight.inv c1, hc0, h2.symm⟩ }
            | false =>
              have hoD : (match e0.dst with | .node id _ => hFL.inOut id | _ => false) = false := (by rw [← hso, hoS]); cases haS : (match e0.src with | .node id _ => hFL.inArg id | _ => false) with
              | true =>
                have haD : (match e0.dst with | .node id _ => hFL.inArg id | _ => false) = true := (by rw [← hsa, haS]); obtain ⟨hdS, hVS⟩ := hdet_arg e0.src haS; obtain ⟨hdD, hVD⟩ := hdet_arg e0.dst haD; rw [hdS, hdD, hVS, hVD]; obtain ⟨hd0iff, hfix0, hge1⟩ := hwp.2.2.2.2.2.2.2.2.2.2 haS haD; cases hds : hFL.relD e0.src with
                | zero =>
                  rw [hd0iff.mp hds]; have hfc : ∀ cl, AllTokWF cl → mapTokCtx e0.weight cl = cl := by intro cl hwf; induction cl with | nil => rfl | cons p r ih => rcases p with ⟨t, b⟩; simp only [mapTokCtx, List.map, hfix0 hds t (hwf _ (List.mem_cons_self ..))]; exact congrArg _ (ih (fun q hq => hwf q (List.mem_cons_of_mem _ hq)))
                  exact ⟨fun hcl => by rwa [hfc c (hPv1_wf c hcl)], fun hcl => by have h2 := congrArg (mapTokCtx e0.weight.inv) (hfc _ (hPv1_wf _ hcl)); rw [mapTokCtx_bwd_fwd, mapTokCtx_bwd_fwd] at h2; rwa [← h2]⟩
                | succ ks =>
                  cases hdd : hFL.relD e0.dst with
                  | zero => exfalso; have := hd0iff.mpr hdd; rw [hds] at this; cases this
                  | succ kd =>
                    obtain ⟨hsh, halW, hloF, hloB⟩ := hge1 (by omega); rw [hds, hdd] at hsh; constructor
                    · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hm := mapTokCtx_split_preserves_gen e0.weight (ks + 1) (kd + 1) (by omega) (P := FanTok.WF) hsh hsp (hPv1_wf cl hcl) hhi (hloF _ hvl); exact ⟨hm.1, by rw [hm.2.1]; exact (halW _).mp hvl, cl, hm.2.2, hcl⟩
                    · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hshInv : ∀ t : FanTok, t.WF → mapTok e0.weight.inv (shiftUpTokIter (kd + 1) t) = shiftUpTokIter (ks + 1) t := fun t ht => by have h1 := congrArg (bwdTok e0.weight) (hsh t ht); rw [bwdTok_mapTok] at h1; exact h1.symm
                      have hm := mapTokCtx_split_preserves_gen e0.weight.inv (kd + 1) (ks + 1) (by omega) hshInv hsp (hPv1_wf cl hcl) hhi (hloB _ hvl); rw [mapTokCtx_bwd_fwd] at hm; exact ⟨hm.1, by rw [hm.2.1]; exact (halW _).mpr (by rw [mapTokCtx_fwd_bwd]; exact hvl), cl, hm.2.2, hcl⟩
              | false => have haD : (match e0.dst with | .node id _ => hFL.inArg id | _ => false) = false := (by rw [← hsa, haS]); obtain ⟨hdS, hVS⟩ := hdet_ext e0.src hoS hlS haS hwp.2.2.2.1 hsv2 (fun k => (hns0 k).1); obtain ⟨hdD, hVD⟩ := hdet_ext e0.dst hoD hlD haD hdv1 hwp.2.1 (fun k => (hns0 k).2); rw [hdS, hdD, hVS, hVD]; exact G.U.wireLaw e0 he0 c
  refine ⟨{
    freshWF := hSh.freshWF, pol := updateEp G.pol uid vid net.nextId dP dP dP dP, polRoot := hSh.polRoot, polNode := hSh.polNode, polWire := hSh.polWire
    U := {
      Valid := V', eff := eff'
      effWF := fun nd hnd ht => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        dsimp only [eff', fullNL_eff']; cases ho : hFL.inOut nd.id with | false => exact G.U.effWF nd hnd0 ht | true => obtain ⟨_, _, _, _, hSp⟩ := hFL.outFan nd hnd0 hndNe.1 hndNe.2 ho ht; exact (intvMapGood_liftIntvMapIter _ _ B em.weight).wf _ hSp
      wfCtx := fun ep c hc => by
        cases ep with
        | root => exact G.U.wfCtx .root c hc
        | sock k =>
          rcases k with _ | _ | _ | _ | k
          { exact hSock0_wf c hc }; { exact lamValidAt_wf (G.U.wfCtx _) (fun t hwf hH => ((hFL.lamHighOk _).1 t hwf hH).1) hc }; { exact hPv1_wf c hc }
          · rcases hc with ⟨c0, hc0, rfl⟩; intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (tokMapGood_outTokMap (intvMapGood_subIntvBetaMap B em.weight)).wf q.1 (G.U.wfCtx _ c0 hc0 q hq)
          · exact G.U.wfCtx _ c hc
        | node id sl =>
          dsimp only [V', fullNL_V'] at hc; cases ho : hFL.inOut id with
          | true => rw [ho] at hc; rcases hc with ⟨c0, hc0, rfl⟩; intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact (hfOutGood (.node id sl)).wf q.1 ⟨(G.U.wfCtx _ c0 hc0 q hq).1, hFL.outSplit id sl c0 ho hc0 q hq⟩
          | false => rw [ho] at hc; cases hl : hFL.inLam id with
            | true => rw [hl] at hc; exact lamValidAt_wf (G.U.wfCtx _) (fun t hwf hH => ((hFL.lamHighOk _).1 t hwf hH).1) hc
            | false => rw [hl] at hc; cases ha : hFL.inArg id with
              | false => rw [ha] at hc; exact G.U.wfCtx _ c hc
              | true => rw [ha] at hc; cases hd : hFL.relD (.node id sl) with | zero => rw [hd] at hc; exact hPv1_wf c hc | succ k => rw [hd] at hc; exact fun p hp => (hc.1 p hp).1
      swapClosed := fun ep => by
        cases ep with
        | root => exact G.U.swapClosed .root
        | sock k =>
          rcases k with _ | _ | _ | _ | k
          { exact lamValidAt_swapClosed _ _ _ }; { exact lamValidAt_swapClosed _ _ _ }; { exact hPv1_sw }; { exact disjTokSwapClosed_mapTokCtxFn_img (tokMapGood_outTokMap (intvMapGood_subIntvBetaMap B em.weight)) (G.U.wfCtx _) (G.U.swapClosed _) }; { exact G.U.swapClosed _ }
        | node id sl =>
          dsimp only [V', fullNL_V']; cases ho : hFL.inOut id with
          | true => exact disjTokSwapClosed_mapTokCtxFn_img (hfOutGood _) (fun c0 hc0 q hq => ⟨(G.U.wfCtx _ c0 hc0 q hq).1, hFL.outSplit id sl c0 ho hc0 q hq⟩) (G.U.swapClosed _)
          | false => cases hFL.inLam id with
            | true => exact lamValidAt_swapClosed _ _ _
            | false => cases hFL.inArg id with
              | false => exact G.U.swapClosed _
              | true => cases hd : hFL.relD (.node id sl) with
                | zero => exact hPv1_sw
                | succ k => simp only [Bool.false_eq_true, ↓reduceIte]; apply disjTokSwapClosed_split_pred (High := fun h => ∃ cl, h = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl) (hFL.argLowSw _)
                            intro a d t1 t2 b1 b2 hdj ⟨cl, heq, hcl⟩; rcases disjTokSwapClosed_shiftUpIter_img (k + 1) hPv1_sw a d t1 t2 b1 b2 hdj ⟨cl, hcl, heq⟩ with ⟨cl', hcl', heq'⟩; exact ⟨cl', heq', hcl'⟩
      wireLaw := contractSockets4Op_tokWireLaw _ V' (fun e he c => by
        rcases List.mem_cons.mp he with rfl | h1; · exact Iff.rfl
        · rcases List.mem_cons.mp h1 with rfl | h2; · exact hBridge13 c
          · exact hV'_wire_bw e h2 c)
      fanLaw := fun nd hnd ht c => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        cases ho : hFL.inOut nd.id with
        | true =>
          obtain ⟨hd1, hd2, hp1, hp2, hSp⟩ := hFL.outFan nd hnd0 hndNe.1 hndNe.2 ho ht; have hf1 : ∀ t, fOut (.node nd.id .p1) t = fOut (.node nd.id .p0) t := fun t => by unfold fOut fullOutMap outTokMap; rw [hd1]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp1 B em.weight) t.eff)
          have hf2 : ∀ t, fOut (.node nd.id .p2) t = fOut (.node nd.id .p0) t := fun t => by unfold fOut fullOutMap outTokMap; rw [hd2]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp2 B em.weight) t.eff)
          have hite : ∀ (b : Bool) c', V' (if b then .node nd.id .p2 else .node nd.id .p1) c' ↔ ∃ c0, G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) c0 ∧ c' = mapTokCtxFn (fOut (.node nd.id .p0)) c0 := fun b c' => by
            cases b <;> simp only [V', fullNL_V', ho, Bool.false_eq_true, ↓reduceIte, fOut, B, mapTokCtxFn_congr hf1, mapTokCtxFn_congr hf2]
          rw [show V' (.node nd.id .p0) c = (∃ c0, G.U.Valid (.node nd.id .p0) c0 ∧ c = mapTokCtxFn (fOut (.node nd.id .p0)) c0) by simp only [V', fullNL_V', ho, ↓reduceIte, fOut, B]]; simp only [eff', fullNL_eff', ho, ↓reduceIte, hite]; constructor
          · rintro ⟨c0, hc0, rfl⟩; obtain ⟨b, c0', hpop0, hvb0⟩ := (G.U.fanLaw nd hnd0 ht c0).mp hc0; exact ⟨b, mapTokCtxFn (fOut (.node nd.id .p0)) c0', popTokCtx_mapTokCtxFn (hfOutGood _) ⟨nd.fanIntv_wf, hSp⟩ (fun q hq => ⟨(G.U.wfCtx _ c0 hc0 q hq).1, hFL.outSplit nd.id .p0 c0 ho hc0 q hq⟩) hpop0, c0', hvb0, rfl⟩
          · rintro ⟨b, c', hpop, c0', hvb0, rfl⟩; have hsp' : ∀ q ∈ c0', q.1.fan.WF ∧ SplitIntvLevels (hFL.outD (.node nd.id .p0)) q.1.eff := fun q hq => by cases b; exact ⟨(G.U.wfCtx _ c0' hvb0 q hq).1, by have h := hFL.outSplit nd.id .p1 c0' ho hvb0 q hq; rwa [hd1] at h⟩; exact ⟨(G.U.wfCtx _ c0' hvb0 q hq).1, by have h := hFL.outSplit nd.id .p2 c0' ho hvb0 q hq; rwa [hd2] at h⟩
            obtain ⟨c0, rfl, hpop0⟩ := popTokCtx_mapTokCtxFn_back (t := ⟨nd.fanIntv, G.U.eff nd.id⟩) (hfOutGood (.node nd.id .p0)) ⟨nd.fanIntv_wf, hSp⟩ hsp' hpop; exact ⟨c0, (G.U.fanLaw nd hnd0 ht c0).mpr ⟨b, c0', hpop0, hvb0⟩, rfl⟩
        | false =>
          cases hl : hFL.inLam nd.id with
          | true =>
            obtain ⟨htLow, hH1, hH2, hF1, hF2⟩ := hFL.lamFan nd hnd0 hndNe.1 hndNe.2 hl ht
            have hite : ∀ (b : Bool) c', V' (if b then .node nd.id .p2 else .node nd.id .p1) c' ↔ lamValidAt (hFL.isLamHigh (.node nd.id .p0)) (hFL.lamHighMap (.node nd.id .p0)) (G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1)) c' := fun b c' => by
              cases b <;> simp only [V', fullNL_V', ho, hl, Bool.false_eq_true, ↓reduceIte, hH1, hH2, hF1, hF2]
            rw [show V' (.node nd.id .p0) c = lamValidAt (hFL.isLamHigh (.node nd.id .p0)) (hFL.lamHighMap (.node nd.id .p0)) (G.U.Valid (.node nd.id .p0)) c by simp only [V', fullNL_V', ho, hl, Bool.false_eq_true, ↓reduceIte]]; simp only [eff', fullNL_eff', ho, Bool.false_eq_true, ↓reduceIte, hite]; exact lamValidAt_fanGate (G.U.fanLaw nd hnd0 ht) G.U.wfCtx (hFL.lamHighOk _).1 htLow c
          | false =>
            cases ha : hFL.inArg nd.id with
            | false =>
              have hite : ∀ (b : Bool), V' (if b then .node nd.id .p2 else .node nd.id .p1) = G.U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) := fun b => by cases b <;> (funext x; simp only [V', fullNL_V', ho, hl, ha, Bool.false_eq_true, ↓reduceIte])
              rw [show V' (.node nd.id .p0) c = G.U.Valid (.node nd.id .p0) c by simp only [V', fullNL_V', ho, hl, ha, Bool.false_eq_true, ↓reduceIte]]; simp only [eff', fullNL_eff', ho, Bool.false_eq_true, ↓reduceIte, hite]; exact G.U.fanLaw nd hnd0 ht c
            | true =>
              obtain ⟨hd1, hd2, hdge1, hThi, hGate⟩ := hFL.argFan nd hnd0 hndNe.1 hndNe.2 ha ht; obtain ⟨k, hk⟩ : ∃ k, hFL.relD (.node nd.id .p0) = k + 1 := ⟨hFL.relD (.node nd.id .p0) - 1, by omega⟩; have hTwf : (⟨nd.fanIntv, G.U.eff nd.id⟩ : FanTok).WF := ⟨nd.fanIntv_wf, G.U.effWF nd hnd0 ht⟩; have hV0 : V' (.node nd.id .p0) c ↔ SplitTokWF c ∧ hFL.ArgLow (.node nd.id .p0) (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl := by simp [V', fullNL_V', ho, hl, ha, hk, Pv1, lamV, B]
              have hVbr : ∀ (b : Bool) c', V' (if b then .node nd.id .p2 else .node nd.id .p1) c' ↔ SplitTokWF c' ∧ hFL.ArgLow (if b then .node nd.id .p2 else .node nd.id .p1) (lowTokPart c') ∧ ∃ cl, highTokPart c' = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl := fun b c' => by cases b <;> simp [V', fullNL_V', ho, hl, ha, hd1, hd2, hk, Pv1, lamV, B]
              simp only [eff', fullNL_eff', ho, Bool.false_eq_true, ↓reduceIte]; rw [hV0]; constructor
              · rintro ⟨hsp, hval, cl, hhi, hcl⟩; obtain ⟨b, l', hpopL, hval'⟩ := (hGate (lowTokPart c)).mp hval; obtain ⟨c', hpopC, hsp', hhi', hlow'⟩ := popTokCtx_lift_from_lowPart hTwf hThi hsp hpopL; exact ⟨b, c', hpopC, (hVbr b c').mpr ⟨hsp', hlow' ▸ hval', cl, hhi'.trans hhi, hcl⟩⟩
              · rintro ⟨b, c', hpopC, hc'⟩; obtain ⟨hsp', hval', cl, hhi', hcl⟩ := (hVbr b c').mp hc'; have hpopS := popTokCtx_hiLeOne_split hTwf hThi hpopC; have hsp := hpopS.2 hsp'; obtain ⟨_, hhiEq, hpopL⟩ := hpopS.1 hsp; exact ⟨hsp, (hGate (lowTokPart c)).mpr ⟨b, lowTokPart c', hpopL, hval'⟩, cl, hhiEq.symm.trans hhi', hcl⟩
      appLaw := fun nd hnd ht => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        have hA0 := G.U.appLaw nd hnd0 ht; cases ho : hFL.inOut nd.id with
        | true =>
          obtain ⟨hd1, hd2, hp1, hp2⟩ := hFL.outApp nd hnd0 hndNe.1 hndNe.2 ho ht; have hf1 : ∀ t, fOut (.node nd.id .p1) t = fOut (.node nd.id .p0) t := fun t => by unfold fOut fullOutMap outTokMap; rw [hd1]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp1 B em.weight) t.eff)
          have hf2 : ∀ t, fOut (.node nd.id .p2) t = fOut (.node nd.id .p0) t := fun t => by unfold fOut fullOutMap outTokMap; rw [hd2]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp2 B em.weight) t.eff)
          exact ⟨fun c => by simp only [V', fullNL_V', ho, ↓reduceIte, fOut, B, mapTokCtxFn_congr hf1, hA0.1], fun c => by simp only [V', fullNL_V', ho, ↓reduceIte, fOut, B, mapTokCtxFn_congr hf2, hA0.2]⟩
        | false => cases hl : hFL.inLam nd.id with
          | true => obtain ⟨hH1, hH2, hF1, hF2⟩ := hFL.lamApp nd hnd0 hndNe.1 hndNe.2 hl ht; exact ⟨fun c => by simp only [V', fullNL_V', ho, hl, Bool.false_eq_true, ↓reduceIte, lamValidAt, hH1, hF1, hA0.1], fun c => by simp only [V', fullNL_V', ho, hl, Bool.false_eq_true, ↓reduceIte, lamValidAt, hH2, hF2, hA0.2]⟩
          | false => cases ha : hFL.inArg nd.id with | false => exact ⟨fun c => by simp only [V', fullNL_V', ho, hl, ha]; exact hA0.1 c, fun c => by simp only [V', fullNL_V', ho, hl, ha]; exact hA0.2 c⟩ | true => obtain ⟨hd1, hd2, ha1, ha2⟩ := hFL.argApp nd hnd0 hndNe.1 hndNe.2 ha ht; constructor <;> (intro c; simp only [V', fullNL_V', ho, hl, ha, hd1, hd2]; cases hFL.relD (.node nd.id .p0) <;> simp [ha1, ha2])
      lamLaw := fun nd hnd ht => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        obtain ⟨h20, LowN, hLowNB, hLowNSw, hLowNR, h10⟩ := G.U.lamLaw nd hnd0 ht; cases ho : hFL.inOut nd.id with
        | true =>
          obtain ⟨hd1, hd2, hp1, hp2⟩ := hFL.outLam nd hnd0 hndNe.1 hndNe.2 ho ht; let F0 := fullOutMap hFL.outD hFL.outPath B em.weight (.node nd.id .p0); have hF0G : IntvMapGood (SplitIntvLevels (hFL.outD (.node nd.id .p0))) F0 := intvMapGood_liftIntvMapIter _ _ B em.weight; have hf1 : ∀ t, fOut (.node nd.id .p1) t = outTokMap (liftIntvMap F0) t := fun t => by unfold fOut F0 fullOutMap outTokMap; rw [hd1]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp1 B em.weight) t.eff)
          have hf2 : ∀ t, fOut (.node nd.id .p2) t = outTokMap (liftIntvMap F0) t := fun t => by unfold fOut F0 fullOutMap outTokMap; rw [hd2]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp2 B em.weight) t.eff)
          refine ⟨fun c => ?_, LowN, hLowNB, hLowNSw, hLowNR, fun c => ?_⟩
          · simp only [V', fullNL_V', ho, ↓reduceIte, fOut, B, mapTokCtxFn_congr hf2]; constructor; { rintro ⟨c2, hc2, rfl⟩; obtain ⟨c0, hc0, rfl⟩ := (h20 c2).mp hc2; exact ⟨mapTokCtxFn (outTokMap F0) c0, ⟨c0, hc0, rfl⟩, mapTokCtxFn_outLift_shiftUp F0 c0⟩ }; { rintro ⟨_, ⟨c0, hc0, rfl⟩, rfl⟩; exact ⟨shiftUpTokCtx c0, (h20 _).mpr ⟨c0, hc0, rfl⟩, (mapTokCtxFn_outLift_shiftUp F0 c0).symm⟩ }
          · simp only [V', fullNL_V', ho, ↓reduceIte, fOut, B, mapTokCtxFn_congr hf1]; constructor
            · rintro ⟨c1, hc1, rfl⟩; obtain ⟨hsp1, hlow, c0, hhi, hc0⟩ := (h10 c1).mp hc1; have hlev1 : AllEffSplitLevels (hFL.outD (.node nd.id .p0) + 1) c1 := by have h := hFL.outSplit nd.id .p1 c1 ho hc1; rwa [hd1] at h
              obtain ⟨hspM, hloM, hhiM⟩ := mapTokCtxFn_outLift_parts hF0G hsp1 hlev1; exact ⟨hspM, hloM ▸ hlow, mapTokCtxFn (outTokMap F0) c0, by rw [hhiM, hhi, mapTokCtxFn_outLift_shiftUp], c0, hc0, rfl⟩
            · rintro ⟨hsp, hlow, _, hhi, c0, hc0, rfl⟩; have hHiEq : highTokPart c = mapTokCtxFn (outTokMap (liftIntvMap F0)) (shiftUpTokCtx c0) := by rw [hhi, mapTokCtxFn_outLift_shiftUp]
              obtain ⟨hsp0, hlo0, hhi0, hmap0⟩ := interleaveTokLowHigh_spec hsp (shiftUpTokCtx_allTokWF (G.U.wfCtx _ c0 hc0)) (shiftUpTokCtx_allTokGeOne c0) hHiEq; exact ⟨interleaveTokLowHigh c (shiftUpTokCtx c0), (h10 _).mpr ⟨hsp0, hlo0 ▸ hlow, c0, hhi0, hc0⟩, hmap0.symm⟩
        | false => cases hl : hFL.inLam nd.id with
          | true => obtain ⟨hLow1, hSh1, hSh2, hFsh1, hFsh2⟩ := hFL.lamLam nd hnd0 hndNe.1 hndNe.2 hl ht; have hLG := lamValidAt_lamGate (G.U.wfCtx _) hLowNB hLowNSw h20 h10 (hFL.lamHighOk _).1 hLow1 hSh1 hSh2 hFsh1 hFsh2; exact ⟨fun c => by simp only [V', fullNL_V', ho, hl, Bool.false_eq_true, ↓reduceIte]; exact hLG.1 c, LowN, hLowNB, hLowNSw, hLowNR, fun c => by simp only [V', fullNL_V', ho, hl, Bool.false_eq_true, ↓reduceIte]; exact hLG.2 c⟩
          | false => cases ha : hFL.inArg nd.id with
            | false => exact ⟨fun c => by simp only [V', fullNL_V', ho, hl, ha]; exact h20 c, LowN, hLowNB, hLowNSw, hLowNR, fun c => by simp only [V', fullNL_V', ho, hl, ha]; exact h10 c⟩
            | true =>
              obtain ⟨hd1, hd2, h0E, ha2, LowA, hLowAB, hLowASw, hLowAR, ha1⟩ := hFL.argLam nd hnd0 hndNe.1 hndNe.2 ha ht; have h2E : ∀ c, hFL.ArgLow (.node nd.id .p2) c ↔ c = [] := fun c => by rw [ha2 c]; exact ⟨(fun ⟨c0, hc0, heq⟩ => by rw [(h0E c0).mp hc0] at heq; exact heq), (fun h => ⟨[], (h0E []).mpr rfl, by rw [h]; rfl⟩)⟩
              have h1L : ∀ c, hFL.ArgLow (.node nd.id .p1) c ↔ LowA c := fun c => by
                rw [ha1 c]; constructor
                · rintro ⟨hsp, hlow, c0, hhi, hc0⟩; rw [(h0E c0).mp hc0] at hhi
                  have hA : AllTokHiLeOne c := fun p hp => by rcases (hsp p hp).2 with h1 | h2; exact h1; have hm : p ∈ highTokPart c := List.mem_filter.mpr ⟨hp, (isTokGeOneBool_iff p.1).mpr h2⟩; rw [hhi] at hm; cases hm
                  rwa [lowTokPart_of_allTokHiLeOne hA] at hlow
                · intro hlow; have hwh := hLowAB c hlow; exact ⟨fun p hp => ⟨hwh.2 p hp, Or.inl (hwh.1 p hp)⟩, by rw [lowTokPart_of_allTokHiLeOne hwh.1]; exact hlow, [], by rw [highTokPart_of_allTokHiLeOne hwh.2 hwh.1]; rfl, (h0E []).mpr rfl⟩
              have hV0_iff : ∀ c0, V' (.node nd.id .p0) c0 ↔ ∃ cl, c0 = shiftUpTokCtxIter (hFL.relD (.node nd.id .p0)) cl ∧ Pv1 cl := fun c0 => by
                simp only [V', fullNL_V', ho, hl, ha, Bool.false_eq_true, ↓reduceIte, Pv1, lamV, B]; cases h0d : hFL.relD (.node nd.id .p0) with
                | zero => exact ⟨fun h => ⟨c0, rfl, h⟩, fun ⟨cl, heq, hcl⟩ => heq ▸ hcl⟩
                | succ k =>
                  constructor
                  · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hl0 := (h0E _).mp hvl
                    have hGe : AllTokGeOne c0 := fun p hp => by rcases (hsp p hp).2 with h1 | h2; have hm : p ∈ lowTokPart c0 := List.mem_filter.mpr ⟨hp, (isTokHiLeOneBool_iff p.1).mpr h1⟩; rw [hl0] at hm; cases hm; exact h2
                    rw [highTokPart_of_allTokGeOne hGe] at hhi; exact ⟨cl, hhi, hcl⟩
                  · rintro ⟨cl, rfl, hcl⟩; have hwfS := shiftUpTokCtxIter_allTokWF (k + 1) (hPv1_wf cl hcl); have hgeS := shiftUpTokCtxIter_allTokGeOne k cl; exact ⟨fun p hp => ⟨hwfS p hp, Or.inr (hgeS p hp)⟩, (h0E _).mpr (lowTokPart_of_allTokGeOne hwfS hgeS), cl, highTokPart_of_allTokGeOne hgeS, hcl⟩
              refine ⟨fun c => ?_, LowA, hLowAB, hLowASw, hLowAR, fun c => ?_⟩
              · rw [show V' (.node nd.id .p2) c = (SplitTokWF c ∧ hFL.ArgLow (.node nd.id .p2) (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (hFL.relD (.node nd.id .p0) + 1) cl ∧ Pv1 cl) by simp only [V', fullNL_V', ho, hl, ha, Bool.false_eq_true, ↓reduceIte, hd2, Pv1, lamV, B]]; constructor
                · rintro ⟨hsp, hvl, cl, hhi, hcl⟩; have hl0 := (h2E _).mp hvl
                  have hGe : AllTokGeOne c := fun p hp => by rcases (hsp p hp).2 with h1 | h2; have hm : p ∈ lowTokPart c := List.mem_filter.mpr ⟨hp, (isTokHiLeOneBool_iff p.1).mpr h1⟩; rw [hl0] at hm; cases hm; exact h2
                  rw [highTokPart_of_allTokGeOne hGe] at hhi; exact ⟨shiftUpTokCtxIter (hFL.relD (.node nd.id .p0)) cl, (hV0_iff _).mpr ⟨cl, rfl, hcl⟩, hhi⟩
                · rintro ⟨c0, hc0, rfl⟩; obtain ⟨cl, rfl, hcl⟩ := (hV0_iff c0).mp hc0; have hwfS := shiftUpTokCtxIter_allTokWF (hFL.relD (.node nd.id .p0) + 1) (hPv1_wf cl hcl); have hgeS := shiftUpTokCtxIter_allTokGeOne (hFL.relD (.node nd.id .p0)) cl; exact ⟨fun p hp => ⟨hwfS p hp, Or.inr (hgeS p hp)⟩, (h2E _).mpr (lowTokPart_of_allTokGeOne hwfS hgeS), cl, highTokPart_of_allTokGeOne hgeS, hcl⟩
              · rw [show V' (.node nd.id .p1) c = (SplitTokWF c ∧ LowA (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (hFL.relD (.node nd.id .p0) + 1) cl ∧ Pv1 cl) by simp only [V', fullNL_V', ho, hl, ha, Bool.false_eq_true, ↓reduceIte, hd1, h1L, Pv1, lamV, B]]; exact ⟨fun ⟨hsp, hlow, cl, hhi, hcl⟩ => ⟨hsp, hlow, shiftUpTokCtxIter (hFL.relD (.node nd.id .p0)) cl, hhi, (hV0_iff _).mpr ⟨cl, rfl, hcl⟩⟩, fun ⟨hsp, hlow, c0, hhi, hc0⟩ => by obtain ⟨cl, rfl, hcl⟩ := (hV0_iff c0).mp hc0; exact ⟨hsp, hlow, cl, hhi, hcl⟩⟩
      realizable := fun nd hnd sl σ => by
        have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        cases ho : hFL.inOut nd.id with
        | true => obtain ⟨c0, hcon0, hval0⟩ := G.U.realizable nd hnd0 sl (pullTokOracle (fOut (.node nd.id sl)) σ); exact ⟨mapTokCtxFn (fOut (.node nd.id sl)) c0, (tokConsistentWith_mapTokCtxFn (hfOutGood _) σ (fun q hq => ⟨(G.U.wfCtx _ c0 hval0 q hq).1, hFL.outSplit nd.id sl c0 ho hval0 q hq⟩)).mp hcon0, by simp only [V', fullNL_V', ho, ↓reduceIte, fOut, B]; exact ⟨c0, hval0, rfl⟩⟩
        | false => cases hl : hFL.inLam nd.id with
          | true => simp only [V', fullNL_V', ho, hl, Bool.false_eq_true, ↓reduceIte]; exact lamValidAt_realizable (G.U.swapClosed _) (G.U.wfCtx _) (G.U.realizable nd hnd0 sl) (hFL.lamHighOk _).1 (hFL.lamHighOk _).2 (hFL.lamDisjPre _) σ
          | false => cases ha : hFL.inArg nd.id with
            | false => simp only [V', fullNL_V', ho, hl, ha, Bool.false_eq_true, ↓reduceIte]; exact G.U.realizable nd hnd0 sl σ
            | true =>
              simp only [V', fullNL_V', ho, hl, ha, Bool.false_eq_true, ↓reduceIte]; cases hd : hFL.relD (.node nd.id sl) with
              | zero => exact hPv1_real σ
              | succ k =>
                obtain ⟨cl_in, hconIn, hvalIn⟩ := hFL.argLowReal nd hnd0 hndNe.1 hndNe.2 ha sl σ; have hloIn := (hFL.argLowHi _ cl_in hvalIn).2 (by omega); have hwfIn := hFL.argLowWF _ cl_in hvalIn; obtain ⟨cl_out, hconOut, hvalOut⟩ := hPv1_real (shiftUpTokOracleIter (k + 1) σ); let ch := shiftUpTokCtxIter (k + 1) cl_out; have hgeCh := shiftUpTokCtxIter_allTokGeOne k cl_out; have hwfCh := shiftUpTokCtxIter_allTokWF (k + 1) (hPv1_wf cl_out hvalOut)
                refine ⟨cl_in ++ ch, tokConsistentWith_append_disjKeys (fun p hp q hq heq => tok_hiLeOne_not_geOne (hwfIn p hp) (hloIn p hp) (heq ▸ hgeCh q hq)) hconIn ((tokConsistentWith_shiftUpTokCtxIter (k + 1) σ cl_out).mp hconOut), fun p hp => by rcases List.mem_append.mp hp with h1 | h2; exact ⟨hwfIn p h1, Or.inl (hloIn p h1)⟩; exact ⟨hwfCh p h2, Or.inr (hgeCh p h2)⟩, by rw [lowTokPart_append, lowTokPart_of_allTokHiLeOne hloIn, lowTokPart_of_allTokGeOne hwfCh hgeCh, List.append_nil]; exact hvalIn,
                        cl_out, by rw [highTokPart_append, highTokPart_of_allTokHiLeOne hwfIn hloIn, highTokPart_of_allTokGeOne hgeCh, List.nil_append], hvalOut⟩
    }
  }, rfl, rfl, fun c hc => (hBridge13 c).mp hc, fun e he c hc => (hV'_wire_bw ⟨detachAux4 uid vid e.src, detachAux4 uid vid e.dst, e.weight⟩ (List.mem_map.mpr ⟨e, he, rfl⟩) c).mp hc⟩
private theorem out_stay_pull {net : OpNet} (G : FanTokNetCert net) (uid vid : Nat) (_hneUV : vid ≠ uid) {w : PosHomeo} (hFL : FullNonLinearLowDl0Beta net G uid vid w) {L : OpNode} (hLr : L ∈ removeOpNodes uid vid net.nodes) (hLt : L.tag = .posTag .lam) {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 c0_1 : TokCtx} {W : PosHomeo} (hOut1 : ep1 = .sock 3 ∨ epInPred hFL.inOut ep1 = true) (hG1 : G.U.Valid (outSimEp vid ep1) c0_1) (hMap1 : c1 = mapTokCtxFn (outTokFn hFL.outD hFL.outPath (nativeBetaBridge w) w ep1) c0_1)
    (hp : MidPathAvoid net G uid vid (nativeBetaBridge w) (fullNL_V' hFL) (fullNL_eff' hFL) false (.node L.id .p2) n ep1 c1 ep2 c2 W) : (ep2 = .sock 3 ∨ epInPred hFL.inOut ep2 = true) ∧ ∃ c0_2 Wp, PointwiseEq Wp W ∧ c2 = mapTokCtxFn (outTokFn hFL.outD hFL.outPath (nativeBetaBridge w) w ep2) c0_2 ∧ FanPathAvoid net G (.node L.id .p2) (outSimEp vid ep1) c0_1 (outSimEp vid ep2) c0_2 Wp := by
  let B := nativeBetaBridge w; let f3 := outTokFn hFL.outD hFL.outPath B w; have hL := (List.mem_filter.mp hLr).1; have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
  have hDetOut : ∀ ep, epInPred hFL.inOut ep = true → detachAux4 uid vid ep = ep := fun ep ho => by
    cases ep with | root | sock _ => cases ho | node id sl =>
      dsimp only [epInPred] at ho; have hneu : id ≠ uid := fun h => by rw [h, hFL.notOutU] at ho; cases ho
      have hnev : id ≠ vid := fun h => by rw [h, hFL.notOutV] at ho; cases ho
      unfold detachAux4; simp [hneu, hnev]
  have hDetOutInv : ∀ ep, (∀ k, ep ≠ .sock k) → (detachAux4 uid vid ep = .sock 3 ∨ epInPred hFL.inOut (detachAux4 uid vid ep) = true) → (ep = .node vid .p2 ∧ detachAux4 uid vid ep = .sock 3) ∨ (epInPred hFL.inOut ep = true ∧ detachAux4 uid vid ep = ep) := by
    intro ep hns ho; unfold detachAux4 at ho ⊢; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0] at ho; rcases ho with h | h <;> cases h
    · rw [if_neg h0] at ho ⊢; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1] at ho; rcases ho with h | h <;> cases h
      · rw [if_neg h1] at ho ⊢; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · rw [if_pos h2] at ho; rcases ho with h | h <;> cases h
        · rw [if_neg h2] at ho ⊢; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3]; exact Or.inl ⟨beq_iff_eq.mp h3, rfl⟩
          · rw [if_neg h3] at ho ⊢; rcases ho with h | h; exact False.elim (hns 3 h); exact Or.inr ⟨h, rfl⟩
  have hS3NeL : ∀ ep, ep ≠ .node L.id .p2 → (ep = .sock 3 ∨ epInPred hFL.inOut ep = true) → outSimEp vid ep ≠ .node L.id .p2 := by
    intro ep hne ho; rcases ho with rfl | ho'
    · intro h; injection h with hi _; exact hLne.2 hi.symm
    · cases ep with | root => exact fun h => by cases h | sock _ => cases ho' | node _ _ => exact hne
  revert c0_1 hOut1 hG1 hMap1; induction hp with
  | refl ep c => intro c0_1 hOut1 _ hMap1; exact ⟨hOut1, c0_1, PosHomeo.id, fun _ => rfl, hMap1, FanPathAvoid.refl _ _⟩
  | @step m a b e ca cb ce wStep Wrest hne hs _ ih =>
    intro c0_1 hOut1 hG1 hMap1; cases hs with
    | bridge1 _ _ => rcases hOut1 with h | h <;> cases h
    | bridge2 _ _ => rcases hOut1 with h | h <;> cases h
    | vApp1 ha _ _ _ _ => cases ha
    | swap _ _ hsw =>
      have hBack : ∃ c0_2, TokSwapEquiv c0_1 c0_2 ∧ cb = mapTokCtxFn (f3 a) c0_2 := by
        rcases hOut1 with rfl | ho
        · rw [hMap1] at hsw; exact tokSwapEquiv_mapTokCtxFn_back (tokMapGood_outTokMap (intvMapGood_subIntvBetaMap B w)).disj (G.U.wfCtx _ c0_1 hG1) hsw
        · cases haEp : a with | root => rw [haEp] at ho; cases ho | sock _ => rw [haEp] at ho; cases ho | node id sl => rw [haEp] at ho hG1 hMap1; dsimp only [epInPred] at ho; rw [hMap1] at hsw; exact tokSwapEquiv_mapTokCtxFn_back (tokMapGood_outTokMap_fullOutMap hFL.outD hFL.outPath B w (.node id sl)).disj (fun q hq => ⟨(G.U.wfCtx _ c0_1 hG1 q hq).1, hFL.outSplit id sl c0_1 ho hG1 q hq⟩) hsw
      obtain ⟨c0_2, hsw0, hMap2⟩ := hBack; have hEdge : FanStepEdge net G (outSimEp vid a) c0_1 (outSimEp vid a) c0_2 PosHomeo.id := FanStepEdge.swap (outSimEp vid a) hG1 hsw0; obtain ⟨hOutE, c0_e, W2, hW2, hMapE, hP2⟩ := ih hOut1 (fanStepEdge_valid_dst hEdge) hMap2; exact ⟨hOutE, c0_e, PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, hMapE, FanPathAvoid.step (hS3NeL a hne hOut1) hEdge hP2⟩
    | baseWire ew hew _ _ =>
      have he0 := (List.mem_filter.mp hew).1; have hns := G.freshWF.noSock ew he0; have hwp := hFL.wirePart ew hew; rcases hDetOutInv ew.src (fun k => (hns k).1) hOut1 with ⟨hsV2, hDetS⟩ | ⟨hoS, hDetS⟩
      · obtain ⟨_, _, _, _, hoD, hdD0, hpeq⟩ := hwp.1 hsV2; have hDetD := hDetOut ew.dst hoD; have hS3S : outSimEp vid (detachAux4 uid vid ew.src) = ew.src := by rw [hDetS, hsV2]; rfl
        have hS3D : outSimEp vid (detachAux4 uid vid ew.dst) = ew.dst := by rw [hDetD]; cases hdEp : ew.dst with | root => rfl | node _ _ => rfl | sock _ => rw [hdEp] at hoD; cases hoD
        have hG1' : G.U.Valid ew.src c0_1 := (by rwa [hS3S] at hG1); have hEdge : FanStepEdge net G (outSimEp vid (detachAux4 uid vid ew.src)) c0_1 (outSimEp vid (detachAux4 uid vid ew.dst)) (mapTokCtx ew.weight c0_1) ew.weight := by rw [hS3S, hS3D]; exact FanStepEdge.wire ew he0 c0_1 hG1'
        have hMap2 : mapTokCtx ew.weight ca = mapTokCtxFn (f3 (detachAux4 uid vid ew.dst)) (mapTokCtx ew.weight c0_1) := by
          rw [hDetS] at hMap1; rw [hMap1, hDetD]
          have hfe : f3 ew.dst = outTokMap (conjBetaMap ew.weight B w) := funext fun t => by
            cases hdEp : ew.dst with | root => rw [hdEp] at hoD; cases hoD | sock _ => rw [hdEp] at hoD; cases hoD | node _ _ => rw [hdEp] at hdD0 hpeq; dsimp only [f3, outTokFn, fullOutMap, outTokMap]; rw [hdD0]; exact congrArg (FanTok.mk t.fan) (conjBetaMap_congr_path hpeq B w t.eff).symm
          rw [hfe, mapTokCtxFn_outTokMap_conjBetaMap, mapTokCtx_bwd_fwd]; rfl
        have hOut2 : detachAux4 uid vid ew.dst = .sock 3 ∨ epInPred hFL.inOut (detachAux4 uid vid ew.dst) = true := Or.inr (by rw [hDetD]; exact hoD); obtain ⟨hOutE, c0_e, W2, hW2, hMapE, hP2⟩ := ih hOut2 (fanStepEdge_valid_dst hEdge) hMap2; exact ⟨hOutE, c0_e, PosHomeo.comp ew.weight W2, fun t => by change W2.fwd (ew.weight.fwd t) = Wrest.fwd (ew.weight.fwd t); rw [hW2 _], hMapE, FanPathAvoid.step (by rw [hS3S]; exact wire_src_ne_lam_p2 G hL hLt he0) hEdge hP2⟩
      · have hsNeV2 : ew.src ≠ .node vid .p2 := fun h => by rw [h] at hoS; dsimp only [epInPred] at hoS; rw [hFL.notOutV] at hoS; cases hoS
        have hoD : epInPred hFL.inOut ew.dst = true := (by change (fun ep => match ep with | .node id _ => hFL.inOut id | _ => false) ew.dst = true; rw [← hwp.2.2.2.2.1 hsNeV2]; exact hoS); have hDetD := hDetOut ew.dst hoD
        have hS3S : outSimEp vid (detachAux4 uid vid ew.src) = ew.src := by rw [hDetS]; cases hsEp : ew.src with | root => rfl | node _ _ => rfl | sock _ => rw [hsEp] at hoS; cases hoS
        have hS3D : outSimEp vid (detachAux4 uid vid ew.dst) = ew.dst := by rw [hDetD]; cases hdEp : ew.dst with | root => rfl | node _ _ => rfl | sock _ => rw [hdEp] at hoD; cases hoD
        have hG1' : G.U.Valid ew.src c0_1 := (by rwa [hS3S] at hG1); have hEdge : FanStepEdge net G (outSimEp vid (detachAux4 uid vid ew.src)) c0_1 (outSimEp vid (detachAux4 uid vid ew.dst)) (mapTokCtx ew.weight c0_1) ew.weight := by rw [hS3S, hS3D]; exact FanStepEdge.wire ew he0 c0_1 hG1'
        have hMap2 : mapTokCtx ew.weight ca = mapTokCtxFn (f3 (detachAux4 uid vid ew.dst)) (mapTokCtx ew.weight c0_1) := by
          rw [hDetS] at hMap1; rw [hMap1, hDetD]; have hcomm := hwp.2.2.2.2.2.2.2.2.2.1 hoS hoD c0_1 hG1'
          have hfS : f3 ew.src = outTokMap (fullOutMap hFL.outD hFL.outPath B w ew.src) := by cases hsEp : ew.src with | root => rw [hsEp] at hoS; cases hoS | sock _ => rw [hsEp] at hoS; cases hoS | node _ _ => rfl
          have hfD : f3 ew.dst = outTokMap (fullOutMap hFL.outD hFL.outPath B w ew.dst) := by cases hdEp : ew.dst with | root => rw [hdEp] at hoD; cases hoD | sock _ => rw [hdEp] at hoD; cases hoD | node _ _ => rfl
          change mapTokCtx ew.weight (mapTokCtxFn (f3 ew.src) c0_1) = mapTokCtxFn (f3 ew.dst) (mapTokCtx ew.weight c0_1); rw [hfS, hfD]
          have hgo : ∀ xs, (∀ q ∈ xs, mapIntv ew.weight (fullOutMap hFL.outD hFL.outPath B w ew.src q.1.eff) = fullOutMap hFL.outD hFL.outPath B w ew.dst (mapIntv ew.weight q.1.eff)) → mapTokCtx ew.weight (mapTokCtxFn (outTokMap (fullOutMap hFL.outD hFL.outPath B w ew.src)) xs) = mapTokCtxFn (outTokMap (fullOutMap hFL.outD hFL.outPath B w ew.dst)) (mapTokCtx ew.weight xs) := by
            intro xs; induction xs with | nil => intro _; rfl | cons q r ihc =>
              intro hc; rcases q with ⟨⟨f, ef⟩, bp⟩; have h1 := hc (⟨f, ef⟩, bp) (List.mem_cons_self ..); dsimp only at h1
              simp only [mapTokCtx, mapTokCtxFn, List.map, outTokMap, mapTok]; rw [h1]; exact congrArg _ (ihc (fun x hx => hc x (List.mem_cons_of_mem _ hx)))
          exact hgo c0_1 hcomm
        have hOut2 : detachAux4 uid vid ew.dst = .sock 3 ∨ epInPred hFL.inOut (detachAux4 uid vid ew.dst) = true := Or.inr (by rw [hDetD]; exact hoD); obtain ⟨hOutE, c0_e, W2, hW2, hMapE, hP2⟩ := ih hOut2 (fanStepEdge_valid_dst hEdge) hMap2; exact ⟨hOutE, c0_e, PosHomeo.comp ew.weight W2, fun t => by change W2.fwd (ew.weight.fwd t) = Wrest.fwd (ew.weight.fwd t); rw [hW2 _], hMapE, FanPathAvoid.step (by rw [hS3S]; exact wire_src_ne_lam_p2 G hL hLt he0) hEdge hP2⟩
    | app0 nd hnd ht _ _ =>
      have ho : hFL.inOut nd.id = true := by rcases hOut1 with h | h; cases h; exact h
      have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      obtain ⟨_, hd2, _, hp2⟩ := hFL.outApp nd hnd0 hndNe.1 hndNe.2 ho ht; have hf2 : ∀ t, f3 (.node nd.id .p0) t = f3 (.node nd.id .p2) t := fun t => by dsimp only [f3, outTokFn, fullOutMap, outTokMap]; rw [hd2]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path (homeoEq_symm hp2) B w) t.eff)
      have hEdge : FanStepEdge net G (.node nd.id .p0) c0_1 (.node nd.id .p2) c0_1 PosHomeo.id := FanStepEdge.app0 nd hnd0 ht c0_1 hG1; obtain ⟨hOutE, c0_e, W2, hW2, hMapE, hP2⟩ := ih (Or.inr ho) (fanStepEdge_valid_dst hEdge) (by rw [hMap1]; exact mapTokCtxFn_congr hf2 c0_1); exact ⟨hOutE, c0_e, PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, hMapE, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hEdge hP2⟩
    | app1 nd hnd ht _ _ =>
      have ho : hFL.inOut nd.id = true := by rcases hOut1 with h | h; cases h; exact h
      have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      obtain ⟨hd1, hd2, hp1, hp2⟩ := hFL.outApp nd hnd0 hndNe.1 hndNe.2 ho ht; have hf12 : ∀ t, f3 (.node nd.id .p1) t = f3 (.node nd.id .p2) t := fun t => by dsimp only [f3, outTokFn, fullOutMap, outTokMap]; rw [hd1, hd2]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path (fun x => (hp1 x).trans (hp2 x).symm) B w) t.eff)
      have hEdge : FanStepEdge net G (.node nd.id .p1) c0_1 (.node nd.id .p2) c0_1 PosHomeo.id := FanStepEdge.app1 nd hnd0 ht c0_1 hG1; obtain ⟨hOutE, c0_e, W2, hW2, hMapE, hP2⟩ := ih (Or.inr ho) (fanStepEdge_valid_dst hEdge) (by rw [hMap1]; exact mapTokCtxFn_congr hf12 c0_1); exact ⟨hOutE, c0_e, PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, hMapE, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hEdge hP2⟩
    | lamOut nd hnd ht _ _ =>
      have ho : hFL.inOut nd.id = true := by rcases hOut1 with h | h; cases h; exact h
      have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      obtain ⟨_, hd2, _, hp2⟩ := hFL.outLam nd hnd0 hndNe.1 hndNe.2 ho ht; obtain ⟨c0_0, hc0_0, rfl⟩ := ((G.U.lamLaw nd hnd0 ht).1 c0_1).mp hG1; have hf2 : ∀ t, f3 (.node nd.id .p2) t = outTokMap (liftIntvMap (fullOutMap hFL.outD hFL.outPath B w (.node nd.id .p0))) t := fun t => by dsimp only [f3, outTokFn, fullOutMap, outTokMap]; rw [hd2]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp2 B w) t.eff)
      rw [mapTokCtxFn_congr hf2, mapTokCtxFn_outLift_shiftUp] at hMap1; have hMap2 : cb = mapTokCtxFn (f3 (.node nd.id .p0)) c0_0 := shiftUpTokCtx_inj hMap1; have hEdge : FanStepEdge net G (.node nd.id .p2) (shiftUpTokCtx c0_0) (.node nd.id .p0) c0_0 genX := FanStepEdge.lamOut nd hnd0 ht c0_0 hc0_0; obtain ⟨hOutE, c0_e, W2, hW2, hMapE, hP2⟩ := ih (Or.inr ho) hc0_0 hMap2; exact ⟨hOutE, c0_e, PosHomeo.comp genX W2, fun t => by change W2.fwd (genX.fwd t) = Wrest.fwd (genX.fwd t); rw [hW2 _], hMapE, FanPathAvoid.step hne hEdge hP2⟩
    | dupPos nd hnd ht bp hpop _ =>
      have ho : hFL.inOut nd.id = true := by rcases hOut1 with h | h; cases bp <;> cases h; cases bp <;> exact h
      have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      obtain ⟨hd1, hd2, hp1, hp2, hSp⟩ := hFL.outFan nd hnd0 hndNe.1 hndNe.2 ho (Or.inl ht)
      have hfBr : ∀ t, f3 (if bp then .node nd.id .p2 else .node nd.id .p1) t = f3 (.node nd.id .p0) t := fun t => by
        cases bp; { simp only [Bool.false_eq_true, ↓reduceIte, f3, outTokFn, fullOutMap, outTokMap]; rw [hd1]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp1 B w) t.eff) }; { simp only [↓reduceIte, f3, outTokFn, fullOutMap, outTokMap]; rw [hd2]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp2 B w) t.eff) }
      have hG1' : G.U.Valid (if bp then .node nd.id .p2 else .node nd.id .p1) c0_1 := by cases bp <;> exact hG1
      have hSp1 : ∀ q ∈ c0_1, q.1.fan.WF ∧ SplitIntvLevels (hFL.outD (.node nd.id .p0)) q.1.eff := fun q hq => by
        cases bp; { exact ⟨(G.U.wfCtx _ c0_1 hG1' q hq).1, by have h := hFL.outSplit nd.id .p1 c0_1 ho hG1' q hq; rwa [hd1] at h⟩ }; { exact ⟨(G.U.wfCtx _ c0_1 hG1' q hq).1, by have h := hFL.outSplit nd.id .p2 c0_1 ho hG1' q hq; rwa [hd2] at h⟩ }
      rw [mapTokCtxFn_congr hfBr] at hMap1; rw [hMap1] at hpop; have hTokEq : (⟨nd.fanIntv, fullNL_eff' hFL nd.id⟩ : FanTok) = f3 (.node nd.id .p0) ⟨nd.fanIntv, G.U.eff nd.id⟩ := by simp only [fullNL_eff', ho, ↓reduceIte, f3, outTokFn, outTokMap]; rfl
      rw [hTokEq] at hpop; obtain ⟨c0_2, hMap2, hpop0⟩ := popTokCtx_mapTokCtxFn_back (tokMapGood_outTokMap_fullOutMap hFL.outD hFL.outPath B w (.node nd.id .p0)) ⟨nd.fanIntv_wf, hSp⟩ hSp1 hpop; have hEdge : FanStepEdge net G (if bp then .node nd.id .p2 else .node nd.id .p1) c0_1 (.node nd.id .p0) c0_2 PosHomeo.id := FanStepEdge.dupPos nd hnd0 ht bp hpop0 hG1'; obtain ⟨hOutE, c0_e, W2, hW2, hMapE, hP2⟩ := ih (Or.inr ho) (fanStepEdge_valid_dst hEdge) hMap2
      exact ⟨hOutE, c0_e, PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, hMapE, by cases bp <;> exact FanPathAvoid.step hne hEdge hP2⟩
    | dupNeg nd hnd ht bp hpop _ =>
      have ho : hFL.inOut nd.id = true := by rcases hOut1 with h | h; cases h; exact h
      have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      obtain ⟨hd1, hd2, hp1, hp2, hSp⟩ := hFL.outFan nd hnd0 hndNe.1 hndNe.2 ho (Or.inr ht)
      have hfBr : ∀ t, f3 (.node nd.id .p0) t = f3 (if bp then .node nd.id .p2 else .node nd.id .p1) t := fun t => by
        cases bp; { simp only [Bool.false_eq_true, ↓reduceIte, f3, outTokFn, fullOutMap, outTokMap]; rw [hd1]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path (homeoEq_symm hp1) B w) t.eff) }; { simp only [↓reduceIte, f3, outTokFn, fullOutMap, outTokMap]; rw [hd2]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path (homeoEq_symm hp2) B w) t.eff) }
      have hSp1 : ∀ q ∈ c0_1, q.1.fan.WF ∧ SplitIntvLevels (hFL.outD (.node nd.id .p0)) q.1.eff := fun q hq => ⟨(G.U.wfCtx _ c0_1 hG1 q hq).1, hFL.outSplit nd.id .p0 c0_1 ho hG1 q hq⟩; rw [hMap1] at hpop; have hTokEq : (⟨nd.fanIntv, fullNL_eff' hFL nd.id⟩ : FanTok) = f3 (.node nd.id .p0) ⟨nd.fanIntv, G.U.eff nd.id⟩ := by simp only [fullNL_eff', ho, ↓reduceIte, f3, outTokFn, outTokMap]; rfl
      rw [hTokEq] at hpop; obtain ⟨c0_2, hMap2, hpop0⟩ := popTokCtx_mapTokCtxFn_fwd (tokMapGood_outTokMap_fullOutMap hFL.outD hFL.outPath B w (.node nd.id .p0)) ⟨nd.fanIntv_wf, hSp⟩ hSp1 hpop; have hEdge : FanStepEdge net G (.node nd.id .p0) c0_1 (if bp then .node nd.id .p2 else .node nd.id .p1) c0_2 PosHomeo.id := FanStepEdge.dupNeg nd hnd0 ht bp hpop0 hG1; have hG2 : G.U.Valid (outSimEp vid (if bp then .node nd.id .p2 else .node nd.id .p1)) c0_2 := by cases bp <;> exact fanStepEdge_valid_dst hEdge
      have hOut2 : (if bp then PortEndpoint.node nd.id .p2 else .node nd.id .p1) = .sock 3 ∨ epInPred hFL.inOut (if bp then .node nd.id .p2 else .node nd.id .p1) = true := Or.inr (by cases bp <;> exact ho); obtain ⟨hOutE, c0_e, W2, hW2, hMapE, hP2⟩ := ih hOut2 hG2 (by rw [hMap2]; exact mapTokCtxFn_congr hfBr c0_2); exact ⟨hOutE, c0_e, PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, hMapE, by cases bp <;> exact FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hEdge hP2⟩
private theorem lam_stay_pull {net : OpNet} (G : FanTokNetCert net) (uid vid : Nat) {w : PosHomeo} (hFL : FullNonLinearLowDl0Beta net G uid vid w) (stop1 stopNet : PortEndpoint) (hStop : ∀ ep, ep ≠ stop1 → ep ≠ .sock 1 → epIsLam hFL.inLam ep = true → lamSimEp uid ep ≠ stopNet) (hStopWire : ∀ e ∈ removeMainOpWire uid vid net.wires, e.src ≠ stopNet) {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 cl1 ch1 : TokCtx} {W : PosHomeo} (hLam1 : epIsLam hFL.inLam ep1 = true) (hG1 : G.U.Valid (lamSimEp uid ep1) (cl1 ++ ch1))
    (hL1 : ∀ p ∈ cl1, hFL.isLamHigh (lamSimEp uid ep1) p.1 = false) (hH1 : ∀ p ∈ ch1, hFL.isLamHigh (lamSimEp uid ep1) p.1 = true) (hSw1 : TokSwapEquiv c1 (cl1 ++ mapTokCtxFn (hFL.lamHighMap (lamSimEp uid ep1)) ch1)) (hp : MidPathAvoid2 net G uid vid (nativeBetaBridge w) (fullNL_V' hFL) (fullNL_eff' hFL) false stop1 (.sock 1) n ep1 c1 ep2 c2 W) : epIsLam hFL.inLam ep2 = true ∧ ∃ cl2 ch2 Wp, PointwiseEq Wp W ∧ (∀ p ∈ cl2, hFL.isLamHigh (lamSimEp uid ep2) p.1 = false) ∧ (∀ p ∈ ch2, hFL.isLamHigh (lamSimEp uid ep2) p.1 = true) ∧
      TokSwapEquiv c2 (cl2 ++ mapTokCtxFn (hFL.lamHighMap (lamSimEp uid ep2)) ch2) ∧ FanPathAvoid net G stopNet (lamSimEp uid ep1) (cl1 ++ ch1) (lamSimEp uid ep2) (cl2 ++ ch2) Wp := by
  have hDetLamInv : ∀ ep, (∀ k, ep ≠ .sock k) → epIsLam hFL.inLam (detachAux4 uid vid ep) = true → (match ep with | .node id sl => hFL.inLam id || (id == uid && (sl == .p1 || sl == .p2)) | _ => false) = true ∧ lamSimEp uid (detachAux4 uid vid ep) = ep := by
    intro ep hns hl; unfold detachAux4 at hl ⊢; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0, beq_iff_eq.mp h0]; exact ⟨by dsimp only; rw [natBeq_refl uid]; simp only [Bool.true_and, Bool.or_true, show (PortSlot.p1 == PortSlot.p1) = true from rfl, Bool.true_or], rfl⟩
    · rw [if_neg h0] at hl ⊢; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1, beq_iff_eq.mp h1]; exact ⟨by dsimp only; rw [natBeq_refl uid]; simp only [Bool.true_and, Bool.or_true, show (PortSlot.p2 == PortSlot.p2) = true from rfl], rfl⟩
      · rw [if_neg h1] at hl ⊢; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · rw [if_pos h2] at hl; cases hl
        · rw [if_neg h2] at hl ⊢; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3] at hl; cases hl
          · rw [if_neg h3] at hl ⊢; cases ep with | root => cases hl | sock k => exact False.elim (hns k rfl) | node id sl => dsimp only [epIsLam] at hl; exact ⟨by dsimp only; rw [hl]; rfl, rfl⟩
  have hDetLamFwd : ∀ ep, (match ep with | .node id sl => hFL.inLam id || (id == uid && (sl == .p1 || sl == .p2)) | _ => false) = true → epIsLam hFL.inLam (detachAux4 uid vid ep) = true ∧ lamSimEp uid (detachAux4 uid vid ep) = ep := by
    intro ep hl; cases ep with | root | sock _ => cases hl | node id sl =>
      dsimp only at hl; rcases Bool.or_eq_true_iff.mp hl with hL | hU
      · have hneu : id ≠ uid := fun h => by rw [h, hFL.notLamU] at hL; cases hL
        have hnev : id ≠ vid := fun h => by rw [h, hFL.notLamV] at hL; cases hL
        rw [detachAux4_of_ne4 (fun h => by injection h with hi; exact hneu hi) (fun h => by injection h with hi; exact hneu hi) (fun h => by injection h with hi; exact hnev hi) (fun h => by injection h with hi; exact hnev hi)]; exact ⟨hL, rfl⟩
      · rcases Bool.and_eq_true_iff.mp hU with ⟨hidB, hslB⟩; have hid : id = uid := natBeq_eq hidB
        cases sl with | p0 => cases hslB | p1 => rw [hid, show detachAux4 uid vid (.node uid .p1) = .sock 0 by unfold detachAux4; rw [if_pos (beq_iff_eq.mpr rfl)]]; exact ⟨rfl, rfl⟩ | p2 => rw [hid, show detachAux4 uid vid (.node uid .p2) = .sock 1 by unfold detachAux4; rw [if_neg (by intro h; have h' := beq_iff_eq.mp h; cases h'), if_pos (beq_iff_eq.mpr rfl)]]; exact ⟨rfl, rfl⟩
  revert cl1 ch1 hLam1 hG1 hL1 hH1 hSw1; induction hp with
  | refl ep c => intro cl1 ch1 hLam1 _ hL1 hH1 hSw1; exact ⟨hLam1, cl1, ch1, PosHomeo.id, fun _ => rfl, hL1, hH1, hSw1, FanPathAvoid.refl _ _⟩
  | @step m a b e ca cb ce wStep Wrest hne1 hne2 hs hnb _ ih =>
    intro cl1 ch1 hLam1 hG1 hL1 hH1 hSw1; cases hs with
    | bridge1 _ _ => exact False.elim (hne2 rfl) | bridge2 _ _ => exact False.elim (hnb trivial) | vApp1 ha _ _ _ _ => cases ha | swap ep _ hsw => obtain ⟨hLamE, cl2, ch2, W2, hW2, hL2, hH2, hSw2, hP2⟩ := ih hLam1 hG1 hL1 hH1 (tokSwapEquiv_trans (tokSwapEquiv_symm hsw) hSw1); exact ⟨hLamE, cl2, ch2, W2, fun t => hW2 t, hL2, hH2, hSw2, hP2⟩
    | baseWire ew hew _ _ =>
      have he0 := (List.mem_filter.mp hew).1; have hns := G.freshWF.noSock ew he0; have hwp := hFL.wirePart ew hew; obtain ⟨hlS, hS_eq⟩ := hDetLamInv ew.src (fun k => (hns k).1) hLam1; have hlD := hwp.2.2.2.2.2.2.1 hlS; obtain ⟨hLamD, hD_eq⟩ := hDetLamFwd ew.dst hlD; obtain ⟨hIsH, hFm⟩ := hwp.2.2.2.2.2.2.2.2.1 hlS hlD; have hG1' : G.U.Valid ew.src (cl1 ++ ch1) := by rwa [hS_eq] at hG1
      have hwfAll := G.U.wfCtx _ _ hG1'; have hL1' : ∀ p ∈ cl1, hFL.isLamHigh ew.src p.1 = false := by rwa [hS_eq] at hL1
      have hH1' : ∀ p ∈ ch1, hFL.isLamHigh ew.src p.1 = true := (by rwa [hS_eq] at hH1); have hSw1' : TokSwapEquiv ca (cl1 ++ mapTokCtxFn (hFL.lamHighMap ew.src) ch1) := by rwa [hS_eq] at hSw1
      have hMapF : mapTokCtx ew.weight (mapTokCtxFn (hFL.lamHighMap ew.src) ch1) = mapTokCtxFn (hFL.lamHighMap ew.dst) (mapTokCtx ew.weight ch1) := by
        have hgo : ∀ xs, AllTokWF xs → (∀ p ∈ xs, hFL.isLamHigh ew.src p.1 = true) → mapTokCtx ew.weight (mapTokCtxFn (hFL.lamHighMap ew.src) xs) = mapTokCtxFn (hFL.lamHighMap ew.dst) (mapTokCtx ew.weight xs) := by
          intro xs; induction xs with | nil => intro _ _; rfl | cons q r ihc =>
            intro hwf hh; rcases q with ⟨t, bp⟩; simp only [mapTokCtx, mapTokCtxFn, List.map, hFm t (hwf (t, bp) (List.mem_cons_self ..)) (hh (t, bp) (List.mem_cons_self ..))]
            exact congrArg _ (ihc (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hh x (List.mem_cons_of_mem _ hx)))
        exact hgo ch1 (fun p hp => hwfAll p (List.mem_append_right _ hp)) hH1'
      have hSw2 : TokSwapEquiv (mapTokCtx ew.weight ca) (mapTokCtx ew.weight cl1 ++ mapTokCtxFn (hFL.lamHighMap (lamSimEp uid (detachAux4 uid vid ew.dst))) (mapTokCtx ew.weight ch1)) := by rw [hD_eq]; have hm := tokSwapEquiv_mapTokCtx ew.weight hSw1'; rw [mapTokCtx_append, hMapF] at hm; exact hm
      have hL2 : ∀ p ∈ mapTokCtx ew.weight cl1, hFL.isLamHigh (lamSimEp uid (detachAux4 uid vid ew.dst)) p.1 = false := fun p hp => by rw [hD_eq]; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rw [hIsH q.1 (hwfAll q (List.mem_append_left _ hq))]; exact hL1' q hq
      have hH2 : ∀ p ∈ mapTokCtx ew.weight ch1, hFL.isLamHigh (lamSimEp uid (detachAux4 uid vid ew.dst)) p.1 = true := fun p hp => by rw [hD_eq]; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; rw [hIsH q.1 (hwfAll q (List.mem_append_right _ hq))]; exact hH1' q hq
      have hEdge : FanStepEdge net G (lamSimEp uid (detachAux4 uid vid ew.src)) (cl1 ++ ch1) (lamSimEp uid (detachAux4 uid vid ew.dst)) (mapTokCtx ew.weight cl1 ++ mapTokCtx ew.weight ch1) ew.weight := by rw [hS_eq, hD_eq, ← mapTokCtx_append]; exact FanStepEdge.wire ew he0 _ hG1'
      obtain ⟨hLamE, cl2, ch2, W2, hW2, hLE, hHE, hSwE, hP2⟩ := ih hLamD (fanStepEdge_valid_dst hEdge) hL2 hH2 hSw2; exact ⟨hLamE, cl2, ch2, PosHomeo.comp ew.weight W2, fun t => by change W2.fwd (ew.weight.fwd t) = Wrest.fwd (ew.weight.fwd t); rw [hW2 _], hLE, hHE, hSwE, FanPathAvoid.step (by rw [hS_eq]; exact hStopWire ew hew) hEdge hP2⟩
    | app0 nd hnd ht c _ =>
      have hl : hFL.inLam nd.id = true := hLam1; have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := Bool.and_eq_true_iff.mp (List.mem_filter.mp hnd).2; exact ⟨(fun h => by rw [h] at hf; simp only [bne, natBeq_refl, Bool.not_true] at hf; cases hf.1), (fun h => by rw [h] at hf; simp only [bne, natBeq_refl, Bool.not_true] at hf; cases hf.2)⟩
      obtain ⟨_, hH2, _, hF2⟩ := hFL.lamApp nd hnd0 hndNe.1 hndNe.2 hl ht; have hEdge : FanStepEdge net G (.node nd.id .p0) (cl1 ++ ch1) (.node nd.id .p2) (cl1 ++ ch1) PosHomeo.id := FanStepEdge.app0 nd hnd0 ht _ hG1; obtain ⟨hLamE, cl2, ch2, W2, hW2, hLE, hHE, hSwE, hP2⟩ := ih hl (fanStepEdge_valid_dst hEdge) (by dsimp only [lamSimEp]; rw [hH2]; exact hL1) (by dsimp only [lamSimEp]; rw [hH2]; exact hH1) (by dsimp only [lamSimEp]; rw [hF2]; exact hSw1)
      exact ⟨hLamE, cl2, ch2, PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, hLE, hHE, hSwE, FanPathAvoid.step (hStop _ hne1 hne2 hl) hEdge hP2⟩
    | app1 nd hnd ht c _ =>
      have hl : hFL.inLam nd.id = true := hLam1; have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := Bool.and_eq_true_iff.mp (List.mem_filter.mp hnd).2; exact ⟨(fun h => by rw [h] at hf; simp only [bne, natBeq_refl, Bool.not_true] at hf; cases hf.1), (fun h => by rw [h] at hf; simp only [bne, natBeq_refl, Bool.not_true] at hf; cases hf.2)⟩
      obtain ⟨hH1e, hH2e, hF1e, hF2e⟩ := hFL.lamApp nd hnd0 hndNe.1 hndNe.2 hl ht; have hEdge : FanStepEdge net G (.node nd.id .p1) (cl1 ++ ch1) (.node nd.id .p2) (cl1 ++ ch1) PosHomeo.id := FanStepEdge.app1 nd hnd0 ht _ hG1; obtain ⟨hLamE, cl2, ch2, W2, hW2, hLE, hHE, hSwE, hP2⟩ := ih hl (fanStepEdge_valid_dst hEdge) (by dsimp only [lamSimEp]; rw [hH2e, ← hH1e]; exact hL1) (by dsimp only [lamSimEp]; rw [hH2e, ← hH1e]; exact hH1) (by dsimp only [lamSimEp]; rw [hF2e, ← hF1e]; exact hSw1)
      exact ⟨hLamE, cl2, ch2, PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, hLE, hHE, hSwE, FanPathAvoid.step (hStop _ hne1 hne2 hl) hEdge hP2⟩
    | lamOut nd hnd ht _ _ =>
      have hl : hFL.inLam nd.id = true := hLam1; have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := Bool.and_eq_true_iff.mp (List.mem_filter.mp hnd).2; exact ⟨(fun h => by rw [h] at hf; simp only [bne, natBeq_refl, Bool.not_true] at hf; cases hf.1), (fun h => by rw [h] at hf; simp only [bne, natBeq_refl, Bool.not_true] at hf; cases hf.2)⟩
      obtain ⟨_, _, hSh2, _, hFsh2⟩ := hFL.lamLam nd hnd0 hndNe.1 hndNe.2 hl ht; obtain ⟨c_orig, hS0, hApp⟩ := ((G.U.lamLaw nd hnd0 ht).1 _).mp hG1; obtain ⟨cl0, ch0, rfl, rfl, rfl⟩ := append_eq_shiftUpTokCtx hApp; have hwfOrig := G.U.wfCtx _ _ hS0; have hL0 : ∀ p ∈ cl0, hFL.isLamHigh (.node nd.id .p0) p.1 = false := fun p hp => by rw [← hSh2 p.1 (hwfOrig p (List.mem_append_left _ hp))]; exact hL1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hH0 : ∀ p ∈ ch0, hFL.isLamHigh (.node nd.id .p0) p.1 = true := fun p hp => by rw [← hSh2 p.1 (hwfOrig p (List.mem_append_right _ hp))]; exact hH1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hMapSh : mapTokCtxFn (hFL.lamHighMap (.node nd.id .p2)) (shiftUpTokCtx ch0) = shiftUpTokCtx (mapTokCtxFn (hFL.lamHighMap (.node nd.id .p0)) ch0) := by
        have hgo : ∀ xs, AllTokWF xs → (∀ p ∈ xs, hFL.isLamHigh (.node nd.id .p0) p.1 = true) → mapTokCtxFn (hFL.lamHighMap (.node nd.id .p2)) (shiftUpTokCtx xs) = shiftUpTokCtx (mapTokCtxFn (hFL.lamHighMap (.node nd.id .p0)) xs) := by
          intro xs; induction xs with | nil => intro _ _; rfl | cons q r ihc =>
            intro hwf hh; rcases q with ⟨t, bp⟩; simp only [shiftUpTokCtx, mapTokCtxFn, List.map, hFsh2 t (hwf (t, bp) (List.mem_cons_self ..)) (hh (t, bp) (List.mem_cons_self ..))]
            exact congrArg _ (ihc (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hh x (List.mem_cons_of_mem _ hx)))
        exact hgo ch0 (fun p hp => hwfOrig p (List.mem_append_right _ hp)) hH0
      dsimp only [lamSimEp] at hSw1; rw [hMapSh, ← shiftUpTokCtx_append] at hSw1; obtain ⟨c0', heq0, hcEq⟩ := tokSwapEquiv_shiftUpTokCtx_back (tokSwapEquiv_symm hSw1); have hSw2 : TokSwapEquiv cb (cl0 ++ mapTokCtxFn (hFL.lamHighMap (.node nd.id .p0)) ch0) := by rw [shiftUpTokCtx_inj hcEq]; exact tokSwapEquiv_symm heq0
      have hEdge : FanStepEdge net G (.node nd.id .p2) (shiftUpTokCtx cl0 ++ shiftUpTokCtx ch0) (.node nd.id .p0) (cl0 ++ ch0) genX := (by rw [← shiftUpTokCtx_append]; exact FanStepEdge.lamOut nd hnd0 ht (cl0 ++ ch0) hS0); obtain ⟨hLamE, cl2, ch2, W2, hW2, hLE, hHE, hSwE, hP2⟩ := ih hl hS0 hL0 hH0 hSw2; exact ⟨hLamE, cl2, ch2, PosHomeo.comp genX W2, fun t => by change W2.fwd (genX.fwd t) = Wrest.fwd (genX.fwd t); rw [hW2 _], hLE, hHE, hSwE, FanPathAvoid.step (hStop _ hne1 hne2 hl) hEdge hP2⟩
    | dupPos nd hnd ht bp hpop _ =>
      have hl : hFL.inLam nd.id = true := (by cases bp <;> exact hLam1); have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
      have hno : hFL.inOut nd.id = false := (by cases h : hFL.inOut nd.id; rfl; rw [hFL.disjOL nd.id h] at hl; cases hl); obtain ⟨htLow, hH1e, hH2e, hF1e, hF2e⟩ := hFL.lamFan nd hnd0 hndNe.1 hndNe.2 hl (Or.inl ht); have hEffEq : fullNL_eff' hFL nd.id = G.U.eff nd.id := by simp only [fullNL_eff', hno, Bool.false_eq_true, ↓reduceIte]
      rw [hEffEq] at hpop; have hL1' : ∀ p ∈ cl1, hFL.isLamHigh (.node nd.id .p0) p.1 = false := by cases bp; exact hH1e ▸ hL1; exact hH2e ▸ hL1
      have hH1' : ∀ p ∈ ch1, hFL.isLamHigh (.node nd.id .p0) p.1 = true := (by cases bp; exact hH1e ▸ hH1; exact hH2e ▸ hH1); have hSw1' : TokSwapEquiv ca (cl1 ++ mapTokCtxFn (hFL.lamHighMap (.node nd.id .p0)) ch1) := by cases bp; exact hF1e ▸ hSw1; exact hF2e ▸ hSw1
      have hSw2 : TokSwapEquiv cb (((⟨nd.fanIntv, G.U.eff nd.id⟩, bp) :: cl1) ++ mapTokCtxFn (hFL.lamHighMap (.node nd.id .p0)) ch1) := tokSwapEquiv_trans (tokSwapEquiv_of_popTokCtx hpop) (tokSwapEquiv_cons _ hSw1')
      have hL2 : ∀ p ∈ (⟨nd.fanIntv, G.U.eff nd.id⟩, bp) :: cl1, hFL.isLamHigh (.node nd.id .p0) p.1 = false := fun p hp => by rcases List.mem_cons.mp hp with rfl | hr; exact htLow; exact hL1' p hr
      have hG1' : G.U.Valid (if bp then .node nd.id .p2 else .node nd.id .p1) (cl1 ++ ch1) := (by cases bp <;> exact hG1); have hEdge : FanStepEdge net G (if bp then .node nd.id .p2 else .node nd.id .p1) (cl1 ++ ch1) (.node nd.id .p0) (((⟨nd.fanIntv, G.U.eff nd.id⟩, bp) :: cl1) ++ ch1) PosHomeo.id := FanStepEdge.dupPos nd hnd0 ht bp (PopTokCtx.here (cl1 ++ ch1)) hG1'; obtain ⟨hLamE, cl2, ch2, W2, hW2, hLE, hHE, hSwE, hP2⟩ := ih hl (fanStepEdge_valid_dst hEdge) hL2 hH1' hSw2
      exact ⟨hLamE, cl2, ch2, PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, hLE, hHE, hSwE, by cases bp <;> exact FanPathAvoid.step (hStop _ hne1 hne2 hl) hEdge hP2⟩
    | dupNeg nd hnd ht bp hpop _ =>
      dsimp only [lamSimEp] at hG1 hL1 hH1 hSw1; have hl : hFL.inLam nd.id = true := hLam1; have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := Bool.and_eq_true_iff.mp (List.mem_filter.mp hnd).2; exact ⟨(fun h => by rw [h] at hf; simp only [bne, natBeq_refl, Bool.not_true] at hf; cases hf.1), (fun h => by rw [h] at hf; simp only [bne, natBeq_refl, Bool.not_true] at hf; cases hf.2)⟩
      have hno : hFL.inOut nd.id = false := (by cases h : hFL.inOut nd.id; rfl; rw [hFL.disjOL nd.id h] at hl; cases hl); obtain ⟨htLow, hH1e, hH2e, hF1e, hF2e⟩ := hFL.lamFan nd hnd0 hndNe.1 hndNe.2 hl (Or.inr ht); have hEffEq : fullNL_eff' hFL nd.id = G.U.eff nd.id := by simp only [fullNL_eff', hno, Bool.false_eq_true, ↓reduceIte]
      rw [hEffEq] at hpop; have hwfCh : AllTokWF ch1 := fun p hp => G.U.wfCtx _ _ hG1 p (List.mem_append_right _ hp)
      have hnotF : ∀ q ∈ mapTokCtxFn (hFL.lamHighMap (.node nd.id .p0)) ch1, q.1 ≠ ⟨nd.fanIntv, G.U.eff nd.id⟩ := fun q hq heq' => by rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩; have hT := ((hFL.lamHighOk (.node nd.id .p0)).1 q0.1 (hwfCh q0 hq0) (hH1 q0 hq0)).2; dsimp only at heq'; rw [heq', htLow] at hT; cases hT
      obtain ⟨cl1', hpopCl, hSw2'⟩ := (tokSwapEquiv_append_pop_left hnotF hSw1).1 cb hpop; have hEdge : FanStepEdge net G (.node nd.id .p0) (cl1 ++ ch1) (if bp then .node nd.id .p2 else .node nd.id .p1) (cl1' ++ ch1) PosHomeo.id := FanStepEdge.dupNeg nd hnd0 ht bp (popTokCtx_append_left ch1 hpopCl) hG1; have hG2 : G.U.Valid (lamSimEp uid (if bp then .node nd.id .p2 else .node nd.id .p1)) (cl1' ++ ch1) := by cases bp <;> exact fanStepEdge_valid_dst hEdge
      have hL2 : ∀ p ∈ cl1', hFL.isLamHigh (lamSimEp uid (if bp then .node nd.id .p2 else .node nd.id .p1)) p.1 = false := fun p hp => by cases bp; (simp only [Bool.false_eq_true, ↓reduceIte, lamSimEp]; rw [hH1e]; exact hL1 p (popTokCtx_mem_subset hpopCl p hp)); (simp only [↓reduceIte, lamSimEp]; rw [hH2e]; exact hL1 p (popTokCtx_mem_subset hpopCl p hp))
      have hH2 : ∀ p ∈ ch1, hFL.isLamHigh (lamSimEp uid (if bp then .node nd.id .p2 else .node nd.id .p1)) p.1 = true := fun p hp => by cases bp; (simp only [Bool.false_eq_true, ↓reduceIte, lamSimEp]; rw [hH1e]; exact hH1 p hp); (simp only [↓reduceIte, lamSimEp]; rw [hH2e]; exact hH1 p hp)
      have hSw2 : TokSwapEquiv cb (cl1' ++ mapTokCtxFn (hFL.lamHighMap (lamSimEp uid (if bp then .node nd.id .p2 else .node nd.id .p1))) ch1) := (by cases bp; (simp only [Bool.false_eq_true, ↓reduceIte, lamSimEp]; rw [hF1e]; exact hSw2'); (simp only [↓reduceIte, lamSimEp]; rw [hF2e]; exact hSw2')); obtain ⟨hLamE, cl2, ch2, W2, hW2, hLE, hHE, hSwE, hP2⟩ := ih (by cases bp <;> exact hl) hG2 hL2 hH2 hSw2
      exact ⟨hLamE, cl2, ch2, PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, hLE, hHE, hSwE, by cases bp <;> exact FanPathAvoid.step (hStop _ hne1 hne2 hl) hEdge hP2⟩
private theorem midPath_in_lam_noB2 {net : OpNet} {G : FanTokNetCert net} {uid vid : Nat} {w : PosHomeo} (hFL : FullNonLinearLowDl0Beta net G uid vid w) {stopEp : PortEndpoint} {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} (hLam1 : epIsLam hFL.inLam ep1 = true) (hp : MidPathAvoid net G uid vid (nativeBetaBridge w) (fullNL_V' hFL) (fullNL_eff' hFL) false stopEp n ep1 c1 ep2 c2 W) : MidPathNoB2 net G uid vid (nativeBetaBridge w) (fullNL_V' hFL) (fullNL_eff' hFL) false stopEp n ep1 c1 ep2 c2 W := by
  have hArgW : ∀ e ∈ removeMainOpWire uid vid net.wires, (e.dst = .node vid .p1 → epInPred hFL.inArg e.src = true) ∧ e.src ≠ .node vid .p1 ∧ (e.dst ≠ .node vid .p1 → epInPred hFL.inArg e.src = epInPred hFL.inArg e.dst) := fun e he => let h := hFL.wirePart e he; ⟨fun hd => (h.2.2.1 hd).2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
  have hOut1 : epInPred hFL.inArg ep1 = false := by
    cases ep1 with | root | sock _ => rfl | node id _ => dsimp only [epIsLam, epInPred] at hLam1 ⊢; exact hFL.disjLA id hLam1
  have hNe2 : ep1 ≠ .sock 2 := fun h => by subst h; cases hLam1
  exact (midPath_outside_arg_noB2 hFL.inArg hFL.notArgU hFL.notArgV hArgW hOut1 hNe2 hp).2.2
private theorem lam_to_end_pull {net : OpNet} (C : GlobalNBH1NetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires) (huid : u.id = uid) (hvid : v.id = vid) (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) (hneUV : vid ≠ uid) (hFL : FullNonLinearLowDl0Beta net C.all9 uid vid em.weight) {L : OpNode} (hLr : L ∈ removeOpNodes uid vid net.nodes) (hLt : L.tag = .posTag .lam) (hLnotOut : hFL.inOut L.id = false)
    {cStart : TokCtx} (hvStart : C.all9.U.Valid (.node L.id .p1) cStart) {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 cl1 ch1 : TokCtx} {Wpre_act Wpre_pull Wtail : PosHomeo} (hLam1 : epIsLam hFL.inLam ep1 = true) (hL1 : ∀ p ∈ cl1, hFL.isLamHigh (lamSimEp uid ep1) p.1 = false) (hH1 : ∀ p ∈ ch1, hFL.isLamHigh (lamSimEp uid ep1) p.1 = true) (hSw1 : TokSwapEquiv c1 (cl1 ++ mapTokCtxFn (hFL.lamHighMap (lamSimEp uid ep1)) ch1)) (hPre : FanPathAvoid net C.all9 (.node L.id .p2) (.node L.id .p1) cStart (lamSimEp uid ep1) (cl1 ++ ch1) Wpre_pull)
    (hPreEq : ∀ t : PosRat, PosRat.one ≤ t → Wpre_act.fwd t = Wpre_pull.fwd t) (hPreR : RightmostLe Wpre_act Wpre_pull) (hp : MidPathAvoid net C.all9 uid vid (nativeBetaBridge em.weight) (fullNL_V' hFL) (fullNL_eff' hFL) false (.node L.id .p2) n ep1 c1 ep2 c2 Wtail) : (epIsLam hFL.inLam ep2 = true ∨ ep2 = .sock 3 ∨ epInPred hFL.inOut ep2 = true) ∧ ∃ c2_pull Wtot_pull, FanPathAvoid net C.all9 (.node L.id .p2) (.node L.id .p1) cStart (lamOutSimEp uid vid ep2) c2_pull Wtot_pull ∧
      (∀ t : PosRat, PosRat.one ≤ t → (PosHomeo.comp Wpre_act Wtail).fwd t = Wtot_pull.fwd t) ∧ RightmostLe (PosHomeo.comp Wpre_act Wtail) Wtot_pull ∧ (ep2 = .node L.id .p2 → ∃ cl2 ch2, c2_pull = cl2 ++ ch2 ∧ (∀ p ∈ cl2, hFL.isLamHigh (.node L.id .p2) p.1 = false) ∧ (∀ p ∈ ch2, hFL.isLamHigh (.node L.id .p2) p.1 = true) ∧ TokSwapEquiv c2 (cl2 ++ mapTokCtxFn (hFL.lamHighMap (.node L.id .p2)) ch2)) := by
  let G := C.all9; let B := nativeBetaBridge em.weight; have hL := (List.mem_filter.mp hLr).1; have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
  have hALaw := G.U.appLaw v hv hvt; rw [hvid] at hALaw; obtain ⟨hL2, _, _, _, _, _⟩ := G.U.lamLaw u hu hut; rw [huid] at hL2; have hmLaw : ∀ c, G.U.Valid (.node uid .p0) c ↔ G.U.Valid (.node vid .p0) (mapTokCtx em.weight c) := fun c => by have h := G.U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hStopL : ∀ ep, ep ≠ .node L.id .p2 → ep ≠ .sock 1 → epIsLam hFL.inLam ep = true → lamSimEp uid ep ≠ .node L.id .p2 := fun ep h1 h2 _ => by
    cases ep with | root => intro h; cases h | node _ _ => exact h1 | sock k => rcases k with _ | _ | k; (intro h; cases h); exact False.elim (h2 rfl); (intro h; cases h)
  have hStopW : ∀ e ∈ removeMainOpWire uid vid net.wires, e.src ≠ .node L.id .p2 := fun e he => wire_src_ne_lam_p2 G hL hLt (List.mem_filter.mp he).1; have hNoB2 := midPath_in_lam_noB2 hFL hLam1 hp; have hG1 : G.U.Valid (lamSimEp uid ep1) (cl1 ++ ch1) := fanPathAvoid_valid_dst hvStart hPre; rcases midPathNoB2_split_ep (.sock 1) hNoB2 with ⟨hpA, hneS1⟩ | ⟨_, _, cS1, Wta, Wtb, _, hWtEq, hpTa, hpTb⟩
  · obtain ⟨hLamE, cl2, ch2, Wp, hWpEq, hLE, hHE, hSwE, hPp⟩ := lam_stay_pull G uid vid hFL (.node L.id .p2) (.node L.id .p2) hStopL hStopW hLam1 hG1 hL1 hH1 hSw1 hpA
    have hSimEq : lamOutSimEp uid vid ep2 = lamSimEp uid ep2 := by
      cases ep2 with | root => rfl | node _ _ => rfl | sock k => rcases k with _ | _ | _ | _ | k; rfl; rfl; rfl; cases hLamE; rfl
    obtain ⟨Wtot, hWtot, hPtot⟩ := fanPathAvoid_trans hPre hPp; refine ⟨Or.inl hLamE, cl2 ++ ch2, Wtot, by rw [hSimEq]; exact hPtot, fun t ht => by rw [hWtot t]; change Wtail.fwd (Wpre_act.fwd t) = Wp.fwd (Wpre_pull.fwd t); rw [hPreEq t ht, hWpEq _], rightmostLe_congr (fun _ => rfl) (fun t => by rw [hWtot t]; change Wtail.fwd (Wpre_pull.fwd t) = Wp.fwd (Wpre_pull.fwd t); exact (hWpEq _).symm) (rightmostLe_comp_right Wtail hPreR), fun hep => by subst hep; exact ⟨cl2, ch2, rfl, hLE, hHE, hSwE⟩⟩
  · obtain ⟨_, clS, chS, Wtap, hWtapEq, hLS, _, hSwS, hPta⟩ := lam_stay_pull G uid vid hFL (.node L.id .p2) (.node L.id .p2) hStopL hStopW hLam1 hG1 hL1 hH1 hSw1 hpTa; obtain ⟨WpreS1, hWpreS1, hPreS1⟩ := fanPathAvoid_trans hPre hPta
    rcases midPathNoB2_from_sock1 hu hv huid hvid hut hvt hpTb with ⟨rfl, hWtbId, hswTb⟩ | ⟨_, cM1, Wtail', _, hWtbEq, hswM1, _, hpTail⟩
    · refine ⟨Or.inl rfl, clS ++ chS, WpreS1, hPreS1, fun t ht => by rw [hWpreS1 t]; change Wtail.fwd (Wpre_act.fwd t) = Wtap.fwd (Wpre_pull.fwd t); rw [hWtEq _]; change Wtb.fwd (Wta.fwd (Wpre_act.fwd t)) = Wtap.fwd (Wpre_pull.fwd t); rw [hWtbId _, hPreEq t ht, hWtapEq _]; rfl, rightmostLe_congr (fun t => by change Wta.fwd (Wpre_act.fwd t) = Wtail.fwd (Wpre_act.fwd t); rw [hWtEq _]; change Wta.fwd (Wpre_act.fwd t) = Wtb.fwd (Wta.fwd (Wpre_act.fwd t)); rw [hWtbId _]; rfl)
                (fun t => by rw [hWpreS1 t]; change Wta.fwd (Wpre_pull.fwd t) = Wtap.fwd (Wpre_pull.fwd t); exact (hWtapEq _).symm) (rightmostLe_comp_right Wta hPreR),
              fun h => by cases h⟩
    · have hGu2 : G.U.Valid (.node uid .p2) (clS ++ chS) := fanPathAvoid_valid_dst hvStart hPreS1; obtain ⟨c_u0, _, hApp⟩ := (hL2 _).mp hGu2; have hwfAll := G.U.wfCtx _ _ hGu2; have hGeAll : AllTokGeOne (clS ++ chS) := by rw [hApp]; exact shiftUpTokCtx_allTokGeOne c_u0
      have hclNil : clS = [] := by cases clS with | nil => rfl | cons q _ => exfalso; have hT := hFL.lamU2Spec.1 q.1 (hwfAll q (List.mem_append_left _ (List.mem_cons_self ..))) (hGeAll q (List.mem_append_left _ (List.mem_cons_self ..))); have hF := hLS q (List.mem_cons_self ..); dsimp only [lamSimEp] at hF; rw [hT] at hF; cases hF
      subst hclNil; rw [List.nil_append] at hPreS1 hGu2 hwfAll hGeAll hSwS
      have hEqU2 : ∀ xs, AllTokWF xs → AllTokGeOne xs → mapTokCtxFn (hFL.lamHighMap (.node uid .p2)) xs = mapTokCtxFn (lamTokBase B em.weight) xs := by
        intro xs; induction xs with | nil => intro _ _; rfl | cons q r ihx =>
          intro hwf hge; rcases q with ⟨t, bp⟩; simp only [mapTokCtxFn, List.map, hFL.lamU2Spec.2 t (hwf (t, bp) (List.mem_cons_self ..)) (hge (t, bp) (List.mem_cons_self ..))]
          exact congrArg _ (ihx (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hge x (List.mem_cons_of_mem _ hx)))
      have hSwM1 : TokSwapEquiv (mapTokCtxFn (lamTokBase B em.weight) chS) cM1 := (by rw [← hEqU2 chS hwfAll hGeAll]; exact tokSwapEquiv_trans (tokSwapEquiv_symm hSwS) hswM1); obtain ⟨chM, hswCh, hcM1Eq⟩ := tokSwapEquiv_mapTokCtxFn_back (tokMapGood_lamTokBase B em.weight).disj (fun p hp => ⟨hwfAll p hp, (hGeAll p hp).1⟩) hSwM1; have hGu2' : G.U.Valid (.node uid .p2) chM := (tokSwapEquiv_disjSwapClosed (G.U.swapClosed _) hswCh).mp hGu2; obtain ⟨c0_u, hc0_u, rfl⟩ := (hL2 chM).mp hGu2'
      have hMapB : ∀ c0 : TokCtx, mapTokCtx B (mapTokCtxFn (lamTokBase B em.weight) (shiftUpTokCtx c0)) = mapTokCtxFn (outTokMap (subIntvBetaMap B em.weight)) (mapTokCtx em.weight c0) := by intro c0; induction c0 with | nil => rfl | cons q r ihx => rcases q with ⟨t, bp⟩; simp only [shiftUpTokCtx, mapTokCtxFn, mapTokCtx, List.map, mapTok_B_lamTokBase_shiftUp]; exact congrArg _ ihx
      have hMapS3 : mapTokCtx B cM1 = mapTokCtxFn (outTokFn hFL.outD hFL.outPath B em.weight (.sock 3)) (mapTokCtx em.weight c0_u) := (by dsimp only [outTokFn]; rw [hcM1Eq, hMapB c0_u]); have hGv2 : G.U.Valid (.node vid .p2) (mapTokCtx em.weight c0_u) := (hALaw.2 _).mpr ((hmLaw c0_u).mp hc0_u)
      have hneU2L : PortEndpoint.node uid .p2 ≠ .node L.id .p2 := fun h => by injection h with hi _; exact hLne.1 hi.symm
      have hsLam : FanStepEdge net G (.node uid .p2) (shiftUpTokCtx c0_u) (.node uid .p0) c0_u genX := (by rw [← huid]; exact FanStepEdge.lamOut u hu hut c0_u (by rw [huid]; exact hc0_u)); have hsWire : FanStepEdge net G (.node uid .p0) c0_u (.node vid .p0) (mapTokCtx em.weight c0_u) em.weight := by rw [← hmsrc, ← hmdst]; exact FanStepEdge.wire em hem c0_u (hmsrc ▸ hc0_u)
      have hsApp : FanStepEdge net G (.node vid .p0) (mapTokCtx em.weight c0_u) (.node vid .p2) (mapTokCtx em.weight c0_u) PosHomeo.id := by rw [← hvid]; exact FanStepEdge.app0 v hv hvt _ (by rw [hvid]; exact (hmLaw c0_u).mp hc0_u)
      have hP_bridge : FanPathAvoid net G (.node L.id .p2) (.node uid .p2) chS (.node vid .p2) (mapTokCtx em.weight c0_u) (PosHomeo.comp PosHomeo.id (PosHomeo.comp genX (PosHomeo.comp em.weight (PosHomeo.comp PosHomeo.id PosHomeo.id)))) :=
        FanPathAvoid.step hneU2L (FanStepEdge.swap (.node uid .p2) hGu2 hswCh)
          (FanPathAvoid.step hneU2L hsLam (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hsWire (FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hsApp (FanPathAvoid.refl _ _))))
      have h2_u2 : PosRat.two ≤ WpreS1.fwd PosRat.one := C.nbH1.innerTwo L hL hLt u hu hut (by rw [huid]; exact hLne.1.symm) cStart chS WpreS1 hvStart (by rw [huid]; exact hPreS1)
      have hPullB := nb_bridge_pull_eq_rightmost em.weight (PosHomeo.comp Wpre_act Wta) WpreS1 h2_u2
        (fun t ht => by rw [hWpreS1 t]; change Wta.fwd (Wpre_act.fwd t) = Wtap.fwd (Wpre_pull.fwd t); rw [hPreEq t ht, hWtapEq _])
        (rightmostLe_congr (fun _ => rfl) (fun t => by rw [hWpreS1 t]; change Wta.fwd (Wpre_pull.fwd t) = Wtap.fwd (Wpre_pull.fwd t); exact (hWtapEq _).symm) (rightmostLe_comp_right Wta hPreR))
      obtain ⟨hOutE, c0_e, WtailP, hWtailEq, _, hPtail⟩ := out_stay_pull G uid vid hneUV hFL hLr hLt (Or.inl rfl) hGv2 hMapS3 (midPathNoB2_to_midPath hpTail)
      have hSimE : lamOutSimEp uid vid ep2 = outSimEp vid ep2 := by
        cases ep2 with | root => rfl | node _ _ => rfl | sock k => rcases k with _ | _ | _ | _ | k; (rcases hOutE with h | h <;> cases h); (rcases hOutE with h | h <;> cases h); (rcases hOutE with h | h <;> cases h); rfl; rfl
      obtain ⟨Wmid, hWmid, hPmid⟩ := fanPathAvoid_trans hPreS1 hP_bridge; obtain ⟨Wtot, hWtot, hPtot⟩ := fanPathAvoid_trans hPmid hPtail; have hWtotVal : ∀ t, Wtot.fwd t = WtailP.fwd (em.weight.fwd (genX.fwd (WpreS1.fwd t))) := fun t => by rw [hWtot t]; change WtailP.fwd (Wmid.fwd t) = _; rw [hWmid t]; rfl
      refine ⟨Or.inr hOutE, c0_e, Wtot, by rw [hSimE]; exact hPtot, fun t ht => by rw [hWtotVal t]; change Wtail.fwd (Wpre_act.fwd t) = WtailP.fwd (em.weight.fwd (genX.fwd (WpreS1.fwd t))); rw [hWtEq _]; change Wtb.fwd (Wta.fwd (Wpre_act.fwd t)) = _; rw [hWtbEq _, hWtailEq _]; exact congrArg Wtail'.fwd (hPullB.1 t ht),
              rightmostLe_congr (fun t => by change (PosHomeo.comp (PosHomeo.comp (PosHomeo.comp Wpre_act Wta) B) Wtail').fwd t = Wtail.fwd (Wpre_act.fwd t); rw [hWtEq _]; change Wtail'.fwd (B.fwd (Wta.fwd (Wpre_act.fwd t))) = Wtb.fwd (Wta.fwd (Wpre_act.fwd t)); rw [hWtbEq _]; rfl)
                (fun t => by rw [hWtotVal t, hWtailEq _]; rfl) (rightmostLe_comp_right Wtail' hPullB.2),
              fun hep => by exfalso; subst hep; rcases hOutE with h | h; cases h; dsimp only [epInPred] at h; rw [hLnotOut] at h; cases h⟩
private theorem ext_stay_or_cross_lam {net : OpNet} (G : FanTokNetCert net) (uid vid : Nat) {w : PosHomeo} (hFL : FullNonLinearLowDl0Beta net G uid vid w) {L : OpNode} (hLr : L ∈ removeOpNodes uid vid net.nodes) (hLt : L.tag = .posTag .lam) {n : Nat} {ep1 ep2 : PortEndpoint} {c1 c2 : TokCtx} {W : PosHomeo} (hExt1 : epIsExt hFL.inOut hFL.inLam hFL.inArg ep1 = true) (hG1 : G.U.Valid ep1 c1) (hp : MidPathAvoid net G uid vid (nativeBetaBridge w) (fullNL_V' hFL) (fullNL_eff' hFL) false (.node L.id .p2) n ep1 c1 ep2 c2 W) :
    (∃ Wp, PointwiseEq Wp W ∧ FanPathAvoid net G (.node L.id .p2) ep1 c1 ep2 c2 Wp) ∨ (∃ nT epM cM W1 Wt, PointwiseEq W (PosHomeo.comp W1 Wt) ∧ epIsLam hFL.inLam epM = true ∧ (∀ p ∈ cM, hFL.isLamHigh (lamSimEp uid epM) p.1 = false) ∧ FanPathAvoid net G (.node L.id .p2) ep1 c1 (lamSimEp uid epM) cM W1 ∧ MidPathAvoid net G uid vid (nativeBetaBridge w) (fullNL_V' hFL) (fullNL_eff' hFL) false (.node L.id .p2) nT epM cM ep2 c2 Wt) := by
  have hL := (List.mem_filter.mp hLr).1
  have hExtParse : ∀ ep, epIsExt hFL.inOut hFL.inLam hFL.inArg ep = true → epInPred hFL.inOut ep = false ∧ epInPred hFL.inLam ep = false ∧ epInPred hFL.inArg ep = false := fun ep he => by
    cases ep with | root => exact ⟨rfl, rfl, rfl⟩ | sock _ => cases he | node id _ =>
      dsimp only [epIsExt, epInPred] at he ⊢; simp only [Bool.and_eq_true, Bool.not_eq_true'] at he; exact ⟨he.1.1, he.1.2, he.2⟩
  have hDetExtInv : ∀ ep, (∀ k, ep ≠ .sock k) → epIsExt hFL.inOut hFL.inLam hFL.inArg (detachAux4 uid vid ep) = true → detachAux4 uid vid ep = ep ∧ ep ≠ .node uid .p1 ∧ ep ≠ .node uid .p2 ∧ ep ≠ .node vid .p1 ∧ ep ≠ .node vid .p2 := by
    intro ep hns he; unfold detachAux4 at he ⊢; rcases Decidable.em ((ep == .node uid .p1) = true) with h0 | h0; · rw [if_pos h0] at he; cases he
    · rw [if_neg h0] at he ⊢; rcases Decidable.em ((ep == .node uid .p2) = true) with h1 | h1; · rw [if_pos h1] at he; cases he
      · rw [if_neg h1] at he ⊢; rcases Decidable.em ((ep == .node vid .p1) = true) with h2 | h2; · rw [if_pos h2] at he; cases he
        · rw [if_neg h2] at he ⊢; rcases Decidable.em ((ep == .node vid .p2) = true) with h3 | h3; · rw [if_pos h3] at he; cases he
          · rw [if_neg h3] at he ⊢; exact ⟨rfl, fun h => h0 (beq_iff_eq.mpr h), fun h => h1 (beq_iff_eq.mpr h), fun h => h2 (beq_iff_eq.mpr h), fun h => h3 (beq_iff_eq.mpr h)⟩
  revert hExt1 hG1; induction hp with
  | refl ep c => intro _ _; exact Or.inl ⟨PosHomeo.id, fun _ => rfl, FanPathAvoid.refl ep c⟩
  | @step m a b e ca cb ce wStep Wrest hne hs hrest ih =>
    intro hExt1 hG1; obtain ⟨ho1, hl1, ha1⟩ := hExtParse a hExt1; cases hs with
    | bridge1 _ _ => cases hExt1 | bridge2 _ _ => cases hExt1 | vApp1 ha _ _ _ _ => cases ha
    | swap _ _ hsw =>
      have hEdge := FanStepEdge.swap a hG1 hsw; rcases ih hExt1 (fanStepEdge_valid_dst hEdge) with ⟨W2, hW2, hP2⟩ | ⟨nT, epM, cM, W1, Wt, hWt, hLamM, hLowM, hP1', hpT⟩
      { exact Or.inl ⟨PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, FanPathAvoid.step hne hEdge hP2⟩ }; { exact Or.inr ⟨nT, epM, cM, PosHomeo.comp PosHomeo.id W1, Wt, fun t => hWt t, hLamM, hLowM, FanPathAvoid.step hne hEdge hP1', hpT⟩ }
    | baseWire ew hew _ _ =>
      have he0 := (List.mem_filter.mp hew).1; have hns := G.freshWF.noSock ew he0; have hwp := hFL.wirePart ew hew; obtain ⟨hDetS, hnu1, hnu2, hnv1, hnv2⟩ := hDetExtInv ew.src (fun k => (hns k).1) hExt1; have hG1' : G.U.Valid ew.src ca := by rwa [hDetS] at hG1
      have ho1' : epInPred hFL.inOut ew.src = false := (by rwa [hDetS] at ho1); have hl1' : epInPred hFL.inLam ew.src = false := by rwa [hDetS] at hl1
      have ha1' : epInPred hFL.inArg ew.src = false := by rwa [hDetS] at ha1
      have hlS : (match ew.src with | .node id sl => hFL.inLam id || (id == uid && (sl == .p1 || sl == .p2)) | _ => false) = false := by
        cases hsp : ew.src with | root | sock _ => rfl | node id sl =>
          rw [hsp] at hl1' hnu1 hnu2; dsimp only [epInPred] at hl1'; dsimp only; rw [hl1', Bool.false_or]; cases hb : (id == uid) with | false => rfl | true =>
            have hid := natBeq_eq hb; subst hid; cases sl with | p0 => rfl | p1 => exact False.elim (hnu1 rfl) | p2 => exact False.elim (hnu2 rfl)
      have hoD : epInPred hFL.inOut ew.dst = false := (by change (fun ep => match ep with | .node id _ => hFL.inOut id | _ => false) ew.dst = false; rw [← hwp.2.2.2.2.1 hnv2]; exact ho1'); have hha1 : (fun ep => match ep with | .node id _ => hFL.inArg id | _ => false) ew.src = false := ha1'
      have haD : epInPred hFL.inArg ew.dst = false := by
        have hdv1 : ew.dst ≠ .node vid .p1 := fun h => by have := (hwp.2.2.1 h).2.2.2.2.1; rw [hha1] at this; cases this
        change (fun ep => match ep with | .node id _ => hFL.inArg id | _ => false) ew.dst = false; rw [← hwp.2.2.2.2.2.1 hdv1]; exact ha1'
      have hEdge := FanStepEdge.wire ew he0 ca hG1'; cases hlD : (match ew.dst with | .node id sl => hFL.inLam id || (id == uid && (sl == PortSlot.p1 || sl == PortSlot.p2)) | _ => false) with
      | true =>
        have hLowD := (hwp.2.2.2.2.2.2.2.1 hlS hlD).2.2 ca hG1'
        have hLamDet : epIsLam hFL.inLam (detachAux4 uid vid ew.dst) = true ∧ lamSimEp uid (detachAux4 uid vid ew.dst) = ew.dst := by
          cases hdp : ew.dst with | root | sock _ => rw [hdp] at hlD; cases hlD | node id sl =>
            rw [hdp] at hlD; dsimp only at hlD; rcases Bool.or_eq_true_iff.mp hlD with hLd | hUd
            · have hneu : id ≠ uid := fun h => by rw [h, hFL.notLamU] at hLd; cases hLd
              have hnev : id ≠ vid := fun h => by rw [h, hFL.notLamV] at hLd; cases hLd
              rw [detachAux4_of_ne4 (fun h => by injection h with hi; exact hneu hi) (fun h => by injection h with hi; exact hneu hi) (fun h => by injection h with hi; exact hnev hi) (fun h => by injection h with hi; exact hnev hi)]; exact ⟨hLd, rfl⟩
            · rcases Bool.and_eq_true_iff.mp hUd with ⟨hidB, hslB⟩; have hid : id = uid := natBeq_eq hidB
              cases sl with | p0 => cases hslB | p1 => rw [hid, show detachAux4 uid vid (.node uid .p1) = .sock 0 by unfold detachAux4; rw [if_pos (beq_iff_eq.mpr rfl)]]; exact ⟨rfl, rfl⟩ | p2 => rw [hid, show detachAux4 uid vid (.node uid .p2) = .sock 1 by unfold detachAux4; rw [if_neg (by intro h; have h' := beq_iff_eq.mp h; cases h'), if_pos (beq_iff_eq.mpr rfl)]]; exact ⟨rfl, rfl⟩
        exact Or.inr ⟨m, detachAux4 uid vid ew.dst, mapTokCtx ew.weight ca, PosHomeo.comp ew.weight PosHomeo.id, Wrest, fun _ => rfl, hLamDet.1, by rw [hLamDet.2]; exact hLowD, by rw [hDetS, hLamDet.2]; exact FanPathAvoid.step (wire_src_ne_lam_p2 G hL hLt he0) hEdge (FanPathAvoid.refl _ _), hrest⟩
      | false =>
        have hdv1 : ew.dst ≠ .node vid .p1 := fun h => by have := (hwp.2.2.1 h).2.2.2.2.1; rw [hha1] at this; cases this
        have hDetD : detachAux4 uid vid ew.dst = ew.dst := by
          cases hdp : ew.dst with | root => unfold detachAux4; rfl | sock k => exact False.elim ((hns k).2 hdp) | node id sl =>
            rw [hdp] at hlD hdv1; have hdv2 : PortEndpoint.node id sl ≠ .node vid .p2 := fun h => hwp.2.1 (hdp.trans h)
            have hdu1 : PortEndpoint.node id sl ≠ .node uid .p1 := fun h => by injection h with hi hs; subst hi; subst hs; dsimp only at hlD; rw [hFL.notLamU, natBeq_refl] at hlD; cases hlD
            have hdu2 : PortEndpoint.node id sl ≠ .node uid .p2 := fun h => by injection h with hi hs; subst hi; subst hs; dsimp only at hlD; rw [hFL.notLamU, natBeq_refl] at hlD; cases hlD
            exact detachAux4_of_ne4 hdu1 hdu2 hdv1 hdv2
        have hExtD : epIsExt hFL.inOut hFL.inLam hFL.inArg (detachAux4 uid vid ew.dst) = true := by
          rw [hDetD]; cases hdp : ew.dst with | root => rfl | sock k => exact False.elim ((hns k).2 hdp) | node id sl =>
            rw [hdp] at hoD hlD haD; dsimp only [epInPred, epIsExt] at hoD hlD haD ⊢; have hnl : hFL.inLam id = false := by cases h : hFL.inLam id; rfl; rw [h] at hlD; cases hlD
            rw [hoD, hnl, haD]; rfl
        rcases ih hExtD (by rw [hDetD]; exact fanStepEdge_valid_dst hEdge) with ⟨W2, hW2, hP2⟩ | ⟨nT, epM, cM, W1, Wt, hWt, hLamM, hLowM, hP1', hpT⟩
        { exact Or.inl ⟨PosHomeo.comp ew.weight W2, fun t => by change W2.fwd (ew.weight.fwd t) = Wrest.fwd (ew.weight.fwd t); rw [hW2 _], by rw [hDetS]; rw [hDetD] at hP2; exact FanPathAvoid.step (wire_src_ne_lam_p2 G hL hLt he0) hEdge hP2⟩ }; { exact Or.inr ⟨nT, epM, cM, PosHomeo.comp ew.weight W1, Wt, fun t => by change Wrest.fwd (ew.weight.fwd t) = Wt.fwd (W1.fwd (ew.weight.fwd t)); exact hWt (ew.weight.fwd t), hLamM, hLowM, by rw [hDetS]; rw [hDetD] at hP1'; exact FanPathAvoid.step (wire_src_ne_lam_p2 G hL hLt he0) hEdge hP1', hpT⟩ }
    | app0 nd hnd ht _ _ =>
      have hEdge := FanStepEdge.app0 nd (List.mem_filter.mp hnd).1 ht ca hG1; rcases ih hExt1 (fanStepEdge_valid_dst hEdge) with ⟨W2, hW2, hP2⟩ | ⟨nT, epM, cM, W1, Wt, hWt, hLamM, hLowM, hP1', hpT⟩
      { exact Or.inl ⟨PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hEdge hP2⟩ }; { exact Or.inr ⟨nT, epM, cM, PosHomeo.comp PosHomeo.id W1, Wt, fun t => hWt t, hLamM, hLowM, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hEdge hP1', hpT⟩ }
    | app1 nd hnd ht _ _ =>
      have hEdge := FanStepEdge.app1 nd (List.mem_filter.mp hnd).1 ht ca hG1; rcases ih hExt1 (fanStepEdge_valid_dst hEdge) with ⟨W2, hW2, hP2⟩ | ⟨nT, epM, cM, W1, Wt, hWt, hLamM, hLowM, hP1', hpT⟩
      { exact Or.inl ⟨PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hEdge hP2⟩ }; { exact Or.inr ⟨nT, epM, cM, PosHomeo.comp PosHomeo.id W1, Wt, fun t => hWt t, hLamM, hLowM, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hEdge hP1', hpT⟩ }
    | lamOut nd hnd ht _ _ =>
      have hnd0 := (List.mem_filter.mp hnd).1; obtain ⟨c0, hc0, hsh⟩ := ((G.U.lamLaw nd hnd0 ht).1 _).mp hG1; have hcEq := shiftUpTokCtx_inj hsh; have hEdge := FanStepEdge.lamOut nd hnd0 ht cb (hcEq ▸ hc0); rcases ih hExt1 (hcEq ▸ hc0) with ⟨W2, hW2, hP2⟩ | ⟨nT, epM, cM, W1, Wt, hWt, hLamM, hLowM, hP1', hpT⟩
      { exact Or.inl ⟨PosHomeo.comp genX W2, fun t => by change W2.fwd (genX.fwd t) = Wrest.fwd (genX.fwd t); rw [hW2 _], FanPathAvoid.step hne hEdge hP2⟩ }; { exact Or.inr ⟨nT, epM, cM, PosHomeo.comp genX W1, Wt, fun t => by change Wrest.fwd (genX.fwd t) = Wt.fwd (W1.fwd (genX.fwd t)); exact hWt (genX.fwd t), hLamM, hLowM, FanPathAvoid.step hne hEdge hP1', hpT⟩ }
    | dupPos nd hnd ht bp hpop _ =>
      have hnd0 := (List.mem_filter.mp hnd).1; have hExt0 : (!hFL.inOut nd.id && !hFL.inLam nd.id && !hFL.inArg nd.id) = true := by cases bp <;> exact hExt1
      have hno : hFL.inOut nd.id = false := (by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hExt0; exact hExt0.1.1); rw [show fullNL_eff' hFL nd.id = G.U.eff nd.id by simp only [fullNL_eff', hno, Bool.false_eq_true, ↓reduceIte]] at hpop; have hEdge := FanStepEdge.dupPos nd hnd0 ht bp hpop hG1; rcases ih hExt0 (fanStepEdge_valid_dst hEdge) with ⟨W2, hW2, hP2⟩ | ⟨nT, epM, cM, W1, Wt, hWt, hLamM, hLowM, hP1', hpT⟩
      { exact Or.inl ⟨PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, FanPathAvoid.step hne hEdge hP2⟩ }; { exact Or.inr ⟨nT, epM, cM, PosHomeo.comp PosHomeo.id W1, Wt, fun t => hWt t, hLamM, hLowM, FanPathAvoid.step hne hEdge hP1', hpT⟩ }
    | dupNeg nd hnd ht bp hpop _ =>
      have hnd0 := (List.mem_filter.mp hnd).1; have hno : hFL.inOut nd.id = false := ho1; rw [show fullNL_eff' hFL nd.id = G.U.eff nd.id by simp only [fullNL_eff', hno, Bool.false_eq_true, ↓reduceIte]] at hpop; have hEdge := FanStepEdge.dupNeg nd hnd0 ht bp hpop hG1; have hExt2 : epIsExt hFL.inOut hFL.inLam hFL.inArg (if bp then .node nd.id .p2 else .node nd.id .p1) = true := by cases bp <;> exact hExt1
      rcases ih hExt2 (fanStepEdge_valid_dst hEdge) with ⟨W2, hW2, hP2⟩ | ⟨nT, epM, cM, W1, Wt, hWt, hLamM, hLowM, hP1', hpT⟩
      { exact Or.inl ⟨PosHomeo.comp PosHomeo.id W2, fun t => hW2 t, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hEdge hP2⟩ }; { exact Or.inr ⟨nT, epM, cM, PosHomeo.comp PosHomeo.id W1, Wt, fun t => hWt t, hLamM, hLowM, FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) hEdge hP1', hpT⟩ }
private theorem beta_nb_nonLinearLowDl0 {net : OpNet} (C : GlobalNBH1NetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v) (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) (hFL : FullNonLinearLowDl0Beta net C.all9 uid vid em.weight) : GlobalNBH1NetInv (stepOpNet nbBridgeOf net uid vid).1 := by
  let G := C.all9; obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu; obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv; obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm; have huid : u.id = uid := beq_iff_eq.mp hbu; have hvid : v.id = vid := beq_iff_eq.mp hbv; have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hneUV : vid ≠ uid := fun h => by subst h; rw [hfu] at hfv; injection hfv with huv; subst huv; rw [hut] at hvt; cases hvt
  have hALaw := G.U.appLaw v hv hvt; rw [hvid] at hALaw; let B := nativeBetaBridge em.weight; have hSh := beta_common_shell nbBridgeOf G uid vid u v em hfu hfv hfm hut hvt; rw [hSh.eq]; obtain ⟨G', hG'V, hG'E, hB13, hBaseV⟩ := beta_nb_nonLinearLowDl0_cert G uid vid u v em hfu hfv hfm hut hvt hFL
  have hAllL : ∀ L ∈ removeOpNodes uid vid net.nodes, L.tag = .posTag .lam → ∀ ep c1 c2 W, G'.U.Valid (.node L.id .p1) c1 → FanPathAvoid (betaPostNet nbBridgeOf net uid vid em.weight) G' (.node L.id .p2) (.node L.id .p1) c1 ep c2 W → PosRat.one ≤ W.fwd PosRat.one ∧ (∀ u' ∈ removeOpNodes uid vid net.nodes, u'.tag = .posTag .lam → u'.id ≠ L.id → ep = .node u'.id .p2 → PosRat.two ≤ W.fwd PosRat.one) ∧ (ep = .node L.id .p2 → H1Ok W ∧ TokSwapEquiv c2 (highTokPart c1)) := by
    intro L hLr hLt ep c1 c2 W hv1 hp; have hL := (List.mem_filter.mp hLr).1; have hLne : L.id ≠ uid ∧ L.id ≠ vid := by have hf := (List.mem_filter.mp hLr).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    obtain ⟨n, W', hWeq, hMp⟩ := fanPathAvoid_to_midPathAvoid false G' rfl hG'V hG'E (fun _ h => h) hB13 hBaseV hLr hLt hp; rw [hG'V] at hv1; cases hLo : hFL.inOut L.id with
    | true =>
      obtain ⟨c0_1, hG1, hMap1⟩ : ∃ c0_1, G.U.Valid (.node L.id .p1) c0_1 ∧ c1 = mapTokCtxFn (outTokMap (fullOutMap hFL.outD hFL.outPath B em.weight (.node L.id .p1))) c0_1 := by dsimp only [fullNL_V'] at hv1; rw [if_pos hLo] at hv1; exact hv1
      obtain ⟨_, c0_2, Wp, hWpEq, hMap2, hPp⟩ := out_stay_pull G uid vid hneUV hFL hLr hLt (ep1 := .node L.id .p1) (Or.inr hLo) hG1 hMap1 hMp; have hEqW : PointwiseEq Wp W := fun t => (hWpEq t).trans (hWeq t); refine ⟨by rw [← hEqW PosRat.one]; exact C.nbH1.geOne L hL hLt c0_1 _ c0_2 Wp hG1 hPp, fun u' hu' hu't hune hep => by subst hep; rw [← hEqW PosRat.one]; exact C.nbH1.innerTwo L hL hLt u' (List.mem_filter.mp hu').1 hu't hune c0_1 c0_2 Wp hG1 hPp, fun hep => ?_⟩
      subst hep; obtain ⟨hokP, hswP⟩ := C.nbH1.lamLoop L hL hLt c0_1 c0_2 Wp hG1 hPp; obtain ⟨hd1, hd2, hp1, hp2⟩ := hFL.outLam L hL hLne.1 hLne.2 hLo hLt; let F0 := fullOutMap hFL.outD hFL.outPath B em.weight (.node L.id .p0); have hf1 : ∀ t, outTokMap (fullOutMap hFL.outD hFL.outPath B em.weight (.node L.id .p1)) t = outTokMap (liftIntvMap F0) t := fun t => by unfold F0 fullOutMap outTokMap; rw [hd1]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp1 B em.weight) t.eff)
      have hf2 : ∀ t, outTokMap (fullOutMap hFL.outD hFL.outPath B em.weight (.node L.id .p2)) t = outTokMap (liftIntvMap F0) t := fun t => by unfold F0 fullOutMap outTokMap; rw [hd2]; exact congrArg (FanTok.mk t.fan) (liftIntvMapIter_congr _ (conjBetaMap_congr_path hp2 B em.weight) t.eff)
      have hF0G : IntvMapGood (SplitIntvLevels (hFL.outD (.node L.id .p0))) F0 := intvMapGood_liftIntvMapIter _ _ B em.weight; obtain ⟨_, _, _, _, _, hL10⟩ := G.U.lamLaw L hL hLt; have hsp1 := (hL10 c0_1).mp hG1 |>.1; have hlev1 : AllEffSplitLevels (hFL.outD (.node L.id .p0) + 1) c0_1 := by have h := hFL.outSplit L.id .p1 c0_1 hLo hG1; rwa [hd1] at h
      have hhi1 : highTokPart c1 = mapTokCtxFn (outTokMap (liftIntvMap F0)) (highTokPart c0_1) := by rw [hMap1, mapTokCtxFn_congr hf1, (mapTokCtxFn_outLift_parts hF0G hsp1 hlev1).2.2]
      have hG2 := fanPathAvoid_valid_dst hG1 hPp; have hP2 : ∀ q ∈ c0_2, q.1.fan.WF ∧ SplitIntvLevels (hFL.outD (.node L.id .p0) + 1) q.1.eff := fun q hq => ⟨(G.U.wfCtx _ c0_2 hG2 q hq).1, by have h := hFL.outSplit L.id .p2 c0_2 hLo hG2 q hq; rwa [hd2] at h⟩; have hswLift := tokSwapEquiv_mapTokCtxFn_dir (fun a b ha hb hdj => (tokMapGood_outTokMap (intvMapGood_liftIntvMap hF0G)).disj a b ha hb |>.mpr hdj) hP2 hswP; dsimp only [outTokFn] at hMap2; rw [hMap2, mapTokCtxFn_congr hf2, hhi1]; exact ⟨h1Ok_of_pointwiseEq hEqW hokP, hswLift⟩
    | false =>
      cases hLl : hFL.inLam L.id with
      | true =>
        obtain ⟨cl1, ch1, hG1, hL1, hH1, hSw1⟩ : lamValidAt (hFL.isLamHigh (.node L.id .p1)) (hFL.lamHighMap (.node L.id .p1)) (G.U.Valid (.node L.id .p1)) c1 := by dsimp only [fullNL_V'] at hv1; rw [if_neg (by rw [hLo]; decide), if_pos hLl] at hv1; exact hv1
        obtain ⟨_, c2_pull, Wtot, hPtot, hEqTot, hRTot, hLoopL⟩ := lam_to_end_pull C uid vid u v em hu hv hem huid hvid hmsrc hmdst hut hvt hneUV hFL hLr hLt hLo hG1
          (Wpre_act := PosHomeo.id) (Wpre_pull := PosHomeo.id) (by dsimp only [epIsLam]; exact hLl) hL1 hH1 hSw1 (FanPathAvoid.refl _ _) (fun _ _ => rfl) (rightmostLe_refl _) hMp
        have hEqTot' : ∀ t : PosRat, PosRat.one ≤ t → W'.fwd t = Wtot.fwd t := hEqTot; have hEqW : ∀ t : PosRat, PosRat.one ≤ t → W.fwd t = Wtot.fwd t := fun t ht => (hWeq t).symm.trans (hEqTot' t ht); refine ⟨by rw [hEqW PosRat.one (PosRat.le_refl _)]; exact C.nbH1.geOne L hL hLt (cl1 ++ ch1) _ c2_pull Wtot hG1 hPtot, fun u' hu' hu't hune hep => by subst hep; rw [hEqW PosRat.one (PosRat.le_refl _)]; exact C.nbH1.innerTwo L hL hLt u' (List.mem_filter.mp hu').1 hu't hune (cl1 ++ ch1) c2_pull Wtot hG1 hPtot, fun hep => ?_⟩
        subst hep; obtain ⟨cl2, ch2, rfl, hL2, hH2, hSw2⟩ := hLoopL rfl; obtain ⟨hokP, hswP⟩ := C.nbH1.lamLoop L hL hLt (cl1 ++ ch1) (cl2 ++ ch2) Wtot hG1 hPtot; have hokW : H1Ok W := h1Ok_of_pointwiseEq hWeq ⟨fun t ht => by rw [hEqTot' t ht, hokP.1 t ht], rightmostLe_trans (rightmostLe_congr (fun _ => rfl) (fun _ => rfl) hRTot) hokP.2⟩; obtain ⟨hLow1, hSh1, hSh2, hFsh1, hFsh2⟩ := hFL.lamLam L hL hLne.1 hLne.2 hLl hLt; let E1 := lamElemMap (hFL.isLamHigh (.node L.id .p1)) (hFL.lamHighMap (.node L.id .p1))
        have hG2 := fanPathAvoid_valid_dst hG1 hPtot; have hwf2 := G.U.wfCtx _ _ hG2; obtain ⟨c0_2, _, hsh2⟩ := ((G.U.lamLaw L hL hLt).1 _).mp hG2; have hGe2 : AllTokGeOne (cl2 ++ ch2) := by rw [hsh2]; exact shiftUpTokCtx_allTokGeOne c0_2
        have hEqE2 : cl2 ++ mapTokCtxFn (hFL.lamHighMap (.node L.id .p2)) ch2 = mapTokCtxFn E1 (cl2 ++ ch2) := by
          rw [mapTokCtxFn_append]; congr 1
          · have hgo : ∀ xs, AllTokWF xs → AllTokGeOne xs → (∀ p ∈ xs, hFL.isLamHigh (.node L.id .p2) p.1 = false) → xs = mapTokCtxFn E1 xs := by
              intro xs; induction xs with | nil => intro _ _ _; rfl | cons q r ihx =>
                intro hwf hge hl; rcases q with ⟨t, bp⟩; have h1 := hwf (t, bp) (List.mem_cons_self ..); have h2 := hge (t, bp) (List.mem_cons_self ..); dsimp only at h1 h2
                have htu := shiftUpTok_unshiftTok h1 h2; have huwf : (unshiftTok t).WF := ⟨unshiftIntv_wf h1.1 h2.1, unshiftIntv_wf h1.2 h2.2⟩; have hisF : hFL.isLamHigh (.node L.id .p1) t = false := by rw [← htu, hSh1 _ huwf, ← hSh2 _ huwf, htu]; exact hl (t, bp) (List.mem_cons_self ..)
                simp only [mapTokCtxFn, List.map, E1, lamElemMap, hisF, Bool.false_eq_true, ↓reduceIte]; exact congrArg _ (ihx (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hge x (List.mem_cons_of_mem _ hx)) (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
            exact hgo cl2 (fun p hp => hwf2 p (List.mem_append_left _ hp)) (fun p hp => hGe2 p (List.mem_append_left _ hp)) hL2
          · have hgo : ∀ xs, AllTokWF xs → AllTokGeOne xs → (∀ p ∈ xs, hFL.isLamHigh (.node L.id .p2) p.1 = true) → mapTokCtxFn (hFL.lamHighMap (.node L.id .p2)) xs = mapTokCtxFn E1 xs := by
              intro xs; induction xs with | nil => intro _ _ _; rfl | cons q r ihx =>
                intro hwf hge hh; rcases q with ⟨t, bp⟩; have h1 := hwf (t, bp) (List.mem_cons_self ..); have h2 := hge (t, bp) (List.mem_cons_self ..); dsimp only at h1 h2
                have htu := shiftUpTok_unshiftTok h1 h2; have huwf : (unshiftTok t).WF := ⟨unshiftIntv_wf h1.1 h2.1, unshiftIntv_wf h1.2 h2.2⟩; have h0T : hFL.isLamHigh (.node L.id .p0) (unshiftTok t) = true := by rw [← hSh2 _ huwf, htu]; exact hh (t, bp) (List.mem_cons_self ..)
                have h1T : hFL.isLamHigh (.node L.id .p1) t = true := (by rw [← htu, hSh1 _ huwf]; exact h0T); have hF12 : hFL.lamHighMap (.node L.id .p2) t = hFL.lamHighMap (.node L.id .p1) t := by rw [← htu, hFsh2 _ huwf h0T, hFsh1 _ huwf h0T]
                simp only [mapTokCtxFn, List.map, E1, lamElemMap, h1T, ↓reduceIte, hF12]; exact congrArg _ (ihx (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) (fun x hx => hge x (List.mem_cons_of_mem _ hx)) (fun x hx => hh x (List.mem_cons_of_mem _ hx)))
            exact hgo ch2 (fun p hp => hwf2 p (List.mem_append_right _ hp)) (fun p hp => hGe2 p (List.mem_append_right _ hp)) hH2
        have hEqHi1 : highTokPart (cl1 ++ mapTokCtxFn (hFL.lamHighMap (.node L.id .p1)) ch1) = mapTokCtxFn E1 (highTokPart (cl1 ++ ch1)) := by
          obtain ⟨_, _, _, _, _, hL10⟩ := G.U.lamLaw L hL hLt; have hsp1 := (hL10 _).mp hG1 |>.1
          have hGeCh1 : AllTokGeOne ch1 := fun p hp => by rcases (hsp1 p (List.mem_append_right _ hp)).2 with h1 | h2; exfalso; have hF := hLow1 p.1 (hsp1 p (List.mem_append_right _ hp)).1 h1; rw [hH1 p hp] at hF; cases hF; exact h2
          have hGeFCh1 : AllTokGeOne (mapTokCtxFn (hFL.lamHighMap (.node L.id .p1)) ch1) := fun p hp => by
            rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; have h1 := (hsp1 q (List.mem_append_right _ hq)).1; have h2 := hGeCh1 q hq
            have htu := shiftUpTok_unshiftTok h1 h2; have huwf : (unshiftTok q.1).WF := ⟨unshiftIntv_wf h1.1 h2.1, unshiftIntv_wf h1.2 h2.2⟩; have h0T : hFL.isLamHigh (.node L.id .p0) (unshiftTok q.1) = true := by rw [← hSh1 _ huwf, htu]; exact hH1 q hq
            dsimp only; rw [← htu, hFsh1 _ huwf h0T]; exact shiftUpTok_geOne _
          rw [highTokPart_append, highTokPart_append, highTokPart_of_allTokGeOne hGeFCh1, highTokPart_of_allTokGeOne hGeCh1, mapTokCtxFn_append]; congr 1
          · have hgo : ∀ xs, (∀ p ∈ xs, hFL.isLamHigh (.node L.id .p1) p.1 = false) → xs = mapTokCtxFn E1 xs := by
              intro xs; induction xs with | nil => intro _; rfl | cons q r ihx => intro hl; rcases q with ⟨t, bp⟩; simp only [mapTokCtxFn, List.map, E1, lamElemMap, hl (t, bp) (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]; exact congrArg _ (ihx (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
            exact hgo (highTokPart cl1) (fun p hp => hL1 p (List.mem_filter.mp hp).1)
          · have hgo : ∀ xs, (∀ p ∈ xs, hFL.isLamHigh (.node L.id .p1) p.1 = true) → mapTokCtxFn (hFL.lamHighMap (.node L.id .p1)) xs = mapTokCtxFn E1 xs := by
              intro xs; induction xs with | nil => intro _; rfl | cons q r ihx => intro hh; rcases q with ⟨t, bp⟩; simp only [mapTokCtxFn, List.map, E1, lamElemMap, hh (t, bp) (List.mem_cons_self ..), ↓reduceIte]; exact congrArg _ (ihx (fun x hx => hh x (List.mem_cons_of_mem _ hx)))
            exact hgo ch1 hH1
        have hswMap := tokSwapEquiv_mapTokCtxFn_dir (hFL.lamDisjMap (.node L.id .p1)) hwf2 hswP; exact ⟨hokW, tokSwapEquiv_trans hSw2 (by rw [hEqE2]; exact tokSwapEquiv_trans hswMap (by rw [← hEqHi1]; exact tokSwapEquiv_symm (tokSwapEquiv_highTokPart hSw1)))⟩
      | false =>
        cases hLa : hFL.inArg L.id with
        | false =>
          have hExt1 : epIsExt hFL.inOut hFL.inLam hFL.inArg (.node L.id .p1) = true := (by simp [epIsExt, hLo, hLl, hLa]); have hG1 : G.U.Valid (.node L.id .p1) c1 := by dsimp only [fullNL_V'] at hv1; rw [if_neg (by rw [hLo]; decide), if_neg (by rw [hLl]; decide), if_neg (by rw [hLa]; decide)] at hv1; exact hv1
          rcases ext_stay_or_cross_lam G uid vid hFL hLr hLt hExt1 hG1 hMp with ⟨Wp, hWpEq, hPp⟩ | ⟨nT, epM, cM, W1, Wt, hWt, hLamM, hLowM, hP1, hpT⟩
          · have hEqW : PointwiseEq Wp W := fun t => (hWpEq t).trans (hWeq t); refine ⟨by rw [← hEqW PosRat.one]; exact C.nbH1.geOne L hL hLt c1 _ c2 Wp hG1 hPp, fun u' hu' hu't hune hep => by subst hep; rw [← hEqW PosRat.one]; exact C.nbH1.innerTwo L hL hLt u' (List.mem_filter.mp hu').1 hu't hune c1 c2 Wp hG1 hPp, fun hep => by subst hep; obtain ⟨hokP, hswP⟩ := C.nbH1.lamLoop L hL hLt c1 c2 Wp hG1 hPp; exact ⟨h1Ok_of_pointwiseEq hEqW hokP, hswP⟩⟩
          · obtain ⟨hEndReg, c2_pull, Wtot, hPtot, hEqTot, _, _⟩ := lam_to_end_pull C uid vid u v em hu hv hem huid hvid hmsrc hmdst hut hvt hneUV hFL hLr hLt hLo hG1
              (cl1 := cM) (ch1 := []) (Wpre_act := W1) (Wpre_pull := W1) hLamM hLowM (fun _ h => nomatch h) (by dsimp only [mapTokCtxFn, List.map]; rw [List.append_nil]; exact TokSwapEquiv.refl cM) (by rw [List.append_nil]; exact hP1) (fun _ _ => rfl) (rightmostLe_refl _) hpT
            have hEqW1 : W.fwd PosRat.one = Wtot.fwd PosRat.one := by rw [← hWeq PosRat.one, hWt PosRat.one]; exact hEqTot PosRat.one (PosRat.le_refl _)
            refine ⟨by rw [hEqW1]; exact C.nbH1.geOne L hL hLt c1 _ c2_pull Wtot hG1 hPtot, fun u' hu' hu't hune hep => by subst hep; rw [hEqW1]; exact C.nbH1.innerTwo L hL hLt u' (List.mem_filter.mp hu').1 hu't hune c1 c2_pull Wtot hG1 hPtot, fun hep => by exfalso; subst hep; rcases hEndReg with h | h | h; dsimp only [epIsLam] at h; rw [hLl] at h; cases h; cases h; dsimp only [epInPred] at h; rw [hLo] at h; cases h⟩
        | true =>
          obtain ⟨hd1, hd2, hL0E, hLa2, _, _, _, _, _⟩ := hFL.argLam L hL hLne.1 hLne.2 hLa hLt; let Pv1 (c : TokCtx) : Prop := lamValidAt (hFL.isLamHigh (.node uid .p1)) (hFL.lamHighMap (.node uid .p1)) (G.U.Valid (.node uid .p1)) (mapTokCtx B.inv c); have hPv1_wf : ∀ c, Pv1 c → AllTokWF c := fun c hc => by have h1 := mapTokCtx_allTokWF B (lamValidAt_wf (G.U.wfCtx _) (fun t hwf hH => ((hFL.lamHighOk _).1 t hwf hH).1) hc); rwa [mapTokCtx_fwd_bwd] at h1
          have hv1A : SplitTokWF c1 ∧ hFL.ArgLow (.node L.id .p1) (lowTokPart c1) ∧ ∃ cl, highTokPart c1 = shiftUpTokCtxIter (hFL.relD (.node L.id .p0) + 1) cl ∧ Pv1 cl := by dsimp only [fullNL_V'] at hv1; rw [if_neg (by rw [hLo]; decide), if_neg (by rw [hLl]; decide), if_pos hLa, hd1] at hv1; exact hv1
          have hV_arg : ∀ id sl, hFL.inArg id = true → ∀ c, fullNL_V' hFL (.node id sl) c ↔ match hFL.relD (.node id sl) with | 0 => Pv1 c | k + 1 => SplitTokWF c ∧ hFL.ArgLow (.node id sl) (lowTokPart c) ∧ ∃ cl, highTokPart c = shiftUpTokCtxIter (k + 1) cl ∧ Pv1 cl := by
            intro id sl hi c; have hno : hFL.inOut id = false := by cases h : hFL.inOut id; rfl; rw [hFL.disjOA id h] at hi; cases hi
            have hnl : hFL.inLam id = false := (by cases h : hFL.inLam id; rfl; rw [hFL.disjLA id h] at hi; cases hi); simp only [fullNL_V', hno, hnl, hi, Bool.false_eq_true, ↓reduceIte, Pv1, B]; exact Iff.rfl
          have hV_app : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.tag = .negTag .app → ∀ c, (fullNL_V' hFL (.node nd.id .p0) c → fullNL_V' hFL (.node nd.id .p2) c) ∧ (fullNL_V' hFL (.node nd.id .p1) c → fullNL_V' hFL (.node nd.id .p2) c) := fun nd hnd ht c => by have h := G'.U.appLaw nd hnd ht; rw [hG'V] at h; exact ⟨(h.2 c).mpr, fun h1 => (h.2 c).mpr ((h.1 c).mp h1)⟩
          have hV_fan : ∀ nd ∈ removeOpNodes uid vid net.nodes, isFanTag nd.tag → ∀ b c1' c2', (nd.tag = .posTag .dupPos → PopTokCtx ⟨nd.fanIntv, fullNL_eff' hFL nd.id⟩ b c2' c1' → fullNL_V' hFL (if b then .node nd.id .p2 else .node nd.id .p1) c1' → fullNL_V' hFL (.node nd.id .p0) c2') ∧ (nd.tag = .negTag .dupNeg → PopTokCtx ⟨nd.fanIntv, fullNL_eff' hFL nd.id⟩ b c1' c2' → fullNL_V' hFL (.node nd.id .p0) c1' → fullNL_V' hFL (if b then .node nd.id .p2 else .node nd.id .p1) c2') := by
            intro nd hnd ht b c1' c2'; have h := G'.U.fanLaw nd hnd ht; rw [hG'V, hG'E] at h; refine ⟨fun _ hpop h1 => (h c2').mpr ⟨b, c1', hpop, h1⟩, fun _ hpop h1 => ?_⟩; obtain ⟨b', c2'', hpop', h2'⟩ := (h c1').mp h1; have hTwf : (⟨nd.fanIntv, fullNL_eff' hFL nd.id⟩ : FanTok).WF := ⟨nd.fanIntv_wf, by rw [← hG'E]; exact G'.U.effWF nd hnd ht⟩; obtain ⟨rfl, rfl⟩ := popTokCtx_unique hTwf hpop hpop'; exact h2'
          have hE_arg : ∀ nd ∈ removeOpNodes uid vid net.nodes, hFL.inArg nd.id = true → fullNL_eff' hFL nd.id = G.U.eff nd.id := fun nd _ hi => by have hno : hFL.inOut nd.id = false := (by cases h : hFL.inOut nd.id; rfl; rw [hFL.disjOA nd.id h] at hi; cases hi); simp only [fullNL_eff', hno, Bool.false_eq_true, ↓reduceIte]; rfl
          have hArgLam' : ∀ nd ∈ removeOpNodes uid vid net.nodes, hFL.inArg nd.id = true → nd.tag = .posTag .lam → hFL.relD (.node nd.id .p1) = hFL.relD (.node nd.id .p0) + 1 ∧ hFL.relD (.node nd.id .p2) = hFL.relD (.node nd.id .p0) + 1 ∧ (∀ c, hFL.ArgLow (.node nd.id .p0) c ↔ c = []) ∧ (∀ c, hFL.ArgLow (.node nd.id .p2) c ↔ c = []) := by
            intro nd hnd hi ht; have hnd0 := (List.mem_filter.mp hnd).1; have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
            obtain ⟨h1, h2, h0E, ha2, _, _, _, _, _⟩ := hFL.argLam nd hnd0 hndNe.1 hndNe.2 hi ht; exact ⟨h1, h2, h0E, fun c => by rw [ha2 c]; exact ⟨(fun ⟨c0, hc0, heq⟩ => by rw [(h0E c0).mp hc0] at heq; exact heq), (fun h => ⟨[], (h0E []).mpr rfl, by rw [h]; rfl⟩)⟩⟩
          have hArgW_pull : ∀ e ∈ removeMainOpWire uid vid net.wires, (e.dst = .node vid .p1 → epInPred hFL.inArg e.src = true ∧ hFL.relD e.src = 0 ∧ ∀ t : FanTok, t.WF → mapTok e.weight t = t) ∧ e.src ≠ .node vid .p1 ∧ (e.dst ≠ .node vid .p1 → epInPred hFL.inArg e.src = epInPred hFL.inArg e.dst) ∧ (epInPred hFL.inArg e.src = true → epInPred hFL.inArg e.dst = true → (hFL.relD e.src = 0 ↔ hFL.relD e.dst = 0) ∧ (∀ t : FanTok, t.WF → mapTok e.weight (shiftUpTokIter (hFL.relD e.src) t) = shiftUpTokIter (hFL.relD e.dst) t) ∧
                (1 ≤ hFL.relD e.src → ∀ cl, hFL.ArgLow e.src cl → AllTokHiLeOne (mapTokCtx e.weight cl))) := by
            intro e he; have h := hFL.wirePart e he; refine ⟨fun hd => ⟨(h.2.2.1 hd).2.2.2.2.1, (h.2.2.1 hd).2.2.2.2.2.1, (h.2.2.1 hd).2.2.2.2.2.2⟩, h.2.2.2.1, h.2.2.2.2.2.1, fun hs hd => ?_⟩; obtain ⟨hd0, hfix0, hge1⟩ := h.2.2.2.2.2.2.2.2.2.2 hs hd; refine ⟨hd0, fun t ht => ?_, fun h1 cl hcl => (hge1 h1).2.2.1 cl hcl⟩; cases hds : hFL.relD e.src with | zero => rw [hd0.mp hds]; exact hfix0 hds t ht | succ ks => have := (hge1 (by omega)).1 t ht; rwa [hds] at this
          have hArgPreW_of : ∀ c0, G.U.Valid (.node vid .p1) c0 → ∀ e ∈ removeMainOpWire uid vid net.wires, epInPred hFL.inArg e.src = true → (e.dst = .node vid .p1 → mapTokCtx e.weight c0 = c0) ∧ (epInPred hFL.inArg e.dst = true → mapTokCtx e.weight (shiftUpTokCtxIter (hFL.relD e.src) c0) = shiftUpTokCtxIter (hFL.relD e.dst) c0) := by
            intro c0 hc0 e he haS; have hwf0 := G.U.wfCtx _ c0 hc0; have h := hArgW_pull e he; refine ⟨fun hdv1 => ?_, fun haD => mapTokCtx_shiftUpTokCtxIter_gen e.weight _ _ (h.2.2.2 haS haD).2.1 hwf0⟩; have hfix := (h.1 hdv1).2.2
            have hgo : ∀ xs, AllTokWF xs → mapTokCtx e.weight xs = xs := by intro xs; induction xs with | nil => intro _; rfl | cons q r ihc => intro hwf; rcases q with ⟨t, bp⟩; simp only [mapTokCtx, List.map, hfix t (hwf _ (List.mem_cons_self ..))]; exact congrArg _ (ihc (fun x hx => hwf x (List.mem_cons_of_mem _ hx)))
            exact hgo c0 hwf0
          have hPullArgWith : ∀ c0, G.U.Valid (.node vid .p1) c0 → ∀ {nA epA cA WA}, MidPathAvoid2 net G uid vid B (fullNL_V' hFL) (fullNL_eff' hFL) false (.node L.id .p2) (.sock 2) nA (.node L.id .p1) c1 epA cA WA → (epInPred hFL.inArg epA = true ∨ epA = .sock 2) ∧ (∃ Wp, PointwiseEq Wp WA ∧ FanPathAvoid net G (.node L.id .p2) (.node L.id .p1) (lowTokPart c1 ++ shiftUpTokCtxIter (hFL.relD (.node L.id .p0) + 1) c0) (argSimEp vid epA) (argPullCtx hFL.relD c0 epA cA) Wp) ∧
              (∀ cl1, argClRel hFL.relD (.node L.id .p1) c1 cl1 → epInPred hFL.inArg epA = true → ∃ cl2, argClRel hFL.relD epA cA cl2 ∧ TokSwapEquiv cl2 cl1) := by
            intro c0 hc0 nA epA cA WA hpA; have hG1c0 : G.U.Valid (.node L.id .p1) (argPullCtx hFL.relD c0 (.node L.id .p1) c1) := hFL.argValidPre L.id .p1 hLa c0 hc0 (lowTokPart c1) hv1A.2.1
            have hres := arg_stay_pull G uid vid hneUV hFL.inArg hFL.notArgU hFL.notArgV hFL.relD hFL.ArgLow Pv1 FanTok.WF hPv1_wf hV_arg (fun ep => by rw [← hG'V]; exact G'.U.swapClosed ep) hBaseV hV_app hV_fan hE_arg hArgLam'
              (fun nd hnd hi ht => let hnd0 := (List.mem_filter.mp hnd).1; let hf := (List.mem_filter.mp hnd).2; by simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact ⟨(hFL.argApp nd hnd0 hf.1 hf.2 hi ht).1, (hFL.argApp nd hnd0 hf.1 hf.2 hi ht).2.1⟩)
              (fun nd hnd hi ht => let hnd0 := (List.mem_filter.mp hnd).1; let hf := (List.mem_filter.mp hnd).2; by simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact ⟨(hFL.argFan nd hnd0 hf.1 hf.2 hi ht).1, (hFL.argFan nd hnd0 hf.1 hf.2 hi ht).2.1, (hFL.argFan nd hnd0 hf.1 hf.2 hi ht).2.2.1, (hFL.argFan nd hnd0 hf.1 hf.2 hi ht).2.2.2.1⟩)
              hArgW_pull c0 (hArgPreW_of c0 hc0) hLr hLt (by dsimp only [epInPred]; exact hLa) hv1 hG1c0 hpA
            dsimp only [argPullCtx] at hres; rw [hd1] at hres; exact hres
          have hNoB2Before : ∀ ep0 c0 ep0' c0' w0 (hs : MidStepEdge net G uid vid B (fullNL_V' hFL) (fullNL_eff' hFL) false ep0 c0 ep0' c0' w0), ep0 ≠ .sock 2 → ¬ MidStepIsB2 hs := fun _ _ _ _ _ hs hne hb => by cases hs with | bridge2 _ _ => exact hne rfl | _ => exact hb
          rcases midPathAvoid_split_ep (.sock 2) hMp hNoB2Before with ⟨hpA2, _⟩ | ⟨n1, n2, cM, W1, W2, _, hW12, hp1, hp2⟩
          · obtain ⟨c0, _, hc0⟩ := G.U.realizable v hv .p1 (fun _ _ => false); rw [hvid] at hc0; obtain ⟨hInE, ⟨Wp, hWpEq, hPp⟩, hClE⟩ := hPullArgWith c0 hc0 hpA2; have hG1c0 : G.U.Valid (.node L.id .p1) (lowTokPart c1 ++ shiftUpTokCtxIter (hFL.relD (.node L.id .p0) + 1) c0) := by have h := hFL.argValidPre L.id .p1 hLa c0 hc0 (lowTokPart c1) hv1A.2.1; rwa [hd1] at h
            have hEqW : PointwiseEq Wp W := fun t => (hWpEq t).trans (hWeq t); refine ⟨by rw [← hEqW PosRat.one]; exact C.nbH1.geOne L hL hLt _ _ _ Wp hG1c0 hPp, fun u' hu' hu't hune hep => by subst hep; rw [← hEqW PosRat.one]; exact C.nbH1.innerTwo L hL hLt u' (List.mem_filter.mp hu').1 hu't hune _ _ Wp hG1c0 hPp, fun hep => ?_⟩
            subst hep; obtain ⟨hokP, _⟩ := C.nbH1.lamLoop L hL hLt _ _ Wp hG1c0 hPp; obtain ⟨cl1, hhi1, _⟩ := hv1A.2.2; obtain ⟨cl2, hhi2, hswCl⟩ := hClE cl1 (by dsimp only [argClRel]; rw [hd1]; exact hhi1) (by dsimp only [epInPred]; exact hLa)
            have hc2EqHi : c2 = highTokPart c2 := by
              have hv2 := fanPathAvoid_valid_dst (by rw [hG'V]; exact hv1) hp; rw [hG'V] at hv2; have hv2' := (hV_arg L.id .p2 hLa c2).mp hv2; rw [hd2] at hv2'; have hlo2 : lowTokPart c2 = [] := ((hArgLam' L hLr hLa hLt).2.2.2 _).mp hv2'.2.1
              have hGe2 : AllTokGeOne c2 := fun p hp => by rcases (hv2'.1 p hp).2 with h1 | h2; have hm : p ∈ lowTokPart c2 := List.mem_filter.mpr ⟨hp, (isTokHiLeOneBool_iff p.1).mpr h1⟩; rw [hlo2] at hm; cases hm; exact h2
              exact (highTokPart_of_allTokGeOne hGe2).symm
            dsimp only [argClRel] at hhi2; rw [hd2] at hhi2; exact ⟨h1Ok_of_pointwiseEq hEqW hokP, by rw [hc2EqHi, hhi2, hhi1]; exact tokSwapEquiv_shiftUpTokCtxIter _ hswCl⟩
          · obtain ⟨c0_any, _, hc0_any⟩ := G.U.realizable v hv .p1 (fun _ _ => false); rw [hvid] at hc0_any; obtain ⟨_, ⟨W1p_any, hW1pAnyEq, hP1pAny⟩, _⟩ := hPullArgWith c0_any hc0_any hp1; have hG1any : G.U.Valid (.node L.id .p1) (lowTokPart c1 ++ shiftUpTokCtxIter (hFL.relD (.node L.id .p0) + 1) c0_any) := by have h := hFL.argValidPre L.id .p1 hLa c0_any hc0_any (lowTokPart c1) hv1A.2.1; rwa [hd1] at h
            have h1_W1 : PosRat.one ≤ W1.fwd PosRat.one := (by rw [← hW1pAnyEq PosRat.one]; exact C.nbH1.geOne L hL hLt _ _ c0_any W1p_any hG1any hP1pAny); rcases midPathAvoid_from_sock2 hu hv huid hvid hut hvt hp2 with ⟨rfl, hW2Id, _⟩ | ⟨nT, cMid, Wt, _, hW2Eq, _, hvMid, hpT⟩
            · exact ⟨(by rw [← hWeq PosRat.one, hW12 PosRat.one]; change PosRat.one ≤ W2.fwd (W1.fwd PosRat.one); rw [hW2Id _]; exact h1_W1), (fun _ _ _ _ h => by cases h), (fun h => by cases h)⟩
            · obtain ⟨cl0, ch0, hGu1, hL0, hH0, hSw0⟩ : lamValidAt (hFL.isLamHigh (.node uid .p1)) (hFL.lamHighMap (.node uid .p1)) (G.U.Valid (.node uid .p1)) (mapTokCtx B.inv cMid) := hvMid; have hNoB2T := midPath_in_lam_noB2 hFL rfl hpT
              have hStopU : ∀ ep, ep ≠ .node L.id .p2 → ep ≠ .sock 1 → epIsLam hFL.inLam ep = true → lamSimEp uid ep ≠ .node uid .p2 := fun ep _ h2 hl => by
                cases ep with
                | root => intro h; cases h
                | sock k => rcases k with _ | _ | k; (intro h; cases h); exact False.elim (h2 rfl); (intro h; cases h)
                | node id sl => intro h; injection h with hi _; subst hi; dsimp only [epIsLam] at hl; rw [hFL.notLamU] at hl; cases hl
              have hStopWU : ∀ e ∈ removeMainOpWire uid vid net.wires, e.src ≠ .node uid .p2 := fun e he => by rw [← huid]; exact wire_src_ne_lam_p2 G hu hut (List.mem_filter.mp he).1
              rcases midPathNoB2_split_ep (.sock 1) hNoB2T with ⟨hpA, _⟩ | ⟨_, _, cS1, Wta, Wtb, _, hWtEq, hpTa, hpTb⟩
              · obtain ⟨hLamE, clE, chE, Wtp, hWtpEq, _, _, _, hPtp⟩ := lam_stay_pull G uid vid hFL (.node L.id .p2) (.node uid .p2) hStopU hStopWU (ep1 := .sock 0) rfl hGu1 hL0 hH0 hSw0 hpA; have hgt1 : PosRat.one < (PosHomeo.comp W1 B.inv).fwd PosRat.one := nb_bridge_bwd_gt_one em.weight W1 h1_W1; have hWgt : Wtp.fwd PosRat.one < W.fwd PosRat.one := by rw [← hWeq PosRat.one, hW12 PosRat.one]; change Wtp.fwd PosRat.one < W2.fwd (W1.fwd PosRat.one); rw [hW2Eq _, hWtpEq PosRat.one]; exact Wt.strictMono hgt1
                refine ⟨PosRat.le_of_lt (PosRat.lt_of_le_of_lt (C.nbH1.geOne u hu hut _ _ (clE ++ chE) Wtp (by rw [huid]; exact hGu1) (by rw [huid]; exact hPtp)) hWgt), fun u' hu' hu't hune hep => by subst hep; have hu'NeU : u'.id ≠ u.id := (by have hf := (List.mem_filter.mp hu').2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; rw [huid]; exact hf.1); exact PosRat.le_of_lt (PosRat.lt_of_le_of_lt (C.nbH1.innerTwo u hu hut u' (List.mem_filter.mp hu').1 hu't hu'NeU _ (clE ++ chE) Wtp (by rw [huid]; exact hGu1) (by rw [huid]; exact hPtp)) hWgt),
                        fun hep => by exfalso; subst hep; dsimp only [epIsLam] at hLamE; rw [hFL.disjLA L.id hLamE] at hLa; cases hLa⟩
              · obtain ⟨_, clS, chS, Wtap, hWtapEq, _, _, _, hPtap⟩ := lam_stay_pull G uid vid hFL (.node L.id .p2) (.node uid .p2) hStopU hStopWU (ep1 := .sock 0) rfl hGu1 hL0 hH0 hSw0 hpTa; obtain ⟨hokIn, _⟩ := C.nbH1.lamLoop u hu hut _ (clS ++ chS) Wtap (by rw [huid]; exact hGu1) (by rw [huid]; exact hPtap); have hokWta : H1Ok Wta := h1Ok_of_pointwiseEq hWtapEq hokIn
                rcases midPathNoB2_from_sock1 hu hv huid hvid hut hvt hpTb with ⟨rfl, hWtbId, _⟩ | ⟨_, cM1, Wtail, _, hWtbEq, _, hvM1, hpTail⟩
                · have hgt1 : PosRat.one < (PosHomeo.comp W1 B.inv).fwd PosRat.one := nb_bridge_bwd_gt_one em.weight W1 h1_W1; refine ⟨?_, (fun _ _ _ _ h => by cases h), (fun h => by cases h)⟩; rw [← hWeq PosRat.one, hW12 PosRat.one]; change PosRat.one ≤ W2.fwd (W1.fwd PosRat.one); rw [hW2Eq _]; change PosRat.one ≤ Wt.fwd (B.inv.fwd (W1.fwd PosRat.one)); rw [hWtEq _]; change PosRat.one ≤ Wtb.fwd (Wta.fwd (B.inv.fwd (W1.fwd PosRat.one))); rw [hWtbId _]; change PosRat.one ≤ Wta.fwd ((PosHomeo.comp W1 B.inv).fwd PosRat.one)
                  rw [hokWta.1 _ (PosRat.le_of_lt hgt1)]; exact PosRat.le_of_lt hgt1
                · obtain ⟨c0_v2, hGv2, hMapS3⟩ : ∃ c0, G.U.Valid (.node vid .p2) c0 ∧ mapTokCtx B cM1 = mapTokCtxFn (outTokMap (subIntvBetaMap B em.weight)) c0 := hB13 cM1 hvM1; have hGv1 : G.U.Valid (.node vid .p1) c0_v2 := (hALaw.1 c0_v2).mpr ((hALaw.2 c0_v2).mp hGv2); obtain ⟨_, ⟨W1p, hW1pEq, hP1p⟩, _⟩ := hPullArgWith c0_v2 hGv1 hp1; have hG1v2 : G.U.Valid (.node L.id .p1) (lowTokPart c1 ++ shiftUpTokCtxIter (hFL.relD (.node L.id .p0) + 1) c0_v2) := by have h := hFL.argValidPre L.id .p1 hLa c0_v2 hGv1 (lowTokPart c1) hv1A.2.1; rwa [hd1] at h
                  obtain ⟨hOutE, c0_e, WtailP, hWtailEq, _, hPtail⟩ := out_stay_pull G uid vid hneUV hFL hLr hLt (Or.inl rfl) hGv2 hMapS3 (midPathNoB2_to_midPath hpTail); have hP_app1 : FanPathAvoid net G (.node L.id .p2) (.node vid .p1) c0_v2 (.node vid .p2) c0_v2 (PosHomeo.comp PosHomeo.id PosHomeo.id) := FanPathAvoid.step (fun h => by injection h with _ hsl; cases hsl) (by rw [← hvid]; exact FanStepEdge.app1 v hv hvt c0_v2 (by rw [hvid]; exact hGv1)) (FanPathAvoid.refl _ _); obtain ⟨Wmid, hWmid, hPmid⟩ := fanPathAvoid_trans hP1p hP_app1
                  obtain ⟨Wtot, hWtot, hPtot⟩ := fanPathAvoid_trans hPmid hPtail; have hCol := nb_conj_collapse em.weight W1 Wta h1_W1 hokWta
                  have hWmatch : W.fwd PosRat.one = Wtot.fwd PosRat.one := by
                    rw [hWtot PosRat.one]; change W.fwd PosRat.one = WtailP.fwd (Wmid.fwd PosRat.one); rw [hWmid PosRat.one]; change W.fwd PosRat.one = WtailP.fwd (W1p.fwd PosRat.one); rw [← hWeq PosRat.one, hW12 PosRat.one]; change W2.fwd (W1.fwd PosRat.one) = WtailP.fwd (W1p.fwd PosRat.one); rw [hW2Eq _]; change Wt.fwd (B.inv.fwd (W1.fwd PosRat.one)) = _; rw [hWtEq _]; change Wtb.fwd (Wta.fwd (B.inv.fwd (W1.fwd PosRat.one))) = _; rw [hWtbEq _, hWtailEq _, hW1pEq _]
                    change Wtail.fwd ((PosHomeo.comp W1 (PosHomeo.comp B.inv (PosHomeo.comp Wta B))).fwd PosRat.one) = Wtail.fwd (W1.fwd PosRat.one); rw [hCol.1 PosRat.one (PosRat.le_refl _)]
                  refine ⟨by rw [hWmatch]; exact C.nbH1.geOne L hL hLt _ _ c0_e Wtot hG1v2 hPtot, fun u' hu' hu't hune hep => by subst hep; rw [hWmatch]; exact C.nbH1.innerTwo L hL hLt u' (List.mem_filter.mp hu').1 hu't hune _ c0_e Wtot hG1v2 hPtot, fun hep => by exfalso; subst hep; rcases hOutE with h | h; cases h; dsimp only [epInPred] at h; rw [hFL.disjOA L.id h] at hLa; cases hLa⟩
  exact ⟨⟨G', {
    geOne := fun L hLr hLt c1 ep c2 W hv1 hp => (hAllL L hLr hLt ep c1 c2 W hv1 hp).1, innerTwo := fun L hLr hLt u' hu' hu't hune c1 c2 W hv1 hp => (hAllL L hLr hLt (.node u'.id .p2) c1 c2 W hv1 hp).2.1 u' hu' hu't hune rfl, lamLoop := fun L hLr hLt c1 c2 W hv1 hp => (hAllL L hLr hLt (.node L.id .p2) c1 c2 W hv1 hp).2.2 rfl
  }⟩⟩
/-! ### Part 5.5: Unified All-`9/9`-Rule `NB` Preservation & End-to-End `runOpSched` `(H1)` Closure -/
theorem theorem_stepOpNet_beta_NB_preserves_globalNBH1NetInv {net : OpNet} (C : GlobalNBH1NetCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire) (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v) (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em) (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app) (hBeta : All9NBBetaStepCond net C.all9 uid vid em.weight) : GlobalNBH1NetInv (stepOpNet nbBridgeOf net uid vid).1 := by
  cases hBeta with | highLinear hL => exact beta_nb_highLinear C uid vid u v em hfu hfv hfm hut hvt hL | highNonLinear hN => exact beta_nb_highNonLinear C uid vid u v em hfu hfv hfm hut hvt hN | fullNonLinearLowDl0 hF => exact beta_nb_nonLinearLowDl0 C uid vid u v em hfu hfv hfm hut hvt hF
/-- **HEADLINE (b) (`theorem_stepOpNet_all9_NB_preserves_globalNBH1NetInv`)**:
    ALL `9 / 9` concrete `NB` S8S10 rules preserve `GlobalNBH1NetInv`! -/
theorem theorem_stepOpNet_all9_NB_preserves_globalNBH1NetInv {net : OpNet} (hInv : GlobalNBH1NetInv net) (uid vid : Nat) (hStep : ValidAll9NBStep net uid vid) : GlobalNBH1NetInv (stepOpNet nbBridgeOf net uid vid).1 := by
  rcases hStep with hNoBeta | ⟨C, u, v, em, hfu, hfv, hfm, hut, hvt, hBeta⟩
  { exact theorem_stepOpNet_nonBeta8_preserves_globalNBH1NetInv nbBridgeOf hInv uid vid hNoBeta }; { exact theorem_stepOpNet_beta_NB_preserves_globalNBH1NetInv C uid vid u v em hfu hfv hfm hut hvt hBeta }
theorem theorem_runOpSched_all9_NB_preserves_globalNBH1NetInv {net : OpNet} (hInv : GlobalNBH1NetInv net) (sched : List (Nat × Nat)) (hSched : ValidAll9NBSched net sched) : GlobalNBH1NetInv (runOpSched nbBridgeOf net sched).1 := by
  induction sched generalizing net with
  | nil => exact hInv
  | cons p rest ih => rcases p with ⟨uid, vid⟩; exact ih (theorem_stepOpNet_all9_NB_preserves_globalNBH1NetInv hInv uid vid hSched.1) hSched.2
/-- **HEADLINE END-TO-END NET-LEVEL `(H1)` CLOSURE (`theorem_runOpSched_all9_NB_globalH1_closure`)**:
    For EVERY closed UTLC term `ct : ClosedTerm` and EVERY valid `NB` reduction schedule `sched`,
    starting from `translateOpNet ct` (NO syntactic grammar restriction!), the resulting net obeys
    `GlobalNBH1NetInv`, and if it halts in ANY single-`L` normal form (or contains ANY closed `L.1 → L.2` loop wire), that loop weight unconditionally obeys Conjecture `(H1)`:
    `FixesGeOne w ∧ RightmostLe w PosHomeo.id ∧ ¬ PointwiseEq w genKII`! -/
theorem theorem_runOpSched_all9_NB_globalH1_closure (ct : ClosedTerm) (sched : List (Nat × Nat)) (hSched : ValidAll9NBSched (translateOpNet ct) sched) :
    let finalNet := (runOpSched nbBridgeOf (translateOpNet ct) sched).1
    GlobalNBH1NetInv finalNet ∧
    (∀ {u : OpNode} {e : OpWire}, u ∈ finalNet.nodes → u.tag = .posTag .lam → e ∈ finalNet.wires → e.src = .node u.id .p1 → e.dst = .node u.id .p2 →
      FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII) := by
  have hInv := theorem_runOpSched_all9_NB_preserves_globalNBH1NetInv (theorem_translateOpNet_globalNBH1NetInv ct) sched hSched; exact ⟨hInv, fun hu hut he hsrc hdst => theorem_globalNBH1NetInv_discharges_H1_on_any_loop hInv hu hut he hsrc hdst⟩

/-! ============================================================================
    SECTION 6: Concrete Closed-UTLC Witnesses, 7 Pure-Kernel (`{}`!) `S8Net`
               `by decide +kernel` Certificates, & Master Capstone Theorem
    ============================================================================ -/
theorem theorem_concrete_utlc_globalNBH1NetInv : GlobalNBH1NetInv (translateOpNet ctI) ∧ GlobalNBH1NetInv (translateOpNet ctD) ∧ GlobalNBH1NetInv (translateOpNet ctKXI) ∧ GlobalNBH1NetInv (translateOpNet ctD_DI) ∧ GlobalNBH1NetInv (translateOpNet ctC2_C2) ∧ GlobalNBH1NetInv (translateOpNet ctS509_KXI) :=
  ⟨theorem_translateOpNet_globalNBH1NetInv ctI, theorem_translateOpNet_globalNBH1NetInv ctD, theorem_translateOpNet_globalNBH1NetInv ctKXI, theorem_translateOpNet_globalNBH1NetInv ctD_DI, theorem_translateOpNet_globalNBH1NetInv ctC2_C2, theorem_translateOpNet_globalNBH1NetInv ctS509_KXI⟩
/-- Pure-kernel (`{}`!) Witness 1: `KXI = λx. K x I` — `NB` preserves `(H1)` (`id`) while `BF` breaks it (`genKII >_rm id`). -/
theorem kernel_witness_1_KXI_NB_vs_BF : s8Cert_KXI_NB_vs_BF = true := by decide +kernel
/-- Pure-kernel (`{}`!) Witness 2: `D(D I)` — nonlinear low-`dl=0` benchmark preserves `(H1)` (`id`). -/
theorem kernel_witness_2_DDI_NB_vs_BF : s8Cert_DDI_NB_vs_BF = true := by decide +kernel
/-- Pure-kernel (`{}`!) Witness 3: `D KXI` — nonlinear duplication over `KXI`: `NB` gives `id`, `BF` breaks both root (`1/32`) and loop (`genKII`, `3/4 > 1/2`). -/
theorem kernel_witness_3_D_KXI_NB_vs_BF : s8Cert_D_KXI_NB_vs_BF = true := by decide +kernel
/-- Pure-kernel (`{}`!) Witness 4: `WB D KXI` (`COMM = 1`) — fan commutation stress: `NB` gives `id`, `BF` breaks both root (`1/64`) and loop (`genKII`, `3/4 > 1/2`). -/
theorem kernel_witness_4_WB_D_KXI_NB_vs_BF : s8Cert_WB_D_KXI_NB_vs_BF = true := by decide +kernel
/-- Pure-kernel (`{}`!) Witness 5: `LT_half_C1 = λx. C1 (λf. f I) (K x)` — strict `lt@1/2` witness (`1/64 < 1/16`, `1/16 < 1/4`, `1/2 = 1/2`, `1 = 1`) under `NB`. -/
theorem kernel_witness_5_LT_half_C1_NB_vs_BF : s8Cert_LT_half_C1_NB_vs_BF = true := by decide +kernel
/-- Pure-kernel (`{}`!) Witness 6: `S509_Mini = λx. C2 (λf y. f I) (K x) I` — strict `lt@1/2` witness under `NB` (`1/256 < 1/16`, `1/64 < 1/4`, `1/2 = 1/2`) vs `BF` violation (`gt@1`, `3/4 > 1/2`). -/
theorem kernel_witness_6_S509_Mini_NB_vs_BF : s8Cert_S509_Mini_NB_vs_BF = true := by decide +kernel
/-- Pure-kernel (`{}`!) Witness 7: `LT1_Mini = λx. (λf. f I) (λy. K x y)` — strict `lt@1` witness (`1/32 < 1/16`, `1/8 < 1/4`, `1/4 < 1/2`, `1 = 1`) obeying `(H1)` under `NB`. -/
theorem kernel_witness_7_LT1_Mini_NB_vs_BF : s8Cert_LT1_Mini_NB_vs_BF = true := by decide +kernel
/-- **TRACK 69D1 MASTER CAPSTONE (`track69d1_universal_nb_h1_net_invariant_master`)**:
    Packages ALL four headline theorems (a)–(d) together with all 7 pure-kernel `S8Net` witnesses! -/
theorem track69d1_universal_nb_h1_net_invariant_master : (∀ ct : ClosedTerm, GlobalNBH1NetInv (translateOpNet ct)) ∧ (∀ {net : OpNet} (uid vid : Nat), GlobalNBH1NetInv net → ValidAll9NBStep net uid vid → GlobalNBH1NetInv (stepOpNet nbBridgeOf net uid vid).1) ∧ (∀ {net : OpNet} {u : OpNode} {e : OpWire}, GlobalNBH1NetInv net → net.nodes = [u] → u.tag = .posTag .lam → e ∈ net.wires → e.src = .node u.id .p1 → e.dst = .node u.id .p2 → FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII) ∧
    (∀ (ct : ClosedTerm) (sched : List (Nat × Nat)), ValidAll9NBSched (translateOpNet ct) sched → GlobalNBH1NetInv (runOpSched nbBridgeOf (translateOpNet ct) sched).1) ∧ ((∀ w : PosHomeo, w.fwd PosRat.one ≤ PosRat.one → RightmostLe w PosHomeo.id → PointwiseEq (PosHomeo.comp genx (nativeBetaBridge w)) w ∧ RightmostLe (PosHomeo.comp genx (nativeBetaBridge w)) PosHomeo.id) ∧ (genX.fwd PosRat.one ≤ PosRat.one ∧ PointwiseEq (PosHomeo.comp (iterateHomeo genx 2) (nativeBetaBridge genX)) PosHomeo.id ∧
        H1Ok (PosHomeo.comp (iterateHomeo genx 2) (nativeBetaBridge genX)) ∧ (nativeBetaBridge genX).fwd PosRat.two = PosRat.halfOne) ∧ (PointwiseEq (PosHomeo.comp (iterateHomeo genx 2) (betaFreeBridge genX)) genKII ∧ RightmostLt PosHomeo.id genKII PosRat.one ∧ ¬ RightmostLe genKII PosHomeo.id ∧ ¬ H1Ok genKII ∧ (PosHomeo.comp genX genX).fwd PosRat.two < (betaFreeBridge genX).fwd PosRat.two)) ∧ (s8Cert_KXI_NB_vs_BF = true ∧ s8Cert_DDI_NB_vs_BF = true ∧ s8Cert_D_KXI_NB_vs_BF = true ∧
      s8Cert_WB_D_KXI_NB_vs_BF = true ∧ s8Cert_LT_half_C1_NB_vs_BF = true ∧ s8Cert_S509_Mini_NB_vs_BF = true ∧ s8Cert_LT1_Mini_NB_vs_BF = true) :=
  ⟨theorem_translateOpNet_globalNBH1NetInv, fun uid vid hInv hSt => theorem_stepOpNet_all9_NB_preserves_globalNBH1NetInv hInv uid vid hSt, fun hInv hs hut he hsrc hdst => theorem_singleL_nf_obeys_H1 hInv hs hut he hsrc hdst, fun ct sched hS => (theorem_runOpSched_all9_NB_globalH1_closure ct sched hS).1, theorem_nb_vs_bf_bridge_separation, ⟨kernel_witness_1_KXI_NB_vs_BF, kernel_witness_2_DDI_NB_vs_BF, kernel_witness_3_D_KXI_NB_vs_BF,
    kernel_witness_4_WB_D_KXI_NB_vs_BF, kernel_witness_5_LT_half_C1_NB_vs_BF, kernel_witness_6_S509_Mini_NB_vs_BF, kernel_witness_7_LT1_Mini_NB_vs_BF⟩⟩
end S8S10.UniversalNBH1NetInvariant69D1
