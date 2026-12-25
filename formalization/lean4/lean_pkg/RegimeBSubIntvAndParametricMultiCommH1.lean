/-
Sprint 63 — Track 63D (RegimeBSubIntvAndParametricMultiCommH1.lean)
Closing BOTH Sprint 63D Research Frontiers on Candidate 101 (s8s10-cdd101):
  1. Assault 1 — Closing Regime B High-Slack low_dl0_at_A2 (100% Coverage of ALL low_dl0_at_A2!):
     Formalizes HighSlackIntv, SubIntvOrHighSlack, conjBetaMap / conjBetaCtx,
     nativeBetaBridge_regimeB1_rightAnchor, theorem_subIntvBetaMap_regimeB_universal,
     UnifiedSubIntvSlackCtxCert, UnifiedBarrierSafe, exact soundness to
     FanIntervalDisjoint ∧ HalfBarrierScreened ∧ 1 ≤ d_sep_stack ≤ dupLamCount
     across BOTH Regime A AND Regime B, unified preservation theorem
     theorem_stepOpNet_lowDl0AtA2Beta_both_regimes_preserves_subIntvSlackCtx
     (covering Regime A + Regime B Subcase B1 + Regime B Subcase B2 under BOTH BF and NB),
     and concrete closure of BOTH obsNet4_regimeB_highSlack AND obsNet5_regimeB_D_KII_core!
  2. Assault 2 — Infinite Parametric Multi-COMM Closed-UTLC (H1) Compiler Admission (∀ n : Nat, COMM = n!):
     Formalizes ClosedTerm families ctCn_D_I (n + 1) = C_{n+1} D I and
     ctCn_D_KXI (n + 1) = C_{n+1} D (λx. K x I), NBH1LoopCert, ValidNBH1LoopTrace,
     clean operational step/macro calculus (macro_dupD_step5, macro_applyD_to_loop_step4,
     macro_reduceKXI_step4, pushDChain, applyDChain), and proves
     theorem_parametric_multiComm_Cn_D_I_and_Cn_D_KXI_NB_H1: for EVERY n : Nat, BOTH families
     reduce on OpNet under nativeBetaBridge with EXACTLY n live COMM events, preserving
     OpNetFreshWF, ValidNBH1LoopTrace, HasNBH1Typing, and certifying Conjecture (H1)!
  3. Three Pure-Kernel Zero-Postulate ({}!) S8Net Witnesses:
     - utRegimeBMin = D (K I I) (ast = 14, 10 steps, Step 2 Regime B (3, 9) a2_hi = 1/2 < 1:
       NB Subcase B1 (1/2, 1] + NF id vs BF Subcase B2 (1, 3/2] + NF root (1/32, 1/8, 1/4, 1));
     - utS509_Kx_I (ast = 29, 33 steps, COMM = 1: NB (1/256, 1/64, 1/2, 1) obeys (H1) vs
       BF (1/32, 1/8, 3/4, 1) refutes (H1));
     - utC4_D_I = C4 D I (ast = 19, 35 steps, COMM = 3: Step 8 Regime B (24, 3) Subcase B2 (1, 9/8] +
       Step 35 NF COMM = 3, id obeys (H1))!

100% Init-only Lean 4.24.0, zero choice postulate (propext + Quot.sound only,
and {} on all three Section 5 pure-kernel S8Net witnesses).
-/

namespace S8S10.RegimeBSubIntvAndParametricMultiCommH163D

/-! ============================================================================
    SECTION 0 (SPRINT 63D): Pure-Kernel Zero-Postulate ({}!) S8Net Engine
    & Parallel Reduction Certs (Hoisted for Multi-Core Parallel Elaboration)
    ============================================================================ -/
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
    | Int.negSucc k =>
      Dyad.norm d.num (Nat.add (Nat.add d.exp k) 1)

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
      let dx := vr.scalePow2 (intNeg su)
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
        let dx := vr.scalePow2 (intNeg su)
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

def paBridge (u : PAHomeo) (bit : Bool) : PAHomeo :=
  if bit then paComp paX u else paComp (paLift u) paX

inductive UTTerm : Type
  | var : Nat → UTTerm
  | lam : UTTerm → UTTerm
  | app : UTTerm → UTTerm → UTTerm

def UTTerm.astSize : UTTerm → Nat
  | .var _ => 1
  | .lam b => Nat.add 1 b.astSize
  | .app f a => Nat.add (Nat.add 1 f.astSize) a.astSize

def UTTerm.isClosedAt (d : Nat) : UTTerm → Bool
  | .var k => Nat.blt k d
  | .lam b => b.isClosedAt (Nat.add d 1)
  | .app f a => f.isClosedAt d && a.isClosedAt d

def UTTerm.isClosed (t : UTTerm) : Bool := t.isClosedAt 0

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

def s8LinkPorts (net : S8Net) (a b : S8Port) (w : PAHomeo) : S8Net :=
  if Nat.beq a b then net
  else
    let mates' := (a, b, w) :: (b, a, paInv w) :: net.mates
    let tb' :=
      if pIsNd0 a && pIsNd0 b then
        let i := pNdId a
        let j := pNdId b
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
  | _ => s8SpliceStarts (Nat.add adj.length 2) adj [] net1 adj

def s8Extract2NodesGo (i j : Nat) (oi oj : Option S8Node) (acc : List S8Node) :
    List S8Node → Option S8Node × Option S8Node × List S8Node
  | [] => (oi, oj, acc)
  | nd :: rest =>
    if Nat.beq nd.nid i then s8Extract2NodesGo i j (some nd) oj acc rest
    else if Nat.beq nd.nid j then s8Extract2NodesGo i j oi (some nd) acc rest
    else s8Extract2NodesGo i j oi oj (nd :: acc) rest

def s8DetachMatesGo (i0 i1 i2 j0 j1 j2 : S8Port)
    (pw : Option PAHomeo) (ms acs : List (S8Port × S8Port × PAHomeo)) :
    List (S8Port × S8Port × PAHomeo) →
    Option PAHomeo × List (S8Port × S8Port × PAHomeo) × List (S8Port × S8Port × PAHomeo)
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

def s8CompileGo (t : UTTerm) (nid fresh : Nat)
    (nodes : List S8Node) (arcs : List (S8Port × S8Port × PAHomeo)) :
    S8Port × List (Nat × S8Port × Nat) × Nat × Nat × List S8Node × List (S8Port × S8Port × PAHomeo) :=
  match t with
  | .var k =>
    let p : S8Port := pSk fresh 0
    (p, [(k, p, 0)], nid, Nat.add fresh 1, nodes, arcs)
  | .lam b =>
    let (bodyP, vs, nid1, fr1, nds1, arcs1) := s8CompileGo b nid fresh nodes arcs
    let li := nid1
    let nds2 := ⟨li, .L, paId⟩ :: nds1
    let arcs2 := (pNd li 2, bodyP, paId) :: arcs1
    match vs.find? (fun e => Nat.beq e.1 0) with
    | some (_, vp, k) =>
      let arcs3 := (pNd li 1, vp, paShift k) :: arcs2
      let vs' := vs.filterMap (fun (j, p, h) => if Nat.beq j 0 then none else some (Nat.sub j 1, p, Nat.add h 1))
      (pNd li 0, vs', Nat.add li 1, fr1, nds2, arcs3)
    | none =>
      let ei := Nat.add li 1
      let nds3 := ⟨ei, .en, paId⟩ :: nds2
      let arcs3 := (pNd li 1, pNd ei 0, paId) :: arcs2
      let vs' := vs.filterMap (fun (j, p, h) => if Nat.beq j 0 then none else some (Nat.sub j 1, p, Nat.add h 1))
      (pNd li 0, vs', Nat.add ei 1, fr1, nds3, arcs3)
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
          ((j, pNd di 0, 0) :: vsAcc, Nat.add di 1, nds', acs')
        | none => ((j, p, k) :: vsAcc, ni, nds, acs))
        (vfOnly, Nat.add ai 1, nds3, arcs3)
    (pNd ai 2, vsFinal, nidF, fr2, ndsF, arcsF)

def s8CompileNet (t : UTTerm) : S8Net :=
  let (rootP, _, nid1, _, nds1, arcs1) := s8CompileGo t 0 0 [] []
  let ki := nid1
  let nds2 := ⟨ki, .K, paId⟩ :: nds1
  let arcs2 := (pRoot, pNd ki 1, paId) :: (pNd ki 0, rootP, paId) :: arcs1
  s8SpliceArcs ⟨Nat.add ki 1, nds2, [], [], [], 0, 0⟩ arcs2

def s8SpawnEraser (baseNet : S8Net) (arcs2 : List (S8Port × S8Port × PAHomeo))
    (e1 e2 : S8Port) (t : S8Tag) : S8Net :=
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

def s8SpawnH (baseNet : S8Net) (arcs2 : List (S8Port × S8Port × PAHomeo))
    (l1 r1 r2 : S8Port) (b : S8Tag) (wb w : PAHomeo) : S8Net :=
  let h := baseNet.nid
  let nds0 := ⟨h, b, wb⟩ :: baseNet.nodes
  let acs0 := (l1, pNd h 0, w) :: arcs2
  match b with
  | .ep | .en => s8SpliceArcs { baseNet with nid := Nat.add h 1, nodes := nds0 } acs0
  | .H =>
    let v1 := Nat.add h 1
    s8SpliceArcs { baseNet with nid := Nat.add h 2, nodes := ⟨v1, .K, paId⟩ :: nds0 }
      ((pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .K =>
    let v1 := Nat.add h 1
    s8SpliceArcs { baseNet with nid := Nat.add h 2, nodes := ⟨v1, .H, paId⟩ :: nds0 }
      ((pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .L =>
    let v1 := Nat.add h 1; let v2 := Nat.add h 2
    s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := ⟨v2, .K, paId⟩ :: ⟨v1, .H, paId⟩ :: nds0 }
      ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .A =>
    let v1 := Nat.add h 1; let v2 := Nat.add h 2
    s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := ⟨v2, .H, paId⟩ :: ⟨v1, .K, paId⟩ :: nds0 }
      ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .P =>
    let v1 := Nat.add h 1; let v2 := Nat.add h 2
    s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := ⟨v2, .K, paId⟩ :: ⟨v1, .K, paId⟩ :: nds0 }
      ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)
  | .N =>
    let v1 := Nat.add h 1; let v2 := Nat.add h 2
    s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := ⟨v2, .H, paId⟩ :: ⟨v1, .H, paId⟩ :: nds0 }
      ((pNd v2 0, r2, paId) :: (pNd h 2, pNd v2 1, paId) :: (pNd v1 0, r1, paId) :: (pNd h 1, pNd v1 1, paId) :: acs0)

def s8FirePair (betaFree : Bool) (net : S8Net) (i j : Nat) (todoRest : List (Nat × Nat)) (tb : List (Nat × Nat)) : S8Net :=
  let (oi, oj, nodes0) := s8Extract2NodesGo i j none none [] net.nodes
  match oi, oj with
  | some ni, some nj =>
    let (ow, mates2, arcs2) := s8DetachMatesGo (pNd i 0) (pNd i 1) (pNd i 2) (pNd j 0) (pNd j 1) (pNd j 2) none [] [] net.mates
    match ow with
    | some w =>
      let a := ni.tag; let wa := ni.fw
      let b := nj.tag; let wb := nj.fw
      let l1 := pSk i 1; let l2 := pSk i 2
      let r1 := pSk j 1; let r2 := pSk j 2
      let baseNet : S8Net := ⟨net.nid, nodes0, mates2, todoRest, tb, net.commCount, net.annCount⟩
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
          let u := paComp wb (paInv w)
          let v := paComp wa w
          let c0 := baseNet.nid; let c1 := Nat.add c0 1; let f0 := Nat.add c0 2; let f1 := Nat.add c0 3
          let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .N, u⟩ :: ⟨c0, .N, u⟩ :: baseNet.nodes
          let acs' :=
            (l1, pNd c0 0, paId) :: (l2, pNd c1 0, paId) ::
            (pNd f0 0, r1, paId) :: (pNd f1 0, r2, paId) ::
            (pNd c0 1, pNd f0 1, w) :: (pNd c0 2, pNd f1 1, w) ::
            (pNd c1 1, pNd f0 2, w) :: (pNd c1 2, pNd f1 2, w) :: arcs2
          s8SpliceArcs { baseNet with nid := Nat.add c0 4, nodes := nds', commCount := Nat.add baseNet.commCount 1 } acs'
      | .L, .K =>
        let h := baseNet.nid; let x := Nat.add h 1; let y := Nat.add h 2
        let nds' := ⟨y, .K, paId⟩ :: ⟨x, .H, paId⟩ :: ⟨h, .L, paId⟩ :: baseNet.nodes
        let acs' := (pNd h 0, r1, w) :: (l1, pNd x 0, paId) :: (l2, pNd y 0, paId) ::
                    (pNd x 1, pNd h 1, paId) :: (pNd y 1, pNd h 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := nds' } acs'
      | .H, _ => s8SpawnH baseNet arcs2 l1 r1 r2 b wb w
      | .P, .K =>
        let h := baseNet.nid; let g := Nat.add h 1; let v := Nat.add h 2
        let nds' := ⟨v, .P, wa⟩ :: ⟨g, .K, paId⟩ :: ⟨h, .K, paId⟩ :: baseNet.nodes
        let acs' := (l1, pNd h 0, paId) :: (l2, pNd g 0, paId) :: (pNd v 0, r1, w) ::
                    (pNd h 1, pNd v 1, paId) :: (pNd g 1, pNd v 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := Nat.add h 3, nodes := nds' } acs'
      | .P, .A =>
        let v := paComp wa w
        let c0 := baseNet.nid; let c1 := Nat.add c0 1; let f0 := Nat.add c0 2; let f1 := Nat.add c0 3
        let nds' := ⟨f1, .P, v⟩ :: ⟨f0, .N, v⟩ :: ⟨c1, .A, paId⟩ :: ⟨c0, .A, paId⟩ :: baseNet.nodes
        let acs' :=
          (l1, pNd c0 0, w) :: (l2, pNd c1 0, w) ::
          (pNd f0 0, r1, paId) :: (pNd f1 0, r2, paId) ::
          (pNd c0 1, pNd f0 1, paId) :: (pNd c0 2, pNd f1 1, paId) ::
          (pNd c1 1, pNd f0 2, paId) :: (pNd c1 2, pNd f1 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := Nat.add c0 4, nodes := nds' } acs'
      | .L, .N =>
        let v := paComp paXInv (paLift (paComp wb (paInv w)))
        let c0 := baseNet.nid; let c1 := Nat.add c0 1; let f0 := Nat.add c0 2; let f1 := Nat.add c0 3
        let nds' := ⟨f1, .N, v⟩ :: ⟨f0, .P, v⟩ :: ⟨c1, .L, paId⟩ :: ⟨c0, .L, paId⟩ :: baseNet.nodes
        let acs' :=
          (pNd c0 0, r1, w) :: (pNd c1 0, r2, w) ::
          (l1, pNd f0 0, paId) :: (l2, pNd f1 0, paId) ::
          (pNd f0 1, pNd c0 1, paId) :: (pNd f0 2, pNd c1 1, paId) ::
          (pNd f1 1, pNd c0 2, paId) :: (pNd f1 2, pNd c1 2, paId) :: arcs2
        s8SpliceArcs { baseNet with nid := Nat.add c0 4, nodes := nds' } acs'
      | _, _ => baseNet
    | none => { net with todo := todoRest, todoBack := tb }
  | _, _ => { net with todo := todoRest, todoBack := tb }

def s8Step (betaFree : Bool) (net : S8Net) : Option S8Net :=
  match net.todo with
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

def s8HeadTodo (net : S8Net) : Option (Nat × Nat) :=
  match net.todo with
  | p :: _ => some p
  | [] =>
    match net.todoBack.reverse with
    | p :: _ => some p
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
          some (net.todo.isEmpty && net.todoBack.isEmpty, net.commCount,
                (paEval wr p1, paEval wr p2, paEval wr p3, paEval wr p4),
                (paEval wl p1, paEval wl p2, paEval wl p3, paEval wl p4))
        else none
      | _, _ => none
    else none
  | _ => none

def utI : UTTerm := .lam (.var 0)
def utD : UTTerm := .lam (.app (.var 0) (.var 0))
def utK : UTTerm := .lam (.lam (.var 1))
def utC4 : UTTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.app (.var 1) (.app (.var 1) (.var 0))))))
def utD_KII : UTTerm := .app utD (.app (.app utK utI) utI)
def utRegimeBMin : UTTerm := utD_KII
def utC4_D_I : UTTerm := .app (.app utC4 utD) utI
def utS509_Kx_I : UTTerm :=
  .lam (.app (.app (.app (.lam (.lam (.app (.var 1) (.app (.var 1) (.var 0)))))
    (.lam (.lam (.app (.var 1) (.app (.lam (.app (.var 0) (.var 0))) (.lam (.var 1)))))))
    (.app (.lam (.lam (.var 1))) (.var 0))) (.lam (.var 0)))

def s8RunNBSingleL (t : UTTerm) (n : Nat) (pts : Dyad × Dyad × Dyad × Dyad) :=
  (s8Run false n (s8CompileNet t)).bind (s8SingleLInspect pts)

def s8RunBFSingleL (t : UTTerm) (n : Nat) (pts : Dyad × Dyad × Dyad × Dyad) :=
  (s8Run true n (s8CompileNet t)).bind (s8SingleLInspect pts)

def s8RunBothSingleL (t : UTTerm) (n : Nat) (pts : Dyad × Dyad × Dyad × Dyad) :=
  let net0 := s8CompileNet t
  ((s8Run false n net0).bind (s8SingleLInspect pts),
   (s8Run true n net0).bind (s8SingleLInspect pts))

def s8HeadBetaRegimeBInspect (betaFree : Bool) (net : S8Net) :
    Option (Nat × Nat × PAHomeo × PAHomeo × Dyad × Dyad × Dyad × Dyad × Dyad) :=
  match s8HeadTodo net with
  | some (i, j) =>
    match s8LookupNode net.nodes i, s8LookupNode net.nodes j,
          s8LookupMate net.mates (pNd i 0), s8LookupMate net.mates (pNd j 2) with
    | some ni, some nj, some (_, w), some (a2dst, wa2) =>
      if S8Tag.beq ni.tag .L && S8Tag.beq nj.tag .A && pIsNd0 a2dst then
        match s8LookupNode net.nodes (pNdId a2dst) with
        | some nn =>
          if S8Tag.beq nn.tag .N then
            let hiN := paEval nn.fw Dyad.one
            let a2Hi := paEval (paInv wa2) hiN
            let B := if betaFree then paBridge w false else paBridge w (Dyad.le (paEval w Dyad.one) Dyad.one)
            let cut := paEval B Dyad.one
            let tHi := paEval B (Dyad.add Dyad.one (paEval (paInv w) a2Hi))
            let n0Lo := paEval wa2 cut
            let n0Hi := paEval wa2 tHi
            some (i, j, w, wa2, a2Hi, cut, tHi, n0Lo, n0Hi)
          else none
        | none => none
      else none
    | _, _, _, _ => none
  | none => none

def s8RunSinglePassRegimeBNF (betaFree : Bool) (t : UTTerm) (stB stNF : Nat) :=
  let net0 := s8CompileNet t
  match s8Run betaFree stB net0 with
  | none => none
  | some nB =>
    match s8Run betaFree stNF nB with
    | none => none
    | some nF =>
      some (s8HeadBetaRegimeBInspect betaFree nB,
            s8SingleLInspect (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) nF)

def s8RunBothRegimeBNF (t : UTTerm) (stB stNF : Nat) :=
  (s8RunSinglePassRegimeBNF false t stB stNF, s8RunSinglePassRegimeBNF true t stB stNF)


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 400000 in
private theorem utRegimeBMin_nb_cert :
    s8RunSinglePassRegimeBNF false utRegimeBMin 2 8 =
      some (some (3, 9, paX, paXInv, Dyad.half, Dyad.quarter, Dyad.half, Dyad.half, Dyad.one),
            some (true, 0,
                  (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
                  (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one))) := by rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 400000 in
private theorem utRegimeBMin_bf_cert :
    s8RunSinglePassRegimeBNF true utRegimeBMin 2 8 =
      some (some (3, 9, paX, paXInv, Dyad.half, Dyad.half, ⟨3, 2⟩, Dyad.one, ⟨3, 1⟩),
            some (true, 0,
                  (⟨1, 5⟩, Dyad.eighth, Dyad.quarter, Dyad.one),
                  (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one))) := by rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 800000 in
private theorem utS509_Kx_I_nb_cert :
    s8RunNBSingleL utS509_Kx_I 33 (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) =
      some (true, 1,
            (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
            (⟨1, 8⟩, ⟨1, 6⟩, Dyad.half, Dyad.one)) := by rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 800000 in
private theorem utS509_Kx_I_bf_cert :
    s8RunBFSingleL utS509_Kx_I 33 (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) =
      some (true, 1,
            (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
            (⟨1, 5⟩, Dyad.eighth, ⟨3, 2⟩, Dyad.one)) := by rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 800000 in
private theorem utC4_D_I_nb_cert :
    s8RunSinglePassRegimeBNF false utC4_D_I 8 27 =
      some (some (24, 3,
                  [(some Dyad.half, 2), (some Dyad.half, 1), (none, 0)],
                  [(some Dyad.half, 1), (some Dyad.half, -1), (some Dyad.one, -2), (some Dyad.one, -1), (none, 0)],
                  Dyad.half, Dyad.half, ⟨3, 2⟩, Dyad.one, ⟨9, 3⟩),
            some (true, 3,
                  (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
                  (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one))) := by rfl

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

theorem PosRat.half_two : PosRat.half PosRat.two = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.half_one : PosRat.half PosRat.one = PosRat.halfOne := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.double_halfOne : PosRat.double PosRat.halfOne = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := by apply Quotient.sound; change _ = _; decide
theorem PosRat.subOne_two : PosRat.subOne PosRat.two = PosRat.one := by apply Quotient.sound; change _ = _; decide
theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by change decide (2 * 1 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_lt_one : PosRat.halfOne < PosRat.one := by change decide (1 * 2 ≤ 1 * 1) = false; decide
theorem PosRat.halfOne_le_one : PosRat.halfOne ≤ PosRat.one := PosRat.le_of_lt PosRat.halfOne_lt_one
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

def dupLamFan (wb w : PosHomeo) : PosHomeo :=
  PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))

def betaFreeBridge (w : PosHomeo) : PosHomeo :=
  PosHomeo.comp (liftHomeo w) genX

def nativeBetaBridge (w : PosHomeo) : PosHomeo :=
  if w.fwd PosRat.one ≤ PosRat.one then PosHomeo.comp genX w else betaFreeBridge w

def genKII : PosHomeo :=
  PosHomeo.comp (PosHomeo.comp (iterateHomeo genx 2) (liftHomeo genX)) genX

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
theorem isExpanding_id : IsExpanding PosHomeo.id := fun _ => PosRat.le_refl _
theorem isExpanding_genx : IsExpanding genx := genx_ge_id
theorem isExpanding_comp {u v : PosHomeo} (hu : IsExpanding u) (hv : IsExpanding v) :
    IsExpanding (PosHomeo.comp u v) := fun t => PosRat.le_trans (hu t) (hv (u.fwd t))
theorem isExpanding_iterate {w : PosHomeo} (hw : IsExpanding w) (k : Nat) :
    IsExpanding (iterateHomeo w k) := by
  induction k with | zero => exact isExpanding_id | succ _ ih => exact isExpanding_comp ih hw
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

theorem popCtx_mapCtx (w : PosHomeo) {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx I b c c') : PopCtx (mapIntv w I) b (mapCtx w c) (mapCtx w c') := by
  induction h with
  | here rest => exact PopCtx.here (mapCtx w rest)
  | skip J b' hdisj _ ih =>
    exact PopCtx.skip (mapIntv w J) b' ((mapIntv_disjoint_iff w I J).mpr hdisj) ih

theorem popCtx_shiftUpCtx {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx I b c c') : PopCtx (shiftUpIntv I) b (shiftUpCtx c) (shiftUpCtx c') := by
  induction h with
  | here rest => exact PopCtx.here (shiftUpCtx rest)
  | skip J b' hdisj _ ih =>
    exact PopCtx.skip (shiftUpIntv J) b' ((shiftUpIntv_disjoint_iff I J).mpr hdisj) ih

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

theorem shiftUpCtxIter_allGeOne (k : Nat) (c : Ctx) : AllGeOne (shiftUpCtxIter (k + 1) c) :=
  shiftUpCtx_allGeOne (shiftUpCtxIter k c)

theorem shiftUpCtxIter_allIntvWF (k : Nat) {c : Ctx} (hwf : AllIntvWF c) : AllIntvWF (shiftUpCtxIter k c) := by
  induction k with | zero => exact hwf | succ _ ih => exact shiftUpCtx_allIntvWF ih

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

theorem subIntvBetaCtx_allIntvWF (B w : PosHomeo) {c : Ctx} (hwf : AllIntvWF c) :
    AllIntvWF (subIntvBetaCtx B w c) :=
  mapCtx_allIntvWF B (shiftUpCtx_allIntvWF (mapCtx_allIntvWF w.inv hwf))

theorem popCtx_subIntvBetaCtx (B w : PosHomeo) {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx I b c c') :
    PopCtx (subIntvBetaMap B w I) b (subIntvBetaCtx B w c) (subIntvBetaCtx B w c') :=
  popCtx_mapCtx B (popCtx_shiftUpCtx (popCtx_mapCtx w.inv h))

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

theorem h1Ok_of_pointwiseEq {u v : PosHomeo} (heq : PointwiseEq u v) (hu : H1Ok u) : H1Ok v := by
  refine ⟨fun t ht => by rw [← heq t]; exact hu.1 t ht, ?_⟩
  rcases hu.2 with hid | ⟨r, hge, a, har, hlt⟩
  · left; intro t; rw [← heq t]; exact hid t
  · right; exact ⟨r, fun t ht => by rw [← heq t]; exact hge t ht, a, har, fun t h1 h2 => by rw [← heq t]; exact hlt t h1 h2⟩

theorem h1Ok_id : H1Ok PosHomeo.id := ⟨fun _ _ => rfl, Or.inl (fun _ => rfl)⟩

theorem h1Ok_comp {u v : PosHomeo} (hu : H1Ok u) (hv : H1Ok v) : H1Ok (PosHomeo.comp u v) :=
  ⟨comp_fixesGeOne hu.1 hv.1, rightmostLe_comp_id hu.2 hv.2⟩

theorem h1Ok_ne_genKII {w : PosHomeo} (hw : H1Ok w) : ¬ PointwiseEq w genKII := by
  intro heq
  exact theorem_nbDiscardLow_vs_bfDiscard_asymmetry.2.2.2 (h1Ok_of_pointwiseEq heq hw).2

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

private theorem contractSockets4Op_h1Gauge (ws : List OpWire) (G : PortEndpoint → SpineGauge)
    (hws : ∀ e ∈ ws, H1GaugeRel (G e.src) (G e.dst) e.weight) :
    ∀ e ∈ contractSockets4Op ws, H1GaugeRel (G e.src) (G e.dst) e.weight :=
  contractSockets4Op_rel ws
    (fun a b w => H1GaugeRel (G a) (G b) w)
    (fun _ _ _ _ _ h1 h2 => h1GaugeRel_trans h1 h2) hws


/-! ============================================================================
    SECTION 3D (SPRINT 63D — ASSAULT 1):
      CLOSING REGIME B (`a2_hi < 1` HIGH-SLACK) INSIDE `HasSubIntvSlackCtx`
      UNIFYING REGIME A + REGIME B = 100% OF ALL `low_dl0_at_A2` NON-LINEAR `beta`!
      100% CONSTRUCTIVE (`propext` + `Quot.sound` ONLY — ZERO CHOICE POSTULATE!)
    ============================================================================ -/

/-! ### Part 3D.1: `HighSlackIntv`, `SubIntvOrHighSlack`, `conjBetaMap`, & Universal Regime B Laws -/

/-- **REGIME B HIGH-SLACK INTERVAL RELATION (`HighSlackIntv J I fl`)**:
    When an external `dl = 0` fan `I = (0, hi]` enters `beta` in Regime B (`a2_hi < 1`) across a
    high-slack port (`fl = portFloor slack ≥ 2`), its transformed interval `J = (b, hi']` sits
    strictly right of `I.hi` (`I.hi ≤ b`) and strictly below the exact integer port floor `fl` (`hi' < fl`)! -/
def HighSlackIntv (J I : FanIntv) (fl : PosRat) : Prop :=
  J.WF ∧ ∃ b : PosRat, J.lo = some b ∧ I.hi ≤ b ∧ J.hi < fl

/-- **UNIFIED REGIME A + REGIME B FAN INTERVAL RELATION (`SubIntvOrHighSlack J I fl`)**:
    Unifies:
      - **Regime A (`SubIntv J I`)**: right-anchored dyadic sub-interval `J ⊆ I` (`J.hi = I.hi`), AND
      - **Regime B (`HighSlackIntv J I fl`)**: high-slack shifted interval `I.hi ≤ J.lo < J.hi < fl`! -/
def SubIntvOrHighSlack (J I : FanIntv) (fl : PosRat) : Prop :=
  SubIntv J I ∨ HighSlackIntv J I fl

theorem subIntvOrHighSlack_of_subIntv {J I : FanIntv} {fl : PosRat} (h : SubIntv J I) :
    SubIntvOrHighSlack J I fl := Or.inl h

theorem subIntvOrHighSlack_wf {J I : FanIntv} {fl : PosRat} (h : SubIntvOrHighSlack J I fl) : J.WF :=
  h.elim (fun hA => hA.1) (fun hB => hB.1)

theorem highSlackIntv_mapIntv (w : PosHomeo) {J I : FanIntv} {fl : PosRat}
    (h : HighSlackIntv J I fl) : HighSlackIntv (mapIntv w J) (mapIntv w I) (w.fwd fl) := by
  rcases h with ⟨hwf, b, hlo, hle, hlt⟩
  refine ⟨mapIntv_wf w hwf, w.fwd b, ?_, w.mono hle, w.strictMono hlt⟩
  simp [mapIntv, hlo]

theorem highSlackIntv_bwdIntv (w : PosHomeo) {J I : FanIntv} {fl : PosRat}
    (h : HighSlackIntv J I fl) : HighSlackIntv (bwdIntv w J) (bwdIntv w I) (w.bwd fl) :=
  highSlackIntv_mapIntv w.inv h

theorem highSlackIntv_shiftUpIntv {J I : FanIntv} {fl : PosRat}
    (h : HighSlackIntv J I fl) :
    HighSlackIntv (shiftUpIntv J) (shiftUpIntv I) (PosRat.addNat 1 fl) := by
  rcases h with ⟨hwf, b, hlo, hle, hlt⟩
  refine ⟨shiftUpIntv_wf hwf, PosRat.addNat 1 b, ?_, (PosRat.addNat_le_addNat 1).mpr hle,
          (PosRat.addNat_lt_addNat 1).mpr hlt⟩
  simp [shiftUpIntv, hlo]

theorem subIntvOrHighSlack_mapIntv (w : PosHomeo) {J I : FanIntv} {fl : PosRat}
    (h : SubIntvOrHighSlack J I fl) :
    SubIntvOrHighSlack (mapIntv w J) (mapIntv w I) (w.fwd fl) :=
  h.elim (fun hA => Or.inl (subIntv_mapIntv w hA)) (fun hB => Or.inr (highSlackIntv_mapIntv w hB))

theorem subIntvOrHighSlack_bwdIntv (w : PosHomeo) {J I : FanIntv} {fl : PosRat}
    (h : SubIntvOrHighSlack J I fl) :
    SubIntvOrHighSlack (bwdIntv w J) (bwdIntv w I) (w.bwd fl) :=
  subIntvOrHighSlack_mapIntv w.inv h

theorem subIntvOrHighSlack_shiftUpIntv {J I : FanIntv} {fl : PosRat}
    (h : SubIntvOrHighSlack J I fl) :
    SubIntvOrHighSlack (shiftUpIntv J) (shiftUpIntv I) (PosRat.addNat 1 fl) :=
  h.elim (fun hA => Or.inl (subIntv_shiftUpIntv hA)) (fun hB => Or.inr (highSlackIntv_shiftUpIntv hB))

theorem highSlackIntv_mono_sub {K J I : FanIntv} {fl : PosRat}
    (h1 : HighSlackIntv K J fl) (h2 : SubIntv J I) : HighSlackIntv K I fl := by
  rcases h1 with ⟨hwf, b, hlo, hle, hlt⟩
  exact ⟨hwf, b, hlo, h2.2.1 ▸ hle, hlt⟩

/-- **CONJUGATED `beta` TRANSPORT MAP (`conjBetaMap p B w`)**:
    Transports an interval `J` at any node in `inOut` reached from `A.2` via path weight `p`:
    `conjBetaMap p B w J = mapIntv p (subIntvBetaMap B w (bwdIntv p J))`!
    Eliminates any commutativity assumption on `wa2` (handling `wa2 = genx`, `x[XX]`, `xx`, etc.!). -/
def conjBetaMap (p B w : PosHomeo) (I : FanIntv) : FanIntv :=
  mapIntv p (subIntvBetaMap B w (bwdIntv p I))

def conjBetaCtx (p B w : PosHomeo) (c : Ctx) : Ctx :=
  mapCtx p (subIntvBetaCtx B w (mapCtx p.inv c))

def conjBetaOracle (p B w : PosHomeo) (σ : CtxOracle) : CtxOracle :=
  mapOracle p.inv (subIntvBetaOracle B w (mapOracle p σ))

theorem conjBetaMap_id (B w : PosHomeo) (I : FanIntv) :
    conjBetaMap PosHomeo.id B w I = subIntvBetaMap B w I := by
  unfold conjBetaMap bwdIntv
  rw [show mapIntv PosHomeo.id.inv I = I from mapIntv_id I, mapIntv_id]

theorem conjBetaCtx_id (B w : PosHomeo) (c : Ctx) :
    conjBetaCtx PosHomeo.id B w c = subIntvBetaCtx B w c := by
  unfold conjBetaCtx
  rw [show mapCtx PosHomeo.id.inv c = c from mapCtx_id c, mapCtx_id]

theorem conjBetaMap_wf (p B w : PosHomeo) {I : FanIntv} (hwf : I.WF) :
    (conjBetaMap p B w I).WF :=
  mapIntv_wf p (subIntvBetaMap_wf B w (mapIntv_wf p.inv hwf))

theorem conjBetaCtx_allIntvWF (p B w : PosHomeo) {c : Ctx} (hwf : AllIntvWF c) :
    AllIntvWF (conjBetaCtx p B w c) :=
  mapCtx_allIntvWF p (subIntvBetaCtx_allIntvWF B w (mapCtx_allIntvWF p.inv hwf))

theorem disjSwapClosed_conjBetaCtx_img (p B w : PosHomeo) {S : Ctx → Prop} (hS : DisjSwapClosed S) :
    DisjSwapClosed (fun c => ∃ c0, S c0 ∧ c = conjBetaCtx p B w c0) := by
  have h1 : DisjSwapClosed (fun c => S (mapCtx p c)) := disjSwapClosed_mapCtx p hS
  have h2 := disjSwapClosed_subIntvBetaCtx_img B w h1
  have h3 : DisjSwapClosed (fun c => ∃ c1, S (mapCtx p c1) ∧ mapCtx p.inv c = subIntvBetaCtx B w c1) :=
    disjSwapClosed_mapCtx p.inv h2
  intro a d I J b1 b2 hdisj ⟨c0, hc0, heq⟩
  have hpre : ∃ c1, S (mapCtx p c1) ∧ mapCtx p.inv (a ++ (I, b1) :: (J, b2) :: d) = subIntvBetaCtx B w c1 := by
    refine ⟨mapCtx p.inv c0, by rw [mapCtx_fwd_bwd]; exact hc0, ?_⟩
    rw [heq]; unfold conjBetaCtx; rw [mapCtx_bwd_fwd]
  obtain ⟨c1, hc1, hmap⟩ := h3 a d I J b1 b2 hdisj hpre
  refine ⟨mapCtx p c1, hc1, ?_⟩
  have h4 := congrArg (mapCtx p) hmap
  rw [mapCtx_fwd_bwd] at h4
  unfold conjBetaCtx; rw [mapCtx_bwd_fwd]; exact h4

theorem popCtx_conjBetaCtx (p B w : PosHomeo) {I : FanIntv} {b : Bool} {c c' : Ctx}
    (h : PopCtx I b c c') :
    PopCtx (conjBetaMap p B w I) b (conjBetaCtx p B w c) (conjBetaCtx p B w c') :=
  popCtx_mapCtx p (popCtx_subIntvBetaCtx B w (popCtx_mapCtx p.inv h))

theorem popCtx_conjBetaCtx_back (p B w : PosHomeo) {I : FanIntv} {b : Bool} {c c1 : Ctx}
    (h : PopCtx (conjBetaMap p B w I) b c (conjBetaCtx p B w c1)) :
    ∃ c0 : Ctx, c = conjBetaCtx p B w c0 ∧ PopCtx I b c0 c1 := by
  have h1 := popCtx_mapCtx p.inv h
  unfold conjBetaMap conjBetaCtx at h1
  rw [show mapIntv p.inv (mapIntv p (subIntvBetaMap B w (bwdIntv p I))) = subIntvBetaMap B w (bwdIntv p I) from bwdIntv_mapIntv p _,
      mapCtx_bwd_fwd] at h1
  obtain ⟨s0, hs0, h2⟩ := popCtx_subIntvBetaCtx_back B w h1
  have h3 := popCtx_mapCtx p h2
  rw [show mapIntv p (bwdIntv p I) = I from mapIntv_bwdIntv p I, mapCtx_fwd_bwd] at h3
  have hc : c = conjBetaCtx p B w (mapCtx p s0) := by
    have h4 := congrArg (mapCtx p) hs0
    rw [mapCtx_fwd_bwd] at h4
    unfold conjBetaCtx; rw [mapCtx_bwd_fwd]; exact h4
  exact ⟨mapCtx p s0, hc, h3⟩

theorem consistentWith_conjBetaCtx (p B w : PosHomeo) (σ : CtxOracle) (c : Ctx) :
    ConsistentWith (conjBetaOracle p B w σ) c ↔ ConsistentWith σ (conjBetaCtx p B w c) := by
  unfold conjBetaOracle conjBetaCtx
  rw [consistentWith_mapCtx p.inv, consistentWith_subIntvBetaCtx B w, consistentWith_mapCtx p]

def HomeoEq (u v : PosHomeo) : Prop := ∀ t : PosRat, u.fwd t = v.fwd t

theorem mapIntv_of_homeoEq {u v : PosHomeo} (heq : HomeoEq u v) (I : FanIntv) :
    mapIntv u I = mapIntv v I := by
  cases I with
  | mk lo hi =>
    cases lo with
    | none => simp [mapIntv, heq hi]
    | some b => simp [mapIntv, heq b, heq hi]

theorem mapCtx_of_homeoEq {u v : PosHomeo} (heq : HomeoEq u v) (c : Ctx) :
    mapCtx u c = mapCtx v c := by
  induction c with
  | nil => rfl
  | cons p r ih =>
    rcases p with ⟨I, b⟩
    change (mapIntv u I, b) :: mapCtx u r = (mapIntv v I, b) :: mapCtx v r
    rw [mapIntv_of_homeoEq heq I, ih]

theorem homeoEq_inv {u v : PosHomeo} (heq : HomeoEq u v) : HomeoEq u.inv v.inv := by
  intro t
  change u.bwd t = v.bwd t
  have h : u.fwd (u.bwd t) = u.fwd (v.bwd t) := by rw [u.fwd_bwd, heq (v.bwd t), v.fwd_bwd]
  have h2 := congrArg u.bwd h; rwa [u.bwd_fwd, u.bwd_fwd] at h2

theorem mapCtx_conjBetaCtx_comp (p1 p2 we B w : PosHomeo)
    (hpath : HomeoEq (PosHomeo.comp p1 we) p2) (c0 : Ctx) :
    mapCtx we (conjBetaCtx p1 B w c0) = conjBetaCtx p2 B w (mapCtx we c0) := by
  unfold conjBetaCtx
  rw [← mapCtx_comp]
  have hL : mapCtx (PosHomeo.comp p1 we) (subIntvBetaCtx B w (mapCtx p1.inv c0)) =
            mapCtx p2 (subIntvBetaCtx B w (mapCtx p1.inv c0)) := mapCtx_of_homeoEq hpath _
  rw [hL]
  have hR : mapCtx p2.inv (mapCtx we c0) = mapCtx p1.inv c0 := by
    rw [← mapCtx_comp]
    apply mapCtx_of_homeoEq
    intro t
    change p2.bwd (we.fwd t) = p1.bwd t
    have h : p2.fwd (p2.bwd (we.fwd t)) = p2.fwd (p1.bwd t) := by
      rw [p2.fwd_bwd, ← hpath (p1.bwd t)]
      change we.fwd t = we.fwd (p1.fwd (p1.bwd t))
      rw [p1.fwd_bwd]
    have h2 := congrArg p2.bwd h; rwa [p2.bwd_fwd, p2.bwd_fwd] at h2
  rw [hR]

/-- **NATIVE-BETA SUBCASE B1 RIGHT-ANCHOR LAW**:
    Under `nativeBetaBridge`, whenever `w(1) ≤ 1` and `w(1) ≤ I.hi < 1` (e.g., `D (K I I)` Step 2
    where `w = genX`, `w(1) = 1/2 = I.hi`!), `subIntvBetaMap (nativeBetaBridge w) w I` STILL
    fixes `I.hi` identically (`B(1 + w⁻¹(I.hi)) = I.hi`), giving exact right-anchored `SubIntv T I`! -/
theorem nativeBetaBridge_regimeB1_rightAnchor (w : PosHomeo) (s : PosRat)
    (hw1 : w.fwd PosRat.one ≤ PosRat.one) (hs : w.fwd PosRat.one ≤ s) :
    (nativeBetaBridge w).fwd (PosRat.addNat 1 (w.bwd s)) = s := by
  unfold nativeBetaBridge
  rw [if_pos hw1]
  have h1 : PosRat.one ≤ w.bwd s := by
    have hm := w.bwd_mono hs; rwa [w.bwd_fwd] at hm
  change w.fwd (genX.fwd (PosRat.addNat 1 (w.bwd s))) = s
  rw [genX_eval_addNat_one h1, w.fwd_bwd]

/-- **SECTION 3D HEADLINE 1 (`theorem_subIntvBetaMap_regimeB_universal`)**:
    UNIVERSAL REGIME A + REGIME B `subIntvBetaMap` / `conjBetaMap` TRANSPORT LAW
    (FOR BOTH `betaFreeBridge` AND `nativeBetaBridge`!):
    For ANY bridge `bridgeOf` satisfying `BridgeExactShift`, `BridgeSubOne`, `BridgeSubIntvShift`,
    `BridgeStrictSubOne`, ANY `k w`, ANY `I : FanIntv` (`I.WF`), ANY port floor `fl` (`1 ≤ fl`):
      1. **Regime A (`1 ≤ I.hi`)**: `SubIntv T I` (`SubIntvOrHighSlack T I fl`);
      2. **Regime B (`I.hi < 1`)**:
         - `I.hi ≤ T.hi ∧ T.hi < 1 ∧ T.hi < fl`;
         - **Subcase B1 (`B(1 + w⁻¹(I.hi)) = I.hi`)**: `SubIntv T I` (exact right-anchored sub-interval!);
         - **Subcase B2 (`I.hi ≤ B(1)`)**: `HighSlackIntv T I fl` (strictly right of `I.hi`, strictly `< fl`!);
      3. **Conjugated transport along ANY wire `p : PosHomeo` (`p(flA) = flN`, `1 ≤ flA`)**:
         If `J ⊆ I_N` and `I_A := bwdIntv p J` is in Regime A OR Regime B (Subcase B1 or B2), then
         `SubIntvOrHighSlack (conjBetaMap p B w J) I_N flN`!
      4. **Barrier-safe `lo` bound**: if `I_A.lo = none`, `B(1) ≤ I_A.hi`, and `J.hi ≤ 1`, then
         `(conjBetaMap p B w J).lo = some (p.fwd (B.fwd 1))` with `p.fwd (B.fwd 1) ≤ 1`! -/
theorem theorem_subIntvBetaMap_regimeB_universal
    (bridgeOf : Nat → PosHomeo → PosHomeo)
    (hBr : BridgeExactShift bridgeOf) (hSub : BridgeSubOne bridgeOf)
    (hShift : BridgeSubIntvShift bridgeOf) (hStrict : BridgeStrictSubOne bridgeOf)
    (k : Nat) (w : PosHomeo) (I : FanIntv) (hwf : I.WF) (fl : PosRat) (hfl1 : PosRat.one ≤ fl) :
    let B := bridgeOf k w
    let T := subIntvBetaMap B w I
    (PosRat.one ≤ I.hi → SubIntvOrHighSlack T I fl) ∧
    (I.hi < PosRat.one →
      I.hi ≤ T.hi ∧ T.hi < PosRat.one ∧ T.hi < fl ∧
      (B.fwd (PosRat.addNat 1 (w.bwd I.hi)) = I.hi → SubIntv T I) ∧
      (I.hi ≤ B.fwd PosRat.one → HighSlackIntv T I fl)) ∧
    (∀ (p : PosHomeo) (J I_N : FanIntv) (flN : PosRat),
      SubIntv J I_N → bwdIntv p J = I → p.fwd fl = flN →
      (PosRat.one ≤ I.hi ∨ B.fwd (PosRat.addNat 1 (w.bwd I.hi)) = I.hi ∨ (I.hi < PosRat.one ∧ I.hi ≤ B.fwd PosRat.one)) →
      SubIntvOrHighSlack (conjBetaMap p B w J) I_N flN) ∧
    (∀ (p : PosHomeo) (J : FanIntv),
      bwdIntv p J = I → I.lo = none → B.fwd PosRat.one ≤ I.hi → J.hi ≤ PosRat.one →
      (conjBetaMap p B w J).lo = some (p.fwd (B.fwd PosRat.one)) ∧ p.fwd (B.fwd PosRat.one) ≤ PosRat.one) := by
  intro B T
  have hU := theorem_subIntvBetaMap_universal bridgeOf hBr hSub hShift hStrict k w I hwf
  have hRegA : PosRat.one ≤ I.hi → SubIntvOrHighSlack T I fl :=
    fun h1 => Or.inl (hU.2.2.2.2.1 h1)
  have hRegB : I.hi < PosRat.one →
      I.hi ≤ T.hi ∧ T.hi < PosRat.one ∧ T.hi < fl ∧
      (B.fwd (PosRat.addNat 1 (w.bwd I.hi)) = I.hi → SubIntv T I) ∧
      (I.hi ≤ B.fwd PosRat.one → HighSlackIntv T I fl) := by
    intro hlt1
    have hhi_le : I.hi ≤ T.hi := by
      have hs := hShift k w (w.bwd I.hi); rw [w.fwd_bwd] at hs; exact hs
    have hhi_lt1 : T.hi < PosRat.one := by
      have hwa : w.fwd (w.bwd I.hi) < PosRat.one := by rwa [w.fwd_bwd]
      exact hStrict k w (w.bwd I.hi) hwa
    have hhi_lt_fl : T.hi < fl := PosRat.lt_of_lt_of_le hhi_lt1 hfl1
    refine ⟨hhi_le, hhi_lt1, hhi_lt_fl, ?_, ?_⟩
    · intro hfix
      refine ⟨hU.1, hfix, ?_⟩
      cases hIlo : I.lo with
      | none => trivial
      | some a =>
        have hsh := hShift k w (w.bwd a); rw [w.fwd_bwd] at hsh
        simpa [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, hIlo] using hsh
    · intro hleB1
      obtain ⟨b', hb'lo, hb'ge⟩ := hU.2.1
      exact ⟨hU.1, b', hb'lo, PosRat.le_trans hleB1 hb'ge, hhi_lt_fl⟩
  refine ⟨hRegA, hRegB, ?_, ?_⟩
  · intro p J I_N flN hSubJ hbwd hpf hcases
    have hJeq : J = mapIntv p I := by rw [← hbwd, mapIntv_bwdIntv]
    have hT_ok : SubIntvOrHighSlack T I fl := by
      rcases hcases with h1 | hfix | ⟨hlt1, hleB1⟩
      · exact hRegA h1
      · refine Or.inl ⟨hU.1, hfix, ?_⟩
        cases hIlo : I.lo with
        | none => trivial
        | some a =>
          have hsh := hShift k w (w.bwd a); rw [w.fwd_bwd] at hsh
          simpa [T, subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, PosHomeo.inv, hIlo] using hsh
      · exact Or.inr ((hRegB hlt1).2.2.2.2 hleB1)
    have hM : SubIntvOrHighSlack (conjBetaMap p B w J) J flN := by
      unfold conjBetaMap; rw [hbwd, ← hpf, hJeq]
      exact subIntvOrHighSlack_mapIntv p hT_ok
    rcases hM with hSub1 | hHigh1
    · exact Or.inl (subIntv_trans hSub1 hSubJ)
    · exact Or.inr (highSlackIntv_mono_sub hHigh1 hSubJ)
  · intro p J hbwd hIlo hB1le hJhi
    have hlo_eq : (conjBetaMap p B w J).lo = some (p.fwd (B.fwd PosRat.one)) := by
      unfold conjBetaMap; rw [hbwd]
      simp [subIntvBetaMap, mapIntv, shiftUpIntv, bwdIntv, hIlo]
    have hJhi_eq : J.hi = p.fwd I.hi := by
      have h1 := congrArg FanIntv.hi (mapIntv_bwdIntv p J)
      rw [hbwd] at h1; exact h1.symm
    exact ⟨hlo_eq, PosRat.le_trans (p.mono hB1le) (hJhi_eq ▸ hJhi)⟩

/-! ### Part 3D.2: Unified `UnifiedSubIntvSlackCtxCert` (`HasUnifiedSubIntvSlackCtx`) & Soundness (BOTH Regimes!) -/

/-- **UNIFIED REGIME A + REGIME B SUB-INTERVAL SLACK CONTEXT CERTIFICATE (`UnifiedSubIntvSlackCtxCert`)**:
    Upgrades `SubIntvSlackCtxCert` by replacing rigid right-anchored `SubIntv` with the exact
    unified Regime A + Regime B relation `SubIntvOrHighSlack (eff nd.id) nd.fanIntv (portFloor slk.slack (.node nd.id .p0))`! -/
structure UnifiedSubIntvSlackCtxCert (net : OpNet) where
  Valid      : PortEndpoint → Ctx → Prop
  eff        : Nat → FanIntv
  slk        : ExactPortSlackCert net
  effOk      : ∀ nd ∈ net.nodes, isFanTag nd.tag →
                 SubIntvOrHighSlack (eff nd.id) nd.fanIntv (portFloor slk.slack (.node nd.id .p0))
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

def HasUnifiedSubIntvSlackCtx (net : OpNet) : Prop := Nonempty (UnifiedSubIntvSlackCtxCert net)

/-- Exact barrier-safety condition for unified Regime A + Regime B certificates:
    `dl ≥ 1` fans remain exact (`eff = fanIntv`), `dl = 0` fans keep `lo ≤ 1` (covering BOTH
    Regime A `lo < 1` AND Regime B `lo = 1`!), and `PosFanWireBetaGeOne` holds! -/
def UnifiedBarrierSafe (net : OpNet) (U : UnifiedSubIntvSlackCtxCert net) : Prop :=
  (∀ nd ∈ net.nodes, isFanTag nd.tag → 1 ≤ nd.dl → U.eff nd.id = nd.fanIntv) ∧
  (∀ nd ∈ net.nodes, nd.tag = .negTag .dupNeg → nd.dl = 0 →
     ∀ b : PosRat, (U.eff nd.id).lo = some b → b ≤ PosRat.one) ∧
  PosFanWireBetaGeOne net

def unified_of_subIntvSlackCtx {net : OpNet} (SC : SubIntvSlackCtxCert net) :
    UnifiedSubIntvSlackCtxCert net where
  Valid := SC.ctx.Valid
  eff := SC.ctx.eff
  slk := SC.slk
  effOk := fun nd hnd ht => Or.inl (SC.ctx.effSub nd hnd ht)
  wfCtx := SC.ctx.wfCtx
  swapClosed := SC.ctx.swapClosed
  wireLaw := SC.ctx.wireLaw
  fanLaw := SC.ctx.fanLaw
  appLaw := SC.ctx.appLaw
  lamLaw := SC.ctx.lamLaw
  realizable := SC.ctx.realizable

theorem theorem_translateOpNet_hasUnifiedSubIntvSlackCtx (ct : ClosedTerm) :
    let net := translateOpNet ct
    OpNetFreshWF net ∧ FanTowerConsistent net ∧ PosFanHasDupLam net ∧
    ∃ U : UnifiedSubIntvSlackCtxCert net, UnifiedBarrierSafe net U := by
  obtain ⟨hW, hT, hP, SC, hSafe⟩ := theorem_translateOpNet_hasSubIntvSlackCtx ct
  exact ⟨hW, hT, hP, unified_of_subIntvSlackCtx SC, hSafe⟩

theorem unifiedSubIntv_eff_disjOrEq {net : OpNet} (U : UnifiedSubIntvSlackCtxCert net)
    {u v : OpNode} {em : OpWire}
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0) :
    mapIntv em.weight (U.eff u.id) = U.eff v.id ∨ IntvDisjoint (mapIntv em.weight (U.eff u.id)) (U.eff v.id) := by
  obtain ⟨c0, _, hc0⟩ := U.realizable u hu .p0 (fun _ _ => false)
  obtain ⟨bu, cu, hpopU, _⟩ := (U.fanLaw u hu (Or.inl hut) c0).mp hc0
  have hcV : U.Valid (.node v.id .p0) (mapCtx em.weight c0) := by
    have hw := (U.wireLaw em hem c0).mp; rw [hsrc, hdst] at hw; exact hw hc0
  obtain ⟨bv, cv, hpopV, _⟩ := (U.fanLaw v hv (Or.inr hvt) (mapCtx em.weight c0)).mp hcV
  exact popCtx_disjOrEq (popCtx_mapCtx em.weight hpopU) hpopV

/-- **SECTION 3D HEADLINE 2 (`theorem_unifiedSubIntvSlackCtx_implies_fanIntervalDisjoint_halfBarrier_dSep`)**:
    EXACT SOUNDNESS OF `UnifiedSubIntvSlackCtxCert` + `UnifiedBarrierSafe` ACROSS BOTH REGIME A AND REGIME B!!
    Even when a `dl = 0` `dupNeg` fan `v` has been shifted into Regime B (`HighSlackIntv`, e.g., `(1, 3/2]`
    or `(1, 9/8]` above `(0, 1]`), EVERY live `P.0 → N.0` wire `(u, v, em)` STILL satisfies:
      1. `FanIntervalDisjoint u v em`;
      2. Whenever `em.weight(u.fanPt) ≠ v.fanPt`, `HalfBarrierScreened ∧ 1 ≤ d_sep_stack ≤ dupLamCount`;
      3. Exact integer port-floor conservation `em.weight(portFloor slack src) = portFloor slack dst ≥ 1`! -/
theorem theorem_unifiedSubIntvSlackCtx_implies_fanIntervalDisjoint_halfBarrier_dSep
    {net : OpNet} (hT : FanTowerConsistent net) (hP : PosFanHasDupLam net)
    (U : UnifiedSubIntvSlackCtxCert net) (hSafe : UnifiedBarrierSafe net U)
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
    (em.weight.fwd (portFloor U.slk.slack em.src) = portFloor U.slk.slack em.dst ∧
     PosRat.one ≤ em.weight.fwd (portFloor U.slk.slack em.src)) := by
  have hde := unifiedSubIntv_eff_disjOrEq U hu hv hem hut hvt hsrc hdst
  have huDl : 1 ≤ u.dl := hP u hu hut
  have huEff : U.eff u.id = u.fanIntv := hSafe.1 u hu (Or.inl hut) huDl
  have hvOk : SubIntvOrHighSlack (U.eff v.id) v.fanIntv (portFloor U.slk.slack (.node v.id .p0)) :=
    U.effOk v hv (Or.inr hvt)
  have hfid : FanIntervalDisjoint u v em := by
    rw [huEff] at hde
    rcases hvOk with hvSub | ⟨hvWF, bvH, hbvH_lo, hbvH_ge, _⟩
    · -- Regime A (`SubIntv (U.eff v.id) v.fanIntv`):
      rcases hde with heq | hdisj
      · left; have hhi := congrArg FanIntv.hi heq; rw [hvSub.2.1] at hhi; exact hhi
      · rcases hdisj with ⟨bv, hbv, hle⟩ | ⟨bu', hbu', hle⟩
        · by_cases hvdl : 1 ≤ v.dl
          · have hvEff : U.eff v.id = v.fanIntv := hSafe.1 v hv (Or.inr hvt) hvdl
            rw [hvEff] at hbv; exact Or.inr (Or.inl ⟨bv, hbv, hle⟩)
          · have hv0 : v.dl = 0 := by omega
            have hbv1 : bv ≤ PosRat.one := hSafe.2.1 v hv hvt hv0 bv hbv
            obtain ⟨bu, hbu, h1bu⟩ := hSafe.2.2 u hu hut em hem hsrc
            have hlt_w : em.weight.fwd bu < em.weight.fwd u.fanPt :=
              em.weight.strictMono (barrierPt_lt_fanPt u.fanWire u.dl hbu)
            exact False.elim (PosRat.lt_irrefl PosRat.one
              (PosRat.lt_of_le_of_lt h1bu (PosRat.lt_of_lt_of_le hlt_w (PosRat.le_trans hle hbv1))))
        · rw [hvSub.2.1] at hle
          cases hbu : u.betaPt with
          | none => simp [mapIntv, OpNode.fanIntv, hbu] at hbu'
          | some bu => simp [mapIntv, OpNode.fanIntv, hbu] at hbu'; subst hbu'; exact Or.inr (Or.inr ⟨bu, hbu, hle⟩)
    · -- **Regime B (`HighSlackIntv (U.eff v.id) v.fanIntv fl`)**:
      rcases hde with heq | hdisj
      · -- Case `mapIntv em.weight u.fanIntv = U.eff v.id`: `em.weight(u.betaPt) = bvH ≥ v.fanPt`!
        have hlo := congrArg FanIntv.lo heq
        rw [hbvH_lo] at hlo
        cases hbu : u.betaPt with
        | none => simp [mapIntv, OpNode.fanIntv, hbu] at hlo
        | some bu =>
          simp [mapIntv, OpNode.fanIntv, hbu] at hlo
          exact Or.inr (Or.inr ⟨bu, hbu, hlo ▸ hbvH_ge⟩)
      · rcases hdisj with ⟨bv, hbv, hle⟩ | ⟨bu', hbu', hle⟩
        · by_cases hvdl : 1 ≤ v.dl
          · have hvEff : U.eff v.id = v.fanIntv := hSafe.1 v hv (Or.inr hvt) hvdl
            rw [hvEff] at hbv; exact Or.inr (Or.inl ⟨bv, hbv, hle⟩)
          · have hv0 : v.dl = 0 := by omega
            have hbv1 : bv ≤ PosRat.one := hSafe.2.1 v hv hvt hv0 bv hbv
            obtain ⟨bu, hbu, h1bu⟩ := hSafe.2.2 u hu hut em hem hsrc
            have hlt_w : em.weight.fwd bu < em.weight.fwd u.fanPt :=
              em.weight.strictMono (barrierPt_lt_fanPt u.fanWire u.dl hbu)
            exact False.elim (PosRat.lt_irrefl PosRat.one
              (PosRat.lt_of_le_of_lt h1bu (PosRat.lt_of_lt_of_le hlt_w (PosRat.le_trans hle hbv1))))
        · -- `v.fanPt ≤ bvH < (U.eff v.id).hi ≤ em.weight(bu)`!
          have hv_lt_hi : v.fanPt ≤ (U.eff v.id).hi :=
            PosRat.le_of_lt (PosRat.lt_of_le_of_lt hbvH_ge (hvWF bvH hbvH_lo))
          cases hbu : u.betaPt with
          | none => simp [mapIntv, OpNode.fanIntv, hbu] at hbu'
          | some bu =>
            simp [mapIntv, OpNode.fanIntv, hbu] at hbu'; subst hbu'
            exact Or.inr (Or.inr ⟨bu, hbu, PosRat.le_trans hv_lt_hi hle⟩)
  refine ⟨hfid, fun hcomm => ?_, U.slk.wireSlack em hem, exactPortSlack_wire_ge_one U.slk hem⟩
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

/-! ### Part 3D.3: `LowDl0AtA2BetaUnified` & `theorem_stepOpNet_lowDl0AtA2Beta_both_regimes_preserves_subIntvSlackCtx`! -/

/-- **UNIFIED REGIME A + REGIME B `low_dl0_at_A2` NON-LINEAR `beta` SPECIFICATION (`LowDl0AtA2BetaUnified`)**:
    Covers **100% OF ALL `low_dl0_at_A2` NON-LINEAR `beta` STEPS**:
      - Arbitrary non-linear `Low` at `u.1` (mapped into `(0, B(1)]`),
      - Arbitrary `inOut` subgraph at `v.2` with arbitrary path weights `outPath id : PosHomeo`
        (handling `wa2 = id`, `genx`, `x[X]`, `x[XX]`, `xx`, etc. via `conjBetaMap`!),
      - Each fan `nd` in `inOut` may operate in **EITHER Regime A** (`1 ≤ I_a2.hi`)
        **OR Regime B Subcase B1** (`B(1 + w⁻¹(I_a2.hi)) = I_a2.hi`, e.g., `D (K I I)` under `NB`!)
        **OR Regime B Subcase B2** (`I_a2.hi < 1 ∧ I_a2.hi ≤ B(1)` with `outPath` conserving `portFloor`,
        e.g., `D (I I)` lifo, `D (K I I)` BF, `utF2I_D`, `C2 D I`, `C4 D I`, `DRD`, `TM215`, `BinSel5`!)!
      - Optional linear argument sub-net `inArg` at `v.1`! -/
structure LowDl0AtA2BetaUnified (net : OpNet) (U : UnifiedSubIntvSlackCtxCert net)
    (bridgeOf : Nat → PosHomeo → PosHomeo) (uid vid : Nat) (w : PosHomeo) where
  inOut      : Nat → Bool
  inArg      : Nat → Bool
  outPath    : Nat → PosHomeo
  notOutU    : inOut uid = false
  notOutV    : inOut vid = false
  notArgU    : inArg uid = false
  notArgV    : inArg vid = false
  disjPart   : ∀ id, inOut id = true → inArg id = false
  outNoLam   : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inOut nd.id = true → nd.tag ≠ .posTag .lam
  outFanSpec : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inOut nd.id = true → isFanTag nd.tag →
                 let B := bridgeOf net.eventClock w
                 let I_a2 := bwdIntv (outPath nd.id) (U.eff nd.id)
                 (outPath nd.id).fwd (portFloor U.slk.slack (.node vid .p2)) = portFloor U.slk.slack (.node nd.id .p0) ∧
                 -- Either already `IntvGeOne` at `A.2` (unchanged!), OR `SubIntv (U.eff nd.id) nd.fanIntv` in Regime A or B:
                 (IntvGeOne I_a2 ∨
                  (SubIntv (U.eff nd.id) nd.fanIntv ∧
                   (PosRat.one ≤ I_a2.hi ∨
                    B.fwd (PosRat.addNat 1 (w.bwd I_a2.hi)) = I_a2.hi ∨
                    (I_a2.hi < PosRat.one ∧ I_a2.hi ≤ B.fwd PosRat.one)))) ∧
                 -- `dl ≥ 1` fans are `IntvGeOne` at `A.2` (exact transport!):
                 (1 ≤ nd.dl → IntvGeOne I_a2) ∧
                 -- `dl = 0` fans preserve `lo ≤ 1` barrier safety across BOTH regimes:
                 (nd.dl = 0 →
                   ((∀ a, I_a2.lo = some a → a < PosRat.one) ∧ (∀ x, x < PosRat.one → (outPath nd.id).fwd x ≤ PosRat.one)) ∨
                   (I_a2.lo = none ∧ B.fwd PosRat.one ≤ I_a2.hi ∧ (U.eff nd.id).hi ≤ PosRat.one))
  relD       : PortEndpoint → Nat
  argNoFan   : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → ¬ isFanTag nd.tag
  argLam     : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → nd.tag = .posTag .lam →
                 relD (.node nd.id .p1) = relD (.node nd.id .p0) + 1 ∧
                 relD (.node nd.id .p2) = relD (.node nd.id .p0) + 1
  argApp     : ∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → inArg nd.id = true → nd.tag = .negTag .app →
                 relD (.node nd.id .p1) = relD (.node nd.id .p0) ∧
                 relD (.node nd.id .p2) = relD (.node nd.id .p0)
  wirePart   : ∀ e ∈ removeMainOpWire uid vid net.wires,
                 let outEp : PortEndpoint → Bool := fun ep => match ep with | .node id _ => inOut id | _ => false
                 let argEp : PortEndpoint → Bool := fun ep => match ep with | .node id _ => inArg id | _ => false
                 let epPath : PortEndpoint → PosHomeo := fun ep => match ep with | .node id _ => outPath id | _ => PosHomeo.id
                 -- Wire leaving `v.2` enters `inOut` with exact path `outPath dst`:
                 (e.src = .node vid .p2 →
                   e.dst ≠ .node uid .p1 ∧ e.dst ≠ .node uid .p2 ∧ e.dst ≠ .node vid .p1 ∧ e.dst ≠ .node vid .p2 ∧
                   outEp e.dst = true ∧ HomeoEq e.weight (epPath e.dst)) ∧
                 e.dst ≠ .node vid .p2 ∧
                 -- Wire entering `v.1` comes from `inArg` at `relD = 0`:
                 (e.dst = .node vid .p1 →
                   e.src ≠ .node uid .p1 ∧ e.src ≠ .node uid .p2 ∧ e.src ≠ .node vid .p1 ∧ e.src ≠ .node vid .p2 ∧
                   argEp e.src = true ∧ relD e.src = 0 ∧
                   ∀ I : FanIntv, I.WF → mapIntv e.weight I = I) ∧
                 e.src ≠ .node vid .p1 ∧
                 -- Other wires preserve `inOut` and `inArg` membership:
                 (e.src ≠ .node vid .p2 → outEp e.src = outEp e.dst) ∧
                 (e.dst ≠ .node vid .p1 → argEp e.src = argEp e.dst) ∧
                 -- Internal `inOut` wires compose `outPath` cleanly:
                 (outEp e.src = true → outEp e.dst = true →
                   HomeoEq (PosHomeo.comp (epPath e.src) e.weight) (epPath e.dst)) ∧
                 -- Internal `inArg` wires transport `shiftUpIntvIter (relD _)` cleanly:
                 (argEp e.src = true → argEp e.dst = true →
                   ∀ I : FanIntv, I.WF →
                     mapIntv e.weight (shiftUpIntvIter (relD e.src) I) = shiftUpIntvIter (relD e.dst) I)

/-- **SECTION 3D HEADLINE 3 (`theorem_stepOpNet_lowDl0AtA2Beta_both_regimes_preserves_subIntvSlackCtx`)**:
    UNIFIED PRESERVATION OF `UnifiedSubIntvSlackCtxCert` + `UnifiedBarrierSafe` ACROSS
    **BOTH REGIME A (`a2_hi ≥ 1`) AND REGIME B (`a2_hi < 1`, HIGH-SLACK SUBCASES B1 & B2!)**
    FOR BOTH `betaFreeBridge` AND `nativeBetaBridge`! -/
theorem theorem_stepOpNet_lowDl0AtA2Beta_both_regimes_preserves_subIntvSlackCtx
    (bridgeOf : Nat → PosHomeo → PosHomeo)
    (hBr : BridgeExactShift bridgeOf) (hSub : BridgeSubOne bridgeOf)
    (hShift : BridgeSubIntvShift bridgeOf) (hStrict : BridgeStrictSubOne bridgeOf)
    {net : OpNet} (hW : OpNetFreshWF net) (hT : FanTowerConsistent net) (hP : PosFanHasDupLam net)
    (U : UnifiedSubIntvSlackCtxCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app)
    (hLD : LowDl0AtA2BetaUnified net U bridgeOf uid vid em.weight) :
    let net' := (stepOpNet bridgeOf net uid vid).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧
    ∃ U' : UnifiedSubIntvSlackCtxCert net',
      (∀ nd ∈ net'.nodes, isFanTag nd.tag →
        U'.eff nd.id = if hLD.inOut nd.id then conjBetaMap (hLD.outPath nd.id) (bridgeOf net.eventClock em.weight) em.weight (U.eff nd.id) else U.eff nd.id) ∧
      ((∀ nd ∈ net.nodes, isFanTag nd.tag → 1 ≤ nd.dl → U.eff nd.id = nd.fanIntv) →
       ∀ nd ∈ net'.nodes, isFanTag nd.tag → 1 ≤ nd.dl → U'.eff nd.id = nd.fanIntv) ∧
      ((∀ nd ∈ net.nodes, nd.tag = .negTag .dupNeg → nd.dl = 0 → ∀ b, (U.eff nd.id).lo = some b → b ≤ PosRat.one) →
       ∀ nd ∈ net'.nodes, nd.tag = .negTag .dupNeg → nd.dl = 0 → ∀ b, (U'.eff nd.id).lo = some b → b ≤ PosRat.one) := by
  obtain ⟨hu, hbu⟩ := mem_of_find?_eq_some hfu
  obtain ⟨hv, hbv⟩ := mem_of_find?_eq_some hfv
  obtain ⟨hem, hbm⟩ := mem_of_find?_eq_some hfm
  have huid : u.id = uid := beq_iff_eq.mp hbu
  have hvid : v.id = vid := beq_iff_eq.mp hbv
  have hmsrc : em.src = .node uid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.1
  have hmdst : em.dst = .node vid .p0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hbm; exact hbm.2
  have hmLaw : ∀ c, U.Valid (.node uid .p0) c ↔ U.Valid (.node vid .p0) (mapCtx em.weight c) := by
    intro c; have h := U.wireLaw em hem c; rwa [hmsrc, hmdst] at h
  have hALaw := U.appLaw v hv hvt; rw [hvid] at hALaw
  obtain ⟨hL2, Low, hLowB, hLowSw, hLowR, hL1⟩ := U.lamLaw u hu hut
  rw [huid] at hL1 hL2
  let B := bridgeOf net.eventClock em.weight
  -- Explicit exact post-step slack cert `S'` preserving `slack` on ALL old nodes!
  let dS : PortSlot → Nat := fun _ => 0
  let sl' := updateSlack U.slk.slack uid vid net.nextId dS dS dS dS
  have hbwS := baseWires_fresh_and_slackLaw net hW U.slk uid vid dS dS dS dS 0
  have holdS := slack_mkOld net hW U.slk uid vid dS dS dS dS
  have hLslk := U.slk.lamSlack u hu hut; rw [huid] at hLslk
  have hAslk := U.slk.appSlack v hv hvt; rw [hvid] at hAslk
  have hwmS : em.weight.fwd (portFloor U.slk.slack (.node uid .p0)) = portFloor U.slk.slack (.node vid .p0) := by
    have h := U.slk.wireSlack em hem; rwa [hmsrc, hmdst] at h
  have hw_bwd : em.weight.bwd (portFloor U.slk.slack (.node vid .p0)) = portFloor U.slk.slack (.node uid .p0) := by
    rw [← hwmS, em.weight.bwd_fwd]
  have hB_bwd : B.bwd (portFloor U.slk.slack (.node vid .p0)) = portFloor U.slk.slack (.node uid .p1) := by
    rw [hBr net.eventClock em.weight _ (one_le_portFloor U.slk.slack (.node vid .p0)), hw_bwd]
    unfold portFloor; rw [hLslk.1, portFloor_succ_eq]
  have hW_argS : B.inv.fwd (portFloor sl' (.sock 2)) = portFloor sl' (.sock 0) := by
    change B.bwd (portFloor U.slk.slack (.node vid .p1)) = portFloor U.slk.slack (.node uid .p1)
    unfold portFloor at hB_bwd ⊢; rw [hAslk.1]; exact hB_bwd
  have hW_bodyS : B.fwd (portFloor sl' (.sock 1)) = portFloor sl' (.sock 3) := by
    change B.fwd (portFloor U.slk.slack (.node uid .p2)) = portFloor U.slk.slack (.node vid .p2)
    have h12 : portFloor U.slk.slack (.node uid .p2) = portFloor U.slk.slack (.node uid .p1) := by
      unfold portFloor; rw [hLslk.1, hLslk.2]
    have hv20 : portFloor U.slk.slack (.node vid .p2) = portFloor U.slk.slack (.node vid .p0) := by
      unfold portFloor; rw [hAslk.2]
    rw [h12, hv20, ← hB_bwd, B.fwd_bwd]
  let bn := removeOpNodes uid vid net.nodes
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let ws1 : List OpWire := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: bw
  let net1 : OpNet := ⟨bn, contractSockets4Op ws1, net.nextId, net.nextOrigin, net.eventClock + 1⟩
  have hnet' : (stepOpNet bridgeOf net uid vid).1 = net1 := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  have hW1 : OpNetFreshWF net1 :=
    ⟨fun nd hnd => hW.idLt nd (List.mem_filter.mp hnd).1,
     fun a ha b hb h => hW.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 h,
     contractSockets4Op_noSock ws1 (fun e he k hk => by
       rcases List.mem_cons.mp he with rfl | h1
       · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
       · rcases List.mem_cons.mp h1 with rfl | h2
         · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
         · exact hbwS.2.1 e h2 k hk),
     contractSockets4Op_wireLt ws1 net.nextId (fun e he => by
       rcases List.mem_cons.mp he with rfl | h1
       · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
       · rcases List.mem_cons.mp h1 with rfl | h2
         · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
         · exact hbwS.2.2 e h2)⟩
  have hT1 : FanTowerConsistent net1 := fun nd hnd => hT nd (List.mem_filter.mp hnd).1
  have hP1 : PosFanHasDupLam net1 := fun nd hnd => hP nd (List.mem_filter.mp hnd).1
  let S' : ExactPortSlackCert net1 :=
    ⟨sl', contractSockets4Op_wireSlack ws1 sl' (fun e he => by
       rcases List.mem_cons.mp he with rfl | h1
       · exact hW_argS
       · rcases List.mem_cons.mp h1 with rfl | h2
         · exact hW_bodyS
         · exact hbwS.1 e h2),
     holdS.1, holdS.2.1, holdS.2.2⟩
  have hsl'_old : ∀ nd ∈ bn, sl' (.node nd.id .p0) = U.slk.slack (.node nd.id .p0) := fun nd hnd =>
    updateSlack_old U.slk.slack uid vid net.nextId dS dS dS dS (hW.idLt nd (List.mem_filter.mp hnd).1) .p0
  -- Context certification `V'`, `eff'`:
  let Pv1 : Ctx → Prop := fun c => U.Valid (.node uid .p1) (mapCtx B.inv c)
  have hPv1_wf : ∀ c, Pv1 c → AllIntvWF c := fun c hc => by
    have h1 := mapCtx_allIntvWF B (U.wfCtx _ _ hc); rwa [mapCtx_fwd_bwd] at h1
  have hPv1_sw : DisjSwapClosed Pv1 := disjSwapClosed_mapCtx B.inv (U.swapClosed _)
  have hPv1_real : ∀ σ : CtxOracle, ∃ c, ConsistentWith σ c ∧ Pv1 c := fun σ => by
    obtain ⟨c0, hcon, hval⟩ := U.realizable u hu .p1 (mapOracle B σ)
    exact ⟨mapCtx B c0, (consistentWith_mapCtx B σ c0).mp hcon, by unfold Pv1; rw [mapCtx_bwd_fwd, ← huid]; exact hval⟩
  let outValidAt (ep : PortEndpoint) (c : Ctx) : Prop :=
    let p := match ep with | .node id _ => hLD.outPath id | _ => PosHomeo.id
    ∃ c0, U.Valid ep c0 ∧ c = conjBetaCtx p B em.weight c0
  let argValidAt (ep : PortEndpoint) (c : Ctx) : Prop :=
    ∃ cl, Pv1 cl ∧ c = shiftUpCtxIter (hLD.relD ep) cl
  let V' : PortEndpoint → Ctx → Prop := fun ep c =>
    match ep with
    | .sock 0 => U.Valid (.node uid .p1) c
    | .sock 1 => U.Valid (.node uid .p2) c
    | .sock 2 => Pv1 c
    | .sock 3 => ∃ c0, U.Valid (.node vid .p2) c0 ∧ c = subIntvBetaCtx B em.weight c0
    | .node id sl =>
      if hLD.inOut id then outValidAt (.node id sl) c
      else if hLD.inArg id then argValidAt (.node id sl) c
      else U.Valid (.node id sl) c
    | _ => U.Valid ep c
  let eff' : Nat → FanIntv := fun id =>
    if hLD.inOut id then conjBetaMap (hLD.outPath id) B em.weight (U.eff id) else U.eff id
  have hV'_wf : ∀ ep c, V' ep c → AllIntvWF c := by
    intro ep c hc
    cases ep with
    | root => exact U.wfCtx .root c hc
    | sock k =>
      cases k with
      | zero => exact U.wfCtx _ c hc
      | succ k1 =>
        cases k1 with
        | zero => exact U.wfCtx _ c hc
        | succ k2 =>
          cases k2 with
          | zero => exact hPv1_wf c hc
          | succ k3 =>
            cases k3 with
            | zero => rcases hc with ⟨c0, hc0, rfl⟩; exact subIntvBetaCtx_allIntvWF B em.weight (U.wfCtx _ c0 hc0)
            | succ _ => exact U.wfCtx _ c hc
    | node id sl =>
      dsimp only [V'] at hc
      cases ho : hLD.inOut id with
      | true => rw [ho] at hc; rcases hc with ⟨c0, hc0, rfl⟩; exact conjBetaCtx_allIntvWF (hLD.outPath id) B em.weight (U.wfCtx _ c0 hc0)
      | false =>
        rw [ho] at hc
        cases ha : hLD.inArg id with
        | false => rw [ha] at hc; exact U.wfCtx _ c hc
        | true => rw [ha] at hc; rcases hc with ⟨cl, hcl, rfl⟩; exact shiftUpCtxIter_allIntvWF (hLD.relD (.node id sl)) (hPv1_wf cl hcl)
  have hV'_sw : ∀ ep, DisjSwapClosed (V' ep) := by
    intro ep
    cases ep with
    | root => exact U.swapClosed .root
    | sock k =>
      cases k with
      | zero => exact U.swapClosed _
      | succ k1 =>
        cases k1 with
        | zero => exact U.swapClosed _
        | succ k2 =>
          cases k2 with
          | zero => exact hPv1_sw
          | succ k3 =>
            cases k3 with
            | zero => exact disjSwapClosed_subIntvBetaCtx_img B em.weight (U.swapClosed _)
            | succ _ => exact U.swapClosed _
    | node id sl =>
      dsimp only [V']
      cases ho : hLD.inOut id with
      | true => exact disjSwapClosed_conjBetaCtx_img (hLD.outPath id) B em.weight (U.swapClosed _)
      | false =>
        cases ha : hLD.inArg id with
        | false => exact U.swapClosed _
        | true => exact disjSwapClosed_shiftUpIter_img (hLD.relD (.node id sl)) hPv1_sw
  have hConjOutIff : ∀ (p1 p2 we : PosHomeo) (ep1 ep2 : PortEndpoint),
      (∀ c, U.Valid ep1 c ↔ U.Valid ep2 (mapCtx we c)) →
      HomeoEq (PosHomeo.comp p1 we) p2 →
      ∀ c, (∃ c0, U.Valid ep1 c0 ∧ c = conjBetaCtx p1 B em.weight c0) ↔
           (∃ c1, U.Valid ep2 c1 ∧ mapCtx we c = conjBetaCtx p2 B em.weight c1) := by
    intro p1 p2 we ep1 ep2 hwl hpath c; constructor
    · rintro ⟨c0, hc0, rfl⟩
      exact ⟨mapCtx we c0, (hwl c0).mp hc0, mapCtx_conjBetaCtx_comp p1 p2 we B em.weight hpath c0⟩
    · rintro ⟨c1, hc1, heq⟩
      have hcomp := mapCtx_conjBetaCtx_comp p1 p2 we B em.weight hpath (mapCtx we.inv c1)
      rw [mapCtx_fwd_bwd] at hcomp
      have hc_eq : c = conjBetaCtx p1 B em.weight (mapCtx we.inv c1) := by
        have h3 := congrArg (mapCtx we.inv) (heq.trans hcomp.symm)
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
        V' (detachAux4 uid vid ep) = U.Valid ep := by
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
      intro ep hin; cases ep with
      | root | sock _ => cases hin
      | node id sl =>
        dsimp only at hin
        have hneu : id ≠ uid := fun h => by rw [h, hLD.notOutU] at hin; cases hin
        have hnev : id ≠ vid := fun h => by rw [h, hLD.notOutV] at hin; cases hin
        have hdet : detachAux4 uid vid (.node id sl) = .node id sl := by unfold detachAux4; simp [hneu, hnev]
        rw [hdet]; funext x; simp only [V', hin, ↓reduceIte]
    have hdet_arg : ∀ ep, (match ep with | .node id _ => hLD.inArg id | _ => false) = true →
        V' (detachAux4 uid vid ep) = argValidAt ep := by
      intro ep hin; cases ep with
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
    · obtain ⟨_, _, _, _, houtD, hpathD⟩ := hwp.1 hsv2
      have hdetS : detachAux4 uid vid e0.src = .sock 3 := by rw [hsv2]; unfold detachAux4; simp [hne_uv]
      rw [hdetS, hdet_out e0.dst houtD]
      have hpathId : HomeoEq (PosHomeo.comp PosHomeo.id e0.weight) (match e0.dst with | .node id _ => hLD.outPath id | _ => PosHomeo.id) :=
        fun t => hpathD t
      have hiff := hConjOutIff PosHomeo.id (match e0.dst with | .node id _ => hLD.outPath id | _ => PosHomeo.id) e0.weight (.node vid .p2) e0.dst
        (fun c0 => by have h := U.wireLaw e0 he0 c0; rwa [hsv2] at h) hpathId c
      simpa [V', outValidAt, conjBetaCtx_id] using hiff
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
          exact hConjOutIff _ _ e0.weight e0.src e0.dst (U.wireLaw e0 he0) (hwp.2.2.2.2.2.2.1 houtS houtD) c
        | false =>
          have houtD : (match e0.dst with | .node id _ => hLD.inOut id | _ => false) = false := by rw [← hsameOut, houtS]
          cases hargS : (match e0.src with | .node id _ => hLD.inArg id | _ => false) with
          | false =>
            have hargD : (match e0.dst with | .node id _ => hLD.inArg id | _ => false) = false := by rw [← hsameArg, hargS]
            rw [hdet_plain e0.src houtS hargS hwp.2.2.2.1 hsv2 (fun k => (hns0 k).1),
                hdet_plain e0.dst houtD hargD hdv1 hwp.2.1 (fun k => (hns0 k).2)]
            exact U.wireLaw e0 he0 c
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
  refine ⟨hnet' ▸ hW1, hnet' ▸ hT1, hnet' ▸ hP1, ?_⟩
  rw [hnet']
  let U' : UnifiedSubIntvSlackCtxCert net1 :=
    { Valid := V', eff := eff', slk := S',
      effOk := fun nd hnd ht => by
        have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hnd).1
        have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by
          have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        have hOk0 := U.effOk nd hnd0 ht
        have hflEq : portFloor S'.slack (.node nd.id .p0) = portFloor U.slk.slack (.node nd.id .p0) := by
          unfold portFloor; dsimp only [S']; rw [hsl'_old nd hnd]
        rw [hflEq]; dsimp only [eff']
        cases ho : hLD.inOut nd.id with
        | false => exact hOk0
        | true =>
          obtain ⟨hpf, hcase, _, _⟩ := hLD.outFanSpec nd hnd0 hndNe.1 hndNe.2 ho ht
          have hIwf : (bwdIntv (hLD.outPath nd.id) (U.eff nd.id)).WF :=
            mapIntv_wf (hLD.outPath nd.id).inv (subIntvOrHighSlack_wf hOk0)
          rcases hcase with hGe1 | ⟨hSub0, hRegCases⟩
          · have hfix := (theorem_subIntvBetaMap_universal bridgeOf hBr hSub hShift hStrict net.eventClock em.weight _ hIwf).2.2.2.1 hGe1
            unfold conjBetaMap; rw [hfix, mapIntv_bwdIntv]; exact hOk0
          · exact (theorem_subIntvBetaMap_regimeB_universal bridgeOf hBr hSub hShift hStrict net.eventClock em.weight
              (bwdIntv (hLD.outPath nd.id) (U.eff nd.id)) hIwf (portFloor U.slk.slack (.node vid .p2))
              (one_le_portFloor U.slk.slack (.node vid .p2))).2.2.1
              (hLD.outPath nd.id) (U.eff nd.id) nd.fanIntv (portFloor U.slk.slack (.node nd.id .p0))
              hSub0 rfl hpf hRegCases
      wfCtx := hV'_wf, swapClosed := hV'_sw,
      wireLaw := contractSockets4Op_wireLaw ws1 V' (fun e he c => by
        rcases List.mem_cons.mp he with rfl | h1
        · exact Iff.rfl
        · rcases List.mem_cons.mp h1 with rfl | h2
          · change U.Valid (.node uid .p2) c ↔ ∃ c0, U.Valid (.node vid .p2) c0 ∧ mapCtx B c = subIntvBetaCtx B em.weight c0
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
          have hE : eff' nd.id = conjBetaMap (hLD.outPath nd.id) B em.weight (U.eff nd.id) := by simp [eff', ho]
          rw [hV0, hE]; simp only [hVbr]; constructor
          · rintro ⟨c0, hc0, rfl⟩
            obtain ⟨b, c0', hpop0, hcb0⟩ := (U.fanLaw nd hnd0 ht c0).mp hc0
            refine ⟨b, conjBetaCtx (hLD.outPath nd.id) B em.weight c0', popCtx_conjBetaCtx (hLD.outPath nd.id) B em.weight hpop0, ?_⟩
            cases b <;> exact ⟨c0', hcb0, rfl⟩
          · rintro ⟨b, c', hpop, hc1_ex⟩
            have hc1_ex' : ∃ c1, U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) c1 ∧ c' = conjBetaCtx (hLD.outPath nd.id) B em.weight c1 := by
              cases b <;> exact hc1_ex
            rcases hc1_ex' with ⟨c1, hc1, rfl⟩
            obtain ⟨c0, rfl, hpop0⟩ := popCtx_conjBetaCtx_back (hLD.outPath nd.id) B em.weight hpop
            exact ⟨c0, (U.fanLaw nd hnd0 ht c0).mpr ⟨b, c1, hpop0, hc1⟩, rfl⟩
        | false =>
          have hE : eff' nd.id = U.eff nd.id := by simp [eff', ho]
          cases ha : hLD.inArg nd.id with
          | true => exact False.elim (hLD.argNoFan nd hnd0 hndNe.1 hndNe.2 ha ht)
          | false =>
            have hite : ∀ b : Bool, V' (if b then .node nd.id .p2 else .node nd.id .p1) =
                U.Valid (if b then .node nd.id .p2 else .node nd.id .p1) :=
              fun b => by cases b <;> (funext x; simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte])
            rw [show V' (.node nd.id .p0) c = U.Valid (.node nd.id .p0) c by simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte], hE]
            simp only [hite]; exact U.fanLaw nd hnd0 ht c,
      appLaw := fun nd hnd ht => by
        have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hnd).1
        have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by
          have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
        have hA0 := U.appLaw nd hnd0 ht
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
        obtain ⟨h20, LowN, hLowNB, hLowNSw, hLowNR, h10⟩ := U.lamLaw nd hnd0 ht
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
          obtain ⟨c0, hcon, hval⟩ := U.realizable nd hnd0 sl (conjBetaOracle (hLD.outPath nd.id) B em.weight σ)
          exact ⟨conjBetaCtx (hLD.outPath nd.id) B em.weight c0,
                 (consistentWith_conjBetaCtx (hLD.outPath nd.id) B em.weight σ c0).mp hcon, c0, hval, rfl⟩
        | false =>
          cases ha : hLD.inArg nd.id with
          | false => simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte]; exact U.realizable nd hnd0 sl σ
          | true =>
            simp only [V', ho, ha, Bool.false_eq_true, ↓reduceIte, argValidAt]
            obtain ⟨cl, hcon, hcl⟩ := hPv1_real (shiftUpOracleIter (hLD.relD (.node nd.id sl)) σ)
            exact ⟨shiftUpCtxIter (hLD.relD (.node nd.id sl)) cl,
                   (consistentWith_shiftUpCtxIter (hLD.relD (.node nd.id sl)) σ cl).mp hcon, cl, hcl, rfl⟩ }
  refine ⟨U', fun _ _ _ => rfl, ?_, ?_⟩
  · intro hGe1 nd hnd ht hdl
    have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hnd).1
    have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by
      have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    dsimp only [U', eff']
    cases ho : hLD.inOut nd.id with
    | false => exact hGe1 nd hnd0 ht hdl
    | true =>
      have hge := (hLD.outFanSpec nd hnd0 hndNe.1 hndNe.2 ho ht).2.2.1 hdl
      have hwf := mapIntv_wf (hLD.outPath nd.id).inv (subIntvOrHighSlack_wf (U.effOk nd hnd0 ht))
      have hfix := (theorem_subIntvBetaMap_universal bridgeOf hBr hSub hShift hStrict net.eventClock em.weight
        (bwdIntv (hLD.outPath nd.id) (U.eff nd.id)) hwf).2.2.2.1 hge
      change conjBetaMap (hLD.outPath nd.id) B em.weight (U.eff nd.id) = nd.fanIntv
      unfold conjBetaMap; dsimp only [B]; rw [hfix, mapIntv_bwdIntv]
      exact hGe1 nd hnd0 ht hdl
  · intro hLo0 nd hnd ht hdl b hlo
    have hnd0 : nd ∈ net.nodes := (List.mem_filter.mp hnd).1
    have hndNe : nd.id ≠ uid ∧ nd.id ≠ vid := by
      have hf := (List.mem_filter.mp hnd).2; simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf
    dsimp only [U', eff'] at hlo
    cases ho : hLD.inOut nd.id with
    | false => simp only [ho, Bool.false_eq_true, ↓reduceIte] at hlo; exact hLo0 nd hnd0 ht hdl b hlo
    | true =>
      simp only [ho, ↓reduceIte] at hlo
      have hspec := (hLD.outFanSpec nd hnd0 hndNe.1 hndNe.2 ho (Or.inr ht)).2.2.2 hdl
      have hIwf := mapIntv_wf (hLD.outPath nd.id).inv (subIntvOrHighSlack_wf (U.effOk nd hnd0 (Or.inr ht)))
      rcases hspec with ⟨hltA, hple1⟩ | ⟨hIlo, hB1le, hJhi1⟩
      · obtain ⟨b', hb'lo, hb'lt⟩ := (theorem_subIntvBetaMap_universal bridgeOf hBr hSub hShift hStrict net.eventClock em.weight
          (bwdIntv (hLD.outPath nd.id) (U.eff nd.id)) hIwf).2.2.2.2.2.1 hltA
        have hlo_eq : (conjBetaMap (hLD.outPath nd.id) B em.weight (U.eff nd.id)).lo = some ((hLD.outPath nd.id).fwd b') := by
          unfold conjBetaMap; dsimp only [B]; simp [mapIntv, hb'lo]
        rw [hlo_eq] at hlo; cases hlo; exact hple1 b' hb'lt
      · have hB := (theorem_subIntvBetaMap_regimeB_universal bridgeOf hBr hSub hShift hStrict net.eventClock em.weight
          (bwdIntv (hLD.outPath nd.id) (U.eff nd.id)) hIwf (portFloor U.slk.slack (.node vid .p2))
          (one_le_portFloor U.slk.slack (.node vid .p2))).2.2.2 (hLD.outPath nd.id) (U.eff nd.id) rfl hIlo hB1le hJhi1
        rw [hB.1] at hlo; cases hlo; exact hB.2



/-! ### Part 3D.4: Concrete Regime B Closures (`obsNet4_regimeB_highSlack` & `obsNet5_regimeB_D_KII_core`)! -/

/-- Exact minimal Regime B (`a2_hi < 1` high-slack) `OpNet` core (Step 1 of `D (I I)` & `D (D I)` lifo!):
    - Node `0 : lam`, Node `1 : app` (`0.0 --(id)--> 1.0`),
    - Node `2 : dupNeg` (`dl = 0`, `fanIntv = (0, 1]`, **`slack = 1` (`portFloor = 2`)**!)
      wired via **`1.2 --(genx)--> 2.0`** so `I_at_A2 = genx⁻¹(0, 1] = (0, 1/2]` (`a2_hi = 1/2 < 1`!)!
    Across `beta (0, 1)` under BOTH `BF` and `NB`:
    - `conjBetaMap genx genX id (0, 1] = genx(genX(1, 3/2]) = genx(1/2, 3/4] = (1, 3/2]`!
    - `(1, 3/2]` satisfies `HighSlackIntv (1, 3/2] (0, 1] 2` AND `UnifiedBarrierSafe` (`lo = 1 ≤ 1`)! -/
def obsNet4_regimeB_highSlack : OpNet :=
  ⟨[⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩,
    ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩,
    ⟨2, .negTag .dupNeg, 1, PosHomeo.id, 0, []⟩],
   [⟨.node 0 .p0, .node 1 .p0, PosHomeo.id⟩,
    ⟨.node 1 .p2, .node 2 .p0, genx⟩],
   3, 2, 0⟩

/-- Exact Step-2 Regime B core of `utRegimeBMin = D (K I I)` (`w = genX`, `wa2 = genx`, `a2_hi = 1/2 < 1`, `slack(2.0) = 1`!):
    - Under **`nativeBetaBridge` (`NB`)**: `B = genX · genX`, `cut = 1/4`, `T_A2 = (1/4, 1/2]`,
      `conjBetaMap genx B genX (0, 1] = (1/2, 1]` (**Subcase B1: right-anchored `SubIntv`!**)!
    - Under **`betaFreeBridge` (`BF`)**: `B = genX ∘ lift(genX)`, `cut = 1/2`, `T_A2 = (1/2, 3/4]`,
      `conjBetaMap genx B genX (0, 1] = (1, 3/2]` (**Subcase B2: `HighSlackIntv` strictly `< portFloor = 2`!**)! -/
def obsNet5_regimeB_D_KII_core : OpNet :=
  ⟨[⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩,
    ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩,
    ⟨2, .negTag .dupNeg, 1, PosHomeo.id, 0, []⟩],
   [⟨.node 0 .p0, .node 1 .p0, genX⟩,
    ⟨.node 1 .p2, .node 2 .p0, genx⟩],
   3, 2, 0⟩

private theorem genX_one_eq_half : genX.fwd PosRat.one = PosRat.halfOne := by
  rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]

private theorem genx_half_eq_one : genx.fwd PosRat.halfOne = PosRat.one := by
  have h := congrArg genx.fwd genX_one_eq_half
  rw [genx_genX] at h; exact h.symm

private theorem genX_threeHalves_eq_threeQuarters : genX.fwd PosRat.threeHalves = PosRat.threeQuarters := by
  have h32_le2 : PosRat.threeHalves ≤ PosRat.two := by
    change decide (3 * 1 ≤ 2 * 2) = true; decide
  rw [genX_eval_le_two h32_le2]
  exact Quotient.sound (show (3 : Nat) * 4 = 3 * (2 * 2) by decide)

private theorem genx_threeQuarters_eq_threeHalves : genx.fwd PosRat.threeQuarters = PosRat.threeHalves := by
  have h := congrArg genx.fwd genX_threeHalves_eq_threeQuarters
  rw [genx_genX] at h; exact h.symm

private theorem genX_half_eq_quarter : genX.fwd PosRat.halfOne = PosRat.quarter := by
  have h12_le2 : PosRat.halfOne ≤ PosRat.two :=
    PosRat.le_trans PosRat.halfOne_le_one (PosRat.le_of_lt PosRat.one_lt_two)
  rw [genX_eval_le_two h12_le2]
  exact Quotient.sound (show (1 : Nat) * 4 = 1 * (2 * 2) by decide)

private theorem genx_quarter_eq_half : genx.fwd PosRat.quarter = PosRat.halfOne := by
  have h := congrArg genx.fwd genX_half_eq_quarter
  rw [genx_genX] at h; exact h.symm

private theorem addNat_one_half : PosRat.addNat 1 PosRat.halfOne = PosRat.threeHalves :=
  Quotient.sound (show (1 * 2 + 1) * 2 = 3 * 2 by decide)

private theorem bwdIntv_genx_unit : bwdIntv genx FanIntv.unit = ⟨none, PosRat.halfOne⟩ := by
  change (⟨none, genX.fwd PosRat.one⟩ : FanIntv) = ⟨none, PosRat.halfOne⟩
  rw [genX_one_eq_half]

private theorem obsNet4_regimeB_closed_one (br : Nat → PosHomeo → PosHomeo)
    (hBr : BridgeExactShift br) (hSub : BridgeSubOne br)
    (hSh : BridgeSubIntvShift br) (hStr : BridgeStrictSubOne br)
    (hB1eq : (br 0 PosHomeo.id).fwd PosRat.one = PosRat.halfOne) :
    let net' := (stepOpNet br obsNet4_regimeB_highSlack 0 1).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧
    ∃ U' : UnifiedSubIntvSlackCtxCert net', UnifiedBarrierSafe net' U' ∧
      U'.eff 2 = conjBetaMap genx (br 0 PosHomeo.id) PosHomeo.id FanIntv.unit := by
  have hUnitWF : FanIntv.unit.WF := fun _ h => by cases h
  have hHalfIntv : FanIntv := ⟨none, PosRat.halfOne⟩
  have hHalfWF : (⟨none, PosRat.halfOne⟩ : FanIntv).WF := fun _ h => by cases h
  have hShHalfWF : (shiftUpIntv ⟨none, PosRat.halfOne⟩).WF := shiftUpIntv_wf hHalfWF
  have hHalfSwap : ∀ c, oneIntvCtx (shiftUpIntv ⟨none, PosRat.halfOne⟩) c ↔
      ∃ c0, oneIntvCtx ⟨none, PosRat.halfOne⟩ c0 ∧ c = shiftUpCtx c0 := by
    intro c; constructor
    · rintro ⟨b, rfl⟩; exact ⟨[(⟨none, PosRat.halfOne⟩, b)], ⟨b, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨b, rfl⟩
  have hL1_empty : ∀ c, oneIntvCtx (shiftUpIntv ⟨none, PosRat.halfOne⟩) c ↔
      SplitWF c ∧ EmptyCtx (lowPart c) ∧ ∃ c0, highPart c = shiftUpCtx c0 ∧ oneIntvCtx ⟨none, PosRat.halfOne⟩ c0 := by
    intro c; constructor
    · rintro ⟨b, rfl⟩
      have hge := shiftUpIntv_geOne ⟨none, PosRat.halfOne⟩
      have hsp : SplitWF [(shiftUpIntv ⟨none, PosRat.halfOne⟩, b)] := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h; exact ⟨hShHalfWF, Or.inr hge⟩; cases h
      have hgeAll : AllGeOne [(shiftUpIntv ⟨none, PosRat.halfOne⟩, b)] := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | h; exact hge; cases h
      exact ⟨hsp, lowPart_of_allGeOne (fun p hp => (hsp p hp).1) hgeAll,
             [(⟨none, PosRat.halfOne⟩, b)], highPart_of_allGeOne hgeAll, b, rfl⟩
    · rintro ⟨hsp, hlo, c0, hhi, ⟨b, rfl⟩⟩
      have hallGe : AllGeOne c := fun p hp => by
        rcases (hsp p hp).2 with h1 | h2
        · have hm : p ∈ lowPart c := List.mem_filter.mpr ⟨hp, (isHiLeOneBool_iff p.1).mpr h1⟩; rw [hlo] at hm; cases hm
        · exact h2
      rw [highPart_of_allGeOne hallGe] at hhi; exact ⟨b, hhi⟩
  let V0 : PortEndpoint → Ctx → Prop := fun ep c =>
    match ep with
    | .node 0 .p0 | .node 1 .p0 | .node 1 .p1 | .node 1 .p2 => oneIntvCtx ⟨none, PosRat.halfOne⟩ c
    | .node 0 .p1 | .node 0 .p2 => oneIntvCtx (shiftUpIntv ⟨none, PosRat.halfOne⟩) c
    | .node 2 .p0 => oneIntvCtx FanIntv.unit c
    | _ => EmptyCtx c
  let S0 : ExactPortSlackCert obsNet4_regimeB_highSlack :=
    { slack := fun ep => match ep with | .node 0 .p1 | .node 0 .p2 | .node 2 _ => 1 | _ => 0,
      wireSlack := fun e he => by
        simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rfl
        · change genx.fwd (PosRat.addNat 0 PosRat.one) = PosRat.addNat 1 PosRat.one
          rw [PosRat.addNat_zero, genx_eval_ge_one (PosRat.le_refl PosRat.one)]
      fanSlack := fun nd hnd ht => by
        simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · rcases ht with h | h <;> cases h
        · rcases ht with h | h <;> cases h
        · exact ⟨rfl, rfl⟩
      appSlack := fun nd hnd ht => by
        simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · cases ht
        · exact ⟨rfl, rfl⟩
        · cases ht
      lamSlack := fun nd hnd ht => by
        simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · cases ht
        · cases ht }
  let U0 : UnifiedSubIntvSlackCtxCert obsNet4_regimeB_highSlack :=
    { Valid := V0, eff := fun _ => FanIntv.unit, slk := S0,
      effOk := fun nd hnd ht => by
        simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · rcases ht with h | h <;> cases h
        · rcases ht with h | h <;> cases h
        · exact Or.inl (subIntv_refl hUnitWF)
      wfCtx := fun ep c hc => by
        cases ep with
        | root | sock _ => exact emptyCtx_wf c hc
        | node id sl =>
          match id, sl with
          | 0, .p0 | 1, .p0 | 1, .p1 | 1, .p2 => exact oneIntvCtx_wf hHalfWF c hc
          | 0, .p1 | 0, .p2 => exact oneIntvCtx_wf hShHalfWF c hc
          | 2, .p0 => exact oneIntvCtx_wf hUnitWF c hc
          | 2, .p1 | 2, .p2 | _ + 3, _ => exact emptyCtx_wf c hc
      swapClosed := fun ep => by
        cases ep with
        | root | sock _ => exact emptyCtx_swap
        | node id sl =>
          match id, sl with
          | 0, .p0 | 1, .p0 | 1, .p1 | 1, .p2 => exact oneIntvCtx_swap _
          | 0, .p1 | 0, .p2 => exact oneIntvCtx_swap _
          | 2, .p0 => exact oneIntvCtx_swap _
          | 2, .p1 | 2, .p2 | _ + 3, _ => exact emptyCtx_swap
      wireLaw := fun e he c => by
        simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rw [mapCtx_id]
        · constructor
          · rintro ⟨b, rfl⟩
            refine ⟨b, ?_⟩
            change [(mapIntv genx ⟨none, PosRat.halfOne⟩, b)] = [(FanIntv.unit, b)]
            simp [mapIntv, FanIntv.unit, genx_half_eq_one]
          · rintro ⟨b, h⟩
            have h1 := congrArg (mapCtx genx.inv) h
            rw [mapCtx_bwd_fwd] at h1
            refine ⟨b, h1.trans ?_⟩
            change [(bwdIntv genx FanIntv.unit, b)] = [(⟨none, PosRat.halfOne⟩, b)]
            rw [bwdIntv_genx_unit]
      fanLaw := fun nd hnd ht c => by
        simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · rcases ht with h | h <;> cases h
        · rcases ht with h | h <;> cases h
        · constructor
          · rintro ⟨b, rfl⟩; refine ⟨b, [], PopCtx.here [], ?_⟩; cases b <;> rfl
          · rintro ⟨b, c', hpop, hc'⟩; have hc'e : c' = [] := by cases b <;> exact hc'
            subst hc'e; cases hpop with | here => exact ⟨b, rfl⟩
      appLaw := fun nd hnd ht => by
        simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · cases ht
        · exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
        · cases ht
      lamLaw := fun nd hnd ht => by
        simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · exact ⟨hHalfSwap, EmptyCtx, fun c h => (by rw [h]; exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩),
                 emptyCtx_swap, emptyCtx_real, hL1_empty⟩
        · cases ht
        · cases ht
      realizable := fun nd hnd sl σ => by
        simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl <;> cases sl <;> first | exact oneIntvCtx_real _ σ | exact emptyCtx_real σ }
  have hW0 : OpNetFreshWF obsNet4_regimeB_highSlack :=
    ⟨fun nd h => by simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide,
     fun a ha b hb heq => by
       have hf : ∀ nd ∈ obsNet4_regimeB_highSlack.nodes, findOpNode obsNet4_regimeB_highSlack.nodes nd.id = some nd := fun nd h => by
         simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at h
         rcases h with rfl | rfl | rfl <;> rfl
       have h1 := hf a ha; have h2 := hf b hb; rw [heq] at h1; rw [h1] at h2; cases h2; rfl,
     fun e he k => by
       simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl <;> exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
     fun e he => by
       simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl <;> exact ⟨fun _ _ h => (by cases h; decide), fun _ _ h => (by cases h; decide)⟩⟩
  have hT0 : FanTowerConsistent obsNet4_regimeB_highSlack := fun nd hnd ht t => by
    simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl
    · rcases ht with h | h <;> cases h
    · rcases ht with h | h <;> cases h
    · rfl
  have hP0 : PosFanHasDupLam obsNet4_regimeB_highSlack := fun nd hnd ht => by
    simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl <;> cases ht
  have hRm : removeMainOpWire 0 1 obsNet4_regimeB_highSlack.wires = [⟨.node 1 .p2, .node 2 .p0, genx⟩] := rfl
  let hLD : LowDl0AtA2BetaUnified obsNet4_regimeB_highSlack U0 br 0 1 PosHomeo.id :=
    { inOut := fun id => id == 2, inArg := fun _ => false,
      outPath := fun _ => genx,
      notOutU := rfl, notOutV := rfl, notArgU := rfl, notArgV := rfl,
      disjPart := fun _ _ => rfl,
      outNoLam := fun nd hnd _ _ ho => by
        simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · cases ho
        · cases ho
        · intro h; cases h
      outFanSpec := fun nd hnd _ _ ho _ => by
        simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · cases ho
        · cases ho
        · dsimp only [U0, S0]
          rw [bwdIntv_genx_unit]
          refine ⟨?_, Or.inr ⟨subIntv_refl hUnitWF, Or.inr (Or.inr ⟨PosRat.halfOne_lt_one, by change PosRat.halfOne ≤ (br 0 PosHomeo.id).fwd PosRat.one; rw [hB1eq]; exact PosRat.le_refl _⟩)⟩,
                  fun h => (by cases h),
                  fun _ => Or.inr ⟨rfl, by change (br 0 PosHomeo.id).fwd PosRat.one ≤ PosRat.halfOne; rw [hB1eq]; exact PosRat.le_refl _, PosRat.le_refl _⟩⟩
          change genx.fwd (PosRat.addNat 0 PosRat.one) = PosRat.addNat 1 PosRat.one
          rw [PosRat.addNat_zero, genx_eval_ge_one (PosRat.le_refl PosRat.one)]
      relD := fun _ => 0,
      argNoFan := fun _ _ _ _ ha => by cases ha
      argLam := fun _ _ _ _ ha => by cases ha
      argApp := fun _ _ _ _ ha => by cases ha
      wirePart := fun e he => by
        rw [hRm] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        exact ⟨fun _ => ⟨by decide, by decide, by decide, by decide, rfl, fun _ => rfl⟩,
               by decide, fun h => (by cases h), by decide, fun h => False.elim (h rfl), fun _ => rfl,
               fun h => (by cases h), fun h => (by cases h)⟩ }
  have hRes := theorem_stepOpNet_lowDl0AtA2Beta_both_regimes_preserves_subIntvSlackCtx br hBr hSub hSh hStr
    hW0 hT0 hP0 U0 0 1 ⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩
    ⟨.node 0 .p0, .node 1 .p0, PosHomeo.id⟩ rfl rfl rfl rfl rfl hLD
  rcases hRes with ⟨hW', hT', hP', U', hEff', hGe1', hLo0'⟩
  have hNodes' : (stepOpNet br obsNet4_regimeB_highSlack 0 1).1.nodes = [⟨2, .negTag .dupNeg, 1, PosHomeo.id, 0, []⟩] := rfl
  have h2mem : (⟨2, .negTag .dupNeg, 1, PosHomeo.id, 0, []⟩ : OpNode) ∈ (stepOpNet br obsNet4_regimeB_highSlack 0 1).1.nodes := by
    rw [hNodes']; exact List.mem_cons_self ..
  have hNoPos' : PosFanWireBetaGeOne (stepOpNet br obsNet4_regimeB_highSlack 0 1).1 := by
    intro nd hnd ht; rw [hNodes'] at hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    subst hnd; cases ht
  refine ⟨hW', hT', hP', U', ⟨hGe1' (fun nd hnd _ hdl => by
      simp only [obsNet4_regimeB_highSlack, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl | rfl | rfl <;> cases hdl),
    hLo0' (fun _ _ _ _ _ h => by cases h), hNoPos'⟩, hEff' _ h2mem (Or.inr rfl)⟩

private theorem obsNet5_D_KII_closed_one (br : Nat → PosHomeo → PosHomeo)
    (hBr : BridgeExactShift br) (hSub : BridgeSubOne br)
    (hSh : BridgeSubIntvShift br) (hStr : BridgeStrictSubOne br)
    (hBcase : (br 0 genX).fwd (PosRat.addNat 1 (genX.bwd PosRat.halfOne)) = PosRat.halfOne ∨
              PosRat.halfOne ≤ (br 0 genX).fwd PosRat.one)
    (hB1le : (br 0 genX).fwd PosRat.one ≤ PosRat.halfOne) :
    let net' := (stepOpNet br obsNet5_regimeB_D_KII_core 0 1).1
    OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧
    ∃ U' : UnifiedSubIntvSlackCtxCert net', UnifiedBarrierSafe net' U' ∧
      U'.eff 2 = conjBetaMap genx (br 0 genX) genX FanIntv.unit := by
  have hUnitWF : FanIntv.unit.WF := fun _ h => by cases h
  have hHalfWF : (⟨none, PosRat.halfOne⟩ : FanIntv).WF := fun _ h => by cases h
  have hShUnitWF : (shiftUpIntv FanIntv.unit).WF := shiftUpIntv_wf hUnitWF
  have hUnitSwap := obsNet3_unitSwap_and_L1Empty.1
  have hL1_empty := obsNet3_unitSwap_and_L1Empty.2
  let V0 : PortEndpoint → Ctx → Prop := fun ep c =>
    match ep with
    | .node 0 .p0 | .node 2 .p0 => oneIntvCtx FanIntv.unit c
    | .node 1 .p0 | .node 1 .p1 | .node 1 .p2 => oneIntvCtx ⟨none, PosRat.halfOne⟩ c
    | .node 0 .p1 | .node 0 .p2 => oneIntvCtx (shiftUpIntv FanIntv.unit) c
    | _ => EmptyCtx c
  let S0 : ExactPortSlackCert obsNet5_regimeB_D_KII_core :=
    { slack := fun ep => match ep with
        | .node 0 .p0 | .node 2 _ => 1
        | .node 0 .p1 | .node 0 .p2 => 2
        | _ => 0,
      wireSlack := fun e he => by
        simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · change genX.fwd (PosRat.addNat 1 PosRat.one) = PosRat.addNat 0 PosRat.one
          rw [PosRat.addNat_one_one, PosRat.addNat_zero, genX_eval_le_two (PosRat.le_refl PosRat.two), PosRat.half_two]
        · change genx.fwd (PosRat.addNat 0 PosRat.one) = PosRat.addNat 1 PosRat.one
          rw [PosRat.addNat_zero, genx_eval_ge_one (PosRat.le_refl PosRat.one)]
      fanSlack := fun nd hnd ht => by
        simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · rcases ht with h | h <;> cases h
        · rcases ht with h | h <;> cases h
        · exact ⟨rfl, rfl⟩
      appSlack := fun nd hnd ht => by
        simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · cases ht
        · exact ⟨rfl, rfl⟩
        · cases ht
      lamSlack := fun nd hnd ht => by
        simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · exact ⟨rfl, rfl⟩
        · cases ht
        · cases ht }
  let U0 : UnifiedSubIntvSlackCtxCert obsNet5_regimeB_D_KII_core :=
    { Valid := V0, eff := fun _ => FanIntv.unit, slk := S0,
      effOk := fun nd hnd ht => by
        simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · rcases ht with h | h <;> cases h
        · rcases ht with h | h <;> cases h
        · exact Or.inl (subIntv_refl hUnitWF)
      wfCtx := fun ep c hc => by
        cases ep with
        | root | sock _ => exact emptyCtx_wf c hc
        | node id sl =>
          match id, sl with
          | 0, .p0 | 2, .p0 => exact oneIntvCtx_wf hUnitWF c hc
          | 1, .p0 | 1, .p1 | 1, .p2 => exact oneIntvCtx_wf hHalfWF c hc
          | 0, .p1 | 0, .p2 => exact oneIntvCtx_wf hShUnitWF c hc
          | 2, .p1 | 2, .p2 | _ + 3, _ => exact emptyCtx_wf c hc
      swapClosed := fun ep => by
        cases ep with
        | root | sock _ => exact emptyCtx_swap
        | node id sl =>
          match id, sl with
          | 0, .p0 | 2, .p0 => exact oneIntvCtx_swap _
          | 1, .p0 | 1, .p1 | 1, .p2 => exact oneIntvCtx_swap _
          | 0, .p1 | 0, .p2 => exact oneIntvCtx_swap _
          | 2, .p1 | 2, .p2 | _ + 3, _ => exact emptyCtx_swap
      wireLaw := fun e he c => by
        simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · constructor
          · rintro ⟨b, rfl⟩; refine ⟨b, ?_⟩
            change [(mapIntv genX FanIntv.unit, b)] = [(⟨none, PosRat.halfOne⟩, b)]
            simp [mapIntv, FanIntv.unit, genX_one_eq_half]
          · rintro ⟨b, h⟩
            have h1 := congrArg (mapCtx genX.inv) h; rw [mapCtx_bwd_fwd] at h1
            refine ⟨b, h1.trans ?_⟩
            change [(mapIntv genx ⟨none, PosRat.halfOne⟩, b)] = [(FanIntv.unit, b)]
            simp [mapIntv, FanIntv.unit, genx_half_eq_one]
        · constructor
          · rintro ⟨b, rfl⟩; refine ⟨b, ?_⟩
            change [(mapIntv genx ⟨none, PosRat.halfOne⟩, b)] = [(FanIntv.unit, b)]
            simp [mapIntv, FanIntv.unit, genx_half_eq_one]
          · rintro ⟨b, h⟩
            have h1 := congrArg (mapCtx genx.inv) h; rw [mapCtx_bwd_fwd] at h1
            refine ⟨b, h1.trans ?_⟩
            change [(bwdIntv genx FanIntv.unit, b)] = [(⟨none, PosRat.halfOne⟩, b)]
            rw [bwdIntv_genx_unit]
      fanLaw := fun nd hnd ht c => by
        simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · rcases ht with h | h <;> cases h
        · rcases ht with h | h <;> cases h
        · constructor
          · rintro ⟨b, rfl⟩; refine ⟨b, [], PopCtx.here [], ?_⟩; cases b <;> rfl
          · rintro ⟨b, c', hpop, hc'⟩; have hc'e : c' = [] := by cases b <;> exact hc'
            subst hc'e; cases hpop with | here => exact ⟨b, rfl⟩
      appLaw := fun nd hnd ht => by
        simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · cases ht
        · exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
        · cases ht
      lamLaw := fun nd hnd ht => by
        simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · exact ⟨hUnitSwap, EmptyCtx, fun c h => (by rw [h]; exact ⟨(fun _ hm => nomatch hm), (fun _ hm => nomatch hm)⟩),
                 emptyCtx_swap, emptyCtx_real, hL1_empty⟩
        · cases ht
        · cases ht
      realizable := fun nd hnd sl σ => by
        simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl <;> cases sl <;> first | exact oneIntvCtx_real _ σ | exact emptyCtx_real σ }
  have hW0 : OpNetFreshWF obsNet5_regimeB_D_KII_core :=
    ⟨fun nd h => by simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl <;> decide,
     fun a ha b hb heq => by
       have hf : ∀ nd ∈ obsNet5_regimeB_D_KII_core.nodes, findOpNode obsNet5_regimeB_D_KII_core.nodes nd.id = some nd := fun nd h => by
         simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at h
         rcases h with rfl | rfl | rfl <;> rfl
       have h1 := hf a ha; have h2 := hf b hb; rw [heq] at h1; rw [h1] at h2; cases h2; rfl,
     fun e he k => by
       simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl <;> exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩,
     fun e he => by
       simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl <;> exact ⟨fun _ _ h => (by cases h; decide), fun _ _ h => (by cases h; decide)⟩⟩
  have hT0 : FanTowerConsistent obsNet5_regimeB_D_KII_core := fun nd hnd ht t => by
    simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl
    · rcases ht with h | h <;> cases h
    · rcases ht with h | h <;> cases h
    · rfl
  have hP0 : PosFanHasDupLam obsNet5_regimeB_D_KII_core := fun nd hnd ht => by
    simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl | rfl | rfl <;> cases ht
  have hRm : removeMainOpWire 0 1 obsNet5_regimeB_D_KII_core.wires = [⟨.node 1 .p2, .node 2 .p0, genx⟩] := rfl
  let hLD : LowDl0AtA2BetaUnified obsNet5_regimeB_D_KII_core U0 br 0 1 genX :=
    { inOut := fun id => id == 2, inArg := fun _ => false,
      outPath := fun _ => genx,
      notOutU := rfl, notOutV := rfl, notArgU := rfl, notArgV := rfl,
      disjPart := fun _ _ => rfl,
      outNoLam := fun nd hnd _ _ ho => by
        simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · cases ho
        · cases ho
        · intro h; cases h
      outFanSpec := fun nd hnd _ _ ho _ => by
        simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases hnd with rfl | rfl | rfl
        · cases ho
        · cases ho
        · dsimp only [U0, S0]
          rw [bwdIntv_genx_unit]
          refine ⟨?_, Or.inr ⟨subIntv_refl hUnitWF, ?_⟩,
                  fun h => (by cases h),
                  fun _ => Or.inr ⟨rfl, hB1le, PosRat.le_refl _⟩⟩
          · change genx.fwd (PosRat.addNat 0 PosRat.one) = PosRat.addNat 1 PosRat.one
            rw [PosRat.addNat_zero, genx_eval_ge_one (PosRat.le_refl PosRat.one)]
          · rcases hBcase with hfix | hle
            · exact Or.inr (Or.inl hfix)
            · exact Or.inr (Or.inr ⟨PosRat.halfOne_lt_one, hle⟩)
      relD := fun _ => 0,
      argNoFan := fun _ _ _ _ ha => by cases ha
      argLam := fun _ _ _ _ ha => by cases ha
      argApp := fun _ _ _ _ ha => by cases ha
      wirePart := fun e he => by
        rw [hRm] at he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
        exact ⟨fun _ => ⟨by decide, by decide, by decide, by decide, rfl, fun _ => rfl⟩,
               by decide, fun h => (by cases h), by decide, fun h => False.elim (h rfl), fun _ => rfl,
               fun h => (by cases h), fun h => (by cases h)⟩ }
  have hRes := theorem_stepOpNet_lowDl0AtA2Beta_both_regimes_preserves_subIntvSlackCtx br hBr hSub hSh hStr
    hW0 hT0 hP0 U0 0 1 ⟨0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩
    ⟨.node 0 .p0, .node 1 .p0, genX⟩ rfl rfl rfl rfl rfl hLD
  rcases hRes with ⟨hW', hT', hP', U', hEff', hGe1', hLo0'⟩
  have hNodes' : (stepOpNet br obsNet5_regimeB_D_KII_core 0 1).1.nodes = [⟨2, .negTag .dupNeg, 1, PosHomeo.id, 0, []⟩] := rfl
  have h2mem : (⟨2, .negTag .dupNeg, 1, PosHomeo.id, 0, []⟩ : OpNode) ∈ (stepOpNet br obsNet5_regimeB_D_KII_core 0 1).1.nodes := by
    rw [hNodes']; exact List.mem_cons_self ..
  have hNoPos' : PosFanWireBetaGeOne (stepOpNet br obsNet5_regimeB_D_KII_core 0 1).1 := by
    intro nd hnd ht; rw [hNodes'] at hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    subst hnd; cases ht
  refine ⟨hW', hT', hP', U', ⟨hGe1' (fun nd hnd _ hdl => by
      simp only [obsNet5_regimeB_D_KII_core, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl | rfl | rfl <;> cases hdl),
    hLo0' (fun _ _ _ _ _ h => by cases h), hNoPos'⟩, hEff' _ h2mem (Or.inr rfl)⟩

/-- **SECTION 3D HEADLINE 4 (`theorem_regimeB_obsNets_closed_both_bridges`)**:
    EXACT CONCRETE CLOSURE OF BOTH REGIME B BENCHMARKS UNDER BOTH `betaFreeBridge` AND `nativeBetaBridge`:
      1. `obsNet4_regimeB_highSlack` (`D (I I)` / `D (D I)` lifo Step-1 core, `wa2 = genx`, `a2_hi = 1/2`):
         Under BOTH `BF` and `NB`, `eff'(2) = (1, 3/2]`, satisfying `HighSlackIntv (1, 3/2] (0, 1] 2`
         AND `UnifiedBarrierSafe` (`lo = 1 ≤ 1`)!
      2. `obsNet5_regimeB_D_KII_core` (`utRegimeBMin = D (K I I)` Step-2 core, `w = genX, wa2 = genx, a2_hi = 1/2`):
         - Under **`NB`**: `eff'(2) = (1/2, 1]` (**Subcase B1: exact right-anchored `SubIntv`!**);
         - Under **`BF`**: `eff'(2) = (1, 3/2]` (**Subcase B2: `HighSlackIntv` strictly `< portFloor = 2`!**);
         BOTH closed by the SAME unified theorem `theorem_stepOpNet_lowDl0AtA2Beta_both_regimes_preserves_subIntvSlackCtx`! -/
theorem theorem_regimeB_obsNets_closed_both_bridges :
    -- 1. `obsNet4_regimeB_highSlack` (`w = id, wa2 = genx`) closed under BOTH BF and NB with `eff'(2) = (1, 3/2]`:
    (let netBF := (stepOpNet (fun _ => betaFreeBridge) obsNet4_regimeB_highSlack 0 1).1
     let netNB := (stepOpNet (fun _ => nativeBetaBridge) obsNet4_regimeB_highSlack 0 1).1
     (∃ U : UnifiedSubIntvSlackCtxCert netBF, UnifiedBarrierSafe netBF U ∧ U.eff 2 = ⟨some PosRat.one, PosRat.threeHalves⟩) ∧
     (∃ U : UnifiedSubIntvSlackCtxCert netNB, UnifiedBarrierSafe netNB U ∧ U.eff 2 = ⟨some PosRat.one, PosRat.threeHalves⟩) ∧
     HighSlackIntv ⟨some PosRat.one, PosRat.threeHalves⟩ FanIntv.unit PosRat.two) ∧
    -- 2. `obsNet5_regimeB_D_KII_core` (`w = genX, wa2 = genx`) closed under BOTH NB (Subcase B1 `(1/2, 1]`) and BF (Subcase B2 `(1, 3/2]`):
    (let netNB := (stepOpNet (fun _ => nativeBetaBridge) obsNet5_regimeB_D_KII_core 0 1).1
     let netBF := (stepOpNet (fun _ => betaFreeBridge) obsNet5_regimeB_D_KII_core 0 1).1
     (∃ U : UnifiedSubIntvSlackCtxCert netNB, UnifiedBarrierSafe netNB U ∧ U.eff 2 = ⟨some PosRat.halfOne, PosRat.one⟩) ∧
     (∃ U : UnifiedSubIntvSlackCtxCert netBF, UnifiedBarrierSafe netBF U ∧ U.eff 2 = ⟨some PosRat.one, PosRat.threeHalves⟩) ∧
     SubIntv ⟨some PosRat.halfOne, PosRat.one⟩ FanIntv.unit) := by
  have hObs := theorem_obsNet3_lowCtxBeta_obstruction
  have hBF_id_1 : (betaFreeBridge PosHomeo.id).fwd PosRat.one = PosRat.halfOne := by
    rw [hObs.1 PosRat.one]; exact genX_one_eq_half
  have hNB_id_1 : (nativeBetaBridge PosHomeo.id).fwd PosRat.one = PosRat.halfOne := by
    rw [hObs.2.1 PosRat.one]; exact genX_one_eq_half
  have hConj_id_BF : conjBetaMap genx (betaFreeBridge PosHomeo.id) PosHomeo.id FanIntv.unit = ⟨some PosRat.one, PosRat.threeHalves⟩ := by
    unfold conjBetaMap subIntvBetaMap
    rw [bwdIntv_genx_unit, show bwdIntv PosHomeo.id ⟨none, PosRat.halfOne⟩ = ⟨none, PosRat.halfOne⟩ from mapIntv_id _]
    change (⟨some (genx.fwd ((betaFreeBridge PosHomeo.id).fwd PosRat.one)),
             genx.fwd ((betaFreeBridge PosHomeo.id).fwd (PosRat.addNat 1 PosRat.halfOne))⟩ : FanIntv) = _
    rw [hObs.1 PosRat.one, hObs.1 _, addNat_one_half, genX_one_eq_half, genx_half_eq_one,
        genX_threeHalves_eq_threeQuarters, genx_threeQuarters_eq_threeHalves]
  have hConj_id_NB : conjBetaMap genx (nativeBetaBridge PosHomeo.id) PosHomeo.id FanIntv.unit = ⟨some PosRat.one, PosRat.threeHalves⟩ := by
    unfold conjBetaMap subIntvBetaMap
    rw [bwdIntv_genx_unit, show bwdIntv PosHomeo.id ⟨none, PosRat.halfOne⟩ = ⟨none, PosRat.halfOne⟩ from mapIntv_id _]
    change (⟨some (genx.fwd ((nativeBetaBridge PosHomeo.id).fwd PosRat.one)),
             genx.fwd ((nativeBetaBridge PosHomeo.id).fwd (PosRat.addNat 1 PosRat.halfOne))⟩ : FanIntv) = _
    rw [hObs.2.1 PosRat.one, hObs.2.1 _, addNat_one_half, genX_one_eq_half, genx_half_eq_one,
        genX_threeHalves_eq_threeQuarters, genx_threeQuarters_eq_threeHalves]
  have hO4_BF := obsNet4_regimeB_closed_one (fun _ => betaFreeBridge) betaFreeBridge_exactShift betaFreeBridge_subOne
    betaFreeBridge_subIntvShift betaFreeBridge_strictSubOne hBF_id_1
  have hO4_NB := obsNet4_regimeB_closed_one (fun _ => nativeBetaBridge) nativeBetaBridge_exactShift nativeBetaBridge_subOne
    nativeBetaBridge_subIntvShift nativeBetaBridge_strictSubOne hNB_id_1
  -- Exact arithmetic for `obsNet5` (`w = genX`):
  have hgenX1_le : genX.fwd PosRat.one ≤ PosRat.one := by rw [genX_one_eq_half]; exact PosRat.halfOne_le_one
  have hNB_X_1 : (nativeBetaBridge genX).fwd PosRat.one = PosRat.quarter := by
    unfold nativeBetaBridge; rw [if_pos hgenX1_le]
    change genX.fwd (genX.fwd PosRat.one) = PosRat.quarter
    rw [genX_one_eq_half, genX_half_eq_quarter]
  have hNB_X_fix : (nativeBetaBridge genX).fwd (PosRat.addNat 1 (genX.bwd PosRat.halfOne)) = PosRat.halfOne :=
    nativeBetaBridge_regimeB1_rightAnchor genX PosRat.halfOne hgenX1_le (by rw [genX_one_eq_half]; exact PosRat.le_refl _)
  have hBF_X_1 : (betaFreeBridge genX).fwd PosRat.one = PosRat.halfOne := by
    change genX.fwd ((liftHomeo genX).fwd PosRat.one) = PosRat.halfOne
    rw [liftHomeo_eval_le_one genX (PosRat.le_refl _), genX_one_eq_half]
  have hBF_X_2 : (betaFreeBridge genX).fwd (PosRat.addNat 1 (genX.bwd PosRat.halfOne)) = PosRat.threeQuarters := by
    change genX.fwd ((liftHomeo genX).fwd (PosRat.addNat 1 (genx.fwd PosRat.halfOne))) = PosRat.threeQuarters
    rw [genx_half_eq_one, liftHomeo_eval_addNat_one, genX_one_eq_half, addNat_one_half, genX_threeHalves_eq_threeQuarters]
  have hConj_X_NB : conjBetaMap genx (nativeBetaBridge genX) genX FanIntv.unit = ⟨some PosRat.halfOne, PosRat.one⟩ := by
    unfold conjBetaMap subIntvBetaMap
    rw [bwdIntv_genx_unit]
    change (⟨some (genx.fwd ((nativeBetaBridge genX).fwd PosRat.one)),
             genx.fwd ((nativeBetaBridge genX).fwd (PosRat.addNat 1 (genX.bwd PosRat.halfOne)))⟩ : FanIntv) = _
    rw [hNB_X_1, hNB_X_fix, genx_quarter_eq_half, genx_half_eq_one]
  have hConj_X_BF : conjBetaMap genx (betaFreeBridge genX) genX FanIntv.unit = ⟨some PosRat.one, PosRat.threeHalves⟩ := by
    unfold conjBetaMap subIntvBetaMap
    rw [bwdIntv_genx_unit]
    change (⟨some (genx.fwd ((betaFreeBridge genX).fwd PosRat.one)),
             genx.fwd ((betaFreeBridge genX).fwd (PosRat.addNat 1 (genX.bwd PosRat.halfOne)))⟩ : FanIntv) = _
    rw [hBF_X_1, hBF_X_2, genx_half_eq_one, genx_threeQuarters_eq_threeHalves]
  have hO5_NB := obsNet5_D_KII_closed_one (fun _ => nativeBetaBridge) nativeBetaBridge_exactShift nativeBetaBridge_subOne
    nativeBetaBridge_subIntvShift nativeBetaBridge_strictSubOne (Or.inl hNB_X_fix)
    (by rw [hNB_X_1]; change decide (1 * 2 ≤ 1 * 4) = true; decide)
  have hO5_BF := obsNet5_D_KII_closed_one (fun _ => betaFreeBridge) betaFreeBridge_exactShift betaFreeBridge_subOne
    betaFreeBridge_subIntvShift betaFreeBridge_strictSubOne (Or.inr (by rw [hBF_X_1]; exact PosRat.le_refl _))
    (by rw [hBF_X_1]; exact PosRat.le_refl _)
  have hHigh32 : HighSlackIntv ⟨some PosRat.one, PosRat.threeHalves⟩ FanIntv.unit PosRat.two :=
    ⟨fun b hb => by cases hb; exact show decide (3 * 1 ≤ 1 * 2) = false by decide,
     PosRat.one, rfl, PosRat.le_refl PosRat.one, show decide (2 * 2 ≤ 3 * 1) = false by decide⟩
  have hSubHalf : SubIntv ⟨some PosRat.halfOne, PosRat.one⟩ FanIntv.unit :=
    ⟨fun b hb => by cases hb; exact PosRat.halfOne_lt_one, rfl, trivial⟩
  rcases hO4_BF.2.2.2 with ⟨U4B, hS4B, hE4B⟩
  rcases hO4_NB.2.2.2 with ⟨U4N, hS4N, hE4N⟩
  rcases hO5_NB.2.2.2 with ⟨U5N, hS5N, hE5N⟩
  rcases hO5_BF.2.2.2 with ⟨U5B, hS5B, hE5B⟩
  exact ⟨⟨⟨U4B, hS4B, hE4B.trans hConj_id_BF⟩, ⟨U4N, hS4N, hE4N.trans hConj_id_NB⟩, hHigh32⟩,
         ⟨⟨U5N, hS5N, hE5N.trans hConj_X_NB⟩, ⟨U5B, hS5B, hE5B.trans hConj_X_BF⟩, hSubHalf⟩⟩



/-! ============================================================================
    SECTION 4D (SPRINT 63D — ASSAULT 2):
      INFINITE PARAMETRIC MULTI-`COMM` CLOSED-UTLC `(H1)` COMPILER ADMISSION
      (`∀ n : Nat`, `COMM = n`!) ON `translateOpNet (ctCn_D_I (n + 1))` AND
      `translateOpNet (ctCn_D_KXI (n + 1))` — 100% ZERO CHOICE POSTULATE!
    ============================================================================ -/

/-! ### Part 4D.1: `NBH1LoopCert`, 15-Class `ValidNBH1StepLoop` (Adding `offLoopBeta`!), & `ValidNBH1LoopTrace` -/

/-- Generalized Operational Gauge-Typed `(H1)` Certificate without pinning a static `rootId`
    (enables closed terms like `C_n D I` and `C_n D (λx. K x I)` whose final surviving root
    lambda is dynamically created by `n` iterations of `dupLoopLam`!). -/
structure NBH1LoopCert (net : OpNet) where
  gauge  : PortEndpoint → SpineGauge
  wireOk : ∀ e ∈ net.wires, H1GaugeRel (gauge e.src) (gauge e.dst) e.weight

def HasNBH1LoopTyping (net : OpNet) : Prop := Nonempty (NBH1LoopCert net)

/-- Promoting any `.loop lid` lambda in `NBH1LoopCert net` to a standard `HasNBH1Typing net lid`
    and closing Conjecture `(H1)` on every `lid.p1 → lid.p2` loop wire! -/
theorem nbH1LoopCert_to_nbH1Typing_of_loop {net : OpNet} (C : NBH1LoopCert net) {lid : Nat}
    (h1 : C.gauge (.node lid .p1) = .loop lid) (h2 : C.gauge (.node lid .p2) = .loop lid) :
    HasNBH1Typing net lid ∧
    ∀ e ∈ net.wires, e.src = .node lid .p1 → e.dst = .node lid .p2 →
      FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII := by
  let g' : PortEndpoint → SpineGauge := fun ep =>
    match C.gauge ep with
    | .loop l => if l = lid then .active PosHomeo.id else .loop l
    | g => g
  have hC' : NBH1Cert net lid :=
    ⟨g', by simp [g', h1], by simp [g', h2], fun e he => by
      have hw := C.wireOk e he
      dsimp only [g']
      cases hs : C.gauge e.src <;> cases hd : C.gauge e.dst <;> rw [hs, hd] at hw
      · exact hw
      · cases hw
      · cases hw
      · cases hw
      · cases hw
      · rcases hw with ⟨rfl, hok⟩
        rename_i l
        by_cases hl : l = lid
        · simp only [hl, ↓reduceIte]
          exact h1Ok_of_pointwiseEq (fun _ => rfl) hok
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

/-- Demoting an isolated closed `.active id` root lambda `lid` (whose only `.active` endpoints are
    `lid.p1` and `lid.p2`) into `.loop lid` (used right after reducing `λx. K x I` to `I_loop`!). -/
def nbH1LoopCert_demote_active_to_loop {net : OpNet} (C : NBH1LoopCert net) (lid : Nat)
    (hActOnly : ∀ ep g, C.gauge ep = .active g → (ep = .node lid .p1 ∨ ep = .node lid .p2) ∧ PointwiseEq g PosHomeo.id) :
    NBH1LoopCert net where
  gauge := fun ep =>
    match C.gauge ep with
    | .active _ => .loop lid
    | g => g
  wireOk := fun e he => by
    have hw := C.wireOk e he
    cases hs : C.gauge e.src <;> cases hd : C.gauge e.dst <;> rw [hs, hd] at hw
    · rename_i gs gd
      have hgs := (hActOnly e.src gs hs).2
      have hgd := (hActOnly e.dst gd hd).2
      refine ⟨rfl, h1Ok_of_pointwiseEq (fun t => ?_) hw⟩
      change gd.fwd (e.weight.fwd (gs.bwd t)) = e.weight.fwd t
      have hgsb : gs.bwd t = t := by
        have h1 := congrArg gs.bwd (hgs t)
        rw [gs.bwd_fwd] at h1; exact h1.symm
      rw [hgsb, hgd]; rfl
    · cases hw
    · cases hw
    · cases hw
    · cases hw
    · exact hw
    · cases hw
    · cases hw
    · cases hw
    · cases hw
    · exact hw
    · cases hw
    · cases hw
    · cases hw
    · cases hw
    · trivial

/-- **15-CLASS OPERATIONAL STEP PREDICATE ON `NBH1LoopCert`** (extends 62D's 14 classes with
    Class 15 `offLoopBeta` for consuming one split `.loop` copy of `I` in `D I_loop` while
    preserving the surviving sibling `.loop` lambda untouched!). -/
inductive ValidNBH1StepLoop (net : OpNet) (C : NBH1LoopCert net) (uid vid : Nat) : Prop
  | offSpine (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      ((u.tag = .posTag .eraPos ∧ (v.tag = .negTag .eraNeg ∨ v.tag = .negTag .app ∨ v.tag = .negTag .dupNeg)) ∨
       ((u.tag = .posTag .lam ∨ u.tag = .posTag .dupPos) ∧ v.tag = .negTag .eraNeg) ∨
       (u.tag = .posTag .lam ∧ v.tag = .negTag .app)) →
      C.gauge (.node uid .p1) = .off → C.gauge (.node uid .p2) = .off →
      C.gauge (.node vid .p1) = .off → C.gauge (.node vid .p2) = .off →
      ValidNBH1StepLoop net C uid vid
  | varPassBeta (u v : OpNode) (em : OpWire) (g : PosHomeo) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .app →
      C.gauge (.node vid .p1) = .active g →
      C.gauge (.node uid .p1) = .active (PosHomeo.comp (nativeBetaBridge em.weight) g) →
      C.gauge (.node uid .p2) = .off → C.gauge (.node vid .p2) = .off →
      ValidNBH1StepLoop net C uid vid
  | doubleShiftDiscardBeta (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .app →
      PointwiseEq em.weight genX →
      C.gauge (.node uid .p1) = .off → C.gauge (.node vid .p1) = .off →
      C.gauge (.node uid .p2) = .active (iterateHomeo genX 2) → C.gauge (.node vid .p2) = .active PosHomeo.id →
      ValidNBH1StepLoop net C uid vid
  | dupAnn (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
      em.weight.fwd u.fanPt = v.fanPt →
      ((C.gauge (.node uid .p1) = C.gauge (.node uid .p0) ∧ C.gauge (.node vid .p1) = C.gauge (.node vid .p0)) ∨
       (C.gauge (.node uid .p1) = .off ∧ C.gauge (.node vid .p1) = .off)) →
      ((C.gauge (.node uid .p2) = C.gauge (.node uid .p0) ∧ C.gauge (.node vid .p2) = C.gauge (.node vid .p0)) ∨
       (C.gauge (.node uid .p2) = .off ∧ C.gauge (.node vid .p2) = .off)) →
      ValidNBH1StepLoop net C uid vid
  | dupLam (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .dupNeg →
      (C.gauge (.node vid .p1) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p1) = .off) →
      (C.gauge (.node vid .p2) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p2) = .off) →
      ValidNBH1StepLoop net C uid vid
  | dupLoopLam (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .dupNeg →
      C.gauge (.node uid .p1) = .loop uid → C.gauge (.node uid .p2) = .loop uid →
      (C.gauge (.node vid .p1) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p1) = .off) →
      (C.gauge (.node vid .p2) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p2) = .off) →
      ValidNBH1StepLoop net C uid vid
  | dupLoopAnn (u v : OpNode) (em : OpWire) (lid l0 l1 : Nat) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
      em.weight.fwd u.fanPt = v.fanPt →
      C.gauge (.node uid .p0) = .loop lid → C.gauge (.node vid .p0) = .loop lid →
      C.gauge (.node uid .p1) = .loop l0 → C.gauge (.node vid .p1) = .loop l0 →
      C.gauge (.node uid .p2) = .loop l1 → C.gauge (.node vid .p2) = .loop l1 →
      ValidNBH1StepLoop net C uid vid
  | dupApp (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .dupPos → v.tag = .negTag .app →
      (C.gauge (.node uid .p1) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p1) = .off) →
      (C.gauge (.node uid .p2) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p2) = .off) →
      ValidNBH1StepLoop net C uid vid
  | dupComm (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg →
      em.weight.fwd u.fanPt ≠ v.fanPt →
      (C.gauge (.node uid .p1) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p1) = .off) →
      (C.gauge (.node uid .p2) = C.gauge (.node uid .p0) ∨ C.gauge (.node uid .p2) = .off) →
      (C.gauge (.node vid .p1) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p1) = .off) →
      (C.gauge (.node vid .p2) = C.gauge (.node vid .p0) ∨ C.gauge (.node vid .p2) = .off) →
      ValidNBH1StepLoop net C uid vid
  | offLoopBeta (u v : OpNode) (em : OpWire) :
      findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
      net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
      u.tag = .posTag .lam → v.tag = .negTag .app →
      C.gauge (.node uid .p1) = .loop uid → C.gauge (.node uid .p2) = .loop uid →
      C.gauge (.node vid .p1) = .off → C.gauge (.node vid .p2) = .off →
      (∀ ep, ep ≠ .node uid .p1 → ep ≠ .node uid .p2 → C.gauge ep ≠ .loop uid) →
      ValidNBH1StepLoop net C uid vid

def ValidNBH1LoopTrace : OpNet → List (Nat × Nat) → Prop
  | net, [] => HasNBH1LoopTyping net
  | net, (uid, vid) :: rest =>
    ∃ C : NBH1LoopCert net,
      ValidNBH1StepLoop net C uid vid ∧
      ValidNBH1LoopTrace (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1 rest

theorem validNBH1LoopTrace_append {net : OpNet} {s1 s2 : List (Nat × Nat)}
    (h1 : ValidNBH1LoopTrace net s1)
    (h2 : ValidNBH1LoopTrace (runOpSched (fun _ => nativeBetaBridge) net s1).1 s2) :
    ValidNBH1LoopTrace net (s1 ++ s2) := by
  induction s1 generalizing net with
  | nil => exact h2
  | cons p rest ih =>
    rcases p with ⟨uid, vid⟩
    rcases h1 with ⟨C, hstep, hrest⟩
    exact ⟨C, hstep, ih hrest h2⟩

theorem runOpSched_append (br : Nat → PosHomeo → PosHomeo) (net : OpNet) (s1 s2 : List (Nat × Nat)) :
    runOpSched br net (s1 ++ s2) =
      let r1 := runOpSched br net s1
      let r2 := runOpSched br r1.1 s2
      (r2.1, r1.2 ++ r2.2) := by
  induction s1 generalizing net with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨uid, vid⟩
    simp only [List.cons_append, runOpSched, ih]

/-- Preserving `NBH1LoopCert` across `offLoopBeta` (Class 15!) cleanly! -/
private theorem nbH1Loop_step_offLoopBeta {net : OpNet} (hW : OpNetFreshWF net)
    (C : NBH1LoopCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hfu : findOpNode net.nodes uid = some u) (hfv : findOpNode net.nodes vid = some v)
    (hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app)
    (hu1 : C.gauge (.node uid .p1) = .loop uid) (hu2 : C.gauge (.node uid .p2) = .loop uid)
    (hv1 : C.gauge (.node vid .p1) = .off) (hv2 : C.gauge (.node vid .p2) = .off)
    (huniq : ∀ ep, ep ≠ .node uid .p1 → ep ≠ .node uid .p2 → C.gauge ep ≠ .loop uid) :
    let net' := (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1
    OpNetFreshWF net' ∧
    ∃ C' : NBH1LoopCert net', ∀ id < net.nextId, ∀ sl, C'.gauge (.node id sl) = C.gauge (.node id sl) := by
  let br := fun (_ : Nat) => nativeBetaBridge
  let B := nativeBetaBridge em.weight
  let G := updateGauge C.gauge uid vid net.nextId .off .off .off .off .off .off
  have hnet' : (stepOpNet br net uid vid).1 =
      ⟨removeOpNodes uid vid net.nodes,
       contractSockets4Op (⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ ::
         remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)),
       net.nextId, net.nextOrigin, net.eventClock + 1⟩ := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  have hold : ∀ id < net.nextId, ∀ sl, G (.node id sl) = C.gauge (.node id sl) := by
    intro id hid sl; unfold G updateGauge; dsimp only
    simp only [show id ≠ net.nextId by omega, show id ≠ net.nextId + 1 by omega, ↓reduceIte]
  rw [hnet']
  refine ⟨⟨fun nd h => hW.idLt nd (List.mem_filter.mp h).1,
           fun a ha b hb => hW.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
           contractSockets4Op_noSock _ (fun e he k hk => by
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
                 exact ⟨haux e0.src hns.1, haux e0.dst hns.2⟩),
           contractSockets4Op_wireLt _ _ (fun e he => by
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
                 exact ⟨haux e0.src hlt.1, haux e0.dst hlt.2⟩)⟩,
          ⟨G, contractSockets4Op_h1Gauge _ G (fun e he => by
            rcases List.mem_cons.mp he with rfl | h1
            · trivial
            · rcases List.mem_cons.mp h1 with rfl | h2
              · trivial
              · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
                have he0 := (List.mem_filter.mp he0f).1
                have hns := hW.noSock e0 he0; have hlt := hW.wireLt e0 he0
                have hw0 := C.wireOk e0 he0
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
                  have hGep : ∀ ep, ep = .node uid .p1 ∨ ep = .node uid .p2 → G (detachAux4 uid vid ep) = .off := by
                    intro ep h; rcases h with rfl | rfl <;> unfold detachAux4 <;> simp [G, updateGauge]
                  rw [hGep e0.src hsu, hGep e0.dst hdu]; trivial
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
                        | node id sl => exact hold id (hltE id sl rfl) sl
                  rw [hGother e0.src hnotS1 hnotS2 (fun k => (hns k).1) hlt.1,
                      hGother e0.dst hnotD1 hnotD2 (fun k => (hns k).2) hlt.2]
                  exact hw0)⟩,
          hold⟩

/-! ### Part 4D.2: `PortLinear` Order-Independent Socket-Contraction Engine -/

def PortLinear (ws : List OpWire) : Prop :=
  (∀ e1 ∈ ws, ∀ e2 ∈ ws, e1.src = e2.src → e1 = e2) ∧
  (∀ e1 ∈ ws, ∀ e2 ∈ ws, e1.dst = e2.dst → e1 = e2)

theorem find?_wire_of_portLinear {ws : List OpWire} (hPL : PortLinear ws) {e : OpWire} (he : e ∈ ws) :
    ws.find? (fun x => x.src == e.src && x.dst == e.dst) = some e := by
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
  obtain ⟨e0, hfind⟩ := hex ws he
  obtain ⟨he0, hb⟩ := mem_of_find?_eq_some hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  have heq : e0 = e := hPL.1 e0 he0 e he hb.1
  subst heq; exact hfind

theorem find?_src_of_portLinear {ws : List OpWire} (hPL : PortLinear ws) {e : OpWire} (he : e ∈ ws) :
    ws.find? (fun x => x.src == e.src) = some e := by
  have hex : ∀ (l : List OpWire), e ∈ l → ∃ e0, l.find? (fun x => x.src == e.src) = some e0 := by
    intro l hl; induction l with
    | nil => cases hl
    | cons a r ih =>
      rcases List.mem_cons.mp hl with rfl | hr
      · exact ⟨e, by simp [List.find?]⟩
      · simp only [List.find?]; cases ha : (a.src == e.src) with | true => exact ⟨a, rfl⟩ | false => exact ih hr
  obtain ⟨e0, hfind⟩ := hex ws he
  obtain ⟨he0, hb⟩ := mem_of_find?_eq_some hfind
  have heq : e0 = e := hPL.1 e0 he0 e he (beq_iff_eq.mp hb)
  subst heq; exact hfind

theorem find?_dst_of_portLinear {ws : List OpWire} (hPL : PortLinear ws) {e : OpWire} (he : e ∈ ws) :
    ws.find? (fun x => x.dst == e.dst) = some e := by
  have hex : ∀ (l : List OpWire), e ∈ l → ∃ e0, l.find? (fun x => x.dst == e.dst) = some e0 := by
    intro l hl; induction l with
    | nil => cases hl
    | cons a r ih =>
      rcases List.mem_cons.mp hl with rfl | hr
      · exact ⟨e, by simp [List.find?]⟩
      · simp only [List.find?]; cases ha : (a.dst == e.dst) with | true => exact ⟨a, rfl⟩ | false => exact ih hr
  obtain ⟨e0, hfind⟩ := hex ws he
  obtain ⟨he0, hb⟩ := mem_of_find?_eq_some hfind
  have heq : e0 = e := hPL.2 e0 he0 e he (beq_iff_eq.mp hb)
  subst heq; exact hfind

theorem contractOneSocketOp_pair {sid : Nat} {ws : List OpWire} (hPL : PortLinear ws)
    {e1 e2 : OpWire} (he1 : e1 ∈ ws) (he2 : e2 ∈ ws)
    (hd1 : e1.dst = .sock sid) (hs1 : e1.src ≠ .sock sid)
    (hs2 : e2.src = .sock sid) (hd2 : e2.dst ≠ .sock sid) :
    PortLinear (contractOneSocketOp sid ws) ∧
    (∀ e, e ∈ contractOneSocketOp sid ws ↔
      e = ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ ∨
      (e ∈ ws ∧ e.src ≠ .sock sid ∧ e.dst ≠ .sock sid)) := by
  have hf1 : ws.find? (fun e => e.dst == .sock sid) = some e1 := by
    rw [← hd1]; exact find?_dst_of_portLinear hPL he1
  have hf2 : ws.find? (fun e => e.src == .sock sid) = some e2 := by
    rw [← hs2]; exact find?_src_of_portLinear hPL he2
  have hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = false := by
    simp [hs1, hd2]
  have heq : contractOneSocketOp sid ws =
      ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ ::
        ws.filter (fun e => e.src != PortEndpoint.sock sid && e.dst != PortEndpoint.sock sid) := by
    unfold contractOneSocketOp; dsimp only; rw [hf1, hf2]; dsimp only; rw [hloop]; rfl
  have hmem : ∀ e, e ∈ contractOneSocketOp sid ws ↔
      e = ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ ∨
      (e ∈ ws ∧ e.src ≠ .sock sid ∧ e.dst ≠ .sock sid) := by
    intro e; rw [heq]; simp only [List.mem_cons, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨?_, ?_⟩, hmem⟩
  · intro a ha b hb hsrc
    rcases (hmem a).mp ha with rfl | ⟨haw, has, had⟩ <;> rcases (hmem b).mp hb with rfl | ⟨hbw, hbs, hbd⟩
    · rfl
    · have := hPL.1 e1 he1 b hbw hsrc; rw [this] at hd1; exact False.elim (hbd hd1)
    · have := hPL.1 a haw e1 he1 hsrc; rw [← this] at hd1; exact False.elim (had hd1)
    · exact hPL.1 a haw b hbw hsrc
  · intro a ha b hb hdst
    rcases (hmem a).mp ha with rfl | ⟨haw, has, had⟩ <;> rcases (hmem b).mp hb with rfl | ⟨hbw, hbs, hbd⟩
    · rfl
    · have := hPL.2 e2 he2 b hbw hdst; rw [this] at hs2; exact False.elim (hbs hs2)
    · have := hPL.2 a haw e2 he2 hdst; rw [← this] at hs2; exact False.elim (has hs2)
    · exact hPL.2 a haw b hbw hdst

theorem contractOneSocketOp_unused {sid : Nat} {ws : List OpWire}
    (hno : ∀ e ∈ ws, e.src ≠ .sock sid ∧ e.dst ≠ .sock sid) :
    contractOneSocketOp sid ws = ws := by
  have hf1 : ws.find? (fun e => e.dst == .sock sid) = none := by
    cases h : ws.find? (fun e => e.dst == .sock sid) with
    | none => rfl
    | some e =>
      obtain ⟨he, hb⟩ := mem_of_find?_eq_some h
      exact False.elim ((hno e he).2 (beq_iff_eq.mp hb))
  have hfilt : ∀ l : List OpWire, (∀ e ∈ l, e.src ≠ .sock sid ∧ e.dst ≠ .sock sid) →
      l.filter (fun e => e.src != PortEndpoint.sock sid && e.dst != PortEndpoint.sock sid) = l := by
    intro l hl; induction l with
    | nil => rfl
    | cons a r ih =>
      have ha := hl a (List.mem_cons_self ..)
      have hb : (a.src != PortEndpoint.sock sid && a.dst != PortEndpoint.sock sid) = true := by
        simp [ha.1, ha.2]
      simp only [List.filter, hb]
      exact congrArg (a :: ·) (ih (fun e he => hl e (List.mem_cons_of_mem _ he)))
  unfold contractOneSocketOp; dsimp only; rw [hf1]; exact hfilt ws hno



/-! ### Part 4D.2B: `PortLinear` Preservation & Exact Membership Across `stepOpNet` Rules -/

private theorem detachAux4_ne_sock_of_ge4 (uid vid : Nat) (ep : PortEndpoint) (k : Nat)
    (hk : 4 ≤ k) (h : ep ≠ .sock k) : detachAux4 uid vid ep ≠ .sock k := by
  unfold detachAux4
  split; · intro hc; cases hc; omega
  · split; · intro hc; cases hc; omega
    · split; · intro hc; cases hc; omega
      · split; · intro hc; cases hc; omega
        · exact h

private theorem detachAux4_inj (uid vid : Nat) (_hne : uid ≠ vid)
    (ep1 ep2 : PortEndpoint) (h1 : ∀ k, ep1 ≠ .sock k) (h2 : ∀ k, ep2 ≠ .sock k)
    (heq : detachAux4 uid vid ep1 = detachAux4 uid vid ep2) : ep1 = ep2 := by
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

private theorem baseWires_portLinear {net : OpNet} (hW : OpNetFreshWF net) (hPL : PortLinear net.wires)
    (uid vid : Nat) (hne : uid ≠ vid) :
    PortLinear (remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)) := by
  constructor
  · intro a ha b hb hsrc
    rcases List.mem_map.mp ha with ⟨a0, ha0f, rfl⟩
    rcases List.mem_map.mp hb with ⟨b0, hb0f, rfl⟩
    have ha0 := (List.mem_filter.mp ha0f).1; have hb0 := (List.mem_filter.mp hb0f).1
    have hs := detachAux4_inj uid vid hne a0.src b0.src (fun k => (hW.noSock a0 ha0 k).1) (fun k => (hW.noSock b0 hb0 k).1) hsrc
    have heq := hPL.1 a0 ha0 b0 hb0 hs; subst heq; rfl
  · intro a ha b hb hdst
    rcases List.mem_map.mp ha with ⟨a0, ha0f, rfl⟩
    rcases List.mem_map.mp hb with ⟨b0, hb0f, rfl⟩
    have ha0 := (List.mem_filter.mp ha0f).1; have hb0 := (List.mem_filter.mp hb0f).1
    have hd := detachAux4_inj uid vid hne a0.dst b0.dst (fun k => (hW.noSock a0 ha0 k).2) (fun k => (hW.noSock b0 hb0 k).2) hdst
    have heq := hPL.2 a0 ha0 b0 hb0 hd; subst heq; rfl

private theorem detachAux4_plain (uid vid : Nat) (ep : PortEndpoint)
    (h1 : ep ≠ .node uid .p1) (h2 : ep ≠ .node uid .p2)
    (h3 : ep ≠ .node vid .p1) (h4 : ep ≠ .node vid .p2) :
    detachAux4 uid vid ep = ep := by
  unfold detachAux4
  simp [h1, h2, h3, h4]

private theorem portLinear_cons {e : OpWire} {ws : List OpWire} (hPL : PortLinear ws)
    (hs : ∀ x ∈ ws, x.src ≠ e.src) (hd : ∀ x ∈ ws, x.dst ≠ e.dst) :
    PortLinear (e :: ws) := by
  constructor
  · intro a ha b hb heq
    rcases List.mem_cons.mp ha with rfl | har <;> rcases List.mem_cons.mp hb with rfl | hbr
    · rfl
    · exact False.elim (hs b hbr heq.symm)
    · exact False.elim (hs a har heq)
    · exact hPL.1 a har b hbr heq
  · intro a ha b hb heq
    rcases List.mem_cons.mp ha with rfl | har <;> rcases List.mem_cons.mp hb with rfl | hbr
    · rfl
    · exact False.elim (hd b hbr heq.symm)
    · exact False.elim (hd a har heq)
    · exact hPL.2 a har b hbr heq

/-- Helper: Any `PortLinear` wire list has a unique wire for any endpoint; useful to show
    none of `baseWires` touch `.node newId _` (fresh IDs `≥ net.nextId`) or wrong-side sockets! -/
private theorem baseWires_lt {net : OpNet} (hW : OpNetFreshWF net) (uid vid : Nat)
    {e : OpWire} (he : e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)) :
    (∀ id sl, e.src = .node id sl → id < net.nextId) ∧
    (∀ id sl, e.dst = .node id sl → id < net.nextId) := by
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

private theorem baseWires_mem_of_untouched {net : OpNet} (uid vid : Nat) {e0 : OpWire}
    (he0 : e0 ∈ net.wires)
    (hnotM : ¬ (e0.src = .node uid .p0 ∧ e0.dst = .node vid .p0))
    (hs : e0.src ≠ .node uid .p1 ∧ e0.src ≠ .node uid .p2 ∧ e0.src ≠ .node vid .p1 ∧ e0.src ≠ .node vid .p2)
    (hd : e0.dst ≠ .node uid .p1 ∧ e0.dst ≠ .node uid .p2 ∧ e0.dst ≠ .node vid .p1 ∧ e0.dst ≠ .node vid .p2) :
    e0 ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires) := by
  have hf : e0 ∈ removeMainOpWire uid vid net.wires := by
    refine List.mem_filter.mpr ⟨he0, ?_⟩
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    by_cases h1 : e0.src = .node uid .p0
    · right; intro h2; exact hnotM ⟨h1, h2⟩
    · left; exact h1
  have hm : (⟨detachAux4 uid vid e0.src, detachAux4 uid vid e0.dst, e0.weight⟩ : OpWire) ∈
      remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires) :=
    List.mem_map.mpr ⟨e0, hf, rfl⟩
  rw [detachAux4_plain uid vid e0.src hs.1 hs.2.1 hs.2.2.1 hs.2.2.2,
      detachAux4_plain uid vid e0.dst hd.1 hd.2.1 hd.2.2.1 hd.2.2.2] at hm
  exact hm

/-- Helper: `PortBipartite` ensures every `src` endpoint is distinct from every `dst` endpoint
    (true on every S8S10 net, making `baseWires` socket-direction checks 1-line!). -/
def PortBipartite (ws : List OpWire) : Prop :=
  ∀ e1 ∈ ws, ∀ e2 ∈ ws, e1.src ≠ e2.dst



/-! ### Part 4D.2C: Clean `CleanOpState` & `NonSockBipartite` Socket-Contraction Combinator -/

structure CleanOpState (net : OpNet) : Prop where
  wf  : OpNetFreshWF net
  pl  : PortLinear net.wires
  bip : PortBipartite net.wires

def NonSockBipartite (ws : List OpWire) : Prop :=
  ∀ e1 ∈ ws, ∀ e2 ∈ ws, (∀ k : Nat, e1.src ≠ .sock k) → e1.src ≠ e2.dst

private theorem baseWires_bip {net : OpNet} (hC : CleanOpState net) (uid vid : Nat) (hne : uid ≠ vid) :
    PortBipartite (remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)) := by
  intro a ha b hb heq
  rcases List.mem_map.mp ha with ⟨a0, ha0f, rfl⟩
  rcases List.mem_map.mp hb with ⟨b0, hb0f, rfl⟩
  have ha0 := (List.mem_filter.mp ha0f).1; have hb0 := (List.mem_filter.mp hb0f).1
  have h0 := detachAux4_inj uid vid hne a0.src b0.dst
    (fun k => (hC.wf.noSock a0 ha0 k).1) (fun k => (hC.wf.noSock b0 hb0 k).2) heq
  exact hC.bip a0 ha0 b0 hb0 h0

private theorem nonSockBip_of_bip {ws : List OpWire} (h : PortBipartite ws) : NonSockBipartite ws :=
  fun e1 h1 e2 h2 _ => h e1 h1 e2 h2

private theorem bip_of_nonSockBip {ws : List OpWire} (h : NonSockBipartite ws)
    (hns : ∀ e ∈ ws, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k) : PortBipartite ws :=
  fun e1 h1 e2 h2 => h e1 h1 e2 h2 (fun k => (hns e1 h1 k).1)

private theorem nonSockBip_cons {e : OpWire} {ws : List OpWire} (hB : NonSockBipartite ws)
    (hself : (∀ k, e.src ≠ .sock k) → e.src ≠ e.dst)
    (hs : (∀ k, e.src ≠ .sock k) → ∀ x ∈ ws, e.src ≠ x.dst)
    (hd : ∀ x ∈ ws, (∀ k, x.src ≠ .sock k) → x.src ≠ e.dst) :
    NonSockBipartite (e :: ws) := by
  intro a ha b hb hnsA
  rcases List.mem_cons.mp ha with rfl | har <;> rcases List.mem_cons.mp hb with rfl | hbr
  · exact hself hnsA
  · exact hs hnsA b hbr
  · exact hd a har hnsA
  · exact hB a har b hbr hnsA

private theorem contractOneSocketOp_pair_nsb {sid : Nat} {ws : List OpWire}
    (hPL : PortLinear ws) (hNSB : NonSockBipartite ws)
    {e1 e2 : OpWire} (he1 : e1 ∈ ws) (he2 : e2 ∈ ws)
    (hd1 : e1.dst = .sock sid) (hs1 : e1.src ≠ .sock sid)
    (hs2 : e2.src = .sock sid) (hd2 : e2.dst ≠ .sock sid) :
    PortLinear (contractOneSocketOp sid ws) ∧
    NonSockBipartite (contractOneSocketOp sid ws) ∧
    (∀ e, e ∈ contractOneSocketOp sid ws ↔
      e = ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ ∨
      (e ∈ ws ∧ e.src ≠ .sock sid ∧ e.dst ≠ .sock sid)) := by
  obtain ⟨hPL', hmem⟩ := contractOneSocketOp_pair hPL he1 he2 hd1 hs1 hs2 hd2
  refine ⟨hPL', ?_, hmem⟩
  intro a ha b hb hnsA
  rcases (hmem a).mp ha with rfl | ⟨haw, _, _⟩ <;> rcases (hmem b).mp hb with rfl | ⟨hbw, _, _⟩
  · exact hNSB e1 he1 e2 he2 hnsA
  · exact hNSB e1 he1 b hbw hnsA
  · exact hNSB a haw e2 he2 hnsA
  · exact hNSB a haw b hbw hnsA

private theorem baseWires_no_sock_of_missing_src {net : OpNet} (hC : CleanOpState net) (uid vid : Nat)
    (hne : uid ≠ vid) (ep : PortEndpoint) (sid : Nat)
    (hns_ep : ∀ k, ep ≠ .sock k)
    (hdet : detachAux4 uid vid ep = .sock sid)
    (hno : ∀ e ∈ net.wires, e.src ≠ ep) :
    ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), e.src ≠ .sock sid := by
  intro e he heq
  rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
  have he0 := (List.mem_filter.mp he0f).1
  have h1 := detachAux4_inj uid vid hne e0.src ep (fun k => (hC.wf.noSock e0 he0 k).1) hns_ep (heq.trans hdet.symm)
  exact hno e0 he0 h1

private theorem baseWires_no_sock_of_missing_dst {net : OpNet} (hC : CleanOpState net) (uid vid : Nat)
    (hne : uid ≠ vid) (ep : PortEndpoint) (sid : Nat)
    (hns_ep : ∀ k, ep ≠ .sock k)
    (hdet : detachAux4 uid vid ep = .sock sid)
    (hno : ∀ e ∈ net.wires, e.dst ≠ ep) :
    ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), e.dst ≠ .sock sid := by
  intro e he heq
  rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
  have he0 := (List.mem_filter.mp he0f).1
  have h1 := detachAux4_inj uid vid hne e0.dst ep (fun k => (hC.wf.noSock e0 he0 k).2) hns_ep (heq.trans hdet.symm)
  exact hno e0 he0 h1

private theorem baseWires_no_node_ge {net : OpNet} (hW : OpNetFreshWF net) (uid vid : Nat)
    (nid : Nat) (hge : net.nextId ≤ nid) (sl : PortSlot) :
    ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires),
      e.src ≠ .node nid sl ∧ e.dst ≠ .node nid sl := by
  intro e he
  have hlt := baseWires_lt hW uid vid he
  exact ⟨fun h => by have := hlt.1 nid sl h; omega, fun h => by have := hlt.2 nid sl h; omega⟩

private theorem mem_baseWires_of_mem {net : OpNet} (uid vid : Nat) {e0 : OpWire}
    (he0 : e0 ∈ net.wires) (hnotM : ¬ (e0.src = .node uid .p0 ∧ e0.dst = .node vid .p0)) :
    ⟨detachAux4 uid vid e0.src, detachAux4 uid vid e0.dst, e0.weight⟩ ∈
      remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires) := by
  refine List.mem_map.mpr ⟨e0, List.mem_filter.mpr ⟨he0, ?_⟩, rfl⟩
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  by_cases h1 : e0.src = .node uid .p0
  · right; intro h2; exact hnotM ⟨h1, h2⟩
  · left; exact h1

private theorem baseWires_noSock_ge4 {net : OpNet} (hW : OpNetFreshWF net) (uid vid : Nat) :
    ∀ e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires),
      ∀ k : Nat, 4 ≤ k → e.src ≠ .sock k ∧ e.dst ≠ .sock k := by
  intro e he k hk
  rcases List.mem_map.mp he with ⟨e0, he0f, rfl⟩
  have hns := hW.noSock e0 (List.mem_filter.mp he0f).1 k
  exact ⟨detachAux4_ne_sock_of_ge4 uid vid e0.src k hk hns.1,
         detachAux4_ne_sock_of_ge4 uid vid e0.dst k hk hns.2⟩

private theorem freshNodes4_wf {net : OpNet} (hW : OpNetFreshWF net) (uid vid : Nat)
    (n0 n1 n2 n3 : OpNode)
    (h0 : n0.id = net.nextId) (h1 : n1.id = net.nextId + 1)
    (h2 : n2.id = net.nextId + 2) (h3 : n3.id = net.nextId + 3) :
    let ns := n0 :: n1 :: n2 :: n3 :: removeOpNodes uid vid net.nodes
    (∀ nd ∈ ns, nd.id < net.nextId + 4) ∧
    (∀ a ∈ ns, ∀ b ∈ ns, a.id = b.id → a = b) := by
  have hbnLt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId :=
    fun nd h => hW.idLt nd (List.mem_filter.mp h).1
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

/-- **MASTER 4-SOCKET CONTRACTION COMBINATOR**:
    Given `PortLinear ws ∧ NonSockBipartite ws` and the 4 sequential socket pairs `(a0,b0)..(a3,b3)`,
    proves `PortLinear`, `NonSockBipartite`, survival of all non-socket wires, and membership of all contracted wires! -/
private theorem contract4_pairs_exact {ws : List OpWire} (hPL : PortLinear ws) (hNSB : NonSockBipartite ws)
    {a0 b0 a1 b1 a2 b2 a3 b3 : OpWire}
    (ha0 : a0 ∈ ws) (hb0 : b0 ∈ ws) (hda0 : a0.dst = .sock 0) (hsa0 : a0.src ≠ .sock 0)
    (hsb0 : b0.src = .sock 0) (hdb0 : b0.dst ≠ .sock 0)
    (h1_spec : ∀ ws1 : List OpWire, (∀ e, e ∈ ws1 ↔ e = ⟨a0.src, b0.dst, PosHomeo.comp a0.weight b0.weight⟩ ∨ (e ∈ ws ∧ e.src ≠ .sock 0 ∧ e.dst ≠ .sock 0)) →
      a1 ∈ ws1 ∧ b1 ∈ ws1 ∧ a1.dst = .sock 1 ∧ a1.src ≠ .sock 1 ∧ b1.src = .sock 1 ∧ b1.dst ≠ .sock 1)
    (h2_spec : ∀ ws1 ws2 : List OpWire,
      (∀ e, e ∈ ws1 ↔ e = ⟨a0.src, b0.dst, PosHomeo.comp a0.weight b0.weight⟩ ∨ (e ∈ ws ∧ e.src ≠ .sock 0 ∧ e.dst ≠ .sock 0)) →
      (∀ e, e ∈ ws2 ↔ e = ⟨a1.src, b1.dst, PosHomeo.comp a1.weight b1.weight⟩ ∨ (e ∈ ws1 ∧ e.src ≠ .sock 1 ∧ e.dst ≠ .sock 1)) →
      a2 ∈ ws2 ∧ b2 ∈ ws2 ∧ a2.dst = .sock 2 ∧ a2.src ≠ .sock 2 ∧ b2.src = .sock 2 ∧ b2.dst ≠ .sock 2)
    (h3_spec : ∀ ws1 ws2 ws3 : List OpWire,
      (∀ e, e ∈ ws1 ↔ e = ⟨a0.src, b0.dst, PosHomeo.comp a0.weight b0.weight⟩ ∨ (e ∈ ws ∧ e.src ≠ .sock 0 ∧ e.dst ≠ .sock 0)) →
      (∀ e, e ∈ ws2 ↔ e = ⟨a1.src, b1.dst, PosHomeo.comp a1.weight b1.weight⟩ ∨ (e ∈ ws1 ∧ e.src ≠ .sock 1 ∧ e.dst ≠ .sock 1)) →
      (∀ e, e ∈ ws3 ↔ e = ⟨a2.src, b2.dst, PosHomeo.comp a2.weight b2.weight⟩ ∨ (e ∈ ws2 ∧ e.src ≠ .sock 2 ∧ e.dst ≠ .sock 2)) →
      a3 ∈ ws3 ∧ b3 ∈ ws3 ∧ a3.dst = .sock 3 ∧ a3.src ≠ .sock 3 ∧ b3.src = .sock 3 ∧ b3.dst ≠ .sock 3) :
    PortLinear (contractSockets4Op ws) ∧ NonSockBipartite (contractSockets4Op ws) ∧
    (∀ e ∈ ws, (∀ k : Nat, k < 4 → e.src ≠ .sock k ∧ e.dst ≠ .sock k) → e ∈ contractSockets4Op ws) ∧
    ⟨a3.src, b3.dst, PosHomeo.comp a3.weight b3.weight⟩ ∈ contractSockets4Op ws ∧
    (a2.src ≠ .sock 3 → b2.dst ≠ .sock 3 → ⟨a2.src, b2.dst, PosHomeo.comp a2.weight b2.weight⟩ ∈ contractSockets4Op ws) ∧
    (a1.src ≠ .sock 2 → b1.dst ≠ .sock 2 → a1.src ≠ .sock 3 → b1.dst ≠ .sock 3 → ⟨a1.src, b1.dst, PosHomeo.comp a1.weight b1.weight⟩ ∈ contractSockets4Op ws) ∧
    (a0.src ≠ .sock 1 → b0.dst ≠ .sock 1 → a0.src ≠ .sock 2 → b0.dst ≠ .sock 2 → a0.src ≠ .sock 3 → b0.dst ≠ .sock 3 → ⟨a0.src, b0.dst, PosHomeo.comp a0.weight b0.weight⟩ ∈ contractSockets4Op ws) := by
  obtain ⟨hPL1, hNSB1, hm1⟩ := contractOneSocketOp_pair_nsb hPL hNSB ha0 hb0 hda0 hsa0 hsb0 hdb0
  obtain ⟨ha1, hb1, hda1, hsa1, hsb1, hdb1⟩ := h1_spec _ hm1
  obtain ⟨hPL2, hNSB2, hm2⟩ := contractOneSocketOp_pair_nsb hPL1 hNSB1 ha1 hb1 hda1 hsa1 hsb1 hdb1
  obtain ⟨ha2, hb2, hda2, hsa2, hsb2, hdb2⟩ := h2_spec _ _ hm1 hm2
  obtain ⟨hPL3, hNSB3, hm3⟩ := contractOneSocketOp_pair_nsb hPL2 hNSB2 ha2 hb2 hda2 hsa2 hsb2 hdb2
  obtain ⟨ha3, hb3, hda3, hsa3, hsb3, hdb3⟩ := h3_spec _ _ _ hm1 hm2 hm3
  obtain ⟨hPL4, hNSB4, hm4⟩ := contractOneSocketOp_pair_nsb hPL3 hNSB3 ha3 hb3 hda3 hsa3 hsb3 hdb3
  refine ⟨hPL4, hNSB4, ?_, (hm4 _).mpr (Or.inl rfl), ?_, ?_, ?_⟩
  · intro e he hno
    exact (hm4 e).mpr (Or.inr ⟨(hm3 e).mpr (Or.inr ⟨(hm2 e).mpr (Or.inr ⟨(hm1 e).mpr (Or.inr ⟨he, (hno 0 (by decide)).1, (hno 0 (by decide)).2⟩),
      (hno 1 (by decide)).1, (hno 1 (by decide)).2⟩), (hno 2 (by decide)).1, (hno 2 (by decide)).2⟩),
      (hno 3 (by decide)).1, (hno 3 (by decide)).2⟩)
  · intro hs3 hd3
    exact (hm4 _).mpr (Or.inr ⟨(hm3 _).mpr (Or.inl rfl), hs3, hd3⟩)
  · intro hs2 hd2 hs3 hd3
    exact (hm4 _).mpr (Or.inr ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inl rfl), hs2, hd2⟩), hs3, hd3⟩)
  · intro hs1 hd1 hs2 hd2 hs3 hd3
    exact (hm4 _).mpr (Or.inr ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inl rfl), hs1, hd1⟩), hs2, hd2⟩), hs3, hd3⟩)


private def fanChainTarget (f0 a0 : Nat) : Nat → PortEndpoint
  | 0 => .node a0 .p0
  | _ + 1 => .node f0 .p0

private def fanChainWeight : Nat → PosHomeo
  | 0 => iterateHomeo genx 1
  | _ + 1 => PosHomeo.id

/-- Exact compilation of `wireVarUsesOp` for `churchFUses a0 k`. -/

private def isSrcBase (n : Nat) : PortEndpoint → Bool
  | .root | .sock _ => false
  | .node id sl =>
    if id < 2 then sl == .p2
    else if id < 4 then sl == .p0 || sl == .p1
    else if id < 5 + n then sl == .p2
    else if id < 5 + 2 * n then sl == .p1 || sl == .p2
    else if id = 5 + 2 * n then sl == .p0 || sl == .p1
    else if id = 6 + 2 * n then sl == .p2
    else if id = 7 + 2 * n then sl == .p1 || sl == .p2
    else false

private def keySrcBase (n : Nat) : PortEndpoint → Option OpWire
  | .node id .p0 =>
    if id = 2 then some ⟨.node 2 .p0, .node 1 .p0, PosHomeo.id⟩
    else if id = 3 then some ⟨.node 3 .p0, .node 2 .p2, PosHomeo.id⟩
    else if id = 5 + 2 * n then some ⟨.node (5 + 2 * n) .p0, .node 1 .p1, PosHomeo.id⟩
    else none
  | .node id .p1 =>
    if id = 2 then some ⟨.node 2 .p1, fanChainTarget (5 + n) 4 n, fanChainWeight n⟩
    else if id = 3 then some ⟨.node 3 .p1, .node (4 + n) .p1, PosHomeo.id⟩
    else if 5 + n ≤ id ∧ id < 5 + 2 * n then
      let j := id - (5 + n)
      some ⟨.node id .p1, .node (4 + j) .p0, iterateHomeo genx 1⟩
    else if id = 5 + 2 * n then some ⟨.node (5 + 2 * n) .p1, .node (7 + 2 * n) .p0, PosHomeo.id⟩
    else if id = 7 + 2 * n then some ⟨.node (7 + 2 * n) .p1, .node (6 + 2 * n) .p0, PosHomeo.id⟩
    else none
  | .node id .p2 =>
    if id = 0 then some ⟨.node 0 .p2, .root, PosHomeo.id⟩
    else if id = 1 then some ⟨.node 1 .p2, .node 0 .p0, PosHomeo.id⟩
    else if id = 4 then some ⟨.node 4 .p2, .node 3 .p2, PosHomeo.id⟩
    else if 5 ≤ id ∧ id < 5 + n then some ⟨.node id .p2, .node (id - 1) .p1, PosHomeo.id⟩
    else if 5 + n ≤ id ∧ id < 5 + 2 * n then
      let j := id - (5 + n)
      some ⟨.node id .p2, fanChainTarget (id + 1) (4 + j + 1) (n - 1 - j), fanChainWeight (n - 1 - j)⟩
    else if id = 6 + 2 * n then some ⟨.node (6 + 2 * n) .p2, .node (5 + 2 * n) .p2, PosHomeo.id⟩
    else if id = 7 + 2 * n then some ⟨.node (7 + 2 * n) .p2, .node (6 + 2 * n) .p1, PosHomeo.id⟩
    else none
  | _ => none

private def keyDstBase (n : Nat) : PortEndpoint → Option OpWire
  | .root => some ⟨.node 0 .p2, .root, PosHomeo.id⟩
  | .node id .p0 =>
    if id = 0 then some ⟨.node 1 .p2, .node 0 .p0, PosHomeo.id⟩
    else if id = 1 then some ⟨.node 2 .p0, .node 1 .p0, PosHomeo.id⟩
    else if 4 ≤ id ∧ id < 4 + n then
      let j := id - 4
      some ⟨.node (5 + n + j) .p1, .node id .p0, iterateHomeo genx 1⟩
    else if id = 4 + n then
      if n = 0 then some ⟨.node 2 .p1, .node 4 .p0, iterateHomeo genx 1⟩
      else some ⟨.node (5 + n + (n - 1)) .p2, .node (4 + n) .p0, iterateHomeo genx 1⟩
    else if id = 5 + n ∧ 1 ≤ n then some ⟨.node 2 .p1, .node (5 + n) .p0, PosHomeo.id⟩
    else if 5 + n < id ∧ id < 5 + 2 * n then some ⟨.node (id - 1) .p2, .node id .p0, PosHomeo.id⟩
    else if id = 6 + 2 * n then some ⟨.node (7 + 2 * n) .p1, .node (6 + 2 * n) .p0, PosHomeo.id⟩
    else if id = 7 + 2 * n then some ⟨.node (5 + 2 * n) .p1, .node (7 + 2 * n) .p0, PosHomeo.id⟩
    else none
  | .node id .p1 =>
    if id = 0 then some ⟨.node (8 + 2 * n) .p0, .node 0 .p1, PosHomeo.id⟩
    else if id = 1 then some ⟨.node (5 + 2 * n) .p0, .node 1 .p1, PosHomeo.id⟩
    else if 4 ≤ id ∧ id < 4 + n then some ⟨.node (id + 1) .p2, .node id .p1, PosHomeo.id⟩
    else if id = 4 + n then some ⟨.node 3 .p1, .node (4 + n) .p1, PosHomeo.id⟩
    else if id = 6 + 2 * n then some ⟨.node (7 + 2 * n) .p2, .node (6 + 2 * n) .p1, PosHomeo.id⟩
    else none
  | .node id .p2 =>
    if id = 2 then some ⟨.node 3 .p0, .node 2 .p2, PosHomeo.id⟩
    else if id = 3 then some ⟨.node 4 .p2, .node 3 .p2, PosHomeo.id⟩
    else if id = 5 + 2 * n then some ⟨.node (6 + 2 * n) .p2, .node (5 + 2 * n) .p2, PosHomeo.id⟩
    else none
  | _ => none



private def isSrcK (n : Nat) : PortEndpoint → Bool
  | .node id sl =>
    let m0 := 8 + 2 * n
    if id < m0 then isSrcBase n (.node id sl)
    else match id - m0 with
    | 0 | 3 | 4 | 6 => sl == .p0 || sl == .p1
    | 1 | 2 => sl == .p2
    | _ => false
  | ep => isSrcBase n ep

private def keySrcK (n : Nat) : PortEndpoint → Option OpWire
  | .node id sl =>
    let m0 := 8 + 2 * n
    if id < m0 then keySrcBase n (.node id sl)
    else match id - m0, sl with
    | 0, .p0 => some ⟨.node m0 .p0, .node 0 .p1, PosHomeo.id⟩
    | 0, .p1 => some ⟨.node m0 .p1, .node (m0 + 2) .p1, PosHomeo.id⟩
    | 1, .p2 => some ⟨.node (m0 + 1) .p2, .node m0 .p2, PosHomeo.id⟩
    | 6, .p0 => some ⟨.node (m0 + 6) .p0, .node (m0 + 1) .p1, PosHomeo.id⟩
    | 2, .p2 => some ⟨.node (m0 + 2) .p2, .node (m0 + 1) .p0, PosHomeo.id⟩
    | 6, .p1 => some ⟨.node (m0 + 6) .p1, .node (m0 + 6) .p2, PosHomeo.id⟩
    | 3, .p0 => some ⟨.node (m0 + 3) .p0, .node (m0 + 2) .p0, PosHomeo.id⟩
    | 3, .p1 => some ⟨.node (m0 + 3) .p1, .node (m0 + 4) .p2, iterateHomeo genx 1⟩
    | 4, .p0 => some ⟨.node (m0 + 4) .p0, .node (m0 + 3) .p2, PosHomeo.id⟩
    | 4, .p1 => some ⟨.node (m0 + 4) .p1, .node (m0 + 5) .p0, PosHomeo.id⟩
    | _, _ => none
  | ep => keySrcBase n ep

private def keyDstK (n : Nat) : PortEndpoint → Option OpWire
  | .node id sl =>
    let m0 := 8 + 2 * n
    if id < m0 then keyDstBase n (.node id sl)
    else match id - m0, sl with
    | 0, .p2 => some ⟨.node (m0 + 1) .p2, .node m0 .p2, PosHomeo.id⟩
    | 2, .p1 => some ⟨.node m0 .p1, .node (m0 + 2) .p1, PosHomeo.id⟩
    | 1, .p1 => some ⟨.node (m0 + 6) .p0, .node (m0 + 1) .p1, PosHomeo.id⟩
    | 1, .p0 => some ⟨.node (m0 + 2) .p2, .node (m0 + 1) .p0, PosHomeo.id⟩
    | 6, .p2 => some ⟨.node (m0 + 6) .p1, .node (m0 + 6) .p2, PosHomeo.id⟩
    | 2, .p0 => some ⟨.node (m0 + 3) .p0, .node (m0 + 2) .p0, PosHomeo.id⟩
    | 4, .p2 => some ⟨.node (m0 + 3) .p1, .node (m0 + 4) .p2, iterateHomeo genx 1⟩
    | 3, .p2 => some ⟨.node (m0 + 4) .p0, .node (m0 + 3) .p2, PosHomeo.id⟩
    | 5, .p0 => some ⟨.node (m0 + 4) .p1, .node (m0 + 5) .p0, PosHomeo.id⟩
    | _, _ => none
  | ep => keyDstBase n ep

private def keyNdK (n : Nat) (id : Nat) : Option OpNode :=
  let m0 := 8 + 2 * n
  if id < m0 then
    if id = 0 then some ⟨0, .negTag .app, 0, PosHomeo.id, 0, []⟩
    else if id = 1 then some ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩
    else if id = 2 then some ⟨2, .posTag .lam, 0, PosHomeo.id, 0, []⟩
    else if id = 3 then some ⟨3, .posTag .lam, 0, PosHomeo.id, 0, []⟩
    else if 4 ≤ id ∧ id < 5 + n then some ⟨id, .negTag .app, 0, PosHomeo.id, 0, []⟩
    else if 5 + n ≤ id ∧ id < 5 + 2 * n then some ⟨id, .negTag .dupNeg, 1 + (id - (5 + n)), PosHomeo.id, 0, []⟩
    else if id = 5 + 2 * n then some ⟨5 + 2 * n, .posTag .lam, 0, PosHomeo.id, 0, []⟩
    else if id = 6 + 2 * n then some ⟨6 + 2 * n, .negTag .app, 0, PosHomeo.id, 0, []⟩
    else if id = 7 + 2 * n then some ⟨7 + 2 * n, .negTag .dupNeg, 1 + n, PosHomeo.id, 0, []⟩
    else none
  else match id - m0 with
  | 0 => some ⟨m0, .posTag .lam, 0, PosHomeo.id, 0, []⟩
  | 1 => some ⟨m0 + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩
  | 2 => some ⟨m0 + 2, .negTag .app, 0, PosHomeo.id, 0, []⟩
  | 3 => some ⟨m0 + 3, .posTag .lam, 0, PosHomeo.id, 0, []⟩
  | 4 => some ⟨m0 + 4, .posTag .lam, 0, PosHomeo.id, 0, []⟩
  | 5 => some ⟨m0 + 5, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩
  | 6 => some ⟨m0 + 6, .posTag .lam, 0, PosHomeo.id, 0, []⟩
  | _ => none



/-! ### Part 4D.2D: Pure Structural `CleanOpState` Step Lemmas (Order-Independent & Ultra-Fast!) -/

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

private def pairsNSB (ps : List (PortEndpoint × PortEndpoint)) : Bool :=
  ps.all fun p => match p.1 with | .sock _ => true | _ => ps.all fun q => p.1 != q.2

private theorem portLinear_of_shift_pairsDisj (N : Nat) (ws0 : List OpWire)
    (h : pairsDisj (ws0.map fun e => (e.src, e.dst)) = true) :
    PortLinear (ws0.map fun e => ⟨shiftEp N e.src, shiftEp N e.dst, e.weight⟩) := by
  induction ws0 with
  | nil => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons a r ih =>
    simp only [List.map, pairsDisj, Bool.and_eq_true, List.all_eq_true, List.mem_map] at h
    have ihr := ih h.2
    refine portLinear_cons ihr ?_ ?_
    · intro x hx heq
      rcases List.mem_map.mp hx with ⟨b, hbr, rfl⟩
      have hb := h.1 (b.src, b.dst) ⟨b, hbr, rfl⟩
      simp only [bne_iff_ne] at hb
      exact hb.1 (shiftEp_inj N heq.symm)
    · intro x hx heq
      rcases List.mem_map.mp hx with ⟨b, hbr, rfl⟩
      have hb := h.1 (b.src, b.dst) ⟨b, hbr, rfl⟩
      simp only [bne_iff_ne] at hb
      exact hb.2 (shiftEp_inj N heq.symm)

private theorem nonSockBip_of_shift_pairsNSB (N : Nat) (ws0 : List OpWire)
    (h : pairsNSB (ws0.map fun e => (e.src, e.dst)) = true) :
    NonSockBipartite (ws0.map fun e => ⟨shiftEp N e.src, shiftEp N e.dst, e.weight⟩) := by
  intro a ha b hb hnsA heq
  rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
  rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
  unfold pairsNSB at h
  have h1 := (List.all_eq_true.mp h) (a0.src, a0.dst) (List.mem_map.mpr ⟨a0, ha0, rfl⟩)
  cases hs : a0.src with
  | sock k => exact hnsA k (by simp [shiftEp, hs])
  | root | node _ _ =>
    rw [hs] at h1; dsimp only at h1
    have h2 := (List.all_eq_true.mp h1) (b0.src, b0.dst) (List.mem_map.mpr ⟨b0, hb0, rfl⟩)
    rw [← hs] at h2
    exact (bne_iff_ne.mp h2) (shiftEp_inj N heq)

private theorem dupLam_wsNew_pl_nsb (N : Nat) (w : PosHomeo) :
    let ws : List OpWire :=
      [⟨.node N .p0, .sock 2, w⟩, ⟨.node (N + 1) .p0, .sock 3, w⟩,
       ⟨.node (N + 2) .p0, .sock 0, PosHomeo.id⟩, ⟨.sock 1, .node (N + 3) .p0, PosHomeo.id⟩,
       ⟨.node N .p1, .node (N + 2) .p1, PosHomeo.id⟩, ⟨.node (N + 1) .p1, .node (N + 2) .p2, PosHomeo.id⟩,
       ⟨.node (N + 3) .p1, .node N .p2, PosHomeo.id⟩, ⟨.node (N + 3) .p2, .node (N + 1) .p2, PosHomeo.id⟩]
    PortLinear ws ∧ NonSockBipartite ws :=
  let b : List OpWire :=
    [⟨.node 0 .p0, .sock 2, w⟩, ⟨.node 1 .p0, .sock 3, w⟩,
     ⟨.node 2 .p0, .sock 0, PosHomeo.id⟩, ⟨.sock 1, .node 3 .p0, PosHomeo.id⟩,
     ⟨.node 0 .p1, .node 2 .p1, PosHomeo.id⟩, ⟨.node 1 .p1, .node 2 .p2, PosHomeo.id⟩,
     ⟨.node 3 .p1, .node 0 .p2, PosHomeo.id⟩, ⟨.node 3 .p2, .node 1 .p2, PosHomeo.id⟩]
  ⟨portLinear_of_shift_pairsDisj N b rfl, nonSockBip_of_shift_pairsNSB N b rfl⟩

private theorem dupComm_wsNew_pl_nsb (N : Nat) (w : PosHomeo) :
    let ws : List OpWire :=
      [⟨.sock 0, .node N .p0, PosHomeo.id⟩, ⟨.sock 1, .node (N + 1) .p0, PosHomeo.id⟩,
       ⟨.node (N + 2) .p0, .sock 2, PosHomeo.id⟩, ⟨.node (N + 3) .p0, .sock 3, PosHomeo.id⟩,
       ⟨.node N .p1, .node (N + 2) .p1, w⟩, ⟨.node N .p2, .node (N + 3) .p1, w⟩,
       ⟨.node (N + 1) .p1, .node (N + 2) .p2, w⟩, ⟨.node (N + 1) .p2, .node (N + 3) .p2, w⟩]
    PortLinear ws ∧ NonSockBipartite ws :=
  let b : List OpWire :=
    [⟨.sock 0, .node 0 .p0, PosHomeo.id⟩, ⟨.sock 1, .node 1 .p0, PosHomeo.id⟩,
     ⟨.node 2 .p0, .sock 2, PosHomeo.id⟩, ⟨.node 3 .p0, .sock 3, PosHomeo.id⟩,
     ⟨.node 0 .p1, .node 2 .p1, w⟩, ⟨.node 0 .p2, .node 3 .p1, w⟩,
     ⟨.node 1 .p1, .node 2 .p2, w⟩, ⟨.node 1 .p2, .node 3 .p2, w⟩]
  ⟨portLinear_of_shift_pairsDisj N b rfl, nonSockBip_of_shift_pairsNSB N b rfl⟩

private theorem dupApp_wsNew_pl_nsb (N : Nat) (w : PosHomeo) :
    let ws : List OpWire :=
      [⟨.sock 0, .node N .p0, w⟩, ⟨.sock 1, .node (N + 1) .p0, w⟩,
       ⟨.sock 2, .node (N + 2) .p0, PosHomeo.id⟩, ⟨.node (N + 3) .p0, .sock 3, PosHomeo.id⟩,
       ⟨.node (N + 2) .p1, .node N .p1, PosHomeo.id⟩, ⟨.node (N + 2) .p2, .node (N + 1) .p1, PosHomeo.id⟩,
       ⟨.node N .p2, .node (N + 3) .p1, PosHomeo.id⟩, ⟨.node (N + 1) .p2, .node (N + 3) .p2, PosHomeo.id⟩]
    PortLinear ws ∧ NonSockBipartite ws :=
  let b : List OpWire :=
    [⟨.sock 0, .node 0 .p0, w⟩, ⟨.sock 1, .node 1 .p0, w⟩,
     ⟨.sock 2, .node 2 .p0, PosHomeo.id⟩, ⟨.node 3 .p0, .sock 3, PosHomeo.id⟩,
     ⟨.node 2 .p1, .node 0 .p1, PosHomeo.id⟩, ⟨.node 2 .p2, .node 1 .p1, PosHomeo.id⟩,
     ⟨.node 0 .p2, .node 3 .p1, PosHomeo.id⟩, ⟨.node 1 .p2, .node 3 .p2, PosHomeo.id⟩]
  ⟨portLinear_of_shift_pairsDisj N b rfl, nonSockBip_of_shift_pairsNSB N b rfl⟩

private theorem append_pl_nsb {ws1 ws2 : List OpWire}
    (hPL1 : PortLinear ws1) (hPL2 : PortLinear ws2)
    (hNSB1 : NonSockBipartite ws1) (hNSB2 : NonSockBipartite ws2)
    (hsrc : ∀ a ∈ ws1, ∀ b ∈ ws2, a.src ≠ b.src)
    (hdst : ∀ a ∈ ws1, ∀ b ∈ ws2, a.dst ≠ b.dst)
    (hs1d2 : ∀ a ∈ ws1, (∀ k, a.src ≠ .sock k) → ∀ b ∈ ws2, a.src ≠ b.dst)
    (hs2d1 : ∀ b ∈ ws2, (∀ k, b.src ≠ .sock k) → ∀ a ∈ ws1, b.src ≠ a.dst) :
    PortLinear (ws1 ++ ws2) ∧ NonSockBipartite (ws1 ++ ws2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb heq
    rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
    · exact hPL1.1 a ha1 b hb1 heq
    · exact False.elim (hsrc a ha1 b hb2 heq)
    · exact False.elim (hsrc b hb1 a ha2 heq.symm)
    · exact hPL2.1 a ha2 b hb2 heq
  · intro a ha b hb heq
    rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
    · exact hPL1.2 a ha1 b hb1 heq
    · exact False.elim (hdst a ha1 b hb2 heq)
    · exact False.elim (hdst b hb1 a ha2 heq.symm)
    · exact hPL2.2 a ha2 b hb2 heq
  · intro a ha b hb hnsA
    rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
    · exact hNSB1 a ha1 b hb1 hnsA
    · exact hs1d2 a ha1 hnsA b hb2
    · exact hs2d1 a ha2 hnsA b hb1
    · exact hNSB2 a ha2 b hb2 hnsA

private theorem untouched_wire_in_bw {net : OpNet} (hW : OpNetFreshWF net) (uid vid : Nat) {e : OpWire}
    (he : e ∈ net.wires)
    (hs : e.src ≠ .node uid .p0 ∧ e.src ≠ .node uid .p1 ∧ e.src ≠ .node uid .p2 ∧
          e.src ≠ .node vid .p0 ∧ e.src ≠ .node vid .p1 ∧ e.src ≠ .node vid .p2)
    (hd : e.dst ≠ .node uid .p0 ∧ e.dst ≠ .node uid .p1 ∧ e.dst ≠ .node uid .p2 ∧
          e.dst ≠ .node vid .p0 ∧ e.dst ≠ .node vid .p1 ∧ e.dst ≠ .node vid .p2) :
    e ∈ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires) ∧
    (∀ k : Nat, k < 4 → e.src ≠ .sock k ∧ e.dst ≠ .sock k) := by
  refine ⟨baseWires_mem_of_untouched uid vid he (fun h => hs.1 h.1)
    ⟨hs.2.1, hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
    ⟨hd.2.1, hd.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2⟩,
    fun k _ => hW.noSock e he k⟩

private theorem freshNodes2_wf {net : OpNet} (hW : OpNetFreshWF net) (uid vid : Nat)
    (n0 n1 : OpNode) (h0 : n0.id = net.nextId) (h1 : n1.id = net.nextId + 1) :
    let ns := n0 :: n1 :: removeOpNodes uid vid net.nodes
    (∀ nd ∈ ns, nd.id < net.nextId + 2) ∧
    (∀ a ∈ ns, ∀ b ∈ ns, a.id = b.id → a = b) := by
  have hbnLt : ∀ nd ∈ removeOpNodes uid vid net.nodes, nd.id < net.nextId :=
    fun nd h => hW.idLt nd (List.mem_filter.mp h).1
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

/-- **STRUCTURAL STEP 1 (`step_beta_clean`)**: Non-loop `beta` (`u:lam`, `v:app`, 4 external wires). -/
private theorem step_beta_clean {net : OpNet} (hC : CleanOpState net)
    (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huid : u.id = uid) (hvid : v.id = vid)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app)
    (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0)
    {du1 su2 sv1 dv2 : PortEndpoint} {wu1 wu2 wv1 wv2 : PosHomeo}
    (heu1 : ⟨.node uid .p1, du1, wu1⟩ ∈ net.wires)
    (heu2 : ⟨su2, .node uid .p2, wu2⟩ ∈ net.wires)
    (hev1 : ⟨sv1, .node vid .p1, wv1⟩ ∈ net.wires)
    (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires)
    (hdu1 : du1 ≠ .node uid .p1 ∧ du1 ≠ .node uid .p2 ∧ du1 ≠ .node vid .p1 ∧ du1 ≠ .node vid .p2)
    (hsu2 : su2 ≠ .node uid .p1 ∧ su2 ≠ .node uid .p2 ∧ su2 ≠ .node vid .p1 ∧ su2 ≠ .node vid .p2)
    (hsv1 : sv1 ≠ .node uid .p1 ∧ sv1 ≠ .node uid .p2 ∧ sv1 ≠ .node vid .p1 ∧ sv1 ≠ .node vid .p2)
    (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid
    let B := nativeBetaBridge em.weight
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧
    net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧
    res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId ∧
    (∀ nd, nd ∈ res.1.nodes ↔ nd ∈ net.nodes ∧ nd.id ≠ uid ∧ nd.id ≠ vid) ∧
    ⟨sv1, du1, PosHomeo.comp wv1 (PosHomeo.comp B.inv wu1)⟩ ∈ res.1.wires ∧
    ⟨su2, dv2, PosHomeo.comp (PosHomeo.comp wu2 B) wv2⟩ ∈ res.1.wires ∧
    (∀ e ∈ net.wires,
      e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 →
      e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 →
      e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 →
      e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by
    have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu
  have hfv : findOpNode net.nodes vid = some v := by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv
  have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := by
    rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem
  let B := nativeBetaBridge em.weight
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let ws0 : List OpWire := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: bw
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨removeOpNodes uid vid net.nodes, contractSockets4Op ws0, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  have hbwPL : PortLinear bw := baseWires_portLinear hC.wf hC.pl uid vid hne
  have hbwNSB : NonSockBipartite bw := nonSockBip_of_bip (baseWires_bip hC uid vid hne)
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := by unfold detachAux4; simp
  have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := by unfold detachAux4; simp
  have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := by unfold detachAux4; simp [hne.symm]
  have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := by unfold detachAux4; simp [hne.symm]
  have hnoS2 : ∀ e ∈ bw, e.src ≠ .sock 2 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip e he _ hev1 h)
  have hnoD0 : ∀ e ∈ bw, e.dst ≠ .sock 0 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip _ heu1 e he h.symm)
  have hnoS1 : ∀ e ∈ bw, e.src ≠ .sock 1 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heu2 h)
  have hnoD3 : ∀ e ∈ bw, e.dst ≠ .sock 3 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm)
  have hws0_PL : PortLinear ws0 := by
    refine portLinear_cons (portLinear_cons hbwPL hnoS1 hnoD3) ?_ ?_
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoS2 x hx'
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoD0 x hx'
  have hws0_NSB : NonSockBipartite ws0 :=
    nonSockBip_cons (nonSockBip_cons hbwNSB (fun h => False.elim (h 1 rfl)) (fun h => False.elim (h 1 rfl))
      (fun _ _ hnsX => hnsX 3))
      (fun h => False.elim (h 2 rfl)) (fun h => False.elim (h 2 rfl))
      (fun _ _ hnsX => hnsX 0)
  have hbw_u1 : ⟨.sock 0, du1, wu1⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heu1 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet0, detachAux4_plain uid vid du1 hdu1.1 hdu1.2.1 hdu1.2.2.1 hdu1.2.2.2] at h
  have hbw_u2 : ⟨su2, .sock 1, wu2⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heu2 (by intro ⟨_, h2⟩; cases h2)
    rwa [hdet1, detachAux4_plain uid vid su2 hsu2.1 hsu2.2.1 hsu2.2.2.1 hsu2.2.2.2] at h
  have hbw_v1 : ⟨sv1, .sock 2, wv1⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨_, h2⟩; cases h2)
    rwa [hdet2, detachAux4_plain uid vid sv1 hsv1.1 hsv1.2.1 hsv1.2.2.1 hsv1.2.2.2] at h
  have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h
  have hns_du1 : ∀ k, du1 ≠ .sock k := fun k => (hC.wf.noSock _ heu1 k).2
  have hns_su2 : ∀ k, su2 ≠ .sock k := fun k => (hC.wf.noSock _ heu2 k).1
  have hns_sv1 : ∀ k, sv1 ≠ .sock k := fun k => (hC.wf.noSock _ hev1 k).1
  have hns_dv2 : ∀ k, dv2 ≠ .sock k := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hws0_PL hws0_NSB
    (a0 := ⟨.sock 2, .sock 0, B.inv⟩) (b0 := ⟨.sock 0, du1, wu1⟩)
    (a1 := ⟨su2, .sock 1, wu2⟩) (b1 := ⟨.sock 1, .sock 3, B⟩)
    (a2 := ⟨sv1, .sock 2, wv1⟩) (b2 := ⟨.sock 2, du1, PosHomeo.comp B.inv wu1⟩)
    (a3 := ⟨su2, .sock 3, PosHomeo.comp wu2 B⟩) (b3 := ⟨.sock 3, dv2, wv2⟩)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_u1))
    rfl (fun h => by cases h) rfl (hns_du1 0)
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_u2), hns_su2 0, (fun h => by cases h)⟩),
                   (hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, hns_su2 1, rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_v1), hns_sv1 0, (fun h => by cases h)⟩), hns_sv1 1, (fun h => by cases h)⟩),
                         (hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inl rfl), (fun h => by cases h), hns_du1 1⟩),
                         rfl, hns_sv1 2, rfl, hns_du1 2⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inl rfl), hns_su2 2, (fun h => by cases h)⟩),
                               (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_v2), (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, hns_su2 3, rfl, hns_dv2 3⟩)
  have hnoSock' : ∀ e ∈ contractSockets4Op ws0, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock ws0 (fun e he k hk => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
        · exact baseWires_noSock_ge4 hC.wf uid vid e h2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op ws0,
      (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId) :=
    contractSockets4Op_wireLt ws0 net.nextId (fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        · exact baseWires_lt hC.wf uid vid h2)
  generalize hwsOut : contractSockets4Op ws0 = wsOut at hC4 hnoSock' hwireLt' hStep
  rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl,
          ⟨⟨fun nd h => hC.wf.idLt nd (List.mem_filter.mp h).1,
            fun a ha b hb => hC.wf.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
            hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩,
          rfl,
          fun nd => by simp only [removeOpNodes, List.mem_filter, Bool.and_eq_true, bne_iff_ne],
          hC4.2.2.2.2.1 (hns_sv1 3) (hns_du1 3),
          hC4.2.2.2.1,
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            have hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            exact hC4.2.2.1 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu.1)) hu.2⟩

/-- **STRUCTURAL STEP 2 (`step_loopBeta_clean`)**: Loop `beta` (`u:lam` with self-loop `u.p1 → u.p2`, `v:app`). -/
private theorem step_loopBeta_clean {net : OpNet} (hC : CleanOpState net)
    (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huid : u.id = uid) (hvid : v.id = vid)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .app)
    (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0)
    {sv1 dv2 : PortEndpoint} {wL wv1 wv2 : PosHomeo}
    (heL : ⟨.node uid .p1, .node uid .p2, wL⟩ ∈ net.wires)
    (hev1 : ⟨sv1, .node vid .p1, wv1⟩ ∈ net.wires)
    (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires)
    (hsv1 : sv1 ≠ .node uid .p1 ∧ sv1 ≠ .node uid .p2 ∧ sv1 ≠ .node vid .p1 ∧ sv1 ≠ .node vid .p2)
    (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧
    net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧
    res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId ∧
    (∀ nd, nd ∈ res.1.nodes ↔ nd ∈ net.nodes ∧ nd.id ≠ uid ∧ nd.id ≠ vid) ∧
    (∃ wOut : PosHomeo, ⟨sv1, dv2, wOut⟩ ∈ res.1.wires) ∧
    (∀ e ∈ net.wires,
      e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 →
      e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 →
      e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 →
      e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by
    have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu
  have hfv : findOpNode net.nodes vid = some v := by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv
  have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := by
    rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem
  let B := nativeBetaBridge em.weight
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let ws0 : List OpWire := ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: bw
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨removeOpNodes uid vid net.nodes, contractSockets4Op ws0, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  have hbwPL : PortLinear bw := baseWires_portLinear hC.wf hC.pl uid vid hne
  have hbwNSB : NonSockBipartite bw := nonSockBip_of_bip (baseWires_bip hC uid vid hne)
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := by unfold detachAux4; simp
  have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := by unfold detachAux4; simp
  have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := by unfold detachAux4; simp [hne.symm]
  have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := by unfold detachAux4; simp [hne.symm]
  have hnoS2 : ∀ e ∈ bw, e.src ≠ .sock 2 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip e he _ hev1 h)
  have hnoD0 : ∀ e ∈ bw, e.dst ≠ .sock 0 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip _ heL e he h.symm)
  have hnoS1 : ∀ e ∈ bw, e.src ≠ .sock 1 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heL h)
  have hnoD3 : ∀ e ∈ bw, e.dst ≠ .sock 3 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm)
  have hws0_PL : PortLinear ws0 := by
    refine portLinear_cons (portLinear_cons hbwPL hnoS1 hnoD3) ?_ ?_
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoS2 x hx'
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoD0 x hx'
  have hws0_NSB : NonSockBipartite ws0 :=
    nonSockBip_cons (nonSockBip_cons hbwNSB (fun h => False.elim (h 1 rfl)) (fun h => False.elim (h 1 rfl))
      (fun _ _ hnsX => hnsX 3))
      (fun h => False.elim (h 2 rfl)) (fun h => False.elim (h 2 rfl))
      (fun _ _ hnsX => hnsX 0)
  have hbw_L : ⟨.sock 0, .sock 1, wL⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heL (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet0, hdet1] at h
  have hbw_v1 : ⟨sv1, .sock 2, wv1⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨_, h2⟩; cases h2)
    rwa [hdet2, detachAux4_plain uid vid sv1 hsv1.1 hsv1.2.1 hsv1.2.2.1 hsv1.2.2.2] at h
  have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h
  have hns_sv1 : ∀ k, sv1 ≠ .sock k := fun k => (hC.wf.noSock _ hev1 k).1
  have hns_dv2 : ∀ k, dv2 ≠ .sock k := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hws0_PL hws0_NSB
    (a0 := ⟨.sock 2, .sock 0, B.inv⟩) (b0 := ⟨.sock 0, .sock 1, wL⟩)
    (a1 := ⟨.sock 2, .sock 1, PosHomeo.comp B.inv wL⟩) (b1 := ⟨.sock 1, .sock 3, B⟩)
    (a2 := ⟨sv1, .sock 2, wv1⟩) (b2 := ⟨.sock 2, .sock 3, PosHomeo.comp (PosHomeo.comp B.inv wL) B⟩)
    (a3 := ⟨sv1, .sock 3, PosHomeo.comp wv1 (PosHomeo.comp (PosHomeo.comp B.inv wL) B)⟩) (b3 := ⟨.sock 3, dv2, wv2⟩)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_L))
    rfl (fun h => by cases h) rfl (fun h => by cases h)
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inl rfl), (hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, (fun h => by cases h), rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_v1), hns_sv1 0, (fun h => by cases h)⟩), hns_sv1 1, (fun h => by cases h)⟩),
                         (hm2 _).mpr (Or.inl rfl), rfl, hns_sv1 2, rfl, (fun h => by cases h)⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inl rfl),
                               (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_v2), (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, hns_sv1 3, rfl, hns_dv2 3⟩)
  have hnoSock' : ∀ e ∈ contractSockets4Op ws0, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock ws0 (fun e he k hk => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
        · exact baseWires_noSock_ge4 hC.wf uid vid e h2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op ws0,
      (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId) :=
    contractSockets4Op_wireLt ws0 net.nextId (fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        · exact baseWires_lt hC.wf uid vid h2)
  generalize hwsOut : contractSockets4Op ws0 = wsOut at hC4 hnoSock' hwireLt' hStep
  rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl,
          ⟨⟨fun nd h => hC.wf.idLt nd (List.mem_filter.mp h).1,
            fun a ha b hb => hC.wf.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
            hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩,
          rfl,
          fun nd => by simp only [removeOpNodes, List.mem_filter, Bool.and_eq_true, bne_iff_ne],
          ⟨_, hC4.2.2.2.1⟩,
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            have hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            exact hC4.2.2.1 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu.1)) hu.2⟩

/-- **STRUCTURAL STEP 3 (`step_dupAnn_clean`)**: Annihilation `dup_ann` (`u:dupPos`, `v:dupNeg`, `w(u.fanPt)=v.fanPt`). -/
private theorem step_dupAnn_clean {net : OpNet} (hC : CleanOpState net)
    (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huid : u.id = uid) (hvid : v.id = vid)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0)
    (hann : em.weight.fwd u.fanPt = v.fanPt)
    {su1 su2 dv1 dv2 : PortEndpoint} {wu1 wu2 wv1 wv2 : PosHomeo}
    (heu1 : ⟨su1, .node uid .p1, wu1⟩ ∈ net.wires)
    (heu2 : ⟨su2, .node uid .p2, wu2⟩ ∈ net.wires)
    (hev1 : ⟨.node vid .p1, dv1, wv1⟩ ∈ net.wires)
    (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires)
    (hsu1 : su1 ≠ .node uid .p1 ∧ su1 ≠ .node uid .p2 ∧ su1 ≠ .node vid .p1 ∧ su1 ≠ .node vid .p2)
    (hsu2 : su2 ≠ .node uid .p1 ∧ su2 ≠ .node uid .p2 ∧ su2 ≠ .node vid .p1 ∧ su2 ≠ .node vid .p2)
    (hdv1 : dv1 ≠ .node uid .p1 ∧ dv1 ≠ .node uid .p2 ∧ dv1 ≠ .node vid .p1 ∧ dv1 ≠ .node vid .p2)
    (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧
    net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧
    res.2 = some .ann ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId ∧
    (∀ nd, nd ∈ res.1.nodes ↔ nd ∈ net.nodes ∧ nd.id ≠ uid ∧ nd.id ≠ vid) ∧
    ⟨su1, dv1, PosHomeo.comp (PosHomeo.comp wu1 em.weight) wv1⟩ ∈ res.1.wires ∧
    ⟨su2, dv2, PosHomeo.comp (PosHomeo.comp wu2 em.weight) wv2⟩ ∈ res.1.wires ∧
    (∀ e ∈ net.wires,
      e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 →
      e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 →
      e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 →
      e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by
    have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu
  have hfv : findOpNode net.nodes vid = some v := by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv
  have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := by
    rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let ws0 : List OpWire := ⟨.sock 0, .sock 2, em.weight⟩ :: ⟨.sock 1, .sock 3, em.weight⟩ :: bw
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨removeOpNodes uid vid net.nodes, contractSockets4Op ws0, net.nextId, net.nextOrigin, net.eventClock + 1⟩, some .ann) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; rw [if_pos hann]
  have hbwPL : PortLinear bw := baseWires_portLinear hC.wf hC.pl uid vid hne
  have hbwNSB : NonSockBipartite bw := nonSockBip_of_bip (baseWires_bip hC uid vid hne)
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := by unfold detachAux4; simp
  have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := by unfold detachAux4; simp
  have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := by unfold detachAux4; simp [hne.symm]
  have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := by unfold detachAux4; simp [hne.symm]
  have hnoS0 : ∀ e ∈ bw, e.src ≠ .sock 0 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip e he _ heu1 h)
  have hnoS1 : ∀ e ∈ bw, e.src ≠ .sock 1 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heu2 h)
  have hnoD2 : ∀ e ∈ bw, e.dst ≠ .sock 2 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip _ hev1 e he h.symm)
  have hnoD3 : ∀ e ∈ bw, e.dst ≠ .sock 3 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm)
  have hws0_PL : PortLinear ws0 := by
    refine portLinear_cons (portLinear_cons hbwPL hnoS1 hnoD3) ?_ ?_
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoS0 x hx'
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoD2 x hx'
  have hws0_NSB : NonSockBipartite ws0 :=
    nonSockBip_cons (nonSockBip_cons hbwNSB (fun h => False.elim (h 1 rfl)) (fun h => False.elim (h 1 rfl))
      (fun _ _ hnsX => hnsX 3))
      (fun h => False.elim (h 0 rfl)) (fun h => False.elim (h 0 rfl))
      (fun _ _ hnsX => hnsX 2)
  have hbw_u1 : ⟨su1, .sock 0, wu1⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heu1 (by intro ⟨_, h2⟩; cases h2)
    rwa [hdet0, detachAux4_plain uid vid su1 hsu1.1 hsu1.2.1 hsu1.2.2.1 hsu1.2.2.2] at h
  have hbw_u2 : ⟨su2, .sock 1, wu2⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heu2 (by intro ⟨_, h2⟩; cases h2)
    rwa [hdet1, detachAux4_plain uid vid su2 hsu2.1 hsu2.2.1 hsu2.2.2.1 hsu2.2.2.2] at h
  have hbw_v1 : ⟨.sock 2, dv1, wv1⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet2, detachAux4_plain uid vid dv1 hdv1.1 hdv1.2.1 hdv1.2.2.1 hdv1.2.2.2] at h
  have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h
  have hns_su1 : ∀ k, su1 ≠ .sock k := fun k => (hC.wf.noSock _ heu1 k).1
  have hns_su2 : ∀ k, su2 ≠ .sock k := fun k => (hC.wf.noSock _ heu2 k).1
  have hns_dv1 : ∀ k, dv1 ≠ .sock k := fun k => (hC.wf.noSock _ hev1 k).2
  have hns_dv2 : ∀ k, dv2 ≠ .sock k := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hws0_PL hws0_NSB
    (a0 := ⟨su1, .sock 0, wu1⟩) (b0 := ⟨.sock 0, .sock 2, em.weight⟩)
    (a1 := ⟨su2, .sock 1, wu2⟩) (b1 := ⟨.sock 1, .sock 3, em.weight⟩)
    (a2 := ⟨su1, .sock 2, PosHomeo.comp wu1 em.weight⟩) (b2 := ⟨.sock 2, dv1, wv1⟩)
    (a3 := ⟨su2, .sock 3, PosHomeo.comp wu2 em.weight⟩) (b3 := ⟨.sock 3, dv2, wv2⟩)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_u1)) (List.mem_cons_self ..)
    rfl (hns_su1 0) rfl (fun h => by cases h)
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_u2), hns_su2 0, (fun h => by cases h)⟩),
                   (hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, hns_su2 1, rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inl rfl), hns_su1 1, (fun h => by cases h)⟩),
                         (hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_v1), (fun h => by cases h), hns_dv1 0⟩), (fun h => by cases h), hns_dv1 1⟩),
                         rfl, hns_su1 2, rfl, hns_dv1 2⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inl rfl), hns_su2 2, (fun h => by cases h)⟩),
                               (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_v2), (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, hns_su2 3, rfl, hns_dv2 3⟩)
  have hnoSock' : ∀ e ∈ contractSockets4Op ws0, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock ws0 (fun e he k hk => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h; omega), (fun h => by cases h; omega)⟩
        · exact baseWires_noSock_ge4 hC.wf uid vid e h2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op ws0,
      (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId) :=
    contractSockets4Op_wireLt ws0 net.nextId (fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
        · exact baseWires_lt hC.wf uid vid h2)
  generalize hwsOut : contractSockets4Op ws0 = wsOut at hC4 hnoSock' hwireLt' hStep
  rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl,
          ⟨⟨fun nd h => hC.wf.idLt nd (List.mem_filter.mp h).1,
            fun a ha b hb => hC.wf.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
            hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩,
          rfl,
          fun nd => by simp only [removeOpNodes, List.mem_filter, Bool.and_eq_true, bne_iff_ne],
          hC4.2.2.2.2.1 (hns_su1 3) (hns_dv1 3),
          hC4.2.2.2.1,
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            have hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            exact hC4.2.2.1 e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu.1)) hu.2⟩

/-- **STRUCTURAL STEP 4 (`step_dupLam_clean`)**: Non-loop `dup_lam` (`u:lam`, `v:dupNeg`, 4 external wires). -/
private theorem step_dupLam_clean {net : OpNet} (hC : CleanOpState net)
    (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huid : u.id = uid) (hvid : v.id = vid)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .dupNeg)
    (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0)
    {du1 su2 dv1 dv2 : PortEndpoint} {wu1 wu2 wv1 wv2 : PosHomeo}
    (heu1 : ⟨.node uid .p1, du1, wu1⟩ ∈ net.wires)
    (heu2 : ⟨su2, .node uid .p2, wu2⟩ ∈ net.wires)
    (hev1 : ⟨.node vid .p1, dv1, wv1⟩ ∈ net.wires)
    (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires)
    (hdu1 : du1 ≠ .node uid .p1 ∧ du1 ≠ .node uid .p2 ∧ du1 ≠ .node vid .p1 ∧ du1 ≠ .node vid .p2)
    (hsu2 : su2 ≠ .node uid .p1 ∧ su2 ≠ .node uid .p2 ∧ su2 ≠ .node vid .p1 ∧ su2 ≠ .node vid .p2)
    (hdv1 : dv1 ≠ .node uid .p1 ∧ dv1 ≠ .node uid .p2 ∧ dv1 ≠ .node vid .p1 ∧ dv1 ≠ .node vid .p2)
    (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid
    let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
    let wNew := dupLamFan v.fanWire em.weight; let tNew := FanStep.dupLam em.weight :: v.tower
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧
    net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧
    res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId + 4 ∧
    (⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ : OpNode) ∈ res.1.nodes ∧
    (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd ∈ res.1.nodes) ∧
    ⟨.node l0 .p0, dv1, PosHomeo.comp em.weight wv1⟩ ∈ res.1.wires ∧
    ⟨.node l1 .p0, dv2, PosHomeo.comp em.weight wv2⟩ ∈ res.1.wires ∧
    ⟨.node fP .p0, du1, PosHomeo.comp PosHomeo.id wu1⟩ ∈ res.1.wires ∧
    ⟨su2, .node fN .p0, PosHomeo.comp wu2 PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ ∈ res.1.wires ∧
    (∀ e ∈ net.wires,
      e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 →
      e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 →
      e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 →
      e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by
    have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu
  have hfv : findOpNode net.nodes vid = some v := by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv
  have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := by
    rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem
  let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
  let wNew := dupLamFan v.fanWire em.weight; let tNew := FanStep.dupLam em.weight :: v.tower
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let wsNew : List OpWire :=
    [⟨.node l0 .p0, .sock 2, em.weight⟩, ⟨.node l1 .p0, .sock 3, em.weight⟩,
     ⟨.node fP .p0, .sock 0, PosHomeo.id⟩, ⟨.sock 1, .node fN .p0, PosHomeo.id⟩,
     ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩, ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩,
     ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩, ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩]
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
        ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ ::
        ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ :: removeOpNodes uid vid net.nodes,
        contractSockets4Op (wsNew ++ bw), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; rfl
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := by unfold detachAux4; simp
  have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := by unfold detachAux4; simp
  have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := by unfold detachAux4; simp [hne.symm]
  have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := by unfold detachAux4; simp [hne.symm]
  have hnoD0 : ∀ e ∈ bw, e.dst ≠ .sock 0 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip _ heu1 e he h.symm)
  have hnoS1 : ∀ e ∈ bw, e.src ≠ .sock 1 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heu2 h)
  have hnoD2 : ∀ e ∈ bw, e.dst ≠ .sock 2 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip _ hev1 e he h.symm)
  have hnoD3 : ∀ e ∈ bw, e.dst ≠ .sock 3 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm)
  have hwsNew_PL : PortLinear wsNew := (dupLam_wsNew_pl_nsb net.nextId em.weight).1
  have hwsNew_NSB : NonSockBipartite wsNew := (dupLam_wsNew_pl_nsb net.nextId em.weight).2
  have hbwN := fun (nid : Nat) (hge : net.nextId ≤ nid) (sl : PortSlot) => baseWires_no_node_ge hC.wf uid vid nid hge sl
  have hbwPL : PortLinear bw := baseWires_portLinear hC.wf hC.pl uid vid hne
  have hbwNSB : NonSockBipartite bw := nonSockBip_of_bip (baseWires_bip hC uid vid hne)
  have hApp := append_pl_nsb hwsNew_PL hbwPL hwsNew_NSB hbwNSB
    (fun a ha b hb => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p0 b hb).1.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p0 b hb).1.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p0 b hb).1.symm
      · exact (hnoS1 b hb).symm
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p1 b hb).1.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p1 b hb).1.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p1 b hb).1.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p2 b hb).1.symm)
    (fun a ha b hb => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hnoD2 b hb).symm
      · exact (hnoD3 b hb).symm
      · exact (hnoD0 b hb).symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p2 b hb).2.symm
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p2 b hb).2.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p2 b hb).2.symm)
    (fun a ha hnsA b hb => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact False.elim (hnsA 1 rfl)
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p2 b hb).2.symm)
    (fun b hb hnsB a ha => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnsB 2
      · exact hnsB 3
      · exact hnsB 0
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p0 b hb).1
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p1 b hb).1
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p2 b hb).1
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p2 b hb).1
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p2 b hb).1)
  have hbw_u1 : ⟨.sock 0, du1, wu1⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heu1 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet0, detachAux4_plain uid vid du1 hdu1.1 hdu1.2.1 hdu1.2.2.1 hdu1.2.2.2] at h
  have hbw_u2 : ⟨su2, .sock 1, wu2⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heu2 (by intro ⟨_, h2⟩; cases h2)
    rwa [hdet1, detachAux4_plain uid vid su2 hsu2.1 hsu2.2.1 hsu2.2.2.1 hsu2.2.2.2] at h
  have hbw_v1 : ⟨.sock 2, dv1, wv1⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet2, detachAux4_plain uid vid dv1 hdv1.1 hdv1.2.1 hdv1.2.2.1 hdv1.2.2.2] at h
  have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h
  have hns_du1 : ∀ k, du1 ≠ .sock k := fun k => (hC.wf.noSock _ heu1 k).2
  have hns_su2 : ∀ k, su2 ≠ .sock k := fun k => (hC.wf.noSock _ heu2 k).1
  have hns_dv1 : ∀ k, dv1 ≠ .sock k := fun k => (hC.wf.noSock _ hev1 k).2
  have hns_dv2 : ∀ k, dv2 ≠ .sock k := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hApp.1 hApp.2
    (a0 := ⟨.node fP .p0, .sock 0, PosHomeo.id⟩) (b0 := ⟨.sock 0, du1, wu1⟩)
    (a1 := ⟨su2, .sock 1, wu2⟩) (b1 := ⟨.sock 1, .node fN .p0, PosHomeo.id⟩)
    (a2 := ⟨.node l0 .p0, .sock 2, em.weight⟩) (b2 := ⟨.sock 2, dv1, wv1⟩)
    (a3 := ⟨.node l1 .p0, .sock 3, em.weight⟩) (b3 := ⟨.sock 3, dv2, wv2⟩)
    (List.mem_append_left _ (mem8_2 ..)) (List.mem_append_right _ hbw_u1)
    rfl (fun h => by cases h) rfl (hns_du1 0)
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_u2, hns_su2 0, (fun h => by cases h)⟩),
                   (hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_3 ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, hns_su2 1, rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_0 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩),
                         (hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v1, (fun h => by cases h), hns_dv1 0⟩), (fun h => by cases h), hns_dv1 1⟩),
                         rfl, (fun h => by cases h), rfl, hns_dv1 2⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_1 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩),
                               (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v2, (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, (fun h => by cases h), rfl, hns_dv2 3⟩)
  have hnoSock' : ∀ e ∈ contractSockets4Op (wsNew ++ bw), ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock (wsNew ++ bw) (fun e he k hk => by
      rcases List.mem_append.mp he with he1 | he2
      · simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨(fun h => by cases h; try omega), (fun h => by cases h; try omega)⟩
      · exact baseWires_noSock_ge4 hC.wf uid vid e he2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op (wsNew ++ bw),
      (∀ id sl, e.src = .node id sl → id < net.nextId + 4) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId + 4) :=
    contractSockets4Op_wireLt (wsNew ++ bw) (net.nextId + 4) (fun e he => by
      rcases List.mem_append.mp he with he1 | he2
      · simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨(fun _ _ h => by cases h <;> (try dsimp only [l0, l1, fP, fN]; omega)),
                 (fun _ _ h => by cases h <;> (try dsimp only [l0, l1, fP, fN]; omega))⟩
      · have hlt := baseWires_lt hC.wf uid vid he2
        exact ⟨fun id sl h => Nat.lt_of_lt_of_le (hlt.1 id sl h) (Nat.le_add_right _ _),
               fun id sl h => Nat.lt_of_lt_of_le (hlt.2 id sl h) (Nat.le_add_right _ _)⟩)
  have hnf := freshNodes4_wf hC.wf uid vid
    ⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩
    ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩
    rfl rfl rfl rfl
  generalize hwsOut : contractSockets4Op (wsNew ++ bw) = wsOut at hC4 hnoSock' hwireLt' hStep
  rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl,
          ⟨⟨hnf.1, hnf.2, hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩, rfl,
          List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
          fun nd hnd h1 h2 => by simp [removeOpNodes, hnd, h1, h2],
          hC4.2.2.2.2.1 (fun h => by cases h) (hns_dv1 3),
          hC4.2.2.2.1,
          hC4.2.2.2.2.2.2 (fun h => by cases h) (hns_du1 1) (fun h => by cases h) (hns_du1 2) (fun h => by cases h) (hns_du1 3),
          hC4.2.2.2.2.2.1 (hns_su2 2) (fun h => by cases h) (hns_su2 3) (fun h => by cases h),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_4 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_5 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_6 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_7 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            have hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            exact hC4.2.2.1 e (List.mem_append_right _ hu.1) hu.2⟩

/-- **STRUCTURAL STEP 5 (`step_dupLoopLam_clean`)**: Loop-splitting `dup_lam` (`u:lam` with `u.p1 → u.p2`, `v:dupNeg`). -/
private theorem step_dupLoopLam_clean {net : OpNet} (hC : CleanOpState net)
    (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huid : u.id = uid) (hvid : v.id = vid)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .dupNeg)
    (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0)
    {dv1 dv2 : PortEndpoint} {wL wv1 wv2 : PosHomeo}
    (heL : ⟨.node uid .p1, .node uid .p2, wL⟩ ∈ net.wires)
    (hev1 : ⟨.node vid .p1, dv1, wv1⟩ ∈ net.wires)
    (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires)
    (hdv1 : dv1 ≠ .node uid .p1 ∧ dv1 ≠ .node uid .p2 ∧ dv1 ≠ .node vid .p1 ∧ dv1 ≠ .node vid .p2)
    (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid
    let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
    let wNew := dupLamFan v.fanWire em.weight; let tNew := FanStep.dupLam em.weight :: v.tower
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧
    net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧
    res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId + 4 ∧
    (⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ : OpNode) ∈ res.1.nodes ∧
    (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd ∈ res.1.nodes) ∧
    ⟨.node l0 .p0, dv1, PosHomeo.comp em.weight wv1⟩ ∈ res.1.wires ∧
    ⟨.node l1 .p0, dv2, PosHomeo.comp em.weight wv2⟩ ∈ res.1.wires ∧
    ⟨.node fP .p0, .node fN .p0, PosHomeo.comp (PosHomeo.comp PosHomeo.id wL) PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ ∈ res.1.wires ∧
    (∀ e ∈ net.wires,
      e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 →
      e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 →
      e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 →
      e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by
    have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu
  have hfv : findOpNode net.nodes vid = some v := by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv
  have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := by
    rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem
  let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
  let wNew := dupLamFan v.fanWire em.weight; let tNew := FanStep.dupLam em.weight :: v.tower
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let wsNew : List OpWire :=
    [⟨.node l0 .p0, .sock 2, em.weight⟩, ⟨.node l1 .p0, .sock 3, em.weight⟩,
     ⟨.node fP .p0, .sock 0, PosHomeo.id⟩, ⟨.sock 1, .node fN .p0, PosHomeo.id⟩,
     ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩, ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩,
     ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩, ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩]
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
        ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
        ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ ::
        ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩ :: removeOpNodes uid vid net.nodes,
        contractSockets4Op (wsNew ++ bw), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; rfl
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := by unfold detachAux4; simp
  have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := by unfold detachAux4; simp
  have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := by unfold detachAux4; simp [hne.symm]
  have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := by unfold detachAux4; simp [hne.symm]
  have hnoD0 : ∀ e ∈ bw, e.dst ≠ .sock 0 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip _ heL e he h.symm)
  have hnoS1 : ∀ e ∈ bw, e.src ≠ .sock 1 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heL h)
  have hnoD2 : ∀ e ∈ bw, e.dst ≠ .sock 2 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip _ hev1 e he h.symm)
  have hnoD3 : ∀ e ∈ bw, e.dst ≠ .sock 3 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm)
  have hwsNew_PL : PortLinear wsNew := (dupLam_wsNew_pl_nsb net.nextId em.weight).1
  have hwsNew_NSB : NonSockBipartite wsNew := (dupLam_wsNew_pl_nsb net.nextId em.weight).2
  have hbwN := fun (nid : Nat) (hge : net.nextId ≤ nid) (sl : PortSlot) => baseWires_no_node_ge hC.wf uid vid nid hge sl
  have hbwPL : PortLinear bw := baseWires_portLinear hC.wf hC.pl uid vid hne
  have hbwNSB : NonSockBipartite bw := nonSockBip_of_bip (baseWires_bip hC uid vid hne)
  have hApp := append_pl_nsb hwsNew_PL hbwPL hwsNew_NSB hbwNSB
    (fun a ha b hb => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p0 b hb).1.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p0 b hb).1.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p0 b hb).1.symm
      · exact (hnoS1 b hb).symm
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p1 b hb).1.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p1 b hb).1.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p1 b hb).1.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p2 b hb).1.symm)
    (fun a ha b hb => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hnoD2 b hb).symm
      · exact (hnoD3 b hb).symm
      · exact (hnoD0 b hb).symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p2 b hb).2.symm
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p2 b hb).2.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p2 b hb).2.symm)
    (fun a ha hnsA b hb => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact False.elim (hnsA 1 rfl)
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p2 b hb).2.symm)
    (fun b hb hnsB a ha => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnsB 2
      · exact hnsB 3
      · exact hnsB 0
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p0 b hb).1
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p1 b hb).1
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p2 b hb).1
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p2 b hb).1
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p2 b hb).1)
  have hbw_L : ⟨.sock 0, .sock 1, wL⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heL (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet0, hdet1] at h
  have hbw_v1 : ⟨.sock 2, dv1, wv1⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet2, detachAux4_plain uid vid dv1 hdv1.1 hdv1.2.1 hdv1.2.2.1 hdv1.2.2.2] at h
  have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h
  have hns_dv1 : ∀ k, dv1 ≠ .sock k := fun k => (hC.wf.noSock _ hev1 k).2
  have hns_dv2 : ∀ k, dv2 ≠ .sock k := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hApp.1 hApp.2
    (a0 := ⟨.node fP .p0, .sock 0, PosHomeo.id⟩) (b0 := ⟨.sock 0, .sock 1, wL⟩)
    (a1 := ⟨.node fP .p0, .sock 1, PosHomeo.comp PosHomeo.id wL⟩) (b1 := ⟨.sock 1, .node fN .p0, PosHomeo.id⟩)
    (a2 := ⟨.node l0 .p0, .sock 2, em.weight⟩) (b2 := ⟨.sock 2, dv1, wv1⟩)
    (a3 := ⟨.node l1 .p0, .sock 3, em.weight⟩) (b3 := ⟨.sock 3, dv2, wv2⟩)
    (List.mem_append_left _ (mem8_2 ..)) (List.mem_append_right _ hbw_L)
    rfl (fun h => by cases h) rfl (fun h => by cases h)
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inl rfl),
                   (hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_3 ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, (fun h => by cases h), rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_0 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩),
                         (hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v1, (fun h => by cases h), hns_dv1 0⟩), (fun h => by cases h), hns_dv1 1⟩),
                         rfl, (fun h => by cases h), rfl, hns_dv1 2⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_1 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩),
                               (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v2, (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, (fun h => by cases h), rfl, hns_dv2 3⟩)
  have hnoSock' : ∀ e ∈ contractSockets4Op (wsNew ++ bw), ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock (wsNew ++ bw) (fun e he k hk => by
      rcases List.mem_append.mp he with he1 | he2
      · simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨(fun h => by cases h; try omega), (fun h => by cases h; try omega)⟩
      · exact baseWires_noSock_ge4 hC.wf uid vid e he2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op (wsNew ++ bw),
      (∀ id sl, e.src = .node id sl → id < net.nextId + 4) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId + 4) :=
    contractSockets4Op_wireLt (wsNew ++ bw) (net.nextId + 4) (fun e he => by
      rcases List.mem_append.mp he with he1 | he2
      · simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨(fun _ _ h => by cases h <;> (try dsimp only [l0, l1, fP, fN]; omega)),
                 (fun _ _ h => by cases h <;> (try dsimp only [l0, l1, fP, fN]; omega))⟩
      · have hlt := baseWires_lt hC.wf uid vid he2
        exact ⟨fun id sl h => Nat.lt_of_lt_of_le (hlt.1 id sl h) (Nat.le_add_right _ _),
               fun id sl h => Nat.lt_of_lt_of_le (hlt.2 id sl h) (Nat.le_add_right _ _)⟩)
  have hnf := freshNodes4_wf hC.wf uid vid
    ⟨l0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ⟨l1, .posTag .lam, 0, PosHomeo.id, 0, []⟩
    ⟨fP, .posTag .dupPos, v.origin, wNew, v.baseJ, tNew⟩ ⟨fN, .negTag .dupNeg, v.origin, wNew, v.baseJ, tNew⟩
    rfl rfl rfl rfl
  generalize hwsOut : contractSockets4Op (wsNew ++ bw) = wsOut at hC4 hnoSock' hwireLt' hStep
  rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl,
          ⟨⟨hnf.1, hnf.2, hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩, rfl,
          List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
          fun nd hnd h1 h2 => by simp [removeOpNodes, hnd, h1, h2],
          hC4.2.2.2.2.1 (fun h => by cases h) (hns_dv1 3),
          hC4.2.2.2.1,
          hC4.2.2.2.2.2.1 (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_4 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_5 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_6 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_7 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            have hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            exact hC4.2.2.1 e (List.mem_append_right _ hu.1) hu.2⟩

/-- **STRUCTURAL STEP 6 (`step_dupComm_clean`)**: Commutation `dup_comm` (`u:dupPos`, `v:dupNeg`, `w(u.fanPt)≠v.fanPt`)! -/
private theorem step_dupComm_clean {net : OpNet} (hC : CleanOpState net)
    (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huid : u.id = uid) (hvid : v.id = vid)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .dupNeg)
    (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0)
    (hcomm : em.weight.fwd u.fanPt ≠ v.fanPt)
    {su1 su2 dv1 dv2 : PortEndpoint} {wu1 wu2 wv1 wv2 : PosHomeo}
    (heu1 : ⟨su1, .node uid .p1, wu1⟩ ∈ net.wires)
    (heu2 : ⟨su2, .node uid .p2, wu2⟩ ∈ net.wires)
    (hev1 : ⟨.node vid .p1, dv1, wv1⟩ ∈ net.wires)
    (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires)
    (hsu1 : su1 ≠ .node uid .p1 ∧ su1 ≠ .node uid .p2 ∧ su1 ≠ .node vid .p1 ∧ su1 ≠ .node vid .p2)
    (hsu2 : su2 ≠ .node uid .p1 ∧ su2 ≠ .node uid .p2 ∧ su2 ≠ .node vid .p1 ∧ su2 ≠ .node vid .p2)
    (hdv1 : dv1 ≠ .node uid .p1 ∧ dv1 ≠ .node uid .p2 ∧ dv1 ≠ .node vid .p1 ∧ dv1 ≠ .node vid .p2)
    (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid
    let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
    let wN := PosHomeo.comp v.fanWire em.weight.inv; let wP := PosHomeo.comp u.fanWire em.weight
    let tN := FanStep.dupCommN em.weight :: v.tower; let tP := FanStep.dupCommP em.weight :: u.tower
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧
    net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧
    res.2 = some .comm ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId + 4 ∧
    (⟨cn0, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨cn1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨cp0, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨cp1, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ : OpNode) ∈ res.1.nodes ∧
    (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd ∈ res.1.nodes) ∧
    ⟨su1, .node cn0 .p0, PosHomeo.comp wu1 PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨su2, .node cn1 .p0, PosHomeo.comp wu2 PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node cp0 .p0, dv1, PosHomeo.comp PosHomeo.id wv1⟩ ∈ res.1.wires ∧
    ⟨.node cp1 .p0, dv2, PosHomeo.comp PosHomeo.id wv2⟩ ∈ res.1.wires ∧
    ⟨.node cn0 .p1, .node cp0 .p1, em.weight⟩ ∈ res.1.wires ∧
    ⟨.node cn0 .p2, .node cp1 .p1, em.weight⟩ ∈ res.1.wires ∧
    ⟨.node cn1 .p1, .node cp0 .p2, em.weight⟩ ∈ res.1.wires ∧
    ⟨.node cn1 .p2, .node cp1 .p2, em.weight⟩ ∈ res.1.wires ∧
    (∀ e ∈ net.wires,
      e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 →
      e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 →
      e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 →
      e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by
    have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu
  have hfv : findOpNode net.nodes vid = some v := by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv
  have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := by
    rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem
  let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
  let wN := PosHomeo.comp v.fanWire em.weight.inv; let wP := PosHomeo.comp u.fanWire em.weight
  let tN := FanStep.dupCommN em.weight :: v.tower; let tP := FanStep.dupCommP em.weight :: u.tower
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let wsNew : List OpWire :=
    [⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩, ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩,
     ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩, ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩,
     ⟨.node cn0 .p1, .node cp0 .p1, em.weight⟩, ⟨.node cn0 .p2, .node cp1 .p1, em.weight⟩,
     ⟨.node cn1 .p1, .node cp0 .p2, em.weight⟩, ⟨.node cn1 .p2, .node cp1 .p2, em.weight⟩]
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨⟨cn0, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ::
        ⟨cn1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ::
        ⟨cp0, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ ::
        ⟨cp1, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ :: removeOpNodes uid vid net.nodes,
        contractSockets4Op (wsNew ++ bw), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, some .comm) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; dsimp only; rw [if_neg hcomm]; rfl
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := by unfold detachAux4; simp
  have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := by unfold detachAux4; simp
  have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := by unfold detachAux4; simp [hne.symm]
  have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := by unfold detachAux4; simp [hne.symm]
  have hnoS0 : ∀ e ∈ bw, e.src ≠ .sock 0 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip e he _ heu1 h)
  have hnoS1 : ∀ e ∈ bw, e.src ≠ .sock 1 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heu2 h)
  have hnoD2 : ∀ e ∈ bw, e.dst ≠ .sock 2 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip _ hev1 e he h.symm)
  have hnoD3 : ∀ e ∈ bw, e.dst ≠ .sock 3 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm)
  have hwsNew_PL : PortLinear wsNew := (dupComm_wsNew_pl_nsb net.nextId em.weight).1
  have hwsNew_NSB : NonSockBipartite wsNew := (dupComm_wsNew_pl_nsb net.nextId em.weight).2
  have hbwN := fun (nid : Nat) (hge : net.nextId ≤ nid) (sl : PortSlot) => baseWires_no_node_ge hC.wf uid vid nid hge sl
  have hbwPL : PortLinear bw := baseWires_portLinear hC.wf hC.pl uid vid hne
  have hbwNSB : NonSockBipartite bw := nonSockBip_of_bip (baseWires_bip hC uid vid hne)
  have hApp := append_pl_nsb hwsNew_PL hbwPL hwsNew_NSB hbwNSB
    (fun a ha b hb => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hnoS0 b hb).symm
      · exact (hnoS1 b hb).symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p0 b hb).1.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p0 b hb).1.symm
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p1 b hb).1.symm
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p2 b hb).1.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p1 b hb).1.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p2 b hb).1.symm)
    (fun a ha b hb => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hnoD2 b hb).symm
      · exact (hnoD3 b hb).symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p2 b hb).2.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p2 b hb).2.symm)
    (fun a ha hnsA b hb => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hnsA 0 rfl)
      · exact False.elim (hnsA 1 rfl)
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p2 b hb).2.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p2 b hb).2.symm)
    (fun b hb hnsB a ha => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p0 b hb).1
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p0 b hb).1
      · exact hnsB 2
      · exact hnsB 3
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p1 b hb).1
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p1 b hb).1
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p2 b hb).1
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p2 b hb).1)
  have hbw_u1 : ⟨su1, .sock 0, wu1⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heu1 (by intro ⟨_, h2⟩; cases h2)
    rwa [hdet0, detachAux4_plain uid vid su1 hsu1.1 hsu1.2.1 hsu1.2.2.1 hsu1.2.2.2] at h
  have hbw_u2 : ⟨su2, .sock 1, wu2⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heu2 (by intro ⟨_, h2⟩; cases h2)
    rwa [hdet1, detachAux4_plain uid vid su2 hsu2.1 hsu2.2.1 hsu2.2.2.1 hsu2.2.2.2] at h
  have hbw_v1 : ⟨.sock 2, dv1, wv1⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet2, detachAux4_plain uid vid dv1 hdv1.1 hdv1.2.1 hdv1.2.2.1 hdv1.2.2.2] at h
  have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h
  have hns_su1 : ∀ k, su1 ≠ .sock k := fun k => (hC.wf.noSock _ heu1 k).1
  have hns_su2 : ∀ k, su2 ≠ .sock k := fun k => (hC.wf.noSock _ heu2 k).1
  have hns_dv1 : ∀ k, dv1 ≠ .sock k := fun k => (hC.wf.noSock _ hev1 k).2
  have hns_dv2 : ∀ k, dv2 ≠ .sock k := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hApp.1 hApp.2
    (a0 := ⟨su1, .sock 0, wu1⟩) (b0 := ⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩)
    (a1 := ⟨su2, .sock 1, wu2⟩) (b1 := ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩)
    (a2 := ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩) (b2 := ⟨.sock 2, dv1, wv1⟩)
    (a3 := ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩) (b3 := ⟨.sock 3, dv2, wv2⟩)
    (List.mem_append_right _ hbw_u1) (List.mem_append_left _ (mem8_0 ..))
    rfl (hns_su1 0) rfl (fun h => by cases h)
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_u2, hns_su2 0, (fun h => by cases h)⟩),
                   (hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_1 ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, hns_su2 1, rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_2 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩),
                         (hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v1, (fun h => by cases h), hns_dv1 0⟩), (fun h => by cases h), hns_dv1 1⟩),
                         rfl, (fun h => by cases h), rfl, hns_dv1 2⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_3 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩),
                               (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v2, (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, (fun h => by cases h), rfl, hns_dv2 3⟩)
  have hnoSock' : ∀ e ∈ contractSockets4Op (wsNew ++ bw), ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock (wsNew ++ bw) (fun e he k hk => by
      rcases List.mem_append.mp he with he1 | he2
      · simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨(fun h => by cases h; try omega), (fun h => by cases h; try omega)⟩
      · exact baseWires_noSock_ge4 hC.wf uid vid e he2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op (wsNew ++ bw),
      (∀ id sl, e.src = .node id sl → id < net.nextId + 4) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId + 4) :=
    contractSockets4Op_wireLt (wsNew ++ bw) (net.nextId + 4) (fun e he => by
      rcases List.mem_append.mp he with he1 | he2
      · simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨(fun _ _ h => by cases h <;> (try dsimp only [cn0, cn1, cp0, cp1]; omega)),
                 (fun _ _ h => by cases h <;> (try dsimp only [cn0, cn1, cp0, cp1]; omega))⟩
      · have hlt := baseWires_lt hC.wf uid vid he2
        exact ⟨fun id sl h => Nat.lt_of_lt_of_le (hlt.1 id sl h) (Nat.le_add_right _ _),
               fun id sl h => Nat.lt_of_lt_of_le (hlt.2 id sl h) (Nat.le_add_right _ _)⟩)
  have hnf := freshNodes4_wf hC.wf uid vid
    ⟨cn0, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩ ⟨cn1, .negTag .dupNeg, v.origin, wN, v.baseJ, tN⟩
    ⟨cp0, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩ ⟨cp1, .posTag .dupPos, u.origin, wP, u.baseJ, tP⟩
    rfl rfl rfl rfl
  generalize hwsOut : contractSockets4Op (wsNew ++ bw) = wsOut at hC4 hnoSock' hwireLt' hStep
  rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl,
          ⟨⟨hnf.1, hnf.2, hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩, rfl,
          List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
          fun nd hnd h1 h2 => by simp [removeOpNodes, hnd, h1, h2],
          hC4.2.2.2.2.2.2 (hns_su1 1) (fun h => by cases h) (hns_su1 2) (fun h => by cases h) (hns_su1 3) (fun h => by cases h),
          hC4.2.2.2.2.2.1 (hns_su2 2) (fun h => by cases h) (hns_su2 3) (fun h => by cases h),
          hC4.2.2.2.2.1 (fun h => by cases h) (hns_dv1 3),
          hC4.2.2.2.1,
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_4 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_5 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_6 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_7 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            have hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            exact hC4.2.2.1 e (List.mem_append_right _ hu.1) hu.2⟩

/-- **STRUCTURAL STEP 7 (`step_dupApp_clean`)**: Duplication of `app` (`u:dupPos`, `v:app`). -/
private theorem step_dupApp_clean {net : OpNet} (hC : CleanOpState net)
    (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huid : u.id = uid) (hvid : v.id = vid)
    (hut : u.tag = .posTag .dupPos) (hvt : v.tag = .negTag .app)
    (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0)
    {su1 su2 sv1 dv2 : PortEndpoint} {wu1 wu2 wv1 wv2 : PosHomeo}
    (heu1 : ⟨su1, .node uid .p1, wu1⟩ ∈ net.wires)
    (heu2 : ⟨su2, .node uid .p2, wu2⟩ ∈ net.wires)
    (hev1 : ⟨sv1, .node vid .p1, wv1⟩ ∈ net.wires)
    (hev2 : ⟨.node vid .p2, dv2, wv2⟩ ∈ net.wires)
    (hsu1 : su1 ≠ .node uid .p1 ∧ su1 ≠ .node uid .p2 ∧ su1 ≠ .node vid .p1 ∧ su1 ≠ .node vid .p2)
    (hsu2 : su2 ≠ .node uid .p1 ∧ su2 ≠ .node uid .p2 ∧ su2 ≠ .node vid .p1 ∧ su2 ≠ .node vid .p2)
    (hsv1 : sv1 ≠ .node uid .p1 ∧ sv1 ≠ .node uid .p2 ∧ sv1 ≠ .node vid .p1 ∧ sv1 ≠ .node vid .p2)
    (hdv2 : dv2 ≠ .node uid .p1 ∧ dv2 ≠ .node uid .p2 ∧ dv2 ≠ .node vid .p1 ∧ dv2 ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid
    let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
    let wNew := PosHomeo.comp u.fanWire em.weight; let tNew := FanStep.dupCommP em.weight :: u.tower
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧
    net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧
    res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId + 4 ∧
    (⟨a0, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨a1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨fN, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨fP, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩ : OpNode) ∈ res.1.nodes ∧
    (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd ∈ res.1.nodes) ∧
    ⟨su1, .node a0 .p0, PosHomeo.comp wu1 em.weight⟩ ∈ res.1.wires ∧
    ⟨su2, .node a1 .p0, PosHomeo.comp wu2 em.weight⟩ ∈ res.1.wires ∧
    ⟨sv1, .node fN .p0, PosHomeo.comp wv1 PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node fP .p0, dv2, PosHomeo.comp PosHomeo.id wv2⟩ ∈ res.1.wires ∧
    ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩ ∈ res.1.wires ∧
    ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩ ∈ res.1.wires ∧
    (∀ e ∈ net.wires,
      e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 →
      e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 →
      e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 →
      e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by
    have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu
  have hfv : findOpNode net.nodes vid = some v := by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv
  have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := by
    rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem
  let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
  let wNew := PosHomeo.comp u.fanWire em.weight; let tNew := FanStep.dupCommP em.weight :: u.tower
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let wsNew : List OpWire :=
    [⟨.sock 0, .node a0 .p0, em.weight⟩, ⟨.sock 1, .node a1 .p0, em.weight⟩,
     ⟨.sock 2, .node fN .p0, PosHomeo.id⟩, ⟨.node fP .p0, .sock 3, PosHomeo.id⟩,
     ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩, ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩,
     ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩, ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩]
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨⟨a0, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
        ⟨a1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
        ⟨fN, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ ::
        ⟨fP, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩ :: removeOpNodes uid vid net.nodes,
        contractSockets4Op (wsNew ++ bw), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]; rfl
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := by unfold detachAux4; simp
  have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := by unfold detachAux4; simp
  have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := by unfold detachAux4; simp [hne.symm]
  have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := by unfold detachAux4; simp [hne.symm]
  have hnoS0 : ∀ e ∈ bw, e.src ≠ .sock 0 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip e he _ heu1 h)
  have hnoS1 : ∀ e ∈ bw, e.src ≠ .sock 1 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heu2 h)
  have hnoS2 : ∀ e ∈ bw, e.src ≠ .sock 2 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun e he h => hC.bip e he _ hev1 h)
  have hnoD3 : ∀ e ∈ bw, e.dst ≠ .sock 3 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun e he h => hC.bip _ hev2 e he h.symm)
  have hwsNew_PL : PortLinear wsNew := (dupApp_wsNew_pl_nsb net.nextId em.weight).1
  have hwsNew_NSB : NonSockBipartite wsNew := (dupApp_wsNew_pl_nsb net.nextId em.weight).2
  have hbwN := fun (nid : Nat) (hge : net.nextId ≤ nid) (sl : PortSlot) => baseWires_no_node_ge hC.wf uid vid nid hge sl
  have hbwPL : PortLinear bw := baseWires_portLinear hC.wf hC.pl uid vid hne
  have hbwNSB : NonSockBipartite bw := nonSockBip_of_bip (baseWires_bip hC uid vid hne)
  have hApp := append_pl_nsb hwsNew_PL hbwPL hwsNew_NSB hbwNSB
    (fun a ha b hb => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hnoS0 b hb).symm
      · exact (hnoS1 b hb).symm
      · exact (hnoS2 b hb).symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p0 b hb).1.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p1 b hb).1.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p2 b hb).1.symm
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p2 b hb).1.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p2 b hb).1.symm)
    (fun a ha b hb => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hnoD3 b hb).symm
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p2 b hb).2.symm)
    (fun a ha hnsA b hb => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hnsA 0 rfl)
      · exact False.elim (hnsA 1 rfl)
      · exact False.elim (hnsA 2 rfl)
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p0 b hb).2.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p1 b hb).2.symm
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p2 b hb).2.symm
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p2 b hb).2.symm
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p2 b hb).2.symm)
    (fun b hb hnsB a ha => by
      simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p0 b hb).1
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p0 b hb).1
      · exact (hbwN (net.nextId + 2) (Nat.le_add_right _ _) .p0 b hb).1
      · exact hnsB 3
      · exact (hbwN (net.nextId + 0) (Nat.le_add_right _ _) .p1 b hb).1
      · exact (hbwN (net.nextId + 1) (Nat.le_add_right _ _) .p1 b hb).1
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p1 b hb).1
      · exact (hbwN (net.nextId + 3) (Nat.le_add_right _ _) .p2 b hb).1)
  have hbw_u1 : ⟨su1, .sock 0, wu1⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heu1 (by intro ⟨_, h2⟩; cases h2)
    rwa [hdet0, detachAux4_plain uid vid su1 hsu1.1 hsu1.2.1 hsu1.2.2.1 hsu1.2.2.2] at h
  have hbw_u2 : ⟨su2, .sock 1, wu2⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heu2 (by intro ⟨_, h2⟩; cases h2)
    rwa [hdet1, detachAux4_plain uid vid su2 hsu2.1 hsu2.2.1 hsu2.2.2.1 hsu2.2.2.2] at h
  have hbw_v1 : ⟨sv1, .sock 2, wv1⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev1 (by intro ⟨_, h2⟩; cases h2)
    rwa [hdet2, detachAux4_plain uid vid sv1 hsv1.1 hsv1.2.1 hsv1.2.2.1 hsv1.2.2.2] at h
  have hbw_v2 : ⟨.sock 3, dv2, wv2⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid hev2 (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet3, detachAux4_plain uid vid dv2 hdv2.1 hdv2.2.1 hdv2.2.2.1 hdv2.2.2.2] at h
  have hns_su1 : ∀ k, su1 ≠ .sock k := fun k => (hC.wf.noSock _ heu1 k).1
  have hns_su2 : ∀ k, su2 ≠ .sock k := fun k => (hC.wf.noSock _ heu2 k).1
  have hns_sv1 : ∀ k, sv1 ≠ .sock k := fun k => (hC.wf.noSock _ hev1 k).1
  have hns_dv2 : ∀ k, dv2 ≠ .sock k := fun k => (hC.wf.noSock _ hev2 k).2
  have hC4 := contract4_pairs_exact hApp.1 hApp.2
    (a0 := ⟨su1, .sock 0, wu1⟩) (b0 := ⟨.sock 0, .node a0 .p0, em.weight⟩)
    (a1 := ⟨su2, .sock 1, wu2⟩) (b1 := ⟨.sock 1, .node a1 .p0, em.weight⟩)
    (a2 := ⟨sv1, .sock 2, wv1⟩) (b2 := ⟨.sock 2, .node fN .p0, PosHomeo.id⟩)
    (a3 := ⟨.node fP .p0, .sock 3, PosHomeo.id⟩) (b3 := ⟨.sock 3, dv2, wv2⟩)
    (List.mem_append_right _ hbw_u1) (List.mem_append_left _ (mem8_0 ..))
    rfl (hns_su1 0) rfl (fun h => by cases h)
    (fun _ hm1 => ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_u2, hns_su2 0, (fun h => by cases h)⟩),
                   (hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_1 ..), (fun h => by cases h), (fun h => by cases h)⟩),
                   rfl, hns_su2 1, rfl, (fun h => by cases h)⟩)
    (fun _ _ hm1 hm2 => ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v1, hns_sv1 0, (fun h => by cases h)⟩), hns_sv1 1, (fun h => by cases h)⟩),
                         (hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_2 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩),
                         rfl, hns_sv1 2, rfl, (fun h => by cases h)⟩)
    (fun _ _ _ hm1 hm2 hm3 => ⟨(hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_left _ (mem8_3 ..), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩), (fun h => by cases h), (fun h => by cases h)⟩),
                               (hm3 _).mpr (Or.inr ⟨(hm2 _).mpr (Or.inr ⟨(hm1 _).mpr (Or.inr ⟨List.mem_append_right _ hbw_v2, (fun h => by cases h), hns_dv2 0⟩), (fun h => by cases h), hns_dv2 1⟩), (fun h => by cases h), hns_dv2 2⟩),
                               rfl, (fun h => by cases h), rfl, hns_dv2 3⟩)
  have hnoSock' : ∀ e ∈ contractSockets4Op (wsNew ++ bw), ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock (wsNew ++ bw) (fun e he k hk => by
      rcases List.mem_append.mp he with he1 | he2
      · simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨(fun h => by cases h; try omega), (fun h => by cases h; try omega)⟩
      · exact baseWires_noSock_ge4 hC.wf uid vid e he2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op (wsNew ++ bw),
      (∀ id sl, e.src = .node id sl → id < net.nextId + 4) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId + 4) :=
    contractSockets4Op_wireLt (wsNew ++ bw) (net.nextId + 4) (fun e he => by
      rcases List.mem_append.mp he with he1 | he2
      · simp only [wsNew, List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨(fun _ _ h => by cases h <;> (try dsimp only [a0, a1, fN, fP]; omega)),
                 (fun _ _ h => by cases h <;> (try dsimp only [a0, a1, fN, fP]; omega))⟩
      · have hlt := baseWires_lt hC.wf uid vid he2
        exact ⟨fun id sl h => Nat.lt_of_lt_of_le (hlt.1 id sl h) (Nat.le_add_right _ _),
               fun id sl h => Nat.lt_of_lt_of_le (hlt.2 id sl h) (Nat.le_add_right _ _)⟩)
  have hnf := freshNodes4_wf hC.wf uid vid
    ⟨a0, .negTag .app, 0, PosHomeo.id, 0, []⟩ ⟨a1, .negTag .app, 0, PosHomeo.id, 0, []⟩
    ⟨fN, .negTag .dupNeg, u.origin, wNew, u.baseJ, tNew⟩ ⟨fP, .posTag .dupPos, u.origin, wNew, u.baseJ, tNew⟩
    rfl rfl rfl rfl
  generalize hwsOut : contractSockets4Op (wsNew ++ bw) = wsOut at hC4 hnoSock' hwireLt' hStep
  rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl,
          ⟨⟨hnf.1, hnf.2, hnoSock', hwireLt'⟩, hC4.1, bip_of_nonSockBip hC4.2.1 hnoSock'⟩, rfl,
          List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))),
          fun nd hnd h1 h2 => by simp [removeOpNodes, hnd, h1, h2],
          hC4.2.2.2.2.2.2 (hns_su1 1) (fun h => by cases h) (hns_su1 2) (fun h => by cases h) (hns_su1 3) (fun h => by cases h),
          hC4.2.2.2.2.2.1 (hns_su2 2) (fun h => by cases h) (hns_su2 3) (fun h => by cases h),
          hC4.2.2.2.2.1 (hns_sv1 3) (fun h => by cases h),
          hC4.2.2.2.1,
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_4 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_5 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_6 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          hC4.2.2.1 _ (List.mem_append_left _ (mem8_7 ..)) (fun _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩),
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            have hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            exact hC4.2.2.1 e (List.mem_append_right _ hu.1) hu.2⟩

/-- **STRUCTURAL STEP 8 (`step_eraLam_loop_clean`)**: Erasing an isolated loop lambda (`u:lam` with `u.p1 → u.p2`, `v:eraNeg`). -/
private theorem step_eraLam_loop_clean {net : OpNet} (hC : CleanOpState net)
    (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huid : u.id = uid) (hvid : v.id = vid)
    (hut : u.tag = .posTag .lam) (hvt : v.tag = .negTag .eraNeg)
    (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0)
    {wL : PosHomeo} (heL : ⟨.node uid .p1, .node uid .p2, wL⟩ ∈ net.wires)
    (hnoV : ∀ e ∈ net.wires, e.src ≠ .node vid .p1 ∧ e.dst ≠ .node vid .p1 ∧ e.src ≠ .node vid .p2 ∧ e.dst ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid
    let e1 := net.nextId; let e2 := net.nextId + 1
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧
    net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧
    res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId + 2 ∧
    (⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧
    (⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ res.1.nodes ∧
    (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd ∈ res.1.nodes) ∧
    ⟨.node e1 .p0, .node e2 .p0, PosHomeo.comp (PosHomeo.comp PosHomeo.id wL) PosHomeo.id⟩ ∈ res.1.wires ∧
    (∀ e ∈ res.1.wires, e.src ≠ .node e1 .p1 ∧ e.dst ≠ .node e1 .p1 ∧ e.src ≠ .node e1 .p2 ∧ e.dst ≠ .node e1 .p2 ∧
                        e.src ≠ .node e2 .p1 ∧ e.dst ≠ .node e2 .p1 ∧ e.src ≠ .node e2 .p2 ∧ e.dst ≠ .node e2 .p2) ∧
    (∀ e ∈ net.wires,
      e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 →
      e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 →
      e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 →
      e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by
    have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu
  have hfv : findOpNode net.nodes vid = some v := by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv
  have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := by
    rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem
  let e1 := net.nextId; let e2 := net.nextId + 1
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  let ws0 : List OpWire := ⟨.node e1 .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩ :: bw
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ ::
        ⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ :: removeOpNodes uid vid net.nodes,
        contractSockets4Op ws0, net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := by unfold detachAux4; simp
  have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := by unfold detachAux4; simp
  have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := by unfold detachAux4; simp [hne.symm]
  have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := by unfold detachAux4; simp [hne.symm]
  have hnoD0 : ∀ e ∈ bw, e.dst ≠ .sock 0 :=
    baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun e he h => hC.bip _ heL e he h.symm)
  have hnoS1 : ∀ e ∈ bw, e.src ≠ .sock 1 :=
    baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun e he h => hC.bip e he _ heL h)
  have hno2 : ∀ e ∈ bw, e.src ≠ .sock 2 ∧ e.dst ≠ .sock 2 := fun e he =>
    ⟨baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun x hx => (hnoV x hx).1) e he,
     baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun x hx => (hnoV x hx).2.1) e he⟩
  have hno3 : ∀ e ∈ bw, e.src ≠ .sock 3 ∧ e.dst ≠ .sock 3 := fun e he =>
    ⟨baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun x hx => (hnoV x hx).2.2.1) e he,
     baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun x hx => (hnoV x hx).2.2.2) e he⟩
  have hbwN := fun (nid : Nat) (hge : net.nextId ≤ nid) (sl : PortSlot) => baseWires_no_node_ge hC.wf uid vid nid hge sl
  have hws0_PL : PortLinear ws0 := by
    refine portLinear_cons (portLinear_cons (baseWires_portLinear hC.wf hC.pl uid vid hne) hnoS1 (fun x hx => (hbwN e2 (by omega) .p0 x hx).2)) ?_ ?_
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact (hbwN e1 (by omega) .p0 x hx').1
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
      · intro h; cases h
      · exact hnoD0 x hx'
  have hws0_NSB : NonSockBipartite ws0 :=
    nonSockBip_cons (nonSockBip_cons (nonSockBip_of_bip (baseWires_bip hC uid vid hne))
      (fun h => False.elim (h 1 rfl)) (fun h => False.elim (h 1 rfl))
      (fun x hx _ => (hbwN e2 (by omega) .p0 x hx).1))
      (fun _ h => by cases h)
      (fun _ x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · intro h; injection h with h1 _; dsimp only [e1, e2] at h1; omega
        · exact (hbwN e1 (by omega) .p0 x hx').2.symm)
      (fun _ _ hnsX => hnsX 0)
  have hbw_L : ⟨.sock 0, .sock 1, wL⟩ ∈ bw := by
    have h := mem_baseWires_of_mem uid vid heL (by intro ⟨h1, _⟩; cases h1)
    rwa [hdet0, hdet1] at h
  obtain ⟨hPL1, hNSB1, hm1⟩ := contractOneSocketOp_pair_nsb hws0_PL hws0_NSB
    (e1 := ⟨.node e1 .p0, .sock 0, PosHomeo.id⟩) (e2 := ⟨.sock 0, .sock 1, wL⟩)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbw_L))
    rfl (fun h => by cases h) rfl (fun h => by cases h)
  obtain ⟨hPL2, hNSB2, hm2⟩ := contractOneSocketOp_pair_nsb hPL1 hNSB1
    (e1 := ⟨.node e1 .p0, .sock 1, PosHomeo.comp PosHomeo.id wL⟩) (e2 := ⟨.sock 1, .node e2 .p0, PosHomeo.id⟩)
    ((hm1 _).mpr (Or.inl rfl)) ((hm1 _).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_self ..), (fun h => by cases h), (fun h => by cases h)⟩))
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
  have hcs4 : contractSockets4Op ws0 = contractOneSocketOp 1 (contractOneSocketOp 0 ws0) := by
    unfold contractSockets4Op
    rw [contractOneSocketOp_unused hno2_ws2, contractOneSocketOp_unused hno3_ws2]
  have hnoSock' : ∀ e ∈ contractSockets4Op ws0, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock ws0 (fun e he k hk => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h), (fun h => by cases h; omega)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h; omega), (fun h => by cases h)⟩
        · exact baseWires_noSock_ge4 hC.wf uid vid e h2 k hk)
  have hwireLt' : ∀ e ∈ contractSockets4Op ws0,
      (∀ id sl, e.src = .node id sl → id < net.nextId + 2) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId + 2) :=
    contractSockets4Op_wireLt ws0 (net.nextId + 2) (fun e he => by
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨fun _ _ h => by injection h with h1 _; dsimp only [e1] at h1; omega, fun _ _ h => (nomatch h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨fun _ _ h => (nomatch h), fun _ _ h => by injection h with h1 _; dsimp only [e2] at h1; omega⟩
        · have hlt := baseWires_lt hC.wf uid vid h2
          exact ⟨fun id sl h => Nat.lt_of_lt_of_le (hlt.1 id sl h) (Nat.le_add_right _ _),
                 fun id sl h => Nat.lt_of_lt_of_le (hlt.2 id sl h) (Nat.le_add_right _ _)⟩)
  have hnf := freshNodes2_wf hC.wf uid vid
    ⟨e1, .posTag .eraPos, 0, PosHomeo.id, 0, []⟩ ⟨e2, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ rfl rfl
  rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl,
          ⟨⟨hnf.1, hnf.2, hnoSock', hwireLt'⟩, hcs4 ▸ hPL2, bip_of_nonSockBip (hcs4 ▸ hNSB2) hnoSock'⟩, rfl,
          List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..),
          fun nd hnd h1 h2 => by simp [removeOpNodes, hnd, h1, h2],
          by rw [hcs4]; exact (hm2 _).mpr (Or.inl rfl),
          fun e he => by
            rw [hcs4] at he
            have hslot : ∀ (a b : Nat) (s1 s2 : PortSlot), s1 ≠ s2 → PortEndpoint.node a s1 ≠ .node b s2 := fun _ _ _ _ hs h => hs (by cases h; rfl)
            rcases (hm2 e).mp he with rfl | ⟨he1, _, _⟩
            · refine ⟨hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide), hslot _ _ _ _ (by decide)⟩
            · rcases (hm1 e).mp he1 with rfl | ⟨he0, _, _⟩
              · refine ⟨hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h)⟩
              · rcases List.mem_cons.mp he0 with rfl | h1
                · refine ⟨hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h)⟩
                · rcases List.mem_cons.mp h1 with rfl | h2
                  · refine ⟨(fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide), (fun h => by cases h), hslot _ _ _ _ (by decide)⟩
                  · exact ⟨(hbwN e1 (by omega) .p1 e h2).1, (hbwN e1 (by omega) .p1 e h2).2,
                           (hbwN e1 (by omega) .p2 e h2).1, (hbwN e1 (by omega) .p2 e h2).2,
                           (hbwN e2 (by omega) .p1 e h2).1, (hbwN e2 (by omega) .p1 e h2).2,
                           (hbwN e2 (by omega) .p2 e h2).1, (hbwN e2 (by omega) .p2 e h2).2⟩,
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            rw [hcs4]
            have hu := untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩
            exact (hm2 e).mpr (Or.inr ⟨(hm1 e).mpr (Or.inr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu.1),
              (hu.2 0 (by decide)).1, (hu.2 0 (by decide)).2⟩), (hu.2 1 (by decide)).1, (hu.2 1 (by decide)).2⟩)⟩

/-- **STRUCTURAL STEP 9 (`step_eraEra_clean`)**: Annihilating an isolated `eraPos`-`eraNeg` pair. -/
private theorem step_eraEra_clean {net : OpNet} (hC : CleanOpState net)
    (uid vid : Nat) (u v : OpNode) (em : OpWire)
    (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huid : u.id = uid) (hvid : v.id = vid)
    (hut : u.tag = .posTag .eraPos) (hvt : v.tag = .negTag .eraNeg)
    (hmsrc : em.src = .node uid .p0) (hmdst : em.dst = .node vid .p0)
    (hnoUV : ∀ e ∈ net.wires,
      e.src ≠ .node uid .p1 ∧ e.dst ≠ .node uid .p1 ∧ e.src ≠ .node uid .p2 ∧ e.dst ≠ .node uid .p2 ∧
      e.src ≠ .node vid .p1 ∧ e.dst ≠ .node vid .p1 ∧ e.src ≠ .node vid .p2 ∧ e.dst ≠ .node vid .p2) :
    let res := stepOpNet (fun _ => nativeBetaBridge) net uid vid
    findOpNode net.nodes uid = some u ∧ findOpNode net.nodes vid = some v ∧
    net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧
    res.2 = none ∧ CleanOpState res.1 ∧ res.1.nextId = net.nextId ∧
    (∀ nd ∈ net.nodes, nd.id ≠ uid → nd.id ≠ vid → nd ∈ res.1.nodes) ∧
    (∀ e ∈ net.wires,
      e.src ≠ .node uid .p0 → e.src ≠ .node uid .p1 → e.src ≠ .node uid .p2 →
      e.src ≠ .node vid .p0 → e.src ≠ .node vid .p1 → e.src ≠ .node vid .p2 →
      e.dst ≠ .node uid .p0 → e.dst ≠ .node uid .p1 → e.dst ≠ .node uid .p2 →
      e.dst ≠ .node vid .p0 → e.dst ≠ .node vid .p1 → e.dst ≠ .node vid .p2 →
      e ∈ res.1.wires) := by
  have hne : uid ≠ vid := fun h => by
    have heq := hC.wf.nodup u hu v hv (huid.trans (h.trans hvid.symm)); subst heq; rw [hut] at hvt; cases hvt
  have hfu : findOpNode net.nodes uid = some u := by rw [← huid]; exact findOpNode_eq_some_of_mem hC.wf hu
  have hfv : findOpNode net.nodes vid = some v := by rw [← hvid]; exact findOpNode_eq_some_of_mem hC.wf hv
  have hfm : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em := by
    rw [← hmsrc, ← hmdst]; exact find?_wire_of_portLinear hC.pl hem
  let bw := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
  have hStep : stepOpNet (fun _ => nativeBetaBridge) net uid vid =
      (⟨removeOpNodes uid vid net.nodes, contractSockets4Op bw, net.nextId, net.nextOrigin, net.eventClock + 1⟩, none) := by
    unfold stepOpNet stepOpStage1; rw [hfu, hfv, hfm]; dsimp only; rw [hut, hvt]
  have hdet0 : detachAux4 uid vid (.node uid .p1) = .sock 0 := by unfold detachAux4; simp
  have hdet1 : detachAux4 uid vid (.node uid .p2) = .sock 1 := by unfold detachAux4; simp
  have hdet2 : detachAux4 uid vid (.node vid .p1) = .sock 2 := by unfold detachAux4; simp [hne.symm]
  have hdet3 : detachAux4 uid vid (.node vid .p2) = .sock 3 := by unfold detachAux4; simp [hne.symm]
  have hbwPL : PortLinear bw := baseWires_portLinear hC.wf hC.pl uid vid hne
  have hno0 : ∀ e ∈ bw, e.src ≠ .sock 0 ∧ e.dst ≠ .sock 0 := fun e he =>
    ⟨baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun x hx => (hnoUV x hx).1) e he,
     baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p1) 0 (fun _ h => nomatch h) hdet0 (fun x hx => (hnoUV x hx).2.1) e he⟩
  have hno1 : ∀ e ∈ bw, e.src ≠ .sock 1 ∧ e.dst ≠ .sock 1 := fun e he =>
    ⟨baseWires_no_sock_of_missing_src hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun x hx => (hnoUV x hx).2.2.1) e he,
     baseWires_no_sock_of_missing_dst hC uid vid hne (.node uid .p2) 1 (fun _ h => nomatch h) hdet1 (fun x hx => (hnoUV x hx).2.2.2.1) e he⟩
  have hno2 : ∀ e ∈ bw, e.src ≠ .sock 2 ∧ e.dst ≠ .sock 2 := fun e he =>
    ⟨baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun x hx => (hnoUV x hx).2.2.2.2.1) e he,
     baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p1) 2 (fun _ h => nomatch h) hdet2 (fun x hx => (hnoUV x hx).2.2.2.2.2.1) e he⟩
  have hno3 : ∀ e ∈ bw, e.src ≠ .sock 3 ∧ e.dst ≠ .sock 3 := fun e he =>
    ⟨baseWires_no_sock_of_missing_src hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun x hx => (hnoUV x hx).2.2.2.2.2.2.1) e he,
     baseWires_no_sock_of_missing_dst hC uid vid hne (.node vid .p2) 3 (fun _ h => nomatch h) hdet3 (fun x hx => (hnoUV x hx).2.2.2.2.2.2.2) e he⟩
  have hcs4 : contractSockets4Op bw = bw := by
    unfold contractSockets4Op
    rw [contractOneSocketOp_unused hno0, contractOneSocketOp_unused hno1,
        contractOneSocketOp_unused hno2, contractOneSocketOp_unused hno3]
  have hnoSock' : ∀ e ∈ contractSockets4Op bw, ∀ k : Nat, e.src ≠ .sock k ∧ e.dst ≠ .sock k :=
    contractSockets4Op_noSock bw (baseWires_noSock_ge4 hC.wf uid vid)
  have hwireLt' : ∀ e ∈ contractSockets4Op bw,
      (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId) :=
    contractSockets4Op_wireLt bw net.nextId (fun e he => baseWires_lt hC.wf uid vid he)
  rw [hStep]
  refine ⟨hfu, hfv, hfm, rfl,
          ⟨⟨fun nd h => hC.wf.idLt nd (List.mem_filter.mp h).1,
            fun a ha b hb => hC.wf.nodup a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1,
            hnoSock', hwireLt'⟩, (by rw [hcs4]; exact hbwPL), (by rw [hcs4]; exact baseWires_bip hC uid vid hne)⟩, rfl,
          fun nd hnd h1 h2 => by simp [removeOpNodes, hnd, h1, h2],
          fun e he hs0 hs1 hs2 hs3 hs4 hs5 hd0 hd1 hd2 hd3 hd4 hd5 => by
            rw [hcs4]
            exact (untouched_wire_in_bw hC.wf uid vid he ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩).1⟩



/-! ### Part 4D.3: Instant `NBH1LoopCert` Constructors & `PointwiseEq` Helpers -/

private theorem pointwiseEq_bwd {u v : PosHomeo} (h : PointwiseEq u v) (t : PosRat) :
    u.bwd t = v.bwd t := by
  have h1 := congrArg u.bwd (h (v.bwd t))
  rw [u.bwd_fwd, v.fwd_bwd] at h1; exact h1.symm

private theorem pointwiseEq_comp_id {u v : PosHomeo}
    (hu : PointwiseEq u PosHomeo.id) (hv : PointwiseEq v PosHomeo.id) :
    PointwiseEq (PosHomeo.comp u v) PosHomeo.id := fun t => by
  change v.fwd (u.fwd t) = t; rw [hu t]; exact hv t

private theorem h1Ok_comp_id_lr {w : PosHomeo} (hw : H1Ok w) :
    H1Ok (PosHomeo.comp (PosHomeo.comp PosHomeo.id w) PosHomeo.id) :=
  h1Ok_of_pointwiseEq (fun _ => rfl) hw

private theorem nativeBetaBridge_id_eq_genX : PointwiseEq (nativeBetaBridge PosHomeo.id) genX := by
  intro t; unfold nativeBetaBridge
  have h1 : PosHomeo.id.fwd PosRat.one ≤ PosRat.one := PosRat.le_refl _
  rw [if_pos h1]; rfl

private theorem nativeBetaBridge_genX_eq_genX2 {w : PosHomeo} (hw : PointwiseEq w genX) :
    PointwiseEq (nativeBetaBridge w) (iterateHomeo genX 2) := by
  intro t; unfold nativeBetaBridge
  have h1 : w.fwd PosRat.one ≤ PosRat.one := by
    rw [hw PosRat.one]; change genX.fwd PosRat.one ≤ PosRat.one
    rw [genX_eval_le_two (PosRat.le_of_lt PosRat.one_lt_two), PosRat.half_one]; exact PosRat.halfOne_le_one
  rw [if_pos h1]
  change w.fwd (genX.fwd t) = genX.fwd (genX.fwd t)
  exact hw (genX.fwd t)

/-- Instant `NBH1LoopCert` for any `CleanOpState` net with one isolated `.loop lid` wire `lid.p1 → lid.p2`. -/
private def singleLoopCert {net : OpNet} (hC : CleanOpState net) {lid : Nat} {wL : PosHomeo}
    (heL : ⟨.node lid .p1, .node lid .p2, wL⟩ ∈ net.wires) (hwL : H1Ok wL) : NBH1LoopCert net where
  gauge ep := if ep = .node lid .p1 ∨ ep = .node lid .p2 then .loop lid else .off
  wireOk e he := by
    by_cases hs : e.src = .node lid .p1 ∨ e.src = .node lid .p2
    · rcases hs with hs1 | hs2
      · have heq := hC.pl.1 e he _ heL hs1; subst heq
        simp only [true_or, or_true, ↓reduceIte]; exact ⟨rfl, hwL⟩
      · exact False.elim (hC.bip e he _ heL hs2)
    · by_cases hd : e.dst = .node lid .p1 ∨ e.dst = .node lid .p2
      · rcases hd with hd1 | hd2
        · exact False.elim (hC.bip _ heL e he hd1.symm)
        · have heq := hC.pl.2 e he _ heL hd2; subst heq
          exact False.elim (hs (Or.inl rfl))
      · simp only [hs, hd, ↓reduceIte]; trivial

/-- Instant `NBH1LoopCert` for the post-`dupLoopLam` split state (`fP.p0 → fN.p0` + 4 `id` loop wires). -/
private def splitLoopCert {net : OpNet} (hC : CleanOpState net) {lid l0 l1 fP fN : Nat} {w0 : PosHomeo}
    (h01 : l0 ≠ l1) (h0P : l0 ≠ fP) (h0N : l0 ≠ fN) (h1P : l1 ≠ fP) (h1N : l1 ≠ fN) (_hPN : fP ≠ fN)
    (hf : ⟨.node fP .p0, .node fN .p0, w0⟩ ∈ net.wires) (hw0 : H1Ok w0)
    (ha : ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ ∈ net.wires)
    (hb : ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ ∈ net.wires)
    (hc : ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ ∈ net.wires)
    (hd : ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ ∈ net.wires) : NBH1LoopCert net where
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

/-- Instant `NBH1LoopCert` for two disjoint loops `l0.p1 → l0.p2` and `l1.p1 → l1.p2`. -/
private def twoLoopCert {net : OpNet} (hC : CleanOpState net) {l0 l1 : Nat} (hne : l0 ≠ l1)
    {w0 w1 : PosHomeo}
    (he0 : ⟨.node l0 .p1, .node l0 .p2, w0⟩ ∈ net.wires) (hw0 : H1Ok w0)
    (he1 : ⟨.node l1 .p1, .node l1 .p2, w1⟩ ∈ net.wires) (hw1 : H1Ok w1) : NBH1LoopCert net where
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

/-- Instant `NBH1LoopCert` for Step K1 (`varPassBeta`) of `λx. K x I`. -/
private def kxiStep1Cert {net : OpNet} (hC : CleanOpState net) (b : Nat)
    (h1 : ⟨.node b .p1, .node (b + 2) .p1, PosHomeo.id⟩ ∈ net.wires)
    (h2 : ⟨.node (b + 3) .p1, .node (b + 4) .p2, iterateHomeo genx 1⟩ ∈ net.wires)
    (h3 : ⟨.node (b + 1) .p2, .node b .p2, PosHomeo.id⟩ ∈ net.wires) : NBH1LoopCert net where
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
      change t = genX.fwd (genX.fwd (genx.fwd ((nativeBetaBridge PosHomeo.id).bwd t)))
      rw [pointwiseEq_bwd nativeBetaBridge_id_eq_genX t]
      change t = genX.fwd (genX.fwd (genx.fwd (genx.fwd t)))
      rw [genX_genx, genX_genx]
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
        have hnot3 : PortEndpoint.node (b + 4) .p2 ≠ .node (b + 3) .p1 := by intro hc; cases hc
        simp only [hnot1, hnot2, hnot3, ↓reduceIte]; exact hOk2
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

/-- Instant `NBH1LoopCert` for Step K2 (`doubleShiftDiscardBeta`) of `λx. K x I`. -/
private def kxiStep2Cert {net : OpNet} (hC : CleanOpState net) (b : Nat) {wArg : PosHomeo}
    (hwArg : PointwiseEq wArg (iterateHomeo genx 2))
    (h1 : ⟨.node b .p1, .node (b + 4) .p2, wArg⟩ ∈ net.wires)
    (h2 : ⟨.node (b + 1) .p2, .node b .p2, PosHomeo.id⟩ ∈ net.wires) : NBH1LoopCert net where
  gauge ep :=
    if ep = .node b .p1 ∨ ep = .node (b + 1) .p2 ∨ ep = .node b .p2 then .active PosHomeo.id
    else if ep = .node (b + 4) .p2 then .active (iterateHomeo genX 2)
    else .off
  wireOk e he := by
    have hOk1 : H1Ok (PosHomeo.comp (PosHomeo.comp PosHomeo.id.inv wArg) (iterateHomeo genX 2)) := by
      refine h1Ok_of_pointwiseEq (fun t => ?_) h1Ok_id
      change t = genX.fwd (genX.fwd (wArg.fwd t))
      rw [hwArg t]; change t = genX.fwd (genX.fwd (genx.fwd (genx.fwd t)))
      rw [genX_genx, genX_genx]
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

/-! ### Part 4D.4: Clean `D`/`Loop` Gadgets & The 3 Reusable Operational Macros -/

/-- A clean, self-contained 3-node `D = λy. y y` gadget `(lD, dD, aD)` wired to `dst`,
    with `dD.fanPt = 1` and all 4 internal wires pointwise `PosHomeo.id` (invariant under `dupD_step5`!). -/
private theorem validTrace_step {net net1 : OpNet} {uid vid : Nat} {rest : List (Nat × Nat)}
    (h1 : (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1 = net1)
    (C : NBH1LoopCert net) (hV : ValidNBH1StepLoop net C uid vid)
    (hR : ValidNBH1LoopTrace net1 rest) : ValidNBH1LoopTrace net ((uid, vid) :: rest) :=
  ⟨C, hV, h1 ▸ hR⟩

private theorem runOpSched_step {net net1 : OpNet} {uid vid : Nat} {rest : List (Nat × Nat)}
    {pn : Option PNKind}
    (h1 : (stepOpNet (fun _ => nativeBetaBridge) net uid vid).1 = net1)
    (h2 : (stepOpNet (fun _ => nativeBetaBridge) net uid vid).2 = pn) :
    runOpSched (fun _ => nativeBetaBridge) net ((uid, vid) :: rest) =
      let r := runOpSched (fun _ => nativeBetaBridge) net1 rest
      (r.1, pn :: r.2) := by
  cases hst : stepOpNet (fun _ => nativeBetaBridge) net uid vid with
  | mk a b =>
    rw [hst] at h1 h2; dsimp only at h1 h2; subst h1; subst h2
    simp only [runOpSched, hst]

structure CleanDGadget (net : OpNet) (lD dD aD : Nat) (dst : PortEndpoint) : Prop where
  ne_ld : lD ≠ dD
  ne_la : lD ≠ aD
  ne_da : dD ≠ aD
  hasL  : ∃ uL ∈ net.nodes, uL.id = lD ∧ uL.tag = .posTag .lam
  hasD  : ∃ uD ∈ net.nodes, uD.id = dD ∧ uD.tag = .negTag .dupNeg ∧ uD.fanPt = PosRat.one
  hasA  : ∃ uA ∈ net.nodes, uA.id = aD ∧ uA.tag = .negTag .app
  hasW0 : ∃ w0 : PosHomeo, ⟨.node lD .p0, dst, w0⟩ ∈ net.wires
  hasW1 : ∃ w1 : PosHomeo, ⟨.node lD .p1, .node dD .p0, w1⟩ ∈ net.wires ∧ PointwiseEq w1 PosHomeo.id
  hasW2 : ∃ w2 : PosHomeo, ⟨.node dD .p1, .node aD .p0, w2⟩ ∈ net.wires ∧ PointwiseEq w2 PosHomeo.id
  hasW3 : ∃ w3 : PosHomeo, ⟨.node dD .p2, .node aD .p1, w3⟩ ∈ net.wires ∧ PointwiseEq w3 PosHomeo.id
  hasW4 : ∃ w4 : PosHomeo, ⟨.node aD .p2, .node lD .p2, w4⟩ ∈ net.wires ∧ PointwiseEq w4 PosHomeo.id

/-- A clean isolated `.loop lid` lambda gadget wired `lid.p0 → dst` with `H1Ok` loop wire `lid.p1 → lid.p2`. -/
structure CleanLoopGadget (net : OpNet) (lid : Nat) (dst : PortEndpoint) : Prop where
  hasL  : ∃ uL ∈ net.nodes, uL.id = lid ∧ uL.tag = .posTag .lam
  hasW0 : ∃ w0 : PosHomeo, ⟨.node lid .p0, dst, w0⟩ ∈ net.wires
  hasWL : ∃ wL : PosHomeo, ⟨.node lid .p1, .node lid .p2, wL⟩ ∈ net.wires ∧ H1Ok wL

private theorem endpoint_ne_of_id_ne {a b : Nat} {sl1 sl2 : PortSlot} (h : a ≠ b) :
    PortEndpoint.node a sl1 ≠ .node b sl2 := fun hc => h (by cases hc; rfl)

private theorem not_mem4_ne {x a b c d : Nat} (h : ∀ id ∈ [a, b, c, d], x ≠ id) :
    x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d :=
  ⟨h a (by simp), h b (by simp), h c (by simp), h d (by simp)⟩

/-- **MACRO 1 (`macro_dupD_step5`)**: Pushes a `CleanDGadget (lD, dD, aD)` through a `dupNeg` fan `fk`
    (`fanPt = 1`, outputs `dst1, dst2`) in **5 exact steps (`LN → COMM → PA → ANN → ANN`)**, emitting
    `[none, some .comm, none, some .ann, some .ann]` (`+1` live `COMM`!), creating TWO fresh disjoint
    `CleanDGadget`s `(l0, cn0, a0)` → `dst1` and `(l1, cn1, a1)` → `dst2`, and preserving ALL untouched
    nodes/wires (including the live `CleanLoopGadget`)! -/

private theorem ne_add_add {N a b : Nat} (h : a ≠ b) : N + a ≠ N + b :=
  fun hc => h (Nat.add_left_cancel hc)
private theorem ne_self_add {N k : Nat} (h : 0 < k) : N ≠ N + k :=
  Nat.ne_of_lt (Nat.lt_add_of_pos_right h)
private theorem ne_add_self {N k : Nat} (h : 0 < k) : N + k ≠ N :=
  (ne_self_add h).symm
private theorem ne_lt_add {x N : Nat} (h : x < N) (k : Nat) : x ≠ N + k :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right N k))
private theorem ne_add_lt {x N : Nat} (h : x < N) (k : Nat) : N + k ≠ x :=
  (ne_lt_add h k).symm
private theorem ne_lt_self {x N : Nat} (h : x < N) : x ≠ N := Nat.ne_of_lt h
private theorem ne_self_lt {x N : Nat} (h : x < N) : N ≠ x := (Nat.ne_of_lt h).symm
private theorem ne_add_lt_add {b N a k : Nat} (h : b + 6 < N) (ha : a ≤ 6) : b + a ≠ N + k :=
  Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left ha b) (Nat.lt_of_lt_of_le h (Nat.le_add_right N k)))
private theorem ne_add_lt_self {b N a : Nat} (h : b + 6 < N) (ha : a ≤ 6) : b + a ≠ N :=
  Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left ha b) h)
private theorem ne_lt_add_self {b N k : Nat} (h : b + 6 < N) : b ≠ N + k :=
  Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right b 6) (Nat.lt_of_lt_of_le h (Nat.le_add_right N k)))
private theorem ne_lt_self_b6 {b N : Nat} (h : b + 6 < N) : b ≠ N :=
  Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right b 6) h)
private theorem ne_add_b6_symm {b N k : Nat} (h : b + 6 < N) : N + k ≠ b := (ne_lt_add_self h).symm
private theorem ne_self_b6_symm {b N : Nat} (h : b + 6 < N) : N ≠ b := (ne_lt_self_b6 h).symm
private theorem nat_wireDst_ne_add {net : OpNet} (hW : OpNetFreshWF net) {e : OpWire} (he : e ∈ net.wires) (k : Nat) (sl : PortSlot) :
    e.dst ≠ .node (net.nextId + k) sl :=
  fun h => Nat.not_lt_of_ge (Nat.le_add_right net.nextId k) ((hW.wireLt e he).2 (net.nextId + k) sl h)
private theorem nat_wireDst_ne_self {net : OpNet} (hW : OpNetFreshWF net) {e : OpWire} (he : e ∈ net.wires) (sl : PortSlot) :
    e.dst ≠ .node net.nextId sl :=
  fun h => Nat.lt_irrefl net.nextId ((hW.wireLt e he).2 net.nextId sl h)
private theorem nat_wireLt_src_ne_add {net : OpNet} {e : OpWire}
    (hlt : (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId))
    (k : Nat) (sl : PortSlot) : e.src ≠ .node (net.nextId + k) sl :=
  fun h => Nat.not_lt_of_ge (Nat.le_add_right net.nextId k) (hlt.1 _ sl h)
private theorem nat_wireLt_dst_ne_add {net : OpNet} {e : OpWire}
    (hlt : (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId))
    (k : Nat) (sl : PortSlot) : e.dst ≠ .node (net.nextId + k) sl :=
  fun h => Nat.not_lt_of_ge (Nat.le_add_right net.nextId k) (hlt.2 _ sl h)
private theorem nat_wireLt_src_ne_self {net : OpNet} {e : OpWire}
    (hlt : (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId))
    (sl : PortSlot) : e.src ≠ .node net.nextId sl :=
  fun h => Nat.lt_irrefl net.nextId (hlt.1 _ sl h)
private theorem nat_wireLt_dst_ne_self {net : OpNet} {e : OpWire}
    (hlt : (∀ id sl, e.src = .node id sl → id < net.nextId) ∧ (∀ id sl, e.dst = .node id sl → id < net.nextId))
    (sl : PortSlot) : e.dst ≠ .node net.nextId sl :=
  fun h => Nat.lt_irrefl net.nextId (hlt.2 _ sl h)


private theorem nat_ne_add {N a b : Nat} (h : Nat.beq a b = false) : N + a ≠ N + b :=
  fun heq => Bool.noConfusion ((Nat.add_left_cancel heq ▸ h).symm.trans (Nat.beq_refl b))
private theorem nat_ne_self_add {N k : Nat} (h : Nat.beq 0 k = false) : N ≠ N + k :=
  fun heq => Bool.noConfusion ((Nat.add_left_cancel ((Nat.add_zero N).trans heq) ▸ h).symm.trans (Nat.beq_refl k))
private theorem nat_ne_add_self {N k : Nat} (h : Nat.beq 0 k = false) : N + k ≠ N :=
  fun heq => nat_ne_self_add h heq.symm
private theorem nat_ne_b6_add {b N i j : Nat} (h6 : b + 6 < N) (hi : Nat.ble i 6 = true) : b + i ≠ N + j :=
  Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_ble_eq_true hi) b) (Nat.lt_of_lt_of_le h6 (Nat.le_add_right N j)))
private theorem nat_ne_b6_self {b N i : Nat} (h6 : b + 6 < N) (hi : Nat.ble i 6 = true) : b + i ≠ N :=
  Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_ble_eq_true hi) b) h6)
private theorem nat_lt_c {a b : Nat} (h : Nat.ble (a + 1) b = true) : a < b :=
  Nat.le_of_ble_eq_true h
private theorem nat_le_c {a b : Nat} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h
private theorem ep4_s {a c d : Nat} {sa : PortSlot} (h1 : a ≠ c) (h2 : a ≠ d) :
    PortEndpoint.node a sa ≠ .node c .p1 ∧ PortEndpoint.node a sa ≠ .node c .p2 ∧
    PortEndpoint.node a sa ≠ .node d .p1 ∧ PortEndpoint.node a sa ≠ .node d .p2 :=
  ⟨endpoint_ne_of_id_ne h1, endpoint_ne_of_id_ne h1, endpoint_ne_of_id_ne h2, endpoint_ne_of_id_ne h2⟩
private theorem ep4_w {a b c d : Nat} {sa sb : PortSlot} (h1 : a ≠ c) (h2 : b ≠ c) (h3 : a ≠ d) (h4 : b ≠ d) :
    ∀ sl, PortEndpoint.node a sa ≠ .node c sl ∧ PortEndpoint.node b sb ≠ .node c sl ∧
          PortEndpoint.node a sa ≠ .node d sl ∧ PortEndpoint.node b sb ≠ .node d sl :=
  fun _ => ⟨endpoint_ne_of_id_ne h1, endpoint_ne_of_id_ne h2, endpoint_ne_of_id_ne h3, endpoint_ne_of_id_ne h4⟩

private theorem macro_dupD_step5 {net : OpNet} (hC : CleanOpState net)
    {lD dD aD fk lid : Nat} {dst1 dst2 dstL : PortEndpoint}
    (hD : CleanDGadget net lD dD aD (.node fk .p0))
    (hLoop : CleanLoopGadget net lid dstL)
    (hF : ∃ uF ∈ net.nodes, uF.id = fk ∧ uF.tag = .negTag .dupNeg ∧ uF.fanPt = PosRat.one)
    (hF1 : ∃ wf1 : PosHomeo, ⟨.node fk .p1, dst1, wf1⟩ ∈ net.wires)
    (hF2 : ∃ wf2 : PosHomeo, ⟨.node fk .p2, dst2, wf2⟩ ∈ net.wires)
    (hfk_ne : fk ≠ lD ∧ fk ≠ dD ∧ fk ≠ aD)
    (hlid_ne : lid ≠ lD ∧ lid ≠ dD ∧ lid ≠ aD ∧ lid ≠ fk)
    (hdst1 : ∀ id ∈ [lD, dD, aD, fk], ∀ sl, dst1 ≠ .node id sl)
    (hdst2 : ∀ id ∈ [lD, dD, aD, fk], ∀ sl, dst2 ≠ .node id sl)
    (hdstL : ∀ id ∈ [lD, dD, aD, fk], ∀ sl, dstL ≠ .node id sl) :
    let l0 := net.nextId; let l1 := net.nextId + 1
    let cn0 := net.nextId + 4; let cn1 := net.nextId + 5
    let a0 := net.nextId + 8; let a1 := net.nextId + 9
    let sched : List (Nat × Nat) :=
      [(lD, fk), (net.nextId + 2, dD), (net.nextId + 6, aD),
       (net.nextId + 7, net.nextId + 10), (net.nextId + 11, net.nextId + 3)]
    ∃ net' : OpNet,
      runOpSched (fun _ => nativeBetaBridge) net sched = (net', [none, some .comm, none, some .ann, some .ann]) ∧
      CleanOpState net' ∧ net'.nextId = net.nextId + 12 ∧
      ValidNBH1LoopTrace net sched ∧
      CleanDGadget net' l0 cn0 a0 dst1 ∧
      CleanDGadget net' l1 cn1 a1 dst2 ∧
      CleanLoopGadget net' lid dstL ∧
      (∀ nd ∈ net.nodes, nd.id ≠ lD → nd.id ≠ dD → nd.id ≠ aD → nd.id ≠ fk → nd ∈ net'.nodes) ∧
      (∀ e ∈ net.wires, (∀ id ∈ [lD, dD, aD, fk], ∀ sl, e.src ≠ .node id sl ∧ e.dst ≠ .node id sl) →
        e ∈ net'.wires) := by
  obtain ⟨uL, huLm, huLid, huLt⟩ := hD.hasL
  obtain ⟨uD, huDm, huDid, huDt, huDfp⟩ := hD.hasD
  obtain ⟨uA, huAm, huAid, huAt⟩ := hD.hasA
  obtain ⟨w0, hw0m⟩ := hD.hasW0
  obtain ⟨w1, hw1m, hw1id⟩ := hD.hasW1
  obtain ⟨w2, hw2m, hw2id⟩ := hD.hasW2
  obtain ⟨w3, hw3m, hw3id⟩ := hD.hasW3
  obtain ⟨w4, hw4m, hw4id⟩ := hD.hasW4
  obtain ⟨uF, huFm, huFid, huFt, huFfp⟩ := hF
  obtain ⟨wf1, hwf1m⟩ := hF1
  obtain ⟨wf2, hwf2m⟩ := hF2
  obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop.hasL
  obtain ⟨wLp0, hwLp0m⟩ := hLoop.hasW0
  obtain ⟨wLpL, hwLpLm, hwLpLok⟩ := hLoop.hasWL
  have hltL : lD < net.nextId := huLid ▸ hC.wf.idLt uL huLm
  have hltD : dD < net.nextId := huDid ▸ hC.wf.idLt uD huDm
  have hltA : aD < net.nextId := huAid ▸ hC.wf.idLt uA huAm
  have hltF : fk < net.nextId := huFid ▸ hC.wf.idLt uF huFm
  have hltLp : lid < net.nextId := huLpid ▸ hC.wf.idLt uLp huLpm
  let N := net.nextId
  -- **STEP 1: `dupLam(lD, fk)`**
  have hS1 := step_dupLam_clean hC lD fk uL uF ⟨.node lD .p0, .node fk .p0, w0⟩
    huLm huFm hw0m huLid huFid huLt huFt rfl rfl hw1m hw4m hwf1m hwf2m
    (ep4_s hD.ne_ld.symm hfk_ne.2.1.symm)
    (ep4_s hD.ne_la.symm hfk_ne.2.2.symm)
    ⟨hdst1 lD (by simp) .p1, hdst1 lD (by simp) .p2, hdst1 fk (by simp) .p1, hdst1 fk (by simp) .p2⟩
    ⟨hdst2 lD (by simp) .p1, hdst2 lD (by simp) .p2, hdst2 fk (by simp) .p1, hdst2 fk (by simp) .p2⟩
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hl0m1, hl1m1, hfPm1, hfNm1, hnd1,
                   hl0w1, hl1w1, hfPdD1, haDfN1, hl0fP1, hl1fP1, hfNl01, hfNl11, hkeep1⟩
  generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net lD fk).1 = net1 at *
  have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpLm hwLpLok) lD fk := by
    refine ValidNBH1StepLoop.dupLam uL uF _ hfu1 hfv1 hfm1 huLt huFt (Or.inr ?_) (Or.inr ?_)
    · simp [singleLoopCert, hlid_ne.2.2.2.symm]
    · simp [singleLoopCert, hlid_ne.2.2.2.symm]
  have huDm1 : uD ∈ net1.nodes := hnd1 uD huDm (huDid ▸ hD.ne_ld.symm) (huDid ▸ hfk_ne.2.1.symm)
  have huAm1 : uA ∈ net1.nodes := hnd1 uA huAm (huAid ▸ hD.ne_la.symm) (huAid ▸ hfk_ne.2.2.symm)
  have huLpm1 : uLp ∈ net1.nodes := hnd1 uLp huLpm (huLpid ▸ hlid_ne.1) (huLpid ▸ hlid_ne.2.2.2)
  have hkeep1_ex : ∀ e ∈ net.wires, (∀ id ∈ [lD, dD, aD, fk], ∀ sl, e.src ≠ .node id sl ∧ e.dst ≠ .node id sl) → e ∈ net1.wires :=
    fun e he h => hkeep1 e he (h lD (by simp) .p0).1 (h lD (by simp) .p1).1 (h lD (by simp) .p2).1
      (h fk (by simp) .p0).1 (h fk (by simp) .p1).1 (h fk (by simp) .p2).1
      (h lD (by simp) .p0).2 (h lD (by simp) .p1).2 (h lD (by simp) .p2).2
      (h fk (by simp) .p0).2 (h fk (by simp) .p1).2 (h fk (by simp) .p2).2
  have hw2m1 : ⟨.node dD .p1, .node aD .p0, w2⟩ ∈ net1.wires :=
    hkeep1 _ hw2m (endpoint_ne_of_id_ne hD.ne_ld.symm) (endpoint_ne_of_id_ne hD.ne_ld.symm) (endpoint_ne_of_id_ne hD.ne_ld.symm)
      (endpoint_ne_of_id_ne hfk_ne.2.1.symm) (endpoint_ne_of_id_ne hfk_ne.2.1.symm) (endpoint_ne_of_id_ne hfk_ne.2.1.symm)
      (endpoint_ne_of_id_ne hD.ne_la.symm) (endpoint_ne_of_id_ne hD.ne_la.symm) (endpoint_ne_of_id_ne hD.ne_la.symm)
      (endpoint_ne_of_id_ne hfk_ne.2.2.symm) (endpoint_ne_of_id_ne hfk_ne.2.2.symm) (endpoint_ne_of_id_ne hfk_ne.2.2.symm)
  have hw3m1 : ⟨.node dD .p2, .node aD .p1, w3⟩ ∈ net1.wires :=
    hkeep1 _ hw3m (endpoint_ne_of_id_ne hD.ne_ld.symm) (endpoint_ne_of_id_ne hD.ne_ld.symm) (endpoint_ne_of_id_ne hD.ne_ld.symm)
      (endpoint_ne_of_id_ne hfk_ne.2.1.symm) (endpoint_ne_of_id_ne hfk_ne.2.1.symm) (endpoint_ne_of_id_ne hfk_ne.2.1.symm)
      (endpoint_ne_of_id_ne hD.ne_la.symm) (endpoint_ne_of_id_ne hD.ne_la.symm) (endpoint_ne_of_id_ne hD.ne_la.symm)
      (endpoint_ne_of_id_ne hfk_ne.2.2.symm) (endpoint_ne_of_id_ne hfk_ne.2.2.symm) (endpoint_ne_of_id_ne hfk_ne.2.2.symm)
  have hwLpLm1 : ⟨.node lid .p1, .node lid .p2, wLpL⟩ ∈ net1.wires :=
    hkeep1_ex _ hwLpLm (fun id hid sl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
      rcases hid with rfl | rfl | rfl | rfl
      · exact ⟨endpoint_ne_of_id_ne hlid_ne.1, endpoint_ne_of_id_ne hlid_ne.1⟩
      · exact ⟨endpoint_ne_of_id_ne hlid_ne.2.1, endpoint_ne_of_id_ne hlid_ne.2.1⟩
      · exact ⟨endpoint_ne_of_id_ne hlid_ne.2.2.1, endpoint_ne_of_id_ne hlid_ne.2.2.1⟩
      · exact ⟨endpoint_ne_of_id_ne hlid_ne.2.2.2, endpoint_ne_of_id_ne hlid_ne.2.2.2⟩)
  have hwLp0m1 : ⟨.node lid .p0, dstL, wLp0⟩ ∈ net1.wires :=
    hkeep1_ex _ hwLp0m (fun id hid sl => ⟨by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
      rcases hid with rfl | rfl | rfl | rfl
      · exact endpoint_ne_of_id_ne hlid_ne.1
      · exact endpoint_ne_of_id_ne hlid_ne.2.1
      · exact endpoint_ne_of_id_ne hlid_ne.2.2.1
      · exact endpoint_ne_of_id_ne hlid_ne.2.2.2, hdstL id hid sl⟩)
  -- **STEP 2: `dupComm(fP = N+2, dD)`** — emitting `some .comm`!
  let wFan := dupLamFan uF.fanWire w0
  let wC : PosHomeo := PosHomeo.comp PosHomeo.id w1
  have hwCid : PointwiseEq wC PosHomeo.id := pointwiseEq_comp_id (fun _ => rfl) hw1id
  have hFanPt : wFan.fwd PosRat.one = PosRat.addNat 1 (w0.bwd uF.fanPt) := by
    change (liftHomeo (PosHomeo.comp uF.fanWire w0.inv)).fwd (genx.fwd PosRat.one) = _
    rw [genx_eval_ge_one (PosRat.le_refl _), liftHomeo_eval_addNat_one]; rfl
  have hCommNe : wC.fwd (wFan.fwd PosRat.one) ≠ uD.fanPt := by
    rw [hwCid, hFanPt, huDfp]; intro h
    exact PosRat.lt_irrefl PosRat.one (h ▸ PosRat.one_lt_addNat_one _)
  have hS2 := step_dupComm_clean hC1 (N + 2) dD
    ⟨N + 2, .posTag .dupPos, uF.origin, wFan, uF.baseJ, FanStep.dupLam w0 :: uF.tower⟩ uD
    ⟨.node (N + 2) .p0, .node dD .p0, wC⟩
    hfPm1 huDm1 hfPdD1 rfl huDid rfl huDt rfl rfl hCommNe
    hl0fP1 hl1fP1 hw2m1 hw3m1
    (ep4_s (nat_ne_self_add rfl) (ne_self_lt hltD))
    (ep4_s (nat_ne_add rfl) (ne_add_lt hltD 1))
    (ep4_s (ne_lt_add hltA 2) hD.ne_da.symm)
    (ep4_s (ne_lt_add hltA 2) hD.ne_da.symm)
  rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hcn0m2, hcn1m2, hcp0m2, hcp1m2, hnd2,
                   hl0cn0_2, hl1cn1_2, hcp0aD_2, hcp1aD_2, hcn0cp0_2, hcn0cp1_2, hcn1cp0_2, hcn1cp1_2, hkeep2⟩
  generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 (N + 2) dD).1 = net2 at *
  rw [hnid1] at hnid2 hcn0m2 hcn1m2 hcp0m2 hcp1m2 hl0cn0_2 hl1cn1_2 hcp0aD_2 hcp1aD_2 hcn0cp0_2 hcn0cp1_2 hcn1cp0_2 hcn1cp1_2
  simp only [Nat.add_assoc] at hnid2 hcn0m2 hcn1m2 hcp0m2 hcp1m2 hl0cn0_2 hl1cn1_2 hcp0aD_2 hcp1aD_2 hcn0cp0_2 hcn0cp1_2 hcn1cp0_2 hcn1cp1_2
  have hV2 : ValidNBH1StepLoop net1 (singleLoopCert hC1 hwLpLm1 hwLpLok) (N + 2) dD := by
    refine ValidNBH1StepLoop.dupComm _ uD _ hfu2 hfv2 hfm2 rfl huDt hCommNe (Or.inr ?_) (Or.inr ?_) (Or.inr ?_) (Or.inr ?_) <;>
      simp only [singleLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, eq_false (ne_add_lt hltLp 2), eq_false hlid_ne.2.1.symm, ↓reduceIte]
  have hkeep2_ex : ∀ e ∈ net1.wires, (∀ sl, e.src ≠ .node (N + 2) sl ∧ e.dst ≠ .node (N + 2) sl ∧ e.src ≠ .node dD sl ∧ e.dst ≠ .node dD sl) → e ∈ net2.wires :=
    fun e he h => hkeep2 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hl0m2 := hnd2 _ hl0m1 (nat_ne_self_add rfl) (ne_self_lt hltD)
  have hl1m2 := hnd2 _ hl1m1 (nat_ne_add rfl) (ne_add_lt hltD 1)
  have hfNm2 := hnd2 _ hfNm1 (nat_ne_add rfl) (ne_add_lt hltD 3)
  have huAm2 := hnd2 _ huAm1 (huAid ▸ ne_lt_add hltA 2) (huAid ▸ hD.ne_da.symm)
  have huLpm2 := hnd2 _ huLpm1 (huLpid ▸ ne_lt_add hltLp 2) (huLpid ▸ hlid_ne.2.1)
  have hl0w2 := hkeep2_ex _ hl0w1 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireDst_ne_add hC.wf hwf1m 2 sl,
    endpoint_ne_of_id_ne (ne_self_lt hltD), hdst1 dD (by simp) sl⟩)
  have hl1w2 := hkeep2_ex _ hl1w1 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwf2m 2 sl,
    endpoint_ne_of_id_ne (ne_add_lt hltD 1), hdst2 dD (by simp) sl⟩)
  have haDfN2 := hkeep2_ex _ haDfN1 (ep4_w (ne_lt_add hltA 2) (nat_ne_add rfl) hD.ne_da.symm (ne_add_lt hltD 3))
  have hfNl02 := hkeep2_ex _ hfNl01 (ep4_w (nat_ne_add rfl) (nat_ne_self_add rfl) (ne_add_lt hltD 3) (ne_self_lt hltD))
  have hfNl12 := hkeep2_ex _ hfNl11 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (ne_add_lt hltD 3) (ne_add_lt hltD 1))
  have hwLpLm2 := hkeep2_ex _ hwLpLm1 (ep4_w (ne_lt_add hltLp 2) (ne_lt_add hltLp 2) hlid_ne.2.1 hlid_ne.2.1)
  have hwLp0m2 := hkeep2_ex _ hwLp0m1 (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_add hltLp 2),
    nat_wireDst_ne_add hC.wf hwLp0m 2 sl, endpoint_ne_of_id_ne hlid_ne.2.1, hdstL dD (by simp) sl⟩)
  -- **STEP 3: `dupApp(cp0 = N+6, aD)`**
  let wA : PosHomeo := PosHomeo.comp PosHomeo.id w2
  have hwAid : PointwiseEq wA PosHomeo.id := pointwiseEq_comp_id (fun _ => rfl) hw2id
  have hS3 := step_dupApp_clean hC2 (N + 6) aD
    ⟨N + 6, .posTag .dupPos, uF.origin, PosHomeo.comp wFan wC, uF.baseJ, FanStep.dupCommP wC :: FanStep.dupLam w0 :: uF.tower⟩ uA
    ⟨.node (N + 6) .p0, .node aD .p0, wA⟩
    hcp0m2 huAm2 hcp0aD_2 rfl huAid rfl huAt rfl rfl
    hcn0cp0_2 hcn1cp0_2 hcp1aD_2 haDfN2
    (ep4_s (nat_ne_add rfl) (ne_add_lt hltA 4))
    (ep4_s (nat_ne_add rfl) (ne_add_lt hltA 5))
    (ep4_s (nat_ne_add rfl) (ne_add_lt hltA 7))
    (ep4_s (nat_ne_add rfl) (ne_add_lt hltA 3))
  rcases hS3 with ⟨hfu3, hfv3, hfm3, hpn3, hC3, hnid3, ha0m3, ha1m3, hfaNm3, hfaPm3, hnd3,
                   hcn0a0_3, hcn1a1_3, hcp1faN_3, hfaPfN_3, hfaNa0_3, hfaNa1_3, ha0faP_3, ha1faP_3, hkeep3⟩
  generalize hnet3 : (stepOpNet (fun _ => nativeBetaBridge) net2 (N + 6) aD).1 = net3 at *
  rw [hnid2] at hnid3 ha0m3 ha1m3 hfaNm3 hfaPm3 hcn0a0_3 hcn1a1_3 hcp1faN_3 hfaPfN_3 hfaNa0_3 hfaNa1_3 ha0faP_3 ha1faP_3
  simp only [Nat.add_assoc] at hnid3 ha0m3 ha1m3 hfaNm3 hfaPm3 hcn0a0_3 hcn1a1_3 hcp1faN_3 hfaPfN_3 hfaNa0_3 hfaNa1_3 ha0faP_3 ha1faP_3
  have hV3 : ValidNBH1StepLoop net2 (singleLoopCert hC2 hwLpLm2 hwLpLok) (N + 6) aD := by
    refine ValidNBH1StepLoop.dupApp _ uA _ hfu3 hfv3 hfm3 rfl huAt (Or.inr ?_) (Or.inr ?_) <;>
      simp only [singleLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, eq_false (ne_add_lt hltLp 6), ↓reduceIte]
  have hkeep3_ex : ∀ e ∈ net2.wires, (∀ sl, e.src ≠ .node (N + 6) sl ∧ e.dst ≠ .node (N + 6) sl ∧ e.src ≠ .node aD sl ∧ e.dst ≠ .node aD sl) → e ∈ net3.wires :=
    fun e he h => hkeep3 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hl0m3 := hnd3 _ hl0m2 (nat_ne_self_add rfl) (ne_self_lt hltA)
  have hl1m3 := hnd3 _ hl1m2 (nat_ne_add rfl) (ne_add_lt hltA 1)
  have hcn0m3 := hnd3 _ hcn0m2 (nat_ne_add rfl) (ne_add_lt hltA 4)
  have hcn1m3 := hnd3 _ hcn1m2 (nat_ne_add rfl) (ne_add_lt hltA 5)
  have hcp1m3 := hnd3 _ hcp1m2 (nat_ne_add rfl) (ne_add_lt hltA 7)
  have hfNm3 := hnd3 _ hfNm2 (nat_ne_add rfl) (ne_add_lt hltA 3)
  have huLpm3 := hnd3 _ huLpm2 (huLpid ▸ ne_lt_add hltLp 6) (huLpid ▸ hlid_ne.2.2.1)
  have hl0w3 := hkeep3_ex _ hl0w2 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireDst_ne_add hC.wf hwf1m 6 sl,
    endpoint_ne_of_id_ne (ne_self_lt hltA), hdst1 aD (by simp) sl⟩)
  have hl1w3 := hkeep3_ex _ hl1w2 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwf2m 6 sl,
    endpoint_ne_of_id_ne (ne_add_lt hltA 1), hdst2 aD (by simp) sl⟩)
  have hl0cn0_3 := hkeep3_ex _ hl0cn0_2 (ep4_w (nat_ne_self_add rfl) (nat_ne_add rfl) (ne_self_lt hltA) (ne_add_lt hltA 4))
  have hl1cn1_3 := hkeep3_ex _ hl1cn1_2 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (ne_add_lt hltA 1) (ne_add_lt hltA 5))
  have hcn0cp1_3 := hkeep3_ex _ hcn0cp1_2 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (ne_add_lt hltA 4) (ne_add_lt hltA 7))
  have hcn1cp1_3 := hkeep3_ex _ hcn1cp1_2 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (ne_add_lt hltA 5) (ne_add_lt hltA 7))
  have hfNl0_3 := hkeep3_ex _ hfNl02 (ep4_w (nat_ne_add rfl) (nat_ne_self_add rfl) (ne_add_lt hltA 3) (ne_self_lt hltA))
  have hfNl1_3 := hkeep3_ex _ hfNl12 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (ne_add_lt hltA 3) (ne_add_lt hltA 1))
  have hwLpLm3 := hkeep3_ex _ hwLpLm2 (ep4_w (ne_lt_add hltLp 6) (ne_lt_add hltLp 6) hlid_ne.2.2.1 hlid_ne.2.2.1)
  have hwLp0m3 := hkeep3_ex _ hwLp0m2 (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_add hltLp 6), nat_wireDst_ne_add hC.wf hwLp0m 6 sl,
    endpoint_ne_of_id_ne hlid_ne.2.2.1, hdstL aD (by simp) sl⟩)
  -- **STEP 4: `dupAnn(cp1 = N+7, faN = N+10)`** — emitting `some .ann`!
  let wAnn1 : PosHomeo := PosHomeo.comp (PosHomeo.comp PosHomeo.id w3) PosHomeo.id
  have hwAnn1_id : PointwiseEq wAnn1 PosHomeo.id := pointwiseEq_comp_id (pointwiseEq_comp_id (fun _ => rfl) hw3id) (fun _ => rfl)
  have hAnn1 : wAnn1.fwd ((PosHomeo.comp wFan wC).fwd PosRat.one) = (PosHomeo.comp (PosHomeo.comp wFan wC) wA).fwd PosRat.one := by
    rw [hwAnn1_id]; change (PosHomeo.comp wFan wC).fwd PosRat.one = wA.fwd ((PosHomeo.comp wFan wC).fwd PosRat.one)
    rw [hwAid]; rfl
  have hS4 := step_dupAnn_clean hC3 (N + 7) (N + 10)
    ⟨N + 7, .posTag .dupPos, uF.origin, PosHomeo.comp wFan wC, uF.baseJ, FanStep.dupCommP wC :: FanStep.dupLam w0 :: uF.tower⟩
    ⟨N + 10, .negTag .dupNeg, uF.origin, PosHomeo.comp (PosHomeo.comp wFan wC) wA, uF.baseJ, FanStep.dupCommP wA :: FanStep.dupCommP wC :: FanStep.dupLam w0 :: uF.tower⟩
    ⟨.node (N + 7) .p0, .node (N + 10) .p0, wAnn1⟩
    hcp1m3 hfaNm3 hcp1faN_3 rfl rfl rfl rfl rfl rfl hAnn1
    hcn0cp1_3 hcn1cp1_3 hfaNa0_3 hfaNa1_3
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
  rcases hS4 with ⟨hfu4, hfv4, hfm4, hpn4, hC4, hnid4, hnd4, hcn0a0p1_4, hcn1a1p1_4, hkeep4⟩
  generalize hnet4 : (stepOpNet (fun _ => nativeBetaBridge) net3 (N + 7) (N + 10)).1 = net4 at *
  rw [hnid3] at hnid4
  have hV4 : ValidNBH1StepLoop net3 (singleLoopCert hC3 hwLpLm3 hwLpLok) (N + 7) (N + 10) := by
    refine ValidNBH1StepLoop.dupAnn _ _ _ hfu4 hfv4 hfm4 rfl rfl hAnn1 (Or.inr ⟨?_, ?_⟩) (Or.inr ⟨?_, ?_⟩) <;>
      simp only [singleLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, eq_false (ne_add_lt hltLp 7), eq_false (ne_add_lt hltLp 10), ↓reduceIte]
  have hkeep4_ex : ∀ e ∈ net3.wires, (∀ sl, e.src ≠ .node (N + 7) sl ∧ e.dst ≠ .node (N + 7) sl ∧ e.src ≠ .node (N + 10) sl ∧ e.dst ≠ .node (N + 10) sl) → e ∈ net4.wires :=
    fun e he h => hkeep4 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hl0m4 := (hnd4 _).mpr ⟨hl0m3, nat_ne_self_add rfl, nat_ne_self_add rfl⟩
  have hl1m4 := (hnd4 _).mpr ⟨hl1m3, nat_ne_add rfl, nat_ne_add rfl⟩
  have hcn0m4 := (hnd4 _).mpr ⟨hcn0m3, nat_ne_add rfl, nat_ne_add rfl⟩
  have hcn1m4 := (hnd4 _).mpr ⟨hcn1m3, nat_ne_add rfl, nat_ne_add rfl⟩
  have ha0m4 := (hnd4 _).mpr ⟨ha0m3, nat_ne_add rfl, nat_ne_add rfl⟩
  have ha1m4 := (hnd4 _).mpr ⟨ha1m3, nat_ne_add rfl, nat_ne_add rfl⟩
  have hfaPm4 := (hnd4 _).mpr ⟨hfaPm3, nat_ne_add rfl, nat_ne_add rfl⟩
  have hfNm4 := (hnd4 _).mpr ⟨hfNm3, nat_ne_add rfl, nat_ne_add rfl⟩
  have huLpm4 := (hnd4 _).mpr ⟨huLpm3, huLpid ▸ ne_lt_add hltLp 7, huLpid ▸ ne_lt_add hltLp 10⟩
  have hl0w4 := hkeep4_ex _ hl0w3 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireDst_ne_add hC.wf hwf1m 7 sl,
    endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireDst_ne_add hC.wf hwf1m 10 sl⟩)
  have hl1w4 := hkeep4_ex _ hl1w3 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwf2m 7 sl,
    endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwf2m 10 sl⟩)
  have hl0cn0_4 := hkeep4_ex _ hl0cn0_3 (ep4_w (nat_ne_self_add rfl) (nat_ne_add rfl) (nat_ne_self_add rfl) (nat_ne_add rfl))
  have hl1cn1_4 := hkeep4_ex _ hl1cn1_3 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl))
  have hcn0a0_4 := hkeep4_ex _ hcn0a0_3 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl))
  have hcn1a1_4 := hkeep4_ex _ hcn1a1_3 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl))
  have hfaPfN_4 := hkeep4_ex _ hfaPfN_3 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl))
  have ha0faP_4 := hkeep4_ex _ ha0faP_3 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl))
  have ha1faP_4 := hkeep4_ex _ ha1faP_3 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl))
  have hfNl0_4 := hkeep4_ex _ hfNl0_3 (ep4_w (nat_ne_add rfl) (nat_ne_self_add rfl) (nat_ne_add rfl) (nat_ne_self_add rfl))
  have hfNl1_4 := hkeep4_ex _ hfNl1_3 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl))
  have hwLpLm4 := hkeep4_ex _ hwLpLm3 (ep4_w (ne_lt_add hltLp 7) (ne_lt_add hltLp 7) (ne_lt_add hltLp 10) (ne_lt_add hltLp 10))
  have hwLp0m4 := hkeep4_ex _ hwLp0m3 (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_add hltLp 7), nat_wireDst_ne_add hC.wf hwLp0m 7 sl,
    endpoint_ne_of_id_ne (ne_lt_add hltLp 10), nat_wireDst_ne_add hC.wf hwLp0m 10 sl⟩)
  -- **STEP 5: `dupAnn(faP = N+11, fN = N+3)`** — emitting `some .ann`!
  let wAnn2 : PosHomeo := PosHomeo.comp PosHomeo.id (PosHomeo.comp w4 PosHomeo.id)
  have hwAnn2_id : PointwiseEq wAnn2 PosHomeo.id := pointwiseEq_comp_id (fun _ => rfl) (pointwiseEq_comp_id hw4id (fun _ => rfl))
  have hAnn2 : wAnn2.fwd ((PosHomeo.comp (PosHomeo.comp wFan wC) wA).fwd PosRat.one) = wFan.fwd PosRat.one := by
    rw [hwAnn2_id]; change wA.fwd (wC.fwd (wFan.fwd PosRat.one)) = wFan.fwd PosRat.one
    rw [hwCid, hwAid]; rfl
  have hS5 := step_dupAnn_clean hC4 (N + 11) (N + 3)
    ⟨N + 11, .posTag .dupPos, uF.origin, PosHomeo.comp (PosHomeo.comp wFan wC) wA, uF.baseJ, FanStep.dupCommP wA :: FanStep.dupCommP wC :: FanStep.dupLam w0 :: uF.tower⟩
    ⟨N + 3, .negTag .dupNeg, uF.origin, wFan, uF.baseJ, FanStep.dupLam w0 :: uF.tower⟩
    ⟨.node (N + 11) .p0, .node (N + 3) .p0, wAnn2⟩
    hfaPm4 hfNm4 hfaPfN_4 rfl rfl rfl rfl rfl rfl hAnn2
    ha0faP_4 ha1faP_4 hfNl0_4 hfNl1_4
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
  rcases hS5 with ⟨hfu5, hfv5, hfm5, hpn5, hC5, hnid5, hnd5, ha0l0_5, ha1l1_5, hkeep5⟩
  generalize hnet5 : (stepOpNet (fun _ => nativeBetaBridge) net4 (N + 11) (N + 3)).1 = net5 at *
  rw [hnid4] at hnid5
  have hV5 : ValidNBH1StepLoop net4 (singleLoopCert hC4 hwLpLm4 hwLpLok) (N + 11) (N + 3) := by
    refine ValidNBH1StepLoop.dupAnn _ _ _ hfu5 hfv5 hfm5 rfl rfl hAnn2 (Or.inr ⟨?_, ?_⟩) (Or.inr ⟨?_, ?_⟩) <;>
      simp only [singleLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, eq_false (ne_add_lt hltLp 11), eq_false (ne_add_lt hltLp 3), ↓reduceIte]
  have hkeep5_ex : ∀ e ∈ net4.wires, (∀ sl, e.src ≠ .node (N + 11) sl ∧ e.dst ≠ .node (N + 11) sl ∧ e.src ≠ .node (N + 3) sl ∧ e.dst ≠ .node (N + 3) sl) → e ∈ net5.wires :=
    fun e he h => hkeep5 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hcnPt : (PosHomeo.comp uD.fanWire wC.inv).fwd PosRat.one = PosRat.one := by
    change wC.bwd uD.fanPt = PosRat.one; rw [pointwiseEq_bwd hwCid, huDfp]; rfl
  have hwLpLm5 := hkeep5_ex _ hwLpLm4 (ep4_w (ne_lt_add hltLp 11) (ne_lt_add hltLp 11) (ne_lt_add hltLp 3) (ne_lt_add hltLp 3))
  have hwLp0m5 := hkeep5_ex _ hwLp0m4 (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_add hltLp 11), nat_wireDst_ne_add hC.wf hwLp0m 11 sl,
    endpoint_ne_of_id_ne (ne_lt_add hltLp 3), nat_wireDst_ne_add hC.wf hwLp0m 3 sl⟩)
  -- Assemble final 5-step trace & both fresh `CleanDGadget`s!
  have hRun5 : runOpSched (fun _ => nativeBetaBridge) net
      [(lD, fk), (N + 2, dD), (N + 6, aD), (N + 7, N + 10), (N + 11, N + 3)] =
      (net5, [none, some .comm, none, some .ann, some .ann]) := by
    rw [runOpSched_step hnet1 hpn1, runOpSched_step hnet2 hpn2, runOpSched_step hnet3 hpn3,
        runOpSched_step hnet4 hpn4, runOpSched_step hnet5 hpn5]; rfl
  refine ⟨net5, hRun5, hC5, hnid5,
          validTrace_step hnet1 (singleLoopCert hC hwLpLm hwLpLok) hV1
            (validTrace_step hnet2 (singleLoopCert hC1 hwLpLm1 hwLpLok) hV2
              (validTrace_step hnet3 (singleLoopCert hC2 hwLpLm2 hwLpLok) hV3
                (validTrace_step hnet4 (singleLoopCert hC3 hwLpLm3 hwLpLok) hV4
                  (validTrace_step hnet5 (singleLoopCert hC4 hwLpLm4 hwLpLok) hV5
                    ⟨singleLoopCert hC5 hwLpLm5 hwLpLok⟩)))),
          ⟨nat_ne_self_add rfl, nat_ne_self_add rfl, nat_ne_add rfl,
           ⟨_, (hnd5 _).mpr ⟨hl0m4, nat_ne_self_add rfl, nat_ne_self_add rfl⟩, rfl, rfl⟩,
           ⟨_, (hnd5 _).mpr ⟨hcn0m4, nat_ne_add rfl, nat_ne_add rfl⟩, rfl, rfl, hcnPt⟩,
           ⟨_, (hnd5 _).mpr ⟨ha0m4, nat_ne_add rfl, nat_ne_add rfl⟩, rfl, rfl⟩,
           ⟨_, hkeep5_ex _ hl0w4 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireDst_ne_add hC.wf hwf1m 11 sl,
             endpoint_ne_of_id_ne (nat_ne_self_add rfl), nat_wireDst_ne_add hC.wf hwf1m 3 sl⟩)⟩,
           ⟨_, hkeep5_ex _ hl0cn0_4 (ep4_w (nat_ne_self_add rfl) (nat_ne_add rfl) (nat_ne_self_add rfl) (nat_ne_add rfl)),
            pointwiseEq_comp_id (fun _ => rfl) (fun _ => rfl)⟩,
           ⟨_, hkeep5_ex _ hcn0a0_4 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)),
            pointwiseEq_comp_id hwCid hwAid⟩,
           ⟨_, hkeep5_ex _ hcn0a0p1_4 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)),
            pointwiseEq_comp_id (pointwiseEq_comp_id hwCid hwAnn1_id) (fun _ => rfl)⟩,
           ⟨_, ha0l0_5, pointwiseEq_comp_id (pointwiseEq_comp_id (fun _ => rfl) hwAnn2_id) (fun _ => rfl)⟩⟩,
          ⟨nat_ne_add rfl, nat_ne_add rfl, nat_ne_add rfl,
           ⟨_, (hnd5 _).mpr ⟨hl1m4, nat_ne_add rfl, nat_ne_add rfl⟩, rfl, rfl⟩,
           ⟨_, (hnd5 _).mpr ⟨hcn1m4, nat_ne_add rfl, nat_ne_add rfl⟩, rfl, rfl, hcnPt⟩,
           ⟨_, (hnd5 _).mpr ⟨ha1m4, nat_ne_add rfl, nat_ne_add rfl⟩, rfl, rfl⟩,
           ⟨_, hkeep5_ex _ hl1w4 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwf2m 11 sl,
             endpoint_ne_of_id_ne (nat_ne_add rfl), nat_wireDst_ne_add hC.wf hwf2m 3 sl⟩)⟩,
           ⟨_, hkeep5_ex _ hl1cn1_4 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)),
            pointwiseEq_comp_id (fun _ => rfl) (fun _ => rfl)⟩,
           ⟨_, hkeep5_ex _ hcn1a1_4 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)),
            pointwiseEq_comp_id hwCid hwAid⟩,
           ⟨_, hkeep5_ex _ hcn1a1p1_4 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)),
            pointwiseEq_comp_id (pointwiseEq_comp_id hwCid hwAnn1_id) (fun _ => rfl)⟩,
           ⟨_, ha1l1_5, pointwiseEq_comp_id (pointwiseEq_comp_id (fun _ => rfl) hwAnn2_id) (fun _ => rfl)⟩⟩,
          ⟨⟨uLp, (hnd5 _).mpr ⟨huLpm4, huLpid ▸ ne_lt_add hltLp 11, huLpid ▸ ne_lt_add hltLp 3⟩, huLpid, huLpt⟩,
           ⟨wLp0, hwLp0m5⟩, ⟨wLpL, hwLpLm5, hwLpLok⟩⟩,
          fun nd hnd h1 h2 h3 h4 =>
            let hlt := hC.wf.idLt nd hnd
            (hnd5 nd).mpr ⟨(hnd4 nd).mpr ⟨hnd3 nd (hnd2 nd (hnd1 nd hnd h1 h4) (ne_lt_add hlt 2) h2) (ne_lt_add hlt 6) h3, ne_lt_add hlt 7, ne_lt_add hlt 10⟩, ne_lt_add hlt 11, ne_lt_add hlt 3⟩,
          fun e he hne =>
            let hlt := hC.wf.wireLt e he
            let h1 := hkeep1_ex e he hne
            let h2 := hkeep2_ex e h1 (fun sl => ⟨nat_wireLt_src_ne_add hlt 2 sl, nat_wireLt_dst_ne_add hlt 2 sl,
              (hne dD (by simp) sl).1, (hne dD (by simp) sl).2⟩)
            let h3 := hkeep3_ex e h2 (fun sl => ⟨nat_wireLt_src_ne_add hlt 6 sl, nat_wireLt_dst_ne_add hlt 6 sl,
              (hne aD (by simp) sl).1, (hne aD (by simp) sl).2⟩)
            let h4 := hkeep4_ex e h3 (fun sl => ⟨nat_wireLt_src_ne_add hlt 7 sl, nat_wireLt_dst_ne_add hlt 7 sl,
              nat_wireLt_src_ne_add hlt 10 sl, nat_wireLt_dst_ne_add hlt 10 sl⟩)
            hkeep5_ex e h4 (fun sl => ⟨nat_wireLt_src_ne_add hlt 11 sl, nat_wireLt_dst_ne_add hlt 11 sl,
              nat_wireLt_src_ne_add hlt 3 sl, nat_wireLt_dst_ne_add hlt 3 sl⟩)⟩

/-- **MACRO 2 (`macro_applyD_to_loop_step4`)**: Evaluates `D_j M_loop` through spine `app` `aOut` in
    **4 exact steps (`beta(offSpine) → dupLoopLam → dupLoopAnn → offLoopBeta`)**, emitting
    `[none, none, some .ann, none]`, producing a fresh `CleanLoopGadget` at `net.nextId + 1` wired
    to `nextDst` (where `aOut.p2` pointed!), and preserving ALL untouched nodes & wires! -/
private theorem macro_applyD_to_loop_step4 {net : OpNet} (hC : CleanOpState net)
    {lD dD aD aOut lid : Nat} {nextDst : PortEndpoint}
    (hD : CleanDGadget net lD dD aD (.node aOut .p0))
    (hLoop : CleanLoopGadget net lid (.node aOut .p1))
    (hAOut : ∃ uO ∈ net.nodes, uO.id = aOut ∧ uO.tag = .negTag .app)
    (hAOut2 : ∃ wOut : PosHomeo, ⟨.node aOut .p2, nextDst, wOut⟩ ∈ net.wires)
    (haOut_ne : aOut ≠ lD ∧ aOut ≠ dD ∧ aOut ≠ aD)
    (hlid_ne : lid ≠ lD ∧ lid ≠ dD ∧ lid ≠ aD ∧ lid ≠ aOut)
    (hnext : ∀ id ∈ [lD, dD, aD, aOut, lid], ∀ sl, nextDst ≠ .node id sl) :
    let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
    let sched : List (Nat × Nat) := [(lD, aOut), (lid, dD), (fP, fN), (l0, aD)]
    ∃ net' : OpNet,
      runOpSched (fun _ => nativeBetaBridge) net sched = (net', [none, none, some .ann, none]) ∧
      CleanOpState net' ∧ net'.nextId = net.nextId + 4 ∧
      ValidNBH1LoopTrace net sched ∧
      CleanLoopGadget net' l1 nextDst ∧
      (∀ nd ∈ net.nodes, nd.id ≠ lD → nd.id ≠ dD → nd.id ≠ aD → nd.id ≠ aOut → nd.id ≠ lid → nd ∈ net'.nodes) ∧
      (∀ e ∈ net.wires, (∀ id ∈ [lD, dD, aD, aOut, lid], ∀ sl, e.src ≠ .node id sl ∧ e.dst ≠ .node id sl) →
        e ∈ net'.wires) := by
  obtain ⟨uL, huLm, huLid, huLt⟩ := hD.hasL
  obtain ⟨uD, huDm, huDid, huDt, huDfp⟩ := hD.hasD
  obtain ⟨uA, huAm, huAid, huAt⟩ := hD.hasA
  obtain ⟨w0, hw0m⟩ := hD.hasW0
  obtain ⟨w1, hw1m, _⟩ := hD.hasW1
  obtain ⟨w2, hw2m, _⟩ := hD.hasW2
  obtain ⟨w3, hw3m, _⟩ := hD.hasW3
  obtain ⟨w4, hw4m, _⟩ := hD.hasW4
  obtain ⟨uO, huOm, huOid, huOt⟩ := hAOut
  obtain ⟨wOut, hwOutm⟩ := hAOut2
  obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop.hasL
  obtain ⟨wLp0, hwLp0m⟩ := hLoop.hasW0
  obtain ⟨wLpL, hwLpLm, hwLpLok⟩ := hLoop.hasWL
  have hltD : dD < net.nextId := huDid ▸ hC.wf.idLt uD huDm
  have hltA : aD < net.nextId := huAid ▸ hC.wf.idLt uA huAm
  have hltLp : lid < net.nextId := huLpid ▸ hC.wf.idLt uLp huLpm
  let N := net.nextId
  -- **STEP 1: `beta(lD, aOut)` (`offSpine`)**
  have hS1 := step_beta_clean hC lD aOut uL uO ⟨.node lD .p0, .node aOut .p0, w0⟩
    huLm huOm hw0m huLid huOid huLt huOt rfl rfl hw1m hw4m hwLp0m hwOutm
    (ep4_s hD.ne_ld.symm haOut_ne.2.1.symm)
    (ep4_s hD.ne_la.symm haOut_ne.2.2.symm)
    (ep4_s hlid_ne.1 hlid_ne.2.2.2)
    ⟨hnext lD (by simp) .p1, hnext lD (by simp) .p2, hnext aOut (by simp) .p1, hnext aOut (by simp) .p2⟩
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hnd1, hlpdD1, haDnext1, hkeep1⟩
  generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net lD aOut).1 = net1 at *
  have hV1 : ValidNBH1StepLoop net (singleLoopCert hC hwLpLm hwLpLok) lD aOut := by
    refine ValidNBH1StepLoop.offSpine uL uO _ hfu1 hfv1 hfm1 (Or.inr (Or.inr ⟨huLt, huOt⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, hlid_ne.1.symm, hlid_ne.2.2.2.symm]
  have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node lD sl ∧ e.dst ≠ .node lD sl ∧ e.src ≠ .node aOut sl ∧ e.dst ≠ .node aOut sl) → e ∈ net1.wires :=
    fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have huDm1 := (hnd1 uD).mpr ⟨huDm, huDid ▸ hD.ne_ld.symm, huDid ▸ haOut_ne.2.1.symm⟩
  have huAm1 := (hnd1 uA).mpr ⟨huAm, huAid ▸ hD.ne_la.symm, huAid ▸ haOut_ne.2.2.symm⟩
  have huLpm1 := (hnd1 uLp).mpr ⟨huLpm, huLpid ▸ hlid_ne.1, huLpid ▸ hlid_ne.2.2.2⟩
  have hw2m1 := hkeep1_ex _ hw2m (ep4_w hD.ne_ld.symm hD.ne_la.symm haOut_ne.2.1.symm haOut_ne.2.2.symm)
  have hw3m1 := hkeep1_ex _ hw3m (ep4_w hD.ne_ld.symm hD.ne_la.symm haOut_ne.2.1.symm haOut_ne.2.2.symm)
  have hwLpLm1 := hkeep1_ex _ hwLpLm (ep4_w hlid_ne.1 hlid_ne.1 hlid_ne.2.2.2 hlid_ne.2.2.2)
  -- **STEP 2: `dupLoopLam(lid, dD)`**
  let wM2 := PosHomeo.comp wLp0 (PosHomeo.comp (nativeBetaBridge w0).inv w1)
  have hS2 := step_dupLoopLam_clean hC1 lid dD uLp uD ⟨.node lid .p0, .node dD .p0, wM2⟩
    huLpm1 huDm1 hlpdD1 huLpid huDid huLpt huDt rfl rfl hwLpLm1 hw2m1 hw3m1
    (ep4_s hlid_ne.2.2.1.symm hD.ne_da.symm)
    (ep4_s hlid_ne.2.2.1.symm hD.ne_da.symm)
  rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hl0m2, hl1m2, hfPm2, hfNm2, hnd2,
                   hl0aD_2, hl1aD_2, hfPfN_2, hl0fP_2, hl1fP_2, hfNl0_2, hfNl1_2, hkeep2⟩
  generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 lid dD).1 = net2 at *
  rw [hnid1] at hnid2 hl0m2 hl1m2 hfPm2 hfNm2 hl0aD_2 hl1aD_2 hfPfN_2 hl0fP_2 hl1fP_2 hfNl0_2 hfNl1_2
  have hV2 : ValidNBH1StepLoop net1 (singleLoopCert hC1 hwLpLm1 hwLpLok) lid dD := by
    refine ValidNBH1StepLoop.dupLoopLam uLp uD _ hfu2 hfv2 hfm2 huLpt huDt
      (by simp [singleLoopCert]) (by simp [singleLoopCert]) (Or.inr ?_) (Or.inr ?_) <;>
      simp [singleLoopCert, hlid_ne.2.1.symm]
  have hkeep2_ex : ∀ e ∈ net1.wires, (∀ sl, e.src ≠ .node lid sl ∧ e.dst ≠ .node lid sl ∧ e.src ≠ .node dD sl ∧ e.dst ≠ .node dD sl) → e ∈ net2.wires :=
    fun e he h => hkeep2 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have huAm2 := hnd2 uA huAm1 (huAid ▸ hlid_ne.2.2.1.symm) (huAid ▸ hD.ne_da.symm)
  have haDnext2 := hkeep2_ex _ haDnext1 (fun sl => ⟨endpoint_ne_of_id_ne hlid_ne.2.2.1.symm, hnext lid (by simp) sl,
    endpoint_ne_of_id_ne hD.ne_da.symm, hnext dD (by simp) sl⟩)
  -- **STEP 3: `dupLoopAnn(fP = N+2, fN = N+3)`** — automatic annihilation via `FixesGeOne wLpL`!
  let wFan := dupLamFan uD.fanWire wM2
  let wLoopMid := PosHomeo.comp (PosHomeo.comp PosHomeo.id wLpL) PosHomeo.id
  have hwLoopMidOk : H1Ok wLoopMid := h1Ok_comp_id_lr hwLpLok
  have hAnn3 : wLoopMid.fwd (wFan.fwd PosRat.one) = wFan.fwd PosRat.one := by
    have hfp : wFan.fwd PosRat.one = PosRat.addNat 1 (wM2.bwd uD.fanPt) := by
      change (liftHomeo (PosHomeo.comp uD.fanWire wM2.inv)).fwd (genx.fwd PosRat.one) = _
      rw [genx_eval_ge_one (PosRat.le_refl _), liftHomeo_eval_addNat_one]; rfl
    exact hwLoopMidOk.1 (wFan.fwd PosRat.one) (hfp ▸ PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
  have hS3 := step_dupAnn_clean hC2 (N + 2) (N + 3)
    ⟨N + 2, .posTag .dupPos, uD.origin, wFan, uD.baseJ, FanStep.dupLam wM2 :: uD.tower⟩
    ⟨N + 3, .negTag .dupNeg, uD.origin, wFan, uD.baseJ, FanStep.dupLam wM2 :: uD.tower⟩
    ⟨.node (N + 2) .p0, .node (N + 3) .p0, wLoopMid⟩
    hfPm2 hfNm2 hfPfN_2 rfl rfl rfl rfl rfl rfl hAnn3
    hl0fP_2 hl1fP_2 hfNl0_2 hfNl1_2
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
  rcases hS3 with ⟨hfu3, hfv3, hfm3, hpn3, hC3, hnid3, hnd3, hl0loop3, hl1loop3, hkeep3⟩
  generalize hnet3 : (stepOpNet (fun _ => nativeBetaBridge) net2 (N + 2) (N + 3)).1 = net3 at *
  rw [hnid2] at hnid3
  let Csplit := splitLoopCert (lid := lid) hC2
    (nat_ne_self_add rfl) (nat_ne_self_add rfl) (nat_ne_self_add rfl)
    (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl)
    hfPfN_2 hwLoopMidOk hl0fP_2 hl1fP_2 hfNl0_2 hfNl1_2
  have hV3 : ValidNBH1StepLoop net2 Csplit (N + 2) (N + 3) := by
    refine ValidNBH1StepLoop.dupLoopAnn _ _ _ lid N (N + 1) hfu3 hfv3 hfm3 rfl rfl hAnn3 ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [Csplit, splitLoopCert, N, true_or, ↓reduceIte]
    · simp only [Csplit, splitLoopCert, N, or_true, ↓reduceIte]
    · simp only [Csplit, splitLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, or_true, true_or, ↓reduceIte]
    · simp only [Csplit, splitLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, or_true, ↓reduceIte]
    · simp only [Csplit, splitLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, or_true,
        eq_false (nat_ne_add_self rfl : net.nextId + 2 ≠ net.nextId), eq_false (nat_ne_add rfl : net.nextId + 2 ≠ net.nextId + 3),
        eq_false (nat_ne_add rfl : net.nextId + 2 ≠ net.nextId + 1), ↓reduceIte]
    · simp only [Csplit, splitLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, or_true,
        eq_false (nat_ne_add_self rfl : net.nextId + 3 ≠ net.nextId), eq_false (nat_ne_add rfl : net.nextId + 3 ≠ net.nextId + 2),
        eq_false (nat_ne_add rfl : net.nextId + 3 ≠ net.nextId + 1), ↓reduceIte]
  have hkeep3_ex : ∀ e ∈ net2.wires, (∀ sl, e.src ≠ .node (N + 2) sl ∧ e.dst ≠ .node (N + 2) sl ∧ e.src ≠ .node (N + 3) sl ∧ e.dst ≠ .node (N + 3) sl) → e ∈ net3.wires :=
    fun e he h => hkeep3 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hl0m3 := (hnd3 _).mpr ⟨hl0m2, nat_ne_self_add rfl, nat_ne_self_add rfl⟩
  have hl1m3 := (hnd3 _).mpr ⟨hl1m2, nat_ne_add rfl, nat_ne_add rfl⟩
  have huAm3 := (hnd3 _).mpr ⟨huAm2, huAid ▸ ne_lt_add hltA 2, huAid ▸ ne_lt_add hltA 3⟩
  have hl0aD_3 := hkeep3_ex _ hl0aD_2 (ep4_w (nat_ne_self_add rfl) (ne_lt_add hltA 2) (nat_ne_self_add rfl) (ne_lt_add hltA 3))
  have hl1aD_3 := hkeep3_ex _ hl1aD_2 (ep4_w (nat_ne_add rfl) (ne_lt_add hltA 2) (nat_ne_add rfl) (ne_lt_add hltA 3))
  have haDnext3 := hkeep3_ex _ haDnext2 (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_add hltA 2), nat_wireDst_ne_add hC.wf hwOutm 2 sl,
    endpoint_ne_of_id_ne (ne_lt_add hltA 3), nat_wireDst_ne_add hC.wf hwOutm 3 sl⟩)
  -- **STEP 4: `offLoopBeta(l0 = N, aD)`** — consumes `l0` and `aD`, wiring `l1.p0 → nextDst`!
  have hwLoopFinalOk : H1Ok (PosHomeo.comp (PosHomeo.comp PosHomeo.id wLoopMid) PosHomeo.id) :=
    h1Ok_comp_id_lr hwLoopMidOk
  have hS4 := step_loopBeta_clean hC3 N aD
    ⟨N, .posTag .lam, 0, PosHomeo.id, 0, []⟩ uA
    ⟨.node N .p0, .node aD .p0, PosHomeo.comp wM2 w2⟩
    hl0m3 huAm3 hl0aD_3 rfl huAid rfl huAt rfl rfl hl0loop3 hl1aD_3 haDnext3
    (ep4_s (nat_ne_add_self rfl) (ne_add_lt hltA 1))
    ⟨nat_wireDst_ne_self hC.wf hwOutm .p1, nat_wireDst_ne_self hC.wf hwOutm .p2,
     hnext aD (by simp) .p1, hnext aD (by simp) .p2⟩
  rcases hS4 with ⟨hfu4, hfv4, hfm4, hpn4, hC4, hnid4, hnd4, ⟨wOutF, hl1next4⟩, hkeep4⟩
  generalize hnet4 : (stepOpNet (fun _ => nativeBetaBridge) net3 N aD).1 = net4 at *
  rw [hnid3] at hnid4
  let Ctwo := twoLoopCert hC3 (nat_ne_self_add rfl : N ≠ N + 1) hl0loop3 hwLoopFinalOk hl1loop3 hwLoopFinalOk
  have hV4 : ValidNBH1StepLoop net3 Ctwo N aD := by
    refine ValidNBH1StepLoop.offLoopBeta ⟨N, .posTag .lam, 0, PosHomeo.id, 0, []⟩ uA ⟨.node N .p0, .node aD .p0, PosHomeo.comp wM2 w2⟩ hfu4 hfv4 hfm4 rfl huAt
      (by simp only [Ctwo, twoLoopCert, N, true_or, ↓reduceIte])
      (by simp only [Ctwo, twoLoopCert, N, or_true, ↓reduceIte])
      (by simp only [Ctwo, twoLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
          eq_false (ne_lt_self hltA), eq_false (ne_lt_add hltA 1), ↓reduceIte])
      (by simp only [Ctwo, twoLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
          eq_false (ne_lt_self hltA), eq_false (ne_lt_add hltA 1), ↓reduceIte]) ?_
    intro ep h1 h2
    simp only [Ctwo, twoLoopCert, h1, h2, or_self, ↓reduceIte]
    split; · intro hc; cases hc
    · intro hc; cases hc
  have hkeep4_ex : ∀ e ∈ net3.wires, (∀ sl, e.src ≠ .node N sl ∧ e.dst ≠ .node N sl ∧ e.src ≠ .node aD sl ∧ e.dst ≠ .node aD sl) → e ∈ net4.wires :=
    fun e he h => hkeep4 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hl1loop4 := hkeep4_ex _ hl1loop3 (ep4_w (nat_ne_add_self rfl) (nat_ne_add_self rfl) (ne_add_lt hltA 1) (ne_add_lt hltA 1))
  have hRun4 : runOpSched (fun _ => nativeBetaBridge) net [(lD, aOut), (lid, dD), (N + 2, N + 3), (N, aD)] =
      (net4, [none, none, some .ann, none]) := by
    rw [runOpSched_step hnet1 hpn1, runOpSched_step hnet2 hpn2, runOpSched_step hnet3 hpn3, runOpSched_step hnet4 hpn4]; rfl
  refine ⟨net4, hRun4, hC4, hnid4,
          validTrace_step hnet1 (singleLoopCert hC hwLpLm hwLpLok) hV1
            (validTrace_step hnet2 (singleLoopCert hC1 hwLpLm1 hwLpLok) hV2
              (validTrace_step hnet3 Csplit hV3
                (validTrace_step hnet4 Ctwo hV4
                  ⟨singleLoopCert hC4 hl1loop4 hwLoopFinalOk⟩))),
          ⟨⟨_, (hnd4 _).mpr ⟨hl1m3, nat_ne_add_self rfl, ne_add_lt hltA 1⟩, rfl, rfl⟩,
           ⟨wOutF, hl1next4⟩, ⟨_, hl1loop4, hwLoopFinalOk⟩⟩,
          fun nd hnd h1 h2 h3 h4 h5 =>
            let hlt := hC.wf.idLt nd hnd
            (hnd4 nd).mpr ⟨(hnd3 nd).mpr ⟨hnd2 nd ((hnd1 nd).mpr ⟨hnd, h1, h4⟩) h5 h2, ne_lt_add hlt 2, ne_lt_add hlt 3⟩, ne_lt_self hlt, h3⟩,
          fun e he hne =>
            let hlt := hC.wf.wireLt e he
            let h1 := hkeep1_ex e he (fun sl => ⟨(hne lD (by simp) sl).1, (hne lD (by simp) sl).2, (hne aOut (by simp) sl).1, (hne aOut (by simp) sl).2⟩)
            let h2 := hkeep2_ex e h1 (fun sl => ⟨(hne lid (by simp) sl).1, (hne lid (by simp) sl).2, (hne dD (by simp) sl).1, (hne dD (by simp) sl).2⟩)
            let h3 := hkeep3_ex e h2 (fun sl => ⟨nat_wireLt_src_ne_add hlt 2 sl, nat_wireLt_dst_ne_add hlt 2 sl,
              nat_wireLt_src_ne_add hlt 3 sl, nat_wireLt_dst_ne_add hlt 3 sl⟩)
            hkeep4_ex e h3 (fun sl => ⟨nat_wireLt_src_ne_self hlt sl, nat_wireLt_dst_ne_self hlt sl,
              (hne aD (by simp) sl).1, (hne aD (by simp) sl).2⟩)⟩

/-- **MACRO 3 (`macro_reduceKXI_step4`)**: Reduces a compiled 7-node `λx. K x I` gadget at IDs `b..b+6`
    (wired `b.p0 → dst`) in **4 exact steps (`varPassBeta → doubleShiftDiscardBeta → lam-eraNeg → eraPos-eraNeg`)**
    into a clean `CleanLoopGadget res.1 b dst`, emitting `[none, none, none, none]` and preserving ALL
    untouched nodes & wires! -/
private theorem macro_reduceKXI_step4 {net : OpNet} (hC : CleanOpState net) (b : Nat) {dst : PortEndpoint}
    (hb0 : (⟨b, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes)
    (hb1 : (⟨b + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes)
    (hb2 : (⟨b + 2, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes)
    (hb3 : (⟨b + 3, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes)
    (hb4 : (⟨b + 4, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes)
    (hb5 : (⟨b + 5, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes)
    (hb6 : (⟨b + 6, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes)
    (hw0 : ⟨.node b .p0, dst, PosHomeo.id⟩ ∈ net.wires)
    (hw1 : ⟨.node b .p1, .node (b + 2) .p1, PosHomeo.id⟩ ∈ net.wires)
    (hw2 : ⟨.node (b + 1) .p2, .node b .p2, PosHomeo.id⟩ ∈ net.wires)
    (hw3 : ⟨.node (b + 2) .p2, .node (b + 1) .p0, PosHomeo.id⟩ ∈ net.wires)
    (hw4 : ⟨.node (b + 6) .p0, .node (b + 1) .p1, PosHomeo.id⟩ ∈ net.wires)
    (hw5 : ⟨.node (b + 3) .p0, .node (b + 2) .p0, PosHomeo.id⟩ ∈ net.wires)
    (hw6 : ⟨.node (b + 4) .p0, .node (b + 3) .p2, PosHomeo.id⟩ ∈ net.wires)
    (hw7 : ⟨.node (b + 3) .p1, .node (b + 4) .p2, iterateHomeo genx 1⟩ ∈ net.wires)
    (hw8 : ⟨.node (b + 4) .p1, .node (b + 5) .p0, PosHomeo.id⟩ ∈ net.wires)
    (hw9 : ⟨.node (b + 6) .p1, .node (b + 6) .p2, PosHomeo.id⟩ ∈ net.wires)
    (hnoB5 : ∀ e ∈ net.wires, e.src ≠ .node (b + 5) .p1 ∧ e.dst ≠ .node (b + 5) .p1 ∧ e.src ≠ .node (b + 5) .p2 ∧ e.dst ≠ .node (b + 5) .p2)
    (hdst : ∀ k : Nat, k < 7 → ∀ sl, dst ≠ .node (b + k) sl) :
    let sched : List (Nat × Nat) := [(b + 3, b + 2), (b + 4, b + 1), (b + 6, b + 5), (net.nextId, net.nextId + 1)]
    ∃ net' : OpNet,
      runOpSched (fun _ => nativeBetaBridge) net sched = (net', [none, none, none, none]) ∧
      CleanOpState net' ∧ net'.nextId = net.nextId + 2 ∧
      ValidNBH1LoopTrace net sched ∧
      CleanLoopGadget net' b dst ∧
      (∀ nd ∈ net.nodes, (∀ k : Nat, 1 ≤ k → k < 7 → nd.id ≠ b + k) → nd ∈ net'.nodes) ∧
      (∀ e ∈ net.wires, (∀ k : Nat, 1 ≤ k → k < 7 → ∀ sl, e.src ≠ .node (b + k) sl ∧ e.dst ≠ .node (b + k) sl) →
        e.src ≠ .node b .p1 → e.dst ≠ .node b .p1 → e.src ≠ .node b .p2 → e.dst ≠ .node b .p2 →
        e ∈ net'.wires) := by
  have hlt6 : b + 6 < net.nextId := hC.wf.idLt _ hb6
  let N := net.nextId
  -- **STEP K1: `varPassBeta(b+3, b+2)`**
  have hS1 := step_beta_clean hC (b + 3) (b + 2) _ _ ⟨.node (b + 3) .p0, .node (b + 2) .p0, PosHomeo.id⟩
    hb3 hb2 hw5 rfl rfl rfl rfl rfl rfl hw7 hw6 hw1 hw3
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC1, hnid1, hnd1, hb0b4_1, hb4b1_1, hkeep1⟩
  generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net (b + 3) (b + 2)).1 = net1 at *
  let C1 := kxiStep1Cert hC b hw1 hw7 hw2
  have hV1 : ValidNBH1StepLoop net C1 (b + 3) (b + 2) := by
    refine ValidNBH1StepLoop.varPassBeta _ _ _ PosHomeo.id hfu1 hfv1 hfm1 rfl rfl ?_ ?_ ?_ ?_
    · simp only [C1, kxiStep1Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_true, true_or, ↓reduceIte]
    · simp only [C1, kxiStep1Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (nat_ne_add_self rfl : b + 3 ≠ b), eq_false (nat_ne_add rfl : b + 3 ≠ b + 2), ↓reduceIte]
    · simp only [C1, kxiStep1Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (nat_ne_add rfl : b + 3 ≠ b + 1), eq_false (nat_ne_add_self rfl : b + 3 ≠ b),
        eq_false (nat_ne_add rfl : b + 3 ≠ b + 4), ↓reduceIte]
    · simp only [C1, kxiStep1Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (nat_ne_add rfl : b + 2 ≠ b + 1), eq_false (nat_ne_add_self rfl : b + 2 ≠ b),
        eq_false (nat_ne_add rfl : b + 2 ≠ b + 4), ↓reduceIte]
  have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node (b + 3) sl ∧ e.dst ≠ .node (b + 3) sl ∧ e.src ≠ .node (b + 2) sl ∧ e.dst ≠ .node (b + 2) sl) → e ∈ net1.wires :=
    fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hb0_1 := (hnd1 _).mpr ⟨hb0, nat_ne_self_add rfl, nat_ne_self_add rfl⟩
  have hb1_1 := (hnd1 _).mpr ⟨hb1, nat_ne_add rfl, nat_ne_add rfl⟩
  have hb4_1 := (hnd1 _).mpr ⟨hb4, nat_ne_add rfl, nat_ne_add rfl⟩
  have hb5_1 := (hnd1 _).mpr ⟨hb5, nat_ne_add rfl, nat_ne_add rfl⟩
  have hb6_1 := (hnd1 _).mpr ⟨hb6, nat_ne_add rfl, nat_ne_add rfl⟩
  have hw0_1 := hkeep1_ex _ hw0 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), hdst 3 (nat_lt_c rfl) sl, endpoint_ne_of_id_ne (nat_ne_self_add rfl), hdst 2 (nat_lt_c rfl) sl⟩)
  have hw2_1 := hkeep1_ex _ hw2 (ep4_w (nat_ne_add rfl) (nat_ne_self_add rfl) (nat_ne_add rfl) (nat_ne_self_add rfl))
  have hw4_1 := hkeep1_ex _ hw4 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl))
  have hw8_1 := hkeep1_ex _ hw8 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl))
  have hw9_1 := hkeep1_ex _ hw9 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl))
  -- Check weights after Step K1:
  let wArg := PosHomeo.comp PosHomeo.id (PosHomeo.comp (nativeBetaBridge PosHomeo.id).inv (iterateHomeo genx 1))
  let wK2 := PosHomeo.comp (PosHomeo.comp PosHomeo.id (nativeBetaBridge PosHomeo.id)) PosHomeo.id
  have hwArg_eq : PointwiseEq wArg (iterateHomeo genx 2) := fun t => by
    change genx.fwd ((nativeBetaBridge PosHomeo.id).bwd t) = genx.fwd (genx.fwd t)
    rw [pointwiseEq_bwd nativeBetaBridge_id_eq_genX t]; rfl
  have hwK2_eq : PointwiseEq wK2 genX := fun t => nativeBetaBridge_id_eq_genX t
  -- **STEP K2: `doubleShiftDiscardBeta(b+4, b+1)`**
  have hS2 := step_beta_clean hC1 (b + 4) (b + 1) _ _ ⟨.node (b + 4) .p0, .node (b + 1) .p0, wK2⟩
    hb4_1 hb1_1 hb4b1_1 rfl rfl rfl rfl rfl rfl hw8_1 hb0b4_1 hw4_1 hw2_1
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl))
    (ep4_s (nat_ne_add rfl) (nat_ne_add rfl))
    (ep4_s (nat_ne_self_add rfl) (nat_ne_self_add rfl))
  rcases hS2 with ⟨hfu2, hfv2, hfm2, hpn2, hC2, hnid2, hnd2, hb6b5_2, hb0loop_2, hkeep2⟩
  generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 (b + 4) (b + 1)).1 = net2 at *
  rw [hnid1] at hnid2
  let C2 := kxiStep2Cert hC1 b hwArg_eq hb0b4_1 hw2_1
  have hV2 : ValidNBH1StepLoop net1 C2 (b + 4) (b + 1) := by
    refine ValidNBH1StepLoop.doubleShiftDiscardBeta _ _ _ hfu2 hfv2 hfm2 rfl rfl hwK2_eq ?_ ?_ ?_ ?_
    · simp only [C2, kxiStep2Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (nat_ne_add_self rfl : b + 4 ≠ b), ↓reduceIte]
    · simp only [C2, kxiStep2Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (nat_ne_add_self rfl : b + 1 ≠ b), ↓reduceIte]
    · simp only [C2, kxiStep2Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (nat_ne_add rfl : b + 4 ≠ b + 1), eq_false (nat_ne_add_self rfl : b + 4 ≠ b), ↓reduceIte]
    · simp only [C2, kxiStep2Cert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_true, true_or, ↓reduceIte]
  have hkeep2_ex : ∀ e ∈ net1.wires, (∀ sl, e.src ≠ .node (b + 4) sl ∧ e.dst ≠ .node (b + 4) sl ∧ e.src ≠ .node (b + 1) sl ∧ e.dst ≠ .node (b + 1) sl) → e ∈ net2.wires :=
    fun e he h => hkeep2 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hb0_2 := (hnd2 _).mpr ⟨hb0_1, nat_ne_self_add rfl, nat_ne_self_add rfl⟩
  have hb5_2 := (hnd2 _).mpr ⟨hb5_1, nat_ne_add rfl, nat_ne_add rfl⟩
  have hb6_2 := (hnd2 _).mpr ⟨hb6_1, nat_ne_add rfl, nat_ne_add rfl⟩
  have hw0_2 := hkeep2_ex _ hw0_1 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), hdst 4 (nat_lt_c rfl) sl, endpoint_ne_of_id_ne (nat_ne_self_add rfl), hdst 1 (nat_lt_c rfl) sl⟩)
  have hw9_2 := hkeep2_ex _ hw9_1 (ep4_w (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl) (nat_ne_add rfl))
  -- Prove `b0`'s loop wire is pointwise `id` ⇒ `H1Ok`!
  let wLoop := PosHomeo.comp (PosHomeo.comp wArg (nativeBetaBridge wK2)) PosHomeo.id
  have hwLoopOk : H1Ok wLoop := by
    refine h1Ok_of_pointwiseEq (fun t => ?_) h1Ok_id
    change t = (nativeBetaBridge wK2).fwd (wArg.fwd t)
    rw [nativeBetaBridge_genX_eq_genX2 hwK2_eq, hwArg_eq]
    change t = genX.fwd (genX.fwd (genx.fwd (genx.fwd t)))
    rw [genX_genx, genX_genx]
  -- Prove `b + 5` still has no `.p1`/`.p2` wires in `net2`:
  have hnoB5_2 : ∀ e ∈ net2.wires, e.src ≠ .node (b + 5) .p1 ∧ e.dst ≠ .node (b + 5) .p1 ∧ e.src ≠ .node (b + 5) .p2 ∧ e.dst ≠ .node (b + 5) .p2 := by
    have hinv : ∀ (n1 n2 : OpNet) (u v : Nat) (B : PosHomeo),
        (∀ e ∈ n1.wires, e.src ≠ .node (b + 5) .p1 ∧ e.dst ≠ .node (b + 5) .p1 ∧ e.src ≠ .node (b + 5) .p2 ∧ e.dst ≠ .node (b + 5) .p2) →
        n2.wires = contractSockets4Op (⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ ::
          remapOpWires (detachAux4 u v) (removeMainOpWire u v n1.wires)) →
        u ≠ b + 5 → v ≠ b + 5 →
        ∀ e ∈ n2.wires, e.src ≠ .node (b + 5) .p1 ∧ e.dst ≠ .node (b + 5) .p1 ∧ e.src ≠ .node (b + 5) .p2 ∧ e.dst ≠ .node (b + 5) .p2 := by
      intro n1 n2 u v B hprev hweq hu hv
      rw [hweq]
      refine contractSockets4Op_rel _ (fun s d _ => s ≠ .node (b + 5) .p1 ∧ d ≠ .node (b + 5) .p1 ∧ s ≠ .node (b + 5) .p2 ∧ d ≠ .node (b + 5) .p2)
        (fun _ _ _ _ _ h1 h2 => ⟨h1.1, h2.2.1, h1.2.2.1, h2.2.2.2⟩) ?_
      intro e he
      rcases List.mem_cons.mp he with rfl | h1
      · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
        · rcases List.mem_map.mp h2 with ⟨e0, he0f, rfl⟩
          have hp := hprev e0 (List.mem_filter.mp he0f).1
          have hdet : ∀ ep sl, ep ≠ .node (b + 5) sl → detachAux4 u v ep ≠ .node (b + 5) sl := by
            intro ep sl hne; unfold detachAux4
            split; · intro h; cases h
            · split; · intro h; cases h
              · split; · intro h; cases h
                · split; · intro h; cases h
                  · exact hne
          exact ⟨hdet _ _ hp.1, hdet _ _ hp.2.1, hdet _ _ hp.2.2.1, hdet _ _ hp.2.2.2⟩
    have hnoB5_1 : ∀ e ∈ net1.wires, e.src ≠ .node (b + 5) .p1 ∧ e.dst ≠ .node (b + 5) .p1 ∧ e.src ≠ .node (b + 5) .p2 ∧ e.dst ≠ .node (b + 5) .p2 :=
      hinv net net1 (b + 3) (b + 2) (nativeBetaBridge PosHomeo.id) hnoB5
        (by rw [← hnet1]; unfold stepOpNet stepOpStage1; rw [hfu1, hfv1, hfm1]) (nat_ne_add rfl) (nat_ne_add rfl)
    exact hinv net1 net2 (b + 4) (b + 1) (nativeBetaBridge wK2) hnoB5_1
      (by rw [← hnet2]; unfold stepOpNet stepOpStage1; rw [hfu2, hfv2, hfm2]) (nat_ne_add rfl) (nat_ne_add rfl)
  -- **STEP K3: `era(b+6, b+5)` (`lam-eraNeg`, `offSpine`)**
  have hS3 := step_eraLam_loop_clean hC2 (b + 6) (b + 5) _ _
    ⟨.node (b + 6) .p0, .node (b + 5) .p0, PosHomeo.comp PosHomeo.id (PosHomeo.comp (nativeBetaBridge wK2).inv PosHomeo.id)⟩
    hb6_2 hb5_2 hb6b5_2 rfl rfl rfl rfl rfl rfl hw9_2 hnoB5_2
  rcases hS3 with ⟨hfu3, hfv3, hfm3, hpn3, hC3, hnid3, he1m3, he2m3, hnd3, he1e2_3, hnoE_3, hkeep3⟩
  generalize hnet3 : (stepOpNet (fun _ => nativeBetaBridge) net2 (b + 6) (b + 5)).1 = net3 at *
  rw [hnid2] at hnid3 he1m3 he2m3 he1e2_3 hnoE_3
  have hV3 : ValidNBH1StepLoop net2 (singleLoopCert hC2 hb0loop_2 hwLoopOk) (b + 6) (b + 5) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu3 hfv3 hfm3 (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp only [singleLoopCert, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false,
        eq_false (nat_ne_add_self rfl : b + 6 ≠ b), eq_false (nat_ne_add_self rfl : b + 5 ≠ b), ↓reduceIte]
  have hkeep3_ex : ∀ e ∈ net2.wires, (∀ sl, e.src ≠ .node (b + 6) sl ∧ e.dst ≠ .node (b + 6) sl ∧ e.src ≠ .node (b + 5) sl ∧ e.dst ≠ .node (b + 5) sl) → e ∈ net3.wires :=
    fun e he h => hkeep3 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hb0_3 := hnd3 _ hb0_2 (nat_ne_self_add rfl) (nat_ne_self_add rfl)
  have hw0_3 := hkeep3_ex _ hw0_2 (fun sl => ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), hdst 6 (nat_lt_c rfl) sl, endpoint_ne_of_id_ne (nat_ne_self_add rfl), hdst 5 (nat_lt_c rfl) sl⟩)
  have hb0loop_3 := hkeep3_ex _ hb0loop_2 (ep4_w (nat_ne_self_add rfl) (nat_ne_self_add rfl) (nat_ne_self_add rfl) (nat_ne_self_add rfl))
  -- **STEP K4: `era(N, N+1)` (`eraPos-eraNeg`, `offSpine`)**
  have hS4 := step_eraEra_clean hC3 N (N + 1) _ _
    ⟨.node N .p0, .node (N + 1) .p0, PosHomeo.comp (PosHomeo.comp PosHomeo.id PosHomeo.id) PosHomeo.id⟩
    he1m3 he2m3 he1e2_3 rfl rfl rfl rfl rfl rfl hnoE_3
  rcases hS4 with ⟨hfu4, hfv4, hfm4, hpn4, hC4, hnid4, hnd4, hkeep4⟩
  generalize hnet4 : (stepOpNet (fun _ => nativeBetaBridge) net3 N (N + 1)).1 = net4 at *
  rw [hnid3] at hnid4
  have hV4 : ValidNBH1StepLoop net3 (singleLoopCert hC3 hb0loop_3 hwLoopOk) N (N + 1) := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu4 hfv4 hfm4 (Or.inl ⟨rfl, Or.inl rfl⟩) ?_ ?_ ?_ ?_ <;>
      simp only [singleLoopCert, N, PortEndpoint.node.injEq, reduceCtorEq, and_false, and_true, or_false, eq_false (ne_self_b6_symm hlt6), eq_false (ne_add_b6_symm hlt6), ↓reduceIte]
  have hkeep4_ex : ∀ e ∈ net3.wires, (∀ sl, e.src ≠ .node N sl ∧ e.dst ≠ .node N sl ∧ e.src ≠ .node (N + 1) sl ∧ e.dst ≠ .node (N + 1) sl) → e ∈ net4.wires :=
    fun e he h => hkeep4 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hb0_4 := hnd4 _ hb0_3 (ne_lt_self_b6 hlt6) (ne_lt_add_self hlt6)
  have hw0_4 := hkeep4_ex _ hw0_3 (fun sl => ⟨endpoint_ne_of_id_ne (ne_lt_self_b6 hlt6), nat_wireDst_ne_self hC.wf hw0 sl,
    endpoint_ne_of_id_ne (ne_lt_add_self hlt6), nat_wireDst_ne_add hC.wf hw0 1 sl⟩)
  have hb0loop_4 := hkeep4_ex _ hb0loop_3 (ep4_w (ne_lt_self_b6 hlt6) (ne_lt_self_b6 hlt6) (ne_lt_add_self hlt6) (ne_lt_add_self hlt6))
  have hRun4 : runOpSched (fun _ => nativeBetaBridge) net [(b + 3, b + 2), (b + 4, b + 1), (b + 6, b + 5), (N, N + 1)] =
      (net4, [none, none, none, none]) := by
    rw [runOpSched_step hnet1 hpn1, runOpSched_step hnet2 hpn2, runOpSched_step hnet3 hpn3, runOpSched_step hnet4 hpn4]; rfl
  refine ⟨net4, hRun4, hC4, hnid4,
          validTrace_step hnet1 C1 hV1
            (validTrace_step hnet2 C2 hV2
              (validTrace_step hnet3 (singleLoopCert hC2 hb0loop_2 hwLoopOk) hV3
                (validTrace_step hnet4 (singleLoopCert hC3 hb0loop_3 hwLoopOk) hV4
                  ⟨singleLoopCert hC4 hb0loop_4 hwLoopOk⟩))),
          ⟨⟨_, hb0_4, rfl, rfl⟩, ⟨_, hw0_4⟩, ⟨_, hb0loop_4, hwLoopOk⟩⟩,
          fun nd hnd hnot =>
            let hlt := hC.wf.idLt nd hnd
            hnd4 nd (hnd3 nd ((hnd2 nd).mpr ⟨(hnd1 nd).mpr ⟨hnd, hnot 3 (nat_le_c rfl) (nat_lt_c rfl), hnot 2 (nat_le_c rfl) (nat_lt_c rfl)⟩,
              hnot 4 (nat_le_c rfl) (nat_lt_c rfl), hnot 1 (nat_le_c rfl) (nat_lt_c rfl)⟩) (hnot 6 (nat_le_c rfl) (nat_lt_c rfl)) (hnot 5 (nat_le_c rfl) (nat_lt_c rfl)))
              (ne_lt_self hlt) (ne_lt_add hlt 1),
          fun e he hnot _ _ _ _ =>
            let hlt := hC.wf.wireLt e he
            let h1 := hkeep1_ex e he (fun sl => ⟨(hnot 3 (nat_le_c rfl) (nat_lt_c rfl) sl).1, (hnot 3 (nat_le_c rfl) (nat_lt_c rfl) sl).2,
              (hnot 2 (nat_le_c rfl) (nat_lt_c rfl) sl).1, (hnot 2 (nat_le_c rfl) (nat_lt_c rfl) sl).2⟩)
            let h2 := hkeep2_ex e h1 (fun sl => ⟨(hnot 4 (nat_le_c rfl) (nat_lt_c rfl) sl).1, (hnot 4 (nat_le_c rfl) (nat_lt_c rfl) sl).2,
              (hnot 1 (nat_le_c rfl) (nat_lt_c rfl) sl).1, (hnot 1 (nat_le_c rfl) (nat_lt_c rfl) sl).2⟩)
            let h3 := hkeep3_ex e h2 (fun sl => ⟨(hnot 6 (nat_le_c rfl) (nat_lt_c rfl) sl).1, (hnot 6 (nat_le_c rfl) (nat_lt_c rfl) sl).2,
              (hnot 5 (nat_le_c rfl) (nat_lt_c rfl) sl).1, (hnot 5 (nat_le_c rfl) (nat_lt_c rfl) sl).2⟩)
            hkeep4_ex e h3 (fun sl => ⟨nat_wireLt_src_ne_self hlt sl, nat_wireLt_dst_ne_self hlt sl,
              nat_wireLt_src_ne_add hlt 1 sl, nat_wireLt_dst_ne_add hlt 1 sl⟩)⟩



/-! ### Part 4D.5: Closed-UTLC Multi-`COMM` Families `ctCn_D_I` & `ctCn_D_KXI` + Exact Compilation -/

/-- Church numeral body `f (f (... (f x)...))` with `n` applications (`var 1 = f`, `var 0 = x`). -/
def utChurchBody : Nat → UTLC
  | 0 => .var 0
  | k + 1 => .app (.var 1) (utChurchBody k)

/-- Church numeral `C_n = λf. λx. f^n x`. -/
def utChurch (n : Nat) : UTLC := .lam (.lam (utChurchBody n))

/-- Self-application duplicator `D = λy. y y`. -/
def utDiagD : UTLC := .lam (.app (.var 0) (.var 0))

/-- Identity `I = λx. x`. -/
def utIdI : UTLC := .lam (.var 0)

/-- `NB`-vs-`BF` separating kernel `λx. K x I`. -/
def utLamKXI : UTLC := .lam (.app (.app (.lam (.lam (.var 1))) (.var 0)) (.lam (.var 0)))

theorem utChurchBody_closedAt (n : Nat) : (utChurchBody n).ClosedAt 2 := by
  induction n with
  | zero => unfold utChurchBody UTLC.ClosedAt; omega
  | succ _ ih => exact ⟨by unfold UTLC.ClosedAt; omega, ih⟩

/-- Closed-UTLC family 1: `C_n D I` (producing exact `COMM = n - 1` for `n ≥ 1`!). -/
def ctCn_D_I (n : Nat) : ClosedTerm :=
  ⟨.app (.app (utChurch n) utDiagD) utIdI,
   ⟨⟨utChurchBody_closedAt n, by simp [UTLC.ClosedAt, utDiagD]⟩,
    by simp [UTLC.ClosedAt, utIdI]⟩⟩

/-- Closed-UTLC family 2: `C_n D (λx. K x I)` (producing exact `COMM = n - 1` for `n ≥ 1`,
    where `NB` normalizes to `id` obeying `(H1)` while `BF` refutes `(H1)`!). -/
def ctCn_D_KXI (n : Nat) : ClosedTerm :=
  ⟨.app (.app (utChurch n) utDiagD) utLamKXI,
   ⟨⟨utChurchBody_closedAt n, by simp [UTLC.ClosedAt, utDiagD]⟩,
    by simp [UTLC.ClosedAt, utLamKXI]⟩⟩

private def churchFUses (a0 : Nat) : Nat → List (PortEndpoint × Nat)
  | 0 => [(.node a0 .p0, 1)]
  | k + 1 => (.node a0 .p0, 1) :: churchFUses (a0 + 1) k

private def churchFEnv (a0 : Nat) : Nat → List (Nat × PortEndpoint × Nat)
  | 0 => [(1, .node a0 .p0, 0)]
  | k + 1 => (1, .node a0 .p0, 0) :: churchFEnv (a0 + 1) k

private theorem churchFEnv_filterMap_zero (a0 k : Nat) :
    (churchFEnv a0 k ++ [(0, PortEndpoint.node (a0 + k) .p1, 0)]).filterMap
      (fun (e : Nat × PortEndpoint × Nat) => if e.1 = 0 then some (e.2.1, e.2.2) else none) =
    [(PortEndpoint.node (a0 + k) .p1, 0)] := by
  induction k generalizing a0 with
  | zero => rfl
  | succ m ih =>
    simp only [churchFEnv, List.cons_append, List.filterMap_cons]
    have := ih (a0 + 1); rwa [show a0 + 1 + m = a0 + (m + 1) by omega] at this

private theorem churchFEnv_filterMap_free (a0 k : Nat) :
    (churchFEnv a0 k ++ [(0, PortEndpoint.node (a0 + k) .p1, 0)]).filterMap
      (fun (e : Nat × PortEndpoint × Nat) => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1)) =
    (churchFUses a0 k).map (fun p => (0, p.1, p.2)) := by
  induction k generalizing a0 with
  | zero => rfl
  | succ m ih =>
    simp only [churchFEnv, churchFUses, List.cons_append, List.filterMap_cons, List.map_cons]
    have := ih (a0 + 1); rw [show a0 + 1 + m = a0 + (m + 1) by omega] at this
    exact congrArg _ this

private theorem churchFUses_filterMap_zero (a0 k : Nat) :
    ((churchFUses a0 k).map (fun p => (0, p.1, p.2))).filterMap
      (fun e => if e.1 = 0 then some (e.2.1, e.2.2) else none) = churchFUses a0 k := by
  induction k generalizing a0 with
  | zero => rfl
  | succ m ih => simp only [churchFUses, List.map_cons, List.filterMap_cons, ↓reduceIte, ih (a0 + 1)]

private theorem churchFUses_filterMap_free (a0 k : Nat) :
    ((churchFUses a0 k).map (fun p => (0, p.1, p.2))).filterMap
      (fun e => if e.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1)) = [] := by
  induction k generalizing a0 with
  | zero => rfl
  | succ m ih => simp only [churchFUses, List.map_cons, List.filterMap_cons, ↓reduceIte, ih (a0 + 1)]

/-- Exact compilation of `utChurchBody (k + 1)` from any `OpCompileState`. -/
private theorem compileOpRec_utChurchBody (k : Nat) (st : OpCompileState) :
    let res := compileOpRec (utChurchBody (k + 1)) st
    let a0 := st.nextId
    res.1 = .port (.node a0 .p2) ∧
    res.2.1 = churchFEnv a0 k ++ [(0, .node (a0 + k) .p1, 0)] ∧
    res.2.2.nextId = a0 + (k + 1) ∧
    res.2.2.nextOrigin = st.nextOrigin ∧
    (∀ nd, nd ∈ res.2.2.nodes ↔ nd ∈ st.nodes ∨
      ∃ j < k + 1, nd = ⟨a0 + j, .negTag .app, 0, PosHomeo.id, 0, []⟩) ∧
    (∀ e, e ∈ res.2.2.wires ↔ e ∈ st.wires ∨
      ∃ j < k, e = ⟨.node (a0 + j + 1) .p2, .node (a0 + j) .p1, PosHomeo.id⟩) := by
  induction k generalizing st with
  | zero =>
    refine ⟨rfl, rfl, rfl, rfl, fun nd => ?_, fun e => ?_⟩
    · simp only [utChurchBody, compileOpRec, OpCompileState.addNode, List.mem_cons]
      constructor
      · intro h
        rcases h with rfl | h
        · exact Or.inr ⟨0, by decide, by simp⟩
        · exact Or.inl h
      · intro h
        rcases h with h | ⟨j, hj, rfl⟩
        · exact Or.inr h
        · have hj0 : j = 0 := by omega
          subst hj0; exact Or.inl (by simp)
    · simp only [utChurchBody, compileOpRec, OpCompileState.addNode, Nat.not_lt_zero, false_and, exists_false, or_false]
  | succ m ih =>
    let st1 := (st.addNode (.negTag .app) 0).1
    have hih := ih st1
    rcases hih with ⟨hp, henv, hnid, horig, hnds, hws⟩
    have hst1_nid : st1.nextId = st.nextId + 1 := rfl
    have hst1_orig : st1.nextOrigin = st.nextOrigin := rfl
    have hstep : compileOpRec (utChurchBody (m + 2)) st =
        (.port (.node st.nextId .p2),
         (1, .node st.nextId .p0, 0) :: (compileOpRec (utChurchBody (m + 1)) st1).2.1,
         (compileOpRec (utChurchBody (m + 1)) st1).2.2.addWire (.node (st.nextId + 1) .p2) (.node st.nextId .p1) PosHomeo.id) := by
      have hvar : compileOpRec (.var 1) st1 = (.var 1, [], st1) := rfl
      have hst1eq : (st.addNode (.negTag .app) 0).1 = st1 := rfl
      have haid : (st.addNode (.negTag .app) 0).2 = st.nextId := rfl
      conv => lhs; unfold utChurchBody compileOpRec
      dsimp only
      rw [hst1eq, haid, hvar]; dsimp only
      rw [hp, hst1_nid]; rfl
    rw [hstep, henv]
    refine ⟨rfl, ?_, by rw [OpCompileState.addWire, hnid, hst1_nid]; omega,
            by rw [OpCompileState.addWire, horig, hst1_orig], fun nd => ?_, fun e => ?_⟩
    · simp only [churchFEnv, List.cons_append, hst1_nid]
      rw [show st.nextId + 1 + m = st.nextId + (m + 1) by omega]
    · simp only [OpCompileState.addWire]
      rw [hnds]; simp only [st1, OpCompileState.addNode, List.mem_cons]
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
    · simp only [OpCompileState.addWire, List.mem_cons]
      rw [hws]; simp only [st1, OpCompileState.addNode]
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

private theorem wireVarUsesOp_churchFUses (k : Nat) (srcEp : PortEndpoint) (a0 : Nat)
    (st : OpCompileState) (hOrig : 1 ≤ st.nextOrigin) :
    let st' := wireVarUsesOp srcEp (churchFUses a0 k) st
    let f0 := st.nextId
    st'.nextId = f0 + k ∧
    st'.nextOrigin = st.nextOrigin + k ∧
    (∀ nd, nd ∈ st'.nodes ↔ nd ∈ st.nodes ∨
      ∃ j < k, nd = ⟨f0 + j, .negTag .dupNeg, st.nextOrigin + j, PosHomeo.id, 0, []⟩) ∧
    (∀ e, e ∈ st'.wires ↔ e ∈ st.wires ∨
      e = ⟨srcEp, fanChainTarget f0 a0 k, fanChainWeight k⟩ ∨
      (∃ j < k, e = ⟨.node (f0 + j) .p1, .node (a0 + j) .p0, iterateHomeo genx 1⟩) ∨
      (∃ j < k, e = ⟨.node (f0 + j) .p2, fanChainTarget (f0 + j + 1) (a0 + j + 1) (k - 1 - j), fanChainWeight (k - 1 - j)⟩)) := by
  induction k generalizing srcEp a0 st with
  | zero =>
    refine ⟨rfl, rfl, fun _ => ?_, fun _ => ?_⟩
    · simp only [churchFUses, wireVarUsesOp, OpCompileState.addWire, Nat.not_lt_zero, false_and, exists_false, or_false]
    · simp only [churchFUses, wireVarUsesOp, OpCompileState.addWire, List.mem_cons, Nat.not_lt_zero, false_and, exists_false, or_false, fanChainTarget, fanChainWeight]
      exact or_comm
  | succ m ih =>
    have hcons : churchFUses a0 (m + 1) = (.node a0 .p0, 1) :: churchFUses (a0 + 1) m := rfl
    have hne : churchFUses (a0 + 1) m ≠ [] := by cases m <;> simp [churchFUses]
    let st3 := ((st.addNode (.negTag .dupNeg) st.nextOrigin).1.addWire srcEp (.node st.nextId .p0) PosHomeo.id).addWire
      (.node st.nextId .p1) (.node a0 .p0) (iterateHomeo genx 1)
    have hstep : wireVarUsesOp srcEp (churchFUses a0 (m + 1)) st =
        wireVarUsesOp (.node st.nextId .p2) (churchFUses (a0 + 1) m) st3 := by
      rw [hcons]
      cases hm : churchFUses (a0 + 1) m with
      | nil => exact False.elim (hne hm)
      | cons hd tl =>
        conv => lhs; unfold wireVarUsesOp
        rfl
    have hst3_nid : st3.nextId = st.nextId + 1 := rfl
    have hst3_orig : st3.nextOrigin = st.nextOrigin + 1 := by
      simp only [st3, OpCompileState.addWire, OpCompileState.addNode, show st.nextOrigin ≠ 0 by omega, ↓reduceIte]
      omega
    have hih := ih (.node st.nextId .p2) (a0 + 1) st3 (by omega)
    rcases hih with ⟨hnid, horig, hnds, hws⟩
    rw [hstep]
    refine ⟨by rw [hnid, hst3_nid]; omega, by rw [horig, hst3_orig]; omega, fun nd => ?_, fun e => ?_⟩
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

/-- Generic `PortLinear ∧ PortBipartite` proof via unique `src`/`dst` keys + port polarity (`O(W)` linear!). -/
private theorem portLinear_bip_of_keys {ws : List OpWire}
    (keySrc : PortEndpoint → Option OpWire) (keyDst : PortEndpoint → Option OpWire)
    (isSrc : PortEndpoint → Bool)
    (hS : ∀ e ∈ ws, keySrc e.src = some e)
    (hD : ∀ e ∈ ws, keyDst e.dst = some e)
    (hPol : ∀ e ∈ ws, isSrc e.src = true ∧ isSrc e.dst = false) :
    PortLinear ws ∧ PortBipartite ws :=
  ⟨⟨fun a ha b hb heq => by have h1 := hS a ha; have h2 := hS b hb; rw [heq] at h1; rw [h1] at h2; cases h2; rfl,
    fun a ha b hb heq => by have h1 := hD a ha; have h2 := hD b hb; rw [heq] at h1; rw [h1] at h2; cases h2; rfl⟩,
   fun a ha b hb heq => by
     have h1 := (hPol a ha).1; have h2 := (hPol b hb).2; rw [heq] at h1; rw [h1] at h2; cases h2⟩

/-- Exact node/wire specification for the shared prefix `C_{n+1} D` (`nodes 0..7+2n`) plugged with any closed `M`. -/
private theorem compile_Cn_D_prefix (n : Nat) (M : UTLC)
    (stM : OpCompileState → OpPlug × List (Nat × PortEndpoint × Nat) × OpCompileState)
    (hM : ∀ st, compileOpRec M st = stM st)
    (hMplug : ∀ st, (stM st).1 = .port (.node st.nextId .p0) ∧ (stM st).2.1 = []) :
    let st0 : OpCompileState := ⟨[], [], 0, 1⟩
    let res := compileOpRec (.app (.app (utChurch (n + 1)) utDiagD) M) st0
    let stBase := (compileOpRec (.app (utChurch (n + 1)) utDiagD) (st0.addNode (.negTag .app) 0).1).2.2
    let stFinal := ((stM stBase).2.2.addWire (.node 1 .p2) (.node 0 .p0) PosHomeo.id).addWire
      (.node (8 + 2 * n) .p0) (.node 0 .p1) PosHomeo.id
    res.1 = .port (.node 0 .p2) ∧
    res.2.2 = stFinal ∧
    stBase.nextId = 8 + 2 * n ∧
    (∀ nd, nd ∈ stBase.nodes ↔
      nd = ⟨0, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
      nd = ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
      nd = ⟨2, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
      nd = ⟨3, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
      (∃ j < n + 1, nd = ⟨4 + j, .negTag .app, 0, PosHomeo.id, 0, []⟩) ∨
      (∃ j < n, nd = ⟨5 + n + j, .negTag .dupNeg, 1 + j, PosHomeo.id, 0, []⟩) ∨
      nd = ⟨5 + 2 * n, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
      nd = ⟨6 + 2 * n, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
      nd = ⟨7 + 2 * n, .negTag .dupNeg, 1 + n, PosHomeo.id, 0, []⟩) ∧
    (∀ e, e ∈ stBase.wires ↔
      e = ⟨.node 2 .p0, .node 1 .p0, PosHomeo.id⟩ ∨
      e = ⟨.node (5 + 2 * n) .p0, .node 1 .p1, PosHomeo.id⟩ ∨
      e = ⟨.node 3 .p0, .node 2 .p2, PosHomeo.id⟩ ∨
      e = ⟨.node 4 .p2, .node 3 .p2, PosHomeo.id⟩ ∨
      e = ⟨.node 3 .p1, .node (4 + n) .p1, PosHomeo.id⟩ ∨
      (∃ j < n, e = ⟨.node (4 + j + 1) .p2, .node (4 + j) .p1, PosHomeo.id⟩) ∨
      e = ⟨.node 2 .p1, fanChainTarget (5 + n) 4 n, fanChainWeight n⟩ ∨
      (∃ j < n, e = ⟨.node (5 + n + j) .p1, .node (4 + j) .p0, iterateHomeo genx 1⟩) ∨
      (∃ j < n, e = ⟨.node (5 + n + j) .p2, fanChainTarget (5 + n + j + 1) (4 + j + 1) (n - 1 - j), fanChainWeight (n - 1 - j)⟩) ∨
      e = ⟨.node (5 + 2 * n) .p1, .node (7 + 2 * n) .p0, PosHomeo.id⟩ ∨
      e = ⟨.node (7 + 2 * n) .p1, .node (6 + 2 * n) .p0, PosHomeo.id⟩ ∨
      e = ⟨.node (7 + 2 * n) .p2, .node (6 + 2 * n) .p1, PosHomeo.id⟩ ∨
      e = ⟨.node (6 + 2 * n) .p2, .node (5 + 2 * n) .p2, PosHomeo.id⟩) := by
  let st0 : OpCompileState := ⟨[], [], 0, 1⟩
  let stA0 := (st0.addNode (.negTag .app) 0).1
  let stA1 := (stA0.addNode (.negTag .app) 0).1
  let stL2 := (stA1.addNode (.posTag .lam) 0).1
  let stL3 := (stL2.addNode (.posTag .lam) 0).1
  have hBody := compileOpRec_utChurchBody n stL3
  rcases hBody with ⟨hBp, hBenv, hBnid, hBorig, hBnds, hBws⟩
  let stBody := (compileOpRec (utChurchBody (n + 1)) stL3).2.2
  have hstBody_nid : stBody.nextId = 5 + n := by dsimp only [stBody]; rw [hBnid]; change 4 + (n + 1) = 5 + n; omega
  have hstBody_orig : stBody.nextOrigin = 1 := by dsimp only [stBody]; rw [hBorig]; rfl
  let stAfter3 := (stBody.addWire (.node 4 .p2) (.node 3 .p2) PosHomeo.id).addWire (.node 3 .p1) (.node (4 + n) .p1) PosHomeo.id
  let stAfter2 := wireVarUsesOp (.node 2 .p1) (churchFUses 4 n) (stAfter3.addWire (.node 3 .p0) (.node 2 .p2) PosHomeo.id)
  have hstL3_nid : stL3.nextId = 4 := rfl
  rw [hstL3_nid] at hBp hBenv
  have hChurch : compileOpRec (utChurch (n + 1)) stA1 = (.port (.node 2 .p0), [], stAfter2) := by
    simp only [utChurch, compileOpRec]
    change (let r := compileOpRec (utChurchBody (n + 1)) stL3; _) = _
    rw [hBp, hBenv, churchFEnv_filterMap_zero 4 n, churchFEnv_filterMap_free 4 n]
    simp only [wireVarUsesOp, churchFUses_filterMap_zero 4 n, churchFUses_filterMap_free 4 n, iterateHomeo]
    rfl
  have hWiresF := wireVarUsesOp_churchFUses n (.node 2 .p1) 4 (stAfter3.addWire (.node 3 .p0) (.node 2 .p2) PosHomeo.id)
    (by simp only [stAfter3, OpCompileState.addWire, hstBody_orig]; decide)
  rcases hWiresF with ⟨hF_nid, hF_orig, hF_nds, hF_ws⟩
  have hstA2_nid : stAfter2.nextId = 5 + 2 * n := by
    dsimp only [stAfter2]; rw [hF_nid]; simp only [stAfter3, OpCompileState.addWire, hstBody_nid]; omega
  have hstA2_orig : stAfter2.nextOrigin = 1 + n := by
    dsimp only [stAfter2]; rw [hF_orig]; simp only [stAfter3, OpCompileState.addWire, hstBody_orig]
  have hDiagD : compileOpRec utDiagD stAfter2 =
      (.port (.node (5 + 2 * n) .p0), [],
       ⟨⟨7 + 2 * n, .negTag .dupNeg, 1 + n, PosHomeo.id, 0, []⟩ ::
        ⟨6 + 2 * n, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
        ⟨5 + 2 * n, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: stAfter2.nodes,
        ⟨.node (7 + 2 * n) .p2, .node (6 + 2 * n) .p1, PosHomeo.id⟩ ::
        ⟨.node (7 + 2 * n) .p1, .node (6 + 2 * n) .p0, PosHomeo.id⟩ ::
        ⟨.node (5 + 2 * n) .p1, .node (7 + 2 * n) .p0, PosHomeo.id⟩ ::
        ⟨.node (6 + 2 * n) .p2, .node (5 + 2 * n) .p2, PosHomeo.id⟩ :: stAfter2.wires,
        8 + 2 * n, max (1 + n) (1 + n + 1)⟩) := by
    simp only [utDiagD, compileOpRec, OpCompileState.addNode, OpCompileState.addWire, List.cons_append, List.nil_append,
      List.filterMap, wireVarUsesOp, iterateHomeo, hstA2_nid, hstA2_orig, ↓reduceIte]
    have h1n : 1 + n ≠ 0 := by omega
    rw [if_neg h1n]
    have h6 : 5 + 2 * n + 1 = 6 + 2 * n := by omega
    have h7 : 6 + 2 * n + 1 = 7 + 2 * n := by omega
    have h8 : 7 + 2 * n + 1 = 8 + 2 * n := by omega
    rw [h6, h7, h8]
  have hCnD : compileOpRec (.app (utChurch (n + 1)) utDiagD) stA0 =
      (.port (.node 1 .p2), [],
       ((compileOpRec utDiagD stAfter2).2.2.addWire (.node 2 .p0) (.node 1 .p0) PosHomeo.id).addWire
         (.node (5 + 2 * n) .p0) (.node 1 .p1) PosHomeo.id) := by
    have hstA1 : (stA0.addNode (.negTag .app) 0).1 = stA1 := rfl
    have ha1 : (stA0.addNode (.negTag .app) 0).2 = 1 := rfl
    conv => lhs; unfold compileOpRec
    dsimp only; rw [hstA1, ha1, hChurch]; dsimp only
    rw [hDiagD]; rfl
  have hBaseNid : (compileOpRec (.app (utChurch (n + 1)) utDiagD) stA0).2.2.nextId = 8 + 2 * n := by
    rw [hCnD, hDiagD]; rfl
  have hRes : compileOpRec (.app (.app (utChurch (n + 1)) utDiagD) M) st0 =
      (.port (.node 0 .p2), [],
       (((stM (compileOpRec (.app (utChurch (n + 1)) utDiagD) stA0).2.2).2.2).addWire
         (.node 1 .p2) (.node 0 .p0) PosHomeo.id).addWire (.node (8 + 2 * n) .p0) (.node 0 .p1) PosHomeo.id) := by
    have hstA0 : (st0.addNode (.negTag .app) 0).1 = stA0 := rfl
    have ha0 : (st0.addNode (.negTag .app) 0).2 = 0 := rfl
    have hCnD_fst : (compileOpRec (.app (utChurch (n + 1)) utDiagD) stA0).1 = .port (.node 1 .p2) := by rw [hCnD]
    have hCnD_snd1 : (compileOpRec (.app (utChurch (n + 1)) utDiagD) stA0).2.1 = [] := by rw [hCnD]
    conv => lhs; unfold compileOpRec
    dsimp only; rw [hstA0, ha0, hCnD_fst, hCnD_snd1]; dsimp only
    rw [hM, (hMplug _).1, (hMplug _).2, hBaseNid]; rfl
  refine ⟨by rw [hRes], by rw [hRes], hBaseNid, fun nd => ?_, fun e => ?_⟩
  · rw [hCnD, hDiagD]
    simp only [OpCompileState.addWire, List.mem_cons]
    dsimp only [stAfter2]; rw [hF_nds]
    dsimp only [stAfter3, OpCompileState.addWire]
    rw [hBnds, hstBody_nid, hstBody_orig]
    simp only [stL3, stL2, stA1, stA0, st0, OpCompileState.addNode, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | (((rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))
    · rintro (rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨j, hj, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  · rw [hCnD, hDiagD]
    simp only [OpCompileState.addWire, List.mem_cons]
    dsimp only [stAfter2]; rw [hF_ws]
    simp only [stAfter3, OpCompileState.addWire, List.mem_cons]
    rw [hBws, hstBody_nid]
    simp only [stL3, stL2, stA1, stA0, st0, OpCompileState.addNode, List.not_mem_nil, false_or, or_assoc]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩ | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))))))
    · rintro (rfl | rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩ | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-! ### Part 4D.6: Induction 1 (`pushDChain`, exact `COMM = k`!) & Induction 2 (`applyDChain`) -/

private def spineNextDst (topDst : PortEndpoint) : List (Nat × Nat × Nat × Nat) → PortEndpoint
  | [] => topDst
  | (_, _, _, nextApp) :: _ => .node nextApp .p1

/-- Bottom-up spine of `app` nodes paired with their `CleanDGadget`s and chain wires (`... → topDst`). -/
private def EvalSpine (net : OpNet) (topDst : PortEndpoint) : List (Nat × Nat × Nat × Nat) → Prop
  | [] => True
  | (lD, dD, aD, appId) :: rest =>
    let nextDst : PortEndpoint := spineNextDst topDst rest
    CleanDGadget net lD dD aD (.node appId .p0) ∧
    (∃ uA ∈ net.nodes, uA.id = appId ∧ uA.tag = .negTag .app) ∧
    (∃ wOut : PosHomeo, ⟨.node appId .p2, nextDst, wOut⟩ ∈ net.wires) ∧
    (appId ≠ lD ∧ appId ≠ dD ∧ appId ≠ aD) ∧
    (∀ id ∈ [lD, dD, aD, appId], ∀ sl, nextDst ≠ .node id sl) ∧
    (∀ x ∈ rest,
      lD ≠ x.1 ∧ lD ≠ x.2.1 ∧ lD ≠ x.2.2.1 ∧ lD ≠ x.2.2.2 ∧
      dD ≠ x.1 ∧ dD ≠ x.2.1 ∧ dD ≠ x.2.2.1 ∧ dD ≠ x.2.2.2 ∧
      aD ≠ x.1 ∧ aD ≠ x.2.1 ∧ aD ≠ x.2.2.1 ∧ aD ≠ x.2.2.2 ∧
      appId ≠ x.1 ∧ appId ≠ x.2.1 ∧ appId ≠ x.2.2.1 ∧ appId ≠ x.2.2.2) ∧
    EvalSpine net topDst rest

private theorem cleanDGadget_preserve {net net' : OpNet} {lD dD aD : Nat} {dst : PortEndpoint}
    (hD : CleanDGadget net lD dD aD dst)
    (hN : ∀ nd ∈ net.nodes, (nd.id = lD ∨ nd.id = dD ∨ nd.id = aD) → nd ∈ net'.nodes)
    (hW : ∀ e ∈ net.wires,
      (e.src = .node lD .p0 ∨ e.src = .node lD .p1 ∨ e.src = .node dD .p1 ∨ e.src = .node dD .p2 ∨ e.src = .node aD .p2) →
      (e.dst = dst ∨ e.dst = .node dD .p0 ∨ e.dst = .node aD .p0 ∨ e.dst = .node aD .p1 ∨ e.dst = .node lD .p2) →
      e ∈ net'.wires) :
    CleanDGadget net' lD dD aD dst := by
  obtain ⟨uL, huLm, huLid, huLt⟩ := hD.hasL
  obtain ⟨uD, huDm, huDid, huDt, huDfp⟩ := hD.hasD
  obtain ⟨uA, huAm, huAid, huAt⟩ := hD.hasA
  obtain ⟨w0, hw0⟩ := hD.hasW0; obtain ⟨w1, hw1, hw1id⟩ := hD.hasW1
  obtain ⟨w2, hw2, hw2id⟩ := hD.hasW2; obtain ⟨w3, hw3, hw3id⟩ := hD.hasW3; obtain ⟨w4, hw4, hw4id⟩ := hD.hasW4
  exact ⟨hD.ne_ld, hD.ne_la, hD.ne_da,
    ⟨uL, hN uL huLm (Or.inl huLid), huLid, huLt⟩,
    ⟨uD, hN uD huDm (Or.inr (Or.inl huDid)), huDid, huDt, huDfp⟩,
    ⟨uA, hN uA huAm (Or.inr (Or.inr huAid)), huAid, huAt⟩,
    ⟨w0, hW _ hw0 (Or.inl rfl) (Or.inl rfl)⟩,
    ⟨w1, hW _ hw1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)), hw1id⟩,
    ⟨w2, hW _ hw2 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl))), hw2id⟩,
    ⟨w3, hW _ hw3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hw3id⟩,
    ⟨w4, hW _ hw4 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hw4id⟩⟩

private theorem evalSpine_preserve {net net' : OpNet} {topDst : PortEndpoint} {gs : List (Nat × Nat × Nat × Nat)}
    (hSp : EvalSpine net topDst gs)
    (hN : ∀ x ∈ gs, ∀ nd ∈ net.nodes, (nd.id = x.1 ∨ nd.id = x.2.1 ∨ nd.id = x.2.2.1 ∨ nd.id = x.2.2.2) → nd ∈ net'.nodes)
    (hW : ∀ e ∈ net.wires,
      (∃ x ∈ gs, ∃ sl, e.src = .node x.1 sl ∨ e.src = .node x.2.1 sl ∨ e.src = .node x.2.2.1 sl ∨ e.src = .node x.2.2.2 sl) →
      (e.dst = topDst ∨ ∃ x ∈ gs, ∃ sl, e.dst = .node x.1 sl ∨ e.dst = .node x.2.1 sl ∨ e.dst = .node x.2.2.1 sl ∨ e.dst = .node x.2.2.2 sl) →
      e ∈ net'.wires) :
    EvalSpine net' topDst gs := by
  induction gs with
  | nil => trivial
  | cons hd rest ih =>
    rcases hd with ⟨lD, dD, aD, appId⟩
    rcases hSp with ⟨hD, ⟨uA, huA, huAid, huAt⟩, ⟨wOut, hwOut⟩, hneA, hneNext, hdisj, hrest⟩
    have hD' : CleanDGadget net' lD dD aD (.node appId .p0) := by
      refine cleanDGadget_preserve hD
        (fun nd hnd h => hN (lD, dD, aD, appId) (List.mem_cons_self ..) nd hnd (by rcases h with h | h | h <;> simp [h]))
        (fun e he hs hd => hW e he ?_ (Or.inr ?_))
      · rcases hs with h | h | h | h | h
        · exact ⟨(lD, dD, aD, appId), List.mem_cons_self .., .p0, Or.inl h⟩
        · exact ⟨(lD, dD, aD, appId), List.mem_cons_self .., .p1, Or.inl h⟩
        · exact ⟨(lD, dD, aD, appId), List.mem_cons_self .., .p1, Or.inr (Or.inl h)⟩
        · exact ⟨(lD, dD, aD, appId), List.mem_cons_self .., .p2, Or.inr (Or.inl h)⟩
        · exact ⟨(lD, dD, aD, appId), List.mem_cons_self .., .p2, Or.inr (Or.inr (Or.inl h))⟩
      · rcases hd with h | h | h | h | h
        · exact ⟨(lD, dD, aD, appId), List.mem_cons_self .., .p0, Or.inr (Or.inr (Or.inr h))⟩
        · exact ⟨(lD, dD, aD, appId), List.mem_cons_self .., .p0, Or.inr (Or.inl h)⟩
        · exact ⟨(lD, dD, aD, appId), List.mem_cons_self .., .p0, Or.inr (Or.inr (Or.inl h))⟩
        · exact ⟨(lD, dD, aD, appId), List.mem_cons_self .., .p1, Or.inr (Or.inr (Or.inl h))⟩
        · exact ⟨(lD, dD, aD, appId), List.mem_cons_self .., .p2, Or.inl h⟩
    have hwOut' : ⟨.node appId .p2, spineNextDst topDst rest, wOut⟩ ∈ net'.wires := by
      cases rest with
      | nil =>
        exact hW _ hwOut ⟨(lD, dD, aD, appId), List.mem_cons_self .., .p2, Or.inr (Or.inr (Or.inr rfl))⟩ (Or.inl rfl)
      | cons nxt _ =>
        exact hW _ hwOut ⟨(lD, dD, aD, appId), List.mem_cons_self .., .p2, Or.inr (Or.inr (Or.inr rfl))⟩
          (Or.inr ⟨nxt, List.mem_cons_of_mem _ (List.mem_cons_self ..), .p1, Or.inr (Or.inr (Or.inr rfl))⟩)
    refine ⟨hD', ⟨uA, hN (lD, dD, aD, appId) (List.mem_cons_self ..) uA huA (Or.inr (Or.inr (Or.inr huAid))), huAid, huAt⟩,
            ⟨wOut, hwOut'⟩, hneA, hneNext, hdisj,
            ih hrest (fun x hx => hN x (List.mem_cons_of_mem _ hx))
              (fun e he ⟨x, hx, sl, hs⟩ hd => hW e he ⟨x, List.mem_cons_of_mem _ hx, sl, hs⟩
                (hd.imp id (fun ⟨y, hy, sl2, hdy⟩ => ⟨y, List.mem_cons_of_mem _ hy, sl2, hdy⟩)))⟩

private theorem evalSpine_append_singleton {net : OpNet} {topDst : PortEndpoint}
    {gs : List (Nat × Nat × Nat × Nat)} {lT dT aT appT : Nat}
    (hSp : EvalSpine net (.node appT .p1) gs)
    (hD : CleanDGadget net lT dT aT (.node appT .p0))
    (hA : ∃ uA ∈ net.nodes, uA.id = appT ∧ uA.tag = .negTag .app)
    (hOut : ∃ wOut : PosHomeo, ⟨.node appT .p2, topDst, wOut⟩ ∈ net.wires)
    (hneA : appT ≠ lT ∧ appT ≠ dT ∧ appT ≠ aT)
    (hneTop : ∀ id ∈ [lT, dT, aT, appT], ∀ sl, topDst ≠ .node id sl)
    (hdisj : ∀ x ∈ gs,
      x.1 ≠ lT ∧ x.1 ≠ dT ∧ x.1 ≠ aT ∧ x.1 ≠ appT ∧
      x.2.1 ≠ lT ∧ x.2.1 ≠ dT ∧ x.2.1 ≠ aT ∧ x.2.1 ≠ appT ∧
      x.2.2.1 ≠ lT ∧ x.2.2.1 ≠ dT ∧ x.2.2.1 ≠ aT ∧ x.2.2.1 ≠ appT ∧
      x.2.2.2 ≠ lT ∧ x.2.2.2 ≠ dT ∧ x.2.2.2 ≠ aT ∧ x.2.2.2 ≠ appT) :
    EvalSpine net topDst (gs ++ [(lT, dT, aT, appT)]) := by
  induction gs with
  | nil => exact ⟨hD, hA, hOut, hneA, hneTop, fun _ h => False.elim (List.not_mem_nil h), trivial⟩
  | cons hd rest ih =>
    rcases hd with ⟨lD, dD, aD, appId⟩
    rcases hSp with ⟨hD0, hA0, hOut0, hneA0, hneN0, hdisj0, hrest⟩
    have hDhd := hdisj (lD, dD, aD, appId) (List.mem_cons_self ..)
    have hdisj' : ∀ x ∈ rest ++ [(lT, dT, aT, appT)],
        lD ≠ x.1 ∧ lD ≠ x.2.1 ∧ lD ≠ x.2.2.1 ∧ lD ≠ x.2.2.2 ∧
        dD ≠ x.1 ∧ dD ≠ x.2.1 ∧ dD ≠ x.2.2.1 ∧ dD ≠ x.2.2.2 ∧
        aD ≠ x.1 ∧ aD ≠ x.2.1 ∧ aD ≠ x.2.2.1 ∧ aD ≠ x.2.2.2 ∧
        appId ≠ x.1 ∧ appId ≠ x.2.1 ∧ appId ≠ x.2.2.1 ∧ appId ≠ x.2.2.2 := by
      intro x hx
      rcases List.mem_append.mp hx with hxr | hxt
      · exact hdisj0 x hxr
      · simp only [List.mem_singleton] at hxt; subst hxt; exact hDhd
    cases rest with
    | nil => exact ⟨hD0, hA0, hOut0, hneA0, hneN0, hdisj', ih hrest (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
    | cons nxt rest' => exact ⟨hD0, hA0, hOut0, hneA0, hneN0, hdisj', ih hrest (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩

private theorem evalSpine_lt {net : OpNet} (hW : OpNetFreshWF net) {topDst : PortEndpoint}
    {gs : List (Nat × Nat × Nat × Nat)} (hSp : EvalSpine net topDst gs) :
    ∀ x ∈ gs, x.1 < net.nextId ∧ x.2.1 < net.nextId ∧ x.2.2.1 < net.nextId ∧ x.2.2.2 < net.nextId := by
  induction gs with
  | nil => intro _ h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨lD, dD, aD, appId⟩
    rcases hSp with ⟨hD, ⟨uA, huA, huAid, _⟩, _, _, _, _, hrest⟩
    obtain ⟨uL, huL, huLid, _⟩ := hD.hasL
    obtain ⟨uD, huD, huDid, _, _⟩ := hD.hasD
    obtain ⟨uDa, huDa, huDaid, _⟩ := hD.hasA
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact ⟨huLid ▸ hW.idLt uL huL, huDid ▸ hW.idLt uD huD, huDaid ▸ hW.idLt uDa huDa, huAid ▸ hW.idLt uA huA⟩
    · exact ih hrest x hxr

private theorem count_comm_append (l1 l2 : List (Option PNKind)) :
    (l1 ++ l2).count (some .comm) = l1.count (some .comm) + l2.count (some .comm) :=
  List.count_append

private theorem runOpSched_append_pair {net net1 netF : OpNet} {s1 s2 : List (Nat × Nat)}
    {pns1 pns2 : List (Option PNKind)}
    (h1 : runOpSched (fun _ => nativeBetaBridge) net s1 = (net1, pns1))
    (h2 : runOpSched (fun _ => nativeBetaBridge) net1 s2 = (netF, pns2)) :
    runOpSched (fun _ => nativeBetaBridge) net (s1 ++ s2) = (netF, pns1 ++ pns2) := by
  rw [runOpSched_append, h1]; dsimp only; rw [h2]

private theorem validNBH1LoopTrace_append_pair {net net1 : OpNet} {s1 s2 : List (Nat × Nat)}
    {pns1 : List (Option PNKind)}
    (h1 : runOpSched (fun _ => nativeBetaBridge) net s1 = (net1, pns1))
    (ht1 : ValidNBH1LoopTrace net s1) (ht2 : ValidNBH1LoopTrace net1 s2) :
    ValidNBH1LoopTrace net (s1 ++ s2) :=
  validNBH1LoopTrace_append ht1 (by rw [h1]; exact ht2)

/-- **INDUCTION 1 (`pushDChain`)**: Pushes `D` down ANY `k`-node `dupNeg` fan chain (`f0..f0+k-1`)
    feeding `k + 1` spine `app` nodes (`a0..a0+k`), emitting **EXACTLY `k` live `some .comm` events**! -/
private theorem pushDChain (k : Nat) :
    ∀ {net : OpNet}, CleanOpState net →
      ∀ (a0 f0 lD dD aD lid : Nat) (topDst : PortEndpoint),
      CleanDGadget net lD dD aD (fanChainTarget f0 a0 k) →
      CleanLoopGadget net lid (.node (a0 + k) .p1) →
      (∀ j < k + 1, ∃ uA ∈ net.nodes, uA.id = a0 + j ∧ uA.tag = .negTag .app) →
      (∃ wTop : PosHomeo, ⟨.node a0 .p2, topDst, wTop⟩ ∈ net.wires) →
      (∀ j < k, ∃ wCh : PosHomeo, ⟨.node (a0 + j + 1) .p2, .node (a0 + j) .p1, wCh⟩ ∈ net.wires) →
      (∀ j < k, ∃ uF ∈ net.nodes, uF.id = f0 + j ∧ uF.tag = .negTag .dupNeg ∧ uF.fanPt = PosRat.one) →
      (∀ j < k, ∃ wf1 : PosHomeo, ⟨.node (f0 + j) .p1, .node (a0 + j) .p0, wf1⟩ ∈ net.wires) →
      (∀ j < k, ∃ wf2 : PosHomeo, ⟨.node (f0 + j) .p2, fanChainTarget (f0 + j + 1) (a0 + j + 1) (k - 1 - j), wf2⟩ ∈ net.wires) →
      (∀ j < k + 1, a0 + j ≠ lD ∧ a0 + j ≠ dD ∧ a0 + j ≠ aD ∧ a0 + j ≠ lid) →
      (∀ j < k, f0 + j ≠ lD ∧ f0 + j ≠ dD ∧ f0 + j ≠ aD ∧ f0 + j ≠ lid ∧ ∀ i < k + 1, f0 + j ≠ a0 + i) →
      (lid ≠ lD ∧ lid ≠ dD ∧ lid ≠ aD) →
      (∀ sl, topDst ≠ .node lD sl ∧ topDst ≠ .node dD sl ∧ topDst ≠ .node aD sl ∧ topDst ≠ .node lid sl ∧
             (∀ j < k + 1, topDst ≠ .node (a0 + j) sl) ∧ (∀ j < k, topDst ≠ .node (f0 + j) sl)) →
      ∃ (sched : List (Nat × Nat)) (gs : List (Nat × Nat × Nat × Nat)) (netF : OpNet) (pns : List (Option PNKind)),
        runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧
        pns.count (some .comm) = k ∧
        CleanOpState netF ∧
        ValidNBH1LoopTrace net sched ∧
        EvalSpine netF topDst gs ∧
        (match gs with | [] => False | (_, _, _, botApp) :: _ => botApp = a0 + k) ∧
        CleanLoopGadget netF lid (.node (a0 + k) .p1) ∧
        (∀ x ∈ gs, (x.1 = lD ∨ net.nextId ≤ x.1) ∧ (x.2.1 = dD ∨ net.nextId ≤ x.2.1) ∧
                   (x.2.2.1 = aD ∨ net.nextId ≤ x.2.2.1) ∧ ∃ j < k + 1, x.2.2.2 = a0 + j) ∧
        (∀ nd ∈ net.nodes, nd.id ≠ lD → nd.id ≠ dD → nd.id ≠ aD → (∀ j < k, nd.id ≠ f0 + j) → nd ∈ netF.nodes) ∧
        (∀ e ∈ net.wires,
          (∀ sl, e.src ≠ .node lD sl ∧ e.dst ≠ .node lD sl ∧ e.src ≠ .node dD sl ∧ e.dst ≠ .node dD sl ∧
                 e.src ≠ .node aD sl ∧ e.dst ≠ .node aD sl ∧
                 (∀ j < k, e.src ≠ .node (f0 + j) sl ∧ e.dst ≠ .node (f0 + j) sl)) →
          e ∈ netF.wires) := by
  induction k with
  | zero =>
    intro net hC a0 f0 lD dD aD lid topDst hD hLoop hApps hTop _ _ _ _ hneA _ _ hTopNe
    refine ⟨[], [(lD, dD, aD, a0)], net, [], rfl, rfl, hC, ?_, ?_, rfl, hLoop, ?_, fun _ h _ _ _ _ => h, fun _ h _ => h⟩
    · obtain ⟨_, heL, hwL⟩ := hLoop.hasWL; exact ⟨singleLoopCert hC heL hwL⟩
    · refine ⟨hD, hApps 0 (by decide), hTop,
        ⟨(hneA 0 (by decide)).1, (hneA 0 (by decide)).2.1, (hneA 0 (by decide)).2.2.1⟩,
        fun id hid sl => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
          rcases hid with rfl | rfl | rfl | rfl
          · exact (hTopNe sl).1
          · exact (hTopNe sl).2.1
          · exact (hTopNe sl).2.2.1
          · exact (hTopNe sl).2.2.2.2.1 0 (by decide),
        fun _ h => False.elim (List.not_mem_nil h), trivial⟩
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, 0, by decide, rfl⟩
  | succ m ih =>
    intro net hC a0 f0 lD dD aD lid topDst hD hLoop hApps hTop hCh hFans hF1 hF2 hneA hneF hneL hTopNe
    obtain ⟨wTop, hwTop⟩ := hTop
    let N := net.nextId
    have hlt_a : ∀ j < m + 2, a0 + j < N := fun j hj => by
      obtain ⟨u, hu, hid, _⟩ := hApps j hj; exact hid ▸ hC.wf.idLt u hu
    have hlt_f : ∀ j < m + 1, f0 + j < N := fun j hj => by
      obtain ⟨u, hu, hid, _, _⟩ := hFans j hj; exact hid ▸ hC.wf.idLt u hu
    have hlt_lid : lid < N := by obtain ⟨u, hu, hid, _⟩ := hLoop.hasL; exact hid ▸ hC.wf.idLt u hu
    -- Step 1: Fire `macro_dupD_step5` on `(lD, dD, aD, f0)`!
    have hStep5 := macro_dupD_step5 hC (lid := lid) (dst1 := .node a0 .p0)
      (dst2 := fanChainTarget (f0 + 1) (a0 + 1) m) (dstL := .node (a0 + (m + 1)) .p1)
      hD hLoop (hFans 0 (Nat.zero_lt_succ m)) (hF1 0 (Nat.zero_lt_succ m))
      (by have h := hF2 0 (Nat.zero_lt_succ m); simpa only [Nat.add_zero, show m + 1 - 1 - 0 = m by omega] using h)
      ⟨(hneF 0 (Nat.zero_lt_succ m)).1, (hneF 0 (Nat.zero_lt_succ m)).2.1, (hneF 0 (Nat.zero_lt_succ m)).2.2.1⟩
      ⟨hneL.1, hneL.2.1, hneL.2.2, (hneF 0 (Nat.zero_lt_succ m)).2.2.2.1.symm⟩
      (fun id hid sl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
        rcases hid with rfl | rfl | rfl | rfl
        · exact endpoint_ne_of_id_ne (hneA 0 (Nat.zero_lt_succ _)).1
        · exact endpoint_ne_of_id_ne (hneA 0 (Nat.zero_lt_succ _)).2.1
        · exact endpoint_ne_of_id_ne (hneA 0 (Nat.zero_lt_succ _)).2.2.1
        · exact endpoint_ne_of_id_ne ((hneF 0 (Nat.zero_lt_succ _)).2.2.2.2 0 (Nat.zero_lt_succ _)).symm)
      (fun id hid sl => by
        cases m with
        | zero =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
          simp only [fanChainTarget]
          rcases hid with rfl | rfl | rfl | rfl
          · exact endpoint_ne_of_id_ne (hneA 1 (by decide)).1
          · exact endpoint_ne_of_id_ne (hneA 1 (by decide)).2.1
          · exact endpoint_ne_of_id_ne (hneA 1 (by decide)).2.2.1
          · exact endpoint_ne_of_id_ne ((hneF 0 (by decide)).2.2.2.2 1 (by decide)).symm
        | succ m' =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
          simp only [fanChainTarget]
          rcases hid with rfl | rfl | rfl | rfl
          · exact endpoint_ne_of_id_ne (hneF 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).1
          · exact endpoint_ne_of_id_ne (hneF 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).2.1
          · exact endpoint_ne_of_id_ne (hneF 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).2.2.1
          · exact endpoint_ne_of_id_ne (ne_add_self (by decide)))
      (fun id hid sl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
        rcases hid with rfl | rfl | rfl | rfl
        · exact endpoint_ne_of_id_ne (hneA (m + 1) (Nat.lt_succ_self _)).1
        · exact endpoint_ne_of_id_ne (hneA (m + 1) (Nat.lt_succ_self _)).2.1
        · exact endpoint_ne_of_id_ne (hneA (m + 1) (Nat.lt_succ_self _)).2.2.1
        · exact endpoint_ne_of_id_ne ((hneF 0 (Nat.zero_lt_succ _)).2.2.2.2 (m + 1) (Nat.lt_succ_self _)).symm)
    let sched5 : List (Nat × Nat) := [(lD, f0), (N + 2, dD), (N + 6, aD), (N + 7, N + 10), (N + 11, N + 3)]
    rcases hStep5 with ⟨net1, hRun5, hC1, hnid1, hTr5, hD0_1, hD1_1, hLoop1, hnd1, hkeep1⟩
    have hLoop1' : CleanLoopGadget net1 lid (.node (a0 + 1 + m) .p1) := by
      rwa [show a0 + (m + 1) = a0 + 1 + m by omega] at hLoop1
    -- Step 2: Recurse on `m` with `(N+1, N+5, N+9)` down `f0+1..f0+m`, `topDst' = a0.p1`!
    have hRec := ih hC1 (a0 + 1) (f0 + 1) (N + 1) (N + 5) (N + 9) lid (.node a0 .p1)
      hD1_1 hLoop1'
      (fun j hj => by
        obtain ⟨u, hu, hid, ht⟩ := hApps (j + 1) (Nat.succ_lt_succ hj)
        refine ⟨u, hnd1 u hu (hid ▸ (hneA (j + 1) (Nat.succ_lt_succ hj)).1) (hid ▸ (hneA (j + 1) (Nat.succ_lt_succ hj)).2.1)
          (hid ▸ (hneA (j + 1) (Nat.succ_lt_succ hj)).2.2.1) (hid ▸ ((hneF 0 (Nat.zero_lt_succ _)).2.2.2.2 (j + 1) (Nat.succ_lt_succ hj)).symm),
          by omega, ht⟩)
      (by
        obtain ⟨w, hw⟩ := hCh 0 (Nat.zero_lt_succ m)
        refine ⟨w, hkeep1 _ hw (fun id hid sl => ?_)⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
        rcases hid with rfl | rfl | rfl | rfl
        · exact ⟨endpoint_ne_of_id_ne (hneA 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).1, endpoint_ne_of_id_ne (hneA 0 (Nat.zero_lt_succ _)).1⟩
        · exact ⟨endpoint_ne_of_id_ne (hneA 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).2.1, endpoint_ne_of_id_ne (hneA 0 (Nat.zero_lt_succ _)).2.1⟩
        · exact ⟨endpoint_ne_of_id_ne (hneA 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).2.2.1, endpoint_ne_of_id_ne (hneA 0 (Nat.zero_lt_succ _)).2.2.1⟩
        · exact ⟨endpoint_ne_of_id_ne ((hneF 0 (Nat.zero_lt_succ _)).2.2.2.2 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).symm, endpoint_ne_of_id_ne ((hneF 0 (Nat.zero_lt_succ _)).2.2.2.2 0 (Nat.zero_lt_succ _)).symm⟩)
      (fun j hj => by
        obtain ⟨w, hw⟩ := hCh (j + 1) (Nat.succ_lt_succ hj)
        have hw' : ⟨.node (a0 + 1 + j + 1) .p2, .node (a0 + 1 + j) .p1, w⟩ ∈ net.wires := by
          simpa only [show a0 + (j + 1) + 1 = a0 + 1 + j + 1 by omega, show a0 + (j + 1) = a0 + 1 + j by omega] using hw
        refine ⟨w, hkeep1 _ hw' (fun id hid sl => ?_)⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
        rcases hid with rfl | rfl | rfl | rfl
        · exact ⟨endpoint_ne_of_id_ne (by have := (hneA (j + 2) (by omega)).1; omega), endpoint_ne_of_id_ne (by have := (hneA (j + 1) (by omega)).1; omega)⟩
        · exact ⟨endpoint_ne_of_id_ne (by have := (hneA (j + 2) (by omega)).2.1; omega), endpoint_ne_of_id_ne (by have := (hneA (j + 1) (by omega)).2.1; omega)⟩
        · exact ⟨endpoint_ne_of_id_ne (by have := (hneA (j + 2) (by omega)).2.2.1; omega), endpoint_ne_of_id_ne (by have := (hneA (j + 1) (by omega)).2.2.1; omega)⟩
        · exact ⟨endpoint_ne_of_id_ne (by have := (hneF 0 (Nat.zero_lt_succ _)).2.2.2.2 (j + 2) (by omega); omega), endpoint_ne_of_id_ne (by have := (hneF 0 (Nat.zero_lt_succ _)).2.2.2.2 (j + 1) (by omega); omega)⟩)
      (fun j hj => by
        obtain ⟨u, hu, hid, ht, hfp⟩ := hFans (j + 1) (Nat.succ_lt_succ hj)
        refine ⟨u, hnd1 u hu (hid ▸ (hneF (j + 1) (Nat.succ_lt_succ hj)).1) (hid ▸ (hneF (j + 1) (Nat.succ_lt_succ hj)).2.1)
          (hid ▸ (hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.1) (by omega), by omega, ht, hfp⟩)
      (fun j hj => by
        obtain ⟨w, hw⟩ := hF1 (j + 1) (Nat.succ_lt_succ hj)
        have hw' : ⟨.node (f0 + 1 + j) .p1, .node (a0 + 1 + j) .p0, w⟩ ∈ net.wires := by
          simpa only [show f0 + (j + 1) = f0 + 1 + j by omega, show a0 + (j + 1) = a0 + 1 + j by omega] using hw
        refine ⟨w, hkeep1 _ hw' (fun id hid sl => ?_)⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
        rcases hid with rfl | rfl | rfl | rfl
        · exact ⟨endpoint_ne_of_id_ne (by have := (hneF (j + 1) (Nat.succ_lt_succ hj)).1; omega), endpoint_ne_of_id_ne (by have := (hneA (j + 1) (by omega)).1; omega)⟩
        · exact ⟨endpoint_ne_of_id_ne (by have := (hneF (j + 1) (Nat.succ_lt_succ hj)).2.1; omega), endpoint_ne_of_id_ne (by have := (hneA (j + 1) (by omega)).2.1; omega)⟩
        · exact ⟨endpoint_ne_of_id_ne (by have := (hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.1; omega), endpoint_ne_of_id_ne (by have := (hneA (j + 1) (by omega)).2.2.1; omega)⟩
        · exact ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by have := (hneF 0 (Nat.zero_lt_succ _)).2.2.2.2 (j + 1) (by omega); omega)⟩)
      (fun j hj => by
        obtain ⟨w, hw⟩ := hF2 (j + 1) (Nat.succ_lt_succ hj)
        have hw' : ⟨.node (f0 + 1 + j) .p2, fanChainTarget (f0 + 1 + j + 1) (a0 + 1 + j + 1) (m - 1 - j), w⟩ ∈ net.wires := by
          simpa only [show f0 + (j + 1) = f0 + 1 + j by omega, show f0 + (j + 1) + 1 = f0 + 1 + j + 1 by omega,
                      show a0 + (j + 1) + 1 = a0 + 1 + j + 1 by omega, show m + 1 - 1 - (j + 1) = m - 1 - j by omega] using hw
        refine ⟨w, hkeep1 _ hw' (fun id hid sl => ?_)⟩
        have hltD : ∀ id ∈ [lD, dD, aD, f0], fanChainTarget (f0 + 1 + j + 1) (a0 + 1 + j + 1) (m - 1 - j) ≠ .node id sl := by
          intro id' hid'
          cases hm' : m - 1 - j with
          | zero =>
            simp only [fanChainTarget, List.mem_cons, List.not_mem_nil, or_false] at hid' ⊢
            rcases hid' with rfl | rfl | rfl | rfl
            · exact endpoint_ne_of_id_ne (by have := (hneA (j + 2) (by omega)).1; omega)
            · exact endpoint_ne_of_id_ne (by have := (hneA (j + 2) (by omega)).2.1; omega)
            · exact endpoint_ne_of_id_ne (by have := (hneA (j + 2) (by omega)).2.2.1; omega)
            · exact endpoint_ne_of_id_ne (by have := (hneF 0 (Nat.zero_lt_succ _)).2.2.2.2 (j + 2) (by omega); omega)
          | succ _ =>
            simp only [fanChainTarget, List.mem_cons, List.not_mem_nil, or_false] at hid' ⊢
            rcases hid' with rfl | rfl | rfl | rfl
            · exact endpoint_ne_of_id_ne (by have := (hneF (j + 2) (by omega)).1; omega)
            · exact endpoint_ne_of_id_ne (by have := (hneF (j + 2) (by omega)).2.1; omega)
            · exact endpoint_ne_of_id_ne (by have := (hneF (j + 2) (by omega)).2.2.1; omega)
            · exact endpoint_ne_of_id_ne (by omega)
        refine ⟨?_, hltD id hid⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
        rcases hid with rfl | rfl | rfl | rfl
        · exact endpoint_ne_of_id_ne (by have := (hneF (j + 1) (Nat.succ_lt_succ hj)).1; omega)
        · exact endpoint_ne_of_id_ne (by have := (hneF (j + 1) (Nat.succ_lt_succ hj)).2.1; omega)
        · exact endpoint_ne_of_id_ne (by have := (hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.1; omega)
        · exact endpoint_ne_of_id_ne (by omega))
      (fun j hj => by
        have hlt := hlt_a (j + 1) (Nat.succ_lt_succ hj)
        have hlt' : a0 + 1 + j < N := by rwa [show a0 + 1 + j = a0 + (j + 1) by omega]
        exact ⟨ne_lt_add hlt' 1, ne_lt_add hlt' 5, ne_lt_add hlt' 9,
          by have := (hneA (j + 1) (Nat.succ_lt_succ hj)).2.2.2; rwa [show a0 + 1 + j = a0 + (j + 1) by omega]⟩)
      (fun j hj => by
        have hlt := hlt_f (j + 1) (Nat.succ_lt_succ hj)
        have hlt' : f0 + 1 + j < N := by rwa [show f0 + 1 + j = f0 + (j + 1) by omega]
        exact ⟨ne_lt_add hlt' 1, ne_lt_add hlt' 5, ne_lt_add hlt' 9,
          by have := (hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.2.1; rwa [show f0 + 1 + j = f0 + (j + 1) by omega],
          fun i hi => by
            have := (hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.2.2 (i + 1) (Nat.succ_lt_succ hi)
            rwa [show f0 + 1 + j = f0 + (j + 1) by omega, show a0 + 1 + i = a0 + (i + 1) by omega]⟩)
      ⟨ne_lt_add hlt_lid 1, ne_lt_add hlt_lid 5, ne_lt_add hlt_lid 9⟩
      (fun sl => by
        have ha0lt : a0 < N := by have := hlt_a 0 (Nat.zero_lt_succ _); simpa only [Nat.add_zero] using this
        exact ⟨endpoint_ne_of_id_ne (ne_lt_add ha0lt 1),
          endpoint_ne_of_id_ne (ne_lt_add ha0lt 5),
          endpoint_ne_of_id_ne (ne_lt_add ha0lt 9),
          endpoint_ne_of_id_ne (by have := (hneA 0 (Nat.zero_lt_succ _)).2.2.2; simpa only [Nat.add_zero] using this),
          fun j hj => endpoint_ne_of_id_ne (by rw [Nat.add_assoc]; exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.add_pos_left Nat.zero_lt_one j))),
          fun j hj => endpoint_ne_of_id_ne (by
            have h := ((hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.2.2 0 (Nat.zero_lt_succ _)).symm
            rw [Nat.add_zero] at h; rw [show f0 + 1 + j = f0 + (j + 1) by omega]; exact h)⟩)
    rcases hRec with ⟨schedR, gsR, netF, pnsR, hRunR, hCommR, hCF, hTrR, hSpR, hBotR, hLoopF, hRngR, hndF, hkeepF⟩
    have ha0lt : a0 < N := by have := hlt_a 0 (Nat.zero_lt_succ _); simpa only [Nat.add_zero] using this
    obtain ⟨uA0, huA0, huA0id, huA0t⟩ := hApps 0 (Nat.zero_lt_succ _)
    have huA0id' : uA0.id = a0 := by simpa only [Nat.add_zero] using huA0id
    have huA0_1 : uA0 ∈ net1.nodes := hnd1 uA0 huA0
      (huA0id ▸ (hneA 0 (Nat.zero_lt_succ _)).1) (huA0id ▸ (hneA 0 (Nat.zero_lt_succ _)).2.1)
      (huA0id ▸ (hneA 0 (Nat.zero_lt_succ _)).2.2.1) (huA0id ▸ ((hneF 0 (Nat.zero_lt_succ _)).2.2.2.2 0 (Nat.zero_lt_succ _)).symm)
    have huA0_F : uA0 ∈ netF.nodes := hndF uA0 huA0_1
      (huA0id' ▸ ne_lt_add ha0lt 1) (huA0id' ▸ ne_lt_add ha0lt 5) (huA0id' ▸ ne_lt_add ha0lt 9)
      (fun j hj => by
        rw [huA0id']
        have h := ((hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.2.2 0 (Nat.zero_lt_succ _)).symm
        rw [Nat.add_zero] at h; rw [show f0 + 1 + j = f0 + (j + 1) by omega]; exact h)
    have hltTop : ∀ id sl, topDst = .node id sl → id < N := (hC.wf.wireLt _ hwTop).2
    have hwTop_1 : ⟨.node a0 .p2, topDst, wTop⟩ ∈ net1.wires := hkeep1 _ hwTop (fun id hid sl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
      rcases hid with rfl | rfl | rfl | rfl
      · exact ⟨endpoint_ne_of_id_ne (by have := (hneA 0 (Nat.zero_lt_succ _)).1; simpa only [Nat.add_zero] using this), (hTopNe sl).1⟩
      · exact ⟨endpoint_ne_of_id_ne (by have := (hneA 0 (Nat.zero_lt_succ _)).2.1; simpa only [Nat.add_zero] using this), (hTopNe sl).2.1⟩
      · exact ⟨endpoint_ne_of_id_ne (by have := (hneA 0 (Nat.zero_lt_succ _)).2.2.1; simpa only [Nat.add_zero] using this), (hTopNe sl).2.2.1⟩
      · exact ⟨endpoint_ne_of_id_ne (by have := ((hneF 0 (Nat.zero_lt_succ _)).2.2.2.2 0 (Nat.zero_lt_succ _)).symm; simpa only [Nat.add_zero] using this),
               by have := (hTopNe sl).2.2.2.2.2 0 (Nat.zero_lt_succ _); simpa only [Nat.add_zero] using this⟩)
    have hwTop_F : ⟨.node a0 .p2, topDst, wTop⟩ ∈ netF.wires := hkeepF _ hwTop_1 (fun sl =>
      ⟨endpoint_ne_of_id_ne (ne_lt_add ha0lt 1), fun h => Nat.not_lt_of_ge (Nat.le_add_right N 1) (hltTop _ sl h),
       endpoint_ne_of_id_ne (ne_lt_add ha0lt 5), fun h => Nat.not_lt_of_ge (Nat.le_add_right N 5) (hltTop _ sl h),
       endpoint_ne_of_id_ne (ne_lt_add ha0lt 9), fun h => Nat.not_lt_of_ge (Nat.le_add_right N 9) (hltTop _ sl h),
       fun j hj => ⟨endpoint_ne_of_id_ne (by
           have h := ((hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.2.2 0 (Nat.zero_lt_succ _)).symm
           rw [Nat.add_zero] at h; rw [show f0 + 1 + j = f0 + (j + 1) by omega]; exact h),
         by have := (hTopNe sl).2.2.2.2.2 (j + 1) (Nat.succ_lt_succ hj); rwa [show f0 + (j + 1) = f0 + 1 + j by omega] at this⟩⟩)
    have hD0_F : CleanDGadget netF N (N + 4) (N + 8) (.node a0 .p0) :=
      cleanDGadget_preserve hD0_1
        (fun nd hnd h => by
          rcases h with h | h | h
          · exact hndF nd hnd (h ▸ ne_self_add (by decide)) (h ▸ ne_self_add (by decide)) (h ▸ ne_self_add (by decide)) (fun j hj => h ▸ ne_self_lt (by have := hlt_f (j + 1) (Nat.succ_lt_succ hj); rwa [show f0 + 1 + j = f0 + (j + 1) by omega]))
          · exact hndF nd hnd (h ▸ ne_add_add (by decide)) (h ▸ ne_add_add (by decide)) (h ▸ ne_add_add (by decide)) (fun j hj => h ▸ ne_add_lt (by have := hlt_f (j + 1) (Nat.succ_lt_succ hj); rwa [show f0 + 1 + j = f0 + (j + 1) by omega]) 4)
          · exact hndF nd hnd (h ▸ ne_add_add (by decide)) (h ▸ ne_add_add (by decide)) (h ▸ ne_add_add (by decide)) (fun j hj => h ▸ ne_add_lt (by have := hlt_f (j + 1) (Nat.succ_lt_succ hj); rwa [show f0 + 1 + j = f0 + (j + 1) by omega]) 8))
        (fun e he hs hd => hkeepF e he (fun sl => by
          have hne_of : ∀ (x : Nat) (hx : x = N ∨ x = N + 4 ∨ x = N + 8) (id : Nat),
              (id = N + 1 ∨ id = N + 5 ∨ id = N + 9 ∨ ∃ j < m, id = f0 + 1 + j) → x ≠ id := by
            intro x hx id hid
            rcases hx with rfl | rfl | rfl <;> rcases hid with rfl | rfl | rfl | ⟨j, hj, rfl⟩
            · exact ne_self_add (by decide)
            · exact ne_self_add (by decide)
            · exact ne_self_add (by decide)
            · exact ne_self_lt (by have := hlt_f (j + 1) (Nat.succ_lt_succ hj); rwa [show f0 + 1 + j = f0 + (j + 1) by omega])
            · exact ne_add_add (by decide)
            · exact ne_add_add (by decide)
            · exact ne_add_add (by decide)
            · exact ne_add_lt (by have := hlt_f (j + 1) (Nat.succ_lt_succ hj); rwa [show f0 + 1 + j = f0 + (j + 1) by omega]) 4
            · exact ne_add_add (by decide)
            · exact ne_add_add (by decide)
            · exact ne_add_add (by decide)
            · exact ne_add_lt (by have := hlt_f (j + 1) (Nat.succ_lt_succ hj); rwa [show f0 + 1 + j = f0 + (j + 1) by omega]) 8
          have h1 : ∀ id, (id = N + 1 ∨ id = N + 5 ∨ id = N + 9 ∨ ∃ j < m, id = f0 + 1 + j) → e.src ≠ .node id sl ∧ e.dst ≠ .node id sl := by
            intro id hid
            have hneS : e.src ≠ .node id sl := by
              rcases hs with h | h | h | h | h
              · rw [h]; exact endpoint_ne_of_id_ne (hne_of N (Or.inl rfl) id hid)
              · rw [h]; exact endpoint_ne_of_id_ne (hne_of N (Or.inl rfl) id hid)
              · rw [h]; exact endpoint_ne_of_id_ne (hne_of (N + 4) (Or.inr (Or.inl rfl)) id hid)
              · rw [h]; exact endpoint_ne_of_id_ne (hne_of (N + 4) (Or.inr (Or.inl rfl)) id hid)
              · rw [h]; exact endpoint_ne_of_id_ne (hne_of (N + 8) (Or.inr (Or.inr rfl)) id hid)
            have hneD : e.dst ≠ .node id sl := by
              rcases hd with h | h | h | h | h
              · rw [h]; rcases hid with rfl | rfl | rfl | ⟨j, hj, rfl⟩
                · exact endpoint_ne_of_id_ne (ne_lt_add ha0lt 1)
                · exact endpoint_ne_of_id_ne (ne_lt_add ha0lt 5)
                · exact endpoint_ne_of_id_ne (ne_lt_add ha0lt 9)
                · exact endpoint_ne_of_id_ne (by
                    have h0 := ((hneF (j + 1) (Nat.succ_lt_succ hj)).2.2.2.2 0 (Nat.zero_lt_succ _)).symm
                    rw [Nat.add_zero] at h0; rw [show f0 + 1 + j = f0 + (j + 1) by omega]; exact h0)
              · rw [h]; exact endpoint_ne_of_id_ne (hne_of (N + 4) (Or.inr (Or.inl rfl)) id hid)
              · rw [h]; exact endpoint_ne_of_id_ne (hne_of (N + 8) (Or.inr (Or.inr rfl)) id hid)
              · rw [h]; exact endpoint_ne_of_id_ne (hne_of (N + 8) (Or.inr (Or.inr rfl)) id hid)
              · rw [h]; exact endpoint_ne_of_id_ne (hne_of N (Or.inl rfl) id hid)
            exact ⟨hneS, hneD⟩
          exact ⟨(h1 _ (Or.inl rfl)).1, (h1 _ (Or.inl rfl)).2,
                 (h1 _ (Or.inr (Or.inl rfl))).1, (h1 _ (Or.inr (Or.inl rfl))).2,
                 (h1 _ (Or.inr (Or.inr (Or.inl rfl)))).1, (h1 _ (Or.inr (Or.inr (Or.inl rfl)))).2,
                 fun j hj => h1 _ (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩)))⟩))
    have hSpF : EvalSpine netF topDst (gsR ++ [(N, N + 4, N + 8, a0)]) := by
      refine evalSpine_append_singleton hSpR hD0_F ⟨uA0, huA0_F, huA0id', huA0t⟩ ⟨wTop, hwTop_F⟩
        ⟨ne_lt_self ha0lt, ne_lt_add ha0lt 4, ne_lt_add ha0lt 8⟩
        (fun id hid sl => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
          rcases hid with rfl | rfl | rfl | rfl
          · exact fun h => Nat.lt_irrefl N (hltTop _ sl h)
          · exact fun h => Nat.not_lt_of_ge (Nat.le_add_right N 4) (hltTop _ sl h)
          · exact fun h => Nat.not_lt_of_ge (Nat.le_add_right N 8) (hltTop _ sl h)
          · exact by have := (hTopNe sl).2.2.2.2.1 0 (Nat.zero_lt_succ _); simpa only [Nat.add_zero] using this)
        (fun x hx => by
          rcases hRngR x hx with ⟨hx1, hx2, hx3, j, hj, hx4⟩
          rw [hnid1] at hx1 hx2 hx3
          have hja : a0 + 1 + j < N := by have := hlt_a (j + 1) (Nat.succ_lt_succ hj); rwa [show a0 + 1 + j = a0 + (j + 1) by omega]
          have hge12_ne : ∀ {y : Nat} (hy : y = N + 1 ∨ y = N + 5 ∨ y = N + 9 ∨ N + 12 ≤ y),
              y ≠ N ∧ y ≠ N + 4 ∧ y ≠ N + 8 ∧ y ≠ a0 := by
            intro y hy
            rcases hy with rfl | rfl | rfl | h12
            · exact ⟨ne_add_self (by decide), ne_add_add (by decide), ne_add_add (by decide), ne_add_lt ha0lt 1⟩
            · exact ⟨ne_add_self (by decide), ne_add_add (by decide), ne_add_add (by decide), ne_add_lt ha0lt 5⟩
            · exact ⟨ne_add_self (by decide), ne_add_add (by decide), ne_add_add (by decide), ne_add_lt ha0lt 9⟩
            · exact ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 12)) h12),
                     Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 4 < 12) N) h12),
                     Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 8 < 12) N) h12),
                     Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha0lt (Nat.le_add_right N 12)) h12)⟩
          have h1 := hge12_ne (hx1.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h))))
          have h2 := hge12_ne (hx2.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h))))
          have h3 := hge12_ne (hx3.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h))))
          have h4 : x.2.2.2 ≠ N ∧ x.2.2.2 ≠ N + 4 ∧ x.2.2.2 ≠ N + 8 ∧ x.2.2.2 ≠ a0 := by
            rw [hx4]
            exact ⟨ne_lt_self hja, ne_lt_add hja 4, ne_lt_add hja 8,
              Nat.ne_of_gt (by rw [Nat.add_assoc]; exact Nat.lt_add_of_pos_right (Nat.add_pos_left Nat.zero_lt_one j))⟩
          exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
                 h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2⟩)
    refine ⟨sched5 ++ schedR, gsR ++ [(N, N + 4, N + 8, a0)], netF, [none, some .comm, none, some .ann, some .ann] ++ pnsR,
            runOpSched_append_pair hRun5 hRunR, ?_, hCF, validNBH1LoopTrace_append_pair hRun5 hTr5 hTrR,
            hSpF, ?_, ?_, ?_, ?_, ?_⟩
    · rw [count_comm_append, hCommR]; show 1 + m = m + 1; exact Nat.add_comm 1 m
    · cases gsR with
      | nil => exact False.elim hBotR
      | cons hd _ =>
        rcases hd with ⟨_, _, _, botApp⟩
        simp only [List.cons_append] at hBotR ⊢; rw [hBotR]; omega
    · rwa [show a0 + 1 + m = a0 + (m + 1) by omega] at hLoopF
    · intro x hx
      rcases List.mem_append.mp hx with hxr | hxt
      · rcases hRngR x hxr with ⟨hx1, hx2, hx3, j, hj, hx4⟩
        rw [hnid1] at hx1 hx2 hx3
        have hleN : ∀ {y : Nat}, (y = N + 1 ∨ y = N + 5 ∨ y = N + 9 ∨ N + 12 ≤ y) → N ≤ y := by
          intro y hy; rcases hy with rfl | rfl | rfl | h12
          · exact Nat.le_add_right N 1
          · exact Nat.le_add_right N 5
          · exact Nat.le_add_right N 9
          · exact Nat.le_trans (Nat.le_add_right N 12) h12
        exact ⟨Or.inr (hleN (hx1.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h))))),
               Or.inr (hleN (hx2.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h))))),
               Or.inr (hleN (hx3.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h))))),
               j + 1, Nat.succ_lt_succ hj, by rw [hx4]; omega⟩
      · simp only [List.mem_singleton] at hxt; subst hxt
        exact ⟨Or.inr (Nat.le_refl N), Or.inr (Nat.le_add_right N 4), Or.inr (Nat.le_add_right N 8), 0, Nat.zero_lt_succ _, rfl⟩
    · intro nd hnd h1 h2 h3 hF
      have hlt := hC.wf.idLt nd hnd
      exact hndF nd (hnd1 nd hnd h1 h2 h3 (by have := hF 0 (Nat.zero_lt_succ _); simpa only [Nat.add_zero] using this))
        (ne_lt_add hlt 1) (ne_lt_add hlt 5) (ne_lt_add hlt 9)
        (fun j hj => by have := hF (j + 1) (Nat.succ_lt_succ hj); rwa [show f0 + 1 + j = f0 + (j + 1) by omega])
    · intro e he hne
      have hlt := hC.wf.wireLt e he
      have h1 := hkeep1 e he (fun id hid sl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
        rcases hid with rfl | rfl | rfl | rfl
        · exact ⟨(hne sl).1, (hne sl).2.1⟩
        · exact ⟨(hne sl).2.2.1, (hne sl).2.2.2.1⟩
        · exact ⟨(hne sl).2.2.2.2.1, (hne sl).2.2.2.2.2.1⟩
        · exact ⟨by have := ((hne sl).2.2.2.2.2.2 0 (Nat.zero_lt_succ _)).1; simpa only [Nat.add_zero] using this,
                 by have := ((hne sl).2.2.2.2.2.2 0 (Nat.zero_lt_succ _)).2; simpa only [Nat.add_zero] using this⟩)
      exact hkeepF e h1 (fun sl =>
        ⟨nat_wireLt_src_ne_add hlt 1 sl, nat_wireLt_dst_ne_add hlt 1 sl,
         nat_wireLt_src_ne_add hlt 5 sl, nat_wireLt_dst_ne_add hlt 5 sl,
         nat_wireLt_src_ne_add hlt 9 sl, nat_wireLt_dst_ne_add hlt 9 sl,
         fun j hj => ⟨by have := ((hne sl).2.2.2.2.2.2 (j + 1) (Nat.succ_lt_succ hj)).1; rwa [show f0 + (j + 1) = f0 + 1 + j by omega] at this,
                      by have := ((hne sl).2.2.2.2.2.2 (j + 1) (Nat.succ_lt_succ hj)).2; rwa [show f0 + (j + 1) = f0 + 1 + j by omega] at this⟩⟩)

/-- **INDUCTION 2 (`applyDChain`)**: Evaluates an arbitrary bottom-up `EvalSpine net .root gs` onto
    `CleanLoopGadget net lid` (`4 * gs.length` steps, `0` extra `COMM`s), terminating with a surviving
    root `.loop finalId` lambda wired to `.root` and obeying `H1Ok`! -/
private theorem applyDChain (gs : List (Nat × Nat × Nat × Nat)) :
    ∀ {net : OpNet}, CleanOpState net → ∀ (lid : Nat),
      EvalSpine net .root gs →
      CleanLoopGadget net lid (spineNextDst .root gs) →
      (∀ x ∈ gs, lid ≠ x.1 ∧ lid ≠ x.2.1 ∧ lid ≠ x.2.2.1 ∧ lid ≠ x.2.2.2) →
      ∃ (sched : List (Nat × Nat)) (finalId : Nat) (netF : OpNet) (pns : List (Option PNKind)),
        runOpSched (fun _ => nativeBetaBridge) net sched = (netF, pns) ∧
        pns.count (some .comm) = 0 ∧
        CleanOpState netF ∧
        ValidNBH1LoopTrace net sched ∧
        CleanLoopGadget netF finalId .root := by
  induction gs with
  | nil =>
    intro net hC lid _ hLoop _
    obtain ⟨_, heL, hwL⟩ := hLoop.hasWL
    exact ⟨[], lid, net, [], rfl, rfl, hC, ⟨singleLoopCert hC heL hwL⟩, hLoop⟩
  | cons hd rest ih =>
    intro net hC lid hSp hLoop hLidDisj
    rcases hd with ⟨lD, dD, aD, appId⟩
    rcases hSp with ⟨hD, hApp, hOut, hneA, hneNext, hdisj, hrest⟩
    have hLidHd := hLidDisj (lD, dD, aD, appId) (List.mem_cons_self ..)
    have hnextNe : ∀ id ∈ [lD, dD, aD, appId, lid], ∀ sl, spineNextDst .root rest ≠ .node id sl := by
      intro id hid sl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
      rcases hid with hid | hid | hid | hid | hid
      · rw [hid]; exact hneNext lD (by simp) sl
      · rw [hid]; exact hneNext dD (by simp) sl
      · rw [hid]; exact hneNext aD (by simp) sl
      · rw [hid]; exact hneNext appId (by simp) sl
      · rw [hid]; cases rest with
        | nil => intro hc; cases hc
        | cons nxt _ =>
          have hL := hLidDisj nxt (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          exact endpoint_ne_of_id_ne hL.2.2.2.symm
    have hStep4 := macro_applyD_to_loop_step4 hC hD hLoop hApp hOut hneA hLidHd hnextNe
    let sched4 : List (Nat × Nat) := [(lD, appId), (lid, dD), (net.nextId + 2, net.nextId + 3), (net.nextId, aD)]
    rcases hStep4 with ⟨net1, hRun4, hC1, _, hTr4, hLoop1, hnd1, hkeep1⟩
    have hrest_lt := evalSpine_lt hC.wf hrest
    have hne5 : ∀ (k : Nat) (x : Nat × Nat × Nat × Nat),
        (k = x.1 ∨ k = x.2.1 ∨ k = x.2.2.1 ∨ k = x.2.2.2) →
        (lD ≠ x.1 ∧ lD ≠ x.2.1 ∧ lD ≠ x.2.2.1 ∧ lD ≠ x.2.2.2 ∧
         dD ≠ x.1 ∧ dD ≠ x.2.1 ∧ dD ≠ x.2.2.1 ∧ dD ≠ x.2.2.2 ∧
         aD ≠ x.1 ∧ aD ≠ x.2.1 ∧ aD ≠ x.2.2.1 ∧ aD ≠ x.2.2.2 ∧
         appId ≠ x.1 ∧ appId ≠ x.2.1 ∧ appId ≠ x.2.2.1 ∧ appId ≠ x.2.2.2) →
        (lid ≠ x.1 ∧ lid ≠ x.2.1 ∧ lid ≠ x.2.2.1 ∧ lid ≠ x.2.2.2) →
        k ≠ lD ∧ k ≠ dD ∧ k ≠ aD ∧ k ≠ appId ∧ k ≠ lid := by
      intro k x hk hd0 hl0
      rcases hk with rfl | rfl | rfl | rfl
      · exact ⟨hd0.1.symm, hd0.2.2.2.2.1.symm, hd0.2.2.2.2.2.2.2.2.1.symm, hd0.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hl0.1.symm⟩
      · exact ⟨hd0.2.1.symm, hd0.2.2.2.2.2.1.symm, hd0.2.2.2.2.2.2.2.2.2.1.symm, hd0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hl0.2.1.symm⟩
      · exact ⟨hd0.2.2.1.symm, hd0.2.2.2.2.2.2.1.symm, hd0.2.2.2.2.2.2.2.2.2.2.1.symm, hd0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hl0.2.2.1.symm⟩
      · exact ⟨hd0.2.2.2.1.symm, hd0.2.2.2.2.2.2.2.1.symm, hd0.2.2.2.2.2.2.2.2.2.2.2.1.symm, hd0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm, hl0.2.2.2.symm⟩
    have hSp1 : EvalSpine net1 .root rest :=
      evalSpine_preserve hrest
        (fun x hx nd hnd h => by
          have hk := hne5 nd.id x h (hdisj x hx) (hLidDisj x (List.mem_cons_of_mem _ hx))
          exact hnd1 nd hnd hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2)
        (fun e he ⟨x, hx, slS, hS⟩ hD' => hkeep1 e he (fun id hid sl => by
          have hmem5 : ∀ {k : Nat}, k ≠ lD ∧ k ≠ dD ∧ k ≠ aD ∧ k ≠ appId ∧ k ≠ lid → k ≠ id := by
            intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
            rcases hid with rfl | rfl | rfl | rfl | rfl
            · exact hk.1
            · exact hk.2.1
            · exact hk.2.2.1
            · exact hk.2.2.2.1
            · exact hk.2.2.2.2
          have hneS : e.src ≠ .node id sl := by
            rcases hS with h | h | h | h
            · rw [h]; exact endpoint_ne_of_id_ne (hmem5 (hne5 x.1 x (Or.inl rfl) (hdisj x hx) (hLidDisj x (List.mem_cons_of_mem _ hx))))
            · rw [h]; exact endpoint_ne_of_id_ne (hmem5 (hne5 x.2.1 x (Or.inr (Or.inl rfl)) (hdisj x hx) (hLidDisj x (List.mem_cons_of_mem _ hx))))
            · rw [h]; exact endpoint_ne_of_id_ne (hmem5 (hne5 x.2.2.1 x (Or.inr (Or.inr (Or.inl rfl))) (hdisj x hx) (hLidDisj x (List.mem_cons_of_mem _ hx))))
            · rw [h]; exact endpoint_ne_of_id_ne (hmem5 (hne5 x.2.2.2 x (Or.inr (Or.inr (Or.inr rfl))) (hdisj x hx) (hLidDisj x (List.mem_cons_of_mem _ hx))))
          have hneD : e.dst ≠ .node id sl := by
            rcases hD' with hr | ⟨y, hy, slD, hDy⟩
            · rw [hr]; intro hc; cases hc
            · rcases hDy with h | h | h | h
              · rw [h]; exact endpoint_ne_of_id_ne (hmem5 (hne5 y.1 y (Or.inl rfl) (hdisj y hy) (hLidDisj y (List.mem_cons_of_mem _ hy))))
              · rw [h]; exact endpoint_ne_of_id_ne (hmem5 (hne5 y.2.1 y (Or.inr (Or.inl rfl)) (hdisj y hy) (hLidDisj y (List.mem_cons_of_mem _ hy))))
              · rw [h]; exact endpoint_ne_of_id_ne (hmem5 (hne5 y.2.2.1 y (Or.inr (Or.inr (Or.inl rfl))) (hdisj y hy) (hLidDisj y (List.mem_cons_of_mem _ hy))))
              · rw [h]; exact endpoint_ne_of_id_ne (hmem5 (hne5 y.2.2.2 y (Or.inr (Or.inr (Or.inr rfl))) (hdisj y hy) (hLidDisj y (List.mem_cons_of_mem _ hy))))
          exact ⟨hneS, hneD⟩))
    have hRec := ih hC1 (net.nextId + 1) hSp1 hLoop1 (fun x hx => by
      have hlt := hrest_lt x hx
      exact ⟨ne_add_lt hlt.1 1, ne_add_lt hlt.2.1 1, ne_add_lt hlt.2.2.1 1, ne_add_lt hlt.2.2.2 1⟩)
    rcases hRec with ⟨schedR, finalId, netF, pnsR, hRunR, hCommR, hCF, hTrR, hLoopF⟩
    refine ⟨sched4 ++ schedR, finalId, netF, [none, none, some .ann, none] ++ pnsR,
            runOpSched_append_pair hRun4 hRunR, ?_, hCF,
            validNBH1LoopTrace_append_pair hRun4 hTr4 hTrR, hLoopF⟩
    rw [count_comm_append, hCommR]; rfl



/-! ### Part 4D.7: Shared `C_{n+1} D M_loop` Driver, Exact `CleanOpState` Compilation, & Flagship Theorem -/

/-- Shared operational driver: starting from ANY `CleanOpState net` containing compiled `C_{n+1} D`
    (`nodes 0..7+2n`) wired to ANY `CleanLoopGadget net (8 + 2 * n) (.node 0 .p1)`, executes:
    - `beta(2, 1)` + `beta(3, 0)` (2 `offSpine` betas),
    - `pushDChain n` (`5n` steps, emitting **EXACTLY `n` live `some .comm` events**!),
    - `applyDChain` (`4(n+1)` steps, evaluating `D_n (... (D_0 M_loop))` bottom-up to `.root`!),
    and certifies `OpNetFreshWF`, `HasNBH1Typing netF finalId`, exact root & loop wires, and `(H1)`! -/
private theorem run_Cn_D_loop_core (n : Nat) {net : OpNet} (hC : CleanOpState net)
    (hN0 : (⟨0, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes)
    (hN1 : (⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes)
    (hN2 : (⟨2, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes)
    (hN3 : (⟨3, .posTag .lam, 0, PosHomeo.id, 0, []⟩ : OpNode) ∈ net.nodes)
    (hApps : ∀ j < n + 1, ∃ uA ∈ net.nodes, uA.id = 4 + j ∧ uA.tag = .negTag .app)
    (hFans : ∀ j < n, ∃ uF ∈ net.nodes, uF.id = 5 + n + j ∧ uF.tag = .negTag .dupNeg ∧ uF.fanPt = PosRat.one)
    (hD0 : CleanDGadget net (5 + 2 * n) (7 + 2 * n) (6 + 2 * n) (.node 1 .p1))
    (hLoop0 : CleanLoopGadget net (8 + 2 * n) (.node 0 .p1))
    (hW_0r : ⟨.node 0 .p2, .root, PosHomeo.id⟩ ∈ net.wires)
    (hW_10 : ⟨.node 1 .p2, .node 0 .p0, PosHomeo.id⟩ ∈ net.wires)
    (hW_21 : ⟨.node 2 .p0, .node 1 .p0, PosHomeo.id⟩ ∈ net.wires)
    (hW_32 : ⟨.node 3 .p0, .node 2 .p2, PosHomeo.id⟩ ∈ net.wires)
    (hW_43 : ⟨.node 4 .p2, .node 3 .p2, PosHomeo.id⟩ ∈ net.wires)
    (hW_3x : ⟨.node 3 .p1, .node (4 + n) .p1, PosHomeo.id⟩ ∈ net.wires)
    (hW_ch : ∀ j < n, ⟨.node (4 + j + 1) .p2, .node (4 + j) .p1, PosHomeo.id⟩ ∈ net.wires)
    (hW_2f : ⟨.node 2 .p1, fanChainTarget (5 + n) 4 n, fanChainWeight n⟩ ∈ net.wires)
    (hW_f1 : ∀ j < n, ⟨.node (5 + n + j) .p1, .node (4 + j) .p0, iterateHomeo genx 1⟩ ∈ net.wires)
    (hW_f2 : ∀ j < n, ⟨.node (5 + n + j) .p2, fanChainTarget (5 + n + j + 1) (4 + j + 1) (n - 1 - j), fanChainWeight (n - 1 - j)⟩ ∈ net.wires) :
    ∃ (sched : List (Nat × Nat)) (finalId : Nat),
      let res := runOpSched (fun _ => nativeBetaBridge) net sched
      res.2.count (some .comm) = n ∧
      OpNetFreshWF res.1 ∧
      ValidNBH1LoopTrace net sched ∧
      HasNBH1Typing res.1 finalId ∧
      (∃ wR : PosHomeo, ⟨.node finalId .p0, .root, wR⟩ ∈ res.1.wires) ∧
      (∃ wL : PosHomeo, ⟨.node finalId .p1, .node finalId .p2, wL⟩ ∈ res.1.wires) ∧
      (∀ e ∈ res.1.wires, e.src = .node finalId .p1 → e.dst = .node finalId .p2 →
        FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII) := by
  let lid := 8 + 2 * n
  obtain ⟨wD0, hwD0⟩ := hD0.hasW0
  obtain ⟨uLp, huLpm, huLpid, huLpt⟩ := hLoop0.hasL
  obtain ⟨wLp0, hwLp0⟩ := hLoop0.hasW0
  obtain ⟨wLpL, hwLpL, hwLpLok⟩ := hLoop0.hasWL
  -- **STEP 0: `beta(2, 1)` (`offSpine`)**
  have hFT_ne21 : ∀ id ∈ [2, 1], ∀ sl, fanChainTarget (5 + n) 4 n ≠ .node id sl := by
    intro id hid sl
    cases n <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hid; simp only [fanChainTarget]; rcases hid with rfl | rfl <;> exact endpoint_ne_of_id_ne (by omega))
  have hS0 := step_beta_clean hC 2 1 _ _ ⟨.node 2 .p0, .node 1 .p0, PosHomeo.id⟩
    hN2 hN1 hW_21 rfl rfl rfl rfl rfl rfl hW_2f hW_32 hwD0 hW_10
    ⟨hFT_ne21 2 (by simp) .p1, hFT_ne21 2 (by simp) .p2, hFT_ne21 1 (by simp) .p1, hFT_ne21 1 (by simp) .p2⟩
    ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩
    ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩
    ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩
  rcases hS0 with ⟨hfu0, hfv0, hfm0, hpn0, hC1, hnid1, hnd1, hDf_1, h30_1, hkeep1⟩
  generalize hnet1 : (stepOpNet (fun _ => nativeBetaBridge) net 2 1).1 = net1 at *
  have hV0 : ValidNBH1StepLoop net (singleLoopCert hC hwLpL hwLpLok) 2 1 := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu0 hfv0 hfm0 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, show (2 : Nat) ≠ 8 + 2 * n by omega, show (1 : Nat) ≠ 8 + 2 * n by omega]
  have hkeep1_ex : ∀ e ∈ net.wires, (∀ sl, e.src ≠ .node 2 sl ∧ e.dst ≠ .node 2 sl ∧ e.src ≠ .node 1 sl ∧ e.dst ≠ .node 1 sl) → e ∈ net1.wires :=
    fun e he h => hkeep1 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hN0_1 := (hnd1 _).mpr ⟨hN0, by decide, by decide⟩
  have hN3_1 := (hnd1 _).mpr ⟨hN3, by decide, by decide⟩
  have hW_0r_1 := hkeep1_ex _ hW_0r (fun sl => ⟨endpoint_ne_of_id_ne (by omega), (fun h => by cases h), endpoint_ne_of_id_ne (by omega), (fun h => by cases h)⟩)
  have hW_43_1 := hkeep1_ex _ hW_43 (fun sl => ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩)
  have hW_3x_1 := hkeep1_ex _ hW_3x (fun sl => ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩)
  have hwLp0_1 := hkeep1_ex _ hwLp0 (fun sl => ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩)
  have hwLpL_1 := hkeep1_ex _ hwLpL (fun sl => ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩)
  -- **STEP 1: `beta(3, 0)` (`offSpine`)**
  have hS1 := step_beta_clean hC1 3 0 _ _ ⟨.node 3 .p0, .node 0 .p0, PosHomeo.comp (PosHomeo.comp PosHomeo.id (nativeBetaBridge PosHomeo.id)) PosHomeo.id⟩
    hN3_1 hN0_1 h30_1 rfl rfl rfl rfl rfl rfl hW_3x_1 hW_43_1 hwLp0_1 hW_0r_1
    ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩
    ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩
    ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩
    ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
  rcases hS1 with ⟨hfu1, hfv1, hfm1, hpn1, hC2, hnid2, hnd2, hLp4n_2, h4r_2, hkeep2⟩
  generalize hnet2 : (stepOpNet (fun _ => nativeBetaBridge) net1 3 0).1 = net2 at *
  have hV1 : ValidNBH1StepLoop net1 (singleLoopCert hC1 hwLpL_1 hwLpLok) 3 0 := by
    refine ValidNBH1StepLoop.offSpine _ _ _ hfu1 hfv1 hfm1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ ?_ ?_ <;>
      simp [singleLoopCert, show (3 : Nat) ≠ 8 + 2 * n by omega, show (0 : Nat) ≠ 8 + 2 * n by omega]
  have hkeep2_ex : ∀ e ∈ net1.wires, (∀ sl, e.src ≠ .node 3 sl ∧ e.dst ≠ .node 3 sl ∧ e.src ≠ .node 0 sl ∧ e.dst ≠ .node 0 sl) → e ∈ net2.wires :=
    fun e he h => hkeep2 e he (h .p0).1 (h .p1).1 (h .p2).1 (h .p0).2.2.1 (h .p1).2.2.1 (h .p2).2.2.1
      (h .p0).2.1 (h .p1).2.1 (h .p2).2.1 (h .p0).2.2.2 (h .p1).2.2.2 (h .p2).2.2.2
  have hkeep02 : ∀ e ∈ net.wires, (∀ id ∈ [0, 1, 2, 3], ∀ sl, e.src ≠ .node id sl ∧ e.dst ≠ .node id sl) → e ∈ net2.wires :=
    fun e he h => hkeep2_ex e (hkeep1_ex e he (fun sl => ⟨(h 2 (by simp) sl).1, (h 2 (by simp) sl).2, (h 1 (by simp) sl).1, (h 1 (by simp) sl).2⟩))
      (fun sl => ⟨(h 3 (by simp) sl).1, (h 3 (by simp) sl).2, (h 0 (by simp) sl).1, (h 0 (by simp) sl).2⟩)
  have hnd02 : ∀ nd ∈ net.nodes, 4 ≤ nd.id → nd ∈ net2.nodes :=
    fun nd hnd h4 => (hnd2 nd).mpr ⟨(hnd1 nd).mpr ⟨hnd, by omega, by omega⟩, by omega, by omega⟩
  have hD_2 : CleanDGadget net2 (5 + 2 * n) (7 + 2 * n) (6 + 2 * n) (fanChainTarget (5 + n) 4 n) := by
    obtain ⟨uL, huL, huLid, huLt⟩ := hD0.hasL
    obtain ⟨uD, huD, huDid, huDt, huDfp⟩ := hD0.hasD
    obtain ⟨uA, huA, huAid, huAt⟩ := hD0.hasA
    obtain ⟨w1, hw1, hw1id⟩ := hD0.hasW1; obtain ⟨w2, hw2, hw2id⟩ := hD0.hasW2
    obtain ⟨w3, hw3, hw3id⟩ := hD0.hasW3; obtain ⟨w4, hw4, hw4id⟩ := hD0.hasW4
    have hFT_ne30 : ∀ sl, fanChainTarget (5 + n) 4 n ≠ .node 3 sl ∧ fanChainTarget (5 + n) 4 n ≠ .node 0 sl := by
      intro sl; cases n <;> simp only [fanChainTarget] <;> exact ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩
    have hkD : ∀ e ∈ net.wires, (∃ a ≥ 4, ∃ sl1, e.src = .node a sl1) → (∃ b ≥ 4, ∃ sl2, e.dst = .node b sl2) → e ∈ net2.wires := by
      intro e he ⟨a, ha, sl1, h1⟩ ⟨b, hb, sl2, h2⟩
      exact hkeep02 e he (fun id hid sl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
        rw [h1, h2]; rcases hid with rfl | rfl | rfl | rfl <;> exact ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩)
    exact ⟨by omega, by omega, by omega,
      ⟨uL, hnd02 uL huL (by omega), huLid, huLt⟩,
      ⟨uD, hnd02 uD huD (by omega), huDid, huDt, huDfp⟩,
      ⟨uA, hnd02 uA huA (by omega), huAid, huAt⟩,
      ⟨_, hkeep2_ex _ hDf_1 (fun sl => ⟨endpoint_ne_of_id_ne (by omega), (hFT_ne30 sl).1, endpoint_ne_of_id_ne (by omega), (hFT_ne30 sl).2⟩)⟩,
      ⟨w1, hkD _ hw1 ⟨_, by omega, _, rfl⟩ ⟨_, by omega, _, rfl⟩, hw1id⟩,
      ⟨w2, hkD _ hw2 ⟨_, by omega, _, rfl⟩ ⟨_, by omega, _, rfl⟩, hw2id⟩,
      ⟨w3, hkD _ hw3 ⟨_, by omega, _, rfl⟩ ⟨_, by omega, _, rfl⟩, hw3id⟩,
      ⟨w4, hkD _ hw4 ⟨_, by omega, _, rfl⟩ ⟨_, by omega, _, rfl⟩, hw4id⟩⟩
  have hLoop_2 : CleanLoopGadget net2 lid (.node (4 + n) .p1) :=
    ⟨⟨uLp, hnd02 uLp huLpm (by omega), huLpid, huLpt⟩, ⟨_, hLp4n_2⟩,
     ⟨wLpL, hkeep2_ex _ hwLpL_1 (fun sl => ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩), hwLpLok⟩⟩
  have hlt_lid2 : lid < net2.nextId := by
    dsimp only [lid]; rw [← huLpid]; exact hC2.wf.idLt uLp (hnd02 uLp huLpm (by omega))
  -- **STAGE 2: `pushDChain n` (exact `COMM = n`!)**
  have hkGe4 : ∀ e ∈ net.wires, (∃ a ≥ 4, ∃ sl1, e.src = .node a sl1) → (∃ b ≥ 4, ∃ sl2, e.dst = .node b sl2) → e ∈ net2.wires := by
    intro e he ⟨a, ha, sl1, h1⟩ ⟨b, hb, sl2, h2⟩
    exact hkeep02 e he (fun id hid sl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
      rw [h1, h2]; rcases hid with rfl | rfl | rfl | rfl <;> exact ⟨endpoint_ne_of_id_ne (by omega), endpoint_ne_of_id_ne (by omega)⟩)
  have hPush := pushDChain n hC2 4 (5 + n) (5 + 2 * n) (7 + 2 * n) (6 + 2 * n) lid .root
    hD_2 hLoop_2
    (fun j hj => by obtain ⟨u, hu, hid, ht⟩ := hApps j hj; exact ⟨u, hnd02 u hu (by omega), hid, ht⟩)
    ⟨_, h4r_2⟩
    (fun j hj => ⟨PosHomeo.id, hkGe4 _ (hW_ch j hj) ⟨_, by omega, _, rfl⟩ ⟨_, by omega, _, rfl⟩⟩)
    (fun j hj => by obtain ⟨u, hu, hid, ht, hfp⟩ := hFans j hj; exact ⟨u, hnd02 u hu (by omega), hid, ht, hfp⟩)
    (fun j hj => ⟨iterateHomeo genx 1, hkGe4 _ (hW_f1 j hj) ⟨_, by omega, _, rfl⟩ ⟨_, by omega, _, rfl⟩⟩)
    (fun j hj => ⟨fanChainWeight (n - 1 - j), hkGe4 _ (hW_f2 j hj) ⟨_, by omega, _, rfl⟩
      (by cases hm : n - 1 - j <;> simp only [fanChainTarget] <;> exact ⟨_, by omega, _, rfl⟩)⟩)
    (fun j hj => ⟨by omega, by omega, by omega, by omega⟩)
    (fun j hj => ⟨by omega, by omega, by omega, by omega, fun i hi => by omega⟩)
    ⟨by omega, by omega, by omega⟩
    (fun sl => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
      (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩)
  rcases hPush with ⟨schedP, gs, net3, pnsP, hRunP, hCommP, hC3, hTrP, hSp3, hBot3, hLoop3, hRng3, _, _⟩
  -- **STAGE 3: `applyDChain gs` (`0` extra `COMM`s!)**
  cases gs with
  | nil => exact False.elim hBot3
  | cons hd restGs =>
    dsimp only at hBot3
    have hLoop3' : CleanLoopGadget net3 lid (.node hd.2.2.2 .p1) := hBot3 ▸ hLoop3
    have hApply := applyDChain (hd :: restGs) hC3 lid hSp3 hLoop3' (fun x hx => by
      rcases hRng3 x hx with ⟨hx1, hx2, hx3, j, hj, hx4⟩
      exact ⟨by omega, by omega, by omega, by omega⟩)
    rcases hApply with ⟨schedA, finalId, netF, pnsA, hRunA, hCommA, hCF, hTrA, hLoopF⟩
    let schedAll : List (Nat × Nat) := (2, 1) :: (3, 0) :: (schedP ++ schedA)
    have hRunApp := runOpSched_append_pair hRunP hRunA
    have hRunEq : runOpSched (fun _ => nativeBetaBridge) net schedAll = (netF, none :: none :: (pnsP ++ pnsA)) := by
      dsimp only [schedAll]
      rw [runOpSched_step hnet1 hpn0, runOpSched_step hnet2 hpn1, hRunApp]
    obtain ⟨wRF, hwRF⟩ := hLoopF.hasW0
    obtain ⟨wLF, hwLF, hwLFok⟩ := hLoopF.hasWL
    have hFinalH1 := nbH1LoopCert_to_nbH1Typing_of_loop (singleLoopCert hCF hwLF hwLFok) (lid := finalId)
      (by simp [singleLoopCert]) (by simp [singleLoopCert])
    refine ⟨schedAll, finalId, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hRunEq]; dsimp only
      change (none :: none :: (pnsP ++ pnsA)).count (some PNKind.comm) = n
      simp only [List.count_cons, show (none == some PNKind.comm) = false by decide, Bool.false_eq_true, ↓reduceIte, count_comm_append, hCommP, hCommA]; omega
    · rw [hRunEq]; exact hCF.wf
    · exact validTrace_step hnet1 (singleLoopCert hC hwLpL hwLpLok) hV0
        (validTrace_step hnet2 (singleLoopCert hC1 hwLpL_1 hwLpLok) hV1 (validNBH1LoopTrace_append_pair hRunP hTrP hTrA))
    · rw [hRunEq]; exact hFinalH1.1
    · rw [hRunEq]; exact ⟨wRF, hwRF⟩
    · rw [hRunEq]; exact ⟨wLF, hwLF⟩
    · rw [hRunEq]; exact hFinalH1.2

/-! ### Exact `CleanOpState` on `translateOpNet (ctCn_D_I (n + 1))` & `translateOpNet (ctCn_D_KXI (n + 1))` -/

private theorem base_wires_keys_ok (n : Nat) {e : OpWire}
    (he : e = ⟨.node 0 .p2, .root, PosHomeo.id⟩ ∨ e = ⟨.node 1 .p2, .node 0 .p0, PosHomeo.id⟩ ∨
      e = ⟨.node 2 .p0, .node 1 .p0, PosHomeo.id⟩ ∨ e = ⟨.node (5 + 2 * n) .p0, .node 1 .p1, PosHomeo.id⟩ ∨
      e = ⟨.node 3 .p0, .node 2 .p2, PosHomeo.id⟩ ∨ e = ⟨.node 4 .p2, .node 3 .p2, PosHomeo.id⟩ ∨
      e = ⟨.node 3 .p1, .node (4 + n) .p1, PosHomeo.id⟩ ∨
      (∃ j < n, e = ⟨.node (4 + j + 1) .p2, .node (4 + j) .p1, PosHomeo.id⟩) ∨
      e = ⟨.node 2 .p1, fanChainTarget (5 + n) 4 n, fanChainWeight n⟩ ∨
      (∃ j < n, e = ⟨.node (5 + n + j) .p1, .node (4 + j) .p0, iterateHomeo genx 1⟩) ∨
      (∃ j < n, e = ⟨.node (5 + n + j) .p2, fanChainTarget (5 + n + j + 1) (4 + j + 1) (n - 1 - j), fanChainWeight (n - 1 - j)⟩) ∨
      e = ⟨.node (5 + 2 * n) .p1, .node (7 + 2 * n) .p0, PosHomeo.id⟩ ∨
      e = ⟨.node (7 + 2 * n) .p1, .node (6 + 2 * n) .p0, PosHomeo.id⟩ ∨
      e = ⟨.node (7 + 2 * n) .p2, .node (6 + 2 * n) .p1, PosHomeo.id⟩ ∨
      e = ⟨.node (6 + 2 * n) .p2, .node (5 + 2 * n) .p2, PosHomeo.id⟩) :
    (∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k) ∧
    (∀ id sl, e.src = .node id sl → id < 8 + 2 * n) ∧ (∀ id sl, e.dst = .node id sl → id < 8 + 2 * n) ∧
    keySrcBase n e.src = some e ∧ keyDstBase n e.dst = some e ∧
    isSrcBase n e.src = true ∧ isSrcBase n e.dst = false := by
  have h52_nlt2 : ¬ (5 + 2 * n < 2) := by omega
  have h52_nlt4 : ¬ (5 + 2 * n < 4) := by omega
  have h52_nlt5n : ¬ (5 + 2 * n < 5 + n) := by omega
  have h52_nlt52 : ¬ (5 + 2 * n < 5 + 2 * n) := Nat.lt_irrefl _
  have h62_nlt2 : ¬ (6 + 2 * n < 2) := by omega
  have h62_nlt4 : ¬ (6 + 2 * n < 4) := by omega
  have h62_nlt5n : ¬ (6 + 2 * n < 5 + n) := by omega
  have h62_nlt52 : ¬ (6 + 2 * n < 5 + 2 * n) := by omega
  have h62_ne52 : 6 + 2 * n ≠ 5 + 2 * n := by omega
  have h72_nlt2 : ¬ (7 + 2 * n < 2) := by omega
  have h72_nlt4 : ¬ (7 + 2 * n < 4) := by omega
  have h72_nlt5n : ¬ (7 + 2 * n < 5 + n) := by omega
  have h72_nlt52 : ¬ (7 + 2 * n < 5 + 2 * n) := by omega
  have h72_ne52 : 7 + 2 * n ≠ 5 + 2 * n := by omega
  have h72_ne62 : 7 + 2 * n ≠ 6 + 2 * n := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩ | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl | rfl | rfl
  · exact ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h), rfl, rfl, rfl, rfl⟩
  · exact ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), rfl, rfl, rfl, rfl⟩
  · exact ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), rfl, rfl, rfl, rfl⟩
  · refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), ?_, rfl, ?_, rfl⟩
    · simp only [keySrcBase, show 5 + 2 * n ≠ 2 by omega, show 5 + 2 * n ≠ 3 by omega, ↓reduceIte]
    · simp only [isSrcBase, h52_nlt2, h52_nlt4,
        h52_nlt5n, h52_nlt52, ↓reduceIte]; rfl
  · exact ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), rfl, rfl, rfl, rfl⟩
  · refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), rfl, rfl, ?_, rfl⟩
    simp only [isSrcBase, show ¬ (4 < 2) by decide, show ¬ (4 < 4) by decide, show 4 < 5 + n by omega, ↓reduceIte]; rfl
  · refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), rfl, ?_, rfl, ?_⟩
    · simp only [keyDstBase, show 4 + n ≠ 0 by omega, show 4 + n ≠ 1 by omega, show ¬ (4 + n < 4 + n) by omega, and_false, ↓reduceIte]
    · simp only [isSrcBase, show ¬ (4 + n < 2) by omega, show ¬ (4 + n < 4) by omega, show 4 + n < 5 + n by omega, ↓reduceIte]; rfl
  · refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), ?_, ?_, ?_, ?_⟩
    · simp only [keySrcBase, show 4 + j + 1 ≠ 0 by omega, show 4 + j + 1 ≠ 1 by omega, show 4 + j + 1 ≠ 4 by omega,
        show 5 ≤ 4 + j + 1 by omega, show 4 + j + 1 < 5 + n by omega, show 4 + j + 1 - 1 = 4 + j by omega, and_true, ↓reduceIte]
    · simp only [keyDstBase, show 4 + j ≠ 0 by omega, show 4 + j ≠ 1 by omega,
        show 4 ≤ 4 + j by omega, show 4 + j < 4 + n by omega, and_true, ↓reduceIte]
    · simp only [isSrcBase, show ¬ (4 + j + 1 < 2) by omega, show ¬ (4 + j + 1 < 4) by omega, show 4 + j + 1 < 5 + n by omega, ↓reduceIte]; rfl
    · simp only [isSrcBase, show ¬ (4 + j < 2) by omega, show ¬ (4 + j < 4) by omega, show 4 + j < 5 + n by omega, ↓reduceIte]; rfl
  · cases n with
    | zero =>
      exact ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
        (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), rfl, rfl, rfl, rfl⟩
    | succ m =>
      simp only [fanChainTarget, fanChainWeight]
      refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
        (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), rfl, ?_, rfl, ?_⟩
      · simp only [keyDstBase, show 5 + (m + 1) ≠ 0 by omega, show 5 + (m + 1) ≠ 1 by omega,
          show ¬ (5 + (m + 1) < 4 + (m + 1)) by omega, show 5 + (m + 1) ≠ 4 + (m + 1) by omega,
          show 1 ≤ m + 1 by omega, and_false, and_true, ↓reduceIte]
      · simp only [isSrcBase, show ¬ (5 + (m + 1) < 2) by omega, show ¬ (5 + (m + 1) < 4) by omega,
          show ¬ (5 + (m + 1) < 5 + (m + 1)) by omega, show 5 + (m + 1) < 5 + 2 * (m + 1) by omega, ↓reduceIte]; rfl
  · refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), ?_, ?_, ?_, ?_⟩
    · simp only [keySrcBase, show 5 + n + j ≠ 2 by omega, show 5 + n + j ≠ 3 by omega,
        show 5 + n ≤ 5 + n + j by omega, show 5 + n + j < 5 + 2 * n by omega, show 5 + n + j - (5 + n) = j by omega, and_true, ↓reduceIte]
    · simp only [keyDstBase, show 4 + j ≠ 0 by omega, show 4 + j ≠ 1 by omega,
        show 4 ≤ 4 + j by omega, show 4 + j < 4 + n by omega, show 4 + j - 4 = j by omega, and_true, ↓reduceIte]
    · simp only [isSrcBase, show ¬ (5 + n + j < 2) by omega, show ¬ (5 + n + j < 4) by omega,
        show ¬ (5 + n + j < 5 + n) by omega, show 5 + n + j < 5 + 2 * n by omega, ↓reduceIte]; rfl
    · simp only [isSrcBase, show ¬ (4 + j < 2) by omega, show ¬ (4 + j < 4) by omega, show 4 + j < 5 + n by omega, ↓reduceIte]; rfl
  · refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases hm : n - 1 - j <;> (rw [hm] at h; simp only [fanChainTarget] at h; cases h))⟩,
      (fun _ _ h => by cases h; omega), ?_, ?_, ?_, ?_, ?_⟩
    · intro id sl h; cases hm : n - 1 - j <;> (rw [hm] at h; simp only [fanChainTarget] at h; cases h; omega)
    · simp only [keySrcBase, show 5 + n + j ≠ 0 by omega, show 5 + n + j ≠ 1 by omega, show 5 + n + j ≠ 4 by omega,
        show ¬ (5 + n + j < 5 + n) by omega, show 5 + n ≤ 5 + n + j by omega, show 5 + n + j < 5 + 2 * n by omega,
        show 5 + n + j - (5 + n) = j by omega, and_false, and_true, ↓reduceIte]
    · cases hm : n - 1 - j with
      | zero =>
        have hjn : j = n - 1 := by omega
        have hj1 : 4 + j + 1 = 4 + n := by omega
        simp only [fanChainTarget, fanChainWeight]
        rw [hj1]
        simp only [keyDstBase,
          show 4 + n ≠ 0 by omega, show 4 + n ≠ 1 by omega, show ¬ (4 + n < 4 + n) by omega,
          show n ≠ 0 by omega, hjn, and_false, ↓reduceIte]
      | succ m =>
        simp only [fanChainTarget, fanChainWeight, keyDstBase,
          show 5 + n + j + 1 ≠ 0 by omega, show 5 + n + j + 1 ≠ 1 by omega,
          show ¬ (5 + n + j + 1 < 4 + n) by omega, show 5 + n + j + 1 ≠ 4 + n by omega,
          show 5 + n + j + 1 ≠ 5 + n by omega, show 5 + n < 5 + n + j + 1 by omega,
          show 5 + n + j + 1 < 5 + 2 * n by omega, show 5 + n + j + 1 - 1 = 5 + n + j by omega,
          and_false, false_and, and_true, ↓reduceIte]
    · simp only [isSrcBase, show ¬ (5 + n + j < 2) by omega, show ¬ (5 + n + j < 4) by omega,
        show ¬ (5 + n + j < 5 + n) by omega, show 5 + n + j < 5 + 2 * n by omega, ↓reduceIte]; rfl
    · cases hm : n - 1 - j with
      | zero =>
        simp only [fanChainTarget, isSrcBase, show ¬ (4 + j + 1 < 2) by omega, show ¬ (4 + j + 1 < 4) by omega,
          show 4 + j + 1 < 5 + n by omega, ↓reduceIte]; rfl
      | succ _ =>
        simp only [fanChainTarget, isSrcBase, show ¬ (5 + n + j + 1 < 2) by omega, show ¬ (5 + n + j + 1 < 4) by omega,
          show ¬ (5 + n + j + 1 < 5 + n) by omega, show 5 + n + j + 1 < 5 + 2 * n by omega, ↓reduceIte]; rfl
  · refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), ?_, ?_, ?_, ?_⟩
    · simp only [keySrcBase, show 5 + 2 * n ≠ 2 by omega, show 5 + 2 * n ≠ 3 by omega,
        h52_nlt52, and_false, ↓reduceIte]
    · simp only [keyDstBase, show 7 + 2 * n ≠ 0 by omega, show 7 + 2 * n ≠ 1 by omega,
        show ¬ (7 + 2 * n < 4 + n) by omega, show 7 + 2 * n ≠ 4 + n by omega,
        show 7 + 2 * n ≠ 5 + n by omega, h72_nlt52,
        h72_ne62, and_false, false_and, ↓reduceIte]
    · simp only [isSrcBase, h52_nlt2, h52_nlt4,
        h52_nlt5n, h52_nlt52, ↓reduceIte]; rfl
    · simp only [isSrcBase, h72_nlt2, h72_nlt4,
        h72_nlt5n, h72_nlt52,
        h72_ne52, h72_ne62, ↓reduceIte]; rfl
  · refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), ?_, ?_, ?_, ?_⟩
    · simp only [keySrcBase, show 7 + 2 * n ≠ 2 by omega, show 7 + 2 * n ≠ 3 by omega,
        h72_nlt52, h72_ne52, and_false, ↓reduceIte]
    · simp only [keyDstBase, show 6 + 2 * n ≠ 0 by omega, show 6 + 2 * n ≠ 1 by omega,
        show ¬ (6 + 2 * n < 4 + n) by omega, show 6 + 2 * n ≠ 4 + n by omega,
        show 6 + 2 * n ≠ 5 + n by omega, h62_nlt52, and_false, false_and, ↓reduceIte]
    · simp only [isSrcBase, h72_nlt2, h72_nlt4,
        h72_nlt5n, h72_nlt52,
        h72_ne52, h72_ne62, ↓reduceIte]; rfl
    · simp only [isSrcBase, h62_nlt2, h62_nlt4,
        h62_nlt5n, h62_nlt52,
        h62_ne52, ↓reduceIte]; rfl
  · refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), ?_, ?_, ?_, ?_⟩
    · simp only [keySrcBase, show 7 + 2 * n ≠ 0 by omega, show 7 + 2 * n ≠ 1 by omega, show 7 + 2 * n ≠ 4 by omega,
        h72_nlt5n, h72_nlt52,
        h72_ne62, and_false, ↓reduceIte]
    · simp only [keyDstBase, show 6 + 2 * n ≠ 0 by omega, show 6 + 2 * n ≠ 1 by omega,
        show ¬ (6 + 2 * n < 4 + n) by omega, show 6 + 2 * n ≠ 4 + n by omega, and_false, ↓reduceIte]
    · simp only [isSrcBase, h72_nlt2, h72_nlt4,
        h72_nlt5n, h72_nlt52,
        h72_ne52, h72_ne62, ↓reduceIte]; rfl
    · simp only [isSrcBase, h62_nlt2, h62_nlt4,
        h62_nlt5n, h62_nlt52,
        h62_ne52, ↓reduceIte]; rfl
  · refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
      (fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega), ?_, ?_, ?_, ?_⟩
    · simp only [keySrcBase, show 6 + 2 * n ≠ 0 by omega, show 6 + 2 * n ≠ 1 by omega, show 6 + 2 * n ≠ 4 by omega,
        h62_nlt5n, h62_nlt52, and_false, ↓reduceIte]
    · simp only [keyDstBase, show 5 + 2 * n ≠ 2 by omega, show 5 + 2 * n ≠ 3 by omega, ↓reduceIte]
    · simp only [isSrcBase, h62_nlt2, h62_nlt4,
        h62_nlt5n, h62_nlt52,
        h62_ne52, ↓reduceIte]; rfl
    · simp only [isSrcBase, h52_nlt2, h52_nlt4,
        h52_nlt5n, h52_nlt52, ↓reduceIte]; rfl

private theorem base_nodes_nodup_key (n : Nat) :
    let keyNd : Nat → Option OpNode := fun id =>
      if id = 0 then some ⟨0, .negTag .app, 0, PosHomeo.id, 0, []⟩
      else if id = 1 then some ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩
      else if id = 2 then some ⟨2, .posTag .lam, 0, PosHomeo.id, 0, []⟩
      else if id = 3 then some ⟨3, .posTag .lam, 0, PosHomeo.id, 0, []⟩
      else if 4 ≤ id ∧ id < 5 + n then some ⟨id, .negTag .app, 0, PosHomeo.id, 0, []⟩
      else if 5 + n ≤ id ∧ id < 5 + 2 * n then some ⟨id, .negTag .dupNeg, 1 + (id - (5 + n)), PosHomeo.id, 0, []⟩
      else if id = 5 + 2 * n then some ⟨5 + 2 * n, .posTag .lam, 0, PosHomeo.id, 0, []⟩
      else if id = 6 + 2 * n then some ⟨6 + 2 * n, .negTag .app, 0, PosHomeo.id, 0, []⟩
      else if id = 7 + 2 * n then some ⟨7 + 2 * n, .negTag .dupNeg, 1 + n, PosHomeo.id, 0, []⟩
      else none
    ∀ nd : OpNode,
      (nd = ⟨0, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨2, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨3, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
       (∃ j < n + 1, nd = ⟨4 + j, .negTag .app, 0, PosHomeo.id, 0, []⟩) ∨
       (∃ j < n, nd = ⟨5 + n + j, .negTag .dupNeg, 1 + j, PosHomeo.id, 0, []⟩) ∨
       nd = ⟨5 + 2 * n, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨6 + 2 * n, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨7 + 2 * n, .negTag .dupNeg, 1 + n, PosHomeo.id, 0, []⟩) →
      nd.id < 8 + 2 * n ∧ keyNd nd.id = some nd := by
  intro keyNd nd hnd
  rcases hnd with rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | rfl | rfl | rfl
  · exact ⟨by dsimp only; omega, rfl⟩
  · exact ⟨by dsimp only; omega, rfl⟩
  · exact ⟨by dsimp only; omega, rfl⟩
  · exact ⟨by dsimp only; omega, rfl⟩
  · exact ⟨by dsimp only; omega, by simp only [keyNd, show 4 + j ≠ 0 by omega, show 4 + j ≠ 1 by omega, show 4 + j ≠ 2 by omega,
      show 4 + j ≠ 3 by omega, show 4 ≤ 4 + j by omega, show 4 + j < 5 + n by omega, and_true, ↓reduceIte]⟩
  · exact ⟨by dsimp only; omega, by simp only [keyNd, show 5 + n + j ≠ 0 by omega, show 5 + n + j ≠ 1 by omega, show 5 + n + j ≠ 2 by omega,
      show 5 + n + j ≠ 3 by omega, show ¬ (5 + n + j < 5 + n) by omega, show 5 + n ≤ 5 + n + j by omega,
      show 5 + n + j < 5 + 2 * n by omega, show 5 + n + j - (5 + n) = j by omega, and_false, and_true, ↓reduceIte]⟩
  · exact ⟨by dsimp only; omega, by simp only [keyNd, show 5 + 2 * n ≠ 0 by omega, show 5 + 2 * n ≠ 1 by omega, show 5 + 2 * n ≠ 2 by omega,
      show 5 + 2 * n ≠ 3 by omega, show ¬ (5 + 2 * n < 5 + n) by omega, show ¬ (5 + 2 * n < 5 + 2 * n) by omega,
      and_false, ↓reduceIte]⟩
  · exact ⟨by dsimp only; omega, by simp only [keyNd, show 6 + 2 * n ≠ 0 by omega, show 6 + 2 * n ≠ 1 by omega, show 6 + 2 * n ≠ 2 by omega,
      show 6 + 2 * n ≠ 3 by omega, show ¬ (6 + 2 * n < 5 + n) by omega, show ¬ (6 + 2 * n < 5 + 2 * n) by omega,
      show 6 + 2 * n ≠ 5 + 2 * n by omega, and_false, ↓reduceIte]⟩
  · exact ⟨by dsimp only; omega, by simp only [keyNd, show 7 + 2 * n ≠ 0 by omega, show 7 + 2 * n ≠ 1 by omega, show 7 + 2 * n ≠ 2 by omega,
      show 7 + 2 * n ≠ 3 by omega, show ¬ (7 + 2 * n < 5 + n) by omega, show ¬ (7 + 2 * n < 5 + 2 * n) by omega,
      show 7 + 2 * n ≠ 5 + 2 * n by omega, show 7 + 2 * n ≠ 6 + 2 * n by omega, and_false, ↓reduceIte]⟩

/-- **PART 4D.7A**: Infinite parametric multi-`COMM` `(H1)` compiler admission for `ctCn_D_I (n + 1)` (`∀ n : Nat`, `COMM = n`!). -/
theorem theorem_parametric_multiComm_Cn_D_I_NB_H1 (n : Nat) :
    let net0 := translateOpNet (ctCn_D_I (n + 1))
    ∃ (sched : List (Nat × Nat)) (finalId : Nat),
      let res := runOpSched (fun _ => nativeBetaBridge) net0 sched
      res.2.count (some .comm) = n ∧
      OpNetFreshWF res.1 ∧
      ValidNBH1LoopTrace net0 sched ∧
      HasNBH1Typing res.1 finalId ∧
      (∃ wR : PosHomeo, ⟨.node finalId .p0, .root, wR⟩ ∈ res.1.wires) ∧
      (∃ wL : PosHomeo, ⟨.node finalId .p1, .node finalId .p2, wL⟩ ∈ res.1.wires) ∧
      (∀ e ∈ res.1.wires, e.src = .node finalId .p1 → e.dst = .node finalId .p2 →
        FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII) := by
  let stI : OpCompileState → OpPlug × List (Nat × PortEndpoint × Nat) × OpCompileState :=
    fun st => (.port (.node st.nextId .p0), [], (st.addNode (.posTag .lam) 0).1.addWire (.node st.nextId .p1) (.node st.nextId .p2) PosHomeo.id)
  have hI : ∀ st, compileOpRec utIdI st = stI st := fun st => by
    simp only [utIdI, compileOpRec, OpCompileState.addNode, OpCompileState.addWire, List.filterMap, ↓reduceIte, stI]; rfl
  have hPre := compile_Cn_D_prefix n utIdI stI hI (fun _ => ⟨rfl, rfl⟩)
  rcases hPre with ⟨hPlug, hFin, hBNid, hBNds, hBWs⟩
  let net0 := translateOpNet (ctCn_D_I (n + 1))
  let m0 := 8 + 2 * n
  have hNet0_nid : net0.nextId = m0 + 1 := by
    dsimp only [net0, translateOpNet, ctCn_D_I, m0]
    rw [hPlug, hFin]; dsimp only [stI, OpCompileState.addWire]
    rw [show ((compileOpRec (.app (utChurch (n + 1)) utDiagD) ((⟨[], [], 0, 1⟩ : OpCompileState).addNode (.negTag .app) 0).1).2.2.addNode (.posTag .lam) 0).1.nextId =
              (compileOpRec (.app (utChurch (n + 1)) utDiagD) ((⟨[], [], 0, 1⟩ : OpCompileState).addNode (.negTag .app) 0).1).2.2.nextId + 1 from rfl, hBNid]
  have hNet0_nds : ∀ nd, nd ∈ net0.nodes ↔
      (nd = ⟨0, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨2, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨3, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
       (∃ j < n + 1, nd = ⟨4 + j, .negTag .app, 0, PosHomeo.id, 0, []⟩) ∨
       (∃ j < n, nd = ⟨5 + n + j, .negTag .dupNeg, 1 + j, PosHomeo.id, 0, []⟩) ∨
       nd = ⟨5 + 2 * n, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨6 + 2 * n, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨7 + 2 * n, .negTag .dupNeg, 1 + n, PosHomeo.id, 0, []⟩) ∨
      nd = ⟨m0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ := by
    intro nd; dsimp only [net0, translateOpNet, ctCn_D_I, m0]
    rw [hPlug, hFin]; dsimp only [stI, OpCompileState.addWire]
    change nd ∈ ⟨_, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: _ ↔ _
    rw [List.mem_cons, hBNid, hBNds]; exact or_comm
  have hNet0_ws : ∀ e, e ∈ net0.wires ↔
      (e = ⟨.node 0 .p2, .root, PosHomeo.id⟩ ∨ e = ⟨.node 1 .p2, .node 0 .p0, PosHomeo.id⟩ ∨
       e = ⟨.node 2 .p0, .node 1 .p0, PosHomeo.id⟩ ∨ e = ⟨.node (5 + 2 * n) .p0, .node 1 .p1, PosHomeo.id⟩ ∨
       e = ⟨.node 3 .p0, .node 2 .p2, PosHomeo.id⟩ ∨ e = ⟨.node 4 .p2, .node 3 .p2, PosHomeo.id⟩ ∨
       e = ⟨.node 3 .p1, .node (4 + n) .p1, PosHomeo.id⟩ ∨
       (∃ j < n, e = ⟨.node (4 + j + 1) .p2, .node (4 + j) .p1, PosHomeo.id⟩) ∨
       e = ⟨.node 2 .p1, fanChainTarget (5 + n) 4 n, fanChainWeight n⟩ ∨
       (∃ j < n, e = ⟨.node (5 + n + j) .p1, .node (4 + j) .p0, iterateHomeo genx 1⟩) ∨
       (∃ j < n, e = ⟨.node (5 + n + j) .p2, fanChainTarget (5 + n + j + 1) (4 + j + 1) (n - 1 - j), fanChainWeight (n - 1 - j)⟩) ∨
       e = ⟨.node (5 + 2 * n) .p1, .node (7 + 2 * n) .p0, PosHomeo.id⟩ ∨
       e = ⟨.node (7 + 2 * n) .p1, .node (6 + 2 * n) .p0, PosHomeo.id⟩ ∨
       e = ⟨.node (7 + 2 * n) .p2, .node (6 + 2 * n) .p1, PosHomeo.id⟩ ∨
       e = ⟨.node (6 + 2 * n) .p2, .node (5 + 2 * n) .p2, PosHomeo.id⟩) ∨
      e = ⟨.node m0 .p0, .node 0 .p1, PosHomeo.id⟩ ∨
      e = ⟨.node m0 .p1, .node m0 .p2, PosHomeo.id⟩ := by
    intro e; dsimp only [net0, translateOpNet, ctCn_D_I, m0]
    rw [hPlug, hFin]; dsimp only [stI, OpCompileState.addWire]
    change e ∈ _ :: _ :: _ :: _ :: _ ↔ _
    simp only [List.mem_cons]
    have haddW : ∀ (st : OpCompileState) t o, (st.addNode t o).1.wires = st.wires := fun _ _ _ => rfl
    rw [haddW, hBNid, hBWs]
    constructor
    · rintro (rfl | rfl | rfl | rfl | hb)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (Or.inr (Or.inr hb))
    · rintro ((rfl | rfl | hb) | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hb)))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  let isSrcI : PortEndpoint → Bool := fun ep =>
    match ep with
    | .node id sl => if id < m0 then isSrcBase n ep else sl == .p0 || sl == .p1
    | _ => isSrcBase n ep
  let keySrcI : PortEndpoint → Option OpWire := fun ep =>
    match ep with
    | .node id sl =>
      if id < m0 then keySrcBase n ep
      else match sl with
      | .p0 => some ⟨.node m0 .p0, .node 0 .p1, PosHomeo.id⟩
      | .p1 => some ⟨.node m0 .p1, .node m0 .p2, PosHomeo.id⟩
      | .p2 => none
    | _ => keySrcBase n ep
  let keyDstI : PortEndpoint → Option OpWire := fun ep =>
    match ep with
    | .node id sl =>
      if id < m0 then keyDstBase n ep
      else match sl with
      | .p2 => some ⟨.node m0 .p1, .node m0 .p2, PosHomeo.id⟩
      | _ => none
    | _ => keyDstBase n ep
  have hPLB := portLinear_bip_of_keys (ws := net0.wires) keySrcI keyDstI isSrcI
    (fun e he => by
      rcases (hNet0_ws e).mp he with hb | rfl | rfl
      · have h := base_wires_keys_ok n hb
        cases hs : e.src with
        | root | sock _ => rw [hs] at h; exact h.2.2.2.1
        | node id sl => dsimp only [keySrcI]; rw [if_pos (h.2.1 id sl hs), ← hs]; exact h.2.2.2.1
      · dsimp only [keySrcI]; rw [if_neg (Nat.lt_irrefl m0)]
      · dsimp only [keySrcI]; rw [if_neg (Nat.lt_irrefl m0)])
    (fun e he => by
      rcases (hNet0_ws e).mp he with hb | rfl | rfl
      · have h := base_wires_keys_ok n hb
        cases hd : e.dst with
        | root | sock _ => rw [hd] at h; exact h.2.2.2.2.1
        | node id sl => dsimp only [keyDstI]; rw [if_pos (h.2.2.1 id sl hd), ← hd]; exact h.2.2.2.2.1
      · dsimp only [keyDstI]; rw [if_pos (by omega : 0 < m0)]; rfl
      · dsimp only [keyDstI]; rw [if_neg (Nat.lt_irrefl m0)])
    (fun e he => by
      rcases (hNet0_ws e).mp he with hb | rfl | rfl
      · have h := base_wires_keys_ok n hb
        constructor
        · cases hs : e.src with
          | root | sock _ => rw [hs] at h; exact h.2.2.2.2.2.1
          | node id sl => dsimp only [isSrcI]; rw [if_pos (h.2.1 id sl hs), ← hs]; exact h.2.2.2.2.2.1
        · cases hd : e.dst with
          | root | sock _ => rw [hd] at h; exact h.2.2.2.2.2.2
          | node id sl => dsimp only [isSrcI]; rw [if_pos (h.2.2.1 id sl hd), ← hd]; exact h.2.2.2.2.2.2
      · exact ⟨by dsimp only [isSrcI]; rw [if_neg (Nat.lt_irrefl m0)]; rfl,
               by dsimp only [isSrcI]; rw [if_pos (by omega : 0 < m0)]; rfl⟩
      · exact ⟨by dsimp only [isSrcI]; rw [if_neg (Nat.lt_irrefl m0)]; rfl,
               by dsimp only [isSrcI]; rw [if_neg (Nat.lt_irrefl m0)]; rfl⟩)
  have hC0 : CleanOpState net0 := by
    refine ⟨⟨fun nd hnd => ?_, fun a ha b hb heq => ?_, fun e he k => ?_, fun e he => ?_⟩, hPLB.1, hPLB.2⟩
    · rw [hNet0_nid]; rcases (hNet0_nds nd).mp hnd with hb | rfl
      · have := (base_nodes_nodup_key n nd hb).1; omega
      · dsimp only; omega
    · rcases (hNet0_nds a).mp ha with hba | rfl <;> rcases (hNet0_nds b).mp hb with hbb | rfl
      · have h1 := (base_nodes_nodup_key n a hba).2; have h2 := (base_nodes_nodup_key n b hbb).2
        rw [heq] at h1; rw [h1] at h2; cases h2; rfl
      · have := (base_nodes_nodup_key n a hba).1; dsimp only [m0] at heq; exact False.elim (by omega)
      · have := (base_nodes_nodup_key n b hbb).1; dsimp only [m0] at heq; exact False.elim (by omega)
      · rfl
    · rcases (hNet0_ws e).mp he with hb | rfl | rfl
      · exact (base_wires_keys_ok n hb).1 k
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · rw [hNet0_nid]; rcases (hNet0_ws e).mp he with hb | rfl | rfl
      · have h := base_wires_keys_ok n hb
        exact ⟨fun id sl hs => by have := h.2.1 id sl hs; omega, fun id sl hd => by have := h.2.2.1 id sl hd; omega⟩
      · exact ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩
      · exact ⟨(fun _ _ h => by cases h; omega), (fun _ _ h => by cases h; omega)⟩
  exact run_Cn_D_loop_core n hC0
    ((hNet0_nds _).mpr (Or.inl (Or.inl rfl)))
    ((hNet0_nds _).mpr (Or.inl (Or.inr (Or.inl rfl))))
    ((hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
    ((hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (fun j hj => ⟨_, (hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))), rfl, rfl⟩)
    (fun j hj => ⟨_, (hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))))), rfl, rfl, rfl⟩)
    ⟨by omega, by omega, by omega,
     ⟨_, (hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), rfl, rfl⟩,
     ⟨_, (hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))), rfl, rfl, rfl⟩,
     ⟨_, (hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), rfl, rfl⟩,
     ⟨PosHomeo.id, (hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
     ⟨PosHomeo.id, (hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))), fun _ => rfl⟩,
     ⟨PosHomeo.id, (hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))), fun _ => rfl⟩,
     ⟨PosHomeo.id, (hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))), fun _ => rfl⟩,
     ⟨PosHomeo.id, (hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))))), fun _ => rfl⟩⟩
    ⟨⟨_, (hNet0_nds _).mpr (Or.inr rfl), rfl, rfl⟩, ⟨PosHomeo.id, (hNet0_ws _).mpr (Or.inr (Or.inl rfl))⟩,
     ⟨PosHomeo.id, (hNet0_ws _).mpr (Or.inr (Or.inr rfl)), h1Ok_id⟩⟩
    ((hNet0_ws _).mpr (Or.inl (Or.inl rfl)))
    ((hNet0_ws _).mpr (Or.inl (Or.inr (Or.inl rfl))))
    ((hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inl rfl)))))
    ((hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    ((hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    ((hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    (fun j hj => (hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))))))))
    ((hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
    (fun j hj => (hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))))))))))
    (fun j hj => (hNet0_ws _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))))))))))

/-- **PART 4D.7B**: Infinite parametric multi-`COMM` `(H1)` compiler admission for `ctCn_D_KXI (n + 1)` (`∀ n : Nat`, `COMM = n`!),
    where `NB` reduces `λx. K x I` to `I_loop` via `macro_reduceKXI_step4` and then runs the exact `n`-`COMM`
    `C_{n+1} D` evaluation proving `(H1)` (whereas `BF` refutes `(H1)` via `genKII`!). -/
theorem theorem_parametric_multiComm_Cn_D_KXI_NB_H1 (n : Nat) :
    let net0 := translateOpNet (ctCn_D_KXI (n + 1))
    ∃ (sched : List (Nat × Nat)) (finalId : Nat),
      let res := runOpSched (fun _ => nativeBetaBridge) net0 sched
      res.2.count (some .comm) = n ∧
      OpNetFreshWF res.1 ∧
      ValidNBH1LoopTrace net0 sched ∧
      HasNBH1Typing res.1 finalId ∧
      (∃ wR : PosHomeo, ⟨.node finalId .p0, .root, wR⟩ ∈ res.1.wires) ∧
      (∃ wL : PosHomeo, ⟨.node finalId .p1, .node finalId .p2, wL⟩ ∈ res.1.wires) ∧
      (∀ e ∈ res.1.wires, e.src = .node finalId .p1 → e.dst = .node finalId .p2 →
        FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII) := by
  let stK : OpCompileState → OpPlug × List (Nat × PortEndpoint × Nat) × OpCompileState :=
    fun st =>
      let b := st.nextId
      (.port (.node b .p0), [],
       ⟨⟨b + 6, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
        ⟨b + 5, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ ::
        ⟨b + 4, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
        ⟨b + 3, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ::
        ⟨b + 2, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
        ⟨b + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ::
        ⟨b, .posTag .lam, 0, PosHomeo.id, 0, []⟩ :: st.nodes,
        ⟨.node b .p1, .node (b + 2) .p1, PosHomeo.id⟩ ::
        ⟨.node (b + 1) .p2, .node b .p2, PosHomeo.id⟩ ::
        ⟨.node (b + 6) .p0, .node (b + 1) .p1, PosHomeo.id⟩ ::
        ⟨.node (b + 2) .p2, .node (b + 1) .p0, PosHomeo.id⟩ ::
        ⟨.node (b + 6) .p1, .node (b + 6) .p2, PosHomeo.id⟩ ::
        ⟨.node (b + 3) .p0, .node (b + 2) .p0, PosHomeo.id⟩ ::
        ⟨.node (b + 3) .p1, .node (b + 4) .p2, iterateHomeo genx 1⟩ ::
        ⟨.node (b + 4) .p0, .node (b + 3) .p2, PosHomeo.id⟩ ::
        ⟨.node (b + 4) .p1, .node (b + 5) .p0, PosHomeo.id⟩ :: st.wires,
        b + 7, st.nextOrigin⟩)
  have hK : ∀ st, compileOpRec utLamKXI st = stK st := fun st => by
    simp only [utLamKXI, compileOpRec, OpCompileState.addNode, OpCompileState.addWire, iterateHomeo, List.filterMap, stK]; rfl
  have hPre := compile_Cn_D_prefix n utLamKXI stK hK (fun _ => ⟨rfl, rfl⟩)
  rcases hPre with ⟨hPlug, hFin, hBNid, hBNds, hBWs⟩
  let net0 := translateOpNet (ctCn_D_KXI (n + 1))
  let m0 := 8 + 2 * n
  have hNet0_nid : net0.nextId = m0 + 7 := by
    dsimp only [net0, translateOpNet, ctCn_D_KXI, m0]
    rw [hPlug, hFin]; simp only [stK, OpCompileState.addWire, hBNid]
  have hNet0_nds : ∀ nd, nd ∈ net0.nodes ↔
      (nd = ⟨0, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨2, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨3, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
       (∃ j < n + 1, nd = ⟨4 + j, .negTag .app, 0, PosHomeo.id, 0, []⟩) ∨
       (∃ j < n, nd = ⟨5 + n + j, .negTag .dupNeg, 1 + j, PosHomeo.id, 0, []⟩) ∨
       nd = ⟨5 + 2 * n, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨6 + 2 * n, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
       nd = ⟨7 + 2 * n, .negTag .dupNeg, 1 + n, PosHomeo.id, 0, []⟩) ∨
      nd = ⟨m0, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
      nd = ⟨m0 + 1, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
      nd = ⟨m0 + 2, .negTag .app, 0, PosHomeo.id, 0, []⟩ ∨
      nd = ⟨m0 + 3, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
      nd = ⟨m0 + 4, .posTag .lam, 0, PosHomeo.id, 0, []⟩ ∨
      nd = ⟨m0 + 5, .negTag .eraNeg, 0, PosHomeo.id, 0, []⟩ ∨
      nd = ⟨m0 + 6, .posTag .lam, 0, PosHomeo.id, 0, []⟩ := by
    intro nd; dsimp only [net0, translateOpNet, ctCn_D_KXI, m0]
    rw [hPlug, hFin]; dsimp only [stK, OpCompileState.addWire]
    simp only [List.mem_cons]; rw [hBNid, hBNds]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | hb)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hb
    · rintro (hb | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  have hNet0_ws : ∀ e, e ∈ net0.wires ↔
      (e = ⟨.node 0 .p2, .root, PosHomeo.id⟩ ∨ e = ⟨.node 1 .p2, .node 0 .p0, PosHomeo.id⟩ ∨
       e = ⟨.node 2 .p0, .node 1 .p0, PosHomeo.id⟩ ∨ e = ⟨.node (5 + 2 * n) .p0, .node 1 .p1, PosHomeo.id⟩ ∨
       e = ⟨.node 3 .p0, .node 2 .p2, PosHomeo.id⟩ ∨ e = ⟨.node 4 .p2, .node 3 .p2, PosHomeo.id⟩ ∨
       e = ⟨.node 3 .p1, .node (4 + n) .p1, PosHomeo.id⟩ ∨
       (∃ j < n, e = ⟨.node (4 + j + 1) .p2, .node (4 + j) .p1, PosHomeo.id⟩) ∨
       e = ⟨.node 2 .p1, fanChainTarget (5 + n) 4 n, fanChainWeight n⟩ ∨
       (∃ j < n, e = ⟨.node (5 + n + j) .p1, .node (4 + j) .p0, iterateHomeo genx 1⟩) ∨
       (∃ j < n, e = ⟨.node (5 + n + j) .p2, fanChainTarget (5 + n + j + 1) (4 + j + 1) (n - 1 - j), fanChainWeight (n - 1 - j)⟩) ∨
       e = ⟨.node (5 + 2 * n) .p1, .node (7 + 2 * n) .p0, PosHomeo.id⟩ ∨
       e = ⟨.node (7 + 2 * n) .p1, .node (6 + 2 * n) .p0, PosHomeo.id⟩ ∨
       e = ⟨.node (7 + 2 * n) .p2, .node (6 + 2 * n) .p1, PosHomeo.id⟩ ∨
       e = ⟨.node (6 + 2 * n) .p2, .node (5 + 2 * n) .p2, PosHomeo.id⟩) ∨
      e = ⟨.node m0 .p0, .node 0 .p1, PosHomeo.id⟩ ∨
      e = ⟨.node m0 .p1, .node (m0 + 2) .p1, PosHomeo.id⟩ ∨
      e = ⟨.node (m0 + 1) .p2, .node m0 .p2, PosHomeo.id⟩ ∨
      e = ⟨.node (m0 + 6) .p0, .node (m0 + 1) .p1, PosHomeo.id⟩ ∨
      e = ⟨.node (m0 + 2) .p2, .node (m0 + 1) .p0, PosHomeo.id⟩ ∨
      e = ⟨.node (m0 + 6) .p1, .node (m0 + 6) .p2, PosHomeo.id⟩ ∨
      e = ⟨.node (m0 + 3) .p0, .node (m0 + 2) .p0, PosHomeo.id⟩ ∨
      e = ⟨.node (m0 + 3) .p1, .node (m0 + 4) .p2, iterateHomeo genx 1⟩ ∨
      e = ⟨.node (m0 + 4) .p0, .node (m0 + 3) .p2, PosHomeo.id⟩ ∨
      e = ⟨.node (m0 + 4) .p1, .node (m0 + 5) .p0, PosHomeo.id⟩ := by
    intro e; dsimp only [net0, translateOpNet, ctCn_D_KXI, m0]
    rw [hPlug, hFin]; dsimp only [stK, OpCompileState.addWire]
    simp only [List.mem_cons]; rw [hBNid, hBWs]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hb)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
      · exact Or.inl (Or.inr (Or.inr hb))
    · rintro ((rfl | rfl | hb) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hb)))))))))))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  have hPLB := portLinear_bip_of_keys (ws := net0.wires) (keySrcK n) (keyDstK n) (isSrcK n)
    (fun e he => by
      rcases (hNet0_ws e).mp he with hb | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := base_wires_keys_ok n hb
        cases hs : e.src with
        | root | sock _ => rw [hs] at h; exact h.2.2.2.1
        | node id sl => dsimp only [keySrcK]; rw [if_pos (h.2.1 id sl hs)]; rw [hs] at h; exact h.2.2.2.1
      · dsimp only [keySrcK]; rw [if_neg (Nat.lt_irrefl m0), Nat.sub_self]
      · dsimp only [keySrcK]; rw [if_neg (Nat.lt_irrefl m0), Nat.sub_self]
      · dsimp only [keySrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 1)), Nat.add_sub_cancel_left]
      · dsimp only [keySrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 6)), Nat.add_sub_cancel_left]
      · dsimp only [keySrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 2)), Nat.add_sub_cancel_left]
      · dsimp only [keySrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 6)), Nat.add_sub_cancel_left]
      · dsimp only [keySrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 3)), Nat.add_sub_cancel_left]
      · dsimp only [keySrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 3)), Nat.add_sub_cancel_left]
      · dsimp only [keySrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 4)), Nat.add_sub_cancel_left]
      · dsimp only [keySrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 4)), Nat.add_sub_cancel_left])
    (fun e he => by
      rcases (hNet0_ws e).mp he with hb | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := base_wires_keys_ok n hb
        cases hd : e.dst with
        | root | sock _ => rw [hd] at h; exact h.2.2.2.2.1
        | node id sl => dsimp only [keyDstK]; rw [if_pos (h.2.2.1 id sl hd)]; rw [hd] at h; exact h.2.2.2.2.1
      · dsimp only [keyDstK]; rw [if_pos (by omega : 0 < m0)]; rfl
      · dsimp only [keyDstK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 2)), Nat.add_sub_cancel_left]
      · dsimp only [keyDstK]; rw [if_neg (Nat.lt_irrefl m0), Nat.sub_self]
      · dsimp only [keyDstK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 1)), Nat.add_sub_cancel_left]
      · dsimp only [keyDstK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 1)), Nat.add_sub_cancel_left]
      · dsimp only [keyDstK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 6)), Nat.add_sub_cancel_left]
      · dsimp only [keyDstK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 2)), Nat.add_sub_cancel_left]
      · dsimp only [keyDstK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 4)), Nat.add_sub_cancel_left]
      · dsimp only [keyDstK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 3)), Nat.add_sub_cancel_left]
      · dsimp only [keyDstK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 5)), Nat.add_sub_cancel_left])
    (fun e he => by
      rcases (hNet0_ws e).mp he with hb | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := base_wires_keys_ok n hb
        constructor
        · cases hs : e.src with
          | root | sock _ => rw [hs] at h; exact h.2.2.2.2.2.1
          | node id sl => dsimp only [isSrcK]; rw [if_pos (h.2.1 id sl hs)]; rw [hs] at h; exact h.2.2.2.2.2.1
        · cases hd : e.dst with
          | root | sock _ => rw [hd] at h; exact h.2.2.2.2.2.2
          | node id sl => dsimp only [isSrcK]; rw [if_pos (h.2.2.1 id sl hd)]; rw [hd] at h; exact h.2.2.2.2.2.2
      · exact ⟨by dsimp only [isSrcK]; rw [if_neg (Nat.lt_irrefl m0), Nat.sub_self]; rfl,
               by dsimp only [isSrcK]; rw [if_pos (by omega : 0 < m0)]; rfl⟩
      · exact ⟨by dsimp only [isSrcK]; rw [if_neg (Nat.lt_irrefl m0), Nat.sub_self]; rfl,
               by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 2)), Nat.add_sub_cancel_left]; rfl⟩
      · exact ⟨by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 1)), Nat.add_sub_cancel_left]; rfl,
               by dsimp only [isSrcK]; rw [if_neg (Nat.lt_irrefl m0), Nat.sub_self]; rfl⟩
      · exact ⟨by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 6)), Nat.add_sub_cancel_left]; rfl,
               by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 1)), Nat.add_sub_cancel_left]; rfl⟩
      · exact ⟨by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 2)), Nat.add_sub_cancel_left]; rfl,
               by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 1)), Nat.add_sub_cancel_left]; rfl⟩
      · exact ⟨by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 6)), Nat.add_sub_cancel_left]; rfl,
               by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 6)), Nat.add_sub_cancel_left]; rfl⟩
      · exact ⟨by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 3)), Nat.add_sub_cancel_left]; rfl,
               by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 2)), Nat.add_sub_cancel_left]; rfl⟩
      · exact ⟨by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 3)), Nat.add_sub_cancel_left]; rfl,
               by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 4)), Nat.add_sub_cancel_left]; rfl⟩
      · exact ⟨by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 4)), Nat.add_sub_cancel_left]; rfl,
               by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 3)), Nat.add_sub_cancel_left]; rfl⟩
      · exact ⟨by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 4)), Nat.add_sub_cancel_left]; rfl,
               by dsimp only [isSrcK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 5)), Nat.add_sub_cancel_left]⟩)
  have hC0 : CleanOpState net0 := by
    have hKeyK : ∀ nd ∈ net0.nodes, nd.id < m0 + 7 ∧ keyNdK n nd.id = some nd := by
      intro nd hnd
      rcases (hNet0_nds nd).mp hnd with hb | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := base_nodes_nodup_key n nd hb
        exact ⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_right m0 7), by dsimp only [keyNdK]; rw [if_pos h.1]; exact h.2⟩
      · exact ⟨Nat.lt_add_of_pos_right (nat_lt_c rfl), by dsimp only [keyNdK]; rw [if_neg (Nat.lt_irrefl m0), Nat.sub_self]⟩
      · exact ⟨Nat.add_lt_add_left (nat_lt_c rfl) m0, by dsimp only [keyNdK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 1)), Nat.add_sub_cancel_left]⟩
      · exact ⟨Nat.add_lt_add_left (nat_lt_c rfl) m0, by dsimp only [keyNdK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 2)), Nat.add_sub_cancel_left]⟩
      · exact ⟨Nat.add_lt_add_left (nat_lt_c rfl) m0, by dsimp only [keyNdK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 3)), Nat.add_sub_cancel_left]⟩
      · exact ⟨Nat.add_lt_add_left (nat_lt_c rfl) m0, by dsimp only [keyNdK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 4)), Nat.add_sub_cancel_left]⟩
      · exact ⟨Nat.add_lt_add_left (nat_lt_c rfl) m0, by dsimp only [keyNdK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 5)), Nat.add_sub_cancel_left]⟩
      · exact ⟨Nat.add_lt_add_left (nat_lt_c rfl) m0, by dsimp only [keyNdK]; rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right m0 6)), Nat.add_sub_cancel_left]⟩
    refine ⟨⟨fun nd hnd => by rw [hNet0_nid]; exact (hKeyK nd hnd).1,
             fun a ha b hb heq => by
               have h1 := (hKeyK a ha).2; have h2 := (hKeyK b hb).2
               rw [heq] at h1; rw [h1] at h2; cases h2; rfl,
             fun e he k => ?_, fun e he => ?_⟩, hPLB.1, hPLB.2⟩
    · rcases (hNet0_ws e).mp he with hb | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (base_wires_keys_ok n hb).1 k
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · rw [hNet0_nid]
      have hlt_m : ∀ k < 7, m0 + k < m0 + 7 := fun k hk => Nat.add_lt_add_left hk m0
      have hlt0 : 0 < m0 + 7 := Nat.add_pos_right m0 (nat_lt_c rfl)
      rcases (hNet0_ws e).mp he with hb | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := base_wires_keys_ok n hb
        exact ⟨fun id sl hs => Nat.lt_of_lt_of_le (h.2.1 id sl hs) (Nat.le_add_right m0 7),
               fun id sl hd => Nat.lt_of_lt_of_le (h.2.2.1 id sl hd) (Nat.le_add_right m0 7)⟩
      · exact ⟨(fun _ _ h => by cases h; exact Nat.lt_add_of_pos_right (nat_lt_c rfl)), (fun _ _ h => by cases h; exact hlt0)⟩
      · exact ⟨(fun _ _ h => by cases h; exact Nat.lt_add_of_pos_right (nat_lt_c rfl)), (fun _ _ h => by cases h; exact hlt_m 2 (nat_lt_c rfl))⟩
      · exact ⟨(fun _ _ h => by cases h; exact hlt_m 1 (nat_lt_c rfl)), (fun _ _ h => by cases h; exact Nat.lt_add_of_pos_right (nat_lt_c rfl))⟩
      · exact ⟨(fun _ _ h => by cases h; exact hlt_m 6 (nat_lt_c rfl)), (fun _ _ h => by cases h; exact hlt_m 1 (nat_lt_c rfl))⟩
      · exact ⟨(fun _ _ h => by cases h; exact hlt_m 2 (nat_lt_c rfl)), (fun _ _ h => by cases h; exact hlt_m 1 (nat_lt_c rfl))⟩
      · exact ⟨(fun _ _ h => by cases h; exact hlt_m 6 (nat_lt_c rfl)), (fun _ _ h => by cases h; exact hlt_m 6 (nat_lt_c rfl))⟩
      · exact ⟨(fun _ _ h => by cases h; exact hlt_m 3 (nat_lt_c rfl)), (fun _ _ h => by cases h; exact hlt_m 2 (nat_lt_c rfl))⟩
      · exact ⟨(fun _ _ h => by cases h; exact hlt_m 3 (nat_lt_c rfl)), (fun _ _ h => by cases h; exact hlt_m 4 (nat_lt_c rfl))⟩
      · exact ⟨(fun _ _ h => by cases h; exact hlt_m 4 (nat_lt_c rfl)), (fun _ _ h => by cases h; exact hlt_m 3 (nat_lt_c rfl))⟩
      · exact ⟨(fun _ _ h => by cases h; exact hlt_m 4 (nat_lt_c rfl)), (fun _ _ h => by cases h; exact hlt_m 5 (nat_lt_c rfl))⟩
  -- **STAGE 0: Reduce `λx. K x I` (`m0..m0+6`) in 4 steps to `CleanLoopGadget net1 m0 (.node 0 .p1)`!**
  have hnoB5 : ∀ e ∈ net0.wires, e.src ≠ .node (m0 + 5) .p1 ∧ e.dst ≠ .node (m0 + 5) .p1 ∧ e.src ≠ .node (m0 + 5) .p2 ∧ e.dst ≠ .node (m0 + 5) .p2 := by
    intro e he
    have h0ne5 : (0 : Nat) ≠ m0 + 5 := Nat.ne_of_lt (Nat.add_pos_right m0 (nat_lt_c rfl))
    rcases (hNet0_ws e).mp he with hb | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := base_wires_keys_ok n hb
      exact ⟨fun h1 => Nat.not_lt_of_ge (Nat.le_add_right m0 5) (h.2.1 _ _ h1),
             fun h1 => Nat.not_lt_of_ge (Nat.le_add_right m0 5) (h.2.2.1 _ _ h1),
             fun h1 => Nat.not_lt_of_ge (Nat.le_add_right m0 5) (h.2.1 _ _ h1),
             fun h1 => Nat.not_lt_of_ge (Nat.le_add_right m0 5) (h.2.2.1 _ _ h1)⟩
    · exact ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), endpoint_ne_of_id_ne h0ne5, endpoint_ne_of_id_ne (nat_ne_self_add rfl), endpoint_ne_of_id_ne h0ne5⟩
    · exact ⟨endpoint_ne_of_id_ne (nat_ne_self_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_self_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl)⟩
    · exact ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_self_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_self_add rfl)⟩
    · exact ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl)⟩
    · exact ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl)⟩
    · exact ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl)⟩
    · exact ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl)⟩
    · exact ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl)⟩
    · exact ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl), endpoint_ne_of_id_ne (nat_ne_add rfl)⟩
    · exact ⟨endpoint_ne_of_id_ne (nat_ne_add rfl), (fun h => by cases h), endpoint_ne_of_id_ne (nat_ne_add rfl), (fun h => by cases h)⟩
  have hK4 := macro_reduceKXI_step4 hC0 m0
    ((hNet0_nds _).mpr (Or.inr (Or.inl rfl)))
    ((hNet0_nds _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    ((hNet0_nds _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    ((hNet0_nds _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    ((hNet0_nds _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    ((hNet0_nds _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    ((hNet0_nds _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    ((hNet0_ws _).mpr (Or.inr (Or.inl rfl)))
    ((hNet0_ws _).mpr (Or.inr (Or.inr (Or.inl rfl))))
    ((hNet0_ws _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    ((hNet0_ws _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    ((hNet0_ws _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    ((hNet0_ws _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
    ((hNet0_ws _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
    ((hNet0_ws _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
    ((hNet0_ws _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))
    ((hNet0_ws _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    hnoB5 (fun k _ _ => endpoint_ne_of_id_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_pos_left (nat_lt_c rfl : 0 < 8) (2 * n)) (Nat.le_add_right m0 k))))
  let schedK : List (Nat × Nat) := [(m0 + 3, m0 + 2), (m0 + 4, m0 + 1), (m0 + 6, m0 + 5), (net0.nextId, net0.nextId + 1)]
  rcases hK4 with ⟨net1, hRunK, hC1, _, hTrK, hLoop1, hnd1, hkeep1⟩
  have hndB : ∀ nd ∈ net0.nodes, nd.id < m0 → nd ∈ net1.nodes :=
    fun nd hnd hlt => hnd1 nd hnd (fun k _ _ => ne_lt_add hlt k)
  have hkeepB : ∀ e ∈ net0.wires, (∀ id sl, e.src = .node id sl → id < m0) → (∀ id sl, e.dst = .node id sl → id < m0) → e ∈ net1.wires :=
    fun e he hs hd => hkeep1 e he (fun k _ _ sl => ⟨fun h => Nat.not_lt_of_ge (Nat.le_add_right m0 k) (hs _ _ h), fun h => Nat.not_lt_of_ge (Nat.le_add_right m0 k) (hd _ _ h)⟩)
      (fun h => Nat.lt_irrefl m0 (hs _ _ h)) (fun h => Nat.lt_irrefl m0 (hd _ _ h))
      (fun h => Nat.lt_irrefl m0 (hs _ _ h)) (fun h => Nat.lt_irrefl m0 (hd _ _ h))
  have hkeepB_of_base : ∀ e, (e = ⟨.node 0 .p2, .root, PosHomeo.id⟩ ∨ e = ⟨.node 1 .p2, .node 0 .p0, PosHomeo.id⟩ ∨
       e = ⟨.node 2 .p0, .node 1 .p0, PosHomeo.id⟩ ∨ e = ⟨.node (5 + 2 * n) .p0, .node 1 .p1, PosHomeo.id⟩ ∨
       e = ⟨.node 3 .p0, .node 2 .p2, PosHomeo.id⟩ ∨ e = ⟨.node 4 .p2, .node 3 .p2, PosHomeo.id⟩ ∨
       e = ⟨.node 3 .p1, .node (4 + n) .p1, PosHomeo.id⟩ ∨
       (∃ j < n, e = ⟨.node (4 + j + 1) .p2, .node (4 + j) .p1, PosHomeo.id⟩) ∨
       e = ⟨.node 2 .p1, fanChainTarget (5 + n) 4 n, fanChainWeight n⟩ ∨
       (∃ j < n, e = ⟨.node (5 + n + j) .p1, .node (4 + j) .p0, iterateHomeo genx 1⟩) ∨
       (∃ j < n, e = ⟨.node (5 + n + j) .p2, fanChainTarget (5 + n + j + 1) (4 + j + 1) (n - 1 - j), fanChainWeight (n - 1 - j)⟩) ∨
       e = ⟨.node (5 + 2 * n) .p1, .node (7 + 2 * n) .p0, PosHomeo.id⟩ ∨
       e = ⟨.node (7 + 2 * n) .p1, .node (6 + 2 * n) .p0, PosHomeo.id⟩ ∨
       e = ⟨.node (7 + 2 * n) .p2, .node (6 + 2 * n) .p1, PosHomeo.id⟩ ∨
       e = ⟨.node (6 + 2 * n) .p2, .node (5 + 2 * n) .p2, PosHomeo.id⟩) → e ∈ net1.wires :=
    fun e hb => hkeepB e ((hNet0_ws e).mpr (Or.inl hb)) (base_wires_keys_ok n hb).2.1 (base_wires_keys_ok n hb).2.2.1
  -- **STAGE 1: Run shared `run_Cn_D_loop_core n` (`COMM = n`)!**
  have hCore := run_Cn_D_loop_core n hC1
    (hndB _ ((hNet0_nds _).mpr (Or.inl (Or.inl rfl))) (Nat.add_pos_left (nat_lt_c rfl : 0 < 8) (2 * n)))
    (hndB _ ((hNet0_nds _).mpr (Or.inl (Or.inr (Or.inl rfl)))) (Nat.lt_of_lt_of_le (nat_lt_c rfl : 1 < 8) (Nat.le_add_right 8 (2 * n))))
    (hndB _ ((hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inl rfl))))) (Nat.lt_of_lt_of_le (nat_lt_c rfl : 2 < 8) (Nat.le_add_right 8 (2 * n))))
    (hndB _ ((hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (Nat.lt_of_lt_of_le (nat_lt_c rfl : 3 < 8) (Nat.le_add_right 8 (2 * n))))
    (fun j hj => ⟨_, hndB _ ((hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))))) (by dsimp only [m0]; omega), rfl, rfl⟩)
    (fun j hj => ⟨_, hndB _ ((hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))))) (by dsimp only [m0]; omega), rfl, rfl, rfl⟩)
    ⟨Nat.ne_of_lt (Nat.add_lt_add_right (nat_lt_c rfl : 5 < 7) (2 * n)),
     Nat.ne_of_lt (Nat.add_lt_add_right (nat_lt_c rfl : 5 < 6) (2 * n)),
     Nat.ne_of_gt (Nat.add_lt_add_right (nat_lt_c rfl : 6 < 7) (2 * n)),
     ⟨_, hndB _ ((hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) (Nat.add_lt_add_right (nat_lt_c rfl : 5 < 8) (2 * n)), rfl, rfl⟩,
     ⟨_, hndB _ ((hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))) (Nat.add_lt_add_right (nat_lt_c rfl : 7 < 8) (2 * n)), rfl, rfl, rfl⟩,
     ⟨_, hndB _ ((hNet0_nds _).mpr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) (Nat.add_lt_add_right (nat_lt_c rfl : 6 < 8) (2 * n)), rfl, rfl⟩,
     ⟨PosHomeo.id, hkeepB_of_base _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
     ⟨PosHomeo.id, hkeepB_of_base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))), fun _ => rfl⟩,
     ⟨PosHomeo.id, hkeepB_of_base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))), fun _ => rfl⟩,
     ⟨PosHomeo.id, hkeepB_of_base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))), fun _ => rfl⟩,
     ⟨PosHomeo.id, hkeepB_of_base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))))), fun _ => rfl⟩⟩
    hLoop1
    (hkeepB_of_base _ (Or.inl rfl))
    (hkeepB_of_base _ (Or.inr (Or.inl rfl)))
    (hkeepB_of_base _ (Or.inr (Or.inr (Or.inl rfl))))
    (hkeepB_of_base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    (hkeepB_of_base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    (hkeepB_of_base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
    (fun j hj => hkeepB_of_base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))))))
    (hkeepB_of_base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
    (fun j hj => hkeepB_of_base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))))))))))
    (fun j hj => hkeepB_of_base _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))))))))))))
  rcases hCore with ⟨schedC, finalId, hCommC, hWF, hTrC, hTyp, hWR, hWL, hH1⟩
  have hRunApp : runOpSched (fun _ => nativeBetaBridge) net0 (schedK ++ schedC) =
      ((runOpSched (fun _ => nativeBetaBridge) net1 schedC).1,
       [none, none, none, none] ++ (runOpSched (fun _ => nativeBetaBridge) net1 schedC).2) := by
    rw [runOpSched_append, hRunK]
  refine ⟨schedK ++ schedC, finalId, ?_, ?_, validNBH1LoopTrace_append_pair hRunK hTrK hTrC, ?_, ?_, ?_, ?_⟩
  · rw [hRunApp]; dsimp only; rw [count_comm_append, hCommC]; show 0 + n = n; omega
  · rw [hRunApp]; exact hWF
  · rw [hRunApp]; exact hTyp
  · rw [hRunApp]; exact hWR
  · rw [hRunApp]; exact hWL
  · rw [hRunApp]; exact hH1

/-- **SECTION 4D GRAND HEADLINE (`theorem_parametric_multiComm_Cn_D_I_and_Cn_D_KXI_NB_H1`)**:
    INFINITE PARAMETRIC MULTI-`COMM` CLOSED-UTLC `(H1)` COMPILER ADMISSION (`∀ n : Nat`, `COMM = n`!)!
    For **EVERY** `n : Nat` (arbitrarily deep `COMM` cascades `0, 1, 2, 3, ..., n, ...`!), BOTH:
    1. `translateOpNet (ctCn_D_I (n + 1))` (`C_{n+1} D I`), AND
    2. `translateOpNet (ctCn_D_KXI (n + 1))` (`C_{n+1} D (λx. K x I)`, where `BF` refutes `(H1)`!)
    exhibit concrete `ValidNBH1LoopTrace` reductions on `runOpSched (fun _ => nativeBetaBridge)` emitting
    **EXACTLY `n` live `some .comm` events**, producing a surviving root `.loop finalId` lambda wired to
    `.root` with `HasNBH1Typing netF finalId` AND certifying Conjecture `(H1)`
    (`FixesGeOne w ∧ RightmostLe w PosHomeo.id ∧ ¬ PointwiseEq w genKII`) — 100% ZERO CHOICE POSTULATE! -/
theorem theorem_parametric_multiComm_Cn_D_I_and_Cn_D_KXI_NB_H1 :
    ∀ n : Nat,
      (let netI := translateOpNet (ctCn_D_I (n + 1))
       ∃ (schedI : List (Nat × Nat)) (finalIdI : Nat),
         let resI := runOpSched (fun _ => nativeBetaBridge) netI schedI
         resI.2.count (some .comm) = n ∧ OpNetFreshWF resI.1 ∧ ValidNBH1LoopTrace netI schedI ∧
         HasNBH1Typing resI.1 finalIdI ∧
         (∃ wR : PosHomeo, ⟨.node finalIdI .p0, .root, wR⟩ ∈ resI.1.wires) ∧
         (∃ wL : PosHomeo, ⟨.node finalIdI .p1, .node finalIdI .p2, wL⟩ ∈ resI.1.wires) ∧
         (∀ e ∈ resI.1.wires, e.src = .node finalIdI .p1 → e.dst = .node finalIdI .p2 →
           FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII)) ∧
      (let netK := translateOpNet (ctCn_D_KXI (n + 1))
       ∃ (schedK : List (Nat × Nat)) (finalIdK : Nat),
         let resK := runOpSched (fun _ => nativeBetaBridge) netK schedK
         resK.2.count (some .comm) = n ∧ OpNetFreshWF resK.1 ∧ ValidNBH1LoopTrace netK schedK ∧
         HasNBH1Typing resK.1 finalIdK ∧
         (∃ wR : PosHomeo, ⟨.node finalIdK .p0, .root, wR⟩ ∈ resK.1.wires) ∧
         (∃ wL : PosHomeo, ⟨.node finalIdK .p1, .node finalIdK .p2, wL⟩ ∈ resK.1.wires) ∧
         (∀ e ∈ resK.1.wires, e.src = .node finalIdK .p1 → e.dst = .node finalIdK .p2 →
           FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII)) :=
  fun n => ⟨theorem_parametric_multiComm_Cn_D_I_NB_H1 n, theorem_parametric_multiComm_Cn_D_KXI_NB_H1 n⟩



/-! ============================================================================
    SECTION 5 (SPRINT 63D): Pure-Kernel Zero-Postulate (`{}`!) `S8Net` Witnesses
      1. `utRegimeBMin = D (K I I)` (`ast = 14`, `10` steps, NB & BF):
         - FIFO Step `2` (`low_dl0_at_A2` beta `L3-A9`, Regime B `a2_hi = 1/2 < 1`,
           `w = paX`, `wa2 = paXInv`):
           * **NB**: `cut = 1/4`, `tHi = 1/2`, `N.0 = (1/2, 1]` (**Subcase B1: right-anchored `SubIntv`!**),
             and Step `10` NF (`todo = []`, `COMM = 0`) is `(id, id)`;
           * **BF**: `cut = 1/2`, `tHi = 3/4`, `N.0 = (1, 3/2]` (**Subcase B2: `HighSlackIntv` `< 2`!**),
             and Step `10` NF (`todo = []`, `COMM = 0`) has root `(1/32, 1/8, 1/4, 1)` and loop `id`!
      2. `utS509_Kx_I` (`ast = 29`, `33` steps, **`COMM = 1`**, NB & BF):
         - **NB** NF (`COMM = 1`, `todo = []`, root `id`): loop maps
           `(1/16, 1/4, 1/2, 1) ↦ (1/256, 1/64, 1/2, 1)` (OBEYS `(H1)`!);
         - **BF** NF (`COMM = 1`, `todo = []`, root `id`): loop maps
           `(1/16, 1/4, 1/2, 1) ↦ (1/32, 1/8, 3/4, 1)` (`3/4 > 1/2`, REFUTES `(H1)`!)!
      3. `utC4_D_I = C4 D I` (`ast = 19`, `35` steps, **`COMM = 3`**, NB):
         - FIFO Step `8` (`low_dl0_at_A2` beta `L24-A3`, Regime B `a2_hi = 1/2 < 1`):
           `cut = 1/2`, `tHi = 3/4`, `N.0 = (1, 9/8]` (**Subcase B2: `HighSlackIntv` `< 2`!**);
         - Step `35` NF (`todo = []`, **`COMM = 3`**, root `id`): loop is `id` (OBEYS `(H1)` across `COMM = 3`!)!
    ============================================================================ -/

/-- **SECTION 5 WITNESS 1 (`theorem_kernel_cert_utRegimeBMin_D_KII_both_subcases`)** (`{}` POSTULATES!):
    PURE-KERNEL ZERO-POSTULATE CERTIFICATION OF THE MINIMAL CLOSED-UTLC REGIME B WITNESS
    `utRegimeBMin = D (K I I)` (`ast = 14`, `10` steps) ACROSS BOTH BRIDGES & BOTH REGIME B SUBCASES! -/
theorem theorem_kernel_cert_utRegimeBMin_D_KII_both_subcases :
    utRegimeBMin.isClosed = true ∧ utRegimeBMin.astSize = 14 ∧
    s8RunBothRegimeBNF utRegimeBMin 2 8 =
      (some (some (3, 9, paX, paXInv, Dyad.half, Dyad.quarter, Dyad.half, Dyad.half, Dyad.one),
             some (true, 0,
                   (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
                   (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one))),
       some (some (3, 9, paX, paXInv, Dyad.half, Dyad.half, ⟨3, 2⟩, Dyad.one, ⟨3, 1⟩),
             some (true, 0,
                   (⟨1, 5⟩, Dyad.eighth, Dyad.quarter, Dyad.one),
                   (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one)))) :=
  ⟨rfl, rfl, Prod.ext utRegimeBMin_nb_cert utRegimeBMin_bf_cert⟩

/-- **SECTION 5 WITNESS 2 (`theorem_kernel_cert_utS509_Kx_I_comm1_NB_H1_vs_BF`)** (`{}` POSTULATES!):
    PURE-KERNEL ZERO-POSTULATE `COMM = 1` (`33` STEPS) `(H1)` SEPARATION ON `utS509_Kx_I` (`ast = 29`):
      - **NB** NF (`COMM = 1`, `todo = []`, root `id`): loop maps
        `(1/16, 1/4, 1/2, 1) ↦ (1/256, 1/64, 1/2, 1)` (OBEYS `(H1)`!);
      - **BF** NF (`COMM = 1`, `todo = []`, root `id`): loop maps
        `(1/16, 1/4, 1/2, 1) ↦ (1/32, 1/8, 3/4, 1)` (`3/4 > 1/2`, REFUTES `(H1)`!)! -/
theorem theorem_kernel_cert_utS509_Kx_I_comm1_NB_H1_vs_BF :
    utS509_Kx_I.isClosed = true ∧ utS509_Kx_I.astSize = 29 ∧
    s8RunBothSingleL utS509_Kx_I 33 (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) =
      (some (true, 1,
             (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
             (⟨1, 8⟩, ⟨1, 6⟩, Dyad.half, Dyad.one)),
       some (true, 1,
             (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
             (⟨1, 5⟩, Dyad.eighth, ⟨3, 2⟩, Dyad.one))) :=
  ⟨rfl, rfl, Prod.ext utS509_Kx_I_nb_cert utS509_Kx_I_bf_cert⟩

/-- **SECTION 5 WITNESS 3 (`theorem_kernel_cert_utC4_D_I_comm3_regimeB_NB_H1`)** (`{}` POSTULATES!):
    PURE-KERNEL ZERO-POSTULATE `COMM = 3` (`35` STEPS) + LIVE REGIME B CERTIFICATION ON `utC4_D_I = C4 D I` (`ast = 19`):
      - Step `8` (`L24-A3`): Regime B `a2_hi = 1/2 < 1`, `N.0 = (1, 9/8]` (**Subcase B2 `HighSlackIntv` `< 2`!**);
      - Step `35` NF (`COMM = 3`, `todo = []`, root `id`): loop is `id` (OBEYS `(H1)` across `COMM = 3`!)! -/
theorem theorem_kernel_cert_utC4_D_I_comm3_regimeB_NB_H1 :
    utC4_D_I.isClosed = true ∧ utC4_D_I.astSize = 19 ∧
    s8RunSinglePassRegimeBNF false utC4_D_I 8 27 =
      some (some (24, 3,
                  [(some Dyad.half, 2), (some Dyad.half, 1), (none, 0)],
                  [(some Dyad.half, 1), (some Dyad.half, -1), (some Dyad.one, -2), (some Dyad.one, -1), (none, 0)],
                  Dyad.half, Dyad.half, ⟨3, 2⟩, Dyad.one, ⟨9, 3⟩),
            some (true, 3,
                  (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
                  (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one))) :=
  ⟨rfl, rfl, utC4_D_I_nb_cert⟩

/-! ============================================================================
    SECTION 6: Track 63D Grand Master Capstone (100% ZERO CHOICE POSTULATE!)
    ============================================================================ -/

/-- **TRACK 63D GRAND MASTER CAPSTONE (`track63d_regimeB_subintv_and_parametric_multicomm_h1_master`)**:
    100% ZERO CHOICE POSTULATE (`propext` + `Quot.sound` only; `{}` on ALL THREE Section 5 kernel certs!).
    Bundles ALL Sprint 63D machine-proved closures across Assaults 1 & 2:
      1. **ASSAULT 1 — CLOSING REGIME B HIGH-SLACK `low_dl0_at_A2` (`100%` REGIME A + REGIME B COVERAGE!)**:
         - Universal `SubIntv` + `RegimeB` bridge laws for BOTH `betaFreeBridge` and `nativeBetaBridge`;
         - `theorem_translateOpNet_hasUnifiedSubIntvSlackCtx` for ALL `ct : ClosedTerm`;
         - Exact soundness `theorem_unifiedSubIntvSlackCtx_implies_fanIntervalDisjoint_halfBarrier_dSep`
           across BOTH Regime A (`SubIntv`) AND Regime B (`HighSlackIntv`)!
         - Unified preservation `theorem_stepOpNet_lowDl0AtA2Beta_both_regimes_preserves_subIntvSlackCtx`
           across ALL `low_dl0_at_A2` non-linear `beta` steps (Regime A + Regime B B1 + Regime B B2)
           under BOTH `BF` and `NB`!
         - Concrete closure `theorem_regimeB_obsNets_closed_both_bridges` of BOTH
           `obsNet4_regimeB_highSlack` (`(1, 3/2]`) AND `obsNet5_regimeB_D_KII_core`
           (NB `(1/2, 1]` Subcase B1 vs BF `(1, 3/2]` Subcase B2)!
      2. **ASSAULT 2 — INFINITE PARAMETRIC MULTI-`COMM` CLOSED-UTLC `(H1)` COMPILER ADMISSION (`∀ n : Nat`, `COMM = n`!)**:
         - `theorem_parametric_multiComm_Cn_D_I_and_Cn_D_KXI_NB_H1`: for EVERY `n : Nat`, BOTH
           `translateOpNet (ctCn_D_I (n + 1))` AND `translateOpNet (ctCn_D_KXI (n + 1))` reduce
           on `OpNet` under `nativeBetaBridge` emitting EXACTLY `n` live `some .comm` events,
           with certified `OpNetFreshWF`, `ValidNBH1LoopTrace`, `HasNBH1Typing`, surviving root &
           loop wires, and Conjecture `(H1)`!
      3. **THREE PURE-KERNEL ZERO-POSTULATE (`{}`!) `S8Net` WITNESSES**:
         - `utRegimeBMin = D (K I I)` (`ast = 14`, `10` steps, Step 2 Regime B NB B1 `(1/2, 1]` vs BF B2 `(1, 3/2]`);
         - `utS509_Kx_I` (`ast = 29`, `33` steps, `COMM = 1`: NB `(1/256, 1/64, 1/2, 1)` `(H1)` vs BF `(1/32, 1/8, 3/4, 1)` `¬(H1)`);
         - `utC4_D_I = C4 D I` (`ast = 19`, `35` steps, `COMM = 3`: Step 8 Regime B `(1, 9/8]` + Step 35 NF `COMM = 3`, `id` `(H1)`)! -/
theorem track63d_regimeB_subintv_and_parametric_multicomm_h1_master :
    -- 1. Universal bridge laws (BF & NB) + `translateOpNet` unified init:
    (BridgeExactShift (fun _ => betaFreeBridge) ∧ BridgeSubOne (fun _ => betaFreeBridge) ∧
     BridgeSubIntvShift (fun _ => betaFreeBridge) ∧ BridgeStrictSubOne (fun _ => betaFreeBridge) ∧
     BridgeExactShift (fun _ => nativeBetaBridge) ∧ BridgeSubOne (fun _ => nativeBetaBridge) ∧
     BridgeSubIntvShift (fun _ => nativeBetaBridge) ∧ BridgeStrictSubOne (fun _ => nativeBetaBridge)) ∧
    (∀ ct : ClosedTerm,
      let net := translateOpNet ct
      OpNetFreshWF net ∧ FanTowerConsistent net ∧ PosFanHasDupLam net ∧
      ∃ U : UnifiedSubIntvSlackCtxCert net, UnifiedBarrierSafe net U) ∧
    -- 2. Unified Regime A + Regime B Soundness:
    (∀ (net : OpNet), FanTowerConsistent net → PosFanHasDupLam net →
      ∀ (U : UnifiedSubIntvSlackCtxCert net), UnifiedBarrierSafe net U →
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
    -- 3. Unified Regime A + Regime B `low_dl0_at_A2` non-linear `beta` preservation:
    (∀ (bridgeOf : Nat → PosHomeo → PosHomeo),
      BridgeExactShift bridgeOf → BridgeSubOne bridgeOf →
      BridgeSubIntvShift bridgeOf → BridgeStrictSubOne bridgeOf →
      ∀ (net : OpNet), OpNetFreshWF net → FanTowerConsistent net → PosFanHasDupLam net →
      ∀ (U : UnifiedSubIntvSlackCtxCert net) (uid vid : Nat) (u v : OpNode) (em : OpWire),
        findOpNode net.nodes uid = some u → findOpNode net.nodes vid = some v →
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em →
        u.tag = .posTag .lam → v.tag = .negTag .app →
        LowDl0AtA2BetaUnified net U bridgeOf uid vid em.weight →
        let net' := (stepOpNet bridgeOf net uid vid).1
        OpNetFreshWF net' ∧ FanTowerConsistent net' ∧ PosFanHasDupLam net' ∧
        HasUnifiedSubIntvSlackCtx net') ∧
    -- 4. Concrete Regime B `obsNet4_regimeB_highSlack` & `obsNet5_regimeB_D_KII_core` closures:
    ((let netBF := (stepOpNet (fun _ => betaFreeBridge) obsNet4_regimeB_highSlack 0 1).1
      let netNB := (stepOpNet (fun _ => nativeBetaBridge) obsNet4_regimeB_highSlack 0 1).1
      (∃ U : UnifiedSubIntvSlackCtxCert netBF, UnifiedBarrierSafe netBF U ∧ U.eff 2 = ⟨some PosRat.one, PosRat.threeHalves⟩) ∧
      (∃ U : UnifiedSubIntvSlackCtxCert netNB, UnifiedBarrierSafe netNB U ∧ U.eff 2 = ⟨some PosRat.one, PosRat.threeHalves⟩) ∧
      HighSlackIntv ⟨some PosRat.one, PosRat.threeHalves⟩ FanIntv.unit PosRat.two) ∧
     (let netNB := (stepOpNet (fun _ => nativeBetaBridge) obsNet5_regimeB_D_KII_core 0 1).1
      let netBF := (stepOpNet (fun _ => betaFreeBridge) obsNet5_regimeB_D_KII_core 0 1).1
      (∃ U : UnifiedSubIntvSlackCtxCert netNB, UnifiedBarrierSafe netNB U ∧ U.eff 2 = ⟨some PosRat.halfOne, PosRat.one⟩) ∧
      (∃ U : UnifiedSubIntvSlackCtxCert netBF, UnifiedBarrierSafe netBF U ∧ U.eff 2 = ⟨some PosRat.one, PosRat.threeHalves⟩) ∧
      SubIntv ⟨some PosRat.halfOne, PosRat.one⟩ FanIntv.unit)) ∧
    -- 5. Infinite Parametric Multi-`COMM` Closed-UTLC `(H1)` Compiler Admission (`∀ n : Nat`, `COMM = n`!):
    (∀ n : Nat,
      (let netI := translateOpNet (ctCn_D_I (n + 1))
       ∃ (schedI : List (Nat × Nat)) (finalIdI : Nat),
         let resI := runOpSched (fun _ => nativeBetaBridge) netI schedI
         resI.2.count (some .comm) = n ∧ OpNetFreshWF resI.1 ∧ ValidNBH1LoopTrace netI schedI ∧
         HasNBH1Typing resI.1 finalIdI ∧
         (∃ wR : PosHomeo, ⟨.node finalIdI .p0, .root, wR⟩ ∈ resI.1.wires) ∧
         (∃ wL : PosHomeo, ⟨.node finalIdI .p1, .node finalIdI .p2, wL⟩ ∈ resI.1.wires) ∧
         (∀ e ∈ resI.1.wires, e.src = .node finalIdI .p1 → e.dst = .node finalIdI .p2 →
           FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII)) ∧
      (let netK := translateOpNet (ctCn_D_KXI (n + 1))
       ∃ (schedK : List (Nat × Nat)) (finalIdK : Nat),
         let resK := runOpSched (fun _ => nativeBetaBridge) netK schedK
         resK.2.count (some .comm) = n ∧ OpNetFreshWF resK.1 ∧ ValidNBH1LoopTrace netK schedK ∧
         HasNBH1Typing resK.1 finalIdK ∧
         (∃ wR : PosHomeo, ⟨.node finalIdK .p0, .root, wR⟩ ∈ resK.1.wires) ∧
         (∃ wL : PosHomeo, ⟨.node finalIdK .p1, .node finalIdK .p2, wL⟩ ∈ resK.1.wires) ∧
         (∀ e ∈ resK.1.wires, e.src = .node finalIdK .p1 → e.dst = .node finalIdK .p2 →
           FixesGeOne e.weight ∧ RightmostLe e.weight PosHomeo.id ∧ ¬ PointwiseEq e.weight genKII))) ∧
    -- 6. Three Pure-Kernel Zero-Postulate (`{}`!) `S8Net` Witnesses:
    (utRegimeBMin.isClosed = true ∧ utRegimeBMin.astSize = 14 ∧
     utS509_Kx_I.isClosed = true ∧ utS509_Kx_I.astSize = 29 ∧
     utC4_D_I.isClosed = true ∧ utC4_D_I.astSize = 19 ∧
     s8RunBothRegimeBNF utRegimeBMin 2 8 =
       (some (some (3, 9, paX, paXInv, Dyad.half, Dyad.quarter, Dyad.half, Dyad.half, Dyad.one),
              some (true, 0,
                    (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
                    (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one))),
        some (some (3, 9, paX, paXInv, Dyad.half, Dyad.half, ⟨3, 2⟩, Dyad.one, ⟨3, 1⟩),
              some (true, 0,
                    (⟨1, 5⟩, Dyad.eighth, Dyad.quarter, Dyad.one),
                    (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one)))) ∧
     s8RunBothSingleL utS509_Kx_I 33 (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one) =
       (some (true, 1,
              (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
              (⟨1, 8⟩, ⟨1, 6⟩, Dyad.half, Dyad.one)),
        some (true, 1,
              (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
              (⟨1, 5⟩, Dyad.eighth, ⟨3, 2⟩, Dyad.one))) ∧
     s8RunSinglePassRegimeBNF false utC4_D_I 8 27 =
       some (some (24, 3,
                   [(some Dyad.half, 2), (some Dyad.half, 1), (none, 0)],
                   [(some Dyad.half, 1), (some Dyad.half, -1), (some Dyad.one, -2), (some Dyad.one, -1), (none, 0)],
                   Dyad.half, Dyad.half, ⟨3, 2⟩, Dyad.one, ⟨9, 3⟩),
             some (true, 3,
                   (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one),
                   (Dyad.sixteenth, Dyad.quarter, Dyad.half, Dyad.one)))) :=
  ⟨⟨betaFreeBridge_exactShift, betaFreeBridge_subOne, betaFreeBridge_subIntvShift, betaFreeBridge_strictSubOne,
    nativeBetaBridge_exactShift, nativeBetaBridge_subOne, nativeBetaBridge_subIntvShift, nativeBetaBridge_strictSubOne⟩,
   theorem_translateOpNet_hasUnifiedSubIntvSlackCtx,
   fun _ hT hP U hSafe _ _ _ hu hv hem hut hvt hs hd =>
     let h := theorem_unifiedSubIntvSlackCtx_implies_fanIntervalDisjoint_halfBarrier_dSep hT hP U hSafe hu hv hem hut hvt hs hd
     ⟨h.1, h.2.1⟩,
   fun br hBr hSub hSh hStr _ hW hT hP U uid vid u v em hfu hfv hfm hut hvt hLD =>
     let h := theorem_stepOpNet_lowDl0AtA2Beta_both_regimes_preserves_subIntvSlackCtx br hBr hSub hSh hStr hW hT hP U uid vid u v em hfu hfv hfm hut hvt hLD
     ⟨h.1, h.2.1, h.2.2.1, Exists.elim h.2.2.2 (fun U' _ => ⟨U'⟩)⟩,
   theorem_regimeB_obsNets_closed_both_bridges,
   theorem_parametric_multiComm_Cn_D_I_and_Cn_D_KXI_NB_H1,
   ⟨theorem_kernel_cert_utRegimeBMin_D_KII_both_subcases.1,
    theorem_kernel_cert_utRegimeBMin_D_KII_both_subcases.2.1,
    theorem_kernel_cert_utS509_Kx_I_comm1_NB_H1_vs_BF.1,
    theorem_kernel_cert_utS509_Kx_I_comm1_NB_H1_vs_BF.2.1,
    theorem_kernel_cert_utC4_D_I_comm3_regimeB_NB_H1.1,
    theorem_kernel_cert_utC4_D_I_comm3_regimeB_NB_H1.2.1,
    theorem_kernel_cert_utRegimeBMin_D_KII_both_subcases.2.2,
    theorem_kernel_cert_utS509_Kx_I_comm1_NB_H1_vs_BF.2.2,
    theorem_kernel_cert_utC4_D_I_comm3_regimeB_NB_H1.2.2⟩⟩

end S8S10.RegimeBSubIntvAndParametricMultiCommH163D
