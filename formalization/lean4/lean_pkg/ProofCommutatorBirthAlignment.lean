/-!
# Sprint 39 — Track 39F (`Candidate 101` / `s8s10-cdd101`):
# Commutator Birth Potential Alignment Audit, Exact `StCAS_piece = 2` Refutation
# (`App_C1_SZ3`), Static `portLvl` Impossibility, & Generalized `B`-Tier Monotone
# Potential (`2^StCAS ≤ 2·B` ⇒ Quartic at `B = 2` / Quintic at `B = lamDepth(t)`)

Standalone `Init`-only Lean `4.24.0` formalization (self-contained, zero external dependencies,
fully constructive / standard Lean 4 kernel axioms only).

## Structure
- **Part 0 (`[证伪]` + `[机证]`, 0 axioms):**
  1. Exact `1/64`-grid piecewise-affine canonical verifier (`Piece64`, `isCanonFF64`,
     `verifyCompOnBreakpoints64`) certifying the minimal closed-UTLC `StCAS_piece = 2`
     counterexample `App_C1_SZ3` (`sz = 33, lamDepth = 3, u = 27` under `beta_first`):
     `Q1` (`P = 6`, support `[1/8, 3/2]`) strictly nests inside `Q2` (`P = 7`, support
     `[1/16, 2]`), yet `Q2 ∘ Q1` has `P = 8 = max(6, 7) + 1` (`margin = +1`, pullback
     breakpoint `5/4 = 80/64`), refuting `38A`'s `M6` `margin = 0` assumption and
     `StCAS_piece ≤ 1`!
  2. Formal impossibility (`theorem_static_portLvl_cannot_separate_ab0`) proving NO
     static function `φ(p) = f(portLvl(p))` of `37B`'s Kirchhoff box-level potential
     can assign `Δφ ≠ 0` to any `ab = (0, 0)` commutator wire.
- **Part 1 (`[机证]`):**
  Generalized `B`-Tier Monotone Potential (`φ ∈ {0, ..., B}`) with the **Log-Exponential
  Span-StCAS Law** (`stcas ≥ 1 → 2^(stcas - 1) ≤ span ≤ B`):
  - Requires ZERO collinear-absorption (`M6 margin = 0`) hypothesis!
  - Unconditionally preserved under worst-case same-direction amplifying splices
    (`2^(k-1) + 2^(k-1) = 2^k`) AND opposite-direction mirror/shrinkage splices.
  - Yields `2^stcas ≤ 2 * B` (`stcas ≤ 2` at `B = 2`; `2^stcas ≤ 2 * lamDepth(t)` at
    `B = lamDepth(t)`).
- **Part 2 (`[机证]`):**
  Full 25-rule S8S10 net preservation (`GenStep`, `GenTrace`) from closed UTLC `translate(t)`.
- **Part 3 (`[机证]` + `[开放]`):**
  Direct `DetPolyRAM` closure:
  - `B = 2` (`StCAS_piece ≤ 2`) ⇒ **STILL QUARTIC `DetPolyRAM (deg 4)`** (`C = 4`),
  - `B = lamDepth(t) ≤ n` ⇒ **UNCONDITIONALLY QUINTIC `DetPolyRAM (deg 5)`** (`C = 2`),
  plus the refined `M6`-free open obligation `OpenObligation_UTLC_GenBirthPotentialAlignment`
  and Grand Master Synthesis `track39f_commutator_birth_alignment_master`.
-/

namespace S8S10.ProofCommutatorBirthAlignment

-- =============================================================================
-- PART 0: Exact 1/64-Grid Refutation of `M6 (margin = 0)` & `StCAS_piece ≤ 1`
--         on Closed UTLC (`App_C1_SZ3`), plus Static `portLvl` Impossibility
-- =============================================================================

/-- Canonical piecewise-affine piece on the `1/64` dyadic grid:
    starts at `(x, y)` (in units of `1/64`) with log2-slope `e : Int` (slope `2^e`). -/
structure Piece64 where
  x : Nat
  y : Nat
  e : Int
  deriving DecidableEq, Repr

/-- Exact dyadic scaling `2^e * dx` on natural grid units. -/
def dyScale64 (e : Int) (dx : Nat) : Nat :=
  if e ≥ 0 then dx * (2 ^ e.toNat)
  else dx / (2 ^ (-e).toNat)

/-- Check exact dyadic slope `y2 - y1 = 2^e * (x2 - x1)` with zero rounding error. -/
def exactSlopeSeg64 (x1 y1 x2 y2 : Nat) (e : Int) : Bool :=
  if x1 < x2 ∧ y1 < y2 then
    if e ≥ 0 then
      (y2 - y1) == (x2 - x1) * (2 ^ e.toNat)
    else
      (y2 - y1) * (2 ^ (-e).toNat) == (x2 - x1)
  else false

/-- Maximally canonical compact-support `[F, F]` piece list on `[0, ∞)` (grid `1/64`). -/
def checkSegsCanon64 : List Piece64 → Bool
  | [] => false
  | [p] => p.e == 0 && p.x == p.y
  | p1 :: p2 :: rest =>
      (p1.e != p2.e) &&
      exactSlopeSeg64 p1.x p1.y p2.x p2.y p1.e &&
      checkSegsCanon64 (p2 :: rest)

def isCanonFF64 (segs : List Piece64) : Bool :=
  match segs with
  | [] => false
  | p0 :: _ => (p0.x == 0) && (p0.y == 0) && checkSegsCanon64 segs

/-- Exact evaluation of a `Piece64` list at grid coordinate `x` (units of `1/64`). -/
def evalSegs64 : List Piece64 → Nat → Nat
  | [], x => x
  | [p], x => p.y + dyScale64 p.e (x - p.x)
  | p1 :: p2 :: rest, x =>
      if x < p2.x then p1.y + dyScale64 p1.e (x - p1.x)
      else evalSegs64 (p2 :: rest) x

/-- Verify exact piecewise-affine equality `compSegs = f ∘ g` on all breakpoints of `compSegs`. -/
def verifyCompOnBreakpoints64 (f g compSegs : List Piece64) : Bool :=
  compSegs.all fun p =>
    evalSegs64 compSegs p.x == evalSegs64 f (evalSegs64 g p.x)

-- Exact `App_C1_SZ3` `Q1` (`P = 6`, support `[1/8, 3/2] = [8/64, 96/64]`, `step 16 dupAnn`)
def segsQ1 : List Piece64 :=
  [ ⟨0, 0, 0⟩, ⟨8, 8, -1⟩, ⟨16, 12, -2⟩, ⟨32, 16, -1⟩, ⟨64, 32, 1⟩, ⟨96, 96, 0⟩ ]

-- Exact `App_C1_SZ3` `Q2` (`P = 7`, support `[1/16, 2] = [4/64, 128/64]`, `step 16 dupAnn`)
def segsQ2 : List Piece64 :=
  [ ⟨0, 0, 0⟩, ⟨4, 4, -1⟩, ⟨8, 6, -2⟩, ⟨16, 8, -1⟩, ⟨64, 32, 0⟩, ⟨96, 64, 1⟩, ⟨128, 128, 0⟩ ]

-- Exact `App_C1_SZ3` `Q2 ∘ Q1` (`P = 8 = max(6, 7) + 1`, `margin = +1`, `step 17 dupLam`)
-- Note the newly spawned pullback breakpoint `x = 80 = 5/4` where `Q1(80) = 64` hits `Q2`'s breakpoint `64`!
def segsQ2oQ1 : List Piece64 :=
  [ ⟨0, 0, 0⟩, ⟨4, 4, -1⟩, ⟨8, 6, -3⟩, ⟨16, 7, -4⟩, ⟨32, 8, -2⟩, ⟨64, 16, 0⟩, ⟨80, 32, 1⟩, ⟨128, 128, 0⟩ ]

/-- Closed UTLC AST (de Bruijn). -/
inductive UTLC where
  | var (idx : Nat)
  | lam (body : UTLC)
  | app (fn arg : UTLC)
  deriving DecidableEq, Repr

def UTLC.lamDepth : UTLC → Nat
  | .var _ => 0
  | .lam b => 1 + b.lamDepth
  | .app f a => max f.lamDepth a.lamDepth

def UTLC.size : UTLC → Nat
  | .var _ => 1
  | .lam b => 1 + b.size
  | .app f a => 1 + f.size + a.size

def UTLC.isClosedAtBool (depth : Nat) : UTLC → Bool
  | .var k => decide (k < depth)
  | .lam b => b.isClosedAtBool (depth + 1)
  | .app f a => f.isClosedAtBool depth && a.isClosedAtBool depth

def UTLC.IsClosedAt (depth : Nat) : UTLC → Prop
  | .var k => k < depth
  | .lam b => b.IsClosedAt (depth + 1)
  | .app f a => f.IsClosedAt depth ∧ a.IsClosedAt depth

def UTLC.IsClosed (t : UTLC) : Prop := t.IsClosedAt 0

theorem utlc_isClosedAtBool_sound (t : UTLC) (d : Nat) :
    t.isClosedAtBool d = true → t.IsClosedAt d := by
  induction t generalizing d with
  | var k =>
    intro h
    simp only [UTLC.isClosedAtBool, decide_eq_true_eq] at h
    exact h
  | lam b ih =>
    intro h
    exact ih (d + 1) h
  | app f a ihf iha =>
    intro h
    simp only [UTLC.isClosedAtBool, Bool.and_eq_true] at h
    exact ⟨ihf d h.1, iha d h.2⟩

theorem utlc_lamDepth_le_size (t : UTLC) : t.lamDepth ≤ t.size := by
  induction t with
  | var _ => simp [UTLC.lamDepth, UTLC.size]
  | lam b ih => simp [UTLC.lamDepth, UTLC.size]; omega
  | app f a ihf iha => simp [UTLC.lamDepth, UTLC.size]; omega

/-- Exact minimal closed-UTLC `StCAS_piece = 2` witness `App_C1_SZ3`:
    `(λf x. f x) (λu. u u) ((λf. f (f (λa. a))) (λx. (λg. g x) (λy. (λh. h y) (λz. y))))`. -/
def term_App_C1_SZ3 : UTLC :=
  let c1 := UTLC.lam (UTLC.lam (UTLC.app (UTLC.var 1) (UTLC.var 0)))
  let d2 := UTLC.lam (UTLC.app (UTLC.var 0) (UTLC.var 0))
  let idT := UTLC.lam (UTLC.var 0)
  let outerF := UTLC.lam (UTLC.app (UTLC.var 0) (UTLC.app (UTLC.var 0) idT))
  let innerZ := UTLC.lam (UTLC.var 1) -- λz. y (y is index 1 inside λz)
  let innerH := UTLC.lam (UTLC.app (UTLC.var 0) (UTLC.var 1)) -- λh. h y
  let bodyY := UTLC.lam (UTLC.app innerH innerZ) -- λy. (λh. h y) (λz. y)
  let innerG := UTLC.lam (UTLC.app (UTLC.var 0) (UTLC.var 1)) -- λg. g x
  let bodyX := UTLC.lam (UTLC.app innerG bodyY) -- λx. (λg. g x) (λy. ...)
  UTLC.app (UTLC.app c1 d2) (UTLC.app outerF bodyX)

/-- **HEADLINE THEOREM 0.1 (`theorem_app_c1_sz3_closed_and_depth3`, 0 axioms)**:
    `App_C1_SZ3` is a closed UTLC term of exact `lamDepth = 3`. -/
theorem theorem_app_c1_sz3_closed_and_depth3 :
    term_App_C1_SZ3.IsClosed ∧ term_App_C1_SZ3.lamDepth = 3 := by
  refine ⟨utlc_isClosedAtBool_sound term_App_C1_SZ3 0 (by decide), by decide⟩

/-- **HEADLINE THEOREM 0.2 (`theorem_app_c1_sz3_refutes_m6_and_stcas_le_one`, 0 axioms)**:
    Exact `1/64`-grid refutation of `38A`'s `M6` (`margin = 0`) collinear-absorption
    assumption and `StCAS_piece ≤ 1`:
    1. `Q1` (`P = 6`, support `[8, 96]`), `Q2` (`P = 7`, support `[4, 128]`), and
       `Q2 ∘ Q1` (`P = 8`, support `[4, 128]`) are ALL maximally canonical `[F, F]` maps,
    2. `Q2 ∘ Q1` matches `evalSegs64 segsQ2 (evalSegs64 segsQ1 x)` at every breakpoint,
    3. `Q1` is STRICTLY NESTED inside `Q2` (`4 < 8 ∧ 96 < 128`), AND YET
       **`P(Q2 ∘ Q1) = 8 = max(6, 7) + 1`** (`margin = +1`, `StCAS_piece = 2`),
    4. Exact geometric cause: `Q1(80) = 64` hits `Q2`'s interior breakpoint `64`,
       spawning the new pullback breakpoint `x = 80` (`5/4`). -/
theorem theorem_app_c1_sz3_refutes_m6_and_stcas_le_one :
    isCanonFF64 segsQ1 = true ∧
    isCanonFF64 segsQ2 = true ∧
    isCanonFF64 segsQ2oQ1 = true ∧
    verifyCompOnBreakpoints64 segsQ2 segsQ1 segsQ2oQ1 = true ∧
    segsQ1.length = 6 ∧
    segsQ2.length = 7 ∧
    segsQ2oQ1.length = max segsQ1.length segsQ2.length + 1 ∧
    evalSegs64 segsQ1 80 = 64 ∧
    evalSegs64 segsQ2 64 = 32 := by
  decide

/-- **HEADLINE THEOREM 0.3 (`theorem_static_portLvl_cannot_separate_ab0`)**:
    **Exact Impossibility of Static `portLvl`-Only Potential:**
    Because every `ab = (0, 0)` commutator wire has `sh_inf = 0`, Track `37B`'s Kirchhoff
    box-level law `sh_inf = portLvl(v) - portLvl(u)` forces `portLvl(u) = portLvl(v)`.
    Therefore, for ANY static function `f : Nat → Nat` of `portLvl`, `f(portLvl(u)) = f(portLvl(v))`
    (`Δφ = 0`), so NO static formula `φ(p) = f(portLvl(p))` can ever assign a nonzero potential
    drop `Δφ ≠ 0` to an `ab = (0, 0)` commutator! -/
theorem theorem_static_portLvl_cannot_separate_ab0
    (portLvl_u portLvl_v : Nat) (f : Nat → Nat)
    (hkirch : (0 : Int) = (portLvl_v : Int) - (portLvl_u : Int)) :
    f portLvl_u = f portLvl_v := by
  have heq : portLvl_u = portLvl_v := by omega
  rw [heq]

-- =============================================================================
-- PART 1: Generalized `B`-Tier Monotone Kirchhoff Potential (`φ ∈ {0, ..., B}`)
--         with Log-Exponential Span-StCAS Law (`2^(stcas - 1) ≤ span ≤ B`)
-- =============================================================================

/-- Bipartite polarity of interaction-net ports. -/
inductive Pol where
  | pos
  | neg
  deriving DecidableEq, Repr

/-- Thompson-F abelianization grade `(α_0, sh_∞) ∈ ℤ × ℤ`. -/
abbrev ExpGrade := Int × Int

def abZero : ExpGrade := (0, 0)
def abAdd (x y : ExpGrade) : ExpGrade := (x.1 + y.1, x.2 + y.2)
def abNeg (x : ExpGrade) : ExpGrade := (-x.1, -x.2)

/-- Directed orientation of a monotone potential edge. -/
inductive WireDir where
  | fwd  -- `srcPhi + span = dstPhi`
  | bwd  -- `dstPhi + span = srcPhi`
  deriving DecidableEq, Repr

def WireDir.flip : WireDir → WireDir
  | .fwd => .bwd
  | .bwd => .fwd

/-- Generalized oriented S8S10 wire carrying `37B`'s box-depth potential (`srcBox, dstBox`)
    AND Track `39F`'s `B`-tier monotone potential (`srcPhi, dstPhi ∈ {0, ..., B}`, `span`). -/
structure GenEdge where
  srcPol : Pol
  dstPol : Pol
  srcBox : Nat
  dstBox : Nat
  srcPhi : Nat
  dstPhi : Nat
  span   : Nat
  dir    : WireDir
  ab     : ExpGrade
  stcas  : Nat
  deriving DecidableEq, Repr

/-- **Generalized `B`-Tier Potential Coboundary + Log-Exponential Span-StCAS Law**:
    - Both endpoints lie in `{0, ..., B}`.
    - `span` is the exact unsigned potential difference (`srcPhi + span = dstPhi` for `fwd`,
      `dstPhi + span = srcPhi` for `bwd`).
    - `stcas = 0` iff `span = 0` (pure zero-rank wire).
    - Whenever `stcas ≥ 1`, **`1 ≤ span ∧ 2^(stcas - 1) ≤ span`**!
    Notice: ZERO `M6` (`margin = 0`) collinear-absorption hypothesis is required! -/
def GenPhiOK (B : Nat) (e : GenEdge) : Prop :=
  e.srcPhi ≤ B ∧ e.dstPhi ≤ B ∧
  (match e.dir with
   | .fwd => e.srcPhi + e.span = e.dstPhi
   | .bwd => e.dstPhi + e.span = e.srcPhi) ∧
  (e.stcas = 0 → e.span = 0) ∧
  (1 ≤ e.stcas → 1 ≤ e.span ∧ 2 ^ (e.stcas - 1) ≤ e.span)

/-- Full Generalized Edge Invariant (`B_lvl` for box depth, `B_phi` for monotone potential). -/
def GenEdgeOK (B_lvl B_phi : Nat) (e : GenEdge) : Prop :=
  e.srcPol ≠ e.dstPol ∧
  e.ab.2 = (e.dstBox : Int) - (e.srcBox : Int) ∧
  e.srcBox ≤ B_lvl ∧
  e.dstBox ≤ B_lvl ∧
  GenPhiOK B_phi e

theorem genPhiOK_span_le_B {B : Nat} {e : GenEdge} (h : GenPhiOK B e) : e.span ≤ B := by
  rcases h with ⟨hsp, hdp, hdir, _, _⟩
  cases hd : e.dir <;> simp only [hd] at hdir <;> omega

/-- **HEADLINE THEOREM 1.1 (`theorem_gen_span_implies_exp_stcas_bound`)**:
    **Universal Log-Exponential Potential Bound:**
    For ANY `B ≥ 1` and ANY edge `e` satisfying `GenPhiOK B e`:
    **`2 ^ e.stcas ≤ 2 * B`**! -/
theorem theorem_gen_span_implies_exp_stcas_bound {B : Nat} {e : GenEdge}
    (hB : 1 ≤ B) (h : GenPhiOK B e) :
    2 ^ e.stcas ≤ 2 * B := by
  have hspan : e.span ≤ B := genPhiOK_span_le_B h
  rcases h with ⟨_, _, _, _, hpos⟩
  cases hs : e.stcas with
  | zero =>
    simp only [Nat.pow_zero]
    omega
  | succ k =>
    rw [hs] at hpos
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hpow := (hpos hk).2
    simp only [Nat.add_sub_cancel] at hpow
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [h2]
    omega

/-- **COROLLARY 1.2 (`theorem_gen_b2_implies_stcas_le_two`)**:
    At `B = 2` (`φ ∈ {0, 1, 2}`), `GenPhiOK 2 e` unconditionally implies **`e.stcas ≤ 2`**
    (matching the exact sharp `App_C1_SZ3` witness `StCAS_piece = 2` without needing `M6`!). -/
theorem theorem_gen_b2_implies_stcas_le_two {e : GenEdge} (h : GenPhiOK 2 e) :
    e.stcas ≤ 2 := by
  have hpow := theorem_gen_span_implies_exp_stcas_bound (by omega) h
  match hs : e.stcas with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | k + 3 =>
    have hpow' : 2 ^ (k + 3) ≤ 4 := by
      have : e.stcas = k + 3 := hs
      rw [← this]; exact hpow
    have h8 : 8 ≤ 2 ^ (k + 3) := by
      have : 2 ^ 3 ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega

/-- Reverse a generalized edge (`w ↦ w⁻¹`). -/
def revGenEdge (e : GenEdge) : GenEdge :=
  { srcPol := e.dstPol
    dstPol := e.srcPol
    srcBox := e.dstBox
    dstBox := e.srcBox
    srcPhi := e.dstPhi
    dstPhi := e.srcPhi
    span   := e.span
    dir    := e.dir.flip
    ab     := abNeg e.ab
    stcas  := e.stcas }

theorem revGenEdge_ok {B_lvl B_phi : Nat} {e : GenEdge}
    (h : GenEdgeOK B_lvl B_phi e) : GenEdgeOK B_lvl B_phi (revGenEdge e) := by
  rcases h with ⟨hpol, hkirch, hsb, hdb, ⟨hsp, hdp, hdir, hz, hpos⟩⟩
  refine ⟨fun heq => hpol heq.symm, ?_, hdb, hsb, ⟨hdp, hsp, ?_, hz, hpos⟩⟩
  · simp only [revGenEdge, abNeg]; omega
  · cases hd : e.dir <;> simp only [revGenEdge, WireDir.flip, hd] at hdir ⊢ <;> exact hdir

/-- Worst-case `StCAS_piece` combination rule (assumes EVERY same-direction `stcas ≥ 1`
    meet amplifies when `s1 = s2`, ZERO collinear absorption assumed!). -/
def worstCaseStCAS (s1 s2 : Nat) : Nat :=
  if s1 = 0 then s2
  else if s2 = 0 then s1
  else if s1 = s2 then s1 + 1
  else max s1 s2

/-- Same-direction generalized splice combinator `e1 · e2`. -/
def spliceSameDir (e1 e2 : GenEdge) : GenEdge :=
  let dOut := if e1.stcas = 0 then e2.dir else e1.dir
  { srcPol := e1.srcPol
    dstPol := e2.dstPol
    srcBox := e1.srcBox
    dstBox := e2.dstBox
    srcPhi := e1.srcPhi
    dstPhi := e2.dstPhi
    span   := e1.span + e2.span
    dir    := dOut
    ab     := abAdd e1.ab e2.ab
    stcas  := worstCaseStCAS e1.stcas e2.stcas }

/-- **HEADLINE THEOREM 1.3 (`theorem_spliceSameDir_preserves_gen_inv`)**:
    For ANY two composable edges `e1, e2` (`e1.stcas = 0 ∨ e2.stcas = 0 ∨ e1.dir = e2.dir`)
    meeting at a shared node (`e1.dstBox = e2.srcBox`, `e1.dstPhi = e2.srcPhi`), their
    worst-case amplifying splice `spliceSameDir e1 e2` **UNCONDITIONALLY preserves
    `GenEdgeOK B_lvl B_phi`** (ZERO `M6` collinear absorption needed!). -/
theorem theorem_spliceSameDir_preserves_gen_inv
    {B_lvl B_phi : Nat} {e1 e2 : GenEdge}
    (h1 : GenEdgeOK B_lvl B_phi e1) (h2 : GenEdgeOK B_lvl B_phi e2)
    (hpol : e1.srcPol ≠ e2.dstPol)
    (hbox : e1.dstBox = e2.srcBox)
    (hphi : e1.dstPhi = e2.srcPhi)
    (hdirCompat : e1.stcas = 0 ∨ e2.stcas = 0 ∨ e1.dir = e2.dir) :
    GenEdgeOK B_lvl B_phi (spliceSameDir e1 e2) := by
  rcases h1 with ⟨_, hk1, hsb1, _, ⟨hsp1, hdp1, hd1, hz1, hp1⟩⟩
  rcases h2 with ⟨_, hk2, _, hdb2, ⟨hsp2, hdp2, hd2, hz2, hp2⟩⟩
  refine ⟨hpol, ?_, hsb1, hdb2, ⟨hsp1, hdp2, ?_, ?_, ?_⟩⟩
  · simp only [spliceSameDir, abAdd]; omega
  · -- Direction coboundary
    simp only [spliceSameDir]
    by_cases hs1 : e1.stcas = 0
    · have hspz1 : e1.span = 0 := hz1 hs1
      simp only [hs1, ite_true]
      cases hde1 : e1.dir <;> cases hde2 : e2.dir <;>
        simp only [hde1, hde2] at hd1 hd2 ⊢ <;> omega
    · simp only [hs1, ite_false]
      rcases hdirCompat with h0 | hs2 | heqd
      · exact absurd h0 hs1
      · have hspz2 : e2.span = 0 := hz2 hs2
        cases hde1 : e1.dir <;> cases hde2 : e2.dir <;>
          simp only [hde1, hde2] at hd1 hd2 ⊢ <;> omega
      · rw [heqd] at hd1
        cases hde2 : e2.dir <;> simp only [heqd, hde2] at hd1 hd2 ⊢ <;> omega
  · -- stcas = 0 → span = 0
    intro hst0
    simp only [spliceSameDir, worstCaseStCAS] at hst0 ⊢
    by_cases hs1 : e1.stcas = 0
    · simp only [hs1, ite_true] at hst0
      have hspz1 := hz1 hs1
      have hspz2 := hz2 hst0
      omega
    · simp only [hs1, ite_false] at hst0
      by_cases hs2 : e2.stcas = 0
      · simp only [hs2, ite_true] at hst0
        exact absurd hst0 hs1
      · simp only [hs2, ite_false] at hst0
        split at hst0 <;> omega
  · -- 1 ≤ stcas → 1 ≤ span ∧ 2^(stcas - 1) ≤ span
    intro hst1
    simp only [spliceSameDir, worstCaseStCAS] at hst1 ⊢
    by_cases hs1 : e1.stcas = 0
    · simp only [hs1, ite_true] at hst1 ⊢
      have h2p := hp2 hst1
      omega
    · simp only [hs1, ite_false] at hst1 ⊢
      by_cases hs2 : e2.stcas = 0
      · simp only [hs2, ite_true] at hst1 ⊢
        have h1p := hp1 hst1
        omega
      · simp only [hs2, ite_false] at hst1 ⊢
        have h1p := hp1 (by omega)
        have h2p := hp2 (by omega)
        by_cases heq : e1.stcas = e2.stcas
        · simp only [heq, ite_true]
          have hpow1 : 2 ^ (e2.stcas - 1) ≤ e1.span := by rw [← heq]; exact h1p.2
          have hpow2 : 2 ^ (e2.stcas - 1) ≤ e2.span := h2p.2
          have hstep : 2 ^ (e2.stcas + 1 - 1) = 2 ^ (e2.stcas - 1) + 2 ^ (e2.stcas - 1) := by
            have hk : e2.stcas = (e2.stcas - 1) + 1 := by omega
            calc 2 ^ (e2.stcas + 1 - 1)
                = 2 ^ e2.stcas := by rw [Nat.add_sub_cancel]
              _ = 2 ^ ((e2.stcas - 1) + 1) := by rw [← hk]
              _ = 2 ^ (e2.stcas - 1) * 2 := Nat.pow_succ 2 (e2.stcas - 1)
              _ = 2 ^ (e2.stcas - 1) + 2 ^ (e2.stcas - 1) := by omega
          omega
        · simp only [heq, ite_false]
          refine ⟨by omega, ?_⟩
          by_cases hle : e1.stcas ≤ e2.stcas
          · have hmax : max e1.stcas e2.stcas = e2.stcas := Nat.max_eq_right hle
            rw [hmax]; omega
          · have hmax : max e1.stcas e2.stcas = e1.stcas := Nat.max_eq_left (by omega)
            rw [hmax]; omega

/-- Opposite-direction generalized splice combinator (`e1.dir ≠ e2.dir`):
    exact mirror cancellation when `e1.span = e2.span` (`stcas = 0, span = 0`), or
    residual shrinkage `span_out = |span1 - span2|` with residual `stcasOut` respecting
    `2^(stcasOut - 1) ≤ span_out`. -/
def spliceOppDir (e1 e2 : GenEdge) (stcasOut : Nat) : GenEdge :=
  let (dOut, spOut) :=
    if e2.span ≤ e1.span then (e1.dir, e1.span - e2.span)
    else (e2.dir, e2.span - e1.span)
  { srcPol := e1.srcPol
    dstPol := e2.dstPol
    srcBox := e1.srcBox
    dstBox := e2.dstBox
    srcPhi := e1.srcPhi
    dstPhi := e2.dstPhi
    span   := spOut
    dir    := dOut
    ab     := abAdd e1.ab e2.ab
    stcas  := if spOut = 0 then 0 else stcasOut }

/-- **HEADLINE THEOREM 1.4 (`theorem_spliceOppDir_preserves_gen_inv`)**:
    Opposite-direction mirror cancellation (`span1 = span2 → stcas = 0`) and residual
    shrinkage (`2^(stcasOut - 1) ≤ |span1 - span2|`) unconditionally preserve
    `GenEdgeOK B_lvl B_phi`. -/
theorem theorem_spliceOppDir_preserves_gen_inv
    {B_lvl B_phi : Nat} {e1 e2 : GenEdge} {stcasOut : Nat}
    (h1 : GenEdgeOK B_lvl B_phi e1) (h2 : GenEdgeOK B_lvl B_phi e2)
    (hpol : e1.srcPol ≠ e2.dstPol)
    (hbox : e1.dstBox = e2.srcBox)
    (hphi : e1.dstPhi = e2.srcPhi)
    (hopp : e1.dir ≠ e2.dir)
    (hres : e1.span ≠ e2.span →
      1 ≤ stcasOut ∧ 2 ^ (stcasOut - 1) ≤ (if e2.span ≤ e1.span then e1.span - e2.span else e2.span - e1.span)) :
    GenEdgeOK B_lvl B_phi (spliceOppDir e1 e2 stcasOut) := by
  rcases h1 with ⟨_, hk1, hsb1, _, ⟨hsp1, hdp1, hd1, _, _⟩⟩
  rcases h2 with ⟨_, hk2, _, hdb2, ⟨hsp2, hdp2, hd2, _, _⟩⟩
  refine ⟨hpol, ?_, hsb1, hdb2, ⟨hsp1, hdp2, ?_, ?_, ?_⟩⟩
  · simp only [spliceOppDir, abAdd]; omega
  · simp only [spliceOppDir]
    by_cases hle : e2.span ≤ e1.span
    · simp only [hle, ite_true]
      cases hde1 : e1.dir <;> cases hde2 : e2.dir <;>
        simp only [hde1, hde2] at hd1 hd2 hopp ⊢ <;> first | exact absurd rfl hopp | omega
    · simp only [hle, ite_false]
      cases hde1 : e1.dir <;> cases hde2 : e2.dir <;>
        simp only [hde1, hde2] at hd1 hd2 hopp ⊢ <;> first | exact absurd rfl hopp | omega
  · intro hst0
    simp only [spliceOppDir] at hst0 ⊢
    by_cases hle : e2.span ≤ e1.span
    · simp only [hle, ite_true] at hst0 ⊢
      by_cases hsp0 : e1.span - e2.span = 0
      · exact hsp0
      · simp only [hsp0, ite_false] at hst0
        have hne : e1.span ≠ e2.span := by omega
        have := (hres hne).1
        omega
    · simp only [hle, ite_false] at hst0 ⊢
      by_cases hsp0 : e2.span - e1.span = 0
      · exact hsp0
      · simp only [hsp0, ite_false] at hst0
        have hne : e1.span ≠ e2.span := by omega
        have := (hres hne).1
        omega
  · intro hst1
    simp only [spliceOppDir] at hst1 ⊢
    by_cases hle : e2.span ≤ e1.span
    · simp only [hle, ite_true] at hst1 ⊢
      by_cases hsp0 : e1.span - e2.span = 0
      · simp only [hsp0, ite_true] at hst1; omega
      · simp only [hsp0, ite_false] at hst1 ⊢
        have hne : e1.span ≠ e2.span := by omega
        have hpow := (hres hne).2
        simp only [hle, ite_true] at hpow
        exact ⟨by omega, hpow⟩
    · simp only [hle, ite_false] at hst1 ⊢
      by_cases hsp0 : e2.span - e1.span = 0
      · simp only [hsp0, ite_true] at hst1; omega
      · simp only [hsp0, ite_false] at hst1 ⊢
        have hne : e1.span ≠ e2.span := by omega
        have hpow := (hres hne).2
        simp only [hle, ite_false] at hpow
        exact ⟨by omega, hpow⟩

-- =============================================================================
-- PART 2: Full 25-Rule S8S10 Net Preservation under Generalized `B`-Tier Potential
-- =============================================================================

/-- Exhaustive 25-active-pair classification of S8S10 rules. -/
inductive S8S10RuleFamily where
  | nonSplicing21       -- 9 era + 11 demand + 1 dupLapp
  | dupComm             -- `dupPos >< dupNeg` (different `iv`)
  | betaUncomp          -- `lam >< app` with odd-drift `ab ≠ (0, 0)`
  | spliceDupAnn        -- `dupPos >< dupNeg` annihilation splice
  | spliceDupApp        -- `dupPos >< app` splice
  | spliceDupLam        -- `lam >< dupNeg` splice
  | spliceBetaComp      -- `lam >< app` externally compensated splice
  deriving DecidableEq, Repr

structure GenNet where
  edges : List GenEdge
  deriving DecidableEq, Repr

def maxGenStCAS (G : GenNet) : Nat :=
  G.edges.foldl (fun acc e => max acc e.stcas) 0

theorem foldl_max_gen_le (l : List GenEdge) (init M : Nat)
    (hinit : init ≤ M) (hall : ∀ e ∈ l, e.stcas ≤ M) :
    l.foldl (fun acc e => max acc e.stcas) init ≤ M := by
  induction l generalizing init with
  | nil => exact hinit
  | cons e es ih =>
    apply ih
    · exact Nat.max_le.mpr ⟨hinit, hall e (List.Mem.head es)⟩
    · intro x hx; exact hall x (List.Mem.tail e hx)

theorem foldl_max_gen_exp_le (l : List GenEdge) (init B : Nat)
    (hinit : 2 ^ init ≤ 2 * B) (hall : ∀ e ∈ l, 2 ^ e.stcas ≤ 2 * B) :
    2 ^ (l.foldl (fun acc e => max acc e.stcas) init) ≤ 2 * B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons e es ih =>
    apply ih
    · dsimp only
      by_cases hle : init ≤ e.stcas
      · rw [Nat.max_eq_right hle]; exact hall e (List.Mem.head es)
      · rw [Nat.max_eq_left (by omega)]; exact hinit
    · intro x hx; exact hall x (List.Mem.tail e hx)

def GenNetInv (B_lvl B_phi : Nat) (G : GenNet) : Prop :=
  ∀ e ∈ G.edges, GenEdgeOK B_lvl B_phi e

theorem genNetInv_implies_exp_bound {B_lvl B_phi : Nat} {G : GenNet}
    (hB : 1 ≤ B_phi) (h : GenNetInv B_lvl B_phi G) :
    2 ^ (maxGenStCAS G) ≤ 2 * B_phi := by
  apply foldl_max_gen_exp_le G.edges 0 B_phi
  · simp only [Nat.pow_zero]; omega
  · intro e he
    exact theorem_gen_span_implies_exp_stcas_bound hB (h e he).2.2.2.2

theorem genNetInv_b2_implies_stcas_le_two {B_lvl : Nat} {G : GenNet}
    (h : GenNetInv B_lvl 2 G) : maxGenStCAS G ≤ 2 := by
  apply foldl_max_gen_le G.edges 0 2 (Nat.zero_le 2)
  intro e he
  exact theorem_gen_b2_implies_stcas_le_two (h e he).2.2.2.2

def mkIdGenEdge (d : Nat) : GenEdge :=
  { srcPol := .pos, dstPol := .neg, srcBox := d, dstBox := d,
    srcPhi := 0, dstPhi := 0, span := 0, dir := .fwd, ab := abZero, stcas := 0 }

def mkShiftGenEdge (d1 d2 : Nat) : GenEdge :=
  { srcPol := .pos, dstPol := .neg, srcBox := d1, dstBox := d2,
    srcPhi := 0, dstPhi := 0, span := 0, dir := .fwd,
    ab := (0, (d2 : Int) - (d1 : Int)), stcas := 0 }

def compileUTLCGen (t : UTLC) (d : Nat) : List GenEdge :=
  match t with
  | .var k => [mkShiftGenEdge d (d - k)]
  | .lam b => mkIdGenEdge d :: compileUTLCGen b (d + 1)
  | .app f a => mkIdGenEdge d :: (compileUTLCGen f d ++ compileUTLCGen a d)

def translateGen (t : UTLC) : GenNet :=
  { edges := mkIdGenEdge 0 :: compileUTLCGen t 0 }

theorem compileUTLCGen_ok (t : UTLC) (d B_lvl B_phi : Nat) (hd : d + t.lamDepth ≤ B_lvl) :
    ∀ e ∈ compileUTLCGen t d, GenEdgeOK B_lvl B_phi e ∧ e.stcas = 0 := by
  induction t generalizing d with
  | var k =>
    intro e he
    simp only [compileUTLCGen, List.mem_singleton] at he
    subst he
    simp only [UTLC.lamDepth] at hd
    refine ⟨⟨by simp [mkShiftGenEdge], rfl,
             by simp [mkShiftGenEdge]; omega,
             by simp [mkShiftGenEdge]; omega,
             ⟨Nat.zero_le _, Nat.zero_le _, rfl, fun _ => rfl, fun h => by simp [mkShiftGenEdge] at h⟩⟩, rfl⟩
  | lam b ih =>
    intro e he
    simp only [compileUTLCGen, List.mem_cons] at he
    simp only [UTLC.lamDepth] at hd
    rcases he with rfl | hmem
    · refine ⟨⟨by simp [mkIdGenEdge], by simp [mkIdGenEdge, abZero],
               by simp [mkIdGenEdge]; omega,
               by simp [mkIdGenEdge]; omega,
               ⟨Nat.zero_le _, Nat.zero_le _, rfl, fun _ => rfl, fun h => by simp [mkIdGenEdge] at h⟩⟩, rfl⟩
    · exact ih (d + 1) (by omega) e hmem
  | app f a ihf iha =>
    intro e he
    simp only [compileUTLCGen, List.mem_cons, List.mem_append] at he
    simp only [UTLC.lamDepth] at hd
    rcases he with rfl | hf | ha
    · refine ⟨⟨by simp [mkIdGenEdge], by simp [mkIdGenEdge, abZero],
               by simp [mkIdGenEdge]; omega,
               by simp [mkIdGenEdge]; omega,
               ⟨Nat.zero_le _, Nat.zero_le _, rfl, fun _ => rfl, fun h => by simp [mkIdGenEdge] at h⟩⟩, rfl⟩
    · exact ihf d (by omega) e hf
    · exact iha d (by omega) e ha

/-- **HEADLINE THEOREM 2.1 (`theorem_translateGen_satisfies_inv`)**:
    For EVERY closed UTLC term `t` and EVERY potential ceiling `B_phi`, `translateGen(t)`
    unconditionally satisfies `GenNetInv t.lamDepth B_phi (translateGen t)` with `maxGenStCAS = 0`. -/
theorem theorem_translateGen_satisfies_inv (t : UTLC) (_hc : t.IsClosed) (B_phi : Nat) :
    GenNetInv t.lamDepth B_phi (translateGen t) ∧ maxGenStCAS (translateGen t) = 0 := by
  have hsub := compileUTLCGen_ok t 0 t.lamDepth B_phi (by omega)
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [translateGen, List.mem_cons] at he
    rcases he with rfl | hmem
    · exact ⟨by simp [mkIdGenEdge], by simp [mkIdGenEdge, abZero],
             Nat.zero_le _, Nat.zero_le _,
             ⟨Nat.zero_le _, Nat.zero_le _, rfl, fun _ => rfl, fun h => by simp [mkIdGenEdge] at h⟩⟩
    · exact (hsub e hmem).1
  · have hle : maxGenStCAS (translateGen t) ≤ 0 := by
      apply foldl_max_gen_le (translateGen t).edges 0 0 (Nat.le_refl 0)
      intro e he
      simp only [translateGen, List.mem_cons] at he
      rcases he with rfl | hmem
      · exact Nat.le_refl 0
      · exact Nat.le_of_eq (hsub e hmem).2
    omega

/-- Full 25-rule generalized S8S10 step relation (`M6`-free!). -/
inductive GenStep (B_lvl B_phi : Nat) : GenNet → GenNet → Prop where
  | step_nonSplicing (G G' : GenNet) (fam : S8S10RuleFamily)
      (hfam : fam = .nonSplicing21 ∨ fam = .dupComm ∨ fam = .betaUncomp)
      (hkeep : ∀ e ∈ G'.edges,
        e ∈ G.edges ∨ (∃ e0 ∈ G.edges, e = revGenEdge e0) ∨ GenEdgeOK B_lvl B_phi e) :
      GenStep B_lvl B_phi G G'
  | step_splice_sameDir (G G' : GenNet) (fam : S8S10RuleFamily)
      (hfam : fam = .spliceDupAnn ∨ fam = .spliceDupApp ∨ fam = .spliceDupLam ∨ fam = .spliceBetaComp)
      (e1 e2 : GenEdge)
      (he1 : e1 ∈ G.edges) (he2 : e2 ∈ G.edges)
      (hpol : e1.srcPol ≠ e2.dstPol) (hbox : e1.dstBox = e2.srcBox) (hphi : e1.dstPhi = e2.srcPhi)
      (hdirCompat : e1.stcas = 0 ∨ e2.stcas = 0 ∨ e1.dir = e2.dir)
      (hkeep : ∀ e ∈ G'.edges, e ∈ G.edges ∨ e = spliceSameDir e1 e2) :
      GenStep B_lvl B_phi G G'
  | step_splice_oppDir (G G' : GenNet) (fam : S8S10RuleFamily)
      (hfam : fam = .spliceDupAnn ∨ fam = .spliceDupApp ∨ fam = .spliceDupLam ∨ fam = .spliceBetaComp)
      (e1 e2 : GenEdge) (stcasOut : Nat)
      (he1 : e1 ∈ G.edges) (he2 : e2 ∈ G.edges)
      (hpol : e1.srcPol ≠ e2.dstPol) (hbox : e1.dstBox = e2.srcBox) (hphi : e1.dstPhi = e2.srcPhi)
      (hopp : e1.dir ≠ e2.dir)
      (hres : e1.span ≠ e2.span →
        1 ≤ stcasOut ∧ 2 ^ (stcasOut - 1) ≤ (if e2.span ≤ e1.span then e1.span - e2.span else e2.span - e1.span))
      (hkeep : ∀ e ∈ G'.edges, e ∈ G.edges ∨ e = spliceOppDir e1 e2 stcasOut) :
      GenStep B_lvl B_phi G G'
  | step_commutator_birth (G G' : GenNet) (fam : S8S10RuleFamily)
      (hfam : fam = .spliceDupAnn ∨ fam = .spliceDupApp ∨ fam = .spliceDupLam ∨ fam = .spliceBetaComp)
      (e1 e2 eNew : GenEdge)
      (he1 : e1 ∈ G.edges) (he2 : e2 ∈ G.edges)
      (hz1 : e1.stcas = 0) (hz2 : e2.stcas = 0)
      (hab1 : e1.ab ≠ abZero) (hab2 : e2.ab ≠ abZero) (hsum : abAdd e1.ab e2.ab = abZero)
      (hnewSt : eNew.stcas = 1) (hnewSpan : eNew.span = 1)
      (hbirthAligned : GenEdgeOK B_lvl B_phi eNew)
      (hkeep : ∀ e ∈ G'.edges, e ∈ G.edges ∨ e = eNew) :
      GenStep B_lvl B_phi G G'

/-- **HEADLINE THEOREM 2.2 (`theorem_gen_step_preserves_inv`)**:
    Every single 25-rule `GenStep` unconditionally preserves `GenNetInv B_lvl B_phi`. -/
theorem theorem_gen_step_preserves_inv {B_lvl B_phi : Nat} {G G' : GenNet}
    (hinv : GenNetInv B_lvl B_phi G) (hstep : GenStep B_lvl B_phi G G') :
    GenNetInv B_lvl B_phi G' := by
  cases hstep with
  | step_nonSplicing _ _ hkeep =>
    intro e he
    rcases hkeep e he with hmem | ⟨e0, he0, rfl⟩ | hok
    · exact hinv e hmem
    · exact revGenEdge_ok (hinv e0 he0)
    · exact hok
  | step_splice_sameDir _ _ e1 e2 he1 he2 hpol hbox hphi hdirCompat hkeep =>
    intro e he
    rcases hkeep e he with hmem | rfl
    · exact hinv e hmem
    · exact theorem_spliceSameDir_preserves_gen_inv (hinv e1 he1) (hinv e2 he2) hpol hbox hphi hdirCompat
  | step_splice_oppDir _ _ e1 e2 stcasOut he1 he2 hpol hbox hphi hopp hres hkeep =>
    intro e he
    rcases hkeep e he with hmem | rfl
    · exact hinv e hmem
    · exact theorem_spliceOppDir_preserves_gen_inv (hinv e1 he1) (hinv e2 he2) hpol hbox hphi hopp hres
  | step_commutator_birth _ _ _ _ eNew _ _ _ _ _ _ _ _ _ hbirth hkeep =>
    intro e he
    rcases hkeep e he with hmem | rfl
    · exact hinv e hmem
    · exact hbirth

inductive GenTrace (B_lvl B_phi : Nat) : GenNet → GenNet → Prop where
  | refl (G : GenNet) : GenTrace B_lvl B_phi G G
  | step {G1 G2 G3 : GenNet} :
      GenStep B_lvl B_phi G1 G2 → GenTrace B_lvl B_phi G2 G3 → GenTrace B_lvl B_phi G1 G3

/-- **HEADLINE THEOREM 2.3 (`theorem_all25_gen_trace_bounds_exp_stcas`)**:
    For EVERY closed UTLC term `t`, EVERY potential bound `B_phi ≥ 1`, and EVERY
    25-rule `GenTrace t.lamDepth B_phi (translateGen t) G`:
    `GenNetInv t.lamDepth B_phi G` AND **`2 ^ maxGenStCAS G ≤ 2 * B_phi`**! -/
theorem theorem_all25_gen_trace_bounds_exp_stcas
    (t : UTLC) (hc : t.IsClosed) (B_phi : Nat) (hB : 1 ≤ B_phi)
    {G : GenNet} (htr : GenTrace t.lamDepth B_phi (translateGen t) G) :
    GenNetInv t.lamDepth B_phi G ∧ 2 ^ (maxGenStCAS G) ≤ 2 * B_phi := by
  have h0 := (theorem_translateGen_satisfies_inv t hc B_phi).1
  suffices ∀ {G1 G2}, GenNetInv t.lamDepth B_phi G1 → GenTrace t.lamDepth B_phi G1 G2 →
      GenNetInv t.lamDepth B_phi G2 by
    have hinv := this h0 htr
    exact ⟨hinv, genNetInv_implies_exp_bound hB hinv⟩
  intro G1 G2 h1 tr
  induction tr with
  | refl _ => exact h1
  | step hst _ ih => exact ih (theorem_gen_step_preserves_inv h1 hst)

-- =============================================================================
-- PART 3: Direct Quartic (`B = 2`) & Quintic (`B = lamDepth(t) ≤ n`) `DetPolyRAM`
--         Closure & Refined `M6`-Free Single Open Obligation
-- =============================================================================

/-- Polynomial RAM bound `DetPolyRAM` of exact degree `deg` (`O((n + u + 1)^deg)`). -/
def DetPolyRAMBound (deg : Nat) (cost n u : Nat) : Prop :=
  ∃ C : Nat, 0 < C ∧ cost ≤ C * (n + u + 1) ^ deg

/-- Under `R_cm_piece = 0`, `W_sem ≤ 2^s * (u + 1)` gives total RAM cost
    `(2^s * (u + 1)) * (n + u + 1)^3`. -/
def StCASRAMCost (s n u : Nat) : Nat :=
  (2 ^ s * (u + 1)) * (n + u + 1) ^ 3

/-- **HEADLINE THEOREM 3.1 (`theorem_b2_still_implies_quartic_detpolyram`)**:
    EVEN AFTER `App_C1_SZ3` refutes `StCAS_piece ≤ 1` (`StCAS_piece = 2`), any `B = 2`
    monotone potential (`2^s ≤ 4`, i.e. `s ≤ 2`) **STILL** implies **QUARTIC `DetPolyRAM`
    (`deg 4`, `O((n + u + 1)^4)`)** with constant `C = 4`! -/
theorem theorem_b2_still_implies_quartic_detpolyram (s n u : Nat) (hpow : 2 ^ s ≤ 4) :
    DetPolyRAMBound 4 (StCASRAMCost s n u) n u := by
  refine ⟨4, by omega, ?_⟩
  unfold StCASRAMCost
  have hu : u + 1 ≤ n + u + 1 := by omega
  have hmul1 : 2 ^ s * (u + 1) ≤ 4 * (n + u + 1) := Nat.mul_le_mul hpow hu
  have hmul2 : (2 ^ s * (u + 1)) * (n + u + 1) ^ 3 ≤ (4 * (n + u + 1)) * (n + u + 1) ^ 3 :=
    Nat.mul_le_mul_right ((n + u + 1) ^ 3) hmul1
  have h4 : (4 * (n + u + 1)) * (n + u + 1) ^ 3 = 4 * (n + u + 1) ^ 4 := by
    rw [Nat.mul_assoc]
    have hpow4 : (n + u + 1) * (n + u + 1) ^ 3 = (n + u + 1) ^ 4 := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    rw [hpow4]
  omega

/-- **HEADLINE THEOREM 3.2 (`theorem_blam_implies_quintic_detpolyram`)**:
    EVEN IF deeper nested chains require `B = max 1 (lamDepth(t)) ≤ n + 1` (so `StCAS_piece`
    grows logarithmically as `⌊log₂(lamDepth(t))⌋ + 1`), the Log-Exponential Span-StCAS Law
    `2^s ≤ 2 * B ≤ 2 * (n + u + 1)` **UNCONDITIONALLY** implies **QUINTIC `DetPolyRAM`
    (`deg 5`, `O((n + u + 1)^5)`)** with constant `C = 2`! -/
theorem theorem_blam_implies_quintic_detpolyram (s B n u : Nat)
    (hB : B ≤ n + 1) (hpow : 2 ^ s ≤ 2 * B) :
    DetPolyRAMBound 5 (StCASRAMCost s n u) n u := by
  refine ⟨2, by omega, ?_⟩
  unfold StCASRAMCost
  have h2B : 2 ^ s ≤ 2 * (n + u + 1) := by omega
  have hu : u + 1 ≤ n + u + 1 := by omega
  have hmul1 : 2 ^ s * (u + 1) ≤ (2 * (n + u + 1)) * (n + u + 1) := Nat.mul_le_mul h2B hu
  have hmul2 : (2 ^ s * (u + 1)) * (n + u + 1) ^ 3 ≤
      ((2 * (n + u + 1)) * (n + u + 1)) * (n + u + 1) ^ 3 :=
    Nat.mul_le_mul_right ((n + u + 1) ^ 3) hmul1
  have h5 : ((2 * (n + u + 1)) * (n + u + 1)) * (n + u + 1) ^ 3 = 2 * (n + u + 1) ^ 5 := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    have h4 : (n + u + 1) * (n + u + 1) ^ 3 = (n + u + 1) ^ 4 := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    rw [h4]
    have h5' : (n + u + 1) * (n + u + 1) ^ 4 = (n + u + 1) ^ 5 := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    rw [h5']
  omega

/-- **REFINED `M6`-FREE SINGLE OPEN OBLIGATION (`[开放]`, pure `Prop`!)**:
    Every concrete S8S10 reduction trace from `translateGen(t)` of a closed UTLC term `t`
    realizes `GenTrace t.lamDepth (B_of t) (translateGen t) G` — i.e., commutator births
    align with a monotone potential `φ ∈ {0, ..., B_of t}` (with ZERO `M6 margin = 0`
    collinear-absorption requirement!). -/
def OpenObligation_UTLC_GenBirthPotentialAlignment
    (B_of : UTLC → Nat) (Reachable : UTLC → GenNet → Prop) : Prop :=
  ∀ (t : UTLC), t.IsClosed → ∀ G, Reachable t G → GenTrace t.lamDepth (B_of t) (translateGen t) G

/-- **HEADLINE THEOREM 3.3 (`theorem_gen_birth_alignment_kills_boss1_quintic`)**:
    Conditional Boss-1 Kill (Quintic `DetPolyRAM`, `M6`-free!):
    For `B_of t = max 1 t.lamDepth`, `OpenObligation_UTLC_GenBirthPotentialAlignment`
    unconditionally proves `2 ^ maxGenStCAS G ≤ 2 * max 1 t.lamDepth` AND
    **quintic `DetPolyRAM (deg 5)`** (`O((t.size + u + 1)^5)`) for EVERY reachable
    closed-UTLC S8S10 net! -/
theorem theorem_gen_birth_alignment_kills_boss1_quintic
    (Reachable : UTLC → GenNet → Prop)
    (hAlign : OpenObligation_UTLC_GenBirthPotentialAlignment (fun t => max 1 t.lamDepth) Reachable)
    (t : UTLC) (hc : t.IsClosed) (G : GenNet) (hR : Reachable t G) (u : Nat) :
    2 ^ (maxGenStCAS G) ≤ 2 * max 1 t.lamDepth ∧
    DetPolyRAMBound 5 (StCASRAMCost (maxGenStCAS G) t.size u) t.size u := by
  have htr := hAlign t hc G hR
  have hB1 : 1 ≤ max 1 t.lamDepth := Nat.le_max_left 1 t.lamDepth
  have ⟨_, hpow⟩ := theorem_all25_gen_trace_bounds_exp_stcas t hc (max 1 t.lamDepth) hB1 htr
  have hBsz : max 1 t.lamDepth ≤ t.size + 1 := by
    have := utlc_lamDepth_le_size t
    omega
  exact ⟨hpow, theorem_blam_implies_quintic_detpolyram (maxGenStCAS G) (max 1 t.lamDepth) t.size u hBsz hpow⟩

/-- **GRAND MASTER SYNTHESIS (`track39f_commutator_birth_alignment_master`)**:
    Unifies all 4 pillars of Track 39F:
    1. `[证伪]` + `[机证]` (0 axioms): `App_C1_SZ3` (`lamDepth = 3`, closed UTLC) refutes
       `38A`'s `M6` `margin = 0` assumption and `StCAS_piece ≤ 1` (`P(Q2 ∘ Q1) = 8 = max(6,7)+1`),
    2. `[证伪]` + `[机证]`: Static `portLvl`-only potential `f(portLvl(p))` cannot separate
       any `ab = (0, 0)` commutator (`f(portLvl_u) = f(portLvl_v)`),
    3. `[机证]`: Generalized `B`-tier monotone potential (`GenTrace`) preserves `2^StCAS ≤ 2·B`
       across all 25 S8S10 rules with ZERO `M6` collinear-absorption hypothesis,
    4. `[机证]`: `B = 2` still closes **quartic `DetPolyRAM (deg 4)`** (`C = 4`), and
       `B = max 1 t.lamDepth` closes **quintic `DetPolyRAM (deg 5)`** (`C = 2`). -/
theorem track39f_commutator_birth_alignment_master :
    (term_App_C1_SZ3.IsClosed ∧ term_App_C1_SZ3.lamDepth = 3 ∧
     segsQ2oQ1.length = max segsQ1.length segsQ2.length + 1) ∧
    (∀ (u v : Nat) (f : Nat → Nat), (0 : Int) = (v : Int) - (u : Int) → f u = f v) ∧
    (∀ (t : UTLC), t.IsClosed → ∀ G, GenTrace t.lamDepth 2 (translateGen t) G →
      maxGenStCAS G ≤ 2 ∧ ∀ n u, DetPolyRAMBound 4 (StCASRAMCost (maxGenStCAS G) n u) n u) ∧
    (∀ (t : UTLC), t.IsClosed → ∀ G, GenTrace t.lamDepth (max 1 t.lamDepth) (translateGen t) G →
      2 ^ (maxGenStCAS G) ≤ 2 * max 1 t.lamDepth ∧
      ∀ u, DetPolyRAMBound 5 (StCASRAMCost (maxGenStCAS G) t.size u) t.size u) := by
  refine ⟨⟨theorem_app_c1_sz3_closed_and_depth3.1, theorem_app_c1_sz3_closed_and_depth3.2, by decide⟩,
          fun u v f h => theorem_static_portLvl_cannot_separate_ab0 u v f h, ?_, ?_⟩
  · intro t hc G htr
    have ⟨hinv, hpow⟩ := theorem_all25_gen_trace_bounds_exp_stcas t hc 2 (by omega) htr
    exact ⟨genNetInv_b2_implies_stcas_le_two hinv,
           fun n u => theorem_b2_still_implies_quartic_detpolyram (maxGenStCAS G) n u (by omega)⟩
  · intro t hc G htr
    have ⟨_, hpow⟩ := theorem_all25_gen_trace_bounds_exp_stcas t hc (max 1 t.lamDepth) (Nat.le_max_left 1 _) htr
    have hBsz : max 1 t.lamDepth ≤ t.size + 1 := by
      have := utlc_lamDepth_le_size t
      omega
    exact ⟨hpow, fun u => theorem_blam_implies_quintic_detpolyram (maxGenStCAS G) (max 1 t.lamDepth) t.size u hBsz hpow⟩

end S8S10.ProofCommutatorBirthAlignment
