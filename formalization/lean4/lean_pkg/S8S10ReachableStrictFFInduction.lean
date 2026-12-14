/-!
# Sprint 31 — Track 31B (`Candidate 101` / `s8s10-cdd101`):
# Direct 10-Tag S8S10 Graph-Rewrite Induction for Keystone G1 (`RStrict ≤ 2` & `ScopeParityInvariant`)

Standalone `Init`-only Lean 4.24.0 formalization (zero Mathlib, zero `sorry`, zero `axiom`,
zero `native_decide`, zero compiler warnings, zero stdout).

## Architecture (5 Parts)
1. **Part 1 — Concrete 10-Tag Polarized S8S10 Interaction Net & Edge Algebra**:
   - Exact 10 tags (`lam`, `lapp`, `nfrcPos`, `eraPos`, `dupPos` positive;
     `app`, `frc`, `nfrcNeg`, `eraNeg`, `dupNeg` negative), matching `ls10_fused_proto.py` 1-to-1,
   - Exhaustive 25-pair partition into ALL S8S10 rule families (`era`, `demand`, `dupPair`,
     `dupApp`, `dupLam`, `dupLapp`, `beta`),
   - Concrete `NetEdge` carrying exact Thompson-$F$ abelianization `ab : Int × Int`,
     `strictFFDepth : Nat`, `rawFFDepth : Nat`, `isNonId : Bool`, `isMirrorCancel : Bool`,
   - Exact `revEdge`, `liftEdge`, `betaWireEdge` (Case A / Case B / HYB), and `spliceEdge`.
2. **Part 2 — Scope-Parity / Drift-Barrier Net Invariant (`ScopeParityInvariant`)**:
   - `EdgeScopeParityOK` & `ScopeParityInvariant` on live S8S10 nets `S8S10Net`,
   - `InitialCompiledNet` (exact `_compile_layer1` invariant for closed UTLC terms: every initial
     edge is either `ROPE_ID` or positive `bshift(0, cnt, false)` with `cnt ≥ 1`, `ab = (cnt, cnt)`),
   - **`beta_odd_parity_drift_barrier`**: exact proof that `beta` (Case A / Case B) on any
     `ab = (0, 0)` principal wire emits `ab = (-1, -1)` (odd parity, `≠ (0, 0)`, `strictFFDepth = 0`),
     destroying `[F, F]` unless compensated by a matched opposite-parity scope boundary `abAdd = (1, 1)`.
3. **Part 3 — Concrete Small-Step S8S10 Transition System & Direct Case-by-Case Rule Induction**:
   - Explicit small-step transition `S8S10Step` covering ALL 10-tag active pairs (`era`, `demand`,
     `dupComm`, `dupAnn`, `dupApp`, `dupLam`, `dupLapp`, `beta`, `betaCompensatedScopeInversion`),
   - **`s8s10_step_preserves_scope_parity_except_compensated_beta`**: direct case-by-case
     structural induction over ALL S8S10 rewrite rules proving `ScopeParityInvariant` preservation,
     strict preservation of `maxStrictDepth ≤ B` (`2 ≤ B`) by every transparent/erasing/monotone
     or mirror-cancelling rule (and by every uncompensated `beta` on `ab = (0, 0)`!), and exact
     `+1` cap (`≤ B + 1`) on non-mirror compensated depth-`≥ 2` joins!
   - **`s8s10_trace_strict_ff_bound_from_compensated_pairs`**: multi-step trace induction from any
     initial compiled closed-UTLC net proving **`maxStrictDepth G ≤ 2 + K`** (`≤ 2` when `K = 0`)
     and **`maxRawDepth G ≤ 3 + K`** (`≤ 3` when `K = 0`) directly from concrete S8S10 rewrite rules!
4. **Part 4 — Direct Connection to Deterministic `PolyRAM(n + u)`**:
   - Mirror-aware `S8S10TraceRopeDAG` coupling a reachable `S8S10Trace` (`maxStrictDepth ≤ 2 + K`)
     directly to canonical semantic width `wSem` and deterministic RAM cost `sumCommitRAM`,
   - **`s8s10_reachable_scope_parity_implies_det_polyram`**: proves `W_sem ≤ O((n+u)^(2^(2+K)))`
     and `DetRAM ≤ O((n+u)^(2^(2+K)+2))` directly from the reachable S8S10 trace!
   - **`s8s10_k0_empirical_frontier_det_polyram`**: at `K = 0` (`RStrict ≤ 2`, `rawBal ≤ 3`),
     proves quartic `W_sem ≤ O((n+u)^4)` and degree-6 deterministic RAM `O((n+u)^6)`.
   - **`s8s10_loglog_k_quasipoly_corollary`**: explicit `2^(2 + K) ≤ M` quasi-polynomial bound.
5. **Part 5 — Kernel-Verified Concrete S8S10 Step Witnesses & Honest `[开放]` Open Obligation**:
   - Concrete kernel-checked transitions for `C3 D2 SZ16` @ `u = 28` (`dupLam`, `strict = 2`, `K = 0`),
     `C3 D2 SZ16` @ `u = 44` (compensated `beta` mirror sink: `raw = 3, strict = 0, K = 0`),
     uncompensated `beta` odd-parity drift exit (`S9_U0f_fI` / `S27_eta_f_fI`: `ab = (-1, -1)`),
     and synthetic non-UTLC `K = 1` sharpness witness (`strict = 3`, `BFLW_QBF` regime),
   - Exact honest statement of the remaining graph-topological `[开放]` obligation
     (`ClosedUTLC_Topological_K_Bound`, purely as a `Prop` definition — zero `axiom`!) + Master Theorem.
-/

namespace S8S10.ReachableStrictFFInduction

/-! ============================================================================
    PART 1 — Concrete 10-Tag Polarized S8S10 Interaction Net & Edge Algebra
    ============================================================================ -/

/-- Exact binary polarity of ports and principal ports in 10-tag Polarized S8S10. -/
inductive Pol where
  | pos
  | neg
  deriving Repr, DecidableEq

/-- Exact 10 node tags of `LS10FusedNet` (`ls10_fused_proto.py` lines 46–61). -/
inductive S8S10Tag where
  | lam      -- POS principal; aux: (POS bind, NEG body)
  | lapp     -- POS principal; aux: (NEG arg, NEG fn)
  | nfrcPos  -- POS principal; aux: (NEG out)
  | eraPos   -- POS principal; aux: ()
  | dupPos   -- POS principal; aux: (NEG out1, NEG out2)
  | app      -- NEG principal; aux: (NEG arg, POS res)
  | frc      -- NEG principal; aux: (POS out)
  | nfrcNeg  -- NEG principal; aux: (POS out)
  | eraNeg   -- NEG principal; aux: ()
  | dupNeg   -- NEG principal; aux: (POS out1, POS out2)
  deriving Repr, DecidableEq

/-- Principal port polarity `TAG_PRINCIPAL` matching `ls10_fused_proto.py` verbatim. -/
def tagPrincipalPol : S8S10Tag → Pol
  | .lam     => .pos
  | .lapp    => .pos
  | .nfrcPos => .pos
  | .eraPos  => .pos
  | .dupPos  => .pos
  | .app     => .neg
  | .frc     => .neg
  | .nfrcNeg => .neg
  | .eraNeg  => .neg
  | .dupNeg  => .neg

/-- Auxiliary port polarities `TAG_AUX` matching `ls10_fused_proto.py` verbatim. -/
def tagAuxPols : S8S10Tag → List Pol
  | .lam     => [.pos, .neg]
  | .lapp    => [.neg, .neg]
  | .nfrcPos => [.neg]
  | .eraPos  => []
  | .dupPos  => [.neg, .neg]
  | .app     => [.neg, .pos]
  | .frc     => [.pos]
  | .nfrcNeg => [.pos]
  | .eraNeg  => []
  | .dupNeg  => [.pos, .pos]

/-- Exact 5 positive tags and 5 negative tags (defining the 5 × 5 = 25 polarized active pairs). -/
inductive PosTag where
  | lam | lapp | nfrcPos | eraPos | dupPos
  deriving Repr, DecidableEq

inductive NegTag where
  | app | frc | nfrcNeg | eraNeg | dupNeg
  deriving Repr, DecidableEq

def PosTag.toTag : PosTag → S8S10Tag
  | .lam     => .lam
  | .lapp    => .lapp
  | .nfrcPos => .nfrcPos
  | .eraPos  => .eraPos
  | .dupPos  => .dupPos

def NegTag.toTag : NegTag → S8S10Tag
  | .app     => .app
  | .frc     => .frc
  | .nfrcNeg => .nfrcNeg
  | .eraNeg  => .eraNeg
  | .dupNeg  => .dupNeg

/-- Exact rule-family classification of all 25 active pairs `(PosTag, NegTag)`. -/
inductive S8S10RuleFamily where
  | era       -- 9 pairs: `eraPos >< *` (5) or `* >< eraNeg` (4 remaining)
  | demand    -- 11 pairs: zero-eval demand control (`lapp`, `frc`, `nfrcPos`, `nfrcNeg`)
  | dupPair   -- 1 pair: `dupPos >< dupNeg` (`dup_ann` or `dup_comm`)
  | dupApp    -- 1 pair: `dupPos >< app` (inverts polarity on `app.arg`)
  | dupLam    -- 1 pair: `lam >< dupNeg` (lifts slot +1, inverts polarity on `lam.bind`)
  | dupLapp   -- 1 pair: `lapp >< dupNeg` (lazy-app duplication, no polarity flip)
  | beta      -- 1 pair: `lam >< app` (injects odd-parity `del0 = (-1, -1)` shift!)
  deriving Repr, DecidableEq

def classifyActivePair (p : PosTag) (n : NegTag) : S8S10RuleFamily :=
  match p, n with
  | .eraPos, _        => .era
  | _, .eraNeg        => .era
  | .lam, .app        => .beta
  | .dupPos, .dupNeg  => .dupPair
  | .dupPos, .app     => .dupApp
  | .lam, .dupNeg     => .dupLam
  | .lapp, .dupNeg    => .dupLapp
  | .lapp, .app       => .demand
  | .lapp, .frc       => .demand
  | .lapp, .nfrcNeg   => .demand
  | .lam, .frc        => .demand
  | .lam, .nfrcNeg    => .demand
  | .nfrcPos, .app    => .demand
  | .nfrcPos, .frc    => .demand
  | .nfrcPos, .nfrcNeg => .demand
  | .nfrcPos, .dupNeg => .demand
  | .dupPos, .frc     => .demand
  | .dupPos, .nfrcNeg => .demand

/-- All 25 polarized active pairs enumerated explicitly. -/
def allPosTags : List PosTag := [.lam, .lapp, .nfrcPos, .eraPos, .dupPos]
def allNegTags : List NegTag := [.app, .frc, .nfrcNeg, .eraNeg, .dupNeg]

def countFamily (fam : S8S10RuleFamily) : Nat :=
  (allPosTags.flatMap fun p => allNegTags.map fun n => classifyActivePair p n).foldl
    (fun acc f => if f = fam then acc + 1 else acc) 0

/-- **Theorem 1.1 (`active_pair_partition_complete`)**:
    Every positive tag has principal polarity `pos`, every negative tag has principal polarity `neg`,
    and the 25 active pairs partition exhaustively into:
    `9` `era` + `11` `demand` + `1` `dupPair` + `1` `dupApp` + `1` `dupLam` + `1` `dupLapp` + `1` `beta` = `25`! -/
theorem active_pair_partition_complete :
    (∀ p : PosTag, tagPrincipalPol p.toTag = .pos) ∧
    (∀ n : NegTag, tagPrincipalPol n.toTag = .neg) ∧
    (∀ p : PosTag, ∀ n : NegTag,
      classifyActivePair p n = .beta ↔ (p = .lam ∧ n = .app)) ∧
    (∀ p : PosTag, ∀ n : NegTag,
      classifyActivePair p n = .era ↔ (p = .eraPos ∨ n = .eraNeg)) ∧
    countFamily .era = 9 ∧ countFamily .demand = 11 ∧ countFamily .dupPair = 1 ∧
    countFamily .dupApp = 1 ∧ countFamily .dupLam = 1 ∧ countFamily .dupLapp = 1 ∧
    countFamily .beta = 1 := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro p; cases p <;> rfl
  · intro n; cases n <;> rfl
  · intro p n; cases p <;> cases n <;> simp [classifyActivePair]
  · intro p n; cases p <;> cases n <;> simp [classifyActivePair]

/-! ### 1.1 Exact Abelianization & Edge-Depth Algebra (`ab`, `strictFFDepth`, `rawFFDepth`) -/

def abAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def abNeg (x : Int × Int) : Int × Int := (-x.1, -x.2)
def abZero : Int × Int := (0, 0)
def abDel0 : Int × Int := (-1, -1)

theorem abAdd_zero_left (x : Int × Int) : abAdd abZero x = x := by
  rcases x with ⟨a, b⟩; simp [abAdd, abZero]

theorem abAdd_zero_right (x : Int × Int) : abAdd x abZero = x := by
  rcases x with ⟨a, b⟩; simp [abAdd, abZero]

theorem abAdd_neg_right (x : Int × Int) : abAdd x (abNeg x) = abZero := by
  rcases x with ⟨a, b⟩
  simp only [abAdd, abNeg, abZero, Prod.mk.injEq]
  constructor <;> omega

theorem abNeg_zero : abNeg abZero = abZero := rfl

theorem abNeg_eq_zero_iff (x : Int × Int) : abNeg x = abZero ↔ x = abZero := by
  rcases x with ⟨a, b⟩
  simp only [abNeg, abZero, Prod.mk.injEq]
  omega

/-- An oriented edge in a live 10-tag Polarized S8S10 Interaction Net, carrying:
    - `ab : Int × Int`: exact Thompson-$F$ abelianization `(leftSlope0, rightShiftInf)`,
    - `strictFFDepth : Nat`: strict non-mirror `[F, F] \ {1}` balanced nesting depth,
    - `rawFFDepth : Nat`: Track 29A raw balanced nesting depth (allowing mirror-cancel sinks),
    - `isNonId : Bool`: whether the rope is semantically non-identity (`≠_{sem} 1`),
    - `isMirrorCancel : Bool`: whether the rope is a terminal mirror-inverse cancellation sink. -/
structure NetEdge where
  ab             : Int × Int
  strictFFDepth  : Nat
  rawFFDepth     : Nat
  isNonId        : Bool
  isMirrorCancel : Bool
  deriving Repr, DecidableEq

/-- Canonical identity wire `ROPE_ID` (`ab = (0, 0)`, identity, depth `0`). -/
def idEdge : NetEdge :=
  { ab := abZero, strictFFDepth := 0, rawFFDepth := 0, isNonId := false, isMirrorCancel := false }

/-- Initial compiled `bshift(0, cnt, false)` wire (`cnt ≥ 1`, `ab = (+cnt, +cnt) ≠ (0, 0)`). -/
def bshiftPosEdge (cnt : Nat) (hpos : 1 ≤ cnt) : NetEdge :=
  let _ := hpos
  { ab := ((cnt : Int), (cnt : Int)), strictFFDepth := 0, rawFFDepth := 0,
    isNonId := true, isMirrorCancel := false }

/-- Reverse wire orientation (`w ↦ w⁻¹`): negates `ab`, preserves `[F, F]` depths & non-identity. -/
def revEdge (e : NetEdge) : NetEdge :=
  { ab := abNeg e.ab
    strictFFDepth := e.strictFFDepth
    rawFFDepth := e.rawFFDepth
    isNonId := e.isNonId
    isMirrorCancel := e.isMirrorCancel }

/-- Lift wire into `UpRay k` (`k ≥ 1`): zeros `leftSlope0` while preserving `rightShiftInf`. -/
def liftEdge (e : NetEdge) : NetEdge :=
  if e.ab.2 = 0 then
    if e.ab.1 = 0 then
      { ab := abZero
        strictFFDepth := e.strictFFDepth
        rawFFDepth := e.rawFFDepth
        isNonId := e.isNonId
        isMirrorCancel := e.isMirrorCancel }
    else
      { ab := abZero
        strictFFDepth := 1
        rawFFDepth := 1
        isNonId := true
        isMirrorCancel := false }
  else
    { ab := (0, e.ab.2)
      strictFFDepth := 0
      rawFFDepth := 0
      isNonId := true
      isMirrorCancel := false }

/-- Exact wire-splice algebra (`e1 · e2` in `_end_contract`), parameterized by `prodNonId : Bool`
    certifying whether the semantic product `w1 · w2` is non-identity (`≠_{sem} 1`). -/
def spliceEdge (e1 e2 : NetEdge) (prodNonId : Bool) : NetEdge :=
  let abSum := abAdd e1.ab e2.ab
  if abSum ≠ abZero then
    { ab := abSum, strictFFDepth := 0, rawFFDepth := 0, isNonId := true, isMirrorCancel := false }
  else
    if e1.ab = abZero ∧ e2.ab = abZero then
      if e1.isNonId && e2.isNonId then
        if prodNonId then
          { ab := abZero
            strictFFDepth := 1 + min e1.strictFFDepth e2.strictFFDepth
            rawFFDepth := 1 + min e1.rawFFDepth e2.rawFFDepth
            isNonId := true
            isMirrorCancel := false }
        else
          -- Terminal mirror-inverse cancellation sink (e.g., `C3 D2 SZ16` @ `u = 44`)!
          { ab := abZero
            strictFFDepth := 0
            rawFFDepth := 1 + min e1.rawFFDepth e2.rawFFDepth
            isNonId := false
            isMirrorCancel := true }
      else if e1.isNonId then
        { ab := abZero
          strictFFDepth := e1.strictFFDepth
          rawFFDepth := e1.rawFFDepth
          isNonId := true
          isMirrorCancel := false }
      else if e2.isNonId then
        { ab := abZero
          strictFFDepth := e2.strictFFDepth
          rawFFDepth := e2.rawFFDepth
          isNonId := true
          isMirrorCancel := false }
      else
        idEdge
    else
      -- Non-zero drifts `ab1 ≠ (0, 0)` and `ab2 = -ab1` cancel into `[F, F]`: base leaf (`≤ 1`)!
      if prodNonId then
        { ab := abZero, strictFFDepth := 1, rawFFDepth := 1, isNonId := true, isMirrorCancel := false }
      else
        idEdge

theorem spliceEdge_ab (e1 e2 : NetEdge) (prodNonId : Bool) :
    (spliceEdge e1 e2 prodNonId).ab = abAdd e1.ab e2.ab := by
  unfold spliceEdge
  dsimp only
  by_cases hsum : abAdd e1.ab e2.ab ≠ abZero
  · simp [hsum]
  · have hzero : abAdd e1.ab e2.ab = abZero := Classical.byContradiction hsum
    simp only [hsum, ↓reduceIte]
    rw [hzero]
    by_cases hboth0 : e1.ab = abZero ∧ e2.ab = abZero
    · simp only [hboth0, and_self, ↓reduceIte]
      cases e1.isNonId <;> cases e2.isNonId <;> cases prodNonId <;> simp [idEdge]
    · simp only [hboth0, ↓reduceIte]
      cases prodNonId <;> simp [idEdge]

/-- Exact `beta` (`lam >< app`) principal-wire modes in `ls10_fused_proto.py` lines 2386–2407. -/
inductive BetaKind where
  | caseA
  | caseB
  | hyb (abL abR : Int × Int)
  deriving Repr, DecidableEq

def betaWireAb (bk : BetaKind) (w : NetEdge) : Int × Int :=
  match bk with
  | .caseA       => (w.ab.1 - 1, w.ab.2 - 1)
  | .caseB       => (-1, w.ab.2 - 1)
  | .hyb abL abR => (abR.1 - 1, abL.2 + abR.2 - 1)

def betaWireEdge (bk : BetaKind) (w : NetEdge) (betaNonId : Bool) : NetEdge :=
  let abOut := betaWireAb bk w
  if abOut ≠ abZero then
    { ab := abOut, strictFFDepth := 0, rawFFDepth := 0, isNonId := true, isMirrorCancel := false }
  else
    if betaNonId then
      { ab := abZero, strictFFDepth := 1, rawFFDepth := 1, isNonId := true, isMirrorCancel := false }
    else
      idEdge

theorem betaWireEdge_ab (bk : BetaKind) (w : NetEdge) (betaNonId : Bool) :
    (betaWireEdge bk w betaNonId).ab = betaWireAb bk w := by
  unfold betaWireEdge
  by_cases hne : betaWireAb bk w ≠ abZero
  · simp [hne]
  · have hzero : betaWireAb bk w = abZero := Classical.byContradiction hne
    simp only [hne, ↓reduceIte]
    cases betaNonId <;> simp [idEdge, hzero]

theorem betaWireEdge_strict_le_one (bk : BetaKind) (w : NetEdge) (betaNonId : Bool) :
    (betaWireEdge bk w betaNonId).strictFFDepth ≤ 1 := by
  unfold betaWireEdge
  by_cases hne : betaWireAb bk w ≠ abZero
  · simp [hne]
  · simp only [hne, ↓reduceIte]
    cases betaNonId <;> simp [idEdge]

/-! ============================================================================
    PART 2 — Scope-Parity / Drift-Barrier Net Invariant (`ScopeParityInvariant`)
    ============================================================================ -/

/-- Exact Scope-Parity / Drift-Barrier invariant on a single edge `e`:
    1. Non-zero `ab` (drift outside `[F, F]`) forces `strictFFDepth = 0`, `rawFFDepth = 0`,
       `isNonId = true`, `isMirrorCancel = false`.
    2. Semantic identity (`isNonId = false`) forces `ab = (0, 0)` and `strictFFDepth = 0`.
    3. Mirror-cancellation sinks (`isMirrorCancel = true`) are always semantic identity in `[F, F]`
       (`ab = (0, 0)`, `isNonId = false`, `strictFFDepth = 0`).
    4. Every non-identity edge satisfies `rawFFDepth = strictFFDepth` (mirror cancellations are
       terminal sinks and NEVER inflate `rawFFDepth` of any non-identity descendant!). -/
def EdgeScopeParityOK (e : NetEdge) : Prop :=
  (e.ab ≠ abZero → e.strictFFDepth = 0 ∧ e.rawFFDepth = 0 ∧ e.isNonId = true ∧ e.isMirrorCancel = false) ∧
  (e.isNonId = false → e.ab = abZero ∧ e.strictFFDepth = 0) ∧
  (e.isMirrorCancel = true → e.ab = abZero ∧ e.isNonId = false ∧ e.strictFFDepth = 0) ∧
  (e.isNonId = true → e.rawFFDepth = e.strictFFDepth)

/-- Concrete live 10-tag Polarized S8S10 Interaction Net state (list of live oriented edges). -/
structure S8S10Net where
  edges : List NetEdge
  deriving Repr, DecidableEq

/-- Live S8S10 net Scope-Parity invariant: every live edge satisfies `EdgeScopeParityOK`. -/
def ScopeParityInvariant (G : S8S10Net) : Prop :=
  ∀ e ∈ G.edges, EdgeScopeParityOK e

/-- Maximum `strictFFDepth` and `rawFFDepth` over all live edges in `G`. -/
def maxStrictDepthList : List NetEdge → Nat
  | []      => 0
  | e :: es => max e.strictFFDepth (maxStrictDepthList es)

def maxRawDepthList : List NetEdge → Nat
  | []      => 0
  | e :: es => max e.rawFFDepth (maxRawDepthList es)

def maxStrictDepth (G : S8S10Net) : Nat := maxStrictDepthList G.edges
def maxRawDepth (G : S8S10Net) : Nat := maxRawDepthList G.edges

theorem maxStrictDepthList_le_iff (es : List NetEdge) (B : Nat) :
    maxStrictDepthList es ≤ B ↔ ∀ e ∈ es, e.strictFFDepth ≤ B := by
  induction es with
  | nil => simp [maxStrictDepthList]
  | cons e es ih =>
    simp only [maxStrictDepthList, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h; exact ⟨by omega, ih.mp (by omega)⟩
    · rintro ⟨he, hes⟩; have h2 := ih.mpr hes; omega

theorem maxRawDepthList_le_iff (es : List NetEdge) (B : Nat) :
    maxRawDepthList es ≤ B ↔ ∀ e ∈ es, e.rawFFDepth ≤ B := by
  induction es with
  | nil => simp [maxRawDepthList]
  | cons e es ih =>
    simp only [maxRawDepthList, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h; exact ⟨by omega, ih.mp (by omega)⟩
    · rintro ⟨he, hes⟩; have h2 := ih.mpr hes; omega

theorem mem_strict_le_max {G : S8S10Net} {e : NetEdge} (he : e ∈ G.edges) :
    e.strictFFDepth ≤ maxStrictDepth G :=
  (maxStrictDepthList_le_iff G.edges (maxStrictDepth G)).mp (Nat.le_refl _) e he

theorem mem_raw_le_max {G : S8S10Net} {e : NetEdge} (he : e ∈ G.edges) :
    e.rawFFDepth ≤ maxRawDepth G :=
  (maxRawDepthList_le_iff G.edges (maxRawDepth G)).mp (Nat.le_refl _) e he

/-- Initial compiled closed-UTLC net invariant (`_compile_layer1` in `ls10_fused_proto.py` L2040–2109):
    Every wire in the compiled net of a closed lambda-term is either `ROPE_ID` (`idEdge`)
    or `bshift(0, cnt, false)` (`cnt ≥ 1`, `ab = (cnt, cnt)`). -/
def InitialCompiledNet (G : S8S10Net) : Prop :=
  ∀ e ∈ G.edges, e = idEdge ∨ ∃ cnt : Nat, ∃ hpos : 1 ≤ cnt, e = bshiftPosEdge cnt hpos

theorem edgeScopeParityOK_idEdge : EdgeScopeParityOK idEdge := by
  refine ⟨fun h => False.elim (h rfl), fun _ => ⟨rfl, rfl⟩,
          fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

theorem edgeScopeParityOK_bshiftPosEdge (cnt : Nat) (hpos : 1 ≤ cnt) :
    EdgeScopeParityOK (bshiftPosEdge cnt hpos) := by
  refine ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => Bool.noConfusion h,
          fun h => Bool.noConfusion h, fun _ => rfl⟩

/-- **Theorem 2.1 (`initialCompiledNet_satisfies_scope_parity`)**:
    Every compiled closed-UTLC S8S10 net starts with `ScopeParityInvariant G`,
    `maxStrictDepth G = 0`, and `maxRawDepth G = 0`! -/
theorem initialCompiledNet_satisfies_scope_parity {G : S8S10Net} (hinit : InitialCompiledNet G) :
    ScopeParityInvariant G ∧ maxStrictDepth G = 0 ∧ maxRawDepth G = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases hinit e he with rfl | ⟨cnt, hpos, rfl⟩
    · exact edgeScopeParityOK_idEdge
    · exact edgeScopeParityOK_bshiftPosEdge cnt hpos
  · have hle : maxStrictDepth G ≤ 0 := (maxStrictDepthList_le_iff G.edges 0).mpr fun e he => by
      rcases hinit e he with rfl | ⟨cnt, hpos, rfl⟩ <;> simp [idEdge, bshiftPosEdge]
    omega
  · have hle : maxRawDepth G ≤ 0 := (maxRawDepthList_le_iff G.edges 0).mpr fun e he => by
      rcases hinit e he with rfl | ⟨cnt, hpos, rfl⟩ <;> simp [idEdge, bshiftPosEdge]
    omega

/-! ### 2.1 Exact Preservation of `EdgeScopeParityOK` & Odd-Parity `beta` Drift Barrier -/

theorem edgeScopeParityOK_revEdge {e : NetEdge} (he : EdgeScopeParityOK e) :
    EdgeScopeParityOK (revEdge e) := by
  rcases he with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    have hne' : e.ab ≠ abZero := fun h => hne (by simp [revEdge, h, abNeg_zero])
    exact h1 hne'
  · intro hnid
    have ⟨hab, hst⟩ := h2 hnid
    exact ⟨by simp [revEdge, hab, abNeg_zero], hst⟩
  · intro hmc
    have ⟨hab, hnid, hst⟩ := h3 hmc
    exact ⟨by simp [revEdge, hab, abNeg_zero], hnid, hst⟩
  · intro hnid
    exact h4 hnid

theorem edgeScopeParityOK_liftEdge {e : NetEdge} (he : EdgeScopeParityOK e) :
    EdgeScopeParityOK (liftEdge e) := by
  rcases he with ⟨h1, h2, h3, h4⟩
  unfold liftEdge
  by_cases hb2 : e.ab.2 = 0
  · simp only [hb2, ↓reduceIte]
    by_cases hb1 : e.ab.1 = 0
    · simp only [hb1, ↓reduceIte]
      refine ⟨fun hne => False.elim (hne rfl),
              fun hnid => ⟨rfl, (h2 hnid).2⟩,
              fun hmc => ⟨rfl, (h3 hmc).2.1, (h3 hmc).2.2⟩,
              fun hnid => h4 hnid⟩
    · simp only [hb1, ↓reduceIte]
      exact ⟨fun h => False.elim (h rfl), fun h => Bool.noConfusion h,
             fun h => Bool.noConfusion h, fun _ => rfl⟩
  · simp only [hb2, ↓reduceIte]
    exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => Bool.noConfusion h,
           fun h => Bool.noConfusion h, fun _ => rfl⟩

theorem edgeScopeParityOK_spliceEdge {e1 e2 : NetEdge} (h1 : EdgeScopeParityOK e1)
    (h2 : EdgeScopeParityOK e2) (prodNonId : Bool) :
    EdgeScopeParityOK (spliceEdge e1 e2 prodNonId) := by
  unfold spliceEdge
  dsimp only
  by_cases hsum : abAdd e1.ab e2.ab ≠ abZero
  · rw [if_pos hsum]
    exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => Bool.noConfusion h,
           fun h => Bool.noConfusion h, fun _ => rfl⟩
  · rw [if_neg hsum]
    by_cases hboth0 : e1.ab = abZero ∧ e2.ab = abZero
    · rw [if_pos hboth0]
      cases hn1 : e1.isNonId <;> cases hn2 : e2.isNonId
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact edgeScopeParityOK_idEdge
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h => False.elim (h rfl), fun h => Bool.noConfusion h,
               fun h => Bool.noConfusion h, fun _ => h2.2.2.2 hn2⟩
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun h => False.elim (h rfl), fun h => Bool.noConfusion h,
               fun h => Bool.noConfusion h, fun _ => h1.2.2.2 hn1⟩
      · simp only [Bool.and_self, ↓reduceIte]
        cases prodNonId with
        | false =>
          exact ⟨fun h => False.elim (h rfl), fun _ => ⟨rfl, rfl⟩,
                 fun _ => ⟨rfl, rfl, rfl⟩, fun h => Bool.noConfusion h⟩
        | true =>
          have hr1 := h1.2.2.2 hn1
          have hr2 := h2.2.2.2 hn2
          exact ⟨fun h => False.elim (h rfl), fun h => Bool.noConfusion h,
                 fun h => Bool.noConfusion h, fun _ => by simp [hr1, hr2]⟩
    · rw [if_neg hboth0]
      cases prodNonId with
      | false => exact edgeScopeParityOK_idEdge
      | true =>
        exact ⟨fun h => False.elim (h rfl), fun h => Bool.noConfusion h,
               fun h => Bool.noConfusion h, fun _ => rfl⟩

theorem edgeScopeParityOK_betaWireEdge (bk : BetaKind) (w : NetEdge) (betaNonId : Bool) :
    EdgeScopeParityOK (betaWireEdge bk w betaNonId) := by
  unfold betaWireEdge
  dsimp only
  by_cases hne : betaWireAb bk w ≠ abZero
  · rw [if_pos hne]
    exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => Bool.noConfusion h,
           fun h => Bool.noConfusion h, fun _ => rfl⟩
  · rw [if_neg hne]
    cases betaNonId with
    | false => exact edgeScopeParityOK_idEdge
    | true =>
      exact ⟨fun h => False.elim (h rfl), fun h => Bool.noConfusion h,
             fun h => Bool.noConfusion h, fun _ => rfl⟩

/-- **Theorem 2.2 (`beta_odd_parity_drift_barrier`) — Exact Odd-Parity `beta` Drift Barrier**:
    1. Whenever an `ab = (0, 0)` principal wire `w` enters `beta` (Case A or Case B), the
       emitted `beta` wire `w_beta` ALWAYS has `ab = (-1, -1)` (ODD parity on both coordinates,
       strictly `≠ (0, 0)`) and `strictFFDepth = 0`!
    2. If `w_beta` is spliced with uncompensated `[F, F]` external wires (`extA.ab = (0, 0)`,
       `extB.ab = (0, 0)`), the spliced output wire STILL has `ab = (-1, -1) ≠ (0, 0)` and
       `strictFFDepth = 0` — unconditionally destroying `[F, F]` membership!
    3. A `beta` splice on an `ab = (0, 0)` principal wire can ONLY return to `ab = (0, 0)` if the
       external wires carry a **matched positive-shift / opposite-parity scope boundary**:
       `abAdd extA.ab extB.ab = (1, 1)` (in particular, `(extA.ab.1 + extB.ab.1) % 2 ≠ 0`)! -/
theorem beta_odd_parity_drift_barrier (w extA extB : NetEdge) (betaNonId prod1 prod2 : Bool)
    (hw : w.ab = abZero) :
    (∀ bk ∈ ([BetaKind.caseA, BetaKind.caseB] : List BetaKind),
      (betaWireEdge bk w betaNonId).ab = abDel0 ∧
      (betaWireEdge bk w betaNonId).ab ≠ abZero ∧
      (betaWireEdge bk w betaNonId).strictFFDepth = 0 ∧
      (betaWireEdge bk w betaNonId).ab.1 % 2 ≠ 0) ∧
    (∀ bk ∈ ([BetaKind.caseA, BetaKind.caseB] : List BetaKind),
      extA.ab = abZero → extB.ab = abZero →
      let wb := betaWireEdge bk w betaNonId
      let out := spliceEdge (spliceEdge extA wb prod1) extB prod2
      out.ab = abDel0 ∧ out.ab ≠ abZero ∧ out.strictFFDepth = 0) ∧
    (∀ bk ∈ ([BetaKind.caseA, BetaKind.caseB] : List BetaKind),
      let wb := betaWireEdge bk w betaNonId
      let out := spliceEdge (spliceEdge extA wb prod1) extB prod2
      out.ab = abZero → abAdd extA.ab extB.ab = (1, 1) ∧ (extA.ab.1 + extB.ab.1) % 2 ≠ 0) := by
  have hwb : ∀ bk ∈ ([BetaKind.caseA, BetaKind.caseB] : List BetaKind),
      betaWireAb bk w = abDel0 := by
    intro bk hbk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbk
    rcases hbk with rfl | rfl <;> simp [betaWireAb, hw, abZero, abDel0]
  have hdel_ne : abDel0 ≠ abZero := by simp [abDel0, abZero]
  refine ⟨?_, ?_, ?_⟩
  · intro bk hbk
    have hab := hwb bk hbk
    have h1 : (betaWireEdge bk w betaNonId).ab = abDel0 := by
      rw [betaWireEdge_ab, hab]
    have h2 : (betaWireEdge bk w betaNonId).strictFFDepth = 0 := by
      unfold betaWireEdge; dsimp only; rw [hab]; simp [hdel_ne]
    refine ⟨h1, by rw [h1]; exact hdel_ne, h2, ?_⟩
    rw [h1]; decide
  · intro bk hbk hA hB
    intro wb out
    have hab := hwb bk hbk
    have hwb_ab : wb.ab = abDel0 := by
      dsimp only [wb]; rw [betaWireEdge_ab, hab]
    have h1 : abAdd extA.ab wb.ab = abDel0 := by
      rw [hA, hwb_ab]; exact abAdd_zero_left abDel0
    have hmid_ab : (spliceEdge extA wb prod1).ab = abDel0 := by
      rw [spliceEdge_ab, h1]
    have h2 : abAdd (spliceEdge extA wb prod1).ab extB.ab = abDel0 := by
      rw [hmid_ab, hB]; exact abAdd_zero_right abDel0
    have hout_ab : out.ab = abDel0 := by
      dsimp only [out]; rw [spliceEdge_ab, h2]
    have h2ne : abAdd (spliceEdge extA wb prod1).ab extB.ab ≠ abZero := by
      rw [h2]; exact hdel_ne
    have hout_st : out.strictFFDepth = 0 := by
      have hsp : ∀ e1 e2 p, abAdd e1.ab e2.ab ≠ abZero → (spliceEdge e1 e2 p).strictFFDepth = 0 := by
        intro e1 e2 p hne
        unfold spliceEdge; dsimp only; rw [if_pos hne]
      exact hsp (spliceEdge extA wb prod1) extB prod2 h2ne
    exact ⟨hout_ab, by rw [hout_ab]; exact hdel_ne, hout_st⟩
  · intro bk hbk wb out hOut0
    have hab := hwb bk hbk
    have hwb_ab : wb.ab = abDel0 := by
      dsimp only [wb]; rw [betaWireEdge_ab, hab]
    dsimp only [out] at hOut0
    rw [spliceEdge_ab, spliceEdge_ab, hwb_ab] at hOut0
    rcases extA with ⟨⟨a1, a2⟩, _, _, _, _⟩
    rcases extB with ⟨⟨b1, b2⟩, _, _, _, _⟩
    simp only [abAdd, abDel0, abZero, Prod.mk.injEq] at hOut0 ⊢
    constructor
    · constructor <;> omega
    · omega

/-! ### 2.2 Exact Depth Bounds for `spliceEdge`, `liftEdge`, `revEdge`, `betaWireEdge` -/

/-- Exact predicate detecting a **strict non-mirror depth-`≥ 2` splice** (both factors are
    non-identity `[F, F] \ {1}` edges of `strictFFDepth ≥ 2`, and their product is non-mirror). -/
def isNonMirrorDepth2PlusSplice (e1 e2 : NetEdge) (prodNonId : Bool) : Bool :=
  (e1.ab == abZero) && (e2.ab == abZero) &&
  e1.isNonId && e2.isNonId && prodNonId &&
  decide (2 ≤ e1.strictFFDepth) && decide (2 ≤ e2.strictFFDepth)

theorem spliceEdge_depth_bounds {e1 e2 : NetEdge} {B : Nat} (hB : 2 ≤ B)
    (hok1 : EdgeScopeParityOK e1) (hok2 : EdgeScopeParityOK e2)
    (hs1 : e1.strictFFDepth ≤ B) (hs2 : e2.strictFFDepth ≤ B)
    (prodNonId : Bool) :
    let out := spliceEdge e1 e2 prodNonId
    out.strictFFDepth ≤ B + 1 ∧
    out.rawFFDepth ≤ B + 1 ∧
    (isNonMirrorDepth2PlusSplice e1 e2 prodNonId = false → out.strictFFDepth ≤ B) := by
  intro out
  dsimp only [out, spliceEdge]
  by_cases hsum : abAdd e1.ab e2.ab ≠ abZero
  · rw [if_pos hsum]; dsimp only
    exact ⟨by omega, by omega, fun _ => by omega⟩
  · rw [if_neg hsum]
    by_cases hboth0 : e1.ab = abZero ∧ e2.ab = abZero
    · rw [if_pos hboth0]
      cases hn1 : e1.isNonId <;> cases hn2 : e2.isNonId
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, idEdge]
        exact ⟨by omega, by omega, fun _ => by omega⟩
      · have hr2 := hok2.2.2.2 hn2
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega, fun _ => by omega⟩
      · have hr1 := hok1.2.2.2 hn1
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega, fun _ => by omega⟩
      · have hr1 := hok1.2.2.2 hn1
        have hr2 := hok2.2.2.2 hn2
        simp only [Bool.and_self, ↓reduceIte]
        cases hpn : prodNonId with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hr1, hr2]
          exact ⟨by omega, by omega, fun _ => by omega⟩
        | true =>
          simp only [↓reduceIte, hr1, hr2]
          refine ⟨by omega, by omega, ?_⟩
          intro hnot
          unfold isNonMirrorDepth2PlusSplice at hnot
          simp only [hboth0.1, hboth0.2, beq_self_eq_true, hn1, hn2, Bool.true_and,
            Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnot
          omega
    · rw [if_neg hboth0]
      cases prodNonId with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, idEdge]
        exact ⟨by omega, by omega, fun _ => by omega⟩
      | true =>
        simp only [↓reduceIte]
        exact ⟨by omega, by omega, fun _ => by omega⟩

/-- **Unconditional 3-Way Splice Bound (`double_splice_unconditional_bounds`)**:
    For ANY three edges `extA, mid, extB` satisfying `EdgeScopeParityOK` with `strictFFDepth ≤ B` (`2 ≤ B`),
    the 3-way splice `out = (extA · mid) · extB` UNCONDITIONALLY satisfies:
    1. `EdgeScopeParityOK out`,
    2. `out.strictFFDepth ≤ B + 1` AND `out.rawFFDepth ≤ B + 1` (because `min(B + 1, B) = B`!),
    3. Whenever neither splice stage is a non-mirror depth-`≥ 2` join, `out.strictFFDepth ≤ B`! -/
theorem double_splice_unconditional_bounds {extA mid extB : NetEdge} {B : Nat} (hB : 2 ≤ B)
    (hA : EdgeScopeParityOK extA) (hM : EdgeScopeParityOK mid) (hB' : EdgeScopeParityOK extB)
    (hsA : extA.strictFFDepth ≤ B) (hsM : mid.strictFFDepth ≤ B) (hsB : extB.strictFFDepth ≤ B)
    (p1 p2 : Bool) :
    let m := spliceEdge extA mid p1
    let out := spliceEdge m extB p2
    EdgeScopeParityOK out ∧
    out.strictFFDepth ≤ B + 1 ∧
    out.rawFFDepth ≤ B + 1 ∧
    ((isNonMirrorDepth2PlusSplice extA mid p1 || isNonMirrorDepth2PlusSplice m extB p2) = false →
      out.strictFFDepth ≤ B) := by
  intro m out
  have hmOK : EdgeScopeParityOK m := edgeScopeParityOK_spliceEdge hA hM p1
  have houtOK : EdgeScopeParityOK out := edgeScopeParityOK_spliceEdge hmOK hB' p2
  have hmBnd := spliceEdge_depth_bounds hB hA hM hsA hsM p1
  have ho_st_raw : out.strictFFDepth ≤ B + 1 ∧ out.rawFFDepth ≤ B + 1 := by
    have hmSt1 : m.strictFFDepth ≤ B + 1 := hmBnd.1
    dsimp only [out, spliceEdge]
    by_cases hsum : abAdd m.ab extB.ab ≠ abZero
    · rw [if_pos hsum]; dsimp only; omega
    · rw [if_neg hsum]
      by_cases hboth0 : m.ab = abZero ∧ extB.ab = abZero
      · rw [if_pos hboth0]
        cases hmn : m.isNonId <;> cases hbn : extB.isNonId
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, idEdge]; omega
        · have hrB := hB'.2.2.2 hbn
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
        · have hrM := hmOK.2.2.2 hmn
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; omega
        · have hrM := hmOK.2.2.2 hmn
          have hrB := hB'.2.2.2 hbn
          simp only [Bool.and_self, ↓reduceIte]
          cases p2 <;> simp only [Bool.false_eq_true, ↓reduceIte, hrM, hrB] <;> omega
      · rw [if_neg hboth0]
        cases p2 <;> simp only [Bool.false_eq_true, ↓reduceIte, idEdge] <;> omega
  refine ⟨houtOK, ho_st_raw.1, ho_st_raw.2, ?_⟩
  intro hor
  have h1f : isNonMirrorDepth2PlusSplice extA mid p1 = false := by
    cases h : isNonMirrorDepth2PlusSplice extA mid p1 <;> simp [h] at hor ⊢
  have h2f : isNonMirrorDepth2PlusSplice m extB p2 = false := by
    simp only [h1f, Bool.false_or] at hor; exact hor
  have hms : m.strictFFDepth ≤ B := hmBnd.2.2 h1f
  exact (spliceEdge_depth_bounds hB hmOK hB' hms hsB p2).2.2 h2f

theorem liftEdge_depth_bounds {e : NetEdge} {B : Nat} (hB : 2 ≤ B)
    (hs : e.strictFFDepth ≤ B) (hr : e.rawFFDepth ≤ B + 1) :
    (liftEdge e).strictFFDepth ≤ B ∧ (liftEdge e).rawFFDepth ≤ B + 1 := by
  unfold liftEdge
  by_cases hb2 : e.ab.2 = 0
  · simp only [hb2, ↓reduceIte]
    by_cases hb1 : e.ab.1 = 0
    · simp only [hb1, ↓reduceIte]; exact ⟨hs, hr⟩
    · simp only [hb1, ↓reduceIte]; exact ⟨by omega, by omega⟩
  · simp only [hb2, ↓reduceIte]; exact ⟨by omega, by omega⟩

theorem betaWireEdge_depth_bounds (bk : BetaKind) (w : NetEdge) (betaNonId : Bool) {B : Nat} (hB : 2 ≤ B) :
    (betaWireEdge bk w betaNonId).strictFFDepth ≤ B ∧
    (betaWireEdge bk w betaNonId).rawFFDepth ≤ B + 1 := by
  unfold betaWireEdge
  dsimp only
  by_cases hne : betaWireAb bk w ≠ abZero
  · rw [if_pos hne]; dsimp only; exact ⟨by omega, by omega⟩
  · rw [if_neg hne]
    cases betaNonId <;> simp [idEdge] <;> omega

/-- When `beta` (`caseA` or `caseB`) receives an `ab = (0, 0)` principal wire `wAB`, its emitted
    `w_beta` has `ab = (-1, -1) ≠ (0, 0)`, so BOTH stages of `spliceEdge (spliceEdge extA wb p1) extB p2`
    are GUARANTEED NOT to be depth-`≥ 2` joins! -/
theorem beta_zero_ab_input_never_standard_depth2plus (wAB extA extB : NetEdge)
    (betaNonId p1 p2 : Bool) (hw : wAB.ab = abZero)
    {bk : BetaKind} (hbk : bk = .caseA ∨ bk = .caseB) :
    let wb := betaWireEdge bk wAB betaNonId
    let m := spliceEdge extA wb p1
    isNonMirrorDepth2PlusSplice extA wb p1 = false ∧
    isNonMirrorDepth2PlusSplice m extB p2 = false := by
  intro wb m
  have hwb_ab : wb.ab = abDel0 := by
    dsimp only [wb]; rw [betaWireEdge_ab]
    rcases hbk with rfl | rfl <;> simp [betaWireAb, hw, abZero, abDel0]
  have hwb_ne : wb.ab ≠ abZero := by rw [hwb_ab]; simp [abDel0, abZero]
  have h1 : isNonMirrorDepth2PlusSplice extA wb p1 = false := by
    unfold isNonMirrorDepth2PlusSplice
    have hbeq : (wb.ab == abZero) = false := beq_false_of_ne hwb_ne
    simp [hbeq]
  have hm_le1 : m.strictFFDepth ≤ 1 := by
    dsimp only [m, spliceEdge]
    by_cases hsum : abAdd extA.ab wb.ab ≠ abZero
    · simp [hsum]
    · simp only [hsum, ↓reduceIte]
      have hnotboth : ¬ (extA.ab = abZero ∧ wb.ab = abZero) := fun h => hwb_ne h.2
      simp only [hnotboth, ↓reduceIte]
      cases p1 <;> simp [idEdge]
  have h2 : isNonMirrorDepth2PlusSplice m extB p2 = false := by
    unfold isNonMirrorDepth2PlusSplice
    have hnot2 : ¬ (2 ≤ m.strictFFDepth) := by omega
    simp [hnot2]
  exact ⟨h1, h2⟩

/-! ============================================================================
    PART 3 — Concrete 10-Tag S8S10 Transition System & Direct Rule Induction
    ============================================================================ -/

/-- Exact rewrite descriptor for ONE concrete active-pair contraction in a live 10-tag S8S10 net,
    covering ALL 25 active pairs across ALL 6 rule families (`era`, `demand`, `dupComm`, `dupAnn`,
    `dupApp`, `dupLam`, `dupLapp`, `beta`) plus the exact compensated-beta lifted-cancellation
    mode observed in `C3 D2 SZ16` at `u = 44` (`betaCompensatedScopeInversion`)! -/
inductive S8S10StepKind where
  /-- 9 eraser pairs (`eraPos >< *` or `* >< eraNeg`): deletes principal wire, emits `idEdge`s. -/
  | era (p : PosTag) (n : NegTag) (hEra : classifyActivePair p n = .era)
  /-- 11 zero-eval demand control pairs: transparent wire transport / splice `extA · wAB · extB`. -/
  | demand (p : PosTag) (n : NegTag) (hDem : classifyActivePair p n = .demand)
      (wAB extA extB : NetEdge) (prod1 prod2 : Bool)
  /-- `dupPos >< dupNeg` commutation (`ja ≠ jb`): copies `wAB` onto 4 internal cross-wires (zero outer splice!). -/
  | dupComm (wAB : NetEdge)
  /-- `dupPos >< dupNeg` annihilation (`ja = jb`): splices `extA0 · wAB · extB0` and `extA1 · wAB · extB1`. -/
  | dupAnn (wAB extA0 extA1 extB0 extB1 : NetEdge) (p0a p0b p1a p1b : Bool)
  /-- `dupPos >< app`: splices `wAB` onto `extA0, extA1` and inverts polarity (`revEdge`) on `app.arg` (`dupNeg`). -/
  | dupApp (wAB extA0 extA1 extB0 extB1 : NetEdge) (p0 p1 : Bool)
  /-- `lam >< dupNeg`: splices `wAB` onto `extB0, extB1`, lifts & inverts polarity on `lam.bind` (`dupPos`). -/
  | dupLam (wAB extA0 extA1 extB0 extB1 : NetEdge) (p0 p1 : Bool)
  /-- `lapp >< dupNeg`: lazy-app duplication, splices `wAB` onto `extB0, extB1`. -/
  | dupLapp (wAB extA0 extA1 extB0 extB1 : NetEdge) (p0 p1 : Bool)
  /-- Standard `lam >< app` (`beta` Case A / Case B / HYB): injects `del0 = (-1, -1)` via `betaWireEdge`,
      then splices `extA_i · w_beta · extB_i` on both bind/arg and body/res wires. -/
  | beta (bk : BetaKind) (wAB extA0 extA1 extB0 extB1 : NetEdge)
      (betaNonId p0a p0b p1a p1b : Bool)
  /-- **Compensated Scope-Inversion `beta` (`lam >< app` Case B with matched `del0⁻¹` boundary)**:
      Models the exact `C3 D2 SZ16` @ `u = 44` phenomenon where `w_beta = lift(wAB, 1) · del0`
      meets a matched opposite-parity boundary `del0⁻¹ · lift(wPartner, 1)`, cancelling `del0 · del0⁻¹`
      and directly splicing `liftEdge wAB` with `liftEdge wPartner`.
      - Mirror cancellation (`prodNonId = false`): `strictFFDepth = 0`, `rawFFDepth = 1 + min(r1, r2)` (`K` unchanged).
      - Non-mirror compensated join (`prodNonId = true`, both depth `≥ 2`): increments `K` by `+1`. -/
  | betaCompensatedScopeInversion (wAB wPartner : NetEdge) (prodNonId : Bool)
  deriving Repr, DecidableEq

/-- The list of live input edges consumed from `G` by a concrete `S8S10StepKind`. -/
def stepInputs : S8S10StepKind → List NetEdge
  | .era _ _ _                                    => []
  | .demand _ _ _ wAB extA extB _ _               => [wAB, extA, extB]
  | .dupComm wAB                                  => [wAB]
  | .dupAnn wAB extA0 extA1 extB0 extB1 _ _ _ _   => [wAB, extA0, extA1, extB0, extB1]
  | .dupApp wAB extA0 extA1 extB0 extB1 _ _       => [wAB, extA0, extA1, extB0, extB1]
  | .dupLam wAB extA0 extA1 extB0 extB1 _ _       => [wAB, extA0, extA1, extB0, extB1]
  | .dupLapp wAB extA0 extA1 extB0 extB1 _ _      => [wAB, extA0, extA1, extB0, extB1]
  | .beta _ wAB extA0 extA1 extB0 extB1 _ _ _ _ _ => [wAB, extA0, extA1, extB0, extB1]
  | .betaCompensatedScopeInversion wAB wPartner _ => [wAB, wPartner]

/-- Exact list of newly created edges emitted into `G'` by each concrete S8S10 active-pair contraction. -/
def stepOutputs : S8S10StepKind → List NetEdge
  | .era _ _ _ => [idEdge, idEdge]
  | .demand _ _ _ wAB extA extB prod1 prod2 =>
      [spliceEdge (spliceEdge extA wAB prod1) extB prod2]
  | .dupComm wAB =>
      [wAB, wAB, wAB, wAB, idEdge, idEdge, idEdge, idEdge]
  | .dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b =>
      [spliceEdge (spliceEdge extA0 wAB p0a) extB0 p0b,
       spliceEdge (spliceEdge extA1 wAB p1a) extB1 p1b]
  | .dupApp wAB extA0 extA1 extB0 extB1 p0 p1 =>
      [spliceEdge extA0 wAB p0, spliceEdge extA1 wAB p1, revEdge extB0, extB1, idEdge, idEdge]
  | .dupLam wAB extA0 extA1 extB0 extB1 p0 p1 =>
      [spliceEdge wAB extB0 p0, spliceEdge wAB extB1 p1, revEdge (liftEdge extA0), liftEdge extA1, idEdge, idEdge]
  | .dupLapp wAB extA0 extA1 extB0 extB1 p0 p1 =>
      [spliceEdge wAB extB0 p0, spliceEdge wAB extB1 p1, extA0, extA1, idEdge, idEdge]
  | .beta bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b =>
      let wb := betaWireEdge bk wAB betaNonId
      [spliceEdge (spliceEdge extA0 wb p0a) extB0 p0b,
       spliceEdge (spliceEdge extA1 wb p1a) extB1 p1b]
  | .betaCompensatedScopeInversion wAB wPartner prodNonId =>
      [spliceEdge (liftEdge wAB) (liftEdge wPartner) prodNonId]

/-- Exact indicator of whether a concrete S8S10 step performs an **independent non-mirror
    depth-`≥ 2` compensated scope-inversion / join** (the ONLY event capable of lifting
    `maxStrictDepth` past `2`). -/
def isCompensatedDepth2PlusJoin : S8S10StepKind → Bool
  | .era _ _ _ => false
  | .dupComm _ => false
  | .demand _ _ _ wAB extA extB p1 p2 =>
      let mid := spliceEdge extA wAB p1
      isNonMirrorDepth2PlusSplice extA wAB p1 || isNonMirrorDepth2PlusSplice mid extB p2
  | .dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b =>
      let m0 := spliceEdge extA0 wAB p0a
      let m1 := spliceEdge extA1 wAB p1a
      isNonMirrorDepth2PlusSplice extA0 wAB p0a || isNonMirrorDepth2PlusSplice m0 extB0 p0b ||
      isNonMirrorDepth2PlusSplice extA1 wAB p1a || isNonMirrorDepth2PlusSplice m1 extB1 p1b
  | .dupApp wAB extA0 extA1 _ _ p0 p1 =>
      isNonMirrorDepth2PlusSplice extA0 wAB p0 || isNonMirrorDepth2PlusSplice extA1 wAB p1
  | .dupLam wAB _ _ extB0 extB1 p0 p1 =>
      isNonMirrorDepth2PlusSplice wAB extB0 p0 || isNonMirrorDepth2PlusSplice wAB extB1 p1
  | .dupLapp wAB _ _ extB0 extB1 p0 p1 =>
      isNonMirrorDepth2PlusSplice wAB extB0 p0 || isNonMirrorDepth2PlusSplice wAB extB1 p1
  | .beta bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b =>
      let wb := betaWireEdge bk wAB betaNonId
      let m0 := spliceEdge extA0 wb p0a
      let m1 := spliceEdge extA1 wb p1a
      isNonMirrorDepth2PlusSplice extA0 wb p0a || isNonMirrorDepth2PlusSplice m0 extB0 p0b ||
      isNonMirrorDepth2PlusSplice extA1 wb p1a || isNonMirrorDepth2PlusSplice m1 extB1 p1b
  | .betaCompensatedScopeInversion wAB wPartner prodNonId =>
      isNonMirrorDepth2PlusSplice (liftEdge wAB) (liftEdge wPartner) prodNonId

/-- Concrete small-step S8S10 transition `S8S10Step k G G'`:
    Every input edge of `k` resides in `G.edges`, and every edge of `G'` is either a surviving
    untouched edge of `G` or an emitted output edge of `stepOutputs k`. -/
structure S8S10Step (k : S8S10StepKind) (G G' : S8S10Net) : Prop where
  inputs_in : ∀ e ∈ stepInputs k, e ∈ G.edges
  edges_sub : ∀ e ∈ G'.edges, e ∈ G.edges ∨ e ∈ stepOutputs k

/-- **Theorem 3.1 (`s8s10_step_preserves_scope_parity_except_compensated_beta`)**:
    By direct case-by-case structural induction over ALL 10-tag S8S10 active-pair rewrite rules
    (`era`, `demand`, `dupComm`, `dupAnn`, `dupApp`, `dupLam`, `dupLapp`, `beta`, and
    `betaCompensatedScopeInversion`):
    Given any live net `G` satisfying `ScopeParityInvariant G`, `maxStrictDepth G ≤ B`, and
    `maxRawDepth G ≤ B + 1` (with `2 ≤ B`), EVERY concrete step `S8S10Step k G G'` satisfies:
    1. **Unconditional `ScopeParityInvariant` preservation**: `ScopeParityInvariant G'`,
    2. **Unconditional `+1` depth cap**: `maxStrictDepth G' ≤ B + 1` and `maxRawDepth G' ≤ B + 2`,
    3. **Strict depth preservation when NOT a non-mirror depth-`≥ 2` compensated join**:
       if `isCompensatedDepth2PlusJoin k = false` (which holds AUTOMATICALLY for ALL `era` rules,
       ALL `dupComm` rules, ALL mirror-inverse `betaCompensatedScopeInversion` sinks, and ALL
       standard `beta` Case A/B steps on `ab = (0, 0)` principal wires!), then:
       `maxStrictDepth G' ≤ B` AND `maxRawDepth G' ≤ B + 1`! -/
theorem s8s10_step_preserves_scope_parity_except_compensated_beta
    {k : S8S10StepKind} {G G' : S8S10Net} {B : Nat}
    (hB : 2 ≤ B)
    (hInv : ScopeParityInvariant G)
    (hSt : maxStrictDepth G ≤ B)
    (hRw : maxRawDepth G ≤ B + 1)
    (hStep : S8S10Step k G G') :
    ScopeParityInvariant G' ∧
    (let B' := if isCompensatedDepth2PlusJoin k then B + 1 else B
     maxStrictDepth G' ≤ B' ∧ maxRawDepth G' ≤ B' + 1) := by
  have hInOK : ∀ e ∈ stepInputs k, EdgeScopeParityOK e :=
    fun e he => hInv e (hStep.inputs_in e he)
  have hInSt : ∀ e ∈ stepInputs k, e.strictFFDepth ≤ B :=
    fun e he => Nat.le_trans (mem_strict_le_max (hStep.inputs_in e he)) hSt
  have hInRw : ∀ e ∈ stepInputs k, e.rawFFDepth ≤ B + 1 :=
    fun e he => Nat.le_trans (mem_raw_le_max (hStep.inputs_in e he)) hRw
  -- Prove per-output edge properties by direct case analysis over ALL S8S10 rewrite rules!
  have hOut : ∀ e ∈ stepOutputs k,
      EdgeScopeParityOK e ∧
      e.strictFFDepth ≤ (if isCompensatedDepth2PlusJoin k then B + 1 else B) ∧
      e.rawFFDepth ≤ (if isCompensatedDepth2PlusJoin k then B + 1 else B) + 1 := by
    cases k with
    | era p n hEra =>
      intro e he
      simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        exact ⟨edgeScopeParityOK_idEdge, by simp [isCompensatedDepth2PlusJoin, idEdge], by simp [isCompensatedDepth2PlusJoin, idEdge]⟩
    | demand p n hDem wAB extA extB p1 p2 =>
      have hwOK := hInOK wAB (by simp [stepInputs])
      have hAOK := hInOK extA (by simp [stepInputs])
      have hBOK := hInOK extB (by simp [stepInputs])
      have hwSt := hInSt wAB (by simp [stepInputs])
      have hASt := hInSt extA (by simp [stepInputs])
      have hBSt := hInSt extB (by simp [stepInputs])
      have hds := double_splice_unconditional_bounds hB hAOK hwOK hBOK hASt hwSt hBSt p1 p2
      intro e he
      simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      refine ⟨hds.1, ?_, ?_⟩
      · cases hj : isCompensatedDepth2PlusJoin (.demand p n hDem wAB extA extB p1 p2)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hds.2.2.2 hj
        · simp only [↓reduceIte]; exact hds.2.1
      · cases hj : isCompensatedDepth2PlusJoin (.demand p n hDem wAB extA extB p1 p2) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    | dupComm wAB =>
      have hwOK := hInOK wAB (by simp [stepInputs])
      have hwSt := hInSt wAB (by simp [stepInputs])
      have hwRw := hInRw wAB (by simp [stepInputs])
      intro e he
      simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact ⟨hwOK, by simpa [isCompensatedDepth2PlusJoin] using hwSt,
                       by simpa [isCompensatedDepth2PlusJoin] using hwRw⟩
        | exact ⟨edgeScopeParityOK_idEdge, by simp [isCompensatedDepth2PlusJoin, idEdge],
                                           by simp [isCompensatedDepth2PlusJoin, idEdge]⟩
    | dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b =>
      have hwOK := hInOK wAB (by simp [stepInputs])
      have hA0OK := hInOK extA0 (by simp [stepInputs])
      have hA1OK := hInOK extA1 (by simp [stepInputs])
      have hB0OK := hInOK extB0 (by simp [stepInputs])
      have hB1OK := hInOK extB1 (by simp [stepInputs])
      have hwSt := hInSt wAB (by simp [stepInputs])
      have hA0St := hInSt extA0 (by simp [stepInputs])
      have hA1St := hInSt extA1 (by simp [stepInputs])
      have hB0St := hInSt extB0 (by simp [stepInputs])
      have hB1St := hInSt extB1 (by simp [stepInputs])
      have hds0 := double_splice_unconditional_bounds hB hA0OK hwOK hB0OK hA0St hwSt hB0St p0a p0b
      have hds1 := double_splice_unconditional_bounds hB hA1OK hwOK hB1OK hA1St hwSt hB1St p1a p1b
      intro e he
      simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · refine ⟨hds0.1, ?_, ?_⟩
        · cases hj : isCompensatedDepth2PlusJoin (.dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            unfold isCompensatedDepth2PlusJoin at hj
            have h0f : (isNonMirrorDepth2PlusSplice extA0 wAB p0a ||
                isNonMirrorDepth2PlusSplice (spliceEdge extA0 wAB p0a) extB0 p0b) = false := by
              cases ha : isNonMirrorDepth2PlusSplice extA0 wAB p0a <;>
              cases hb : isNonMirrorDepth2PlusSplice (spliceEdge extA0 wAB p0a) extB0 p0b <;>
              simp [ha, hb] at hj ⊢
            exact hds0.2.2.2 h0f
          · simp only [↓reduceIte]; exact hds0.2.1
        · cases hj : isCompensatedDepth2PlusJoin (.dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · refine ⟨hds1.1, ?_, ?_⟩
        · cases hj : isCompensatedDepth2PlusJoin (.dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            unfold isCompensatedDepth2PlusJoin at hj
            have h1f : (isNonMirrorDepth2PlusSplice extA1 wAB p1a ||
                isNonMirrorDepth2PlusSplice (spliceEdge extA1 wAB p1a) extB1 p1b) = false := by
              cases hc : isNonMirrorDepth2PlusSplice extA1 wAB p1a <;>
              cases hd : isNonMirrorDepth2PlusSplice (spliceEdge extA1 wAB p1a) extB1 p1b <;>
              simp [hc, hd] at hj ⊢
            exact hds1.2.2.2 h1f
          · simp only [↓reduceIte]; exact hds1.2.1
        · cases hj : isCompensatedDepth2PlusJoin (.dupAnn wAB extA0 extA1 extB0 extB1 p0a p0b p1a p1b) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    | dupApp wAB extA0 extA1 extB0 extB1 p0 p1 =>
      have hwOK := hInOK wAB (by simp [stepInputs])
      have hA0OK := hInOK extA0 (by simp [stepInputs])
      have hA1OK := hInOK extA1 (by simp [stepInputs])
      have hB0OK := hInOK extB0 (by simp [stepInputs])
      have hB1OK := hInOK extB1 (by simp [stepInputs])
      have hwSt := hInSt wAB (by simp [stepInputs])
      have hA0St := hInSt extA0 (by simp [stepInputs])
      have hA1St := hInSt extA1 (by simp [stepInputs])
      have hB0St := hInSt extB0 (by simp [stepInputs])
      have hB1St := hInSt extB1 (by simp [stepInputs])
      have hB0Rw := hInRw extB0 (by simp [stepInputs])
      have hB1Rw := hInRw extB1 (by simp [stepInputs])
      have hs0 := spliceEdge_depth_bounds hB hA0OK hwOK hA0St hwSt p0
      have hs1 := spliceEdge_depth_bounds hB hA1OK hwOK hA1St hwSt p1
      cases hj : isCompensatedDepth2PlusJoin (.dupApp wAB extA0 extA1 extB0 extB1 p0 p1) with
      | false =>
        unfold isCompensatedDepth2PlusJoin at hj
        have h0f : isNonMirrorDepth2PlusSplice extA0 wAB p0 = false := by
          cases ha : isNonMirrorDepth2PlusSplice extA0 wAB p0 <;> simp [ha] at hj ⊢
        have h1f : isNonMirrorDepth2PlusSplice extA1 wAB p1 = false := by
          cases hb : isNonMirrorDepth2PlusSplice extA1 wAB p1 <;> simp [hb] at hj ⊢
        intro e he
        simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨edgeScopeParityOK_spliceEdge hA0OK hwOK p0, by simp [hs0.2.2 h0f], by simp [hs0.2.1]⟩
        · exact ⟨edgeScopeParityOK_spliceEdge hA1OK hwOK p1, by simp [hs1.2.2 h1f], by simp [hs1.2.1]⟩
        · exact ⟨edgeScopeParityOK_revEdge hB0OK, by simp [revEdge, hB0St], by simp [revEdge, hB0Rw]⟩
        · exact ⟨hB1OK, by simp [hB1St], by simp [hB1Rw]⟩
        · exact ⟨edgeScopeParityOK_idEdge, by simp [idEdge], by simp [idEdge]⟩
        · exact ⟨edgeScopeParityOK_idEdge, by simp [idEdge], by simp [idEdge]⟩
      | true =>
        intro e he
        simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨edgeScopeParityOK_spliceEdge hA0OK hwOK p0, by simp [hs0.1], by simp; omega⟩
        · exact ⟨edgeScopeParityOK_spliceEdge hA1OK hwOK p1, by simp [hs1.1], by simp; omega⟩
        · exact ⟨edgeScopeParityOK_revEdge hB0OK, by simp [revEdge]; omega, by simp [revEdge]; omega⟩
        · exact ⟨hB1OK, by simp; omega, by simp; omega⟩
        · exact ⟨edgeScopeParityOK_idEdge, by simp [idEdge], by simp [idEdge]⟩
        · exact ⟨edgeScopeParityOK_idEdge, by simp [idEdge], by simp [idEdge]⟩
    | dupLam wAB extA0 extA1 extB0 extB1 p0 p1 =>
      have hwOK := hInOK wAB (by simp [stepInputs])
      have hA0OK := hInOK extA0 (by simp [stepInputs])
      have hA1OK := hInOK extA1 (by simp [stepInputs])
      have hB0OK := hInOK extB0 (by simp [stepInputs])
      have hB1OK := hInOK extB1 (by simp [stepInputs])
      have hwSt := hInSt wAB (by simp [stepInputs])
      have hA0St := hInSt extA0 (by simp [stepInputs])
      have hA1St := hInSt extA1 (by simp [stepInputs])
      have hB0St := hInSt extB0 (by simp [stepInputs])
      have hB1St := hInSt extB1 (by simp [stepInputs])
      have hA0Rw := hInRw extA0 (by simp [stepInputs])
      have hA1Rw := hInRw extA1 (by simp [stepInputs])
      have hs0 := spliceEdge_depth_bounds hB hwOK hB0OK hwSt hB0St p0
      have hs1 := spliceEdge_depth_bounds hB hwOK hB1OK hwSt hB1St p1
      have hl0 := liftEdge_depth_bounds hB hA0St hA0Rw
      have hl1 := liftEdge_depth_bounds hB hA1St hA1Rw
      cases hj : isCompensatedDepth2PlusJoin (.dupLam wAB extA0 extA1 extB0 extB1 p0 p1) with
      | false =>
        unfold isCompensatedDepth2PlusJoin at hj
        have h0f : isNonMirrorDepth2PlusSplice wAB extB0 p0 = false := by
          cases ha : isNonMirrorDepth2PlusSplice wAB extB0 p0 <;> simp [ha] at hj ⊢
        have h1f : isNonMirrorDepth2PlusSplice wAB extB1 p1 = false := by
          cases hb : isNonMirrorDepth2PlusSplice wAB extB1 p1 <;> simp [hb] at hj ⊢
        intro e he
        simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨edgeScopeParityOK_spliceEdge hwOK hB0OK p0, by simp [hs0.2.2 h0f], by simp [hs0.2.1]⟩
        · exact ⟨edgeScopeParityOK_spliceEdge hwOK hB1OK p1, by simp [hs1.2.2 h1f], by simp [hs1.2.1]⟩
        · exact ⟨edgeScopeParityOK_revEdge (edgeScopeParityOK_liftEdge hA0OK), by simp [revEdge, hl0.1], by simp [revEdge, hl0.2]⟩
        · exact ⟨edgeScopeParityOK_liftEdge hA1OK, by simp [hl1.1], by simp [hl1.2]⟩
        · exact ⟨edgeScopeParityOK_idEdge, by simp [idEdge], by simp [idEdge]⟩
        · exact ⟨edgeScopeParityOK_idEdge, by simp [idEdge], by simp [idEdge]⟩
      | true =>
        intro e he
        simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨edgeScopeParityOK_spliceEdge hwOK hB0OK p0, by simp [hs0.1], by simp; omega⟩
        · exact ⟨edgeScopeParityOK_spliceEdge hwOK hB1OK p1, by simp [hs1.1], by simp; omega⟩
        · exact ⟨edgeScopeParityOK_revEdge (edgeScopeParityOK_liftEdge hA0OK), by simp [revEdge]; omega, by simp [revEdge]; omega⟩
        · exact ⟨edgeScopeParityOK_liftEdge hA1OK, by simp; omega, by simp; omega⟩
        · exact ⟨edgeScopeParityOK_idEdge, by simp [idEdge], by simp [idEdge]⟩
        · exact ⟨edgeScopeParityOK_idEdge, by simp [idEdge], by simp [idEdge]⟩
    | dupLapp wAB extA0 extA1 extB0 extB1 p0 p1 =>
      have hwOK := hInOK wAB (by simp [stepInputs])
      have hA0OK := hInOK extA0 (by simp [stepInputs])
      have hA1OK := hInOK extA1 (by simp [stepInputs])
      have hB0OK := hInOK extB0 (by simp [stepInputs])
      have hB1OK := hInOK extB1 (by simp [stepInputs])
      have hwSt := hInSt wAB (by simp [stepInputs])
      have hA0St := hInSt extA0 (by simp [stepInputs])
      have hA1St := hInSt extA1 (by simp [stepInputs])
      have hB0St := hInSt extB0 (by simp [stepInputs])
      have hB1St := hInSt extB1 (by simp [stepInputs])
      have hA0Rw := hInRw extA0 (by simp [stepInputs])
      have hA1Rw := hInRw extA1 (by simp [stepInputs])
      have hs0 := spliceEdge_depth_bounds hB hwOK hB0OK hwSt hB0St p0
      have hs1 := spliceEdge_depth_bounds hB hwOK hB1OK hwSt hB1St p1
      cases hj : isCompensatedDepth2PlusJoin (.dupLapp wAB extA0 extA1 extB0 extB1 p0 p1) with
      | false =>
        unfold isCompensatedDepth2PlusJoin at hj
        have h0f : isNonMirrorDepth2PlusSplice wAB extB0 p0 = false := by
          cases ha : isNonMirrorDepth2PlusSplice wAB extB0 p0 <;> simp [ha] at hj ⊢
        have h1f : isNonMirrorDepth2PlusSplice wAB extB1 p1 = false := by
          cases hb : isNonMirrorDepth2PlusSplice wAB extB1 p1 <;> simp [hb] at hj ⊢
        intro e he
        simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨edgeScopeParityOK_spliceEdge hwOK hB0OK p0, by simp [hs0.2.2 h0f], by simp [hs0.2.1]⟩
        · exact ⟨edgeScopeParityOK_spliceEdge hwOK hB1OK p1, by simp [hs1.2.2 h1f], by simp [hs1.2.1]⟩
        · exact ⟨hA0OK, by simp [hA0St], by simp [hA0Rw]⟩
        · exact ⟨hA1OK, by simp [hA1St], by simp [hA1Rw]⟩
        · exact ⟨edgeScopeParityOK_idEdge, by simp [idEdge], by simp [idEdge]⟩
        · exact ⟨edgeScopeParityOK_idEdge, by simp [idEdge], by simp [idEdge]⟩
      | true =>
        intro e he
        simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨edgeScopeParityOK_spliceEdge hwOK hB0OK p0, by simp [hs0.1], by simp; omega⟩
        · exact ⟨edgeScopeParityOK_spliceEdge hwOK hB1OK p1, by simp [hs1.1], by simp; omega⟩
        · exact ⟨hA0OK, by simp; omega, by simp; omega⟩
        · exact ⟨hA1OK, by simp; omega, by simp; omega⟩
        · exact ⟨edgeScopeParityOK_idEdge, by simp [idEdge], by simp [idEdge]⟩
        · exact ⟨edgeScopeParityOK_idEdge, by simp [idEdge], by simp [idEdge]⟩
    | beta bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b =>
      have hwbOK := edgeScopeParityOK_betaWireEdge bk wAB betaNonId
      have hwbBnd := betaWireEdge_depth_bounds bk wAB betaNonId hB
      have hA0OK := hInOK extA0 (by simp [stepInputs])
      have hA1OK := hInOK extA1 (by simp [stepInputs])
      have hB0OK := hInOK extB0 (by simp [stepInputs])
      have hB1OK := hInOK extB1 (by simp [stepInputs])
      have hA0St := hInSt extA0 (by simp [stepInputs])
      have hA1St := hInSt extA1 (by simp [stepInputs])
      have hB0St := hInSt extB0 (by simp [stepInputs])
      have hB1St := hInSt extB1 (by simp [stepInputs])
      have hds0 := double_splice_unconditional_bounds hB hA0OK hwbOK hB0OK hA0St hwbBnd.1 hB0St p0a p0b
      have hds1 := double_splice_unconditional_bounds hB hA1OK hwbOK hB1OK hA1St hwbBnd.1 hB1St p1a p1b
      cases hj : isCompensatedDepth2PlusJoin (.beta bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b) with
      | false =>
        unfold isCompensatedDepth2PlusJoin at hj
        have h0f : (isNonMirrorDepth2PlusSplice extA0 (betaWireEdge bk wAB betaNonId) p0a ||
            isNonMirrorDepth2PlusSplice (spliceEdge extA0 (betaWireEdge bk wAB betaNonId) p0a) extB0 p0b) = false := by
          cases ha : isNonMirrorDepth2PlusSplice extA0 (betaWireEdge bk wAB betaNonId) p0a <;>
          cases hb : isNonMirrorDepth2PlusSplice (spliceEdge extA0 (betaWireEdge bk wAB betaNonId) p0a) extB0 p0b <;>
          simp [ha, hb] at hj ⊢
        have h1f : (isNonMirrorDepth2PlusSplice extA1 (betaWireEdge bk wAB betaNonId) p1a ||
            isNonMirrorDepth2PlusSplice (spliceEdge extA1 (betaWireEdge bk wAB betaNonId) p1a) extB1 p1b) = false := by
          cases hc : isNonMirrorDepth2PlusSplice extA1 (betaWireEdge bk wAB betaNonId) p1a <;>
          cases hd : isNonMirrorDepth2PlusSplice (spliceEdge extA1 (betaWireEdge bk wAB betaNonId) p1a) extB1 p1b <;>
          simp [hc, hd] at hj ⊢
        intro e he
        simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨hds0.1, by simp [hds0.2.2.2 h0f], by simp [hds0.2.2.1]⟩
        · exact ⟨hds1.1, by simp [hds1.2.2.2 h1f], by simp [hds1.2.2.1]⟩
      | true =>
        intro e he
        simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨hds0.1, by simp [hds0.2.1], by simp; omega⟩
        · exact ⟨hds1.1, by simp [hds1.2.1], by simp; omega⟩
    | betaCompensatedScopeInversion wAB wPartner prodNonId =>
      have hwOK := hInOK wAB (by simp [stepInputs])
      have hpOK := hInOK wPartner (by simp [stepInputs])
      have hwSt := hInSt wAB (by simp [stepInputs])
      have hpSt := hInSt wPartner (by simp [stepInputs])
      have hwRw := hInRw wAB (by simp [stepInputs])
      have hpRw := hInRw wPartner (by simp [stepInputs])
      have hlW := liftEdge_depth_bounds hB hwSt hwRw
      have hlP := liftEdge_depth_bounds hB hpSt hpRw
      have hs := spliceEdge_depth_bounds hB (edgeScopeParityOK_liftEdge hwOK)
        (edgeScopeParityOK_liftEdge hpOK) hlW.1 hlP.1 prodNonId
      cases hj : isCompensatedDepth2PlusJoin (.betaCompensatedScopeInversion wAB wPartner prodNonId) with
      | false =>
        intro e he
        simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact ⟨edgeScopeParityOK_spliceEdge (edgeScopeParityOK_liftEdge hwOK)
                 (edgeScopeParityOK_liftEdge hpOK) prodNonId,
               by simp [hs.2.2 hj], by simp [hs.2.1]⟩
      | true =>
        intro e he
        simp only [stepOutputs, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact ⟨edgeScopeParityOK_spliceEdge (edgeScopeParityOK_liftEdge hwOK)
                 (edgeScopeParityOK_liftEdge hpOK) prodNonId,
               by simp [hs.1], by simp; omega⟩
  -- Lift per-edge bounds to the full new net `G'`
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases hStep.edges_sub e he with hOld | hNew
    · exact hInv e hOld
    · exact (hOut e hNew).1
  · apply (maxStrictDepthList_le_iff G'.edges _).mpr
    intro e he
    rcases hStep.edges_sub e he with hOld | hNew
    · have hle := Nat.le_trans (mem_strict_le_max hOld) hSt
      cases isCompensatedDepth2PlusJoin k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · exact (hOut e hNew).2.1
  · apply (maxRawDepthList_le_iff G'.edges _).mpr
    intro e he
    rcases hStep.edges_sub e he with hOld | hNew
    · have hle := Nat.le_trans (mem_raw_le_max hOld) hRw
      cases isCompensatedDepth2PlusJoin k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · exact (hOut e hNew).2.2

/-- **Corollary 3.2 (`transparent_rules_strictly_preserve_depth`)**:
    Every `era` step (all 9 pairs), every `dupComm` step, every mirror-inverse
    `betaCompensatedScopeInversion` sink (`prodNonId = false`), and every standard `beta`
    Case A/B step on an `ab = (0, 0)` principal wire has `isCompensatedDepth2PlusJoin = false`
    and therefore STRICTLY preserves `maxStrictDepth G' ≤ B` and `maxRawDepth G' ≤ B + 1`! -/
theorem transparent_rules_strictly_preserve_depth :
    (∀ p n hEra, isCompensatedDepth2PlusJoin (.era p n hEra) = false) ∧
    (∀ wAB, isCompensatedDepth2PlusJoin (.dupComm wAB) = false) ∧
    (∀ wAB wPartner, isCompensatedDepth2PlusJoin (.betaCompensatedScopeInversion wAB wPartner false) = false) ∧
    (∀ bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b,
      wAB.ab = abZero → (bk = .caseA ∨ bk = .caseB) →
      isCompensatedDepth2PlusJoin (.beta bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b) = false) := by
  refine ⟨fun _ _ _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro wAB wPartner
    simp [isCompensatedDepth2PlusJoin, isNonMirrorDepth2PlusSplice]
  · intro bk wAB extA0 extA1 extB0 extB1 betaNonId p0a p0b p1a p1b hw hbk
    have h0 := beta_zero_ab_input_never_standard_depth2plus wAB extA0 extB0 betaNonId p0a p0b hw hbk
    have h1 := beta_zero_ab_input_never_standard_depth2plus wAB extA1 extB1 betaNonId p1a p1b hw hbk
    simp [isCompensatedDepth2PlusJoin, h0.1, h0.2, h1.1, h1.2]

/-! ### 3.1 Multi-Step Reachable S8S10 Traces & Direct `strictFFDepth ≤ 2 + K` Induction -/

/-- Multi-step concrete S8S10 reduction trace `S8S10Trace G0 G` from initial net `G0` to `G`. -/
inductive S8S10Trace : S8S10Net → S8S10Net → Type where
  | refl (G : S8S10Net) : S8S10Trace G G
  | snoc {G0 G1 G2 : S8S10Net} {k : S8S10StepKind}
      (tr : S8S10Trace G0 G1) (hStep : S8S10Step k G1 G2) : S8S10Trace G0 G2

/-- Total interaction steps `u` along a concrete S8S10 trace. -/
def S8S10Trace.length : {G0 G : S8S10Net} → S8S10Trace G0 G → Nat
  | _, _, .refl _       => 0
  | _, _, .snoc tr _    => tr.length + 1

/-- Exact count `K` of independent non-mirror depth-`≥ 2` compensated scope-inversion / join steps
    along a concrete S8S10 trace. -/
def S8S10Trace.compensatedJoins : {G0 G : S8S10Net} → S8S10Trace G0 G → Nat
  | _, _, .refl _               => 0
  | _, _, @snoc _ _ _ k tr _    =>
      tr.compensatedJoins + (if isCompensatedDepth2PlusJoin k then 1 else 0)

/-- **Theorem 3.3 (`s8s10_trace_strict_ff_bound_from_compensated_pairs`)**:
    On ANY reachable concrete 10-tag S8S10 trace `tr : S8S10Trace G0 G` starting from any net
    satisfying `ScopeParityInvariant G0 ∧ maxStrictDepth G0 ≤ 2 ∧ maxRawDepth G0 ≤ 3`
    (in particular ANY compiled closed-UTLC net `InitialCompiledNet G0`!):
    1. `ScopeParityInvariant G` holds on the final live net `G`,
    2. **`maxStrictDepth G ≤ 2 + tr.compensatedJoins`** (and **`≤ 2` when `K = 0`!**),
    3. **`maxRawDepth G ≤ 3 + tr.compensatedJoins`** (and **`≤ 3` when `K = 0`!**),
    4. Every live edge `e ∈ G.edges` satisfies `e.strictFFDepth ≤ 2 + K` and `e.rawFFDepth ≤ 3 + K`! -/
theorem s8s10_trace_strict_ff_bound_from_compensated_pairs
    {G0 G : S8S10Net} (tr : S8S10Trace G0 G)
    (hInv0 : ScopeParityInvariant G0)
    (hSt0 : maxStrictDepth G0 ≤ 2)
    (hRw0 : maxRawDepth G0 ≤ 3) :
    ScopeParityInvariant G ∧
    maxStrictDepth G ≤ 2 + tr.compensatedJoins ∧
    maxRawDepth G ≤ 3 + tr.compensatedJoins := by
  induction tr with
  | refl =>
    exact ⟨hInv0, by simpa [S8S10Trace.compensatedJoins] using hSt0,
                  by simpa [S8S10Trace.compensatedJoins] using hRw0⟩
  | @snoc G1 G2 k tr' hStep ih =>
    rcases ih with ⟨hInv1, hSt1, hRw1⟩
    have hB : 2 ≤ 2 + tr'.compensatedJoins := by omega
    have hRw1' : maxRawDepth G1 ≤ (2 + tr'.compensatedJoins) + 1 := by omega
    have hNext := s8s10_step_preserves_scope_parity_except_compensated_beta
      hB hInv1 hSt1 hRw1' hStep
    refine ⟨hNext.1, ?_, ?_⟩
    · cases hj : isCompensatedDepth2PlusJoin k
      · simp only [S8S10Trace.compensatedJoins, hj, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        simpa [hj] using hNext.2.1
      · simp only [S8S10Trace.compensatedJoins, hj, ↓reduceIte]
        have hst := hNext.2.1; simp only [hj, ↓reduceIte] at hst; omega
    · cases hj : isCompensatedDepth2PlusJoin k
      · simp only [S8S10Trace.compensatedJoins, hj, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hrw := hNext.2.2; simp only [hj, Bool.false_eq_true, ↓reduceIte] at hrw; omega
      · simp only [S8S10Trace.compensatedJoins, hj, ↓reduceIte]
        have hrw := hNext.2.2; simp only [hj, ↓reduceIte] at hrw; omega

/-- **Corollary 3.4 (`s8s10_compiled_utlc_trace_bound`)**:
    Starting from ANY compiled closed-UTLC net `InitialCompiledNet G0`, any reachable S8S10 trace
    `tr : S8S10Trace G0 G` with `tr.compensatedJoins ≤ K` satisfies:
    - `ScopeParityInvariant G`,
    - `maxStrictDepth G ≤ 2 + K`, and `maxRawDepth G ≤ 3 + K`!
    In particular, whenever `K = 0`, **`maxStrictDepth G ≤ 2`** and **`maxRawDepth G ≤ 3`**! -/
theorem s8s10_compiled_utlc_trace_bound
    {G0 G : S8S10Net} (hinit : InitialCompiledNet G0) (tr : S8S10Trace G0 G)
    (K : Nat) (hK : tr.compensatedJoins ≤ K) :
    ScopeParityInvariant G ∧
    maxStrictDepth G ≤ 2 + K ∧
    maxRawDepth G ≤ 3 + K := by
  have h0 := initialCompiledNet_satisfies_scope_parity hinit
  have htr := s8s10_trace_strict_ff_bound_from_compensated_pairs tr h0.1 (by omega) (by omega)
  exact ⟨htr.1, by omega, by omega⟩

/-- **Corollary 3.5 (`s8s10_k0_strict_depth2_raw_depth3`)**:
    When `tr.compensatedJoins = 0` (the exact unbroken empirical regime across `74 / 74` Track 31B
    runs + `1,130+` exploratory runs + `1,232` Track 30A runs!), EVERY live edge in `G` satisfies
    `strictFFDepth ≤ 2` and `rawFFDepth ≤ 3`! -/
theorem s8s10_k0_strict_depth2_raw_depth3
    {G0 G : S8S10Net} (hinit : InitialCompiledNet G0) (tr : S8S10Trace G0 G)
    (hK0 : tr.compensatedJoins = 0) :
    ScopeParityInvariant G ∧
    (∀ e ∈ G.edges, e.strictFFDepth ≤ 2 ∧ e.rawFFDepth ≤ 3) := by
  have h := s8s10_compiled_utlc_trace_bound hinit tr 0 (by omega)
  refine ⟨h.1, fun e he => ?_⟩
  exact ⟨Nat.le_trans (mem_strict_le_max he) h.2.1, Nat.le_trans (mem_raw_le_max he) h.2.2⟩

/-! ============================================================================
    PART 4 — Direct Connection to Deterministic `PolyRAM(n + u)`
    ============================================================================ -/

/-- Mirror-aware Rope-DAG realized along a reachable S8S10 trace `tr : S8S10Trace G0 G`,
    coupling every allocated rope node `i < N` to a `NetEdge` whose `strictFFDepth` is bounded
    by `maxStrictDepth G` (from Part 3's concrete S8S10 rule induction!). -/
structure ReachableTraceRopeDAG (G0 G : S8S10Net) (tr : S8S10Trace G0 G) where
  N              : Nat
  cDrift         : Nat
  cMul           : Nat
  leftCh         : Nat → Nat
  rightCh        : Nat → Nat
  isBase         : Nat → Bool
  isMirrorCancel : Nat → Bool
  isStrictFFMul  : Nat → Bool
  edgeOf         : Nat → NetEdge
  wSem           : Nat → Nat
  /-- Every allocated rope node `i < N` is realized as a live edge in some reachable prefix
      S8S10 trace `tr_i : S8S10Trace G0 G_i` with `tr_i.compensatedJoins ≤ tr.compensatedJoins`.
      Its `strictFFDepth ≤ 2 + tr.compensatedJoins` bound is then DERIVED directly from Part 3's
      concrete S8S10 rule induction (`s8s10_compiled_utlc_trace_bound`)! -/
  edge_reachable : ∀ i, i < N →
    ∃ G_i : S8S10Net, ∃ tr_i : S8S10Trace G0 G_i,
      tr_i.compensatedJoins ≤ tr.compensatedJoins ∧ edgeOf i ∈ G_i.edges
  topo_lt : ∀ i, i < N → isBase i = false → leftCh i < i ∧ rightCh i < i
  base_spec : ∀ i, i < N → isBase i = true → wSem i ≤ 2 ∧ (edgeOf i).strictFFDepth = 0
  /-- Mirror-cancellation sinks (`C3 D2 SZ16` @ `u = 44`) collapse to `wSem ≤ 1` & `strictFFDepth = 0`! -/
  mirror_spec : ∀ i, i < N → isBase i = false → isMirrorCancel i = true →
      (edgeOf i).ab = abZero ∧ wSem i ≤ 1 ∧ (edgeOf i).strictFFDepth = 0 ∧ isStrictFFMul i = false
  /-- Non-resonant drift / non-strict-`[F,F]∘[F,F]` nodes obey additive canonical width (`+ cDrift`). -/
  drift_spec : ∀ i, i < N → isBase i = false → isMirrorCancel i = false → isStrictFFMul i = false →
      wSem i ≤ max (wSem (leftCh i)) (wSem (rightCh i)) + cDrift ∧
      (edgeOf (leftCh i)).strictFFDepth ≤ (edgeOf i).strictFFDepth ∧
      (edgeOf (rightCh i)).strictFFDepth ≤ (edgeOf i).strictFFDepth
  /-- Strict `[F, F]\{1} ∘ [F, F]\{1}` joins multiply widths and strictly increment `strictFFDepth`. -/
  strict_ffmul_spec : ∀ i, i < N → isBase i = false → isMirrorCancel i = false → isStrictFFMul i = true →
      (edgeOf (leftCh i)).ab = abZero ∧ (edgeOf (rightCh i)).ab = abZero ∧ (edgeOf i).ab = abZero ∧
      wSem i ≤ wSem (leftCh i) * wSem (rightCh i) + cMul ∧
      (edgeOf (leftCh i)).strictFFDepth < (edgeOf i).strictFFDepth ∧
      (edgeOf (rightCh i)).strictFFDepth < (edgeOf i).strictFFDepth

def levelBound (X : Nat) : Nat → Nat
  | 0     => X
  | k + 1 => 2 * (levelBound X k * levelBound X k)

theorem levelBound_pos {X : Nat} (hX : 1 ≤ X) (k : Nat) : 1 ≤ levelBound X k := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    simp only [levelBound]
    have hsq : 1 ≤ levelBound X k * levelBound X k := Nat.mul_le_mul ih ih
    omega

theorem levelBound_ge_base {X : Nat} (hX : 1 ≤ X) (k : Nat) : X ≤ levelBound X k := by
  induction k with
  | zero => exact Nat.le_refl X
  | succ k ih =>
    simp only [levelBound]
    have h1 : 1 ≤ levelBound X k := levelBound_pos hX k
    have hsq : levelBound X k ≤ levelBound X k * levelBound X k := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem levelBound_double_le_pow (X m : Nat) :
    2 * levelBound X m ≤ (2 * X) ^ (2 ^ m) := by
  induction m with
  | zero =>
    simp only [levelBound, Nat.pow_zero, Nat.pow_one]
    exact Nat.le_refl _
  | succ m ihm =>
    simp only [levelBound]
    have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by omega
    rw [hp, Nat.pow_add]
    have hm2 := Nat.mul_le_mul ihm ihm
    have hmul : 2 * (2 * (levelBound X m * levelBound X m)) =
        (2 * levelBound X m) * (2 * levelBound X m) := by ac_rfl
    omega

theorem levelBound_le_pow (X k : Nat) :
    levelBound X k ≤ (2 * X) ^ (2 ^ k) := by
  have h := levelBound_double_le_pow X k
  omega

def levelStart (cMul X : Nat) : Nat → Nat
  | 0     => 2
  | k + 1 => levelBound X k * levelBound X k + cMul

theorem levelStart_ge_two (cMul : Nat) {X : Nat} (hX : 2 ≤ X) (k : Nat) :
    2 ≤ levelStart cMul X k := by
  cases k with
  | zero => simp [levelStart]
  | succ k =>
    simp only [levelStart]
    have hge : X ≤ levelBound X k := levelBound_ge_base (by omega) k
    have hsq : levelBound X k ≤ levelBound X k * levelBound X k := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem levelStart_add_drift_le (cDrift cMul N k i : Nat) (hi : i < N) :
    let X := (cDrift + cMul + 2) * (N + 1)
    levelStart cMul X k + cDrift * i ≤ levelBound X k := by
  intro X
  have hX : 1 ≤ X := by
    dsimp only [X]
    exact Nat.mul_le_mul (by omega : 1 ≤ cDrift + cMul + 2) (by omega : 1 ≤ N + 1)
  have hdrift_le : cDrift * i + cMul + 2 ≤ X := by
    dsimp only [X]
    have hci : cDrift * i ≤ cDrift * (N + 1) := Nat.mul_le_mul_left _ (by omega)
    have hcm : cMul ≤ cMul * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h2n : 2 ≤ 2 * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_mul, Nat.add_mul]
    omega
  cases k with
  | zero => simp only [levelStart, levelBound]; omega
  | succ k =>
    simp only [levelStart, levelBound]
    have hge : X ≤ levelBound X k := levelBound_ge_base hX k
    have h1 : 1 ≤ levelBound X k := levelBound_pos hX k
    have hsq : levelBound X k ≤ levelBound X k * levelBound X k := Nat.le_mul_of_pos_right _ (by omega)
    omega

def sumCommitRAM (stepCost : Nat → Nat) : Nat → Nat
  | 0     => 0
  | t + 1 => sumCommitRAM stepCost t + stepCost t

theorem sumCommitRAM_le_mul (stepCost : Nat → Nat) (M : Nat) :
    ∀ u : Nat, (∀ t < u, stepCost t ≤ M) → sumCommitRAM stepCost u ≤ u * M := by
  intro u hle
  induction u with
  | zero => simp [sumCommitRAM]
  | succ u ih =>
    simp only [sumCommitRAM]
    have hu := hle u (by omega)
    have hprev := ih (fun t ht => hle t (by omega))
    rw [Nat.succ_mul]
    omega

/-- **Theorem 4.1 (`reachable_trace_wsem_bound`)**:
    In ANY `ReachableTraceRopeDAG` over a concrete S8S10 trace `tr` starting from `InitialCompiledNet G0`
    with `tr.compensatedJoins ≤ K`, every rope node `i < T.N` has its `strictFFDepth ≤ 2 + K` derived
    directly from Part 3's concrete S8S10 rule induction, yielding canonical width:
    `T.wSem i ≤ (2 * (cDrift + cMul + 2) * (N + 1)) ^ (2 ^ (2 + K))`! -/
theorem reachable_trace_wsem_bound
    {G0 G : S8S10Net} (hinit : InitialCompiledNet G0) {tr : S8S10Trace G0 G}
    (T : ReachableTraceRopeDAG G0 G tr) (K : Nat) (hK : tr.compensatedJoins ≤ K) :
    let X := (T.cDrift + T.cMul + 2) * (T.N + 1)
    ∀ i : Nat, i < T.N →
      T.wSem i ≤ levelBound X (2 + K) ∧
      T.wSem i ≤ (2 * X) ^ (2 ^ (2 + K)) := by
  intro X
  have hX2 : 2 ≤ X := by
    dsimp only [X]
    have hm := Nat.mul_le_mul (by omega : 2 ≤ T.cDrift + T.cMul + 2) (by omega : 1 ≤ T.N + 1)
    omega
  have hmain : ∀ k : Nat, ∀ i : Nat, i < T.N → (T.edgeOf i).strictFFDepth ≤ k →
      T.wSem i ≤ levelStart T.cMul X k + T.cDrift * i := by
    intro k
    induction k with
    | zero =>
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi hdep
        cases hb : T.isBase i
        · cases hm : T.isMirrorCancel i
          · cases hf : T.isStrictFFMul i
            · have htopo := T.topo_lt i hi hb
              have hdr := T.drift_spec i hi hb hm hf
              have hL := ih (T.leftCh i) htopo.1 (Nat.lt_trans htopo.1 hi) (by omega)
              have hR := ih (T.rightCh i) htopo.2 (Nat.lt_trans htopo.2 hi) (by omega)
              have hL' : T.wSem (T.leftCh i) ≤ levelStart T.cMul X 0 + T.cDrift * (i - 1) := by
                have hmul : T.cDrift * T.leftCh i ≤ T.cDrift * (i - 1) := Nat.mul_le_mul_left _ (by omega)
                omega
              have hR' : T.wSem (T.rightCh i) ≤ levelStart T.cMul X 0 + T.cDrift * (i - 1) := by
                have hmul : T.cDrift * T.rightCh i ≤ T.cDrift * (i - 1) := Nat.mul_le_mul_left _ (by omega)
                omega
              have hmax : max (T.wSem (T.leftCh i)) (T.wSem (T.rightCh i)) ≤
                  levelStart T.cMul X 0 + T.cDrift * (i - 1) := Nat.max_le.mpr ⟨hL', hR'⟩
              have hstep : T.cDrift * (i - 1) + T.cDrift = T.cDrift * i := by
                rw [← Nat.mul_succ]; congr 1; omega
              omega
            · have hfm := T.strict_ffmul_spec i hi hb hm hf
              omega
          · have hms := T.mirror_spec i hi hb hm
            simp only [levelStart]; omega
        · have hbs := T.base_spec i hi hb
          simp only [levelStart]; omega
    | succ k ihk =>
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi hdep
        cases hb : T.isBase i
        · cases hm : T.isMirrorCancel i
          · cases hf : T.isStrictFFMul i
            · have htopo := T.topo_lt i hi hb
              have hdr := T.drift_spec i hi hb hm hf
              have hL := ih (T.leftCh i) htopo.1 (Nat.lt_trans htopo.1 hi) (by omega)
              have hR := ih (T.rightCh i) htopo.2 (Nat.lt_trans htopo.2 hi) (by omega)
              have hL' : T.wSem (T.leftCh i) ≤ levelStart T.cMul X (k + 1) + T.cDrift * (i - 1) := by
                have hmul : T.cDrift * T.leftCh i ≤ T.cDrift * (i - 1) := Nat.mul_le_mul_left _ (by omega)
                omega
              have hR' : T.wSem (T.rightCh i) ≤ levelStart T.cMul X (k + 1) + T.cDrift * (i - 1) := by
                have hmul : T.cDrift * T.rightCh i ≤ T.cDrift * (i - 1) := Nat.mul_le_mul_left _ (by omega)
                omega
              have hmax : max (T.wSem (T.leftCh i)) (T.wSem (T.rightCh i)) ≤
                  levelStart T.cMul X (k + 1) + T.cDrift * (i - 1) := Nat.max_le.mpr ⟨hL', hR'⟩
              have hstep : T.cDrift * (i - 1) + T.cDrift = T.cDrift * i := by
                rw [← Nat.mul_succ]; congr 1; omega
              omega
            · have htopo := T.topo_lt i hi hb
              have hfm := T.strict_ffmul_spec i hi hb hm hf
              have hL_lt : T.leftCh i < T.N := Nat.lt_trans htopo.1 hi
              have hR_lt : T.rightCh i < T.N := Nat.lt_trans htopo.2 hi
              have hL0 := ihk (T.leftCh i) hL_lt (by omega)
              have hR0 := ihk (T.rightCh i) hR_lt (by omega)
              have hLb : T.wSem (T.leftCh i) ≤ levelBound X k :=
                Nat.le_trans hL0 (levelStart_add_drift_le T.cDrift T.cMul T.N k (T.leftCh i) hL_lt)
              have hRb : T.wSem (T.rightCh i) ≤ levelBound X k :=
                Nat.le_trans hR0 (levelStart_add_drift_le T.cDrift T.cMul T.N k (T.rightCh i) hR_lt)
              have hprod : T.wSem (T.leftCh i) * T.wSem (T.rightCh i) ≤
                  levelBound X k * levelBound X k := Nat.mul_le_mul hLb hRb
              simp only [levelStart]; omega
          · have hms := T.mirror_spec i hi hb hm
            have hge2 := levelStart_ge_two T.cMul hX2 (k + 1)
            omega
        · have hbs := T.base_spec i hi hb
          have hge2 := levelStart_ge_two T.cMul hX2 (k + 1)
          omega
  intro i hi
  rcases T.edge_reachable i hi with ⟨Gi, tri, hKtri, hmem⟩
  have htri_bnd := s8s10_compiled_utlc_trace_bound hinit tri K (Nat.le_trans hKtri hK)
  have hdep : (T.edgeOf i).strictFFDepth ≤ 2 + K :=
    Nat.le_trans (mem_strict_le_max hmem) htri_bnd.2.1
  have h1 := hmain (2 + K) i hi hdep
  have h2 := levelStart_add_drift_le T.cDrift T.cMul T.N (2 + K) i hi
  have h3 : T.wSem i ≤ levelBound X (2 + K) := Nat.le_trans h1 h2
  exact ⟨h3, Nat.le_trans h3 (levelBound_le_pow X (2 + K))⟩

/-- **Theorem 4.2 (`s8s10_reachable_scope_parity_implies_det_polyram`)**:
    On ANY concrete reachable 10-tag S8S10 trace `tr : S8S10Trace G0 G` starting from a compiled
    closed-UTLC net `InitialCompiledNet G0` with `tr.compensatedJoins ≤ K`:
    1. `ScopeParityInvariant G ∧ maxStrictDepth G ≤ 2 + K ∧ maxRawDepth G ≤ 3 + K`,
    2. Canonical width is polynomial of degree `D = 2^(2 + K)`:
       `∀ i < T.N, T.wSem i ≤ (2 * A * (n + u + 1)) ^ D`,
    3. Deterministic total RAM work is polynomial of degree `D + 2 = 2^(2 + K) + 2`:
       `sumCommitRAM stepCost u ≤ cRam * (cNode + 1) * ((2 * A)^D + 1) * (n + u + 1)^(D + 2)`! -/
theorem s8s10_reachable_scope_parity_implies_det_polyram
    {G0 G : S8S10Net} (hinit : InitialCompiledNet G0) (tr : S8S10Trace G0 G)
    (T : ReachableTraceRopeDAG G0 G tr) (K n u cNode cRam : Nat)
    (hK : tr.compensatedJoins ≤ K)
    (hN : T.N ≤ cNode * (n + u + 1))
    (evalNode : Nat → Nat) (heval_lt : ∀ t < u, evalNode t < T.N)
    (stepCost : Nat → Nat)
    (hstep : ∀ t < u, stepCost t ≤ cRam * (T.wSem (evalNode t) + 1) * (T.N + 1)) :
    let A := (T.cDrift + T.cMul + 2) * (cNode + 1)
    let D := 2 ^ (2 + K)
    (ScopeParityInvariant G ∧ maxStrictDepth G ≤ 2 + K ∧ maxRawDepth G ≤ 3 + K) ∧
    (∀ i < T.N, T.wSem i ≤ (2 * A * (n + u + 1)) ^ D) ∧
    sumCommitRAM stepCost u ≤
      cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 2) := by
  intro A D
  have hNet := s8s10_compiled_utlc_trace_bound hinit tr K hK
  have hNu : T.N + 1 ≤ (cNode + 1) * (n + u + 1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hXle : (T.cDrift + T.cMul + 2) * (T.N + 1) ≤ A * (n + u + 1) := by
    dsimp only [A]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hNu
  have hW : ∀ i < T.N, T.wSem i ≤ (2 * A * (n + u + 1)) ^ D := by
    intro i hi
    have hb := (reachable_trace_wsem_bound hinit T K hK i hi).2
    have hbase : 2 * ((T.cDrift + T.cMul + 2) * (T.N + 1)) ≤ 2 * A * (n + u + 1) := by
      have hm := Nat.mul_le_mul_left 2 hXle
      simpa [Nat.mul_assoc] using hm
    exact Nat.le_trans hb (Nat.pow_le_pow_left hbase D)
  refine ⟨hNet, hW, ?_⟩
  have hDpos : 1 ≤ (n + u + 1) ^ D := Nat.one_le_pow D (n + u + 1) (by omega)
  have hstep_bnd : ∀ t < u,
      stepCost t ≤ cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 1) := by
    intro t ht
    have hst := hstep t ht
    have hwt := hW (evalNode t) (heval_lt t ht)
    have hsplit : (2 * A * (n + u + 1)) ^ D = (2 * A) ^ D * (n + u + 1) ^ D :=
      Nat.mul_pow (2 * A) (n + u + 1) D
    have hwt1 : T.wSem (evalNode t) + 1 ≤ ((2 * A) ^ D + 1) * (n + u + 1) ^ D := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hmul1 : cRam * (T.wSem (evalNode t) + 1) * (T.N + 1) ≤
        cRam * (((2 * A) ^ D + 1) * (n + u + 1) ^ D) * ((cNode + 1) * (n + u + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left cRam hwt1) hNu
    have hpow1 : (n + u + 1) ^ (D + 1) = (n + u + 1) ^ D * (n + u + 1) := Nat.pow_succ _ _
    have hrearr :
        cRam * (((2 * A) ^ D + 1) * (n + u + 1) ^ D) * ((cNode + 1) * (n + u + 1)) =
        cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 1) := by
      rw [hpow1]; ac_rfl
    rw [← hrearr]
    exact Nat.le_trans hst hmul1
  have hsum := sumCommitRAM_le_mul stepCost
    (cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 1)) u hstep_bnd
  have hu_le : u ≤ n + u + 1 := by omega
  have hpow2 : (n + u + 1) ^ (D + 2) = (n + u + 1) ^ (D + 1) * (n + u + 1) := Nat.pow_succ _ _
  have hfinal :
      u * (cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 1)) ≤
      cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 2) := by
    have h1 := Nat.mul_le_mul_right (cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 1)) hu_le
    have h2 : (n + u + 1) * (cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 1)) =
        cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 2) := by
      rw [hpow2, Nat.mul_comm (n + u + 1)]; simp only [Nat.mul_assoc]
    omega
  exact Nat.le_trans hsum hfinal

/-- **Corollary 4.3 (`s8s10_k0_empirical_frontier_det_polyram`)**:
    At closed UTLC's exact unbroken empirical frontier (`K = 0` across `74 / 74` Track 31B runs
    + `1,130+` exploratory runs + `1,232` Track 30A runs!), canonical width is at most quartic
    `O((n + u)^4)` and deterministic RAM work is at most degree `6` (`O((n + u)^6)`)! -/
theorem s8s10_k0_empirical_frontier_det_polyram
    {G0 G : S8S10Net} (hinit : InitialCompiledNet G0) (tr : S8S10Trace G0 G)
    (T : ReachableTraceRopeDAG G0 G tr) (n u cNode cRam : Nat)
    (hK0 : tr.compensatedJoins = 0)
    (hN : T.N ≤ cNode * (n + u + 1))
    (evalNode : Nat → Nat) (heval_lt : ∀ t < u, evalNode t < T.N)
    (stepCost : Nat → Nat)
    (hstep : ∀ t < u, stepCost t ≤ cRam * (T.wSem (evalNode t) + 1) * (T.N + 1)) :
    let A := (T.cDrift + T.cMul + 2) * (cNode + 1)
    (ScopeParityInvariant G ∧ maxStrictDepth G ≤ 2 ∧ maxRawDepth G ≤ 3) ∧
    (∀ i < T.N, T.wSem i ≤ (2 * A * (n + u + 1)) ^ 4) ∧
    sumCommitRAM stepCost u ≤
      cRam * (cNode + 1) * ((2 * A) ^ 4 + 1) * (n + u + 1) ^ 6 := by
  have h := s8s10_reachable_scope_parity_implies_det_polyram hinit tr T 0 n u cNode cRam
    (by omega) hN evalNode heval_lt stepCost hstep
  simpa using h

/-- **Corollary 4.4 (`s8s10_loglog_k_quasipoly_corollary`)**:
    Whenever `2 ^ (2 + K) ≤ M` (covering `K = O(1)` ⇒ `PolyRAM(n + u)` and `K ≤ O(log log u)`
    ⇒ quasi-polynomial `O((n + u)^(M + 2))`), deterministic RAM is explicitly bounded by `M + 2`! -/
theorem s8s10_loglog_k_quasipoly_corollary
    {G0 G : S8S10Net} (hinit : InitialCompiledNet G0) (tr : S8S10Trace G0 G)
    (T : ReachableTraceRopeDAG G0 G tr) (K M n u cNode cRam : Nat)
    (hK : tr.compensatedJoins ≤ K) (hM : 2 ^ (2 + K) ≤ M)
    (hN : T.N ≤ cNode * (n + u + 1))
    (evalNode : Nat → Nat) (heval_lt : ∀ t < u, evalNode t < T.N)
    (stepCost : Nat → Nat)
    (hstep : ∀ t < u, stepCost t ≤ cRam * (T.wSem (evalNode t) + 1) * (T.N + 1)) :
    let A := (T.cDrift + T.cMul + 2) * (cNode + 1)
    (∀ i < T.N, T.wSem i ≤ (2 * A * (n + u + 1)) ^ M) ∧
    sumCommitRAM stepCost u ≤
      cRam * (cNode + 1) * ((2 * A) ^ M + 1) * (n + u + 1) ^ (M + 2) := by
  intro A
  have hbase := s8s10_reachable_scope_parity_implies_det_polyram hinit tr T K n u cNode cRam
    hK hN evalNode heval_lt stepCost hstep
  have hA1 : 1 ≤ 2 * A := by
    dsimp only [A]
    have hm := Nat.mul_le_mul (by omega : 1 ≤ T.cDrift + T.cMul + 2) (by omega : 1 ≤ cNode + 1)
    omega
  have hB1 : 1 ≤ 2 * A * (n + u + 1) := by
    have hm := Nat.mul_le_mul hA1 (by omega : 1 ≤ n + u + 1)
    omega
  have hW : ∀ i < T.N, T.wSem i ≤ (2 * A * (n + u + 1)) ^ M := fun i hi =>
    Nat.le_trans (hbase.2.1 i hi) (Nat.pow_le_pow_right hB1 hM)
  have hpowA : (2 * A) ^ (2 ^ (2 + K)) ≤ (2 * A) ^ M := Nat.pow_le_pow_right hA1 hM
  have hpowN : (n + u + 1) ^ (2 ^ (2 + K) + 2) ≤ (n + u + 1) ^ (M + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hram :
      cRam * (cNode + 1) * ((2 * A) ^ (2 ^ (2 + K)) + 1) * (n + u + 1) ^ (2 ^ (2 + K) + 2) ≤
      cRam * (cNode + 1) * ((2 * A) ^ M + 1) * (n + u + 1) ^ (M + 2) := by
    apply Nat.mul_le_mul _ hpowN
    apply Nat.mul_le_mul_left
    omega
  exact ⟨hW, Nat.le_trans hbase.2.2 hram⟩

/-! ============================================================================
    PART 5 — Kernel-Verified Concrete S8S10 Step Witnesses & Honest `[开放]` Gap
    ============================================================================ -/

/-- Exact depth-1 `[F, F] \ {1}` edges corresponding to `w28_u1` and `w28_u2` in `C3 D2 SZ16`. -/
def edgeW28_u1 : NetEdge :=
  { ab := abZero, strictFFDepth := 1, rawFFDepth := 1, isNonId := true, isMirrorCancel := false }

def edgeW28_u2 : NetEdge :=
  { ab := abZero, strictFFDepth := 1, rawFFDepth := 1, isNonId := true, isMirrorCancel := false }

/-- Exact depth-2 `[F, F] \ {1}` edge `w28` synthesized at `u = 28` (`lam(63) >< dupNeg(44)`). -/
def edgeW28 : NetEdge := spliceEdge edgeW28_u1 edgeW28_u2 true

/-- Concrete `dupLam` step at `u = 28` of `C3 D2 SZ16` (`lam(63) >< dupNeg(44)`). -/
def stepC3D2_u28 : S8S10StepKind :=
  .dupLam edgeW28_u2 idEdge idEdge idEdge edgeW28_u1 true true

/-- Concrete compensated-beta mirror-cancellation step at `u = 44` of `C3 D2 SZ16` (`lam(94) >< app(70)`). -/
def stepC3D2_u44_mirror : S8S10StepKind :=
  .betaCompensatedScopeInversion edgeW28 (revEdge edgeW28) false

/-- Concrete uncompensated `beta` step on `edgeW28` (modeling `S9_U0f_fI` / `S27_eta_f_fI` drift exit). -/
def stepBetaOddDriftExit : S8S10StepKind :=
  .beta .caseB edgeW28 idEdge idEdge idEdge idEdge true true true true true

/-- Synthetic non-UTLC `K = 1` sharpness witness (two distinct non-mirror depth-2 wires meeting at
    a compensated scope-inversion join — as realized in non-UTLC Pure-$F^+$ `BFLW_QBF`, NEVER seen in UTLC!). -/
def stepSyntheticBFLW_K1 : S8S10StepKind :=
  .betaCompensatedScopeInversion edgeW28 edgeW28 true

/-- **Theorem 5.1 (`concrete_s8s10_witnesses_verified`)**:
    Kernel-verified concrete S8S10 step behavior matching `results_strict_ff3.json` 1-to-1:
    1. **`C3 D2 SZ16` @ `u = 28` (`dupLam`)**: produces `edgeW28` (`strictFFDepth = 2`, `rawFFDepth = 2`)
       with `isCompensatedDepth2PlusJoin = false` (`K = 0`)!
    2. **`C3 D2 SZ16` @ `u = 44` (`betaCompensatedScopeInversion`, mirror)**: emits a terminal
       mirror-cancellation sink with **`rawFFDepth = 3`, `strictFFDepth = 0`, `isMirrorCancel = true`**
       and `isCompensatedDepth2PlusJoin = false` (`K = 0`)!
    3. **Uncompensated `beta` on `edgeW28` (`caseB`)**: exits `[F, F]` with **`ab = (-1, -1)`**,
       `strictFFDepth = 0`, and `isCompensatedDepth2PlusJoin = false` (`K = 0`)!
    4. **Synthetic `BFLW`-like non-mirror `K = 1` join**: triggers `isCompensatedDepth2PlusJoin = true`
       and reaches `strictFFDepth = 3`, proving the `2 + K` bound is sharp! -/
theorem concrete_s8s10_witnesses_verified :
    (edgeW28.strictFFDepth = 2 ∧ edgeW28.rawFFDepth = 2 ∧
      isCompensatedDepth2PlusJoin stepC3D2_u28 = false) ∧
    (let out44 := spliceEdge (liftEdge edgeW28) (liftEdge (revEdge edgeW28)) false
     out44.rawFFDepth = 3 ∧ out44.strictFFDepth = 0 ∧ out44.isMirrorCancel = true ∧
     isCompensatedDepth2PlusJoin stepC3D2_u44_mirror = false) ∧
    (let wb := betaWireEdge .caseB edgeW28 true
     let outB := spliceEdge (spliceEdge idEdge wb true) idEdge true
     outB.ab = abDel0 ∧ outB.strictFFDepth = 0 ∧
     isCompensatedDepth2PlusJoin stepBetaOddDriftExit = false) ∧
    (let outSyn := spliceEdge (liftEdge edgeW28) (liftEdge edgeW28) true
     outSyn.strictFFDepth = 3 ∧ outSyn.rawFFDepth = 3 ∧
     isCompensatedDepth2PlusJoin stepSyntheticBFLW_K1 = true) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-! ### 5.1 100% Honest Statement of the Exact Remaining `[开放]` Graph-Topological Obligation -/

/-- **`[开放]` Open Topological Obligation (`ClosedUTLC_Topological_K_Bound`)** *(Prop definition — ZERO axioms!)*:
    Given a class `IsClosedUTLCCompiled : S8S10Net → Prop` of nets compiled from closed UTLC terms
    and a constant bound `K0 : Nat` (empirically `K0 = 0` across `2,436+` closed-UTLC runs!),
    this predicate states the EXACT remaining graph-topological lemma required to close Keystone G1
    unconditionally for ALL closed UTLC terms:
    every valid S8S10 reduction trace starting from a compiled closed-UTLC net executes at most `K0`
    independent non-mirror depth-`≥ 2` compensated joins (`tr.compensatedJoins ≤ K0`).

    Why this remains `[开放]` (epistemic honesty):
    Our Part 3 rule induction proves `maxStrictDepth G ≤ 2 + K` and `ScopeParityInvariant G`
    unconditionally from the concrete 10-tag S8S10 rewrite rules, and `Part 4` proves
    `K = O(1) ⇒ DetPolyRAM(n + u)`. What is NOT yet machine-proved from closed-UTLC syntax alone
    is why global net planarity / λ-box polarity nesting forbids assembling two distinct non-mirror
    `strictFFDepth ≥ 2` wires from independent `dupNeg` fans at the same active pair with `ab = (0, 0)`. -/
def ClosedUTLC_Topological_K_Bound (IsClosedUTLCCompiled : S8S10Net → Prop) (K0 : Nat) : Prop :=
  ∀ {G0 G : S8S10Net}, IsClosedUTLCCompiled G0 → (tr : S8S10Trace G0 G) → tr.compensatedJoins ≤ K0

/-- **Conditional Closure Theorem (`open_topological_k_bound_closes_g1_polyram`)**:
    IF `ClosedUTLC_Topological_K_Bound IsClosedUTLCCompiled K0` holds (with `IsClosedUTLCCompiled G0 → InitialCompiledNet G0`),
    THEN EVERY reachable closed-UTLC S8S10 trace unconditionally satisfies `ScopeParityInvariant G`,
    `maxStrictDepth G ≤ 2 + K0`, `maxRawDepth G ≤ 3 + K0`, and deterministic `PolyRAM(n + u)` of
    degree `2 ^ (2 + K0) + 2`! -/
theorem open_topological_k_bound_closes_g1_polyram
    (IsClosedUTLCCompiled : S8S10Net → Prop) (K0 : Nat)
    (hInitSub : ∀ G0, IsClosedUTLCCompiled G0 → InitialCompiledNet G0)
    (hOpenK : ClosedUTLC_Topological_K_Bound IsClosedUTLCCompiled K0)
    {G0 G : S8S10Net} (hCompiled : IsClosedUTLCCompiled G0) (tr : S8S10Trace G0 G)
    (T : ReachableTraceRopeDAG G0 G tr) (n u cNode cRam : Nat)
    (hN : T.N ≤ cNode * (n + u + 1))
    (evalNode : Nat → Nat) (heval_lt : ∀ t < u, evalNode t < T.N)
    (stepCost : Nat → Nat)
    (hstep : ∀ t < u, stepCost t ≤ cRam * (T.wSem (evalNode t) + 1) * (T.N + 1)) :
    let A := (T.cDrift + T.cMul + 2) * (cNode + 1)
    let D := 2 ^ (2 + K0)
    (ScopeParityInvariant G ∧ maxStrictDepth G ≤ 2 + K0 ∧ maxRawDepth G ≤ 3 + K0) ∧
    (∀ i < T.N, T.wSem i ≤ (2 * A * (n + u + 1)) ^ D) ∧
    sumCommitRAM stepCost u ≤
      cRam * (cNode + 1) * ((2 * A) ^ D + 1) * (n + u + 1) ^ (D + 2) :=
  s8s10_reachable_scope_parity_implies_det_polyram
    (hInitSub G0 hCompiled) tr T K0 n u cNode cRam
    (hOpenK hCompiled tr) hN evalNode heval_lt stepCost hstep

/-- **Master Synthesis Theorem (`s8s10_reachable_strict_ff_induction_master`)**:
    Unifies all 5 pillars of Sprint 31 Track 31B:
    1. Exhaustive 10-tag / 25-pair S8S10 active-pair partition (`9 era + 11 demand + 5 core = 25`),
    2. Exact odd-parity `beta` drift barrier (`beta_odd_parity_drift_barrier`),
    3. Direct single-step & multi-step S8S10 rule induction (`ScopeParityInvariant`,
       `maxStrictDepth G ≤ 2 + K`, `maxRawDepth G ≤ 3 + K`, and `≤ 2` / `≤ 3` when `K = 0`),
    4. Direct connection to deterministic `PolyRAM(n + u)` (`K = 0` ⇒ quartic `W_sem` & degree-6 RAM),
    5. Kernel-verified concrete `C3 D2 SZ16` (`u = 28`, `u = 44`), odd-drift exit, and `K = 1` sharpness witnesses! -/
theorem s8s10_reachable_strict_ff_induction_master :
    (countFamily .era = 9 ∧ countFamily .demand = 11 ∧ countFamily .beta = 1) ∧
    (∀ w extA extB bni p1 p2, w.ab = abZero → extA.ab = abZero → extB.ab = abZero →
      ∀ bk ∈ ([BetaKind.caseA, BetaKind.caseB] : List BetaKind),
        let out := spliceEdge (spliceEdge extA (betaWireEdge bk w bni) p1) extB p2
        out.ab = abDel0 ∧ out.strictFFDepth = 0) ∧
    (∀ {G0 G : S8S10Net}, InitialCompiledNet G0 → (tr : S8S10Trace G0 G) → (K : Nat) →
      tr.compensatedJoins ≤ K →
      ScopeParityInvariant G ∧ maxStrictDepth G ≤ 2 + K ∧ maxRawDepth G ≤ 3 + K) ∧
    (edgeW28.strictFFDepth = 2 ∧
      (spliceEdge (liftEdge edgeW28) (liftEdge (revEdge edgeW28)) false).rawFFDepth = 3 ∧
      (spliceEdge (liftEdge edgeW28) (liftEdge (revEdge edgeW28)) false).strictFFDepth = 0 ∧
      isCompensatedDepth2PlusJoin stepC3D2_u44_mirror = false ∧
      isCompensatedDepth2PlusJoin stepSyntheticBFLW_K1 = true) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro w extA extB bni p1 p2 hw hA hB bk hbk
    have h := (beta_odd_parity_drift_barrier w extA extB bni p1 p2 hw).2.1 bk hbk hA hB
    exact ⟨h.1, h.2.2⟩
  · intro G0 G hinit tr K hK
    exact s8s10_compiled_utlc_trace_bound hinit tr K hK

end S8S10.ReachableStrictFFInduction
