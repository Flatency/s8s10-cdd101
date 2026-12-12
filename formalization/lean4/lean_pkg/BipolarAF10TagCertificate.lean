/-!
# Complete 10-Tag Bipolar Absorbing-Fusion `PrefixCostCertificate` (`(4, 6, 21)`)

Self-contained, zero-`sorry`, zero-axiom Lean 4.24.0 formalization of the complete
10-tag S8S10 polarized absorbing-fusion rule table (all 6 silent rule families S1–S6
and all 26 native commit rule families C1–C26) and its exact minimum amortized
potential certificate `(w_pure = 4, w_two = 6, rate = 21)`.

## Alignment with `s8s10-bookkeeping`
- `Polarity`, `Tag10`, `Tag10.principal`, `Tag10.aux` match `S8S10/Interaction.lean` verbatim.
- All 26 `(pos_tag, neg_tag, same)` commit rule families match `S8S10/Native.lean` (`nativeRhs`).
- The local step inequality `1 + born + phi_after ≤ phi_before + commitCredit` matches
  `S8S10.PrefixCost.Certificate` (`S8S10/PrefixCostCertificate.lean`).

## Main Machine-Checked Theorems
1. `commitRule_complete`: Every polarized `(pos, neg, same)` pair from `Tag10` is covered
   by an explicit rule family in C1–C26.
2. `silent_potential_drop`: Every silent step (S1–S6) obeys both `1 + born + phi_after ≤ phi_before`
   and the exact sharp drop `phi_after + 2 ≤ phi_before` at `(w_pure = 4, w_two = 6)`.
3. `commit_potential_bound`: Every native commit (C1–C26, for all accumulator occupancy masks)
   obeys `1 + born + phi_after ≤ phi_before + 21`.
4. `weights_4_6_21_unique_min`: `(w_pure = 4, w_two = 6, rate = 21)` is the EXACT
   componentwise minimum across all `w_pure, w_two, rate : Nat` satisfying S1–S6 and C1–C26.
5. `trace_work_linear`: By induction on any finite trace of silent + commit steps,
   `total_work + phi_end ≤ phi_init + 21 * num_commits` (plus `prefix_work_linear_5n_21u`
   and `no_infinite_silent_segment`).
6. `silent_steps_bound_14u` & `silent_steps_bound_8u_allLAPP`: Dormant-aware potential
   proves `num_silent ≤ 14 * num_commits` for arbitrary placement `A` and
   `num_silent ≤ 8 * num_commits` for pre-absorbed `allLAPP`.
-/

namespace S8S10.BipolarAF10Tag

/-! ## 1. Exact 10-Tag S8S10 Polarized Signature & Bipolar Cell Model -/

inductive Polarity where
  | pos
  | neg
  deriving Repr, DecidableEq, Inhabited

def Polarity.flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

@[simp] theorem Polarity.flip_flip (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

/-- The exact 10 S8S10 native tags matching `S8S10/Interaction.lean`. -/
inductive Tag10 where
  | lam | app | lapp | frc | nfrcNeg | nfrcPos | eraNeg | eraPos | dupNeg | dupPos
  deriving Repr, DecidableEq, Inhabited

/-- Principal port polarity (slot 0), matching `S8S10.Tag.principal`. -/
def Tag10.principal : Tag10 → Polarity
  | .lam | .lapp | .nfrcPos | .eraPos | .dupPos => .pos
  | .app | .frc  | .nfrcNeg | .eraNeg | .dupNeg => .neg

/-- Auxiliary port polarities in physical slot order, matching `S8S10.Tag.aux`. -/
def Tag10.aux : Tag10 → List Polarity
  | .lam              => [.pos, .neg]
  | .app              => [.neg, .pos]
  | .lapp | .dupPos   => [.neg, .neg]
  | .frc  | .nfrcNeg  => [.pos]
  | .nfrcPos          => [.neg]
  | .eraNeg | .eraPos => []
  | .dupNeg           => [.pos, .pos]

def Tag10.arity (t : Tag10) : Nat := t.aux.length

def Tag10.isEra : Tag10 → Bool
  | .eraPos | .eraNeg => true
  | _                 => false

def Tag10.isLevelBearing : Tag10 → Bool
  | .lam | .app | .lapp | .dupPos | .dupNeg => true
  | .frc | .nfrcNeg | .nfrcPos | .eraNeg | .eraPos => false

/-- Number of binder-tree auxiliary ports capable of holding a dormant initial `M-`:
    `lam.1` (binder port, 1 slot) and `dupNeg.1/2` (fan branches, 2 slots). -/
def Tag10.dormantSlots : Tag10 → Nat
  | .lam    => 1
  | .dupNeg => 2
  | _       => 0

/-- A cell in the bipolar absorbing-fusion machine:
    - `core tag accs`: native node with per-aux-port accumulator occupancy flags (`accs.length = tag.arity`).
    - `pureMgr orient`: one-sided manager `M(orient)[fwd, ε]` (weight `wPure = 4`).
    - `twoMgr orient`: two-sided manager `M(orient)[fwd, bwd]` (weight `wTwo = 6`). -/
inductive BipolarCell where
  | core    (tag : Tag10) (accs : List Bool)
  | pureMgr (orient : Polarity)
  | twoMgr  (orient : Polarity)
  deriving Repr, DecidableEq, Inhabited

def BipolarCell.principal : BipolarCell → Polarity
  | .core tag _    => tag.principal
  | .pureMgr s     => s
  | .twoMgr s      => s

def BipolarCell.aux : BipolarCell → List Polarity
  | .core tag _    => tag.aux
  | .pureMgr s     => [s.flip]
  | .twoMgr s      => [s.flip]

/-- Parametric potential weight of a single cell (`core = 0`, `pureMgr = wPure`, `twoMgr = wTwo`). -/
def cellPotential (wPure wTwo : Nat) : BipolarCell → Nat
  | .core _ _  => 0
  | .pureMgr _ => wPure
  | .twoMgr _  => wTwo

/-- Standard `(wPure = 4, wTwo = 6)` potential weight. -/
def cellPhi : BipolarCell → Nat := cellPotential 4 6

@[simp] theorem cellPhi_core (t : Tag10) (accs : List Bool) : cellPhi (.core t accs) = 0 := rfl
@[simp] theorem cellPhi_pure (s : Polarity) : cellPhi (.pureMgr s) = 4 := rfl
@[simp] theorem cellPhi_two  (s : Polarity) : cellPhi (.twoMgr s)  = 6 := rfl

/-! ## 2. Manager Fusion Arithmetic & Potential Helpers -/

/-- Manager category emitted on a single wire after fusion. -/
inductive MgrKind where
  | none
  | pure
  | two
  deriving Repr, DecidableEq, Inhabited

def MgrKind.born : MgrKind → Nat
  | .none => 0
  | .pure => 1
  | .two  => 1

def MgrKind.pureCount : MgrKind → Nat
  | .pure => 1
  | _     => 0

def MgrKind.twoCount : MgrKind → Nat
  | .two  => 1
  | _     => 0

def MgrKind.phi (wPure wTwo : Nat) : MgrKind → Nat
  | .none => 0
  | .pure => wPure
  | .two  => wTwo

/-- Exact fusion of two opposing accumulator flags `(leftNonEmpty, rightNonEmpty)` on a wire:
    - both empty → `none` (0 managers)
    - exactly one non-empty → `pure` (1 pure manager)
    - both non-empty → `two` (1 two-sided manager) -/
def fuseFlags (l r : Bool) : MgrKind :=
  match l, r with
  | false, false => .none
  | true,  false => .pure
  | false, true  => .pure
  | true,  true  => .two

def pureOfFlag (b : Bool) : MgrKind :=
  if b then .pure else .none

theorem fuseFlags_bound (wPure wTwo : Nat) (hMono : wPure ≤ wTwo) (l r : Bool) :
    (fuseFlags l r).born ≤ 1 ∧ (fuseFlags l r).phi wPure wTwo ≤ wTwo := by
  cases l <;> cases r <;> simp [fuseFlags, MgrKind.born, MgrKind.phi] <;> omega

theorem pureOfFlag_bound (wPure wTwo : Nat) (b : Bool) :
    (pureOfFlag b).born ≤ 1 ∧ (pureOfFlag b).phi wPure wTwo ≤ wPure := by
  cases b <;> simp [pureOfFlag, MgrKind.born, MgrKind.phi]

/-- Input manager polarity kind (always non-empty: either `pure` or `two`). -/
inductive InputMgr where
  | pure
  | two
  deriving Repr, DecidableEq, Inhabited

def InputMgr.pureCount : InputMgr → Nat
  | .pure => 1
  | .two  => 0

def InputMgr.twoCount : InputMgr → Nat
  | .pure => 0
  | .two  => 1

def InputMgr.phi (wPure wTwo : Nat) : InputMgr → Nat
  | .pure => wPure
  | .two  => wTwo

/-- Local step delta record summarizing input/output managers and released dormant count. -/
structure LocalDelta where
  inPure          : Nat
  inTwo           : Nat
  outPure         : Nat
  outTwo          : Nat
  isCommit        : Bool
  releasedDormant : Nat
  deriving Repr, DecidableEq, Inhabited

def LocalDelta.born (d : LocalDelta) : Nat := d.outPure + d.outTwo

def LocalDelta.phiIn (wPure wTwo : Nat) (d : LocalDelta) : Nat :=
  wPure * d.inPure + wTwo * d.inTwo

def LocalDelta.phiOut (wPure wTwo : Nat) (d : LocalDelta) : Nat :=
  wPure * d.outPure + wTwo * d.outTwo

/-! ## 3. Complete Inductive Schema for All 6 Silent Rule Families (S1–S6) -/

/-- Exact inductive enumeration of all 6 silent rule families (S1–S6):
    - `s1`: `M+[fwd, ε] >< Core_neg` (all 5 neg tags) → absorbs `fwd`, emits 0 managers.
    - `s2`: `Core_pos >< M-[fwd, ε]` (all 5 pos tags) → absorbs `fwd`, emits 0 managers.
    - `s3_posEra`: `eraPos >< M-[fwd, bwd]` → `eraPos` swallows both `fwd` and `bwd`, 0 managers.
    - `s3_negEra`: `M+[fwd, bwd] >< eraNeg` → `eraNeg` swallows both `fwd` and `bwd`, 0 managers.
    - `s4`: `M+[fwd, bwd] >< Core_neg` (`tag ≠ eraNeg`) → absorbs `fwd`, emits 1 pure `M-[bwd, ε]`.
    - `s5`: `Core_pos >< M-[fwd, bwd]` (`tag ≠ eraPos`) → absorbs `fwd`, emits 1 pure `M+[bwd, ε]`.
    - `s6`: `M+[fwd_a, bwd_a] >< M-[fwd_b, bwd_b]` → crosses and fuses into `out : MgrKind`
      (`none`, `pure`, or `two`). -/
inductive SilentRule where
  | s1        (negTag : Tag10) (hNeg : negTag.principal = .neg)
  | s2        (posTag : Tag10) (hPos : posTag.principal = .pos)
  | s3_posEra
  | s3_negEra
  | s4        (negTag : Tag10) (hNeg : negTag.principal = .neg) (hNonEra : negTag.isEra = false)
  | s5        (posTag : Tag10) (hPos : posTag.principal = .pos) (hNonEra : posTag.isEra = false)
  | s6        (mPos mNeg : InputMgr) (out : MgrKind)

/-- Exact manager accounting delta of every silent rule in S1–S6.
    Note: no silent step can ever destroy or rotate a core cell's auxiliary ports,
    so `releasedDormant = 0` unconditionally. -/
def SilentRule.delta : SilentRule → LocalDelta
  | .s1 _ _        => ⟨1, 0, 0, 0, false, 0⟩
  | .s2 _ _        => ⟨1, 0, 0, 0, false, 0⟩
  | .s3_posEra     => ⟨0, 1, 0, 0, false, 0⟩
  | .s3_negEra     => ⟨0, 1, 0, 0, false, 0⟩
  | .s4 _ _ _      => ⟨0, 1, 1, 0, false, 0⟩
  | .s5 _ _ _      => ⟨0, 1, 1, 0, false, 0⟩
  | .s6 mP mN out  =>
    ⟨mP.pureCount + mN.pureCount, mP.twoCount + mN.twoCount,
     out.pureCount, out.twoCount, false, 0⟩

/-- **Theorem (`silent_potential_drop`):**
    At `(w_pure = 4, w_two = 6)`, EVERY silent transition in S1–S6 satisfies:
    1. Exact `PrefixCost.Certificate` step inequality: `1 + born + phi_out ≤ phi_in`.
    2. Exact sharp potential drop: `phi_out + 2 ≤ phi_in` (used for the `14u` / `8u` bounds). -/
theorem silent_potential_drop (r : SilentRule) :
    let d := r.delta
    (1 + d.born + d.phiOut 4 6 ≤ d.phiIn 4 6) ∧
    (d.phiOut 4 6 + 2 ≤ d.phiIn 4 6) := by
  cases r with
  | s1 _ _ =>
    simp [SilentRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut]
  | s2 _ _ =>
    simp [SilentRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut]
  | s3_posEra =>
    simp [SilentRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut]
  | s3_negEra =>
    simp [SilentRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut]
  | s4 _ _ _ =>
    simp [SilentRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut]
  | s5 _ _ _ =>
    simp [SilentRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut]
  | s6 mP mN out =>
    cases mP <;> cases mN <;> cases out <;>
      simp [SilentRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut,
            InputMgr.pureCount, InputMgr.twoCount, MgrKind.pureCount, MgrKind.twoCount]

/-! ## 4. Complete Inductive Schema for All 26 Native Commit Rule Families (C1–C26) -/

/-- Exact enumeration of all 26 native commit rule families (C1–C26) matching `S8S10/Native.lean`.
    Every constructor carries the exact boolean occupancy flags of the participating core
    accumulators (`a0, a1` for positive aux ports; `b0, b1` for negative aux ports),
    determining the exact emitted pure/two-sided managers. -/
inductive CommitRule where
  -- C1–C5: `eraPos >< b` (all 5 neg tags; discards `b`'s accumulators, 0 managers born)
  | c1_eraPos_app
  | c2_eraPos_frc
  | c3_eraPos_nfrcNeg
  | c4_eraPos_eraNeg
  | c5_eraPos_dupNeg
  -- C6–C9: `a >< eraNeg` (4 remaining pos tags; discards `a`'s accumulators, 0 managers born)
  | c6_lam_eraNeg
  | c7_lapp_eraNeg
  | c8_nfrcPos_eraNeg
  | c9_dupPos_eraNeg
  -- C10–C12: `lapp >< c` (`rotate c`; inherits `a0` and `b_accs`; emits ≤ 1 pure `M-[a1]` on pin 1)
  | c10_lapp_app     (a1 : Bool)
  | c11_lapp_frc     (a1 : Bool)
  | c12_lapp_nfrcNeg (a1 : Bool)
  -- C13: `lam >< frc` (inherits `[a0, a1]`; emits ≤ 1 pure `M+[b0]` on pin 2)
  | c13_lam_frc      (b0 : Bool)
  -- C14: `nfrcPos >< nfrcNeg` (`annihilate 1`; fuses `(a0, b0)` on pin 0 -- pin 1)
  | c14_nfrc_ann     (a0 b0 : Bool)
  -- C15: `nfrcPos >< frc` (`spread`; emits ≤ 2 pure managers on `(a0, b0)`)
  | c15_nfrcPos_frc  (a0 b0 : Bool)
  -- C16: `lam >< app` (β, `annihilate 2`; fuses `(a0, b0)` and `(a1, b1)`)
  | c16_lam_app      (a0 a1 b0 b1 : Bool)
  -- C17: `dupPos >< dupNeg` (ANN, `same = true`, `annihilate 2`; fuses `(a0, b0)` and `(a1, b1)`)
  | c17_dup_ann      (a0 a1 b0 b1 : Bool)
  -- C18–C22: 3-aux `spread` rules (emits ≤ 3 pure managers)
  | c18_dupPos_frc     (a0 a1 b0 : Bool)
  | c19_dupPos_nfrcNeg (a0 a1 b0 : Bool)
  | c20_nfrcPos_dupNeg (a0 b0 b1 : Bool)
  | c21_lam_nfrcNeg    (a0 a1 b0 : Bool)
  | c22_nfrcPos_app    (a0 b0 b1 : Bool)
  -- C23–C26: 4-aux `spread` rules (emits ≤ 4 pure managers)
  | c23_dup_comm       (a0 a1 b0 b1 : Bool)
  | c24_dupPos_app     (a0 a1 b0 b1 : Bool)
  | c25_lam_dupNeg     (a0 a1 b0 b1 : Bool)
  | c26_lapp_dupNeg    (a0 a1 b0 b1 : Bool)
  deriving Repr, DecidableEq

/-- Positive native tag of each commit rule in C1–C26. -/
def CommitRule.posTag : CommitRule → Tag10
  | .c1_eraPos_app | .c2_eraPos_frc | .c3_eraPos_nfrcNeg
  | .c4_eraPos_eraNeg | .c5_eraPos_dupNeg => .eraPos
  | .c6_lam_eraNeg | .c13_lam_frc _ | .c16_lam_app _ _ _ _
  | .c21_lam_nfrcNeg _ _ _ | .c25_lam_dupNeg _ _ _ _ => .lam
  | .c7_lapp_eraNeg | .c10_lapp_app _ | .c11_lapp_frc _
  | .c12_lapp_nfrcNeg _ | .c26_lapp_dupNeg _ _ _ _ => .lapp
  | .c8_nfrcPos_eraNeg | .c14_nfrc_ann _ _ | .c15_nfrcPos_frc _ _
  | .c20_nfrcPos_dupNeg _ _ _ | .c22_nfrcPos_app _ _ _ => .nfrcPos
  | .c9_dupPos_eraNeg | .c17_dup_ann _ _ _ _ | .c18_dupPos_frc _ _ _
  | .c19_dupPos_nfrcNeg _ _ _ | .c23_dup_comm _ _ _ _ | .c24_dupPos_app _ _ _ _ => .dupPos

/-- Negative native tag of each commit rule in C1–C26. -/
def CommitRule.negTag : CommitRule → Tag10
  | .c1_eraPos_app | .c10_lapp_app _ | .c16_lam_app _ _ _ _
  | .c22_nfrcPos_app _ _ _ | .c24_dupPos_app _ _ _ _ => .app
  | .c2_eraPos_frc | .c11_lapp_frc _ | .c13_lam_frc _
  | .c15_nfrcPos_frc _ _ | .c18_dupPos_frc _ _ _ => .frc
  | .c3_eraPos_nfrcNeg | .c12_lapp_nfrcNeg _ | .c14_nfrc_ann _ _
  | .c19_dupPos_nfrcNeg _ _ _ | .c21_lam_nfrcNeg _ _ _ => .nfrcNeg
  | .c4_eraPos_eraNeg | .c6_lam_eraNeg | .c7_lapp_eraNeg
  | .c8_nfrcPos_eraNeg | .c9_dupPos_eraNeg => .eraNeg
  | .c5_eraPos_dupNeg | .c17_dup_ann _ _ _ _ | .c20_nfrcPos_dupNeg _ _ _
  | .c23_dup_comm _ _ _ _ | .c25_lam_dupNeg _ _ _ _ | .c26_lapp_dupNeg _ _ _ _ => .dupNeg

/-- `pairing` bit matching `S8S10/Machine.lean`'s `actionOf`: `some true` for ANN (`c17`),
    `some false` for COMM (`c23`), `none` for all other 24 families. -/
def CommitRule.pairing : CommitRule → Option Bool
  | .c17_dup_ann _ _ _ _  => some true
  | .c23_dup_comm _ _ _ _ => some false
  | _                     => none

theorem CommitRule.wellPolarized (r : CommitRule) :
    r.posTag.principal = .pos ∧ r.negTag.principal = .neg := by
  cases r <;> exact ⟨rfl, rfl⟩

/-- **Completeness of C1–C26 (`commitRule_complete`):**
    EVERY polarized `(pos, neg, same)` triple in `S8S10.Tag` is covered by C1–C26! -/
theorem commitRule_complete (a b : Tag10)
    (ha : a.principal = .pos) (hb : b.principal = .neg) (same : Bool) :
    ∃ r : CommitRule,
      r.posTag = a ∧ r.negTag = b ∧
      r.pairing = (if a == .dupPos && b == .dupNeg then some same else none) := by
  cases a <;> cases b <;> cases ha <;> cases hb
  · exact ⟨.c16_lam_app false false false false, rfl, rfl, rfl⟩
  · exact ⟨.c13_lam_frc false, rfl, rfl, rfl⟩
  · exact ⟨.c21_lam_nfrcNeg false false false, rfl, rfl, rfl⟩
  · exact ⟨.c6_lam_eraNeg, rfl, rfl, rfl⟩
  · exact ⟨.c25_lam_dupNeg false false false false, rfl, rfl, rfl⟩
  · exact ⟨.c10_lapp_app false, rfl, rfl, rfl⟩
  · exact ⟨.c11_lapp_frc false, rfl, rfl, rfl⟩
  · exact ⟨.c12_lapp_nfrcNeg false, rfl, rfl, rfl⟩
  · exact ⟨.c7_lapp_eraNeg, rfl, rfl, rfl⟩
  · exact ⟨.c26_lapp_dupNeg false false false false, rfl, rfl, rfl⟩
  · exact ⟨.c22_nfrcPos_app false false false, rfl, rfl, rfl⟩
  · exact ⟨.c15_nfrcPos_frc false false, rfl, rfl, rfl⟩
  · exact ⟨.c14_nfrc_ann false false, rfl, rfl, rfl⟩
  · exact ⟨.c8_nfrcPos_eraNeg, rfl, rfl, rfl⟩
  · exact ⟨.c20_nfrcPos_dupNeg false false false, rfl, rfl, rfl⟩
  · exact ⟨.c1_eraPos_app, rfl, rfl, rfl⟩
  · exact ⟨.c2_eraPos_frc, rfl, rfl, rfl⟩
  · exact ⟨.c3_eraPos_nfrcNeg, rfl, rfl, rfl⟩
  · exact ⟨.c4_eraPos_eraNeg, rfl, rfl, rfl⟩
  · exact ⟨.c5_eraPos_dupNeg, rfl, rfl, rfl⟩
  · exact ⟨.c24_dupPos_app false false false false, rfl, rfl, rfl⟩
  · exact ⟨.c18_dupPos_frc false false false, rfl, rfl, rfl⟩
  · exact ⟨.c19_dupPos_nfrcNeg false false false, rfl, rfl, rfl⟩
  · exact ⟨.c9_dupPos_eraNeg, rfl, rfl, rfl⟩
  · cases same
    · exact ⟨.c23_dup_comm false false false false, rfl, rfl, rfl⟩
    · exact ⟨.c17_dup_ann false false false false, rfl, rfl, rfl⟩

/-- Helper counting `true` flags in a list of booleans (number of emitted pure managers). -/
def countTrue : List Bool → Nat
  | []      => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

/-- Maximum dormant managers that can be released by destroying `r.posTag` and `r.negTag`. -/
def CommitRule.maxDormantReleased (r : CommitRule) : Nat :=
  r.posTag.dormantSlots + r.negTag.dormantSlots

theorem CommitRule.maxDormantReleased_le_3 (r : CommitRule) :
    r.maxDormantReleased ≤ 3 := by
  cases r <;>
    simp [CommitRule.maxDormantReleased, CommitRule.posTag, CommitRule.negTag, Tag10.dormantSlots]

/-- Exact manager accounting delta of every native commit rule in C1–C26, given
    the actual number `relDorm` of dormant managers released (`relDorm ≤ r.maxDormantReleased`). -/
def CommitRule.delta (r : CommitRule) (relDorm : Nat) : LocalDelta :=
  match r with
  | .c1_eraPos_app | .c2_eraPos_frc | .c3_eraPos_nfrcNeg
  | .c4_eraPos_eraNeg | .c5_eraPos_dupNeg
  | .c6_lam_eraNeg | .c7_lapp_eraNeg | .c8_nfrcPos_eraNeg | .c9_dupPos_eraNeg =>
    ⟨0, 0, 0, 0, true, relDorm⟩
  | .c10_lapp_app a1 | .c11_lapp_frc a1 | .c12_lapp_nfrcNeg a1 =>
    ⟨0, 0, countTrue [a1], 0, true, relDorm⟩
  | .c13_lam_frc b0 =>
    ⟨0, 0, countTrue [b0], 0, true, relDorm⟩
  | .c14_nfrc_ann a0 b0 =>
    let k := fuseFlags a0 b0
    ⟨0, 0, k.pureCount, k.twoCount, true, relDorm⟩
  | .c15_nfrcPos_frc a0 b0 =>
    ⟨0, 0, countTrue [a0, b0], 0, true, relDorm⟩
  | .c16_lam_app a0 a1 b0 b1 | .c17_dup_ann a0 a1 b0 b1 =>
    let k0 := fuseFlags a0 b0
    let k1 := fuseFlags a1 b1
    ⟨0, 0, k0.pureCount + k1.pureCount, k0.twoCount + k1.twoCount, true, relDorm⟩
  | .c18_dupPos_frc a0 a1 b0 | .c19_dupPos_nfrcNeg a0 a1 b0
  | .c20_nfrcPos_dupNeg a0 a1 b0 | .c21_lam_nfrcNeg a0 a1 b0 | .c22_nfrcPos_app a0 a1 b0 =>
    ⟨0, 0, countTrue [a0, a1, b0], 0, true, relDorm⟩
  | .c23_dup_comm a0 a1 b0 b1 | .c24_dupPos_app a0 a1 b0 b1
  | .c25_lam_dupNeg a0 a1 b0 b1 | .c26_lapp_dupNeg a0 a1 b0 b1 =>
    ⟨0, 0, countTrue [a0, a1, b0, b1], 0, true, relDorm⟩

/-- **Theorem (`commit_potential_bound`):**
    At `(w_pure = 4, w_two = 6, rate = 21)`, EVERY native commit across ALL 26 families
    (C1–C26) and ALL accumulator occupancy combinations satisfies:
    1. `1 + born + phi_out ≤ phi_in + 21` (`PrefixCost.Certificate` commit step bound).
    2. `phi_out ≤ 16` (worst-case newborn potential, driving the `14u` and `8u` bounds). -/
theorem commit_potential_bound (r : CommitRule) (relDorm : Nat) :
    let d := r.delta relDorm
    (1 + d.born + d.phiOut 4 6 ≤ d.phiIn 4 6 + 21) ∧
    (d.phiOut 4 6 ≤ 16) := by
  cases r with
  | c1_eraPos_app | c2_eraPos_frc | c3_eraPos_nfrcNeg
  | c4_eraPos_eraNeg | c5_eraPos_dupNeg
  | c6_lam_eraNeg | c7_lapp_eraNeg | c8_nfrcPos_eraNeg | c9_dupPos_eraNeg =>
    simp [CommitRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut]
  | c10_lapp_app a1 | c11_lapp_frc a1 | c12_lapp_nfrcNeg a1 =>
    cases a1 <;>
      simp [CommitRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut, countTrue]
  | c13_lam_frc b0 =>
    cases b0 <;>
      simp [CommitRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut, countTrue]
  | c14_nfrc_ann a0 b0 =>
    cases a0 <;> cases b0 <;>
      simp [CommitRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut,
            fuseFlags, MgrKind.pureCount, MgrKind.twoCount]
  | c15_nfrcPos_frc a0 b0 =>
    cases a0 <;> cases b0 <;>
      simp [CommitRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut, countTrue]
  | c16_lam_app a0 a1 b0 b1 | c17_dup_ann a0 a1 b0 b1 =>
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
      simp [CommitRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut,
            fuseFlags, MgrKind.pureCount, MgrKind.twoCount]
  | c18_dupPos_frc a0 a1 b0 | c19_dupPos_nfrcNeg a0 a1 b0
  | c20_nfrcPos_dupNeg a0 a1 b0 | c21_lam_nfrcNeg a0 a1 b0 | c22_nfrcPos_app a0 a1 b0 =>
    cases a0 <;> cases a1 <;> cases b0 <;>
      simp [CommitRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut, countTrue]
  | c23_dup_comm a0 a1 b0 b1 | c24_dupPos_app a0 a1 b0 b1
  | c25_lam_dupNeg a0 a1 b0 b1 | c26_lapp_dupNeg a0 a1 b0 b1 =>
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
      simp [CommitRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut, countTrue]

/-! ## 5. Exact Componentwise Optimality: `(w_pure = 4, w_two = 6, rate = 21)` -/

/-- A triple `(wPure, wTwo, rate)` is a valid 10-tag `PrefixCostCertificate` parameter
    assignment iff it discharges EVERY silent rule (S1–S6) and EVERY commit rule (C1–C26). -/
def ValidWeights (wPure wTwo rate : Nat) : Prop :=
  (∀ r : SilentRule,
    let d := r.delta
    1 + d.born + d.phiOut wPure wTwo ≤ d.phiIn wPure wTwo) ∧
  (∀ (r : CommitRule) (relDorm : Nat),
    let d := r.delta relDorm
    1 + d.born + d.phiOut wPure wTwo ≤ d.phiIn wPure wTwo + rate)

/-- `(4, 6, 21)` is valid across all S1–S6 and C1–C26. -/
theorem weights_4_6_21_valid : ValidWeights 4 6 21 :=
  ⟨fun r => (silent_potential_drop r).1, fun r k => (commit_potential_bound r k).1⟩

/-- **Theorem (`weights_4_6_21_unique_min`):**
    `(w_pure = 4, w_two = 6, rate = 21)` is the EXACT componentwise minimum:
    ANY `(wPure, wTwo, rate)` satisfying all silent (S1–S6) and commit (C1–C26)
    accounting inequalities must obey `4 ≤ wPure`, `6 ≤ wTwo`, and `21 ≤ rate`! -/
theorem weights_4_6_21_unique_min {wPure wTwo rate : Nat}
    (h : ValidWeights wPure wTwo rate) :
    4 ≤ wPure ∧ 6 ≤ wTwo ∧ 21 ≤ rate := by
  -- Witness 1 (S4 on `app`): `M+[fwd, bwd] >< app` emits 1 pure `M-` ⇒ `2 + wPure ≤ wTwo`
  have hS4 := h.1 (.s4 .app rfl rfl)
  simp only [SilentRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut] at hS4
  -- Witness 2 (S6 Pure × Pure → Two): `M+ >< M-` fuses into 1 two-sided ⇒ `2 + wTwo ≤ 2 * wPure`
  have hS6 := h.1 (.s6 .pure .pure .two)
  simp only [SilentRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut,
             InputMgr.pureCount, InputMgr.twoCount, MgrKind.pureCount, MgrKind.twoCount] at hS6
  -- Witness 3 (C23 `dup_comm` with all 4 accumulators occupied): emits 4 pure ⇒ `5 + 4 * wPure ≤ rate`
  have hC23 := h.2 (.c23_dup_comm true true true true) 0
  simp [CommitRule.delta, LocalDelta.born, LocalDelta.phiIn, LocalDelta.phiOut, countTrue] at hC23
  omega

/-! ## 6. Network-Level Multiset Configuration, Linear Work & Dormant-Aware `14u` / `8u` Bounds -/

/-- Global manager-count state of a bipolar absorbing-fusion net:
    - `pureRel`: number of active/released (non-dormant) pure managers `M[fwd, ε]`.
    - `twoRel`: number of active/released two-sided managers `M[fwd, bwd]`.
    - `pureDormant`: number of untouched initial `M-` managers parked on binder-tree
      aux ports (`lam.1` or `dupNeg.1/2`). -/
structure NetState where
  pureRel     : Nat
  twoRel      : Nat
  pureDormant : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Total pure managers (released + dormant). -/
def NetState.totalPure (s : NetState) : Nat := s.pureRel + s.pureDormant

/-- Total manager count (`managerCount g`). -/
def NetState.totalMgrs (s : NetState) : Nat := s.pureRel + s.twoRel + s.pureDormant

/-- Full `PrefixCost.Certificate` potential `Φ(s) = 4 * #pure + 6 * #two` (counting all managers). -/
def NetState.phi (s : NetState) : Nat := 4 * s.totalPure + 6 * s.twoRel

/-- Dormant-aware released potential `Φ_rel(s) = 4 * #pure_rel + 6 * #two_rel`. -/
def NetState.phiRel (s : NetState) : Nat := 4 * s.pureRel + 6 * s.twoRel

/-- Event charge emitted by one physical firing (`born` managers, `isCommit` flag). -/
structure StepEvent where
  born     : Nat
  isCommit : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Global one-step transition on `NetState` induced by ANY silent rule (S1–S6)
    or ANY native commit rule (C1–C26):
    - Silent steps consume `(inPure, inTwo)` from `(pureRel, twoRel)` ONLY (dormant
      managers sit on core aux ports and can never be active or released by silent steps!),
      and add `(outPure, outTwo)` to `(pureRel, twoRel)`.
    - Commit steps release `relDorm ≤ min s.pureDormant r.maxDormantReleased` dormant
      pure managers into `pureRel` and add newborn `(outPure, outTwo)` to `(pureRel, twoRel)`. -/
inductive NetStep : NetState → StepEvent → NetState → Prop where
  | silent (r : SilentRule) (s : NetState)
      (hP : r.delta.inPure ≤ s.pureRel)
      (hT : r.delta.inTwo  ≤ s.twoRel) :
      NetStep s ⟨r.delta.born, false⟩
        ⟨s.pureRel - r.delta.inPure + r.delta.outPure,
         s.twoRel  - r.delta.inTwo  + r.delta.outTwo,
         s.pureDormant⟩
  | commit (r : CommitRule) (s : NetState) (relDorm : Nat)
      (hDom1 : relDorm ≤ s.pureDormant)
      (hDom2 : relDorm ≤ r.maxDormantReleased) :
      NetStep s ⟨(r.delta relDorm).born, true⟩
        ⟨s.pureRel + relDorm + (r.delta relDorm).outPure,
         s.twoRel  + (r.delta relDorm).outTwo,
         s.pureDormant - relDorm⟩

/-- Multi-step finite trace of `NetStep`s collecting the list of `StepEvent`s. -/
inductive NetTrace : List StepEvent → NetState → NetState → Prop where
  | nil  (s : NetState) : NetTrace [] s s
  | cons {ev : StepEvent} {evs : List StepEvent} {s1 s2 s3 : NetState}
      (hStep : NetStep s1 ev s2) (hTail : NetTrace evs s2 s3) :
      NetTrace (ev :: evs) s1 s3

/-- Total physical work of a trace segment (matching `S8S10.Cost.work 0`: `∑ (1 + born)`). -/
def traceWork : List StepEvent → Nat
  | []        => 0
  | ev :: evs => (1 + ev.born) + traceWork evs

/-- Number of visible native commits in a trace. -/
def numCommits : List StepEvent → Nat
  | []        => 0
  | ev :: evs => (if ev.isCommit then 1 else 0) + numCommits evs

/-- Number of silent administrative steps in a trace. -/
def numSilent : List StepEvent → Nat
  | []        => 0
  | ev :: evs => (if ev.isCommit then 0 else 1) + numSilent evs

theorem CommitRule.in_zero (r : CommitRule) (relDorm : Nat) :
    (r.delta relDorm).inPure = 0 ∧ (r.delta relDorm).inTwo = 0 := by
  cases r <;> simp [CommitRule.delta]

theorem traceLen_eq_commits_add_silent (evs : List StepEvent) :
    evs.length = numCommits evs + numSilent evs := by
  induction evs with
  | nil => rfl
  | cons ev tl ih =>
    cases hc : ev.isCommit <;> simp [numCommits, numSilent, hc, ih] <;> omega

/-- Per-step `PrefixCost.Certificate` inequality on `NetState.phi`. -/
theorem netStep_phi_bound {s1 s2 : NetState} {ev : StepEvent}
    (h : NetStep s1 ev s2) :
    1 + ev.born + s2.phi ≤ s1.phi + (if ev.isCommit then 21 else 0) := by
  cases h with
  | silent r s hP hT =>
    have hd := (silent_potential_drop r).1
    dsimp [LocalDelta.phiIn, LocalDelta.phiOut, LocalDelta.born] at hd ⊢
    dsimp [NetState.phi, NetState.totalPure]
    omega
  | commit r s relDorm hDom1 _ =>
    have hd := (commit_potential_bound r relDorm).1
    have hZ := r.in_zero relDorm
    dsimp [LocalDelta.phiIn, LocalDelta.phiOut, LocalDelta.born] at hd ⊢
    dsimp [NetState.phi, NetState.totalPure]
    omega

/-- **Theorem (`trace_work_linear`):**
    By induction on ANY finite trace of silent + commit steps (no termination or
    scheduling assumption required!):
      `traceWork evs + sEnd.phi ≤ sInit.phi + 21 * numCommits evs`. -/
theorem trace_work_linear {evs : List StepEvent} {sInit sEnd : NetState}
    (tr : NetTrace evs sInit sEnd) :
    traceWork evs + sEnd.phi ≤ sInit.phi + 21 * numCommits evs := by
  induction tr with
  | nil _ => simp [traceWork, numCommits]
  | @cons ev tail s1 s2 s3 hStep _ ih =>
    have hLoc := netStep_phi_bound hStep
    cases hc : ev.isCommit
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hLoc
      simp only [traceWork, numCommits, hc, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [hc, ↓reduceIte] at hLoc
      simp only [traceWork, numCommits, hc, ↓reduceIte]
      omega

/-- Corollary (Complete Prefix Budget `5n + 21u ≤ 21(1 + n + u)`):
    Starting from an initial net with at most `n` pure managers (`twoRel = 0`,
    `totalPure ≤ n`), total physical work `initMgrs + traceWork` obeys
    `≤ 5 * n + 21 * u ≤ 21 * (1 + n + u)`. -/
theorem prefix_work_linear_5n_21u {evs : List StepEvent} {sInit sEnd : NetState}
    (n : Nat) (hInitPure : sInit.totalPure ≤ n) (hInitTwo : sInit.twoRel = 0)
    (tr : NetTrace evs sInit sEnd) :
    sInit.totalMgrs + traceWork evs + sEnd.phi ≤ 5 * n + 21 * numCommits evs ∧
    sInit.totalMgrs + traceWork evs ≤ 21 * (1 + n + numCommits evs) := by
  have hLin := trace_work_linear tr
  dsimp [NetState.totalMgrs, NetState.phi, NetState.totalPure] at hInitPure hInitTwo hLin ⊢
  omega

/-- Corollary (No Administrative Livelock): any commit-free segment (`numCommits = 0`)
    has `traceWork evs ≤ sInit.phi` (hence strictly bounded length `≤ sInit.phi`). -/
theorem silent_segment_bounded {evs : List StepEvent} {sInit sEnd : NetState}
    (tr : NetTrace evs sInit sEnd) (hNoCommit : numCommits evs = 0) :
    traceWork evs + sEnd.phi ≤ sInit.phi := by
  have h := trace_work_linear tr
  rw [hNoCommit] at h
  omega

/-- Per-step dormant-aware potential inequality on `NetState.phiRel`:
    - Every silent step drops `phiRel` by at least 2 (`s2.phiRel + 2 ≤ s1.phiRel`).
    - Every commit step increases `phiRel` by at most `16 + 4 * relDorm ≤ 28`
      (and at most `16` when `s1.pureDormant = 0`). -/
theorem netStep_phiRel_bound {s1 s2 : NetState} {ev : StepEvent}
    (h : NetStep s1 ev s2) :
    (ev.isCommit = false → s2.phiRel + 2 ≤ s1.phiRel ∧ s2.pureDormant = s1.pureDormant) ∧
    (ev.isCommit = true  → s2.phiRel ≤ s1.phiRel + 28 ∧
      (s1.pureDormant = 0 → s2.phiRel ≤ s1.phiRel + 16 ∧ s2.pureDormant = 0)) := by
  cases h with
  | silent r s hP hT =>
    have hd := (silent_potential_drop r).2
    dsimp [LocalDelta.phiIn, LocalDelta.phiOut] at hd
    dsimp [NetState.phiRel]
    refine ⟨fun _ => ⟨by omega, rfl⟩, fun h => by cases h⟩
  | commit r s relDorm hDom1 hDom2 =>
    have hd := (commit_potential_bound r relDorm).2
    have hMax := r.maxDormantReleased_le_3
    dsimp [LocalDelta.phiOut] at hd
    dsimp [NetState.phiRel]
    refine ⟨(fun h => by cases h), fun _ => ⟨by omega, fun hZero => ⟨by omega, by omega⟩⟩⟩

/-- General dormant-aware potential telescoping inequality across any trace segment. -/
theorem silent_steps_potential_14u {evs : List StepEvent} {sInit sEnd : NetState}
    (tr : NetTrace evs sInit sEnd) :
    2 * numSilent evs + sEnd.phiRel ≤ sInit.phiRel + 28 * numCommits evs := by
  induction tr with
  | nil _ => simp [numSilent, numCommits]
  | @cons ev tail s1 s2 s3 hStep _ ih =>
    have hLoc := netStep_phiRel_bound hStep
    cases hc : ev.isCommit
    · have hS := (hLoc.1 hc).1
      simp only [numSilent, numCommits, hc, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hC := (hLoc.2 hc).1
      simp only [numSilent, numCommits, hc, ↓reduceIte]
      omega

/-- **Theorem (`silent_steps_bound_14u` — Arbitrary Initial Placement `A`):**
    Starting from ANY initial net where all initial managers are dormant (`sInit.phiRel = 0`),
    EVERY finite trace satisfies the `n₀`-independent silent step bound:
      **`numSilent evs ≤ 14 * numCommits evs`**. -/
theorem silent_steps_bound_14u {evs : List StepEvent} {sInit sEnd : NetState}
    (hInit : sInit.phiRel = 0)
    (tr : NetTrace evs sInit sEnd) :
    numSilent evs ≤ 14 * numCommits evs := by
  have h := silent_steps_potential_14u tr
  omega

/-- Zero-dormant invariant telescoping inequality (pre-absorbed `allLAPP`). -/
theorem silent_steps_potential_8u_allLAPP {evs : List StepEvent} {sInit sEnd : NetState}
    (hNoDorm : sInit.pureDormant = 0)
    (tr : NetTrace evs sInit sEnd) :
    2 * numSilent evs + sEnd.phiRel ≤ sInit.phiRel + 16 * numCommits evs ∧
    sEnd.pureDormant = 0 := by
  induction tr with
  | nil _ =>
    exact ⟨by simp [numSilent, numCommits], hNoDorm⟩
  | @cons ev tail s1 s2 s3 hStep _ ih =>
    have hLoc := netStep_phiRel_bound hStep
    cases hc : ev.isCommit
    · have ⟨hS, hD2⟩ := hLoc.1 hc
      have ⟨hTail, hEndD⟩ := ih (hD2.trans hNoDorm)
      refine ⟨?_, hEndD⟩
      simp only [numSilent, numCommits, hc, Bool.false_eq_true, ↓reduceIte]
      omega
    · have ⟨hC, hD2⟩ := (hLoc.2 hc).2 hNoDorm
      have ⟨hTail, hEndD⟩ := ih hD2
      refine ⟨?_, hEndD⟩
      simp only [numSilent, numCommits, hc, ↓reduceIte]
      omega

/-- **Theorem (`silent_steps_bound_8u_allLAPP` — Pre-Absorbed `allLAPP`):**
    Starting from an initially manager-free pre-absorbed `allLAPP` configuration
    (`sInit = ⟨0, 0, 0⟩`), EVERY finite trace satisfies:
      **`numSilent evs ≤ 8 * numCommits evs`**. -/
theorem silent_steps_bound_8u_allLAPP {evs : List StepEvent} {sEnd : NetState}
    (tr : NetTrace evs ⟨0, 0, 0⟩ sEnd) :
    numSilent evs ≤ 8 * numCommits evs := by
  have h := (silent_steps_potential_8u_allLAPP rfl tr).1
  dsimp [NetState.phiRel] at h
  omega

end S8S10.BipolarAF10Tag
