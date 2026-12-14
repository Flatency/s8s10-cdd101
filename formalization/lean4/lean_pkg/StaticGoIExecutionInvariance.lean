/-!
# Sprint 35 — Track 35E (`Candidate 101` / `s8s10-cdd101`):
# Static GoI Execution Formula & Schedule-Independent Edge-Weight Invariance
# (`StaticGoIExecutionInvariance.lean`)

Standalone `Init`-only Lean 4.24.0 formalization (pure kernel proofs, zero Mathlib,
no incomplete proofs, no custom postulates, no compiled-decision shortcuts, zero warnings).

## Mathematical & Formalization Architecture (7 Parts)
1. **Part 1 — Polarized Thompson-$F$ & Girard $\Lambda^*$ Dynamic Algebra**:
   - Complemented dyadic coordinates `CanonPoint` (`origin := ⟨0, [], rfl⟩`), total bijections
     `evalStepFwd m` / `evalStepBwd m`, Thompson's group $F$ relation `thompson_F_relation`,
     `lift` equivariance, pure bookkeeping rope monoid `FWeight` (`id`, `del_0`, `x_m`, `lift`,
     `cat`, `rev`), and exact fan-collision pairing verdict
     `fanPairingVerdict pA w pB := decide (evalF (.cat pA w) origin = evalF pB origin)`.
   - Full polarized Thompson-$F \rtimes \Lambda^*$ dynamic algebra `BKWeight` (`zero`, `bk`, `mu`,
     `fanAt`, `cat`, `rev`) with concrete faithful partial-bijection semantics
     `evalRel : BKWeight → GoIState → GoIState → Prop` on `GoIState = (mStk, eStk)`.
   - Proves exact faithfulness (`bkEq_bk_iff_feq : BKEq (.bk w1) (.bk w2) ↔ FEq w1 w2`)
     and all 7 local S8S10 algebraic surgery identities (`beta`, `dupLam`, `dupApp`, `dupAnn`,
     `dupComm`, `demand`, `era`).
2. **Part 2 — Concrete Finite S8S10/GoI Interaction Nets & Closed de Bruijn Compiler**:
   - `DBTerm` (`var`, `lam`, `app`), `ClosedDBTerm`, polarized 10-tag-aligned cells `GoICell`,
     concrete finite interaction net `GoIGraph`, port-matching well-formedness `WellFormed`,
     and top-down structural compiler `compileStaticGoI : DBTerm → GoIGraph`.
   - Proves `compileStaticGoI_wellFormed` for every closed `DBTerm`.
3. **Part 3 — Straight Non-Backtracking GoI Paths, Cut-Set $\sigma$, & Execution Formula `Ex(G)`**:
   - Half-edge-directed `OrientedEnd` (`HalfDir.intoWire | HalfDir.intoNode`) type-enforcing
     strict `wire ↔ cell` alternation and zero backtracking in `GoIPath G a b`.
   - Exact path-weight homomorphisms `pathWeight : GoIPath G a b → BKWeight` and
     `pathBKWeight : GoIPath G a b → FWeight`, path concatenation `append`, path reversal `rev`.
   - Active cut-set `Cut G` ($\sigma$), cut-bounce count `cutBounces`, and Girard's
     **Execution Formula** `Ex(G)` (`InEx`, `ExSem`, `MaxNonNullPath`, `PathBijection`).
4. **Part 4 — Local S8S10 Rewrite Rules & Exact Trace-Preserving Surgery (`step_preserves_Ex_exact`)**:
   - Concrete small-step rewrite relation `S8S10Step G G'` covering all S8S10 local rules
     (`beta`, `dupLam`, `dupApp`, `dupAnn`, `dupComm`, `era`, `demand`).
   - Proves **`step_preserves_Ex_exact`**: every local S8S10 step induces an exact
     weight-preserving bijection `PathBijection G G' e1 e2` (`Ex(G') = Ex(G)`), independent
     of which redex was fired!
   - Multi-step trace invariance **`trace_preserves_Ex_exact`** over arbitrary schedules.
5. **Part 5 — Schedule-Independent Edge-Weight Factorization & Collision Verdict Invariance**:
   - Proves **`dynamic_edge_weight_is_static_path_weight`**: for ANY reachable net $G_t$ after
     ANY arbitrary schedule of $t$ S8S10 steps from `compileStaticGoI M`, every live edge rope $w$
     AND every live fan trajectory `p` equals the exact `pathBKWeight` of a valid straight static
     GoI path inside `compileStaticGoI M`!
   - Proves **`all_schedules_identical_collision_verdicts`**: any two schedules reaching a
     corresponding fan collision necessarily compute the exact same pairing verdict
     `(p_A w)(o) = p_B(o)`, and **`static_path_bound_transfers_to_all_schedules`**: every
     `FEq`-invariant structural bound proved on static GoI paths of $M$ transfers automatically
     and unconditionally to ALL intermediate nets under ALL schedules!
6. **Part 6 — Concrete Kernel-Verified Witnesses (`C2 C2`, `C3 C2`, `K I Ω`, Self-Nested $\beta$)**:
   - Explicit closed de Bruijn encodings, compilation, multi-step S8S10 reduction witnesses
     under distinct schedules, exact `Ex(M)` invariance, and fan-collision verdict verification.
7. **Part 7 — Master Synthesis Theorem (`static_goi_execution_invariance_master`)**.
-/

namespace S8S10.StaticGoIExecutionInvariance

/-! ============================================================================
    PART 1 — Polarized Thompson-$F$ & Girard $\Lambda^*$ Dynamic Algebra
    ============================================================================ -/

/-! ### 1.1 Canonical Complemented Dyadic Coordinates `CanonPoint` & Thompson's Group $F$ -/

/-- Strip all trailing `true` bits so each dyadic coordinate has a unique canonical normal form. -/
def stripOnes : List Bool → List Bool
  | [] => []
  | false :: rest => false :: stripOnes rest
  | true :: rest =>
    match stripOnes rest with
    | [] => []
    | s => true :: s

@[simp] theorem stripOnes_nil : stripOnes [] = [] := rfl

@[simp] theorem stripOnes_cons_false (rest : List Bool) :
    stripOnes (false :: rest) = false :: stripOnes rest := rfl

theorem stripOnes_idem (stk : List Bool) : stripOnes (stripOnes stk) = stripOnes stk := by
  induction stk with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · simp [stripOnes, ih]
    · simp only [stripOnes]
      cases h : stripOnes rest with
      | nil => rfl
      | cons c cs =>
        rw [h] at ih
        simp [stripOnes, ih]

theorem canon_of_cons_false {rest : List Bool} (h : stripOnes (false :: rest) = false :: rest) :
    stripOnes rest = rest := by
  simp only [stripOnes_cons_false, List.cons.injEq, true_and] at h
  exact h

theorem canon_of_cons_true {rest : List Bool} (h : stripOnes (true :: rest) = true :: rest) :
    rest ≠ [] ∧ stripOnes rest = rest := by
  simp only [stripOnes] at h
  cases hs : stripOnes rest with
  | nil => rw [hs] at h; cases h
  | cons c cs =>
    rw [hs] at h
    simp only [List.cons.injEq, true_and] at h
    refine ⟨?_, h⟩
    intro hc
    rw [hc] at h
    cases h

theorem canon_cons_true_of_ne_nil {rest : List Bool} (hcan : stripOnes rest = rest)
    (hne : rest ≠ []) : stripOnes (true :: rest) = true :: rest := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [stripOnes, hcan]

/-- Canonical complemented dyadic coordinate `(slot, stk)` (`stripOnes stk = stk`). -/
structure CanonPoint where
  slot  : Nat
  stk   : List Bool
  canon : stripOnes stk = stk
  deriving Repr, DecidableEq

theorem CanonPoint.ext {a b : CanonPoint} (hs : a.slot = b.slot) (hk : a.stk = b.stk) :
    a = b := by
  cases a; cases b; simp only at hs hk; subst hs; subst hk; rfl

/-- The canonical origin point `o = ⟨0, [], rfl⟩` ($\Psi(o) = 1$). -/
def origin : CanonPoint := ⟨0, [], rfl⟩

/-- Normalize any `(s, stk)` into a `CanonPoint`. -/
def normalizePoint (s : Nat) (stk : List Bool) : CanonPoint :=
  ⟨s, stripOnes stk, stripOnes_idem stk⟩

/-- Exact `+1` slot lift (`⟨s, stk⟩ ↦ ⟨s + 1, stk⟩`). -/
def shiftSlotUp (p : CanonPoint) : CanonPoint :=
  ⟨p.slot + 1, p.stk, p.canon⟩

theorem shiftSlotUp_injective {a b : CanonPoint} (h : shiftSlotUp a = shiftSlotUp b) : a = b := by
  cases a; cases b
  simp only [shiftSlotUp, CanonPoint.mk.injEq] at h
  exact CanonPoint.ext (by dsimp only; omega) h.2

/-- Elementary Thompson-$F$ forward generator $x_m = f_m$ on `CanonPoint`. -/
def evalStepFwd (m : Nat) (x : CanonPoint) : CanonPoint :=
  if x.slot < m then x
  else if x.slot = m then
    match hstk : x.stk with
    | [] => ⟨m + 1, [], rfl⟩
    | false :: rest => ⟨m, rest, canon_of_cons_false (hstk ▸ x.canon)⟩
    | true :: rest => ⟨m + 1, rest, (canon_of_cons_true (hstk ▸ x.canon)).2⟩
  else
    ⟨x.slot + 1, x.stk, x.canon⟩

/-- Elementary Thompson-$F$ backward generator $x_m^{-1} = f_m^{-1}$ on `CanonPoint`. -/
def evalStepBwd (m : Nat) (x : CanonPoint) : CanonPoint :=
  if x.slot < m then x
  else if x.slot = m then
    ⟨m, false :: x.stk, by simp [x.canon]⟩
  else if x.slot = m + 1 then
    match hstk : x.stk with
    | [] => ⟨m, [], rfl⟩
    | b :: rest =>
      ⟨m, true :: b :: rest,
        canon_cons_true_of_ne_nil (hstk ▸ x.canon) (by intro hc; cases hc)⟩
  else
    ⟨x.slot - 1, x.stk, x.canon⟩

@[simp] theorem evalStepFwd_lt {m s : Nat} (hlt : s < m) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hc⟩ = ⟨s, stk, hc⟩ := by
  simp [evalStepFwd, hlt]

@[simp] theorem evalStepFwd_eq_nil (m : Nat) :
    evalStepFwd m ⟨m, [], rfl⟩ = ⟨m + 1, [], rfl⟩ := by
  simp [evalStepFwd]

@[simp] theorem evalStepFwd_eq_false (m : Nat) (rest : List Bool)
    (hc : stripOnes (false :: rest) = false :: rest) :
    evalStepFwd m ⟨m, false :: rest, hc⟩ = ⟨m, rest, canon_of_cons_false hc⟩ := by
  simp [evalStepFwd]

@[simp] theorem evalStepFwd_eq_true (m : Nat) (rest : List Bool)
    (hc : stripOnes (true :: rest) = true :: rest) :
    evalStepFwd m ⟨m, true :: rest, hc⟩ = ⟨m + 1, rest, (canon_of_cons_true hc).2⟩ := by
  simp [evalStepFwd]

@[simp] theorem evalStepFwd_gt {m s : Nat} (hgt : m < s) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hc⟩ = ⟨s + 1, stk, hc⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  simp [evalStepFwd, h1, h2]

@[simp] theorem evalStepBwd_lt {m s : Nat} (hlt : s < m) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hc⟩ = ⟨s, stk, hc⟩ := by
  simp [evalStepBwd, hlt]

@[simp] theorem evalStepBwd_eq (m : Nat) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepBwd m ⟨m, stk, hc⟩ = ⟨m, false :: stk, by simp [hc]⟩ := by
  simp [evalStepBwd]

@[simp] theorem evalStepBwd_eq1_nil (m : Nat) :
    evalStepBwd m ⟨m + 1, [], rfl⟩ = ⟨m, [], rfl⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [evalStepBwd, h1]

@[simp] theorem evalStepBwd_eq1_cons (m : Nat) (b : Bool) (rest : List Bool)
    (hc : stripOnes (b :: rest) = b :: rest) :
    evalStepBwd m ⟨m + 1, b :: rest, hc⟩ =
      ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil hc (by intro h; cases h)⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [evalStepBwd, h1]

@[simp] theorem evalStepBwd_gt1 {m s : Nat} (hgt : m + 1 < s) (stk : List Bool)
    (hc : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hc⟩ = ⟨s - 1, stk, hc⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  have h3 : s ≠ m + 1 := by omega
  simp [evalStepBwd, h1, h2, h3]

theorem evalStepFwd_origin : evalStepFwd 0 origin = ⟨1, [], rfl⟩ := rfl
theorem evalStepBwd_origin : evalStepBwd 0 origin = ⟨0, [false], rfl⟩ := rfl

/-- Exact inverse law $f_m(f_m^{-1}(x)) = x$ on every `CanonPoint`. -/
theorem evalStepFwd_evalStepBwd (m : Nat) (x : CanonPoint) :
    evalStepFwd m (evalStepBwd m x) = x := by
  rcases x with ⟨s, stk, hc⟩
  by_cases h1 : s < m
  · rw [evalStepBwd_lt h1, evalStepFwd_lt h1]
  · by_cases h2 : s = m
    · subst s; rw [evalStepBwd_eq, evalStepFwd_eq_false]
    · by_cases h3 : s = m + 1
      · subst s
        cases stk with
        | nil => rw [evalStepBwd_eq1_nil, evalStepFwd_eq_nil]
        | cons b rest => rw [evalStepBwd_eq1_cons, evalStepFwd_eq_true]
      · have hgt : m + 1 < s := by omega
        rw [evalStepBwd_gt1 hgt, evalStepFwd_gt (by omega : m < s - 1)]
        exact CanonPoint.ext (by dsimp only; omega) rfl

/-- Exact inverse law $f_m^{-1}(f_m(x)) = x$ on every `CanonPoint`. -/
theorem evalStepBwd_evalStepFwd (m : Nat) (x : CanonPoint) :
    evalStepBwd m (evalStepFwd m x) = x := by
  rcases x with ⟨s, stk, hc⟩
  by_cases h1 : s < m
  · rw [evalStepFwd_lt h1, evalStepBwd_lt h1]
  · by_cases h2 : s = m
    · subst s
      cases stk with
      | nil => rw [evalStepFwd_eq_nil, evalStepBwd_eq1_nil]
      | cons b rest =>
        cases b
        · rw [evalStepFwd_eq_false, evalStepBwd_eq]
        · have ⟨hne, _⟩ := canon_of_cons_true hc
          cases rest with
          | nil => exact absurd rfl hne
          | cons c cs => rw [evalStepFwd_eq_true, evalStepBwd_eq1_cons]
    · have hgt : m < s := by omega
      rw [evalStepFwd_gt hgt, evalStepBwd_gt1 (by omega : m + 1 < s + 1)]
      exact CanonPoint.ext (by dsimp only; omega) rfl

/-- **Thompson's Group $F$ Defining Relation**:
    For $m_1 < m_2$, $f_{m_1}(f_{m_2}(x)) = f_{m_2 + 1}(f_{m_1}(x))$ on every `CanonPoint`. -/
theorem thompson_F_relation {m1 m2 : Nat} (hlt : m1 < m2) (x : CanonPoint) :
    evalStepFwd m1 (evalStepFwd m2 x) = evalStepFwd (m2 + 1) (evalStepFwd m1 x) := by
  rcases x with ⟨s, stk, hc⟩
  by_cases h1 : s < m1
  · rw [evalStepFwd_lt (by omega : s < m2), evalStepFwd_lt h1,
        evalStepFwd_lt (by omega : s < m2 + 1)]
  · by_cases he1 : s = m1
    · subst s
      rw [evalStepFwd_lt hlt]
      cases stk with
      | nil => rw [evalStepFwd_eq_nil, evalStepFwd_lt (by omega : m1 + 1 < m2 + 1)]
      | cons b rest =>
        cases b
        · rw [evalStepFwd_eq_false, evalStepFwd_lt (by omega : m1 < m2 + 1)]
        · rw [evalStepFwd_eq_true, evalStepFwd_lt (by omega : m1 + 1 < m2 + 1)]
    · by_cases h2 : s < m2
      · rw [evalStepFwd_lt h2, evalStepFwd_gt (by omega : m1 < s),
            evalStepFwd_lt (by omega : s + 1 < m2 + 1)]
      · by_cases he2 : s = m2
        · subst s
          rw [evalStepFwd_gt hlt]
          cases stk with
          | nil => rw [evalStepFwd_eq_nil, evalStepFwd_gt (by omega : m1 < m2 + 1), evalStepFwd_eq_nil]
          | cons b rest =>
            cases b
            · rw [evalStepFwd_eq_false, evalStepFwd_gt hlt, evalStepFwd_eq_false]
            · rw [evalStepFwd_eq_true, evalStepFwd_gt (by omega : m1 < m2 + 1), evalStepFwd_eq_true]
        · have hgt2 : m2 < s := by omega
          rw [evalStepFwd_gt hgt2, evalStepFwd_gt (by omega : m1 < s + 1),
              evalStepFwd_gt (by omega : m1 < s), evalStepFwd_gt (by omega : m2 + 1 < s + 1)]

/-- Lift any function `f : CanonPoint → CanonPoint` by `+d` slots. -/
def liftPointFn (f : CanonPoint → CanonPoint) (d : Nat) (x : CanonPoint) : CanonPoint :=
  if x.slot < d then x
  else
    let y := f ⟨x.slot - d, x.stk, x.canon⟩
    ⟨y.slot + d, y.stk, y.canon⟩

theorem evalStepFwd_lift (m d : Nat) (x : CanonPoint) :
    evalStepFwd (m + d) x = liftPointFn (evalStepFwd m) d x := by
  rcases x with ⟨s, stk, hc⟩
  unfold liftPointFn
  by_cases hd : s < d
  · simp only [hd, ↓reduceIte]
    exact evalStepFwd_lt (by omega : s < m + d) stk hc
  · simp only [hd, ↓reduceIte]
    by_cases hlt : s - d < m
    · rw [evalStepFwd_lt (by omega : s < m + d), evalStepFwd_lt hlt]
      exact CanonPoint.ext (by simp; omega) rfl
    · by_cases heq : s - d = m
      · have hs : s = m + d := by omega
        subst s
        have hsd : m + d - d = m := Nat.add_sub_cancel m d
        rw [hsd]
        cases stk with
        | nil =>
          rw [evalStepFwd_eq_nil, evalStepFwd_eq_nil]
          exact CanonPoint.ext (by simp; omega) rfl
        | cons b rest =>
          cases b
          · rw [evalStepFwd_eq_false, evalStepFwd_eq_false]
          · rw [evalStepFwd_eq_true, evalStepFwd_eq_true]
            exact CanonPoint.ext (by simp; omega) rfl
      · have hgt : m < s - d := by omega
        rw [evalStepFwd_gt (by omega : m + d < s), evalStepFwd_gt hgt]
        exact CanonPoint.ext (by simp; omega) rfl

theorem evalStepBwd_lift (m d : Nat) (x : CanonPoint) :
    evalStepBwd (m + d) x = liftPointFn (evalStepBwd m) d x := by
  have hinj : ∀ a b : CanonPoint, evalStepFwd (m + d) a = evalStepFwd (m + d) b → a = b := by
    intro a b h
    have := congrArg (evalStepBwd (m + d)) h
    rwa [evalStepBwd_evalStepFwd, evalStepBwd_evalStepFwd] at this
  apply hinj
  rw [evalStepFwd_evalStepBwd, evalStepFwd_lift]
  unfold liftPointFn
  by_cases hd : x.slot < d
  · simp [hd]
  · have hnot : ¬ ((evalStepBwd m ⟨x.slot - d, x.stk, x.canon⟩).slot + d < d) := by omega
    simp only [hd, hnot, ↓reduceIte, Nat.add_sub_cancel]
    have hinv := evalStepFwd_evalStepBwd m ⟨x.slot - d, x.stk, x.canon⟩
    apply CanonPoint.ext
    · simp only [hinv]; omega
    · simp only [hinv]

/-! ### 1.2 Pure Thompson-$F$ Bookkeeping Ropes (`FWeight`) & Fan-Collision Pairing Verdict -/

/-- Pure Thompson-$F$ bookkeeping rope algebra on S8S10 net edges:
    `id`, `del0` ($f_0^{-1}$), `xShift m fwd` ($x_m$ / $x_m^{-1}$), `lift`, `cat`, `rev`. -/
inductive FWeight where
  | id
  | del0
  | xShift (m : Nat) (fwd : Bool)
  | lift (w : FWeight) (d : Nat)
  | cat (a b : FWeight)
  | rev (w : FWeight)
  deriving Repr, DecidableEq

/-- Directed evaluation of an `FWeight` in diagrammatic path order (`cat a b` applies `a` then `b`). -/
def evalFDir : FWeight → Bool → CanonPoint → CanonPoint
  | .id, _, x => x
  | .del0, false, x => evalStepBwd 0 x
  | .del0, true, x => evalStepFwd 0 x
  | .xShift m true, false, x => evalStepFwd m x
  | .xShift m false, false, x => evalStepBwd m x
  | .xShift m true, true, x => evalStepBwd m x
  | .xShift m false, true, x => evalStepFwd m x
  | .lift w d, isRev, x => liftPointFn (evalFDir w isRev) d x
  | .cat a b, false, x => evalFDir b false (evalFDir a false x)
  | .cat a b, true, x => evalFDir a true (evalFDir b true x)
  | .rev w, isRev, x => evalFDir w (!isRev) x

/-- Forward diagrammatic evaluation `evalF w x` of an `FWeight` on `CanonPoint`. -/
def evalF (w : FWeight) (x : CanonPoint) : CanonPoint := evalFDir w false x

/-- Pointwise semantic equivalence of Thompson-$F$ ropes (`FEq`). -/
def FEq (a b : FWeight) : Prop := ∀ x : CanonPoint, evalF a x = evalF b x

@[simp] theorem evalF_id (x : CanonPoint) : evalF .id x = x := rfl
@[simp] theorem evalF_del0 (x : CanonPoint) : evalF .del0 x = evalStepBwd 0 x := rfl
@[simp] theorem evalF_xShift_true (m : Nat) (x : CanonPoint) :
    evalF (.xShift m true) x = evalStepFwd m x := rfl
@[simp] theorem evalF_xShift_false (m : Nat) (x : CanonPoint) :
    evalF (.xShift m false) x = evalStepBwd m x := rfl
@[simp] theorem evalF_cat (a b : FWeight) (x : CanonPoint) :
    evalF (.cat a b) x = evalF b (evalF a x) := rfl
@[simp] theorem evalF_lift (w : FWeight) (d : Nat) (x : CanonPoint) :
    evalF (.lift w d) x = liftPointFn (evalF w) d x := rfl

theorem evalFDir_inv (w : FWeight) :
    ∀ (isRev : Bool) (x : CanonPoint), evalFDir w (!isRev) (evalFDir w isRev x) = x := by
  induction w with
  | id => intro _ _; rfl
  | del0 =>
    intro isRev x
    cases isRev
    · exact evalStepFwd_evalStepBwd 0 x
    · exact evalStepBwd_evalStepFwd 0 x
  | xShift m fwd =>
    intro isRev x
    cases fwd <;> cases isRev
    · exact evalStepFwd_evalStepBwd m x
    · exact evalStepBwd_evalStepFwd m x
    · exact evalStepBwd_evalStepFwd m x
    · exact evalStepFwd_evalStepBwd m x
  | lift w d ih =>
    intro isRev x
    simp only [evalFDir, liftPointFn]
    by_cases hd : x.slot < d
    · simp [hd]
    · have hnot : ¬ ((evalFDir w isRev ⟨x.slot - d, x.stk, x.canon⟩).slot + d < d) := by omega
      simp only [hd, hnot, ↓reduceIte, Nat.add_sub_cancel]
      have hih := ih isRev ⟨x.slot - d, x.stk, x.canon⟩
      apply CanonPoint.ext
      · simp only [hih]; omega
      · simp only [hih]
  | cat a b iha ihb =>
    intro isRev x
    cases isRev
    · simp only [evalFDir, Bool.not_false]
      have hb := ihb false (evalFDir a false x)
      simp only [Bool.not_false] at hb
      rw [hb]
      simpa using iha false x
    · simp only [evalFDir, Bool.not_true]
      have ha := iha true (evalFDir b true x)
      simp only [Bool.not_true] at ha
      rw [ha]
      simpa using ihb true x
  | rev w ih =>
    intro isRev x
    simp only [evalFDir]
    cases isRev
    · simpa using ih true x
    · simpa using ih false x

theorem evalF_rev_left (w : FWeight) (x : CanonPoint) :
    evalF (.rev w) (evalF w x) = x :=
  evalFDir_inv w false x

theorem evalF_rev_right (w : FWeight) (x : CanonPoint) :
    evalF w (evalF (.rev w) x) = x := by
  simpa [evalF, evalFDir] using evalFDir_inv w true x

theorem evalF_injective (w : FWeight) {x y : CanonPoint} (h : evalF w x = evalF w y) : x = y := by
  have := congrArg (evalF (.rev w)) h
  rwa [evalF_rev_left, evalF_rev_left] at this

theorem feq_refl (a : FWeight) : FEq a a := fun _ => rfl
theorem feq_symm {a b : FWeight} (h : FEq a b) : FEq b a := fun x => (h x).symm
theorem feq_trans {a b c : FWeight} (h1 : FEq a b) (h2 : FEq b c) : FEq a c :=
  fun x => (h1 x).trans (h2 x)

theorem feq_cat_congr {a1 a2 b1 b2 : FWeight} (ha : FEq a1 a2) (hb : FEq b1 b2) :
    FEq (.cat a1 b1) (.cat a2 b2) := fun x => by
  rw [evalF_cat, evalF_cat, ha x, hb]

theorem feq_rev_congr {a b : FWeight} (h : FEq a b) : FEq (.rev a) (.rev b) := fun x => by
  apply evalF_injective b
  rw [evalF_rev_right, ← h, evalF_rev_right]

theorem feq_cat_assoc (a b c : FWeight) : FEq (.cat (.cat a b) c) (.cat a (.cat b c)) :=
  fun _ => rfl

theorem feq_id_left (a : FWeight) : FEq (.cat .id a) a := fun _ => rfl
theorem feq_id_right (a : FWeight) : FEq (.cat a .id) a := fun _ => rfl
theorem feq_rev_id : FEq (.rev .id) .id := fun _ => rfl
theorem feq_rev_rev (a : FWeight) : FEq (.rev (.rev a)) a := fun _ => rfl
theorem feq_rev_cat (a b : FWeight) : FEq (.rev (.cat a b)) (.cat (.rev b) (.rev a)) := fun _ => rfl
theorem feq_cat_rev_left (a : FWeight) : FEq (.cat a (.rev a)) .id := evalF_rev_left a
theorem feq_cat_rev_right (a : FWeight) : FEq (.cat (.rev a) a) .id := evalF_rev_right a

theorem feq_lift_xShift (m d : Nat) (fwd : Bool) :
    FEq (.lift (.xShift m fwd) d) (.xShift (m + d) fwd) := by
  intro x
  cases fwd
  · rw [evalF_lift, evalF_xShift_false, evalStepBwd_lift]; rfl
  · rw [evalF_lift, evalF_xShift_true, evalStepFwd_lift]; rfl

theorem feq_lift_cat (a b : FWeight) (d : Nat) :
    FEq (.lift (.cat a b) d) (.cat (.lift a d) (.lift b d)) := by
  intro x
  simp only [evalF_cat, evalF_lift, liftPointFn]
  by_cases hd : x.slot < d
  · simp [hd]
  · have hnot : ¬ ((evalF a ⟨x.slot - d, x.stk, x.canon⟩).slot + d < d) := by omega
    simp [hd, hnot]

theorem feq_lift_lift (a : FWeight) (d1 d2 : Nat) :
    FEq (.lift (.lift a d1) d2) (.lift a (d1 + d2)) := by
  intro x
  simp only [evalF_lift, liftPointFn]
  by_cases h2 : x.slot < d2
  · have h12 : x.slot < d1 + d2 := by omega
    simp [h2, h12]
  · by_cases h1 : x.slot - d2 < d1
    · have h12 : x.slot < d1 + d2 := by omega
      simp only [h2, h1, h12, ↓reduceIte]
      exact CanonPoint.ext (by simp; omega) rfl
    · have h12 : ¬ x.slot < d1 + d2 := by omega
      have hsub : x.slot - d2 - d1 = x.slot - (d1 + d2) := by omega
      simp only [h2, h1, h12, ↓reduceIte, hsub]
      exact CanonPoint.ext (by simp; omega) rfl

/-- Exact Thompson-$F$ defining relation in diagrammatic `FWeight.cat` order:
    for `m1 < m2`, `x_{m2} · x_{m1} = x_{m1} · x_{m2 + 1}`. -/
theorem feq_thompson_F {m1 m2 : Nat} (hlt : m1 < m2) :
    FEq (.cat (.xShift m2 true) (.xShift m1 true))
        (.cat (.xShift m1 true) (.xShift (m2 + 1) true)) :=
  fun x => thompson_F_relation hlt x

/-- Exact S8S10 `dupLam` orbit closure:
    `(x_0 · lift(q, 1))(origin) = shiftSlotUp (q(origin))` for every `q : FWeight`! -/
theorem evalF_dupLam_orbit (q : FWeight) :
    evalF (.cat (.xShift 0 true) (.lift q 1)) origin = shiftSlotUp (evalF q origin) := by
  simp only [evalF_cat, evalF_xShift_true, evalStepFwd_origin, evalF_lift, liftPointFn]
  have hnot : ¬ (1 < 1) := Nat.lt_irrefl 1
  simp only [hnot, ↓reduceIte, Nat.sub_self]
  rfl

/-- Exact S8S10 Fan-Collision Pairing Verdict: `(p_A · w)(o) = p_B(o)`.
    `true` = `dupAnn` (annihilate), `false` = `dupComm` (commute). -/
def fanPairingVerdict (pA w pB : FWeight) : Bool :=
  decide (evalF (.cat pA w) origin = evalF pB origin)

theorem fanPairingVerdict_eq_true_iff (pA w pB : FWeight) :
    fanPairingVerdict pA w pB = true ↔ evalF (.cat pA w) origin = evalF pB origin := by
  simp [fanPairingVerdict]

theorem fanPairingVerdict_eq_false_iff (pA w pB : FWeight) :
    fanPairingVerdict pA w pB = false ↔ evalF (.cat pA w) origin ≠ evalF pB origin := by
  simp [fanPairingVerdict]

/-- Equivalent loop-centered form: `(p_A · w)(o) = p_B(o) ↔ (p_A · w · p_B^{-1})(o) = o`. -/
theorem fanPairingVerdict_iff_loop_fixes_origin (pA w pB : FWeight) :
    fanPairingVerdict pA w pB = true ↔
      evalF (.cat (.cat pA w) (.rev pB)) origin = origin := by
  rw [fanPairingVerdict_eq_true_iff]
  constructor
  · intro h
    simp only [evalF_cat] at h ⊢
    rw [h, evalF_rev_left]
  · intro h
    simp only [evalF_cat] at h ⊢
    have h2 := congrArg (evalF pB) h
    rwa [evalF_rev_right] at h2

/-- Semantic congruence of the fan-collision pairing verdict under `FEq`. -/
theorem fanPairingVerdict_congr {pA1 pA2 w1 w2 pB1 pB2 : FWeight}
    (hA : FEq pA1 pA2) (hW : FEq w1 w2) (hB : FEq pB1 pB2) :
    fanPairingVerdict pA1 w1 pB1 = fanPairingVerdict pA2 w2 pB2 := by
  unfold fanPairingVerdict
  have h1 : evalF (.cat pA1 w1) origin = evalF (.cat pA2 w2) origin :=
    feq_cat_congr hA hW origin
  have h2 : evalF pB1 origin = evalF pB2 origin := hB origin
  rw [h1, h2]

/-! ### 1.3 Full Polarized Thompson-$F \rtimes \Lambda^*$ Dynamic Algebra (`BKWeight`) -/

/-- Full polarized Thompson-$F \rtimes \Lambda^*$ dynamic algebra of GoI path weights:
    - `zero`: orthogonal / dead path ($0$),
    - `bk w`: Thompson-$F$ bookkeeping rope (`id`, `del0`, `x_m`, `lift`, `cat`, `rev`),
    - `mu side push`: multiplicative `lam`/`app` branch partial isometries ($\mu_L, \mu_R, \mu_L^*, \mu_R^*$),
    - `fanAt c side push`: exponential `dup` fan partial isometries at dyadic coordinate `c`,
    - `cat`, `rev`: diagrammatic path composition and exact path reversal involution. -/
inductive BKWeight where
  | zero
  | bk (w : FWeight)
  | mu (side : Bool) (push : Bool)
  | fanAt (c : CanonPoint) (side : Bool) (push : Bool)
  | cat (a b : BKWeight)
  | rev (w : BKWeight)
  deriving Repr, DecidableEq

/-- Standard static GoI generator abbreviations. -/
abbrev BKWeight.id : BKWeight := .bk .id
abbrev BKWeight.del0 : BKWeight := .bk .del0
abbrev BKWeight.xShift (m : Nat) (fwd : Bool) : BKWeight := .bk (.xShift m fwd)
abbrev BKWeight.liftF (w : FWeight) (d : Nat) : BKWeight := .bk (.lift w d)
abbrev BKWeight.fanL : BKWeight := .fanAt origin false true
abbrev BKWeight.fanR : BKWeight := .fanAt origin true true
abbrev BKWeight.fanLInv : BKWeight := .fanAt origin false false
abbrev BKWeight.fanRInv : BKWeight := .fanAt origin true false

/-- Concrete GoI context token state:
    - `mStk`: multiplicative (`lam`/`app`) stack,
    - `eStk`: dyadic-coordinate-indexed exponential fan stacks (`CanonPoint → List Bool`). -/
structure GoIState where
  mStk : List Bool
  eStk : CanonPoint → List Bool

theorem GoIState.ext {s1 s2 : GoIState} (hm : s1.mStk = s2.mStk)
    (he : ∀ y, s1.eStk y = s2.eStk y) : s1 = s2 := by
  cases s1; cases s2
  simp only at hm he
  subst hm
  have hfun : _ = _ := funext he
  subst hfun
  rfl

/-- Concrete partial-bijection operational semantics `evalRel w s1 s2` of `BKWeight` on `GoIState`. -/
def evalRel : BKWeight → GoIState → GoIState → Prop
  | .zero, _, _ => False
  | .bk w, s1, s2 =>
      s2.mStk = s1.mStk ∧ ∀ y : CanonPoint, s2.eStk y = s1.eStk (evalF (.rev w) y)
  | .mu side true, s1, s2 =>
      s2.mStk = side :: s1.mStk ∧ ∀ y, s2.eStk y = s1.eStk y
  | .mu side false, s1, s2 =>
      s1.mStk = side :: s2.mStk ∧ ∀ y, s2.eStk y = s1.eStk y
  | .fanAt c side true, s1, s2 =>
      s2.mStk = s1.mStk ∧ s2.eStk c = side :: s1.eStk c ∧
      ∀ y, y ≠ c → s2.eStk y = s1.eStk y
  | .fanAt c side false, s1, s2 =>
      s2.mStk = s1.mStk ∧ s1.eStk c = side :: s2.eStk c ∧
      ∀ y, y ≠ c → s2.eStk y = s1.eStk y
  | .cat a b, s1, s2 => ∃ mid : GoIState, evalRel a s1 mid ∧ evalRel b mid s2
  | .rev w, s1, s2 => evalRel w s2 s1

/-- Exact algebraic equivalence in the dynamic algebra `BKWeight`. -/
def BKEq (a b : BKWeight) : Prop :=
  ∀ s1 s2 : GoIState, evalRel a s1 s2 ↔ evalRel b s1 s2

/-- Non-nullness predicate: a GoI path weight is non-zero iff it transports at least one token. -/
def IsNonNull (w : BKWeight) : Prop :=
  ∃ s1 s2 : GoIState, evalRel w s1 s2

/-- Simultaneous partial-bijection proof: every `BKWeight` is both deterministic and injective. -/
theorem evalRel_partial_bijection (w : BKWeight) :
    (∀ {s s1 s2 : GoIState}, evalRel w s s1 → evalRel w s s2 → s1 = s2) ∧
    (∀ {s1 s2 s : GoIState}, evalRel w s1 s → evalRel w s2 s → s1 = s2) := by
  induction w with
  | zero => exact ⟨fun h _ => False.elim h, fun h _ => False.elim h⟩
  | bk f =>
    refine ⟨?_, ?_⟩
    · intro s s1 s2 ⟨hm1, he1⟩ ⟨hm2, he2⟩
      exact GoIState.ext (hm1.trans hm2.symm) (fun y => (he1 y).trans (he2 y).symm)
    · intro x y z ⟨hm1, he1⟩ ⟨hm2, he2⟩
      apply GoIState.ext (hm1.symm.trans hm2)
      intro p
      have h1 := he1 (evalF f p)
      have h2 := he2 (evalF f p)
      rw [evalF_rev_left] at h1 h2
      exact h1.symm.trans h2
  | mu side push =>
    cases push
    · refine ⟨?_, ?_⟩
      · intro s s1 s2 ⟨hm1, he1⟩ ⟨hm2, he2⟩
        have hm : side :: s1.mStk = side :: s2.mStk := hm1.symm.trans hm2
        exact GoIState.ext (List.cons.inj hm).2 (fun y => (he1 y).trans (he2 y).symm)
      · intro x y z ⟨hm1, he1⟩ ⟨hm2, he2⟩
        exact GoIState.ext (hm1.trans hm2.symm) (fun p => (he1 p).symm.trans (he2 p))
    · refine ⟨?_, ?_⟩
      · intro s s1 s2 ⟨hm1, he1⟩ ⟨hm2, he2⟩
        exact GoIState.ext (hm1.trans hm2.symm) (fun y => (he1 y).trans (he2 y).symm)
      · intro x y z ⟨hm1, he1⟩ ⟨hm2, he2⟩
        have hm : side :: x.mStk = side :: y.mStk := hm1.symm.trans hm2
        exact GoIState.ext (List.cons.inj hm).2 (fun p => (he1 p).symm.trans (he2 p))
  | fanAt c side push =>
    cases push
    · refine ⟨?_, ?_⟩
      · intro s s1 s2 ⟨hm1, hc1, ho1⟩ ⟨hm2, hc2, ho2⟩
        apply GoIState.ext (hm1.trans hm2.symm)
        intro y
        by_cases hy : y = c
        · subst hy
          have hcons : side :: s1.eStk y = side :: s2.eStk y := hc1.symm.trans hc2
          exact (List.cons.inj hcons).2
        · exact (ho1 y hy).trans (ho2 y hy).symm
      · intro x y z ⟨hm1, hc1, ho1⟩ ⟨hm2, hc2, ho2⟩
        apply GoIState.ext (hm1.symm.trans hm2)
        intro p
        by_cases hp : p = c
        · subst hp; exact hc1.trans hc2.symm
        · exact (ho1 p hp).symm.trans (ho2 p hp)
    · refine ⟨?_, ?_⟩
      · intro s s1 s2 ⟨hm1, hc1, ho1⟩ ⟨hm2, hc2, ho2⟩
        apply GoIState.ext (hm1.trans hm2.symm)
        intro y
        by_cases hy : y = c
        · subst hy; exact hc1.trans hc2.symm
        · exact (ho1 y hy).trans (ho2 y hy).symm
      · intro x y z ⟨hm1, hc1, ho1⟩ ⟨hm2, hc2, ho2⟩
        apply GoIState.ext (hm1.symm.trans hm2)
        intro p
        by_cases hp : p = c
        · subst hp
          have hcons : side :: x.eStk p = side :: y.eStk p := hc1.symm.trans hc2
          exact (List.cons.inj hcons).2
        · exact (ho1 p hp).symm.trans (ho2 p hp)
  | cat a b iha ihb =>
    refine ⟨?_, ?_⟩
    · intro s s1 s2 ⟨m1, ha1, hb1⟩ ⟨m2, ha2, hb2⟩
      have hm : m1 = m2 := iha.1 ha1 ha2
      subst hm; exact ihb.1 hb1 hb2
    · intro x y z ⟨m1, ha1, hb1⟩ ⟨m2, ha2, hb2⟩
      have hm : m1 = m2 := ihb.2 hb1 hb2
      subst hm; exact iha.2 ha1 ha2
  | rev w ih =>
    exact ⟨fun h1 h2 => ih.2 h1 h2, fun h1 h2 => ih.1 h1 h2⟩

/-- Every `BKWeight` acts deterministically (functional partial map). -/
theorem evalRel_deterministic (w : BKWeight) {s s1 s2 : GoIState}
    (h1 : evalRel w s s1) (h2 : evalRel w s s2) : s1 = s2 :=
  (evalRel_partial_bijection w).1 h1 h2

/-- Every `BKWeight` is injective (exact partial bijection on `GoIState`). -/
theorem evalRel_injective (w : BKWeight) {s1 s2 s : GoIState}
    (h1 : evalRel w s1 s) (h2 : evalRel w s2 s) : s1 = s2 :=
  (evalRel_partial_bijection w).2 h1 h2

/-! ### 1.4 Fundamental Equivalence, Monoid, Involution, & Faithfulness Theorems -/

theorem bkEq_refl (a : BKWeight) : BKEq a a := fun _ _ => Iff.rfl
theorem bkEq_symm {a b : BKWeight} (h : BKEq a b) : BKEq b a := fun s1 s2 => (h s1 s2).symm
theorem bkEq_trans {a b c : BKWeight} (h1 : BKEq a b) (h2 : BKEq b c) : BKEq a c :=
  fun s1 s2 => (h1 s1 s2).trans (h2 s1 s2)

theorem bkEq_cat_congr {a1 a2 b1 b2 : BKWeight} (ha : BKEq a1 a2) (hb : BKEq b1 b2) :
    BKEq (.cat a1 b1) (.cat a2 b2) := by
  intro s1 s2
  constructor
  · rintro ⟨m, h1, h2⟩; exact ⟨m, (ha s1 m).mp h1, (hb m s2).mp h2⟩
  · rintro ⟨m, h1, h2⟩; exact ⟨m, (ha s1 m).mpr h1, (hb m s2).mpr h2⟩

theorem bkEq_rev_congr {a b : BKWeight} (h : BKEq a b) : BKEq (.rev a) (.rev b) :=
  fun s1 s2 => h s2 s1

theorem nonNull_congr {a b : BKWeight} (h : BKEq a b) : IsNonNull a ↔ IsNonNull b := by
  constructor
  · rintro ⟨s1, s2, hs⟩; exact ⟨s1, s2, (h s1 s2).mp hs⟩
  · rintro ⟨s1, s2, hs⟩; exact ⟨s1, s2, (h s1 s2).mpr hs⟩

theorem not_nonNull_zero : ¬ IsNonNull .zero := by
  rintro ⟨_, _, h⟩; cases h

theorem nonNull_bk (w : FWeight) : IsNonNull (.bk w) := by
  refine ⟨⟨[], fun _ => []⟩, ⟨[], fun _ => []⟩, rfl, fun _ => rfl⟩

theorem bkEq_cat_assoc (a b c : BKWeight) : BKEq (.cat (.cat a b) c) (.cat a (.cat b c)) := by
  intro s1 s2
  constructor
  · rintro ⟨m2, ⟨m1, h1, h2⟩, h3⟩; exact ⟨m1, h1, m2, h2, h3⟩
  · rintro ⟨m1, h1, m2, h2, h3⟩; exact ⟨m2, ⟨m1, h1, h2⟩, h3⟩

theorem bkEq_id_left (a : BKWeight) : BKEq (.cat .id a) a := by
  intro s1 s2
  constructor
  · rintro ⟨m, ⟨hm, he⟩, ha⟩
    have hms : m = s1 := GoIState.ext hm he
    subst hms; exact ha
  · intro ha
    exact ⟨s1, ⟨rfl, fun _ => rfl⟩, ha⟩

theorem bkEq_id_right (a : BKWeight) : BKEq (.cat a .id) a := by
  intro s1 s2
  constructor
  · rintro ⟨m, ha, ⟨hm, he⟩⟩
    have hms : s2 = m := GoIState.ext hm he
    subst hms; exact ha
  · intro ha
    exact ⟨s2, ha, ⟨rfl, fun _ => rfl⟩⟩

theorem bkEq_zero_left (a : BKWeight) : BKEq (.cat .zero a) .zero := by
  intro s1 s2
  constructor
  · rintro ⟨_, h, _⟩; exact h
  · intro h; cases h

theorem bkEq_zero_right (a : BKWeight) : BKEq (.cat a .zero) .zero := by
  intro s1 s2
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro h; cases h

theorem bkEq_rev_rev (a : BKWeight) : BKEq (.rev (.rev a)) a := fun _ _ => Iff.rfl

theorem bkEq_rev_cat (a b : BKWeight) : BKEq (.rev (.cat a b)) (.cat (.rev b) (.rev a)) := by
  intro s1 s2
  constructor
  · rintro ⟨m, ha, hb⟩; exact ⟨m, hb, ha⟩
  · rintro ⟨m, hb, ha⟩; exact ⟨m, ha, hb⟩

theorem bkEq_rev_id : BKEq (.rev .id) .id := by
  intro s1 s2
  constructor
  · rintro ⟨hm, he⟩; exact ⟨hm.symm, fun y => (he y).symm⟩
  · rintro ⟨hm, he⟩; exact ⟨hm.symm, fun y => (he y).symm⟩

theorem bkEq_bk_congr {w1 w2 : FWeight} (h : FEq w1 w2) : BKEq (.bk w1) (.bk w2) := by
  have hr : FEq (.rev w1) (.rev w2) := feq_rev_congr h
  intro s1 s2
  constructor
  · rintro ⟨hm, he⟩; exact ⟨hm, fun y => by rw [he y, hr y]⟩
  · rintro ⟨hm, he⟩; exact ⟨hm, fun y => by rw [he y, hr y]⟩

theorem bkEq_bk_cat (w1 w2 : FWeight) : BKEq (.cat (.bk w1) (.bk w2)) (.bk (.cat w1 w2)) := by
  intro s1 s2
  constructor
  · rintro ⟨m, ⟨hm1, he1⟩, ⟨hm2, he2⟩⟩
    refine ⟨hm2.trans hm1, fun y => ?_⟩
    rw [he2 y, he1 (evalF (.rev w2) y)]
    rfl
  · rintro ⟨hm, he⟩
    refine ⟨⟨s1.mStk, fun y => s1.eStk (evalF (.rev w1) y)⟩, ⟨rfl, fun _ => rfl⟩, ⟨hm, fun y => ?_⟩⟩
    exact he y

theorem bkEq_bk_rev (w : FWeight) : BKEq (.rev (.bk w)) (.bk (.rev w)) := by
  intro s1 s2
  constructor
  · rintro ⟨hm, he⟩
    refine ⟨hm.symm, fun y => ?_⟩
    have h := he (evalF w y)
    rw [evalF_rev_left] at h
    exact h.symm
  · rintro ⟨hm, he⟩
    refine ⟨hm.symm, fun y => ?_⟩
    have h := he (evalF (.rev w) y)
    have hrr : evalF (.rev (.rev w)) (evalF (.rev w) y) = y := evalF_rev_right w y
    rw [hrr] at h
    exact h.symm

/-- **Exact Faithfulness Theorem (`bkEq_bk_iff_feq`)**:
    The embedding `bk : FWeight → BKWeight` into the GoI dynamic algebra is 100% faithful
    (zero collapse): two Thompson-$F$ ropes have equal `BKWeight` semantics iff they induce
    the exact same bijection on every `CanonPoint`! -/
theorem bkEq_bk_iff_feq (w1 w2 : FWeight) : BKEq (.bk w1) (.bk w2) ↔ FEq w1 w2 := by
  constructor
  · intro hbk x
    let s1 : GoIState := ⟨[], fun p => if p = x then [true] else []⟩
    let s2 : GoIState := ⟨[], fun p => s1.eStk (evalF (.rev w1) p)⟩
    have h1 : evalRel (.bk w1) s1 s2 := ⟨rfl, fun _ => rfl⟩
    have h2 : evalRel (.bk w2) s1 s2 := (hbk s1 s2).mp h1
    have hy := h2.2 (evalF w1 x)
    have hl : s2.eStk (evalF w1 x) = [true] := by
      simp [s2, s1, evalF_rev_left]
    rw [hl] at hy
    simp only [s1] at hy
    by_cases heq : evalF (.rev w2) (evalF w1 x) = x
    · have h3 := congrArg (evalF w2) heq
      rwa [evalF_rev_right] at h3
    · rw [if_neg heq] at hy
      cases hy
  · exact bkEq_bk_congr

/-! ### 1.5 Exact Girard $\Lambda^*$ Orthogonality, Conjugation, & All 7 S8S10 Surgery Laws -/

theorem bkEq_mu_ann_same (s : Bool) : BKEq (.cat (.mu s true) (.mu s false)) .id := by
  intro s1 s2
  constructor
  · rintro ⟨m, ⟨hm1, he1⟩, ⟨hm2, he2⟩⟩
    have hcons : s :: s1.mStk = s :: s2.mStk := hm1.symm.trans hm2
    exact ⟨(List.cons.inj hcons).2.symm, fun y => (he2 y).trans (he1 y)⟩
  · rintro ⟨hm, he⟩
    exact ⟨⟨s :: s1.mStk, s1.eStk⟩, ⟨rfl, fun _ => rfl⟩, ⟨by rw [hm], he⟩⟩

theorem bkEq_mu_ann_diff (s : Bool) : BKEq (.cat (.mu s true) (.mu (!s) false)) .zero := by
  intro s1 s2
  constructor
  · rintro ⟨m, ⟨hm1, _⟩, ⟨hm2, _⟩⟩
    have hcons : s :: s1.mStk = (!s) :: s2.mStk := hm1.symm.trans hm2
    have hhd := (List.cons.inj hcons).1
    cases s <;> cases hhd
  · intro h; cases h

theorem bkEq_fan_ann_same (c : CanonPoint) (s : Bool) :
    BKEq (.cat (.fanAt c s true) (.fanAt c s false)) .id := by
  intro s1 s2
  constructor
  · rintro ⟨m, ⟨hm1, hc1, ho1⟩, ⟨hm2, hc2, ho2⟩⟩
    refine ⟨hm2.trans hm1, fun y => ?_⟩
    by_cases hy : y = c
    · subst hy
      have hcons : s :: s1.eStk y = s :: s2.eStk y := hc1.symm.trans hc2
      exact (List.cons.inj hcons).2.symm
    · exact (ho2 y hy).trans (ho1 y hy)
  · rintro ⟨hm, he⟩
    let mid : GoIState := ⟨s1.mStk, fun y => if y = c then s :: s1.eStk c else s1.eStk y⟩
    have he' : ∀ y, s2.eStk y = s1.eStk y := fun y => (he y).trans (by rfl)
    refine ⟨mid, ⟨rfl, by simp [mid], fun y hy => by simp [mid, hy]⟩,
            ⟨hm, by simp [mid, he' c], fun y hy => by simp [mid, hy, he' y]⟩⟩

theorem bkEq_fan_ann_diff (c : CanonPoint) (s : Bool) :
    BKEq (.cat (.fanAt c s true) (.fanAt c (!s) false)) .zero := by
  intro s1 s2
  constructor
  · rintro ⟨m, ⟨_, hc1, _⟩, ⟨_, hc2, _⟩⟩
    have hcons : s :: s1.eStk c = (!s) :: s2.eStk c := hc1.symm.trans hc2
    have hhd := (List.cons.inj hcons).1
    cases s <;> cases hhd
  · intro h; cases h

/-- Disjoint-coordinate fans commute identically in `BKWeight` (`c1 ≠ c2`). -/
theorem bkEq_fan_comm {c1 c2 : CanonPoint} (hne : c1 ≠ c2) (s1 s2 : Bool) :
    BKEq (.cat (.fanAt c1 s1 true) (.fanAt c2 s2 false))
         (.cat (.fanAt c2 s2 false) (.fanAt c1 s1 true)) := by
  intro st1 st2
  constructor
  · rintro ⟨m, ⟨hm1, hc1, ho1⟩, ⟨hm2, hc2, ho2⟩⟩
    have hne' : c2 ≠ c1 := hne.symm
    let m' : GoIState :=
      ⟨st1.mStk, fun y => if y = c2 then st2.eStk c2 else st1.eStk y⟩
    refine ⟨m', ?_, ?_⟩
    · refine ⟨rfl, ?_, fun y hy => by simp [m', hy]⟩
      have h1 : st1.eStk c2 = m.eStk c2 := (ho1 c2 hne').symm
      simp only [m', ↓reduceIte]
      exact h1.trans hc2
    · refine ⟨hm2.trans hm1, ?_, ?_⟩
      · have h2 : st2.eStk c1 = m.eStk c1 := ho2 c1 hne
        simp only [m', hne, ↓reduceIte]
        exact h2.trans hc1
      · intro y hy1
        by_cases hy2 : y = c2
        · subst hy2; simp [m']
        · simp only [m', hy2, ↓reduceIte]
          exact (ho2 y hy2).trans (ho1 y hy1)
  · rintro ⟨m, ⟨hm1, hc1, ho1⟩, ⟨hm2, hc2, ho2⟩⟩
    have hne' : c2 ≠ c1 := hne.symm
    let m' : GoIState :=
      ⟨st1.mStk, fun y => if y = c1 then s1 :: st1.eStk c1 else st1.eStk y⟩
    refine ⟨m', ⟨rfl, by simp [m'], fun y hy => by simp [m', hy]⟩, ?_⟩
    refine ⟨hm2.trans hm1, ?_, ?_⟩
    · simp only [m', hne', ↓reduceIte]
      have h2 : st2.eStk c2 = m.eStk c2 := ho2 c2 hne'
      rw [h2]
      exact hc1
    · intro y hy2
      by_cases hy1 : y = c1
      · rw [hy1]
        simp only [m', ↓reduceIte]
        have h1 : m.eStk c1 = st1.eStk c1 := ho1 c1 hne
        rw [hc2, h1]
      · simp only [m', hy1, ↓reduceIte]
        exact (ho2 y hy1).trans (ho1 y hy2)

theorem bkEq_bk_mu_comm (w : FWeight) (s push : Bool) :
    BKEq (.cat (.bk w) (.mu s push)) (.cat (.mu s push) (.bk w)) := by
  intro st1 st2
  cases push
  · constructor
    · rintro ⟨m, ⟨hm1, he1⟩, ⟨hm2, he2⟩⟩
      refine ⟨⟨st2.mStk, st1.eStk⟩, ⟨hm1.symm.trans hm2, fun _ => rfl⟩,
              ⟨rfl, fun y => (he2 y).trans (he1 y)⟩⟩
    · rintro ⟨m, ⟨hm1, he1⟩, ⟨hm2, he2⟩⟩
      refine ⟨⟨st1.mStk, st2.eStk⟩, ⟨rfl, fun y => (he2 y).trans (he1 _)⟩,
              ⟨hm1.trans (by rw [hm2]), fun _ => rfl⟩⟩
  · constructor
    · rintro ⟨m, ⟨hm1, he1⟩, ⟨hm2, he2⟩⟩
      refine ⟨⟨s :: st1.mStk, st1.eStk⟩, ⟨rfl, fun _ => rfl⟩,
              ⟨hm2.trans (by rw [hm1]), fun y => (he2 y).trans (he1 y)⟩⟩
    · rintro ⟨m, ⟨hm1, he1⟩, ⟨hm2, he2⟩⟩
      refine ⟨⟨st1.mStk, st2.eStk⟩, ⟨rfl, fun y => (he2 y).trans (he1 _)⟩,
              ⟨hm2.trans hm1, fun _ => rfl⟩⟩

theorem bkEq_fan_mu_comm (c : CanonPoint) (sf pf sm pm : Bool) :
    BKEq (.cat (.fanAt c sf pf) (.mu sm pm)) (.cat (.mu sm pm) (.fanAt c sf pf)) := by
  intro st1 st2
  cases pf <;> cases pm
  · constructor
    · rintro ⟨m, ⟨hm1, hc1, ho1⟩, ⟨hm2, he2⟩⟩
      refine ⟨⟨st2.mStk, st1.eStk⟩, ⟨hm1.symm.trans hm2, fun _ => rfl⟩,
              ⟨rfl, hc1.trans (by rw [he2 c]), fun y hy => (he2 y).trans (ho1 y hy)⟩⟩
    · rintro ⟨m, ⟨hm1, he1⟩, ⟨hm2, hc2, ho2⟩⟩
      refine ⟨⟨st1.mStk, st2.eStk⟩, ⟨rfl, (he1 c).symm.trans hc2, fun y hy => (ho2 y hy).trans (he1 y)⟩,
              ⟨hm1.trans (by rw [hm2]), fun _ => rfl⟩⟩
  · constructor
    · rintro ⟨m, ⟨hm1, hc1, ho1⟩, ⟨hm2, he2⟩⟩
      refine ⟨⟨sm :: st1.mStk, st1.eStk⟩, ⟨rfl, fun _ => rfl⟩,
              ⟨hm2.trans (by rw [hm1]), hc1.trans (by rw [he2 c]), fun y hy => (he2 y).trans (ho1 y hy)⟩⟩
    · rintro ⟨m, ⟨hm1, he1⟩, ⟨hm2, hc2, ho2⟩⟩
      refine ⟨⟨st1.mStk, st2.eStk⟩, ⟨rfl, (he1 c).symm.trans hc2, fun y hy => (ho2 y hy).trans (he1 y)⟩,
              ⟨hm2.trans hm1, fun _ => rfl⟩⟩
  · constructor
    · rintro ⟨m, ⟨hm1, hc1, ho1⟩, ⟨hm2, he2⟩⟩
      refine ⟨⟨st2.mStk, st1.eStk⟩, ⟨hm1.symm.trans hm2, fun _ => rfl⟩,
              ⟨rfl, (he2 c).trans hc1, fun y hy => (he2 y).trans (ho1 y hy)⟩⟩
    · rintro ⟨m, ⟨hm1, he1⟩, ⟨hm2, hc2, ho2⟩⟩
      refine ⟨⟨st1.mStk, st2.eStk⟩, ⟨rfl, hc2.trans (by rw [he1 c]), fun y hy => (ho2 y hy).trans (he1 y)⟩,
              ⟨hm1.trans (by rw [hm2]), fun _ => rfl⟩⟩
  · constructor
    · rintro ⟨m, ⟨hm1, hc1, ho1⟩, ⟨hm2, he2⟩⟩
      refine ⟨⟨sm :: st1.mStk, st1.eStk⟩, ⟨rfl, fun _ => rfl⟩,
              ⟨hm2.trans (by rw [hm1]), (he2 c).trans hc1, fun y hy => (he2 y).trans (ho1 y hy)⟩⟩
    · rintro ⟨m, ⟨hm1, he1⟩, ⟨hm2, hc2, ho2⟩⟩
      refine ⟨⟨st1.mStk, st2.eStk⟩, ⟨rfl, hc2.trans (by rw [he1 c]), fun y hy => (ho2 y hy).trans (he1 y)⟩,
              ⟨hm2.trans hm1, fun _ => rfl⟩⟩

/-- **Fundamental Thompson-$F$ / $\Lambda^*$ Conjugation Law**:
    Pushing a fan at coordinate `c` past any Thompson-$F$ rope `w` transports its coordinate
    bijectively to `evalF w c`:
      `fanAt c s push · bk w ≈ bk w · fanAt (evalF w c) s push`. -/
theorem bkEq_fan_bk_conj (c : CanonPoint) (s push : Bool) (w : FWeight) :
    BKEq (.cat (.fanAt c s push) (.bk w)) (.cat (.bk w) (.fanAt (evalF w c) s push)) := by
  intro st1 st2
  cases push
  · constructor
    · rintro ⟨m, ⟨hm1, hc1, ho1⟩, ⟨hm2, he2⟩⟩
      let m' : GoIState := ⟨st1.mStk, fun y => st1.eStk (evalF (.rev w) y)⟩
      refine ⟨m', ⟨rfl, fun _ => rfl⟩, ⟨hm2.trans hm1, ?_, ?_⟩⟩
      · have h1 := he2 (evalF w c)
        rw [evalF_rev_left] at h1
        simp only [m', evalF_rev_left]
        rw [hc1, h1]
      · intro y hy
        have hne : evalF (.rev w) y ≠ c := by
          intro heq
          apply hy
          have := congrArg (evalF w) heq
          rwa [evalF_rev_right] at this
        simp only [m']
        exact (he2 y).trans (ho1 (evalF (.rev w) y) hne)
    · rintro ⟨m, ⟨hm1, he1⟩, ⟨hm2, hc2, ho2⟩⟩
      let m' : GoIState := ⟨st1.mStk, fun y => st2.eStk (evalF w y)⟩
      refine ⟨m', ⟨rfl, ?_, ?_⟩, ⟨hm2.trans hm1, fun y => by simp [m', evalF_rev_right]⟩⟩
      · have h1 := he1 (evalF w c)
        rw [evalF_rev_left] at h1
        simp only [m']
        exact h1.symm.trans hc2
      · intro y hy
        have hne : evalF w y ≠ evalF w c := fun heq => hy (evalF_injective w heq)
        have h1 := ho2 (evalF w y) hne
        have h2 := he1 (evalF w y)
        rw [evalF_rev_left] at h2
        simp only [m']
        exact h1.trans h2
  · constructor
    · rintro ⟨m, ⟨hm1, hc1, ho1⟩, ⟨hm2, he2⟩⟩
      let m' : GoIState := ⟨st1.mStk, fun y => st1.eStk (evalF (.rev w) y)⟩
      refine ⟨m', ⟨rfl, fun _ => rfl⟩, ⟨hm2.trans hm1, ?_, ?_⟩⟩
      · have h1 := he2 (evalF w c)
        rw [evalF_rev_left] at h1
        simp only [m', evalF_rev_left]
        exact h1.trans hc1
      · intro y hy
        have hne : evalF (.rev w) y ≠ c := by
          intro heq
          apply hy
          have := congrArg (evalF w) heq
          rwa [evalF_rev_right] at this
        simp only [m']
        exact (he2 y).trans (ho1 (evalF (.rev w) y) hne)
    · rintro ⟨m, ⟨hm1, he1⟩, ⟨hm2, hc2, ho2⟩⟩
      let m' : GoIState := ⟨st1.mStk, fun y => st2.eStk (evalF w y)⟩
      refine ⟨m', ⟨rfl, ?_, ?_⟩, ⟨hm2.trans hm1, fun y => by simp [m', evalF_rev_right]⟩⟩
      · have h1 := he1 (evalF w c)
        rw [evalF_rev_left] at h1
        simp only [m']
        exact hc2.trans (by rw [h1])
      · intro y hy
        have hne : evalF w y ≠ evalF w c := fun heq => hy (evalF_injective w heq)
        have h1 := ho2 (evalF w y) hne
        have h2 := he1 (evalF w y)
        rw [evalF_rev_left] at h2
        simp only [m']
        exact h1.trans h2

/-- Reverse conjugation law: pulling a fan backward across `w` transports `c` to `evalF (.rev w) c`. -/
theorem bkEq_bk_fan_conj (w : FWeight) (c : CanonPoint) (s push : Bool) :
    BKEq (.cat (.bk w) (.fanAt c s push)) (.cat (.fanAt (evalF (.rev w) c) s push) (.bk w)) := by
  have h := bkEq_fan_bk_conj (evalF (.rev w) c) s push w
  rw [evalF_rev_right] at h
  exact bkEq_symm h

/-! ### 1.6 Exact Algebraic Surgery Identities for All Local S8S10 Rewrite Rules -/

/-- **Rule 1 (`beta`: `lam(sc) —w→ app`)**:
    Matching ports (`j = k`) fuse cleanly into `bk (sc · w)`; mismatched ports (`j ≠ k`) annihilate to `zero`. -/
theorem bkEq_beta_exact (sc w : FWeight) (j k : Bool) :
    BKEq (.cat (.cat (.bk sc) (.mu j true)) (.cat (.bk w) (.mu k false)))
         (if j = k then .bk (.cat sc w) else .zero) := by
  have h1a := bkEq_cat_assoc (.bk sc) (.mu j true) (.cat (.bk w) (.mu k false))
  have h1b := bkEq_cat_congr (bkEq_refl (.bk sc))
    (bkEq_symm (bkEq_cat_assoc (.mu j true) (.bk w) (.mu k false)))
  have h1c := bkEq_cat_congr (bkEq_refl (.bk sc))
    (bkEq_cat_congr (bkEq_symm (bkEq_bk_mu_comm w j true)) (bkEq_refl (.mu k false)))
  have h1d := bkEq_cat_congr (bkEq_refl (.bk sc))
    (bkEq_cat_assoc (.bk w) (.mu j true) (.mu k false))
  have h1e := bkEq_symm (bkEq_cat_assoc (.bk sc) (.bk w) (.cat (.mu j true) (.mu k false)))
  have h1 : BKEq (.cat (.cat (.bk sc) (.mu j true)) (.cat (.bk w) (.mu k false)))
                 (.cat (.cat (.bk sc) (.bk w)) (.cat (.mu j true) (.mu k false))) :=
    bkEq_trans h1a (bkEq_trans h1b (bkEq_trans h1c (bkEq_trans h1d h1e)))
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    exact bkEq_trans h1
      (bkEq_trans (bkEq_cat_congr (bkEq_bk_cat sc w) (bkEq_mu_ann_same j)) (bkEq_id_right _))
  · have hk : k = !j := by cases j <;> cases k <;> simp at hjk ⊢
    subst hk
    simp only [hjk, ↓reduceIte]
    exact bkEq_trans h1
      (bkEq_trans (bkEq_cat_congr (bkEq_refl _) (bkEq_mu_ann_diff j)) (bkEq_zero_right _))

/-- **Rule 2 (`dupAnn`: `dupPos(pA) —w→ dupNeg(pB)` when `(pA · w)(o) = pB(o)`)**:
    Matching branches (`i = j`) cancel to `bk w`; cross-branches (`i ≠ j`) annihilate to `zero`. -/
theorem bkEq_dupAnn_exact {pA w pB : FWeight} (hAnn : fanPairingVerdict pA w pB = true) (i j : Bool) :
    BKEq (.cat (.fanAt (evalF pA origin) i true)
               (.cat (.bk w) (.fanAt (evalF pB origin) j false)))
         (if i = j then .bk w else .zero) := by
  have heq : evalF w (evalF pA origin) = evalF pB origin :=
    (fanPairingVerdict_eq_true_iff pA w pB).mp hAnn
  have h1 : BKEq (.cat (.fanAt (evalF pA origin) i true)
                       (.cat (.bk w) (.fanAt (evalF pB origin) j false)))
                 (.cat (.bk w)
                       (.cat (.fanAt (evalF pB origin) i true)
                             (.fanAt (evalF pB origin) j false))) := by
    have hconj := bkEq_fan_bk_conj (evalF pA origin) i true w
    rw [heq] at hconj
    exact bkEq_trans (bkEq_symm (bkEq_cat_assoc _ _ _))
      (bkEq_trans (bkEq_cat_congr hconj (bkEq_refl _)) (bkEq_cat_assoc _ _ _))
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    exact bkEq_trans h1
      (bkEq_trans (bkEq_cat_congr (bkEq_refl _) (bkEq_fan_ann_same _ i)) (bkEq_id_right _))
  · have hj : j = !i := by cases i <;> cases j <;> simp at hij ⊢
    subst hj
    simp only [hij, ↓reduceIte]
    exact bkEq_trans h1
      (bkEq_trans (bkEq_cat_congr (bkEq_refl _) (bkEq_fan_ann_diff _ i)) (bkEq_zero_right _))

/-- **Rule 3 (`dupComm`: `dupPos(pA) —w→ dupNeg(pB)` when `(pA · w)(o) ≠ pB(o)`)**:
    Exact 4-way crossbar commutation preserving path weights on EVERY `(i, j) ∈ {L, R}²`! -/
theorem bkEq_dupComm_exact {pA w pB : FWeight} (hComm : fanPairingVerdict pA w pB = false)
    (i j : Bool) :
    BKEq (.cat (.fanAt (evalF pA origin) i true)
               (.cat (.bk w) (.fanAt (evalF pB origin) j false)))
         (.cat (.fanAt (evalF (.cat pB (.rev w)) origin) j false)
               (.cat (.bk w) (.fanAt (evalF (.cat pA w) origin) i true))) := by
  have hne : evalF w (evalF pA origin) ≠ evalF pB origin :=
    (fanPairingVerdict_eq_false_iff pA w pB).mp hComm
  have hL : BKEq (.cat (.fanAt (evalF pA origin) i true)
                       (.cat (.bk w) (.fanAt (evalF pB origin) j false)))
                 (.cat (.bk w)
                       (.cat (.fanAt (evalF w (evalF pA origin)) i true)
                             (.fanAt (evalF pB origin) j false))) :=
    bkEq_trans (bkEq_symm (bkEq_cat_assoc _ _ _))
      (bkEq_trans (bkEq_cat_congr (bkEq_fan_bk_conj (evalF pA origin) i true w) (bkEq_refl _))
                  (bkEq_cat_assoc _ _ _))
  have hM : BKEq (.cat (.bk w)
                       (.cat (.fanAt (evalF w (evalF pA origin)) i true)
                             (.fanAt (evalF pB origin) j false)))
                 (.cat (.bk w)
                       (.cat (.fanAt (evalF pB origin) j false)
                             (.fanAt (evalF w (evalF pA origin)) i true))) :=
    bkEq_cat_congr (bkEq_refl _) (bkEq_fan_comm hne i j)
  have hR : BKEq (.cat (.bk w)
                       (.cat (.fanAt (evalF pB origin) j false)
                             (.fanAt (evalF w (evalF pA origin)) i true)))
                 (.cat (.fanAt (evalF (.cat pB (.rev w)) origin) j false)
                       (.cat (.bk w) (.fanAt (evalF (.cat pA w) origin) i true))) := by
    have hpull := bkEq_bk_fan_conj w (evalF pB origin) j false
    exact bkEq_trans (bkEq_symm (bkEq_cat_assoc _ _ _))
      (bkEq_trans (bkEq_cat_congr hpull (bkEq_refl _)) (bkEq_cat_assoc _ _ _))
  exact bkEq_trans hL (bkEq_trans hM hR)

/-- **Rule 4 (`dupApp`: `dupPos(pA) —w→ app`)**:
    Exact fan-application commutation transporting `pA ↦ pA · w`! -/
theorem bkEq_dupApp_exact (pA w : FWeight) (i j : Bool) :
    BKEq (.cat (.fanAt (evalF pA origin) i true) (.cat (.bk w) (.mu j false)))
         (.cat (.bk w) (.cat (.mu j false) (.fanAt (evalF (.cat pA w) origin) i true))) := by
  have h1 := bkEq_trans
    (bkEq_symm (bkEq_cat_assoc (.fanAt (evalF pA origin) i true) (.bk w) (.mu j false)))
    (bkEq_trans
      (bkEq_cat_congr (bkEq_fan_bk_conj (evalF pA origin) i true w) (bkEq_refl (.mu j false)))
      (bkEq_cat_assoc (.bk w) (.fanAt (evalF w (evalF pA origin)) i true) (.mu j false)))
  have h2 := bkEq_cat_congr (bkEq_refl (.bk w))
    (bkEq_fan_mu_comm (evalF w (evalF pA origin)) i true j false)
  exact bkEq_trans h1 h2

/-- **Rule 5 (`dupLam`: `lam(sc) —w→ dupNeg(pB)`)**:
    Exact lambda-fan commutation transporting `pB ↦ pB · (sc · w)^{-1}`! -/
theorem bkEq_dupLam_exact (sc w pB : FWeight) (j i : Bool) :
    BKEq (.cat (.cat (.bk sc) (.mu j true))
               (.cat (.bk w) (.fanAt (evalF pB origin) i false)))
         (.cat (.fanAt (evalF (.cat pB (.rev (.cat sc w))) origin) i false)
               (.cat (.cat (.bk sc) (.mu j true)) (.bk w))) := by
  let fB : BKWeight := .fanAt (evalF pB origin) i false
  have h1 : BKEq (.cat (.cat (.bk sc) (.mu j true)) (.cat (.bk w) fB))
                 (.cat (.cat (.bk sc) (.bk w)) (.cat (.mu j true) fB)) := by
    have ha := bkEq_cat_assoc (.bk sc) (.mu j true) (.cat (.bk w) fB)
    have hb := bkEq_cat_congr (bkEq_refl (.bk sc))
      (bkEq_symm (bkEq_cat_assoc (.mu j true) (.bk w) fB))
    have hc := bkEq_cat_congr (bkEq_refl (.bk sc))
      (bkEq_cat_congr (bkEq_symm (bkEq_bk_mu_comm w j true)) (bkEq_refl fB))
    have hd := bkEq_cat_congr (bkEq_refl (.bk sc))
      (bkEq_cat_assoc (.bk w) (.mu j true) fB)
    have he := bkEq_symm (bkEq_cat_assoc (.bk sc) (.bk w) (.cat (.mu j true) fB))
    exact bkEq_trans ha (bkEq_trans hb (bkEq_trans hc (bkEq_trans hd he)))
  have h2 : BKEq (.cat (.cat (.bk sc) (.bk w)) (.cat (.mu j true) fB))
                 (.cat (.cat (.bk (.cat sc w)) fB) (.mu j true)) := by
    have hsw := bkEq_cat_congr (bkEq_bk_cat sc w)
      (bkEq_symm (bkEq_fan_mu_comm (evalF pB origin) i false j true))
    exact bkEq_trans hsw (bkEq_symm (bkEq_cat_assoc (.bk (.cat sc w)) fB (.mu j true)))
  have h3 : BKEq (.cat (.cat (.bk (.cat sc w)) fB) (.mu j true))
                 (.cat (.fanAt (evalF (.cat pB (.rev (.cat sc w))) origin) i false)
                       (.cat (.bk (.cat sc w)) (.mu j true))) :=
    bkEq_trans (bkEq_cat_congr (bkEq_bk_fan_conj (.cat sc w) (evalF pB origin) i false) (bkEq_refl (.mu j true)))
               (bkEq_cat_assoc (.fanAt (evalF (.cat pB (.rev (.cat sc w))) origin) i false) (.bk (.cat sc w)) (.mu j true))
  have h4 : BKEq (.cat (.bk (.cat sc w)) (.mu j true))
                 (.cat (.cat (.bk sc) (.mu j true)) (.bk w)) := by
    have hsplit := bkEq_cat_congr (bkEq_symm (bkEq_bk_cat sc w)) (bkEq_refl (.mu j true))
    have hassoc := bkEq_cat_assoc (.bk sc) (.bk w) (.mu j true)
    have hcomm := bkEq_cat_congr (bkEq_refl (.bk sc)) (bkEq_bk_mu_comm w j true)
    have hback := bkEq_symm (bkEq_cat_assoc (.bk sc) (.mu j true) (.bk w))
    exact bkEq_trans hsplit (bkEq_trans hassoc (bkEq_trans hcomm hback))
  exact bkEq_trans h1 (bkEq_trans h2 (bkEq_trans h3 (bkEq_cat_congr (bkEq_refl _) h4)))

/-- Exact agreement between `dupLam`'s trajectory `q · x_0` (`sc = del0`) and the Pure-$F^+$
    orbit closure `x_0 · lift(q, 1)` on every non-sub-unit point (`slot ≥ 1 ∨ stk = []`). -/
theorem dupLam_nonSubUnit_eq_orbit (q : FWeight)
    (hnsu : 1 ≤ (evalF q origin).slot ∨ (evalF q origin).stk = []) :
    evalF (.cat q (.rev .del0)) origin =
      evalF (.cat (.xShift 0 true) (.lift q 1)) origin := by
  rw [evalF_dupLam_orbit]
  simp only [evalF_cat]
  have hrev : evalF (.rev .del0) (evalF q origin) = evalStepFwd 0 (evalF q origin) := rfl
  rw [hrev]
  rcases hq : evalF q origin with ⟨s, stk, hc⟩
  rw [hq] at hnsu
  rcases hnsu with hge | hnil
  · dsimp only at hge
    rw [evalStepFwd_gt (by omega : 0 < s)]; rfl
  · simp only at hnil
    subst hnil
    cases s with
    | zero => rw [evalStepFwd_eq_nil]; rfl
    | succ s' => rw [evalStepFwd_gt (by omega : 0 < s' + 1)]; rfl

/-! ============================================================================
    PART 2 — Concrete S8S10/GoI Interaction Nets & Closed de Bruijn Compiler
    ============================================================================ -/

abbrev NodeId := Nat
abbrev ExtId  := Nat

/-- Principal-port polarity in S8S10 interaction nets. -/
inductive Pol where
  | pos
  | neg
  deriving Repr, DecidableEq

/-- Cell port indices: principal port `prin` and auxiliary ports `aux0`, `aux1`. -/
inductive Port where
  | prin
  | aux0
  | aux1
  deriving Repr, DecidableEq

/-- A port endpoint in a GoI/S8S10 net: either an internal node port or an external port. -/
inductive Endpoint where
  | node (id : NodeId) (p : Port)
  | ext  (e : ExtId)
  deriving Repr, DecidableEq

/-- Polarized S8S10/GoI interaction-net cells. -/
inductive GoICell where
  | lam     (sc : FWeight)    -- POS prin; aux0=bind, aux1=body; scope shift `sc`
  | app                       -- NEG prin; aux0=arg,  aux1=res
  | dupPos  (traj : FWeight)  -- POS prin; aux0=L,    aux1=R; trajectory `p_A`
  | dupNeg  (traj : FWeight)  -- NEG prin; aux0=L,    aux1=R; trajectory `p_B`
  | frc                       -- NEG prin; aux0=out   (transparent demand control)
  | nfrcPos                   -- POS prin; aux0=out   (transparent demand control)
  | nfrcNeg                   -- NEG prin; aux0=out   (transparent demand control)
  | eraPos                    -- POS prin; 0 aux      (eraser)
  | eraNeg                    -- NEG prin; 0 aux      (eraser)
  deriving Repr, DecidableEq

def cellPol : GoICell → Pol
  | .lam _    => .pos
  | .dupPos _ => .pos
  | .nfrcPos  => .pos
  | .eraPos   => .pos
  | .app      => .neg
  | .dupNeg _ => .neg
  | .frc      => .neg
  | .nfrcNeg  => .neg
  | .eraNeg   => .neg

/-- Local GoI internal transition weight crossing a cell from `pin` to `pout`.
    Strict straightness: only `prin ↔ aux_k` transitions exist (never `prin → prin`
    and never `aux0 ↔ aux1`); erasers have zero through-paths. -/
def cellStepWeight (c : GoICell) (pin pout : Port) : Option BKWeight :=
  match c, pin, pout with
  | .lam sc, .aux0, .prin => some (.cat (.bk sc) (.mu false true))
  | .lam sc, .aux1, .prin => some (.cat (.bk sc) (.mu true true))
  | .lam sc, .prin, .aux0 => some (.cat (.mu false false) (.bk (.rev sc)))
  | .lam sc, .prin, .aux1 => some (.cat (.mu true false) (.bk (.rev sc)))
  | .app, .prin, .aux0    => some (.mu false false)
  | .app, .prin, .aux1    => some (.mu true false)
  | .app, .aux0, .prin    => some (.mu false true)
  | .app, .aux1, .prin    => some (.mu true true)
  | .dupPos p, .aux0, .prin => some (.fanAt (evalF p origin) false true)
  | .dupPos p, .aux1, .prin => some (.fanAt (evalF p origin) true true)
  | .dupPos p, .prin, .aux0 => some (.fanAt (evalF p origin) false false)
  | .dupPos p, .prin, .aux1 => some (.fanAt (evalF p origin) true false)
  | .dupNeg p, .aux0, .prin => some (.fanAt (evalF p origin) false true)
  | .dupNeg p, .aux1, .prin => some (.fanAt (evalF p origin) true true)
  | .dupNeg p, .prin, .aux0 => some (.fanAt (evalF p origin) false false)
  | .dupNeg p, .prin, .aux1 => some (.fanAt (evalF p origin) true false)
  | .frc,     .prin, .aux0  => some .id
  | .frc,     .aux0, .prin  => some .id
  | .nfrcPos, .prin, .aux0  => some .id
  | .nfrcPos, .aux0, .prin  => some .id
  | .nfrcNeg, .prin, .aux0  => some .id
  | .nfrcNeg, .aux0, .prin  => some .id
  | _, _, _                 => none

/-- Pure Thompson-$F$ BK-rope projection of a cell crossing `pin → pout`. -/
def cellBKWeight (c : GoICell) (pin pout : Port) : FWeight :=
  match c, pin, pout with
  | .lam sc, .aux0, .prin => sc
  | .lam sc, .aux1, .prin => sc
  | .lam sc, .prin, .aux0 => .rev sc
  | .lam sc, .prin, .aux1 => .rev sc
  | _, _, _               => .id

theorem cellStepWeight_ne {c : GoICell} {p1 p2 : Port} {cw : BKWeight}
    (h : cellStepWeight c p1 p2 = some cw) : p1 ≠ p2 := by
  cases c <;> cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> decide

theorem cellStepWeight_rev {c : GoICell} {p1 p2 : Port} {cw : BKWeight}
    (h : cellStepWeight c p1 p2 = some cw) :
    ∃ cw', cellStepWeight c p2 p1 = some cw' ∧ BKEq cw' (.rev cw) := by
  have hmuR : ∀ s : Bool, BKEq (.mu s false) (.rev (.mu s true)) := by
    intro s s1 s2
    exact ⟨fun ⟨hm, he⟩ => ⟨hm, fun y => (he y).symm⟩, fun ⟨hm, he⟩ => ⟨hm, fun y => (he y).symm⟩⟩
  have hmuL : ∀ s : Bool, BKEq (.mu s true) (.rev (.mu s false)) := by
    intro s s1 s2
    exact ⟨fun ⟨hm, he⟩ => ⟨hm, fun y => (he y).symm⟩, fun ⟨hm, he⟩ => ⟨hm, fun y => (he y).symm⟩⟩
  have hfanR : ∀ cp s, BKEq (.fanAt cp s false) (.rev (.fanAt cp s true)) := by
    intro cp s s1 s2
    exact ⟨fun ⟨hm, hc, ho⟩ => ⟨hm.symm, hc, fun y hy => (ho y hy).symm⟩,
           fun ⟨hm, hc, ho⟩ => ⟨hm.symm, hc, fun y hy => (ho y hy).symm⟩⟩
  have hfanL : ∀ cp s, BKEq (.fanAt cp s true) (.rev (.fanAt cp s false)) := by
    intro cp s s1 s2
    exact ⟨fun ⟨hm, hc, ho⟩ => ⟨hm.symm, hc, fun y hy => (ho y hy).symm⟩,
           fun ⟨hm, hc, ho⟩ => ⟨hm.symm, hc, fun y hy => (ho y hy).symm⟩⟩
  have hbkRevInv : ∀ sc : FWeight, BKEq (.bk sc) (.rev (.bk (.rev sc))) := by
    intro sc
    exact bkEq_trans (bkEq_bk_congr (feq_symm (feq_rev_rev sc))) (bkEq_symm (bkEq_bk_rev (.rev sc)))
  cases c with
  | lam sc =>
    cases p1 <;> cases p2 <;> simp [cellStepWeight] at h
    · subst h; refine ⟨_, rfl, ?_⟩
      exact bkEq_trans (bkEq_cat_congr (hbkRevInv sc) (hmuL false))
        (bkEq_symm (bkEq_rev_cat (.mu false false) (.bk (.rev sc))))
    · subst h; refine ⟨_, rfl, ?_⟩
      exact bkEq_trans (bkEq_cat_congr (hbkRevInv sc) (hmuL true))
        (bkEq_symm (bkEq_rev_cat (.mu true false) (.bk (.rev sc))))
    · subst h; refine ⟨_, rfl, ?_⟩
      exact bkEq_trans (bkEq_cat_congr (hmuR false) (bkEq_symm (bkEq_bk_rev sc)))
        (bkEq_symm (bkEq_rev_cat (.bk sc) (.mu false true)))
    · subst h; refine ⟨_, rfl, ?_⟩
      exact bkEq_trans (bkEq_cat_congr (hmuR true) (bkEq_symm (bkEq_bk_rev sc)))
        (bkEq_symm (bkEq_rev_cat (.bk sc) (.mu true true)))
  | app =>
    cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> subst h
    · exact ⟨_, rfl, hmuL false⟩
    · exact ⟨_, rfl, hmuL true⟩
    · exact ⟨_, rfl, hmuR false⟩
    · exact ⟨_, rfl, hmuR true⟩
  | dupPos p =>
    cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> subst h
    · exact ⟨_, rfl, hfanL _ false⟩
    · exact ⟨_, rfl, hfanL _ true⟩
    · exact ⟨_, rfl, hfanR _ false⟩
    · exact ⟨_, rfl, hfanR _ true⟩
  | dupNeg p =>
    cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> subst h
    · exact ⟨_, rfl, hfanL _ false⟩
    · exact ⟨_, rfl, hfanL _ true⟩
    · exact ⟨_, rfl, hfanR _ false⟩
    · exact ⟨_, rfl, hfanR _ true⟩
  | frc =>
    cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> subst h <;>
      exact ⟨_, rfl, bkEq_symm bkEq_rev_id⟩
  | nfrcPos =>
    cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> subst h <;>
      exact ⟨_, rfl, bkEq_symm bkEq_rev_id⟩
  | nfrcNeg =>
    cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> subst h <;>
      exact ⟨_, rfl, bkEq_symm bkEq_rev_id⟩
  | eraPos => cases p1 <;> cases p2 <;> simp [cellStepWeight] at h
  | eraNeg => cases p1 <;> cases p2 <;> simp [cellStepWeight] at h

theorem cellBKWeight_rev {c : GoICell} {p1 p2 : Port} {cw : BKWeight}
    (h : cellStepWeight c p1 p2 = some cw) :
    FEq (cellBKWeight c p2 p1) (.rev (cellBKWeight c p1 p2)) := by
  cases c with
  | lam sc =>
    cases p1 <;> cases p2 <;> simp [cellStepWeight] at h
    · exact feq_symm (feq_rev_rev sc)
    · exact feq_symm (feq_rev_rev sc)
    · exact feq_refl (.rev sc)
    · exact feq_refl (.rev sc)
  | app => cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> exact feq_symm feq_rev_id
  | dupPos _ => cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> exact feq_symm feq_rev_id
  | dupNeg _ => cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> exact feq_symm feq_rev_id
  | frc => cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> exact feq_symm feq_rev_id
  | nfrcPos => cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> exact feq_symm feq_rev_id
  | nfrcNeg => cases p1 <;> cases p2 <;> simp [cellStepWeight] at h <;> exact feq_symm feq_rev_id
  | eraPos => cases p1 <;> cases p2 <;> simp [cellStepWeight] at h
  | eraNeg => cases p1 <;> cases p2 <;> simp [cellStepWeight] at h

/-- An undirected wire in a GoI interaction net carrying a Thompson-$F$ BK rope `w`
    oriented from `src` to `dst` (traversing `dst → src` applies `.rev w`). -/
structure Wire where
  src : Endpoint
  dst : Endpoint
  w   : FWeight
  deriving Repr, DecidableEq

/-- A concrete finite S8S10/GoI interaction net. -/
structure GoIGraph where
  nodes : List (NodeId × GoICell)
  wires : List Wire
  exts  : List ExtId
  deriving Repr

/-- Node membership in `G`. -/
def HasNode (G : GoIGraph) (nid : NodeId) (c : GoICell) : Prop :=
  (nid, c) ∈ G.nodes

/-- Exact physical undirected wire traversal `u —w→ v` in `G`:
    - Forward orientation (`⟨u, v, w⟩ ∈ G.wires`) carries literal weight `w`,
    - Reverse orientation (`⟨v, u, w'⟩ ∈ G.wires`) carries literal weight `.rev w'`. -/
def HasWire (G : GoIGraph) (u v : Endpoint) (w : FWeight) : Prop :=
  (⟨u, v, w⟩ ∈ G.wires) ∨ (∃ w', ⟨v, u, w'⟩ ∈ G.wires ∧ w = .rev w')

theorem HasWire.of_mem {G : GoIGraph} {u v : Endpoint} {w : FWeight}
    (h : ⟨u, v, w⟩ ∈ G.wires) : HasWire G u v w :=
  Or.inl h

theorem HasWire.of_mem_rev {G : GoIGraph} {u v : Endpoint} {w : FWeight}
    (h : ⟨v, u, w⟩ ∈ G.wires) : HasWire G u v (.rev w) :=
  Or.inr ⟨w, h, rfl⟩

/-- Reversing a physical wire yields a physical wire with `FEq`-reversed weight. -/
theorem HasWire.symm_ex {G : GoIGraph} {u v : Endpoint} {w : FWeight}
    (h : HasWire G u v w) : ∃ w', HasWire G v u w' ∧ FEq w' (.rev w) := by
  rcases h with hm | ⟨w', hm, rfl⟩
  · exact ⟨.rev w, Or.inr ⟨w, hm, rfl⟩, feq_refl (.rev w)⟩
  · exact ⟨w', Or.inl hm, feq_symm (feq_rev_rev w')⟩

/-- Flat list of all endpoints appearing in `wires` (2 per wire). -/
def wireEndpoints : List Wire → List Endpoint
  | [] => []
  | e :: es => e.src :: e.dst :: wireEndpoints es

theorem wireEndpoints_append (xs ys : List Wire) :
    wireEndpoints (xs ++ ys) = wireEndpoints xs ++ wireEndpoints ys := by
  induction xs with
  | nil => rfl
  | cons e es ih => simp [wireEndpoints, ih]

/-- Well-formedness of a concrete finite interaction net:
    - unique node IDs,
    - unique external port IDs,
    - exact port-matching: every endpoint appears at most once in `wireEndpoints G.wires`. -/
def WellFormed (G : GoIGraph) : Prop :=
  (G.nodes.map Prod.fst).Nodup ∧
  G.exts.Nodup ∧
  (wireEndpoints G.wires).Nodup

theorem nodup_map_fst_unique {α β : Type} :
    ∀ {xs : List (α × β)} {a : α} {b1 b2 : β},
      (xs.map Prod.fst).Nodup → (a, b1) ∈ xs → (a, b2) ∈ xs → b1 = b2
  | [], _, _, _, _, h1, _ => by cases h1
  | (x, y) :: xs, a, b1, b2, hnd, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases h1 with
    | head =>
      cases h2 with
      | head => rfl
      | tail _ hm2 =>
        exact False.elim (hnd.1 (List.mem_map.mpr ⟨(x, b2), hm2, rfl⟩))
    | tail _ hm1 =>
      cases h2 with
      | head =>
        exact False.elim (hnd.1 (List.mem_map.mpr ⟨(x, b1), hm1, rfl⟩))
      | tail _ hm2 =>
        exact nodup_map_fst_unique hnd.2 hm1 hm2

theorem hasNode_unique {G : GoIGraph} (hwf : WellFormed G) {nid : NodeId} {c1 c2 : GoICell}
    (h1 : HasNode G nid c1) (h2 : HasNode G nid c2) : c1 = c2 :=
  nodup_map_fst_unique hwf.1 h1 h2

private theorem mem_wireEndpoints_src {e : Wire} {ws : List Wire} (h : e ∈ ws) :
    e.src ∈ wireEndpoints ws := by
  induction ws with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ hm => exact List.Mem.tail _ (List.Mem.tail _ (ih hm))

private theorem mem_wireEndpoints_dst {e : Wire} {ws : List Wire} (h : e ∈ ws) :
    e.dst ∈ wireEndpoints ws := by
  induction ws with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => exact List.Mem.tail _ (List.Mem.head _)
    | tail _ hm => exact List.Mem.tail _ (List.Mem.tail _ (ih hm))

/-- In any well-formed interaction net, every endpoint `u` has at most one incident wire
    (uniquely determining its opposite endpoint `v` and literal rope weight `w`!). -/
theorem hasWire_unique {G : GoIGraph} (hwf : WellFormed G) {u v1 v2 : Endpoint} {w1 w2 : FWeight}
    (h1 : HasWire G u v1 w1) (h2 : HasWire G u v2 w2) : v1 = v2 ∧ w1 = w2 := by
  have haux : ∀ (ws : List Wire), (wireEndpoints ws).Nodup →
      ∀ {e1 e2 : Wire}, e1 ∈ ws → e2 ∈ ws →
        (e1.src = u ∨ e1.dst = u) → (e2.src = u ∨ e2.dst = u) → e1 = e2 := by
    intro ws
    induction ws with
    | nil => intro _ _ _ h; cases h
    | cons hd tl ih =>
      intro hnd e1 e2 he1 he2 hu1 hu2
      simp only [wireEndpoints, List.nodup_cons, List.mem_cons] at hnd
      cases he1 with
      | head =>
        cases he2 with
        | head => rfl
        | tail _ hm2 =>
          have hmem : u ∈ wireEndpoints tl := by
            rcases hu2 with rfl | rfl
            · exact mem_wireEndpoints_src hm2
            · exact mem_wireEndpoints_dst hm2
          rcases hu1 with rfl | rfl
          · exact False.elim (hnd.1 (Or.inr hmem))
          · exact False.elim (hnd.2.1 hmem)
      | tail _ hm1 =>
        cases he2 with
        | head =>
          have hmem : u ∈ wireEndpoints tl := by
            rcases hu1 with rfl | rfl
            · exact mem_wireEndpoints_src hm1
            · exact mem_wireEndpoints_dst hm1
          rcases hu2 with rfl | rfl
          · exact False.elim (hnd.1 (Or.inr hmem))
          · exact False.elim (hnd.2.1 hmem)
        | tail _ hm2 =>
          exact ih hnd.2.2 hm1 hm2 hu1 hu2
  have hne : ∀ {e : Wire}, e ∈ G.wires → e.src ≠ e.dst := by
    intro e he
    have hloop : ∀ (ws : List Wire), (wireEndpoints ws).Nodup → ∀ e ∈ ws, e.src ≠ e.dst := by
      intro ws
      induction ws with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro hnd e' he'
        simp only [wireEndpoints, List.nodup_cons, List.mem_cons] at hnd
        cases he' with
        | head => intro hsd; exact hnd.1 (Or.inl hsd)
        | tail _ hm => exact ih hnd.2.2 e' hm
    exact hloop G.wires hwf.2.2 e he
  rcases h1 with hm1 | ⟨w1', hm1, rfl⟩ <;>
  rcases h2 with hm2 | ⟨w2', hm2, rfl⟩
  · have heq := haux G.wires hwf.2.2 hm1 hm2 (Or.inl rfl) (Or.inl rfl)
    injection heq with _ hv hw
    exact ⟨hv, hw⟩
  · have heq := haux G.wires hwf.2.2 hm1 hm2 (Or.inl rfl) (Or.inr rfl)
    have hsd : (Wire.mk u v1 w1).src = (Wire.mk u v1 w1).dst := (congrArg Wire.dst heq).symm
    exact False.elim (hne hm1 hsd)
  · have heq := haux G.wires hwf.2.2 hm1 hm2 (Or.inr rfl) (Or.inl rfl)
    have hsd : (Wire.mk v1 u w1').src = (Wire.mk v1 u w1').dst := congrArg Wire.src heq
    exact False.elim (hne hm1 hsd)
  · have heq := haux G.wires hwf.2.2 hm1 hm2 (Or.inr rfl) (Or.inr rfl)
    injection heq with hv _ hw
    exact ⟨hv, congrArg FWeight.rev hw⟩

/-! ### 2.1 Untyped de Bruijn $\lambda$-Terms (`DBTerm`) & Static GoI Net Compilation -/

/-- Untyped de Bruijn $\lambda$-term. -/
inductive DBTerm where
  | var (idx : Nat)
  | lam (body : DBTerm)
  | app (fn arg : DBTerm)
  deriving Repr, DecidableEq

/-- Closedness under `d` enclosing $\lambda$-binders. -/
def ClosedUnder : Nat → DBTerm → Prop
  | d, .var k      => k < d
  | d, .lam body   => ClosedUnder (d + 1) body
  | d, .app fn arg => ClosedUnder d fn ∧ ClosedUnder d arg

/-- Closed de Bruijn $\lambda$-term (`ClosedUnder 0 t`). -/
def ClosedDBTerm (t : DBTerm) : Prop := ClosedUnder 0 t

/-- Output of structural top-down static GoI compilation. -/
structure CompileRes where
  nextId : Nat
  nodes  : List (Nat × GoICell)
  wires  : List Wire
  fvs    : List (Nat × Endpoint × FWeight)
  deriving Repr

/-- Partition `fvs` at a `lam` boundary:
    - index `0` occurrences are bound by this `lam`,
    - index `k + 1` occurrences escape with an extra static Thompson-$F$ shift `x_0` (`f_0`). -/
def splitFvsAtLam :
    List (Nat × Endpoint × FWeight) →
    List (Endpoint × FWeight) × List (Nat × Endpoint × FWeight)
  | [] => ([], [])
  | (0, ep, w) :: rest =>
      let (b0, esc) := splitFvsAtLam rest
      ((ep, w) :: b0, esc)
  | (k + 1, ep, w) :: rest =>
      let (b0, esc) := splitFvsAtLam rest
      (b0, (k, ep, .cat (.xShift 0 true) w) :: esc)

/-- Connect a `lam.aux0` binder port `root` to `k ≥ 0` bound variable occurrences using:
    - `0` occurrences: fresh `eraNeg` (weakening),
    - `1` occurrence: direct wire `root —w→ ep`,
    - `≥ 2` occurrences: binary tree of fresh `dupNeg` fans (all at initial `traj = .id`). -/
def wireFanTree (root : Endpoint) (occs : List (Endpoint × FWeight)) (nextId : Nat) :
    Nat × List (Nat × GoICell) × List Wire :=
  match occs with
  | [] =>
      (nextId + 1, [(nextId, .eraNeg)], [⟨root, .node nextId .prin, .id⟩])
  | [(ep, w)] =>
      (nextId, [], [⟨root, ep, w⟩])
  | (ep, w) :: rest =>
      let did := nextId
      let (n1, ns1, ws1) := wireFanTree (.node did .aux1) rest (did + 1)
      (n1, (did, .dupNeg .id) :: ns1,
       ⟨root, .node did .prin, .id⟩ :: ⟨.node did .aux0, ep, w⟩ :: ws1)

/-- Top-down structural static GoI / S8S10 net compiler `compileAux`.
    Compiles `t` with its root wired to `target` via static weight `wToTarget`. -/
def compileAux (t : DBTerm) (target : Endpoint) (wToTarget : FWeight) (nextId : Nat) :
    CompileRes :=
  match t with
  | .var k =>
      { nextId := nextId, nodes := [], wires := [], fvs := [(k, target, wToTarget)] }
  | .lam body =>
      let lid := nextId
      let rBody := compileAux body (.node lid .aux1) .id (lid + 1)
      let (bound0, escFvs) := splitFvsAtLam rBody.fvs
      let (nFinal, fanNodes, fanWires) := wireFanTree (.node lid .aux0) bound0 rBody.nextId
      { nextId := nFinal
        nodes  := (lid, .lam .del0) :: (rBody.nodes ++ fanNodes)
        wires  := ⟨.node lid .prin, target, wToTarget⟩ :: (rBody.wires ++ fanWires)
        fvs    := escFvs }
  | .app fn arg =>
      let aid := nextId
      let rFn  := compileAux fn  (.node aid .prin) .id (aid + 1)
      let rArg := compileAux arg (.node aid .aux0) .id rFn.nextId
      { nextId := rArg.nextId
        nodes  := (aid, .app) :: (rFn.nodes ++ rArg.nodes)
        wires  := ⟨.node aid .aux1, target, wToTarget⟩ :: (rFn.wires ++ rArg.wires)
        fvs    := rFn.fvs ++ rArg.fvs }

/-- Compile a de Bruijn $\lambda$-term `t` into its static GoI interaction net with root external port `0`. -/
def compileStaticGoI (t : DBTerm) : GoIGraph :=
  let r := compileAux t (.ext 0) .id 0
  { nodes := r.nodes, wires := r.wires, exts := [0] }

/-- Helper predicate: every endpoint in `es` is either strictly in the range `[lo, hi)` or equals `tgt`. -/
def EpInRange (lo hi : Nat) (ep : Endpoint) : Prop :=
  ∃ (nid : Nat) (p : Port), ep = .node nid p ∧ lo ≤ nid ∧ nid < hi

theorem epInRange_mono {lo1 lo2 hi1 hi2 : Nat} {ep : Endpoint}
    (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) (h : EpInRange lo1 hi1 ep) :
    EpInRange lo2 hi2 ep := by
  rcases h with ⟨nid, p, rfl, h1, h2⟩
  exact ⟨nid, p, rfl, by omega, by omega⟩

theorem epInRange_disjoint {lo1 hi1 lo2 hi2 : Nat} {ep : Endpoint}
    (hsep : hi1 ≤ lo2) (h1 : EpInRange lo1 hi1 ep) (h2 : EpInRange lo2 hi2 ep) : False := by
  rcases h1 with ⟨n1, p1, rfl, _, ha⟩
  rcases h2 with ⟨n2, p2, hEq, hb, _⟩
  cases hEq
  omega

private theorem nodup_append_of_disjoint {α : Type} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ x, x ∈ xs → x ∉ ys) → (xs ++ ys).Nodup
  | [], _, _, hy, _ => hy
  | x :: xs, ys, hx, hy, hdisj => by
    rw [List.cons_append, List.nodup_cons]
    have hx' := List.nodup_cons.mp hx
    refine ⟨?_, nodup_append_of_disjoint hx'.2 hy (fun z hz => hdisj z (List.Mem.tail _ hz))⟩
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hx'.1 h1
    · exact hdisj x (List.Mem.head _) h2

/-- Structural invariants of `wireFanTree`. -/
theorem wireFanTree_invariants (root : Endpoint) (occs : List (Endpoint × FWeight)) (lo : Nat)
    (hRootOut : ∀ (nid : Nat) (p : Port), root = .node nid p → nid < lo)
    (hOccsOut : ∀ ep w, (ep, w) ∈ occs → ∀ (nid : Nat) (p : Port), ep = .node nid p → nid < lo)
    (hDistinct : (root :: occs.map Prod.fst).Nodup) :
    let res := wireFanTree root occs lo
    lo ≤ res.1 ∧
    (res.2.1.map Prod.fst).Nodup ∧
    (∀ (nid : Nat) (c : GoICell), (nid, c) ∈ res.2.1 → lo ≤ nid ∧ nid < res.1) ∧
    (wireEndpoints res.2.2).Nodup ∧
    (∀ ep ∈ wireEndpoints res.2.2,
      ep = root ∨ ep ∈ occs.map Prod.fst ∨ EpInRange lo res.1 ep) := by
  induction occs generalizing root lo with
  | nil =>
    simp only [wireFanTree, List.map_nil, wireEndpoints]
    refine ⟨by omega, by simp, ?_, ?_, ?_⟩
    · intro nid c hm
      cases hm with
      | head => exact ⟨Nat.le_refl _, by omega⟩
      | tail _ h => cases h
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
                 List.nodup_nil, and_true]
      intro heq
      have := hRootOut lo .prin heq
      omega
    · intro ep hm
      cases hm with
      | head => exact Or.inl rfl
      | tail _ hm2 =>
        cases hm2 with
        | head => exact Or.inr (Or.inr ⟨lo, .prin, rfl, Nat.le_refl _, by omega⟩)
        | tail _ hm3 => cases hm3
  | cons hd tl ih =>
    rcases hd with ⟨ep0, w0⟩
    cases tl with
    | nil =>
      simp only [wireFanTree, List.map_cons, List.map_nil, wireEndpoints]
      refine ⟨Nat.le_refl _, by simp, (fun _ _ h => nomatch h), ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hDistinct ⊢
        exact ⟨hDistinct.1, by simp⟩
      · intro ep hm
        cases hm with
        | head => exact Or.inl rfl
        | tail _ hm2 =>
          cases hm2 with
          | head => exact Or.inr (Or.inl (List.Mem.head _))
          | tail _ hm3 => cases hm3
    | cons hd2 tl2 =>
      simp only [wireFanTree]
      have hDistRest : (Endpoint.node lo .aux1 :: (hd2 :: tl2).map Prod.fst).Nodup := by
        rw [List.nodup_cons]
        have hnd2 := (List.nodup_cons.mp (List.nodup_cons.mp hDistinct).2).2
        refine ⟨?_, hnd2⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨⟨ep', w'⟩, hm', rfl⟩
        have hlt := hOccsOut _ _ (List.Mem.tail _ hm') lo .aux1 rfl
        omega
      have hSub := ih (.node lo .aux1) (lo + 1)
        (fun nid p heq => by cases heq; omega)
        (fun ep w hm nid p heq => by
          have := hOccsOut ep w (List.Mem.tail _ hm) nid p heq; omega)
        hDistRest
      rcases hSub with ⟨hle, hndN, hRngN, hndW, hEpW⟩
      have hDistHead := List.nodup_cons.mp hDistinct
      have hDistEp0 := List.nodup_cons.mp hDistHead.2
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hndN⟩
        intro hm
        rcases List.mem_map.mp hm with ⟨⟨nid, c⟩, hmc, hEq⟩
        dsimp only at hEq
        subst hEq
        have := hRngN nid c hmc
        omega
      · intro nid c hm
        cases hm with
        | head => exact ⟨Nat.le_refl _, by omega⟩
        | tail _ hmt => have := hRngN nid c hmt; omega
      · simp only [wireEndpoints, List.nodup_cons, List.mem_cons]
        have hNotInTail : ∀ x,
            (x = root ∨ x = .node lo .prin ∨ x = .node lo .aux0 ∨ x = ep0) →
            x ∉ wireEndpoints (wireFanTree (.node lo .aux1) (hd2 :: tl2) (lo + 1)).2.2 := by
          intro x hx hm
          rcases hEpW x hm with h1 | h2 | h3
          · subst h1
            rcases hx with hr | hp | ha | he
            · have := hRootOut lo .aux1 hr.symm; omega
            · cases hp
            · cases ha
            · have := hOccsOut ep0 w0 (List.Mem.head _) lo .aux1 he.symm; omega
          · rcases hx with hr | hp | ha | he
            · subst hr; exact hDistHead.1 (List.Mem.tail _ h2)
            · subst hp
              rcases List.mem_map.mp h2 with ⟨⟨e', w'⟩, hm', hEq⟩
              dsimp only at hEq
              have := hOccsOut e' w' (List.Mem.tail _ hm') lo .prin hEq; omega
            · subst ha
              rcases List.mem_map.mp h2 with ⟨⟨e', w'⟩, hm', hEq⟩
              dsimp only at hEq
              have := hOccsOut e' w' (List.Mem.tail _ hm') lo .aux0 hEq; omega
            · subst he; exact hDistEp0.1 h2
          · rcases h3 with ⟨nid, p, rfl, hlo1, _⟩
            rcases hx with hr | hp | ha | he
            · have := hRootOut nid p hr.symm; omega
            · cases hp; omega
            · cases ha; omega
            · have := hOccsOut ep0 w0 (List.Mem.head _) nid p he.symm; omega
        refine ⟨?_, ?_, ?_, ?_, hndW⟩
        · rintro (heq1 | heq2 | heq3 | hm4)
          · exact absurd (hRootOut lo .prin heq1) (Nat.lt_irrefl lo)
          · exact absurd (hRootOut lo .aux0 heq2) (Nat.lt_irrefl lo)
          · subst heq3; exact hDistHead.1 (List.Mem.head _)
          · exact hNotInTail root (Or.inl rfl) hm4
        · rintro (heq1 | heq2 | hm3)
          · cases heq1
          · have := hOccsOut ep0 w0 (List.Mem.head _) lo .prin heq2.symm; omega
          · exact hNotInTail (.node lo .prin) (Or.inr (Or.inl rfl)) hm3
        · rintro (heq1 | hm2)
          · have := hOccsOut ep0 w0 (List.Mem.head _) lo .aux0 heq1.symm; omega
          · exact hNotInTail (.node lo .aux0) (Or.inr (Or.inr (Or.inl rfl))) hm2
        · exact hNotInTail ep0 (Or.inr (Or.inr (Or.inr rfl)))
      · intro ep hm
        simp only [wireEndpoints, List.mem_cons] at hm
        rcases hm with rfl | rfl | rfl | rfl | hmt
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨lo, .prin, rfl, Nat.le_refl _, by omega⟩)
        · exact Or.inr (Or.inr ⟨lo, .aux0, rfl, Nat.le_refl _, by omega⟩)
        · exact Or.inr (Or.inl (List.Mem.head _))
        · rcases hEpW ep hmt with rfl | h2 | h3
          · exact Or.inr (Or.inr ⟨lo, .aux1, rfl, Nat.le_refl _, by omega⟩)
          · exact Or.inr (Or.inl (List.Mem.tail _ h2))
          · exact Or.inr (Or.inr (epInRange_mono (by omega) (Nat.le_refl _) h3))

private theorem splitFvsAtLam_bounds (d : Nat) :
    ∀ fvs : List (Nat × Endpoint × FWeight),
      (∀ k ep w, (k, ep, w) ∈ fvs → k < d + 1) →
      ∀ k ep w, (k, ep, w) ∈ (splitFvsAtLam fvs).2 → k < d
  | [], _, _, _, _, h => by cases h
  | (0, ep0, w0) :: rest, hall, k, ep, w, hm =>
    splitFvsAtLam_bounds d rest (fun k' e' w' h => hall k' e' w' (List.Mem.tail _ h)) k ep w hm
  | (j + 1, ep0, w0) :: rest, hall, k, ep, w, hm => by
    simp only [splitFvsAtLam] at hm
    cases hm with
    | head =>
      have := hall (j + 1) ep0 w0 (List.Mem.head _)
      omega
    | tail _ hmt =>
      exact splitFvsAtLam_bounds d rest
        (fun k' e' w' h => hall k' e' w' (List.Mem.tail _ h)) k ep w hmt

private theorem splitFvsAtLam_endpoints_mem :
    ∀ fvs : List (Nat × Endpoint × FWeight),
      (∀ ep w, (ep, w) ∈ (splitFvsAtLam fvs).1 → ep ∈ fvs.map (fun x => x.2.1)) ∧
      (∀ k ep w, (k, ep, w) ∈ (splitFvsAtLam fvs).2 → ep ∈ fvs.map (fun x => x.2.1))
  | [] => ⟨(fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  | (0, ep0, w0) :: rest => by
    have ⟨h1, h2⟩ := splitFvsAtLam_endpoints_mem rest
    refine ⟨?_, ?_⟩
    · intro ep w hm
      simp only [splitFvsAtLam] at hm
      cases hm with
      | head => exact List.Mem.head _
      | tail _ hmt => exact List.Mem.tail _ (h1 ep w hmt)
    · intro k ep w hm
      exact List.Mem.tail _ (h2 k ep w hm)
  | (j + 1, ep0, w0) :: rest => by
    have ⟨h1, h2⟩ := splitFvsAtLam_endpoints_mem rest
    refine ⟨?_, ?_⟩
    · intro ep w hm
      exact List.Mem.tail _ (h1 ep w hm)
    · intro k ep w hm
      simp only [splitFvsAtLam] at hm
      cases hm with
      | head => exact List.Mem.head _
      | tail _ hmt => exact List.Mem.tail _ (h2 k ep w hmt)

private theorem splitFvsAtLam_endpoints_nodup :
    ∀ fvs : List (Nat × Endpoint × FWeight),
      (fvs.map (fun x => x.2.1)).Nodup →
      (((splitFvsAtLam fvs).1.map Prod.fst) ++ ((splitFvsAtLam fvs).2.map (fun x => x.2.1))).Nodup
  | [], _ => by simp [splitFvsAtLam]
  | (0, ep0, w0) :: rest, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    have ih := splitFvsAtLam_endpoints_nodup rest hnd'.2
    simp only [splitFvsAtLam, List.map_cons, List.cons_append, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hm
    have ⟨h1, h2⟩ := splitFvsAtLam_endpoints_mem rest
    rcases List.mem_append.mp hm with hm1 | hm2
    · rcases List.mem_map.mp hm1 with ⟨⟨e', w'⟩, hme, rfl⟩
      exact hnd'.1 (h1 e' w' hme)
    · rcases List.mem_map.mp hm2 with ⟨⟨k', e', w'⟩, hme, rfl⟩
      exact hnd'.1 (h2 k' e' w' hme)
  | (j + 1, ep0, w0) :: rest, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    have ih := splitFvsAtLam_endpoints_nodup rest hnd'.2
    simp only [splitFvsAtLam, List.map_cons]
    have hNotIn : ep0 ∉ (splitFvsAtLam rest).1.map Prod.fst ++ (splitFvsAtLam rest).2.map (fun x => x.2.1) := by
      intro hm
      have ⟨h1, h2⟩ := splitFvsAtLam_endpoints_mem rest
      rcases List.mem_append.mp hm with hm1 | hm2
      · rcases List.mem_map.mp hm1 with ⟨⟨e', w'⟩, hme, rfl⟩
        exact hnd'.1 (h1 e' w' hme)
      · rcases List.mem_map.mp hm2 with ⟨⟨k', e', w'⟩, hme, rfl⟩
        exact hnd'.1 (h2 k' e' w' hme)
    -- Insert `ep0` cleanly between the two lists while preserving `Nodup`
    have hins : ∀ {α : Type} (xs ys : List α) (a : α),
        (xs ++ ys).Nodup → a ∉ xs ++ ys → (xs ++ a :: ys).Nodup := by
      intro α xs ys a
      induction xs with
      | nil => intro h1 h2; exact List.nodup_cons.mpr ⟨h2, h1⟩
      | cons x xs ihx =>
        intro h1 h2
        have hc := List.nodup_cons.mp h1
        rw [List.cons_append, List.nodup_cons]
        refine ⟨?_, ihx hc.2 (fun hm => h2 (List.Mem.tail _ hm))⟩
        intro hm
        rcases List.mem_append.mp hm with hxa | hya
        · exact hc.1 (List.mem_append_left _ hxa)
        · cases hya with
          | head => exact h2 (List.Mem.head _)
          | tail _ hy => exact hc.1 (List.mem_append_right _ hy)
    exact hins _ _ ep0 ih hNotIn

/-- Full structural compilation invariant on every de Bruijn term `t` (`ClosedUnder d t`). -/
theorem compileAux_invariants (t : DBTerm) :
    ∀ (d : Nat) (tgt : Endpoint) (wTgt : FWeight) (lo : Nat),
      ClosedUnder d t →
      (∀ (nid : Nat) (p : Port), tgt = .node nid p → nid < lo) →
      let r := compileAux t tgt wTgt lo
      lo ≤ r.nextId ∧
      (r.nodes.map Prod.fst).Nodup ∧
      (∀ (nid : Nat) (c : GoICell), (nid, c) ∈ r.nodes → lo ≤ nid ∧ nid < r.nextId) ∧
      (wireEndpoints r.wires ++ r.fvs.map (fun x => x.2.1)).Nodup ∧
      (∀ ep ∈ wireEndpoints r.wires ++ r.fvs.map (fun x => x.2.1),
        ep = tgt ∨ EpInRange lo r.nextId ep) ∧
      (∀ k ep w, (k, ep, w) ∈ r.fvs → k < d) ∧
      (∀ (nid : Nat) (p : FWeight), (nid, .dupPos p) ∈ r.nodes ∨ (nid, .dupNeg p) ∈ r.nodes → p = .id) := by
  induction t with
  | var k =>
    intro d tgt wTgt lo hcl _
    simp only [compileAux, wireEndpoints, List.nil_append, List.map_cons, List.map_nil]
    refine ⟨Nat.le_refl _, by simp, (fun _ _ h => nomatch h), by simp, ?_, ?_, ?_⟩
    · intro ep hm; cases hm with | head => exact Or.inl rfl | tail _ h => cases h
    · intro k' ep w hm
      cases hm with
      | head => exact hcl
      | tail _ h => cases h
    · intro _ _ h; rcases h with h | h <;> cases h
  | lam body ih =>
    intro d tgt wTgt lo hcl hTgtOut
    simp only [compileAux]
    have hBody := ih (d + 1) (.node lo .aux1) .id (lo + 1) hcl
      (fun nid p heq => by cases heq; omega)
    dsimp only at hBody
    generalize hrB : compileAux body (.node lo .aux1) .id (lo + 1) = rB at hBody ⊢
    rcases hBody with ⟨hBLe, hBNdN, hBRngN, hBNdE, hBEp, hBFv, hBDup⟩
    have hNdFvs : (rB.fvs.map (fun x => x.2.1)).Nodup :=
      (List.nodup_append.mp hBNdE).2.1
    have hNdSplit := splitFvsAtLam_endpoints_nodup rB.fvs hNdFvs
    have hSplitParts := List.nodup_append.mp hNdSplit
    have hMemSplit := splitFvsAtLam_endpoints_mem rB.fvs
    have hFanRootOut : ∀ (nid : Nat) (p : Port), Endpoint.node lo .aux0 = .node nid p → nid < rB.nextId := by
      intro nid p heq; cases heq; omega
    have hFanOccsOut : ∀ ep w, (ep, w) ∈ (splitFvsAtLam rB.fvs).1 → ∀ (nid : Nat) (p : Port), ep = .node nid p → nid < rB.nextId := by
      intro ep w hm nid p heq
      have hfmem := hMemSplit.1 ep w hm
      have hall := hBEp ep (List.mem_append_right _ hfmem)
      rcases hall with h1 | ⟨n', p', h2, _, hlt⟩
      · rw [heq] at h1; cases h1; omega
      · rw [heq] at h2; cases h2; exact hlt
    have hFanDist : (Endpoint.node lo .aux0 :: (splitFvsAtLam rB.fvs).1.map Prod.fst).Nodup := by
      rw [List.nodup_cons]
      refine ⟨?_, hSplitParts.1⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨⟨ep', w'⟩, hme, hEq⟩
      dsimp only at hEq
      have hfmem := hMemSplit.1 ep' w' hme
      have hall := hBEp ep' (List.mem_append_right _ hfmem)
      rw [hEq] at hall
      rcases hall with h1 | ⟨n', p', h2, hlo1, _⟩
      · cases h1
      · cases h2; omega
    have hFan := wireFanTree_invariants (.node lo .aux0) (splitFvsAtLam rB.fvs).1 rB.nextId
      hFanRootOut hFanOccsOut hFanDist
    dsimp only at hFan
    generalize hsplit : splitFvsAtLam rB.fvs = split at hFan hNdSplit hSplitParts hMemSplit ⊢
    generalize hresFan : wireFanTree (.node lo .aux0) split.1 rB.nextId = resFan at hFan ⊢
    rcases hFan with ⟨hFLe, hFNdN, hFRngN, hFNdW, hFEpW⟩
    -- Helper: every `fanNodes` dup has `traj = .id`.
    have hFanDupId : ∀ (rt : Endpoint) (occs : List (Endpoint × FWeight)) (nid0 nid : Nat) (p : FWeight),
        (nid, .dupPos p) ∈ (wireFanTree rt occs nid0).2.1 ∨
        (nid, .dupNeg p) ∈ (wireFanTree rt occs nid0).2.1 → p = .id := by
      intro rt occs
      induction occs generalizing rt with
      | nil =>
        intro nid0 nid p h
        simp only [wireFanTree] at h
        rcases h with h | h <;> cases h with | tail _ h2 => cases h2
      | cons hd tl ihtl =>
        intro nid0 nid p h
        cases tl with
        | nil =>
          simp only [wireFanTree] at h
          rcases h with h | h <;> cases h
        | cons hd2 tl2 =>
          simp only [wireFanTree] at h
          rcases h with h | h
          · cases h with | tail _ h2 => exact ihtl _ _ _ _ (Or.inl h2)
          · cases h with | head => rfl | tail _ h2 => exact ihtl _ _ _ _ (Or.inr h2)
    have hFanDupId' : ∀ (nid : Nat) (p : FWeight),
        (nid, .dupPos p) ∈ resFan.2.1 ∨ (nid, .dupNeg p) ∈ resFan.2.1 → p = .id := by
      rw [← hresFan]
      exact hFanDupId (.node lo .aux0) split.1 rB.nextId
    have hSplitBnd : ∀ k ep w, (k, ep, w) ∈ split.2 → k < d := by
      rw [← hsplit]; exact splitFvsAtLam_bounds d rB.fvs hBFv
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Nodes nodup
      rw [List.map_cons, List.nodup_cons, List.map_append]
      refine ⟨?_, nodup_append_of_disjoint hBNdN hFNdN ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hm1 | hm2
        · rcases List.mem_map.mp hm1 with ⟨⟨nid, c⟩, hmc, hEq⟩
          dsimp only at hEq; subst hEq; have := hBRngN nid c hmc; omega
        · rcases List.mem_map.mp hm2 with ⟨⟨nid, c⟩, hmc, hEq⟩
          dsimp only at hEq; subst hEq; have := hFRngN nid c hmc; omega
      · intro x hm1 hm2
        rcases List.mem_map.mp hm1 with ⟨⟨n1, c1⟩, hmc1, hEq1⟩
        rcases List.mem_map.mp hm2 with ⟨⟨n2, c2⟩, hmc2, hEq2⟩
        dsimp only at hEq1 hEq2
        have h1 := hBRngN n1 c1 hmc1
        have h2 := hFRngN n2 c2 hmc2
        omega
    · -- Node ID ranges
      intro nid c hm
      cases hm with
      | head => exact ⟨Nat.le_refl _, by omega⟩
      | tail _ hmt =>
        rcases List.mem_append.mp hmt with h1 | h2
        · have := hBRngN nid c h1; omega
        · have := hFRngN nid c h2; omega
    · -- Endpoints nodup: `[.node lo .prin, tgt] ++ wireEndpoints rB.wires ++ wireEndpoints fanWires ++ escFvs.eps`
      simp only [wireEndpoints, wireEndpoints_append, List.cons_append, List.append_assoc, List.nodup_cons]
      have hRestNd : (wireEndpoints rB.wires ++ (wireEndpoints resFan.2.2 ++ split.2.map (fun x => x.2.1))).Nodup := by
        have hFW_Esc : (wireEndpoints resFan.2.2 ++ split.2.map (fun x => x.2.1)).Nodup := by
          apply nodup_append_of_disjoint hFNdW hSplitParts.2.1
          intro ep hmFW hmEsc
          rcases List.mem_map.mp hmEsc with ⟨⟨k', e', w'⟩, hme, rfl⟩
          have hInBody := hBEp e' (List.mem_append_right _ (hMemSplit.2 k' e' w' hme))
          rcases hFEpW e' hmFW with hEq0 | hInBound | hInFanRng
          · subst hEq0
            rcases hInBody with h1 | ⟨n', p', h2, hlo1, _⟩
            · cases h1
            · cases h2; omega
          · exact hSplitParts.2.2 e' hInBound e' (List.mem_map.mpr ⟨(k', e', w'), hme, rfl⟩) rfl
          · rcases hInFanRng with ⟨nf, pf, rfl, hnf1, _⟩
            rcases hInBody with h1 | ⟨nb, pb, h2, _, hnb2⟩
            · cases h1; omega
            · cases h2; omega
        apply nodup_append_of_disjoint (List.nodup_append.mp hBNdE).1 hFW_Esc
        intro ep hmBW hmRight
        rcases List.mem_append.mp hmRight with hmFW | hmEsc
        · rcases hFEpW ep hmFW with hEq0 | hInBound | hInFanRng
          · subst hEq0
            rcases hBEp _ (List.mem_append_left _ hmBW) with h1 | ⟨nb, pb, h2, hlo1, _⟩
            · cases h1
            · cases h2; omega
          · rcases List.mem_map.mp hInBound with ⟨⟨e', w'⟩, hme, rfl⟩
            exact (List.nodup_append.mp hBNdE).2.2 e' hmBW e' (hMemSplit.1 e' w' hme) rfl
          · rcases hInFanRng with ⟨nf, pf, rfl, hnf1, _⟩
            rcases hBEp _ (List.mem_append_left _ hmBW) with h1 | ⟨nb, pb, h2, _, hnb2⟩
            · cases h1; omega
            · cases h2; omega
        · rcases List.mem_map.mp hmEsc with ⟨⟨k', e', w'⟩, hme, rfl⟩
          exact (List.nodup_append.mp hBNdE).2.2 e' hmBW e' (hMemSplit.2 k' e' w' hme) rfl
      have hNotInRest : ∀ ep, (ep = .node lo .prin ∨ ep = tgt) →
          ep ∉ wireEndpoints rB.wires ++ (wireEndpoints resFan.2.2 ++ split.2.map (fun x => x.2.1)) := by
        intro ep hep hm
        have hCheckBody : ep ∈ wireEndpoints rB.wires ++ rB.fvs.map (fun x => x.2.1) → False := by
          intro hmb
          rcases hBEp ep hmb with h1 | ⟨nb, pb, h2, hlo1, _⟩
          · rcases hep with rfl | rfl
            · cases h1
            · have := hTgtOut lo .aux1 h1; omega
          · rcases hep with rfl | rfl
            · cases h2; omega
            · have := hTgtOut nb pb h2; omega
        rcases List.mem_append.mp hm with hmBW | hmR
        · exact hCheckBody (List.mem_append_left _ hmBW)
        · rcases List.mem_append.mp hmR with hmFW | hmEsc
          · rcases hFEpW ep hmFW with hEq0 | hInBound | hInFanRng
            · rcases hep with rfl | rfl
              · cases hEq0
              · have := hTgtOut lo .aux0 hEq0; omega
            · rcases List.mem_map.mp hInBound with ⟨⟨e', w'⟩, hme, rfl⟩
              exact hCheckBody (List.mem_append_right _ (hMemSplit.1 e' w' hme))
            · rcases hInFanRng with ⟨nf, pf, rfl, hnf1, _⟩
              rcases hep with hEqP | hEqT
              · cases hEqP; omega
              · have := hTgtOut nf pf hEqT.symm; omega
          · rcases List.mem_map.mp hmEsc with ⟨⟨k', e', w'⟩, hme, rfl⟩
            exact hCheckBody (List.mem_append_right _ (hMemSplit.2 k' e' w' hme))
      refine ⟨?_, hNotInRest tgt (Or.inr rfl), hRestNd⟩
      intro hm
      cases hm with
      | head => exact absurd (hTgtOut lo .prin rfl) (Nat.lt_irrefl lo)
      | tail _ hmt => exact hNotInRest (.node lo .prin) (Or.inl rfl) hmt
    · -- Endpoint range
      intro ep hm
      simp only [wireEndpoints, wireEndpoints_append, List.cons_append, List.append_assoc, List.mem_cons] at hm
      rcases hm with rfl | rfl | hmt
      · exact Or.inr ⟨lo, .prin, rfl, Nat.le_refl _, by omega⟩
      · exact Or.inl rfl
      · rcases List.mem_append.mp hmt with hmBW | hmR
        · rcases hBEp ep (List.mem_append_left _ hmBW) with rfl | hRng
          · exact Or.inr ⟨lo, .aux1, rfl, Nat.le_refl _, by omega⟩
          · exact Or.inr (epInRange_mono (by omega) hFLe hRng)
        · rcases List.mem_append.mp hmR with hmFW | hmEsc
          · rcases hFEpW ep hmFW with rfl | hInBound | hRng
            · exact Or.inr ⟨lo, .aux0, rfl, Nat.le_refl _, by omega⟩
            · rcases List.mem_map.mp hInBound with ⟨⟨e', w'⟩, hme, rfl⟩
              rcases hBEp e' (List.mem_append_right _ (hMemSplit.1 e' w' hme)) with rfl | hRng
              · exact Or.inr ⟨lo, .aux1, rfl, Nat.le_refl _, by omega⟩
              · exact Or.inr (epInRange_mono (by omega) hFLe hRng)
            · exact Or.inr (epInRange_mono (by omega) (Nat.le_refl _) hRng)
          · rcases List.mem_map.mp hmEsc with ⟨⟨k', e', w'⟩, hme, rfl⟩
            rcases hBEp e' (List.mem_append_right _ (hMemSplit.2 k' e' w' hme)) with rfl | hRng
            · exact Or.inr ⟨lo, .aux1, rfl, Nat.le_refl _, by omega⟩
            · exact Or.inr (epInRange_mono (by omega) hFLe hRng)
    · -- Free-var depth bound
      exact hSplitBnd
    · -- Initial dup traj = .id
      intro nid p h
      rcases h with h1 | h2
      · cases h1 with
        | tail _ hm =>
          rcases List.mem_append.mp hm with hB | hF
          · exact hBDup nid p (Or.inl hB)
          · exact hFanDupId' nid p (Or.inl hF)
      · cases h2 with
        | tail _ hm =>
          rcases List.mem_append.mp hm with hB | hF
          · exact hBDup nid p (Or.inr hB)
          · exact hFanDupId' nid p (Or.inr hF)
  | app fn arg ihFn ihArg =>
    intro d tgt wTgt lo ⟨hclFn, hclArg⟩ hTgtOut
    simp only [compileAux]
    have hFn := ihFn d (.node lo .prin) .id (lo + 1) hclFn
      (fun nid p heq => by cases heq; omega)
    dsimp only at hFn
    generalize hrFn : compileAux fn (.node lo .prin) .id (lo + 1) = rFn at hFn ⊢
    rcases hFn with ⟨hFnLe, hFnNdN, hFnRngN, hFnNdE, hFnEp, hFnFv, hFnDup⟩
    have hArg := ihArg d (.node lo .aux0) .id rFn.nextId hclArg
      (fun nid p heq => by cases heq; omega)
    dsimp only at hArg
    generalize hrArg : compileAux arg (.node lo .aux0) .id rFn.nextId = rArg at hArg ⊢
    rcases hArg with ⟨hArgLe, hArgNdN, hArgRngN, hArgNdE, hArgEp, hArgFv, hArgDup⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Nodes nodup
      rw [List.map_cons, List.nodup_cons, List.map_append]
      refine ⟨?_, nodup_append_of_disjoint hFnNdN hArgNdN ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hm1 | hm2
        · rcases List.mem_map.mp hm1 with ⟨⟨nid, c⟩, hmc, hEq⟩
          dsimp only at hEq; subst hEq; have := hFnRngN nid c hmc; omega
        · rcases List.mem_map.mp hm2 with ⟨⟨nid, c⟩, hmc, hEq⟩
          dsimp only at hEq; subst hEq; have := hArgRngN nid c hmc; omega
      · intro x hm1 hm2
        rcases List.mem_map.mp hm1 with ⟨⟨n1, c1⟩, hmc1, hEq1⟩
        rcases List.mem_map.mp hm2 with ⟨⟨n2, c2⟩, hmc2, hEq2⟩
        dsimp only at hEq1 hEq2
        have h1 := hFnRngN n1 c1 hmc1
        have h2 := hArgRngN n2 c2 hmc2
        omega
    · -- Node ID ranges
      intro nid c hm
      cases hm with
      | head => exact ⟨Nat.le_refl _, by omega⟩
      | tail _ hmt =>
        rcases List.mem_append.mp hmt with h1 | h2
        · have := hFnRngN nid c h1; omega
        · have := hArgRngN nid c h2; omega
    · -- Endpoints nodup
      simp only [wireEndpoints, wireEndpoints_append, List.map_append, List.cons_append, List.nodup_cons]
      have hFnParts := List.nodup_append.mp hFnNdE
      have hArgParts := List.nodup_append.mp hArgNdE
      have hDisjFnArg : ∀ ep,
          ep ∈ wireEndpoints rFn.wires ++ rFn.fvs.map (fun x => x.2.1) →
          ep ∉ wireEndpoints rArg.wires ++ rArg.fvs.map (fun x => x.2.1) := by
        intro ep h1 h2
        rcases hFnEp ep h1 with rfl | ⟨n1, p1, rfl, h1a, h1b⟩ <;>
        rcases hArgEp _ h2 with hA1 | ⟨n2, p2, hA2, h2a, h2b⟩
        · cases hA1
        · cases hA2; omega
        · cases hA1; omega
        · cases hA2; omega
      have hRestNd : (wireEndpoints rFn.wires ++ wireEndpoints rArg.wires ++
          (rFn.fvs.map (fun x => x.2.1) ++ rArg.fvs.map (fun x => x.2.1))).Nodup := by
        have hW : (wireEndpoints rFn.wires ++ wireEndpoints rArg.wires).Nodup :=
          nodup_append_of_disjoint hFnParts.1 hArgParts.1
            (fun ep h1 h2 => hDisjFnArg ep (List.mem_append_left _ h1) (List.mem_append_left _ h2))
        have hF : (rFn.fvs.map (fun x => x.2.1) ++ rArg.fvs.map (fun x => x.2.1)).Nodup :=
          nodup_append_of_disjoint hFnParts.2.1 hArgParts.2.1
            (fun ep h1 h2 => hDisjFnArg ep (List.mem_append_right _ h1) (List.mem_append_right _ h2))
        apply nodup_append_of_disjoint hW hF
        intro ep hmW hmF
        rcases List.mem_append.mp hmW with h1 | h2 <;>
        rcases List.mem_append.mp hmF with h3 | h4
        · exact hFnParts.2.2 ep h1 ep h3 rfl
        · exact hDisjFnArg ep (List.mem_append_left _ h1) (List.mem_append_right _ h4)
        · exact hDisjFnArg ep (List.mem_append_right _ h3) (List.mem_append_left _ h2)
        · exact hArgParts.2.2 ep h2 ep h4 rfl
      have hNotInRest : ∀ ep, (ep = .node lo .aux1 ∨ ep = tgt) →
          ep ∉ wireEndpoints rFn.wires ++ wireEndpoints rArg.wires ++
               (rFn.fvs.map (fun x => x.2.1) ++ rArg.fvs.map (fun x => x.2.1)) := by
        intro ep hep hm
        have hCheck : (ep ∈ wireEndpoints rFn.wires ++ rFn.fvs.map (fun x => x.2.1)) ∨
                      (ep ∈ wireEndpoints rArg.wires ++ rArg.fvs.map (fun x => x.2.1)) := by
          rcases List.mem_append.mp hm with hmW | hmF
          · rcases List.mem_append.mp hmW with h1 | h2
            · exact Or.inl (List.mem_append_left _ h1)
            · exact Or.inr (List.mem_append_left _ h2)
          · rcases List.mem_append.mp hmF with h1 | h2
            · exact Or.inl (List.mem_append_right _ h1)
            · exact Or.inr (List.mem_append_right _ h2)
        rcases hCheck with h1 | h2
        · rcases hFnEp ep h1 with hE | ⟨n', p', hE, hlo1, _⟩
          · rcases hep with rfl | rfl
            · cases hE
            · have := hTgtOut lo .prin hE; omega
          · rcases hep with rfl | rfl
            · cases hE; omega
            · have := hTgtOut n' p' hE; omega
        · rcases hArgEp ep h2 with hE | ⟨n', p', hE, hlo1, _⟩
          · rcases hep with rfl | rfl
            · cases hE
            · have := hTgtOut lo .aux0 hE; omega
          · rcases hep with rfl | rfl
            · cases hE; omega
            · have := hTgtOut n' p' hE; omega
      refine ⟨?_, hNotInRest tgt (Or.inr rfl), hRestNd⟩
      intro hm
      cases hm with
      | head => exact absurd (hTgtOut lo .aux1 rfl) (Nat.lt_irrefl lo)
      | tail _ hmt => exact hNotInRest (.node lo .aux1) (Or.inl rfl) hmt
    · -- Endpoint ranges
      intro ep hm
      simp only [wireEndpoints, wireEndpoints_append, List.map_append, List.cons_append, List.mem_cons] at hm
      rcases hm with rfl | rfl | hmt
      · exact Or.inr ⟨lo, .aux1, rfl, Nat.le_refl _, by omega⟩
      · exact Or.inl rfl
      · have hCheck : (ep ∈ wireEndpoints rFn.wires ++ rFn.fvs.map (fun x => x.2.1)) ∨
                      (ep ∈ wireEndpoints rArg.wires ++ rArg.fvs.map (fun x => x.2.1)) := by
          rcases List.mem_append.mp hmt with hmW | hmF
          · rcases List.mem_append.mp hmW with h1 | h2
            · exact Or.inl (List.mem_append_left _ h1)
            · exact Or.inr (List.mem_append_left _ h2)
          · rcases List.mem_append.mp hmF with h1 | h2
            · exact Or.inl (List.mem_append_right _ h1)
            · exact Or.inr (List.mem_append_right _ h2)
        rcases hCheck with h1 | h2
        · rcases hFnEp ep h1 with rfl | hRng
          · exact Or.inr ⟨lo, .prin, rfl, Nat.le_refl _, by omega⟩
          · exact Or.inr (epInRange_mono (by omega) hArgLe hRng)
        · rcases hArgEp ep h2 with rfl | hRng
          · exact Or.inr ⟨lo, .aux0, rfl, Nat.le_refl _, by omega⟩
          · exact Or.inr (epInRange_mono (by omega) (Nat.le_refl _) hRng)
    · -- Free-var depth bound
      intro k ep w hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hFnFv k ep w h1
      · exact hArgFv k ep w h2
    · -- Initial dup traj = .id
      intro nid p h
      rcases h with h1 | h2
      · cases h1 with
        | tail _ hm =>
          rcases List.mem_append.mp hm with hF | hA
          · exact hFnDup nid p (Or.inl hF)
          · exact hArgDup nid p (Or.inl hA)
      · cases h2 with
        | tail _ hm =>
          rcases List.mem_append.mp hm with hF | hA
          · exact hFnDup nid p (Or.inr hF)
          · exact hArgDup nid p (Or.inr hA)

/-- **Theorem (`compileStaticGoI_wellFormed`)**:
    Every closed de Bruijn $\lambda$-term compiles to a well-formed static GoI interaction net
    with zero dangling free variables and all initial `dup` fans at trajectory `.id`. -/
theorem compileStaticGoI_wellFormed (t : DBTerm) (hClosed : ClosedDBTerm t) :
    WellFormed (compileStaticGoI t) ∧
    (compileAux t (.ext 0) .id 0).fvs = [] ∧
    (∀ nid p, HasNode (compileStaticGoI t) nid (.dupPos p) ∨
              HasNode (compileStaticGoI t) nid (.dupNeg p) → p = .id) := by
  have h := compileAux_invariants t 0 (.ext 0) .id 0 hClosed (fun _ _ heq => by cases heq)
  rcases h with ⟨_, hNdN, _, hNdE, _, hFv, hDup⟩
  have hFvsNil : (compileAux t (.ext 0) .id 0).fvs = [] := by
    cases hf : (compileAux t (.ext 0) .id 0).fvs with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨k, ep, w⟩
      have := hFv k ep w (by rw [hf]; exact List.Mem.head _)
      omega
  refine ⟨⟨hNdN, by simp [compileStaticGoI], (List.nodup_append.mp hNdE).1⟩, hFvsNil, ?_⟩
  intro nid p hd
  exact hDup nid p hd

/-! ============================================================================
    PART 3 — Straight Non-Backtracking GoI Paths, Cut-Set $\sigma$, & Execution Formula `Ex(G)`
    ============================================================================ -/

/-- Half-edge direction at a port endpoint:
    - `intoWire`: leaving the endpoint onto its incident wire,
    - `intoNode`: arriving at the endpoint from its incident wire, entering the cell. -/
inductive HalfDir where
  | intoWire
  | intoNode
  deriving Repr, DecidableEq

def HalfDir.flip : HalfDir → HalfDir
  | .intoWire => .intoNode
  | .intoNode => .intoWire

@[simp] theorem HalfDir.flip_flip (d : HalfDir) : d.flip.flip = d := by
  cases d <;> rfl

/-- Directed half-port endpoint in a GoI net. -/
structure OrientedEnd where
  ep  : Endpoint
  dir : HalfDir
  deriving Repr, DecidableEq

def OrientedEnd.flip (oe : OrientedEnd) : OrientedEnd := ⟨oe.ep, oe.dir.flip⟩

@[simp] theorem OrientedEnd.flip_flip (oe : OrientedEnd) : oe.flip.flip = oe := by
  cases oe; simp [OrientedEnd.flip]

/-- A single atomic step in a straight, non-backtracking GoI path:
    - `wire`: `(u, intoWire) ⟶ (v, intoNode)` along wire `u —w→ v`,
    - `cell`: `((nid, pin), intoNode) ⟶ ((nid, pout), intoWire)` across cell `nid` (`pin ≠ pout`). -/
inductive GoIStep (G : GoIGraph) : OrientedEnd → OrientedEnd → Type where
  | wire {u v : Endpoint} {w : FWeight}
      (hw : HasWire G u v w) :
      GoIStep G ⟨u, .intoWire⟩ ⟨v, .intoNode⟩
  | cell {nid : NodeId} {pin pout : Port} {c : GoICell} {cw : BKWeight}
      (hn : HasNode G nid c)
      (hc : cellStepWeight c pin pout = some cw) :
      GoIStep G ⟨.node nid pin, .intoNode⟩ ⟨.node nid pout, .intoWire⟩

/-- A straight, non-backtracking GoI path in `G`.
    Strict `wire ↔ cell` alternation (and therefore zero backtracking!) is type-enforced
    by the `HalfDir` index on `OrientedEnd`. -/
inductive GoIPath (G : GoIGraph) : OrientedEnd → OrientedEnd → Type where
  | nil  (a : OrientedEnd) : GoIPath G a a
  | cons {a b c : OrientedEnd} (s : GoIStep G a b) (rest : GoIPath G b c) : GoIPath G a c

/-- Exact dynamic-algebra weight of a single `GoIStep`. -/
def stepWeight {G : GoIGraph} : {a b : OrientedEnd} → GoIStep G a b → BKWeight
  | _, _, .wire (w := w) _ => .bk w
  | _, _, .cell (cw := cw) _ _ => cw

/-- Pure Thompson-$F$ BK-rope projection of a single `GoIStep`. -/
def stepBKWeight {G : GoIGraph} : {a b : OrientedEnd} → GoIStep G a b → FWeight
  | _, _, .wire (w := w) _ => w
  | _, _, .cell (c := c) (pin := pin) (pout := pout) _ _ => cellBKWeight c pin pout

/-- Exact path-weight homomorphism `pathWeight : GoIPath G a b → BKWeight`. -/
def pathWeight {G : GoIGraph} : {a b : OrientedEnd} → GoIPath G a b → BKWeight
  | _, _, .nil _ => .id
  | _, _, .cons s rest => .cat (stepWeight s) (pathWeight rest)

/-- Pure Thompson-$F$ BK-rope path homomorphism `pathBKWeight : GoIPath G a b → FWeight`. -/
def pathBKWeight {G : GoIGraph} : {a b : OrientedEnd} → GoIPath G a b → FWeight
  | _, _, .nil _ => .id
  | _, _, .cons s rest => .cat (stepBKWeight s) (pathBKWeight rest)

/-- Exact path concatenation `GoIPath.append`. -/
def GoIPath.append {G : GoIGraph} :
    {a b c : OrientedEnd} → GoIPath G a b → GoIPath G b c → GoIPath G a c
  | _, _, _, .nil _, q => q
  | _, _, _, .cons s rest, q => .cons s (rest.append q)

theorem GoIPath.append_nil {G : GoIGraph} :
    {a b : OrientedEnd} → (p : GoIPath G a b) → p.append (.nil b) = p
  | _, _, .nil _ => rfl
  | _, _, .cons s rest => congrArg (GoIPath.cons s) (GoIPath.append_nil rest)

theorem GoIPath.append_assoc {G : GoIGraph} :
    {a b c d : OrientedEnd} → (p : GoIPath G a b) → (q : GoIPath G b c) → (r : GoIPath G c d) →
    (p.append q).append r = p.append (q.append r)
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .cons s rest, q, r => congrArg (GoIPath.cons s) (GoIPath.append_assoc rest q r)

/-- Exact path-weight homomorphism law for `append`. -/
theorem pathWeight_append {G : GoIGraph} :
    {a b c : OrientedEnd} → (p : GoIPath G a b) → (q : GoIPath G b c) →
    BKEq (pathWeight (p.append q)) (.cat (pathWeight p) (pathWeight q))
  | _, _, _, .nil _, q => bkEq_symm (bkEq_id_left (pathWeight q))
  | _, _, _, .cons s rest, q =>
    bkEq_trans
      (bkEq_cat_congr (bkEq_refl (stepWeight s)) (pathWeight_append rest q))
      (bkEq_symm (bkEq_cat_assoc (stepWeight s) (pathWeight rest) (pathWeight q)))

/-- Exact Thompson-$F$ BK-rope homomorphism law for `append`. -/
theorem pathBKWeight_append {G : GoIGraph} :
    {a b c : OrientedEnd} → (p : GoIPath G a b) → (q : GoIPath G b c) →
    FEq (pathBKWeight (p.append q)) (.cat (pathBKWeight p) (pathBKWeight q))
  | _, _, _, .nil _, q => feq_symm (feq_id_left (pathBKWeight q))
  | _, _, _, .cons s rest, q =>
    feq_trans
      (feq_cat_congr (feq_refl (stepBKWeight s)) (pathBKWeight_append rest q))
      (feq_symm (feq_cat_assoc (stepBKWeight s) (pathBKWeight rest) (pathBKWeight q)))

/-- Constructive wire reversal helper: extracts the exact physical reversed wire witness from `G.wires`. -/
def findRevWire {G : GoIGraph} {u v : Endpoint} {w : FWeight}
    (hw : HasWire G u v w) :
    Σ' (w' : FWeight), HasWire G v u w' ∧ FEq w' (.rev w) :=
  let rec go : (ws : List Wire) →
      ((⟨u, v, w⟩ ∈ ws) ∨ (∃ w0, ⟨v, u, w0⟩ ∈ ws ∧ w = .rev w0)) →
      (∀ e ∈ ws, e ∈ G.wires) →
      Σ' (w' : FWeight), HasWire G v u w' ∧ FEq w' (.rev w)
    | [], h, _ => False.elim (by rcases h with h1 | ⟨_, h1, _⟩ <;> cases h1)
    | e :: es, h, hsub =>
      if he1 : e = ⟨u, v, w⟩ then
        ⟨.rev w, Or.inr ⟨w, hsub e (List.Mem.head _) |> fun hm => he1 ▸ hm, rfl⟩, feq_refl (.rev w)⟩
      else if he2 : e.src = v ∧ e.dst = u ∧ w = .rev e.w then
        ⟨e.w, Or.inl (by
          have hm := hsub e (List.Mem.head _)
          rcases e with ⟨esrc, edst, ew⟩
          rcases he2 with ⟨rfl, rfl, _⟩
          exact hm),
         he2.2.2 ▸ feq_symm (feq_rev_rev e.w)⟩
      else
        go es (by
          rcases h with hm | ⟨w0, hm, hrev⟩
          · cases hm with
            | head => exact absurd rfl he1
            | tail _ htl => exact Or.inl htl
          · cases hm with
            | head => exact absurd ⟨rfl, rfl, hrev⟩ he2
            | tail _ htl => exact Or.inr ⟨w0, htl, hrev⟩)
          (fun x hx => hsub x (List.Mem.tail _ hx))
  go G.wires hw (fun _ h => h)

/-- Reverse a single `GoIStep` (`a ⟶ b` becomes `b.flip ⟶ a.flip`) while reversing both weights! -/
def stepRev {G : GoIGraph} {a b : OrientedEnd} (s : GoIStep G a b) :
    Σ' (s' : GoIStep G b.flip a.flip),
      BKEq (stepWeight s') (.rev (stepWeight s)) ∧
      FEq (stepBKWeight s') (.rev (stepBKWeight s)) :=
  match s with
  | .wire (w := w) hw =>
      let ⟨w', hw', hfeq⟩ := findRevWire hw
      ⟨.wire hw',
       bkEq_trans (bkEq_bk_congr hfeq) (bkEq_symm (bkEq_bk_rev w)),
       hfeq⟩
  | .cell (c := c) (pin := pin) (pout := pout) (cw := cw) hn hc =>
      match hRev : cellStepWeight c pout pin with
      | some cw' =>
          ⟨.cell hn hRev,
           by
             rcases cellStepWeight_rev hc with ⟨cw0, h0, hEq0⟩
             rw [hRev] at h0; injection h0 with hcw; subst hcw; exact hEq0,
           cellBKWeight_rev hc⟩
      | none =>
          False.elim (by
            rcases cellStepWeight_rev hc with ⟨cw0, h0, _⟩
            rw [hRev] at h0; cases h0)

/-- Exact path reversal `GoIPath.rev : GoIPath G a b → GoIPath G b.flip a.flip`. -/
def GoIPath.rev {G : GoIGraph} : {a b : OrientedEnd} → GoIPath G a b → GoIPath G b.flip a.flip
  | _, _, .nil a => .nil a.flip
  | _, _, .cons s rest => rest.rev.append (.cons (stepRev s).1 (.nil _))

/-- Exact `pathWeight` reversal law (`pathWeight p.rev ≈ rev (pathWeight p)`). -/
theorem pathWeight_rev {G : GoIGraph} :
    {a b : OrientedEnd} → (p : GoIPath G a b) →
    BKEq (pathWeight p.rev) (.rev (pathWeight p))
  | _, _, .nil _ => bkEq_symm bkEq_rev_id
  | _, _, .cons s rest => by
    simp only [GoIPath.rev, pathWeight]
    have h1 := pathWeight_append rest.rev (.cons (stepRev s).1 (.nil _))
    have h2 : BKEq (pathWeight (.cons (stepRev s).1 (.nil _))) (stepWeight (stepRev s).1) :=
      bkEq_id_right _
    have h3 : BKEq (pathWeight (.cons (stepRev s).1 (.nil _))) (.rev (stepWeight s)) :=
      bkEq_trans h2 (stepRev s).2.1
    exact bkEq_trans h1
      (bkEq_trans (bkEq_cat_congr (pathWeight_rev rest) h3)
                  (bkEq_symm (bkEq_rev_cat (stepWeight s) (pathWeight rest))))

/-- Exact `pathBKWeight` reversal law (`pathBKWeight p.rev ≈ rev (pathBKWeight p)`). -/
theorem pathBKWeight_rev {G : GoIGraph} :
    {a b : OrientedEnd} → (p : GoIPath G a b) →
    FEq (pathBKWeight p.rev) (.rev (pathBKWeight p))
  | _, _, .nil _ => feq_symm feq_rev_id
  | _, _, .cons s rest => by
    simp only [GoIPath.rev, pathBKWeight]
    have h1 := pathBKWeight_append rest.rev (.cons (stepRev s).1 (.nil _))
    have h2 : FEq (pathBKWeight (.cons (stepRev s).1 (.nil _))) (stepBKWeight (stepRev s).1) :=
      feq_id_right _
    have h3 : FEq (pathBKWeight (.cons (stepRev s).1 (.nil _))) (.rev (stepBKWeight s)) :=
      feq_trans h2 (stepRev s).2.2
    exact feq_trans h1
      (feq_trans (feq_cat_congr (pathBKWeight_rev rest) h3)
                 (feq_symm (feq_rev_cat (stepBKWeight s) (pathBKWeight rest))))

/-! ### 3.1 Cut-Set $\sigma(G)$, Bounce Count $k$, & Girard's Static Execution Formula `Ex(G)` -/

/-- Exact rule-family classification of active cuts $\sigma(G)$ in S8S10. -/
inductive CutKind where
  | beta
  | dupLam
  | dupApp
  | dupAnn
  | dupComm
  | era
  | demand
  deriving Repr, DecidableEq

/-- An active redex (cut) in $\sigma(G)$: a principal-to-principal wire between a POS and NEG cell. -/
structure Cut (G : GoIGraph) where
  idA   : NodeId
  idB   : NodeId
  cA    : GoICell
  cB    : GoICell
  w     : FWeight
  hA    : HasNode G idA cA
  hB    : HasNode G idB cB
  hPolA : cellPol cA = .pos
  hPolB : cellPol cB = .neg
  hWire : HasWire G (.node idA .prin) (.node idB .prin) w

def Cut.kind {G : GoIGraph} (cut : Cut G) : CutKind :=
  match cut.cA, cut.cB with
  | .eraPos, _ => .era
  | _, .eraNeg => .era
  | .lam _, .app => .beta
  | .lam _, .dupNeg _ => .dupLam
  | .dupPos _, .app => .dupApp
  | .dupPos pA, .dupNeg pB =>
      if fanPairingVerdict pA cut.w pB then .dupAnn else .dupComm
  | _, _ => .demand

/-- Number of cut-wire ($\sigma$) principal-to-principal bounces along a GoI path —
    literally the exponent $k$ in Girard's Execution Formula $\mathrm{Ex}(M) = \sum_{k \ge 0} \pi (\sigma \cdot M)^k \pi$. -/
def isCutStep {G : GoIGraph} : {a b : OrientedEnd} → GoIStep G a b → Nat
  | _, _, .wire (u := .node _ .prin) (v := .node _ .prin) _ => 1
  | _, _, _ => 0

def cutBounces {G : GoIGraph} : {a b : OrientedEnd} → GoIPath G a b → Nat
  | _, _, .nil _ => 0
  | _, _, .cons s rest => isCutStep s + cutBounces rest

theorem cutBounces_append {G : GoIGraph} :
    {a b c : OrientedEnd} → (p : GoIPath G a b) → (q : GoIPath G b c) →
    cutBounces (p.append q) = cutBounces p + cutBounces q
  | _, _, _, .nil _, _ => by simp [GoIPath.append, cutBounces]
  | _, _, _, .cons s rest, q => by
    simp only [GoIPath.append, cutBounces, cutBounces_append rest q]
    omega

/-- A straight non-null maximal GoI path from external port `e1` to external port `e2`. -/
structure MaxNonNullPath (G : GoIGraph) (e1 e2 : ExtId) where
  path    : GoIPath G ⟨.ext e1, .intoWire⟩ ⟨.ext e2, .intoNode⟩
  nonNull : IsNonNull (pathWeight path)

/-- **Girard's Static Execution Formula `Ex(G)` (Weight-Set Form)**:
    The exact set of non-null algebra weights `W` realized by maximal straight GoI paths
    between external ports `e1` and `e2` via arbitrary bounces $k \ge 0$ through $\sigma$. -/
def InEx (G : GoIGraph) (e1 e2 : ExtId) (W : BKWeight) : Prop :=
  e1 ∈ G.exts ∧ e2 ∈ G.exts ∧
  ∃ (p : MaxNonNullPath G e1 e2), BKEq (pathWeight p.path) W

/-- **Girard's Static Execution Formula `Ex(G)` (Token-Transport Form)**:
    Exact partial-bijection semantics of `Ex(G)` on `GoIState`. -/
def ExSem (G : GoIGraph) (e1 e2 : ExtId) (s1 s2 : GoIState) : Prop :=
  e1 ∈ G.exts ∧ e2 ∈ G.exts ∧
  ∃ (p : GoIPath G ⟨.ext e1, .intoWire⟩ ⟨.ext e2, .intoNode⟩), evalRel (pathWeight p) s1 s2

/-- **Exact Weight-Preserving Path Bijection** between `MaxNonNullPath G e1 e2` and
    `MaxNonNullPath G' e1 e2` (stronger than set equality `InEx G' = InEx G`!). -/
structure PathBijection (G G' : GoIGraph) (e1 e2 : ExtId) where
  toFun     : MaxNonNullPath G e1 e2 → MaxNonNullPath G' e1 e2
  invFun    : MaxNonNullPath G' e1 e2 → MaxNonNullPath G e1 e2
  left_inv  : ∀ p, invFun (toFun p) = p
  right_inv : ∀ q, toFun (invFun q) = q
  weight_eq : ∀ p, BKEq (pathWeight (toFun p).path) (pathWeight p.path)

def PathBijection.refl (G : GoIGraph) (e1 e2 : ExtId) : PathBijection G G e1 e2 where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  weight_eq := fun p => bkEq_refl (pathWeight p.path)

def PathBijection.symm {G G' : GoIGraph} {e1 e2 : ExtId}
    (b : PathBijection G G' e1 e2) : PathBijection G' G e1 e2 where
  toFun := b.invFun
  invFun := b.toFun
  left_inv := b.right_inv
  right_inv := b.left_inv
  weight_eq := fun q => by
    have h := b.weight_eq (b.invFun q)
    rw [b.right_inv] at h
    exact bkEq_symm h

def PathBijection.trans {G1 G2 G3 : GoIGraph} {e1 e2 : ExtId}
    (b1 : PathBijection G1 G2 e1 e2) (b2 : PathBijection G2 G3 e1 e2) :
    PathBijection G1 G3 e1 e2 where
  toFun := fun p => b2.toFun (b1.toFun p)
  invFun := fun r => b1.invFun (b2.invFun r)
  left_inv := fun p => by simp [b2.left_inv, b1.left_inv]
  right_inv := fun r => by simp [b1.right_inv, b2.right_inv]
  weight_eq := fun p => bkEq_trans (b2.weight_eq (b1.toFun p)) (b1.weight_eq p)

theorem PathBijection.inEx_iff {G G' : GoIGraph} {e1 e2 : ExtId}
    (hExts : G'.exts = G.exts) (b : PathBijection G G' e1 e2) (W : BKWeight) :
    InEx G' e1 e2 W ↔ InEx G e1 e2 W := by
  constructor
  · rintro ⟨h1, h2, q, hW⟩
    refine ⟨hExts ▸ h1, hExts ▸ h2, b.invFun q, ?_⟩
    exact bkEq_trans (b.symm.weight_eq q) hW
  · rintro ⟨h1, h2, p, hW⟩
    refine ⟨hExts.symm ▸ h1, hExts.symm ▸ h2, b.toFun p, ?_⟩
    exact bkEq_trans (b.weight_eq p) hW

theorem PathBijection.exSem_iff {G G' : GoIGraph} {e1 e2 : ExtId}
    (hExts : G'.exts = G.exts) (b : PathBijection G G' e1 e2) (s1 s2 : GoIState) :
    ExSem G' e1 e2 s1 s2 ↔ ExSem G e1 e2 s1 s2 := by
  constructor
  · rintro ⟨h1, h2, q, hrel⟩
    let qm : MaxNonNullPath G' e1 e2 := ⟨q, ⟨s1, s2, hrel⟩⟩
    exact ⟨hExts ▸ h1, hExts ▸ h2, (b.invFun qm).path,
           (b.symm.weight_eq qm s1 s2).mpr hrel⟩
  · rintro ⟨h1, h2, p, hrel⟩
    let pm : MaxNonNullPath G e1 e2 := ⟨p, ⟨s1, s2, hrel⟩⟩
    exact ⟨hExts.symm ▸ h1, hExts.symm ▸ h2, (b.toFun pm).path,
           (b.weight_eq pm s1 s2).mpr hrel⟩

/-! ============================================================================
    PART 4 — Local S8S10 Rewrite Rules & Exact Trace-Preserving Surgery
    ============================================================================ -/

/-! ### 4.1 Path Length, Non-Null Decomposition, & Universal `PatchKit` Bijection Engine -/

def pathLen {G : GoIGraph} : {a b : OrientedEnd} → GoIPath G a b → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => 1 + pathLen rest

theorem pathLen_append {G : GoIGraph} :
    {a b c : OrientedEnd} → (p : GoIPath G a b) → (q : GoIPath G b c) →
    pathLen (p.append q) = pathLen p + pathLen q
  | _, _, _, .nil _, _ => by simp [GoIPath.append, pathLen]
  | _, _, _, .cons _ rest, q => by simp [GoIPath.append, pathLen, pathLen_append rest q]; omega

theorem nonNull_of_append {G : GoIGraph} {a b c : OrientedEnd}
    (p : GoIPath G a b) (q : GoIPath G b c) (h : IsNonNull (pathWeight (p.append q))) :
    IsNonNull (pathWeight p) ∧ IsNonNull (pathWeight q) := by
  rcases h with ⟨s1, s2, hrel⟩
  rcases (pathWeight_append p q s1 s2).mp hrel with ⟨mid, hp, hq⟩
  exact ⟨⟨s1, mid, hp⟩, ⟨mid, s2, hq⟩⟩

theorem nonNull_of_cons {G : GoIGraph} {a b c : OrientedEnd}
    (s : GoIStep G a b) (rest : GoIPath G b c)
    (h : IsNonNull (pathWeight (.cons s rest))) :
    IsNonNull (stepWeight s) ∧ IsNonNull (pathWeight rest) := by
  rcases h with ⟨s1, s2, mid, hs, hr⟩
  exact ⟨⟨s1, mid, hs⟩, ⟨mid, s2, hr⟩⟩

theorem nonNull_append_congr {G : GoIGraph} {a b c : OrientedEnd}
    {p1 p2 : GoIPath G a b} {q1 q2 : GoIPath G b c}
    (hp : BKEq (pathWeight p1) (pathWeight p2))
    (hq : BKEq (pathWeight q1) (pathWeight q2)) :
    BKEq (pathWeight (p1.append q1)) (pathWeight (p2.append q2)) :=
  bkEq_trans (pathWeight_append p1 q1)
    (bkEq_trans (bkEq_cat_congr hp hq) (bkEq_symm (pathWeight_append p2 q2)))

theorem step_wire_eq_of_wf {G : GoIGraph} (hwf : WellFormed G)
    {u v1 v2 : Endpoint} {w1 w2 : FWeight}
    (h1 : HasWire G u v1 w1) (h2 : HasWire G u v2 w2) :
    v1 = v2 ∧ w1 = w2 :=
  hasWire_unique hwf h1 h2

/-- A local split of a non-null path entering a rewrite patch at ambient `a` into a
    non-empty local segment `seg` exiting at ambient `a'` plus its matching residual `seg'`. -/
structure PatchSplit (G G' : GoIGraph) (isAmb : Endpoint → Bool)
    (isAmbStepG' : ∀ {x y}, GoIStep G' x y → Bool)
    (a z : OrientedEnd) (p : GoIPath G a z) where
  a'       : OrientedEnd
  ha'      : isAmb a'.ep = true
  seg      : GoIPath G a a'
  tail     : GoIPath G a' z
  seg_pos  : 1 ≤ pathLen seg
  eq_app   : seg.append tail = p
  seg'     : GoIPath G' a a'
  seg'_ne  : ∃ (b' : OrientedEnd) (s' : GoIStep G' a b') (r' : GoIPath G' b' a'),
               seg' = .cons s' r' ∧ isAmbStepG' s' = false
  w_eq     : BKEq (pathWeight seg') (pathWeight seg)

/-- Universal symmetric local-patch surgery kit between `G` and `G'`.
    Once a local rewrite rule supplies `PatchKit G G'`, `PatchKit.toPathBijection`
    constructs an exact weight-preserving 1-to-1 bijection `PathBijection G G' e1 e2`
    between ALL maximal non-null external-to-external paths of `G` and `G'`! -/
structure PatchKit (G G' : GoIGraph) where
  exts_eq      : G'.exts = G.exts
  isAmb        : Endpoint → Bool
  ext_amb      : ∀ e, isAmb (.ext e) = true
  isAmbStepG   : ∀ {x y}, GoIStep G x y → Bool
  isAmbStepG'  : ∀ {x y}, GoIStep G' x y → Bool
  ambFwd       : ∀ {x y} (s : GoIStep G x y), isAmb x.ep = true → isAmbStepG s = true →
                   Σ' (s' : GoIStep G' x y),
                     isAmb y.ep = true ∧ isAmbStepG' s' = true ∧
                     BKEq (stepWeight s') (stepWeight s)
  ambBwd       : ∀ {x y} (s' : GoIStep G' x y), isAmb x.ep = true → isAmbStepG' s' = true →
                   Σ' (s : GoIStep G x y),
                     isAmb y.ep = true ∧ isAmbStepG s = true ∧
                     BKEq (stepWeight s) (stepWeight s')
  amb_left_inv : ∀ {x y} (s : GoIStep G x y) (hx : isAmb x.ep = true) (hs : isAmbStepG s = true),
                   let r := ambFwd s hx hs
                   (ambBwd r.1 hx r.2.2.1).1 = s
  amb_right_inv : ∀ {x y} (s' : GoIStep G' x y) (hx : isAmb x.ep = true) (hs' : isAmbStepG' s' = true),
                   let r := ambBwd s' hx hs'
                   (ambFwd r.1 hx r.2.2.1).1 = s'
  patchFwd     : ∀ {a b z}, isAmb a.ep = true → isAmb z.ep = true →
                   (s : GoIStep G a b) → isAmbStepG s = false →
                   (rest : GoIPath G b z) → IsNonNull (pathWeight (.cons s rest)) →
                   PatchSplit G G' isAmb isAmbStepG' a z (.cons s rest)
  patchBwd     : ∀ {a b' z}, isAmb a.ep = true → isAmb z.ep = true →
                   (s' : GoIStep G' a b') → isAmbStepG' s' = false →
                   (rest' : GoIPath G' b' z) → IsNonNull (pathWeight (.cons s' rest')) →
                   PatchSplit G' G isAmb isAmbStepG a z (.cons s' rest')
  roundtrip_fwd : ∀ {a b z} (ha : isAmb a.ep = true) (hz : isAmb z.ep = true)
                    (s : GoIStep G a b) (hs : isAmbStepG s = false)
                    (rest : GoIPath G b z) (hnn : IsNonNull (pathWeight (.cons s rest))),
                    let sp := patchFwd ha hz s hs rest hnn
                    ∀ (tail' : GoIPath G' sp.a' z)
                      (hnn' : IsNonNull (pathWeight (sp.seg'.append tail'))),
                      ∀ (b' : OrientedEnd) (s' : GoIStep G' a b') (r' : GoIPath G' b' z)
                        (hs' : isAmbStepG' s' = false)
                        (heq : GoIPath.cons s' r' = sp.seg'.append tail'),
                        let spB := patchBwd ha hz s' hs' r' (heq.symm ▸ hnn')
                        ∃ (hA : spB.a' = sp.a'),
                          (hA ▸ spB.tail) = tail' ∧ (hA ▸ spB.seg') = sp.seg
  roundtrip_bwd : ∀ {a b' z} (ha : isAmb a.ep = true) (hz : isAmb z.ep = true)
                    (s' : GoIStep G' a b') (hs' : isAmbStepG' s' = false)
                    (rest' : GoIPath G' b' z) (hnn' : IsNonNull (pathWeight (.cons s' rest'))),
                    let sp := patchBwd ha hz s' hs' rest' hnn'
                    ∀ (tail : GoIPath G sp.a' z)
                      (hnn : IsNonNull (pathWeight (sp.seg'.append tail))),
                      ∀ (b : OrientedEnd) (s : GoIStep G a b) (r : GoIPath G b z)
                        (hs : isAmbStepG s = false)
                        (heq : GoIPath.cons s r = sp.seg'.append tail),
                        let spF := patchFwd ha hz s hs r (heq.symm ▸ hnn)
                        ∃ (hA : spF.a' = sp.a'),
                          (hA ▸ spF.tail) = tail ∧ (hA ▸ spF.seg') = sp.seg

/-- Symmetry of `PatchKit` (`G ≃ G'` implies `G' ≃ G`). -/
def PatchKit.symm {G G' : GoIGraph} (K : PatchKit G G') : PatchKit G' G where
  exts_eq       := K.exts_eq.symm
  isAmb         := K.isAmb
  ext_amb       := K.ext_amb
  isAmbStepG    := K.isAmbStepG'
  isAmbStepG'   := K.isAmbStepG
  ambFwd        := K.ambBwd
  ambBwd        := K.ambFwd
  amb_left_inv  := K.amb_right_inv
  amb_right_inv := K.amb_left_inv
  patchFwd      := K.patchBwd
  patchBwd      := K.patchFwd
  roundtrip_fwd := K.roundtrip_bwd
  roundtrip_bwd := K.roundtrip_fwd

/-- Forward recursive path translator from `PatchKit G G'` (well-founded on path length `n`). -/
def PatchKit.mapFwdAux {G G' : GoIGraph} (K : PatchKit G G') :
    (n : Nat) → ∀ {a z : OrientedEnd},
      K.isAmb a.ep = true → K.isAmb z.ep = true →
      (p : GoIPath G a z) → IsNonNull (pathWeight p) → pathLen p ≤ n →
      Σ' (q : GoIPath G' a z), BKEq (pathWeight q) (pathWeight p)
  | 0, _, _, _, _, .nil a, _, _ => ⟨.nil a, bkEq_refl _⟩
  | 0, _, _, _, _, .cons _ _, _, hlen => False.elim (by simp [pathLen] at hlen)
  | n + 1, _, _, _, _, .nil a, _, _ => ⟨.nil a, bkEq_refl _⟩
  | n + 1, a, z, ha, hz, .cons s rest, hnn, hlen =>
      if hs : K.isAmbStepG s = true then
        let rAmb := K.ambFwd s ha hs
        let resRest := K.mapFwdAux n rAmb.2.1 hz rest (nonNull_of_cons s rest hnn).2
          (by simp [pathLen] at hlen; omega)
        ⟨.cons rAmb.1 resRest.1, bkEq_cat_congr rAmb.2.2.2 resRest.2⟩
      else
        have hsf : K.isAmbStepG s = false := Bool.eq_false_iff.mpr hs
        let sp := K.patchFwd ha hz s hsf rest hnn
        have hnnTail : IsNonNull (pathWeight sp.tail) :=
          (nonNull_of_append sp.seg sp.tail (sp.eq_app.symm ▸ hnn)).2
        have hLenTail : pathLen sp.tail ≤ n := by
          have h1 : pathLen (sp.seg.append sp.tail) = pathLen (.cons s rest) := congrArg pathLen sp.eq_app
          rw [pathLen_append] at h1
          have h2 := sp.seg_pos
          simp only [pathLen] at h1 hlen
          omega
        let resTail := K.mapFwdAux n sp.ha' hz sp.tail hnnTail hLenTail
        ⟨sp.seg'.append resTail.1,
         bkEq_trans (pathWeight_append sp.seg' resTail.1)
           (bkEq_trans (bkEq_cat_congr sp.w_eq resTail.2)
             (bkEq_trans (bkEq_symm (pathWeight_append sp.seg sp.tail))
               (by rw [sp.eq_app]; exact bkEq_refl _)))⟩

theorem PatchKit.mapFwdAux_cons_true {G G' : GoIGraph} (K : PatchKit G G')
    (n : Nat) {a b z : OrientedEnd}
    (ha : K.isAmb a.ep = true) (hz : K.isAmb z.ep = true)
    (s : GoIStep G a b) (hs : K.isAmbStepG s = true) (rest : GoIPath G b z)
    (hnn : IsNonNull (pathWeight (.cons s rest))) (hlen : pathLen (.cons s rest) ≤ n + 1) :
    (K.mapFwdAux (n + 1) ha hz (.cons s rest) hnn hlen).1 =
      .cons (K.ambFwd s ha hs).1
        (K.mapFwdAux n (K.ambFwd s ha hs).2.1 hz rest (nonNull_of_cons s rest hnn).2
          (by simp [pathLen] at hlen; omega)).1 := by
  simp only [PatchKit.mapFwdAux, dif_pos hs]

theorem PatchKit.mapFwdAux_cons_false {G G' : GoIGraph} (K : PatchKit G G')
    (n : Nat) {a b z : OrientedEnd}
    (ha : K.isAmb a.ep = true) (hz : K.isAmb z.ep = true)
    (s : GoIStep G a b) (hsf : K.isAmbStepG s = false) (rest : GoIPath G b z)
    (hnn : IsNonNull (pathWeight (.cons s rest))) (hlen : pathLen (.cons s rest) ≤ n + 1) :
    let sp := K.patchFwd ha hz s hsf rest hnn
    (K.mapFwdAux (n + 1) ha hz (.cons s rest) hnn hlen).1 =
      sp.seg'.append
        (K.mapFwdAux n sp.ha' hz sp.tail
          (nonNull_of_append sp.seg sp.tail (sp.eq_app.symm ▸ hnn)).2
          (by
            have h1 : pathLen (sp.seg.append sp.tail) = pathLen (.cons s rest) := congrArg pathLen sp.eq_app
            rw [pathLen_append] at h1
            have h2 := sp.seg_pos
            simp only [pathLen] at h1 hlen
            omega)).1 := by
  have hnt : ¬ (K.isAmbStepG s = true) := by rw [hsf]; decide
  simp only [PatchKit.mapFwdAux, dif_neg hnt]

theorem PatchKit.mapFwdAux_irrel {G G' : GoIGraph} (K : PatchKit G G') :
    ∀ (n1 n2 : Nat) {a z : OrientedEnd}
      (ha : K.isAmb a.ep = true) (hz : K.isAmb z.ep = true)
      (p : GoIPath G a z) (hnn1 hnn2 : IsNonNull (pathWeight p))
      (hl1 : pathLen p ≤ n1) (hl2 : pathLen p ≤ n2),
      (K.mapFwdAux n1 ha hz p hnn1 hl1).1 = (K.mapFwdAux n2 ha hz p hnn2 hl2).1
  | 0, 0, _, _, _, _, .nil _, _, _, _, _ => rfl
  | 0, _ + 1, _, _, _, _, .nil _, _, _, _, _ => rfl
  | _ + 1, 0, _, _, _, _, .nil _, _, _, _, _ => rfl
  | _ + 1, _ + 1, _, _, _, _, .nil _, _, _, _, _ => rfl
  | 0, _, _, _, _, _, .cons _ _, _, _, hl1, _ => False.elim (by simp [pathLen] at hl1)
  | _ + 1, 0, _, _, _, _, .cons _ _, _, _, _, hl2 => False.elim (by simp [pathLen] at hl2)
  | n1 + 1, n2 + 1, a, z, ha, hz, .cons s rest, hnn1, hnn2, hl1, hl2 => by
    by_cases hs : K.isAmbStepG s = true
    · rw [K.mapFwdAux_cons_true n1 ha hz s hs rest hnn1 hl1,
          K.mapFwdAux_cons_true n2 ha hz s hs rest hnn2 hl2]
      exact congrArg (GoIPath.cons _) (K.mapFwdAux_irrel n1 n2 _ hz rest _ _ _ _)
    · have hsf : K.isAmbStepG s = false := Bool.eq_false_iff.mpr hs
      rw [K.mapFwdAux_cons_false n1 ha hz s hsf rest hnn1 hl1,
          K.mapFwdAux_cons_false n2 ha hz s hsf rest hnn2 hl2]
      exact congrArg (GoIPath.append _) (K.mapFwdAux_irrel n1 n2 _ hz _ _ _ _ _)

/-- Canonical forward path map `K.mapFwd` (independent of fuel bound). -/
def PatchKit.mapFwd {G G' : GoIGraph} (K : PatchKit G G') {a z : OrientedEnd}
    (ha : K.isAmb a.ep = true) (hz : K.isAmb z.ep = true)
    (p : GoIPath G a z) (hnn : IsNonNull (pathWeight p)) :
    Σ' (q : GoIPath G' a z), BKEq (pathWeight q) (pathWeight p) :=
  K.mapFwdAux (pathLen p) ha hz p hnn (Nat.le_refl _)

theorem PatchKit.mapFwd_irrel_arg {G G' : GoIGraph} (K : PatchKit G G')
    {a z : OrientedEnd} (ha : K.isAmb a.ep = true) (hz : K.isAmb z.ep = true)
    {p1 p2 : GoIPath G a z} (hp : p1 = p2)
    (hnn1 : IsNonNull (pathWeight p1)) (hnn2 : IsNonNull (pathWeight p2)) :
    (K.mapFwd ha hz p1 hnn1).1 = (K.mapFwd ha hz p2 hnn2).1 := by
  subst hp
  exact K.mapFwdAux_irrel _ _ ha hz p1 hnn1 hnn2 _ _

theorem PatchKit.mapBwd_mapFwd {G G' : GoIGraph} (K : PatchKit G G') :
    ∀ (n : Nat) {a z : OrientedEnd}
      (ha : K.isAmb a.ep = true) (hz : K.isAmb z.ep = true)
      (p : GoIPath G a z) (hnn : IsNonNull (pathWeight p)) (_hl : pathLen p ≤ n),
      let r := K.mapFwd ha hz p hnn
      let hnn' : IsNonNull (pathWeight r.1) := (nonNull_congr r.2).mpr hnn
      (K.symm.mapFwd ha hz r.1 hnn').1 = p
  | 0, _, _, _, _, .nil _, _, _ => rfl
  | 0, _, _, _, _, .cons _ _, _, hl => False.elim (by simp [pathLen] at hl)
  | n + 1, _, _, _, _, .nil _, _, _ => rfl
  | n + 1, a, z, ha, hz, .cons s rest, hnn, hl => by
    dsimp only
    have hEqFuel : (K.mapFwd ha hz (.cons s rest) hnn).1 =
                   (K.mapFwdAux (n + 1) ha hz (.cons s rest) hnn hl).1 :=
      K.mapFwdAux_irrel (pathLen (.cons s rest)) (n + 1) ha hz (.cons s rest) hnn hnn (Nat.le_refl _) hl
    by_cases hs : K.isAmbStepG s = true
    · have hFwdEq : (K.mapFwd ha hz (.cons s rest) hnn).1 =
          .cons (K.ambFwd s ha hs).1
            (K.mapFwdAux n (K.ambFwd s ha hs).2.1 hz rest (nonNull_of_cons s rest hnn).2
              (by simp [pathLen] at hl; omega)).1 :=
        hEqFuel.trans (K.mapFwdAux_cons_true n ha hz s hs rest hnn hl)
      let rAmb := K.ambFwd s ha hs
      let hnnRest := (nonNull_of_cons s rest hnn).2
      let qRest := (K.mapFwdAux n rAmb.2.1 hz rest hnnRest (by simp [pathLen] at hl; omega)).1
      have hnnCons : IsNonNull (pathWeight (.cons rAmb.1 qRest)) := by
        rw [← hFwdEq]; exact (nonNull_congr (K.mapFwd ha hz (.cons s rest) hnn).2).mpr hnn
      have hStep1 : (K.symm.mapFwd ha hz (K.mapFwd ha hz (.cons s rest) hnn).1
                      ((nonNull_congr (K.mapFwd ha hz (.cons s rest) hnn).2).mpr hnn)).1 =
                    (K.symm.mapFwd ha hz (.cons rAmb.1 qRest) hnnCons).1 :=
        K.symm.mapFwd_irrel_arg ha hz hFwdEq _ hnnCons
      rw [hStep1]
      have hBackStep : K.symm.isAmbStepG rAmb.1 = true := rAmb.2.2.1
      have hUnfold := K.symm.mapFwdAux_cons_true (pathLen qRest) ha hz rAmb.1 hBackStep qRest hnnCons
        (by simp [pathLen]; omega)
      have hFuel2 : (K.symm.mapFwd ha hz (.cons rAmb.1 qRest) hnnCons).1 =
                    (K.symm.mapFwdAux (pathLen qRest + 1) ha hz (.cons rAmb.1 qRest) hnnCons
                      (by simp [pathLen]; omega)).1 :=
        K.symm.mapFwdAux_irrel _ _ ha hz _ _ _ _ _
      rw [hFuel2, hUnfold]
      have hInvS : (K.symm.ambFwd rAmb.1 ha hBackStep).1 = s := K.amb_left_inv s ha hs
      have hIH := K.mapBwd_mapFwd n rAmb.2.1 hz rest hnnRest (by simp [pathLen] at hl; omega)
      dsimp only at hIH
      have hQRestEq : qRest = (K.mapFwd rAmb.2.1 hz rest hnnRest).1 :=
        K.mapFwdAux_irrel n (pathLen rest) rAmb.2.1 hz rest hnnRest hnnRest _ _
      have hTailBwd :
          (K.symm.mapFwdAux (pathLen qRest) (K.symm.ambFwd rAmb.1 ha hBackStep).2.1 hz qRest
            (nonNull_of_cons rAmb.1 qRest hnnCons).2 (Nat.le_refl _)).1 = rest := by
        have h1 : (K.symm.mapFwdAux (pathLen qRest) (K.symm.ambFwd rAmb.1 ha hBackStep).2.1 hz qRest
                    (nonNull_of_cons rAmb.1 qRest hnnCons).2 (Nat.le_refl _)).1 =
                  (K.symm.mapFwd rAmb.2.1 hz qRest (nonNull_of_cons rAmb.1 qRest hnnCons).2).1 :=
          K.symm.mapFwdAux_irrel _ _ _ hz qRest _ _ _ _
        have h2 := K.symm.mapFwd_irrel_arg rAmb.2.1 hz hQRestEq
          (nonNull_of_cons rAmb.1 qRest hnnCons).2
          ((nonNull_congr (K.mapFwd rAmb.2.1 hz rest hnnRest).2).mpr hnnRest)
        exact h1.trans (h2.trans hIH)
      rw [hTailBwd, hInvS]
    · have hsf : K.isAmbStepG s = false := Bool.eq_false_iff.mpr hs
      let sp := K.patchFwd ha hz s hsf rest hnn
      have hnnTail : IsNonNull (pathWeight sp.tail) :=
        (nonNull_of_append sp.seg sp.tail (sp.eq_app.symm ▸ hnn)).2
      have hLenTail : pathLen sp.tail ≤ n := by
        have h1 : pathLen (sp.seg.append sp.tail) = pathLen (.cons s rest) := congrArg pathLen sp.eq_app
        rw [pathLen_append] at h1
        have h2 := sp.seg_pos
        simp only [pathLen] at h1 hl
        omega
      let qTail := (K.mapFwdAux n sp.ha' hz sp.tail hnnTail hLenTail).1
      have hFwdEq : (K.mapFwd ha hz (.cons s rest) hnn).1 = sp.seg'.append qTail :=
        hEqFuel.trans (K.mapFwdAux_cons_false n ha hz s hsf rest hnn hl)
      rcases sp.seg'_ne with ⟨b', s', rSeg', hSeg'Eq, hs'⟩
      have hAppEq : GoIPath.cons s' (rSeg'.append qTail) = sp.seg'.append qTail := by
        rw [hSeg'Eq]; rfl
      have hnnApp : IsNonNull (pathWeight (sp.seg'.append qTail)) := by
        rw [← hFwdEq]; exact (nonNull_congr (K.mapFwd ha hz (.cons s rest) hnn).2).mpr hnn
      have hStep1 : (K.symm.mapFwd ha hz (K.mapFwd ha hz (.cons s rest) hnn).1
                      ((nonNull_congr (K.mapFwd ha hz (.cons s rest) hnn).2).mpr hnn)).1 =
                    (K.symm.mapFwd ha hz (.cons s' (rSeg'.append qTail)) (hAppEq.symm ▸ hnnApp)).1 :=
        K.symm.mapFwd_irrel_arg ha hz (hFwdEq.trans hAppEq.symm) _ _
      rw [hStep1]
      have hs'Symm : K.symm.isAmbStepG s' = false := hs'
      have hFuel2 : (K.symm.mapFwd ha hz (.cons s' (rSeg'.append qTail)) (hAppEq.symm ▸ hnnApp)).1 =
                    (K.symm.mapFwdAux (pathLen (rSeg'.append qTail) + 1) ha hz
                      (.cons s' (rSeg'.append qTail)) (hAppEq.symm ▸ hnnApp)
                      (by simp [pathLen]; omega)).1 :=
        K.symm.mapFwdAux_irrel _ _ ha hz _ _ _ _ _
      rw [hFuel2, K.symm.mapFwdAux_cons_false (pathLen (rSeg'.append qTail)) ha hz s' hs'Symm
        (rSeg'.append qTail) (hAppEq.symm ▸ hnnApp) (by simp [pathLen]; omega)]
      have hRT := K.roundtrip_fwd ha hz s hsf rest hnn qTail hnnApp b' s' (rSeg'.append qTail) hs' hAppEq
      rcases hRT with ⟨hA, hTailEq, hSegEq⟩
      let spB := K.patchBwd ha hz s' hs' (rSeg'.append qTail) (hAppEq.symm ▸ hnnApp)
      have hIH := K.mapBwd_mapFwd n sp.ha' hz sp.tail hnnTail hLenTail
      dsimp only at hIH
      have hQTailEq : qTail = (K.mapFwd sp.ha' hz sp.tail hnnTail).1 :=
        K.mapFwdAux_irrel n (pathLen sp.tail) sp.ha' hz sp.tail hnnTail hnnTail _ _
      have hGoal : ∀ (a0 : OrientedEnd) (hEqA : a0 = sp.a')
          (ha0 : K.isAmb a0.ep = true) (s0 : GoIPath G a a0) (t0 : GoIPath G' a0 z)
          (hEqS : (hEqA ▸ s0) = sp.seg) (hEqT : (hEqA ▸ t0) = qTail)
          (hnn0 : IsNonNull (pathWeight t0)) (hl0 : pathLen t0 ≤ pathLen (rSeg'.append qTail)),
          s0.append (K.symm.mapFwdAux (pathLen (rSeg'.append qTail)) ha0 hz t0 hnn0 hl0).1 =
            sp.seg.append sp.tail := by
        intro a0 hEqA
        subst hEqA
        intro ha0 s0 t0 hEqS hEqT hnn0 hl0
        subst hEqS; subst hEqT
        have h1 : (K.symm.mapFwdAux (pathLen (rSeg'.append qTail)) ha0 hz qTail hnn0 hl0).1 =
                  (K.symm.mapFwd sp.ha' hz qTail hnn0).1 :=
          K.symm.mapFwdAux_irrel _ _ _ hz qTail _ _ _ _
        have h2 := K.symm.mapFwd_irrel_arg sp.ha' hz hQTailEq hnn0
          ((nonNull_congr (K.mapFwd sp.ha' hz sp.tail hnnTail).2).mpr hnnTail)
        rw [h1.trans (h2.trans hIH)]
      exact (hGoal spB.a' hA spB.ha' spB.seg' spB.tail hSegEq hTailEq _ _).trans sp.eq_app

/-- **Master `PatchKit` Bijection Theorem**:
    Every `PatchKit G G'` induces an exact, constructive weight-preserving bijection
    `PathBijection G G' e1 e2` on ALL maximal non-null external-to-external GoI paths! -/
def PatchKit.toPathBijection {G G' : GoIGraph} (K : PatchKit G G') (e1 e2 : ExtId) :
    PathBijection G G' e1 e2 where
  toFun := fun p =>
    let r := K.mapFwd (K.ext_amb e1) (K.ext_amb e2) p.path p.nonNull
    ⟨r.1, (nonNull_congr r.2).mpr p.nonNull⟩
  invFun := fun q =>
    let r := K.symm.mapFwd (K.symm.ext_amb e1) (K.symm.ext_amb e2) q.path q.nonNull
    ⟨r.1, (nonNull_congr r.2).mpr q.nonNull⟩
  left_inv := fun p => by
    rcases p with ⟨path, hnn⟩
    simp only [MaxNonNullPath.mk.injEq]
    exact K.mapBwd_mapFwd (pathLen path) (K.ext_amb e1) (K.ext_amb e2) path hnn (Nat.le_refl _)
  right_inv := fun q => by
    rcases q with ⟨path, hnn⟩
    simp only [MaxNonNullPath.mk.injEq]
    exact K.symm.mapBwd_mapFwd (pathLen path) (K.symm.ext_amb e1) (K.symm.ext_amb e2) path hnn (Nat.le_refl _)
  weight_eq := fun p =>
    (K.mapFwd (K.ext_amb e1) (K.ext_amb e2) p.path p.nonNull).2

/-! ### 4.2 Ambient-Core Step Helpers & Generic Local-Surgery Pattern Builders -/

/-- Boolean check: endpoint `ep` does not belong to any node ID in `badIds`. -/
def isAmbEp (badIds : List Nat) : Endpoint → Bool
  | .ext _ => true
  | .node id _ => !(badIds.contains id)

theorem isAmbEp_ext (badIds : List Nat) (e : ExtId) : isAmbEp badIds (.ext e) = true := rfl

theorem isAmbEp_node_iff (badIds : List Nat) (nid : Nat) (p : Port) :
    isAmbEp badIds (.node nid p) = true ↔ nid ∉ badIds := by
  simp [isAmbEp]

/-- Decidable check whether a physical wire traversal belongs to `remWires`. -/
def wireInList (ws : List Wire) (u v : Endpoint) (w : FWeight) : Bool :=
  ws.any (fun e => (e == ⟨u, v, w⟩) || (e.src == v && e.dst == u && w == .rev e.w))

theorem wireInList_iff (ws : List Wire) (u v : Endpoint) (w : FWeight) :
    wireInList ws u v w = true ↔
      (⟨u, v, w⟩ ∈ ws) ∨ (∃ w', ⟨v, u, w'⟩ ∈ ws ∧ w = .rev w') := by
  unfold wireInList
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨es, ed, ew⟩, hm, hb⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
    rcases hb with h1 | ⟨⟨rfl, rfl⟩, rfl⟩
    · rw [← h1]; exact Or.inl hm
    · exact Or.inr ⟨ew, hm, rfl⟩
  · rintro (hm | ⟨w', hm, rfl⟩)
    · exact ⟨⟨u, v, w⟩, hm, by simp⟩
    · exact ⟨⟨v, u, w'⟩, hm, by simp⟩

/-- Classify whether a `GoIStep` belongs to the untouched ambient core `(remNodes, remWires)`. -/
def isAmbStep {G : GoIGraph} (remWires : List Wire) (isAmb : Endpoint → Bool)
    {x y : OrientedEnd} : GoIStep G x y → Bool
  | .wire (u := u) (v := v) (w := w) _ => wireInList remWires u v w
  | .cell (nid := nid) _ _ => isAmb (.node nid .prin)

/-- Shared well-formed ambient core between `G = localG ∪ rem` and `G' = localG' ∪ rem`. -/
structure AmbCore (G G' : GoIGraph) where
  remNodes    : List (Nat × GoICell)
  remWires    : List Wire
  badIdsG     : List Nat
  badIdsG'    : List Nat
  locNodesG   : List (Nat × GoICell)
  locNodesG'  : List (Nat × GoICell)
  locWiresG   : List Wire
  locWiresG'  : List Wire
  exts_eq     : G'.exts = G.exts
  wfG         : WellFormed G
  wfG'        : WellFormed G'
  nodesG_eq   : G.nodes  = locNodesG  ++ remNodes
  nodesG'_eq  : G'.nodes = locNodesG' ++ remNodes
  wiresG_eq   : G.wires  = locWiresG  ++ remWires
  wiresG'_eq  : G'.wires = locWiresG' ++ remWires
  locIdsG     : ∀ nid c, (nid, c) ∈ locNodesG  → nid ∈ badIdsG
  locIdsG'    : ∀ nid c, (nid, c) ∈ locNodesG' → nid ∈ badIdsG'
  remIdsDisjG : ∀ nid c, (nid, c) ∈ remNodes   → nid ∉ badIdsG
  remIdsDisjG': ∀ nid c, (nid, c) ∈ remNodes   → nid ∉ badIdsG'
  remWiresAmb : ∀ e ∈ remWires,
                  isAmbEp (badIdsG ++ badIdsG') e.src = true ∧
                  isAmbEp (badIdsG ++ badIdsG') e.dst = true

def AmbCore.isAmb {G G' : GoIGraph} (C : AmbCore G G') : Endpoint → Bool :=
  isAmbEp (C.badIdsG ++ C.badIdsG')

theorem AmbCore.isAmb_ext {G G' : GoIGraph} (C : AmbCore G G') (e : ExtId) :
    C.isAmb (.ext e) = true := rfl

theorem AmbCore.not_mem_badG_of_amb {G G' : GoIGraph} (C : AmbCore G G') {nid : Nat} {p : Port}
    (h : C.isAmb (.node nid p) = true) : nid ∉ C.badIdsG := by
  have hall := (isAmbEp_node_iff _ nid p).mp h
  intro hm; exact hall (List.mem_append_left _ hm)

theorem AmbCore.not_mem_badG'_of_amb {G G' : GoIGraph} (C : AmbCore G G') {nid : Nat} {p : Port}
    (h : C.isAmb (.node nid p) = true) : nid ∉ C.badIdsG' := by
  have hall := (isAmbEp_node_iff _ nid p).mp h
  intro hm; exact hall (List.mem_append_right _ hm)

theorem AmbCore.amb_of_remNode {G G' : GoIGraph} (C : AmbCore G G') {nid : Nat} {c : GoICell}
    (h : (nid, c) ∈ C.remNodes) (p : Port) : C.isAmb (.node nid p) = true := by
  rw [AmbCore.isAmb, isAmbEp_node_iff]
  intro hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact C.remIdsDisjG nid c h h1
  · exact C.remIdsDisjG' nid c h h2

theorem AmbCore.hasNode_rem_of_amb_G {G G' : GoIGraph} (C : AmbCore G G')
    {nid : Nat} {c : GoICell} (hn : HasNode G nid c) (hamb : C.isAmb (.node nid .prin) = true) :
    (nid, c) ∈ C.remNodes := by
  have hm : (nid, c) ∈ C.locNodesG ++ C.remNodes := C.nodesG_eq ▸ hn
  rcases List.mem_append.mp hm with h1 | h2
  · exact False.elim (C.not_mem_badG_of_amb hamb (C.locIdsG nid c h1))
  · exact h2

theorem AmbCore.hasNode_rem_of_amb_G' {G G' : GoIGraph} (C : AmbCore G G')
    {nid : Nat} {c : GoICell} (hn : HasNode G' nid c) (hamb : C.isAmb (.node nid .prin) = true) :
    (nid, c) ∈ C.remNodes := by
  have hm : (nid, c) ∈ C.locNodesG' ++ C.remNodes := C.nodesG'_eq ▸ hn
  rcases List.mem_append.mp hm with h1 | h2
  · exact False.elim (C.not_mem_badG'_of_amb hamb (C.locIdsG' nid c h1))
  · exact h2

theorem AmbCore.hasWire_rem_to_G {G G' : GoIGraph} (C : AmbCore G G') {u v : Endpoint} {w : FWeight}
    (h : (⟨u, v, w⟩ ∈ C.remWires) ∨ (∃ w', ⟨v, u, w'⟩ ∈ C.remWires ∧ w = .rev w')) :
    HasWire G u v w := by
  rcases h with hm | ⟨w', hm, rfl⟩
  · exact Or.inl (C.wiresG_eq.symm ▸ List.mem_append_right _ hm)
  · exact Or.inr ⟨w', C.wiresG_eq.symm ▸ List.mem_append_right _ hm, rfl⟩

theorem AmbCore.hasWire_rem_to_G' {G G' : GoIGraph} (C : AmbCore G G') {u v : Endpoint} {w : FWeight}
    (h : (⟨u, v, w⟩ ∈ C.remWires) ∨ (∃ w', ⟨v, u, w'⟩ ∈ C.remWires ∧ w = .rev w')) :
    HasWire G' u v w := by
  rcases h with hm | ⟨w', hm, rfl⟩
  · exact Or.inl (C.wiresG'_eq.symm ▸ List.mem_append_right _ hm)
  · exact Or.inr ⟨w', C.wiresG'_eq.symm ▸ List.mem_append_right _ hm, rfl⟩

theorem AmbCore.remWire_endpoints_amb {G G' : GoIGraph} (C : AmbCore G G')
    {u v : Endpoint} {w : FWeight}
    (h : (⟨u, v, w⟩ ∈ C.remWires) ∨ (∃ w', ⟨v, u, w'⟩ ∈ C.remWires ∧ w = .rev w')) :
    C.isAmb u = true ∧ C.isAmb v = true := by
  rcases h with hm | ⟨w', hm, _⟩
  · exact C.remWiresAmb _ hm
  · exact ⟨(C.remWiresAmb _ hm).2, (C.remWiresAmb _ hm).1⟩

theorem AmbCore.hasWire_loc_of_not_rem_G {G G' : GoIGraph} (C : AmbCore G G')
    {u v : Endpoint} {w : FWeight} (hw : HasWire G u v w)
    (hnot : wireInList C.remWires u v w = false) :
    (⟨u, v, w⟩ ∈ C.locWiresG) ∨ (∃ w', ⟨v, u, w'⟩ ∈ C.locWiresG ∧ w = .rev w') := by
  have hnf : ¬ ((⟨u, v, w⟩ ∈ C.remWires) ∨ (∃ w', ⟨v, u, w'⟩ ∈ C.remWires ∧ w = .rev w')) := by
    intro h; have := (wireInList_iff C.remWires u v w).mpr h; rw [hnot] at this; cases this
  rcases hw with hm | ⟨w', hm, rfl⟩
  · rw [C.wiresG_eq] at hm
    rcases List.mem_append.mp hm with hL | hR
    · exact Or.inl hL
    · exact False.elim (hnf (Or.inl hR))
  · rw [C.wiresG_eq] at hm
    rcases List.mem_append.mp hm with hL | hR
    · exact Or.inr ⟨w', hL, rfl⟩
    · exact False.elim (hnf (Or.inr ⟨w', hR, rfl⟩))

theorem AmbCore.hasWire_loc_of_not_rem_G' {G G' : GoIGraph} (C : AmbCore G G')
    {u v : Endpoint} {w : FWeight} (hw : HasWire G' u v w)
    (hnot : wireInList C.remWires u v w = false) :
    (⟨u, v, w⟩ ∈ C.locWiresG') ∨ (∃ w', ⟨v, u, w'⟩ ∈ C.locWiresG' ∧ w = .rev w') := by
  have hnf : ¬ ((⟨u, v, w⟩ ∈ C.remWires) ∨ (∃ w', ⟨v, u, w'⟩ ∈ C.remWires ∧ w = .rev w')) := by
    intro h; have := (wireInList_iff C.remWires u v w).mpr h; rw [hnot] at this; cases this
  rcases hw with hm | ⟨w', hm, rfl⟩
  · rw [C.wiresG'_eq] at hm
    rcases List.mem_append.mp hm with hL | hR
    · exact Or.inl hL
    · exact False.elim (hnf (Or.inl hR))
  · rw [C.wiresG'_eq] at hm
    rcases List.mem_append.mp hm with hL | hR
    · exact Or.inr ⟨w', hL, rfl⟩
    · exact False.elim (hnf (Or.inr ⟨w', hR, rfl⟩))

/-- Any `locWiresG` wire is NOT in `remWires` (because `(wireEndpoints G.wires).Nodup`). -/
theorem AmbCore.locWire_not_rem_G {G G' : GoIGraph} (C : AmbCore G G')
    {u v : Endpoint} {w : FWeight}
    (hloc : (⟨u, v, w⟩ ∈ C.locWiresG) ∨ (∃ w', ⟨v, u, w'⟩ ∈ C.locWiresG ∧ w = .rev w')) :
    wireInList C.remWires u v w = false := by
  cases h : wireInList C.remWires u v w with
  | false => rfl
  | true =>
    exfalso
    have hrem := (wireInList_iff C.remWires u v w).mp h
    have hnd : (wireEndpoints C.locWiresG ++ wireEndpoints C.remWires).Nodup := by
      rw [← wireEndpoints_append, ← C.wiresG_eq]; exact C.wfG.2.2
    have hdisj := (List.nodup_append.mp hnd).2.2
    have huL : u ∈ wireEndpoints C.locWiresG := by
      rcases hloc with hm | ⟨w', hm, _⟩
      · exact mem_wireEndpoints_src hm
      · exact mem_wireEndpoints_dst hm
    have huR : u ∈ wireEndpoints C.remWires := by
      rcases hrem with hm | ⟨w', hm, _⟩
      · exact mem_wireEndpoints_src hm
      · exact mem_wireEndpoints_dst hm
    exact hdisj u huL u huR rfl

theorem AmbCore.locWire_not_rem_G' {G G' : GoIGraph} (C : AmbCore G G')
    {u v : Endpoint} {w : FWeight}
    (hloc : (⟨u, v, w⟩ ∈ C.locWiresG') ∨ (∃ w', ⟨v, u, w'⟩ ∈ C.locWiresG' ∧ w = .rev w')) :
    wireInList C.remWires u v w = false := by
  cases h : wireInList C.remWires u v w with
  | false => rfl
  | true =>
    exfalso
    have hrem := (wireInList_iff C.remWires u v w).mp h
    have hnd : (wireEndpoints C.locWiresG' ++ wireEndpoints C.remWires).Nodup := by
      rw [← wireEndpoints_append, ← C.wiresG'_eq]; exact C.wfG'.2.2
    have hdisj := (List.nodup_append.mp hnd).2.2
    have huL : u ∈ wireEndpoints C.locWiresG' := by
      rcases hloc with hm | ⟨w', hm, _⟩
      · exact mem_wireEndpoints_src hm
      · exact mem_wireEndpoints_dst hm
    have huR : u ∈ wireEndpoints C.remWires := by
      rcases hrem with hm | ⟨w', hm, _⟩
      · exact mem_wireEndpoints_src hm
      · exact mem_wireEndpoints_dst hm
    exact hdisj u huL u huR rfl

/-- Generic ambient-step forward/backward translator from `AmbCore G G'`. -/
def AmbCore.ambFwd {G G' : GoIGraph} (C : AmbCore G G') {x y : OrientedEnd}
    (s : GoIStep G x y) (_hx : C.isAmb x.ep = true) (hs : isAmbStep C.remWires C.isAmb s = true) :
    Σ' (s' : GoIStep G' x y),
      C.isAmb y.ep = true ∧ isAmbStep C.remWires C.isAmb s' = true ∧
      BKEq (stepWeight s') (stepWeight s) :=
  match s with
  | .wire (u := u) (v := v) (w := w) _ =>
      have hrem := (wireInList_iff C.remWires u v w).mp hs
      ⟨.wire (C.hasWire_rem_to_G' hrem), (C.remWire_endpoints_amb hrem).2, hs, bkEq_refl _⟩
  | .cell (nid := nid) (pin := pin) (pout := pout) (c := c) hn hc =>
      have hrem : (nid, c) ∈ C.remNodes := C.hasNode_rem_of_amb_G hn hs
      have hn' : HasNode G' nid c := by
        rw [HasNode, C.nodesG'_eq]; exact List.mem_append_right _ hrem
      ⟨.cell hn' hc, C.amb_of_remNode hrem pout, hs, bkEq_refl _⟩

def AmbCore.ambBwd {G G' : GoIGraph} (C : AmbCore G G') {x y : OrientedEnd}
    (s' : GoIStep G' x y) (_hx : C.isAmb x.ep = true) (hs' : isAmbStep C.remWires C.isAmb s' = true) :
    Σ' (s : GoIStep G x y),
      C.isAmb y.ep = true ∧ isAmbStep C.remWires C.isAmb s = true ∧
      BKEq (stepWeight s) (stepWeight s') :=
  match s' with
  | .wire (u := u) (v := v) (w := w) _ =>
      have hrem := (wireInList_iff C.remWires u v w).mp hs'
      ⟨.wire (C.hasWire_rem_to_G hrem), (C.remWire_endpoints_amb hrem).2, hs', bkEq_refl _⟩
  | .cell (nid := nid) (pin := pin) (pout := pout) (c := c) hn hc =>
      have hrem : (nid, c) ∈ C.remNodes := C.hasNode_rem_of_amb_G' hn hs'
      have hnG : HasNode G nid c := by
        rw [HasNode, C.nodesG_eq]; exact List.mem_append_right _ hrem
      ⟨.cell hnG hc, C.amb_of_remNode hrem pout, hs', bkEq_refl _⟩

theorem AmbCore.amb_left_inv {G G' : GoIGraph} (C : AmbCore G G') {x y : OrientedEnd}
    (s : GoIStep G x y) (hx : C.isAmb x.ep = true) (hs : isAmbStep C.remWires C.isAmb s = true) :
    (C.ambBwd (C.ambFwd s hx hs).1 hx (C.ambFwd s hx hs).2.2.1).1 = s := by
  cases s <;> rfl

theorem AmbCore.amb_right_inv {G G' : GoIGraph} (C : AmbCore G G') {x y : OrientedEnd}
    (s' : GoIStep G' x y) (hx : C.isAmb x.ep = true) (hs' : isAmbStep C.remWires C.isAmb s' = true) :
    (C.ambFwd (C.ambBwd s' hx hs').1 hx (C.ambBwd s' hx hs').2.2.1).1 = s' := by
  cases s' <;> rfl

/-- Helper: every patch entry (`isAmb a.ep = true` and `isAmbStep s = false`) MUST be a `wire` step
    coming from `locWiresG`! -/
theorem AmbCore.patchEntry_is_locWire_G {G G' : GoIGraph} (C : AmbCore G G')
    {a b : OrientedEnd} (ha : C.isAmb a.ep = true)
    (s : GoIStep G a b) (hs : isAmbStep C.remWires C.isAmb s = false) :
    ∃ (u v : Endpoint) (w : FWeight),
      a = ⟨u, .intoWire⟩ ∧ b = ⟨v, .intoNode⟩ ∧
      ((⟨u, v, w⟩ ∈ C.locWiresG) ∨ (∃ w', ⟨v, u, w'⟩ ∈ C.locWiresG ∧ w = .rev w')) := by
  cases s with
  | wire hw =>
    exact ⟨_, _, _, rfl, rfl, C.hasWire_loc_of_not_rem_G hw hs⟩
  | cell _ _ =>
    exfalso
    have hambP : C.isAmb (.node _ .prin) = true := ha
    simp only [isAmbStep, hambP] at hs
    cases hs

theorem AmbCore.patchEntry_is_locWire_G' {G G' : GoIGraph} (C : AmbCore G G')
    {a b : OrientedEnd} (ha : C.isAmb a.ep = true)
    (s' : GoIStep G' a b) (hs' : isAmbStep C.remWires C.isAmb s' = false) :
    ∃ (u v : Endpoint) (w : FWeight),
      a = ⟨u, .intoWire⟩ ∧ b = ⟨v, .intoNode⟩ ∧
      ((⟨u, v, w⟩ ∈ C.locWiresG') ∨ (∃ w', ⟨v, u, w'⟩ ∈ C.locWiresG' ∧ w = .rev w')) := by
  cases s' with
  | wire hw =>
    exact ⟨_, _, _, rfl, rfl, C.hasWire_loc_of_not_rem_G' hw hs'⟩
  | cell _ _ =>
    exfalso
    have hambP : C.isAmb (.node _ .prin) = true := ha
    simp only [isAmbStep, hambP] at hs'
    cases hs'

/-- Helper: build a `PatchKit G G'` from an `AmbCore G G'` plus ONLY the local `patchFwd`/`patchBwd`/`roundtrip`! -/
def AmbCore.toPatchKit {G G' : GoIGraph} (C : AmbCore G G')
    (patchFwd : ∀ {a b z}, C.isAmb a.ep = true → C.isAmb z.ep = true →
                  (s : GoIStep G a b) → isAmbStep C.remWires C.isAmb s = false →
                  (rest : GoIPath G b z) → IsNonNull (pathWeight (.cons s rest)) →
                  PatchSplit G G' C.isAmb (fun {_ _} s' => isAmbStep C.remWires C.isAmb s') a z (.cons s rest))
    (patchBwd : ∀ {a b' z}, C.isAmb a.ep = true → C.isAmb z.ep = true →
                  (s' : GoIStep G' a b') → isAmbStep C.remWires C.isAmb s' = false →
                  (rest' : GoIPath G' b' z) → IsNonNull (pathWeight (.cons s' rest')) →
                  PatchSplit G' G C.isAmb (fun {_ _} s => isAmbStep C.remWires C.isAmb s) a z (.cons s' rest'))
    (rtFwd : ∀ {a b z} (ha : C.isAmb a.ep = true) (hz : C.isAmb z.ep = true)
               (s : GoIStep G a b) (hs : isAmbStep C.remWires C.isAmb s = false)
               (rest : GoIPath G b z) (hnn : IsNonNull (pathWeight (.cons s rest))),
               let sp := patchFwd ha hz s hs rest hnn
               ∀ (tail' : GoIPath G' sp.a' z)
                 (hnn' : IsNonNull (pathWeight (sp.seg'.append tail')))
                 (b' : OrientedEnd) (s' : GoIStep G' a b') (r' : GoIPath G' b' z)
                 (hs' : isAmbStep C.remWires C.isAmb s' = false)
                 (heq : GoIPath.cons s' r' = sp.seg'.append tail'),
                 let spB := patchBwd ha hz s' hs' r' (heq.symm ▸ hnn')
                 ∃ (hA : spB.a' = sp.a'), (hA ▸ spB.tail) = tail' ∧ (hA ▸ spB.seg') = sp.seg)
    (rtBwd : ∀ {a b' z} (ha : C.isAmb a.ep = true) (hz : C.isAmb z.ep = true)
               (s' : GoIStep G' a b') (hs' : isAmbStep C.remWires C.isAmb s' = false)
               (rest' : GoIPath G' b' z) (hnn' : IsNonNull (pathWeight (.cons s' rest'))),
               let sp := patchBwd ha hz s' hs' rest' hnn'
               ∀ (tail : GoIPath G sp.a' z)
                 (hnn : IsNonNull (pathWeight (sp.seg'.append tail)))
                 (b : OrientedEnd) (s : GoIStep G a b) (r : GoIPath G b z)
                 (hs : isAmbStep C.remWires C.isAmb s = false)
                 (heq : GoIPath.cons s r = sp.seg'.append tail),
                 let spF := patchFwd ha hz s hs r (heq.symm ▸ hnn)
                 ∃ (hA : spF.a' = sp.a'), (hA ▸ spF.tail) = tail ∧ (hA ▸ spF.seg') = sp.seg) :
    PatchKit G G' where
  exts_eq       := C.exts_eq
  isAmb         := C.isAmb
  ext_amb       := C.isAmb_ext
  isAmbStepG    := fun s => isAmbStep C.remWires C.isAmb s
  isAmbStepG'   := fun s' => isAmbStep C.remWires C.isAmb s'
  ambFwd        := C.ambFwd
  ambBwd        := C.ambBwd
  amb_left_inv  := C.amb_left_inv
  amb_right_inv := C.amb_right_inv
  patchFwd      := patchFwd
  patchBwd      := patchBwd
  roundtrip_fwd := rtFwd
  roundtrip_bwd := rtBwd

/-- Helper: a non-null step sequence inside a well-formed graph is uniquely determined by
    deterministic cell/wire stepping! -/
theorem step_cell_unique {G : GoIGraph} (hwf : WellFormed G) {nid : Nat} {pin pout : Port}
    {c1 c2 : GoICell} {cw1 cw2 : BKWeight}
    (hn1 : HasNode G nid c1) (hc1 : cellStepWeight c1 pin pout = some cw1)
    (hn2 : HasNode G nid c2) (hc2 : cellStepWeight c2 pin pout = some cw2) :
    GoIStep.cell hn1 hc1 = GoIStep.cell hn2 hc2 := by
  have hcEq : c1 = c2 := hasNode_unique hwf hn1 hn2
  subst hcEq
  have hcwEq : cw1 = cw2 := by rw [hc1] at hc2; injection hc2
  subst hcwEq
  rfl

theorem step_wire_unique {G : GoIGraph} (hwf : WellFormed G) {u v : Endpoint} {w1 w2 : FWeight}
    (h1 : HasWire G u v w1) (h2 : HasWire G u v w2) :
    GoIStep.wire h1 = GoIStep.wire h2 := by
  have hwEq : w1 = w2 := (hasWire_unique hwf h1 h2).2
  subst hwEq
  rfl

/-- Helper: if a wire step in `G` starts at `u` and we know `HasWire G u v0 w0`, then the step
    MUST land at `⟨v0, .intoNode⟩` with weight `w0`! -/
theorem force_wire_step {G : GoIGraph} (hwf : WellFormed G)
    {u : Endpoint} {b z : OrientedEnd} {v0 : Endpoint} {w0 : FWeight}
    (s : GoIStep G ⟨u, .intoWire⟩ b) (rest : GoIPath G b z)
    (hw0 : HasWire G u v0 w0) :
    ∃ (r : GoIPath G ⟨v0, .intoNode⟩ z),
      GoIPath.cons s rest = GoIPath.cons (GoIStep.wire hw0) r := by
  cases s with
  | wire hw =>
    have ⟨hv, hwEq⟩ := hasWire_unique hwf hw hw0
    subst hv; subst hwEq
    exact ⟨rest, rfl⟩

/-- Helper: a path starting at `⟨.node nid pin, .intoNode⟩` ending at an ambient `z`
    (`nid` not ambient!) CANNOT be `nil`, and MUST take a `cell` step on `(nid, c)`! -/
theorem force_cell_step {G : GoIGraph} (hwf : WellFormed G) {isAmb : Endpoint → Bool}
    {nid : Nat} {pin : Port} {z : OrientedEnd} {c : GoICell}
    (hn0 : HasNode G nid c) (hNotAmb : isAmb (.node nid pin) = false)
    (hz : isAmb z.ep = true) (p : GoIPath G ⟨.node nid pin, .intoNode⟩ z) :
    ∃ (pout : Port) (cw : BKWeight) (hc : cellStepWeight c pin pout = some cw)
      (r : GoIPath G ⟨.node nid pout, .intoWire⟩ z),
      p = GoIPath.cons (GoIStep.cell hn0 hc) r := by
  cases p with
  | nil =>
    exfalso; simp only [hNotAmb] at hz; cases hz
  | cons s rest =>
    cases s with
    | cell hn hc =>
      have hcEq : _ = c := hasNode_unique hwf hn hn0
      subst hcEq
      exact ⟨_, _, hc, rest, rfl⟩

/-- Helper: non-null path starting with a zero-weight prefix is impossible. -/
theorem not_nonNull_of_prefix_zero {G : GoIGraph} {a b c : OrientedEnd}
    (p : GoIPath G a b) (q : GoIPath G b c) (hz : BKEq (pathWeight p) .zero) :
    ¬ IsNonNull (pathWeight (p.append q)) := by
  intro hnn
  have ⟨hp, _⟩ := nonNull_of_append p q hnn
  exact not_nonNull_zero ((nonNull_congr hz).mp hp)

theorem goIPath_cons_tail_eq {G : GoIGraph} {a b z : OrientedEnd}
    {s : GoIStep G a b} {r1 r2 : GoIPath G b z}
    (h : GoIPath.cons s r1 = GoIPath.cons s r2) : r1 = r2 := by
  cases h; rfl

/-- Exact left cancellation for `GoIPath.append` (works for segments of any length 1, 3, 5, 9!). -/
theorem goIPath_append_left_cancel {G : GoIGraph} {a b z : OrientedEnd}
    (p : GoIPath G a b) {q1 q2 : GoIPath G b z}
    (h : p.append q1 = p.append q2) : q1 = q2 := by
  induction p with
  | nil _ => exact h
  | cons _ _ ih =>
    simp only [GoIPath.append] at h
    exact ih (goIPath_cons_tail_eq h)

/-- Constructive deterministic wire peeling (zero `Classical.choice`!). -/
def peelWire {G : GoIGraph} (hwf : WellFormed G)
    {u : Endpoint} {b z : OrientedEnd} {v0 : Endpoint} {w0 : FWeight}
    (s : GoIStep G ⟨u, .intoWire⟩ b) (rest : GoIPath G b z)
    (hw0 : HasWire G u v0 w0) :
    Σ' (r : GoIPath G ⟨v0, .intoNode⟩ z),
      GoIPath.cons s rest = GoIPath.cons (GoIStep.wire hw0) r := by
  cases s with
  | wire hw =>
    rcases hasWire_unique hwf hw hw0 with ⟨rfl, rfl⟩
    exact ⟨rest, rfl⟩

/-- Constructive deterministic wire peeling from a non-ambient path starting at `⟨u, .intoWire⟩`. -/
def peelWirePath {G : GoIGraph} (hwf : WellFormed G) {isAmb : Endpoint → Bool}
    {u : Endpoint} {z : OrientedEnd} {v0 : Endpoint} {w0 : FWeight}
    (hNotAmb : isAmb u = false) (hz : isAmb z.ep = true)
    (p : GoIPath G ⟨u, .intoWire⟩ z) (hw0 : HasWire G u v0 w0) :
    Σ' (r : GoIPath G ⟨v0, .intoNode⟩ z),
      p = GoIPath.cons (GoIStep.wire hw0) r := by
  cases p with
  | nil => exact False.elim (by simp only [hNotAmb] at hz; cases hz)
  | cons s rest => exact peelWire hwf s rest hw0

/-- Constructive deterministic cell peeling when the exit port `pout` is unique (e.g. `aux → prin` or unary cells). -/
def peelCellExact {G : GoIGraph} (hwf : WellFormed G) {isAmb : Endpoint → Bool}
    {nid : Nat} {pin pout : Port} {z : OrientedEnd} {c : GoICell} {cw0 : BKWeight}
    (hn0 : HasNode G nid c) (hc0 : cellStepWeight c pin pout = some cw0)
    (hUniq : ∀ p' cw', cellStepWeight c pin p' = some cw' → p' = pout)
    (hNotAmb : isAmb (.node nid pin) = false) (hz : isAmb z.ep = true)
    (p : GoIPath G ⟨.node nid pin, .intoNode⟩ z) :
    Σ' (r : GoIPath G ⟨.node nid pout, .intoWire⟩ z),
      p = GoIPath.cons (GoIStep.cell hn0 hc0) r := by
  cases p with
  | nil => exact False.elim (by simp only [hNotAmb] at hz; cases hz)
  | cons s rest =>
    cases s with
    | @cell _ _ pout' c' cw' hn hc =>
      have hcEq : c' = c := hasNode_unique hwf hn hn0
      subst hcEq
      have hpEq : pout' = pout := hUniq pout' cw' hc
      subst hpEq
      have hcwEq : cw' = cw0 := by rw [hc0] at hc; injection hc with hval; exact hval.symm
      subst hcwEq
      exact ⟨rest, rfl⟩

/-- Constructive 2-way cell peeling when entering `prin` of a binary cell (`aux0` or `aux1`). -/
def peelCellBin {G : GoIGraph} (hwf : WellFormed G) {isAmb : Endpoint → Bool}
    {nid : Nat} {z : OrientedEnd} {c : GoICell} {cw0 cw1 : BKWeight}
    (hn0 : HasNode G nid c)
    (hc0 : cellStepWeight c .prin .aux0 = some cw0)
    (hc1 : cellStepWeight c .prin .aux1 = some cw1)
    (hNotAmb : isAmb (.node nid .prin) = false) (hz : isAmb z.ep = true)
    (p : GoIPath G ⟨.node nid .prin, .intoNode⟩ z) :
    PSum
      (Σ' (r : GoIPath G ⟨.node nid .aux0, .intoWire⟩ z), p = GoIPath.cons (GoIStep.cell hn0 hc0) r)
      (Σ' (r : GoIPath G ⟨.node nid .aux1, .intoWire⟩ z), p = GoIPath.cons (GoIStep.cell hn0 hc1) r) := by
  cases p with
  | nil => exact False.elim (by simp only [hNotAmb] at hz; cases hz)
  | cons s rest =>
    cases s with
    | @cell _ _ pout' c' cw' hn hc =>
      have hcEq : c' = c := hasNode_unique hwf hn hn0
      subst hcEq
      cases pout' with
      | prin => exact False.elim (cellStepWeight_ne hc rfl)
      | aux0 =>
        have hcwEq : cw' = cw0 := by rw [hc0] at hc; injection hc with hval; exact hval.symm
        subst hcwEq
        exact PSum.inl ⟨rest, rfl⟩
      | aux1 =>
        have hcwEq : cw' = cw1 := by rw [hc1] at hc; injection hc with hval; exact hval.symm
        subst hcwEq
        exact PSum.inr ⟨rest, rfl⟩

/-- Constructive dead-end refutation at an eraser cell (`eraPos` / `eraNeg`). -/
theorem era_dead_end {G : GoIGraph} (hwf : WellFormed G) {isAmb : Endpoint → Bool}
    {nid : Nat} {pin : Port} {z : OrientedEnd} {c : GoICell}
    (hn0 : HasNode G nid c) (hEra : c = .eraPos ∨ c = .eraNeg)
    (hNotAmb : isAmb (.node nid pin) = false) (hz : isAmb z.ep = true)
    (p : GoIPath G ⟨.node nid pin, .intoNode⟩ z) : False := by
  cases p with
  | nil => simp only [hNotAmb] at hz; cases hz
  | cons s _ =>
    cases s with
    | cell hn hc =>
      have hcEq : _ = c := hasNode_unique hwf hn hn0
      subst hcEq
      rcases hEra with rfl | rfl <;> cases pin <;> rename_i pout _ <;> cases pout <;> simp [cellStepWeight] at hc

/-- Every `aux → prin` cell transition has unique exit port `.prin`! -/
theorem cellStepWeight_aux_uniq (c : GoICell) (pin : Port) (haux : pin = .aux0 ∨ pin = .aux1) :
    ∀ p' cw', cellStepWeight c pin p' = some cw' → p' = .prin := by
  intro p' cw' hc
  rcases haux with rfl | rfl <;> cases c <;> cases p' <;> simp [cellStepWeight] at hc <;> rfl

/-- Unary transparent cells (`frc`, `nfrcPos`, `nfrcNeg`) entering at `prin` uniquely exit at `aux0`. -/
theorem cellStepWeight_unary_prin_uniq (c : GoICell)
    (hu : c = .frc ∨ c = .nfrcPos ∨ c = .nfrcNeg) :
    ∀ p' cw', cellStepWeight c .prin p' = some cw' → p' = .aux0 := by
  intro p' cw' hc
  rcases hu with rfl | rfl | rfl <;> cases p' <;> simp [cellStepWeight] at hc <;> rfl

/-- Helper: any 1-step `seg'` round-trip when `patchBwd` maps a single wire `s0'` back to `seg`. -/
theorem cons_nil_append_eq {G : GoIGraph} {a a' z : OrientedEnd}
    (s0 : GoIStep G a a') (t : GoIPath G a' z) :
    (GoIPath.cons s0 (.nil a')).append t = GoIPath.cons s0 t := rfl

/-- Helper: reverse weight equality for 5-step binary-cut traversals from forward equality. -/
theorem bkEq_rev_bridge_of_fwd {cwA cwB : BKWeight} {w wB : FWeight}
    (hFwd : BKEq (.cat cwA (.cat (.bk w) cwB)) (.bk wB))
    {cwA' cwB' : BKWeight}
    (hRevA : BKEq cwA' (.rev cwA)) (hRevB : BKEq cwB' (.rev cwB)) :
    BKEq (.cat cwB' (.cat (.bk (.rev w)) cwA')) (.bk (.rev wB)) := by
  have h1 : BKEq (.cat cwB' (.cat (.bk (.rev w)) cwA'))
                 (.cat (.rev cwB) (.cat (.rev (.bk w)) (.rev cwA))) :=
    bkEq_cat_congr hRevB (bkEq_cat_congr (bkEq_symm (bkEq_bk_rev w)) hRevA)
  have h2 : BKEq (.cat (.rev cwB) (.cat (.rev (.bk w)) (.rev cwA)))
                 (.rev (.cat cwA (.cat (.bk w) cwB))) := by
    have ha := bkEq_symm (bkEq_cat_assoc (.rev cwB) (.rev (.bk w)) (.rev cwA))
    have hb := bkEq_cat_congr (bkEq_symm (bkEq_rev_cat (.bk w) cwB)) (bkEq_refl (.rev cwA))
    have hc := bkEq_symm (bkEq_rev_cat cwA (.cat (.bk w) cwB))
    exact bkEq_trans ha (bkEq_trans hb hc)
  exact bkEq_trans h1 (bkEq_trans h2 (bkEq_trans (bkEq_rev_congr hFwd) (bkEq_bk_rev wB)))

theorem bkEq_rev_zero_of_fwd {cwA cwB : BKWeight} {w : FWeight}
    (hFwd : BKEq (.cat cwA (.cat (.bk w) cwB)) .zero)
    {cwA' cwB' : BKWeight}
    (hRevA : BKEq cwA' (.rev cwA)) (hRevB : BKEq cwB' (.rev cwB)) :
    BKEq (.cat cwB' (.cat (.bk (.rev w)) cwA')) .zero := by
  have h1 : BKEq (.cat cwB' (.cat (.bk (.rev w)) cwA'))
                 (.cat (.rev cwB) (.cat (.rev (.bk w)) (.rev cwA))) :=
    bkEq_cat_congr hRevB (bkEq_cat_congr (bkEq_symm (bkEq_bk_rev w)) hRevA)
  have h2 : BKEq (.cat (.rev cwB) (.cat (.rev (.bk w)) (.rev cwA)))
                 (.rev (.cat cwA (.cat (.bk w) cwB))) := by
    have ha := bkEq_symm (bkEq_cat_assoc (.rev cwB) (.rev (.bk w)) (.rev cwA))
    have hb := bkEq_cat_congr (bkEq_symm (bkEq_rev_cat (.bk w) cwB)) (bkEq_refl (.rev cwA))
    have hc := bkEq_symm (bkEq_rev_cat cwA (.cat (.bk w) cwB))
    exact bkEq_trans ha (bkEq_trans hb hc)
  have hrev0 : BKEq (.rev .zero) .zero := fun _ _ => Iff.rfl
  exact bkEq_trans h1 (bkEq_trans h2 (bkEq_trans (bkEq_rev_congr hFwd) hrev0))

/-- Helper: 5-wire-and-cell path weight identity for spliced edges `w1 · wMid · w2`. -/
theorem bkEq_splice5 {w1 wMid w2 : FWeight} {cwA cwB : BKWeight} {w : FWeight}
    (hMid : BKEq (.cat cwA (.cat (.bk w) cwB)) (.bk wMid)) :
    BKEq (.cat (.bk w1) (.cat cwA (.cat (.bk w) (.cat cwB (.cat (.bk w2) .id)))))
         (.cat (.bk (.cat w1 (.cat wMid w2))) .id) := by
  have hA : BKEq (.cat cwA (.cat (.bk w) (.cat cwB (.cat (.bk w2) .id))))
                 (.cat (.cat cwA (.cat (.bk w) cwB)) (.bk w2)) := by
    have h1 := bkEq_cat_congr (bkEq_refl cwB) (bkEq_id_right (.bk w2))
    have h2 := bkEq_cat_congr (bkEq_refl (.bk w)) h1
    have h3 := bkEq_cat_congr (bkEq_refl cwA)
      (bkEq_trans h2 (bkEq_symm (bkEq_cat_assoc (.bk w) cwB (.bk w2))))
    exact bkEq_trans h3 (bkEq_symm (bkEq_cat_assoc cwA (.cat (.bk w) cwB) (.bk w2)))
  have hB : BKEq (.cat (.cat cwA (.cat (.bk w) cwB)) (.bk w2)) (.bk (.cat wMid w2)) :=
    bkEq_trans (bkEq_cat_congr hMid (bkEq_refl (.bk w2))) (bkEq_bk_cat wMid w2)
  have hC : BKEq (.cat (.bk w1) (.cat cwA (.cat (.bk w) (.cat cwB (.cat (.bk w2) .id)))))
                 (.bk (.cat w1 (.cat wMid w2))) :=
    bkEq_trans (bkEq_cat_congr (bkEq_refl (.bk w1)) (bkEq_trans hA hB)) (bkEq_bk_cat w1 (.cat wMid w2))
  exact bkEq_trans hC (bkEq_symm (bkEq_id_right _))

theorem bkEq_splice5_zero {w1 : FWeight} {cwA cwB : BKWeight} {w : FWeight}
    (hMid : BKEq (.cat cwA (.cat (.bk w) cwB)) .zero) :
    BKEq (.cat (.bk w1) (.cat cwA (.cat (.bk w) (.cat cwB .id)))) .zero := by
  have h1 := bkEq_cat_congr (bkEq_refl (.bk w)) (bkEq_id_right cwB)
  have h2 := bkEq_cat_congr (bkEq_refl cwA) h1
  have h3 := bkEq_trans h2 hMid
  exact bkEq_trans (bkEq_cat_congr (bkEq_refl (.bk w1)) h3) (bkEq_zero_right _)

/-! #### Pattern 1: Eraser Rules (`EraSpec`: `eraPos >< b` and `a >< eraNeg`, 0/1/2 aux ports) -/

/-- Exact specification of ANY S8S10 eraser rewrite (`eraPos >< b` or `a >< eraNeg` for 0-, 1-, or 2-aux partner).
    Every boundary endpoint entering the partner hits the eraser and dead-ends (before AND after),
    so `Ex(G') = Ex(G)` via the identity bijection on all external-to-external paths! -/
structure EraSpec (G G' : GoIGraph) where
  core     : AmbCore G G'
  idEra    : Nat
  cEra     : GoICell
  hEraKind : cEra = .eraPos ∨ cEra = .eraNeg
  idOther  : Nat
  cOther   : GoICell
  wCut     : FWeight
  hEraIn   : (idEra, cEra) ∈ core.locNodesG
  hOtherIn : (idOther, cOther) ∈ core.locNodesG
  hCutIn   : ⟨.node idEra .prin, .node idOther .prin, wCut⟩ ∈ core.locWiresG ∨
             ⟨.node idOther .prin, .node idEra .prin, wCut⟩ ∈ core.locWiresG
  hLocW_G  : ∀ e ∈ core.locWiresG,
               (e.src = .node idEra .prin ∧ e.dst = .node idOther .prin) ∨
               (e.src = .node idOther .prin ∧ e.dst = .node idEra .prin) ∨
               (core.isAmb e.src = true ∧ (e.dst = .node idOther .aux0 ∨ e.dst = .node idOther .aux1)) ∨
               ((e.src = .node idOther .aux0 ∨ e.src = .node idOther .aux1) ∧ core.isAmb e.dst = true)
  hLocW_G' : ∀ e ∈ core.locWiresG',
               (core.isAmb e.src = true ∧ ∃ eid ce, e.dst = .node eid .prin ∧ (eid, ce) ∈ core.locNodesG' ∧ (ce = .eraPos ∨ ce = .eraNeg)) ∨
               ((∃ eid ce, e.src = .node eid .prin ∧ (eid, ce) ∈ core.locNodesG' ∧ (ce = .eraPos ∨ ce = .eraNeg)) ∧ core.isAmb e.dst = true)

theorem EraSpec.no_patch_entry_G {G G' : GoIGraph} (E : EraSpec G G')
    {a b z : OrientedEnd} (ha : E.core.isAmb a.ep = true) (hz : E.core.isAmb z.ep = true)
    (s : GoIStep G a b) (hs : isAmbStep E.core.remWires E.core.isAmb s = false)
    (rest : GoIPath G b z) : False := by
  rcases E.core.patchEntry_is_locWire_G ha s hs with ⟨u, v, w, rfl, rfl, hloc⟩
  dsimp only at ha
  have hOtherNotAmb : ∀ p, E.core.isAmb (.node E.idOther p) = false := by
    intro p
    cases h : E.core.isAmb (.node E.idOther p) with
    | false => rfl
    | true => exact False.elim (E.core.not_mem_badG_of_amb h (E.core.locIdsG _ _ E.hOtherIn))
  have hEraNotAmb : ∀ p, E.core.isAmb (.node E.idEra p) = false := by
    intro p
    cases h : E.core.isAmb (.node E.idEra p) with
    | false => rfl
    | true => exact False.elim (E.core.not_mem_badG_of_amb h (E.core.locIdsG _ _ E.hEraIn))
  have hvAux : v = .node E.idOther .aux0 ∨ v = .node E.idOther .aux1 := by
    rcases hloc with hm | ⟨w', hm, _⟩
    · rcases E.hLocW_G _ hm with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · dsimp only at h1; rw [h1, hEraNotAmb] at ha; cases ha
      · dsimp only at h1; rw [h1, hOtherNotAmb] at ha; cases ha
      · exact h2
      · rcases h1 with h1 | h1 <;> (dsimp only at h1; rw [h1, hOtherNotAmb] at ha; cases ha)
    · rcases E.hLocW_G _ hm with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · dsimp only at h2; rw [h2, hOtherNotAmb] at ha; cases ha
      · dsimp only at h2; rw [h2, hEraNotAmb] at ha; cases ha
      · rcases h2 with h2 | h2 <;> (dsimp only at h2; rw [h2, hOtherNotAmb] at ha; cases ha)
      · exact h1
  have hnOther : HasNode G E.idOther E.cOther := by
    rw [HasNode, E.core.nodesG_eq]; exact List.mem_append_left _ E.hOtherIn
  have hnEra : HasNode G E.idEra E.cEra := by
    rw [HasNode, E.core.nodesG_eq]; exact List.mem_append_left _ E.hEraIn
  have hCutWire : ∃ wc, HasWire G (.node E.idOther .prin) (.node E.idEra .prin) wc := by
    rcases E.hCutIn with h1 | h2
    · exact ⟨.rev E.wCut, HasWire.of_mem_rev (E.core.wiresG_eq.symm ▸ List.mem_append_left _ h1)⟩
    · exact ⟨E.wCut, HasWire.of_mem (E.core.wiresG_eq.symm ▸ List.mem_append_left _ h2)⟩
  rcases hCutWire with ⟨wc, hwc⟩
  have hCross : ∀ (pin : Port), (pin = .aux0 ∨ pin = .aux1) →
      (p : GoIPath G ⟨.node E.idOther pin, .intoNode⟩ z) → False := by
    intro pin hpin p
    cases p with
    | nil => have hna := hOtherNotAmb pin; simp only [hna] at hz; cases hz
    | cons s1 rest1 =>
      cases s1 with
      | cell hn1 hc1 =>
        have hcEq : _ = E.cOther := hasNode_unique E.core.wfG hn1 hnOther
        subst hcEq
        have hPout : _ = Port.prin := cellStepWeight_aux_uniq E.cOther pin hpin _ _ hc1
        subst hPout
        let r2 := peelWirePath E.core.wfG (hOtherNotAmb .prin) hz rest1 hwc
        exact era_dead_end E.core.wfG hnEra E.hEraKind (hEraNotAmb .prin) hz r2.1
  rcases hvAux with rfl | rfl
  · exact hCross .aux0 (Or.inl rfl) rest
  · exact hCross .aux1 (Or.inr rfl) rest

theorem EraSpec.no_patch_entry_G' {G G' : GoIGraph} (E : EraSpec G G')
    {a b' z : OrientedEnd} (ha : E.core.isAmb a.ep = true) (hz : E.core.isAmb z.ep = true)
    (s' : GoIStep G' a b') (hs' : isAmbStep E.core.remWires E.core.isAmb s' = false)
    (rest' : GoIPath G' b' z) : False := by
  rcases E.core.patchEntry_is_locWire_G' ha s' hs' with ⟨u, v, w, rfl, rfl, hloc⟩
  dsimp only at ha
  have hNotAmbLoc : ∀ eid ce, (eid, ce) ∈ E.core.locNodesG' → E.core.isAmb (.node eid .prin) = false := by
    intro eid ce hm
    cases h : E.core.isAmb (.node eid .prin) with
    | false => rfl
    | true => exact False.elim (E.core.not_mem_badG'_of_amb h (E.core.locIdsG' _ _ hm))
  have hvEra : ∃ eid ce, v = .node eid .prin ∧ (eid, ce) ∈ E.core.locNodesG' ∧ (ce = .eraPos ∨ ce = .eraNeg) := by
    rcases hloc with hm | ⟨w', hm, _⟩
    · rcases E.hLocW_G' _ hm with ⟨_, h2⟩ | ⟨⟨eid, ce, h1, hmn, _⟩, _⟩
      · exact h2
      · dsimp only at h1; rw [h1, hNotAmbLoc eid ce hmn] at ha; cases ha
    · rcases E.hLocW_G' _ hm with ⟨_, ⟨eid, ce, h2, hmn, _⟩⟩ | ⟨h1, _⟩
      · dsimp only at h2; rw [h2, hNotAmbLoc eid ce hmn] at ha; cases ha
      · exact h1
  rcases hvEra with ⟨eid, ce, rfl, hmn, hck⟩
  have hn : HasNode G' eid ce := by
    rw [HasNode, E.core.nodesG'_eq]; exact List.mem_append_left _ hmn
  exact era_dead_end E.core.wfG' hn hck (hNotAmbLoc eid ce hmn) hz rest'

/-- **Theorem (`EraSpec.toPatchKit`)**: Every S8S10 eraser rule preserves `Ex(G)` identically! -/
def EraSpec.toPatchKit {G G' : GoIGraph} (E : EraSpec G G') : PatchKit G G' :=
  E.core.toPatchKit
    (fun ha hz s hs rest _ => False.elim (E.no_patch_entry_G ha hz s hs rest))
    (fun ha hz s' hs' rest' _ => False.elim (E.no_patch_entry_G' ha hz s' hs' rest'))
    (fun ha hz s hs rest _ => False.elim (E.no_patch_entry_G ha hz s hs rest))
    (fun ha hz s' hs' rest' _ => False.elim (E.no_patch_entry_G' ha hz s' hs' rest'))

/-! #### Pattern 2: Transparent Demand-Control Annihilation (`DemandAnnSpec`: `nfrcPos >< nfrcNeg`) -/

/-- Exact specification of unary demand annihilation `nfrcPos >< nfrcNeg`:
    replaces `extA0 —wA0→ idA.aux0`, `idA.prin —w→ idB.prin`, `idB.aux0 —wB0→ extB0`
    by the single spliced wire `extA0 —(wA0 · w · wB0)→ extB0`. -/
structure DemandAnnSpec (G G' : GoIGraph) where
  core  : AmbCore G G'
  idA   : Nat
  idB   : Nat
  extA0 : Endpoint
  extB0 : Endpoint
  wA0   : FWeight
  w     : FWeight
  wB0   : FWeight
  hAmbA : core.isAmb extA0 = true
  hAmbB : core.isAmb extB0 = true
  hLocN_G  : core.locNodesG = [(idA, .nfrcPos), (idB, .nfrcNeg)]
  hLocN_G' : core.locNodesG' = []
  hLocW_G  : core.locWiresG =
    [⟨extA0, .node idA .aux0, wA0⟩, ⟨.node idA .prin, .node idB .prin, w⟩, ⟨.node idB .aux0, extB0, wB0⟩]
  hLocW_G' : core.locWiresG' = [⟨extA0, extB0, .cat wA0 (.cat w wB0)⟩]

def DemandAnnSpec.toPatchKit {G G' : GoIGraph} (D : DemandAnnSpec G G') : PatchKit G G' := by
  have hnA : HasNode G D.idA .nfrcPos := by
    rw [HasNode, D.core.nodesG_eq, D.hLocN_G]; exact List.Mem.head _
  have hnB : HasNode G D.idB .nfrcNeg := by
    rw [HasNode, D.core.nodesG_eq, D.hLocN_G]; exact List.Mem.tail _ (List.Mem.head _)
  have hNotAmbA : ∀ p, D.core.isAmb (.node D.idA p) = false := fun p => by
    cases h : D.core.isAmb (.node D.idA p) with
    | false => rfl
    | true => exact False.elim (D.core.not_mem_badG_of_amb h
        (D.core.locIdsG _ _ (D.hLocN_G.symm ▸ List.Mem.head _)))
  have hNotAmbB : ∀ p, D.core.isAmb (.node D.idB p) = false := fun p => by
    cases h : D.core.isAmb (.node D.idB p) with
    | false => rfl
    | true => exact False.elim (D.core.not_mem_badG_of_amb h
        (D.core.locIdsG _ _ (D.hLocN_G.symm ▸ List.Mem.tail _ (List.Mem.head _))))
  have hNeAB : D.extA0 ≠ D.extB0 := by
    have hnd := D.core.wfG'.2.2
    rw [D.core.wiresG'_eq, D.hLocW_G'] at hnd
    simp only [List.cons_append, List.nil_append, wireEndpoints, List.nodup_cons, List.mem_cons] at hnd
    intro heq; exact hnd.1 (Or.inl heq)
  have hwA0_G : HasWire G D.extA0 (.node D.idA .aux0) D.wA0 :=
    HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.head _)
  have hwA0_G_rev : HasWire G (.node D.idA .aux0) D.extA0 (.rev D.wA0) :=
    HasWire.of_mem_rev (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.head _)
  have hwCut_G : HasWire G (.node D.idA .prin) (.node D.idB .prin) D.w :=
    HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.head _))
  have hwCut_G_rev : HasWire G (.node D.idB .prin) (.node D.idA .prin) (.rev D.w) :=
    HasWire.of_mem_rev (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.head _))
  have hwB0_G : HasWire G (.node D.idB .aux0) D.extB0 D.wB0 :=
    HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwB0_G_rev : HasWire G D.extB0 (.node D.idB .aux0) (.rev D.wB0) :=
    HasWire.of_mem_rev (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwNew_G' : HasWire G' D.extA0 D.extB0 (.cat D.wA0 (.cat D.w D.wB0)) :=
    HasWire.of_mem (by rw [D.core.wiresG'_eq, D.hLocW_G']; exact List.Mem.head _)
  have hwNew_G'_rev : HasWire G' D.extB0 D.extA0 (.rev (.cat D.wA0 (.cat D.w D.wB0))) :=
    HasWire.of_mem_rev (by rw [D.core.wiresG'_eq, D.hLocW_G']; exact List.Mem.head _)
  let segAB : GoIPath G ⟨D.extA0, .intoWire⟩ ⟨D.extB0, .intoNode⟩ :=
    .cons (.wire hwA0_G) (.cons (.cell hnA (rfl : cellStepWeight .nfrcPos .aux0 .prin = some .id))
      (.cons (.wire hwCut_G) (.cons (.cell hnB (rfl : cellStepWeight .nfrcNeg .prin .aux0 = some .id))
        (.cons (.wire hwB0_G) (.nil _)))))
  let segBA : GoIPath G ⟨D.extB0, .intoWire⟩ ⟨D.extA0, .intoNode⟩ :=
    .cons (.wire hwB0_G_rev) (.cons (.cell hnB (rfl : cellStepWeight .nfrcNeg .aux0 .prin = some .id))
      (.cons (.wire hwCut_G_rev) (.cons (.cell hnA (rfl : cellStepWeight .nfrcPos .prin .aux0 = some .id))
        (.cons (.wire hwA0_G_rev) (.nil _)))))
  let segAB' : GoIPath G' ⟨D.extA0, .intoWire⟩ ⟨D.extB0, .intoNode⟩ :=
    .cons (.wire hwNew_G') (.nil _)
  let segBA' : GoIPath G' ⟨D.extB0, .intoWire⟩ ⟨D.extA0, .intoNode⟩ :=
    .cons (.wire hwNew_G'_rev) (.nil _)
  have hW_AB : BKEq (pathWeight segAB') (pathWeight segAB) := by
    have hMid : BKEq (.cat .id (.cat (.bk D.w) .id)) (.bk D.w) :=
      bkEq_trans (bkEq_id_left _) (bkEq_id_right _)
    exact bkEq_symm (bkEq_splice5 hMid)
  have hW_BA : BKEq (pathWeight segBA') (pathWeight segBA) := by
    have hMid : BKEq (.cat .id (.cat (.bk (.rev D.w)) .id)) (.bk (.rev D.w)) :=
      bkEq_trans (bkEq_id_left _) (bkEq_id_right _)
    have h5 := bkEq_splice5 (w1 := .rev D.wB0) (w2 := .rev D.wA0) hMid
    have hRev : FEq (.rev (.cat D.wA0 (.cat D.w D.wB0)))
                    (.cat (.rev D.wB0) (.cat (.rev D.w) (.rev D.wA0))) :=
      feq_trans (feq_rev_cat _ _) (feq_trans (feq_cat_congr (feq_rev_cat _ _) (feq_refl _)) (feq_cat_assoc _ _ _))
    exact bkEq_trans (bkEq_cat_congr (bkEq_bk_congr hRev) (bkEq_refl _)) (bkEq_symm h5)
  have hsNotRem_AB' : isAmbStep D.core.remWires D.core.isAmb (GoIStep.wire hwNew_G') = false :=
    D.core.locWire_not_rem_G' (Or.inl (D.hLocW_G'.symm ▸ List.Mem.head _))
  have hsNotRem_BA' : isAmbStep D.core.remWires D.core.isAmb (GoIStep.wire hwNew_G'_rev) = false :=
    D.core.locWire_not_rem_G' (Or.inr ⟨_, D.hLocW_G'.symm ▸ List.Mem.head _, rfl⟩)
  have hsNotRem_AB : isAmbStep D.core.remWires D.core.isAmb (GoIStep.wire hwA0_G) = false :=
    D.core.locWire_not_rem_G (Or.inl (D.hLocW_G.symm ▸ List.Mem.head _))
  have hsNotRem_BA : isAmbStep D.core.remWires D.core.isAmb (GoIStep.wire hwB0_G_rev) = false :=
    D.core.locWire_not_rem_G (Or.inr ⟨_, D.hLocW_G.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl⟩)
  -- Constructive entry classifier for `G` (`extA0` or `extB0`)
  have hEntryG : ∀ {a b} (ha : D.core.isAmb a.ep = true) (s : GoIStep G a b)
      (hs : isAmbStep D.core.remWires D.core.isAmb s = false),
      a = ⟨D.extA0, .intoWire⟩ ∨ a = ⟨D.extB0, .intoWire⟩ := by
    intro a b ha s hs
    rcases D.core.patchEntry_is_locWire_G ha s hs with ⟨u, v, w, rfl, rfl, hloc⟩
    dsimp only at ha
    rw [D.hLocW_G] at hloc
    rcases hloc with hm | ⟨w', hm, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h2 | h3
      · injection h1 with hsrc; exact Or.inl (by rw [hsrc])
      · injection h2 with hsrc; rw [hsrc, hNotAmbA] at ha; cases ha
      · injection h3 with hsrc; rw [hsrc, hNotAmbB] at ha; cases ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h2 | h3
      · injection h1 with _ hdst; rw [hdst, hNotAmbA] at ha; cases ha
      · injection h2 with _ hdst; rw [hdst, hNotAmbB] at ha; cases ha
      · injection h3 with _ hdst; exact Or.inr (by rw [hdst])
  have hEntryG' : ∀ {a b'} (ha : D.core.isAmb a.ep = true) (s' : GoIStep G' a b')
      (hs' : isAmbStep D.core.remWires D.core.isAmb s' = false),
      a = ⟨D.extA0, .intoWire⟩ ∨ a = ⟨D.extB0, .intoWire⟩ := by
    intro a b' ha s' hs'
    rcases D.core.patchEntry_is_locWire_G' ha s' hs' with ⟨u, v, w, rfl, rfl, hloc⟩
    rw [D.hLocW_G'] at hloc
    rcases hloc with hm | ⟨w', hm, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      injection hm with hsrc; exact Or.inl (by rw [hsrc])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      injection hm with _ hdst; exact Or.inr (by rw [hdst])
  -- Constructive 5-step peeler in `G` from `extA0` and `extB0`
  let peelAB : ∀ {b z : OrientedEnd}, D.core.isAmb z.ep = true →
      (s : GoIStep G ⟨D.extA0, .intoWire⟩ b) → (rest : GoIPath G b z) →
      Σ' (tail : GoIPath G ⟨D.extB0, .intoNode⟩ z), segAB.append tail = .cons s rest :=
    fun {b z} hz s rest =>
      let r1 := peelWire D.core.wfG s rest hwA0_G
      let r2 := peelCellExact D.core.wfG hnA (rfl : cellStepWeight .nfrcPos .aux0 .prin = some .id)
        (cellStepWeight_aux_uniq .nfrcPos .aux0 (Or.inl rfl)) (hNotAmbA .aux0) hz r1.1
      let r3 := peelWirePath D.core.wfG (hNotAmbA .prin) hz r2.1 hwCut_G
      let r4 := peelCellExact D.core.wfG hnB (rfl : cellStepWeight .nfrcNeg .prin .aux0 = some .id)
        (cellStepWeight_unary_prin_uniq .nfrcNeg (Or.inr (Or.inr rfl))) (hNotAmbB .prin) hz r3.1
      let r5 := peelWirePath D.core.wfG (hNotAmbB .aux0) hz r4.1 hwB0_G
      ⟨r5.1, by
        show GoIPath.cons (.wire hwA0_G) (GoIPath.cons (.cell hnA _) (GoIPath.cons (.wire hwCut_G)
          (GoIPath.cons (.cell hnB _) (GoIPath.cons (.wire hwB0_G) r5.1)))) = GoIPath.cons s rest
        rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let peelBA : ∀ {b z : OrientedEnd}, D.core.isAmb z.ep = true →
      (s : GoIStep G ⟨D.extB0, .intoWire⟩ b) → (rest : GoIPath G b z) →
      Σ' (tail : GoIPath G ⟨D.extA0, .intoNode⟩ z), segBA.append tail = .cons s rest :=
    fun {b z} hz s rest =>
      let r1 := peelWire D.core.wfG s rest hwB0_G_rev
      let r2 := peelCellExact D.core.wfG hnB (rfl : cellStepWeight .nfrcNeg .aux0 .prin = some .id)
        (cellStepWeight_aux_uniq .nfrcNeg .aux0 (Or.inl rfl)) (hNotAmbB .aux0) hz r1.1
      let r3 := peelWirePath D.core.wfG (hNotAmbB .prin) hz r2.1 hwCut_G_rev
      let r4 := peelCellExact D.core.wfG hnA (rfl : cellStepWeight .nfrcPos .prin .aux0 = some .id)
        (cellStepWeight_unary_prin_uniq .nfrcPos (Or.inr (Or.inl rfl))) (hNotAmbA .prin) hz r3.1
      let r5 := peelWirePath D.core.wfG (hNotAmbA .aux0) hz r4.1 hwA0_G_rev
      ⟨r5.1, by
        show GoIPath.cons (.wire hwB0_G_rev) (GoIPath.cons (.cell hnB _) (GoIPath.cons (.wire hwCut_G_rev)
          (GoIPath.cons (.cell hnA _) (GoIPath.cons (.wire hwA0_G_rev) r5.1)))) = GoIPath.cons s rest
        rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let pFwd : ∀ {a b z}, D.core.isAmb a.ep = true → D.core.isAmb z.ep = true →
      (s : GoIStep G a b) → isAmbStep D.core.remWires D.core.isAmb s = false →
      (rest : GoIPath G b z) → IsNonNull (pathWeight (.cons s rest)) →
      PatchSplit G G' D.core.isAmb (fun {_ _} s' => isAmbStep D.core.remWires D.core.isAmb s') a z (.cons s rest) :=
    fun {a b z} ha hz s hs rest _ =>
      if hA : a = ⟨D.extA0, .intoWire⟩ then
        match a, hA, s, rest with
        | _, rfl, s, rest =>
          let r := peelAB hz s rest
          ⟨⟨D.extB0, .intoNode⟩, D.hAmbB, segAB, r.1, by simp [segAB, pathLen], r.2,
           segAB', ⟨_, .wire hwNew_G', .nil _, rfl, hsNotRem_AB'⟩, hW_AB⟩
      else if hB : a = ⟨D.extB0, .intoWire⟩ then
        match a, hB, s, rest with
        | _, rfl, s, rest =>
          let r := peelBA hz s rest
          ⟨⟨D.extA0, .intoNode⟩, D.hAmbA, segBA, r.1, by simp [segBA, pathLen], r.2,
           segBA', ⟨_, .wire hwNew_G'_rev, .nil _, rfl, hsNotRem_BA'⟩, hW_BA⟩
      else
        False.elim (by rcases hEntryG ha s hs with h1 | h2; exact hA h1; exact hB h2)
  let pBwd : ∀ {a b' z}, D.core.isAmb a.ep = true → D.core.isAmb z.ep = true →
      (s' : GoIStep G' a b') → isAmbStep D.core.remWires D.core.isAmb s' = false →
      (rest' : GoIPath G' b' z) → IsNonNull (pathWeight (.cons s' rest')) →
      PatchSplit G' G D.core.isAmb (fun {_ _} s => isAmbStep D.core.remWires D.core.isAmb s) a z (.cons s' rest') :=
    fun {a b' z} ha hz s' hs' rest' _ =>
      if hA : a = ⟨D.extA0, .intoWire⟩ then
        match a, hA, s', rest' with
        | _, rfl, s', rest' =>
          let r := peelWire D.core.wfG' s' rest' hwNew_G'
          ⟨⟨D.extB0, .intoNode⟩, D.hAmbB, segAB', r.1, by simp [segAB', pathLen], r.2.symm,
           segAB, ⟨_, .wire hwA0_G, _, rfl, hsNotRem_AB⟩, bkEq_symm hW_AB⟩
      else if hB : a = ⟨D.extB0, .intoWire⟩ then
        match a, hB, s', rest' with
        | _, rfl, s', rest' =>
          let r := peelWire D.core.wfG' s' rest' hwNew_G'_rev
          ⟨⟨D.extA0, .intoNode⟩, D.hAmbA, segBA', r.1, by simp [segBA', pathLen], r.2.symm,
           segBA, ⟨_, .wire hwB0_G_rev, _, rfl, hsNotRem_BA⟩, bkEq_symm hW_BA⟩
      else
        False.elim (by rcases hEntryG' ha s' hs' with h1 | h2; exact hA h1; exact hB h2)
  refine D.core.toPatchKit pFwd pBwd ?_ ?_
  · -- roundtrip_fwd
    intro a b z ha hz s hs rest hnn
    by_cases hA : a = ⟨D.extA0, .intoWire⟩
    · subst hA
      have hsp : pFwd ha hz s hs rest hnn =
          ⟨⟨D.extB0, .intoNode⟩, D.hAmbB, segAB, (peelAB hz s rest).1,
           by simp [segAB, pathLen], (peelAB hz s rest).2,
           segAB', ⟨_, .wire hwNew_G', .nil _, rfl, hsNotRem_AB'⟩, hW_AB⟩ := by
        dsimp only [pFwd]; rw [dif_pos rfl]
      dsimp only
      generalize hspEq : pFwd ha hz s hs rest hnn = sp
      rw [hsp] at hspEq; subst hspEq
      intro tail' hnn' b' s' r' hs' heq
      have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') =
          ⟨⟨D.extB0, .intoNode⟩, D.hAmbB, segAB', (peelWire D.core.wfG' s' r' hwNew_G').1,
           by simp [segAB', pathLen], (peelWire D.core.wfG' s' r' hwNew_G').2.symm,
           segAB, ⟨_, .wire hwA0_G, _, rfl, hsNotRem_AB⟩, bkEq_symm hW_AB⟩ := by
        dsimp only [pBwd]; rw [dif_pos rfl]
      generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB
      rw [hspB] at hspBEq; subst hspBEq
      refine ⟨rfl, ?_, rfl⟩
      have h2 := (peelWire D.core.wfG' s' r' hwNew_G').2
      exact goIPath_append_left_cancel segAB' (h2.symm.trans heq)
    · by_cases hB : a = ⟨D.extB0, .intoWire⟩
      · subst hB
        have hNotA : (⟨D.extB0, .intoWire⟩ : OrientedEnd) ≠ ⟨D.extA0, .intoWire⟩ := by
          intro h; injection h with hep; exact hNeAB hep.symm
        have hsp : pFwd ha hz s hs rest hnn =
            ⟨⟨D.extA0, .intoNode⟩, D.hAmbA, segBA, (peelBA hz s rest).1,
             by simp [segBA, pathLen], (peelBA hz s rest).2,
             segBA', ⟨_, .wire hwNew_G'_rev, .nil _, rfl, hsNotRem_BA'⟩, hW_BA⟩ := by
          dsimp only [pFwd]; rw [dif_neg hNotA, dif_pos rfl]
        dsimp only
        generalize hspEq : pFwd ha hz s hs rest hnn = sp
        rw [hsp] at hspEq; subst hspEq
        intro tail' hnn' b' s' r' hs' heq
        have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') =
            ⟨⟨D.extA0, .intoNode⟩, D.hAmbA, segBA', (peelWire D.core.wfG' s' r' hwNew_G'_rev).1,
             by simp [segBA', pathLen], (peelWire D.core.wfG' s' r' hwNew_G'_rev).2.symm,
             segBA, ⟨_, .wire hwB0_G_rev, _, rfl, hsNotRem_BA⟩, bkEq_symm hW_BA⟩ := by
          dsimp only [pBwd]; rw [dif_neg hNotA, dif_pos rfl]
        generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB
        rw [hspB] at hspBEq; subst hspBEq
        refine ⟨rfl, ?_, rfl⟩
        have h2 := (peelWire D.core.wfG' s' r' hwNew_G'_rev).2
        exact goIPath_append_left_cancel segBA' (h2.symm.trans heq)
      · exact False.elim (by rcases hEntryG ha s hs with h1 | h2; exact hA h1; exact hB h2)
  · -- roundtrip_bwd
    intro a b' z ha hz s' hs' rest' hnn'
    by_cases hA : a = ⟨D.extA0, .intoWire⟩
    · subst hA
      have hsp : pBwd ha hz s' hs' rest' hnn' =
          ⟨⟨D.extB0, .intoNode⟩, D.hAmbB, segAB', (peelWire D.core.wfG' s' rest' hwNew_G').1,
           by simp [segAB', pathLen], (peelWire D.core.wfG' s' rest' hwNew_G').2.symm,
           segAB, ⟨_, .wire hwA0_G, _, rfl, hsNotRem_AB⟩, bkEq_symm hW_AB⟩ := by
        dsimp only [pBwd]; rw [dif_pos rfl]
      dsimp only
      generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp
      rw [hsp] at hspEq; subst hspEq
      intro tail hnn b s r hs heq
      have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) =
          ⟨⟨D.extB0, .intoNode⟩, D.hAmbB, segAB, (peelAB hz s r).1,
           by simp [segAB, pathLen], (peelAB hz s r).2,
           segAB', ⟨_, .wire hwNew_G', .nil _, rfl, hsNotRem_AB'⟩, hW_AB⟩ := by
        dsimp only [pFwd]; rw [dif_pos rfl]
      generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF
      rw [hspF] at hspFEq; subst hspFEq
      refine ⟨rfl, ?_, rfl⟩
      have h2 := (peelAB hz s r).2
      exact goIPath_append_left_cancel segAB (h2.trans heq)
    · by_cases hB : a = ⟨D.extB0, .intoWire⟩
      · subst hB
        have hNotA : (⟨D.extB0, .intoWire⟩ : OrientedEnd) ≠ ⟨D.extA0, .intoWire⟩ := by
          intro h; injection h with hep; exact hNeAB hep.symm
        have hsp : pBwd ha hz s' hs' rest' hnn' =
            ⟨⟨D.extA0, .intoNode⟩, D.hAmbA, segBA', (peelWire D.core.wfG' s' rest' hwNew_G'_rev).1,
             by simp [segBA', pathLen], (peelWire D.core.wfG' s' rest' hwNew_G'_rev).2.symm,
             segBA, ⟨_, .wire hwB0_G_rev, _, rfl, hsNotRem_BA⟩, bkEq_symm hW_BA⟩ := by
          dsimp only [pBwd]; rw [dif_neg hNotA, dif_pos rfl]
        dsimp only
        generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp
        rw [hsp] at hspEq; subst hspEq
        intro tail hnn b s r hs heq
        have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) =
            ⟨⟨D.extA0, .intoNode⟩, D.hAmbA, segBA, (peelBA hz s r).1,
             by simp [segBA, pathLen], (peelBA hz s r).2,
             segBA', ⟨_, .wire hwNew_G'_rev, .nil _, rfl, hsNotRem_BA'⟩, hW_BA⟩ := by
          dsimp only [pFwd]; rw [dif_neg hNotA, dif_pos rfl]
        generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF
        rw [hspF] at hspFEq; subst hspFEq
        refine ⟨rfl, ?_, rfl⟩
        have h2 := (peelBA hz s r).2
        exact goIPath_append_left_cancel segBA (h2.trans heq)
      · exact False.elim (by rcases hEntryG' ha s' hs' with h1 | h2; exact hA h1; exact hB h2)

/-- Helper: two `cell` steps from the same `(nid, pin)` to distinct exit ports cannot be equal. -/
theorem goIPath_cons_cell_port_ne {G : GoIGraph} {nid : Nat} {pin pout1 pout2 : Port}
    {c1 c2 : GoICell} {cw1 cw2 : BKWeight} {z : OrientedEnd}
    {hn1 : HasNode G nid c1} {hc1 : cellStepWeight c1 pin pout1 = some cw1}
    {hn2 : HasNode G nid c2} {hc2 : cellStepWeight c2 pin pout2 = some cw2}
    {r1 : GoIPath G ⟨.node nid pout1, .intoWire⟩ z}
    {r2 : GoIPath G ⟨.node nid pout2, .intoWire⟩ z}
    (hne : pout1 ≠ pout2)
    (h : GoIPath.cons (GoIStep.cell hn1 hc1) r1 = GoIPath.cons (GoIStep.cell hn2 hc2) r2) : False := by
  cases h; exact hne rfl

/-! #### Pattern 3: Transparent Demand-Control Absorption (`DemandAbsorbSpec`: `bin >< {frc, nfrcPos, nfrcNeg}`) -/

/-- Exact specification of transparent demand-control absorption (`idB >< idU`),
    eliminating the unary transparent cell `idU` and splicing `w · wU` onto `idB'`'s principal port. -/
structure DemandAbsorbSpec (G G' : GoIGraph) where
  core  : AmbCore G G'
  idB   : Nat
  idB'  : Nat
  idU   : Nat
  cB    : GoICell
  cU    : GoICell
  hU    : cU = .frc ∨ cU = .nfrcPos ∨ cU = .nfrcNeg
  cw0p  : BKWeight
  cw1p  : BKWeight
  cwP0  : BKWeight
  cwP1  : BKWeight
  hc0p  : cellStepWeight cB .aux0 .prin = some cw0p
  hc1p  : cellStepWeight cB .aux1 .prin = some cw1p
  hcP0  : cellStepWeight cB .prin .aux0 = some cwP0
  hcP1  : cellStepWeight cB .prin .aux1 = some cwP1
  ext0  : Endpoint
  ext1  : Endpoint
  extU  : Endpoint
  w0    : FWeight
  w1    : FWeight
  w     : FWeight
  wU    : FWeight
  hAmb0 : core.isAmb ext0 = true
  hAmb1 : core.isAmb ext1 = true
  hAmbU : core.isAmb extU = true
  hLocN_G  : core.locNodesG = [(idB, cB), (idU, cU)]
  hLocN_G' : core.locNodesG' = [(idB', cB)]
  hLocW_G  : core.locWiresG =
    [⟨ext0, .node idB .aux0, w0⟩, ⟨ext1, .node idB .aux1, w1⟩,
     ⟨.node idB .prin, .node idU .prin, w⟩, ⟨.node idU .aux0, extU, wU⟩]
  hLocW_G' : core.locWiresG' =
    [⟨ext0, .node idB' .aux0, w0⟩, ⟨ext1, .node idB' .aux1, w1⟩,
     ⟨.node idB' .prin, extU, .cat w wU⟩]

def DemandAbsorbSpec.toPatchKit {G G' : GoIGraph} (D : DemandAbsorbSpec G G') : PatchKit G G' := by
  have hnB : HasNode G D.idB D.cB := by
    rw [HasNode, D.core.nodesG_eq, D.hLocN_G]; exact List.Mem.head _
  have hnU : HasNode G D.idU D.cU := by
    rw [HasNode, D.core.nodesG_eq, D.hLocN_G]; exact List.Mem.tail _ (List.Mem.head _)
  have hnB' : HasNode G' D.idB' D.cB := by
    rw [HasNode, D.core.nodesG'_eq, D.hLocN_G']; exact List.Mem.head _
  have hcU_p0 : cellStepWeight D.cU .prin .aux0 = some .id := by
    rcases D.hU with h | h | h <;> rw [h] <;> rfl
  have hcU_0p : cellStepWeight D.cU .aux0 .prin = some .id := by
    rcases D.hU with h | h | h <;> rw [h] <;> rfl
  have hNotAmbB : ∀ p, D.core.isAmb (.node D.idB p) = false := fun p => by
    cases h : D.core.isAmb (.node D.idB p) with
    | false => rfl
    | true => exact False.elim (D.core.not_mem_badG_of_amb h
        (D.core.locIdsG _ _ (D.hLocN_G.symm ▸ List.Mem.head _)))
  have hNotAmbU : ∀ p, D.core.isAmb (.node D.idU p) = false := fun p => by
    cases h : D.core.isAmb (.node D.idU p) with
    | false => rfl
    | true => exact False.elim (D.core.not_mem_badG_of_amb h
        (D.core.locIdsG _ _ (D.hLocN_G.symm ▸ List.Mem.tail _ (List.Mem.head _))))
  have hNotAmbB' : ∀ p, D.core.isAmb (.node D.idB' p) = false := fun p => by
    cases h : D.core.isAmb (.node D.idB' p) with
    | false => rfl
    | true => exact False.elim (D.core.not_mem_badG'_of_amb h
        (D.core.locIdsG' _ _ (D.hLocN_G'.symm ▸ List.Mem.head _)))
  have hDist : D.ext0 ≠ D.ext1 ∧ D.ext0 ≠ D.extU ∧ D.ext1 ≠ D.extU := by
    have hnd := D.core.wfG'.2.2
    rw [D.core.wiresG'_eq, D.hLocW_G'] at hnd
    simp only [wireEndpoints, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    refine ⟨fun h => hnd.1 (Or.inr (Or.inl h)),
            fun h => hnd.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
            fun h => hnd.2.2.1 (Or.inr (Or.inr (Or.inl h)))⟩
  -- Local wire witnesses
  have hw0_G : HasWire G D.ext0 (.node D.idB .aux0) D.w0 :=
    HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.head _)
  have hw0_Gr : HasWire G (.node D.idB .aux0) D.ext0 (.rev D.w0) :=
    HasWire.of_mem_rev (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.head _)
  have hw1_G : HasWire G D.ext1 (.node D.idB .aux1) D.w1 :=
    HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.head _))
  have hw1_Gr : HasWire G (.node D.idB .aux1) D.ext1 (.rev D.w1) :=
    HasWire.of_mem_rev (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.head _))
  have hwC_G : HasWire G (.node D.idB .prin) (.node D.idU .prin) D.w :=
    HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwC_Gr : HasWire G (.node D.idU .prin) (.node D.idB .prin) (.rev D.w) :=
    HasWire.of_mem_rev (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwU_G : HasWire G (.node D.idU .aux0) D.extU D.wU :=
    HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hwU_Gr : HasWire G D.extU (.node D.idU .aux0) (.rev D.wU) :=
    HasWire.of_mem_rev (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hw0_G' : HasWire G' D.ext0 (.node D.idB' .aux0) D.w0 :=
    HasWire.of_mem (by rw [D.core.wiresG'_eq, D.hLocW_G']; exact List.Mem.head _)
  have hw0_G'r : HasWire G' (.node D.idB' .aux0) D.ext0 (.rev D.w0) :=
    HasWire.of_mem_rev (by rw [D.core.wiresG'_eq, D.hLocW_G']; exact List.Mem.head _)
  have hw1_G' : HasWire G' D.ext1 (.node D.idB' .aux1) D.w1 :=
    HasWire.of_mem (by rw [D.core.wiresG'_eq, D.hLocW_G']; exact List.Mem.tail _ (List.Mem.head _))
  have hw1_G'r : HasWire G' (.node D.idB' .aux1) D.ext1 (.rev D.w1) :=
    HasWire.of_mem_rev (by rw [D.core.wiresG'_eq, D.hLocW_G']; exact List.Mem.tail _ (List.Mem.head _))
  have hwU_G' : HasWire G' (.node D.idB' .prin) D.extU (.cat D.w D.wU) :=
    HasWire.of_mem (by rw [D.core.wiresG'_eq, D.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwU_G'r : HasWire G' D.extU (.node D.idB' .prin) (.rev (.cat D.w D.wU)) :=
    HasWire.of_mem_rev (by rw [D.core.wiresG'_eq, D.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  -- The 4 matched local path segments in `G` and `G'`
  let seg0U : GoIPath G ⟨D.ext0, .intoWire⟩ ⟨D.extU, .intoNode⟩ :=
    .cons (.wire hw0_G) (.cons (.cell hnB D.hc0p)
      (.cons (.wire hwC_G) (.cons (.cell hnU hcU_p0) (.cons (.wire hwU_G) (.nil _)))))
  let seg1U : GoIPath G ⟨D.ext1, .intoWire⟩ ⟨D.extU, .intoNode⟩ :=
    .cons (.wire hw1_G) (.cons (.cell hnB D.hc1p)
      (.cons (.wire hwC_G) (.cons (.cell hnU hcU_p0) (.cons (.wire hwU_G) (.nil _)))))
  let segU0 : GoIPath G ⟨D.extU, .intoWire⟩ ⟨D.ext0, .intoNode⟩ :=
    .cons (.wire hwU_Gr) (.cons (.cell hnU hcU_0p)
      (.cons (.wire hwC_Gr) (.cons (.cell hnB D.hcP0) (.cons (.wire hw0_Gr) (.nil _)))))
  let segU1 : GoIPath G ⟨D.extU, .intoWire⟩ ⟨D.ext1, .intoNode⟩ :=
    .cons (.wire hwU_Gr) (.cons (.cell hnU hcU_0p)
      (.cons (.wire hwC_Gr) (.cons (.cell hnB D.hcP1) (.cons (.wire hw1_Gr) (.nil _)))))
  let seg0U' : GoIPath G' ⟨D.ext0, .intoWire⟩ ⟨D.extU, .intoNode⟩ :=
    .cons (.wire hw0_G') (.cons (.cell hnB' D.hc0p) (.cons (.wire hwU_G') (.nil _)))
  let seg1U' : GoIPath G' ⟨D.ext1, .intoWire⟩ ⟨D.extU, .intoNode⟩ :=
    .cons (.wire hw1_G') (.cons (.cell hnB' D.hc1p) (.cons (.wire hwU_G') (.nil _)))
  let segU0' : GoIPath G' ⟨D.extU, .intoWire⟩ ⟨D.ext0, .intoNode⟩ :=
    .cons (.wire hwU_G'r) (.cons (.cell hnB' D.hcP0) (.cons (.wire hw0_G'r) (.nil _)))
  let segU1' : GoIPath G' ⟨D.extU, .intoWire⟩ ⟨D.ext1, .intoNode⟩ :=
    .cons (.wire hwU_G'r) (.cons (.cell hnB' D.hcP1) (.cons (.wire hw1_G'r) (.nil _)))
  -- Exact weight preservation on all 4 segments
  have hTailW : BKEq (.cat (.bk (.cat D.w D.wU)) .id)
                     (.cat (.bk D.w) (.cat .id (.cat (.bk D.wU) .id))) := by
    have h1 := bkEq_cat_congr (bkEq_refl (.bk D.w)) (bkEq_id_left (.cat (.bk D.wU) .id))
    have h2 := bkEq_cat_congr (bkEq_refl (.bk D.w)) (bkEq_id_right (.bk D.wU))
    have h3 := bkEq_trans (bkEq_id_right _) (bkEq_symm (bkEq_bk_cat D.w D.wU))
    exact bkEq_trans h3 (bkEq_symm (bkEq_trans h1 h2))
  have hW0U : BKEq (pathWeight seg0U') (pathWeight seg0U) :=
    bkEq_cat_congr (bkEq_refl _) (bkEq_cat_congr (bkEq_refl _) hTailW)
  have hW1U : BKEq (pathWeight seg1U') (pathWeight seg1U) :=
    bkEq_cat_congr (bkEq_refl _) (bkEq_cat_congr (bkEq_refl _) hTailW)
  have hHeadW : ∀ (cw : BKWeight) (wOut : FWeight),
      BKEq (.cat (.bk (.rev (.cat D.w D.wU))) (.cat cw (.cat (.bk (.rev wOut)) .id)))
           (.cat (.bk (.rev D.wU)) (.cat .id (.cat (.bk (.rev D.w)) (.cat cw (.cat (.bk (.rev wOut)) .id))))) := by
    intro cw wOut
    have hRev : BKEq (.bk (.rev (.cat D.w D.wU))) (.cat (.bk (.rev D.wU)) (.bk (.rev D.w))) :=
      bkEq_trans (bkEq_bk_congr (feq_rev_cat D.w D.wU)) (bkEq_symm (bkEq_bk_cat (.rev D.wU) (.rev D.w)))
    have h1 := bkEq_cat_congr hRev (bkEq_refl (.cat cw (.cat (.bk (.rev wOut)) .id)))
    have h2 := bkEq_cat_assoc (.bk (.rev D.wU)) (.bk (.rev D.w)) (.cat cw (.cat (.bk (.rev wOut)) .id))
    have h3 := bkEq_cat_congr (bkEq_refl (.bk (.rev D.wU)))
      (bkEq_symm (bkEq_id_left (.cat (.bk (.rev D.w)) (.cat cw (.cat (.bk (.rev wOut)) .id)))))
    exact bkEq_trans h1 (bkEq_trans h2 h3)
  have hWU0 : BKEq (pathWeight segU0') (pathWeight segU0) := hHeadW D.cwP0 D.w0
  have hWU1 : BKEq (pathWeight segU1') (pathWeight segU1) := hHeadW D.cwP1 D.w1
  -- Non-ambient first-step witnesses
  have hNR0_G : isAmbStep D.core.remWires D.core.isAmb (GoIStep.wire hw0_G) = false :=
    D.core.locWire_not_rem_G (Or.inl (D.hLocW_G.symm ▸ List.Mem.head _))
  have hNR1_G : isAmbStep D.core.remWires D.core.isAmb (GoIStep.wire hw1_G) = false :=
    D.core.locWire_not_rem_G (Or.inl (D.hLocW_G.symm ▸ List.Mem.tail _ (List.Mem.head _)))
  have hNRU_G : isAmbStep D.core.remWires D.core.isAmb (GoIStep.wire hwU_Gr) = false :=
    D.core.locWire_not_rem_G (Or.inr ⟨_, D.hLocW_G.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl⟩)
  have hNR0_G' : isAmbStep D.core.remWires D.core.isAmb (GoIStep.wire hw0_G') = false :=
    D.core.locWire_not_rem_G' (Or.inl (D.hLocW_G'.symm ▸ List.Mem.head _))
  have hNR1_G' : isAmbStep D.core.remWires D.core.isAmb (GoIStep.wire hw1_G') = false :=
    D.core.locWire_not_rem_G' (Or.inl (D.hLocW_G'.symm ▸ List.Mem.tail _ (List.Mem.head _)))
  have hNRU_G' : isAmbStep D.core.remWires D.core.isAmb (GoIStep.wire hwU_G'r) = false :=
    D.core.locWire_not_rem_G' (Or.inr ⟨_, D.hLocW_G'.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl⟩)
  -- Entry classifiers
  have hEntryG : ∀ {a b} (ha : D.core.isAmb a.ep = true) (s : GoIStep G a b)
      (hs : isAmbStep D.core.remWires D.core.isAmb s = false),
      a = ⟨D.ext0, .intoWire⟩ ∨ a = ⟨D.ext1, .intoWire⟩ ∨ a = ⟨D.extU, .intoWire⟩ := by
    intro a b ha s hs
    rcases D.core.patchEntry_is_locWire_G ha s hs with ⟨u, v, w, rfl, rfl, hloc⟩
    dsimp only at ha; rw [D.hLocW_G] at hloc
    rcases hloc with hm | ⟨w', hm, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · injection h with hsrc; exact Or.inl (by rw [hsrc])
      · injection h with hsrc; exact Or.inr (Or.inl (by rw [hsrc]))
      · injection h with hsrc; rw [hsrc, hNotAmbB] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hNotAmbU] at ha; cases ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · injection h with _ hdst; rw [hdst, hNotAmbB] at ha; cases ha
      · injection h with _ hdst; rw [hdst, hNotAmbB] at ha; cases ha
      · injection h with _ hdst; rw [hdst, hNotAmbU] at ha; cases ha
      · injection h with _ hdst; exact Or.inr (Or.inr (by rw [hdst]))
  have hEntryG' : ∀ {a b'} (ha : D.core.isAmb a.ep = true) (s' : GoIStep G' a b')
      (hs' : isAmbStep D.core.remWires D.core.isAmb s' = false),
      a = ⟨D.ext0, .intoWire⟩ ∨ a = ⟨D.ext1, .intoWire⟩ ∨ a = ⟨D.extU, .intoWire⟩ := by
    intro a b' ha s' hs'
    rcases D.core.patchEntry_is_locWire_G' ha s' hs' with ⟨u, v, w, rfl, rfl, hloc⟩
    dsimp only at ha; rw [D.hLocW_G'] at hloc
    rcases hloc with hm | ⟨w', hm, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h
      · injection h with hsrc; exact Or.inl (by rw [hsrc])
      · injection h with hsrc; exact Or.inr (Or.inl (by rw [hsrc]))
      · injection h with hsrc; rw [hsrc, hNotAmbB'] at ha; cases ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h
      · injection h with _ hdst; rw [hdst, hNotAmbB'] at ha; cases ha
      · injection h with _ hdst; rw [hdst, hNotAmbB'] at ha; cases ha
      · injection h with _ hdst; exact Or.inr (Or.inr (by rw [hdst]))
  -- Constructive peelers in `G` and `G'`
  let peel0U : ∀ {b z}, D.core.isAmb z.ep = true →
      (s : GoIStep G ⟨D.ext0, .intoWire⟩ b) → (rest : GoIPath G b z) →
      Σ' (t : GoIPath G ⟨D.extU, .intoNode⟩ z), seg0U.append t = .cons s rest :=
    fun hz s rest =>
      let r1 := peelWire D.core.wfG s rest hw0_G
      let r2 := peelCellExact D.core.wfG hnB D.hc0p (cellStepWeight_aux_uniq D.cB .aux0 (Or.inl rfl)) (hNotAmbB .aux0) hz r1.1
      let r3 := peelWirePath D.core.wfG (hNotAmbB .prin) hz r2.1 hwC_G
      let r4 := peelCellExact D.core.wfG hnU hcU_p0 (cellStepWeight_unary_prin_uniq D.cU D.hU) (hNotAmbU .prin) hz r3.1
      let r5 := peelWirePath D.core.wfG (hNotAmbU .aux0) hz r4.1 hwU_G
      ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let peel1U : ∀ {b z}, D.core.isAmb z.ep = true →
      (s : GoIStep G ⟨D.ext1, .intoWire⟩ b) → (rest : GoIPath G b z) →
      Σ' (t : GoIPath G ⟨D.extU, .intoNode⟩ z), seg1U.append t = .cons s rest :=
    fun hz s rest =>
      let r1 := peelWire D.core.wfG s rest hw1_G
      let r2 := peelCellExact D.core.wfG hnB D.hc1p (cellStepWeight_aux_uniq D.cB .aux1 (Or.inr rfl)) (hNotAmbB .aux1) hz r1.1
      let r3 := peelWirePath D.core.wfG (hNotAmbB .prin) hz r2.1 hwC_G
      let r4 := peelCellExact D.core.wfG hnU hcU_p0 (cellStepWeight_unary_prin_uniq D.cU D.hU) (hNotAmbU .prin) hz r3.1
      let r5 := peelWirePath D.core.wfG (hNotAmbU .aux0) hz r4.1 hwU_G
      ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let peelU : ∀ {b z}, D.core.isAmb z.ep = true →
      (s : GoIStep G ⟨D.extU, .intoWire⟩ b) → (rest : GoIPath G b z) →
      PSum (Σ' (t : GoIPath G ⟨D.ext0, .intoNode⟩ z), segU0.append t = .cons s rest)
           (Σ' (t : GoIPath G ⟨D.ext1, .intoNode⟩ z), segU1.append t = .cons s rest) :=
    fun hz s rest =>
      let r1 := peelWire D.core.wfG s rest hwU_Gr
      let r2 := peelCellExact D.core.wfG hnU hcU_0p (cellStepWeight_aux_uniq D.cU .aux0 (Or.inl rfl)) (hNotAmbU .aux0) hz r1.1
      let r3 := peelWirePath D.core.wfG (hNotAmbU .prin) hz r2.1 hwC_Gr
      match peelCellBin D.core.wfG hnB D.hcP0 D.hcP1 (hNotAmbB .prin) hz r3.1 with
      | .inl r4 =>
          let r5 := peelWirePath D.core.wfG (hNotAmbB .aux0) hz r4.1 hw0_Gr
          .inl ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inr r4 =>
          let r5 := peelWirePath D.core.wfG (hNotAmbB .aux1) hz r4.1 hw1_Gr
          .inr ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let peel0U' : ∀ {b' z}, D.core.isAmb z.ep = true →
      (s' : GoIStep G' ⟨D.ext0, .intoWire⟩ b') → (rest' : GoIPath G' b' z) →
      Σ' (t' : GoIPath G' ⟨D.extU, .intoNode⟩ z), seg0U'.append t' = .cons s' rest' :=
    fun hz s' rest' =>
      let r1 := peelWire D.core.wfG' s' rest' hw0_G'
      let r2 := peelCellExact D.core.wfG' hnB' D.hc0p (cellStepWeight_aux_uniq D.cB .aux0 (Or.inl rfl)) (hNotAmbB' .aux0) hz r1.1
      let r3 := peelWirePath D.core.wfG' (hNotAmbB' .prin) hz r2.1 hwU_G'
      ⟨r3.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r3.1)) = _; rw [← r3.2, ← r2.2, ← r1.2]⟩
  let peel1U' : ∀ {b' z}, D.core.isAmb z.ep = true →
      (s' : GoIStep G' ⟨D.ext1, .intoWire⟩ b') → (rest' : GoIPath G' b' z) →
      Σ' (t' : GoIPath G' ⟨D.extU, .intoNode⟩ z), seg1U'.append t' = .cons s' rest' :=
    fun hz s' rest' =>
      let r1 := peelWire D.core.wfG' s' rest' hw1_G'
      let r2 := peelCellExact D.core.wfG' hnB' D.hc1p (cellStepWeight_aux_uniq D.cB .aux1 (Or.inr rfl)) (hNotAmbB' .aux1) hz r1.1
      let r3 := peelWirePath D.core.wfG' (hNotAmbB' .prin) hz r2.1 hwU_G'
      ⟨r3.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r3.1)) = _; rw [← r3.2, ← r2.2, ← r1.2]⟩
  let peelU' : ∀ {b' z}, D.core.isAmb z.ep = true →
      (s' : GoIStep G' ⟨D.extU, .intoWire⟩ b') → (rest' : GoIPath G' b' z) →
      PSum (Σ' (t' : GoIPath G' ⟨D.ext0, .intoNode⟩ z), segU0'.append t' = .cons s' rest')
           (Σ' (t' : GoIPath G' ⟨D.ext1, .intoNode⟩ z), segU1'.append t' = .cons s' rest') :=
    fun hz s' rest' =>
      let r1 := peelWire D.core.wfG' s' rest' hwU_G'r
      match peelCellBin D.core.wfG' hnB' D.hcP0 D.hcP1 (hNotAmbB' .prin) hz r1.1 with
      | .inl r2 =>
          let r3 := peelWirePath D.core.wfG' (hNotAmbB' .aux0) hz r2.1 hw0_G'r
          .inl ⟨r3.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r3.1)) = _; rw [← r3.2, ← r2.2, ← r1.2]⟩
      | .inr r2 =>
          let r3 := peelWirePath D.core.wfG' (hNotAmbB' .aux1) hz r2.1 hw1_G'r
          .inr ⟨r3.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r3.1)) = _; rw [← r3.2, ← r2.2, ← r1.2]⟩
  -- `patchFwd` & `patchBwd`
  let pFwd : ∀ {a b z}, D.core.isAmb a.ep = true → D.core.isAmb z.ep = true →
      (s : GoIStep G a b) → isAmbStep D.core.remWires D.core.isAmb s = false →
      (rest : GoIPath G b z) → IsNonNull (pathWeight (.cons s rest)) →
      PatchSplit G G' D.core.isAmb (fun {_ _} s' => isAmbStep D.core.remWires D.core.isAmb s') a z (.cons s rest) :=
    fun {a b z} ha hz s hs rest _ =>
      if h0 : a = ⟨D.ext0, .intoWire⟩ then
        match a, h0, s, rest with
        | _, rfl, s, rest =>
          let r := peel0U hz s rest
          ⟨⟨D.extU, .intoNode⟩, D.hAmbU, seg0U, r.1, by simp [seg0U, pathLen], r.2,
           seg0U', ⟨_, .wire hw0_G', _, rfl, hNR0_G'⟩, hW0U⟩
      else if h1 : a = ⟨D.ext1, .intoWire⟩ then
        match a, h1, s, rest with
        | _, rfl, s, rest =>
          let r := peel1U hz s rest
          ⟨⟨D.extU, .intoNode⟩, D.hAmbU, seg1U, r.1, by simp [seg1U, pathLen], r.2,
           seg1U', ⟨_, .wire hw1_G', _, rfl, hNR1_G'⟩, hW1U⟩
      else if hU : a = ⟨D.extU, .intoWire⟩ then
        match a, hU, s, rest with
        | _, rfl, s, rest =>
          match peelU hz s rest with
          | .inl r =>
              ⟨⟨D.ext0, .intoNode⟩, D.hAmb0, segU0, r.1, by simp [segU0, pathLen], r.2,
               segU0', ⟨_, .wire hwU_G'r, _, rfl, hNRU_G'⟩, hWU0⟩
          | .inr r =>
              ⟨⟨D.ext1, .intoNode⟩, D.hAmb1, segU1, r.1, by simp [segU1, pathLen], r.2,
               segU1', ⟨_, .wire hwU_G'r, _, rfl, hNRU_G'⟩, hWU1⟩
      else
        False.elim (by rcases hEntryG ha s hs with h | h | h; exact h0 h; exact h1 h; exact hU h)
  let pBwd : ∀ {a b' z}, D.core.isAmb a.ep = true → D.core.isAmb z.ep = true →
      (s' : GoIStep G' a b') → isAmbStep D.core.remWires D.core.isAmb s' = false →
      (rest' : GoIPath G' b' z) → IsNonNull (pathWeight (.cons s' rest')) →
      PatchSplit G' G D.core.isAmb (fun {_ _} s => isAmbStep D.core.remWires D.core.isAmb s) a z (.cons s' rest') :=
    fun {a b' z} ha hz s' hs' rest' _ =>
      if h0 : a = ⟨D.ext0, .intoWire⟩ then
        match a, h0, s', rest' with
        | _, rfl, s', rest' =>
          let r := peel0U' hz s' rest'
          ⟨⟨D.extU, .intoNode⟩, D.hAmbU, seg0U', r.1, by simp [seg0U', pathLen], r.2,
           seg0U, ⟨_, .wire hw0_G, _, rfl, hNR0_G⟩, bkEq_symm hW0U⟩
      else if h1 : a = ⟨D.ext1, .intoWire⟩ then
        match a, h1, s', rest' with
        | _, rfl, s', rest' =>
          let r := peel1U' hz s' rest'
          ⟨⟨D.extU, .intoNode⟩, D.hAmbU, seg1U', r.1, by simp [seg1U', pathLen], r.2,
           seg1U, ⟨_, .wire hw1_G, _, rfl, hNR1_G⟩, bkEq_symm hW1U⟩
      else if hU : a = ⟨D.extU, .intoWire⟩ then
        match a, hU, s', rest' with
        | _, rfl, s', rest' =>
          match peelU' hz s' rest' with
          | .inl r =>
              ⟨⟨D.ext0, .intoNode⟩, D.hAmb0, segU0', r.1, by simp [segU0', pathLen], r.2,
               segU0, ⟨_, .wire hwU_Gr, _, rfl, hNRU_G⟩, bkEq_symm hWU0⟩
          | .inr r =>
              ⟨⟨D.ext1, .intoNode⟩, D.hAmb1, segU1', r.1, by simp [segU1', pathLen], r.2,
               segU1, ⟨_, .wire hwU_Gr, _, rfl, hNRU_G⟩, bkEq_symm hWU1⟩
      else
        False.elim (by rcases hEntryG' ha s' hs' with h | h | h; exact h0 h; exact h1 h; exact hU h)
  have hNe10 : (⟨D.ext1, .intoWire⟩ : OrientedEnd) ≠ ⟨D.ext0, .intoWire⟩ := by
    intro h; injection h with he; exact hDist.1 he.symm
  have hNeU0 : (⟨D.extU, .intoWire⟩ : OrientedEnd) ≠ ⟨D.ext0, .intoWire⟩ := by
    intro h; injection h with he; exact hDist.2.1 he.symm
  have hNeU1 : (⟨D.extU, .intoWire⟩ : OrientedEnd) ≠ ⟨D.ext1, .intoWire⟩ := by
    intro h; injection h with he; exact hDist.2.2 he.symm
  refine D.core.toPatchKit pFwd pBwd ?_ ?_
  · -- roundtrip_fwd
    intro a b z ha hz s hs rest hnn
    by_cases h0 : a = ⟨D.ext0, .intoWire⟩
    · subst h0
      have hsp : pFwd ha hz s hs rest hnn =
          ⟨⟨D.extU, .intoNode⟩, D.hAmbU, seg0U, (peel0U hz s rest).1, by simp [seg0U, pathLen], (peel0U hz s rest).2,
           seg0U', ⟨_, .wire hw0_G', _, rfl, hNR0_G'⟩, hW0U⟩ := by dsimp only [pFwd]; rw [dif_pos rfl]
      dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
      intro tail' hnn' b' s' r' hs' heq
      have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') =
          ⟨⟨D.extU, .intoNode⟩, D.hAmbU, seg0U', (peel0U' hz s' r').1, by simp [seg0U', pathLen], (peel0U' hz s' r').2,
           seg0U, ⟨_, .wire hw0_G, _, rfl, hNR0_G⟩, bkEq_symm hW0U⟩ := by dsimp only [pBwd]; rw [dif_pos rfl]
      generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
      exact ⟨rfl, goIPath_append_left_cancel seg0U' ((peel0U' hz s' r').2.trans heq), rfl⟩
    · by_cases h1 : a = ⟨D.ext1, .intoWire⟩
      · subst h1
        have hsp : pFwd ha hz s hs rest hnn =
            ⟨⟨D.extU, .intoNode⟩, D.hAmbU, seg1U, (peel1U hz s rest).1, by simp [seg1U, pathLen], (peel1U hz s rest).2,
             seg1U', ⟨_, .wire hw1_G', _, rfl, hNR1_G'⟩, hW1U⟩ := by dsimp only [pFwd]; rw [dif_neg hNe10, dif_pos rfl]
        dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
        intro tail' hnn' b' s' r' hs' heq
        have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') =
            ⟨⟨D.extU, .intoNode⟩, D.hAmbU, seg1U', (peel1U' hz s' r').1, by simp [seg1U', pathLen], (peel1U' hz s' r').2,
             seg1U, ⟨_, .wire hw1_G, _, rfl, hNR1_G⟩, bkEq_symm hW1U⟩ := by dsimp only [pBwd]; rw [dif_neg hNe10, dif_pos rfl]
        generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
        exact ⟨rfl, goIPath_append_left_cancel seg1U' ((peel1U' hz s' r').2.trans heq), rfl⟩
      · by_cases hU : a = ⟨D.extU, .intoWire⟩
        · subst hU
          cases hPU : peelU hz s rest with
          | inl rU =>
            have hsp : pFwd ha hz s hs rest hnn =
                ⟨⟨D.ext0, .intoNode⟩, D.hAmb0, segU0, rU.1, by simp [segU0, pathLen], rU.2,
                 segU0', ⟨_, .wire hwU_G'r, _, rfl, hNRU_G'⟩, hWU0⟩ := by
              dsimp only [pFwd]; rw [dif_neg hNeU0, dif_neg hNeU1, dif_pos rfl, hPU]
            dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
            intro tail' hnn' b' s' r' hs' heq
            cases hPU' : peelU' hz s' r' with
            | inl rU' =>
              have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') =
                  ⟨⟨D.ext0, .intoNode⟩, D.hAmb0, segU0', rU'.1, by simp [segU0', pathLen], rU'.2,
                   segU0, ⟨_, .wire hwU_Gr, _, rfl, hNRU_G⟩, bkEq_symm hWU0⟩ := by
                dsimp only [pBwd]; rw [dif_neg hNeU0, dif_neg hNeU1, dif_pos rfl, hPU']
              generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
              exact ⟨rfl, goIPath_append_left_cancel segU0' (rU'.2.trans heq), rfl⟩
            | inr rU' =>
              have hEq := rU'.2.trans heq
              exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq hEq))
          | inr rU =>
            have hsp : pFwd ha hz s hs rest hnn =
                ⟨⟨D.ext1, .intoNode⟩, D.hAmb1, segU1, rU.1, by simp [segU1, pathLen], rU.2,
                 segU1', ⟨_, .wire hwU_G'r, _, rfl, hNRU_G'⟩, hWU1⟩ := by
              dsimp only [pFwd]; rw [dif_neg hNeU0, dif_neg hNeU1, dif_pos rfl, hPU]
            dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
            intro tail' hnn' b' s' r' hs' heq
            cases hPU' : peelU' hz s' r' with
            | inl rU' =>
              have hEq := rU'.2.trans heq
              exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq hEq))
            | inr rU' =>
              have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') =
                  ⟨⟨D.ext1, .intoNode⟩, D.hAmb1, segU1', rU'.1, by simp [segU1', pathLen], rU'.2,
                   segU1, ⟨_, .wire hwU_Gr, _, rfl, hNRU_G⟩, bkEq_symm hWU1⟩ := by
                dsimp only [pBwd]; rw [dif_neg hNeU0, dif_neg hNeU1, dif_pos rfl, hPU']
              generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
              exact ⟨rfl, goIPath_append_left_cancel segU1' (rU'.2.trans heq), rfl⟩
        · exact False.elim (by rcases hEntryG ha s hs with h | h | h; exact h0 h; exact h1 h; exact hU h)
  · -- roundtrip_bwd
    intro a b' z ha hz s' hs' rest' hnn'
    by_cases h0 : a = ⟨D.ext0, .intoWire⟩
    · subst h0
      have hsp : pBwd ha hz s' hs' rest' hnn' =
          ⟨⟨D.extU, .intoNode⟩, D.hAmbU, seg0U', (peel0U' hz s' rest').1, by simp [seg0U', pathLen], (peel0U' hz s' rest').2,
           seg0U, ⟨_, .wire hw0_G, _, rfl, hNR0_G⟩, bkEq_symm hW0U⟩ := by dsimp only [pBwd]; rw [dif_pos rfl]
      dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
      intro tail hnn b s r hs heq
      have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) =
          ⟨⟨D.extU, .intoNode⟩, D.hAmbU, seg0U, (peel0U hz s r).1, by simp [seg0U, pathLen], (peel0U hz s r).2,
           seg0U', ⟨_, .wire hw0_G', _, rfl, hNR0_G'⟩, hW0U⟩ := by dsimp only [pFwd]; rw [dif_pos rfl]
      generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
      exact ⟨rfl, goIPath_append_left_cancel seg0U ((peel0U hz s r).2.trans heq), rfl⟩
    · by_cases h1 : a = ⟨D.ext1, .intoWire⟩
      · subst h1
        have hsp : pBwd ha hz s' hs' rest' hnn' =
            ⟨⟨D.extU, .intoNode⟩, D.hAmbU, seg1U', (peel1U' hz s' rest').1, by simp [seg1U', pathLen], (peel1U' hz s' rest').2,
             seg1U, ⟨_, .wire hw1_G, _, rfl, hNR1_G⟩, bkEq_symm hW1U⟩ := by dsimp only [pBwd]; rw [dif_neg hNe10, dif_pos rfl]
        dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
        intro tail hnn b s r hs heq
        have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) =
            ⟨⟨D.extU, .intoNode⟩, D.hAmbU, seg1U, (peel1U hz s r).1, by simp [seg1U, pathLen], (peel1U hz s r).2,
             seg1U', ⟨_, .wire hw1_G', _, rfl, hNR1_G'⟩, hW1U⟩ := by dsimp only [pFwd]; rw [dif_neg hNe10, dif_pos rfl]
        generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
        exact ⟨rfl, goIPath_append_left_cancel seg1U ((peel1U hz s r).2.trans heq), rfl⟩
      · by_cases hU : a = ⟨D.extU, .intoWire⟩
        · subst hU
          cases hPU' : peelU' hz s' rest' with
          | inl rU' =>
            have hsp : pBwd ha hz s' hs' rest' hnn' =
                ⟨⟨D.ext0, .intoNode⟩, D.hAmb0, segU0', rU'.1, by simp [segU0', pathLen], rU'.2,
                 segU0, ⟨_, .wire hwU_Gr, _, rfl, hNRU_G⟩, bkEq_symm hWU0⟩ := by
              dsimp only [pBwd]; rw [dif_neg hNeU0, dif_neg hNeU1, dif_pos rfl, hPU']
            dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
            intro tail hnn b s r hs heq
            cases hPU : peelU hz s r with
            | inl rU =>
              have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) =
                  ⟨⟨D.ext0, .intoNode⟩, D.hAmb0, segU0, rU.1, by simp [segU0, pathLen], rU.2,
                   segU0', ⟨_, .wire hwU_G'r, _, rfl, hNRU_G'⟩, hWU0⟩ := by
                dsimp only [pFwd]; rw [dif_neg hNeU0, dif_neg hNeU1, dif_pos rfl, hPU]
              generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
              exact ⟨rfl, goIPath_append_left_cancel segU0 (rU.2.trans heq), rfl⟩
            | inr rU =>
              have hEq := rU.2.trans heq
              exact False.elim (goIPath_cons_cell_port_ne (by decide)
                (goIPath_cons_tail_eq (goIPath_cons_tail_eq (goIPath_cons_tail_eq hEq))))
          | inr rU' =>
            have hsp : pBwd ha hz s' hs' rest' hnn' =
                ⟨⟨D.ext1, .intoNode⟩, D.hAmb1, segU1', rU'.1, by simp [segU1', pathLen], rU'.2,
                 segU1, ⟨_, .wire hwU_Gr, _, rfl, hNRU_G⟩, bkEq_symm hWU1⟩ := by
              dsimp only [pBwd]; rw [dif_neg hNeU0, dif_neg hNeU1, dif_pos rfl, hPU']
            dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
            intro tail hnn b s r hs heq
            cases hPU : peelU hz s r with
            | inl rU =>
              have hEq := rU.2.trans heq
              exact False.elim (goIPath_cons_cell_port_ne (by decide)
                (goIPath_cons_tail_eq (goIPath_cons_tail_eq (goIPath_cons_tail_eq hEq))))
            | inr rU =>
              have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) =
                  ⟨⟨D.ext1, .intoNode⟩, D.hAmb1, segU1, rU.1, by simp [segU1, pathLen], rU.2,
                   segU1', ⟨_, .wire hwU_G'r, _, rfl, hNRU_G'⟩, hWU1⟩ := by
                dsimp only [pFwd]; rw [dif_neg hNeU0, dif_neg hNeU1, dif_pos rfl, hPU]
              generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
              exact ⟨rfl, goIPath_append_left_cancel segU1 (rU.2.trans heq), rfl⟩
        · exact False.elim (by rcases hEntryG' ha s' hs' with h | h | h; exact h0 h; exact h1 h; exact hU h)

/-! #### Pattern 4: Binary Diagonal Annihilation (`Elim2Spec`: `beta` and `dupAnn`) -/

/-- Exact specification of ANY 2-port diagonal annihilation rule (`beta`: `lam >< app`,
    and `dupAnn`: `dupPos >< dupNeg` when `(pA · w)(o) = pB(o)`).
    Replaces `idA —w→ idB` and their 4 boundary wires by the 2 spliced wires
    `extA0 —(wA0·wMid·wB0)→ extB0` and `extA1 —(wA1·wMid·wB1)→ extB1`. -/
structure Elim2Spec (G G' : GoIGraph) where
  core    : AmbCore G G'
  idA     : Nat
  idB     : Nat
  cA      : GoICell
  cB      : GoICell
  w       : FWeight
  wMid    : FWeight
  extA0   : Endpoint
  extA1   : Endpoint
  extB0   : Endpoint
  extB1   : Endpoint
  wA0     : FWeight
  wA1     : FWeight
  wB0     : FWeight
  wB1     : FWeight
  hAmbA0  : core.isAmb extA0 = true
  hAmbA1  : core.isAmb extA1 = true
  hAmbB0  : core.isAmb extB0 = true
  hAmbB1  : core.isAmb extB1 = true
  cwA0p   : BKWeight
  cwA1p   : BKWeight
  cwAp0   : BKWeight
  cwAp1   : BKWeight
  cwBp0   : BKWeight
  cwBp1   : BKWeight
  cwB0p   : BKWeight
  cwB1p   : BKWeight
  hcA0p   : cellStepWeight cA .aux0 .prin = some cwA0p
  hcA1p   : cellStepWeight cA .aux1 .prin = some cwA1p
  hcAp0   : cellStepWeight cA .prin .aux0 = some cwAp0
  hcAp1   : cellStepWeight cA .prin .aux1 = some cwAp1
  hcBp0   : cellStepWeight cB .prin .aux0 = some cwBp0
  hcBp1   : cellStepWeight cB .prin .aux1 = some cwBp1
  hcB0p   : cellStepWeight cB .aux0 .prin = some cwB0p
  hcB1p   : cellStepWeight cB .aux1 .prin = some cwB1p
  hMatch0 : BKEq (.cat cwA0p (.cat (.bk w) cwBp0)) (.bk wMid)
  hMatch1 : BKEq (.cat cwA1p (.cat (.bk w) cwBp1)) (.bk wMid)
  hZero01 : BKEq (.cat cwA0p (.cat (.bk w) cwBp1)) .zero
  hZero10 : BKEq (.cat cwA1p (.cat (.bk w) cwBp0)) .zero
  hLocN_G  : core.locNodesG = [(idA, cA), (idB, cB)]
  hLocN_G' : core.locNodesG' = []
  hLocW_G  : core.locWiresG =
    [⟨extA0, .node idA .aux0, wA0⟩, ⟨extA1, .node idA .aux1, wA1⟩,
     ⟨.node idA .prin, .node idB .prin, w⟩,
     ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩]
  hLocW_G' : core.locWiresG' =
    [⟨extA0, extB0, .cat wA0 (.cat wMid wB0)⟩,
     ⟨extA1, extB1, .cat wA1 (.cat wMid wB1)⟩]

/-- Helper: extract `BKEq cw' (.rev cw)` from `cellStepWeight_rev` when both weights are given. -/
theorem cellStepWeight_rev_eq {c : GoICell} {p1 p2 : Port} {cw cw' : BKWeight}
    (h1 : cellStepWeight c p1 p2 = some cw) (h2 : cellStepWeight c p2 p1 = some cw') :
    BKEq cw' (.rev cw) := by
  rcases cellStepWeight_rev h1 with ⟨cw0, h0, heq⟩
  rw [h2] at h0; injection h0 with hval; subst hval; exact heq

def Elim2Spec.toPatchKit {G G' : GoIGraph} (E : Elim2Spec G G') : PatchKit G G' := by
  have hnA : HasNode G E.idA E.cA := by
    rw [HasNode, E.core.nodesG_eq, E.hLocN_G]; exact List.Mem.head _
  have hnB : HasNode G E.idB E.cB := by
    rw [HasNode, E.core.nodesG_eq, E.hLocN_G]; exact List.Mem.tail _ (List.Mem.head _)
  have hNotAmbA : ∀ p, E.core.isAmb (.node E.idA p) = false := fun p => by
    cases h : E.core.isAmb (.node E.idA p) with
    | false => rfl
    | true => exact False.elim (E.core.not_mem_badG_of_amb h
        (E.core.locIdsG _ _ (E.hLocN_G.symm ▸ List.Mem.head _)))
  have hNotAmbB : ∀ p, E.core.isAmb (.node E.idB p) = false := fun p => by
    cases h : E.core.isAmb (.node E.idB p) with
    | false => rfl
    | true => exact False.elim (E.core.not_mem_badG_of_amb h
        (E.core.locIdsG _ _ (E.hLocN_G.symm ▸ List.Mem.tail _ (List.Mem.head _))))
  have hDist : E.extA0 ≠ E.extB0 ∧ E.extA0 ≠ E.extA1 ∧ E.extA0 ≠ E.extB1 ∧
               E.extB0 ≠ E.extA1 ∧ E.extB0 ≠ E.extB1 ∧ E.extA1 ≠ E.extB1 := by
    have hnd := E.core.wfG'.2.2
    rw [E.core.wiresG'_eq, E.hLocW_G'] at hnd
    simp only [wireEndpoints, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    refine ⟨fun h => hnd.1 (Or.inl h),
            fun h => hnd.1 (Or.inr (Or.inl h)),
            fun h => hnd.1 (Or.inr (Or.inr (Or.inl h))),
            fun h => hnd.2.1 (Or.inl h),
            fun h => hnd.2.1 (Or.inr (Or.inl h)),
            fun h => hnd.2.2.1 (Or.inl h)⟩
  -- Reverse match/zero laws derived automatically!
  have hMatch0R : BKEq (.cat E.cwB0p (.cat (.bk (.rev E.w)) E.cwAp0)) (.bk (.rev E.wMid)) :=
    bkEq_rev_bridge_of_fwd E.hMatch0 (cellStepWeight_rev_eq E.hcA0p E.hcAp0) (cellStepWeight_rev_eq E.hcBp0 E.hcB0p)
  have hMatch1R : BKEq (.cat E.cwB1p (.cat (.bk (.rev E.w)) E.cwAp1)) (.bk (.rev E.wMid)) :=
    bkEq_rev_bridge_of_fwd E.hMatch1 (cellStepWeight_rev_eq E.hcA1p E.hcAp1) (cellStepWeight_rev_eq E.hcBp1 E.hcB1p)
  have hZero01R : BKEq (.cat E.cwB1p (.cat (.bk (.rev E.w)) E.cwAp0)) .zero :=
    bkEq_rev_zero_of_fwd E.hZero01 (cellStepWeight_rev_eq E.hcA0p E.hcAp0) (cellStepWeight_rev_eq E.hcBp1 E.hcB1p)
  have hZero10R : BKEq (.cat E.cwB0p (.cat (.bk (.rev E.w)) E.cwAp1)) .zero :=
    bkEq_rev_zero_of_fwd E.hZero10 (cellStepWeight_rev_eq E.hcA1p E.hcAp1) (cellStepWeight_rev_eq E.hcBp0 E.hcB0p)
  -- Local wire witnesses
  have hwA0 : HasWire G E.extA0 (.node E.idA .aux0) E.wA0 :=
    HasWire.of_mem (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.head _)
  have hwA0r : HasWire G (.node E.idA .aux0) E.extA0 (.rev E.wA0) :=
    HasWire.of_mem_rev (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.head _)
  have hwA1 : HasWire G E.extA1 (.node E.idA .aux1) E.wA1 :=
    HasWire.of_mem (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.head _))
  have hwA1r : HasWire G (.node E.idA .aux1) E.extA1 (.rev E.wA1) :=
    HasWire.of_mem_rev (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.head _))
  have hwC : HasWire G (.node E.idA .prin) (.node E.idB .prin) E.w :=
    HasWire.of_mem (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwCr : HasWire G (.node E.idB .prin) (.node E.idA .prin) (.rev E.w) :=
    HasWire.of_mem_rev (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwB0 : HasWire G (.node E.idB .aux0) E.extB0 E.wB0 :=
    HasWire.of_mem (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hwB0r : HasWire G E.extB0 (.node E.idB .aux0) (.rev E.wB0) :=
    HasWire.of_mem_rev (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hwB1 : HasWire G (.node E.idB .aux1) E.extB1 E.wB1 :=
    HasWire.of_mem (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hwB1r : HasWire G E.extB1 (.node E.idB .aux1) (.rev E.wB1) :=
    HasWire.of_mem_rev (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hw0' : HasWire G' E.extA0 E.extB0 (.cat E.wA0 (.cat E.wMid E.wB0)) :=
    HasWire.of_mem (by rw [E.core.wiresG'_eq, E.hLocW_G']; exact List.Mem.head _)
  have hw0'r : HasWire G' E.extB0 E.extA0 (.rev (.cat E.wA0 (.cat E.wMid E.wB0))) :=
    HasWire.of_mem_rev (by rw [E.core.wiresG'_eq, E.hLocW_G']; exact List.Mem.head _)
  have hw1' : HasWire G' E.extA1 E.extB1 (.cat E.wA1 (.cat E.wMid E.wB1)) :=
    HasWire.of_mem (by rw [E.core.wiresG'_eq, E.hLocW_G']; exact List.Mem.tail _ (List.Mem.head _))
  have hw1'r : HasWire G' E.extB1 E.extA1 (.rev (.cat E.wA1 (.cat E.wMid E.wB1))) :=
    HasWire.of_mem_rev (by rw [E.core.wiresG'_eq, E.hLocW_G']; exact List.Mem.tail _ (List.Mem.head _))
  -- 4 segments in `G` and `G'`
  let segA0 : GoIPath G ⟨E.extA0, .intoWire⟩ ⟨E.extB0, .intoNode⟩ :=
    .cons (.wire hwA0) (.cons (.cell hnA E.hcA0p) (.cons (.wire hwC) (.cons (.cell hnB E.hcBp0) (.cons (.wire hwB0) (.nil _)))))
  let segA1 : GoIPath G ⟨E.extA1, .intoWire⟩ ⟨E.extB1, .intoNode⟩ :=
    .cons (.wire hwA1) (.cons (.cell hnA E.hcA1p) (.cons (.wire hwC) (.cons (.cell hnB E.hcBp1) (.cons (.wire hwB1) (.nil _)))))
  let segB0 : GoIPath G ⟨E.extB0, .intoWire⟩ ⟨E.extA0, .intoNode⟩ :=
    .cons (.wire hwB0r) (.cons (.cell hnB E.hcB0p) (.cons (.wire hwCr) (.cons (.cell hnA E.hcAp0) (.cons (.wire hwA0r) (.nil _)))))
  let segB1 : GoIPath G ⟨E.extB1, .intoWire⟩ ⟨E.extA1, .intoNode⟩ :=
    .cons (.wire hwB1r) (.cons (.cell hnB E.hcB1p) (.cons (.wire hwCr) (.cons (.cell hnA E.hcAp1) (.cons (.wire hwA1r) (.nil _)))))
  let segA0' : GoIPath G' ⟨E.extA0, .intoWire⟩ ⟨E.extB0, .intoNode⟩ := .cons (.wire hw0') (.nil _)
  let segA1' : GoIPath G' ⟨E.extA1, .intoWire⟩ ⟨E.extB1, .intoNode⟩ := .cons (.wire hw1') (.nil _)
  let segB0' : GoIPath G' ⟨E.extB0, .intoWire⟩ ⟨E.extA0, .intoNode⟩ := .cons (.wire hw0'r) (.nil _)
  let segB1' : GoIPath G' ⟨E.extB1, .intoWire⟩ ⟨E.extA1, .intoNode⟩ := .cons (.wire hw1'r) (.nil _)
  -- Exact weight preservation
  have hWA0 : BKEq (pathWeight segA0') (pathWeight segA0) := bkEq_symm (bkEq_splice5 E.hMatch0)
  have hWA1 : BKEq (pathWeight segA1') (pathWeight segA1) := bkEq_symm (bkEq_splice5 E.hMatch1)
  have hWB0 : BKEq (pathWeight segB0') (pathWeight segB0) := by
    have h5 := bkEq_splice5 (w1 := .rev E.wB0) (w2 := .rev E.wA0) hMatch0R
    have hRev : FEq (.rev (.cat E.wA0 (.cat E.wMid E.wB0))) (.cat (.rev E.wB0) (.cat (.rev E.wMid) (.rev E.wA0))) :=
      feq_trans (feq_rev_cat _ _) (feq_trans (feq_cat_congr (feq_rev_cat _ _) (feq_refl _)) (feq_cat_assoc _ _ _))
    exact bkEq_trans (bkEq_cat_congr (bkEq_bk_congr hRev) (bkEq_refl _)) (bkEq_symm h5)
  have hWB1 : BKEq (pathWeight segB1') (pathWeight segB1) := by
    have h5 := bkEq_splice5 (w1 := .rev E.wB1) (w2 := .rev E.wA1) hMatch1R
    have hRev : FEq (.rev (.cat E.wA1 (.cat E.wMid E.wB1))) (.cat (.rev E.wB1) (.cat (.rev E.wMid) (.rev E.wA1))) :=
      feq_trans (feq_rev_cat _ _) (feq_trans (feq_cat_congr (feq_rev_cat _ _) (feq_refl _)) (feq_cat_assoc _ _ _))
    exact bkEq_trans (bkEq_cat_congr (bkEq_bk_congr hRev) (bkEq_refl _)) (bkEq_symm h5)
  -- Non-ambient first-step witnesses
  have hNRA0 : isAmbStep E.core.remWires E.core.isAmb (GoIStep.wire hwA0) = false :=
    E.core.locWire_not_rem_G (Or.inl (E.hLocW_G.symm ▸ List.Mem.head _))
  have hNRA1 : isAmbStep E.core.remWires E.core.isAmb (GoIStep.wire hwA1) = false :=
    E.core.locWire_not_rem_G (Or.inl (E.hLocW_G.symm ▸ List.Mem.tail _ (List.Mem.head _)))
  have hNRB0 : isAmbStep E.core.remWires E.core.isAmb (GoIStep.wire hwB0r) = false :=
    E.core.locWire_not_rem_G (Or.inr ⟨_, E.hLocW_G.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl⟩)
  have hNRB1 : isAmbStep E.core.remWires E.core.isAmb (GoIStep.wire hwB1r) = false :=
    E.core.locWire_not_rem_G (Or.inr ⟨_, E.hLocW_G.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), rfl⟩)
  have hNRA0' : isAmbStep E.core.remWires E.core.isAmb (GoIStep.wire hw0') = false :=
    E.core.locWire_not_rem_G' (Or.inl (E.hLocW_G'.symm ▸ List.Mem.head _))
  have hNRA1' : isAmbStep E.core.remWires E.core.isAmb (GoIStep.wire hw1') = false :=
    E.core.locWire_not_rem_G' (Or.inl (E.hLocW_G'.symm ▸ List.Mem.tail _ (List.Mem.head _)))
  have hNRB0' : isAmbStep E.core.remWires E.core.isAmb (GoIStep.wire hw0'r) = false :=
    E.core.locWire_not_rem_G' (Or.inr ⟨_, E.hLocW_G'.symm ▸ List.Mem.head _, rfl⟩)
  have hNRB1' : isAmbStep E.core.remWires E.core.isAmb (GoIStep.wire hw1'r) = false :=
    E.core.locWire_not_rem_G' (Or.inr ⟨_, E.hLocW_G'.symm ▸ List.Mem.tail _ (List.Mem.head _), rfl⟩)
  -- Entry classifiers
  have hEntryG : ∀ {a b} (ha : E.core.isAmb a.ep = true) (s : GoIStep G a b)
      (hs : isAmbStep E.core.remWires E.core.isAmb s = false),
      a = ⟨E.extA0, .intoWire⟩ ∨ a = ⟨E.extA1, .intoWire⟩ ∨ a = ⟨E.extB0, .intoWire⟩ ∨ a = ⟨E.extB1, .intoWire⟩ := by
    intro a b ha s hs
    rcases E.core.patchEntry_is_locWire_G ha s hs with ⟨u, v, w, rfl, rfl, hloc⟩
    dsimp only at ha; rw [E.hLocW_G] at hloc
    rcases hloc with hm | ⟨w', hm, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h
      · injection h with hsrc; exact Or.inl (by rw [hsrc])
      · injection h with hsrc; exact Or.inr (Or.inl (by rw [hsrc]))
      · injection h with hsrc; rw [hsrc, hNotAmbA] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hNotAmbB] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hNotAmbB] at ha; cases ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h
      · injection h with _ hdst; rw [hdst, hNotAmbA] at ha; cases ha
      · injection h with _ hdst; rw [hdst, hNotAmbA] at ha; cases ha
      · injection h with _ hdst; rw [hdst, hNotAmbB] at ha; cases ha
      · injection h with _ hdst; exact Or.inr (Or.inr (Or.inl (by rw [hdst])))
      · injection h with _ hdst; exact Or.inr (Or.inr (Or.inr (by rw [hdst])))
  have hEntryG' : ∀ {a b'} (ha : E.core.isAmb a.ep = true) (s' : GoIStep G' a b')
      (hs' : isAmbStep E.core.remWires E.core.isAmb s' = false),
      a = ⟨E.extA0, .intoWire⟩ ∨ a = ⟨E.extA1, .intoWire⟩ ∨ a = ⟨E.extB0, .intoWire⟩ ∨ a = ⟨E.extB1, .intoWire⟩ := by
    intro a b' ha s' hs'
    rcases E.core.patchEntry_is_locWire_G' ha s' hs' with ⟨u, v, w, rfl, rfl, hloc⟩
    rw [E.hLocW_G'] at hloc
    rcases hloc with hm | ⟨w', hm, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h
      · injection h with hsrc; exact Or.inl (by rw [hsrc])
      · injection h with hsrc; exact Or.inr (Or.inl (by rw [hsrc]))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h
      · injection h with _ hdst; exact Or.inr (Or.inr (Or.inl (by rw [hdst])))
      · injection h with _ hdst; exact Or.inr (Or.inr (Or.inr (by rw [hdst])))
  -- Constructive non-null peelers (cross-ports killed automatically by `hZero01`/`hZero10`!)
  let peelA0 : ∀ {b z}, E.core.isAmb z.ep = true →
      (s : GoIStep G ⟨E.extA0, .intoWire⟩ b) → (rest : GoIPath G b z) →
      IsNonNull (pathWeight (.cons s rest)) →
      Σ' (t : GoIPath G ⟨E.extB0, .intoNode⟩ z), segA0.append t = .cons s rest :=
    fun hz s rest hnn =>
      let r1 := peelWire E.core.wfG s rest hwA0
      let r2 := peelCellExact E.core.wfG hnA E.hcA0p (cellStepWeight_aux_uniq E.cA .aux0 (Or.inl rfl)) (hNotAmbA .aux0) hz r1.1
      let r3 := peelWirePath E.core.wfG (hNotAmbA .prin) hz r2.1 hwC
      match peelCellBin E.core.wfG hnB E.hcBp0 E.hcBp1 (hNotAmbB .prin) hz r3.1 with
      | .inl r4 =>
          let r5 := peelWirePath E.core.wfG (hNotAmbB .aux0) hz r4.1 hwB0
          ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inr r4 =>
          False.elim (by
            let pref : GoIPath G ⟨E.extA0, .intoWire⟩ ⟨.node E.idB .aux1, .intoWire⟩ :=
              .cons (.wire hwA0) (.cons (.cell hnA E.hcA0p) (.cons (.wire hwC) (.cons (.cell hnB E.hcBp1) (.nil _))))
            have heq : pref.append r4.1 = .cons s rest := by
              show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r4.1))) = _
              rw [← r4.2, ← r3.2, ← r2.2, ← r1.2]
            exact not_nonNull_of_prefix_zero pref r4.1 (bkEq_splice5_zero E.hZero01) (heq.symm ▸ hnn))
  let peelA1 : ∀ {b z}, E.core.isAmb z.ep = true →
      (s : GoIStep G ⟨E.extA1, .intoWire⟩ b) → (rest : GoIPath G b z) →
      IsNonNull (pathWeight (.cons s rest)) →
      Σ' (t : GoIPath G ⟨E.extB1, .intoNode⟩ z), segA1.append t = .cons s rest :=
    fun hz s rest hnn =>
      let r1 := peelWire E.core.wfG s rest hwA1
      let r2 := peelCellExact E.core.wfG hnA E.hcA1p (cellStepWeight_aux_uniq E.cA .aux1 (Or.inr rfl)) (hNotAmbA .aux1) hz r1.1
      let r3 := peelWirePath E.core.wfG (hNotAmbA .prin) hz r2.1 hwC
      match peelCellBin E.core.wfG hnB E.hcBp0 E.hcBp1 (hNotAmbB .prin) hz r3.1 with
      | .inr r4 =>
          let r5 := peelWirePath E.core.wfG (hNotAmbB .aux1) hz r4.1 hwB1
          ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inl r4 =>
          False.elim (by
            let pref : GoIPath G ⟨E.extA1, .intoWire⟩ ⟨.node E.idB .aux0, .intoWire⟩ :=
              .cons (.wire hwA1) (.cons (.cell hnA E.hcA1p) (.cons (.wire hwC) (.cons (.cell hnB E.hcBp0) (.nil _))))
            have heq : pref.append r4.1 = .cons s rest := by
              show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r4.1))) = _
              rw [← r4.2, ← r3.2, ← r2.2, ← r1.2]
            exact not_nonNull_of_prefix_zero pref r4.1 (bkEq_splice5_zero E.hZero10) (heq.symm ▸ hnn))
  let peelB0 : ∀ {b z}, E.core.isAmb z.ep = true →
      (s : GoIStep G ⟨E.extB0, .intoWire⟩ b) → (rest : GoIPath G b z) →
      IsNonNull (pathWeight (.cons s rest)) →
      Σ' (t : GoIPath G ⟨E.extA0, .intoNode⟩ z), segB0.append t = .cons s rest :=
    fun hz s rest hnn =>
      let r1 := peelWire E.core.wfG s rest hwB0r
      let r2 := peelCellExact E.core.wfG hnB E.hcB0p (cellStepWeight_aux_uniq E.cB .aux0 (Or.inl rfl)) (hNotAmbB .aux0) hz r1.1
      let r3 := peelWirePath E.core.wfG (hNotAmbB .prin) hz r2.1 hwCr
      match peelCellBin E.core.wfG hnA E.hcAp0 E.hcAp1 (hNotAmbA .prin) hz r3.1 with
      | .inl r4 =>
          let r5 := peelWirePath E.core.wfG (hNotAmbA .aux0) hz r4.1 hwA0r
          ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inr r4 =>
          False.elim (by
            let pref : GoIPath G ⟨E.extB0, .intoWire⟩ ⟨.node E.idA .aux1, .intoWire⟩ :=
              .cons (.wire hwB0r) (.cons (.cell hnB E.hcB0p) (.cons (.wire hwCr) (.cons (.cell hnA E.hcAp1) (.nil _))))
            have heq : pref.append r4.1 = .cons s rest := by
              show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r4.1))) = _
              rw [← r4.2, ← r3.2, ← r2.2, ← r1.2]
            exact not_nonNull_of_prefix_zero pref r4.1 (bkEq_splice5_zero hZero10R) (heq.symm ▸ hnn))
  let peelB1 : ∀ {b z}, E.core.isAmb z.ep = true →
      (s : GoIStep G ⟨E.extB1, .intoWire⟩ b) → (rest : GoIPath G b z) →
      IsNonNull (pathWeight (.cons s rest)) →
      Σ' (t : GoIPath G ⟨E.extA1, .intoNode⟩ z), segB1.append t = .cons s rest :=
    fun hz s rest hnn =>
      let r1 := peelWire E.core.wfG s rest hwB1r
      let r2 := peelCellExact E.core.wfG hnB E.hcB1p (cellStepWeight_aux_uniq E.cB .aux1 (Or.inr rfl)) (hNotAmbB .aux1) hz r1.1
      let r3 := peelWirePath E.core.wfG (hNotAmbB .prin) hz r2.1 hwCr
      match peelCellBin E.core.wfG hnA E.hcAp0 E.hcAp1 (hNotAmbA .prin) hz r3.1 with
      | .inr r4 =>
          let r5 := peelWirePath E.core.wfG (hNotAmbA .aux1) hz r4.1 hwA1r
          ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inl r4 =>
          False.elim (by
            let pref : GoIPath G ⟨E.extB1, .intoWire⟩ ⟨.node E.idA .aux0, .intoWire⟩ :=
              .cons (.wire hwB1r) (.cons (.cell hnB E.hcB1p) (.cons (.wire hwCr) (.cons (.cell hnA E.hcAp0) (.nil _))))
            have heq : pref.append r4.1 = .cons s rest := by
              show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r4.1))) = _
              rw [← r4.2, ← r3.2, ← r2.2, ← r1.2]
            exact not_nonNull_of_prefix_zero pref r4.1 (bkEq_splice5_zero hZero01R) (heq.symm ▸ hnn))
  -- `pFwd` and `pBwd`
  let pFwd : ∀ {a b z}, E.core.isAmb a.ep = true → E.core.isAmb z.ep = true →
      (s : GoIStep G a b) → isAmbStep E.core.remWires E.core.isAmb s = false →
      (rest : GoIPath G b z) → IsNonNull (pathWeight (.cons s rest)) →
      PatchSplit G G' E.core.isAmb (fun {_ _} s' => isAmbStep E.core.remWires E.core.isAmb s') a z (.cons s rest) :=
    fun {a b z} ha hz s hs rest hnn =>
      if hA0 : a = ⟨E.extA0, .intoWire⟩ then
        match a, hA0, s, rest, hnn with
        | _, rfl, s, rest, hnn =>
          let r := peelA0 hz s rest hnn
          ⟨⟨E.extB0, .intoNode⟩, E.hAmbB0, segA0, r.1, by simp [segA0, pathLen], r.2,
           segA0', ⟨_, .wire hw0', .nil _, rfl, hNRA0'⟩, hWA0⟩
      else if hA1 : a = ⟨E.extA1, .intoWire⟩ then
        match a, hA1, s, rest, hnn with
        | _, rfl, s, rest, hnn =>
          let r := peelA1 hz s rest hnn
          ⟨⟨E.extB1, .intoNode⟩, E.hAmbB1, segA1, r.1, by simp [segA1, pathLen], r.2,
           segA1', ⟨_, .wire hw1', .nil _, rfl, hNRA1'⟩, hWA1⟩
      else if hB0 : a = ⟨E.extB0, .intoWire⟩ then
        match a, hB0, s, rest, hnn with
        | _, rfl, s, rest, hnn =>
          let r := peelB0 hz s rest hnn
          ⟨⟨E.extA0, .intoNode⟩, E.hAmbA0, segB0, r.1, by simp [segB0, pathLen], r.2,
           segB0', ⟨_, .wire hw0'r, .nil _, rfl, hNRB0'⟩, hWB0⟩
      else if hB1 : a = ⟨E.extB1, .intoWire⟩ then
        match a, hB1, s, rest, hnn with
        | _, rfl, s, rest, hnn =>
          let r := peelB1 hz s rest hnn
          ⟨⟨E.extA1, .intoNode⟩, E.hAmbA1, segB1, r.1, by simp [segB1, pathLen], r.2,
           segB1', ⟨_, .wire hw1'r, .nil _, rfl, hNRB1'⟩, hWB1⟩
      else
        False.elim (by rcases hEntryG ha s hs with h | h | h | h; exact hA0 h; exact hA1 h; exact hB0 h; exact hB1 h)
  let pBwd : ∀ {a b' z}, E.core.isAmb a.ep = true → E.core.isAmb z.ep = true →
      (s' : GoIStep G' a b') → isAmbStep E.core.remWires E.core.isAmb s' = false →
      (rest' : GoIPath G' b' z) → IsNonNull (pathWeight (.cons s' rest')) →
      PatchSplit G' G E.core.isAmb (fun {_ _} s => isAmbStep E.core.remWires E.core.isAmb s) a z (.cons s' rest') :=
    fun {a b' z} ha hz s' hs' rest' _ =>
      if hA0 : a = ⟨E.extA0, .intoWire⟩ then
        match a, hA0, s', rest' with
        | _, rfl, s', rest' =>
          let r := peelWire E.core.wfG' s' rest' hw0'
          ⟨⟨E.extB0, .intoNode⟩, E.hAmbB0, segA0', r.1, by simp [segA0', pathLen], r.2.symm,
           segA0, ⟨_, .wire hwA0, _, rfl, hNRA0⟩, bkEq_symm hWA0⟩
      else if hA1 : a = ⟨E.extA1, .intoWire⟩ then
        match a, hA1, s', rest' with
        | _, rfl, s', rest' =>
          let r := peelWire E.core.wfG' s' rest' hw1'
          ⟨⟨E.extB1, .intoNode⟩, E.hAmbB1, segA1', r.1, by simp [segA1', pathLen], r.2.symm,
           segA1, ⟨_, .wire hwA1, _, rfl, hNRA1⟩, bkEq_symm hWA1⟩
      else if hB0 : a = ⟨E.extB0, .intoWire⟩ then
        match a, hB0, s', rest' with
        | _, rfl, s', rest' =>
          let r := peelWire E.core.wfG' s' rest' hw0'r
          ⟨⟨E.extA0, .intoNode⟩, E.hAmbA0, segB0', r.1, by simp [segB0', pathLen], r.2.symm,
           segB0, ⟨_, .wire hwB0r, _, rfl, hNRB0⟩, bkEq_symm hWB0⟩
      else if hB1 : a = ⟨E.extB1, .intoWire⟩ then
        match a, hB1, s', rest' with
        | _, rfl, s', rest' =>
          let r := peelWire E.core.wfG' s' rest' hw1'r
          ⟨⟨E.extA1, .intoNode⟩, E.hAmbA1, segB1', r.1, by simp [segB1', pathLen], r.2.symm,
           segB1, ⟨_, .wire hwB1r, _, rfl, hNRB1⟩, bkEq_symm hWB1⟩
      else
        False.elim (by rcases hEntryG' ha s' hs' with h | h | h | h; exact hA0 h; exact hA1 h; exact hB0 h; exact hB1 h)
  have hNeA1A0 : (⟨E.extA1, .intoWire⟩ : OrientedEnd) ≠ ⟨E.extA0, .intoWire⟩ := fun h => by injection h with he; exact hDist.2.1 he.symm
  have hNeB0A0 : (⟨E.extB0, .intoWire⟩ : OrientedEnd) ≠ ⟨E.extA0, .intoWire⟩ := fun h => by injection h with he; exact hDist.1 he.symm
  have hNeB0A1 : (⟨E.extB0, .intoWire⟩ : OrientedEnd) ≠ ⟨E.extA1, .intoWire⟩ := fun h => by injection h with he; exact hDist.2.2.2.1 he
  have hNeB1A0 : (⟨E.extB1, .intoWire⟩ : OrientedEnd) ≠ ⟨E.extA0, .intoWire⟩ := fun h => by injection h with he; exact hDist.2.2.1 he.symm
  have hNeB1A1 : (⟨E.extB1, .intoWire⟩ : OrientedEnd) ≠ ⟨E.extA1, .intoWire⟩ := fun h => by injection h with he; exact hDist.2.2.2.2.2 he.symm
  have hNeB1B0 : (⟨E.extB1, .intoWire⟩ : OrientedEnd) ≠ ⟨E.extB0, .intoWire⟩ := fun h => by injection h with he; exact hDist.2.2.2.2.1 he.symm
  refine E.core.toPatchKit pFwd pBwd ?_ ?_
  · -- roundtrip_fwd
    intro a b z ha hz s hs rest hnn
    by_cases hA0 : a = ⟨E.extA0, .intoWire⟩
    · subst hA0
      have hsp : pFwd ha hz s hs rest hnn =
          ⟨⟨E.extB0, .intoNode⟩, E.hAmbB0, segA0, (peelA0 hz s rest hnn).1, by simp [segA0, pathLen], (peelA0 hz s rest hnn).2,
           segA0', ⟨_, .wire hw0', .nil _, rfl, hNRA0'⟩, hWA0⟩ := by dsimp only [pFwd]; rw [dif_pos rfl]
      dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
      intro tail' hnn' b' s' r' hs' heq
      have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') =
          ⟨⟨E.extB0, .intoNode⟩, E.hAmbB0, segA0', (peelWire E.core.wfG' s' r' hw0').1, by simp [segA0', pathLen], (peelWire E.core.wfG' s' r' hw0').2.symm,
           segA0, ⟨_, .wire hwA0, _, rfl, hNRA0⟩, bkEq_symm hWA0⟩ := by dsimp only [pBwd]; rw [dif_pos rfl]
      generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
      exact ⟨rfl, goIPath_append_left_cancel segA0' ((peelWire E.core.wfG' s' r' hw0').2.symm.trans heq), rfl⟩
    · by_cases hA1 : a = ⟨E.extA1, .intoWire⟩
      · subst hA1
        have hsp : pFwd ha hz s hs rest hnn =
            ⟨⟨E.extB1, .intoNode⟩, E.hAmbB1, segA1, (peelA1 hz s rest hnn).1, by simp [segA1, pathLen], (peelA1 hz s rest hnn).2,
             segA1', ⟨_, .wire hw1', .nil _, rfl, hNRA1'⟩, hWA1⟩ := by dsimp only [pFwd]; rw [dif_neg hNeA1A0, dif_pos rfl]
        dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
        intro tail' hnn' b' s' r' hs' heq
        have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') =
            ⟨⟨E.extB1, .intoNode⟩, E.hAmbB1, segA1', (peelWire E.core.wfG' s' r' hw1').1, by simp [segA1', pathLen], (peelWire E.core.wfG' s' r' hw1').2.symm,
             segA1, ⟨_, .wire hwA1, _, rfl, hNRA1⟩, bkEq_symm hWA1⟩ := by dsimp only [pBwd]; rw [dif_neg hNeA1A0, dif_pos rfl]
        generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
        exact ⟨rfl, goIPath_append_left_cancel segA1' ((peelWire E.core.wfG' s' r' hw1').2.symm.trans heq), rfl⟩
      · by_cases hB0 : a = ⟨E.extB0, .intoWire⟩
        · subst hB0
          have hsp : pFwd ha hz s hs rest hnn =
              ⟨⟨E.extA0, .intoNode⟩, E.hAmbA0, segB0, (peelB0 hz s rest hnn).1, by simp [segB0, pathLen], (peelB0 hz s rest hnn).2,
               segB0', ⟨_, .wire hw0'r, .nil _, rfl, hNRB0'⟩, hWB0⟩ := by dsimp only [pFwd]; rw [dif_neg hNeB0A0, dif_neg hNeB0A1, dif_pos rfl]
          dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
          intro tail' hnn' b' s' r' hs' heq
          have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') =
              ⟨⟨E.extA0, .intoNode⟩, E.hAmbA0, segB0', (peelWire E.core.wfG' s' r' hw0'r).1, by simp [segB0', pathLen], (peelWire E.core.wfG' s' r' hw0'r).2.symm,
               segB0, ⟨_, .wire hwB0r, _, rfl, hNRB0⟩, bkEq_symm hWB0⟩ := by dsimp only [pBwd]; rw [dif_neg hNeB0A0, dif_neg hNeB0A1, dif_pos rfl]
          generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
          exact ⟨rfl, goIPath_append_left_cancel segB0' ((peelWire E.core.wfG' s' r' hw0'r).2.symm.trans heq), rfl⟩
        · by_cases hB1 : a = ⟨E.extB1, .intoWire⟩
          · subst hB1
            have hsp : pFwd ha hz s hs rest hnn =
                ⟨⟨E.extA1, .intoNode⟩, E.hAmbA1, segB1, (peelB1 hz s rest hnn).1, by simp [segB1, pathLen], (peelB1 hz s rest hnn).2,
                 segB1', ⟨_, .wire hw1'r, .nil _, rfl, hNRB1'⟩, hWB1⟩ := by dsimp only [pFwd]; rw [dif_neg hNeB1A0, dif_neg hNeB1A1, dif_neg hNeB1B0, dif_pos rfl]
            dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
            intro tail' hnn' b' s' r' hs' heq
            have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') =
                ⟨⟨E.extA1, .intoNode⟩, E.hAmbA1, segB1', (peelWire E.core.wfG' s' r' hw1'r).1, by simp [segB1', pathLen], (peelWire E.core.wfG' s' r' hw1'r).2.symm,
                 segB1, ⟨_, .wire hwB1r, _, rfl, hNRB1⟩, bkEq_symm hWB1⟩ := by dsimp only [pBwd]; rw [dif_neg hNeB1A0, dif_neg hNeB1A1, dif_neg hNeB1B0, dif_pos rfl]
            generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
            exact ⟨rfl, goIPath_append_left_cancel segB1' ((peelWire E.core.wfG' s' r' hw1'r).2.symm.trans heq), rfl⟩
          · exact False.elim (by rcases hEntryG ha s hs with h | h | h | h; exact hA0 h; exact hA1 h; exact hB0 h; exact hB1 h)
  · -- roundtrip_bwd
    intro a b' z ha hz s' hs' rest' hnn'
    by_cases hA0 : a = ⟨E.extA0, .intoWire⟩
    · subst hA0
      have hsp : pBwd ha hz s' hs' rest' hnn' =
          ⟨⟨E.extB0, .intoNode⟩, E.hAmbB0, segA0', (peelWire E.core.wfG' s' rest' hw0').1, by simp [segA0', pathLen], (peelWire E.core.wfG' s' rest' hw0').2.symm,
           segA0, ⟨_, .wire hwA0, _, rfl, hNRA0⟩, bkEq_symm hWA0⟩ := by dsimp only [pBwd]; rw [dif_pos rfl]
      dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
      intro tail hnn b s r hs heq
      have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) =
          ⟨⟨E.extB0, .intoNode⟩, E.hAmbB0, segA0, (peelA0 hz s r (heq.symm ▸ hnn)).1, by simp [segA0, pathLen], (peelA0 hz s r (heq.symm ▸ hnn)).2,
           segA0', ⟨_, .wire hw0', .nil _, rfl, hNRA0'⟩, hWA0⟩ := by dsimp only [pFwd]; rw [dif_pos rfl]
      generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
      exact ⟨rfl, goIPath_append_left_cancel segA0 ((peelA0 hz s r (heq.symm ▸ hnn)).2.trans heq), rfl⟩
    · by_cases hA1 : a = ⟨E.extA1, .intoWire⟩
      · subst hA1
        have hsp : pBwd ha hz s' hs' rest' hnn' =
            ⟨⟨E.extB1, .intoNode⟩, E.hAmbB1, segA1', (peelWire E.core.wfG' s' rest' hw1').1, by simp [segA1', pathLen], (peelWire E.core.wfG' s' rest' hw1').2.symm,
             segA1, ⟨_, .wire hwA1, _, rfl, hNRA1⟩, bkEq_symm hWA1⟩ := by dsimp only [pBwd]; rw [dif_neg hNeA1A0, dif_pos rfl]
        dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
        intro tail hnn b s r hs heq
        have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) =
            ⟨⟨E.extB1, .intoNode⟩, E.hAmbB1, segA1, (peelA1 hz s r (heq.symm ▸ hnn)).1, by simp [segA1, pathLen], (peelA1 hz s r (heq.symm ▸ hnn)).2,
             segA1', ⟨_, .wire hw1', .nil _, rfl, hNRA1'⟩, hWA1⟩ := by dsimp only [pFwd]; rw [dif_neg hNeA1A0, dif_pos rfl]
        generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
        exact ⟨rfl, goIPath_append_left_cancel segA1 ((peelA1 hz s r (heq.symm ▸ hnn)).2.trans heq), rfl⟩
      · by_cases hB0 : a = ⟨E.extB0, .intoWire⟩
        · subst hB0
          have hsp : pBwd ha hz s' hs' rest' hnn' =
              ⟨⟨E.extA0, .intoNode⟩, E.hAmbA0, segB0', (peelWire E.core.wfG' s' rest' hw0'r).1, by simp [segB0', pathLen], (peelWire E.core.wfG' s' rest' hw0'r).2.symm,
               segB0, ⟨_, .wire hwB0r, _, rfl, hNRB0⟩, bkEq_symm hWB0⟩ := by dsimp only [pBwd]; rw [dif_neg hNeB0A0, dif_neg hNeB0A1, dif_pos rfl]
          dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
          intro tail hnn b s r hs heq
          have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) =
              ⟨⟨E.extA0, .intoNode⟩, E.hAmbA0, segB0, (peelB0 hz s r (heq.symm ▸ hnn)).1, by simp [segB0, pathLen], (peelB0 hz s r (heq.symm ▸ hnn)).2,
               segB0', ⟨_, .wire hw0'r, .nil _, rfl, hNRB0'⟩, hWB0⟩ := by dsimp only [pFwd]; rw [dif_neg hNeB0A0, dif_neg hNeB0A1, dif_pos rfl]
          generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
          exact ⟨rfl, goIPath_append_left_cancel segB0 ((peelB0 hz s r (heq.symm ▸ hnn)).2.trans heq), rfl⟩
        · by_cases hB1 : a = ⟨E.extB1, .intoWire⟩
          · subst hB1
            have hsp : pBwd ha hz s' hs' rest' hnn' =
                ⟨⟨E.extA1, .intoNode⟩, E.hAmbA1, segB1', (peelWire E.core.wfG' s' rest' hw1'r).1, by simp [segB1', pathLen], (peelWire E.core.wfG' s' rest' hw1'r).2.symm,
                 segB1, ⟨_, .wire hwB1r, _, rfl, hNRB1⟩, bkEq_symm hWB1⟩ := by dsimp only [pBwd]; rw [dif_neg hNeB1A0, dif_neg hNeB1A1, dif_neg hNeB1B0, dif_pos rfl]
            dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
            intro tail hnn b s r hs heq
            have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) =
                ⟨⟨E.extA1, .intoNode⟩, E.hAmbA1, segB1, (peelB1 hz s r (heq.symm ▸ hnn)).1, by simp [segB1, pathLen], (peelB1 hz s r (heq.symm ▸ hnn)).2,
                 segB1', ⟨_, .wire hw1'r, .nil _, rfl, hNRB1'⟩, hWB1⟩ := by dsimp only [pFwd]; rw [dif_neg hNeB1A0, dif_neg hNeB1A1, dif_neg hNeB1B0, dif_pos rfl]
            generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
            exact ⟨rfl, goIPath_append_left_cancel segB1 ((peelB1 hz s r (heq.symm ▸ hnn)).2.trans heq), rfl⟩
          · exact False.elim (by rcases hEntryG' ha s' hs' with h | h | h | h; exact hA0 h; exact hA1 h; exact hB0 h; exact hB1 h)

/-! #### Pattern 5: Loop Diagonal Annihilation (`Elim2LoopSpec`: `betaLoop` on `I = λx. x`, `dupAnnLoop`) -/

/-- Exact specification of loop-connected diagonal annihilation (e.g. `I M = (λx. x) M`,
    where `idA.aux0 —wLoop→ idA.aux1` is a direct wire!).
    Replaces the 9-step loop traversal by the single spliced wire
    `extB0 —(rev wB0 · rev wMid · wLoop · wMid · wB1)→ extB1`. -/
structure Elim2LoopSpec (G G' : GoIGraph) where
  core    : AmbCore G G'
  idA     : Nat
  idB     : Nat
  cA      : GoICell
  cB      : GoICell
  wLoop   : FWeight
  w       : FWeight
  wMid    : FWeight
  extB0   : Endpoint
  extB1   : Endpoint
  wB0     : FWeight
  wB1     : FWeight
  hAmbB0  : core.isAmb extB0 = true
  hAmbB1  : core.isAmb extB1 = true
  cwA0p   : BKWeight
  cwA1p   : BKWeight
  cwAp0   : BKWeight
  cwAp1   : BKWeight
  cwBp0   : BKWeight
  cwBp1   : BKWeight
  cwB0p   : BKWeight
  cwB1p   : BKWeight
  hcA0p   : cellStepWeight cA .aux0 .prin = some cwA0p
  hcA1p   : cellStepWeight cA .aux1 .prin = some cwA1p
  hcAp0   : cellStepWeight cA .prin .aux0 = some cwAp0
  hcAp1   : cellStepWeight cA .prin .aux1 = some cwAp1
  hcBp0   : cellStepWeight cB .prin .aux0 = some cwBp0
  hcBp1   : cellStepWeight cB .prin .aux1 = some cwBp1
  hcB0p   : cellStepWeight cB .aux0 .prin = some cwB0p
  hcB1p   : cellStepWeight cB .aux1 .prin = some cwB1p
  hMatch0 : BKEq (.cat cwA0p (.cat (.bk w) cwBp0)) (.bk wMid)
  hMatch1 : BKEq (.cat cwA1p (.cat (.bk w) cwBp1)) (.bk wMid)
  hZero01 : BKEq (.cat cwA0p (.cat (.bk w) cwBp1)) .zero
  hZero10 : BKEq (.cat cwA1p (.cat (.bk w) cwBp0)) .zero
  hLocN_G  : core.locNodesG = [(idA, cA), (idB, cB)]
  hLocN_G' : core.locNodesG' = []
  hLocW_G  : core.locWiresG =
    [⟨.node idA .aux0, .node idA .aux1, wLoop⟩,
     ⟨.node idA .prin, .node idB .prin, w⟩,
     ⟨.node idB .aux0, extB0, wB0⟩,
     ⟨.node idB .aux1, extB1, wB1⟩]
  hLocW_G' : core.locWiresG' =
    [⟨extB0, extB1, .cat (.rev wB0) (.cat (.rev wMid) (.cat wLoop (.cat wMid wB1)))⟩]

/-- Helper: 9-step loop-splice weight identity. -/
theorem bkEq_splice9 {w1 wMid1 wLoop wMid2 w2 : FWeight}
    {cw1 cw2 cw3 cw4 : BKWeight} {wA wB : FWeight}
    (h1 : BKEq (.cat cw1 (.cat (.bk wA) cw2)) (.bk wMid1))
    (h2 : BKEq (.cat cw3 (.cat (.bk wB) cw4)) (.bk wMid2)) :
    BKEq (.cat (.bk w1) (.cat cw1 (.cat (.bk wA) (.cat cw2
            (.cat (.bk wLoop) (.cat cw3 (.cat (.bk wB) (.cat cw4 (.cat (.bk w2) .id)))))))))
         (.cat (.bk (.cat w1 (.cat wMid1 (.cat wLoop (.cat wMid2 w2))))) .id) := by
  have hRight : BKEq (.cat cw3 (.cat (.bk wB) (.cat cw4 (.cat (.bk w2) .id)))) (.bk (.cat wMid2 w2)) := by
    have ha := bkEq_cat_congr (bkEq_refl cw4) (bkEq_id_right (.bk w2))
    have hb := bkEq_cat_congr (bkEq_refl (.bk wB)) ha
    have hc := bkEq_cat_congr (bkEq_refl cw3) (bkEq_trans hb (bkEq_symm (bkEq_cat_assoc (.bk wB) cw4 (.bk w2))))
    have hd := bkEq_trans hc (bkEq_symm (bkEq_cat_assoc cw3 (.cat (.bk wB) cw4) (.bk w2)))
    exact bkEq_trans hd (bkEq_trans (bkEq_cat_congr h2 (bkEq_refl _)) (bkEq_bk_cat wMid2 w2))
  have hTail : BKEq (.cat (.bk wLoop) (.cat cw3 (.cat (.bk wB) (.cat cw4 (.cat (.bk w2) .id)))))
                    (.bk (.cat wLoop (.cat wMid2 w2))) :=
    bkEq_trans (bkEq_cat_congr (bkEq_refl (.bk wLoop)) hRight) (bkEq_bk_cat wLoop (.cat wMid2 w2))
  have hLeft : BKEq (.cat cw1 (.cat (.bk wA) (.cat cw2 (.cat (.bk wLoop) (.cat cw3 (.cat (.bk wB) (.cat cw4 (.cat (.bk w2) .id))))))))
                    (.bk (.cat wMid1 (.cat wLoop (.cat wMid2 w2)))) := by
    have ha := bkEq_cat_congr (bkEq_refl cw2) hTail
    have hb := bkEq_cat_congr (bkEq_refl (.bk wA)) ha
    have hc := bkEq_cat_congr (bkEq_refl cw1) (bkEq_trans hb (bkEq_symm (bkEq_cat_assoc (.bk wA) cw2 _)))
    have hd := bkEq_trans hc (bkEq_symm (bkEq_cat_assoc cw1 (.cat (.bk wA) cw2) _))
    exact bkEq_trans hd (bkEq_trans (bkEq_cat_congr h1 (bkEq_refl _)) (bkEq_bk_cat wMid1 _))
  have hFull := bkEq_trans (bkEq_cat_congr (bkEq_refl (.bk w1)) hLeft) (bkEq_bk_cat w1 _)
  exact bkEq_trans hFull (bkEq_symm (bkEq_id_right _))

theorem bkEq_splice9_zero_second {w1 wLoop : FWeight}
    {cw1 cw2 cw3 cw4 : BKWeight} {wA wB : FWeight}
    (h2 : BKEq (.cat cw3 (.cat (.bk wB) cw4)) .zero) :
    BKEq (.cat (.bk w1) (.cat cw1 (.cat (.bk wA) (.cat cw2
            (.cat (.bk wLoop) (.cat cw3 (.cat (.bk wB) (.cat cw4 .id)))))))) .zero := by
  have hz : BKEq (.cat cw3 (.cat (.bk wB) (.cat cw4 .id))) .zero :=
    bkEq_trans (bkEq_cat_congr (bkEq_refl cw3) (bkEq_cat_congr (bkEq_refl (.bk wB)) (bkEq_id_right cw4))) h2
  have z1 := bkEq_trans (bkEq_cat_congr (bkEq_refl (.bk wLoop)) hz) (bkEq_zero_right _)
  have z2 := bkEq_trans (bkEq_cat_congr (bkEq_refl cw2) z1) (bkEq_zero_right _)
  have z3 := bkEq_trans (bkEq_cat_congr (bkEq_refl (.bk wA)) z2) (bkEq_zero_right _)
  have z4 := bkEq_trans (bkEq_cat_congr (bkEq_refl cw1) z3) (bkEq_zero_right _)
  exact bkEq_trans (bkEq_cat_congr (bkEq_refl (.bk w1)) z4) (bkEq_zero_right _)

def Elim2LoopSpec.toPatchKit {G G' : GoIGraph} (E : Elim2LoopSpec G G') : PatchKit G G' := by
  have hnA : HasNode G E.idA E.cA := by
    rw [HasNode, E.core.nodesG_eq, E.hLocN_G]; exact List.Mem.head _
  have hnB : HasNode G E.idB E.cB := by
    rw [HasNode, E.core.nodesG_eq, E.hLocN_G]; exact List.Mem.tail _ (List.Mem.head _)
  have hNotAmbA : ∀ p, E.core.isAmb (.node E.idA p) = false := fun p => by
    cases h : E.core.isAmb (.node E.idA p) with
    | false => rfl
    | true => exact False.elim (E.core.not_mem_badG_of_amb h
        (E.core.locIdsG _ _ (E.hLocN_G.symm ▸ List.Mem.head _)))
  have hNotAmbB : ∀ p, E.core.isAmb (.node E.idB p) = false := fun p => by
    cases h : E.core.isAmb (.node E.idB p) with
    | false => rfl
    | true => exact False.elim (E.core.not_mem_badG_of_amb h
        (E.core.locIdsG _ _ (E.hLocN_G.symm ▸ List.Mem.tail _ (List.Mem.head _))))
  have hNeB : E.extB0 ≠ E.extB1 := by
    have hnd := E.core.wfG'.2.2
    rw [E.core.wiresG'_eq, E.hLocW_G'] at hnd
    simp only [wireEndpoints, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    intro h; exact hnd.1 (Or.inl h)
  have hMatch0R : BKEq (.cat E.cwB0p (.cat (.bk (.rev E.w)) E.cwAp0)) (.bk (.rev E.wMid)) :=
    bkEq_rev_bridge_of_fwd E.hMatch0 (cellStepWeight_rev_eq E.hcA0p E.hcAp0) (cellStepWeight_rev_eq E.hcBp0 E.hcB0p)
  have hMatch1R : BKEq (.cat E.cwB1p (.cat (.bk (.rev E.w)) E.cwAp1)) (.bk (.rev E.wMid)) :=
    bkEq_rev_bridge_of_fwd E.hMatch1 (cellStepWeight_rev_eq E.hcA1p E.hcAp1) (cellStepWeight_rev_eq E.hcBp1 E.hcB1p)
  have hZero01R : BKEq (.cat E.cwB1p (.cat (.bk (.rev E.w)) E.cwAp0)) .zero :=
    bkEq_rev_zero_of_fwd E.hZero01 (cellStepWeight_rev_eq E.hcA0p E.hcAp0) (cellStepWeight_rev_eq E.hcBp1 E.hcB1p)
  have hZero10R : BKEq (.cat E.cwB0p (.cat (.bk (.rev E.w)) E.cwAp1)) .zero :=
    bkEq_rev_zero_of_fwd E.hZero10 (cellStepWeight_rev_eq E.hcA1p E.hcAp1) (cellStepWeight_rev_eq E.hcBp0 E.hcB0p)
  have hwL : HasWire G (.node E.idA .aux0) (.node E.idA .aux1) E.wLoop :=
    HasWire.of_mem (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.head _)
  have hwLr : HasWire G (.node E.idA .aux1) (.node E.idA .aux0) (.rev E.wLoop) :=
    HasWire.of_mem_rev (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.head _)
  have hwC : HasWire G (.node E.idA .prin) (.node E.idB .prin) E.w :=
    HasWire.of_mem (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.head _))
  have hwCr : HasWire G (.node E.idB .prin) (.node E.idA .prin) (.rev E.w) :=
    HasWire.of_mem_rev (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.head _))
  have hwB0 : HasWire G (.node E.idB .aux0) E.extB0 E.wB0 :=
    HasWire.of_mem (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwB0r : HasWire G E.extB0 (.node E.idB .aux0) (.rev E.wB0) :=
    HasWire.of_mem_rev (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwB1 : HasWire G (.node E.idB .aux1) E.extB1 E.wB1 :=
    HasWire.of_mem (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hwB1r : HasWire G E.extB1 (.node E.idB .aux1) (.rev E.wB1) :=
    HasWire.of_mem_rev (by rw [E.core.wiresG_eq, E.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  let wNew : FWeight := .cat (.rev E.wB0) (.cat (.rev E.wMid) (.cat E.wLoop (.cat E.wMid E.wB1)))
  have hwNew : HasWire G' E.extB0 E.extB1 wNew :=
    HasWire.of_mem (by rw [E.core.wiresG'_eq, E.hLocW_G']; exact List.Mem.head _)
  have hwNewr : HasWire G' E.extB1 E.extB0 (.rev wNew) :=
    HasWire.of_mem_rev (by rw [E.core.wiresG'_eq, E.hLocW_G']; exact List.Mem.head _)
  let seg01 : GoIPath G ⟨E.extB0, .intoWire⟩ ⟨E.extB1, .intoNode⟩ :=
    .cons (.wire hwB0r) (.cons (.cell hnB E.hcB0p) (.cons (.wire hwCr) (.cons (.cell hnA E.hcAp0)
      (.cons (.wire hwL) (.cons (.cell hnA E.hcA1p) (.cons (.wire hwC) (.cons (.cell hnB E.hcBp1)
        (.cons (.wire hwB1) (.nil _)))))))))
  let seg10 : GoIPath G ⟨E.extB1, .intoWire⟩ ⟨E.extB0, .intoNode⟩ :=
    .cons (.wire hwB1r) (.cons (.cell hnB E.hcB1p) (.cons (.wire hwCr) (.cons (.cell hnA E.hcAp1)
      (.cons (.wire hwLr) (.cons (.cell hnA E.hcA0p) (.cons (.wire hwC) (.cons (.cell hnB E.hcBp0)
        (.cons (.wire hwB0) (.nil _)))))))))
  let seg01' : GoIPath G' ⟨E.extB0, .intoWire⟩ ⟨E.extB1, .intoNode⟩ := .cons (.wire hwNew) (.nil _)
  let seg10' : GoIPath G' ⟨E.extB1, .intoWire⟩ ⟨E.extB0, .intoNode⟩ := .cons (.wire hwNewr) (.nil _)
  have hW01 : BKEq (pathWeight seg01') (pathWeight seg01) :=
    bkEq_symm (bkEq_splice9 hMatch0R E.hMatch1)
  have hW10 : BKEq (pathWeight seg10') (pathWeight seg10) := by
    have h9 := bkEq_splice9 (w1 := .rev E.wB1) (wLoop := .rev E.wLoop) (w2 := E.wB0) hMatch1R E.hMatch0
    have hRev : FEq (.rev wNew) (.cat (.rev E.wB1) (.cat (.rev E.wMid) (.cat (.rev E.wLoop) (.cat E.wMid E.wB0)))) := by
      dsimp only [wNew]
      have r1 := feq_rev_cat (.rev E.wB0) (.cat (.rev E.wMid) (.cat E.wLoop (.cat E.wMid E.wB1)))
      have r2 := feq_rev_cat (.rev E.wMid) (.cat E.wLoop (.cat E.wMid E.wB1))
      have r3 := feq_rev_cat E.wLoop (.cat E.wMid E.wB1)
      have r4 := feq_rev_cat E.wMid E.wB1
      have step1 := feq_trans r1 (feq_cat_congr r2 (feq_rev_rev E.wB0))
      have step2 := feq_trans step1 (feq_cat_congr (feq_cat_congr r3 (feq_rev_rev E.wMid)) (feq_refl E.wB0))
      have step3 := feq_trans step2 (feq_cat_congr (feq_cat_congr (feq_cat_congr r4 (feq_refl (.rev E.wLoop))) (feq_refl E.wMid)) (feq_refl E.wB0))
      -- Re-associate left-nested cat to right-nested cat
      have a1 := feq_cat_assoc (.cat (.cat (.rev E.wB1) (.rev E.wMid)) (.rev E.wLoop)) E.wMid E.wB0
      have a2 := feq_cat_assoc (.cat (.rev E.wB1) (.rev E.wMid)) (.rev E.wLoop) (.cat E.wMid E.wB0)
      have a3 := feq_cat_assoc (.rev E.wB1) (.rev E.wMid) (.cat (.rev E.wLoop) (.cat E.wMid E.wB0))
      exact feq_trans step3 (feq_trans a1 (feq_trans a2 a3))
    exact bkEq_trans (bkEq_cat_congr (bkEq_bk_congr hRev) (bkEq_refl _)) (bkEq_symm h9)
  have hNR0_G : isAmbStep E.core.remWires E.core.isAmb (GoIStep.wire hwB0r) = false :=
    E.core.locWire_not_rem_G (Or.inr ⟨_, E.hLocW_G.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl⟩)
  have hNR1_G : isAmbStep E.core.remWires E.core.isAmb (GoIStep.wire hwB1r) = false :=
    E.core.locWire_not_rem_G (Or.inr ⟨_, E.hLocW_G.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl⟩)
  have hNR0_G' : isAmbStep E.core.remWires E.core.isAmb (GoIStep.wire hwNew) = false :=
    E.core.locWire_not_rem_G' (Or.inl (E.hLocW_G'.symm ▸ List.Mem.head _))
  have hNR1_G' : isAmbStep E.core.remWires E.core.isAmb (GoIStep.wire hwNewr) = false :=
    E.core.locWire_not_rem_G' (Or.inr ⟨_, E.hLocW_G'.symm ▸ List.Mem.head _, rfl⟩)
  have hEntryG : ∀ {a b} (ha : E.core.isAmb a.ep = true) (s : GoIStep G a b)
      (hs : isAmbStep E.core.remWires E.core.isAmb s = false),
      a = ⟨E.extB0, .intoWire⟩ ∨ a = ⟨E.extB1, .intoWire⟩ := by
    intro a b ha s hs
    rcases E.core.patchEntry_is_locWire_G ha s hs with ⟨u, v, w, rfl, rfl, hloc⟩
    dsimp only at ha; rw [E.hLocW_G] at hloc
    rcases hloc with hm | ⟨w', hm, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · injection h with hsrc; rw [hsrc, hNotAmbA] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hNotAmbA] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hNotAmbB] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hNotAmbB] at ha; cases ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h
      · injection h with _ hdst; rw [hdst, hNotAmbA] at ha; cases ha
      · injection h with _ hdst; rw [hdst, hNotAmbB] at ha; cases ha
      · injection h with _ hdst; exact Or.inl (by rw [hdst])
      · injection h with _ hdst; exact Or.inr (by rw [hdst])
  have hEntryG' : ∀ {a b'} (ha : E.core.isAmb a.ep = true) (s' : GoIStep G' a b')
      (hs' : isAmbStep E.core.remWires E.core.isAmb s' = false),
      a = ⟨E.extB0, .intoWire⟩ ∨ a = ⟨E.extB1, .intoWire⟩ := by
    intro a b' ha s' hs'
    rcases E.core.patchEntry_is_locWire_G' ha s' hs' with ⟨u, v, w, rfl, rfl, hloc⟩
    rw [E.hLocW_G'] at hloc
    rcases hloc with hm | ⟨w', hm, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      injection hm with hsrc; exact Or.inl (by rw [hsrc])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      injection hm with _ hdst; exact Or.inr (by rw [hdst])
  let peel01 : ∀ {b z}, E.core.isAmb z.ep = true →
      (s : GoIStep G ⟨E.extB0, .intoWire⟩ b) → (rest : GoIPath G b z) →
      IsNonNull (pathWeight (.cons s rest)) →
      Σ' (t : GoIPath G ⟨E.extB1, .intoNode⟩ z), seg01.append t = .cons s rest :=
    fun hz s rest hnn =>
      let r1 := peelWire E.core.wfG s rest hwB0r
      let r2 := peelCellExact E.core.wfG hnB E.hcB0p (cellStepWeight_aux_uniq E.cB .aux0 (Or.inl rfl)) (hNotAmbB .aux0) hz r1.1
      let r3 := peelWirePath E.core.wfG (hNotAmbB .prin) hz r2.1 hwCr
      match peelCellBin E.core.wfG hnA E.hcAp0 E.hcAp1 (hNotAmbA .prin) hz r3.1 with
      | .inr r4 =>
          False.elim (by
            let pref : GoIPath G ⟨E.extB0, .intoWire⟩ ⟨.node E.idA .aux1, .intoWire⟩ :=
              .cons (.wire hwB0r) (.cons (.cell hnB E.hcB0p) (.cons (.wire hwCr) (.cons (.cell hnA E.hcAp1) (.nil _))))
            have heq : pref.append r4.1 = .cons s rest := by
              show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r4.1))) = _
              rw [← r4.2, ← r3.2, ← r2.2, ← r1.2]
            exact not_nonNull_of_prefix_zero pref r4.1 (bkEq_splice5_zero hZero10R) (heq.symm ▸ hnn))
      | .inl r4 =>
          let r5 := peelWirePath E.core.wfG (hNotAmbA .aux0) hz r4.1 hwL
          let r6 := peelCellExact E.core.wfG hnA E.hcA1p (cellStepWeight_aux_uniq E.cA .aux1 (Or.inr rfl)) (hNotAmbA .aux1) hz r5.1
          let r7 := peelWirePath E.core.wfG (hNotAmbA .prin) hz r6.1 hwC
          match peelCellBin E.core.wfG hnB E.hcBp0 E.hcBp1 (hNotAmbB .prin) hz r7.1 with
          | .inl r8 =>
              False.elim (by
                let pref : GoIPath G ⟨E.extB0, .intoWire⟩ ⟨.node E.idB .aux0, .intoWire⟩ :=
                  .cons (.wire hwB0r) (.cons (.cell hnB E.hcB0p) (.cons (.wire hwCr) (.cons (.cell hnA E.hcAp0)
                    (.cons (.wire hwL) (.cons (.cell hnA E.hcA1p) (.cons (.wire hwC) (.cons (.cell hnB E.hcBp0) (.nil _))))))))
                have heq : pref.append r8.1 = .cons s rest := by
                  show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r8.1))))))) = _
                  rw [← r8.2, ← r7.2, ← r6.2, ← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]
                exact not_nonNull_of_prefix_zero pref r8.1 (bkEq_splice9_zero_second E.hZero10) (heq.symm ▸ hnn))
          | .inr r8 =>
              let r9 := peelWirePath E.core.wfG (hNotAmbB .aux1) hz r8.1 hwB1
              ⟨r9.1, by
                show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r9.1)))))))) = _
                rw [← r9.2, ← r8.2, ← r7.2, ← r6.2, ← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let peel10 : ∀ {b z}, E.core.isAmb z.ep = true →
      (s : GoIStep G ⟨E.extB1, .intoWire⟩ b) → (rest : GoIPath G b z) →
      IsNonNull (pathWeight (.cons s rest)) →
      Σ' (t : GoIPath G ⟨E.extB0, .intoNode⟩ z), seg10.append t = .cons s rest :=
    fun hz s rest hnn =>
      let r1 := peelWire E.core.wfG s rest hwB1r
      let r2 := peelCellExact E.core.wfG hnB E.hcB1p (cellStepWeight_aux_uniq E.cB .aux1 (Or.inr rfl)) (hNotAmbB .aux1) hz r1.1
      let r3 := peelWirePath E.core.wfG (hNotAmbB .prin) hz r2.1 hwCr
      match peelCellBin E.core.wfG hnA E.hcAp0 E.hcAp1 (hNotAmbA .prin) hz r3.1 with
      | .inl r4 =>
          False.elim (by
            let pref : GoIPath G ⟨E.extB1, .intoWire⟩ ⟨.node E.idA .aux0, .intoWire⟩ :=
              .cons (.wire hwB1r) (.cons (.cell hnB E.hcB1p) (.cons (.wire hwCr) (.cons (.cell hnA E.hcAp0) (.nil _))))
            have heq : pref.append r4.1 = .cons s rest := by
              show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r4.1))) = _
              rw [← r4.2, ← r3.2, ← r2.2, ← r1.2]
            exact not_nonNull_of_prefix_zero pref r4.1 (bkEq_splice5_zero hZero01R) (heq.symm ▸ hnn))
      | .inr r4 =>
          let r5 := peelWirePath E.core.wfG (hNotAmbA .aux1) hz r4.1 hwLr
          let r6 := peelCellExact E.core.wfG hnA E.hcA0p (cellStepWeight_aux_uniq E.cA .aux0 (Or.inl rfl)) (hNotAmbA .aux0) hz r5.1
          let r7 := peelWirePath E.core.wfG (hNotAmbA .prin) hz r6.1 hwC
          match peelCellBin E.core.wfG hnB E.hcBp0 E.hcBp1 (hNotAmbB .prin) hz r7.1 with
          | .inr r8 =>
              False.elim (by
                let pref : GoIPath G ⟨E.extB1, .intoWire⟩ ⟨.node E.idB .aux1, .intoWire⟩ :=
                  .cons (.wire hwB1r) (.cons (.cell hnB E.hcB1p) (.cons (.wire hwCr) (.cons (.cell hnA E.hcAp1)
                    (.cons (.wire hwLr) (.cons (.cell hnA E.hcA0p) (.cons (.wire hwC) (.cons (.cell hnB E.hcBp1) (.nil _))))))))
                have heq : pref.append r8.1 = .cons s rest := by
                  show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r8.1))))))) = _
                  rw [← r8.2, ← r7.2, ← r6.2, ← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]
                exact not_nonNull_of_prefix_zero pref r8.1 (bkEq_splice9_zero_second E.hZero01) (heq.symm ▸ hnn))
          | .inl r8 =>
              let r9 := peelWirePath E.core.wfG (hNotAmbB .aux0) hz r8.1 hwB0
              ⟨r9.1, by
                show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r9.1)))))))) = _
                rw [← r9.2, ← r8.2, ← r7.2, ← r6.2, ← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let pFwd : ∀ {a b z}, E.core.isAmb a.ep = true → E.core.isAmb z.ep = true →
      (s : GoIStep G a b) → isAmbStep E.core.remWires E.core.isAmb s = false →
      (rest : GoIPath G b z) → IsNonNull (pathWeight (.cons s rest)) →
      PatchSplit G G' E.core.isAmb (fun {_ _} s' => isAmbStep E.core.remWires E.core.isAmb s') a z (.cons s rest) :=
    fun {a b z} ha hz s hs rest hnn =>
      if h0 : a = ⟨E.extB0, .intoWire⟩ then
        match a, h0, s, rest, hnn with
        | _, rfl, s, rest, hnn =>
          let r := peel01 hz s rest hnn
          ⟨⟨E.extB1, .intoNode⟩, E.hAmbB1, seg01, r.1, by simp [seg01, pathLen], r.2,
           seg01', ⟨_, .wire hwNew, .nil _, rfl, hNR0_G'⟩, hW01⟩
      else if h1 : a = ⟨E.extB1, .intoWire⟩ then
        match a, h1, s, rest, hnn with
        | _, rfl, s, rest, hnn =>
          let r := peel10 hz s rest hnn
          ⟨⟨E.extB0, .intoNode⟩, E.hAmbB0, seg10, r.1, by simp [seg10, pathLen], r.2,
           seg10', ⟨_, .wire hwNewr, .nil _, rfl, hNR1_G'⟩, hW10⟩
      else
        False.elim (by rcases hEntryG ha s hs with h | h; exact h0 h; exact h1 h)
  let pBwd : ∀ {a b' z}, E.core.isAmb a.ep = true → E.core.isAmb z.ep = true →
      (s' : GoIStep G' a b') → isAmbStep E.core.remWires E.core.isAmb s' = false →
      (rest' : GoIPath G' b' z) → IsNonNull (pathWeight (.cons s' rest')) →
      PatchSplit G' G E.core.isAmb (fun {_ _} s => isAmbStep E.core.remWires E.core.isAmb s) a z (.cons s' rest') :=
    fun {a b' z} ha hz s' hs' rest' _ =>
      if h0 : a = ⟨E.extB0, .intoWire⟩ then
        match a, h0, s', rest' with
        | _, rfl, s', rest' =>
          let r := peelWire E.core.wfG' s' rest' hwNew
          ⟨⟨E.extB1, .intoNode⟩, E.hAmbB1, seg01', r.1, by simp [seg01', pathLen], r.2.symm,
           seg01, ⟨_, .wire hwB0r, _, rfl, hNR0_G⟩, bkEq_symm hW01⟩
      else if h1 : a = ⟨E.extB1, .intoWire⟩ then
        match a, h1, s', rest' with
        | _, rfl, s', rest' =>
          let r := peelWire E.core.wfG' s' rest' hwNewr
          ⟨⟨E.extB0, .intoNode⟩, E.hAmbB0, seg10', r.1, by simp [seg10', pathLen], r.2.symm,
           seg10, ⟨_, .wire hwB1r, _, rfl, hNR1_G⟩, bkEq_symm hW10⟩
      else
        False.elim (by rcases hEntryG' ha s' hs' with h | h; exact h0 h; exact h1 h)
  have hNe10 : (⟨E.extB1, .intoWire⟩ : OrientedEnd) ≠ ⟨E.extB0, .intoWire⟩ := fun h => by injection h with he; exact hNeB he.symm
  refine E.core.toPatchKit pFwd pBwd ?_ ?_
  · intro a b z ha hz s hs rest hnn
    by_cases h0 : a = ⟨E.extB0, .intoWire⟩
    · subst h0
      have hsp : pFwd ha hz s hs rest hnn =
          ⟨⟨E.extB1, .intoNode⟩, E.hAmbB1, seg01, (peel01 hz s rest hnn).1, by simp [seg01, pathLen], (peel01 hz s rest hnn).2,
           seg01', ⟨_, .wire hwNew, .nil _, rfl, hNR0_G'⟩, hW01⟩ := by dsimp only [pFwd]; rw [dif_pos rfl]
      dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
      intro tail' hnn' b' s' r' hs' heq
      have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') =
          ⟨⟨E.extB1, .intoNode⟩, E.hAmbB1, seg01', (peelWire E.core.wfG' s' r' hwNew).1, by simp [seg01', pathLen], (peelWire E.core.wfG' s' r' hwNew).2.symm,
           seg01, ⟨_, .wire hwB0r, _, rfl, hNR0_G⟩, bkEq_symm hW01⟩ := by dsimp only [pBwd]; rw [dif_pos rfl]
      generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
      exact ⟨rfl, goIPath_append_left_cancel seg01' ((peelWire E.core.wfG' s' r' hwNew).2.symm.trans heq), rfl⟩
    · by_cases h1 : a = ⟨E.extB1, .intoWire⟩
      · subst h1
        have hsp : pFwd ha hz s hs rest hnn =
            ⟨⟨E.extB0, .intoNode⟩, E.hAmbB0, seg10, (peel10 hz s rest hnn).1, by simp [seg10, pathLen], (peel10 hz s rest hnn).2,
             seg10', ⟨_, .wire hwNewr, .nil _, rfl, hNR1_G'⟩, hW10⟩ := by dsimp only [pFwd]; rw [dif_neg hNe10, dif_pos rfl]
        dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
        intro tail' hnn' b' s' r' hs' heq
        have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') =
            ⟨⟨E.extB0, .intoNode⟩, E.hAmbB0, seg10', (peelWire E.core.wfG' s' r' hwNewr).1, by simp [seg10', pathLen], (peelWire E.core.wfG' s' r' hwNewr).2.symm,
             seg10, ⟨_, .wire hwB1r, _, rfl, hNR1_G⟩, bkEq_symm hW10⟩ := by dsimp only [pBwd]; rw [dif_neg hNe10, dif_pos rfl]
        generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
        exact ⟨rfl, goIPath_append_left_cancel seg10' ((peelWire E.core.wfG' s' r' hwNewr).2.symm.trans heq), rfl⟩
      · exact False.elim (by rcases hEntryG ha s hs with h | h; exact h0 h; exact h1 h)
  · intro a b' z ha hz s' hs' rest' hnn'
    by_cases h0 : a = ⟨E.extB0, .intoWire⟩
    · subst h0
      have hsp : pBwd ha hz s' hs' rest' hnn' =
          ⟨⟨E.extB1, .intoNode⟩, E.hAmbB1, seg01', (peelWire E.core.wfG' s' rest' hwNew).1, by simp [seg01', pathLen], (peelWire E.core.wfG' s' rest' hwNew).2.symm,
           seg01, ⟨_, .wire hwB0r, _, rfl, hNR0_G⟩, bkEq_symm hW01⟩ := by dsimp only [pBwd]; rw [dif_pos rfl]
      dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
      intro tail hnn b s r hs heq
      have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) =
          ⟨⟨E.extB1, .intoNode⟩, E.hAmbB1, seg01, (peel01 hz s r (heq.symm ▸ hnn)).1, by simp [seg01, pathLen], (peel01 hz s r (heq.symm ▸ hnn)).2,
           seg01', ⟨_, .wire hwNew, .nil _, rfl, hNR0_G'⟩, hW01⟩ := by dsimp only [pFwd]; rw [dif_pos rfl]
      generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
      exact ⟨rfl, goIPath_append_left_cancel seg01 ((peel01 hz s r (heq.symm ▸ hnn)).2.trans heq), rfl⟩
    · by_cases h1 : a = ⟨E.extB1, .intoWire⟩
      · subst h1
        have hsp : pBwd ha hz s' hs' rest' hnn' =
            ⟨⟨E.extB0, .intoNode⟩, E.hAmbB0, seg10', (peelWire E.core.wfG' s' rest' hwNewr).1, by simp [seg10', pathLen], (peelWire E.core.wfG' s' rest' hwNewr).2.symm,
             seg10, ⟨_, .wire hwB1r, _, rfl, hNR1_G⟩, bkEq_symm hW10⟩ := by dsimp only [pBwd]; rw [dif_neg hNe10, dif_pos rfl]
        dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
        intro tail hnn b s r hs heq
        have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) =
            ⟨⟨E.extB0, .intoNode⟩, E.hAmbB0, seg10, (peel10 hz s r (heq.symm ▸ hnn)).1, by simp [seg10, pathLen], (peel10 hz s r (heq.symm ▸ hnn)).2,
             seg10', ⟨_, .wire hwNewr, .nil _, rfl, hNR1_G'⟩, hW10⟩ := by dsimp only [pFwd]; rw [dif_neg hNe10, dif_pos rfl]
        generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
        exact ⟨rfl, goIPath_append_left_cancel seg10 ((peel10 hz s r (heq.symm ▸ hnn)).2.trans heq), rfl⟩
      · exact False.elim (by rcases hEntryG' ha s' hs' with h | h; exact h0 h; exact h1 h)

/-! #### Pattern 6: Universal 4-Way Crossbar Commutation (`Crossbar4Spec`: `dupComm`, `dupApp`, `dupLam`) -/

/-- Helper: 5-step segment weight expression `w1 · cw1 · wM · cw2 · w2 · id`. -/
def w5 (w1 : FWeight) (cw1 : BKWeight) (wM : FWeight) (cw2 : BKWeight) (w2 : FWeight) : BKWeight :=
  .cat (.bk w1) (.cat cw1 (.cat (.bk wM) (.cat cw2 (.cat (.bk w2) .id))))

theorem bkEq_rev_w5 (w1 : FWeight) (cw1 : BKWeight) (wM : FWeight) (cw2 : BKWeight) (w2 : FWeight) :
    BKEq (.rev (w5 w1 cw1 wM cw2 w2))
         (w5 (.rev w2) (.rev cw2) (.rev wM) (.rev cw1) (.rev w1)) := by
  dsimp only [w5]
  have h0 : BKEq (.cat (.bk w2) .id) (.bk w2) := bkEq_id_right _
  have hA : BKEq (.cat (.bk w1) (.cat cw1 (.cat (.bk wM) (.cat cw2 (.cat (.bk w2) .id)))))
                 (.cat (.bk w1) (.cat cw1 (.cat (.bk wM) (.cat cw2 (.bk w2))))) :=
    bkEq_cat_congr (bkEq_refl _) (bkEq_cat_congr (bkEq_refl _) (bkEq_cat_congr (bkEq_refl _) (bkEq_cat_congr (bkEq_refl _) h0)))
  have hR1 := bkEq_rev_cat (.bk w1) (.cat cw1 (.cat (.bk wM) (.cat cw2 (.bk w2))))
  have hR2 := bkEq_rev_cat cw1 (.cat (.bk wM) (.cat cw2 (.bk w2)))
  have hR3 := bkEq_rev_cat (.bk wM) (.cat cw2 (.bk w2))
  have hR4 := bkEq_rev_cat cw2 (.bk w2)
  have hStep : BKEq (.rev (.cat (.bk w1) (.cat cw1 (.cat (.bk wM) (.cat cw2 (.bk w2))))))
                    (.cat (.cat (.cat (.cat (.bk (.rev w2)) (.rev cw2)) (.bk (.rev wM))) (.rev cw1)) (.bk (.rev w1))) := by
    have s1 := bkEq_trans hR1 (bkEq_cat_congr hR2 (bkEq_bk_rev w1))
    have s2 := bkEq_trans s1 (bkEq_cat_congr (bkEq_cat_congr hR3 (bkEq_refl _)) (bkEq_refl _))
    have s3 := bkEq_trans s2 (bkEq_cat_congr (bkEq_cat_congr (bkEq_cat_congr hR4 (bkEq_bk_rev wM)) (bkEq_refl _)) (bkEq_refl _))
    exact bkEq_trans s3 (bkEq_cat_congr (bkEq_cat_congr (bkEq_cat_congr (bkEq_cat_congr (bkEq_bk_rev w2) (bkEq_refl _)) (bkEq_refl _)) (bkEq_refl _)) (bkEq_refl _))
  have hAssoc : BKEq (.cat (.cat (.cat (.cat (.bk (.rev w2)) (.rev cw2)) (.bk (.rev wM))) (.rev cw1)) (.bk (.rev w1)))
                     (.cat (.bk (.rev w2)) (.cat (.rev cw2) (.cat (.bk (.rev wM)) (.cat (.rev cw1) (.bk (.rev w1)))))) := by
    have a1 := bkEq_cat_assoc (.cat (.cat (.bk (.rev w2)) (.rev cw2)) (.bk (.rev wM))) (.rev cw1) (.bk (.rev w1))
    have a2 := bkEq_cat_assoc (.cat (.bk (.rev w2)) (.rev cw2)) (.bk (.rev wM)) (.cat (.rev cw1) (.bk (.rev w1)))
    have a3 := bkEq_cat_assoc (.bk (.rev w2)) (.rev cw2) (.cat (.bk (.rev wM)) (.cat (.rev cw1) (.bk (.rev w1))))
    exact bkEq_trans a1 (bkEq_trans a2 a3)
  have hTail : BKEq (.cat (.bk (.rev w2)) (.cat (.rev cw2) (.cat (.bk (.rev wM)) (.cat (.rev cw1) (.bk (.rev w1))))))
                    (.cat (.bk (.rev w2)) (.cat (.rev cw2) (.cat (.bk (.rev wM)) (.cat (.rev cw1) (.cat (.bk (.rev w1)) .id))))) :=
    bkEq_cat_congr (bkEq_refl _) (bkEq_cat_congr (bkEq_refl _) (bkEq_cat_congr (bkEq_refl _) (bkEq_cat_congr (bkEq_refl _) (bkEq_symm (bkEq_id_right _)))))
  exact bkEq_trans (bkEq_rev_congr hA) (bkEq_trans hStep (bkEq_trans hAssoc hTail))

theorem bkEq_w5_rev_of_fwd
    {w1' wM' w2' w1 wM w2 : FWeight}
    {cwC cwD cwA cwB cwCr cwDr cwAr cwBr : BKWeight}
    (hFwd : BKEq (w5 w1' cwC wM' cwD w2') (w5 w1 cwA wM cwB w2))
    (hCr : BKEq cwCr (.rev cwC)) (hDr : BKEq cwDr (.rev cwD))
    (hAr : BKEq cwAr (.rev cwA)) (hBr : BKEq cwBr (.rev cwB)) :
    BKEq (w5 (.rev w2') cwDr (.rev wM') cwCr (.rev w1'))
         (w5 (.rev w2)  cwBr (.rev wM)  cwAr (.rev w1)) := by
  have hL : BKEq (w5 (.rev w2') cwDr (.rev wM') cwCr (.rev w1'))
                 (.rev (w5 w1' cwC wM' cwD w2')) :=
    bkEq_trans
      (bkEq_cat_congr (bkEq_refl _) (bkEq_cat_congr hDr (bkEq_cat_congr (bkEq_refl _) (bkEq_cat_congr hCr (bkEq_refl _)))))
      (bkEq_symm (bkEq_rev_w5 w1' cwC wM' cwD w2'))
  have hR : BKEq (.rev (w5 w1 cwA wM cwB w2))
                 (w5 (.rev w2) cwBr (.rev wM) cwAr (.rev w1)) :=
    bkEq_trans
      (bkEq_rev_w5 w1 cwA wM cwB w2)
      (bkEq_cat_congr (bkEq_refl _) (bkEq_cat_congr (bkEq_symm hBr) (bkEq_cat_congr (bkEq_refl _) (bkEq_cat_congr (bkEq_symm hAr) (bkEq_refl _)))))
  exact bkEq_trans hL (bkEq_trans (bkEq_rev_congr hFwd) hR)

/-- Exact specification of ANY 4-way crossbar commutation rule (`dupComm`, `dupApp`, `dupLam`):
    replaces `idA —w→ idB` with the 2×2 crossbar `(idC0, idC1) × (idD0, idD1)`,
    preserving ALL 8 directional 5-step path weights! -/
structure Crossbar4Spec (G G' : GoIGraph) where
  core : AmbCore G G'
  idA : Nat
  idB : Nat
  cA : GoICell
  cB : GoICell
  idC0 : Nat
  idC1 : Nat
  idD0 : Nat
  idD1 : Nat
  cC0 : GoICell
  cC1 : GoICell
  cD0 : GoICell
  cD1 : GoICell
  extA0 : Endpoint
  extA1 : Endpoint
  extB0 : Endpoint
  extB1 : Endpoint
  hAmbA0 : core.isAmb extA0 = true
  hAmbA1 : core.isAmb extA1 = true
  hAmbB0 : core.isAmb extB0 = true
  hAmbB1 : core.isAmb extB1 = true
  wA0 : FWeight
  wA1 : FWeight
  w : FWeight
  wB0 : FWeight
  wB1 : FWeight
  wA0' : FWeight
  wA1' : FWeight
  wB0' : FWeight
  wB1' : FWeight
  w00 : FWeight
  w01 : FWeight
  w10 : FWeight
  w11 : FWeight
  -- Cell transitions in `G`
  cwA0p : BKWeight
  cwA1p : BKWeight
  cwAp0 : BKWeight
  cwAp1 : BKWeight
  cwBp0 : BKWeight
  cwBp1 : BKWeight
  cwB0p : BKWeight
  cwB1p : BKWeight
  hcA0p : cellStepWeight cA .aux0 .prin = some cwA0p
  hcA1p : cellStepWeight cA .aux1 .prin = some cwA1p
  hcAp0 : cellStepWeight cA .prin .aux0 = some cwAp0
  hcAp1 : cellStepWeight cA .prin .aux1 = some cwAp1
  hcBp0 : cellStepWeight cB .prin .aux0 = some cwBp0
  hcBp1 : cellStepWeight cB .prin .aux1 = some cwBp1
  hcB0p : cellStepWeight cB .aux0 .prin = some cwB0p
  hcB1p : cellStepWeight cB .aux1 .prin = some cwB1p
  -- Cell transitions in `G'`
  cwC0p0 : BKWeight
  cwC0p1 : BKWeight
  cwC00p : BKWeight
  cwC01p : BKWeight
  cwC1p0 : BKWeight
  cwC1p1 : BKWeight
  cwC10p : BKWeight
  cwC11p : BKWeight
  cwD00p : BKWeight
  cwD01p : BKWeight
  cwD0p0 : BKWeight
  cwD0p1 : BKWeight
  cwD10p : BKWeight
  cwD11p : BKWeight
  cwD1p0 : BKWeight
  cwD1p1 : BKWeight
  hcC0p0 : cellStepWeight cC0 .prin .aux0 = some cwC0p0
  hcC0p1 : cellStepWeight cC0 .prin .aux1 = some cwC0p1
  hcC00p : cellStepWeight cC0 .aux0 .prin = some cwC00p
  hcC01p : cellStepWeight cC0 .aux1 .prin = some cwC01p
  hcC1p0 : cellStepWeight cC1 .prin .aux0 = some cwC1p0
  hcC1p1 : cellStepWeight cC1 .prin .aux1 = some cwC1p1
  hcC10p : cellStepWeight cC1 .aux0 .prin = some cwC10p
  hcC11p : cellStepWeight cC1 .aux1 .prin = some cwC11p
  hcD00p : cellStepWeight cD0 .aux0 .prin = some cwD00p
  hcD01p : cellStepWeight cD0 .aux1 .prin = some cwD01p
  hcD0p0 : cellStepWeight cD0 .prin .aux0 = some cwD0p0
  hcD0p1 : cellStepWeight cD0 .prin .aux1 = some cwD0p1
  hcD10p : cellStepWeight cD1 .aux0 .prin = some cwD10p
  hcD11p : cellStepWeight cD1 .aux1 .prin = some cwD11p
  hcD1p0 : cellStepWeight cD1 .prin .aux0 = some cwD1p0
  hcD1p1 : cellStepWeight cD1 .prin .aux1 = some cwD1p1
  -- Forward 5-step weight equalities (reverse 4 equalities derived automatically!)
  hW00 : BKEq (w5 wA0' cwC0p0 w00 cwD00p wB0') (w5 wA0 cwA0p w cwBp0 wB0)
  hW01 : BKEq (w5 wA0' cwC0p1 w01 cwD10p wB1') (w5 wA0 cwA0p w cwBp1 wB1)
  hW10 : BKEq (w5 wA1' cwC1p0 w10 cwD01p wB0') (w5 wA1 cwA1p w cwBp0 wB0)
  hW11 : BKEq (w5 wA1' cwC1p1 w11 cwD11p wB1') (w5 wA1 cwA1p w cwBp1 wB1)
  -- Local graph patch equations
  hLocN_G  : core.locNodesG = [(idA, cA), (idB, cB)]
  hLocN_G' : core.locNodesG' = [(idC0, cC0), (idC1, cC1), (idD0, cD0), (idD1, cD1)]
  hLocW_G  : core.locWiresG =
    [⟨extA0, .node idA .aux0, wA0⟩, ⟨extA1, .node idA .aux1, wA1⟩,
     ⟨.node idA .prin, .node idB .prin, w⟩,
     ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩]
  hLocW_G' : core.locWiresG' =
    [⟨extA0, .node idC0 .prin, wA0'⟩, ⟨extA1, .node idC1 .prin, wA1'⟩,
     ⟨.node idD0 .prin, extB0, wB0'⟩, ⟨.node idD1 .prin, extB1, wB1'⟩,
     ⟨.node idC0 .aux0, .node idD0 .aux0, w00⟩, ⟨.node idC0 .aux1, .node idD1 .aux0, w01⟩,
     ⟨.node idC1 .aux0, .node idD0 .aux1, w10⟩, ⟨.node idC1 .aux1, .node idD1 .aux1, w11⟩]

def Crossbar4Spec.toPatchKit {G G' : GoIGraph} (X : Crossbar4Spec G G') : PatchKit G G' := by
  have hnA : HasNode G X.idA X.cA := by rw [HasNode, X.core.nodesG_eq, X.hLocN_G]; exact List.Mem.head _
  have hnB : HasNode G X.idB X.cB := by rw [HasNode, X.core.nodesG_eq, X.hLocN_G]; exact List.Mem.tail _ (List.Mem.head _)
  have hnC0 : HasNode G' X.idC0 X.cC0 := by rw [HasNode, X.core.nodesG'_eq, X.hLocN_G']; exact List.Mem.head _
  have hnC1 : HasNode G' X.idC1 X.cC1 := by rw [HasNode, X.core.nodesG'_eq, X.hLocN_G']; exact List.Mem.tail _ (List.Mem.head _)
  have hnD0 : HasNode G' X.idD0 X.cD0 := by rw [HasNode, X.core.nodesG'_eq, X.hLocN_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hnD1 : HasNode G' X.idD1 X.cD1 := by rw [HasNode, X.core.nodesG'_eq, X.hLocN_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hNotAmbG : ∀ nid c p, (nid, c) ∈ X.core.locNodesG → X.core.isAmb (.node nid p) = false := fun nid c p hm => by
    cases h : X.core.isAmb (.node nid p) with
    | false => rfl
    | true => exact False.elim (X.core.not_mem_badG_of_amb h (X.core.locIdsG _ _ hm))
  have hNotAmbG' : ∀ nid c p, (nid, c) ∈ X.core.locNodesG' → X.core.isAmb (.node nid p) = false := fun nid c p hm => by
    cases h : X.core.isAmb (.node nid p) with
    | false => rfl
    | true => exact False.elim (X.core.not_mem_badG'_of_amb h (X.core.locIdsG' _ _ hm))
  have hNA  : ∀ p, X.core.isAmb (.node X.idA p)  = false := fun p => hNotAmbG _ _ p (X.hLocN_G.symm ▸ List.Mem.head _)
  have hNB  : ∀ p, X.core.isAmb (.node X.idB p)  = false := fun p => hNotAmbG _ _ p (X.hLocN_G.symm ▸ List.Mem.tail _ (List.Mem.head _))
  have hNC0 : ∀ p, X.core.isAmb (.node X.idC0 p) = false := fun p => hNotAmbG' _ _ p (X.hLocN_G'.symm ▸ List.Mem.head _)
  have hNC1 : ∀ p, X.core.isAmb (.node X.idC1 p) = false := fun p => hNotAmbG' _ _ p (X.hLocN_G'.symm ▸ List.Mem.tail _ (List.Mem.head _))
  have hND0 : ∀ p, X.core.isAmb (.node X.idD0 p) = false := fun p => hNotAmbG' _ _ p (X.hLocN_G'.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hND1 : ∀ p, X.core.isAmb (.node X.idD1 p) = false := fun p => hNotAmbG' _ _ p (X.hLocN_G'.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  -- Pairwise distinctness of `extA0, extA1, extB0, extB1` from `wfG.2.2`
  have hDist : X.extA0 ≠ X.extA1 ∧ X.extA0 ≠ X.extB0 ∧ X.extA0 ≠ X.extB1 ∧
               X.extA1 ≠ X.extB0 ∧ X.extA1 ≠ X.extB1 ∧ X.extB0 ≠ X.extB1 := by
    have hnd := X.core.wfG.2.2
    rw [X.core.wiresG_eq, X.hLocW_G] at hnd
    simp only [wireEndpoints, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    refine ⟨fun h => hnd.1 (Or.inr (Or.inl h)),
            fun h => hnd.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
            fun h => hnd.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))),
            fun h => hnd.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
            fun h => hnd.2.2.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
            fun h => hnd.2.2.2.2.2.2.2.1 (Or.inr (Or.inl h))⟩
  -- Local wires in `G`
  have hwA0 : HasWire G X.extA0 (.node X.idA .aux0) X.wA0 := HasWire.of_mem (by rw [X.core.wiresG_eq, X.hLocW_G]; exact List.Mem.head _)
  have hwA0r : HasWire G (.node X.idA .aux0) X.extA0 (.rev X.wA0) := HasWire.of_mem_rev (by rw [X.core.wiresG_eq, X.hLocW_G]; exact List.Mem.head _)
  have hwA1 : HasWire G X.extA1 (.node X.idA .aux1) X.wA1 := HasWire.of_mem (by rw [X.core.wiresG_eq, X.hLocW_G]; exact List.Mem.tail _ (List.Mem.head _))
  have hwA1r : HasWire G (.node X.idA .aux1) X.extA1 (.rev X.wA1) := HasWire.of_mem_rev (by rw [X.core.wiresG_eq, X.hLocW_G]; exact List.Mem.tail _ (List.Mem.head _))
  have hwC : HasWire G (.node X.idA .prin) (.node X.idB .prin) X.w := HasWire.of_mem (by rw [X.core.wiresG_eq, X.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwCr : HasWire G (.node X.idB .prin) (.node X.idA .prin) (.rev X.w) := HasWire.of_mem_rev (by rw [X.core.wiresG_eq, X.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwB0 : HasWire G (.node X.idB .aux0) X.extB0 X.wB0 := HasWire.of_mem (by rw [X.core.wiresG_eq, X.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hwB0r : HasWire G X.extB0 (.node X.idB .aux0) (.rev X.wB0) := HasWire.of_mem_rev (by rw [X.core.wiresG_eq, X.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hwB1 : HasWire G (.node X.idB .aux1) X.extB1 X.wB1 := HasWire.of_mem (by rw [X.core.wiresG_eq, X.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hwB1r : HasWire G X.extB1 (.node X.idB .aux1) (.rev X.wB1) := HasWire.of_mem_rev (by rw [X.core.wiresG_eq, X.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  -- Local wires in `G'`
  have hwA0' : HasWire G' X.extA0 (.node X.idC0 .prin) X.wA0' := HasWire.of_mem (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.head _)
  have hwA0'r : HasWire G' (.node X.idC0 .prin) X.extA0 (.rev X.wA0') := HasWire.of_mem_rev (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.head _)
  have hwA1' : HasWire G' X.extA1 (.node X.idC1 .prin) X.wA1' := HasWire.of_mem (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.head _))
  have hwA1'r : HasWire G' (.node X.idC1 .prin) X.extA1 (.rev X.wA1') := HasWire.of_mem_rev (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.head _))
  have hwB0' : HasWire G' (.node X.idD0 .prin) X.extB0 X.wB0' := HasWire.of_mem (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwB0'r : HasWire G' X.extB0 (.node X.idD0 .prin) (.rev X.wB0') := HasWire.of_mem_rev (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  have hwB1' : HasWire G' (.node X.idD1 .prin) X.extB1 X.wB1' := HasWire.of_mem (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hwB1'r : HasWire G' X.extB1 (.node X.idD1 .prin) (.rev X.wB1') := HasWire.of_mem_rev (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have hw00 : HasWire G' (.node X.idC0 .aux0) (.node X.idD0 .aux0) X.w00 := HasWire.of_mem (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hw00r : HasWire G' (.node X.idD0 .aux0) (.node X.idC0 .aux0) (.rev X.w00) := HasWire.of_mem_rev (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hw01 : HasWire G' (.node X.idC0 .aux1) (.node X.idD1 .aux0) X.w01 := HasWire.of_mem (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  have hw01r : HasWire G' (.node X.idD1 .aux0) (.node X.idC0 .aux1) (.rev X.w01) := HasWire.of_mem_rev (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  have hw10 : HasWire G' (.node X.idC1 .aux0) (.node X.idD0 .aux1) X.w10 := HasWire.of_mem (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  have hw10r : HasWire G' (.node X.idD0 .aux1) (.node X.idC1 .aux0) (.rev X.w10) := HasWire.of_mem_rev (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  have hw11 : HasWire G' (.node X.idC1 .aux1) (.node X.idD1 .aux1) X.w11 := HasWire.of_mem (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
  have hw11r : HasWire G' (.node X.idD1 .aux1) (.node X.idC1 .aux1) (.rev X.w11) := HasWire.of_mem_rev (by rw [X.core.wiresG'_eq, X.hLocW_G']; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
  -- The 8 matched 5-step segments in `G` and `G'`
  let segF00 : GoIPath G ⟨X.extA0, .intoWire⟩ ⟨X.extB0, .intoNode⟩ := .cons (.wire hwA0) (.cons (.cell hnA X.hcA0p) (.cons (.wire hwC) (.cons (.cell hnB X.hcBp0) (.cons (.wire hwB0) (.nil _)))))
  let segF01 : GoIPath G ⟨X.extA0, .intoWire⟩ ⟨X.extB1, .intoNode⟩ := .cons (.wire hwA0) (.cons (.cell hnA X.hcA0p) (.cons (.wire hwC) (.cons (.cell hnB X.hcBp1) (.cons (.wire hwB1) (.nil _)))))
  let segF10 : GoIPath G ⟨X.extA1, .intoWire⟩ ⟨X.extB0, .intoNode⟩ := .cons (.wire hwA1) (.cons (.cell hnA X.hcA1p) (.cons (.wire hwC) (.cons (.cell hnB X.hcBp0) (.cons (.wire hwB0) (.nil _)))))
  let segF11 : GoIPath G ⟨X.extA1, .intoWire⟩ ⟨X.extB1, .intoNode⟩ := .cons (.wire hwA1) (.cons (.cell hnA X.hcA1p) (.cons (.wire hwC) (.cons (.cell hnB X.hcBp1) (.cons (.wire hwB1) (.nil _)))))
  let segB00 : GoIPath G ⟨X.extB0, .intoWire⟩ ⟨X.extA0, .intoNode⟩ := .cons (.wire hwB0r) (.cons (.cell hnB X.hcB0p) (.cons (.wire hwCr) (.cons (.cell hnA X.hcAp0) (.cons (.wire hwA0r) (.nil _)))))
  let segB01 : GoIPath G ⟨X.extB0, .intoWire⟩ ⟨X.extA1, .intoNode⟩ := .cons (.wire hwB0r) (.cons (.cell hnB X.hcB0p) (.cons (.wire hwCr) (.cons (.cell hnA X.hcAp1) (.cons (.wire hwA1r) (.nil _)))))
  let segB10 : GoIPath G ⟨X.extB1, .intoWire⟩ ⟨X.extA0, .intoNode⟩ := .cons (.wire hwB1r) (.cons (.cell hnB X.hcB1p) (.cons (.wire hwCr) (.cons (.cell hnA X.hcAp0) (.cons (.wire hwA0r) (.nil _)))))
  let segB11 : GoIPath G ⟨X.extB1, .intoWire⟩ ⟨X.extA1, .intoNode⟩ := .cons (.wire hwB1r) (.cons (.cell hnB X.hcB1p) (.cons (.wire hwCr) (.cons (.cell hnA X.hcAp1) (.cons (.wire hwA1r) (.nil _)))))
  let segF00' : GoIPath G' ⟨X.extA0, .intoWire⟩ ⟨X.extB0, .intoNode⟩ := .cons (.wire hwA0') (.cons (.cell hnC0 X.hcC0p0) (.cons (.wire hw00) (.cons (.cell hnD0 X.hcD00p) (.cons (.wire hwB0') (.nil _)))))
  let segF01' : GoIPath G' ⟨X.extA0, .intoWire⟩ ⟨X.extB1, .intoNode⟩ := .cons (.wire hwA0') (.cons (.cell hnC0 X.hcC0p1) (.cons (.wire hw01) (.cons (.cell hnD1 X.hcD10p) (.cons (.wire hwB1') (.nil _)))))
  let segF10' : GoIPath G' ⟨X.extA1, .intoWire⟩ ⟨X.extB0, .intoNode⟩ := .cons (.wire hwA1') (.cons (.cell hnC1 X.hcC1p0) (.cons (.wire hw10) (.cons (.cell hnD0 X.hcD01p) (.cons (.wire hwB0') (.nil _)))))
  let segF11' : GoIPath G' ⟨X.extA1, .intoWire⟩ ⟨X.extB1, .intoNode⟩ := .cons (.wire hwA1') (.cons (.cell hnC1 X.hcC1p1) (.cons (.wire hw11) (.cons (.cell hnD1 X.hcD11p) (.cons (.wire hwB1') (.nil _)))))
  let segB00' : GoIPath G' ⟨X.extB0, .intoWire⟩ ⟨X.extA0, .intoNode⟩ := .cons (.wire hwB0'r) (.cons (.cell hnD0 X.hcD0p0) (.cons (.wire hw00r) (.cons (.cell hnC0 X.hcC00p) (.cons (.wire hwA0'r) (.nil _)))))
  let segB01' : GoIPath G' ⟨X.extB0, .intoWire⟩ ⟨X.extA1, .intoNode⟩ := .cons (.wire hwB0'r) (.cons (.cell hnD0 X.hcD0p1) (.cons (.wire hw10r) (.cons (.cell hnC1 X.hcC10p) (.cons (.wire hwA1'r) (.nil _)))))
  let segB10' : GoIPath G' ⟨X.extB1, .intoWire⟩ ⟨X.extA0, .intoNode⟩ := .cons (.wire hwB1'r) (.cons (.cell hnD1 X.hcD1p0) (.cons (.wire hw01r) (.cons (.cell hnC0 X.hcC01p) (.cons (.wire hwA0'r) (.nil _)))))
  let segB11' : GoIPath G' ⟨X.extB1, .intoWire⟩ ⟨X.extA1, .intoNode⟩ := .cons (.wire hwB1'r) (.cons (.cell hnD1 X.hcD1p1) (.cons (.wire hw11r) (.cons (.cell hnC1 X.hcC11p) (.cons (.wire hwA1'r) (.nil _)))))
  -- Exact weight preservation on all 8 segments (reverse 4 derived automatically!)
  have hWB00 : BKEq (pathWeight segB00') (pathWeight segB00) :=
    bkEq_w5_rev_of_fwd X.hW00 (cellStepWeight_rev_eq X.hcC0p0 X.hcC00p) (cellStepWeight_rev_eq X.hcD00p X.hcD0p0) (cellStepWeight_rev_eq X.hcA0p X.hcAp0) (cellStepWeight_rev_eq X.hcBp0 X.hcB0p)
  have hWB01 : BKEq (pathWeight segB01') (pathWeight segB01) :=
    bkEq_w5_rev_of_fwd X.hW10 (cellStepWeight_rev_eq X.hcC1p0 X.hcC10p) (cellStepWeight_rev_eq X.hcD01p X.hcD0p1) (cellStepWeight_rev_eq X.hcA1p X.hcAp1) (cellStepWeight_rev_eq X.hcBp0 X.hcB0p)
  have hWB10 : BKEq (pathWeight segB10') (pathWeight segB10) :=
    bkEq_w5_rev_of_fwd X.hW01 (cellStepWeight_rev_eq X.hcC0p1 X.hcC01p) (cellStepWeight_rev_eq X.hcD10p X.hcD1p0) (cellStepWeight_rev_eq X.hcA0p X.hcAp0) (cellStepWeight_rev_eq X.hcBp1 X.hcB1p)
  have hWB11 : BKEq (pathWeight segB11') (pathWeight segB11) :=
    bkEq_w5_rev_of_fwd X.hW11 (cellStepWeight_rev_eq X.hcC1p1 X.hcC11p) (cellStepWeight_rev_eq X.hcD11p X.hcD1p1) (cellStepWeight_rev_eq X.hcA1p X.hcAp1) (cellStepWeight_rev_eq X.hcBp1 X.hcB1p)
  -- Non-ambient first-step witnesses
  have hNRA0 : isAmbStep X.core.remWires X.core.isAmb (GoIStep.wire hwA0) = false := X.core.locWire_not_rem_G (Or.inl (X.hLocW_G.symm ▸ List.Mem.head _))
  have hNRA1 : isAmbStep X.core.remWires X.core.isAmb (GoIStep.wire hwA1) = false := X.core.locWire_not_rem_G (Or.inl (X.hLocW_G.symm ▸ List.Mem.tail _ (List.Mem.head _)))
  have hNRB0 : isAmbStep X.core.remWires X.core.isAmb (GoIStep.wire hwB0r) = false := X.core.locWire_not_rem_G (Or.inr ⟨_, X.hLocW_G.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl⟩)
  have hNRB1 : isAmbStep X.core.remWires X.core.isAmb (GoIStep.wire hwB1r) = false := X.core.locWire_not_rem_G (Or.inr ⟨_, X.hLocW_G.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), rfl⟩)
  have hNRA0' : isAmbStep X.core.remWires X.core.isAmb (GoIStep.wire hwA0') = false := X.core.locWire_not_rem_G' (Or.inl (X.hLocW_G'.symm ▸ List.Mem.head _))
  have hNRA1' : isAmbStep X.core.remWires X.core.isAmb (GoIStep.wire hwA1') = false := X.core.locWire_not_rem_G' (Or.inl (X.hLocW_G'.symm ▸ List.Mem.tail _ (List.Mem.head _)))
  have hNRB0' : isAmbStep X.core.remWires X.core.isAmb (GoIStep.wire hwB0'r) = false := X.core.locWire_not_rem_G' (Or.inr ⟨_, X.hLocW_G'.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl⟩)
  have hNRB1' : isAmbStep X.core.remWires X.core.isAmb (GoIStep.wire hwB1'r) = false := X.core.locWire_not_rem_G' (Or.inr ⟨_, X.hLocW_G'.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl⟩)
  -- Entry classifiers
  have hEntryG : ∀ {a b} (ha : X.core.isAmb a.ep = true) (s : GoIStep G a b)
      (hs : isAmbStep X.core.remWires X.core.isAmb s = false),
      a = ⟨X.extA0, .intoWire⟩ ∨ a = ⟨X.extA1, .intoWire⟩ ∨ a = ⟨X.extB0, .intoWire⟩ ∨ a = ⟨X.extB1, .intoWire⟩ := by
    intro a b ha s hs
    rcases X.core.patchEntry_is_locWire_G ha s hs with ⟨u, v, w, rfl, rfl, hloc⟩
    dsimp only at ha; rw [X.hLocW_G] at hloc
    rcases hloc with hm | ⟨w', hm, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h
      · injection h with hsrc; exact Or.inl (by rw [hsrc])
      · injection h with hsrc; exact Or.inr (Or.inl (by rw [hsrc]))
      · injection h with hsrc; rw [hsrc, hNA] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hNB] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hNB] at ha; cases ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h
      · injection h with _ hdst; rw [hdst, hNA] at ha; cases ha
      · injection h with _ hdst; rw [hdst, hNA] at ha; cases ha
      · injection h with _ hdst; rw [hdst, hNB] at ha; cases ha
      · injection h with _ hdst; exact Or.inr (Or.inr (Or.inl (by rw [hdst])))
      · injection h with _ hdst; exact Or.inr (Or.inr (Or.inr (by rw [hdst])))
  have hEntryG' : ∀ {a b'} (ha : X.core.isAmb a.ep = true) (s' : GoIStep G' a b')
      (hs' : isAmbStep X.core.remWires X.core.isAmb s' = false),
      a = ⟨X.extA0, .intoWire⟩ ∨ a = ⟨X.extA1, .intoWire⟩ ∨ a = ⟨X.extB0, .intoWire⟩ ∨ a = ⟨X.extB1, .intoWire⟩ := by
    intro a b' ha s' hs'
    rcases X.core.patchEntry_is_locWire_G' ha s' hs' with ⟨u, v, w, rfl, rfl, hloc⟩
    dsimp only at ha; rw [X.hLocW_G'] at hloc
    rcases hloc with hm | ⟨w', hm, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h
      · injection h with hsrc; exact Or.inl (by rw [hsrc])
      · injection h with hsrc; exact Or.inr (Or.inl (by rw [hsrc]))
      · injection h with hsrc; rw [hsrc, hND0] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hND1] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hNC0] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hNC0] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hNC1] at ha; cases ha
      · injection h with hsrc; rw [hsrc, hNC1] at ha; cases ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h
      · injection h with _ hdst; rw [hdst, hNC0] at ha; cases ha
      · injection h with _ hdst; rw [hdst, hNC1] at ha; cases ha
      · injection h with _ hdst; exact Or.inr (Or.inr (Or.inl (by rw [hdst])))
      · injection h with _ hdst; exact Or.inr (Or.inr (Or.inr (by rw [hdst])))
      · injection h with _ hdst; rw [hdst, hND0] at ha; cases ha
      · injection h with _ hdst; rw [hdst, hND1] at ha; cases ha
      · injection h with _ hdst; rw [hdst, hND0] at ha; cases ha
      · injection h with _ hdst; rw [hdst, hND1] at ha; cases ha
  -- Constructive 2-way peelers in `G` and `G'`
  let peelA0 : ∀ {b z}, X.core.isAmb z.ep = true →
      (s : GoIStep G ⟨X.extA0, .intoWire⟩ b) → (rest : GoIPath G b z) →
      PSum (Σ' (t : GoIPath G ⟨X.extB0, .intoNode⟩ z), segF00.append t = .cons s rest)
           (Σ' (t : GoIPath G ⟨X.extB1, .intoNode⟩ z), segF01.append t = .cons s rest) :=
    fun hz s rest =>
      let r1 := peelWire X.core.wfG s rest hwA0
      let r2 := peelCellExact X.core.wfG hnA X.hcA0p (cellStepWeight_aux_uniq X.cA .aux0 (Or.inl rfl)) (hNA .aux0) hz r1.1
      let r3 := peelWirePath X.core.wfG (hNA .prin) hz r2.1 hwC
      match peelCellBin X.core.wfG hnB X.hcBp0 X.hcBp1 (hNB .prin) hz r3.1 with
      | .inl r4 => let r5 := peelWirePath X.core.wfG (hNB .aux0) hz r4.1 hwB0
                   .inl ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inr r4 => let r5 := peelWirePath X.core.wfG (hNB .aux1) hz r4.1 hwB1
                   .inr ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let peelA1 : ∀ {b z}, X.core.isAmb z.ep = true →
      (s : GoIStep G ⟨X.extA1, .intoWire⟩ b) → (rest : GoIPath G b z) →
      PSum (Σ' (t : GoIPath G ⟨X.extB0, .intoNode⟩ z), segF10.append t = .cons s rest)
           (Σ' (t : GoIPath G ⟨X.extB1, .intoNode⟩ z), segF11.append t = .cons s rest) :=
    fun hz s rest =>
      let r1 := peelWire X.core.wfG s rest hwA1
      let r2 := peelCellExact X.core.wfG hnA X.hcA1p (cellStepWeight_aux_uniq X.cA .aux1 (Or.inr rfl)) (hNA .aux1) hz r1.1
      let r3 := peelWirePath X.core.wfG (hNA .prin) hz r2.1 hwC
      match peelCellBin X.core.wfG hnB X.hcBp0 X.hcBp1 (hNB .prin) hz r3.1 with
      | .inl r4 => let r5 := peelWirePath X.core.wfG (hNB .aux0) hz r4.1 hwB0
                   .inl ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inr r4 => let r5 := peelWirePath X.core.wfG (hNB .aux1) hz r4.1 hwB1
                   .inr ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let peelB0 : ∀ {b z}, X.core.isAmb z.ep = true →
      (s : GoIStep G ⟨X.extB0, .intoWire⟩ b) → (rest : GoIPath G b z) →
      PSum (Σ' (t : GoIPath G ⟨X.extA0, .intoNode⟩ z), segB00.append t = .cons s rest)
           (Σ' (t : GoIPath G ⟨X.extA1, .intoNode⟩ z), segB01.append t = .cons s rest) :=
    fun hz s rest =>
      let r1 := peelWire X.core.wfG s rest hwB0r
      let r2 := peelCellExact X.core.wfG hnB X.hcB0p (cellStepWeight_aux_uniq X.cB .aux0 (Or.inl rfl)) (hNB .aux0) hz r1.1
      let r3 := peelWirePath X.core.wfG (hNB .prin) hz r2.1 hwCr
      match peelCellBin X.core.wfG hnA X.hcAp0 X.hcAp1 (hNA .prin) hz r3.1 with
      | .inl r4 => let r5 := peelWirePath X.core.wfG (hNA .aux0) hz r4.1 hwA0r
                   .inl ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inr r4 => let r5 := peelWirePath X.core.wfG (hNA .aux1) hz r4.1 hwA1r
                   .inr ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let peelB1 : ∀ {b z}, X.core.isAmb z.ep = true →
      (s : GoIStep G ⟨X.extB1, .intoWire⟩ b) → (rest : GoIPath G b z) →
      PSum (Σ' (t : GoIPath G ⟨X.extA0, .intoNode⟩ z), segB10.append t = .cons s rest)
           (Σ' (t : GoIPath G ⟨X.extA1, .intoNode⟩ z), segB11.append t = .cons s rest) :=
    fun hz s rest =>
      let r1 := peelWire X.core.wfG s rest hwB1r
      let r2 := peelCellExact X.core.wfG hnB X.hcB1p (cellStepWeight_aux_uniq X.cB .aux1 (Or.inr rfl)) (hNB .aux1) hz r1.1
      let r3 := peelWirePath X.core.wfG (hNB .prin) hz r2.1 hwCr
      match peelCellBin X.core.wfG hnA X.hcAp0 X.hcAp1 (hNA .prin) hz r3.1 with
      | .inl r4 => let r5 := peelWirePath X.core.wfG (hNA .aux0) hz r4.1 hwA0r
                   .inl ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inr r4 => let r5 := peelWirePath X.core.wfG (hNA .aux1) hz r4.1 hwA1r
                   .inr ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let peelA0' : ∀ {b' z}, X.core.isAmb z.ep = true →
      (s' : GoIStep G' ⟨X.extA0, .intoWire⟩ b') → (rest' : GoIPath G' b' z) →
      PSum (Σ' (t' : GoIPath G' ⟨X.extB0, .intoNode⟩ z), segF00'.append t' = .cons s' rest')
           (Σ' (t' : GoIPath G' ⟨X.extB1, .intoNode⟩ z), segF01'.append t' = .cons s' rest') :=
    fun hz s' rest' =>
      let r1 := peelWire X.core.wfG' s' rest' hwA0'
      match peelCellBin X.core.wfG' hnC0 X.hcC0p0 X.hcC0p1 (hNC0 .prin) hz r1.1 with
      | .inl r2 =>
          let r3 := peelWirePath X.core.wfG' (hNC0 .aux0) hz r2.1 hw00
          let r4 := peelCellExact X.core.wfG' hnD0 X.hcD00p (cellStepWeight_aux_uniq X.cD0 .aux0 (Or.inl rfl)) (hND0 .aux0) hz r3.1
          let r5 := peelWirePath X.core.wfG' (hND0 .prin) hz r4.1 hwB0'
          .inl ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inr r2 =>
          let r3 := peelWirePath X.core.wfG' (hNC0 .aux1) hz r2.1 hw01
          let r4 := peelCellExact X.core.wfG' hnD1 X.hcD10p (cellStepWeight_aux_uniq X.cD1 .aux0 (Or.inl rfl)) (hND1 .aux0) hz r3.1
          let r5 := peelWirePath X.core.wfG' (hND1 .prin) hz r4.1 hwB1'
          .inr ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let peelA1' : ∀ {b' z}, X.core.isAmb z.ep = true →
      (s' : GoIStep G' ⟨X.extA1, .intoWire⟩ b') → (rest' : GoIPath G' b' z) →
      PSum (Σ' (t' : GoIPath G' ⟨X.extB0, .intoNode⟩ z), segF10'.append t' = .cons s' rest')
           (Σ' (t' : GoIPath G' ⟨X.extB1, .intoNode⟩ z), segF11'.append t' = .cons s' rest') :=
    fun hz s' rest' =>
      let r1 := peelWire X.core.wfG' s' rest' hwA1'
      match peelCellBin X.core.wfG' hnC1 X.hcC1p0 X.hcC1p1 (hNC1 .prin) hz r1.1 with
      | .inl r2 =>
          let r3 := peelWirePath X.core.wfG' (hNC1 .aux0) hz r2.1 hw10
          let r4 := peelCellExact X.core.wfG' hnD0 X.hcD01p (cellStepWeight_aux_uniq X.cD0 .aux1 (Or.inr rfl)) (hND0 .aux1) hz r3.1
          let r5 := peelWirePath X.core.wfG' (hND0 .prin) hz r4.1 hwB0'
          .inl ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inr r2 =>
          let r3 := peelWirePath X.core.wfG' (hNC1 .aux1) hz r2.1 hw11
          let r4 := peelCellExact X.core.wfG' hnD1 X.hcD11p (cellStepWeight_aux_uniq X.cD1 .aux1 (Or.inr rfl)) (hND1 .aux1) hz r3.1
          let r5 := peelWirePath X.core.wfG' (hND1 .prin) hz r4.1 hwB1'
          .inr ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let peelB0' : ∀ {b' z}, X.core.isAmb z.ep = true →
      (s' : GoIStep G' ⟨X.extB0, .intoWire⟩ b') → (rest' : GoIPath G' b' z) →
      PSum (Σ' (t' : GoIPath G' ⟨X.extA0, .intoNode⟩ z), segB00'.append t' = .cons s' rest')
           (Σ' (t' : GoIPath G' ⟨X.extA1, .intoNode⟩ z), segB01'.append t' = .cons s' rest') :=
    fun hz s' rest' =>
      let r1 := peelWire X.core.wfG' s' rest' hwB0'r
      match peelCellBin X.core.wfG' hnD0 X.hcD0p0 X.hcD0p1 (hND0 .prin) hz r1.1 with
      | .inl r2 =>
          let r3 := peelWirePath X.core.wfG' (hND0 .aux0) hz r2.1 hw00r
          let r4 := peelCellExact X.core.wfG' hnC0 X.hcC00p (cellStepWeight_aux_uniq X.cC0 .aux0 (Or.inl rfl)) (hNC0 .aux0) hz r3.1
          let r5 := peelWirePath X.core.wfG' (hNC0 .prin) hz r4.1 hwA0'r
          .inl ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inr r2 =>
          let r3 := peelWirePath X.core.wfG' (hND0 .aux1) hz r2.1 hw10r
          let r4 := peelCellExact X.core.wfG' hnC1 X.hcC10p (cellStepWeight_aux_uniq X.cC1 .aux0 (Or.inl rfl)) (hNC1 .aux0) hz r3.1
          let r5 := peelWirePath X.core.wfG' (hNC1 .prin) hz r4.1 hwA1'r
          .inr ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  let peelB1' : ∀ {b' z}, X.core.isAmb z.ep = true →
      (s' : GoIStep G' ⟨X.extB1, .intoWire⟩ b') → (rest' : GoIPath G' b' z) →
      PSum (Σ' (t' : GoIPath G' ⟨X.extA0, .intoNode⟩ z), segB10'.append t' = .cons s' rest')
           (Σ' (t' : GoIPath G' ⟨X.extA1, .intoNode⟩ z), segB11'.append t' = .cons s' rest') :=
    fun hz s' rest' =>
      let r1 := peelWire X.core.wfG' s' rest' hwB1'r
      match peelCellBin X.core.wfG' hnD1 X.hcD1p0 X.hcD1p1 (hND1 .prin) hz r1.1 with
      | .inl r2 =>
          let r3 := peelWirePath X.core.wfG' (hND1 .aux0) hz r2.1 hw01r
          let r4 := peelCellExact X.core.wfG' hnC0 X.hcC01p (cellStepWeight_aux_uniq X.cC0 .aux1 (Or.inr rfl)) (hNC0 .aux1) hz r3.1
          let r5 := peelWirePath X.core.wfG' (hNC0 .prin) hz r4.1 hwA0'r
          .inl ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
      | .inr r2 =>
          let r3 := peelWirePath X.core.wfG' (hND1 .aux1) hz r2.1 hw11r
          let r4 := peelCellExact X.core.wfG' hnC1 X.hcC11p (cellStepWeight_aux_uniq X.cC1 .aux1 (Or.inr rfl)) (hNC1 .aux1) hz r3.1
          let r5 := peelWirePath X.core.wfG' (hNC1 .prin) hz r4.1 hwA1'r
          .inr ⟨r5.1, by show GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ (GoIPath.cons _ r5.1)))) = _; rw [← r5.2, ← r4.2, ← r3.2, ← r2.2, ← r1.2]⟩
  -- `pFwd` and `pBwd`
  let pFwd : ∀ {a b z}, X.core.isAmb a.ep = true → X.core.isAmb z.ep = true →
      (s : GoIStep G a b) → isAmbStep X.core.remWires X.core.isAmb s = false →
      (rest : GoIPath G b z) → IsNonNull (pathWeight (.cons s rest)) →
      PatchSplit G G' X.core.isAmb (fun {_ _} s' => isAmbStep X.core.remWires X.core.isAmb s') a z (.cons s rest) :=
    fun {a b z} ha hz s hs rest _ =>
      if hA0 : a = ⟨X.extA0, .intoWire⟩ then
        match a, hA0, s, rest with
        | _, rfl, s, rest =>
          match peelA0 hz s rest with
          | .inl r => ⟨⟨X.extB0, .intoNode⟩, X.hAmbB0, segF00, r.1, by simp [segF00, pathLen], r.2, segF00', ⟨_, .wire hwA0', _, rfl, hNRA0'⟩, X.hW00⟩
          | .inr r => ⟨⟨X.extB1, .intoNode⟩, X.hAmbB1, segF01, r.1, by simp [segF01, pathLen], r.2, segF01', ⟨_, .wire hwA0', _, rfl, hNRA0'⟩, X.hW01⟩
      else if hA1 : a = ⟨X.extA1, .intoWire⟩ then
        match a, hA1, s, rest with
        | _, rfl, s, rest =>
          match peelA1 hz s rest with
          | .inl r => ⟨⟨X.extB0, .intoNode⟩, X.hAmbB0, segF10, r.1, by simp [segF10, pathLen], r.2, segF10', ⟨_, .wire hwA1', _, rfl, hNRA1'⟩, X.hW10⟩
          | .inr r => ⟨⟨X.extB1, .intoNode⟩, X.hAmbB1, segF11, r.1, by simp [segF11, pathLen], r.2, segF11', ⟨_, .wire hwA1', _, rfl, hNRA1'⟩, X.hW11⟩
      else if hB0 : a = ⟨X.extB0, .intoWire⟩ then
        match a, hB0, s, rest with
        | _, rfl, s, rest =>
          match peelB0 hz s rest with
          | .inl r => ⟨⟨X.extA0, .intoNode⟩, X.hAmbA0, segB00, r.1, by simp [segB00, pathLen], r.2, segB00', ⟨_, .wire hwB0'r, _, rfl, hNRB0'⟩, hWB00⟩
          | .inr r => ⟨⟨X.extA1, .intoNode⟩, X.hAmbA1, segB01, r.1, by simp [segB01, pathLen], r.2, segB01', ⟨_, .wire hwB0'r, _, rfl, hNRB0'⟩, hWB01⟩
      else if hB1 : a = ⟨X.extB1, .intoWire⟩ then
        match a, hB1, s, rest with
        | _, rfl, s, rest =>
          match peelB1 hz s rest with
          | .inl r => ⟨⟨X.extA0, .intoNode⟩, X.hAmbA0, segB10, r.1, by simp [segB10, pathLen], r.2, segB10', ⟨_, .wire hwB1'r, _, rfl, hNRB1'⟩, hWB10⟩
          | .inr r => ⟨⟨X.extA1, .intoNode⟩, X.hAmbA1, segB11, r.1, by simp [segB11, pathLen], r.2, segB11', ⟨_, .wire hwB1'r, _, rfl, hNRB1'⟩, hWB11⟩
      else
        False.elim (by rcases hEntryG ha s hs with h | h | h | h; exact hA0 h; exact hA1 h; exact hB0 h; exact hB1 h)
  let pBwd : ∀ {a b' z}, X.core.isAmb a.ep = true → X.core.isAmb z.ep = true →
      (s' : GoIStep G' a b') → isAmbStep X.core.remWires X.core.isAmb s' = false →
      (rest' : GoIPath G' b' z) → IsNonNull (pathWeight (.cons s' rest')) →
      PatchSplit G' G X.core.isAmb (fun {_ _} s => isAmbStep X.core.remWires X.core.isAmb s) a z (.cons s' rest') :=
    fun {a b' z} ha hz s' hs' rest' _ =>
      if hA0 : a = ⟨X.extA0, .intoWire⟩ then
        match a, hA0, s', rest' with
        | _, rfl, s', rest' =>
          match peelA0' hz s' rest' with
          | .inl r => ⟨⟨X.extB0, .intoNode⟩, X.hAmbB0, segF00', r.1, by simp [segF00', pathLen], r.2, segF00, ⟨_, .wire hwA0, _, rfl, hNRA0⟩, bkEq_symm X.hW00⟩
          | .inr r => ⟨⟨X.extB1, .intoNode⟩, X.hAmbB1, segF01', r.1, by simp [segF01', pathLen], r.2, segF01, ⟨_, .wire hwA0, _, rfl, hNRA0⟩, bkEq_symm X.hW01⟩
      else if hA1 : a = ⟨X.extA1, .intoWire⟩ then
        match a, hA1, s', rest' with
        | _, rfl, s', rest' =>
          match peelA1' hz s' rest' with
          | .inl r => ⟨⟨X.extB0, .intoNode⟩, X.hAmbB0, segF10', r.1, by simp [segF10', pathLen], r.2, segF10, ⟨_, .wire hwA1, _, rfl, hNRA1⟩, bkEq_symm X.hW10⟩
          | .inr r => ⟨⟨X.extB1, .intoNode⟩, X.hAmbB1, segF11', r.1, by simp [segF11', pathLen], r.2, segF11, ⟨_, .wire hwA1, _, rfl, hNRA1⟩, bkEq_symm X.hW11⟩
      else if hB0 : a = ⟨X.extB0, .intoWire⟩ then
        match a, hB0, s', rest' with
        | _, rfl, s', rest' =>
          match peelB0' hz s' rest' with
          | .inl r => ⟨⟨X.extA0, .intoNode⟩, X.hAmbA0, segB00', r.1, by simp [segB00', pathLen], r.2, segB00, ⟨_, .wire hwB0r, _, rfl, hNRB0⟩, bkEq_symm hWB00⟩
          | .inr r => ⟨⟨X.extA1, .intoNode⟩, X.hAmbA1, segB01', r.1, by simp [segB01', pathLen], r.2, segB01, ⟨_, .wire hwB0r, _, rfl, hNRB0⟩, bkEq_symm hWB01⟩
      else if hB1 : a = ⟨X.extB1, .intoWire⟩ then
        match a, hB1, s', rest' with
        | _, rfl, s', rest' =>
          match peelB1' hz s' rest' with
          | .inl r => ⟨⟨X.extA0, .intoNode⟩, X.hAmbA0, segB10', r.1, by simp [segB10', pathLen], r.2, segB10, ⟨_, .wire hwB1r, _, rfl, hNRB1⟩, bkEq_symm hWB10⟩
          | .inr r => ⟨⟨X.extA1, .intoNode⟩, X.hAmbA1, segB11', r.1, by simp [segB11', pathLen], r.2, segB11, ⟨_, .wire hwB1r, _, rfl, hNRB1⟩, bkEq_symm hWB11⟩
      else
        False.elim (by rcases hEntryG' ha s' hs' with h | h | h | h; exact hA0 h; exact hA1 h; exact hB0 h; exact hB1 h)
  have hNeA1A0 : (⟨X.extA1, .intoWire⟩ : OrientedEnd) ≠ ⟨X.extA0, .intoWire⟩ := fun h => by injection h with he; exact hDist.1 he.symm
  have hNeB0A0 : (⟨X.extB0, .intoWire⟩ : OrientedEnd) ≠ ⟨X.extA0, .intoWire⟩ := fun h => by injection h with he; exact hDist.2.1 he.symm
  have hNeB0A1 : (⟨X.extB0, .intoWire⟩ : OrientedEnd) ≠ ⟨X.extA1, .intoWire⟩ := fun h => by injection h with he; exact hDist.2.2.2.1 he.symm
  have hNeB1A0 : (⟨X.extB1, .intoWire⟩ : OrientedEnd) ≠ ⟨X.extA0, .intoWire⟩ := fun h => by injection h with he; exact hDist.2.2.1 he.symm
  have hNeB1A1 : (⟨X.extB1, .intoWire⟩ : OrientedEnd) ≠ ⟨X.extA1, .intoWire⟩ := fun h => by injection h with he; exact hDist.2.2.2.2.1 he.symm
  have hNeB1B0 : (⟨X.extB1, .intoWire⟩ : OrientedEnd) ≠ ⟨X.extB0, .intoWire⟩ := fun h => by injection h with he; exact hDist.2.2.2.2.2 he.symm
  refine X.core.toPatchKit pFwd pBwd ?_ ?_
  · -- roundtrip_fwd
    intro a b z ha hz s hs rest hnn
    by_cases hA0 : a = ⟨X.extA0, .intoWire⟩
    · subst hA0
      cases hp : peelA0 hz s rest with
      | inl r =>
        have hsp : pFwd ha hz s hs rest hnn = ⟨⟨X.extB0, .intoNode⟩, X.hAmbB0, segF00, r.1, by simp [segF00, pathLen], r.2, segF00', ⟨_, .wire hwA0', _, rfl, hNRA0'⟩, X.hW00⟩ := by dsimp only [pFwd]; rw [dif_pos rfl, hp]
        dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
        intro tail' hnn' b' s' r' hs' heq
        cases hp' : peelA0' hz s' r' with
        | inl r'0 =>
          have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = ⟨⟨X.extB0, .intoNode⟩, X.hAmbB0, segF00', r'0.1, by simp [segF00', pathLen], r'0.2, segF00, ⟨_, .wire hwA0, _, rfl, hNRA0⟩, bkEq_symm X.hW00⟩ := by dsimp only [pBwd]; rw [dif_pos rfl, hp']
          generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
          exact ⟨rfl, goIPath_append_left_cancel segF00' (r'0.2.trans heq), rfl⟩
        | inr r'1 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (r'1.2.trans heq)))
      | inr r =>
        have hsp : pFwd ha hz s hs rest hnn = ⟨⟨X.extB1, .intoNode⟩, X.hAmbB1, segF01, r.1, by simp [segF01, pathLen], r.2, segF01', ⟨_, .wire hwA0', _, rfl, hNRA0'⟩, X.hW01⟩ := by dsimp only [pFwd]; rw [dif_pos rfl, hp]
        dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
        intro tail' hnn' b' s' r' hs' heq
        cases hp' : peelA0' hz s' r' with
        | inl r'0 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (r'0.2.trans heq)))
        | inr r'1 =>
          have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = ⟨⟨X.extB1, .intoNode⟩, X.hAmbB1, segF01', r'1.1, by simp [segF01', pathLen], r'1.2, segF01, ⟨_, .wire hwA0, _, rfl, hNRA0⟩, bkEq_symm X.hW01⟩ := by dsimp only [pBwd]; rw [dif_pos rfl, hp']
          generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
          exact ⟨rfl, goIPath_append_left_cancel segF01' (r'1.2.trans heq), rfl⟩
    · by_cases hA1 : a = ⟨X.extA1, .intoWire⟩
      · subst hA1
        cases hp : peelA1 hz s rest with
        | inl r =>
          have hsp : pFwd ha hz s hs rest hnn = ⟨⟨X.extB0, .intoNode⟩, X.hAmbB0, segF10, r.1, by simp [segF10, pathLen], r.2, segF10', ⟨_, .wire hwA1', _, rfl, hNRA1'⟩, X.hW10⟩ := by dsimp only [pFwd]; rw [dif_neg hNeA1A0, dif_pos rfl, hp]
          dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
          intro tail' hnn' b' s' r' hs' heq
          cases hp' : peelA1' hz s' r' with
          | inl r'0 =>
            have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = ⟨⟨X.extB0, .intoNode⟩, X.hAmbB0, segF10', r'0.1, by simp [segF10', pathLen], r'0.2, segF10, ⟨_, .wire hwA1, _, rfl, hNRA1⟩, bkEq_symm X.hW10⟩ := by dsimp only [pBwd]; rw [dif_neg hNeA1A0, dif_pos rfl, hp']
            generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
            exact ⟨rfl, goIPath_append_left_cancel segF10' (r'0.2.trans heq), rfl⟩
          | inr r'1 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (r'1.2.trans heq)))
        | inr r =>
          have hsp : pFwd ha hz s hs rest hnn = ⟨⟨X.extB1, .intoNode⟩, X.hAmbB1, segF11, r.1, by simp [segF11, pathLen], r.2, segF11', ⟨_, .wire hwA1', _, rfl, hNRA1'⟩, X.hW11⟩ := by dsimp only [pFwd]; rw [dif_neg hNeA1A0, dif_pos rfl, hp]
          dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
          intro tail' hnn' b' s' r' hs' heq
          cases hp' : peelA1' hz s' r' with
          | inl r'0 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (r'0.2.trans heq)))
          | inr r'1 =>
            have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = ⟨⟨X.extB1, .intoNode⟩, X.hAmbB1, segF11', r'1.1, by simp [segF11', pathLen], r'1.2, segF11, ⟨_, .wire hwA1, _, rfl, hNRA1⟩, bkEq_symm X.hW11⟩ := by dsimp only [pBwd]; rw [dif_neg hNeA1A0, dif_pos rfl, hp']
            generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
            exact ⟨rfl, goIPath_append_left_cancel segF11' (r'1.2.trans heq), rfl⟩
      · by_cases hB0 : a = ⟨X.extB0, .intoWire⟩
        · subst hB0
          cases hp : peelB0 hz s rest with
          | inl r =>
            have hsp : pFwd ha hz s hs rest hnn = ⟨⟨X.extA0, .intoNode⟩, X.hAmbA0, segB00, r.1, by simp [segB00, pathLen], r.2, segB00', ⟨_, .wire hwB0'r, _, rfl, hNRB0'⟩, hWB00⟩ := by dsimp only [pFwd]; rw [dif_neg hNeB0A0, dif_neg hNeB0A1, dif_pos rfl, hp]
            dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
            intro tail' hnn' b' s' r' hs' heq
            cases hp' : peelB0' hz s' r' with
            | inl r'0 =>
              have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = ⟨⟨X.extA0, .intoNode⟩, X.hAmbA0, segB00', r'0.1, by simp [segB00', pathLen], r'0.2, segB00, ⟨_, .wire hwB0r, _, rfl, hNRB0⟩, bkEq_symm hWB00⟩ := by dsimp only [pBwd]; rw [dif_neg hNeB0A0, dif_neg hNeB0A1, dif_pos rfl, hp']
              generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
              exact ⟨rfl, goIPath_append_left_cancel segB00' (r'0.2.trans heq), rfl⟩
            | inr r'1 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (r'1.2.trans heq)))
          | inr r =>
            have hsp : pFwd ha hz s hs rest hnn = ⟨⟨X.extA1, .intoNode⟩, X.hAmbA1, segB01, r.1, by simp [segB01, pathLen], r.2, segB01', ⟨_, .wire hwB0'r, _, rfl, hNRB0'⟩, hWB01⟩ := by dsimp only [pFwd]; rw [dif_neg hNeB0A0, dif_neg hNeB0A1, dif_pos rfl, hp]
            dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
            intro tail' hnn' b' s' r' hs' heq
            cases hp' : peelB0' hz s' r' with
            | inl r'0 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (r'0.2.trans heq)))
            | inr r'1 =>
              have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = ⟨⟨X.extA1, .intoNode⟩, X.hAmbA1, segB01', r'1.1, by simp [segB01', pathLen], r'1.2, segB01, ⟨_, .wire hwB0r, _, rfl, hNRB0⟩, bkEq_symm hWB01⟩ := by dsimp only [pBwd]; rw [dif_neg hNeB0A0, dif_neg hNeB0A1, dif_pos rfl, hp']
              generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
              exact ⟨rfl, goIPath_append_left_cancel segB01' (r'1.2.trans heq), rfl⟩
        · by_cases hB1 : a = ⟨X.extB1, .intoWire⟩
          · subst hB1
            cases hp : peelB1 hz s rest with
            | inl r =>
              have hsp : pFwd ha hz s hs rest hnn = ⟨⟨X.extA0, .intoNode⟩, X.hAmbA0, segB10, r.1, by simp [segB10, pathLen], r.2, segB10', ⟨_, .wire hwB1'r, _, rfl, hNRB1'⟩, hWB10⟩ := by dsimp only [pFwd]; rw [dif_neg hNeB1A0, dif_neg hNeB1A1, dif_neg hNeB1B0, dif_pos rfl, hp]
              dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
              intro tail' hnn' b' s' r' hs' heq
              cases hp' : peelB1' hz s' r' with
              | inl r'0 =>
                have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = ⟨⟨X.extA0, .intoNode⟩, X.hAmbA0, segB10', r'0.1, by simp [segB10', pathLen], r'0.2, segB10, ⟨_, .wire hwB1r, _, rfl, hNRB1⟩, bkEq_symm hWB10⟩ := by dsimp only [pBwd]; rw [dif_neg hNeB1A0, dif_neg hNeB1A1, dif_neg hNeB1B0, dif_pos rfl, hp']
                generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
                exact ⟨rfl, goIPath_append_left_cancel segB10' (r'0.2.trans heq), rfl⟩
              | inr r'1 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (r'1.2.trans heq)))
            | inr r =>
              have hsp : pFwd ha hz s hs rest hnn = ⟨⟨X.extA1, .intoNode⟩, X.hAmbA1, segB11, r.1, by simp [segB11, pathLen], r.2, segB11', ⟨_, .wire hwB1'r, _, rfl, hNRB1'⟩, hWB11⟩ := by dsimp only [pFwd]; rw [dif_neg hNeB1A0, dif_neg hNeB1A1, dif_neg hNeB1B0, dif_pos rfl, hp]
              dsimp only; generalize hspEq : pFwd ha hz s hs rest hnn = sp; rw [hsp] at hspEq; subst hspEq
              intro tail' hnn' b' s' r' hs' heq
              cases hp' : peelB1' hz s' r' with
              | inl r'0 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (r'0.2.trans heq)))
              | inr r'1 =>
                have hspB : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = ⟨⟨X.extA1, .intoNode⟩, X.hAmbA1, segB11', r'1.1, by simp [segB11', pathLen], r'1.2, segB11, ⟨_, .wire hwB1r, _, rfl, hNRB1⟩, bkEq_symm hWB11⟩ := by dsimp only [pBwd]; rw [dif_neg hNeB1A0, dif_neg hNeB1A1, dif_neg hNeB1B0, dif_pos rfl, hp']
                generalize hspBEq : pBwd ha hz s' hs' r' (heq.symm ▸ hnn') = spB; rw [hspB] at hspBEq; subst hspBEq
                exact ⟨rfl, goIPath_append_left_cancel segB11' (r'1.2.trans heq), rfl⟩
          · exact False.elim (by rcases hEntryG ha s hs with h | h | h | h; exact hA0 h; exact hA1 h; exact hB0 h; exact hB1 h)
  · -- roundtrip_bwd
    intro a b' z ha hz s' hs' rest' hnn'
    by_cases hA0 : a = ⟨X.extA0, .intoWire⟩
    · subst hA0
      cases hp' : peelA0' hz s' rest' with
      | inl r' =>
        have hsp : pBwd ha hz s' hs' rest' hnn' = ⟨⟨X.extB0, .intoNode⟩, X.hAmbB0, segF00', r'.1, by simp [segF00', pathLen], r'.2, segF00, ⟨_, .wire hwA0, _, rfl, hNRA0⟩, bkEq_symm X.hW00⟩ := by dsimp only [pBwd]; rw [dif_pos rfl, hp']
        dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
        intro tail hnn b s r hs heq
        cases hp : peelA0 hz s r with
        | inl r0 =>
          have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) = ⟨⟨X.extB0, .intoNode⟩, X.hAmbB0, segF00, r0.1, by simp [segF00, pathLen], r0.2, segF00', ⟨_, .wire hwA0', _, rfl, hNRA0'⟩, X.hW00⟩ := by dsimp only [pFwd]; rw [dif_pos rfl, hp]
          generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
          exact ⟨rfl, goIPath_append_left_cancel segF00 (r0.2.trans heq), rfl⟩
        | inr r1 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (goIPath_cons_tail_eq (goIPath_cons_tail_eq (r1.2.trans heq)))))
      | inr r' =>
        have hsp : pBwd ha hz s' hs' rest' hnn' = ⟨⟨X.extB1, .intoNode⟩, X.hAmbB1, segF01', r'.1, by simp [segF01', pathLen], r'.2, segF01, ⟨_, .wire hwA0, _, rfl, hNRA0⟩, bkEq_symm X.hW01⟩ := by dsimp only [pBwd]; rw [dif_pos rfl, hp']
        dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
        intro tail hnn b s r hs heq
        cases hp : peelA0 hz s r with
        | inl r0 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (goIPath_cons_tail_eq (goIPath_cons_tail_eq (r0.2.trans heq)))))
        | inr r1 =>
          have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) = ⟨⟨X.extB1, .intoNode⟩, X.hAmbB1, segF01, r1.1, by simp [segF01, pathLen], r1.2, segF01', ⟨_, .wire hwA0', _, rfl, hNRA0'⟩, X.hW01⟩ := by dsimp only [pFwd]; rw [dif_pos rfl, hp]
          generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
          exact ⟨rfl, goIPath_append_left_cancel segF01 (r1.2.trans heq), rfl⟩
    · by_cases hA1 : a = ⟨X.extA1, .intoWire⟩
      · subst hA1
        cases hp' : peelA1' hz s' rest' with
        | inl r' =>
          have hsp : pBwd ha hz s' hs' rest' hnn' = ⟨⟨X.extB0, .intoNode⟩, X.hAmbB0, segF10', r'.1, by simp [segF10', pathLen], r'.2, segF10, ⟨_, .wire hwA1, _, rfl, hNRA1⟩, bkEq_symm X.hW10⟩ := by dsimp only [pBwd]; rw [dif_neg hNeA1A0, dif_pos rfl, hp']
          dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
          intro tail hnn b s r hs heq
          cases hp : peelA1 hz s r with
          | inl r0 =>
            have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) = ⟨⟨X.extB0, .intoNode⟩, X.hAmbB0, segF10, r0.1, by simp [segF10, pathLen], r0.2, segF10', ⟨_, .wire hwA1', _, rfl, hNRA1'⟩, X.hW10⟩ := by dsimp only [pFwd]; rw [dif_neg hNeA1A0, dif_pos rfl, hp]
            generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
            exact ⟨rfl, goIPath_append_left_cancel segF10 (r0.2.trans heq), rfl⟩
          | inr r1 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (goIPath_cons_tail_eq (goIPath_cons_tail_eq (r1.2.trans heq)))))
        | inr r' =>
          have hsp : pBwd ha hz s' hs' rest' hnn' = ⟨⟨X.extB1, .intoNode⟩, X.hAmbB1, segF11', r'.1, by simp [segF11', pathLen], r'.2, segF11, ⟨_, .wire hwA1, _, rfl, hNRA1⟩, bkEq_symm X.hW11⟩ := by dsimp only [pBwd]; rw [dif_neg hNeA1A0, dif_pos rfl, hp']
          dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
          intro tail hnn b s r hs heq
          cases hp : peelA1 hz s r with
          | inl r0 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (goIPath_cons_tail_eq (goIPath_cons_tail_eq (r0.2.trans heq)))))
          | inr r1 =>
            have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) = ⟨⟨X.extB1, .intoNode⟩, X.hAmbB1, segF11, r1.1, by simp [segF11, pathLen], r1.2, segF11', ⟨_, .wire hwA1', _, rfl, hNRA1'⟩, X.hW11⟩ := by dsimp only [pFwd]; rw [dif_neg hNeA1A0, dif_pos rfl, hp]
            generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
            exact ⟨rfl, goIPath_append_left_cancel segF11 (r1.2.trans heq), rfl⟩
      · by_cases hB0 : a = ⟨X.extB0, .intoWire⟩
        · subst hB0
          cases hp' : peelB0' hz s' rest' with
          | inl r' =>
            have hsp : pBwd ha hz s' hs' rest' hnn' = ⟨⟨X.extA0, .intoNode⟩, X.hAmbA0, segB00', r'.1, by simp [segB00', pathLen], r'.2, segB00, ⟨_, .wire hwB0r, _, rfl, hNRB0⟩, bkEq_symm hWB00⟩ := by dsimp only [pBwd]; rw [dif_neg hNeB0A0, dif_neg hNeB0A1, dif_pos rfl, hp']
            dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
            intro tail hnn b s r hs heq
            cases hp : peelB0 hz s r with
            | inl r0 =>
              have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) = ⟨⟨X.extA0, .intoNode⟩, X.hAmbA0, segB00, r0.1, by simp [segB00, pathLen], r0.2, segB00', ⟨_, .wire hwB0'r, _, rfl, hNRB0'⟩, hWB00⟩ := by dsimp only [pFwd]; rw [dif_neg hNeB0A0, dif_neg hNeB0A1, dif_pos rfl, hp]
              generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
              exact ⟨rfl, goIPath_append_left_cancel segB00 (r0.2.trans heq), rfl⟩
            | inr r1 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (goIPath_cons_tail_eq (goIPath_cons_tail_eq (r1.2.trans heq)))))
          | inr r' =>
            have hsp : pBwd ha hz s' hs' rest' hnn' = ⟨⟨X.extA1, .intoNode⟩, X.hAmbA1, segB01', r'.1, by simp [segB01', pathLen], r'.2, segB01, ⟨_, .wire hwB0r, _, rfl, hNRB0⟩, bkEq_symm hWB01⟩ := by dsimp only [pBwd]; rw [dif_neg hNeB0A0, dif_neg hNeB0A1, dif_pos rfl, hp']
            dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
            intro tail hnn b s r hs heq
            cases hp : peelB0 hz s r with
            | inl r0 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (goIPath_cons_tail_eq (goIPath_cons_tail_eq (r0.2.trans heq)))))
            | inr r1 =>
              have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) = ⟨⟨X.extA1, .intoNode⟩, X.hAmbA1, segB01, r1.1, by simp [segB01, pathLen], r1.2, segB01', ⟨_, .wire hwB0'r, _, rfl, hNRB0'⟩, hWB01⟩ := by dsimp only [pFwd]; rw [dif_neg hNeB0A0, dif_neg hNeB0A1, dif_pos rfl, hp]
              generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
              exact ⟨rfl, goIPath_append_left_cancel segB01 (r1.2.trans heq), rfl⟩
        · by_cases hB1 : a = ⟨X.extB1, .intoWire⟩
          · subst hB1
            cases hp' : peelB1' hz s' rest' with
            | inl r' =>
              have hsp : pBwd ha hz s' hs' rest' hnn' = ⟨⟨X.extA0, .intoNode⟩, X.hAmbA0, segB10', r'.1, by simp [segB10', pathLen], r'.2, segB10, ⟨_, .wire hwB1r, _, rfl, hNRB1⟩, bkEq_symm hWB10⟩ := by dsimp only [pBwd]; rw [dif_neg hNeB1A0, dif_neg hNeB1A1, dif_neg hNeB1B0, dif_pos rfl, hp']
              dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
              intro tail hnn b s r hs heq
              cases hp : peelB1 hz s r with
              | inl r0 =>
                have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) = ⟨⟨X.extA0, .intoNode⟩, X.hAmbA0, segB10, r0.1, by simp [segB10, pathLen], r0.2, segB10', ⟨_, .wire hwB1'r, _, rfl, hNRB1'⟩, hWB10⟩ := by dsimp only [pFwd]; rw [dif_neg hNeB1A0, dif_neg hNeB1A1, dif_neg hNeB1B0, dif_pos rfl, hp]
                generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
                exact ⟨rfl, goIPath_append_left_cancel segB10 (r0.2.trans heq), rfl⟩
              | inr r1 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (goIPath_cons_tail_eq (goIPath_cons_tail_eq (r1.2.trans heq)))))
            | inr r' =>
              have hsp : pBwd ha hz s' hs' rest' hnn' = ⟨⟨X.extA1, .intoNode⟩, X.hAmbA1, segB11', r'.1, by simp [segB11', pathLen], r'.2, segB11, ⟨_, .wire hwB1r, _, rfl, hNRB1⟩, bkEq_symm hWB11⟩ := by dsimp only [pBwd]; rw [dif_neg hNeB1A0, dif_neg hNeB1A1, dif_neg hNeB1B0, dif_pos rfl, hp']
              dsimp only; generalize hspEq : pBwd ha hz s' hs' rest' hnn' = sp; rw [hsp] at hspEq; subst hspEq
              intro tail hnn b s r hs heq
              cases hp : peelB1 hz s r with
              | inl r0 => exact False.elim (goIPath_cons_cell_port_ne (by decide) (goIPath_cons_tail_eq (goIPath_cons_tail_eq (goIPath_cons_tail_eq (r0.2.trans heq)))))
              | inr r1 =>
                have hspF : pFwd ha hz s hs r (heq.symm ▸ hnn) = ⟨⟨X.extA1, .intoNode⟩, X.hAmbA1, segB11, r1.1, by simp [segB11, pathLen], r1.2, segB11', ⟨_, .wire hwB1'r, _, rfl, hNRB1'⟩, hWB11⟩ := by dsimp only [pFwd]; rw [dif_neg hNeB1A0, dif_neg hNeB1A1, dif_neg hNeB1B0, dif_pos rfl, hp]
                generalize hspFEq : pFwd ha hz s hs r (heq.symm ▸ hnn) = spF; rw [hspF] at hspFEq; subst hspFEq
                exact ⟨rfl, goIPath_append_left_cancel segB11 (r1.2.trans heq), rfl⟩
          · exact False.elim (by rcases hEntryG' ha s' hs' with h | h | h | h; exact hA0 h; exact hA1 h; exact hB0 h; exact hB1 h)

/-! ### 4.2 Concrete S8S10 Rewrite Rules (`S8S10Step`) & Exact Trace-Preserving Surgery Theorem -/

/-- Helper: 5-step weight congruence lifting a middle 3-step `BKEq` (`dupComm`). -/
theorem bkEq_w5_of_mid3 {w1 w2 wM wM' : FWeight} {cwC cwD cwA cwB : BKWeight}
    (hMid : BKEq (.cat cwA (.cat (.bk wM) cwB)) (.cat cwC (.cat (.bk wM') cwD))) :
    BKEq (w5 w1 cwC wM' cwD w2) (w5 w1 cwA wM cwB w2) := by
  dsimp only [w5]
  have hLift : ∀ (x y z : BKWeight),
      BKEq (.cat x (.cat y (.cat z (.cat (.bk w2) .id))))
           (.cat (.cat x (.cat y z)) (.bk w2)) := fun x y z => by
    have h1 := bkEq_cat_congr (bkEq_refl z) (bkEq_id_right (.bk w2))
    have h2 := bkEq_cat_congr (bkEq_refl y) h1
    have h3 := bkEq_cat_congr (bkEq_refl x) (bkEq_trans h2 (bkEq_symm (bkEq_cat_assoc y z (.bk w2))))
    exact bkEq_trans h3 (bkEq_symm (bkEq_cat_assoc x (.cat y z) (.bk w2)))
  exact bkEq_cat_congr (bkEq_refl (.bk w1))
    (bkEq_trans (hLift cwC (.bk wM') cwD)
      (bkEq_trans (bkEq_cat_congr (bkEq_symm hMid) (bkEq_refl (.bk w2)))
        (bkEq_symm (hLift cwA (.bk wM) cwB))))

theorem bkEq_bk_id : BKEq (.bk .id) .id := fun _ _ => Iff.rfl

/-- Helper: 5-step weight congruence for `dupApp` (`w` absorbed into left outer wire `wA · w`, `.id` on crossbar). -/
theorem bkEq_w5_dupApp {wA w wB : FWeight} {cwA cwB cwC cwD : BKWeight}
    (hMid : BKEq (.cat cwA (.cat (.bk w) cwB)) (.cat (.bk w) (.cat cwC cwD))) :
    BKEq (w5 (.cat wA w) cwC .id cwD wB) (w5 wA cwA w cwB wB) := by
  dsimp only [w5]
  have hL : BKEq (.cat (.bk (.cat wA w)) (.cat cwC (.cat (.bk .id) (.cat cwD (.cat (.bk wB) .id)))))
                 (.cat (.bk wA) (.cat (.cat (.bk w) (.cat cwC cwD)) (.bk wB))) := by
    have h1 := bkEq_cat_congr (bkEq_refl cwD) (bkEq_id_right (.bk wB))
    have h2 := bkEq_trans (bkEq_cat_congr bkEq_bk_id h1) (bkEq_id_left (.cat cwD (.bk wB)))
    have h3 := bkEq_trans (bkEq_cat_congr (bkEq_refl cwC) h2) (bkEq_symm (bkEq_cat_assoc cwC cwD (.bk wB)))
    have h4 := bkEq_cat_congr (bkEq_symm (bkEq_bk_cat wA w)) h3
    have h5 := bkEq_cat_assoc (.bk wA) (.bk w) (.cat (.cat cwC cwD) (.bk wB))
    have h6 := bkEq_cat_congr (bkEq_refl (.bk wA)) (bkEq_symm (bkEq_cat_assoc (.bk w) (.cat cwC cwD) (.bk wB)))
    exact bkEq_trans h4 (bkEq_trans h5 h6)
  have hR : BKEq (.cat (.bk wA) (.cat cwA (.cat (.bk w) (.cat cwB (.cat (.bk wB) .id)))))
                 (.cat (.bk wA) (.cat (.cat cwA (.cat (.bk w) cwB)) (.bk wB))) := by
    have h1 := bkEq_cat_congr (bkEq_refl cwB) (bkEq_id_right (.bk wB))
    have h2 := bkEq_trans (bkEq_cat_congr (bkEq_refl (.bk w)) h1) (bkEq_symm (bkEq_cat_assoc (.bk w) cwB (.bk wB)))
    have h3 := bkEq_trans (bkEq_cat_congr (bkEq_refl cwA) h2) (bkEq_symm (bkEq_cat_assoc cwA (.cat (.bk w) cwB) (.bk wB)))
    exact bkEq_cat_congr (bkEq_refl (.bk wA)) h3
  exact bkEq_trans hL (bkEq_trans (bkEq_cat_congr (bkEq_refl (.bk wA)) (bkEq_cat_congr (bkEq_symm hMid) (bkEq_refl (.bk wB)))) (bkEq_symm hR))

/-- Helper: 5-step weight congruence for `dupLam` (`w` absorbed into right outer wire `w · wB`, `.id` on crossbar). -/
theorem bkEq_w5_dupLam {wA w wB : FWeight} {cwA cwB cwC cwD : BKWeight}
    (hMid : BKEq (.cat cwA (.cat (.bk w) cwB)) (.cat cwC (.cat cwD (.bk w)))) :
    BKEq (w5 wA cwC .id cwD (.cat w wB)) (w5 wA cwA w cwB wB) := by
  dsimp only [w5]
  have hL : BKEq (.cat cwC (.cat (.bk .id) (.cat cwD (.cat (.bk (.cat w wB)) .id))))
                 (.cat (.cat cwC (.cat cwD (.bk w))) (.bk wB)) := by
    have h1 := bkEq_trans (bkEq_id_right (.bk (.cat w wB))) (bkEq_symm (bkEq_bk_cat w wB))
    have h2 := bkEq_trans (bkEq_cat_congr (bkEq_refl cwD) h1) (bkEq_symm (bkEq_cat_assoc cwD (.bk w) (.bk wB)))
    have h3 := bkEq_trans (bkEq_cat_congr bkEq_bk_id h2) (bkEq_id_left (.cat (.cat cwD (.bk w)) (.bk wB)))
    exact bkEq_trans (bkEq_cat_congr (bkEq_refl cwC) h3) (bkEq_symm (bkEq_cat_assoc cwC (.cat cwD (.bk w)) (.bk wB)))
  have hR : BKEq (.cat cwA (.cat (.bk w) (.cat cwB (.cat (.bk wB) .id))))
                 (.cat (.cat cwA (.cat (.bk w) cwB)) (.bk wB)) := by
    have h1 := bkEq_cat_congr (bkEq_refl cwB) (bkEq_id_right (.bk wB))
    have h2 := bkEq_trans (bkEq_cat_congr (bkEq_refl (.bk w)) h1) (bkEq_symm (bkEq_cat_assoc (.bk w) cwB (.bk wB)))
    exact bkEq_trans (bkEq_cat_congr (bkEq_refl cwA) h2) (bkEq_symm (bkEq_cat_assoc cwA (.cat (.bk w) cwB) (.bk wB)))
  exact bkEq_cat_congr (bkEq_refl (.bk wA))
    (bkEq_trans hL (bkEq_trans (bkEq_cat_congr (bkEq_symm hMid) (bkEq_refl (.bk wB))) (bkEq_symm hR)))

/-- Structural congruence of undirected interaction nets (list permutation + wire orientation
    equivalence `u —w→ v ≡ v —w⁻¹→ u` on the exact same cells and undirected wires). -/
structure GraphEquiv (G1 G2 : GoIGraph) where
  wf1       : WellFormed G1
  wf2       : WellFormed G2
  exts_eq   : G2.exts = G1.exts
  nodes_iff : ∀ nid c, HasNode G1 nid c ↔ HasNode G2 nid c
  wires_fwd : ∀ u v w, HasWire G1 u v w → ∃ w', HasWire G2 u v w' ∧ FEq w' w
  wires_bwd : ∀ u v w', HasWire G2 u v w' → ∃ w, HasWire G1 u v w ∧ FEq w w'

/-- Constructive unique wire lookup in a well-formed graph given existence. -/
private def findWireMatching {G : GoIGraph} (u v : Endpoint)
    (hex : ∃ w, HasWire G u v w) : Σ' (w : FWeight), HasWire G u v w :=
  let rec go : (ws : List Wire) →
      (∃ w, (⟨u, v, w⟩ ∈ ws) ∨ (∃ w0, ⟨v, u, w0⟩ ∈ ws ∧ w = .rev w0)) →
      (∀ e ∈ ws, e ∈ G.wires) →
      Σ' (w : FWeight), HasWire G u v w
    | [], h, _ => False.elim (by rcases h with ⟨_, h1 | ⟨_, h1, _⟩⟩ <;> cases h1)
    | e :: es, h, hsub =>
      if h1 : e.src = u ∧ e.dst = v then
        ⟨e.w, Or.inl (by
          have hm := hsub e (List.Mem.head _)
          rcases e with ⟨esrc, edst, ew⟩
          rcases h1 with ⟨rfl, rfl⟩
          exact hm)⟩
      else if h2 : e.src = v ∧ e.dst = u then
        ⟨.rev e.w, Or.inr ⟨e.w, by
          have hm := hsub e (List.Mem.head _)
          rcases e with ⟨esrc, edst, ew⟩
          rcases h2 with ⟨rfl, rfl⟩
          exact hm, rfl⟩⟩
      else
        go es (by
          rcases h with ⟨w, hm | ⟨w0, hm, hw⟩⟩
          · cases hm with
            | head => exact absurd ⟨rfl, rfl⟩ h1
            | tail _ htl => exact ⟨w, Or.inl htl⟩
          · cases hm with
            | head => exact absurd ⟨rfl, rfl⟩ h2
            | tail _ htl => exact ⟨w, Or.inr ⟨w0, htl, hw⟩⟩)
          (fun x hx => hsub x (List.Mem.tail _ hx))
  go G.wires hex (fun _ h => h)

def GraphEquiv.toPatchKit {G1 G2 : GoIGraph} (Q : GraphEquiv G1 G2) : PatchKit G1 G2 where
  exts_eq      := Q.exts_eq
  isAmb        := fun _ => true
  ext_amb      := fun _ => rfl
  isAmbStepG   := fun _ => true
  isAmbStepG'  := fun _ => true
  ambFwd       := fun s _ _ =>
    match s with
    | .wire (u := u) (v := v) (w := w) hw =>
        let r := findWireMatching (G := G2) u v (by rcases Q.wires_fwd u v w hw with ⟨w', hw', _⟩; exact ⟨w', hw'⟩)
        ⟨.wire r.2, rfl, rfl, by
          dsimp only [stepWeight]
          rcases Q.wires_fwd u v w hw with ⟨w', hw', hfeq⟩
          have heq := (hasWire_unique Q.wf2 r.2 hw').2
          rw [heq]; exact bkEq_bk_congr hfeq⟩
    | .cell hn hc => ⟨.cell ((Q.nodes_iff _ _).mp hn) hc, rfl, rfl, bkEq_refl _⟩
  ambBwd       := fun s' _ _ =>
    match s' with
    | .wire (u := u) (v := v) (w := w') hw' =>
        let r := findWireMatching (G := G1) u v (by rcases Q.wires_bwd u v w' hw' with ⟨w, hw, _⟩; exact ⟨w, hw⟩)
        ⟨.wire r.2, rfl, rfl, by
          dsimp only [stepWeight]
          rcases Q.wires_bwd u v w' hw' with ⟨w, hw, hfeq⟩
          have heq := (hasWire_unique Q.wf1 r.2 hw).2
          rw [heq]; exact bkEq_bk_congr hfeq⟩
    | .cell hn' hc => ⟨.cell ((Q.nodes_iff _ _).mpr hn') hc, rfl, rfl, bkEq_refl _⟩
  amb_left_inv := fun s _ _ => by
    cases s with
    | wire hw => exact step_wire_unique Q.wf1 _ hw
    | cell _ _ => rfl
  amb_right_inv := fun s' _ _ => by
    cases s' with
    | wire hw' => exact step_wire_unique Q.wf2 _ hw'
    | cell _ _ => rfl
  patchFwd      := fun _ _ _ hs => nomatch hs
  patchBwd      := fun _ _ _ hs' => nomatch hs'
  roundtrip_fwd := fun _ _ _ hs => nomatch hs
  roundtrip_bwd := fun _ _ _ hs' => nomatch hs'

/-- Constructive data witnessing a single concrete local S8S10 interaction-net rewrite step `G ⟶ G'`
    across EVERY S8S10 rule family (`beta`, `betaLoop`, `dupAnn`, `dupAnnLoop`, `dupComm`,
    `dupApp`, `dupLam`, `era`, `demandAnn`, `demandAbsorb`, plus undirected net presentation `equiv`). -/
inductive S8S10StepData (G G' : GoIGraph) : Type where
  | beta
      (core : AmbCore G G') (idA idB : Nat) (sc w : FWeight)
      (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight)
      (hAmbA0 : core.isAmb extA0 = true) (hAmbA1 : core.isAmb extA1 = true)
      (hAmbB0 : core.isAmb extB0 = true) (hAmbB1 : core.isAmb extB1 = true)
      (hLocN_G  : core.locNodesG = [(idA, .lam sc), (idB, .app)])
      (hLocN_G' : core.locNodesG' = [])
      (hLocW_G  : core.locWiresG =
        [⟨extA0, .node idA .aux0, wA0⟩, ⟨extA1, .node idA .aux1, wA1⟩,
         ⟨.node idA .prin, .node idB .prin, w⟩,
         ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩])
      (hLocW_G' : core.locWiresG' =
        [⟨extA0, extB0, .cat wA0 (.cat (.cat sc w) wB0)⟩,
         ⟨extA1, extB1, .cat wA1 (.cat (.cat sc w) wB1)⟩])
  | betaLoop
      (core : AmbCore G G') (idA idB : Nat) (sc wLoop w : FWeight)
      (extB0 extB1 : Endpoint) (wB0 wB1 : FWeight)
      (hAmbB0 : core.isAmb extB0 = true) (hAmbB1 : core.isAmb extB1 = true)
      (hLocN_G  : core.locNodesG = [(idA, .lam sc), (idB, .app)])
      (hLocN_G' : core.locNodesG' = [])
      (hLocW_G  : core.locWiresG =
        [⟨.node idA .aux0, .node idA .aux1, wLoop⟩,
         ⟨.node idA .prin, .node idB .prin, w⟩,
         ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩])
      (hLocW_G' : core.locWiresG' =
        [⟨extB0, extB1, .cat (.rev wB0) (.cat (.rev (.cat sc w)) (.cat wLoop (.cat (.cat sc w) wB1)))⟩])
  | dupAnn
      (core : AmbCore G G') (idA idB : Nat) (pA w pB : FWeight)
      (hAnn : fanPairingVerdict pA w pB = true)
      (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight)
      (hAmbA0 : core.isAmb extA0 = true) (hAmbA1 : core.isAmb extA1 = true)
      (hAmbB0 : core.isAmb extB0 = true) (hAmbB1 : core.isAmb extB1 = true)
      (hLocN_G  : core.locNodesG = [(idA, .dupPos pA), (idB, .dupNeg pB)])
      (hLocN_G' : core.locNodesG' = [])
      (hLocW_G  : core.locWiresG =
        [⟨extA0, .node idA .aux0, wA0⟩, ⟨extA1, .node idA .aux1, wA1⟩,
         ⟨.node idA .prin, .node idB .prin, w⟩,
         ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩])
      (hLocW_G' : core.locWiresG' =
        [⟨extA0, extB0, .cat wA0 (.cat w wB0)⟩,
         ⟨extA1, extB1, .cat wA1 (.cat w wB1)⟩])
  | dupAnnLoop
      (core : AmbCore G G') (idA idB : Nat) (pA wLoop w pB : FWeight)
      (hAnn : fanPairingVerdict pA w pB = true)
      (extB0 extB1 : Endpoint) (wB0 wB1 : FWeight)
      (hAmbB0 : core.isAmb extB0 = true) (hAmbB1 : core.isAmb extB1 = true)
      (hLocN_G  : core.locNodesG = [(idA, .dupPos pA), (idB, .dupNeg pB)])
      (hLocN_G' : core.locNodesG' = [])
      (hLocW_G  : core.locWiresG =
        [⟨.node idA .aux0, .node idA .aux1, wLoop⟩,
         ⟨.node idA .prin, .node idB .prin, w⟩,
         ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩])
      (hLocW_G' : core.locWiresG' =
        [⟨extB0, extB1, .cat (.rev wB0) (.cat (.rev w) (.cat wLoop (.cat w wB1)))⟩])
  | dupComm
      (core : AmbCore G G') (idA idB idC0 idC1 idD0 idD1 : Nat)
      (pA w pB : FWeight) (hComm : fanPairingVerdict pA w pB = false)
      (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight)
      (hAmbA0 : core.isAmb extA0 = true) (hAmbA1 : core.isAmb extA1 = true)
      (hAmbB0 : core.isAmb extB0 = true) (hAmbB1 : core.isAmb extB1 = true)
      (hLocN_G  : core.locNodesG = [(idA, .dupPos pA), (idB, .dupNeg pB)])
      (hLocN_G' : core.locNodesG' =
        [(idC0, .dupNeg (.cat pB (.rev w))), (idC1, .dupNeg (.cat pB (.rev w))),
         (idD0, .dupPos (.cat pA w)),        (idD1, .dupPos (.cat pA w))])
      (hLocW_G  : core.locWiresG =
        [⟨extA0, .node idA .aux0, wA0⟩, ⟨extA1, .node idA .aux1, wA1⟩,
         ⟨.node idA .prin, .node idB .prin, w⟩,
         ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩])
      (hLocW_G' : core.locWiresG' =
        [⟨extA0, .node idC0 .prin, wA0⟩, ⟨extA1, .node idC1 .prin, wA1⟩,
         ⟨.node idD0 .prin, extB0, wB0⟩, ⟨.node idD1 .prin, extB1, wB1⟩,
         ⟨.node idC0 .aux0, .node idD0 .aux0, w⟩, ⟨.node idC0 .aux1, .node idD1 .aux0, w⟩,
         ⟨.node idC1 .aux0, .node idD0 .aux1, w⟩, ⟨.node idC1 .aux1, .node idD1 .aux1, w⟩])
  | dupApp
      (core : AmbCore G G') (idA idB idC0 idC1 idD0 idD1 : Nat)
      (pA w : FWeight)
      (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight)
      (hAmbA0 : core.isAmb extA0 = true) (hAmbA1 : core.isAmb extA1 = true)
      (hAmbB0 : core.isAmb extB0 = true) (hAmbB1 : core.isAmb extB1 = true)
      (hLocN_G  : core.locNodesG = [(idA, .dupPos pA), (idB, .app)])
      (hLocN_G' : core.locNodesG' =
        [(idC0, .app), (idC1, .app),
         (idD0, .dupNeg (.cat pA w)), (idD1, .dupPos (.cat pA w))])
      (hLocW_G  : core.locWiresG =
        [⟨extA0, .node idA .aux0, wA0⟩, ⟨extA1, .node idA .aux1, wA1⟩,
         ⟨.node idA .prin, .node idB .prin, w⟩,
         ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩])
      (hLocW_G' : core.locWiresG' =
        [⟨extA0, .node idC0 .prin, .cat wA0 w⟩, ⟨extA1, .node idC1 .prin, .cat wA1 w⟩,
         ⟨.node idD0 .prin, extB0, wB0⟩,        ⟨.node idD1 .prin, extB1, wB1⟩,
         ⟨.node idC0 .aux0, .node idD0 .aux0, .id⟩, ⟨.node idC0 .aux1, .node idD1 .aux0, .id⟩,
         ⟨.node idC1 .aux0, .node idD0 .aux1, .id⟩, ⟨.node idC1 .aux1, .node idD1 .aux1, .id⟩])
  | dupLam
      (core : AmbCore G G') (idA idB idC0 idC1 idD0 idD1 : Nat)
      (sc w pB : FWeight)
      (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight)
      (hAmbA0 : core.isAmb extA0 = true) (hAmbA1 : core.isAmb extA1 = true)
      (hAmbB0 : core.isAmb extB0 = true) (hAmbB1 : core.isAmb extB1 = true)
      (hLocN_G  : core.locNodesG = [(idA, .lam sc), (idB, .dupNeg pB)])
      (hLocN_G' : core.locNodesG' =
        [(idC0, .dupPos (.cat pB (.rev (.cat sc w)))), (idC1, .dupNeg (.cat pB (.rev (.cat sc w)))),
         (idD0, .lam sc), (idD1, .lam sc)])
      (hLocW_G  : core.locWiresG =
        [⟨extA0, .node idA .aux0, wA0⟩, ⟨extA1, .node idA .aux1, wA1⟩,
         ⟨.node idA .prin, .node idB .prin, w⟩,
         ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩])
      (hLocW_G' : core.locWiresG' =
        [⟨extA0, .node idC0 .prin, wA0⟩, ⟨extA1, .node idC1 .prin, wA1⟩,
         ⟨.node idD0 .prin, extB0, .cat w wB0⟩, ⟨.node idD1 .prin, extB1, .cat w wB1⟩,
         ⟨.node idC0 .aux0, .node idD0 .aux0, .id⟩, ⟨.node idC0 .aux1, .node idD1 .aux0, .id⟩,
         ⟨.node idC1 .aux0, .node idD0 .aux1, .id⟩, ⟨.node idC1 .aux1, .node idD1 .aux1, .id⟩])
  | era
      (E : EraSpec G G')
      (eraPort : Nat → Port)
      (hEraLocNodes : ∀ eid c, (eid, c) ∈ E.core.locNodesG' → c = .eraPos ∨ c = .eraNeg)
      (hEraMatch : ∀ e ∈ E.core.locWiresG',
        (∃ eid, e.dst = .node eid .prin ∧ E.core.isAmb e.src = true ∧
          HasWire G e.src (.node E.idOther (eraPort eid)) e.w) ∨
        (∃ eid, e.src = .node eid .prin ∧ E.core.isAmb e.dst = true ∧
          HasWire G (.node E.idOther (eraPort eid)) e.dst e.w))
  | demandAnn    (D : DemandAnnSpec G G')
  | demandAbsorb (D : DemandAbsorbSpec G G')
  | equiv        (Q : GraphEquiv G G')

/-- Every concrete S8S10 rewrite step compiles directly to a symmetric `PatchKit G G'`. -/
def S8S10StepData.toPatchKit {G G' : GoIGraph} : S8S10StepData G G' → PatchKit G G'
  | .beta core idA idB sc w extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1 hA0 hA1 hB0 hB1 hNG hNG' hWG hWG' =>
      Elim2Spec.toPatchKit
        { core := core, idA := idA, idB := idB, cA := .lam sc, cB := .app,
          w := w, wMid := .cat sc w,
          extA0 := extA0, extA1 := extA1, extB0 := extB0, extB1 := extB1,
          wA0 := wA0, wA1 := wA1, wB0 := wB0, wB1 := wB1,
          hAmbA0 := hA0, hAmbA1 := hA1, hAmbB0 := hB0, hAmbB1 := hB1,
          cwA0p := _, cwA1p := _, cwAp0 := _, cwAp1 := _,
          cwBp0 := _, cwBp1 := _, cwB0p := _, cwB1p := _,
          hcA0p := rfl, hcA1p := rfl, hcAp0 := rfl, hcAp1 := rfl,
          hcBp0 := rfl, hcBp1 := rfl, hcB0p := rfl, hcB1p := rfl,
          hMatch0 := bkEq_beta_exact sc w false false,
          hMatch1 := bkEq_beta_exact sc w true true,
          hZero01 := bkEq_beta_exact sc w false true,
          hZero10 := bkEq_beta_exact sc w true false,
          hLocN_G := hNG, hLocN_G' := hNG', hLocW_G := hWG, hLocW_G' := hWG' }
  | .betaLoop core idA idB sc wLoop w extB0 extB1 wB0 wB1 hB0 hB1 hNG hNG' hWG hWG' =>
      Elim2LoopSpec.toPatchKit
        { core := core, idA := idA, idB := idB, cA := .lam sc, cB := .app,
          wLoop := wLoop, w := w, wMid := .cat sc w,
          extB0 := extB0, extB1 := extB1, wB0 := wB0, wB1 := wB1,
          hAmbB0 := hB0, hAmbB1 := hB1,
          cwA0p := _, cwA1p := _, cwAp0 := _, cwAp1 := _,
          cwBp0 := _, cwBp1 := _, cwB0p := _, cwB1p := _,
          hcA0p := rfl, hcA1p := rfl, hcAp0 := rfl, hcAp1 := rfl,
          hcBp0 := rfl, hcBp1 := rfl, hcB0p := rfl, hcB1p := rfl,
          hMatch0 := bkEq_beta_exact sc w false false,
          hMatch1 := bkEq_beta_exact sc w true true,
          hZero01 := bkEq_beta_exact sc w false true,
          hZero10 := bkEq_beta_exact sc w true false,
          hLocN_G := hNG, hLocN_G' := hNG', hLocW_G := hWG, hLocW_G' := hWG' }
  | .dupAnn core idA idB pA w pB hAnn extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1 hA0 hA1 hB0 hB1 hNG hNG' hWG hWG' =>
      Elim2Spec.toPatchKit
        { core := core, idA := idA, idB := idB, cA := .dupPos pA, cB := .dupNeg pB,
          w := w, wMid := w,
          extA0 := extA0, extA1 := extA1, extB0 := extB0, extB1 := extB1,
          wA0 := wA0, wA1 := wA1, wB0 := wB0, wB1 := wB1,
          hAmbA0 := hA0, hAmbA1 := hA1, hAmbB0 := hB0, hAmbB1 := hB1,
          cwA0p := _, cwA1p := _, cwAp0 := _, cwAp1 := _,
          cwBp0 := _, cwBp1 := _, cwB0p := _, cwB1p := _,
          hcA0p := rfl, hcA1p := rfl, hcAp0 := rfl, hcAp1 := rfl,
          hcBp0 := rfl, hcBp1 := rfl, hcB0p := rfl, hcB1p := rfl,
          hMatch0 := bkEq_dupAnn_exact hAnn false false,
          hMatch1 := bkEq_dupAnn_exact hAnn true true,
          hZero01 := bkEq_dupAnn_exact hAnn false true,
          hZero10 := bkEq_dupAnn_exact hAnn true false,
          hLocN_G := hNG, hLocN_G' := hNG', hLocW_G := hWG, hLocW_G' := hWG' }
  | .dupAnnLoop core idA idB pA wLoop w pB hAnn extB0 extB1 wB0 wB1 hB0 hB1 hNG hNG' hWG hWG' =>
      Elim2LoopSpec.toPatchKit
        { core := core, idA := idA, idB := idB, cA := .dupPos pA, cB := .dupNeg pB,
          wLoop := wLoop, w := w, wMid := w,
          extB0 := extB0, extB1 := extB1, wB0 := wB0, wB1 := wB1,
          hAmbB0 := hB0, hAmbB1 := hB1,
          cwA0p := _, cwA1p := _, cwAp0 := _, cwAp1 := _,
          cwBp0 := _, cwBp1 := _, cwB0p := _, cwB1p := _,
          hcA0p := rfl, hcA1p := rfl, hcAp0 := rfl, hcAp1 := rfl,
          hcBp0 := rfl, hcBp1 := rfl, hcB0p := rfl, hcB1p := rfl,
          hMatch0 := bkEq_dupAnn_exact hAnn false false,
          hMatch1 := bkEq_dupAnn_exact hAnn true true,
          hZero01 := bkEq_dupAnn_exact hAnn false true,
          hZero10 := bkEq_dupAnn_exact hAnn true false,
          hLocN_G := hNG, hLocN_G' := hNG', hLocW_G := hWG, hLocW_G' := hWG' }
  | .dupComm core idA idB idC0 idC1 idD0 idD1 pA w pB hComm extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1 hA0 hA1 hB0 hB1 hNG hNG' hWG hWG' =>
      Crossbar4Spec.toPatchKit
        { core := core, idA := idA, idB := idB, cA := .dupPos pA, cB := .dupNeg pB,
          idC0 := idC0, idC1 := idC1, idD0 := idD0, idD1 := idD1,
          cC0 := .dupNeg (.cat pB (.rev w)), cC1 := .dupNeg (.cat pB (.rev w)),
          cD0 := .dupPos (.cat pA w), cD1 := .dupPos (.cat pA w),
          extA0 := extA0, extA1 := extA1, extB0 := extB0, extB1 := extB1,
          hAmbA0 := hA0, hAmbA1 := hA1, hAmbB0 := hB0, hAmbB1 := hB1,
          wA0 := wA0, wA1 := wA1, w := w, wB0 := wB0, wB1 := wB1,
          wA0' := wA0, wA1' := wA1, wB0' := wB0, wB1' := wB1,
          w00 := w, w01 := w, w10 := w, w11 := w,
          cwA0p := _, cwA1p := _, cwAp0 := _, cwAp1 := _, cwBp0 := _, cwBp1 := _, cwB0p := _, cwB1p := _,
          hcA0p := rfl, hcA1p := rfl, hcAp0 := rfl, hcAp1 := rfl, hcBp0 := rfl, hcBp1 := rfl, hcB0p := rfl, hcB1p := rfl,
          cwC0p0 := _, cwC0p1 := _, cwC00p := _, cwC01p := _, cwC1p0 := _, cwC1p1 := _, cwC10p := _, cwC11p := _,
          cwD00p := _, cwD01p := _, cwD0p0 := _, cwD0p1 := _, cwD10p := _, cwD11p := _, cwD1p0 := _, cwD1p1 := _,
          hcC0p0 := rfl, hcC0p1 := rfl, hcC00p := rfl, hcC01p := rfl, hcC1p0 := rfl, hcC1p1 := rfl, hcC10p := rfl, hcC11p := rfl,
          hcD00p := rfl, hcD01p := rfl, hcD0p0 := rfl, hcD0p1 := rfl, hcD10p := rfl, hcD11p := rfl, hcD1p0 := rfl, hcD1p1 := rfl,
          hW00 := bkEq_w5_of_mid3 (bkEq_dupComm_exact hComm false false),
          hW01 := bkEq_w5_of_mid3 (bkEq_dupComm_exact hComm false true),
          hW10 := bkEq_w5_of_mid3 (bkEq_dupComm_exact hComm true false),
          hW11 := bkEq_w5_of_mid3 (bkEq_dupComm_exact hComm true true),
          hLocN_G := hNG, hLocN_G' := hNG', hLocW_G := hWG, hLocW_G' := hWG' }
  | .dupApp core idA idB idC0 idC1 idD0 idD1 pA w extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1 hA0 hA1 hB0 hB1 hNG hNG' hWG hWG' =>
      Crossbar4Spec.toPatchKit
        { core := core, idA := idA, idB := idB, cA := .dupPos pA, cB := .app,
          idC0 := idC0, idC1 := idC1, idD0 := idD0, idD1 := idD1,
          cC0 := .app, cC1 := .app,
          cD0 := .dupNeg (.cat pA w), cD1 := .dupPos (.cat pA w),
          extA0 := extA0, extA1 := extA1, extB0 := extB0, extB1 := extB1,
          hAmbA0 := hA0, hAmbA1 := hA1, hAmbB0 := hB0, hAmbB1 := hB1,
          wA0 := wA0, wA1 := wA1, w := w, wB0 := wB0, wB1 := wB1,
          wA0' := .cat wA0 w, wA1' := .cat wA1 w, wB0' := wB0, wB1' := wB1,
          w00 := .id, w01 := .id, w10 := .id, w11 := .id,
          cwA0p := _, cwA1p := _, cwAp0 := _, cwAp1 := _, cwBp0 := _, cwBp1 := _, cwB0p := _, cwB1p := _,
          hcA0p := rfl, hcA1p := rfl, hcAp0 := rfl, hcAp1 := rfl, hcBp0 := rfl, hcBp1 := rfl, hcB0p := rfl, hcB1p := rfl,
          cwC0p0 := _, cwC0p1 := _, cwC00p := _, cwC01p := _, cwC1p0 := _, cwC1p1 := _, cwC10p := _, cwC11p := _,
          cwD00p := _, cwD01p := _, cwD0p0 := _, cwD0p1 := _, cwD10p := _, cwD11p := _, cwD1p0 := _, cwD1p1 := _,
          hcC0p0 := rfl, hcC0p1 := rfl, hcC00p := rfl, hcC01p := rfl, hcC1p0 := rfl, hcC1p1 := rfl, hcC10p := rfl, hcC11p := rfl,
          hcD00p := rfl, hcD01p := rfl, hcD0p0 := rfl, hcD0p1 := rfl, hcD10p := rfl, hcD11p := rfl, hcD1p0 := rfl, hcD1p1 := rfl,
          hW00 := bkEq_w5_dupApp (bkEq_dupApp_exact pA w false false),
          hW01 := bkEq_w5_dupApp (bkEq_dupApp_exact pA w false true),
          hW10 := bkEq_w5_dupApp (bkEq_dupApp_exact pA w true false),
          hW11 := bkEq_w5_dupApp (bkEq_dupApp_exact pA w true true),
          hLocN_G := hNG, hLocN_G' := hNG', hLocW_G := hWG, hLocW_G' := hWG' }
  | .dupLam core idA idB idC0 idC1 idD0 idD1 sc w pB extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1 hA0 hA1 hB0 hB1 hNG hNG' hWG hWG' =>
      Crossbar4Spec.toPatchKit
        { core := core, idA := idA, idB := idB, cA := .lam sc, cB := .dupNeg pB,
          idC0 := idC0, idC1 := idC1, idD0 := idD0, idD1 := idD1,
          cC0 := .dupPos (.cat pB (.rev (.cat sc w))), cC1 := .dupNeg (.cat pB (.rev (.cat sc w))),
          cD0 := .lam sc, cD1 := .lam sc,
          extA0 := extA0, extA1 := extA1, extB0 := extB0, extB1 := extB1,
          hAmbA0 := hA0, hAmbA1 := hA1, hAmbB0 := hB0, hAmbB1 := hB1,
          wA0 := wA0, wA1 := wA1, w := w, wB0 := wB0, wB1 := wB1,
          wA0' := wA0, wA1' := wA1, wB0' := .cat w wB0, wB1' := .cat w wB1,
          w00 := .id, w01 := .id, w10 := .id, w11 := .id,
          cwA0p := _, cwA1p := _, cwAp0 := _, cwAp1 := _, cwBp0 := _, cwBp1 := _, cwB0p := _, cwB1p := _,
          hcA0p := rfl, hcA1p := rfl, hcAp0 := rfl, hcAp1 := rfl, hcBp0 := rfl, hcBp1 := rfl, hcB0p := rfl, hcB1p := rfl,
          cwC0p0 := _, cwC0p1 := _, cwC00p := _, cwC01p := _, cwC1p0 := _, cwC1p1 := _, cwC10p := _, cwC11p := _,
          cwD00p := _, cwD01p := _, cwD0p0 := _, cwD0p1 := _, cwD10p := _, cwD11p := _, cwD1p0 := _, cwD1p1 := _,
          hcC0p0 := rfl, hcC0p1 := rfl, hcC00p := rfl, hcC01p := rfl, hcC1p0 := rfl, hcC1p1 := rfl, hcC10p := rfl, hcC11p := rfl,
          hcD00p := rfl, hcD01p := rfl, hcD0p0 := rfl, hcD0p1 := rfl, hcD10p := rfl, hcD11p := rfl, hcD1p0 := rfl, hcD1p1 := rfl,
          hW00 := bkEq_w5_dupLam (bkEq_dupLam_exact sc w pB false false),
          hW01 := bkEq_w5_dupLam (bkEq_dupLam_exact sc w pB false true),
          hW10 := bkEq_w5_dupLam (bkEq_dupLam_exact sc w pB true false),
          hW11 := bkEq_w5_dupLam (bkEq_dupLam_exact sc w pB true true),
          hLocN_G := hNG, hLocN_G' := hNG', hLocW_G := hWG, hLocW_G' := hWG' }
  | .era E _ _ _ => E.toPatchKit
  | .demandAnn D => D.toPatchKit
  | .demandAbsorb D => D.toPatchKit
  | .equiv Q => Q.toPatchKit

/-- Constructive weight-preserving bijection `PathBijection G G' e1 e2` for any concrete S8S10 step. -/
def stepPathBijection {G G' : GoIGraph} (st : S8S10StepData G G') (e1 e2 : ExtId) :
    PathBijection G G' e1 e2 :=
  st.toPatchKit.toPathBijection e1 e2

/-- Propositional single-step S8S10 rewrite relation `G ⟶ G'`. -/
def S8S10Step (G G' : GoIGraph) : Prop :=
  Nonempty (S8S10StepData G G')

/-- **HEADLINE THEOREM 1 (`step_preserves_Ex_exact`)**:
    EVERY local S8S10 rewrite rule (`beta`, `betaLoop`, `dupAnn`, `dupAnnLoop`, `dupComm`,
    `dupApp`, `dupLam`, `era`, `demandAnn`, `demandAbsorb`) is an **exact trace-preserving surgery**:
    there is a weight-preserving bijection between all maximal non-null GoI paths of `G` and `G'`,
    so `Ex(G') = Ex(G)` (both weight-set `InEx` and token-transport `ExSem`) completely
    independent of which redex was fired! -/
theorem step_preserves_Ex_exact {G G' : GoIGraph} (h : S8S10Step G G') :
    G'.exts = G.exts ∧
    (∀ e1 e2, Nonempty (PathBijection G G' e1 e2)) ∧
    (∀ e1 e2 W, InEx G' e1 e2 W ↔ InEx G e1 e2 W) ∧
    (∀ e1 e2 s1 s2, ExSem G' e1 e2 s1 s2 ↔ ExSem G e1 e2 s1 s2) := by
  rcases h with ⟨st⟩
  have hExts : G'.exts = G.exts := st.toPatchKit.exts_eq
  refine ⟨hExts, fun e1 e2 => ⟨stepPathBijection st e1 e2⟩,
    fun e1 e2 W => (stepPathBijection st e1 e2).inEx_iff hExts W,
    fun e1 e2 s1 s2 => (stepPathBijection st e1 e2).exSem_iff hExts s1 s2⟩

/-- Arbitrary-schedule multi-step S8S10 reduction trace `G ⟶* G'`. -/
inductive S8S10Trace : GoIGraph → GoIGraph → Prop where
  | refl (G : GoIGraph) : S8S10Trace G G
  | step {G1 G2 G3 : GoIGraph} (h1 : S8S10Step G1 G2) (h2 : S8S10Trace G2 G3) : S8S10Trace G1 G3

theorem S8S10Trace.trans {G1 G2 G3 : GoIGraph}
    (h1 : S8S10Trace G1 G2) (h2 : S8S10Trace G2 G3) : S8S10Trace G1 G3 := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

/-- **Multi-Step Execution Formula Invariance (`trace_preserves_Ex_exact`)**:
    Under ANY arbitrary schedule of $t \ge 0$ S8S10 steps from `G` to `G'`,
    `Ex(G') = Ex(G)` holds via a weight-preserving bijection on maximal non-null paths! -/
theorem trace_preserves_Ex_exact {G G' : GoIGraph} (h : S8S10Trace G G') :
    G'.exts = G.exts ∧
    (∀ e1 e2, Nonempty (PathBijection G G' e1 e2)) ∧
    (∀ e1 e2 W, InEx G' e1 e2 W ↔ InEx G e1 e2 W) ∧
    (∀ e1 e2 s1 s2, ExSem G' e1 e2 s1 s2 ↔ ExSem G e1 e2 s1 s2) := by
  induction h with
  | refl G =>
    refine ⟨rfl, fun e1 e2 => ⟨PathBijection.refl G e1 e2⟩,
      fun _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  | step hs _ ih =>
    have ⟨hE1, hB1, _, _⟩ := step_preserves_Ex_exact hs
    have ⟨hE2, hB2, _, _⟩ := ih
    have hExts : _ = _ := hE2.trans hE1
    refine ⟨hExts, ?_, ?_, ?_⟩
    · intro e1 e2
      rcases hB1 e1 e2 with ⟨b1⟩
      rcases hB2 e1 e2 with ⟨b2⟩
      exact ⟨b1.trans b2⟩
    · intro e1 e2 W
      rcases hB1 e1 e2 with ⟨b1⟩
      rcases hB2 e1 e2 with ⟨b2⟩
      exact (b1.trans b2).inEx_iff hExts W
    · intro e1 e2 s1 s2
      rcases hB1 e1 e2 with ⟨b1⟩
      rcases hB2 e1 e2 with ⟨b2⟩
      exact (b1.trans b2).exSem_iff hExts s1 s2

/-! ============================================================================
    PART 5 — Schedule-Independent Edge-Weight Factorization & Verdict Invariance
    ============================================================================ -/

/-! ### 5.1 Static Path Reversal Helpers & `StaticFactorization` Invariant -/

/-- Reverse a static path `a ⟶ b.flip` to a straight static path `b ⟶ a.flip` cleanly. -/
def GoIPath.revFromFlip {G : GoIGraph} {a b : OrientedEnd} (γ : GoIPath G a b.flip) :
    GoIPath G b a.flip :=
  OrientedEnd.flip_flip b ▸ γ.rev

theorem pathBKWeight_revFromFlip {G : GoIGraph} {a b : OrientedEnd} (γ : GoIPath G a b.flip) :
    FEq (pathBKWeight (GoIPath.revFromFlip γ)) (.rev (pathBKWeight γ)) := by
  unfold GoIPath.revFromFlip
  cases b with
  | mk _ d => cases d <;> exact pathBKWeight_rev γ

/-- Reverse a static path `a.flip ⟶ b` to a straight static path `b.flip ⟶ a` cleanly. -/
def GoIPath.revToFlip {G : GoIGraph} {a b : OrientedEnd} (γ : GoIPath G a.flip b) :
    GoIPath G b.flip a :=
  OrientedEnd.flip_flip a ▸ γ.rev

theorem pathBKWeight_revToFlip {G : GoIGraph} {a b : OrientedEnd} (γ : GoIPath G a.flip b) :
    FEq (pathBKWeight (GoIPath.revToFlip γ)) (.rev (pathBKWeight γ)) := by
  unfold GoIPath.revToFlip
  cases a with
  | mk _ d => cases d <;> exact pathBKWeight_rev γ

/-- Exact static-GoI path factorization invariant linking any dynamic intermediate net `G`
    back to the initial static GoI graph `G0`:
    1. Every external port maps identically to `⟨.ext e, .intoWire⟩`.
    2. Every live wire `u —w→ v` in `G` equals `pathBKWeight` of a straight static GoI path
       `γ : GoIPath G0 (origOut u) (origOut v).flip`.
    3. Every live cell crossing `(nid, pin → pout)` in `G` equals `pathBKWeight` of a static GoI path
       `γ : GoIPath G0 (origOut (.node nid pin)).flip (origOut (.node nid pout))`.
    4. Every live fan `(nid, dupPos/dupNeg p)` in `G` has trajectory `p` equal to `pathBKWeight`
       of a straight static GoI path `γ : GoIPath G0 (fanOrig nid) (origOut (.node nid .prin))`. -/
structure StaticFactorization (G0 G : GoIGraph) where
  origOut  : Endpoint → OrientedEnd
  fanOrig  : NodeId → OrientedEnd
  ext_eq   : ∀ e ∈ G.exts, origOut (.ext e) = ⟨.ext e, .intoWire⟩
  wire_fac : ∀ e ∈ G.wires,
               ∃ (γ : GoIPath G0 (origOut e.src) (origOut e.dst).flip),
                 FEq (pathBKWeight γ) e.w
  cell_fac : ∀ nid c pin pout cw, HasNode G nid c → cellStepWeight c pin pout = some cw →
               ∃ (γ : GoIPath G0 (origOut (.node nid pin)).flip (origOut (.node nid pout))),
                 FEq (pathBKWeight γ) (cellBKWeight c pin pout)
  fan_fac  : ∀ nid p, (HasNode G nid (.dupPos p) ∨ HasNode G nid (.dupNeg p)) →
               ∃ (γ : GoIPath G0 (fanOrig nid) (origOut (.node nid .prin))),
                 FEq (pathBKWeight γ) p

/-- Lift `wire_fac` to arbitrary physical undirected wire traversals `HasWire G u v w`. -/
theorem StaticFactorization.hasWire_fac {G0 G : GoIGraph} (F : StaticFactorization G0 G)
    {u v : Endpoint} {w : FWeight} (hw : HasWire G u v w) :
    ∃ (γ : GoIPath G0 (F.origOut u) (F.origOut v).flip), FEq (pathBKWeight γ) w := by
  rcases hw with hm | ⟨w', hm, rfl⟩
  · exact F.wire_fac ⟨u, v, w⟩ hm
  · rcases F.wire_fac ⟨v, u, w'⟩ hm with ⟨γ, hγ⟩
    exact ⟨GoIPath.revFromFlip γ, feq_trans (pathBKWeight_revFromFlip γ) (feq_rev_congr hγ)⟩

/-- Helper: concatenate two static GoI paths while combining their `FEq` weights. -/
theorem static_path_cat {G0 : GoIGraph} {a b c : OrientedEnd} {w1 w2 : FWeight}
    (h1 : ∃ γ : GoIPath G0 a b, FEq (pathBKWeight γ) w1)
    (h2 : ∃ γ : GoIPath G0 b c, FEq (pathBKWeight γ) w2) :
    ∃ γ : GoIPath G0 a c, FEq (pathBKWeight γ) (.cat w1 w2) := by
  rcases h1 with ⟨γ1, hγ1⟩
  rcases h2 with ⟨γ2, hγ2⟩
  exact ⟨γ1.append γ2, feq_trans (pathBKWeight_append γ1 γ2) (feq_cat_congr hγ1 hγ2)⟩

theorem static_path_congr {G0 : GoIGraph} {a b : OrientedEnd} {w1 w2 : FWeight}
    (h1 : ∃ γ : GoIPath G0 a b, FEq (pathBKWeight γ) w1) (heq : FEq w1 w2) :
    ∃ γ : GoIPath G0 a b, FEq (pathBKWeight γ) w2 := by
  rcases h1 with ⟨γ, hγ⟩
  exact ⟨γ, feq_trans hγ heq⟩

theorem static_path_cast {G0 : GoIGraph} {a1 a2 b1 b2 : OrientedEnd} {w : FWeight}
    (ha : a1 = a2) (hb : b1 = b2)
    (h : ∃ γ : GoIPath G0 a1 b1, FEq (pathBKWeight γ) w) :
    ∃ γ : GoIPath G0 a2 b2, FEq (pathBKWeight γ) w := by
  subst ha; subst hb; exact h

theorem static_path_nil_of_eq {G0 : GoIGraph} {a b : OrientedEnd} (hab : a = b) :
    ∃ γ : GoIPath G0 a b, FEq (pathBKWeight γ) .id := by
  subst hab; exact ⟨.nil _, feq_refl .id⟩

/-- Propositional static-factorization invariant `StaticFactorized G0 G`. -/
def StaticFactorized (G0 G : GoIGraph) : Prop :=
  Nonempty (StaticFactorization G0 G)

/-- Base case: every initial graph whose `dup` fans start at `.id` is trivially self-factorized. -/
theorem staticFactorized_init (G0 : GoIGraph)
    (hInitFans : ∀ nid p, HasNode G0 nid (.dupPos p) ∨ HasNode G0 nid (.dupNeg p) → p = .id) :
    StaticFactorized G0 G0 := by
  refine ⟨{ origOut := fun ep => ⟨ep, .intoWire⟩
            fanOrig := fun nid => ⟨.node nid .prin, .intoWire⟩
            ext_eq := fun _ _ => rfl
            wire_fac := fun e hm =>
              ⟨.cons (.wire (HasWire.of_mem hm)) (.nil _), feq_id_right e.w⟩
            cell_fac := fun nid c pin pout cw hn hc =>
              ⟨.cons (.cell hn hc) (.nil _), feq_id_right (cellBKWeight c pin pout)⟩
            fan_fac := fun nid p h => by
              have hid : p = .id := hInitFans nid p h
              subst hid
              exact ⟨.nil _, feq_refl .id⟩ }⟩

/-- Every compiled closed de Bruijn term starts cleanly `StaticFactorized`! -/
theorem staticFactorized_compileStaticGoI (M : DBTerm) (hClosed : ClosedDBTerm M) :
    StaticFactorized (compileStaticGoI M) (compileStaticGoI M) :=
  staticFactorized_init (compileStaticGoI M) (compileStaticGoI_wellFormed M hClosed).2.2

/-- Ambient-preservation helper for `StaticFactorization`: if `origOut'` and `fanOrig'` agree
    with `F.origOut` and `F.fanOrig` on all ambient endpoints/nodes of `C : AmbCore G G'`,
    then `exts`, all `remWires`, and all `remNodes` cells & fans carry over automatically! -/
private theorem amb_preserves_staticFac {G0 G G' : GoIGraph}
    (C : AmbCore G G') (F : StaticFactorization G0 G)
    (origOut' : Endpoint → OrientedEnd) (fanOrig' : NodeId → OrientedEnd)
    (hOutAmb : ∀ ep, C.isAmb ep = true → origOut' ep = F.origOut ep)
    (hFanAmb : ∀ nid, C.isAmb (.node nid .prin) = true → fanOrig' nid = F.fanOrig nid)
    (hLocW : ∀ e ∈ C.locWiresG',
      ∃ (γ : GoIPath G0 (origOut' e.src) (origOut' e.dst).flip), FEq (pathBKWeight γ) e.w)
    (hLocC : ∀ nid c pin pout cw, (nid, c) ∈ C.locNodesG' → cellStepWeight c pin pout = some cw →
      ∃ (γ : GoIPath G0 (origOut' (.node nid pin)).flip (origOut' (.node nid pout))),
        FEq (pathBKWeight γ) (cellBKWeight c pin pout))
    (hLocF : ∀ nid p, ((nid, .dupPos p) ∈ C.locNodesG' ∨ (nid, .dupNeg p) ∈ C.locNodesG') →
      ∃ (γ : GoIPath G0 (fanOrig' nid) (origOut' (.node nid .prin))), FEq (pathBKWeight γ) p) :
    StaticFactorized G0 G' := by
  refine ⟨{ origOut := origOut', fanOrig := fanOrig', ext_eq := ?_, wire_fac := ?_, cell_fac := ?_, fan_fac := ?_ }⟩
  · intro e he
    rw [hOutAmb (.ext e) (C.isAmb_ext e)]
    exact F.ext_eq e (C.exts_eq ▸ he)
  · intro e he
    rw [C.wiresG'_eq] at he
    rcases List.mem_append.mp he with hL | hR
    · exact hLocW e hL
    · have ⟨hsrc, hdst⟩ := C.remWiresAmb e hR
      exact static_path_cast (hOutAmb e.src hsrc).symm (congrArg OrientedEnd.flip (hOutAmb e.dst hdst).symm)
        (F.wire_fac e (C.wiresG_eq.symm ▸ List.mem_append_right _ hR))
  · intro nid c pin pout cw hn hc
    have hm : (nid, c) ∈ C.locNodesG' ++ C.remNodes := by rw [HasNode, C.nodesG'_eq] at hn; exact hn
    rcases List.mem_append.mp hm with hL | hR
    · exact hLocC nid c pin pout cw hL hc
    · have hnG : HasNode G nid c := by rw [HasNode, C.nodesG_eq]; exact List.mem_append_right _ hR
      exact static_path_cast
        (congrArg OrientedEnd.flip (hOutAmb (.node nid pin) (C.amb_of_remNode hR pin)).symm)
        (hOutAmb (.node nid pout) (C.amb_of_remNode hR pout)).symm
        (F.cell_fac nid c pin pout cw hnG hc)
  · intro nid p hd
    have hdisj : ((nid, .dupPos p) ∈ C.locNodesG' ∨ (nid, .dupNeg p) ∈ C.locNodesG') ∨
                 ((nid, .dupPos p) ∈ C.remNodes ∨ (nid, .dupNeg p) ∈ C.remNodes) := by
      rcases hd with h1 | h2
      · rw [HasNode, C.nodesG'_eq] at h1
        rcases List.mem_append.mp h1 with hL | hR
        · exact Or.inl (Or.inl hL)
        · exact Or.inr (Or.inl hR)
      · rw [HasNode, C.nodesG'_eq] at h2
        rcases List.mem_append.mp h2 with hL | hR
        · exact Or.inl (Or.inr hL)
        · exact Or.inr (Or.inr hR)
    rcases hdisj with hL | hR
    · exact hLocF nid p hL
    · rcases hR with hr | hr
      · have hnG : HasNode G nid (.dupPos p) := by rw [HasNode, C.nodesG_eq]; exact List.mem_append_right _ hr
        exact static_path_cast (hFanAmb nid (C.amb_of_remNode hr .prin)).symm
          (hOutAmb (.node nid .prin) (C.amb_of_remNode hr .prin)).symm
          (F.fan_fac nid p (Or.inl hnG))
      · have hnG : HasNode G nid (.dupNeg p) := by rw [HasNode, C.nodesG_eq]; exact List.mem_append_right _ hr
        exact static_path_cast (hFanAmb nid (C.amb_of_remNode hr .prin)).symm
          (hOutAmb (.node nid .prin) (C.amb_of_remNode hr .prin)).symm
          (F.fan_fac nid p (Or.inr hnG))

/-- Helper: build a 5-step static path splicing `extA —wA→ idA.pA —cA→ idA.prin —w→ idB.prin —cB→ idB.pB —wB→ extB`. -/
private theorem static_splice5 {G0 G : GoIGraph} (F : StaticFactorization G0 G)
    {extA extB : Endpoint} {idA idB : Nat} {cA cB : GoICell} {pA pB : Port}
    {wA w wB : FWeight} {cwA cwB : BKWeight}
    (hwA : HasWire G extA (.node idA pA) wA)
    (hnA : HasNode G idA cA) (hcA : cellStepWeight cA pA .prin = some cwA)
    (hwC : HasWire G (.node idA .prin) (.node idB .prin) w)
    (hnB : HasNode G idB cB) (hcB : cellStepWeight cB .prin pB = some cwB)
    (hwB : HasWire G (.node idB pB) extB wB) :
    ∃ γ : GoIPath G0 (F.origOut extA) (F.origOut extB).flip,
      FEq (pathBKWeight γ) (.cat wA (.cat (.cat (cellBKWeight cA pA .prin) (.cat w (cellBKWeight cB .prin pB))) wB)) := by
  have h1 := F.hasWire_fac hwA
  have h2 := F.cell_fac idA cA pA .prin cwA hnA hcA
  have h3 := F.hasWire_fac hwC
  have h4 := F.cell_fac idB cB .prin pB cwB hnB hcB
  have h5 := F.hasWire_fac hwB
  have hMid := static_path_cat h2 (static_path_cat h3 h4)
  exact static_path_cat h1 (static_path_cat hMid h5)

/-- Helper: build a 9-step loop-splice static path for `betaLoop` and `dupAnnLoop`. -/
private theorem static_splice9 {G0 G : GoIGraph} (F : StaticFactorization G0 G)
    {extB0 extB1 : Endpoint} {idA idB : Nat} {cA cB : GoICell}
    {wLoop w wB0 wB1 wMid : FWeight} {cwB0 cwAp0 cwA1 cwBp1 : BKWeight}
    (hwB0r : HasWire G extB0 (.node idB .aux0) (.rev wB0))
    (hnB : HasNode G idB cB) (hcB0 : cellStepWeight cB .aux0 .prin = some cwB0)
    (hwCr : HasWire G (.node idB .prin) (.node idA .prin) (.rev w))
    (hwC : HasWire G (.node idA .prin) (.node idB .prin) w)
    (hnA : HasNode G idA cA) (hcAp0 : cellStepWeight cA .prin .aux0 = some cwAp0)
    (hwL : HasWire G (.node idA .aux0) (.node idA .aux1) wLoop)
    (hcA1 : cellStepWeight cA .aux1 .prin = some cwA1)
    (hcBp1 : cellStepWeight cB .prin .aux1 = some cwBp1)
    (hwB1 : HasWire G (.node idB .aux1) extB1 wB1)
    (hMidR : FEq (.cat (cellBKWeight cB .aux0 .prin) (.cat (.rev w) (cellBKWeight cA .prin .aux0))) (.rev wMid))
    (hMidF : FEq (.cat (cellBKWeight cA .aux1 .prin) (.cat w (cellBKWeight cB .prin .aux1))) wMid) :
    ∃ γ : GoIPath G0 (F.origOut extB0) (F.origOut extB1).flip,
      FEq (pathBKWeight γ) (.cat (.rev wB0) (.cat (.rev wMid) (.cat wLoop (.cat wMid wB1)))) := by
  have h1 := F.hasWire_fac hwB0r
  have h2 := static_path_congr
    (static_path_cat (F.cell_fac idB cB .aux0 .prin cwB0 hnB hcB0)
      (static_path_cat (F.hasWire_fac hwCr) (F.cell_fac idA cA .prin .aux0 cwAp0 hnA hcAp0))) hMidR
  have h3 := F.hasWire_fac hwL
  have h4 := static_path_congr
    (static_path_cat (F.cell_fac idA cA .aux1 .prin cwA1 hnA hcA1)
      (static_path_cat (F.hasWire_fac hwC) (F.cell_fac idB cB .prin .aux1 cwBp1 hnB hcBp1))) hMidF
  have h5 := F.hasWire_fac hwB1
  exact static_path_cat h1 (static_path_cat h2 (static_path_cat h3 (static_path_cat h4 h5)))

/-- Helper: extract pairwise distinctness of 4 local node IDs from `core.wfG'.1`. -/
private theorem nodup_four_ids {id0 id1 id2 id3 : Nat} {c0 c1 c2 c3 : GoICell}
    {rem : List (Nat × GoICell)}
    (hnd : (([(id0, c0), (id1, c1), (id2, c2), (id3, c3)] ++ rem).map Prod.fst).Nodup) :
    id0 ≠ id1 ∧ id0 ≠ id2 ∧ id0 ≠ id3 ∧ id1 ≠ id2 ∧ id1 ≠ id3 ∧ id2 ≠ id3 := by
  simp only [List.cons_append, List.nil_append, List.map_cons, List.nodup_cons, List.mem_cons] at hnd
  refine ⟨fun h => hnd.1 (Or.inl h),
          fun h => hnd.1 (Or.inr (Or.inl h)),
          fun h => hnd.1 (Or.inr (Or.inr (Or.inl h))),
          fun h => hnd.2.1 (Or.inl h),
          fun h => hnd.2.1 (Or.inr (Or.inl h)),
          fun h => hnd.2.2.1 (Or.inl h)⟩

/-- **Single-Step Static-Path Factorization Preservation (`step_preserves_StaticFactorized`)**:
    EVERY concrete local S8S10 rewrite rule preserves `StaticFactorized G0 G`:
    every newly created edge rope and every newly updated fan trajectory in `G'` is the exact
    `pathBKWeight` of a straight non-backtracking static GoI path inside `G0`! -/
theorem step_preserves_StaticFactorized {G0 G G' : GoIGraph}
    (hF : StaticFactorized G0 G) (hStep : S8S10Step G G') :
    StaticFactorized G0 G' := by
  rcases hF with ⟨F⟩
  rcases hStep with ⟨st⟩
  cases st with
  | beta core idA idB sc w extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1 _ _ _ _ hNG hNG' hWG hWG' =>
    have hnA : HasNode G idA (.lam sc) := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.head _
    have hnB : HasNode G idB .app := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.tail _ (List.Mem.head _)
    have hwA0 : HasWire G extA0 (.node idA .aux0) wA0 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.head _)
    have hwA1 : HasWire G extA1 (.node idA .aux1) wA1 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.head _))
    have hwC  : HasWire G (.node idA .prin) (.node idB .prin) w := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hwB0 : HasWire G (.node idB .aux0) extB0 wB0 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have hwB1 : HasWire G (.node idB .aux1) extB1 wB1 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    refine amb_preserves_staticFac core F F.origOut F.fanOrig (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_
    · intro e hm; rw [hWG'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact static_path_congr
          (static_splice5 F hwA0 hnA (rfl : cellStepWeight (.lam sc) .aux0 .prin = some _) hwC hnB (rfl : cellStepWeight .app .prin .aux0 = some _) hwB0)
          (feq_cat_congr (feq_refl wA0) (feq_cat_congr (feq_cat_congr (feq_refl sc) (feq_id_right w)) (feq_refl wB0)))
      · exact static_path_congr
          (static_splice5 F hwA1 hnA (rfl : cellStepWeight (.lam sc) .aux1 .prin = some _) hwC hnB (rfl : cellStepWeight .app .prin .aux1 = some _) hwB1)
          (feq_cat_congr (feq_refl wA1) (feq_cat_congr (feq_cat_congr (feq_refl sc) (feq_id_right w)) (feq_refl wB1)))
    · intro _ _ _ _ _ hm _; rw [hNG'] at hm; cases hm
    · intro _ _ hd; rw [hNG'] at hd; rcases hd with hm | hm <;> cases hm
  | betaLoop core idA idB sc wLoop w extB0 extB1 wB0 wB1 _ _ hNG hNG' hWG hWG' =>
    have hnA : HasNode G idA (.lam sc) := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.head _
    have hnB : HasNode G idB .app := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.tail _ (List.Mem.head _)
    have hwL   : HasWire G (.node idA .aux0) (.node idA .aux1) wLoop := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.head _)
    have hwC   : HasWire G (.node idA .prin) (.node idB .prin) w := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.head _))
    have hwCr  : HasWire G (.node idB .prin) (.node idA .prin) (.rev w) := HasWire.of_mem_rev (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.head _))
    have hwB0r : HasWire G extB0 (.node idB .aux0) (.rev wB0) := HasWire.of_mem_rev (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hwB1  : HasWire G (.node idB .aux1) extB1 wB1 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    refine amb_preserves_staticFac core F F.origOut F.fanOrig (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_
    · intro e hm; rw [hWG'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact static_splice9 F hwB0r hnB (rfl : cellStepWeight .app .aux0 .prin = some _) hwCr hwC hnA
        (rfl : cellStepWeight (.lam sc) .prin .aux0 = some _) hwL
        (rfl : cellStepWeight (.lam sc) .aux1 .prin = some _)
        (rfl : cellStepWeight .app .prin .aux1 = some _) hwB1
        (feq_trans (feq_id_left _) (feq_symm (feq_rev_cat sc w)))
        (feq_cat_congr (feq_refl sc) (feq_id_right w))
    · intro _ _ _ _ _ hm _; rw [hNG'] at hm; cases hm
    · intro _ _ hd; rw [hNG'] at hd; rcases hd with hm | hm <;> cases hm
  | dupAnn core idA idB pA w pB _ extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1 _ _ _ _ hNG hNG' hWG hWG' =>
    have hnA : HasNode G idA (.dupPos pA) := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.head _
    have hnB : HasNode G idB (.dupNeg pB) := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.tail _ (List.Mem.head _)
    have hwA0 : HasWire G extA0 (.node idA .aux0) wA0 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.head _)
    have hwA1 : HasWire G extA1 (.node idA .aux1) wA1 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.head _))
    have hwC  : HasWire G (.node idA .prin) (.node idB .prin) w := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hwB0 : HasWire G (.node idB .aux0) extB0 wB0 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have hwB1 : HasWire G (.node idB .aux1) extB1 wB1 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    have hMidId : FEq (.cat .id (.cat w .id)) w := feq_trans (feq_id_left _) (feq_id_right _)
    refine amb_preserves_staticFac core F F.origOut F.fanOrig (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_
    · intro e hm; rw [hWG'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact static_path_congr
          (static_splice5 F hwA0 hnA (rfl : cellStepWeight (.dupPos pA) .aux0 .prin = some _) hwC hnB (rfl : cellStepWeight (.dupNeg pB) .prin .aux0 = some _) hwB0)
          (feq_cat_congr (feq_refl wA0) (feq_cat_congr hMidId (feq_refl wB0)))
      · exact static_path_congr
          (static_splice5 F hwA1 hnA (rfl : cellStepWeight (.dupPos pA) .aux1 .prin = some _) hwC hnB (rfl : cellStepWeight (.dupNeg pB) .prin .aux1 = some _) hwB1)
          (feq_cat_congr (feq_refl wA1) (feq_cat_congr hMidId (feq_refl wB1)))
    · intro _ _ _ _ _ hm _; rw [hNG'] at hm; cases hm
    · intro _ _ hd; rw [hNG'] at hd; rcases hd with hm | hm <;> cases hm
  | dupAnnLoop core idA idB pA wLoop w pB _ extB0 extB1 wB0 wB1 _ _ hNG hNG' hWG hWG' =>
    have hnA : HasNode G idA (.dupPos pA) := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.head _
    have hnB : HasNode G idB (.dupNeg pB) := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.tail _ (List.Mem.head _)
    have hwL   : HasWire G (.node idA .aux0) (.node idA .aux1) wLoop := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.head _)
    have hwC   : HasWire G (.node idA .prin) (.node idB .prin) w := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.head _))
    have hwCr  : HasWire G (.node idB .prin) (.node idA .prin) (.rev w) := HasWire.of_mem_rev (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.head _))
    have hwB0r : HasWire G extB0 (.node idB .aux0) (.rev wB0) := HasWire.of_mem_rev (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hwB1  : HasWire G (.node idB .aux1) extB1 wB1 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    refine amb_preserves_staticFac core F F.origOut F.fanOrig (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_
    · intro e hm; rw [hWG'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact static_splice9 F hwB0r hnB (rfl : cellStepWeight (.dupNeg pB) .aux0 .prin = some _) hwCr hwC hnA
        (rfl : cellStepWeight (.dupPos pA) .prin .aux0 = some _) hwL
        (rfl : cellStepWeight (.dupPos pA) .aux1 .prin = some _)
        (rfl : cellStepWeight (.dupNeg pB) .prin .aux1 = some _) hwB1
        (feq_trans (feq_id_left _) (feq_id_right _))
        (feq_trans (feq_id_left _) (feq_id_right _))
    · intro _ _ _ _ _ hm _; rw [hNG'] at hm; cases hm
    · intro _ _ hd; rw [hNG'] at hd; rcases hd with hm | hm <;> cases hm
  | dupComm core idA idB idC0 idC1 idD0 idD1 pA w pB _ extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1 hA0 hA1 hB0 hB1 hNG hNG' hWG hWG' =>
    have hnd4 := nodup_four_ids (by rw [← hNG', ← core.nodesG'_eq]; exact core.wfG'.1)
    have hnA : HasNode G idA (.dupPos pA) := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.head _
    have hnB : HasNode G idB (.dupNeg pB) := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.tail _ (List.Mem.head _)
    have hwA0 : HasWire G extA0 (.node idA .aux0) wA0 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.head _)
    have hwA1 : HasWire G extA1 (.node idA .aux1) wA1 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.head _))
    have hwC  : HasWire G (.node idA .prin) (.node idB .prin) w := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hwCr : HasWire G (.node idB .prin) (.node idA .prin) (.rev w) := HasWire.of_mem_rev (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hwB0 : HasWire G (.node idB .aux0) extB0 wB0 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have hwB1 : HasWire G (.node idB .aux1) extB1 wB1 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    let outAp := F.origOut (.node idA .prin)
    let outBp := F.origOut (.node idB .prin)
    let origOut' : Endpoint → OrientedEnd := fun ep =>
      match ep with
      | .node nid p =>
        if nid = idC0 then (match p with | .prin => outAp.flip | _ => outAp)
        else if nid = idC1 then (match p with | .prin => outAp.flip | _ => outAp)
        else if nid = idD0 then (match p with | .prin => outBp.flip | _ => outBp)
        else if nid = idD1 then (match p with | .prin => outBp.flip | _ => outBp)
        else F.origOut (.node nid p)
      | _ => F.origOut ep
    let fanOrig' : NodeId → OrientedEnd := fun nid =>
      if nid = idC0 then F.fanOrig idB
      else if nid = idC1 then F.fanOrig idB
      else if nid = idD0 then F.fanOrig idA
      else if nid = idD1 then F.fanOrig idA
      else F.fanOrig nid
    have hAmbNe : ∀ nid p, core.isAmb (.node nid p) = true → nid ≠ idC0 ∧ nid ≠ idC1 ∧ nid ≠ idD0 ∧ nid ≠ idD1 := by
      intro nid p hamb
      have hnb := core.not_mem_badG'_of_amb hamb
      refine ⟨fun h => hnb (h ▸ core.locIdsG' _ _ (hNG'.symm ▸ List.Mem.head _)),
              fun h => hnb (h ▸ core.locIdsG' _ _ (hNG'.symm ▸ List.Mem.tail _ (List.Mem.head _))),
              fun h => hnb (h ▸ core.locIdsG' _ _ (hNG'.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
              fun h => hnb (h ▸ core.locIdsG' _ _ (hNG'.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
    have hOutAmb : ∀ ep, core.isAmb ep = true → origOut' ep = F.origOut ep := by
      intro ep hamb; cases ep with
      | ext _ => rfl
      | node nid p =>
        have ⟨h0, h1, h2, h3⟩ := hAmbNe nid p hamb
        simp [origOut', h0, h1, h2, h3]
    have hFanAmb : ∀ nid, core.isAmb (.node nid .prin) = true → fanOrig' nid = F.fanOrig nid := by
      intro nid hamb
      have ⟨h0, h1, h2, h3⟩ := hAmbNe nid .prin hamb
      simp [fanOrig', h0, h1, h2, h3]
    have hOutC0 : ∀ p, origOut' (.node idC0 p) = match p with | .prin => outAp.flip | _ => outAp := fun p => by simp [origOut']
    have hOutC1 : ∀ p, origOut' (.node idC1 p) = match p with | .prin => outAp.flip | _ => outAp := fun p => by simp [origOut', hnd4.1.symm]
    have hOutD0 : ∀ p, origOut' (.node idD0 p) = match p with | .prin => outBp.flip | _ => outBp := fun p => by simp [origOut', hnd4.2.1.symm, hnd4.2.2.2.1.symm]
    have hOutD1 : ∀ p, origOut' (.node idD1 p) = match p with | .prin => outBp.flip | _ => outBp := fun p => by simp [origOut', hnd4.2.2.1.symm, hnd4.2.2.2.2.1.symm, hnd4.2.2.2.2.2.symm]
    have hFanC0 : fanOrig' idC0 = F.fanOrig idB := by simp [fanOrig']
    have hFanC1 : fanOrig' idC1 = F.fanOrig idB := by simp [fanOrig', hnd4.1.symm]
    have hFanD0 : fanOrig' idD0 = F.fanOrig idA := by simp [fanOrig', hnd4.2.1.symm, hnd4.2.2.2.1.symm]
    have hFanD1 : fanOrig' idD1 = F.fanOrig idA := by simp [fanOrig', hnd4.2.2.1.symm, hnd4.2.2.2.2.1.symm, hnd4.2.2.2.2.2.symm]
    refine amb_preserves_staticFac core F origOut' fanOrig' hOutAmb hFanAmb ?_ ?_ ?_
    · intro e hm; rw [hWG'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · exact static_path_cast (hOutAmb _ hA0).symm (by simp [hOutC0, outAp])
          (static_path_congr (static_path_cat (F.hasWire_fac hwA0) (F.cell_fac idA _ .aux0 .prin _ hnA (rfl : cellStepWeight (.dupPos pA) .aux0 .prin = some _))) (feq_id_right _))
      · exact static_path_cast (hOutAmb _ hA1).symm (by simp [hOutC1, outAp])
          (static_path_congr (static_path_cat (F.hasWire_fac hwA1) (F.cell_fac idA _ .aux1 .prin _ hnA (rfl : cellStepWeight (.dupPos pA) .aux1 .prin = some _))) (feq_id_right _))
      · exact static_path_cast (by simp [hOutD0, outBp]) (congrArg OrientedEnd.flip (hOutAmb _ hB0).symm)
          (static_path_congr (static_path_cat (F.cell_fac idB _ .prin .aux0 _ hnB (rfl : cellStepWeight (.dupNeg pB) .prin .aux0 = some _)) (F.hasWire_fac hwB0)) (feq_id_left _))
      · exact static_path_cast (by simp [hOutD1, outBp]) (congrArg OrientedEnd.flip (hOutAmb _ hB1).symm)
          (static_path_congr (static_path_cat (F.cell_fac idB _ .prin .aux1 _ hnB (rfl : cellStepWeight (.dupNeg pB) .prin .aux1 = some _)) (F.hasWire_fac hwB1)) (feq_id_left _))
      · exact static_path_cast (by simp [hOutC0, outAp]) (by simp [hOutD0, outBp]) (F.hasWire_fac hwC)
      · exact static_path_cast (by simp [hOutC0, outAp]) (by simp [hOutD1, outBp]) (F.hasWire_fac hwC)
      · exact static_path_cast (by simp [hOutC1, outAp]) (by simp [hOutD0, outBp]) (F.hasWire_fac hwC)
      · exact static_path_cast (by simp [hOutC1, outAp]) (by simp [hOutD1, outBp]) (F.hasWire_fac hwC)
    · intro nid c pin pout cw hm hc
      rw [hNG'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> (injection h with h1 h2; rw [h1]; subst h2)
      · cases pin <;> cases pout <;> simp [cellStepWeight] at hc <;> exact static_path_nil_of_eq (by simp [hOutC0])
      · cases pin <;> cases pout <;> simp [cellStepWeight] at hc <;> exact static_path_nil_of_eq (by simp [hOutC1])
      · cases pin <;> cases pout <;> simp [cellStepWeight] at hc <;> exact static_path_nil_of_eq (by simp [hOutD0])
      · cases pin <;> cases pout <;> simp [cellStepWeight] at hc <;> exact static_path_nil_of_eq (by simp [hOutD1])
    · intro nid p hd
      rw [hNG'] at hd
      have hC_path : ∃ γ : GoIPath G0 (F.fanOrig idB) outAp.flip, FEq (pathBKWeight γ) (.cat pB (.rev w)) :=
        static_path_cat (F.fan_fac idB pB (Or.inr hnB)) (F.hasWire_fac hwCr)
      have hD_path : ∃ γ : GoIPath G0 (F.fanOrig idA) outBp.flip, FEq (pathBKWeight γ) (.cat pA w) :=
        static_path_cat (F.fan_fac idA pA (Or.inl hnA)) (F.hasWire_fac hwC)
      rcases hd with hm | hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      · rcases hm with h | h | h | h
        · cases h
        · cases h
        · injection h with h1 h2; injection h2 with hp; rw [h1, hp]; exact static_path_cast hFanD0.symm (by simp [hOutD0]) hD_path
        · injection h with h1 h2; injection h2 with hp; rw [h1, hp]; exact static_path_cast hFanD1.symm (by simp [hOutD1]) hD_path
      · rcases hm with h | h | h | h
        · injection h with h1 h2; injection h2 with hp; rw [h1, hp]; exact static_path_cast hFanC0.symm (by simp [hOutC0]) hC_path
        · injection h with h1 h2; injection h2 with hp; rw [h1, hp]; exact static_path_cast hFanC1.symm (by simp [hOutC1]) hC_path
        · cases h
        · cases h
  | dupApp core idA idB idC0 idC1 idD0 idD1 pA w extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1 hA0 hA1 hB0 hB1 hNG hNG' hWG hWG' =>
    have hnd4 := nodup_four_ids (by rw [← hNG', ← core.nodesG'_eq]; exact core.wfG'.1)
    have hnA : HasNode G idA (.dupPos pA) := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.head _
    have hnB : HasNode G idB .app := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.tail _ (List.Mem.head _)
    have hwA0 : HasWire G extA0 (.node idA .aux0) wA0 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.head _)
    have hwA1 : HasWire G extA1 (.node idA .aux1) wA1 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.head _))
    have hwC  : HasWire G (.node idA .prin) (.node idB .prin) w := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hwB0 : HasWire G (.node idB .aux0) extB0 wB0 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have hwB1 : HasWire G (.node idB .aux1) extB1 wB1 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    let outBp := F.origOut (.node idB .prin)
    let origOut' : Endpoint → OrientedEnd := fun ep =>
      match ep with
      | .node nid p =>
        if nid = idC0 then (match p with | .prin => outBp | _ => outBp.flip)
        else if nid = idC1 then (match p with | .prin => outBp | _ => outBp.flip)
        else if nid = idD0 then (match p with | .prin => outBp.flip | _ => outBp)
        else if nid = idD1 then (match p with | .prin => outBp.flip | _ => outBp)
        else F.origOut (.node nid p)
      | _ => F.origOut ep
    let fanOrig' : NodeId → OrientedEnd := fun nid =>
      if nid = idD0 then F.fanOrig idA
      else if nid = idD1 then F.fanOrig idA
      else F.fanOrig nid
    have hAmbNe : ∀ nid p, core.isAmb (.node nid p) = true → nid ≠ idC0 ∧ nid ≠ idC1 ∧ nid ≠ idD0 ∧ nid ≠ idD1 := by
      intro nid p hamb
      have hnb := core.not_mem_badG'_of_amb hamb
      refine ⟨fun h => hnb (h ▸ core.locIdsG' _ _ (hNG'.symm ▸ List.Mem.head _)),
              fun h => hnb (h ▸ core.locIdsG' _ _ (hNG'.symm ▸ List.Mem.tail _ (List.Mem.head _))),
              fun h => hnb (h ▸ core.locIdsG' _ _ (hNG'.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
              fun h => hnb (h ▸ core.locIdsG' _ _ (hNG'.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
    have hOutAmb : ∀ ep, core.isAmb ep = true → origOut' ep = F.origOut ep := by
      intro ep hamb; cases ep with
      | ext _ => rfl
      | node nid p =>
        have ⟨h0, h1, h2, h3⟩ := hAmbNe nid p hamb
        simp [origOut', h0, h1, h2, h3]
    have hFanAmb : ∀ nid, core.isAmb (.node nid .prin) = true → fanOrig' nid = F.fanOrig nid := by
      intro nid hamb
      have ⟨_, _, h2, h3⟩ := hAmbNe nid .prin hamb
      simp [fanOrig', h2, h3]
    have hOutC0 : ∀ p, origOut' (.node idC0 p) = match p with | .prin => outBp | _ => outBp.flip := fun p => by simp [origOut']
    have hOutC1 : ∀ p, origOut' (.node idC1 p) = match p with | .prin => outBp | _ => outBp.flip := fun p => by simp [origOut', hnd4.1.symm]
    have hOutD0 : ∀ p, origOut' (.node idD0 p) = match p with | .prin => outBp.flip | _ => outBp := fun p => by simp [origOut', hnd4.2.1.symm, hnd4.2.2.2.1.symm]
    have hOutD1 : ∀ p, origOut' (.node idD1 p) = match p with | .prin => outBp.flip | _ => outBp := fun p => by simp [origOut', hnd4.2.2.1.symm, hnd4.2.2.2.2.1.symm, hnd4.2.2.2.2.2.symm]
    have hFanD0 : fanOrig' idD0 = F.fanOrig idA := by simp [fanOrig']
    have hFanD1 : fanOrig' idD1 = F.fanOrig idA := by simp [fanOrig', hnd4.2.2.2.2.2.symm]
    refine amb_preserves_staticFac core F origOut' fanOrig' hOutAmb hFanAmb ?_ ?_ ?_
    · intro e hm; rw [hWG'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · have h1 := static_path_congr (static_path_cat (F.hasWire_fac hwA0) (F.cell_fac idA _ .aux0 .prin _ hnA (rfl : cellStepWeight (.dupPos pA) .aux0 .prin = some _))) (feq_id_right _)
        exact static_path_cast (hOutAmb _ hA0).symm (by simp [hOutC0, outBp]) (static_path_cat h1 (F.hasWire_fac hwC))
      · have h1 := static_path_congr (static_path_cat (F.hasWire_fac hwA1) (F.cell_fac idA _ .aux1 .prin _ hnA (rfl : cellStepWeight (.dupPos pA) .aux1 .prin = some _))) (feq_id_right _)
        exact static_path_cast (hOutAmb _ hA1).symm (by simp [hOutC1, outBp]) (static_path_cat h1 (F.hasWire_fac hwC))
      · exact static_path_cast (by simp [hOutD0, outBp]) (congrArg OrientedEnd.flip (hOutAmb _ hB0).symm)
          (static_path_congr (static_path_cat (F.cell_fac idB _ .prin .aux0 _ hnB (rfl : cellStepWeight .app .prin .aux0 = some _)) (F.hasWire_fac hwB0)) (feq_id_left _))
      · exact static_path_cast (by simp [hOutD1, outBp]) (congrArg OrientedEnd.flip (hOutAmb _ hB1).symm)
          (static_path_congr (static_path_cat (F.cell_fac idB _ .prin .aux1 _ hnB (rfl : cellStepWeight .app .prin .aux1 = some _)) (F.hasWire_fac hwB1)) (feq_id_left _))
      · exact static_path_nil_of_eq (by simp [hOutC0, hOutD0])
      · exact static_path_nil_of_eq (by simp [hOutC0, hOutD1])
      · exact static_path_nil_of_eq (by simp [hOutC1, hOutD0])
      · exact static_path_nil_of_eq (by simp [hOutC1, hOutD1])
    · intro nid c pin pout cw hm hc
      rw [hNG'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> (injection h with h1 h2; rw [h1]; subst h2)
      · cases pin <;> cases pout <;> simp [cellStepWeight] at hc <;> exact static_path_nil_of_eq (by simp [hOutC0])
      · cases pin <;> cases pout <;> simp [cellStepWeight] at hc <;> exact static_path_nil_of_eq (by simp [hOutC1])
      · cases pin <;> cases pout <;> simp [cellStepWeight] at hc <;> exact static_path_nil_of_eq (by simp [hOutD0])
      · cases pin <;> cases pout <;> simp [cellStepWeight] at hc <;> exact static_path_nil_of_eq (by simp [hOutD1])
    · intro nid p hd
      rw [hNG'] at hd
      have hD_path : ∃ γ : GoIPath G0 (F.fanOrig idA) outBp.flip, FEq (pathBKWeight γ) (.cat pA w) :=
        static_path_cat (F.fan_fac idA pA (Or.inl hnA)) (F.hasWire_fac hwC)
      rcases hd with hm | hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      · rcases hm with h | h | h | h
        · cases h
        · cases h
        · cases h
        · injection h with h1 h2; injection h2 with hp; rw [h1, hp]; exact static_path_cast hFanD1.symm (by simp [hOutD1]) hD_path
      · rcases hm with h | h | h | h
        · cases h
        · cases h
        · injection h with h1 h2; injection h2 with hp; rw [h1, hp]; exact static_path_cast hFanD0.symm (by simp [hOutD0]) hD_path
        · cases h
  | dupLam core idA idB idC0 idC1 idD0 idD1 sc w pB extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1 hA0 hA1 hB0 hB1 hNG hNG' hWG hWG' =>
    have hnd4 := nodup_four_ids (by rw [← hNG', ← core.nodesG'_eq]; exact core.wfG'.1)
    have hnA : HasNode G idA (.lam sc) := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.head _
    have hnB : HasNode G idB (.dupNeg pB) := by rw [HasNode, core.nodesG_eq, hNG]; exact List.Mem.tail _ (List.Mem.head _)
    have hwA0 : HasWire G extA0 (.node idA .aux0) wA0 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.head _)
    have hwA1 : HasWire G extA1 (.node idA .aux1) wA1 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.head _))
    have hwC  : HasWire G (.node idA .prin) (.node idB .prin) w := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hwCr : HasWire G (.node idB .prin) (.node idA .prin) (.rev w) := HasWire.of_mem_rev (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hwB0 : HasWire G (.node idB .aux0) extB0 wB0 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have hwB1 : HasWire G (.node idB .aux1) extB1 wB1 := HasWire.of_mem (by rw [core.wiresG_eq, hWG]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    let outA0 := F.origOut (.node idA .aux0)
    let outA1 := F.origOut (.node idA .aux1)
    let outAp := F.origOut (.node idA .prin)
    let origOut' : Endpoint → OrientedEnd := fun ep =>
      match ep with
      | .node nid p =>
        if nid = idC0 then (match p with | .prin => outA0 | _ => outA0.flip)
        else if nid = idC1 then (match p with | .prin => outA1 | _ => outA1.flip)
        else if nid = idD0 then (match p with | .aux0 => outA0 | .aux1 => outA1 | .prin => outAp)
        else if nid = idD1 then (match p with | .aux0 => outA0 | .aux1 => outA1 | .prin => outAp)
        else F.origOut (.node nid p)
      | _ => F.origOut ep
    let fanOrig' : NodeId → OrientedEnd := fun nid =>
      if nid = idC0 then F.fanOrig idB
      else if nid = idC1 then F.fanOrig idB
      else F.fanOrig nid
    have hAmbNe : ∀ nid p, core.isAmb (.node nid p) = true → nid ≠ idC0 ∧ nid ≠ idC1 ∧ nid ≠ idD0 ∧ nid ≠ idD1 := by
      intro nid p hamb
      have hnb := core.not_mem_badG'_of_amb hamb
      refine ⟨fun h => hnb (h ▸ core.locIdsG' _ _ (hNG'.symm ▸ List.Mem.head _)),
              fun h => hnb (h ▸ core.locIdsG' _ _ (hNG'.symm ▸ List.Mem.tail _ (List.Mem.head _))),
              fun h => hnb (h ▸ core.locIdsG' _ _ (hNG'.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
              fun h => hnb (h ▸ core.locIdsG' _ _ (hNG'.symm ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
    have hOutAmb : ∀ ep, core.isAmb ep = true → origOut' ep = F.origOut ep := by
      intro ep hamb; cases ep with
      | ext _ => rfl
      | node nid p =>
        have ⟨h0, h1, h2, h3⟩ := hAmbNe nid p hamb
        simp [origOut', h0, h1, h2, h3]
    have hFanAmb : ∀ nid, core.isAmb (.node nid .prin) = true → fanOrig' nid = F.fanOrig nid := by
      intro nid hamb
      have ⟨h0, h1, _, _⟩ := hAmbNe nid .prin hamb
      simp [fanOrig', h0, h1]
    have hOutC0 : ∀ p, origOut' (.node idC0 p) = match p with | .prin => outA0 | _ => outA0.flip := fun p => by simp [origOut']
    have hOutC1 : ∀ p, origOut' (.node idC1 p) = match p with | .prin => outA1 | _ => outA1.flip := fun p => by simp [origOut', hnd4.1.symm]
    have hOutD0 : ∀ p, origOut' (.node idD0 p) = match p with | .aux0 => outA0 | .aux1 => outA1 | .prin => outAp := fun p => by simp [origOut', hnd4.2.1.symm, hnd4.2.2.2.1.symm]
    have hOutD1 : ∀ p, origOut' (.node idD1 p) = match p with | .aux0 => outA0 | .aux1 => outA1 | .prin => outAp := fun p => by simp [origOut', hnd4.2.2.1.symm, hnd4.2.2.2.2.1.symm, hnd4.2.2.2.2.2.symm]
    have hFanC0 : fanOrig' idC0 = F.fanOrig idB := by simp [fanOrig']
    have hFanC1 : fanOrig' idC1 = F.fanOrig idB := by simp [fanOrig', hnd4.1.symm]
    refine amb_preserves_staticFac core F origOut' fanOrig' hOutAmb hFanAmb ?_ ?_ ?_
    · intro e hm; rw [hWG'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · exact static_path_cast (hOutAmb _ hA0).symm (by simp [hOutC0, outA0]) (F.hasWire_fac hwA0)
      · exact static_path_cast (hOutAmb _ hA1).symm (by simp [hOutC1, outA1]) (F.hasWire_fac hwA1)
      · have h2 := static_path_congr (static_path_cat (F.cell_fac idB _ .prin .aux0 _ hnB (rfl : cellStepWeight (.dupNeg pB) .prin .aux0 = some _)) (F.hasWire_fac hwB0)) (feq_id_left _)
        exact static_path_cast (by simp [hOutD0, outAp]) (congrArg OrientedEnd.flip (hOutAmb _ hB0).symm) (static_path_cat (F.hasWire_fac hwC) h2)
      · have h2 := static_path_congr (static_path_cat (F.cell_fac idB _ .prin .aux1 _ hnB (rfl : cellStepWeight (.dupNeg pB) .prin .aux1 = some _)) (F.hasWire_fac hwB1)) (feq_id_left _)
        exact static_path_cast (by simp [hOutD1, outAp]) (congrArg OrientedEnd.flip (hOutAmb _ hB1).symm) (static_path_cat (F.hasWire_fac hwC) h2)
      · exact static_path_nil_of_eq (by simp [hOutC0, hOutD0])
      · exact static_path_nil_of_eq (by simp [hOutC0, hOutD1])
      · exact static_path_nil_of_eq (by simp [hOutC1, hOutD0])
      · exact static_path_nil_of_eq (by simp [hOutC1, hOutD1])
    · intro nid c pin pout cw hm hc
      rw [hNG'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h <;> (injection h with h1 h2; rw [h1]; subst h2)
      · cases pin <;> cases pout <;> simp [cellStepWeight] at hc <;> exact static_path_nil_of_eq (by simp [hOutC0])
      · cases pin <;> cases pout <;> simp [cellStepWeight] at hc <;> exact static_path_nil_of_eq (by simp [hOutC1])
      · cases pin <;> cases pout <;> simp [cellStepWeight] at hc
        · exact static_path_cast (by simp [hOutD0, outAp]) (by simp [hOutD0, outA0]) (F.cell_fac idA (.lam sc) .prin .aux0 _ hnA (rfl : cellStepWeight (.lam sc) .prin .aux0 = some _))
        · exact static_path_cast (by simp [hOutD0, outAp]) (by simp [hOutD0, outA1]) (F.cell_fac idA (.lam sc) .prin .aux1 _ hnA (rfl : cellStepWeight (.lam sc) .prin .aux1 = some _))
        · exact static_path_cast (by simp [hOutD0, outA0]) (by simp [hOutD0, outAp]) (F.cell_fac idA (.lam sc) .aux0 .prin _ hnA (rfl : cellStepWeight (.lam sc) .aux0 .prin = some _))
        · exact static_path_cast (by simp [hOutD0, outA1]) (by simp [hOutD0, outAp]) (F.cell_fac idA (.lam sc) .aux1 .prin _ hnA (rfl : cellStepWeight (.lam sc) .aux1 .prin = some _))
      · cases pin <;> cases pout <;> simp [cellStepWeight] at hc
        · exact static_path_cast (by simp [hOutD1, outAp]) (by simp [hOutD1, outA0]) (F.cell_fac idA (.lam sc) .prin .aux0 _ hnA (rfl : cellStepWeight (.lam sc) .prin .aux0 = some _))
        · exact static_path_cast (by simp [hOutD1, outAp]) (by simp [hOutD1, outA1]) (F.cell_fac idA (.lam sc) .prin .aux1 _ hnA (rfl : cellStepWeight (.lam sc) .prin .aux1 = some _))
        · exact static_path_cast (by simp [hOutD1, outA0]) (by simp [hOutD1, outAp]) (F.cell_fac idA (.lam sc) .aux0 .prin _ hnA (rfl : cellStepWeight (.lam sc) .aux0 .prin = some _))
        · exact static_path_cast (by simp [hOutD1, outA1]) (by simp [hOutD1, outAp]) (F.cell_fac idA (.lam sc) .aux1 .prin _ hnA (rfl : cellStepWeight (.lam sc) .aux1 .prin = some _))
    · intro nid p hd
      rw [hNG'] at hd
      have hB_rev := static_path_cat (F.fan_fac idB pB (Or.inr hnB)) (F.hasWire_fac hwCr)
      have hC0_path : ∃ γ : GoIPath G0 (F.fanOrig idB) outA0, FEq (pathBKWeight γ) (.cat pB (.rev (.cat sc w))) :=
        static_path_congr
          (static_path_cat hB_rev (F.cell_fac idA (.lam sc) .prin .aux0 _ hnA (rfl : cellStepWeight (.lam sc) .prin .aux0 = some _)))
          (feq_trans (feq_cat_assoc pB (.rev w) (.rev sc)) (feq_cat_congr (feq_refl pB) (feq_symm (feq_rev_cat sc w))))
      have hC1_path : ∃ γ : GoIPath G0 (F.fanOrig idB) outA1, FEq (pathBKWeight γ) (.cat pB (.rev (.cat sc w))) :=
        static_path_congr
          (static_path_cat hB_rev (F.cell_fac idA (.lam sc) .prin .aux1 _ hnA (rfl : cellStepWeight (.lam sc) .prin .aux1 = some _)))
          (feq_trans (feq_cat_assoc pB (.rev w) (.rev sc)) (feq_cat_congr (feq_refl pB) (feq_symm (feq_rev_cat sc w))))
      rcases hd with hm | hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      · rcases hm with h | h | h | h
        · injection h with h1 h2; injection h2 with hp; rw [h1, hp]; exact static_path_cast hFanC0.symm (by simp [hOutC0]) hC0_path
        · cases h
        · cases h
        · cases h
      · rcases hm with h | h | h | h
        · cases h
        · injection h with h1 h2; injection h2 with hp; rw [h1, hp]; exact static_path_cast hFanC1.symm (by simp [hOutC1]) hC1_path
        · cases h
        · cases h
  | era E eraPort hEraLocNodes hEraMatch =>
    let origOut' : Endpoint → OrientedEnd := fun ep =>
      match ep with
      | .node nid p =>
        if isAmbEp E.core.badIdsG' (.node nid p) then F.origOut (.node nid p)
        else F.origOut (.node E.idOther (eraPort nid))
      | _ => F.origOut ep
    have hOutAmb : ∀ ep, E.core.isAmb ep = true → origOut' ep = F.origOut ep := by
      intro ep hamb; cases ep with
      | ext _ => rfl
      | node nid p =>
        have hnb := E.core.not_mem_badG'_of_amb hamb
        have htrue : isAmbEp E.core.badIdsG' (.node nid p) = true := (isAmbEp_node_iff _ nid p).mpr hnb
        simp [origOut', htrue]
    have hNotAmbG'_false : ∀ nid c p, (nid, c) ∈ E.core.locNodesG' → isAmbEp E.core.badIdsG' (.node nid p) = false := by
      intro nid c p hm
      cases h : isAmbEp E.core.badIdsG' (.node nid p) with
      | false => rfl
      | true => exact False.elim ((isAmbEp_node_iff _ nid p).mp h (E.core.locIdsG' nid c hm))
    refine amb_preserves_staticFac E.core F origOut' F.fanOrig hOutAmb (fun _ _ => rfl) ?_ ?_ ?_
    · intro e hm
      rcases hEraMatch e hm with ⟨eid, hdst, hsrcAmb, hw⟩ | ⟨eid, hsrc, hdstAmb, hw⟩
      · have hLocNode : ∃ ce, (eid, ce) ∈ E.core.locNodesG' := by
          rcases E.hLocW_G' e hm with ⟨_, eid', ce, hdst', hmn, _⟩ | ⟨⟨eid', ce, hsrc', hmn, _⟩, _⟩
          · rw [hdst] at hdst'; injection hdst' with hEq; subst hEq; exact ⟨ce, hmn⟩
          · rw [hsrc'] at hsrcAmb
            exact False.elim (E.core.not_mem_badG'_of_amb hsrcAmb (E.core.locIdsG' _ _ hmn))
        rcases hLocNode with ⟨ce, hmn⟩
        exact static_path_cast (hOutAmb e.src hsrcAmb).symm
          (by rw [hdst]; simp [origOut', hNotAmbG'_false eid ce .prin hmn])
          (F.hasWire_fac hw)
      · have hLocNode : ∃ ce, (eid, ce) ∈ E.core.locNodesG' := by
          rcases E.hLocW_G' e hm with ⟨_, eid', ce, hdst', hmn, _⟩ | ⟨⟨eid', ce, hsrc', hmn, _⟩, _⟩
          · rw [hdst'] at hdstAmb
            exact False.elim (E.core.not_mem_badG'_of_amb hdstAmb (E.core.locIdsG' _ _ hmn))
          · rw [hsrc] at hsrc'; injection hsrc' with hEq; subst hEq; exact ⟨ce, hmn⟩
        rcases hLocNode with ⟨ce, hmn⟩
        exact static_path_cast
          (by rw [hsrc]; simp [origOut', hNotAmbG'_false eid ce .prin hmn])
          (congrArg OrientedEnd.flip (hOutAmb e.dst hdstAmb).symm)
          (F.hasWire_fac hw)
    · intro nid c pin pout cw hm hc
      rcases hEraLocNodes nid c hm with rfl | rfl <;>
        cases pin <;> cases pout <;> simp [cellStepWeight] at hc
    · intro nid p hd
      rcases hd with hm | hm
      · rcases hEraLocNodes nid _ hm with h | h <;> cases h
      · rcases hEraLocNodes nid _ hm with h | h <;> cases h
  | demandAnn D =>
    have hnA : HasNode G D.idA .nfrcPos := by rw [HasNode, D.core.nodesG_eq, D.hLocN_G]; exact List.Mem.head _
    have hnB : HasNode G D.idB .nfrcNeg := by rw [HasNode, D.core.nodesG_eq, D.hLocN_G]; exact List.Mem.tail _ (List.Mem.head _)
    have hwA0 : HasWire G D.extA0 (.node D.idA .aux0) D.wA0 := HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.head _)
    have hwC  : HasWire G (.node D.idA .prin) (.node D.idB .prin) D.w := HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.head _))
    have hwB0 : HasWire G (.node D.idB .aux0) D.extB0 D.wB0 := HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    refine amb_preserves_staticFac D.core F F.origOut F.fanOrig (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_
    · intro e hm; rw [D.hLocW_G'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      exact static_path_congr
        (static_splice5 F hwA0 hnA (rfl : cellStepWeight .nfrcPos .aux0 .prin = some _) hwC hnB (rfl : cellStepWeight .nfrcNeg .prin .aux0 = some _) hwB0)
        (feq_cat_congr (feq_refl D.wA0) (feq_cat_congr (feq_trans (feq_id_left _) (feq_id_right _)) (feq_refl D.wB0)))
    · intro _ _ _ _ _ hm _; rw [D.hLocN_G'] at hm; cases hm
    · intro _ _ hd; rw [D.hLocN_G'] at hd; rcases hd with hm | hm <;> cases hm
  | demandAbsorb D =>
    have hnB : HasNode G D.idB D.cB := by rw [HasNode, D.core.nodesG_eq, D.hLocN_G]; exact List.Mem.head _
    have hnU : HasNode G D.idU D.cU := by rw [HasNode, D.core.nodesG_eq, D.hLocN_G]; exact List.Mem.tail _ (List.Mem.head _)
    have hcU_p0 : cellStepWeight D.cU .prin .aux0 = some .id := by rcases D.hU with h | h | h <;> rw [h] <;> rfl
    have hcbU_p0 : cellBKWeight D.cU .prin .aux0 = .id := by rcases D.hU with h | h | h <;> rw [h] <;> rfl
    have hw0 : HasWire G D.ext0 (.node D.idB .aux0) D.w0 := HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.head _)
    have hw1 : HasWire G D.ext1 (.node D.idB .aux1) D.w1 := HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.head _))
    have hwC : HasWire G (.node D.idB .prin) (.node D.idU .prin) D.w := HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hwU : HasWire G (.node D.idU .aux0) D.extU D.wU := HasWire.of_mem (by rw [D.core.wiresG_eq, D.hLocW_G]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    let origOut' : Endpoint → OrientedEnd := fun ep =>
      match ep with
      | .node nid p => if nid = D.idB' then F.origOut (.node D.idB p) else F.origOut (.node nid p)
      | _ => F.origOut ep
    let fanOrig' : NodeId → OrientedEnd := fun nid =>
      if nid = D.idB' then F.fanOrig D.idB else F.fanOrig nid
    have hNeB' : ∀ nid p, D.core.isAmb (.node nid p) = true → nid ≠ D.idB' := fun nid p hamb heq =>
      D.core.not_mem_badG'_of_amb hamb (heq ▸ D.core.locIdsG' _ _ (D.hLocN_G'.symm ▸ List.Mem.head _))
    have hOutAmb : ∀ ep, D.core.isAmb ep = true → origOut' ep = F.origOut ep := by
      intro ep hamb; cases ep with
      | ext _ => rfl
      | node nid p => simp [origOut', hNeB' nid p hamb]
    have hFanAmb : ∀ nid, D.core.isAmb (.node nid .prin) = true → fanOrig' nid = F.fanOrig nid := by
      intro nid hamb; simp [fanOrig', hNeB' nid .prin hamb]
    have hOutB' : ∀ p, origOut' (.node D.idB' p) = F.origOut (.node D.idB p) := fun p => by simp [origOut']
    have hFanB' : fanOrig' D.idB' = F.fanOrig D.idB := by simp [fanOrig']
    refine amb_preserves_staticFac D.core F origOut' fanOrig' hOutAmb hFanAmb ?_ ?_ ?_
    · intro e hm; rw [D.hLocW_G'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> dsimp only
      · exact static_path_cast (hOutAmb _ D.hAmb0).symm (congrArg OrientedEnd.flip (hOutB' .aux0).symm) (F.hasWire_fac hw0)
      · exact static_path_cast (hOutAmb _ D.hAmb1).symm (congrArg OrientedEnd.flip (hOutB' .aux1).symm) (F.hasWire_fac hw1)
      · have h2 := static_path_congr (static_path_cat (F.cell_fac D.idU D.cU .prin .aux0 .id hnU hcU_p0) (F.hasWire_fac hwU))
          (by rw [hcbU_p0]; exact feq_id_left D.wU)
        exact static_path_cast (hOutB' .prin).symm (congrArg OrientedEnd.flip (hOutAmb _ D.hAmbU).symm) (static_path_cat (F.hasWire_fac hwC) h2)
    · intro nid c pin pout cw hm hc
      rw [D.hLocN_G'] at hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      injection hm with h1 h2; rw [h1]; subst h2
      exact static_path_cast (congrArg OrientedEnd.flip (hOutB' pin).symm) (hOutB' pout).symm (F.cell_fac D.idB D.cB pin pout cw hnB hc)
    · intro nid p hd
      rw [D.hLocN_G'] at hd
      rcases hd with hm | hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
        (injection hm with h1 h2; rw [h1])
      · exact static_path_cast hFanB'.symm (hOutB' .prin).symm (F.fan_fac D.idB p (Or.inl (h2 ▸ hnB)))
      · exact static_path_cast hFanB'.symm (hOutB' .prin).symm (F.fan_fac D.idB p (Or.inr (h2 ▸ hnB)))
  | equiv Q =>
    refine ⟨{ origOut := F.origOut, fanOrig := F.fanOrig,
              ext_eq := fun e he => F.ext_eq e (Q.exts_eq ▸ he),
              wire_fac := fun e hm => by
                rcases Q.wires_bwd e.src e.dst e.w (HasWire.of_mem hm) with ⟨w0, hw0, hfeq⟩
                exact static_path_congr (F.hasWire_fac hw0) hfeq,
              cell_fac := fun nid c pin pout cw hn hc =>
                F.cell_fac nid c pin pout cw ((Q.nodes_iff nid c).mpr hn) hc,
              fan_fac := fun nid p hd =>
                F.fan_fac nid p (hd.imp (Q.nodes_iff nid _).mpr (Q.nodes_iff nid _).mpr) }⟩

/-- Multi-step preservation of `StaticFactorized` across ANY arbitrary S8S10 schedule! -/
theorem trace_preserves_StaticFactorized {G0 G1 G2 : GoIGraph}
    (hF : StaticFactorized G0 G1) (hT : S8S10Trace G1 G2) :
    StaticFactorized G0 G2 := by
  induction hT with
  | refl _ => exact hF
  | step hs _ ih => exact ih (step_preserves_StaticFactorized hF hs)

/-! ### 5.2 Headline Schedule-Independent Theorems -/

/-- **HEADLINE THEOREM 2 (`dynamic_edge_weight_is_static_path_weight`)**:
    For ANY closed de Bruijn $\lambda$-term `M` and ANY reachable net `G` obtained after ANY
    arbitrary schedule of $t$ S8S10 steps from `compileStaticGoI M`:
    1. EVERY live edge rope `e.w` (`e ∈ G.wires`) is the exact `pathBKWeight` of a valid straight
       non-backtracking static GoI path inside `compileStaticGoI M` (both `FEq` and `BKEq`),
    2. EVERY directed wire traversal `HasWire G u v w` equals `pathBKWeight` of a static GoI path,
    3. EVERY live fan trajectory `p` (`dupPos p` / `dupNeg p`) equals `pathBKWeight` of a static GoI path! -/
theorem dynamic_edge_weight_is_static_path_weight (M : DBTerm) (hClosed : ClosedDBTerm M)
    {G : GoIGraph} (hTrace : S8S10Trace (compileStaticGoI M) G) :
    (∀ e ∈ G.wires, ∃ (a b : OrientedEnd) (γ : GoIPath (compileStaticGoI M) a b),
      FEq (pathBKWeight γ) e.w ∧ BKEq (.bk (pathBKWeight γ)) (.bk e.w)) ∧
    (∀ u v w, HasWire G u v w → ∃ (a b : OrientedEnd) (γ : GoIPath (compileStaticGoI M) a b),
      FEq (pathBKWeight γ) w ∧ BKEq (.bk (pathBKWeight γ)) (.bk w)) ∧
    (∀ nid p, (HasNode G nid (.dupPos p) ∨ HasNode G nid (.dupNeg p)) →
      ∃ (a b : OrientedEnd) (γ : GoIPath (compileStaticGoI M) a b),
      FEq (pathBKWeight γ) p ∧ BKEq (.bk (pathBKWeight γ)) (.bk p)) := by
  rcases trace_preserves_StaticFactorized (staticFactorized_compileStaticGoI M hClosed) hTrace with ⟨F⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e hm
    rcases F.wire_fac e hm with ⟨γ, hγ⟩
    exact ⟨_, _, γ, hγ, bkEq_bk_congr hγ⟩
  · intro u v w hw
    rcases F.hasWire_fac hw with ⟨γ, hγ⟩
    exact ⟨_, _, γ, hγ, bkEq_bk_congr hγ⟩
  · intro nid p hd
    rcases F.fan_fac nid p hd with ⟨γ, hγ⟩
    exact ⟨_, _, γ, hγ, bkEq_bk_congr hγ⟩

/-- **HEADLINE THEOREM 3 (`fan_collision_static_path_factorization`)**:
    For ANY closed de Bruijn term `M`, ANY reachable net `G` under ANY schedule, and ANY active
    fan collision `dupPos(A, pA) —w→ dupNeg(B, pB)` in `G`:
    There exists a valid straight non-backtracking static GoI path `γ` in `compileStaticGoI M`
    whose BK-rope weight equals `pA · w · pB⁻¹`, and the dynamic fan-collision verdict is
    completely determined by whether `pathBKWeight γ` fixes `origin`:
      `fanPairingVerdict pA w pB = decide (evalF (pathBKWeight γ) origin = origin)`. -/
theorem fan_collision_static_path_factorization (M : DBTerm) (hClosed : ClosedDBTerm M)
    {G : GoIGraph} (hTrace : S8S10Trace (compileStaticGoI M) G)
    {idA idB : NodeId} {pA pB w : FWeight}
    (hA : HasNode G idA (.dupPos pA)) (hB : HasNode G idB (.dupNeg pB))
    (hW : HasWire G (.node idA .prin) (.node idB .prin) w) :
    ∃ (a b : OrientedEnd) (γ : GoIPath (compileStaticGoI M) a b),
      FEq (pathBKWeight γ) (.cat (.cat pA w) (.rev pB)) ∧
      (fanPairingVerdict pA w pB = true ↔ evalF (pathBKWeight γ) origin = origin) ∧
      fanPairingVerdict pA w pB = decide (evalF (pathBKWeight γ) origin = origin) := by
  rcases trace_preserves_StaticFactorized (staticFactorized_compileStaticGoI M hClosed) hTrace with ⟨F⟩
  rcases F.fan_fac idA pA (Or.inl hA) with ⟨γA, hγA⟩
  rcases F.hasWire_fac hW with ⟨γW, hγW⟩
  rcases F.fan_fac idB pB (Or.inr hB) with ⟨γB, hγB⟩
  let γ : GoIPath (compileStaticGoI M) (F.fanOrig idA) (F.fanOrig idB).flip :=
    (γA.append γW).append γB.rev
  have hγ : FEq (pathBKWeight γ) (.cat (.cat pA w) (.rev pB)) := by
    have hAW := feq_trans (pathBKWeight_append γA γW) (feq_cat_congr hγA hγW)
    have hBr := feq_trans (pathBKWeight_rev γB) (feq_rev_congr hγB)
    exact feq_trans (pathBKWeight_append (γA.append γW) γB.rev) (feq_cat_congr hAW hBr)
  have hIff : fanPairingVerdict pA w pB = true ↔ evalF (pathBKWeight γ) origin = origin := by
    rw [fanPairingVerdict_iff_loop_fixes_origin, hγ origin]
  refine ⟨_, _, γ, hγ, hIff, ?_⟩
  cases hv : fanPairingVerdict pA w pB with
  | true =>
    have hEq := hIff.mp hv
    simp [hEq]
  | false =>
    have hNe : evalF (pathBKWeight γ) origin ≠ origin := fun hEq => by
      have := hIff.mpr hEq; rw [hv] at this; cases this
    simp [hNe]

/-- **Static Verdict Determinism (`schedule_independent_verdict_from_static_path`)**:
    Given ANY static GoI path `γ` in `compileStaticGoI M`, ANY fan collision `(pA, w, pB)`
    arising under ANY schedule whose loop factors through `γ` (`FEq (pathBKWeight γ) (pA · w · pB⁻¹)`)
    computes the exact static verdict `decide (evalF (pathBKWeight γ) origin = origin)`. -/
theorem schedule_independent_verdict_from_static_path {M : DBTerm}
    {a b : OrientedEnd} (γ : GoIPath (compileStaticGoI M) a b)
    {pA w pB : FWeight} (hFac : FEq (pathBKWeight γ) (.cat (.cat pA w) (.rev pB))) :
    fanPairingVerdict pA w pB = decide (evalF (pathBKWeight γ) origin = origin) := by
  have hIff : fanPairingVerdict pA w pB = true ↔ evalF (pathBKWeight γ) origin = origin := by
    rw [fanPairingVerdict_iff_loop_fixes_origin, hFac origin]
  cases hv : fanPairingVerdict pA w pB with
  | true => simp [hIff.mp hv]
  | false =>
    have hNe : evalF (pathBKWeight γ) origin ≠ origin := fun hEq => by
      have := hIff.mpr hEq; rw [hv] at this; cases this
    simp [hNe]

/-- **HEADLINE THEOREM 4 (`all_schedules_identical_collision_verdicts`)**:
    For ANY closed de Bruijn term `M` and ANY TWO schedules `G0 ⟶* G1` and `G0 ⟶* G2`
    starting from `G0 := compileStaticGoI M`:
    1. **Global Schedule-Free Execution Formula Invariance**: `Ex(G1) = Ex(G2)` via a
       weight-preserving bijection `PathBijection G1 G2 e1 e2` (both `InEx` and `ExSem`),
    2. **Static Collision-Verdict Invariance**: ANY two corresponding fan collisions
       `(pA1, w1, pB1)` in `G1` and `(pA2, w2, pB2)` in `G2` factoring through `FEq`-equivalent
       static GoI collision paths `γ1, γ2` inside `compileStaticGoI M` necessarily compute the
       **exact same** pairing verdict `fanPairingVerdict pA1 w1 pB1 = fanPairingVerdict pA2 w2 pB2`! -/
theorem all_schedules_identical_collision_verdicts (M : DBTerm)
    {G1 G2 : GoIGraph}
    (hSched1 : S8S10Trace (compileStaticGoI M) G1)
    (hSched2 : S8S10Trace (compileStaticGoI M) G2) :
    G1.exts = G2.exts ∧
    (∀ e1 e2, Nonempty (PathBijection G1 G2 e1 e2)) ∧
    (∀ e1 e2 W, InEx G1 e1 e2 W ↔ InEx G2 e1 e2 W) ∧
    (∀ e1 e2 s1 s2, ExSem G1 e1 e2 s1 s2 ↔ ExSem G2 e1 e2 s1 s2) ∧
    (∀ {a1 b1 a2 b2 : OrientedEnd}
       (γ1 : GoIPath (compileStaticGoI M) a1 b1)
       (γ2 : GoIPath (compileStaticGoI M) a2 b2)
       {pA1 w1 pB1 pA2 w2 pB2 : FWeight},
       FEq (pathBKWeight γ1) (.cat (.cat pA1 w1) (.rev pB1)) →
       FEq (pathBKWeight γ2) (.cat (.cat pA2 w2) (.rev pB2)) →
       FEq (pathBKWeight γ1) (pathBKWeight γ2) →
       fanPairingVerdict pA1 w1 pB1 = fanPairingVerdict pA2 w2 pB2) := by
  have ⟨hE1, hB1, hIn1, hSem1⟩ := trace_preserves_Ex_exact hSched1
  have ⟨hE2, hB2, hIn2, hSem2⟩ := trace_preserves_Ex_exact hSched2
  refine ⟨hE1.trans hE2.symm, ?_, fun e1 e2 W => (hIn1 e1 e2 W).trans (hIn2 e1 e2 W).symm,
    fun e1 e2 s1 s2 => (hSem1 e1 e2 s1 s2).trans (hSem2 e1 e2 s1 s2).symm, ?_⟩
  · intro e1 e2
    rcases hB1 e1 e2 with ⟨b1⟩
    rcases hB2 e1 e2 with ⟨b2⟩
    exact ⟨b1.symm.trans b2⟩
  · intro a1 b1 a2 b2 γ1 γ2 pA1 w1 pB1 pA2 w2 pB2 hF1 hF2 hEq12
    rw [schedule_independent_verdict_from_static_path γ1 hF1,
        schedule_independent_verdict_from_static_path γ2 hF2,
        hEq12 origin]

/-- **HEADLINE THEOREM 5 (`static_path_bound_transfers_to_all_schedules`)**:
    Universal Schedule-Free Transfer Principle:
    EVERY `FEq`-invariant structural property `P : FWeight → Prop` proved once on all static GoI
    paths of `compileStaticGoI M` transfers **automatically and unconditionally** to:
    1. EVERY live edge rope `e.w` (`e ∈ G.wires`),
    2. EVERY directed wire traversal `HasWire G u v w`,
    3. EVERY live fan trajectory `p` (`dupPos p` / `dupNeg p`), AND
    4. EVERY active fan-collision loop weight `pA · w · pB⁻¹`
    in ALL intermediate nets `G` reachable under ALL schedules! -/
theorem static_path_bound_transfers_to_all_schedules (M : DBTerm) (hClosed : ClosedDBTerm M)
    (P : FWeight → Prop) (hResp : ∀ {w1 w2}, FEq w1 w2 → P w1 → P w2)
    (hStatic : ∀ (a b : OrientedEnd) (γ : GoIPath (compileStaticGoI M) a b), P (pathBKWeight γ))
    {G : GoIGraph} (hTrace : S8S10Trace (compileStaticGoI M) G) :
    (∀ e ∈ G.wires, P e.w) ∧
    (∀ u v w, HasWire G u v w → P w) ∧
    (∀ nid p, (HasNode G nid (.dupPos p) ∨ HasNode G nid (.dupNeg p)) → P p) ∧
    (∀ idA idB pA pB w,
      HasNode G idA (.dupPos pA) → HasNode G idB (.dupNeg pB) →
      HasWire G (.node idA .prin) (.node idB .prin) w →
      P (.cat (.cat pA w) (.rev pB))) := by
  have ⟨hWires, hHasW, hFans⟩ := dynamic_edge_weight_is_static_path_weight M hClosed hTrace
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e hm; rcases hWires e hm with ⟨a, b, γ, hγ, _⟩; exact hResp hγ (hStatic a b γ)
  · intro u v w hw; rcases hHasW u v w hw with ⟨a, b, γ, hγ, _⟩; exact hResp hγ (hStatic a b γ)
  · intro nid p hd; rcases hFans nid p hd with ⟨a, b, γ, hγ, _⟩; exact hResp hγ (hStatic a b γ)
  · intro idA idB pA pB w hA hB hW
    rcases fan_collision_static_path_factorization M hClosed hTrace hA hB hW with ⟨a, b, γ, hγ, _, _⟩
    exact hResp hγ (hStatic a b γ)

/-! ============================================================================
    PART 6 — Concrete Kernel-Verified Witnesses (`C2 C2`, `C3 C2`, `K I (λ_. Ω)`,
             Self-Nested β, & Two-Schedule `dupComm` Diamond)
    ============================================================================ -/

/-! ### 6.1 Constructive Kernel-Decidable Graph & Surgery Checkers -/

def memBool {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => (x == y) || memBool x ys

theorem memBool_eq_true_iff {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memBool]
  | cons y ys ih =>
    simp only [memBool, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

def nodupBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(memBool x xs) && nodupBool xs

theorem nodup_of_nodupBool {α : Type} [DecidableEq α] {xs : List α}
    (h : nodupBool xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, ih h.2⟩
    intro hm
    have hc := (memBool_eq_true_iff x xs).mpr hm
    rw [h.1] at hc; cases hc

def wellFormedBool (G : GoIGraph) : Bool :=
  nodupBool (G.nodes.map Prod.fst) &&
  nodupBool G.exts &&
  nodupBool (wireEndpoints G.wires)

theorem wellFormed_of_bool {G : GoIGraph} (h : wellFormedBool G = true) : WellFormed G := by
  simp only [wellFormedBool, Bool.and_eq_true] at h
  exact ⟨nodup_of_nodupBool h.1.1, nodup_of_nodupBool h.1.2, nodup_of_nodupBool h.2⟩

/-- Check whether wire `e` is represented (either directly or flipped) in wire list `ws`. -/
def wireCompatIn (ws : List Wire) (e : Wire) : Bool :=
  ws.any fun e' =>
    (e' == e) ||
    ((e'.src == e.dst) && (e'.dst == e.src) &&
      ((e'.w == .rev e.w) || (e.w == .rev e'.w) || ((e.w == .id) && (e'.w == .id))))

theorem wireCompatIn_hasWire {G : GoIGraph} {e : Wire} (h : wireCompatIn G.wires e = true) :
    (∃ w', HasWire G e.src e.dst w' ∧ FEq w' e.w) ∧
    (∃ w', HasWire G e.dst e.src w' ∧ FEq w' (.rev e.w)) := by
  unfold wireCompatIn at h
  have ⟨e', hm, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with rfl | ⟨⟨hsrc, hdst⟩, hcase⟩
  · exact ⟨⟨e'.w, Or.inl hm, feq_refl _⟩, ⟨.rev e'.w, Or.inr ⟨e'.w, hm, rfl⟩, feq_refl _⟩⟩
  · rcases e' with ⟨s', d', w'⟩; dsimp only at hsrc hdst hcase; subst hsrc; subst hdst
    rcases hcase with (hw | hw) | ⟨h1, h2⟩
    · exact ⟨⟨.rev w', Or.inr ⟨w', hm, rfl⟩, by rw [hw]; exact feq_rev_rev e.w⟩,
             ⟨w', Or.inl hm, by rw [hw]; exact feq_refl _⟩⟩
    · exact ⟨⟨.rev w', Or.inr ⟨w', hm, rfl⟩, by rw [hw]; exact feq_refl _⟩,
             ⟨w', Or.inl hm, by rw [hw]; exact feq_symm (feq_rev_rev w')⟩⟩
    · exact ⟨⟨.rev w', Or.inr ⟨w', hm, rfl⟩, by rw [h1, h2]; exact feq_rev_id⟩,
             ⟨w', Or.inl hm, by rw [h1, h2]; exact feq_symm feq_rev_id⟩⟩

def graphEquivBool (G1 G2 : GoIGraph) : Bool :=
  wellFormedBool G1 &&
  wellFormedBool G2 &&
  (G2.exts == G1.exts) &&
  G1.nodes.all (fun x => memBool x G2.nodes) &&
  G2.nodes.all (fun x => memBool x G1.nodes) &&
  G1.wires.all (fun e => wireCompatIn G2.wires e) &&
  G2.wires.all (fun e => wireCompatIn G1.wires e)

theorem graphEquiv_of_bool {G1 G2 : GoIGraph} (h : graphEquivBool G1 G2 = true) :
    GraphEquiv G1 G2 := by
  simp only [graphEquivBool, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hwf1, hwf2⟩, hexts⟩, hn12⟩, hn21⟩, hw12⟩, hw21⟩
  refine ⟨wellFormed_of_bool hwf1, wellFormed_of_bool hwf2, hexts, ?_, ?_, ?_⟩
  · intro nid c
    constructor
    · intro hm; exact (memBool_eq_true_iff (nid, c) G2.nodes).mp (List.all_eq_true.mp hn12 (nid, c) hm)
    · intro hm; exact (memBool_eq_true_iff (nid, c) G1.nodes).mp (List.all_eq_true.mp hn21 (nid, c) hm)
  · intro u v w hw
    rcases hw with hm | ⟨w0, hm, rfl⟩
    · exact (wireCompatIn_hasWire (List.all_eq_true.mp hw12 ⟨u, v, w⟩ hm)).1
    · exact (wireCompatIn_hasWire (List.all_eq_true.mp hw12 ⟨v, u, w0⟩ hm)).2
  · intro u v w' hw'
    rcases hw' with hm | ⟨w0, hm, rfl⟩
    · exact (wireCompatIn_hasWire (List.all_eq_true.mp hw21 ⟨u, v, w'⟩ hm)).1
    · exact (wireCompatIn_hasWire (List.all_eq_true.mp hw21 ⟨v, u, w0⟩ hm)).2

def ambCoreBool (G G' : GoIGraph)
    (locN locN' remN : List (NodeId × GoICell))
    (locW locW' remW : List Wire)
    (badG badG' : List NodeId) : Bool :=
  (G'.exts == G.exts) &&
  wellFormedBool G &&
  wellFormedBool G' &&
  (G.nodes == locN ++ remN) &&
  (G'.nodes == locN' ++ remN) &&
  (G.wires == locW ++ remW) &&
  (G'.wires == locW' ++ remW) &&
  locN.all (fun x => memBool x.1 badG) &&
  locN'.all (fun x => memBool x.1 badG') &&
  remN.all (fun x => !(memBool x.1 badG) && !(memBool x.1 badG')) &&
  remW.all (fun e => isAmbEp (badG ++ badG') e.src && isAmbEp (badG ++ badG') e.dst)

def ambCore_of_bool {G G' : GoIGraph}
    {locN locN' remN : List (NodeId × GoICell)}
    {locW locW' remW : List Wire}
    {badG badG' : List NodeId}
    (h : ambCoreBool G G' locN locN' remN locW locW' remW badG badG' = true) :
    AmbCore G G' where
  locNodesG  := locN
  locNodesG' := locN'
  remNodes   := remN
  locWiresG  := locW
  locWiresG' := locW'
  remWires   := remW
  badIdsG    := badG
  badIdsG'   := badG'
  exts_eq    := by simp only [ambCoreBool, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1
  wfG        := by simp only [ambCoreBool, Bool.and_eq_true, beq_iff_eq] at h; exact wellFormed_of_bool h.1.1.1.1.1.1.1.1.1.2
  wfG'       := by simp only [ambCoreBool, Bool.and_eq_true, beq_iff_eq] at h; exact wellFormed_of_bool h.1.1.1.1.1.1.1.1.2
  nodesG_eq  := by simp only [ambCoreBool, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.2
  nodesG'_eq := by simp only [ambCoreBool, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.2
  wiresG_eq  := by simp only [ambCoreBool, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.2
  wiresG'_eq := by simp only [ambCoreBool, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2
  locIdsG    := fun nid c hm => by
    simp only [ambCoreBool, Bool.and_eq_true, beq_iff_eq] at h
    exact (memBool_eq_true_iff nid badG).mp (List.all_eq_true.mp h.1.1.1.2 (nid, c) hm)
  locIdsG'   := fun nid c hm => by
    simp only [ambCoreBool, Bool.and_eq_true, beq_iff_eq] at h
    exact (memBool_eq_true_iff nid badG').mp (List.all_eq_true.mp h.1.1.2 (nid, c) hm)
  remIdsDisjG := fun nid c hm hbad => by
    simp only [ambCoreBool, Bool.and_eq_true, beq_iff_eq] at h
    have h1 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h.1.2 (nid, c) hm)
    have h2 := (memBool_eq_true_iff nid badG).mpr hbad
    rw [h2] at h1; cases h1.1
  remIdsDisjG' := fun nid c hm hbad => by
    simp only [ambCoreBool, Bool.and_eq_true, beq_iff_eq] at h
    have h1 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h.1.2 (nid, c) hm)
    have h2 := (memBool_eq_true_iff nid badG').mpr hbad
    rw [h2] at h1; cases h1.2
  remWiresAmb := fun e hm => by
    simp only [ambCoreBool, Bool.and_eq_true, beq_iff_eq] at h
    exact (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h.2 e hm)

/-! ### 6.2 Reusable Automated Single-Step Concrete Trace Builders -/

def betaNextGraph (G : GoIGraph) (idA idB : Nat) (sc w : FWeight)
    (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight) : GoIGraph :=
  let remN := G.nodes.filter (fun nc => nc.1 != idA && nc.1 != idB)
  let remW := G.wires.filter (fun e => isAmbEp [idA, idB] e.src && isAmbEp [idA, idB] e.dst)
  { nodes := remN
    wires := [⟨extA0, extB0, .cat wA0 (.cat (.cat sc w) wB0)⟩,
              ⟨extA1, extB1, .cat wA1 (.cat (.cat sc w) wB1)⟩] ++ remW
    exts  := G.exts }

def mkBetaTrace (G : GoIGraph) (idA idB : Nat) (sc w : FWeight)
    (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight)
    (hCheck :
      let remN := G.nodes.filter (fun nc => nc.1 != idA && nc.1 != idB)
      let remW := G.wires.filter (fun e => isAmbEp [idA, idB] e.src && isAmbEp [idA, idB] e.dst)
      let locN := [(idA, GoICell.lam sc), (idB, .app)]
      let locW := [⟨extA0, .node idA .aux0, wA0⟩, ⟨extA1, .node idA .aux1, wA1⟩,
                   ⟨.node idA .prin, .node idB .prin, w⟩,
                   ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩]
      let locW' := [⟨extA0, extB0, .cat wA0 (.cat (.cat sc w) wB0)⟩,
                    ⟨extA1, extB1, .cat wA1 (.cat (.cat sc w) wB1)⟩]
      let Gp : GoIGraph := { nodes := locN ++ remN, wires := locW ++ remW, exts := G.exts }
      let Gn : GoIGraph := { nodes := remN, wires := locW' ++ remW, exts := G.exts }
      (graphEquivBool G Gp &&
       ambCoreBool Gp Gn locN [] remN locW locW' remW [idA, idB] [] &&
       isAmbEp [idA, idB] extA0 && isAmbEp [idA, idB] extA1 &&
       isAmbEp [idA, idB] extB0 && isAmbEp [idA, idB] extB1) = true) :
    S8S10Trace G (betaNextGraph G idA idB sc w extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1) := by
  dsimp only [betaNextGraph] at hCheck ⊢
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨hEq, hAmb⟩, hA0⟩, hA1⟩, hB0⟩, hB1⟩
  let core := ambCore_of_bool hAmb
  exact .step ⟨.equiv (graphEquiv_of_bool hEq)⟩
    (.step ⟨.beta core idA idB sc w extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hA0)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hA1)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hB0)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hB1)
      rfl rfl rfl rfl⟩ (.refl _))

def betaLoopNextGraph (G : GoIGraph) (idA idB : Nat) (sc wLoop w : FWeight)
    (extB0 extB1 : Endpoint) (wB0 wB1 : FWeight) : GoIGraph :=
  let remN := G.nodes.filter (fun nc => nc.1 != idA && nc.1 != idB)
  let remW := G.wires.filter (fun e => isAmbEp [idA, idB] e.src && isAmbEp [idA, idB] e.dst)
  { nodes := remN
    wires := [⟨extB0, extB1, .cat (.rev wB0) (.cat (.rev (.cat sc w)) (.cat wLoop (.cat (.cat sc w) wB1)))⟩] ++ remW
    exts  := G.exts }

def mkBetaLoopTrace (G : GoIGraph) (idA idB : Nat) (sc wLoop w : FWeight)
    (extB0 extB1 : Endpoint) (wB0 wB1 : FWeight)
    (hCheck :
      let remN := G.nodes.filter (fun nc => nc.1 != idA && nc.1 != idB)
      let remW := G.wires.filter (fun e => isAmbEp [idA, idB] e.src && isAmbEp [idA, idB] e.dst)
      let locN := [(idA, GoICell.lam sc), (idB, .app)]
      let locW := [⟨.node idA .aux0, .node idA .aux1, wLoop⟩,
                   ⟨.node idA .prin, .node idB .prin, w⟩,
                   ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩]
      let locW' := [⟨extB0, extB1, .cat (.rev wB0) (.cat (.rev (.cat sc w)) (.cat wLoop (.cat (.cat sc w) wB1)))⟩]
      let Gp : GoIGraph := { nodes := locN ++ remN, wires := locW ++ remW, exts := G.exts }
      let Gn : GoIGraph := { nodes := remN, wires := locW' ++ remW, exts := G.exts }
      (graphEquivBool G Gp &&
       ambCoreBool Gp Gn locN [] remN locW locW' remW [idA, idB] [] &&
       isAmbEp [idA, idB] extB0 && isAmbEp [idA, idB] extB1) = true) :
    S8S10Trace G (betaLoopNextGraph G idA idB sc wLoop w extB0 extB1 wB0 wB1) := by
  dsimp only [betaLoopNextGraph] at hCheck ⊢
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨hEq, hAmb⟩, hB0⟩, hB1⟩
  let core := ambCore_of_bool hAmb
  exact .step ⟨.equiv (graphEquiv_of_bool hEq)⟩
    (.step ⟨.betaLoop core idA idB sc wLoop w extB0 extB1 wB0 wB1
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hB0)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hB1)
      rfl rfl rfl rfl⟩ (.refl _))

def dupLamNextGraph (G : GoIGraph) (idA idB idC0 idC1 idD0 idD1 : Nat)
    (sc w pB : FWeight) (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight) : GoIGraph :=
  let remN := G.nodes.filter (fun nc => nc.1 != idA && nc.1 != idB)
  let remW := G.wires.filter (fun e => isAmbEp [idA, idB] e.src && isAmbEp [idA, idB] e.dst)
  let pNew := FWeight.cat pB (.rev (.cat sc w))
  let locN' := [(idC0, GoICell.dupPos pNew), (idC1, .dupNeg pNew), (idD0, .lam sc), (idD1, .lam sc)]
  let locW' := [⟨extA0, .node idC0 .prin, wA0⟩, ⟨extA1, .node idC1 .prin, wA1⟩,
                ⟨.node idD0 .prin, extB0, .cat w wB0⟩, ⟨.node idD1 .prin, extB1, .cat w wB1⟩,
                ⟨.node idC0 .aux0, .node idD0 .aux0, .id⟩, ⟨.node idC0 .aux1, .node idD1 .aux0, .id⟩,
                ⟨.node idC1 .aux0, .node idD0 .aux1, .id⟩, ⟨.node idC1 .aux1, .node idD1 .aux1, .id⟩]
  { nodes := locN' ++ remN, wires := locW' ++ remW, exts := G.exts }

def mkDupLamTrace (G : GoIGraph) (idA idB idC0 idC1 idD0 idD1 : Nat)
    (sc w pB : FWeight) (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight)
    (hCheck :
      let remN := G.nodes.filter (fun nc => nc.1 != idA && nc.1 != idB)
      let remW := G.wires.filter (fun e => isAmbEp [idA, idB] e.src && isAmbEp [idA, idB] e.dst)
      let pNew := FWeight.cat pB (.rev (.cat sc w))
      let locN := [(idA, GoICell.lam sc), (idB, .dupNeg pB)]
      let locN' := [(idC0, GoICell.dupPos pNew), (idC1, .dupNeg pNew), (idD0, .lam sc), (idD1, .lam sc)]
      let locW := [⟨extA0, .node idA .aux0, wA0⟩, ⟨extA1, .node idA .aux1, wA1⟩,
                   ⟨.node idA .prin, .node idB .prin, w⟩,
                   ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩]
      let locW' := [⟨extA0, .node idC0 .prin, wA0⟩, ⟨extA1, .node idC1 .prin, wA1⟩,
                    ⟨.node idD0 .prin, extB0, .cat w wB0⟩, ⟨.node idD1 .prin, extB1, .cat w wB1⟩,
                    ⟨.node idC0 .aux0, .node idD0 .aux0, .id⟩, ⟨.node idC0 .aux1, .node idD1 .aux0, .id⟩,
                    ⟨.node idC1 .aux0, .node idD0 .aux1, .id⟩, ⟨.node idC1 .aux1, .node idD1 .aux1, .id⟩]
      let bad' := [idC0, idC1, idD0, idD1]
      let Gp : GoIGraph := { nodes := locN ++ remN, wires := locW ++ remW, exts := G.exts }
      let Gn : GoIGraph := { nodes := locN' ++ remN, wires := locW' ++ remW, exts := G.exts }
      (graphEquivBool G Gp &&
       ambCoreBool Gp Gn locN locN' remN locW locW' remW [idA, idB] bad' &&
       isAmbEp ([idA, idB] ++ bad') extA0 && isAmbEp ([idA, idB] ++ bad') extA1 &&
       isAmbEp ([idA, idB] ++ bad') extB0 && isAmbEp ([idA, idB] ++ bad') extB1) = true) :
    S8S10Trace G (dupLamNextGraph G idA idB idC0 idC1 idD0 idD1 sc w pB extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1) := by
  dsimp only [dupLamNextGraph] at hCheck ⊢
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨hEq, hAmb⟩, hA0⟩, hA1⟩, hB0⟩, hB1⟩
  let core := ambCore_of_bool hAmb
  exact .step ⟨.equiv (graphEquiv_of_bool hEq)⟩
    (.step ⟨.dupLam core idA idB idC0 idC1 idD0 idD1 sc w pB extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hA0)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hA1)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hB0)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hB1)
      rfl rfl rfl rfl⟩ (.refl _))

def dupAnnNextGraph (G : GoIGraph) (idA idB : Nat) (w : FWeight)
    (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight) : GoIGraph :=
  let remN := G.nodes.filter (fun nc => nc.1 != idA && nc.1 != idB)
  let remW := G.wires.filter (fun e => isAmbEp [idA, idB] e.src && isAmbEp [idA, idB] e.dst)
  { nodes := remN
    wires := [⟨extA0, extB0, .cat wA0 (.cat w wB0)⟩, ⟨extA1, extB1, .cat wA1 (.cat w wB1)⟩] ++ remW
    exts  := G.exts }

def mkDupAnnTrace (G : GoIGraph) (idA idB : Nat) (pA w pB : FWeight)
    (hAnn : fanPairingVerdict pA w pB = true)
    (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight)
    (hCheck :
      let remN := G.nodes.filter (fun nc => nc.1 != idA && nc.1 != idB)
      let remW := G.wires.filter (fun e => isAmbEp [idA, idB] e.src && isAmbEp [idA, idB] e.dst)
      let locN := [(idA, GoICell.dupPos pA), (idB, .dupNeg pB)]
      let locW := [⟨extA0, .node idA .aux0, wA0⟩, ⟨extA1, .node idA .aux1, wA1⟩,
                   ⟨.node idA .prin, .node idB .prin, w⟩,
                   ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩]
      let locW' := [⟨extA0, extB0, .cat wA0 (.cat w wB0)⟩, ⟨extA1, extB1, .cat wA1 (.cat w wB1)⟩]
      let Gp : GoIGraph := { nodes := locN ++ remN, wires := locW ++ remW, exts := G.exts }
      let Gn : GoIGraph := { nodes := remN, wires := locW' ++ remW, exts := G.exts }
      (graphEquivBool G Gp &&
       ambCoreBool Gp Gn locN [] remN locW locW' remW [idA, idB] [] &&
       isAmbEp [idA, idB] extA0 && isAmbEp [idA, idB] extA1 &&
       isAmbEp [idA, idB] extB0 && isAmbEp [idA, idB] extB1) = true) :
    S8S10Trace G (dupAnnNextGraph G idA idB w extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1) := by
  dsimp only [dupAnnNextGraph] at hCheck ⊢
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨hEq, hAmb⟩, hA0⟩, hA1⟩, hB0⟩, hB1⟩
  let core := ambCore_of_bool hAmb
  exact .step ⟨.equiv (graphEquiv_of_bool hEq)⟩
    (.step ⟨.dupAnn core idA idB pA w pB hAnn extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hA0)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hA1)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hB0)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hB1)
      rfl rfl rfl rfl⟩ (.refl _))

def dupCommNextGraph (G : GoIGraph) (idA idB idC0 idC1 idD0 idD1 : Nat)
    (pA w pB : FWeight) (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight) : GoIGraph :=
  let remN := G.nodes.filter (fun nc => nc.1 != idA && nc.1 != idB)
  let remW := G.wires.filter (fun e => isAmbEp [idA, idB] e.src && isAmbEp [idA, idB] e.dst)
  let locN' := [(idC0, GoICell.dupNeg (.cat pB (.rev w))), (idC1, .dupNeg (.cat pB (.rev w))),
                (idD0, .dupPos (.cat pA w)),              (idD1, .dupPos (.cat pA w))]
  let locW' := [⟨extA0, .node idC0 .prin, wA0⟩, ⟨extA1, .node idC1 .prin, wA1⟩,
                ⟨.node idD0 .prin, extB0, wB0⟩, ⟨.node idD1 .prin, extB1, wB1⟩,
                ⟨.node idC0 .aux0, .node idD0 .aux0, w⟩, ⟨.node idC0 .aux1, .node idD1 .aux0, w⟩,
                ⟨.node idC1 .aux0, .node idD0 .aux1, w⟩, ⟨.node idC1 .aux1, .node idD1 .aux1, w⟩]
  { nodes := locN' ++ remN, wires := locW' ++ remW, exts := G.exts }

def mkDupCommTrace (G : GoIGraph) (idA idB idC0 idC1 idD0 idD1 : Nat)
    (pA w pB : FWeight) (hComm : fanPairingVerdict pA w pB = false)
    (extA0 extA1 extB0 extB1 : Endpoint) (wA0 wA1 wB0 wB1 : FWeight)
    (hCheck :
      let remN := G.nodes.filter (fun nc => nc.1 != idA && nc.1 != idB)
      let remW := G.wires.filter (fun e => isAmbEp [idA, idB] e.src && isAmbEp [idA, idB] e.dst)
      let locN := [(idA, GoICell.dupPos pA), (idB, .dupNeg pB)]
      let locN' := [(idC0, GoICell.dupNeg (.cat pB (.rev w))), (idC1, .dupNeg (.cat pB (.rev w))),
                    (idD0, .dupPos (.cat pA w)),              (idD1, .dupPos (.cat pA w))]
      let locW := [⟨extA0, .node idA .aux0, wA0⟩, ⟨extA1, .node idA .aux1, wA1⟩,
                   ⟨.node idA .prin, .node idB .prin, w⟩,
                   ⟨.node idB .aux0, extB0, wB0⟩, ⟨.node idB .aux1, extB1, wB1⟩]
      let locW' := [⟨extA0, .node idC0 .prin, wA0⟩, ⟨extA1, .node idC1 .prin, wA1⟩,
                    ⟨.node idD0 .prin, extB0, wB0⟩, ⟨.node idD1 .prin, extB1, wB1⟩,
                    ⟨.node idC0 .aux0, .node idD0 .aux0, w⟩, ⟨.node idC0 .aux1, .node idD1 .aux0, w⟩,
                    ⟨.node idC1 .aux0, .node idD0 .aux1, w⟩, ⟨.node idC1 .aux1, .node idD1 .aux1, w⟩]
      let bad' := [idC0, idC1, idD0, idD1]
      let Gp : GoIGraph := { nodes := locN ++ remN, wires := locW ++ remW, exts := G.exts }
      let Gn : GoIGraph := { nodes := locN' ++ remN, wires := locW' ++ remW, exts := G.exts }
      (graphEquivBool G Gp &&
       ambCoreBool Gp Gn locN locN' remN locW locW' remW [idA, idB] bad' &&
       isAmbEp ([idA, idB] ++ bad') extA0 && isAmbEp ([idA, idB] ++ bad') extA1 &&
       isAmbEp ([idA, idB] ++ bad') extB0 && isAmbEp ([idA, idB] ++ bad') extB1) = true) :
    S8S10Trace G (dupCommNextGraph G idA idB idC0 idC1 idD0 idD1 pA w pB extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1) := by
  dsimp only [dupCommNextGraph] at hCheck ⊢
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨hEq, hAmb⟩, hA0⟩, hA1⟩, hB0⟩, hB1⟩
  let core := ambCore_of_bool hAmb
  exact .step ⟨.equiv (graphEquiv_of_bool hEq)⟩
    (.step ⟨.dupComm core idA idB idC0 idC1 idD0 idD1 pA w pB hComm extA0 extA1 extB0 extB1 wA0 wA1 wB0 wB1
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hA0)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hA1)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hB0)
      (by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hB1)
      rfl rfl rfl rfl⟩ (.refl _))

def eraBinNextGraph (G : GoIGraph) (idEra idOther idE0 idE1 : Nat)
    (cE0 cE1 : GoICell) (ext0 ext1 : Endpoint) (w0 w1 : FWeight) : GoIGraph :=
  let remN := G.nodes.filter (fun nc => nc.1 != idEra && nc.1 != idOther)
  let remW := G.wires.filter (fun e => isAmbEp [idEra, idOther] e.src && isAmbEp [idEra, idOther] e.dst)
  { nodes := [(idE0, cE0), (idE1, cE1)] ++ remN
    wires := [⟨ext0, .node idE0 .prin, w0⟩, ⟨ext1, .node idE1 .prin, w1⟩] ++ remW
    exts  := G.exts }

def mkEraBinTrace (G : GoIGraph) (idEra idOther idE0 idE1 : Nat)
    (cEra cOther cE0 cE1 : GoICell) (wCut : FWeight)
    (ext0 ext1 : Endpoint) (w0 w1 : FWeight)
    (hEra : cEra = .eraPos ∨ cEra = .eraNeg)
    (hE0 : cE0 = .eraPos ∨ cE0 = .eraNeg)
    (hE1 : cE1 = .eraPos ∨ cE1 = .eraNeg)
    (hCheck :
      let remN := G.nodes.filter (fun nc => nc.1 != idEra && nc.1 != idOther)
      let remW := G.wires.filter (fun e => isAmbEp [idEra, idOther] e.src && isAmbEp [idEra, idOther] e.dst)
      let locN := [(idEra, cEra), (idOther, cOther)]
      let locN' := [(idE0, cE0), (idE1, cE1)]
      let locW := [⟨.node idEra .prin, .node idOther .prin, wCut⟩,
                   ⟨ext0, .node idOther .aux0, w0⟩, ⟨ext1, .node idOther .aux1, w1⟩]
      let locW' := [⟨ext0, .node idE0 .prin, w0⟩, ⟨ext1, .node idE1 .prin, w1⟩]
      let bad' := [idE0, idE1]
      let Gp : GoIGraph := { nodes := locN ++ remN, wires := locW ++ remW, exts := G.exts }
      let Gn : GoIGraph := { nodes := locN' ++ remN, wires := locW' ++ remW, exts := G.exts }
      (graphEquivBool G Gp &&
       ambCoreBool Gp Gn locN locN' remN locW locW' remW [idEra, idOther] bad' &&
       isAmbEp ([idEra, idOther] ++ bad') ext0 && isAmbEp ([idEra, idOther] ++ bad') ext1 &&
       (idE0 != idE1)) = true) :
    S8S10Trace G (eraBinNextGraph G idEra idOther idE0 idE1 cE0 cE1 ext0 ext1 w0 w1) := by
  dsimp only [eraBinNextGraph] at hCheck ⊢
  simp only [Bool.and_eq_true, bne_iff_ne] at hCheck
  rcases hCheck with ⟨⟨⟨⟨hEq, hAmb⟩, hExt0⟩, hExt1⟩, hNeE⟩
  let core := ambCore_of_bool hAmb
  have hAmb0 : core.isAmb ext0 = true := by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hExt0
  have hAmb1 : core.isAmb ext1 = true := by simpa [core, AmbCore.isAmb, ambCore_of_bool] using hExt1
  let E : EraSpec _ _ := {
    core := core, idEra := idEra, cEra := cEra, hEraKind := hEra,
    idOther := idOther, cOther := cOther, wCut := wCut,
    hEraIn := List.Mem.head _, hOtherIn := List.Mem.tail _ (List.Mem.head _),
    hCutIn := Or.inl (List.Mem.head _),
    hLocW_G := fun e hm => by
      simp only [core, ambCore_of_bool, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hAmb0, Or.inl rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hAmb1, Or.inr rfl⟩))
    hLocW_G' := fun e hm => by
      simp only [core, ambCore_of_bool, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact Or.inl ⟨hAmb0, idE0, cE0, rfl, List.Mem.head _, hE0⟩
      · exact Or.inl ⟨hAmb1, idE1, cE1, rfl, List.Mem.tail _ (List.Mem.head _), hE1⟩
  }
  let epFn : Nat → Port := fun nid => if nid = idE0 then .aux0 else .aux1
  exact .step ⟨.equiv (graphEquiv_of_bool hEq)⟩
    (.step ⟨.era E epFn
      (fun nid c hm => by
        simp only [E, core, ambCore_of_bool, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h <;> (injection h with _ h2; subst h2)
        · exact hE0
        · exact hE1)
      (fun e hm => by
        simp only [E, core, ambCore_of_bool, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact Or.inl ⟨idE0, rfl, hAmb0, by simp only [epFn, if_pos rfl]; exact HasWire.of_mem (List.Mem.tail _ (List.Mem.head _))⟩
        · exact Or.inl ⟨idE1, rfl, hAmb1, by simp only [epFn, if_neg hNeE.symm]; exact HasWire.of_mem (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩)⟩
      (.refl _))

/-! ### 6.3 Concrete Closed de Bruijn Benchmark Terms -/

def dbI : DBTerm := .lam (.var 0)
def dbK : DBTerm := .lam (.lam (.var 1))
def dbOmega : DBTerm := .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))
def dbC2 : DBTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def dbC3 : DBTerm := .lam (.lam (.app (.var 1) (.app (.var 1) (.app (.var 1) (.var 0)))))

def dbC2C2 : DBTerm := .app dbC2 dbC2
def dbC3C2 : DBTerm := .app dbC3 dbC2
def dbKIOmega : DBTerm := .app (.app dbK dbI) (.lam dbOmega)
def dbSelfNested : DBTerm := .app (.lam (.app (.lam (.var 0)) (.var 0))) (.app dbI dbI)
def dbCommDiamond : DBTerm :=
  .app (.lam (.app (.var 0) (.var 0)))
       (.app dbI (.lam (.lam (.app (.var 0) (.var 0)))))

theorem dbC2C2_closed : ClosedDBTerm dbC2C2 := by simp [ClosedDBTerm, ClosedUnder, dbC2C2, dbC2]
theorem dbC3C2_closed : ClosedDBTerm dbC3C2 := by simp [ClosedDBTerm, ClosedUnder, dbC3C2, dbC3, dbC2]
theorem dbKIOmega_closed : ClosedDBTerm dbKIOmega := by simp [ClosedDBTerm, ClosedUnder, dbKIOmega, dbK, dbI, dbOmega]
theorem dbSelfNested_closed : ClosedDBTerm dbSelfNested := by simp [ClosedDBTerm, ClosedUnder, dbSelfNested, dbI]
theorem dbCommDiamond_closed : ClosedDBTerm dbCommDiamond := by simp [ClosedDBTerm, ClosedUnder, dbCommDiamond, dbI]

/-! ### 6.4 Witness 1: Non-EAL Church-2 Self-Application `C2 C2` (`beta` → `dupLam` → `dupAnn`) -/

def gC2C2_0 : GoIGraph := compileStaticGoI dbC2C2
def gC2C2_1 : GoIGraph :=
  betaNextGraph gC2C2_0 1 0 .del0 .id (.node 5 .prin) (.node 2 .prin) (.node 6 .prin) (.ext 0) .id .id .id .id
def wC2_56 : FWeight := .cat .id (.cat (.cat .del0 .id) .id)
def gC2C2_2 : GoIGraph :=
  dupLamNextGraph gC2C2_1 6 5 11 12 13 14 .del0 (.rev wC2_56) .id
    (.node 10 .prin) (.node 7 .prin) (.node 3 .prin) (.node 4 .prin)
    .id .id (.cat (.xShift 0 true) .id) (.cat (.xShift 0 true) .id)
def pC2_11 : FWeight := .cat .id (.rev (.cat .del0 (.rev wC2_56)))
def gC2C2_3 : GoIGraph :=
  dupAnnNextGraph gC2C2_2 11 10 .id
    (.node 13 .aux0) (.node 14 .aux0) (.node 8 .prin) (.node 9 .prin)
    .id .id (.cat (.xShift 0 true) .id) (.cat (.xShift 0 true) .id)

theorem witness_C2C2_trace : S8S10Trace (compileStaticGoI dbC2C2) gC2C2_3 :=
  (mkBetaTrace gC2C2_0 1 0 .del0 .id (.node 5 .prin) (.node 2 .prin) (.node 6 .prin) (.ext 0) .id .id .id .id rfl).trans
  ((mkDupLamTrace gC2C2_1 6 5 11 12 13 14 .del0 (.rev wC2_56) .id
      (.node 10 .prin) (.node 7 .prin) (.node 3 .prin) (.node 4 .prin)
      .id .id (.cat (.xShift 0 true) .id) (.cat (.xShift 0 true) .id) rfl).trans
   (mkDupAnnTrace gC2C2_2 11 10 pC2_11 .id .id rfl
      (.node 13 .aux0) (.node 14 .aux0) (.node 8 .prin) (.node 9 .prin)
      .id .id (.cat (.xShift 0 true) .id) (.cat (.xShift 0 true) .id) rfl))

theorem witness_C2C2_Ex_invariance :
    (∀ e1 e2 W, InEx gC2C2_3 e1 e2 W ↔ InEx (compileStaticGoI dbC2C2) e1 e2 W) ∧
    (∀ e1 e2 s1 s2, ExSem gC2C2_3 e1 e2 s1 s2 ↔ ExSem (compileStaticGoI dbC2C2) e1 e2 s1 s2) ∧
    (∀ e ∈ gC2C2_3.wires, ∃ (a b : OrientedEnd) (γ : GoIPath (compileStaticGoI dbC2C2) a b), FEq (pathBKWeight γ) e.w) := by
  have ⟨_, _, hIn, hSem⟩ := trace_preserves_Ex_exact witness_C2C2_trace
  have ⟨hW, _, _⟩ := dynamic_edge_weight_is_static_path_weight dbC2C2 dbC2C2_closed witness_C2C2_trace
  exact ⟨hIn, hSem, fun e hm => by rcases hW e hm with ⟨a, b, γ, hγ, _⟩; exact ⟨a, b, γ, hγ⟩⟩

/-! ### 6.5 Witness 2: Non-EAL Church-3 Application `C3 C2` (3-Way Nested Fan Tree!) -/

def gC3C2_0 : GoIGraph := compileStaticGoI dbC3C2
def gC3C2_1 : GoIGraph :=
  betaNextGraph gC3C2_0 1 0 .del0 .id (.node 6 .prin) (.node 2 .prin) (.node 8 .prin) (.ext 0) .id .id .id .id
def gC3C2_2 : GoIGraph :=
  dupLamNextGraph gC3C2_1 8 6 13 14 15 16 .del0 (.rev wC2_56) .id
    (.node 12 .prin) (.node 9 .prin) (.node 3 .prin) (.node 7 .prin)
    .id .id (.cat (.xShift 0 true) .id) .id

theorem witness_C3C2_trace : S8S10Trace (compileStaticGoI dbC3C2) gC3C2_2 :=
  (mkBetaTrace gC3C2_0 1 0 .del0 .id (.node 6 .prin) (.node 2 .prin) (.node 8 .prin) (.ext 0) .id .id .id .id rfl).trans
  (mkDupLamTrace gC3C2_1 8 6 13 14 15 16 .del0 (.rev wC2_56) .id
    (.node 12 .prin) (.node 9 .prin) (.node 3 .prin) (.node 7 .prin)
    .id .id (.cat (.xShift 0 true) .id) .id rfl)

theorem witness_C3C2_Ex_invariance :
    (∀ e1 e2 W, InEx gC3C2_2 e1 e2 W ↔ InEx (compileStaticGoI dbC3C2) e1 e2 W) ∧
    (∀ e1 e2 s1 s2, ExSem gC3C2_2 e1 e2 s1 s2 ↔ ExSem (compileStaticGoI dbC3C2) e1 e2 s1 s2) ∧
    (∀ e ∈ gC3C2_2.wires, ∃ (a b : OrientedEnd) (γ : GoIPath (compileStaticGoI dbC3C2) a b), FEq (pathBKWeight γ) e.w) := by
  have ⟨_, _, hIn, hSem⟩ := trace_preserves_Ex_exact witness_C3C2_trace
  have ⟨hW, _, _⟩ := dynamic_edge_weight_is_static_path_weight dbC3C2 dbC3C2_closed witness_C3C2_trace
  exact ⟨hIn, hSem, fun e hm => by rcases hW e hm with ⟨a, b, γ, hγ, _⟩; exact ⟨a, b, γ, hγ⟩⟩

/-! ### 6.6 Witness 3: Diverging Erasing `K I (λ_. Ω)` (`beta` → `beta` → `era`, Exact `Ex ∋ I`!) -/

def gKIO_0 : GoIGraph := compileStaticGoI dbKIOmega
def wX0 : FWeight := .cat (.xShift 0 true) .id
def gKIO_1 : GoIGraph :=
  betaNextGraph gKIO_0 2 1 .del0 .id (.node 3 .aux1) (.node 3 .prin) (.node 5 .prin) (.node 0 .prin) (.rev wX0) .id .id .id
def wKIO_53 : FWeight := .cat (.rev wX0) (.cat (.cat .del0 .id) .id)
def wKIO_30 : FWeight := .cat .id (.cat (.cat .del0 .id) .id)
def gKIO_2 : GoIGraph :=
  betaNextGraph gKIO_1 3 0 .del0 wKIO_30 (.node 4 .prin) (.node 5 .prin) (.node 6 .prin) (.ext 0) .id (.rev wKIO_53) .id .id
def wKIO_46 : FWeight := .cat .id (.cat (.cat .del0 wKIO_30) .id)
def gKIO_3 : GoIGraph :=
  eraBinNextGraph gKIO_2 4 6 15 16 .eraPos .eraNeg (.node 14 .prin) (.node 7 .aux1) .id .id

theorem witness_KIOmega_trace : S8S10Trace (compileStaticGoI dbKIOmega) gKIO_3 :=
  (mkBetaTrace gKIO_0 2 1 .del0 .id (.node 3 .aux1) (.node 3 .prin) (.node 5 .prin) (.node 0 .prin) (.rev wX0) .id .id .id rfl).trans
  ((mkBetaTrace gKIO_1 3 0 .del0 wKIO_30 (.node 4 .prin) (.node 5 .prin) (.node 6 .prin) (.ext 0) .id (.rev wKIO_53) .id .id rfl).trans
   (mkEraBinTrace gKIO_2 4 6 15 16 .eraNeg (.lam .del0) .eraPos .eraNeg wKIO_46 (.node 14 .prin) (.node 7 .aux1) .id .id
      (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) rfl))

/-- In `gKIO_3`, the surviving `I` cell (`node 5`) connects to `.ext 0` with rope `FEq`-equal to `.id`! -/
def wKIO_I_root : FWeight := .cat (.rev wKIO_53) (.cat (.cat .del0 wKIO_30) .id)

theorem wKIO_I_root_feq_id : FEq wKIO_I_root .id := by
  intro x
  simp only [wKIO_I_root, wKIO_53, wKIO_30, wX0, evalF, evalFDir,
    Bool.not_false, Bool.not_true, evalStepBwd_evalStepFwd]

theorem witness_KIOmega_Ex_invariance :
    (∀ e1 e2 W, InEx gKIO_3 e1 e2 W ↔ InEx (compileStaticGoI dbKIOmega) e1 e2 W) ∧
    InEx (compileStaticGoI dbKIOmega) 0 0 (.cat (.mu false false) (.mu true true)) := by
  have ⟨_, _, hIn, _⟩ := trace_preserves_Ex_exact witness_KIOmega_trace
  refine ⟨hIn, (hIn 0 0 _).mp ?_⟩
  have hn5 : HasNode gKIO_3 5 (.lam .del0) := by
    show (5, .lam .del0) ∈ gKIO_3.nodes; decide
  have hwIn : HasWire gKIO_3 (.ext 0) (.node 5 .prin) (.rev wKIO_I_root) :=
    HasWire.of_mem_rev (by show ⟨.node 5 .prin, .ext 0, wKIO_I_root⟩ ∈ gKIO_3.wires; decide)
  have hwLoop : HasWire gKIO_3 (.node 5 .aux0) (.node 5 .aux1) .id :=
    HasWire.of_mem (by show ⟨.node 5 .aux0, .node 5 .aux1, .id⟩ ∈ gKIO_3.wires; decide)
  have hwOut : HasWire gKIO_3 (.node 5 .prin) (.ext 0) wKIO_I_root :=
    HasWire.of_mem (by show ⟨.node 5 .prin, .ext 0, wKIO_I_root⟩ ∈ gKIO_3.wires; decide)
  let pI : GoIPath gKIO_3 ⟨.ext 0, .intoWire⟩ ⟨.ext 0, .intoNode⟩ :=
    .cons (.wire hwIn)
      (.cons (.cell hn5 (rfl : cellStepWeight (.lam .del0) .prin .aux0 = some _))
        (.cons (.wire hwLoop)
          (.cons (.cell hn5 (rfl : cellStepWeight (.lam .del0) .aux1 .prin = some _))
            (.cons (.wire hwOut) (.nil _)))))
  have hWp : BKEq (pathWeight pI) (.cat (.mu false false) (.mu true true)) := by
    have hIdR : BKEq (.bk (.rev wKIO_I_root)) .id :=
      bkEq_trans (bkEq_bk_congr (feq_trans (feq_rev_congr wKIO_I_root_feq_id) feq_rev_id)) bkEq_bk_id
    have hIdF : BKEq (.bk wKIO_I_root) .id := bkEq_trans (bkEq_bk_congr wKIO_I_root_feq_id) bkEq_bk_id
    have hDel : BKEq (.cat (.bk (.rev .del0)) (.bk .del0)) .id :=
      bkEq_trans (bkEq_bk_cat _ _) (bkEq_trans (bkEq_bk_congr (feq_cat_rev_right .del0)) bkEq_bk_id)
    dsimp only [pI, pathWeight, stepWeight]
    have h5 : BKEq (.cat (.bk wKIO_I_root) .id) .id := bkEq_trans (bkEq_id_right _) hIdF
    have h4 : BKEq (.cat (.cat (.bk .del0) (.mu true true)) (.cat (.bk wKIO_I_root) .id))
                   (.cat (.bk .del0) (.mu true true)) :=
      bkEq_trans (bkEq_cat_congr (bkEq_refl _) h5) (bkEq_id_right _)
    have h3 : BKEq (.cat (.bk .id) (.cat (.cat (.bk .del0) (.mu true true)) (.cat (.bk wKIO_I_root) .id)))
                   (.cat (.bk .del0) (.mu true true)) :=
      bkEq_trans (bkEq_cat_congr bkEq_bk_id h4) (bkEq_id_left _)
    have h2 : BKEq (.cat (.cat (.mu false false) (.bk (.rev .del0)))
                         (.cat (.bk .id) (.cat (.cat (.bk .del0) (.mu true true)) (.cat (.bk wKIO_I_root) .id))))
                   (.cat (.mu false false) (.mu true true)) := by
      have s1 := bkEq_cat_congr (bkEq_refl (.cat (.mu false false) (.bk (.rev .del0)))) h3
      have s2 := bkEq_cat_assoc (.mu false false) (.bk (.rev .del0)) (.cat (.bk .del0) (.mu true true))
      have s3 := bkEq_cat_congr (bkEq_refl (.mu false false)) (bkEq_symm (bkEq_cat_assoc (.bk (.rev .del0)) (.bk .del0) (.mu true true)))
      have s4 := bkEq_cat_congr (bkEq_refl (.mu false false)) (bkEq_trans (bkEq_cat_congr hDel (bkEq_refl (.mu true true))) (bkEq_id_left (.mu true true)))
      exact bkEq_trans s1 (bkEq_trans s2 (bkEq_trans s3 s4))
    exact bkEq_trans (bkEq_cat_congr hIdR h2) (bkEq_id_left _)
  have hNN : IsNonNull (pathWeight pI) := by
    apply (nonNull_congr (bkEq_symm hWp)).mp
    refine ⟨⟨[false], fun _ => []⟩, ⟨[true], fun _ => []⟩, ⟨[], fun _ => []⟩, ⟨rfl, fun _ => rfl⟩, ⟨rfl, fun _ => rfl⟩⟩
  exact ⟨List.Mem.head _, List.Mem.head _, ⟨pI, hNN⟩, hWp⟩

/-! ### 6.7 Witness 4: Self-Nested β `(λx. (λy. y) x) (I I)` Under TWO Distinct Schedules -/

def gSN_0 : GoIGraph := compileStaticGoI dbSelfNested
def gSN_A1 : GoIGraph :=
  betaNextGraph gSN_0 1 0 .del0 .id (.node 2 .aux0) (.node 2 .aux1) (.node 4 .aux1) (.ext 0) .id .id .id .id
def wSN_d : FWeight := .cat .id (.cat (.cat .del0 .id) .id)
def gSN_A2 : GoIGraph :=
  betaLoopNextGraph gSN_A1 3 2 .del0 .id .id (.node 4 .aux1) (.ext 0) wSN_d wSN_d

def gSN_B1 : GoIGraph :=
  betaLoopNextGraph gSN_0 5 4 .del0 .id .id (.node 6 .prin) (.node 0 .aux0) .id .id
def wSN_I : FWeight := .cat (.rev .id) (.cat (.rev (.cat .del0 .id)) (.cat .id (.cat (.cat .del0 .id) .id)))
def gSN_B2 : GoIGraph :=
  betaNextGraph gSN_B1 1 0 .del0 .id (.node 2 .aux0) (.node 2 .aux1) (.node 6 .prin) (.ext 0) .id .id (.rev wSN_I) .id
def wSN_B20 : FWeight := .cat .id (.cat (.cat .del0 .id) (.rev wSN_I))
def gSN_B3 : GoIGraph :=
  betaLoopNextGraph gSN_B2 3 2 .del0 .id .id (.node 6 .prin) (.ext 0) wSN_B20 wSN_d

theorem witness_selfNested_sched1 : S8S10Trace (compileStaticGoI dbSelfNested) gSN_A2 :=
  (mkBetaTrace gSN_0 1 0 .del0 .id (.node 2 .aux0) (.node 2 .aux1) (.node 4 .aux1) (.ext 0) .id .id .id .id rfl).trans
  (mkBetaLoopTrace gSN_A1 3 2 .del0 .id .id (.node 4 .aux1) (.ext 0) wSN_d wSN_d rfl)

theorem witness_selfNested_sched2 : S8S10Trace (compileStaticGoI dbSelfNested) gSN_B3 :=
  (mkBetaLoopTrace gSN_0 5 4 .del0 .id .id (.node 6 .prin) (.node 0 .aux0) .id .id rfl).trans
  ((mkBetaTrace gSN_B1 1 0 .del0 .id (.node 2 .aux0) (.node 2 .aux1) (.node 6 .prin) (.ext 0) .id .id (.rev wSN_I) .id rfl).trans
   (mkBetaLoopTrace gSN_B2 3 2 .del0 .id .id (.node 6 .prin) (.ext 0) wSN_B20 wSN_d rfl))

theorem witness_selfNested_two_schedules_identical_Ex :
    gSN_A2.nodes.length ≠ gSN_B3.nodes.length ∧
    (∀ e1 e2, Nonempty (PathBijection gSN_A2 gSN_B3 e1 e2)) ∧
    (∀ e1 e2 W, InEx gSN_A2 e1 e2 W ↔ InEx gSN_B3 e1 e2 W) ∧
    (∀ e1 e2 s1 s2, ExSem gSN_A2 e1 e2 s1 s2 ↔ ExSem gSN_B3 e1 e2 s1 s2) := by
  have ⟨_, hBij, hIn, hSem, _⟩ :=
    all_schedules_identical_collision_verdicts dbSelfNested witness_selfNested_sched1 witness_selfNested_sched2
  exact ⟨by decide, hBij, hIn, hSem⟩

/-! ### 6.8 Witness 5: Two-Schedule `dupComm` Fan-Collision Diamond `(λf. f f) (I (λz. λg. g g))` -/

def gCD_0 : GoIGraph := compileStaticGoI dbCommDiamond
def gCD_A1 : GoIGraph :=
  betaLoopNextGraph gCD_0 5 4 .del0 .id .id (.node 6 .prin) (.node 0 .aux0) .id .id
def wCD_I : FWeight := .cat (.rev .id) (.cat (.rev (.cat .del0 .id)) (.cat .id (.cat (.cat .del0 .id) .id)))
def gCD_A2 : GoIGraph :=
  betaNextGraph gCD_A1 1 0 .del0 .id (.node 3 .prin) (.node 2 .aux1) (.node 6 .prin) (.ext 0) .id .id (.rev wCD_I) .id
def wCD_A36 : FWeight := .cat .id (.cat (.cat .del0 .id) (.rev wCD_I))
def gCD_A3 : GoIGraph :=
  dupLamNextGraph gCD_A2 6 3 11 12 13 14 .del0 (.rev wCD_A36) .id
    (.node 10 .prin) (.node 7 .prin) (.node 2 .prin) (.node 2 .aux0) .id .id .id .id
def pCD_A1 : FWeight := .cat .id (.rev (.cat .del0 (.rev wCD_A36)))
def gCD_A4 : GoIGraph :=
  dupLamNextGraph gCD_A3 7 12 15 16 17 18 .del0 .id pCD_A1
    (.node 9 .prin) (.node 8 .aux1) (.node 13 .aux1) (.node 14 .aux1) .id .id .id .id
def pCD_A2 : FWeight := .cat pCD_A1 (.rev (.cat .del0 .id))
def gCD_A5 : GoIGraph :=
  dupCommNextGraph gCD_A4 15 9 19 20 21 22 pCD_A2 .id .id
    (.node 17 .aux0) (.node 18 .aux0) (.node 8 .prin) (.node 8 .aux0) .id .id .id .id

def gCD_B1 : GoIGraph :=
  betaNextGraph gCD_0 1 0 .del0 .id (.node 3 .prin) (.node 2 .aux1) (.node 4 .aux1) (.ext 0) .id .id .id .id
def wCD_B34 : FWeight := .cat .id (.cat (.cat .del0 .id) .id)
def gCD_B2 : GoIGraph :=
  betaLoopNextGraph gCD_B1 5 4 .del0 .id .id (.node 6 .prin) (.node 3 .prin) .id (.rev wCD_B34)
def wCD_B63 : FWeight := .cat (.rev .id) (.cat (.rev (.cat .del0 .id)) (.cat .id (.cat (.cat .del0 .id) (.rev wCD_B34))))
def gCD_B3 : GoIGraph :=
  dupLamNextGraph gCD_B2 6 3 11 12 13 14 .del0 wCD_B63 .id
    (.node 10 .prin) (.node 7 .prin) (.node 2 .prin) (.node 2 .aux0) .id .id .id .id
def pCD_B1 : FWeight := .cat .id (.rev (.cat .del0 wCD_B63))
def gCD_B4 : GoIGraph :=
  dupLamNextGraph gCD_B3 7 12 15 16 17 18 .del0 .id pCD_B1
    (.node 9 .prin) (.node 8 .aux1) (.node 13 .aux1) (.node 14 .aux1) .id .id .id .id
def pCD_B2 : FWeight := .cat pCD_B1 (.rev (.cat .del0 .id))

theorem witness_commDiamond_sched1_to_coll : S8S10Trace (compileStaticGoI dbCommDiamond) gCD_A4 :=
  (mkBetaLoopTrace gCD_0 5 4 .del0 .id .id (.node 6 .prin) (.node 0 .aux0) .id .id rfl).trans
  ((mkBetaTrace gCD_A1 1 0 .del0 .id (.node 3 .prin) (.node 2 .aux1) (.node 6 .prin) (.ext 0) .id .id (.rev wCD_I) .id rfl).trans
  ((mkDupLamTrace gCD_A2 6 3 11 12 13 14 .del0 (.rev wCD_A36) .id
      (.node 10 .prin) (.node 7 .prin) (.node 2 .prin) (.node 2 .aux0) .id .id .id .id rfl).trans
   (mkDupLamTrace gCD_A3 7 12 15 16 17 18 .del0 .id pCD_A1
      (.node 9 .prin) (.node 8 .aux1) (.node 13 .aux1) (.node 14 .aux1) .id .id .id .id rfl)))

theorem witness_commDiamond_sched1_dupComm : S8S10Trace (compileStaticGoI dbCommDiamond) gCD_A5 :=
  witness_commDiamond_sched1_to_coll.trans
  (mkDupCommTrace gCD_A4 15 9 19 20 21 22 pCD_A2 .id .id rfl
    (.node 17 .aux0) (.node 18 .aux0) (.node 8 .prin) (.node 8 .aux0) .id .id .id .id rfl)

theorem witness_commDiamond_sched2_to_coll : S8S10Trace (compileStaticGoI dbCommDiamond) gCD_B4 :=
  (mkBetaTrace gCD_0 1 0 .del0 .id (.node 3 .prin) (.node 2 .aux1) (.node 4 .aux1) (.ext 0) .id .id .id .id rfl).trans
  ((mkBetaLoopTrace gCD_B1 5 4 .del0 .id .id (.node 6 .prin) (.node 3 .prin) .id (.rev wCD_B34) rfl).trans
  ((mkDupLamTrace gCD_B2 6 3 11 12 13 14 .del0 wCD_B63 .id
      (.node 10 .prin) (.node 7 .prin) (.node 2 .prin) (.node 2 .aux0) .id .id .id .id rfl).trans
   (mkDupLamTrace gCD_B3 7 12 15 16 17 18 .del0 .id pCD_B1
      (.node 9 .prin) (.node 8 .aux1) (.node 13 .aux1) (.node 14 .aux1) .id .id .id .id rfl)))

theorem witness_commDiamond_two_schedules_dupComm :
    pCD_A2 ≠ pCD_B2 ∧
    FEq pCD_A2 pCD_B2 ∧
    fanPairingVerdict pCD_A2 .id .id = false ∧
    fanPairingVerdict pCD_B2 .id .id = false ∧
    evalF pCD_A2 origin = ⟨1, [], rfl⟩ ∧
    (∀ e1 e2 W, InEx gCD_A4 e1 e2 W ↔ InEx gCD_B4 e1 e2 W) ∧
    (∀ e1 e2 W, InEx gCD_A5 e1 e2 W ↔ InEx (compileStaticGoI dbCommDiamond) e1 e2 W) := by
  have hFEq : FEq pCD_A2 pCD_B2 := by
    intro x
    simp only [pCD_A2, pCD_B2, pCD_A1, pCD_B1, wCD_A36, wCD_B63, wCD_I, wCD_B34,
      evalF, evalFDir, Bool.not_false, Bool.not_true, evalStepFwd_evalStepBwd]
  have ⟨_, _, hInAB, _, _⟩ :=
    all_schedules_identical_collision_verdicts dbCommDiamond
      witness_commDiamond_sched1_to_coll witness_commDiamond_sched2_to_coll
  have ⟨_, _, hIn5, _⟩ := trace_preserves_Ex_exact witness_commDiamond_sched1_dupComm
  exact ⟨by decide, hFEq, rfl, rfl, rfl, hInAB, hIn5⟩

/-! ============================================================================
    PART 7 — Master Synthesis Theorem (`static_goi_execution_invariance_master`)
    ============================================================================ -/

/-- **MASTER SYNTHESIS THEOREM (`static_goi_execution_invariance_master`)**:
    Unifies Girard's Static GoI Execution Formula, exact local-surgery trace invariance,
    schedule-independent edge-weight factorization, static fan-collision verdict determinism,
    universal static-to-dynamic bound transfer, and all 5 concrete non-EAL / erasing /
    multi-schedule witnesses in one single kernel-verified theorem! -/
theorem static_goi_execution_invariance_master :
    -- 1. Faithful Thompson-F embedding into Girard's polarized dynamic algebra
    (∀ w1 w2 : FWeight, BKEq (.bk w1) (.bk w2) ↔ FEq w1 w2) ∧
    -- 2. Every closed de Bruijn λ-term compiles to a well-formed static GoI net
    (∀ M : DBTerm, ClosedDBTerm M → WellFormed (compileStaticGoI M)) ∧
    -- 3. Every local S8S10 step is an exact weight-preserving bijection on Ex(G)
    (∀ G G' : GoIGraph, S8S10Step G G' →
      G'.exts = G.exts ∧
      (∀ e1 e2, Nonempty (PathBijection G G' e1 e2)) ∧
      (∀ e1 e2 W, InEx G' e1 e2 W ↔ InEx G e1 e2 W) ∧
      (∀ e1 e2 s1 s2, ExSem G' e1 e2 s1 s2 ↔ ExSem G e1 e2 s1 s2)) ∧
    -- 4. Schedule-free edge-weight & fan-trajectory factorization into static GoI paths
    (∀ M : DBTerm, ClosedDBTerm M → ∀ G : GoIGraph, S8S10Trace (compileStaticGoI M) G →
      (∀ e ∈ G.wires, ∃ (a b : OrientedEnd) (γ : GoIPath (compileStaticGoI M) a b),
        FEq (pathBKWeight γ) e.w ∧ BKEq (.bk (pathBKWeight γ)) (.bk e.w)) ∧
      (∀ nid p, (HasNode G nid (.dupPos p) ∨ HasNode G nid (.dupNeg p)) →
        ∃ (a b : OrientedEnd) (γ : GoIPath (compileStaticGoI M) a b),
        FEq (pathBKWeight γ) p ∧ BKEq (.bk (pathBKWeight γ)) (.bk p))) ∧
    -- 5. Schedule-free fan-collision verdict invariance & universal bound transfer
    (∀ M : DBTerm, ClosedDBTerm M →
      ∀ (P : FWeight → Prop), (∀ {w1 w2}, FEq w1 w2 → P w1 → P w2) →
      (∀ (a b : OrientedEnd) (γ : GoIPath (compileStaticGoI M) a b), P (pathBKWeight γ)) →
      ∀ G : GoIGraph, S8S10Trace (compileStaticGoI M) G →
        (∀ e ∈ G.wires, P e.w) ∧
        (∀ nid p, (HasNode G nid (.dupPos p) ∨ HasNode G nid (.dupNeg p)) → P p)) ∧
    -- 6. Concrete verified witnesses (`C2 C2`, `C3 C2`, `K I (λ_. Ω)`, self-nested β, 2-schedule `dupComm`)
    ((∀ e1 e2 W, InEx gC2C2_3 e1 e2 W ↔ InEx (compileStaticGoI dbC2C2) e1 e2 W) ∧
     (∀ e1 e2 W, InEx gC3C2_2 e1 e2 W ↔ InEx (compileStaticGoI dbC3C2) e1 e2 W) ∧
     InEx (compileStaticGoI dbKIOmega) 0 0 (.cat (.mu false false) (.mu true true)) ∧
     (gSN_A2.nodes.length ≠ gSN_B3.nodes.length ∧
      ∀ e1 e2 W, InEx gSN_A2 e1 e2 W ↔ InEx gSN_B3 e1 e2 W) ∧
     (pCD_A2 ≠ pCD_B2 ∧ FEq pCD_A2 pCD_B2 ∧
      fanPairingVerdict pCD_A2 .id .id = false ∧
      fanPairingVerdict pCD_B2 .id .id = false)) := by
  refine ⟨bkEq_bk_iff_feq,
    fun M hCl => (compileStaticGoI_wellFormed M hCl).1,
    fun _ _ hS => step_preserves_Ex_exact hS,
    fun M hCl _ hT =>
      let ⟨hW, _, hF⟩ := dynamic_edge_weight_is_static_path_weight M hCl hT
      ⟨hW, hF⟩,
    fun M hCl P hR hSt _ hT =>
      let ⟨hW, _, hF, _⟩ := static_path_bound_transfers_to_all_schedules M hCl P hR hSt hT
      ⟨hW, hF⟩,
    ⟨witness_C2C2_Ex_invariance.1,
     witness_C3C2_Ex_invariance.1,
     witness_KIOmega_Ex_invariance.2,
     ⟨witness_selfNested_two_schedules_identical_Ex.1, witness_selfNested_two_schedules_identical_Ex.2.2.1⟩,
     ⟨witness_commDiamond_two_schedules_dupComm.1,
      witness_commDiamond_two_schedules_dupComm.2.1,
      witness_commDiamond_two_schedules_dupComm.2.2.1,
      witness_commDiamond_two_schedules_dupComm.2.2.2.1⟩⟩⟩

end S8S10.StaticGoIExecutionInvariance
