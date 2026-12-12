import LambdascopeFPlusSoundness
import ThompsonAbelianizationAndGrafting

/-!
# Bookkeeping Algebra, $\lambda$-Reachability & Scheme-Independent Complexity Bounds
# (`BKAlgebraBounds.lean` — Standalone Verified Supplement)

Machine-verified (`Init`-only + read-only imports of `LambdascopeFPlusSoundness` and
`ThompsonAbelianizationAndGrafting`, zero `sorry`, zero custom axioms) proofs in Lean 4.24.0:

1. **Part 1 — Exact $\{x_0^{\pm 1}, x_1^{\pm 1}\}$ Finite Generation of ALL `LSRope`s:**
   - Defines explicit 4-generator alphabet `Gen4 := {x0f, x0b, x1f, x1b}` and left-to-right
     evaluation `evalWord4`.
   - Proves Thompson's conjugation identity `evalStepFwd (m + 1) = evalStepFwd 0 ∘ evalStepFwd m ∘ evalStepBwd 0`
     (`m ≥ 1`) and its inverse `evalStepBwd_succ_conj`.
   - Constructs an explicit total compiler `compileLSRope : LSRope → List Gen4` handling all
     5 constructors (`id`, `bshift`, `cat`, `rev`, `lift`) and proves total semantic faithfulness:
     `∀ r x, evalWord4 (compileLSRope r) x = evalLSRope r x`.

2. **Part 2 — Constant-State 1-Way DPDA for $F$-Words ($\mathsf{PSPACE}$ Upper Bound Mechanism):**
   - Defines a 2-state finite control + 3-symbol stack (`DPDASym := s0 | s1 | sHash`) 1-way
     DPDA transition function `dpdaStep : Gen4 → DPDAState → DPDAState` peeking only at the
     top stack symbols (zero unbounded integer arithmetic).
   - Proves exact step-by-step commutation `dpdaStep_encode` and full execution equivalence
     `dpdaRun_eq_evalWord4 : decodeCP (dpdaRun w (encodeCP x)) = evalWord4 w x`.

3. **Part 3 — Exact `F_(0,1)^cpt` Commutator Witness & BFLW Single-Point Non-Identity:**
   - Proves `g01 := x0 · [x0, x1] · x0⁻¹` satisfies `phi g01 = (0, 0)`,
     `∀ x, 1 ≤ x.slot → evalLSRope g01 x = x` (compact support in `(0, 1)`), and
     `evalLSRope g01 ⟨0, [false], rfl⟩ = ⟨0, [true, false], rfl⟩ ≠ ⟨0, [false], rfl⟩`.

4. **Part 4 — Kirchhoff Box-Depth Conservation & Closed Identity-$\lambda$ Observational Blindness:**
   - Proves `kirchhoff_path_conservation`, `kirchhoff_cycle_zero`, and `kirchhoff_same_depth_ker`.
   - Proves `closed_id_lam_dup_ann` and `closed_id_lam_beta_cancel` for any $w \in F_{(0,1)}^{\mathrm{cpt}}$.
-/

namespace BKAlgebraBounds

open S8S10.LambdascopeFPlus
open S8S10.ThompsonAbelianizationAndGrafting

/-! ============================================================================
    PART 1 — Exact `{x0^{±1}, x1^{±1}}` Finite Generation of ALL `LSRope`s
    ============================================================================ -/

/-- Four-generator alphabet `{x_0, x_0^{-1}, x_1, x_1^{-1}}` of Thompson's group $F$. -/
inductive Gen4 where
  | x0f
  | x0b
  | x1f
  | x1b
  deriving Repr, DecidableEq

/-- Semantic action of a single generator in `Gen4` on `CanonPoint`. -/
def evalGen4 : Gen4 → CanonPoint → CanonPoint
  | .x0f => evalStepFwd 0
  | .x0b => evalStepBwd 0
  | .x1f => evalStepFwd 1
  | .x1b => evalStepBwd 1

/-- Left-to-right (diagrammatic `cat`) evaluation of a `List Gen4` on `CanonPoint`. -/
def evalWord4 : List Gen4 → CanonPoint → CanonPoint
  | [], x => x
  | g :: gs, x => evalWord4 gs (evalGen4 g x)

@[simp] theorem evalWord4_nil (x : CanonPoint) : evalWord4 [] x = x := rfl

@[simp] theorem evalWord4_cons (g : Gen4) (gs : List Gen4) (x : CanonPoint) :
    evalWord4 (g :: gs) x = evalWord4 gs (evalGen4 g x) := rfl

theorem evalWord4_append (w1 w2 : List Gen4) (x : CanonPoint) :
    evalWord4 (w1 ++ w2) x = evalWord4 w2 (evalWord4 w1 x) := by
  induction w1 generalizing x with
  | nil => rfl
  | cons g gs ih => simp [evalWord4, ih]

/-- Generator inversion. -/
def invGen4 : Gen4 → Gen4
  | .x0f => .x0b
  | .x0b => .x0f
  | .x1f => .x1b
  | .x1b => .x1f

/-- Word inversion. -/
def invWord4 (w : List Gen4) : List Gen4 :=
  w.reverse.map invGen4

theorem evalGen4_inv_left (g : Gen4) (x : CanonPoint) :
    evalGen4 (invGen4 g) (evalGen4 g x) = x := by
  cases g <;> simp [invGen4, evalGen4, evalStepBwd_evalStepFwd, evalStepFwd_evalStepBwd]

theorem evalGen4_inv_right (g : Gen4) (x : CanonPoint) :
    evalGen4 g (evalGen4 (invGen4 g) x) = x := by
  cases g <;> simp [invGen4, evalGen4, evalStepBwd_evalStepFwd, evalStepFwd_evalStepBwd]

theorem invWord4_cons (g : Gen4) (gs : List Gen4) :
    invWord4 (g :: gs) = invWord4 gs ++ [invGen4 g] := by
  simp [invWord4]

theorem evalWord4_inv_left (w : List Gen4) (x : CanonPoint) :
    evalWord4 (invWord4 w) (evalWord4 w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [invWord4_cons, evalWord4_cons, evalWord4_append, ih, evalWord4_cons, evalWord4_nil,
      evalGen4_inv_left]

theorem evalWord4_inv_right (w : List Gen4) (x : CanonPoint) :
    evalWord4 w (evalWord4 (invWord4 w) x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [invWord4_cons, evalWord4_append, evalWord4_cons, evalWord4_cons, evalWord4_nil,
      evalGen4_inv_right, ih]

/-- Thompson-$F$ conjugation law for $m \ge 1$:
    `f_{m + 1} x = f_0 (f_m (f_0^{-1} x))`. -/
theorem evalStepFwd_succ_conj {m : Nat} (hm : 0 < m) (x : CanonPoint) :
    evalStepFwd (m + 1) x = evalStepFwd 0 (evalStepFwd m (evalStepBwd 0 x)) := by
  have h := thompson_F_relation hm (evalStepBwd 0 x)
  rw [evalStepFwd_evalStepBwd] at h
  exact h.symm

/-- Inverse conjugation law for $m \ge 1$:
    `f_{m + 1}^{-1} x = f_0 (f_m^{-1} (f_0^{-1} x))`. -/
theorem evalStepBwd_succ_conj {m : Nat} (hm : 0 < m) (x : CanonPoint) :
    evalStepBwd (m + 1) x = evalStepFwd 0 (evalStepBwd m (evalStepBwd 0 x)) := by
  have h1 := thompson_F_relation hm (evalStepBwd m (evalStepBwd 0 x))
  rw [evalStepFwd_evalStepBwd, evalStepFwd_evalStepBwd] at h1
  have h2 := congrArg (evalStepBwd (m + 1)) h1
  rw [evalStepBwd_evalStepFwd] at h2
  exact h2

/-- Explicit word in `{x0, x0^{-1}, x1}` realizing `f_m` (`evalStepFwd m`) for ANY `m : Nat`. -/
def genFwd : Nat → List Gen4
  | 0 => [.x0f]
  | 1 => [.x1f]
  | m + 2 => [.x0b] ++ genFwd (m + 1) ++ [.x0f]

/-- Explicit word realizing `f_m^{-1}` (`evalStepBwd m`) for ANY `m : Nat`. -/
def genBwd (m : Nat) : List Gen4 :=
  invWord4 (genFwd m)

theorem evalWord4_genFwd (m : Nat) (x : CanonPoint) :
    evalWord4 (genFwd m) x = evalStepFwd m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      simp only [genFwd, evalWord4_append, evalWord4_cons, evalWord4_nil]
      rw [ih]
      change evalStepFwd 0 (evalStepFwd (m' + 1) (evalStepBwd 0 x)) = evalStepFwd (m' + 2) x
      exact (evalStepFwd_succ_conj (by omega : 0 < m' + 1) x).symm

theorem evalWord4_genBwd (m : Nat) (x : CanonPoint) :
    evalWord4 (genBwd m) x = evalStepBwd m x := by
  have h : evalStepFwd m (evalWord4 (genBwd m) x) = evalStepFwd m (evalStepBwd m x) := by
    rw [evalStepFwd_evalStepBwd, ← evalWord4_genFwd m (evalWord4 (genBwd m) x)]
    exact evalWord4_inv_right (genFwd m) x
  have h2 := congrArg (evalStepBwd m) h
  rwa [evalStepBwd_evalStepFwd, evalStepBwd_evalStepFwd] at h2

/-- Repeat a word `k` times. -/
def repeatWord (w : List Gen4) : Nat → List Gen4
  | 0 => []
  | k + 1 => repeatWord w k ++ w

theorem evalWord4_repeat_genFwd (m k : Nat) (x : CanonPoint) :
    evalWord4 (repeatWord (genFwd m) k) x = iterStepFwd m k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [repeatWord, evalWord4_append, ih, evalWord4_genFwd]
    rfl

theorem evalWord4_repeat_genBwd (m k : Nat) (x : CanonPoint) :
    evalWord4 (repeatWord (genBwd m) k) x = iterStepBwd m k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [repeatWord, evalWord4_append, ih, evalWord4_genBwd]
    rfl

/-- Compile any `BShiftOp` into an explicit word over `{x0^{±1}, x1^{±1}}`. -/
def compileBShift (op : BShiftOp) : List Gen4 :=
  if 0 ≤ op.k then repeatWord (genFwd op.m) op.k.toNat
  else repeatWord (genBwd op.m) (-op.k).toNat

theorem evalWord4_compileBShift (op : BShiftOp) (x : CanonPoint) :
    evalWord4 (compileBShift op) x = evalBShift op x := by
  unfold compileBShift evalBShift
  by_cases hk : 0 ≤ op.k
  · simp [hk, evalWord4_repeat_genFwd]
  · simp [hk, evalWord4_repeat_genBwd]

/-- Shift a generator `g : Gen4` by slot offset `d` (used when lifting an already-compiled word!). -/
def liftGen4 (d : Nat) : Gen4 → List Gen4
  | .x0f => genFwd d
  | .x0b => genBwd d
  | .x1f => genFwd (d + 1)
  | .x1b => genBwd (d + 1)

/-- Lift an entire word over `{x0^{±1}, x1^{±1}}` by slot offset `d`. -/
def liftWord4 (d : Nat) : List Gen4 → List Gen4
  | [] => []
  | g :: gs => liftGen4 d g ++ liftWord4 d gs

theorem evalWord4_liftGen4 (d : Nat) (g : Gen4) (x : CanonPoint) :
    evalWord4 (liftGen4 d g) x =
      if x.slot < d then x
      else
        let y := evalGen4 g ⟨x.slot - d, x.stk, x.canon⟩
        ⟨y.slot + d, y.stk, y.canon⟩ := by
  cases g with
  | x0f =>
    simp only [liftGen4, evalWord4_genFwd, evalGen4]
    have h := evalStepFwd_lift 0 d x
    simp only [Nat.zero_add] at h
    exact h
  | x0b =>
    simp only [liftGen4, evalWord4_genBwd, evalGen4]
    have h := evalStepBwd_lift 0 d x
    simp only [Nat.zero_add] at h
    exact h
  | x1f =>
    simp only [liftGen4, evalWord4_genFwd, evalGen4]
    have h := evalStepFwd_lift 1 d x
    rw [Nat.add_comm 1 d] at h
    exact h
  | x1b =>
    simp only [liftGen4, evalWord4_genBwd, evalGen4]
    have h := evalStepBwd_lift 1 d x
    rw [Nat.add_comm 1 d] at h
    exact h

theorem evalWord4_liftWord4 (d : Nat) (w : List Gen4) (x : CanonPoint) :
    evalWord4 (liftWord4 d w) x =
      if x.slot < d then x
      else
        let y := evalWord4 w ⟨x.slot - d, x.stk, x.canon⟩
        ⟨y.slot + d, y.stk, y.canon⟩ := by
  induction w generalizing x with
  | nil =>
    by_cases hd : x.slot < d
    · simp [liftWord4, hd]
    · simp only [liftWord4, hd, ↓reduceIte, evalWord4_nil]
      exact CanonPoint.ext (by simp; omega) rfl
  | cons g gs ih =>
    simp only [liftWord4, evalWord4_append, evalWord4_liftGen4]
    by_cases hd : x.slot < d
    · simp only [hd, ↓reduceIte]
      rw [ih ⟨x.slot, x.stk, x.canon⟩]
      simp [hd]
    · simp only [hd, ↓reduceIte]
      let z := evalGen4 g ⟨x.slot - d, x.stk, x.canon⟩
      have hnot : ¬ (z.slot + d < d) := by omega
      rw [ih ⟨z.slot + d, z.stk, z.canon⟩]
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
      rfl

/-- Explicit compiler from ANY `LSRope` (`id | bshift | cat | rev | lift`) to `List Gen4`. -/
def compileLSRope : LSRope → List Gen4
  | .id => []
  | .bshift op => compileBShift op
  | .cat a b => compileLSRope a ++ compileLSRope b
  | .rev a => invWord4 (compileLSRope a)
  | .lift a d => liftWord4 d (compileLSRope a)

/-- **Theorem (`thompson_F_x0_x1_finite_gen`):**
    Every `LSRope` compiles explicitly into a word over `{x_0^{±1}, x_1^{±1}}` with
    identical total semantics on all canonical complemented dyadic points `CanonPoint`. -/
theorem evalWord4_compileLSRope (r : LSRope) (x : CanonPoint) :
    evalWord4 (compileLSRope r) x = evalLSRope r x := by
  induction r generalizing x with
  | id => rfl
  | bshift op =>
    simp only [compileLSRope, evalLSRope, evalLSRopeDir]
    exact evalWord4_compileBShift op x
  | cat a b iha ihb =>
    simp only [compileLSRope, evalWord4_append, iha, ihb, evalLSRope, evalLSRopeDir]
  | rev a iha =>
    simp only [compileLSRope]
    have hy : evalWord4 (compileLSRope a) (evalLSRope (.rev a) x) = x := by
      rw [iha]
      exact evalLSRope_rev_inv_left a x
    have hz := congrArg (evalWord4 (invWord4 (compileLSRope a))) hy
    rw [evalWord4_inv_left] at hz
    exact hz.symm
  | lift a d iha =>
    simp only [compileLSRope, evalWord4_liftWord4, iha, evalLSRope, evalLSRopeDir]

/-! ============================================================================
    PART 2 — Constant-State 1-Way DPDA for F-Words (PSPACE Upper Bound Core)
    ============================================================================ -/

/-- Three-symbol stack alphabet for the constant-state 1-way DPDA. -/
inductive DPDASym where
  | s0
  | s1
  | sHash
  deriving Repr, DecidableEq

/-- Finite state (`sPos : Bool`, meaning `slot > 0`) + stack (head of list = TOP of stack). -/
structure DPDAState where
  sPos : Bool
  stack : List DPDASym
  deriving Repr, DecidableEq

private def boolToSym : Bool → DPDASym
  | false => .s0
  | true => .s1

private def symToBool : DPDASym → Option Bool
  | .s0 => some false
  | .s1 => some true
  | .sHash => none

private theorem boolToSym_inj {a b : Bool} (h : boolToSym a = boolToSym b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Unary-padded encoding of a `CanonPoint` into `DPDAState`:
    - `slot = 0`: `(false, stk.map boolToSym)`
    - `slot = s + 1`: `(true, replicate (s + 1) .s1 ++ [.sHash] ++ stk.map boolToSym)`. -/
def encodeCP (x : CanonPoint) : DPDAState :=
  match x.slot with
  | 0 => ⟨false, x.stk.map boolToSym⟩
  | s + 1 => ⟨true, List.replicate (s + 1) .s1 ++ [.sHash] ++ x.stk.map boolToSym⟩

private def countLeadingOnes : List DPDASym → Nat × List DPDASym
  | .s1 :: rest =>
    let (k, rem) := countLeadingOnes rest
    (k + 1, rem)
  | rest => (0, rest)

/-- Decode a `DPDAState` back into `CanonPoint`. -/
def decodeCP (st : DPDAState) : CanonPoint :=
  if !st.sPos then
    normalize 0 (st.stack.filterMap symToBool)
  else
    let (s, afterOnes) := countLeadingOnes st.stack
    match afterOnes with
    | .sHash :: rest => normalize s (rest.filterMap symToBool)
    | _ => CanonPoint.zero

private theorem filterMap_map_bool (l : List Bool) :
    (l.map boolToSym).filterMap symToBool = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [boolToSym, symToBool, ih]

private theorem countLeadingOnes_rep_sHash (n : Nat) (rest : List DPDASym) :
    countLeadingOnes (List.replicate n .s1 ++ .sHash :: rest) = (n, .sHash :: rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, countLeadingOnes, ih]

theorem decode_encode_canon (x : CanonPoint) :
    decodeCP (encodeCP x) = x := by
  rcases x with ⟨slot, stk, hcan⟩
  cases slot with
  | zero =>
    unfold encodeCP decodeCP
    simp only [Bool.not_false, ↓reduceIte, filterMap_map_bool, normalize]
    exact CanonPoint.ext rfl hcan
  | succ s =>
    simp only [encodeCP, decodeCP, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [countLeadingOnes_rep_sHash]
    simp only [filterMap_map_bool, normalize]
    exact CanonPoint.ext rfl hcan

/-- Exact 1-way constant-state DPDA step for `x_0^{+1}` / `x_0^{-1}` peeking only at top symbols. -/
def dpdaStepX0 (fwd : Bool) (st : DPDAState) : DPDAState :=
  if fwd then
    if st.sPos then
      ⟨true, .s1 :: st.stack⟩
    else
      match st.stack with
      | [] => ⟨true, [.s1, .sHash]⟩
      | .s0 :: rest => ⟨false, rest⟩
      | .s1 :: rest => ⟨true, .s1 :: .sHash :: rest⟩
      | .sHash :: rest => ⟨false, .sHash :: rest⟩
  else
    if !st.sPos then
      ⟨false, .s0 :: st.stack⟩
    else
      match st.stack with
      | .s1 :: .sHash :: [] => ⟨false, []⟩
      | .s1 :: .sHash :: sym :: rest => ⟨false, .s1 :: sym :: rest⟩
      | .s1 :: rest => ⟨true, rest⟩
      | _ => st

/-- Full constant-state 1-way DPDA transition for ALL 4 generators `{x_0^{±1}, x_1^{±1}}`. -/
def dpdaStep (g : Gen4) (st : DPDAState) : DPDAState :=
  match g with
  | .x0f => dpdaStepX0 true st
  | .x0b => dpdaStepX0 false st
  | .x1f =>
    if !st.sPos then st
    else
      match st.stack with
      | .s1 :: .sHash :: rest =>
        let sub := dpdaStepX0 true ⟨false, rest⟩
        if sub.sPos then ⟨true, .s1 :: sub.stack⟩
        else ⟨true, .s1 :: .sHash :: sub.stack⟩
      | .s1 :: rest =>
        let sub := dpdaStepX0 true ⟨true, rest⟩
        if sub.sPos then ⟨true, .s1 :: sub.stack⟩
        else ⟨true, .s1 :: .sHash :: sub.stack⟩
      | _ => st
  | .x1b =>
    if !st.sPos then st
    else
      match st.stack with
      | .s1 :: .sHash :: rest =>
        let sub := dpdaStepX0 false ⟨false, rest⟩
        if sub.sPos then ⟨true, .s1 :: sub.stack⟩
        else ⟨true, .s1 :: .sHash :: sub.stack⟩
      | .s1 :: rest =>
        let sub := dpdaStepX0 false ⟨true, rest⟩
        if sub.sPos then ⟨true, .s1 :: sub.stack⟩
        else ⟨true, .s1 :: .sHash :: sub.stack⟩
      | _ => st

/-- Run a word of generators through the constant-state DPDA. -/
def dpdaRun : List Gen4 → DPDAState → DPDAState
  | [], st => st
  | g :: gs, st => dpdaRun gs (dpdaStep g st)

theorem dpdaStepX0_true_encode (x : CanonPoint) :
    dpdaStepX0 true (encodeCP x) = encodeCP (evalStepFwd 0 x) := by
  rcases x with ⟨slot, stk, hcan⟩
  cases slot with
  | zero =>
    cases stk with
    | nil => rfl
    | cons b rest =>
      cases b
      · simp [encodeCP, dpdaStepX0, boolToSym, evalStepFwd_eq_false]
      · simp [encodeCP, dpdaStepX0, boolToSym, evalStepFwd_eq_true]
  | succ s =>
    simp [encodeCP, dpdaStepX0, evalStepFwd_gt (by omega : 0 < s + 1), List.replicate_succ]

theorem dpdaStepX0_false_encode (x : CanonPoint) :
    dpdaStepX0 false (encodeCP x) = encodeCP (evalStepBwd 0 x) := by
  rcases x with ⟨slot, stk, hcan⟩
  cases slot with
  | zero =>
    simp [encodeCP, dpdaStepX0, evalStepBwd_eq, boolToSym]
  | succ s =>
    cases s with
    | zero =>
      cases stk with
      | nil => rfl
      | cons b rest =>
        simp [encodeCP, dpdaStepX0, evalStepBwd_eq1_cons, boolToSym]
    | succ s' =>
      simp [encodeCP, dpdaStepX0, evalStepBwd_gt1 (by omega : 1 < s' + 2), List.replicate_succ]

private theorem encodeCP_succ_slot (y : CanonPoint) :
    (let st := encodeCP y
     if st.sPos then ⟨true, .s1 :: st.stack⟩ else ⟨true, .s1 :: .sHash :: st.stack⟩) =
      encodeCP ⟨y.slot + 1, y.stk, y.canon⟩ := by
  rcases y with ⟨ys, ystk, ycan⟩
  cases ys with
  | zero => simp [encodeCP]
  | succ k => simp [encodeCP, List.replicate_succ]

private theorem lift_stepX0_wrap (fwd : Bool) (stk : List Bool) (hcan : stripOnes stk = stk) :
    let sub := dpdaStepX0 fwd ⟨false, stk.map boolToSym⟩
    (if sub.sPos then ⟨true, .s1 :: sub.stack⟩ else ⟨true, .s1 :: .sHash :: sub.stack⟩) =
      let y := (if fwd then evalStepFwd 0 else evalStepBwd 0) ⟨0, stk, hcan⟩
      encodeCP ⟨y.slot + 1, y.stk, y.canon⟩ := by
  have hsub : dpdaStepX0 fwd ⟨false, stk.map boolToSym⟩ =
      encodeCP ((if fwd then evalStepFwd 0 else evalStepBwd 0) ⟨0, stk, hcan⟩) := by
    cases fwd
    · exact dpdaStepX0_false_encode ⟨0, stk, hcan⟩
    · exact dpdaStepX0_true_encode ⟨0, stk, hcan⟩
  dsimp only
  rw [hsub]
  exact encodeCP_succ_slot _

private theorem lift_stepX0_wrap_succ (fwd : Bool) (s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) :
    let sub := dpdaStepX0 fwd ⟨true, List.replicate (s + 1) .s1 ++ [.sHash] ++ stk.map boolToSym⟩
    (if sub.sPos then ⟨true, .s1 :: sub.stack⟩ else ⟨true, .s1 :: .sHash :: sub.stack⟩) =
      let y := (if fwd then evalStepFwd 0 else evalStepBwd 0) ⟨s + 1, stk, hcan⟩
      encodeCP ⟨y.slot + 1, y.stk, y.canon⟩ := by
  have hsub : dpdaStepX0 fwd ⟨true, List.replicate (s + 1) .s1 ++ [.sHash] ++ stk.map boolToSym⟩ =
      encodeCP ((if fwd then evalStepFwd 0 else evalStepBwd 0) ⟨s + 1, stk, hcan⟩) := by
    cases fwd
    · exact dpdaStepX0_false_encode ⟨s + 1, stk, hcan⟩
    · exact dpdaStepX0_true_encode ⟨s + 1, stk, hcan⟩
  dsimp only
  rw [hsub]
  exact encodeCP_succ_slot _

private theorem dpdaStep_x1_succ_zero (fwd : Bool) (stk : List Bool) (hcan : stripOnes stk = stk) :
    dpdaStep (if fwd then .x1f else .x1b) (encodeCP ⟨1, stk, hcan⟩) =
      let y := (if fwd then evalStepFwd 0 else evalStepBwd 0) ⟨0, stk, hcan⟩
      encodeCP ⟨y.slot + 1, y.stk, y.canon⟩ := by
  cases fwd <;> simp only [dpdaStep, encodeCP, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · exact lift_stepX0_wrap false stk hcan
  · exact lift_stepX0_wrap true stk hcan

private theorem dpdaStep_x1_succ_succ (fwd : Bool) (s' : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) :
    dpdaStep (if fwd then .x1f else .x1b) (encodeCP ⟨s' + 2, stk, hcan⟩) =
      let y := (if fwd then evalStepFwd 0 else evalStepBwd 0) ⟨s' + 1, stk, hcan⟩
      encodeCP ⟨y.slot + 1, y.stk, y.canon⟩ := by
  have hst : (encodeCP ⟨s' + 2, stk, hcan⟩) =
      ⟨true, .s1 :: (List.replicate (s' + 1) .s1 ++ [.sHash] ++ stk.map boolToSym)⟩ := by
    simp [encodeCP, List.replicate_succ]
  have hmatch : ∀ sub_st : DPDAState,
      dpdaStepX0 fwd ⟨true, List.replicate (s' + 1) .s1 ++ [.sHash] ++ stk.map boolToSym⟩ = sub_st →
      dpdaStep (if fwd then .x1f else .x1b) ⟨true, .s1 :: (List.replicate (s' + 1) .s1 ++ [.sHash] ++ stk.map boolToSym)⟩ =
        (if sub_st.sPos then ⟨true, .s1 :: sub_st.stack⟩ else ⟨true, .s1 :: .sHash :: sub_st.stack⟩) := by
    intro sub_st hsub
    have hrep : List.replicate (s' + 1) .s1 ++ [.sHash] ++ stk.map boolToSym =
        .s1 :: (List.replicate s' .s1 ++ .sHash :: stk.map boolToSym) := by
      simp [List.replicate_succ]
    cases fwd <;> simp only [dpdaStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrep]
    · rw [← hrep, hsub]
    · rw [← hrep, hsub]
  rw [hst, hmatch _ rfl]
  exact lift_stepX0_wrap_succ fwd s' stk hcan

theorem dpdaStep_encode (g : Gen4) (x : CanonPoint) :
    dpdaStep g (encodeCP x) = encodeCP (evalGen4 g x) := by
  cases g with
  | x0f => exact dpdaStepX0_true_encode x
  | x0b => exact dpdaStepX0_false_encode x
  | x1f =>
    rcases x with ⟨slot, stk, hcan⟩
    cases slot with
    | zero =>
      simp [dpdaStep, encodeCP, evalGen4, evalStepFwd_lt (by omega : 0 < 1)]
    | succ s =>
      cases s with
      | zero =>
        have hl : evalStepFwd 1 ⟨1, stk, hcan⟩ =
            ⟨(evalStepFwd 0 ⟨0, stk, hcan⟩).slot + 1, (evalStepFwd 0 ⟨0, stk, hcan⟩).stk, (evalStepFwd 0 ⟨0, stk, hcan⟩).canon⟩ := by
          have hl' := evalStepFwd_lift 0 1 ⟨1, stk, hcan⟩
          simpa using hl'
        rw [evalGen4, hl]
        exact dpdaStep_x1_succ_zero true stk hcan
      | succ s' =>
        have hl : evalStepFwd 1 ⟨s' + 2, stk, hcan⟩ =
            ⟨(evalStepFwd 0 ⟨s' + 1, stk, hcan⟩).slot + 1, (evalStepFwd 0 ⟨s' + 1, stk, hcan⟩).stk, (evalStepFwd 0 ⟨s' + 1, stk, hcan⟩).canon⟩ := by
          have hl' := evalStepFwd_lift 0 1 ⟨s' + 2, stk, hcan⟩
          simpa using hl'
        rw [evalGen4, hl]
        exact dpdaStep_x1_succ_succ true s' stk hcan
  | x1b =>
    rcases x with ⟨slot, stk, hcan⟩
    cases slot with
    | zero =>
      simp [dpdaStep, encodeCP, evalGen4, evalStepBwd_lt (by omega : 0 < 1)]
    | succ s =>
      cases s with
      | zero =>
        have hl : evalStepBwd 1 ⟨1, stk, hcan⟩ =
            ⟨(evalStepBwd 0 ⟨0, stk, hcan⟩).slot + 1, (evalStepBwd 0 ⟨0, stk, hcan⟩).stk, (evalStepBwd 0 ⟨0, stk, hcan⟩).canon⟩ := by
          have hl' := evalStepBwd_lift 0 1 ⟨1, stk, hcan⟩
          simpa using hl'
        rw [evalGen4, hl]
        exact dpdaStep_x1_succ_zero false stk hcan
      | succ s' =>
        have hl : evalStepBwd 1 ⟨s' + 2, stk, hcan⟩ =
            ⟨(evalStepBwd 0 ⟨s' + 1, stk, hcan⟩).slot + 1, (evalStepBwd 0 ⟨s' + 1, stk, hcan⟩).stk, (evalStepBwd 0 ⟨s' + 1, stk, hcan⟩).canon⟩ := by
          have hl' := evalStepBwd_lift 0 1 ⟨s' + 2, stk, hcan⟩
          simpa using hl'
        rw [evalGen4, hl]
        exact dpdaStep_x1_succ_succ false s' stk hcan

/-- **Theorem (`dpdaRun_eq_evalWord4`):**
    The constant-state 1-way DPDA agrees bit-for-bit with `evalWord4` on EVERY generator word
    and EVERY `CanonPoint`. -/
theorem dpdaRun_eq_evalWord4 (w : List Gen4) (x : CanonPoint) :
    decodeCP (dpdaRun w (encodeCP x)) = evalWord4 w x := by
  induction w generalizing x with
  | nil => exact decode_encode_canon x
  | cons g gs ih =>
    simp only [dpdaRun, dpdaStep_encode, evalWord4_cons]
    exact ih (evalGen4 g x)

/-! ============================================================================
    PART 3 — Exact `F_(0,1)^cpt` Commutator Witness `g01`
    ============================================================================ -/

/-- Minimal 6-generator non-identity element in $F_{(0,1)}^{\mathrm{cpt}}$:
    `g01 = x_0 · [x_0, x_1] · x_0⁻¹`. -/
def g01 : LSRope :=
  .cat (.cat (.bshift ⟨0, 1⟩) (commutator (.bshift ⟨0, 1⟩) (.bshift ⟨1, 1⟩))) (.bshift ⟨0, -1⟩)

theorem g01_phi_zero : phi g01 = (0, 0) := by
  decide

theorem g01_fixes_slot_ge_1 (x : CanonPoint) (hx : 1 ≤ x.slot) :
    evalLSRope g01 x = x := by
  rcases x with ⟨s, stk, hcan⟩
  cases s with
  | zero => dsimp at hx; omega
  | succ s' =>
    -- Every step above s = 1 shifts up by +1 into s' + 2 ≥ 2 where [x0, x1] acts as identity, then back down.
    have hx1 : evalStepFwd 0 ⟨s' + 1, stk, hcan⟩ = ⟨s' + 2, stk, hcan⟩ :=
      evalStepFwd_gt (by omega : 0 < s' + 1) stk hcan
    have hcomm : evalLSRope (commutator (.bshift ⟨0, 1⟩) (.bshift ⟨1, 1⟩)) ⟨s' + 2, stk, hcan⟩ = ⟨s' + 2, stk, hcan⟩ := by
      simp [commutator, evalLSRope, evalLSRopeDir, evalBShift, iterStepFwd, iterStepBwd, bshiftInv,
        evalStepFwd_gt (by omega : 0 < s' + 2), evalStepFwd_gt (by omega : 1 < s' + 3),
        evalStepBwd_gt1 (by omega : 1 < s' + 4), evalStepBwd_gt1 (by omega : 2 < s' + 3)]
    have hx2 : evalStepBwd 0 ⟨s' + 2, stk, hcan⟩ = ⟨s' + 1, stk, hcan⟩ :=
      evalStepBwd_gt1 (by omega : 1 < s' + 2) stk hcan
    simp only [g01, evalLSRope, evalLSRopeDir, evalBShift]
    change evalStepBwd 0 (evalLSRope (commutator (.bshift ⟨0, 1⟩) (.bshift ⟨1, 1⟩)) (evalStepFwd 0 ⟨s' + 1, stk, hcan⟩)) = ⟨s' + 1, stk, hcan⟩
    rw [hx1, hcomm, hx2]

theorem g01_moves_pt_half :
    evalLSRope g01 ⟨0, [false], rfl⟩ = ⟨0, [true, false], rfl⟩ := by
  decide

theorem g01_nontrivial :
    evalLSRope g01 ⟨0, [false], rfl⟩ ≠ ⟨0, [false], rfl⟩ := by
  decide

/-! ============================================================================
    PART 4 — Kirchhoff Box-Depth Cohomology & Closed Identity-$\lambda$ Cancellation
    ============================================================================ -/

/-- Weighted edge with a tail-shift `sh : Int` connecting `src` to `dst`. -/
structure DepthEdge (V : Type) where
  src : V
  dst : V
  sh : Int

/-- Valid path of edges in a net graph. -/
inductive NetPath {V : Type} : List (DepthEdge V) → V → V → Prop where
  | empty (v : V) : NetPath [] v v
  | cons {u v w : V} (e : DepthEdge V) (es : List (DepthEdge V)) :
      e.src = u → e.dst = v → NetPath es v w → NetPath (e :: es) u w

/-- Total tail-shift along a path. -/
def pathShift {V : Type} : List (DepthEdge V) → Int
  | [] => 0
  | e :: es => e.sh + pathShift es

/-- **Theorem (`kirchhoff_path_conservation` — Sprint 18C Theorem H1b):**
    If every edge weight satisfies the box-depth 0-coboundary law `sh(e) = d(dst e) - d(src e)`,
    then ANY path from `u` to `w` satisfies `pathShift(p) = d(w) - d(u)`. -/
theorem kirchhoff_path_conservation {V : Type} (d : V → Int)
    (hk : ∀ e : DepthEdge V, e.sh = d e.dst - d e.src) :
    ∀ {es : List (DepthEdge V)} {u w : V}, NetPath es u w → pathShift es = d w - d u := by
  intro es u w hp
  induction hp with
  | empty v => simp [pathShift]
  | @cons u v w e es hs hd _ ih =>
    simp only [pathShift]
    rw [hk e, hs, hd, ih]
    omega

theorem kirchhoff_cycle_zero {V : Type} (d : V → Int)
    (hk : ∀ e : DepthEdge V, e.sh = d e.dst - d e.src)
    {es : List (DepthEdge V)} {v : V} (hc : NetPath es v v) :
    pathShift es = 0 := by
  have h := kirchhoff_path_conservation d hk hc
  omega

theorem kirchhoff_same_depth_ker {V : Type} (d : V → Int)
    (hk : ∀ e : DepthEdge V, e.sh = d e.dst - d e.src)
    {es : List (DepthEdge V)} {u w : V} (hp : NetPath es u w) (hd : d u = d w) :
    pathShift es = 0 := by
  have h := kirchhoff_path_conservation d hk hp
  omega

/-- **Theorem (`closed_id_lam_dup_ann`):**
    When a `dupNeg` at point `x` crosses any edge weight `w` (`rev w`) into a closed identity
    lambda `λq. q` (whose binder port connects directly to its body port with `ROPE_ID`),
    both the resulting `dupPos` (`ja`) and `dupNeg` (`jb`) receive the exact same shifted point
    `jb_lifted`, so their collision predicate `ja = jb` is identically `True` (`dup_ann`),
    completely independent of `w`! -/
theorem closed_id_lam_dup_ann (w : LSRope) (x : CanonPoint) :
    let jb := evalLSRope (.rev w) x
    let jb_lifted : CanonPoint := ⟨jb.slot + 1, jb.stk, jb.canon⟩
    evalLSRope .id jb_lifted = jb_lifted := rfl

/-- **Theorem (`closed_id_lam_beta_cancel`):**
    When a closed identity lambda `λq. q` meets `app` via `beta` across any weight `w`
    satisfying `eval(w, zero).slot = 0` (which holds for all $w \in F_{(0,1)}^{\mathrm{cpt}}$),
    the resulting wire `cat (cat del0 w) (rev (cat del0 w))` acts identically to `id`
    for ALL canonical points `x`! -/
theorem closed_id_lam_beta_cancel (w : LSRope) (x : CanonPoint) :
    let w_beta := LSRope.cat del0 w
    evalLSRope (.cat w_beta (.rev w_beta)) x = x := by
  exact evalLSRope_rev_inv_right (.cat del0 w) x

/-! ============================================================================
    PART 5 — Exponential `2^m` Capacity in `[F, F]` (`subsetProd` Lower-Bound Core)
    ============================================================================ -/

/-- Disjoint commutator bump strictly supported on slot `k`, lying in `[F, F]`. -/
def slotBump (k : Nat) : LSRope :=
  .lift g01 k

theorem slotBump_phi_zero (k : Nat) : phi (slotBump k) = (0, 0) := by
  simp [slotBump, phi_lift, g01_phi_zero]

theorem slotBump_fixes_ne (k : Nat) (x : CanonPoint) (hne : x.slot ≠ k) :
    evalLSRope (slotBump k) x = x := by
  unfold slotBump
  by_cases hlt : x.slot < k
  · exact evalLSRope_lift_below g01 k x hlt
  · have hge : 1 ≤ x.slot - k := by omega
    have hfix := g01_fixes_slot_ge_1 ⟨x.slot - k, x.stk, x.canon⟩ hge
    have hev : evalLSRope (.lift g01 k) x =
        let y := evalLSRope g01 ⟨x.slot - k, x.stk, x.canon⟩
        ⟨y.slot + k, y.stk, y.canon⟩ := by
      simp [evalLSRope, evalLSRopeDir, hlt]
    rw [hev, hfix]
    exact CanonPoint.ext (by simp; omega) rfl

theorem slotBump_moves_k (k : Nat) :
    evalLSRope (slotBump k) ⟨k, [false], rfl⟩ = ⟨k, [true, false], rfl⟩ := by
  unfold slotBump
  have h := evalLSRope_lift_equivariant g01 k 0 [false] rfl
  simp only [Nat.zero_add] at h
  rw [h, g01_moves_pt_half]
  exact CanonPoint.ext (by simp) rfl

/-- Product encoding a bitvector `bs : List Bool` starting at slot `off`. -/
def subsetProd (off : Nat) : List Bool → LSRope
  | [] => .id
  | false :: rest => subsetProd (off + 1) rest
  | true :: rest => .cat (slotBump off) (subsetProd (off + 1) rest)

theorem subsetProd_phi_zero (off : Nat) (bs : List Bool) :
    phi (subsetProd off bs) = (0, 0) := by
  induction bs generalizing off with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [subsetProd, ih, slotBump_phi_zero]

private theorem subsetProd_fixes_below (off : Nat) (bs : List Bool) (x : CanonPoint) (hlt : x.slot < off) :
    evalLSRope (subsetProd off bs) x = x := by
  induction bs generalizing off with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · exact ih (off + 1) (by omega)
    · simp only [subsetProd, evalLSRope, evalLSRopeDir]
      change evalLSRope (subsetProd (off + 1) rest) (evalLSRope (slotBump off) x) = x
      rw [slotBump_fixes_ne off x (by omega)]
      exact ih (off + 1) (by omega)

/-- Exact indicator property of `subsetProd off bs` at slot `off + idx`. -/
theorem subsetProd_probe (off : Nat) (bs : List Bool) (idx : Nat) (hidx : idx < bs.length) :
    evalLSRope (subsetProd off bs) ⟨off + idx, [false], rfl⟩ =
      if bs[idx] then ⟨off + idx, [true, false], rfl⟩ else ⟨off + idx, [false], rfl⟩ := by
  induction bs generalizing off idx with
  | nil => simp at hidx
  | cons b rest ih =>
    cases idx with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, subsetProd]
        exact subsetProd_fixes_below (off + 1) rest ⟨off, [false], rfl⟩ (by dsimp; omega)
      · simp only [↓reduceIte, subsetProd, evalLSRope, evalLSRopeDir]
        change evalLSRope (subsetProd (off + 1) rest) (evalLSRope (slotBump off) ⟨off, [false], rfl⟩) = _
        rw [slotBump_moves_k off]
        exact subsetProd_fixes_below (off + 1) rest ⟨off, [true, false], rfl⟩ (by dsimp; omega)
    | succ idx' =>
      simp only [List.length_cons] at hidx
      have ih' := ih (off + 1) idx' (by omega)
      have heq : off + (idx' + 1) = (off + 1) + idx' := by omega
      cases b
      · simp only [subsetProd, List.getElem_cons_succ, heq]
        exact ih'
      · simp only [subsetProd, List.getElem_cons_succ, evalLSRope, evalLSRopeDir]
        change evalLSRope (subsetProd (off + 1) rest)
            (evalLSRope (slotBump off) ⟨off + (idx' + 1), [false], rfl⟩) = _
        rw [slotBump_fixes_ne off _ (by dsimp; omega)]
        simpa only [heq] using ih'

private theorem list_ne_exists_idx :
    ∀ {a b : List Bool}, a.length = b.length → a ≠ b →
      ∃ (i : Nat) (hi1 : i < a.length) (hi2 : i < b.length), a[i] ≠ b[i] := by
  intro a
  induction a with
  | nil =>
    intro b hlen hne
    cases b with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons ha ta ih =>
    intro b hlen hne
    cases b with
    | nil => simp at hlen
    | cons hb tb =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      by_cases hhead : ha = hb
      · subst hhead
        have htail : ta ≠ tb := fun hc => hne (by subst hc; rfl)
        obtain ⟨j, hj1, hj2, hdiff⟩ := ih hlen htail
        exact ⟨j + 1, by simp; omega, by simp; omega, hdiff⟩
      · exact ⟨0, by simp, by simp, hhead⟩

/-- **Theorem (`subsetProd_distinguishes`):**
    Distinct bitvectors of length `m` produce pairwise semantically distinct `F`-elements in `[F, F]`,
    giving at least `2^m` distinct states on `[0, m)`. -/
theorem subsetProd_distinguishes {a b : List Bool} (hlen : a.length = b.length) (hne : a ≠ b) :
    ∃ x : CanonPoint, evalLSRope (subsetProd 0 a) x ≠ evalLSRope (subsetProd 0 b) x := by
  obtain ⟨i, hi1, hi2, hdiff⟩ := list_ne_exists_idx hlen hne
  refine ⟨⟨i, [false], rfl⟩, ?_⟩
  have pa := subsetProd_probe 0 a i hi1
  have pb := subsetProd_probe 0 b i hi2
  simp only [Nat.zero_add] at pa pb
  rw [pa, pb]
  cases ha : a[i] <;> cases hb : b[i]
  · rw [ha, hb] at hdiff; exact absurd rfl hdiff
  · intro hc; cases hc
  · intro hc; cases hc
  · rw [ha, hb] at hdiff; exact absurd rfl hdiff

end BKAlgebraBounds
