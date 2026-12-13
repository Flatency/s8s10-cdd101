/-!
# Sprint 28 Track 28B (Upper Bound — Kirchhoff Box-Depth Cohomology & Slope-Gradient Resonance Barrier):
# Non-Zero Drift Escape, Zero-Flux `[F, F]` Interior Self-Resonance Necessity,
# and Closed-Cut Kirchhoff Potential & Balanced-Cycle Cost Theorem
# (`KirchhoffResonanceBarrier.lean`)

100% standalone (`Init`-only, zero Mathlib), zero-`sorry`, zero-warning, zero-stdout,
zero-custom-axiom, zero-`native_decide` Lean 4.24.0 formalization proving:

1. **PART 1 — Exact Thompson's Group $F$ (`CanonPoint`, `FWord`), Iterated Powers / Repeated Squaring,
   Computable Asymptotic Thresholds & Abelianization `ab : FWord → Int × Int`:**
   - Canonical complemented dyadic stream points `CanonPoint`, bijective generators `evalStepFwd` ($x_m$)
     and `evalStepBwd` ($x_m^{-1}$), `evalWord`, `mulWord`, `invWord`, `liftWord`, `commWord`,
     `powWord g k` ($g^k$), and `iterSqWord g d` ($g^{2^d}$) with exact `SemEq (iterSqWord g d) (powWord g (2^d))`.
   - Exact Cannon–Floyd–Parry abelianization `ab (w) = (leftSlope0 w, rightShiftInf w)` with
     `ab_mul`, `ab_inv`, `ab_lift`, `ab_comm_eq_zero`, `ab_powWord`, `ab_iterSqWord`.
   - Explicit **computable** asymptotic thresholds `tailThresh w` and `zeroRayThresh w` proving
     exact action on ALL tail stacks (`rightShiftInf_semantic_all_stk`) and the $0^+$-ray
     (`leftSlope0_semantic_explicit`), plus `ab_semantic_invariant`.

2. **PART 2 — Non-Zero Drift Escape Theorem (`nonzero_drift_escape_theorem`):**
   - Exact iterated tail orbit (`tail_orbit_exact_pow`, `tail_orbit_exact_iterSq`) and $0^+$-ray orbit
     (`zeroRay_orbit_exact_pow`, `zeroRay_orbit_exact_iterSq`).
   - **Tail-Shift Escape (`nonzero_tail_shift_pos_escape`, `nonzero_tail_shift_neg_escape`,
     `nonzero_tail_shift_window_escape_dichotomy`)**: for ANY `g ∈ F` with `rightShiftInf g ≠ 0`
     and ANY bounded interior slot window `[0, B]`, repeated squaring `g^{2^d}` (when `sh_∞ > 0`)
     or its inverse preimage `(g^{2^d})^{-1}` (when `sh_∞ < 0`) drives EVERY tail point monotonically
     outside `[0, B]` once `B < 2^d`, with strictly monotone per-step drift.
   - **$0^+$-Slope Drift Escape (`nonzero_leftSlope0_neg_escape`, `nonzero_leftSlope0_pos_escape`)**:
     for ANY `g ∈ F` with `leftSlope0 g ≠ 0`
     and ANY compact interior cutoff `M` (`[2^{-M}, ∞)`), repeated squaring `g^{2^d}` (when `leftSlope0 < 0`,
     matching closed UTLC's empirical `-2,787` to `-8.18×10^9` slopes!) or its inverse preimage
     `(g^{2^d})^{-1}` (when `leftSlope0 > 0`) drives EVERY $0^+$-ray point monotonically into the
     infinitesimal boundary `(0, 2^{-M})` once `M < 2^d`.
   - **Master Escape Law (`nonzero_drift_escape_theorem`)**: any `g ∈ F` with `ab g ≠ (0, 0)` cannot
     keep both forward and inverse asymptotic orbits inside any bounded compact interior window `[2^{-M}, B]`.

3. **PART 3 — Zero-Flux `[F, F]` Necessary Condition for Interior Self-Resonance & `BFLW` Transducer Law:**
   - **Compact Interior Support Theorem (`compact_interior_support_implies_commutator`)**:
     any `w ∈ F` acting as the identity outside a fixed compact interior window `[2^{-M}, B]`
     MUST satisfy `ab w = (0, 0)` (`InCommSubgroup w`, i.e. `w ∈ [F, F]`).
   - **Persistent Interior Self-Resonance Necessity (`persistent_interior_resonance_requires_zero_flux`,
     `bounded_ab_under_squaring_implies_comm`)**: even WITHOUT requiring `g = id` outside `[2^{-M}, B]`,
     sustaining uniformly bounded asymptotic displacement under repeated squaring `g^{2^d}` for all `d`
     NECESSARILY forces `ab g = (0, 0)` (`g ∈ [F, F]`)!
   - **Exact `BFLW_QBF` Reconvergent Transducer Law (`bflw_transducer_ab_law`,
     `bflw_zero_flux_invariant`, `bflw_balanced_adapter_drift_exp`, `bflw_zero_flux_adapter_cost`)**:
     for `g_{i+1} = a_i ∘ g_i ∘ b_i ∘ g_i`, `ab(g_{i+1}) = ab(a_i) + ab(b_i) + 2 · ab(g_i)`, proving
     why `BFLW_QBF` stays `100%` at `ab = (0, 0)` while any uncompensated non-zero drift amplifies as `2^d`.

4. **PART 4 — Closed-Cut Kirchhoff Potential `Φ_K(v)` & Balanced-Cycle Polarity-Inversion Cost Theorem:**
   - Exact S8S10 10-tag box-depth port potential `Φ_K`, `kirchhoff_walk_conservation`, `kirchhoff_cycle_zero`,
     `kirchhoff_commutator_equal_depth` (`ab w = (0, 0) → Φ_K u = Φ_K v`),
     `kirchhoff_comm_cycle_balanced` (every `[F, F]` cycle has `walkLamCrossings = 0`), and
     `kirchhoff_closed_cut_zero_flux` (exact internal half-edge cancellation `(0, 0)` + boundary potential drop).
   - **Exact Generator-Balance & Index-Separation Law (`nontrivial_comm_structural_lower_bound`)**:
     EVERY non-trivial `[F, F]` word `w` (`ab w = (0, 0) ∧ ¬ SemEq w []`) satisfies
     `posGenCount w = negGenCount w ≥ 1`, `posPosIdxCount w = negPosIdxCount w ≥ 1`, and `w.length ≥ 2`.
   - **Exact S8S10 Balanced-Cycle Polarity-Inversion Cost Theorem (`s8s10_nontrivial_comm_min_cost`,
     `s8s10_balanced_cycle_min_cost`, `s8s10_multi_layer_comm_cost`, `min_cost_nontrivial_comm_tight_witness`)**:
     creating ANY non-trivial `[F, F]` wire or equal-depth balanced cycle from compiled S8S10 nets
     requires at least `1` polarity-inverting step (`beta` / `dupPos >< app` `inv`), at least `1`
     slot-lifting step (`lam >< dupNeg` / `beta` Case B), and at least `1` positive `lam`-crossing variable;
     `k` independent layers require `≥ k` polarity-inverting steps; and `[x_1, x_2^{-1}]` attains exact
     tightness (`polInvertSteps = 1`, `length = 2`).
-/

namespace S8S10.KirchhoffResonanceBarrier

/-! ============================================================================
    PART 1 — Exact Thompson's Group $F$, Iterated Squaring, Computable
             Asymptotic Thresholds & Abelianization `ab : FWord → Int × Int`
    ============================================================================ -/

/-- Strip trailing `true` bits (`stk · 1^∞` canonical complemented dyadic stream). -/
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

theorem canon_of_cons_false {rest : List Bool}
    (h : stripOnes (false :: rest) = false :: rest) :
    stripOnes rest = rest := by
  simp only [stripOnes] at h
  injection h

theorem canon_of_cons_true {rest : List Bool}
    (h : stripOnes (true :: rest) = true :: rest) :
    rest ≠ [] ∧ stripOnes rest = rest := by
  simp only [stripOnes] at h
  cases hs : stripOnes rest with
  | nil => rw [hs] at h; cases h
  | cons c cs =>
    rw [hs] at h
    injection h with _ hrest
    refine ⟨?_, hrest⟩
    intro hc
    rw [hc] at hrest
    cases hrest

theorem canon_cons_false {rest : List Bool} (h : stripOnes rest = rest) :
    stripOnes (false :: rest) = false :: rest := by
  simp [stripOnes, h]

theorem canon_cons_true_of_ne_nil {rest : List Bool}
    (h : stripOnes rest = rest) (hne : rest ≠ []) :
    stripOnes (true :: rest) = true :: rest := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [stripOnes, h]

theorem stripOnes_replicate_false (n : Nat) :
    stripOnes (List.replicate n false) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Canonical complemented dyadic stream point `(slot, stk · 1^∞) ∈ (slot, slot + 1]`. -/
structure CanonPoint where
  slot  : Nat
  stk   : List Bool
  canon : stripOnes stk = stk
  deriving Repr

theorem CanonPoint.ext {x y : CanonPoint} (hslot : x.slot = y.slot) (hstk : x.stk = y.stk) :
    x = y := by
  cases x; cases y
  simp only at hslot hstk
  subst hslot; subst hstk
  rfl

/-- Leading zeros count of a bitstring (`k` leading zeros places `(0, 0^k · ...)` in `(0, 2^{-k}]`). -/
def leadZeros : List Bool → Nat
  | [] => 0
  | false :: rest => leadZeros rest + 1
  | true :: _ => 0

theorem leadZeros_replicate_false (n : Nat) :
    leadZeros (List.replicate n false) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, leadZeros, ih]

/-- Canonical $0^+$-ray dyadic point `(0, 0^n)` lying at `2^{-n}` near `0^+`. -/
def zeroRayPoint (n : Nat) : CanonPoint :=
  ⟨0, List.replicate n false, stripOnes_replicate_false n⟩

/-- Exact total action of Thompson-$F$ positive generator $x_m$. -/
def evalStepFwd (m : Nat) : CanonPoint → CanonPoint
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      match stk, hcan with
      | [], _ => ⟨m + 1, [], rfl⟩
      | false :: rest, h => ⟨m, rest, canon_of_cons_false h⟩
      | true :: rest, h => ⟨m + 1, rest, (canon_of_cons_true h).2⟩
    else
      ⟨s + 1, stk, hcan⟩

/-- Exact total action of inverse Thompson-$F$ generator $x_m^{-1}$. -/
def evalStepBwd (m : Nat) : CanonPoint → CanonPoint
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      ⟨m, false :: stk, canon_cons_false hcan⟩
    else if s = m + 1 then
      match stk, hcan with
      | [], _ => ⟨m, [], rfl⟩
      | b :: rest, h =>
        ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil h (by intro hc; cases hc)⟩
    else
      ⟨s - 1, stk, hcan⟩

theorem evalStepFwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by simp [evalStepFwd, h]

theorem evalStepFwd_eq_nil (m : Nat) :
    evalStepFwd m ⟨m, [], rfl⟩ = ⟨m + 1, [], rfl⟩ := by simp [evalStepFwd]

theorem evalStepFwd_eq_false (m : Nat) (rest : List Bool)
    (hcan : stripOnes (false :: rest) = false :: rest) :
    evalStepFwd m ⟨m, false :: rest, hcan⟩ = ⟨m, rest, canon_of_cons_false hcan⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_eq_true (m : Nat) (rest : List Bool)
    (hcan : stripOnes (true :: rest) = true :: rest) :
    evalStepFwd m ⟨m, true :: rest, hcan⟩ = ⟨m + 1, rest, (canon_of_cons_true hcan).2⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_gt {m s : Nat} (h : m < s) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s + 1, stk, hcan⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  simp [evalStepFwd, h1, h2]

theorem evalStepBwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by simp [evalStepBwd, h]

theorem evalStepBwd_eq (m : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨m, stk, hcan⟩ = ⟨m, false :: stk, canon_cons_false hcan⟩ := by
  simp [evalStepBwd]

theorem evalStepBwd_eq1_nil (m : Nat) :
    evalStepBwd m ⟨m + 1, [], rfl⟩ = ⟨m, [], rfl⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [evalStepBwd, h1]

theorem evalStepBwd_eq1_cons (m : Nat) (b : Bool) (rest : List Bool)
    (hcan : stripOnes (b :: rest) = b :: rest) :
    evalStepBwd m ⟨m + 1, b :: rest, hcan⟩ =
      ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil hcan (by intro hc; cases hc)⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [evalStepBwd, h1]

theorem evalStepBwd_gt1 {m s : Nat} (h : m + 1 < s) (stk : List Bool) (hcan : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  have h3 : s ≠ m + 1 := by omega
  simp [evalStepBwd, h1, h2, h3]

theorem evalStepBwd_evalStepFwd (m : Nat) (p : CanonPoint) :
    evalStepBwd m (evalStepFwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [evalStepFwd_lt hlt, evalStepBwd_lt hlt]
  · by_cases heq : s = m
    · subst s
      cases stk with
      | nil => rw [evalStepFwd_eq_nil, evalStepBwd_eq1_nil]
      | cons b rest =>
        cases b
        · rw [evalStepFwd_eq_false, evalStepBwd_eq]
        · have hne := (canon_of_cons_true hcan).1
          cases rest with
          | nil => exact absurd rfl hne
          | cons c cs => rw [evalStepFwd_eq_true, evalStepBwd_eq1_cons]
    · have hgt : m < s := by omega
      rw [evalStepFwd_gt hgt, evalStepBwd_gt1 (by omega : m + 1 < s + 1)]
      exact CanonPoint.ext (by simp) rfl

theorem evalStepFwd_evalStepBwd (m : Nat) (p : CanonPoint) :
    evalStepFwd m (evalStepBwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [evalStepBwd_lt hlt, evalStepFwd_lt hlt]
  · by_cases heq : s = m
    · subst s
      rw [evalStepBwd_eq, evalStepFwd_eq_false]
    · by_cases heq1 : s = m + 1
      · subst s
        cases stk with
        | nil => rw [evalStepBwd_eq1_nil, evalStepFwd_eq_nil]
        | cons b rest => rw [evalStepBwd_eq1_cons, evalStepFwd_eq_true]
      · have hgt : m + 1 < s := by omega
        rw [evalStepBwd_gt1 hgt, evalStepFwd_gt (by omega : m < s - 1)]
        exact CanonPoint.ext (by simp; omega) rfl

/-- Single generator letter in Thompson's group $F$: `inv = false` is $x_m$, `inv = true` is $x_m^{-1}$. -/
structure FGen where
  m   : Nat
  inv : Bool
  deriving Repr, DecidableEq

/-- Positive generator $x_m$. -/
def genPos (m : Nat) : FGen := ⟨m, false⟩

/-- Negative (inverse) generator $x_m^{-1}$. -/
def genNeg (m : Nat) : FGen := ⟨m, true⟩

/-- Exact word in Thompson's group $F$ (diagrammatic left-to-right composition). -/
abbrev FWord := List FGen

/-- Evaluate a single generator on a `CanonPoint`. -/
def evalGen (g : FGen) (p : CanonPoint) : CanonPoint :=
  if g.inv then evalStepBwd g.m p else evalStepFwd g.m p

/-- Diagrammatic evaluation of a Thompson-$F$ word: apply head first, then tail. -/
def evalWord : FWord → CanonPoint → CanonPoint
  | [], p => p
  | g :: gs, p => evalWord gs (evalGen g p)

/-- Word multiplication (diagrammatic composition `w1 ; w2`). -/
def mulWord (w1 w2 : FWord) : FWord := w1 ++ w2

/-- Exact group inverse of an `FWord`. -/
def invWord (w : FWord) : FWord :=
  (w.reverse).map (fun g => ⟨g.m, !g.inv⟩)

/-- Exact slot-shift endomorphism `lift d` ($x_m^{\pm 1} \mapsto x_{m+d}^{\pm 1}$). -/
def liftWord (w : FWord) (d : Nat) : FWord :=
  w.map (fun g => ⟨g.m + d, g.inv⟩)

/-- Group commutator `[a, b] = a · b · a⁻¹ · b⁻¹`. -/
def commWord (a b : FWord) : FWord :=
  mulWord (mulWord a b) (mulWord (invWord a) (invWord b))

/-- Exact iterated power `powWord w k` ($w^k$). -/
def powWord (w : FWord) : Nat → FWord
  | 0 => []
  | k + 1 => mulWord w (powWord w k)

/-- Exact repeated squaring `iterSqWord w d` ($w^{2^d}$). -/
def iterSqWord (w : FWord) : Nat → FWord
  | 0 => w
  | d + 1 => mulWord (iterSqWord w d) (iterSqWord w d)

/-- Exact semantic equality in Thompson's group $F$. -/
def SemEq (w1 w2 : FWord) : Prop :=
  ∀ p : CanonPoint, evalWord w1 p = evalWord w2 p

theorem semEq_refl (w : FWord) : SemEq w w := fun _ => rfl

theorem semEq_symm {w1 w2 : FWord} (h : SemEq w1 w2) : SemEq w2 w1 :=
  fun p => (h p).symm

theorem semEq_trans {w1 w2 w3 : FWord} (h1 : SemEq w1 w2) (h2 : SemEq w2 w3) : SemEq w1 w3 :=
  fun p => (h1 p).trans (h2 p)

@[simp] theorem evalWord_nil (p : CanonPoint) : evalWord [] p = p := rfl

theorem evalWord_mul (w1 w2 : FWord) (p : CanonPoint) :
    evalWord (mulWord w1 w2) p = evalWord w2 (evalWord w1 p) := by
  unfold mulWord
  induction w1 generalizing p with
  | nil => rfl
  | cons g gs ih => simp [evalWord, ih]

theorem evalGen_inv_right (g : FGen) (p : CanonPoint) :
    evalGen ⟨g.m, !g.inv⟩ (evalGen g p) = p := by
  rcases g with ⟨m, inv⟩
  cases inv
  · simpa [evalGen] using evalStepBwd_evalStepFwd m p
  · simpa [evalGen] using evalStepFwd_evalStepBwd m p

theorem evalGen_inv_left (g : FGen) (p : CanonPoint) :
    evalGen g (evalGen ⟨g.m, !g.inv⟩ p) = p := by
  rcases g with ⟨m, inv⟩
  cases inv
  · simpa [evalGen] using evalStepFwd_evalStepBwd m p
  · simpa [evalGen] using evalStepBwd_evalStepFwd m p

theorem invWord_nil : invWord [] = [] := rfl

theorem invWord_cons (g : FGen) (gs : FWord) :
    invWord (g :: gs) = invWord gs ++ [⟨g.m, !g.inv⟩] := by
  simp [invWord]

theorem invWord_mul (w1 w2 : FWord) :
    invWord (mulWord w1 w2) = mulWord (invWord w2) (invWord w1) := by
  simp [invWord, mulWord, List.reverse_append]

theorem evalWord_inv_right (w : FWord) (p : CanonPoint) :
    evalWord (invWord w) (evalWord w p) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons g gs ih =>
    rw [invWord_cons]
    change evalWord (mulWord (invWord gs) [⟨g.m, !g.inv⟩]) (evalWord gs (evalGen g p)) = p
    rw [evalWord_mul, ih (evalGen g p)]
    exact evalGen_inv_right g p

theorem evalWord_inv_left (w : FWord) (p : CanonPoint) :
    evalWord w (evalWord (invWord w) p) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons g gs ih =>
    rw [invWord_cons]
    change evalWord (g :: gs) (evalWord (mulWord (invWord gs) [⟨g.m, !g.inv⟩]) p) = p
    rw [evalWord_mul]
    simp only [evalWord, evalGen_inv_left]
    exact ih p

theorem evalWord_powWord_add (w : FWord) (a b : Nat) (p : CanonPoint) :
    evalWord (powWord w (a + b)) p = evalWord (powWord w b) (evalWord (powWord w a) p) := by
  induction a generalizing p with
  | zero => simp [powWord]
  | succ a ih =>
    have h1 : (a + 1) + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [powWord, evalWord_mul]
    exact ih (evalWord w p)

theorem evalWord_iterSqWord_eq_pow (w : FWord) (d : Nat) :
    SemEq (iterSqWord w d) (powWord w (2 ^ d)) := by
  induction d with
  | zero =>
    intro p
    simp [iterSqWord, powWord, mulWord]
  | succ d ih =>
    intro p
    simp only [iterSqWord, evalWord_mul]
    rw [ih p, ih (evalWord (powWord w (2 ^ d)) p)]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
    rw [hpow, evalWord_powWord_add]

theorem evalWord_inv_iterSqWord_eq_pow_inv (w : FWord) (d : Nat) :
    SemEq (invWord (iterSqWord w d)) (powWord (invWord w) (2 ^ d)) := by
  induction d with
  | zero =>
    intro p
    simp [iterSqWord, powWord, mulWord]
  | succ d ih =>
    intro p
    simp only [iterSqWord, invWord_mul, evalWord_mul]
    rw [ih p, ih (evalWord (powWord (invWord w) (2 ^ d)) p)]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
    rw [hpow, evalWord_powWord_add]

/-! ### 1.1 Exact Abelianization `ab : FWord → Int × Int` & Power / Squaring Scaling -/

def genLeftSlope0 (g : FGen) : Int :=
  if g.m = 0 then (if g.inv then -1 else 1) else 0

def genRightShiftInf (g : FGen) : Int :=
  if g.inv then -1 else 1

def leftSlope0 : FWord → Int
  | [] => 0
  | g :: gs => genLeftSlope0 g + leftSlope0 gs

def rightShiftInf : FWord → Int
  | [] => 0
  | g :: gs => genRightShiftInf g + rightShiftInf gs

/-- Exact Cannon–Floyd–Parry Thompson-$F$ abelianization `ab : FWord → Int × Int`. -/
def ab (w : FWord) : Int × Int :=
  (leftSlope0 w, rightShiftInf w)

def abAdd (u v : Int × Int) : Int × Int := (u.1 + v.1, u.2 + v.2)
def abNeg (u : Int × Int) : Int × Int := (-u.1, -u.2)

/-- Commutator subgroup membership `[F, F] = ker(ab)`. -/
def InCommSubgroup (w : FWord) : Prop :=
  ab w = (0, 0)

@[simp] theorem ab_nil : ab [] = (0, 0) := rfl

theorem leftSlope0_mul (w1 w2 : FWord) :
    leftSlope0 (mulWord w1 w2) = leftSlope0 w1 + leftSlope0 w2 := by
  unfold mulWord
  induction w1 with
  | nil => simp [leftSlope0]
  | cons g gs ih => simp [leftSlope0, ih]; omega

theorem rightShiftInf_mul (w1 w2 : FWord) :
    rightShiftInf (mulWord w1 w2) = rightShiftInf w1 + rightShiftInf w2 := by
  unfold mulWord
  induction w1 with
  | nil => simp [rightShiftInf]
  | cons g gs ih => simp [rightShiftInf, ih]; omega

theorem ab_mul (a b : FWord) :
    ab (mulWord a b) = abAdd (ab a) (ab b) := by
  simp only [ab, abAdd, leftSlope0_mul, rightShiftInf_mul]

theorem leftSlope0_inv (w : FWord) :
    leftSlope0 (invWord w) = -leftSlope0 w := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    rw [invWord_cons]
    change leftSlope0 (mulWord (invWord gs) [⟨g.m, !g.inv⟩]) = _
    rw [leftSlope0_mul, ih]
    rcases g with ⟨m, inv⟩
    cases inv <;> by_cases hm : m = 0 <;> simp [leftSlope0, genLeftSlope0, hm] <;> omega

theorem rightShiftInf_inv (w : FWord) :
    rightShiftInf (invWord w) = -rightShiftInf w := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    rw [invWord_cons]
    change rightShiftInf (mulWord (invWord gs) [⟨g.m, !g.inv⟩]) = _
    rw [rightShiftInf_mul, ih]
    rcases g with ⟨m, inv⟩
    cases inv <;> simp [rightShiftInf, genRightShiftInf] <;> omega

theorem ab_inv (a : FWord) :
    ab (invWord a) = abNeg (ab a) := by
  simp only [ab, abNeg, leftSlope0_inv, rightShiftInf_inv]

theorem leftSlope0_lift (w : FWord) (d : Nat) :
    leftSlope0 (liftWord w d) = if d = 0 then leftSlope0 w else 0 := by
  induction w with
  | nil => simp [liftWord, leftSlope0]
  | cons g gs ih =>
    change genLeftSlope0 ⟨g.m + d, g.inv⟩ + leftSlope0 (liftWord gs d) = _
    by_cases hd : d = 0
    · subst hd; rw [ih]; simp [leftSlope0, genLeftSlope0]
    · rw [ih]; simp [genLeftSlope0, hd]

theorem rightShiftInf_lift (w : FWord) (d : Nat) :
    rightShiftInf (liftWord w d) = rightShiftInf w := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    change genRightShiftInf ⟨g.m + d, g.inv⟩ + rightShiftInf (liftWord gs d) = _
    rw [ih]; rfl

theorem ab_lift (w : FWord) (d : Nat) :
    ab (liftWord w d) = (if d = 0 then (ab w).1 else 0, (ab w).2) := by
  simp only [ab, leftSlope0_lift, rightShiftInf_lift]

theorem ab_comm_eq_zero (a b : FWord) :
    ab (commWord a b) = (0, 0) := by
  simp only [commWord, ab_mul, ab_inv, abAdd, abNeg, Prod.mk.injEq]
  omega

theorem leftSlope0_powWord (w : FWord) (k : Nat) :
    leftSlope0 (powWord w k) = (k : Int) * leftSlope0 w := by
  induction k with
  | zero => simp [powWord, leftSlope0]
  | succ k ih =>
    simp only [powWord, leftSlope0_mul, ih]
    have hsucc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hsucc, Int.add_mul, Int.one_mul, Int.add_comm]

theorem rightShiftInf_powWord (w : FWord) (k : Nat) :
    rightShiftInf (powWord w k) = (k : Int) * rightShiftInf w := by
  induction k with
  | zero => simp [powWord, rightShiftInf]
  | succ k ih =>
    simp only [powWord, rightShiftInf_mul, ih]
    have hsucc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hsucc, Int.add_mul, Int.one_mul, Int.add_comm]

theorem ab_powWord (w : FWord) (k : Nat) :
    ab (powWord w k) = ((k : Int) * (ab w).1, (k : Int) * (ab w).2) := by
  simp only [ab, leftSlope0_powWord, rightShiftInf_powWord]

theorem leftSlope0_iterSqWord (w : FWord) (d : Nat) :
    leftSlope0 (iterSqWord w d) = ((2 ^ d : Nat) : Int) * leftSlope0 w := by
  induction d with
  | zero => simp [iterSqWord]
  | succ d ih =>
    simp only [iterSqWord, leftSlope0_mul, ih]
    have hpow : ((2 ^ (d + 1) : Nat) : Int) = ((2 ^ d : Nat) : Int) + ((2 ^ d : Nat) : Int) := by omega
    rw [hpow, Int.add_mul]

theorem rightShiftInf_iterSqWord (w : FWord) (d : Nat) :
    rightShiftInf (iterSqWord w d) = ((2 ^ d : Nat) : Int) * rightShiftInf w := by
  induction d with
  | zero => simp [iterSqWord]
  | succ d ih =>
    simp only [iterSqWord, rightShiftInf_mul, ih]
    have hpow : ((2 ^ (d + 1) : Nat) : Int) = ((2 ^ d : Nat) : Int) + ((2 ^ d : Nat) : Int) := by omega
    rw [hpow, Int.add_mul]

/-- **Exponential Abelianization Scaling under Repeated Squaring (`ab_iterSqWord`)**:
    `ab (w^{2^d}) = (2^d * leftSlope0 w, 2^d * rightShiftInf w)`. -/
theorem ab_iterSqWord (w : FWord) (d : Nat) :
    ab (iterSqWord w d) = (((2 ^ d : Nat) : Int) * (ab w).1, ((2 ^ d : Nat) : Int) * (ab w).2) := by
  simp only [ab, leftSlope0_iterSqWord, rightShiftInf_iterSqWord]

/-! ### 1.2 Explicit Computable Asymptotic Thresholds & Semantic Invariance -/

/-- Explicit computable right-tail asymptotic threshold `tailThresh w`. -/
def tailThresh : FWord → Nat
  | [] => 0
  | g :: gs => max (g.m + 2) (tailThresh gs + 1)

/-- Explicit computable $0^+$-ray asymptotic threshold `zeroRayThresh w`. -/
def zeroRayThresh (w : FWord) : Nat := w.length

/-- **Strong Right-Tail Semantic Law (`rightShiftInf_semantic_all_stk`)**:
    For EVERY `s ≥ tailThresh w` and EVERY canonical bit-stack `stk`, `evalWord w`
    acts as pure integer slot translation `(s, stk) ↦ (s + rightShiftInf w, stk)`! -/
theorem rightShiftInf_semantic_all_stk (w : FWord) :
    ∀ (s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk), tailThresh w ≤ s →
      0 ≤ (s : Int) + rightShiftInf w ∧
      evalWord w ⟨s, stk, hcan⟩ = ⟨((s : Int) + rightShiftInf w).toNat, stk, hcan⟩ := by
  induction w with
  | nil =>
    intro s stk hcan _
    exact ⟨by simp [rightShiftInf], by simp [evalWord, rightShiftInf]⟩
  | cons g gs ih =>
    intro s stk hcan hs
    rcases g with ⟨m, inv⟩
    simp only [tailThresh] at hs
    cases inv
    · simp only [evalWord, evalGen, Bool.false_eq_true, ↓reduceIte, rightShiftInf, genRightShiftInf]
      rw [evalStepFwd_gt (by omega : m < s)]
      have h1 := ih (s + 1) stk hcan (by omega)
      rw [h1.2]
      refine ⟨by omega, CanonPoint.ext ?_ rfl⟩
      simp only []
      omega
    · simp only [evalWord, evalGen, ↓reduceIte, rightShiftInf, genRightShiftInf]
      rw [evalStepBwd_gt1 (by omega : m + 1 < s)]
      have h1 := ih (s - 1) stk hcan (by omega)
      rw [h1.2]
      refine ⟨by omega, CanonPoint.ext ?_ rfl⟩
      simp only []
      omega

/-- **Strong $0^+$-Ray Semantic Law (`leftSlope0_semantic_explicit`)**:
    For EVERY `n ≥ zeroRayThresh w`, `evalWord w (zeroRayPoint n) = zeroRayPoint (n - leftSlope0 w)`. -/
theorem leftSlope0_semantic_explicit (w : FWord) :
    ∀ n : Nat, zeroRayThresh w ≤ n →
      0 ≤ (n : Int) - leftSlope0 w ∧
      evalWord w (zeroRayPoint n) = zeroRayPoint ((n : Int) - leftSlope0 w).toNat := by
  induction w with
  | nil =>
    intro n _
    exact ⟨by simp [leftSlope0], by simp [evalWord, leftSlope0]⟩
  | cons g gs ih =>
    intro n hn
    rcases g with ⟨m, inv⟩
    simp only [zeroRayThresh, List.length_cons] at hn
    by_cases hm : m = 0
    · subst hm
      cases inv
      · simp only [evalWord, evalGen, Bool.false_eq_true, ↓reduceIte, leftSlope0, genLeftSlope0]
        have hpos : n = (n - 1) + 1 := by omega
        have hrep : List.replicate n false = false :: List.replicate (n - 1) false := by
          conv => lhs; rw [hpos]
          rw [List.replicate_succ]
        have hpt : zeroRayPoint n =
            ⟨0, false :: List.replicate (n - 1) false,
              stripOnes_replicate_false ((n - 1) + 1)⟩ :=
          CanonPoint.ext rfl hrep
        rw [hpt, evalStepFwd_eq_false]
        have h1 := ih (n - 1) (by simp only [zeroRayThresh]; omega)
        change 0 ≤ (n : Int) - (1 + leftSlope0 gs) ∧ evalWord gs (zeroRayPoint (n - 1)) = _
        rw [h1.2]
        have hsub : ((n - 1 : Nat) : Int) - leftSlope0 gs = (n : Int) - (1 + leftSlope0 gs) := by omega
        exact ⟨by omega, by rw [hsub]⟩
      · simp only [evalWord, evalGen, ↓reduceIte, leftSlope0, genLeftSlope0]
        have hstep : evalStepBwd 0 (zeroRayPoint n) = zeroRayPoint (n + 1) := by
          unfold zeroRayPoint
          rw [evalStepBwd_eq]
          exact CanonPoint.ext rfl (by dsimp only; rw [List.replicate_succ])
        rw [hstep]
        have h1 := ih (n + 1) (by simp only [zeroRayThresh]; omega)
        rw [h1.2]
        have hadd : ((n + 1 : Nat) : Int) - leftSlope0 gs = (n : Int) - (-1 + leftSlope0 gs) := by omega
        exact ⟨by omega, by rw [hadd]⟩
    · have hpos : 0 < m := by omega
      cases inv
      · simp only [evalWord, evalGen, Bool.false_eq_true, ↓reduceIte, leftSlope0, genLeftSlope0, hm,
          Int.zero_add]
        unfold zeroRayPoint
        rw [evalStepFwd_lt hpos]
        exact ih n (by simp only [zeroRayThresh]; omega)
      · simp only [evalWord, evalGen, ↓reduceIte, leftSlope0, genLeftSlope0, hm, Int.zero_add]
        unfold zeroRayPoint
        rw [evalStepBwd_lt hpos]
        exact ih n (by simp only [zeroRayThresh]; omega)

/-- **Semantic Invariance Theorem (`ab_semantic_invariant`)**:
    Semantically equal words in Thompson's group $F$ have identical `ab`. -/
theorem ab_semantic_invariant {w1 w2 : FWord} (h : SemEq w1 w2) :
    ab w1 = ab w2 := by
  let n := max (zeroRayThresh w1) (zeroRayThresh w2)
  have ha1 := leftSlope0_semantic_explicit w1 n (Nat.le_max_left _ _)
  have ha2 := leftSlope0_semantic_explicit w2 n (Nat.le_max_right _ _)
  have hzeq : evalWord w1 (zeroRayPoint n) = evalWord w2 (zeroRayPoint n) := h (zeroRayPoint n)
  rw [ha1.2, ha2.2] at hzeq
  have hlz := congrArg (fun p : CanonPoint => leadZeros p.stk) hzeq
  simp only [zeroRayPoint, leadZeros_replicate_false] at hlz
  have h1 : leftSlope0 w1 = leftSlope0 w2 := by omega
  let s := max (tailThresh w1) (tailThresh w2)
  have hs1 := rightShiftInf_semantic_all_stk w1 s [] rfl (Nat.le_max_left _ _)
  have hs2 := rightShiftInf_semantic_all_stk w2 s [] rfl (Nat.le_max_right _ _)
  have hseq : evalWord w1 ⟨s, [], rfl⟩ = evalWord w2 ⟨s, [], rfl⟩ := h ⟨s, [], rfl⟩
  rw [hs1.2, hs2.2] at hseq
  have hsl := congrArg CanonPoint.slot hseq
  simp only at hsl
  have h2 : rightShiftInf w1 = rightShiftInf w2 := by omega
  exact Prod.ext h1 h2

/-! ============================================================================
    PART 2 — Non-Zero Drift Escape Theorem (Tail-Shift & $0^+$-Slope
             Monotone Escape under Iterated Powers & Repeated Squaring)
    ============================================================================ -/

/-- Exact arithmetic helper: `d < 2 ^ d` for all `d : Nat`. -/
theorem nat_lt_two_pow (d : Nat) : d < 2 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega

/-- **Exact Right-Tail Iterated Power Orbit (`tail_orbit_exact_pow`)**:
    When `0 ≤ rightShiftInf g`, EVERY tail point `(s, stk)` with `s ≥ tailThresh g`
    translates by exact `+ k * rightShiftInf g` under `g^k` (preserving `stk`)! -/
theorem tail_orbit_exact_pow (g : FWord) (hsh : 0 ≤ rightShiftInf g)
    (s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) (hs : tailThresh g ≤ s) :
    ∀ k : Nat,
      evalWord (powWord g k) ⟨s, stk, hcan⟩ =
        ⟨s + k * (rightShiftInf g).toNat, stk, hcan⟩ := by
  intro k
  induction k generalizing s with
  | zero => simp [powWord]
  | succ k ih =>
    simp only [powWord, evalWord_mul]
    have hstep := rightShiftInf_semantic_all_stk g s stk hcan hs
    rw [hstep.2]
    have hslot : ((s : Int) + rightShiftInf g).toNat = s + (rightShiftInf g).toNat := by omega
    have hpt : (⟨((s : Int) + rightShiftInf g).toNat, stk, hcan⟩ : CanonPoint) =
        ⟨s + (rightShiftInf g).toNat, stk, hcan⟩ := CanonPoint.ext hslot rfl
    rw [hpt, ih (s + (rightShiftInf g).toNat) (by omega)]
    exact CanonPoint.ext (by simp [Nat.succ_mul]; omega) rfl

/-- **Exact Right-Tail Repeated-Squaring Orbit (`tail_orbit_exact_iterSq`)**:
    When `0 ≤ rightShiftInf g`, `g^{2^d}` shifts every tail point `(s, stk)` (`s ≥ tailThresh g`)
    to `(s + 2^d * rightShiftInf g, stk)`! -/
theorem tail_orbit_exact_iterSq (g : FWord) (hsh : 0 ≤ rightShiftInf g)
    (s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) (hs : tailThresh g ≤ s) (d : Nat) :
    evalWord (iterSqWord g d) ⟨s, stk, hcan⟩ =
      ⟨s + 2 ^ d * (rightShiftInf g).toNat, stk, hcan⟩ := by
  rw [evalWord_iterSqWord_eq_pow]
  exact tail_orbit_exact_pow g hsh s stk hcan hs (2 ^ d)

/-- **Theorem 2.1 (`nonzero_tail_shift_pos_escape`) — Positive Tail-Drift Monotone Escape**:
    If `0 < rightShiftInf g`, then:
    1. Every tail orbit is strictly monotonically increasing at every step,
    2. For ANY bounded interior slot window `[0, B]` and ANY squaring depth `d` with `B < 2 ^ d`
       (in particular for all `d ≥ B`), `g^{2^d}` drives EVERY tail point `s ≥ tailThresh g`
       strictly outside `[0, B]` (`slot > B`)! -/
theorem nonzero_tail_shift_pos_escape (g : FWord) (hpos : 0 < rightShiftInf g)
    (s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) (hs : tailThresh g ≤ s) :
    (∀ k : Nat,
      (evalWord (powWord g k) ⟨s, stk, hcan⟩).slot <
      (evalWord (powWord g (k + 1)) ⟨s, stk, hcan⟩).slot) ∧
    (∀ B d : Nat, B < 2 ^ d →
      B < (evalWord (iterSqWord g d) ⟨s, stk, hcan⟩).slot) := by
  have hnn : 0 ≤ rightShiftInf g := by omega
  have hge1 : 1 ≤ (rightShiftInf g).toNat := by omega
  refine ⟨fun k => ?_, fun B d hd => ?_⟩
  · rw [tail_orbit_exact_pow g hnn s stk hcan hs k,
        tail_orbit_exact_pow g hnn s stk hcan hs (k + 1)]
    simp only [Nat.succ_mul]
    omega
  · rw [tail_orbit_exact_iterSq g hnn s stk hcan hs d]
    simp only []
    have hmul : 2 ^ d ≤ 2 ^ d * (rightShiftInf g).toNat := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- **Theorem 2.2 (`nonzero_tail_shift_neg_escape`) — Negative Tail-Drift Preimage Escape**:
    If `rightShiftInf g < 0`, then `0 < rightShiftInf (invWord g)`, so `(g^{2^d})^{-1}`
    drives EVERY tail point `s ≥ tailThresh (invWord g)` strictly outside `[0, B]` once `B < 2^d`
    (equivalently, every preimage of a tail breakpoint under `g^{2^d}` escapes `[0, B]`)! -/
theorem nonzero_tail_shift_neg_escape (g : FWord) (hneg : rightShiftInf g < 0)
    (s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk)
    (hs : tailThresh (invWord g) ≤ s) :
    (∀ k : Nat,
      (evalWord (powWord (invWord g) k) ⟨s, stk, hcan⟩).slot <
      (evalWord (powWord (invWord g) (k + 1)) ⟨s, stk, hcan⟩).slot) ∧
    (∀ B d : Nat, B < 2 ^ d →
      B < (evalWord (invWord (iterSqWord g d)) ⟨s, stk, hcan⟩).slot) := by
  have hpos : 0 < rightShiftInf (invWord g) := by rw [rightShiftInf_inv]; omega
  have hbase := nonzero_tail_shift_pos_escape (invWord g) hpos s stk hcan hs
  refine ⟨hbase.1, fun B d hd => ?_⟩
  rw [evalWord_inv_iterSqWord_eq_pow_inv, ← evalWord_iterSqWord_eq_pow]
  exact hbase.2 B d hd

/-- **Theorem 2.3 (`nonzero_tail_shift_window_escape_dichotomy`)**:
    For ANY `g ∈ F` with `rightShiftInf g ≠ 0`, repeated squaring `g^{2^d}` forces EITHER
    all forward tail orbits (`sh_∞ > 0`) OR all inverse preimage tail orbits (`sh_∞ < 0`)
    to escape EVERY bounded window `[0, B]` once `B < 2^d`! -/
theorem nonzero_tail_shift_window_escape_dichotomy (g : FWord) (hne : rightShiftInf g ≠ 0) :
    (∀ s stk hcan, tailThresh g ≤ s → ∀ B d, B < 2 ^ d →
      B < (evalWord (iterSqWord g d) ⟨s, stk, hcan⟩).slot) ∨
    (∀ s stk hcan, tailThresh (invWord g) ≤ s → ∀ B d, B < 2 ^ d →
      B < (evalWord (invWord (iterSqWord g d)) ⟨s, stk, hcan⟩).slot) := by
  by_cases hpos : 0 < rightShiftInf g
  · exact Or.inl (fun s stk hcan hs B d hd =>
      (nonzero_tail_shift_pos_escape g hpos s stk hcan hs).2 B d hd)
  · have hneg : rightShiftInf g < 0 := by omega
    exact Or.inr (fun s stk hcan hs B d hd =>
      (nonzero_tail_shift_neg_escape g hneg s stk hcan hs).2 B d hd)

/-- **Exact $0^+$-Ray Iterated Power Orbit (`zeroRay_orbit_exact_pow`)**:
    When `leftSlope0 g ≤ 0`, every $0^+$-ray point `zeroRayPoint n` (`n ≥ zeroRayThresh g`)
    collapses deeper toward `0^+` by exact `+ k * (-leftSlope0 g)` bits under `g^k`! -/
theorem zeroRay_orbit_exact_pow (g : FWord) (hle : leftSlope0 g ≤ 0)
    (n : Nat) (hn : zeroRayThresh g ≤ n) :
    ∀ k : Nat,
      evalWord (powWord g k) (zeroRayPoint n) =
        zeroRayPoint (n + k * (-leftSlope0 g).toNat) := by
  intro k
  induction k generalizing n with
  | zero => simp [powWord]
  | succ k ih =>
    simp only [powWord, evalWord_mul]
    have hstep := leftSlope0_semantic_explicit g n hn
    rw [hstep.2]
    have hval : ((n : Int) - leftSlope0 g).toNat = n + (-leftSlope0 g).toNat := by omega
    rw [hval, ih (n + (-leftSlope0 g).toNat) (by omega)]
    congr 1
    simp [Nat.succ_mul]
    omega

/-- **Exact $0^+$-Ray Repeated-Squaring Orbit (`zeroRay_orbit_exact_iterSq`)**:
    When `leftSlope0 g ≤ 0`, `g^{2^d}` collapses `zeroRayPoint n` to depth `n + 2^d * (-leftSlope0 g)`! -/
theorem zeroRay_orbit_exact_iterSq (g : FWord) (hle : leftSlope0 g ≤ 0)
    (n : Nat) (hn : zeroRayThresh g ≤ n) (d : Nat) :
    evalWord (iterSqWord g d) (zeroRayPoint n) =
      zeroRayPoint (n + 2 ^ d * (-leftSlope0 g).toNat) := by
  rw [evalWord_iterSqWord_eq_pow]
  exact zeroRay_orbit_exact_pow g hle n hn (2 ^ d)

/-- **Theorem 2.4 (`nonzero_leftSlope0_neg_escape`) — Negative $0^+$-Slope Monotone Escape**:
    If `leftSlope0 g < 0` (the dominant closed-UTLC regime observed empirically!), then:
    1. Leading-zero depth increases strictly monotonically at every iteration of `g`,
    2. For ANY compact interior cutoff `M` (`[2^{-M}, ∞)`) and ANY squaring depth `d` with `M < 2^d`,
       `g^{2^d}` drives EVERY `zeroRayPoint n` (`n ≥ zeroRayThresh g`) strictly into the
       infinitesimal boundary `(0, 2^{-M})` (`leadZeros > M`)! -/
theorem nonzero_leftSlope0_neg_escape (g : FWord) (hneg : leftSlope0 g < 0)
    (n : Nat) (hn : zeroRayThresh g ≤ n) :
    (∀ k : Nat,
      leadZeros (evalWord (powWord g k) (zeroRayPoint n)).stk <
      leadZeros (evalWord (powWord g (k + 1)) (zeroRayPoint n)).stk) ∧
    (∀ M d : Nat, M < 2 ^ d →
      M < leadZeros (evalWord (iterSqWord g d) (zeroRayPoint n)).stk) := by
  have hle : leftSlope0 g ≤ 0 := by omega
  have hge1 : 1 ≤ (-leftSlope0 g).toNat := by omega
  refine ⟨fun k => ?_, fun M d hd => ?_⟩
  · rw [zeroRay_orbit_exact_pow g hle n hn k,
        zeroRay_orbit_exact_pow g hle n hn (k + 1)]
    simp only [zeroRayPoint, leadZeros_replicate_false, Nat.succ_mul]
    omega
  · rw [zeroRay_orbit_exact_iterSq g hle n hn d]
    simp only [zeroRayPoint, leadZeros_replicate_false]
    have hmul : 2 ^ d ≤ 2 ^ d * (-leftSlope0 g).toNat := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- **Theorem 2.5 (`nonzero_leftSlope0_pos_escape`) — Positive $0^+$-Slope Preimage Escape**:
    If `0 < leftSlope0 g`, then `leftSlope0 (invWord g) < 0`, so `(g^{2^d})^{-1}` drives EVERY
    `zeroRayPoint n` (`n ≥ zeroRayThresh (invWord g)`) monotonically into `(0, 2^{-M})` once `M < 2^d`! -/
theorem nonzero_leftSlope0_pos_escape (g : FWord) (hpos : 0 < leftSlope0 g)
    (n : Nat) (hn : zeroRayThresh (invWord g) ≤ n) :
    (∀ k : Nat,
      leadZeros (evalWord (powWord (invWord g) k) (zeroRayPoint n)).stk <
      leadZeros (evalWord (powWord (invWord g) (k + 1)) (zeroRayPoint n)).stk) ∧
    (∀ M d : Nat, M < 2 ^ d →
      M < leadZeros (evalWord (invWord (iterSqWord g d)) (zeroRayPoint n)).stk) := by
  have hneg : leftSlope0 (invWord g) < 0 := by rw [leftSlope0_inv]; omega
  have hbase := nonzero_leftSlope0_neg_escape (invWord g) hneg n hn
  refine ⟨hbase.1, fun M d hd => ?_⟩
  rw [evalWord_inv_iterSqWord_eq_pow_inv, ← evalWord_iterSqWord_eq_pow]
  exact hbase.2 M d hd

/-- **Theorem 2.6 (`nonzero_drift_escape_theorem`) — Master Non-Zero Drift Escape Theorem**:
    For ANY Thompson-$F$ element `g` with strictly non-zero Kirchhoff drift `ab g ≠ (0, 0)`
    (either `leftSlope0 g ≠ 0` OR `rightShiftInf g ≠ 0`), repeated squaring `g^{2^d}` MUST
    escape EVERY bounded compact interior window `[2^{-M}, B]` along either its forward or
    inverse-preimage boundary orbits once `max M B < 2 ^ d`! -/
theorem nonzero_drift_escape_theorem (g : FWord) (hneq : ab g ≠ (0, 0)) :
    (∀ M B d : Nat, max M B < 2 ^ d →
      (∀ s stk hcan, tailThresh g ≤ s → B < (evalWord (iterSqWord g d) ⟨s, stk, hcan⟩).slot) ∨
      (∀ s stk hcan, tailThresh (invWord g) ≤ s → B < (evalWord (invWord (iterSqWord g d)) ⟨s, stk, hcan⟩).slot) ∨
      (∀ n, zeroRayThresh g ≤ n → M < leadZeros (evalWord (iterSqWord g d) (zeroRayPoint n)).stk) ∨
      (∀ n, zeroRayThresh (invWord g) ≤ n → M < leadZeros (evalWord (invWord (iterSqWord g d)) (zeroRayPoint n)).stk)) := by
  intro M B d hd
  have hM : M < 2 ^ d := Nat.lt_of_le_of_lt (Nat.le_max_left M B) hd
  have hB : B < 2 ^ d := Nat.lt_of_le_of_lt (Nat.le_max_right M B) hd
  by_cases hsh : rightShiftInf g ≠ 0
  · rcases nonzero_tail_shift_window_escape_dichotomy g hsh with h1 | h2
    · exact Or.inl (fun s stk hcan hs => h1 s stk hcan hs B d hB)
    · exact Or.inr (Or.inl (fun s stk hcan hs => h2 s stk hcan hs B d hB))
  · have ha0 : leftSlope0 g ≠ 0 := by
      intro hz
      apply hneq
      exact Prod.ext hz (by simp only [ab]; omega)
    by_cases hneg : leftSlope0 g < 0
    · exact Or.inr (Or.inr (Or.inl (fun n hn =>
        (nonzero_leftSlope0_neg_escape g hneg n hn).2 M d hM)))
    · have hpos : 0 < leftSlope0 g := by omega
      exact Or.inr (Or.inr (Or.inr (fun n hn =>
        (nonzero_leftSlope0_pos_escape g hpos n hn).2 M d hM)))

/-! ============================================================================
    PART 3 — Zero-Flux `[F, F]` Necessary Condition for Compact Interior
             Self-Resonance & Exact `BFLW` Reconvergent Transducer Law
    ============================================================================ -/

/-- Exact compact interior window `[2^{-M}, B]` support predicate:
    `w` acts as the identity near `0^+` (`zeroRayPoint n` for `n ≥ M`) AND
    near `∞` (all slots `s ≥ B`). -/
def SupportedInCompactWindow (M B : Nat) (w : FWord) : Prop :=
  (∀ n : Nat, M ≤ n → evalWord w (zeroRayPoint n) = zeroRayPoint n) ∧
  (∀ (s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk),
    B ≤ s → evalWord w ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩)

/-- **Theorem 3.1 (`compact_interior_support_implies_commutator`) — Zero-Flux Necessary Condition**:
    ANY Thompson-$F$ element `w` supported inside ANY fixed compact interior window `[2^{-M}, B]`
    MUST have zero Kirchhoff drift `ab w = (0, 0)`, i.e. `w ∈ [F, F]`! -/
theorem compact_interior_support_implies_commutator {M B : Nat} {w : FWord}
    (hsupp : SupportedInCompactWindow M B w) :
    InCommSubgroup w := by
  let n := max M (zeroRayThresh w)
  have h1 := leftSlope0_semantic_explicit w n (Nat.le_max_right _ _)
  have h2 := hsupp.1 n (Nat.le_max_left _ _)
  rw [h1.2] at h2
  have hlz := congrArg (fun p : CanonPoint => leadZeros p.stk) h2
  simp only [zeroRayPoint, leadZeros_replicate_false] at hlz
  have ha0 : leftSlope0 w = 0 := by omega
  let s := max B (tailThresh w)
  have hs1 := rightShiftInf_semantic_all_stk w s [] rfl (Nat.le_max_right _ _)
  have hs2 := hsupp.2 s [] rfl (Nat.le_max_left _ _)
  rw [hs1.2] at hs2
  have hsl := congrArg CanonPoint.slot hs2
  simp only at hsl
  have hsh : rightShiftInf w = 0 := by omega
  exact Prod.ext ha0 hsh

/-- **Theorem 3.2 (`bounded_ab_under_squaring_implies_comm`)**:
    If `|ab(g^{2^d})|` remains uniformly bounded by ANY constant `K` across all squaring depths `d`,
    then `ab g = (0, 0)` (`g ∈ [F, F]`)! -/
theorem bounded_ab_under_squaring_implies_comm (g : FWord) (K : Nat)
    (hbnd : ∀ d : Nat,
      Int.natAbs (ab (iterSqWord g d)).1 ≤ K ∧
      Int.natAbs (ab (iterSqWord g d)).2 ≤ K) :
    InCommSubgroup g := by
  have hd : K < 2 ^ K := nat_lt_two_pow K
  have hK := hbnd K
  rw [ab_iterSqWord] at hK
  rcases hK with ⟨h1, h2⟩
  simp only [ab] at h1 h2
  have h1' : (2 ^ K) * Int.natAbs (leftSlope0 g) ≤ K := by
    simpa [Int.natAbs_mul] using h1
  have h2' : (2 ^ K) * Int.natAbs (rightShiftInf g) ≤ K := by
    simpa [Int.natAbs_mul] using h2
  have hz1 : Int.natAbs (leftSlope0 g) = 0 := by
    by_cases hne : Int.natAbs (leftSlope0 g) = 0
    · exact hne
    · have hge1 : 1 ≤ Int.natAbs (leftSlope0 g) := by omega
      have hmul : 2 ^ K ≤ 2 ^ K * Int.natAbs (leftSlope0 g) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hz2 : Int.natAbs (rightShiftInf g) = 0 := by
    by_cases hne : Int.natAbs (rightShiftInf g) = 0
    · exact hne
    · have hge1 : 1 ≤ Int.natAbs (rightShiftInf g) := by omega
      have hmul : 2 ^ K ≤ 2 ^ K * Int.natAbs (rightShiftInf g) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have ha0 : leftSlope0 g = 0 := Int.natAbs_eq_zero.mp hz1
  have hsh : rightShiftInf g = 0 := Int.natAbs_eq_zero.mp hz2
  exact Prod.ext ha0 hsh

/-- Persistent bounded-displacement interior resonance predicate for `g^{2^d}`:
    at EVERY squaring depth `d`, the $0^+$-ray depth displacement and right-tail slot displacement
    of `g^{2^d}` remain within fixed bounds `(M_bnd, B_bnd)`. -/
def PersistentBoundedDisplacement (M_bnd B_bnd : Nat) (g : FWord) : Prop :=
  ∀ d : Nat,
    (∃ n : Nat, zeroRayThresh (iterSqWord g d) ≤ n ∧
      Int.natAbs ((leadZeros (evalWord (iterSqWord g d) (zeroRayPoint n)).stk : Int) - (n : Int)) ≤ M_bnd) ∧
    (∃ s : Nat, tailThresh (iterSqWord g d) ≤ s ∧
      Int.natAbs (((evalWord (iterSqWord g d) ⟨s, [], rfl⟩).slot : Int) - (s : Int)) ≤ B_bnd)

/-- **Theorem 3.3 (`persistent_interior_resonance_requires_zero_flux`)**:
    Even WITHOUT assuming `g = id` outside `[2^{-M}, B]`, sustaining persistent bounded-displacement
    interior self-resonance under repeated squaring `g^{2^d}` NECESSARILY requires
    **zero net Kirchhoff drift `ab g = (0, 0)` (`g ∈ [F, F]`)**! -/
theorem persistent_interior_resonance_requires_zero_flux {M_bnd B_bnd : Nat} {g : FWord}
    (hres : PersistentBoundedDisplacement M_bnd B_bnd g) :
    InCommSubgroup g := by
  apply bounded_ab_under_squaring_implies_comm g (max M_bnd B_bnd)
  intro d
  rcases hres d with ⟨⟨n, hn, hM⟩, ⟨s, hs, hB⟩⟩
  have h0 := leftSlope0_semantic_explicit (iterSqWord g d) n hn
  rw [h0.2] at hM
  simp only [zeroRayPoint, leadZeros_replicate_false] at hM
  have hdiff0 : ((((n : Int) - leftSlope0 (iterSqWord g d)).toNat : Int) - (n : Int)) =
      -leftSlope0 (iterSqWord g d) := by omega
  rw [hdiff0, Int.natAbs_neg] at hM
  have h1 := rightShiftInf_semantic_all_stk (iterSqWord g d) s [] rfl hs
  rw [h1.2] at hB
  simp only at hB
  have hdiff1 : ((((s : Int) + rightShiftInf (iterSqWord g d)).toNat : Int) - (s : Int)) =
      rightShiftInf (iterSqWord g d) := by omega
  rw [hdiff1] at hB
  exact ⟨Nat.le_trans hM (Nat.le_max_left _ _), Nat.le_trans hB (Nat.le_max_right _ _)⟩

/-! ### 3.1 Exact `BFLW_QBF` Reconvergent Transducer Law `g_{i+1} = a_i ∘ g_i ∘ b_i ∘ g_i` -/

/-- One layer of a `BFLW_QBF`-style self-resonant reconvergent transducer: `a · g · b · g`. -/
def bflwStep (a b g : FWord) : FWord :=
  mulWord (mulWord a g) (mulWord b g)

/-- Iterated `d`-layer `BFLW` transducer tower with adapter schedule `(a_i, b_i)`. -/
def bflwTower (a b : Nat → FWord) (g0 : FWord) : Nat → FWord
  | 0 => g0
  | d + 1 => bflwStep (a d) (b d) (bflwTower a b g0 d)

/-- **Theorem 3.4 (`bflw_transducer_ab_law`)**:
    Exact abelianization recurrence across every `BFLW` reconvergent layer:
    `ab (a · g · b · g) = (a.1 + b.1 + 2*g.1, a.2 + b.2 + 2*g.2)`. -/
theorem bflw_transducer_ab_law (a b g : FWord) :
    ab (bflwStep a b g) =
      ((ab a).1 + (ab b).1 + 2 * (ab g).1, (ab a).2 + (ab b).2 + 2 * (ab g).2) := by
  simp only [bflwStep, ab, leftSlope0_mul, rightShiftInf_mul, Prod.mk.injEq]
  omega

/-- **Theorem 3.5 (`bflw_zero_flux_invariant`)**:
    If the base `g0` lies in `[F, F]` (`ab g0 = (0, 0)`) and every adapter pair `(a_i, b_i)`
    is Kirchhoff-balanced (`abAdd (ab (a i)) (ab (b i)) = (0, 0)`), then EVERY layer `g_d`
    stays strictly inside `[F, F]` (`ab (bflwTower a b g0 d) = (0, 0)`)! -/
theorem bflw_zero_flux_invariant (a b : Nat → FWord) (g0 : FWord)
    (hg0 : InCommSubgroup g0)
    (hadapt : ∀ i, abAdd (ab (a i)) (ab (b i)) = (0, 0)) :
    ∀ d : Nat, InCommSubgroup (bflwTower a b g0 d) := by
  intro d
  induction d with
  | zero => exact hg0
  | succ d ih =>
    unfold InCommSubgroup at ih ⊢
    simp only [bflwTower]
    rw [bflw_transducer_ab_law, ih]
    have ha := hadapt d
    simp only [abAdd, Prod.mk.injEq] at ha ⊢
    omega

/-- **Theorem 3.6 (`bflw_balanced_adapter_drift_exp`)**:
    With zero-flux adapter pairs (`ab(a_i) + ab(b_i) = (0, 0)`), ANY base drift `ab(g0)` amplifies
    exponentially as `2^d * ab(g0)` across `d` layers — explaining why non-zero drift blows up
    to `|a0| = 10^7..10^9` in closed UTLC! -/
theorem bflw_balanced_adapter_drift_exp (a b : Nat → FWord) (g0 : FWord)
    (hadapt : ∀ i, abAdd (ab (a i)) (ab (b i)) = (0, 0)) :
    ∀ d : Nat,
      ab (bflwTower a b g0 d) =
        (((2 ^ d : Nat) : Int) * (ab g0).1, ((2 ^ d : Nat) : Int) * (ab g0).2) := by
  intro d
  induction d with
  | zero =>
    simp [bflwTower]
  | succ d ih =>
    simp only [bflwTower]
    rw [bflw_transducer_ab_law, ih]
    have ha := hadapt d
    simp only [abAdd, Prod.mk.injEq] at ha ⊢
    have hpow : ((2 ^ (d + 1) : Nat) : Int) = 2 * ((2 ^ d : Nat) : Int) := by omega
    rw [hpow]
    constructor
    · rw [Int.mul_assoc]; omega
    · rw [Int.mul_assoc]; omega

/-- **Theorem 3.7 (`bflw_zero_flux_adapter_cost`)**:
    To produce an equal-depth `[F, F]` output `ab(a · g · b · g) = (0, 0)` from a drifting input `g`,
    the adapters `(a, b)` MUST supply exact compensating flux `ab(a) + ab(b) = (-2*(ab g).1, -2*(ab g).2)`. -/
theorem bflw_zero_flux_adapter_cost (a b g : FWord)
    (hzero : InCommSubgroup (bflwStep a b g)) :
    abAdd (ab a) (ab b) = (-2 * (ab g).1, -2 * (ab g).2) := by
  unfold InCommSubgroup at hzero
  rw [bflw_transducer_ab_law] at hzero
  simp only [abAdd, Prod.mk.injEq] at hzero ⊢
  omega

/-! ============================================================================
    PART 4 — Closed-Cut Kirchhoff Potential `Φ_K(v)` & Balanced-Cycle
             Polarity-Inversion Cost Theorem in S8S10
    ============================================================================ -/

/-- All 10 S8S10 interaction-net cell tags. -/
inductive LSTag10 where
  | lam | app | lapp | frc | nfrcPos | nfrcNeg | dupPos | dupNeg | eraPos | eraNeg
  deriving Repr, DecidableEq

/-- Principal (`p0`) and auxiliary (`p1, p2`) port slots. -/
inductive PortSlot where
  | p0 | p1 | p2
  deriving Repr, DecidableEq

/-- Exact S8S10 box-depth port offset: `lam.{p1, p2}` raise Kirchhoff potential by `+1`; all others `0`. -/
def cellPortOffset (tag : LSTag10) (slot : PortSlot) : Int :=
  match tag, slot with
  | .lam, .p1 => 1
  | .lam, .p2 => 1
  | _, _      => 0

/-- Internal box-depth delta crossing a cell from `sIn` to `sOut`. -/
def cellCrossingDelta (tag : LSTag10) (sIn sOut : PortSlot) : Int :=
  cellPortOffset tag sOut - cellPortOffset tag sIn

/-- Cell potential validity under Kirchhoff potential `Φ_K`. -/
def CellPotentialValid {C : Type} (phiK : C × PortSlot → Int) (tagOf : C → LSTag10) (c : C) : Prop :=
  ∀ s : PortSlot, phiK (c, s) = phiK (c, .p0) + cellPortOffset (tagOf c) s

/-- **Kirchhoff 0-Coboundary Law**: directed edge `u → v` carrying `w` obeys `rightShiftInf w = Φ_K v - Φ_K u`. -/
def KirchhoffEdge {P : Type} (phiK : P → Int) (u v : P) (w : FWord) : Prop :=
  rightShiftInf w = phiK v - phiK u

/-- Atomic step in an S8S10 interaction-net walk. -/
inductive NetWalkStep (C : Type) where
  | wire (u v : C × PortSlot) (w : FWord)
  | cross (c : C) (tag : LSTag10) (sIn sOut : PortSlot)

def NetWalkStep.src {C : Type} : NetWalkStep C → C × PortSlot
  | .wire u _ _ => u
  | .cross c _ sIn _ => (c, sIn)

def NetWalkStep.dst {C : Type} : NetWalkStep C → C × PortSlot
  | .wire _ v _ => v
  | .cross c _ _ sOut => (c, sOut)

def NetWalkStep.wireShift {C : Type} : NetWalkStep C → Int
  | .wire _ _ w => rightShiftInf w
  | .cross _ _ _ _ => 0

def NetWalkStep.wireWord {C : Type} : NetWalkStep C → FWord
  | .wire _ _ w => w
  | .cross _ _ _ _ => []

def NetWalkStep.lamCrossing {C : Type} : NetWalkStep C → Int
  | .wire _ _ _ => 0
  | .cross _ tag sIn sOut => cellCrossingDelta tag sIn sOut

inductive NetWalk {C : Type} : List (NetWalkStep C) → C × PortSlot → C × PortSlot → Prop where
  | nil (p : C × PortSlot) : NetWalk [] p p
  | cons {p q r : C × PortSlot} (st : NetWalkStep C) (rest : List (NetWalkStep C)) :
      st.src = p → st.dst = q → NetWalk rest q r → NetWalk (st :: rest) p r

def walkRightShift {C : Type} : List (NetWalkStep C) → Int
  | [] => 0
  | st :: rest => st.wireShift + walkRightShift rest

def walkLamCrossings {C : Type} : List (NetWalkStep C) → Int
  | [] => 0
  | st :: rest => st.lamCrossing + walkLamCrossings rest

/-- Composed Thompson-$F$ holonomy word around a walk. -/
def walkHolonomy {C : Type} : List (NetWalkStep C) → FWord
  | [] => []
  | st :: rest => mulWord st.wireWord (walkHolonomy rest)

theorem rightShiftInf_walkHolonomy {C : Type} (steps : List (NetWalkStep C)) :
    rightShiftInf (walkHolonomy steps) = walkRightShift steps := by
  induction steps with
  | nil => rfl
  | cons st rest ih =>
    simp only [walkHolonomy, rightShiftInf_mul, walkRightShift, ih]
    cases st <;> rfl

def WalkStepValid {C : Type} (phiK : C × PortSlot → Int) (tagOf : C → LSTag10) : NetWalkStep C → Prop
  | .wire u v w => KirchhoffEdge phiK u v w
  | .cross c tag _ _ => tag = tagOf c ∧ CellPotentialValid phiK tagOf c

/-- **Global Kirchhoff Walk Conservation (`kirchhoff_walk_conservation`)**:
    `walkRightShift steps + walkLamCrossings steps = Φ_K q - Φ_K p`. -/
theorem kirchhoff_walk_conservation {C : Type} (phiK : C × PortSlot → Int) (tagOf : C → LSTag10)
    {steps : List (NetWalkStep C)} {p q : C × PortSlot}
    (hw : NetWalk steps p q)
    (hv : ∀ st ∈ steps, WalkStepValid phiK tagOf st) :
    walkRightShift steps + walkLamCrossings steps = phiK q - phiK p := by
  induction hw with
  | nil p => simp [walkRightShift, walkLamCrossings]
  | @cons p m q st rest hsrc hdst _ ih =>
    have hst := hv st (by simp)
    have hih := ih (fun s hs => hv s (by simp [hs]))
    simp only [walkRightShift, walkLamCrossings]
    cases st with
    | wire u v w =>
      simp only [NetWalkStep.src, NetWalkStep.dst, NetWalkStep.wireShift, NetWalkStep.lamCrossing] at hsrc hdst hst ⊢
      unfold WalkStepValid KirchhoffEdge at hst
      subst hsrc; subst hdst; omega
    | cross c tag sIn sOut =>
      simp only [NetWalkStep.src, NetWalkStep.dst, NetWalkStep.wireShift, NetWalkStep.lamCrossing] at hsrc hdst hst ⊢
      rcases hst with ⟨htag, hcell⟩
      subst htag; subst hsrc; subst hdst
      have h1 := hcell sIn
      have h2 := hcell sOut
      unfold cellCrossingDelta
      omega

/-- **Kirchhoff Cycle Law (`kirchhoff_cycle_zero`)**:
    Around every closed cycle, `rightShiftInf (walkHolonomy steps) + walkLamCrossings steps = 0`. -/
theorem kirchhoff_cycle_zero {C : Type} (phiK : C × PortSlot → Int) (tagOf : C → LSTag10)
    {steps : List (NetWalkStep C)} {p : C × PortSlot}
    (hc : NetWalk steps p p)
    (hv : ∀ st ∈ steps, WalkStepValid phiK tagOf st) :
    rightShiftInf (walkHolonomy steps) + walkLamCrossings steps = 0 := by
  rw [rightShiftInf_walkHolonomy]
  have h := kirchhoff_walk_conservation phiK tagOf hc hv
  omega

/-- **Equal-Depth Edge Criterion (`kirchhoff_commutator_equal_depth`)**:
    Every live S8S10 edge carrying a `[F, F]` weight connects equal-potential ports `Φ_K u = Φ_K v`. -/
theorem kirchhoff_commutator_equal_depth {P : Type} (phiK : P → Int) (u v : P) (w : FWord)
    (hedge : KirchhoffEdge phiK u v w) (hcomm : InCommSubgroup w) :
    phiK u = phiK v := by
  unfold KirchhoffEdge at hedge
  have hsh : rightShiftInf w = 0 := by
    have := congrArg Prod.snd hcomm
    simpa [ab] using this
  omega

/-- **Theorem 4.1 (`kirchhoff_comm_cycle_balanced`) — Balanced-Cycle Criterion for `[F, F]`**:
    Any closed S8S10 cycle whose holonomy lies in `[F, F]` (`InCommSubgroup (walkHolonomy steps)`)
    MUST be **Kirchhoff-balanced**: exact zero net `lam`-box crossings (`walkLamCrossings steps = 0`)! -/
theorem kirchhoff_comm_cycle_balanced {C : Type} (phiK : C × PortSlot → Int) (tagOf : C → LSTag10)
    {steps : List (NetWalkStep C)} {p : C × PortSlot}
    (hc : NetWalk steps p p)
    (hv : ∀ st ∈ steps, WalkStepValid phiK tagOf st)
    (hcomm : InCommSubgroup (walkHolonomy steps)) :
    walkLamCrossings steps = 0 := by
  have hcyc := kirchhoff_cycle_zero phiK tagOf hc hv
  have hsh : rightShiftInf (walkHolonomy steps) = 0 := by
    have := congrArg Prod.snd hcomm
    simpa [ab] using this
  omega

/-- Directed boundary edge `(src, dst, w)` crossing a closed sub-net cut. -/
structure CutEdge (P : Type) where
  src : P
  dst : P
  w   : FWord

def sumAb : List FWord → Int × Int
  | [] => (0, 0)
  | w :: ws => abAdd (ab w) (sumAb ws)

def internalHalfEdges : List FWord → List FWord
  | [] => []
  | w :: ws => w :: invWord w :: internalHalfEdges ws

theorem ab_internal_cut_flux_zero (internalWires : List FWord) :
    sumAb (internalHalfEdges internalWires) = (0, 0) := by
  induction internalWires with
  | nil => rfl
  | cons w ws ih =>
    simp only [internalHalfEdges, sumAb, ih, ab_inv, abAdd, abNeg, Prod.mk.injEq]
    omega

def cutBoundaryRightShift {P : Type} : List (CutEdge P) → Int
  | [] => 0
  | e :: es => rightShiftInf e.w + cutBoundaryRightShift es

def cutBoundaryPotentialDrop {P : Type} (phiK : P → Int) : List (CutEdge P) → Int
  | [] => 0
  | e :: es => (phiK e.dst - phiK e.src) + cutBoundaryPotentialDrop phiK es

/-- **Theorem 4.2 (`kirchhoff_closed_cut_zero_flux`) — Multi-Port Closed-Cut Kirchhoff Law**:
    Across ANY closed sub-net cut with arbitrary internal wires `internalWires` and boundary
    edges `boundaryEdges` satisfying `KirchhoffEdge phiK`:
    1. Internal half-edge `ab` flux cancels identically to `(0, 0)`,
    2. Total boundary right-shift flux equals the exact Kirchhoff potential drop sum across the cut,
    3. If all boundary ports lie on an equipotential cut (`Φ_K e.src = Φ_K e.dst`), boundary right-shift flux is `0`! -/
theorem kirchhoff_closed_cut_zero_flux {P : Type} (phiK : P → Int)
    (internalWires : List FWord) (boundaryEdges : List (CutEdge P))
    (hvalid : ∀ e ∈ boundaryEdges, KirchhoffEdge phiK e.src e.dst e.w) :
    sumAb (internalHalfEdges internalWires) = (0, 0) ∧
    cutBoundaryRightShift boundaryEdges = cutBoundaryPotentialDrop phiK boundaryEdges ∧
    ((∀ e ∈ boundaryEdges, phiK e.src = phiK e.dst) → cutBoundaryRightShift boundaryEdges = 0) := by
  have hrel : cutBoundaryRightShift boundaryEdges = cutBoundaryPotentialDrop phiK boundaryEdges := by
    induction boundaryEdges with
    | nil => rfl
    | cons e es ih =>
      have he : KirchhoffEdge phiK e.src e.dst e.w := hvalid e (by simp)
      have hes := ih (fun x hx => hvalid x (by simp [hx]))
      unfold KirchhoffEdge at he
      simp only [cutBoundaryRightShift, cutBoundaryPotentialDrop, he, hes]
  refine ⟨ab_internal_cut_flux_zero internalWires, hrel, fun heq => ?_⟩
  rw [hrel]
  clear hrel hvalid
  induction boundaryEdges with
  | nil => rfl
  | cons e es ih =>
    have he := heq e (by simp)
    have hes := ih (fun x hx => heq x (by simp [hx]))
    simp only [cutBoundaryPotentialDrop, he, hes]
    omega

/-! ### 4.1 Exact Generator-Balance & Index-Separation Lower Bounds for `[F, F] \ {1}` -/

def posGenCount : FWord → Nat
  | [] => 0
  | g :: gs => (if g.inv = false then 1 else 0) + posGenCount gs

def negGenCount : FWord → Nat
  | [] => 0
  | g :: gs => (if g.inv = true then 1 else 0) + negGenCount gs

def posIdxPosCount : FWord → Nat
  | [] => 0
  | g :: gs => (if g.m ≠ 0 ∧ g.inv = false then 1 else 0) + posIdxPosCount gs

def posIdxNegCount : FWord → Nat
  | [] => 0
  | g :: gs => (if g.m ≠ 0 ∧ g.inv = true then 1 else 0) + posIdxNegCount gs

def AllZeroIndex (w : FWord) : Prop :=
  ∀ g ∈ w, g.m = 0

def InFPlus (w : FWord) : Prop :=
  ∀ g ∈ w, g.inv = false

theorem rightShiftInf_eq_pos_sub_neg (w : FWord) :
    rightShiftInf w = (posGenCount w : Int) - (negGenCount w : Int) := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨m, inv⟩
    cases inv <;> simp [rightShiftInf, genRightShiftInf, posGenCount, negGenCount, ih] <;> omega

theorem rightShiftInf_sub_leftSlope0_eq_posIdx_balance (w : FWord) :
    rightShiftInf w - leftSlope0 w = (posIdxPosCount w : Int) - (posIdxNegCount w : Int) := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨m, inv⟩
    by_cases hm : m = 0
    · subst hm
      cases inv <;> simp [rightShiftInf, leftSlope0, genRightShiftInf, genLeftSlope0,
        posIdxPosCount, posIdxNegCount] <;> omega
    · cases inv <;> simp [rightShiftInf, leftSlope0, genRightShiftInf, genLeftSlope0,
        posIdxPosCount, posIdxNegCount, hm] <;> omega

theorem length_eq_pos_add_neg (w : FWord) :
    w.length = posGenCount w + negGenCount w := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨m, inv⟩
    cases inv <;> simp [posGenCount, negGenCount, ih] <;> omega

theorem posIdx_zero_implies_allZeroIndex {w : FWord}
    (hp : posIdxPosCount w = 0) (hn : posIdxNegCount w = 0) :
    AllZeroIndex w := by
  induction w with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
    rcases g with ⟨m, inv⟩
    intro x hx
    simp only [List.mem_cons] at hx
    by_cases hm : m = 0
    · rcases hx with rfl | hmem
      · exact hm
      · simp only [posIdxPosCount, posIdxNegCount, hm, ne_eq, not_true_eq_false, false_and,
          ↓reduceIte, Nat.zero_add] at hp hn
        exact ih hp hn x hmem
    · cases inv
      · simp only [posIdxPosCount, hm, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hp
        omega
      · simp only [posIdxNegCount, hm, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hn
        omega

/-- Signed power of $x_0$: `x0SignedPower k` is $x_0^k$ for `k ≥ 0` and $x_0^{-|k|}$ for `k < 0`. -/
def x0SignedPower (k : Int) : FWord :=
  if 0 ≤ k then List.replicate k.toNat (genPos 0)
  else List.replicate (-k).toNat (genNeg 0)

theorem evalWord_x0SignedPower_step_fwd (k : Int) (p : CanonPoint) :
    evalWord (x0SignedPower k) (evalStepFwd 0 p) = evalWord (x0SignedPower (k + 1)) p := by
  by_cases hk : 0 ≤ k
  · have hk1 : 0 ≤ k + 1 := by omega
    have hnat : (k + 1).toNat = k.toNat + 1 := by omega
    simp only [x0SignedPower, hk, hk1, ↓reduceIte, hnat, List.replicate_succ, evalWord,
      evalGen, genPos, Bool.false_eq_true]
  · have hneg : k < 0 := by omega
    by_cases hk1 : k + 1 = 0
    · have hk_eq : k = -1 := by omega
      subst hk_eq
      simp only [x0SignedPower, Int.reduceNeg, Int.reduceLE, ↓reduceIte, Int.neg_neg,
        Int.toNat_one, List.replicate_one, evalWord, evalGen, genNeg,
        Int.add_left_neg, Int.le_refl, Int.toNat_zero, List.replicate_zero]
      exact evalStepBwd_evalStepFwd 0 p
    · have hle : ¬ 0 ≤ k + 1 := by omega
      have hnat : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      simp only [x0SignedPower, hk, hle, ↓reduceIte, hnat, List.replicate_succ, evalWord,
        evalGen, genNeg, evalStepBwd_evalStepFwd]

theorem evalWord_x0SignedPower_step_bwd (k : Int) (p : CanonPoint) :
    evalWord (x0SignedPower k) (evalStepBwd 0 p) = evalWord (x0SignedPower (k - 1)) p := by
  have h := evalWord_x0SignedPower_step_fwd (k - 1) (evalStepBwd 0 p)
  rw [evalStepFwd_evalStepBwd] at h
  have hsub : k - 1 + 1 = k := by omega
  rw [hsub] at h
  exact h.symm

/-- Every all-zero-index word `w` (`∀ g ∈ w, g.m = 0`) is semantically equal to `x_0^{leftSlope0 w}`! -/
theorem allZeroIndex_semEq_x0SignedPower {w : FWord} (hz : AllZeroIndex w) :
    SemEq w (x0SignedPower (leftSlope0 w)) := by
  induction w with
  | nil =>
    intro p; rfl
  | cons g gs ih =>
    have hgm : g.m = 0 := hz g (by simp)
    have hgs : AllZeroIndex gs := fun x hx => hz x (by simp [hx])
    intro p
    rcases g with ⟨m, inv⟩
    simp only at hgm
    subst hgm
    cases inv
    · simp only [evalWord, evalGen, Bool.false_eq_true, ↓reduceIte, leftSlope0, genLeftSlope0]
      rw [ih hgs (evalStepFwd 0 p), evalWord_x0SignedPower_step_fwd]
      have hcomm : leftSlope0 gs + 1 = 1 + leftSlope0 gs := by omega
      rw [hcomm]
    · simp only [evalWord, evalGen, ↓reduceIte, leftSlope0, genLeftSlope0]
      rw [ih hgs (evalStepBwd 0 p), evalWord_x0SignedPower_step_bwd]
      have hcomm : leftSlope0 gs - 1 = -1 + leftSlope0 gs := by omega
      rw [hcomm]

/-- **All-Zero-Index Commutator Collapse (`allZeroIndex_comm_trivial`)**:
    If `w` uses only `x_0^{±1}` (no shifted generators `x_m` with `m ≥ 1`), then `w ∈ [F, F] → w =_{sem} id`! -/
theorem allZeroIndex_comm_trivial {w : FWord} (hz : AllZeroIndex w) (hcomm : InCommSubgroup w) :
    SemEq w [] := by
  have h0 : leftSlope0 w = 0 := by
    have := congrArg Prod.fst hcomm
    simpa [ab] using this
  intro p
  rw [allZeroIndex_semEq_x0SignedPower hz p, h0]
  rfl

/-- **Positive-Monoid Commutator Collapse (`fplus_comm_trivial`)**:
    If `InFPlus w` (`negGenCount w = 0`), then `w ∈ [F, F] → w =_{sem} id`! -/
theorem fplus_comm_trivial {w : FWord} (hfp : InFPlus w) (hcomm : InCommSubgroup w) :
    SemEq w [] := by
  have hneg0 : negGenCount w = 0 := by
    have aux : ∀ u : FWord, InFPlus u → negGenCount u = 0 := by
      intro u hu
      induction u with
      | nil => rfl
      | cons g gs ih =>
        have hg : g.inv = false := hu g (by simp)
        have hgs : InFPlus gs := fun x hx => hu x (by simp [hx])
        simp [negGenCount, hg, ih hgs]
    exact aux w hfp
  have hsh : rightShiftInf w = 0 := by
    have := congrArg Prod.snd hcomm
    simpa [ab] using this
  have hbal := rightShiftInf_eq_pos_sub_neg w
  have hlen := length_eq_pos_add_neg w
  have hlen0 : w.length = 0 := by omega
  cases w with
  | nil => exact semEq_refl []
  | cons _ _ => simp at hlen0

/-- **Theorem 4.3 (`nontrivial_comm_structural_lower_bound`)**:
    ANY non-trivial `[F, F]` element (`ab w = (0, 0) ∧ ¬ SemEq w []`) MUST satisfy ALL of:
    1. `posGenCount w = negGenCount w` and `1 ≤ posGenCount w` and `1 ≤ negGenCount w`,
    2. `posIdxPosCount w = posIdxNegCount w` and `1 ≤ posIdxPosCount w` and `1 ≤ posIdxNegCount w`,
    3. `2 ≤ w.length`! -/
theorem nontrivial_comm_structural_lower_bound {w : FWord}
    (hcomm : InCommSubgroup w) (hne : ¬ SemEq w []) :
    posGenCount w = negGenCount w ∧
    1 ≤ posGenCount w ∧
    1 ≤ negGenCount w ∧
    posIdxPosCount w = posIdxNegCount w ∧
    1 ≤ posIdxPosCount w ∧
    1 ≤ posIdxNegCount w ∧
    2 ≤ w.length := by
  have ha0 : leftSlope0 w = 0 := by
    have := congrArg Prod.fst hcomm; simpa [ab] using this
  have hsh : rightShiftInf w = 0 := by
    have := congrArg Prod.snd hcomm; simpa [ab] using this
  have hbal := rightShiftInf_eq_pos_sub_neg w
  have hidx := rightShiftInf_sub_leftSlope0_eq_posIdx_balance w
  have hlen := length_eq_pos_add_neg w
  have hpeq : posGenCount w = negGenCount w := by omega
  have hieq : posIdxPosCount w = posIdxNegCount w := by omega
  have hipos : 1 ≤ posIdxPosCount w := by
    by_cases h0 : posIdxPosCount w = 0
    · have hn0 : posIdxNegCount w = 0 := by omega
      exact absurd (allZeroIndex_comm_trivial (posIdx_zero_implies_allZeroIndex h0 hn0) hcomm) hne
    · omega
  have hpos_ge : posIdxPosCount w ≤ posGenCount w := by
    have aux : ∀ u : FWord, posIdxPosCount u ≤ posGenCount u := by
      intro u
      induction u with
      | nil => simp [posIdxPosCount, posGenCount]
      | cons g gs ih =>
        rcases g with ⟨m, inv⟩
        by_cases hm : m = 0
        · cases inv <;> simp [posIdxPosCount, posGenCount, hm] <;> omega
        · cases inv <;> simp [posIdxPosCount, posGenCount, hm] <;> omega
    exact aux w
  refine ⟨hpeq, by omega, by omega, hieq, hipos, by omega, by omega⟩

/-! ### 4.2 Exact S8S10 Operational Derivation & Balanced-Cycle Polarity-Inversion Cost Theorem -/

/-- Compile-time positive variable chain `x_0^cnt`. -/
def x0Chain (cnt : Nat) : FWord := List.replicate cnt (genPos 0)

/-- `del0 = [x_0^{-1}]` injected by S8S10 `lam >< app` (`beta`). -/
def del0 : FWord := [genNeg 0]

/-- Exact S8S10 operational wire-weight derivation tree, recording every rule family
    that synthesizes wire weights from compiled closed-UTLC nets:
    - `id`: identity wire `[]` (erasers / zero-depth wires),
    - `compileVar cnt`: compile-time variable crossing `cnt` `lam`-boxes (`x_0^cnt`),
    - `mul d1 d2`: wire splicing (`dup_ann`, `dup_comm`, `dup_app`, `dup_lapp`, transparent DC),
    - `lift d k`: positive box-lifting (`lam >< dupNeg` or `beta` Case B lifting by `k ≥ 1`),
    - `inv d`: polarity inversion (`dupPos >< app` / `beta` arg-reversal `invWord`),
    - `betaCaseA d`: `lam >< app` (`beta` PH Case A: `del0 · w`),
    - `betaCaseB d`: `lam >< app` (`beta` PH Case B: `lift(w, 1) · del0`). -/
inductive S8S10WireDeriv where
  | id
  | compileVar (cnt : Nat)
  | mul (d1 d2 : S8S10WireDeriv)
  | lift (d : S8S10WireDeriv) (k : Nat)
  | inv (d : S8S10WireDeriv)
  | betaCaseA (d : S8S10WireDeriv)
  | betaCaseB (d : S8S10WireDeriv)
  deriving Repr

/-- Evaluated Thompson-$F$ word of an S8S10 wire derivation. -/
def S8S10WireDeriv.word : S8S10WireDeriv → FWord
  | .id => []
  | .compileVar cnt => x0Chain cnt
  | .mul d1 d2 => mulWord d1.word d2.word
  | .lift d k => liftWord d.word k
  | .inv d => invWord d.word
  | .betaCaseA d => mulWord del0 d.word
  | .betaCaseB d => mulWord (liftWord d.word 1) del0

/-- Count of `lam >< app` (`beta`) steps in a derivation. -/
def S8S10WireDeriv.betaSteps : S8S10WireDeriv → Nat
  | .id => 0
  | .compileVar _ => 0
  | .mul d1 d2 => d1.betaSteps + d2.betaSteps
  | .lift d _ => d.betaSteps
  | .inv d => d.betaSteps
  | .betaCaseA d => 1 + d.betaSteps
  | .betaCaseB d => 1 + d.betaSteps

/-- Count of polarity-inversion (`invWord` via `dupPos >< app` / `beta` arg-reversal) steps. -/
def S8S10WireDeriv.invSteps : S8S10WireDeriv → Nat
  | .id => 0
  | .compileVar _ => 0
  | .mul d1 d2 => d1.invSteps + d2.invSteps
  | .lift d _ => d.invSteps
  | .inv d => 1 + d.invSteps
  | .betaCaseA d => d.invSteps
  | .betaCaseB d => d.invSteps

/-- Total polarity-inverting S8S10 steps (`beta` + `dupPos >< app` / `inv`). -/
def S8S10WireDeriv.polInvertSteps (D : S8S10WireDeriv) : Nat :=
  D.betaSteps + D.invSteps

/-- Count of strictly positive slot-lifting (`k ≥ 1`) steps (`lam >< dupNeg` or `beta` Case B). -/
def S8S10WireDeriv.liftSteps : S8S10WireDeriv → Nat
  | .id => 0
  | .compileVar _ => 0
  | .mul d1 d2 => d1.liftSteps + d2.liftSteps
  | .lift d k => (if 0 < k then 1 else 0) + d.liftSteps
  | .inv d => d.liftSteps
  | .betaCaseA d => d.liftSteps
  | .betaCaseB d => 1 + d.liftSteps

/-- Count of positive `lam`-crossing compile-time variable sources (`cnt ≥ 1`). -/
def S8S10WireDeriv.varPosSteps : S8S10WireDeriv → Nat
  | .id => 0
  | .compileVar cnt => if 0 < cnt then 1 else 0
  | .mul d1 d2 => d1.varPosSteps + d2.varPosSteps
  | .lift d _ => d.varPosSteps
  | .inv d => d.varPosSteps
  | .betaCaseA d => d.varPosSteps
  | .betaCaseB d => d.varPosSteps

theorem inFPlus_x0Chain (cnt : Nat) : InFPlus (x0Chain cnt) := by
  induction cnt with
  | zero => intro g hg; cases hg
  | succ n ih =>
    intro g hg
    simp only [x0Chain, List.replicate_succ, List.mem_cons] at hg
    rcases hg with rfl | hmem
    · rfl
    · exact ih g hmem

theorem allZeroIndex_x0Chain (cnt : Nat) : AllZeroIndex (x0Chain cnt) := by
  induction cnt with
  | zero => intro g hg; cases hg
  | succ n ih =>
    intro g hg
    simp only [x0Chain, List.replicate_succ, List.mem_cons] at hg
    rcases hg with rfl | hmem
    · rfl
    · exact ih g hmem

theorem deriv_zero_polInvert_inFPlus (D : S8S10WireDeriv) (h0 : D.polInvertSteps = 0) :
    InFPlus D.word := by
  induction D with
  | id => intro g hg; cases hg
  | compileVar cnt => exact inFPlus_x0Chain cnt
  | mul d1 d2 ih1 ih2 =>
    simp only [S8S10WireDeriv.polInvertSteps, S8S10WireDeriv.betaSteps,
      S8S10WireDeriv.invSteps] at h0
    have h1 := ih1 (by simp only [S8S10WireDeriv.polInvertSteps]; omega)
    have h2 := ih2 (by simp only [S8S10WireDeriv.polInvertSteps]; omega)
    intro g hg
    simp only [S8S10WireDeriv.word, mulWord, List.mem_append] at hg
    rcases hg with ha | hb
    · exact h1 g ha
    · exact h2 g hb
  | lift d k ih =>
    simp only [S8S10WireDeriv.polInvertSteps, S8S10WireDeriv.betaSteps,
      S8S10WireDeriv.invSteps] at h0
    have hd := ih (by simp only [S8S10WireDeriv.polInvertSteps]; omega)
    intro g hg
    simp only [S8S10WireDeriv.word, liftWord, List.mem_map] at hg
    rcases hg with ⟨g0, hm, rfl⟩
    exact hd g0 hm
  | inv d _ =>
    simp only [S8S10WireDeriv.polInvertSteps, S8S10WireDeriv.betaSteps,
      S8S10WireDeriv.invSteps] at h0
    omega
  | betaCaseA d _ =>
    simp only [S8S10WireDeriv.polInvertSteps, S8S10WireDeriv.betaSteps,
      S8S10WireDeriv.invSteps] at h0
    omega
  | betaCaseB d _ =>
    simp only [S8S10WireDeriv.polInvertSteps, S8S10WireDeriv.betaSteps,
      S8S10WireDeriv.invSteps] at h0
    omega

theorem deriv_zero_lift_allZeroIndex (D : S8S10WireDeriv) (h0 : D.liftSteps = 0) :
    AllZeroIndex D.word := by
  induction D with
  | id => intro g hg; cases hg
  | compileVar cnt => exact allZeroIndex_x0Chain cnt
  | mul d1 d2 ih1 ih2 =>
    simp only [S8S10WireDeriv.liftSteps] at h0
    have h1 := ih1 (by omega)
    have h2 := ih2 (by omega)
    intro g hg
    simp only [S8S10WireDeriv.word, mulWord, List.mem_append] at hg
    rcases hg with ha | hb
    · exact h1 g ha
    · exact h2 g hb
  | lift d k ih =>
    simp only [S8S10WireDeriv.liftSteps] at h0
    have hk : k = 0 := by
      by_cases hpos : 0 < k
      · simp [hpos] at h0
      · omega
    subst hk
    have hd := ih (by simp at h0; exact h0)
    intro g hg
    simp only [S8S10WireDeriv.word, liftWord, List.mem_map] at hg
    rcases hg with ⟨g0, hm, rfl⟩
    have hm0 := hd g0 hm
    simp [hm0]
  | inv d ih =>
    simp only [S8S10WireDeriv.liftSteps] at h0
    have hd := ih h0
    intro g hg
    simp only [S8S10WireDeriv.word, invWord, List.mem_map, List.mem_reverse] at hg
    rcases hg with ⟨g0, hm, rfl⟩
    exact hd g0 hm
  | betaCaseA d ih =>
    simp only [S8S10WireDeriv.liftSteps] at h0
    have hd := ih h0
    intro g hg
    simp only [S8S10WireDeriv.word, mulWord, del0, List.mem_append, List.mem_singleton] at hg
    rcases hg with rfl | hm
    · rfl
    · exact hd g hm
  | betaCaseB d _ =>
    simp only [S8S10WireDeriv.liftSteps] at h0
    omega

theorem deriv_zero_varPos_allZeroIndex_or_neg :
    ∀ D : S8S10WireDeriv, D.varPosSteps = 0 → D.invSteps = 0 →
      ∀ g ∈ D.word, g.inv = true := by
  intro D hv hi
  induction D with
  | id => intro g hg; cases hg
  | compileVar cnt =>
    simp only [S8S10WireDeriv.varPosSteps] at hv
    have hc : cnt = 0 := by
      by_cases h : 0 < cnt
      · simp [h] at hv
      · omega
    subst hc
    intro g hg; cases hg
  | mul d1 d2 ih1 ih2 =>
    simp only [S8S10WireDeriv.varPosSteps] at hv
    simp only [S8S10WireDeriv.invSteps] at hi
    intro g hg
    simp only [S8S10WireDeriv.word, mulWord, List.mem_append] at hg
    rcases hg with ha | hb
    · exact ih1 (by omega) (by omega) g ha
    · exact ih2 (by omega) (by omega) g hb
  | lift d k ih =>
    simp only [S8S10WireDeriv.varPosSteps] at hv
    simp only [S8S10WireDeriv.invSteps] at hi
    intro g hg
    simp only [S8S10WireDeriv.word, liftWord, List.mem_map] at hg
    rcases hg with ⟨g0, hm, rfl⟩
    exact ih hv hi g0 hm
  | inv d _ =>
    simp only [S8S10WireDeriv.invSteps] at hi
    omega
  | betaCaseA d ih =>
    simp only [S8S10WireDeriv.varPosSteps] at hv
    simp only [S8S10WireDeriv.invSteps] at hi
    intro g hg
    simp only [S8S10WireDeriv.word, mulWord, del0, List.mem_append, List.mem_singleton] at hg
    rcases hg with rfl | hm
    · rfl
    · exact ih hv hi g hm
  | betaCaseB d ih =>
    simp only [S8S10WireDeriv.varPosSteps] at hv
    simp only [S8S10WireDeriv.invSteps] at hi
    intro g hg
    simp only [S8S10WireDeriv.word, mulWord, del0, liftWord, List.mem_append,
      List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨g0, hm, rfl⟩ | rfl
    · exact ih hv hi g0 hm
    · rfl

/-- **Theorem 4.4 (`s8s10_nontrivial_comm_min_cost`) — Minimum S8S10 Step Cost for Non-Trivial `[F, F]`**:
    Creating ANY non-trivial `[F, F]` wire weight (`ab D.word = (0, 0) ∧ ¬ SemEq D.word []`)
    from an S8S10 derivation `D` NECESSARILY requires:
    1. `1 ≤ D.polInvertSteps` (at least 1 polarity-inverting `beta` or `dupPos >< app` / `inv` step),
    2. `1 ≤ D.liftSteps` (at least 1 slot-lifting `lam >< dupNeg` or `beta` Case B step),
    3. `1 ≤ D.varPosSteps + D.invSteps` (and if `D.invSteps = 0`, then BOTH `1 ≤ D.varPosSteps`
       AND `1 ≤ D.betaSteps`, so pure `beta` without `dupPos >< app` / `inv` requires a positive
       `lam`-crossing variable source)! -/
theorem s8s10_nontrivial_comm_min_cost (D : S8S10WireDeriv)
    (hcomm : InCommSubgroup D.word) (hne : ¬ SemEq D.word []) :
    1 ≤ D.polInvertSteps ∧
    1 ≤ D.liftSteps ∧
    (D.invSteps = 0 → 1 ≤ D.varPosSteps ∧ 1 ≤ D.betaSteps) := by
  have hpol : 1 ≤ D.polInvertSteps := by
    by_cases h0 : D.polInvertSteps = 0
    · exact absurd (fplus_comm_trivial (deriv_zero_polInvert_inFPlus D h0) hcomm) hne
    · omega
  have hlift : 1 ≤ D.liftSteps := by
    by_cases h0 : D.liftSteps = 0
    · exact absurd (allZeroIndex_comm_trivial (deriv_zero_lift_allZeroIndex D h0) hcomm) hne
    · omega
  refine ⟨hpol, hlift, fun hinv0 => ?_⟩
  have hbeta : 1 ≤ D.betaSteps := by
    unfold S8S10WireDeriv.polInvertSteps at hpol; omega
  have hvar : 1 ≤ D.varPosSteps := by
    by_cases hv0 : D.varPosSteps = 0
    · have hallNeg := deriv_zero_varPos_allZeroIndex_or_neg D hv0 hinv0
      have hpos0 : posGenCount D.word = 0 := by
        have aux : ∀ w : FWord, (∀ g ∈ w, g.inv = true) → posGenCount w = 0 := by
          intro w hw
          induction w with
          | nil => rfl
          | cons g gs ih =>
            have hg := hw g (by simp)
            simp [posGenCount, hg, ih (fun x hx => hw x (by simp [hx]))]
        exact aux D.word hallNeg
      have hlb := nontrivial_comm_structural_lower_bound hcomm hne
      omega
    · omega
  exact ⟨hvar, hbeta⟩

/-- **Theorem 4.5 (`s8s10_balanced_cycle_min_cost`) — Closed-Cut Kirchhoff & Balanced-Cycle Cost Theorem**:
    For ANY closed S8S10 net cycle `hc : NetWalk steps p p` whose holonomy `walkHolonomy steps`
    is derived by `D` (`D.word = walkHolonomy steps`) and is a non-trivial `[F, F]` element
    (`InCommSubgroup D.word ∧ ¬ SemEq D.word []`):
    1. The cycle is strictly Kirchhoff-balanced: `walkLamCrossings steps = 0` (equal `lam`-entries & exits),
    2. Every individual `[F, F]` edge connects equal-potential ports `Φ_K u = Φ_K v`,
    3. Synthesizing that cycle's holonomy requires at least `1` polarity-inverting S8S10 step
       (`beta` or `dupPos >< app` / `inv`), at least `1` slot-lifting step (`lam >< dupNeg` or `beta` Case B),
       and at least `2` shifted generators (`posIdxPosCount = posIdxNegCount ≥ 1`)! -/
theorem s8s10_balanced_cycle_min_cost {C : Type} (phiK : C × PortSlot → Int) (tagOf : C → LSTag10)
    {steps : List (NetWalkStep C)} {p : C × PortSlot}
    (hc : NetWalk steps p p)
    (hv : ∀ st ∈ steps, WalkStepValid phiK tagOf st)
    (D : S8S10WireDeriv) (hD : D.word = walkHolonomy steps)
    (hcomm : InCommSubgroup (walkHolonomy steps))
    (hne : ¬ SemEq (walkHolonomy steps) []) :
    walkLamCrossings steps = 0 ∧
    1 ≤ D.polInvertSteps ∧
    1 ≤ D.liftSteps ∧
    1 ≤ posIdxPosCount (walkHolonomy steps) ∧
    1 ≤ posIdxNegCount (walkHolonomy steps) := by
  have hbal := kirchhoff_comm_cycle_balanced phiK tagOf hc hv hcomm
  rw [← hD] at hcomm hne
  have hcost := s8s10_nontrivial_comm_min_cost D hcomm hne
  have hlb := nontrivial_comm_structural_lower_bound hcomm hne
  rw [hD] at hlb
  exact ⟨hbal, hcost.1, hcost.2.1, hlb.2.2.2.2.1, hlb.2.2.2.2.2.1⟩

/-- Total polarity-inverting steps summed over a list of independent S8S10 derivations. -/
def sumPolInvertSteps : List S8S10WireDeriv → Nat
  | [] => 0
  | d :: ds => d.polInvertSteps + sumPolInvertSteps ds

/-- Total slot-lifting steps summed over a list of independent S8S10 derivations. -/
def sumLiftSteps : List S8S10WireDeriv → Nat
  | [] => 0
  | d :: ds => d.liftSteps + sumLiftSteps ds

/-- **Theorem 4.6 (`s8s10_multi_layer_comm_cost`) — Additive Multi-Layer Cost Lower Bound**:
    Synthesizing `k` independent non-trivial `[F, F]` wires / balanced cycles via derivations `Ds`
    (`Ds.length = k`) requires at least `k` polarity-inverting S8S10 steps AND at least `k` lifting steps! -/
theorem s8s10_multi_layer_comm_cost (Ds : List S8S10WireDeriv)
    (hall : ∀ D ∈ Ds, InCommSubgroup D.word ∧ ¬ SemEq D.word []) :
    Ds.length ≤ sumPolInvertSteps Ds ∧ Ds.length ≤ sumLiftSteps Ds := by
  induction Ds with
  | nil => simp [sumPolInvertSteps, sumLiftSteps]
  | cons d ds ih =>
    have hd := hall d (by simp)
    have hc := s8s10_nontrivial_comm_min_cost d hd.1 hd.2
    have hrest := ih (fun x hx => hall x (by simp [hx]))
    simp only [List.length_cons, sumPolInvertSteps, sumLiftSteps]
    omega

/-- Exact minimal-cost S8S10 derivation of `x_1 · x_2^{-1}` (`polInvertSteps = 1`, `length = 2`)! -/
def minCostCommDeriv : S8S10WireDeriv :=
  .mul (.lift (.compileVar 1) 1) (.inv (.lift (.compileVar 1) 2))

/-- **Theorem 4.7 (`min_cost_nontrivial_comm_tight_witness`) — Exact Tightness of the Cost Lower Bound**:
    `minCostCommDeriv` produces `w = [x_1, x_2^{-1}]` with:
    - `InCommSubgroup w` (`ab w = (0, 0)`),
    - `¬ SemEq w []` (maps `(1, []) ↦ (2, []) ≠ (1, [])`),
    - `polInvertSteps = 1` (exact tightness of `1 ≤ D.polInvertSteps`!),
    - `w.length = 2` (exact tightness of `2 ≤ w.length`!)! -/
theorem min_cost_nontrivial_comm_tight_witness :
    InCommSubgroup minCostCommDeriv.word ∧
    ¬ SemEq minCostCommDeriv.word [] ∧
    minCostCommDeriv.polInvertSteps = 1 ∧
    minCostCommDeriv.word.length = 2 := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro hEq
  have hp := hEq ⟨1, [], rfl⟩
  have hval : evalWord minCostCommDeriv.word ⟨1, [], rfl⟩ = ⟨2, [false], rfl⟩ := rfl
  rw [hval] at hp
  have hsl := congrArg CanonPoint.slot hp
  simp only [evalWord_nil] at hsl
  omega

end S8S10.KirchhoffResonanceBarrier
