/-!
# Sprint 30 — Track 30H (`s8s10-cdd101` / Candidate 101):
# Dynamic Observable BK Quotient (`H / ~_{G,e}`) & Schedule-Independent History Garbage Collection
# (`DynamicObservableBKQuotient.lean`)

100% standalone Lean 4.24.0 (`Init`-only, zero Mathlib), zero-`sorry`, zero-`axiom`,
zero-`native_decide`, zero-warning, zero-stdout mechanization unifying the 5-level bookkeeping
information-compression hierarchy with conservative online History Garbage Collection:

1. **SECTION 0 — Self-Contained Thompson-$F^+$ / S8S10 History Algebra:**
   - Exact complemented-stream semantics `evalGen`, `evalWord`, `revWord`, `liftWord`, `repeatWord`.
   - Exact inverse laws (`evalWord_rev_left`, `evalWord_rev_right`), lift-shift laws (`evalWord_lift_lt`,
     `evalWord_lift_ge`), compact support `InF01Cpt`, disjoint-slot isolation
     (`theorem_lift_f01_disjoint_support`), and concrete compactly supported generators `a0F, b0F`.
   - Benchmark history families: `doubleConjCancel m` (`DoubleConj_m`), `rc2Shift k` (`RC2^k`),
     and `a0F` / `b0F` (`BIN_SEL_1` / `F_{(0,1)}^{cpt}` interior perturbations).

2. **PART 1 — The 5-Level BK Information-Compression Hierarchy:**
   - `(1) L1_FullHistory` (`L1_eq`: syntactic raw duplication word / rope DAG equality),
   - `(2) L2_GroupElem` (`L2_eq`: semantic Thompson-$F^+$ group element `g ∈ F`),
   - `(3) L3_OrbitPoint` (`L3_eq p`: action on base ray / probe point `g(p)`, canonically
     `baseProbe = (0, stream0)` representing `1/2` in `[0, 1]`; proved equivalent to
     `h1 · h2⁻¹ ∈ Stab(p)`),
   - `(4) L4_StabilizerCoset` (`L4_eq p I`: stabilizer coset / polarity-cone equivalence modulo
     `StabPt(I)`, canonically `I = UpRay 1`; proved to form a true equivalence relation and to
     preserve every `ANN`/`COMM` verdict against opposing targets in `I`),
   - `(5) L5_DynamicNetQuotient` (`L5_eq ReachObs`: `h1 ~_{G,e} h2` iff for every legal future
     observation context `C ∈ ReachObs(G, e)`, `IsAnn C h1 ↔ IsAnn C h2`).
   - Canonical `Setoid` instances, `Quotient` spaces, and exact quotient-factorization maps
     `proj_L1_to_L2`, `proj_L2_to_L3`, `proj_L3_to_L4`, `proj_L4_to_L5`, plus universality of
     `L5_DynamicNetQuotient` as the coarsest sound equivalence.

3. **PART 2 — Strict Refinement & Strict Separation Chain (`[机证]`):**
   - `theorem_5level_hierarchy_monotone`: `L1_eq → L2_eq → L3_eq → L4_eq → L5_eq`.
   - `theorem_strict_sep_L1_L2_doubleConj`: `L1 ⊊ L2` via `DoubleConj_m` (length `2^(m+2) - 2`,
     exponentially long conjugate-cancellation word collapsing to `[]` in `L2`).
   - `theorem_strict_sep_L2_L3_x1_and_RC2`: `L2 ⊊ L3` via `x_1` vs `id` on `[0, 1/2]` AND the
     infinite `RC2^k` shift family (`repeatWord [gX1] (2^k)`): pairwise distinct in `L2`, yet
     collapsing to a single orbit point `(0, stream0)` in `L3`.
   - `theorem_strict_sep_L3_L4_stabilizer_coset`: `L3 ⊊ L4` via `a0F` vs `[]` on `baseProbe`
     under `StabPt(UpRay 1)`: distinct orbit points yielding identical `ANN`/`COMM` outcome
     against every `UpRay 1` target.
   - `theorem_strict_sep_L4_L5_dead_fan_and_lifted_boundary`: `L4 ⊊ L5` via `[gX0, gX0]` vs `[]`
     (distinct stabilizer cosets in `L4`) becoming indistinguishable inside:
     (a) an `ERA`-dominated dead fan (`ReachObs = ∅`),
     (b) a polarity-isolated `Lifted-Boundary` box (`canMeetOpposingDup = false`), AND
     (c) a LIVE non-empty `Lifted-Boundary` box whose reachable observations are lifted into
         `UpRay 2` (`ReachObs ≠ ∅`, yet `[gX0, gX0] ~_{G,e} []`!).
   - `theorem_5level_strict_separation_master`: Single unified theorem packaging monotonicity and
     all four strict separations `L1 ⊊ L2 ⊊ L3 ⊊ L4 ⊊ L5`.

4. **PART 3 — Conservative Online Approximations & Schedule-Independent History GC (`[机证]`):**
   - Abstract `EdgeSummary` tracking: (a) reachable dyadic observation cone `cone`,
     (b) opposing-polarity fan mask (`canMeetDupPos`, `canMeetDupNeg`),
     (c) dead-suffix / `ERA`-dominance flag (`isDeadEdge`),
     (d) depth window `[dMin, dMax]`.
   - `theorem_conservative_history_gc_sound`: Unified soundness of `gcShrink` (handling
     `AgreeOn(h, shrink(h), EffectiveCone S)`, `isDeadEdge = true → []`, and
     `¬canMeetOpposingDup → []`), concrete online pruners (`pruneLeadingAboveMax`,
     `pruneBlocksOutsideWindow`, dead-prefix/suffix truncation), AND schedule-independent
     confluence + 100% exact `ANN`/`COMM` verdict preservation across ALL reduction schedules
     (`theorem_gc_preserves_confluence_and_verdicts`).
   - Inductive `ReachObs` over a concrete `LocalRewriteSystem`, proving:
     - `theorem_local_step_monotone_obs_set`: Every local S8S10 step only shrinks or preserves
       `ReachObs(G', e') ⊆ ReachObs(G, e)` along surviving edges (and pulls back along spliced
       edges);
     - `theorem_unobservable_history_permanently_dead`: Once a historical distinction becomes
       unobservable (`~_{G,e}`), NO future reduction schedule can EVER revive it;
     - Concrete 10-tag S8S10 component-step instantiation (`CompStep`) certifying schedule-independent
       invariance of `ERA`-dominance and unpaired-polarity masks.
   - `theorem_dead_fan_and_cone_gc_compression`: Quantitative History-GC compression master
     theorem unifying Track 27J `BoxBoundaryDichotomy` (`Lifted-Boundary` interior pruning),
     IN4IN lazy dead-fan elimination (`2^k → 0`), and `Pure-F+` stabilizer collapse
     (`DoubleConj_m`, `RC2^k`, and `UpRay 1` stabilizer quotient) under one mathematical framework.
-/

namespace S8S10.DynamicObservableBKQuotient

/-! ============================================================================
    SECTION 0 — Self-Contained Thompson-$F^+$ / S8S10 History Algebra
    ============================================================================ -/

/-- Complemented infinite dyadic stream point `(slot, bits)`.
    Slot `s : Nat` indexes the dyadic ray interval `[s, s+1)` and `bits : Nat → Bool`
    encodes the binary expansion inside `(s, s+1)`. -/
abbrev StreamPoint := Nat × (Nat → Bool)

/-- Canonical dyadic stream `0 · 1^∞` (representing `1/2` inside `(0, 1)`). -/
def stream0 : Nat → Bool
  | 0 => false
  | _ + 1 => true

/-- Canonical base probe point `p₀ = (0, 0 · 1^∞)` inside `[0, 1)`. -/
def baseProbe : StreamPoint := (0, stream0)

/-- Upper ray domain `UpRay d`: all stream points with slot `≥ d`. -/
def UpRay (d : Nat) (p : StreamPoint) : Prop := d ≤ p.1

/-- Elementary Thompson-$F$ generator `x_m^{+1}` (`inv = false`) or `x_m^{-1}` (`inv = true`). -/
structure Gen where
  m   : Nat
  inv : Bool
  deriving Repr, DecidableEq

/-- Invert a single generator. -/
def Gen.rev (g : Gen) : Gen := { g with inv := !g.inv }

/-- Raw bookkeeping history: a finite word of Thompson-$F^+$ generators (rope DAG flattening). -/
abbrev History := List Gen

/-- Exact complemented-stream action of `x_m^{+1}` (`inv = false`) and `x_m^{-1}` (`inv = true`). -/
def evalGen (g : Gen) (p : StreamPoint) : StreamPoint :=
  let s := p.1
  let f := p.2
  if !g.inv then
    if s < g.m then
      (s, f)
    else if s = g.m then
      if f 0 then
        (g.m + 1, fun n => f (n + 1))
      else
        (g.m, fun n => f (n + 1))
    else
      (s + 1, f)
  else
    if s < g.m then
      (s, f)
    else if s = g.m then
      (g.m, fun n => match n with | 0 => false | n + 1 => f n)
    else if s = g.m + 1 then
      (g.m, fun n => match n with | 0 => true | n + 1 => f n)
    else
      (s - 1, f)

/-- Diagrammatic (left-to-right) evaluation of a generator history. -/
def evalWord : History → StreamPoint → StreamPoint
  | [], p => p
  | g :: gs, p => evalWord gs (evalGen g p)

/-- History reversal / group inverse in Thompson's group $F$. -/
def revWord (w : History) : History :=
  (w.map Gen.rev).reverse

/-- Lift all generator indices upward by `d` slots (`Lift(w, d)`). -/
def liftWord (w : History) (d : Nat) : History :=
  w.map (fun g => { g with m := g.m + d })

/-- Repeat a history `t` times. -/
def repeatWord (w : History) : Nat → History
  | 0 => []
  | t + 1 => w ++ repeatWord w t

theorem repeatWord_length (w : History) (t : Nat) :
    (repeatWord w t).length = t * w.length := by
  induction t with
  | zero => simp [repeatWord]
  | succ t ih =>
    simp [repeatWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem liftWord_length (w : History) (d : Nat) :
    (liftWord w d).length = w.length := by
  simp [liftWord]

theorem evalWord_append (w1 w2 : History) (p : StreamPoint) :
    evalWord (w1 ++ w2) p = evalWord w2 (evalWord w1 p) := by
  induction w1 generalizing p with
  | nil => rfl
  | cons g gs ih => simp [evalWord, ih]

theorem evalGen_rev_left (g : Gen) (p : StreamPoint) :
    evalGen g.rev (evalGen g p) = p := by
  rcases g with ⟨m, inv⟩
  rcases p with ⟨s, f⟩
  cases inv
  · simp only [Gen.rev, evalGen, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : s < m
    · simp [hlt]
    · by_cases heq : s = m
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        cases hf0 : f 0
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
          refine Prod.ext rfl ?_
          funext n; cases n with
          | zero => exact hf0.symm
          | succ k => rfl
        · simp only [↓reduceIte, show ¬(s + 1 < s) by omega, show ¬(s + 1 = s) by omega]
          refine Prod.ext rfl ?_
          funext n; cases n with
          | zero => exact hf0.symm
          | succ k => rfl
      · simp [show ¬(s < m) by omega, show ¬(s = m) by omega,
              show ¬(s + 1 < m) by omega, show ¬(s + 1 = m) by omega]
  · simp only [Gen.rev, evalGen, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : s < m
    · simp [hlt]
    · by_cases heq : s = m
      · subst heq
        simp [Nat.lt_irrefl]
      · by_cases heq1 : s = m + 1
        · subst heq1
          simp [show ¬(m + 1 < m) by omega]
        · simp [show ¬(s < m) by omega, show ¬(s = m) by omega, show ¬(s = m + 1) by omega,
                show ¬(s - 1 < m) by omega, show ¬(s - 1 = m) by omega]
          omega

theorem evalGen_rev_right (g : Gen) (p : StreamPoint) :
    evalGen g (evalGen g.rev p) = p := by
  have h := evalGen_rev_left g.rev p
  rcases g with ⟨m, inv⟩
  cases inv <;> simpa [Gen.rev] using h

theorem evalWord_rev_left (w : History) (p : StreamPoint) :
    evalWord (revWord w) (evalWord w p) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [revWord, List.map_cons, List.reverse_cons, evalWord, evalWord_append]
    have h1 := ih (evalGen g p)
    rw [show (List.map Gen.rev gs).reverse = revWord gs from rfl, h1]
    exact evalGen_rev_left g p

theorem evalWord_rev_right (w : History) (p : StreamPoint) :
    evalWord w (evalWord (revWord w) p) = p := by
  induction w generalizing p with
  | nil => rfl
  | cons g gs ih =>
    simp only [revWord, List.map_cons, List.reverse_cons, evalWord, evalWord_append]
    rw [show (List.map Gen.rev gs).reverse = revWord gs from rfl]
    change evalWord gs (evalGen g (evalGen g.rev (evalWord (revWord gs) p))) = p
    rw [evalGen_rev_right, ih]

/-- Bijectivity characterization: `evalWord w p = q ↔ p = evalWord (revWord w) q`. -/
theorem evalWord_eq_iff_rev (w : History) (p q : StreamPoint) :
    evalWord w p = q ↔ p = evalWord (revWord w) q := by
  constructor
  · intro h
    rw [← h, evalWord_rev_left]
  · intro h
    rw [h, evalWord_rev_right]

/-- Compact support inside `(0, 1)`: fixes all slots `≥ 1` and maps slot `0` into slot `0`. -/
def InF01Cpt (w : History) : Prop :=
  (∀ s f, 1 ≤ s → evalWord w (s, f) = (s, f)) ∧
  (∀ f, (evalWord w (0, f)).1 = 0)

theorem evalGen_lift (g : Gen) (d : Nat) (p : StreamPoint) :
    evalGen { g with m := g.m + d } p =
      if p.1 < d then p
      else
        let r := evalGen g (p.1 - d, p.2)
        (r.1 + d, r.2) := by
  rcases g with ⟨m, inv⟩
  rcases p with ⟨s, f⟩
  by_cases hlt : s < d
  · simp only [hlt, ↓reduceIte, evalGen]
    cases inv <;> simp [show s < m + d by omega]
  · simp only [hlt, ↓reduceIte, evalGen]
    cases inv
    · simp only [Bool.not_false, ↓reduceIte]
      by_cases h1 : s < m + d
      · have h1' : s - d < m := by omega
        simp [h1, h1']; omega
      · by_cases h2 : s = m + d
        · subst h2
          simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_sub_cancel]
          cases f 0 <;> simp <;> omega
        · have h3' : ¬(s - d < m) ∧ ¬(s - d = m) := by omega
          simp [h1, h2, h3'.1, h3'.2]; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : s < m + d
      · have h1' : s - d < m := by omega
        simp [h1, h1']; omega
      · by_cases h2 : s = m + d
        · subst h2
          simp [Nat.lt_irrefl, Nat.add_sub_cancel]
        · by_cases h3 : s = m + d + 1
          · subst h3
            have hsub : m + d + 1 - d = m + 1 := by omega
            simp [show ¬(m + d + 1 < m + d) by omega, show ¬(m + 1 < m) by omega, hsub]
          · have h1' : ¬(s - d < m) := by omega
            have h2' : ¬(s - d = m) := by omega
            have h3' : ¬(s - d = m + 1) := by omega
            simp [h1, h2, h3, h1', h2', h3']; omega

theorem evalWord_lift_lt (w : History) (d : Nat) (s : Nat) (f : Nat → Bool) (hs : s < d) :
    evalWord (liftWord w d) (s, f) = (s, f) := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    simp only [liftWord, List.map_cons, evalWord]
    rw [evalGen_lift]
    simp only [hs, ↓reduceIte]
    exact ih

theorem evalWord_lift_ge (w : History) (d : Nat) (s : Nat) (f : Nat → Bool) :
    evalWord (liftWord w d) (s + d, f) =
      let r := evalWord w (s, f)
      (r.1 + d, r.2) := by
  induction w generalizing s f with
  | nil => rfl
  | cons g gs ih =>
    simp only [liftWord, List.map_cons, evalWord]
    rw [evalGen_lift]
    have hnotlt : ¬(s + d < d) := by omega
    simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel]
    exact ih (evalGen g (s, f)).1 (evalGen g (s, f)).2

theorem theorem_lift_f01_disjoint_support {w : History} (hw : InF01Cpt w) (d : Nat) :
    (∀ s f, s ≠ d → evalWord (liftWord w d) (s, f) = (s, f)) ∧
    (∀ f, evalWord (liftWord w d) (d, f) = (d, (evalWord w (0, f)).2)) := by
  constructor
  · intro s f hne
    by_cases hlt : s < d
    · exact evalWord_lift_lt w d s f hlt
    · have hs : s = (s - d) + d := by omega
      rw [hs, evalWord_lift_ge]
      have h1 : 1 ≤ s - d := by omega
      rw [hw.1 (s - d) f h1]
  · intro f
    have hge := evalWord_lift_ge w d 0 f
    simp only [Nat.zero_add] at hge
    rw [hge, hw.2 f]
    simp

/-- Concrete elementary generators `x_0, x_0⁻¹, x_1, x_1⁻¹`. -/
def gX0  : Gen := ⟨0, false⟩
def gX0i : Gen := ⟨0, true⟩
def gX1  : Gen := ⟨1, false⟩
def gX1i : Gen := ⟨1, true⟩

/-- Concrete compactly supported commutator elements `a0F, b0F ∈ F_{(0,1)}^{cpt}`. -/
def c01F : History := [gX0, gX1, gX0i, gX1i]
def a0F  : History := [gX0] ++ c01F ++ [gX0i]
def b0F  : History := [gX0, gX1] ++ c01F ++ [gX1i, gX0i]

private theorem c01F_fixes_ge2 (s : Nat) (f : Nat → Bool) (hs : 2 ≤ s) :
    evalWord c01F (s, f) = (s, f) := by
  simp only [c01F, evalWord, gX0, gX1, gX0i, gX1i, evalGen, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  simp only [show ¬(s < 0) by omega, show ¬(s = 0) by omega, ↓reduceIte]
  simp only [show ¬(s + 1 < 1) by omega, show ¬(s + 1 = 1) by omega, ↓reduceIte]
  simp only [show ¬(s + 1 + 1 < 0) by omega, show ¬(s + 1 + 1 = 0) by omega,
    show ¬(s + 1 + 1 = 1) by omega, ↓reduceIte]
  simp only [show ¬(s + 1 + 1 - 1 < 1) by omega, show ¬(s + 1 + 1 - 1 = 1) by omega,
    show ¬(s + 1 + 1 - 1 = 2) by omega, ↓reduceIte]
  exact Prod.ext (by omega) rfl

private theorem c01F_lt2_stays_lt2 (s : Nat) (f : Nat → Bool) (hs : s < 2) :
    (evalWord c01F (s, f)).1 < 2 := by
  have h1 : s = 0 ∨ s = 1 := by omega
  rcases h1 with rfl | rfl
  · simp only [c01F, evalWord, gX0, gX1, gX0i, gX1i, evalGen, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
    cases f 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · simp
    · cases f 1 <;> simp
  · simp only [c01F, evalWord, gX0, gX1, gX0i, gX1i, evalGen, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    simp

theorem theorem_a0F_in_F01Cpt : InF01Cpt a0F := by
  constructor
  · intro s f hs
    simp only [a0F, evalWord_append]
    have hstep1 : evalWord [gX0] (s, f) = (s + 1, f) := by
      simp [evalWord, evalGen, gX0, show ¬(s = 0) by omega]
    rw [hstep1, c01F_fixes_ge2 (s + 1) f (by omega)]
    simp only [evalWord, evalGen, gX0i, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show ¬(s + 1 < 0) by omega, show ¬(s + 1 = 0) by omega, show ¬(s + 1 = 1) by omega]
    exact Prod.ext (by omega) rfl
  · intro f
    simp only [a0F, evalWord_append]
    have hlt2 : (evalWord c01F (evalWord [gX0] (0, f))).1 < 2 := by
      have h1 : (evalWord [gX0] (0, f)).1 < 2 := by
        simp only [evalWord, evalGen, gX0, Bool.not_false, ↓reduceIte, Nat.lt_irrefl]
        cases f 0 <;> simp
      exact c01F_lt2_stays_lt2 _ _ h1
    rcases hp : evalWord c01F (evalWord [gX0] (0, f)) with ⟨r, rf⟩
    rw [hp] at hlt2
    have hr : r = 0 ∨ r = 1 := by omega
    rcases hr with rfl | rfl <;> simp [evalWord, evalGen, gX0i]

theorem theorem_a0F_moves_baseProbe : evalWord a0F baseProbe ≠ baseProbe := by
  intro h
  have hb : (evalWord a0F baseProbe).2 1 = baseProbe.2 1 := congrArg (fun p => p.2 1) h
  revert hb
  decide

/-! ### Benchmark History Families (`DoubleConj_m`, `RC2^k`) -/

/-- `DoubleConj_m` exponential mirror/conjugate cancellation word:
    - `doubleConjCancel 0 = [gX0, gX0i]` (length `2`),
    - `doubleConjCancel (m + 1) = [gX1] ++ doubleConjCancel m ++ doubleConjCancel m ++ [gX1i]`
      (exact length `2^(m + 2) - 2`, exponentially growing in `m`, yet semantically `id_F`!). -/
def doubleConjCancel : Nat → History
  | 0 => [gX0, gX0i]
  | m + 1 => [gX1] ++ doubleConjCancel m ++ doubleConjCancel m ++ [gX1i]

/-- Exact length formula: `(doubleConjCancel m).length + 2 = 2 ^ (m + 2)`. -/
theorem doubleConjCancel_length (m : Nat) :
    (doubleConjCancel m).length + 2 = 2 ^ (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [doubleConjCancel, List.length_append, List.length_singleton]
    have hpow : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by
      rw [show m + 1 + 2 = (m + 2) + 1 from by omega, Nat.pow_succ, Nat.mul_comm]
    omega

/-- Exact semantic collapse of `DoubleConj_m`: `evalWord (doubleConjCancel m) p = p` for ALL `p`. -/
theorem evalWord_doubleConjCancel (m : Nat) (p : StreamPoint) :
    evalWord (doubleConjCancel m) p = p := by
  induction m generalizing p with
  | zero =>
    simpa [doubleConjCancel, evalWord, gX0, gX0i] using evalGen_rev_left gX0 p
  | succ m ih =>
    simp only [doubleConjCancel, evalWord_append]
    rw [ih, ih]
    simpa [evalWord, gX1, gX1i] using evalGen_rev_left gX1 p

/-- `RC2^k` shifted power-of-2 history: `repeatWord [gX1] (2 ^ k)` of length `2^k`.
    Acts as a `2^k` shift on slots `≥ 2`, while fixing slot `0` (`[0, 1/2]`) and `baseProbe`! -/
def rc2Shift (k : Nat) : History :=
  repeatWord [gX1] (2 ^ k)

theorem rc2Shift_length (k : Nat) : (rc2Shift k).length = 2 ^ k := by
  simp [rc2Shift, repeatWord_length]

theorem evalWord_repeat_gX1_slot0 (t : Nat) (f : Nat → Bool) :
    evalWord (repeatWord [gX1] t) (0, f) = (0, f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [repeatWord, evalWord_append]
    have h1 : evalWord [gX1] (0, f) = (0, f) := by simp [evalWord, evalGen, gX1]
    rw [h1, ih]

theorem evalWord_repeat_gX1_ge2 (t s : Nat) (f : Nat → Bool) (hs : 2 ≤ s) :
    evalWord (repeatWord [gX1] t) (s, f) = (s + t, f) := by
  induction t generalizing s with
  | zero => simp [repeatWord, evalWord]
  | succ t ih =>
    simp only [repeatWord, evalWord_append]
    have h1 : evalWord [gX1] (s, f) = (s + 1, f) := by
      simp [evalWord, evalGen, gX1, show ¬(s < 1) by omega, show ¬(s = 1) by omega]
    rw [h1, ih (s + 1) (by omega)]
    exact Prod.ext (by omega) rfl

/-! ============================================================================
    PART 1 — The 5-Level BK Information-Compression Hierarchy
    ============================================================================ -/

/-- Exact binary `ANN`/`COMM` interaction verdict at a `dupPos >< dupNeg` collision. -/
inductive Verdict where
  | ANN  : Verdict
  | COMM : Verdict
  deriving DecidableEq, Repr

/-- An S8S10 future observation context `C` wrapping an edge `e`:
    `pre` is the history traversed before `e`, `post` is the history traversed after `e`,
    `pA` is the entry stream probe, and `pB` is the opposing-fan target point. -/
structure ObsCtx where
  pre  : History
  post : History
  pA   : StreamPoint
  pB   : StreamPoint

/-- Exact S8S10 `ANN` predicate: `C[h]` annihilates (`ANN`) iff `evalWord (pre ++ h ++ post) pA = pB`
    (otherwise it commutes, `COMM`). -/
def IsAnn (C : ObsCtx) (h : History) : Prop :=
  evalWord (C.pre ++ h ++ C.post) C.pA = C.pB

/-- Pullback of an observation context across a local wire splice `h ↦ u ++ h ++ v`. -/
def pullCtx (u v : History) (C : ObsCtx) : ObsCtx :=
  ⟨C.pre ++ u, v ++ C.post, C.pA, C.pB⟩

theorem isAnn_pullCtx (u v h : History) (C : ObsCtx) :
    IsAnn C (u ++ h ++ v) ↔ IsAnn (pullCtx u v C) h := by
  simp only [IsAnn, pullCtx, List.append_assoc]

/-- Exact effective probe/target factorization of `IsAnn`:
    `IsAnn C h ↔ evalWord h (evalWord C.pre C.pA) = evalWord (revWord C.post) C.pB`. -/
theorem isAnn_iff_effective_probe (C : ObsCtx) (h : History) :
    IsAnn C h ↔ evalWord h (evalWord C.pre C.pA) = evalWord (revWord C.post) C.pB := by
  simp only [IsAnn, evalWord_append]
  exact evalWord_eq_iff_rev C.post (evalWord h (evalWord C.pre C.pA)) C.pB

/-- Pointwise stabilizer `Stab(p)` of a probe point `p` in Thompson's group $F$. -/
def InPointStab (p : StreamPoint) (k : History) : Prop :=
  evalWord k p = p

/-- Pointwise stabilizer `StabPt(I)` of a dyadic cone / polarity region `I ⊆ StreamPoint`. -/
def InConeStab (I : StreamPoint → Prop) (k : History) : Prop :=
  ∀ q, I q → evalWord k q = q

/-- `InConeStab I` is a genuine subgroup of Thompson's group $F$ (closed under `[]`, `++`, `revWord`). -/
theorem inConeStab_nil (I : StreamPoint → Prop) : InConeStab I [] :=
  fun _ _ => rfl

theorem inConeStab_append {I : StreamPoint → Prop} {k1 k2 : History}
    (h1 : InConeStab I k1) (h2 : InConeStab I k2) : InConeStab I (k1 ++ k2) := by
  intro q hq
  rw [evalWord_append, h1 q hq, h2 q hq]

theorem inConeStab_rev {I : StreamPoint → Prop} {k : History}
    (hk : InConeStab I k) : InConeStab I (revWord k) := by
  intro q hq
  have h1 : evalWord k q = q := hk q hq
  calc evalWord (revWord k) q
      = evalWord (revWord k) (evalWord k q) := by rw [h1]
    _ = q := evalWord_rev_left k q

/-- Every compactly supported element `w ∈ F_{(0,1)}^{cpt}` lies in `StabPt(UpRay 1)`. -/
theorem inF01Cpt_in_upRay1_stab {w : History} (hw : InF01Cpt w) :
    InConeStab (UpRay 1) w := by
  rintro ⟨s, f⟩ hs
  exact hw.1 s f hs

/-! ### Definitions of the 5 Hierarchy Levels (`L1` through `L5`) -/

/-- **Level 1 (`L1_FullHistory`)**: Syntactic equality of raw duplication histories / rope words. -/
def L1_eq (h1 h2 : History) : Prop := h1 = h2

/-- **Level 2 (`L2_GroupElem`)**: Equality as semantic Thompson-$F^+$ group elements `g ∈ F`. -/
def L2_eq (h1 h2 : History) : Prop :=
  ∀ p : StreamPoint, evalWord h1 p = evalWord h2 p

/-- **Level 3 (`L3_OrbitPoint`)**: Equality of action on the base ray / probe point `p`
    (canonically `p = baseProbe = (0, 0 · 1^∞)`). -/
def L3_eq (p : StreamPoint) (h1 h2 : History) : Prop :=
  evalWord h1 p = evalWord h2 p

/-- Stabilizer characterization of `L3_eq`: `g₁(p) = g₂(p) ↔ g₁ · g₂⁻¹ ∈ Stab(p)`. -/
theorem L3_eq_iff_pointStab (p : StreamPoint) (h1 h2 : History) :
    L3_eq p h1 h2 ↔ InPointStab p (h1 ++ revWord h2) := by
  unfold L3_eq InPointStab
  rw [evalWord_append]
  constructor
  · intro h; rw [h, evalWord_rev_left]
  · intro h
    calc evalWord h1 p
        = evalWord h2 (evalWord (revWord h2) (evalWord h1 p)) := (evalWord_rev_right h2 _).symm
      _ = evalWord h2 p := by rw [h]

/-- **Level 4 (`L4_StabilizerCoset`)**: Stabilizer-coset / polarity-cone equivalence:
    `h₁` and `h₂` lie in the same `(Stab(p), StabPt(I))`-double coset, equivalently their orbit
    points `h₁(p)` and `h₂(p)` differ only by an element `k ∈ StabPt(I)` invisible to every
    opposing target in `I` (canonically `I = UpRay 1`). -/
def L4_eq (p : StreamPoint) (I : StreamPoint → Prop) (h1 h2 : History) : Prop :=
  ∃ k : History, InConeStab I k ∧ evalWord k (evalWord h1 p) = evalWord h2 p

/-- Double-coset characterization of `L4_eq`:
    `L4_eq p I h1 h2 ↔ ∃ k ∈ StabPt(I), h1 · k · h2⁻¹ ∈ Stab(p)`. -/
theorem L4_eq_iff_doubleCoset (p : StreamPoint) (I : StreamPoint → Prop) (h1 h2 : History) :
    L4_eq p I h1 h2 ↔ ∃ k : History, InConeStab I k ∧ InPointStab p (h1 ++ k ++ revWord h2) := by
  constructor
  · rintro ⟨k, hk, heq⟩
    refine ⟨k, hk, ?_⟩
    unfold InPointStab
    rw [evalWord_append, evalWord_append, heq, evalWord_rev_left]
  · rintro ⟨k, hk, hstab⟩
    refine ⟨k, hk, ?_⟩
    unfold InPointStab at hstab
    rw [evalWord_append, evalWord_append] at hstab
    calc evalWord k (evalWord h1 p)
        = evalWord h2 (evalWord (revWord h2) (evalWord k (evalWord h1 p))) :=
            (evalWord_rev_right h2 _).symm
      _ = evalWord h2 p := by rw [hstab]

/-- Key semantic property of `L4_StabilizerCoset`:
    Equivalent stabilizer cosets yield 100% IDENTICAL `ANN`/`COMM` outcomes against EVERY
    opposing target `q ∈ I`! -/
theorem L4_eq_preserves_cone_verdict {p : StreamPoint} {I : StreamPoint → Prop}
    {h1 h2 : History} (h4 : L4_eq p I h1 h2) (q : StreamPoint) (hq : I q) :
    evalWord h1 p = q ↔ evalWord h2 p = q := by
  rcases h4 with ⟨k, hk, heq⟩
  constructor
  · intro h1q
    rw [← heq, h1q, hk q hq]
  · intro h2q
    have hrev : InConeStab I (revWord k) := inConeStab_rev hk
    calc evalWord h1 p
        = evalWord (revWord k) (evalWord k (evalWord h1 p)) := (evalWord_rev_left k _).symm
      _ = evalWord (revWord k) q := by rw [heq, h2q]
      _ = q := hrev q hq

/-- **Level 5 (`L5_DynamicNetQuotient`)**: Dynamic Net-Relative Observable Quotient `~_{G,e}`:
    `h₁ ~_{G,e} h₂` iff for every legal future observation context `C ∈ ReachObs(G, e)`,
    `C[h₁]` and `C[h₂]` yield the identical `ANN`/`COMM` verdict. -/
def L5_eq (ReachObs : ObsCtx → Prop) (h1 h2 : History) : Prop :=
  ∀ C : ObsCtx, ReachObs C → (IsAnn C h1 ↔ IsAnn C h2)

/-- `L5_eq` is a true equivalence relation for any observation set `ReachObs`. -/
theorem L5_eq_refl (ReachObs : ObsCtx → Prop) (h : History) : L5_eq ReachObs h h :=
  fun _ _ => Iff.rfl

theorem L5_eq_symm {ReachObs : ObsCtx → Prop} {h1 h2 : History}
    (h : L5_eq ReachObs h1 h2) : L5_eq ReachObs h2 h1 :=
  fun C hC => (h C hC).symm

theorem L5_eq_trans {ReachObs : ObsCtx → Prop} {h1 h2 h3 : History}
    (h12 : L5_eq ReachObs h1 h2) (h23 : L5_eq ReachObs h2 h3) : L5_eq ReachObs h1 h3 :=
  fun C hC => (h12 C hC).trans (h23 C hC)

/-- Exact `Setoid` instances and concrete Quotient Spaces for all 5 levels. -/
def L1_setoid : Setoid History where
  r := L1_eq
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

def L2_setoid : Setoid History where
  r := L2_eq
  iseqv := ⟨fun _ _ => rfl, fun h p => (h p).symm, fun h1 h2 p => (h1 p).trans (h2 p)⟩

def L3_setoid (p : StreamPoint) : Setoid History where
  r := L3_eq p
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

def L4_setoid (p : StreamPoint) (I : StreamPoint → Prop) : Setoid History where
  r := L4_eq p I
  iseqv :=
    ⟨fun h => ⟨[], inConeStab_nil I, rfl⟩,
     fun ⟨k, hk, heq⟩ => ⟨revWord k, inConeStab_rev hk, by rw [← heq, evalWord_rev_left]⟩,
     fun ⟨k1, hk1, heq1⟩ ⟨k2, hk2, heq2⟩ =>
       ⟨k1 ++ k2, inConeStab_append hk1 hk2, by rw [evalWord_append, heq1, heq2]⟩⟩

def L5_setoid (ReachObs : ObsCtx → Prop) : Setoid History where
  r := L5_eq ReachObs
  iseqv := ⟨L5_eq_refl ReachObs, fun h => L5_eq_symm h, fun h1 h2 => L5_eq_trans h1 h2⟩

/-- The 5 concrete quotient spaces of Candidate 101's BK Information-Compression Hierarchy. -/
abbrev L1_FullHistory : Type := History
abbrev L2_GroupElem : Type := Quotient L2_setoid
abbrev L3_OrbitPoint (p : StreamPoint) : Type := Quotient (L3_setoid p)
abbrev L4_StabilizerCoset (p : StreamPoint) (I : StreamPoint → Prop) : Type :=
  Quotient (L4_setoid p I)
abbrev L5_DynamicNetQuotient (ReachObs : ObsCtx → Prop) : Type :=
  Quotient (L5_setoid ReachObs)

/-- A live observation set `ReachObs` is `(p, I)`-scoped iff every legal future observation
    in `ReachObs` enters edge `e` at probe `p` and targets an opposing point in cone `I`. -/
def ConeScopedObs (p : StreamPoint) (I : StreamPoint → Prop) (ReachObs : ObsCtx → Prop) : Prop :=
  ∀ C : ObsCtx, ReachObs C →
    evalWord C.pre C.pA = p ∧ I (evalWord (revWord C.post) C.pB)

/-! ============================================================================
    PART 2 — Strict Refinement & Strict Separation Chain (`[机证]`)
    ============================================================================ -/

/-- **Theorem 2.1 (`theorem_5level_hierarchy_monotone`)**:
    Every level in the 5-level BK hierarchy is a 100% sound coarsening of the previous level:
      `L1_eq h1 h2 → L2_eq h1 h2 → L3_eq p h1 h2 → L4_eq p I h1 h2 → L5_eq ReachObs h1 h2`
    (for any `(p, I)`-scoped live observation set `ReachObs`), and induces canonical surjective
    quotient projections `L1 ↠ L2 ↠ L3 ↠ L4 ↠ L5`. -/
theorem L1_implies_L2 {h1 h2 : History} (h : L1_eq h1 h2) : L2_eq h1 h2 := by
  subst h; intro _; rfl

theorem L2_implies_L3 (p : StreamPoint) {h1 h2 : History} (h : L2_eq h1 h2) : L3_eq p h1 h2 :=
  h p

theorem L3_implies_L4 (p : StreamPoint) (I : StreamPoint → Prop) {h1 h2 : History}
    (h : L3_eq p h1 h2) : L4_eq p I h1 h2 :=
  ⟨[], inConeStab_nil I, h⟩

theorem L4_implies_L5 {p : StreamPoint} {I : StreamPoint → Prop} {ReachObs : ObsCtx → Prop}
    (hscoped : ConeScopedObs p I ReachObs) {h1 h2 : History}
    (h4 : L4_eq p I h1 h2) : L5_eq ReachObs h1 h2 := by
  intro C hC
  rcases hscoped C hC with ⟨hprobe, htarget⟩
  rw [isAnn_iff_effective_probe, isAnn_iff_effective_probe, hprobe]
  exact L4_eq_preserves_cone_verdict h4 (evalWord (revWord C.post) C.pB) htarget

theorem theorem_5level_hierarchy_monotone
    (p : StreamPoint) (I : StreamPoint → Prop) (ReachObs : ObsCtx → Prop)
    (hscoped : ConeScopedObs p I ReachObs) (h1 h2 : History) :
    (L1_eq h1 h2 → L2_eq h1 h2) ∧
    (L2_eq h1 h2 → L3_eq p h1 h2) ∧
    (L3_eq p h1 h2 → L4_eq p I h1 h2) ∧
    (L4_eq p I h1 h2 → L5_eq ReachObs h1 h2) :=
  ⟨L1_implies_L2, L2_implies_L3 p, L3_implies_L4 p I, L4_implies_L5 hscoped⟩

/-- Canonical quotient projections along the 5-level chain `L1 ↠ L2 ↠ L3 ↠ L4 ↠ L5`. -/
def proj_L1_to_L2 (h : L1_FullHistory) : L2_GroupElem :=
  Quotient.mk L2_setoid h

def proj_L2_to_L3 (p : StreamPoint) : L2_GroupElem → L3_OrbitPoint p :=
  Quotient.lift (Quotient.mk (L3_setoid p)) (fun _ _ h => Quotient.sound (L2_implies_L3 p h))

def proj_L3_to_L4 (p : StreamPoint) (I : StreamPoint → Prop) :
    L3_OrbitPoint p → L4_StabilizerCoset p I :=
  Quotient.lift (Quotient.mk (L4_setoid p I)) (fun _ _ h => Quotient.sound (L3_implies_L4 p I h))

def proj_L4_to_L5 {p : StreamPoint} {I : StreamPoint → Prop} {ReachObs : ObsCtx → Prop}
    (hscoped : ConeScopedObs p I ReachObs) :
    L4_StabilizerCoset p I → L5_DynamicNetQuotient ReachObs :=
  Quotient.lift (Quotient.mk (L5_setoid ReachObs))
    (fun _ _ h => Quotient.sound (L4_implies_L5 hscoped h))

/-- Universality of `L5_DynamicNetQuotient`: `L5_eq ReachObs` is the coarsest equivalence relation
    preserving all `ANN`/`COMM` verdicts in `ReachObs`. -/
theorem theorem_L5_coarsest_sound_equiv (ReachObs : ObsCtx → Prop) (E : History → History → Prop)
    (hsound : ∀ h1 h2, E h1 h2 → ∀ C, ReachObs C → (IsAnn C h1 ↔ IsAnn C h2)) :
    ∀ h1 h2, E h1 h2 → L5_eq ReachObs h1 h2 :=
  fun h1 h2 hE C hC => hsound h1 h2 hE C hC

/-! ### Strict Separations (`L1 ⊊ L2 ⊊ L3 ⊊ L4 ⊊ L5`) -/

/-- **Theorem 2.2 (`L1 ⊊ L2` via `DoubleConj_m` Mirror/Conjugate Cancellation):**
    For EVERY `m : Nat`, `doubleConjCancel m` has exponential raw length `2^(m + 2) - 2 ≥ 2`,
    so `¬ L1_eq (doubleConjCancel m) []`, YET `L2_eq (doubleConjCancel m) []` (and
    `L2_eq (doubleConjCancel m ++ payload) payload` for every `payload`)! -/
theorem theorem_strict_sep_L1_L2_doubleConj (m : Nat) (payload : History) :
    (doubleConjCancel m).length + 2 = 2 ^ (m + 2) ∧
    ¬ L1_eq (doubleConjCancel m ++ payload) payload ∧
    L2_eq (doubleConjCancel m ++ payload) payload := by
  have hlen := doubleConjCancel_length m
  have hpos : 0 < (doubleConjCancel m).length := by
    have hpow : 4 ≤ 2 ^ (m + 2) := by
      have : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
      rw [show m + 2 = m + 1 + 1 from rfl, Nat.pow_succ, Nat.pow_succ]
      omega
    omega
  refine ⟨hlen, ?_, ?_⟩
  · intro heq
    unfold L1_eq at heq
    have hl := congrArg List.length heq
    simp only [List.length_append] at hl
    omega
  · intro p
    rw [evalWord_append, evalWord_doubleConjCancel]

/-- **Theorem 2.3 (`L2 ⊊ L3` via `x_1` vs `id` on `[0, 1/2]` AND `RC2^k` Orbit Collapse):**
    1. `[gX1]` fixes `[0, 1/2]` (all `(0, f)`) and `baseProbe` identically, so
       `L3_eq baseProbe [gX1] []`, yet `¬ L2_eq [gX1] []` (it shifts slot `2` to `3`).
    2. More strongly, the entire `RC2^k` family `rc2Shift k = repeatWord [gX1] (2^k)` (`k : Nat`)
       consists of **infinitely many pairwise distinct `L2_GroupElem` elements**, ALL collapsing
       to the single orbit point `baseProbe` in `L3_OrbitPoint baseProbe`! -/
theorem theorem_strict_sep_L2_L3_x1_and_RC2 :
    (¬ L2_eq [gX1] [] ∧ L3_eq baseProbe [gX1] []) ∧
    (∀ k : Nat, L3_eq baseProbe (rc2Shift k) []) ∧
    (∀ k1 k2 : Nat, k1 ≠ k2 → ¬ L2_eq (rc2Shift k1) (rc2Shift k2)) := by
  have hpow_inj : ∀ a b : Nat, 2 ^ a = 2 ^ b → a = b := by
    intro a
    induction a with
    | zero =>
      intro b h
      cases b with
      | zero => rfl
      | succ b =>
        have : 1 ≤ 2 ^ b := Nat.pow_pos (by omega)
        rw [Nat.pow_zero, Nat.pow_succ] at h
        omega
    | succ a ih =>
      intro b h
      cases b with
      | zero =>
        have : 1 ≤ 2 ^ a := Nat.pow_pos (by omega)
        rw [Nat.pow_zero, Nat.pow_succ] at h
        omega
      | succ b =>
        rw [Nat.pow_succ, Nat.pow_succ] at h
        exact congrArg Nat.succ (ih b (by omega))
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro h2
    have hslot := congrArg Prod.fst (h2 (2, stream0))
    simp [evalWord, evalGen, gX1] at hslot
  · simp [L3_eq, baseProbe, evalWord, evalGen, gX1]
  · intro k
    exact evalWord_repeat_gX1_slot0 (2 ^ k) stream0
  · intro k1 k2 hne h2
    have hact := h2 (2, stream0)
    rw [rc2Shift, rc2Shift,
        evalWord_repeat_gX1_ge2 (2 ^ k1) 2 stream0 (Nat.le_refl 2),
        evalWord_repeat_gX1_ge2 (2 ^ k2) 2 stream0 (Nat.le_refl 2)] at hact
    have hfst : 2 + 2 ^ k1 = 2 + 2 ^ k2 := congrArg Prod.fst hact
    exact hne (hpow_inj k1 k2 (by omega))

/-- **Theorem 2.4 (`L3 ⊊ L4` via Stabilizer Coset / Polarity-Cone Equivalence):**
    `a0F ∈ F_{(0,1)}^{cpt}` moves `baseProbe` to a strictly distinct orbit point
    (`¬ L3_eq baseProbe a0F []`), YET `a0F` and `[]` lie in the SAME `StabPt(UpRay 1)` coset
    (`L4_eq baseProbe (UpRay 1) a0F []`) and yield 100% IDENTICAL `ANN`/`COMM` verdicts against
    every opposing target in `UpRay 1`! -/
theorem theorem_strict_sep_L3_L4_stabilizer_coset :
    ¬ L3_eq baseProbe a0F [] ∧
    L4_eq baseProbe (UpRay 1) a0F [] ∧
    (∀ q : StreamPoint, UpRay 1 q → (evalWord a0F baseProbe = q ↔ evalWord [] baseProbe = q)) := by
  have h4 : L4_eq baseProbe (UpRay 1) a0F [] := by
    refine ⟨revWord a0F, inConeStab_rev (inF01Cpt_in_upRay1_stab theorem_a0F_in_F01Cpt), ?_⟩
    exact evalWord_rev_left a0F baseProbe
  exact ⟨theorem_a0F_moves_baseProbe, h4, fun q hq => L4_eq_preserves_cone_verdict h4 q hq⟩

/-- Concrete observation families modeling live nets for `L4 ⊊ L5`:
    1. `DeadFanObs`: empty observation set (dead fan facing `ERA` or polarity-isolated box
       where no opposing-polarity `DUP` is reachable from `e`).
    2. `LiftedBoundaryObs d`: LIVE non-empty observation set where `e` enters at `baseProbe`
       and every reachable opposing target is lifted strictly into `UpRay d` (e.g., `d = 2`
       inside a `Lifted-Boundary` box!). -/
def DeadFanObs : ObsCtx → Prop := fun _ => False

def LiftedBoundaryObs (d : Nat) (C : ObsCtx) : Prop :=
  evalWord C.pre C.pA = baseProbe ∧ UpRay d (evalWord (revWord C.post) C.pB)

/-- `[gX0, gX0]` maps `baseProbe = (0, 0 · 1^∞)` strictly into slot `1` (`(1, 1^∞)`). -/
theorem evalWord_gX0_gX0_baseProbe :
    (evalWord [gX0, gX0] baseProbe).1 = 1 := by
  decide

/-- **Theorem 2.5 (`L4 ⊊ L5` via `ERA` Dead Fan & LIVE `Lifted-Boundary` Box):**
    `[gX0, gX0]` and `[]` lie in **strictly distinct `L4` stabilizer cosets**
    (`¬ L4_eq baseProbe (UpRay 1) [gX0, gX0] []`, because `[gX0, gX0]` sends `baseProbe` into
    slot `1 ∈ UpRay 1` whereas `[]` leaves it in slot `0`), YET they become observationally
    indistinguishable (`L5_eq`) inside:
    1. An `ERA`-dominated dead fan (`DeadFanObs`), AND
    2. A **LIVE, NON-EMPTY** `Lifted-Boundary` box `LiftedBoundaryObs 2` (`UpRay 2`, where
       `ConeScopedObs baseProbe (UpRay 1) (LiftedBoundaryObs 2)` holds)! -/
theorem theorem_strict_sep_L4_L5_dead_fan_and_lifted_boundary :
    ConeScopedObs baseProbe (UpRay 1) DeadFanObs ∧
    ConeScopedObs baseProbe (UpRay 1) (LiftedBoundaryObs 2) ∧
    (∃ C : ObsCtx, LiftedBoundaryObs 2 C) ∧
    ¬ L4_eq baseProbe (UpRay 1) [gX0, gX0] [] ∧
    L5_eq DeadFanObs [gX0, gX0] [] ∧
    L5_eq (LiftedBoundaryObs 2) [gX0, gX0] [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; exact False.elim h
  · intro C ⟨hp, ht⟩
    exact ⟨hp, Nat.le_trans (by omega : 1 ≤ 2) ht⟩
  · refine ⟨⟨[], [], baseProbe, (2, stream0)⟩, rfl, ?_⟩
    simp [UpRay, revWord, evalWord]
  · rintro ⟨k, hk, heq⟩
    have hslot1 : UpRay 1 (evalWord [gX0, gX0] baseProbe) := by
      unfold UpRay
      rw [evalWord_gX0_gX0_baseProbe]
      exact Nat.le_refl 1
    have hfix : evalWord k (evalWord [gX0, gX0] baseProbe) = evalWord [gX0, gX0] baseProbe :=
      hk _ hslot1
    rw [hfix] at heq
    have hfst := congrArg Prod.fst heq
    rw [evalWord_gX0_gX0_baseProbe] at hfst
    simp [evalWord, baseProbe] at hfst
  · intro _ h; exact False.elim h
  · intro C ⟨hprobe, htarget⟩
    rw [isAnn_iff_effective_probe, isAnn_iff_effective_probe, hprobe]
    have hne1 : evalWord [gX0, gX0] baseProbe ≠ evalWord (revWord C.post) C.pB := by
      intro h
      have hfst := congrArg Prod.fst h
      rw [evalWord_gX0_gX0_baseProbe] at hfst
      unfold UpRay at htarget
      omega
    have hne2 : evalWord [] baseProbe ≠ evalWord (revWord C.post) C.pB := by
      intro h
      have hfst := congrArg Prod.fst h
      simp only [evalWord, baseProbe] at hfst
      unfold UpRay at htarget
      omega
    exact ⟨fun h => False.elim (hne1 h), fun h => False.elim (hne2 h)⟩

/-- **Master Theorem 2.6 (`theorem_5level_strict_separation_master`)**:
    Unifies full monotonicity `L1 → L2 → L3 → L4 → L5` with concrete machine-checked strict
    separation witnesses for EVERY SINGLE inclusion `L1 ⊊ L2 ⊊ L3 ⊊ L4 ⊊ L5`. -/
theorem theorem_5level_strict_separation_master :
    -- (0) Monotonicity across all 5 levels on a live `LiftedBoundaryObs 2` net:
    (∀ h1 h2,
      (L1_eq h1 h2 → L2_eq h1 h2) ∧
      (L2_eq h1 h2 → L3_eq baseProbe h1 h2) ∧
      (L3_eq baseProbe h1 h2 → L4_eq baseProbe (UpRay 1) h1 h2) ∧
      (L4_eq baseProbe (UpRay 1) h1 h2 → L5_eq (LiftedBoundaryObs 2) h1 h2)) ∧
    -- (1) L1 ⊊ L2 (`DoubleConj_m`):
    (∃ w1 w2, ¬ L1_eq w1 w2 ∧ L2_eq w1 w2) ∧
    -- (2) L2 ⊊ L3 (`x_1` / `RC2^k`):
    (∃ w1 w2, ¬ L2_eq w1 w2 ∧ L3_eq baseProbe w1 w2) ∧
    -- (3) L3 ⊊ L4 (`a0F` stabilizer coset):
    (∃ w1 w2, ¬ L3_eq baseProbe w1 w2 ∧ L4_eq baseProbe (UpRay 1) w1 w2) ∧
    -- (4) L4 ⊊ L5 (`[gX0, gX0]` in live `Lifted-Boundary` box & `ERA` dead fan):
    (∃ w1 w2, ¬ L4_eq baseProbe (UpRay 1) w1 w2 ∧ L5_eq (LiftedBoundaryObs 2) w1 w2) := by
  have h5 := theorem_strict_sep_L4_L5_dead_fan_and_lifted_boundary
  have h12 := theorem_strict_sep_L1_L2_doubleConj 3 []
  have h23 := theorem_strict_sep_L2_L3_x1_and_RC2
  have h34 := theorem_strict_sep_L3_L4_stabilizer_coset
  refine ⟨fun h1 h2 => theorem_5level_hierarchy_monotone baseProbe (UpRay 1)
            (LiftedBoundaryObs 2) h5.2.1 h1 h2,
          ⟨doubleConjCancel 3 ++ [], [], h12.2.1, h12.2.2⟩,
          ⟨[gX1], [], h23.1.1, h23.1.2⟩,
          ⟨a0F, [], h34.1, h34.2.1⟩,
          ⟨[gX0, gX0], [], h5.2.2.2.1, h5.2.2.2.2.2⟩⟩

/-! ============================================================================
    PART 3 — Conservative Online Approximations & Schedule-Independent History GC
    ============================================================================ -/

/-! ### 3.1 Abstract Conservative Online Edge Summary `EdgeSummary(G, e)` -/

/-- Agreement of two histories on an arbitrary dyadic observation domain `D ⊆ StreamPoint`. -/
def AgreeOn (h1 h2 : History) (D : StreamPoint → Prop) : Prop :=
  ∀ p : StreamPoint, D p → evalWord h1 p = evalWord h2 p

/-- Abstract **Conservative Online Edge Summary** `EdgeSummary(G, e)` tracking:
    (a) Reachable dyadic observation cone `cone : StreamPoint → Prop`,
    (b) Reachable opposing-polarity fan mask (`canMeetDupPos`, `canMeetDupNeg`),
    (c) Dead-suffix / `ERA`-dominance flag (`isDeadEdge`),
    (d) Reachable slot depth window `[dMin, dMax]`. -/
structure EdgeSummary where
  cone          : StreamPoint → Prop
  canMeetDupPos : Bool
  canMeetDupNeg : Bool
  isDeadEdge    : Bool
  dMin          : Nat
  dMax          : Nat
  hDepthValid   : dMin ≤ dMax

/-- Whether both opposing `DUP` polarities (`dupPos` and `dupNeg`) can potentially collide. -/
def EdgeSummary.canMeetOpposingDup (S : EdgeSummary) : Bool :=
  S.canMeetDupPos && S.canMeetDupNeg

/-- Whether edge `e` can potentially host ANY future observable collision. -/
def EdgeSummary.isObservable (S : EdgeSummary) : Bool :=
  (!S.isDeadEdge) && S.canMeetOpposingDup

/-- Effective reachable dyadic observation cone guarded by liveness, polarity, and `[dMin, dMax]`. -/
def EffectiveCone (S : EdgeSummary) (p : StreamPoint) : Prop :=
  S.isObservable = true ∧ S.cone p ∧ S.dMin ≤ p.1 ∧ p.1 ≤ S.dMax

/-- Soundness contract of an `EdgeSummary`: `S` conservatively over-approximates `ReachObs`. -/
def ConservativeSummary (S : EdgeSummary) (ReachObs : ObsCtx → Prop) : Prop :=
  ∀ C : ObsCtx, ReachObs C → EffectiveCone S (evalWord C.pre C.pA)

/-- Unified online History-GC contraction operator driven by `EdgeSummary`:
    - If `isDeadEdge = true` (ERA-dominated / dead fan): collapses immediately to `[]` (`id`);
    - If `¬canMeetOpposingDup` (polarity-isolated): collapses immediately to `[]` (`id`);
    - Otherwise applies `coneShrink h` (any online pruner agreeing with `h` on `EffectiveCone S`). -/
def gcShrink (S : EdgeSummary) (coneShrink : History → History) (h : History) : History :=
  if S.isDeadEdge then []
  else if !S.canMeetOpposingDup then []
  else coneShrink h

/-- **Theorem 3.1 (`theorem_conservative_history_gc_sound`)**:
    For ANY conservative online edge summary `S` of `ReachObs` and ANY cone-preserving contraction
    `coneShrink` (`AgreeOn h (coneShrink h) (EffectiveCone S)`):
    1. Replacing `h` by `gcShrink S coneShrink h` strictly preserves 100% exact `ANN`/`COMM`
       verdicts on EVERY legal future observation `C ∈ ReachObs` (`L5_eq ReachObs`);
    2. Whenever `S.isDeadEdge = true`, `gcShrink` contracts `h` to `[]` (`id`) soundly;
    3. Whenever `S.canMeetOpposingDup = false`, `gcShrink` contracts `h` to `[]` (`id`) soundly. -/
theorem theorem_conservative_history_gc_sound
    (S : EdgeSummary) (ReachObs : ObsCtx → Prop) (hcons : ConservativeSummary S ReachObs)
    (coneShrink : History → History) (h : History)
    (hagree : AgreeOn h (coneShrink h) (EffectiveCone S)) :
    L5_eq ReachObs h (gcShrink S coneShrink h) ∧
    (S.isDeadEdge = true → gcShrink S coneShrink h = [] ∧ L5_eq ReachObs h []) ∧
    (S.canMeetOpposingDup = false → gcShrink S coneShrink h = [] ∧ L5_eq ReachObs h []) := by
  have hmain : L5_eq ReachObs h (gcShrink S coneShrink h) := by
    intro C hC
    have heff : EffectiveCone S (evalWord C.pre C.pA) := hcons C hC
    have hobs : S.isObservable = true := heff.1
    unfold EdgeSummary.isObservable at hobs
    cases hdead : S.isDeadEdge
    · cases hopp : S.canMeetOpposingDup
      · simp [hdead, hopp] at hobs
      · simp only [gcShrink, hdead, hopp, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
        rw [isAnn_iff_effective_probe, isAnn_iff_effective_probe]
        rw [hagree (evalWord C.pre C.pA) heff]
    · simp [hdead] at hobs
  refine ⟨hmain, ?_, ?_⟩
  · intro hdead
    have hgc : gcShrink S coneShrink h = [] := by simp [gcShrink, hdead]
    exact ⟨hgc, by simpa [hgc] using hmain⟩
  · intro hopp
    have hgc : gcShrink S coneShrink h = [] := by
      unfold gcShrink
      cases S.isDeadEdge <;> simp [hopp]
    exact ⟨hgc, by simpa [hgc] using hmain⟩

/-! ### 3.2 Concrete Online Cone/Depth-Window History Pruners (`AgreeOn` Certified) -/

/-- Exact Thompson-$F$ slot bounding box `[lo, hi)`. -/
structure SlotBBox where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

/-- Semantic support invariant: `w` fixes all slots outside `[B.lo, B.hi)` and maps `[B.lo, B.hi)`
    into itself. -/
def HasSupportInBox (B : SlotBBox) (w : History) : Prop :=
  (∀ s f, (s < B.lo ∨ B.hi ≤ s) → evalWord w (s, f) = (s, f)) ∧
  (∀ s f, (B.lo ≤ s ∧ s < B.hi) →
    B.lo ≤ (evalWord w (s, f)).1 ∧ (evalWord w (s, f)).1 < B.hi)

theorem lift_f01_hasSupportInBox {w : History} (hw : InF01Cpt w) (d : Nat) :
    HasSupportInBox ⟨d, d + 1⟩ (liftWord w d) := by
  have hdisj := theorem_lift_f01_disjoint_support hw d
  constructor
  · intro s f hout
    dsimp only at hout
    exact hdisj.1 s f (by omega)
  · intro s f hin
    dsimp only at hin ⊢
    have hs : s = d := by omega
    subst hs
    rw [hdisj.2 f]
    simp

/-- A boxed history block `(B, w)`. -/
abbrev BoxedBlock := SlotBBox × History

/-- Flatten a list of boxed blocks into a raw history. -/
def flattenBlocks : List BoxedBlock → History
  | [] => []
  | b :: bs => b.2 ++ flattenBlocks bs

/-- Repeat a boxed block `t` times. -/
def repeatBlock (b : BoxedBlock) : Nat → List BoxedBlock
  | 0 => []
  | t + 1 => b :: repeatBlock b t

theorem flattenBlocks_append (xs ys : List BoxedBlock) :
    flattenBlocks (xs ++ ys) = flattenBlocks xs ++ flattenBlocks ys := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [flattenBlocks, ih, List.append_assoc]

theorem flattenBlocks_repeatBlock (b : BoxedBlock) (t : Nat) :
    flattenBlocks (repeatBlock b t) = repeatWord b.2 t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [repeatBlock, flattenBlocks, repeatWord, ih]

/-- Decidable disjointness test between a `SlotBBox` `[lo, hi)` and a depth window `[dMin, dMax]`. -/
def boxDisjointFromWindow (B : SlotBBox) (dMin dMax : Nat) : Bool :=
  decide (B.hi ≤ dMin ∨ dMax < B.lo)

/-- Conservative forward propagation of `[dMin, dMax]` across a non-disjoint `SlotBBox`. -/
def widenWindowByBox (dMin dMax : Nat) (B : SlotBBox) : Nat × Nat :=
  if B.lo < B.hi then (min dMin B.lo, max dMax (B.hi - 1)) else (dMin, dMax)

/-- Online depth-window `SlotBBox` pruner: drops every block strictly disjoint from `[dMin, dMax]`. -/
def pruneBlocksOutsideWindow (dMin dMax : Nat) : List BoxedBlock → List BoxedBlock
  | [] => []
  | b :: bs =>
    if boxDisjointFromWindow b.1 dMin dMax then
      pruneBlocksOutsideWindow dMin dMax bs
    else
      let w := widenWindowByBox dMin dMax b.1
      b :: pruneBlocksOutsideWindow w.1 w.2 bs

/-- `pruneBlocksOutsideWindow` satisfies `AgreeOn` on every point in `[dMin, dMax]`! -/
theorem pruneBlocksOutsideWindow_agreeOn (dMin dMax : Nat) (blocks : List BoxedBlock)
    (hboxes : ∀ b ∈ blocks, HasSupportInBox b.1 b.2) :
    AgreeOn (flattenBlocks blocks) (flattenBlocks (pruneBlocksOutsideWindow dMin dMax blocks))
      (fun p => dMin ≤ p.1 ∧ p.1 ≤ dMax) := by
  induction blocks generalizing dMin dMax with
  | nil => intro _ _; rfl
  | cons b bs ih =>
    rcases b with ⟨B, w⟩
    have hB : HasSupportInBox B w := hboxes (B, w) List.mem_cons_self
    have hbs : ∀ b' ∈ bs, HasSupportInBox b'.1 b'.2 :=
      fun b' hb' => hboxes b' (List.mem_cons_of_mem _ hb')
    rintro ⟨s, f⟩ hp
    simp only [pruneBlocksOutsideWindow]
    cases hdisj : boxDisjointFromWindow B dMin dMax
    · simp only [Bool.false_eq_true, ↓reduceIte, flattenBlocks, evalWord_append]
      let win := widenWindowByBox dMin dMax B
      apply ih win.1 win.2 hbs (evalWord w (s, f))
      dsimp only [win, widenWindowByBox]
      split
      · rename_i hne
        by_cases hin : B.lo ≤ s ∧ s < B.hi
        · have hmap := hB.2 s f hin
          constructor <;> omega
        · have hout : s < B.lo ∨ B.hi ≤ s := by omega
          rw [hB.1 s f hout]
          constructor <;> omega
      · rename_i hempty
        have hout : s < B.lo ∨ B.hi ≤ s := by omega
        rw [hB.1 s f hout]
        exact hp
    · simp only [↓reduceIte, flattenBlocks, evalWord_append]
      have hd : B.hi ≤ dMin ∨ dMax < B.lo := by
        simpa [boxDisjointFromWindow] using hdisj
      have hout : s < B.lo ∨ B.hi ≤ s := by omega
      rw [hB.1 s f hout]
      exact ih dMin dMax hbs (s, f) hp

/-- Leading above-`dMax` generator pruner: drops all leading `x_m^{±1}` with `dMax < m`. -/
def pruneLeadingAboveMax (dMax : Nat) : History → History
  | [] => []
  | g :: gs => if dMax < g.m then pruneLeadingAboveMax dMax gs else g :: gs

theorem pruneLeadingAboveMax_agreeOn (dMax : Nat) (h : History) :
    AgreeOn h (pruneLeadingAboveMax dMax h) (fun p => p.1 ≤ dMax) := by
  induction h with
  | nil => intro _ _; rfl
  | cons g gs ih =>
    rintro ⟨s, f⟩ hs
    simp only [pruneLeadingAboveMax]
    split
    · rename_i hgt
      have hlt : s < g.m := Nat.lt_of_le_of_lt hs hgt
      have hfix : evalGen g (s, f) = (s, f) := by
        rcases g with ⟨m, inv⟩
        cases inv <;> simp [evalGen, hlt]
      simp only [evalWord, hfix]
      exact ih (s, f) hs
    · rfl

/-! ### 3.3 Local Rewrites, Monotonicity of `ReachObs`, & Permanent Death of Unobservable History -/

/-- Abstract Local Interaction-Net Rewriting System tracking surviving edges and local wire splices.
    Every S8S10 local interaction step (`beta`, `dup_ann`, `dup_comm`, `dup_lam`, `dup_app`, `era_*`)
    instantiates `LocalStep` and `Survives`. -/
structure LocalRewriteSystem where
  Net          : Type
  EdgeId       : Type
  LocalStep    : Net → Net → Prop
  /-- `Survives G G' e e' u v` means: during step `G → G'`, edge `e` survives as `e'` with
      its history locally spliced as `h ↦ u ++ h ++ v` (`u = [], v = []` for untouched edges). -/
  Survives     : Net → Net → EdgeId → EdgeId → History → History → Prop
  /-- Immediate active-pair `dupPos >< dupNeg` observation at edge `e` in net `G`. -/
  ImmediateObs : Net → EdgeId → ObsCtx → Prop

/-- **Exact Reachable Observation Set `ReachObs(G, e)`**:
    Inductively defined as all observation contexts `C` reachable at `(G, e)` along ANY finite
    future schedule of local interaction steps! -/
inductive ReachObs (sys : LocalRewriteSystem) : sys.Net → sys.EdgeId → ObsCtx → Prop where
  | now {G : sys.Net} {e : sys.EdgeId} {C : ObsCtx} :
      sys.ImmediateObs G e C → ReachObs sys G e C
  | later {G G' : sys.Net} {e e' : sys.EdgeId} {u v : History} {C' : ObsCtx} :
      sys.LocalStep G G' →
      sys.Survives G G' e e' u v →
      ReachObs sys G' e' C' →
      ReachObs sys G e (pullCtx u v C')

/-- Multi-step survival trace `(G, e) ⇝*_{U, V} (G', e')` under an arbitrary future schedule. -/
inductive MultiSurvive (sys : LocalRewriteSystem) :
    sys.Net → sys.EdgeId → sys.Net → sys.EdgeId → History → History → Prop where
  | refl (G : sys.Net) (e : sys.EdgeId) :
      MultiSurvive sys G e G e [] []
  | step {G1 G2 G3 : sys.Net} {e1 e2 e3 : sys.EdgeId} {u1 v1 u2 v2 : History} :
      sys.LocalStep G1 G2 →
      sys.Survives G1 G2 e1 e2 u1 v1 →
      MultiSurvive sys G2 e2 G3 e3 u2 v2 →
      MultiSurvive sys G1 e1 G3 e3 (u2 ++ u1) (v1 ++ v2)

/-- **Theorem 3.2 (`theorem_local_step_monotone_obs_set`)**:
    Any local S8S10 interaction step `G → G'` ONLY shrinks or preserves the reachable observation
    set along surviving edges:
    1. Along any spliced surviving edge `Survives G G' e e' u v`, every future observation
       `C' ∈ ReachObs(G', e')` pulls back to `pullCtx u v C' ∈ ReachObs(G, e)`;
    2. Along any unmodified surviving edge (`Survives G G' e e' [] []`),
       **`ReachObs(G', e') ⊆ ReachObs(G, e)`** verbatim! -/
theorem theorem_local_step_monotone_obs_set (sys : LocalRewriteSystem)
    {G G' : sys.Net} {e e' : sys.EdgeId} {u v : History}
    (hstep : sys.LocalStep G G') (hsurv : sys.Survives G G' e e' u v) :
    (∀ C', ReachObs sys G' e' C' → ReachObs sys G e (pullCtx u v C')) ∧
    (u = [] → v = [] → ∀ C, ReachObs sys G' e' C → ReachObs sys G e C) := by
  refine ⟨fun C' hC' => ReachObs.later hstep hsurv hC', ?_⟩
  intro hu hv C hC
  subst hu; subst hv
  have h1 := ReachObs.later hstep hsurv hC
  simpa [pullCtx, List.append_nil] using h1

/-- Multi-step pullback lemma for arbitrary future reduction schedules. -/
theorem multiSurvive_pullback_reachObs (sys : LocalRewriteSystem)
    {G G' : sys.Net} {e e' : sys.EdgeId} {U V : History}
    (hms : MultiSurvive sys G e G' e' U V) :
    ∀ C', ReachObs sys G' e' C' → ReachObs sys G e (pullCtx U V C') := by
  induction hms with
  | refl G e =>
    intro C' hC'
    simpa [pullCtx, List.append_nil] using hC'
  | step hstep hsurv _ ih =>
    intro C' hC'
    have hmid := ih C' hC'
    have hback := ReachObs.later hstep hsurv hmid
    simpa [pullCtx, List.append_assoc] using hback

/-- **Theorem 3.3 (`theorem_unobservable_history_permanently_dead`)**:
    Once a historical distinction between `h1` and `h2` becomes unobservable at `(G, e)`
    (`L5_eq (ReachObs sys G e) h1 h2`), it can **NEVER BE REVIVED BY ANY FUTURE SCHEDULE**:
    1. Along ANY future schedule `(G, e) ⇝*_{U, V} (G', e')`, the spliced histories remain
       100% observationally indistinguishable: `L5_eq (ReachObs sys G' e') (U ++ h1 ++ V) (U ++ h2 ++ V)`;
    2. Along any unmodified surviving path (`U = [], V = []`), `L5_eq (ReachObs sys G' e') h1 h2`;
    3. In particular, once `h` is observationally dead (`L5_eq (ReachObs sys G e) h []`), it stays
       permanently dead (`~_{G',e'} U ++ V`) across ALL future reduction schedules! -/
theorem theorem_unobservable_history_permanently_dead (sys : LocalRewriteSystem)
    {G G' : sys.Net} {e e' : sys.EdgeId} {U V : History}
    (hms : MultiSurvive sys G e G' e' U V)
    {h1 h2 : History} (hdead : L5_eq (ReachObs sys G e) h1 h2) :
    L5_eq (ReachObs sys G' e') (U ++ h1 ++ V) (U ++ h2 ++ V) ∧
    (U = [] → V = [] → L5_eq (ReachObs sys G' e') h1 h2) := by
  have hmain : L5_eq (ReachObs sys G' e') (U ++ h1 ++ V) (U ++ h2 ++ V) := by
    intro C' hC'
    have hpull : ReachObs sys G e (pullCtx U V C') :=
      multiSurvive_pullback_reachObs sys hms C' hC'
    rw [isAnn_pullCtx, isAnn_pullCtx]
    exact hdead (pullCtx U V C') hpull
  refine ⟨hmain, ?_⟩
  intro hU hV
  subst hU; subst hV
  simpa [List.append_nil] using hmain

/-! ### 3.4 Schedule-Independent Confluence & Exact Verdict Preservation under Online GC -/

/-- Abstract Interaction-Net State Machine equipped with:
    - Local reduction steps `Step`,
    - Dynamic net-relative observable equivalence `DynEq` (wire-wise `L5_eq` induced by `EdgeSummary`),
    - Exact `ANN`/`COMM` pair-decision verdicts `PairAnn : State → PairId → Prop`. -/
structure ScheduledNetSystem where
  State      : Type
  PairId     : Type
  Step       : State → State → Prop
  DynEq      : State → State → Prop
  PairAnn    : State → PairId → Prop
  refl       : ∀ s, DynEq s s
  symm       : ∀ {s1 s2}, DynEq s1 s2 → DynEq s2 s1
  trans      : ∀ {s1 s2 s3}, DynEq s1 s2 → DynEq s2 s3 → DynEq s1 s3
  verdictInv : ∀ {s1 s2}, DynEq s1 s2 → ∀ p, PairAnn s1 p ↔ PairAnn s2 p
  stepCompat : ∀ {s1 s2 s1'}, DynEq s1 s2 → Step s1 s1' → ∃ s2', Step s2 s2' ∧ DynEq s1' s2'

/-- Pure (GC-free) multi-step reduction trace. -/
inductive PureSteps (sys : ScheduledNetSystem) : sys.State → sys.State → Prop where
  | refl (s : sys.State) : PureSteps sys s s
  | step {s1 s2 s3 : sys.State} : sys.Step s1 s2 → PureSteps sys s2 s3 → PureSteps sys s1 s3

/-- Single step of interleaved S8S10 reduction + sound conservative online History-GC (`DynEq`). -/
inductive GCStep (sys : ScheduledNetSystem) : sys.State → sys.State → Prop where
  | reduce {s1 s2 : sys.State} : sys.Step s1 s2 → GCStep sys s1 s2
  | gc     {s1 s2 : sys.State} : sys.DynEq s1 s2 → GCStep sys s1 s2

/-- Arbitrary-schedule interleaved reduction + online History-GC trace. -/
inductive GCSteps (sys : ScheduledNetSystem) : sys.State → sys.State → Prop where
  | refl (s : sys.State) : GCSteps sys s s
  | step {s1 s2 s3 : sys.State} : GCStep sys s1 s2 → GCSteps sys s2 s3 → GCSteps sys s1 s3

theorem pureSteps_to_gcSteps {sys : ScheduledNetSystem} {a b : sys.State}
    (h : PureSteps sys a b) : GCSteps sys a b := by
  induction h with
  | refl s => exact GCSteps.refl s
  | step hs _ ih => exact GCSteps.step (GCStep.reduce hs) ih

theorem pureSteps_compat {sys : ScheduledNetSystem} {s1 s2 s1' : sys.State}
    (heq : sys.DynEq s1 s2) (hsteps : PureSteps sys s1 s1') :
    ∃ s2', PureSteps sys s2 s2' ∧ sys.DynEq s1' s2' := by
  induction hsteps generalizing s2 with
  | refl _ => exact ⟨s2, PureSteps.refl s2, heq⟩
  | step hs _ ih =>
    rcases sys.stepCompat heq hs with ⟨s2_mid, hstep2, hmid_eq⟩
    rcases ih hmid_eq with ⟨s2', hrest2, hfinal_eq⟩
    exact ⟨s2', PureSteps.step hstep2 hrest2, hfinal_eq⟩

/-- **Trace Projection Theorem**: Every mixed reduction + online-GC trace (under ANY schedule!)
    is bisimilar (`DynEq`) to a pure GC-free trace with 100% identical `ANN`/`COMM` verdicts. -/
theorem theorem_gc_trace_projection {sys : ScheduledNetSystem} {s0 s1 : sys.State}
    (hgc : GCSteps sys s0 s1) :
    ∃ s1_pure : sys.State,
      PureSteps sys s0 s1_pure ∧
      sys.DynEq s1_pure s1 ∧
      (∀ p : sys.PairId, sys.PairAnn s1_pure p ↔ sys.PairAnn s1 p) := by
  induction hgc with
  | refl s => exact ⟨s, PureSteps.refl s, sys.refl s, fun _ => Iff.rfl⟩
  | step hstep _ ih =>
    rcases ih with ⟨s_pure, hpure, heq_end, _⟩
    cases hstep with
    | reduce hred =>
      exact ⟨s_pure, PureSteps.step hred hpure, heq_end, fun p => sys.verdictInv heq_end p⟩
    | gc hdyn =>
      rcases pureSteps_compat (sys.symm hdyn) hpure with ⟨s_pure', hpure', heq_mid⟩
      have hfinal : sys.DynEq s_pure' _ := sys.trans (sys.symm heq_mid) heq_end
      exact ⟨s_pure', hpure', hfinal, fun p => sys.verdictInv hfinal p⟩

/-- Confluence modulo `DynEq`. -/
def ConfluentMod {sys : ScheduledNetSystem} (R : sys.State → sys.State → Prop) : Prop :=
  ∀ s0 a b, R s0 a → R s0 b → ∃ a' b', R a a' ∧ R b b' ∧ sys.DynEq a' b'

/-- Normal form predicate (no further pure reduction step enabled). -/
def IsNormalForm (sys : ScheduledNetSystem) (s : sys.State) : Prop :=
  ∀ s', ¬ sys.Step s s'

/-- **Theorem 3.4 (`theorem_gc_preserves_confluence_and_verdicts`)**:
    If pure S8S10 interaction-net reduction is confluent (even modulo `DynEq`, and in particular
    under Church–Rosser Lafont confluence), then:
    1. Interleaved reduction + arbitrary `EdgeSummary`-sound online History-GC (`GCSteps`) is
       **strictly confluent across ALL schedules**;
    2. Any two terminating schedules (with arbitrary online History-GC interleaved!) produce
       dynamically equivalent normal forms agreeing on **100% of `ANN`/`COMM` verdicts**! -/
theorem theorem_gc_preserves_confluence_and_verdicts {sys : ScheduledNetSystem}
    (hconf : ConfluentMod (PureSteps sys)) :
    ConfluentMod (GCSteps sys) ∧
    (∀ s0 nf1 nf2, GCSteps sys s0 nf1 → GCSteps sys s0 nf2 →
      IsNormalForm sys nf1 → IsNormalForm sys nf2 →
      sys.DynEq nf1 nf2 ∧ (∀ p : sys.PairId, sys.PairAnn nf1 p ↔ sys.PairAnn nf2 p)) := by
  have hgc_conf : ConfluentMod (GCSteps sys) := by
    intro s0 a b ha hb
    rcases theorem_gc_trace_projection ha with ⟨a0, ha0, hda, _⟩
    rcases theorem_gc_trace_projection hb with ⟨b0, hb0, hdb, _⟩
    rcases hconf s0 a0 b0 ha0 hb0 with ⟨c1, c2, hac1, hbc2, hdc⟩
    rcases pureSteps_compat hda hac1 with ⟨a', haa', hca'⟩
    rcases pureSteps_compat hdb hbc2 with ⟨b', hbb', hcb'⟩
    exact ⟨a', b', pureSteps_to_gcSteps haa', pureSteps_to_gcSteps hbb',
      sys.trans (sys.symm hca') (sys.trans hdc hcb')⟩
  refine ⟨hgc_conf, ?_⟩
  intro s0 nf1 nf2 h1 h2 hnf1 hnf2
  have hnf_pure : ∀ {s s' : sys.State}, IsNormalForm sys s → PureSteps sys s s' → s' = s := by
    intro s s' hnf hs
    cases hs with
    | refl _ => rfl
    | step hstep _ => exact False.elim (hnf _ hstep)
  have hnf_dyn : ∀ {s1 s2 : sys.State}, sys.DynEq s1 s2 → IsNormalForm sys s2 → IsNormalForm sys s1 := by
    intro s1 s2 heq hnf2' s1' hstep1
    rcases sys.stepCompat heq hstep1 with ⟨s2', hstep2, _⟩
    exact hnf2' s2' hstep2
  rcases theorem_gc_trace_projection h1 with ⟨a0, ha0, hda, _⟩
  rcases theorem_gc_trace_projection h2 with ⟨b0, hb0, hdb, _⟩
  rcases hconf s0 a0 b0 ha0 hb0 with ⟨c1, c2, hac1, hbc2, hdc⟩
  have hc1 : c1 = a0 := hnf_pure (hnf_dyn hda hnf1) hac1
  have hc2 : c2 = b0 := hnf_pure (hnf_dyn hdb hnf2) hbc2
  subst hc1; subst hc2
  have hfinal : sys.DynEq nf1 nf2 := sys.trans (sys.symm hda) (sys.trans hdc hdb)
  exact ⟨hfinal, fun p => sys.verdictInv hfinal p⟩

/-! ### 3.5 Concrete 10-Tag S8S10 Component Invariants for `EdgeSummary` Polarity & `ERA` Flags -/

/-- Exact 10-tag component node count vector `(dupPos, dupNeg, lam, app, lapp)`. -/
structure CompCounts where
  dupPos : Nat
  dupNeg : Nat
  lam    : Nat
  app    : Nat
  lapp   : Nat
  deriving Repr, DecidableEq

/-- Exact 10-tag interaction-net step relation on component counts. -/
inductive CompStep : CompCounts → CompCounts → Prop where
  | era_dupPos (c : CompCounts) (h : 0 < c.dupPos) : CompStep c { c with dupPos := c.dupPos - 1 }
  | era_dupNeg (c : CompCounts) (h : 0 < c.dupNeg) : CompStep c { c with dupNeg := c.dupNeg - 1 }
  | era_lam    (c : CompCounts) (h : 0 < c.lam)    : CompStep c { c with lam := c.lam - 1 }
  | era_app    (c : CompCounts) (h : 0 < c.app)    : CompStep c { c with app := c.app - 1 }
  | era_lapp   (c : CompCounts) (h : 0 < c.lapp)   : CompStep c { c with lapp := c.lapp - 1 }
  | lapp_ctrl  (c : CompCounts) (hl : 0 < c.lapp)  :
      CompStep c { c with lapp := c.lapp - 1, app := c.app + 1 }
  | beta       (c : CompCounts) (hl : 0 < c.lam) (ha : 0 < c.app) :
      CompStep c { c with lam := c.lam - 1, app := c.app - 1 }
  | dup_ann    (c : CompCounts) (hp : 0 < c.dupPos) (hn : 0 < c.dupNeg) :
      CompStep c { c with dupPos := c.dupPos - 1, dupNeg := c.dupNeg - 1 }
  | dup_comm   (c : CompCounts) (hp : 0 < c.dupPos) (hn : 0 < c.dupNeg) :
      CompStep c { c with dupPos := c.dupPos + 1, dupNeg := c.dupNeg + 1 }
  | dup_app    (c : CompCounts) (hp : 0 < c.dupPos) (ha : 0 < c.app) :
      CompStep c { c with dupNeg := c.dupNeg + 1, app := c.app + 1 }
  | dup_lam    (c : CompCounts) (hl : 0 < c.lam) (hn : 0 < c.dupNeg) :
      CompStep c { c with dupPos := c.dupPos + 1, lam := c.lam + 1 }
  | dup_lapp   (c : CompCounts) (hl : 0 < c.lapp) (hn : 0 < c.dupNeg) :
      CompStep c { c with dupPos := c.dupPos + 1, lapp := c.lapp + 1 }

inductive CompSteps : CompCounts → CompCounts → Prop where
  | refl (c : CompCounts) : CompSteps c c
  | step {c1 c2 c3 : CompCounts} : CompStep c1 c2 → CompSteps c2 c3 → CompSteps c1 c3

/-- **Theorem 3.5 (Schedule-Independent `EdgeSummary` Polarity-Mask Invariants)**:
    Once a component satisfies `no-dupPos` (`dupPos = lam = lapp = 0`) OR `no-dupNeg`
    (`dupNeg = app = lapp = 0`), NO future 10-tag reduction schedule can EVER create the missing
    opposing `DUP` polarity — justifying `canMeetOpposingDup = false` permanently! -/
theorem theorem_comp_polarity_invariants {c1 c2 : CompCounts} (hs : CompSteps c1 c2) :
    ((c1.dupPos = 0 ∧ c1.lam = 0 ∧ c1.lapp = 0) →
      (c2.dupPos = 0 ∧ c2.lam = 0 ∧ c2.lapp = 0)) ∧
    ((c1.dupNeg = 0 ∧ c1.app = 0 ∧ c1.lapp = 0) →
      (c2.dupNeg = 0 ∧ c2.app = 0 ∧ c2.lapp = 0)) := by
  induction hs with
  | refl _ => exact ⟨id, id⟩
  | step hstep _ ih =>
    constructor
    · intro h0; apply ih.1; cases hstep <;> simp_all
    · intro h0; apply ih.2; cases hstep <;> simp_all

/-! ### 3.6 Concrete Instantiation of `ScheduledNetSystem` on Wire-Composition Nets -/

/-- A concrete single-wire S8S10 net carrying an active history `h` and a step budget `steps`,
    equipped with a conservative `EdgeSummary` and a family of observable contexts `ReachObs`. -/
structure ConcreteWireState where
  hist : History
  step : Nat
  deriving Repr, DecidableEq

/-- Construct a concrete `ScheduledNetSystem` for ANY conservative `EdgeSummary` `S` over
    `ReachObs` and any pure wire-extension schedule `(u, v)` whose pullbacks remain inside
    `ReachObs`, proving that in-place `gcShrink` contractions preserve exact `ANN`/`COMM` verdicts
    and Church–Rosser confluence! -/
def concreteWireSystem
    (ReachObs : ObsCtx → Prop) (u v : History)
    (hclosed : ∀ C, ReachObs C → ReachObs (pullCtx u v C)) :
    ScheduledNetSystem where
  State   := ConcreteWireState
  PairId  := { C : ObsCtx // ReachObs C }
  Step    := fun s1 s2 => s2 = { hist := u ++ s1.hist ++ v, step := s1.step + 1 }
  DynEq   := fun s1 s2 => s1.step = s2.step ∧ L5_eq ReachObs s1.hist s2.hist
  PairAnn := fun s p => IsAnn p.1 s.hist
  refl    := fun s => ⟨rfl, L5_eq_refl ReachObs s.hist⟩
  symm    := fun ⟨hs, hl⟩ => ⟨hs.symm, L5_eq_symm hl⟩
  trans   := fun ⟨hs1, hl1⟩ ⟨hs2, hl2⟩ => ⟨hs1.trans hs2, L5_eq_trans hl1 hl2⟩
  verdictInv := fun ⟨_, hl⟩ p => hl p.1 p.2
  stepCompat := by
    intro s1 s2 s1' ⟨hstep, hl⟩ htr
    subst htr
    refine ⟨{ hist := u ++ s2.hist ++ v, step := s2.step + 1 }, rfl, ?_, ?_⟩
    · simp [hstep]
    · intro C hC
      rw [isAnn_pullCtx, isAnn_pullCtx]
      exact hl (pullCtx u v C) (hclosed C hC)

/-- **Theorem 3.6 (`theorem_concrete_wire_gc_step_valid`)**:
    In `concreteWireSystem`, replacing `s.hist` in-place by `gcShrink S coneShrink s.hist`
    is a 100% valid `GCStep.gc` transition preserving ALL `ANN`/`COMM` verdicts across ALL
    future reduction schedules! -/
theorem theorem_concrete_wire_gc_step_valid
    (S : EdgeSummary) (ReachObs : ObsCtx → Prop) (hcons : ConservativeSummary S ReachObs)
    (u v : History) (hclosed : ∀ C, ReachObs C → ReachObs (pullCtx u v C))
    (coneShrink : History → History) (s : ConcreteWireState)
    (hagree : AgreeOn s.hist (coneShrink s.hist) (EffectiveCone S)) :
    let sys := concreteWireSystem ReachObs u v hclosed
    let s' : ConcreteWireState := { s with hist := gcShrink S coneShrink s.hist }
    GCStep sys s s' ∧
    (∀ p : sys.PairId, sys.PairAnn s p ↔ sys.PairAnn s' p) := by
  intro sys s'
  have hsound := (theorem_conservative_history_gc_sound S ReachObs hcons coneShrink s.hist hagree).1
  have hdyn : sys.DynEq s s' := ⟨rfl, hsound⟩
  exact ⟨GCStep.gc hdyn, fun p => sys.verdictInv hdyn p⟩

/-! ### 3.7 Quantitative History-GC Compression Master Theorem -/

private theorem mem_repeatBlock_eq {b0 b : BoxedBlock} {t : Nat}
    (h : b ∈ repeatBlock b0 t) : b = b0 := by
  induction t with
  | zero => cases h
  | succ t ih =>
    simp only [repeatBlock, List.mem_cons] at h
    rcases h with rfl | htail
    · rfl
    · exact ih htail

/-- **Master Theorem 3.7 (`theorem_dead_fan_and_cone_gc_compression`)**:
    Unifies three core compression regimes of Candidate 101 under ONE single Dynamic Observable
    Quotient (`L5`) + `EdgeSummary` History-GC framework:
    1. **IN4IN Lazy Dead-Fan / `ERA`-Dominated Exponential Collapse**:
       Any `ERA`-dominated dead edge (`isDeadEdge = true`) carrying an exponential debris word
       `repeatWord a0F (2 ^ k)` of exact length **`6 * 2^k`** collapses under `gcShrink` to `[]`
       of length **`0`** (`6 * 2^k → 0`) while preserving `L5_eq DeadFanObs`.
    2. **Track 27J `BoxBoundaryDichotomy` / `Lifted-Boundary` Cone-Restricted Compression**:
       On a LIVE `Lifted-Boundary` box edge (`dMin = 1 ≤ dMax`, `canMeetOpposingDup = true`),
       an interior boundary debris prefix `repeatBlock (⟨0, 1⟩, a0F) (2 ^ k)` (length `6 * 2^k`,
       NON-TRIVIAL in `L2_GroupElem` and `L3_OrbitPoint`!) composed with a lifted `UpRay 1` payload
       `[(⟨1, 2⟩, liftWord a0F 1)]` (length `6`) has raw length **`6 * 2^k + 6`**, YET
       `pruneBlocksOutsideWindow 1 dMax` contracts it in ONE pass to `liftWord a0F 1` of
       **constant length `6 = O(1)`** (exact exponential drop by `6 * 2^k`, ZERO interior
       multiplication!) while preserving `L5_eq` across EVERY context in `[1, dMax]`.
    3. **`Pure-F+` Stabilizer Collapse (`DoubleConj_m` + `RC2^k` + `UpRay 1` Stabilizer Coset)**:
       - `DoubleConj_m` (`length = 2^(m+2) - 2`) collapses to `[]` (`length = 0`) at `L2_GroupElem`;
       - `RC2^k` (`length = 2^k`, distinct in `L2`) collapses to `[]` (`length = 0`) at
         `L3_OrbitPoint baseProbe` (and under `EdgeSummary` with cone `{baseProbe}`, `dMin = dMax = 0`);
       - Interior stabilizer `repeatWord a0F t` (`length = 6 * t`) collapses to `[]` (`length = 0`)
         at `L4_StabilizerCoset baseProbe (UpRay 1)`. -/
theorem theorem_dead_fan_and_cone_gc_compression
    (k m t dMax : Nat) (hd : 1 ≤ dMax) :
    let deadSummary : EdgeSummary :=
      { cone := fun _ => False, canMeetDupPos := false, canMeetDupNeg := false,
        isDeadEdge := true, dMin := 0, dMax := 0, hDepthValid := Nat.le_refl 0 }
    let deadHist : History := repeatWord a0F (2 ^ k)
    let liveSummary : EdgeSummary :=
      { cone := fun p => 1 ≤ p.1 ∧ p.1 ≤ dMax,
        canMeetDupPos := true, canMeetDupNeg := true,
        isDeadEdge := false, dMin := 1, dMax := dMax, hDepthValid := hd }
    let deadBlock : BoxedBlock := (⟨0, 1⟩, a0F)
    let liveBlock : BoxedBlock := (⟨1, 2⟩, liftWord a0F 1)
    let blocks := repeatBlock deadBlock (2 ^ k) ++ [liveBlock]
    let pruned := pruneBlocksOutsideWindow 1 dMax blocks
    -- (1) IN4IN Dead-Fan / ERA exponential collapse (`6 * 2^k → 0`):
    (deadHist.length = 6 * 2 ^ k ∧
      gcShrink deadSummary id deadHist = [] ∧
      (gcShrink deadSummary id deadHist).length = 0 ∧
      L5_eq DeadFanObs deadHist []) ∧
    -- (2) Track 27J `BoxBoundaryDichotomy` / `Lifted-Boundary` cone-restricted compression (`6 * 2^k + 6 → 6`):
    (¬ L2_eq a0F [] ∧
      (flattenBlocks blocks).length = 6 * 2 ^ k + 6 ∧
      pruned = [liveBlock] ∧
      (flattenBlocks pruned).length = 6 ∧
      AgreeOn (flattenBlocks blocks) (flattenBlocks pruned) (EffectiveCone liveSummary)) ∧
    -- (3) `Pure-F+` Stabilizer Collapse (`DoubleConj_m`, `RC2^k`, and `UpRay 1` stabilizer):
    ((doubleConjCancel m).length + 2 = 2 ^ (m + 2) ∧ L2_eq (doubleConjCancel m) []) ∧
    ((rc2Shift k).length = 2 ^ k ∧ L3_eq baseProbe (rc2Shift k) []) ∧
    ((repeatWord a0F t).length = 6 * t ∧ L4_eq baseProbe (UpRay 1) (repeatWord a0F t) []) := by
  intro deadSummary deadHist liveSummary deadBlock liveBlock blocks pruned
  have ha_len : a0F.length = 6 := by decide
  have hl_len : (liftWord a0F 1).length = 6 := by
    rw [liftWord_length]; exact ha_len
  -- Part (1): Dead-Fan / ERA exponential collapse
  have h1 : deadHist.length = 6 * 2 ^ k ∧
      gcShrink deadSummary id deadHist = [] ∧
      (gcShrink deadSummary id deadHist).length = 0 ∧
      L5_eq DeadFanObs deadHist [] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [deadHist, repeatWord_length, ha_len, Nat.mul_comm]
    · simp [gcShrink, deadSummary]
    · simp [gcShrink, deadSummary]
    · intro _ h; exact False.elim h
  -- Part (2): `Lifted-Boundary` cone-restricted compression
  have h2 : ¬ L2_eq a0F [] ∧
      (flattenBlocks blocks).length = 6 * 2 ^ k + 6 ∧
      pruned = [liveBlock] ∧
      (flattenBlocks pruned).length = 6 ∧
      AgreeOn (flattenBlocks blocks) (flattenBlocks pruned) (EffectiveCone liveSummary) := by
    have hdead_disj : boxDisjointFromWindow ⟨0, 1⟩ 1 dMax = true := by
      simp [boxDisjointFromWindow]
    have hlive_not_disj : boxDisjointFromWindow ⟨1, 2⟩ 1 dMax = false := by
      simp [boxDisjointFromWindow]; omega
    have hpruned_eq : pruned = [liveBlock] := by
      dsimp only [pruned, blocks]
      have hgen : ∀ n : Nat,
          pruneBlocksOutsideWindow 1 dMax (repeatBlock deadBlock n ++ [liveBlock]) = [liveBlock] := by
        intro n
        induction n with
        | zero => simp [repeatBlock, pruneBlocksOutsideWindow, liveBlock, hlive_not_disj]
        | succ n ih => simp [repeatBlock, pruneBlocksOutsideWindow, deadBlock, hdead_disj, ih]
      exact hgen (2 ^ k)
    have hboxes : ∀ b ∈ blocks, HasSupportInBox b.1 b.2 := by
      intro b hb
      simp only [blocks, List.mem_append, List.mem_singleton] at hb
      rcases hb with hrep | rfl
      · have hEq : b = deadBlock := mem_repeatBlock_eq hrep
        subst hEq
        have h0 : HasSupportInBox ⟨0, 1⟩ (liftWord a0F 0) :=
          lift_f01_hasSupportInBox theorem_a0F_in_F01Cpt 0
        have hlift0 : liftWord a0F 0 = a0F := by decide
        simpa [deadBlock, hlift0] using h0
      · exact lift_f01_hasSupportInBox theorem_a0F_in_F01Cpt 1
    refine ⟨?_, ?_, hpruned_eq, ?_, ?_⟩
    · intro hgrp
      exact theorem_a0F_moves_baseProbe (hgrp baseProbe)
    · simp only [blocks, flattenBlocks_append, flattenBlocks_repeatBlock, flattenBlocks,
        List.append_nil, List.length_append, repeatWord_length]
      have hd_len : deadBlock.2.length = 6 := ha_len
      have hl2_len : liveBlock.2.length = 6 := hl_len
      rw [hd_len, hl2_len, Nat.mul_comm]
    · rw [hpruned_eq]
      simp [flattenBlocks, liveBlock, hl_len]
    · intro p hp
      exact pruneBlocksOutsideWindow_agreeOn 1 dMax blocks hboxes p ⟨hp.2.2.1, hp.2.2.2⟩
  -- Part (3): `Pure-F+` Stabilizer Collapse
  have h3a : (doubleConjCancel m).length + 2 = 2 ^ (m + 2) ∧ L2_eq (doubleConjCancel m) [] :=
    ⟨doubleConjCancel_length m, fun p => evalWord_doubleConjCancel m p⟩
  have h3b : (rc2Shift k).length = 2 ^ k ∧ L3_eq baseProbe (rc2Shift k) [] :=
    ⟨rc2Shift_length k, evalWord_repeat_gX1_slot0 (2 ^ k) stream0⟩
  have h3c : (repeatWord a0F t).length = 6 * t ∧
      L4_eq baseProbe (UpRay 1) (repeatWord a0F t) [] := by
    have hstab : InConeStab (UpRay 1) (repeatWord a0F t) := by
      induction t with
      | zero => exact inConeStab_nil (UpRay 1)
      | succ t ih =>
        exact inConeStab_append (inF01Cpt_in_upRay1_stab theorem_a0F_in_F01Cpt) ih
    refine ⟨by simp [repeatWord_length, ha_len, Nat.mul_comm], ?_⟩
    refine ⟨revWord (repeatWord a0F t), inConeStab_rev hstab, ?_⟩
    exact evalWord_rev_left (repeatWord a0F t) baseProbe
  exact ⟨h1, h2, h3a, h3b, h3c⟩

end S8S10.DynamicObservableBKQuotient
