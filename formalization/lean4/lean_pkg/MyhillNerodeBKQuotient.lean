/-!
# Track 25I (Candidate 101) — Myhill–Nerode Contextual Bookkeeping Quotient (`H / ~`)
# and Dynamic Net-Aware Observable Equivalence (`~_{G,e}`)
# (`MyhillNerodeBKQuotient.lean`)

100% standalone (`Init`-only, zero Mathlib), zero-`sorry`, zero-warning, zero-custom-axiom,
zero-`native_decide` Lean 4.24.0 mechanization unifying information-theoretic lower bounds
with safe online dynamic history garbage collection:

1. **SECTION 0 — Self-Contained Thompson-$F$ History Algebra & Constructive Pigeonhole Principle:**
   - Exact complemented-stream semantics `evalGen`, `evalWord`, `revWord`, `liftWord`, `commWord`,
     exact group inverses (`evalWord_rev_left`, `evalWord_rev_right`), compact support `InF01Cpt`,
     disjoint-slot isolation (`theorem_lift_f01_disjoint_support`), and concrete noncommuting
     `a0F, b0F ∈ F_{(0,1)}^{cpt}`.
   - Constructive Pigeonhole Principle on `Fin` (`pigeonhole_fin_collision`), injectivity bound
     (`fin_injective_le`), and power-of-2 bit monotonicity (`nat_le_of_pow2_le`).

2. **PART 1 — Exact Myhill–Nerode Quotient (`H / ~`), Universality Theorem, & Strict Refinement Chain:**
   - Legal S8S10 observation contexts `ObsCtx`, contextual equivalence `GenCtxEquiv` / `MyhillNerodeEq`,
     `Setoid` instance, and the exact quotient space `MNQuotient`.
   - `theorem_mn_coarsest_sound_equiv`: `~` is the coarsest sound equivalence on BK histories.
   - `theorem_mn_congruence_general` & `theorem_s8s10_congruence_on_domain`: `~` is a sound
     congruence under legal context extensions (`D`-preserving pre-histories + arbitrary post-histories).
   - `theorem_mn_universal_factorization`: Every surjective sound representation `R : H → S`
     factors uniquely and surjectively onto `H / ~`; and `theorem_mn_image_factorization` handles
     arbitrary (non-surjective) sound `R : H → S` onto `H / ~`.
   - `theorem_mn_exact_card_lower_bound` & `theorem_mn_bit_lower_bound`: Any sound representation
     on a family with `M` pairwise `~`-inequivalent histories requires `|S| ≥ M`, hence `b ≥ k` bits
     whenever `M ≥ 2^k` (exact `log_2 |H_u / ~|` lower bound!), plus matching upper bound
     `theorem_mn_finite_index_upper_bound`.
   - **Strict 5-Level Refinement Chain** (`theorem_refinement_chain_monotone`):
     `RawWordEq ⊊ GroupEq ⊊ ReachableDomainEq D ⊆ MyhillNerodeEq C_legal ⊆ DynObsEquiv C_Ge`
     with machine-checked **strict separation witnesses** for EVERY proper inclusion:
     - `theorem_sep_raw_vs_group` (`[gX0, gX0i]` vs `[]`),
     - `theorem_sep_group_vs_reachable` (`a0F` vs `[]` on `UpRay 1`),
     - `theorem_sep_reachable_vs_mn_restricted` (`liftWord a0F 1` vs `[]` under restricted contexts),
     - `theorem_sep_mn_vs_dyn_depth` (`liftWord a0F 1` vs `[]` on `UpRay 1` vs `UpRay 2`),
     - `theorem_sep_mn_vs_dyn_empty` (`[gX0]` vs `[]` on `UpRay 1` vs `EmptyObs`).

3. **PART 2 — Exact Asymptotic Index Classification across Fragments:**
   - **EAL Fragment** (`theorem_eal_exact_index_one`, `theorem_eal_dup_free_index_one`):
     Exact Myhill–Nerode index `M(u) = 1` (`0` bits required!).
   - **Pure Abelian / `x_0`-Shift Fragment (`RC2^k` heights)**:
     - `theorem_linear_shift_exact_index`: Linear-length `x_0`-shifts have exact index `M(u) = u + 1`.
     - `theorem_binary_dag_shift_exp_index`: `u`-step squaring+addition DAGs (size `≤ 3*u + 1`)
       produce `2^u` pairwise `~`-inequivalent histories, forcing `≥ u` bits on the full family.
     - `theorem_pow2_state_index_vs_compressed_size_separation`: Exact **State-Index vs
       Compressed-DAG/Pow-Size Separation** — the `RC2^k` power-of-2 subfamily reaches exponential
       height `2^{u-1}` inside an ambient shift space of index `2^u` (`log_2 M_ambient = u` bits),
       yet admits an exact sound compressed `Pow` encoding in `Fin u` (`⌈log_2 u⌉` bits, e.g. `b`
       bits when `u = 2^b` vs `2^b` bits of ambient shift-index entropy!).
   - **Non-Abelian `B_b` Binary-Chain Fragment**:
     - `theorem_bbChain_exp_distinguishable`:
       `bbChain (bitsOfNat n) u = ∏_{i<u} lift(a0F, i+1)^{bit_i(n)}` has word length `≤ 6*u`, lies in
       `UpRay 1` and fixes all slots `≥ u + 1` (zero net shift), yet yields `2^u` pairwise contextually
       distinguishable histories under `UpRay 1` legal contexts, forcing `M(u) ≥ 2^u` (`≥ u` bits)!
     - `theorem_bb_nonabelian_witness`: Explicit non-Abelian witness `lift(a0F · b0F, 1) ≁ lift(b0F · a0F, 1)`.

4. **PART 3 — Dynamic History-GC Soundness, `Omega` Contraction, & Confluence Preservation:**
   - **4 Conservative Online Approximations**:
     1. Polarity Mask (`PolMask`) + schedule-independent component invariants (`theorem_polMask_gc_sound`,
        `theorem_polMask_inv_zero_dup`, `theorem_polMask_inv_no_dupPos`, `theorem_polMask_inv_no_dupNeg`).
     2. Reachable Depth Interval `[d_min, d_max]` (`DepthInterval`) + above-`d_max` generator
        invisibility (`theorem_gen_gt_dmax_fixes_interval`).
     3. Thompson `SlotBBox` Disjointness Online Pruner (`pruneDisjointBlocks`) with forward interval
        propagation (`theorem_pruneDisjointBlocks_sound`).
     4. Dead-Suffix & Dead-Prefix Truncation (`theorem_dead_suffix_truncation_sound`,
        `theorem_dead_prefix_truncation_sound`).
   - **`Omega` / Periodic Dead-Prefix Contraction to `O(1)`**:
     - `theorem_omega_balanced_contracts_to_O1`: Periodic balanced loop contracts from `2*t + |tail|` to `|tail|`.
     - `theorem_omega_dead_prefix_contracts_to_O1`: Periodic non-trivial Thompson-$F$ interior debris
       `repeatBlock (⟨0, 1⟩, a0F) t ++ [(⟨1, 2⟩, liftWord a0F 1)]` (where `a0F ≢_F []`, unerasable by
       static group normalization!) strictly contracts from `6*t + 6` to `6 = O(1)` for ALL `t`!
   - **Pair-Decision Semantics & Schedule-Independent Confluence Preservation**:
     - `theorem_s8s10_context_pullback_compose`: Exact context pullback under wire composition.
     - `theorem_gc_preserves_pair_decision`: Dynamic GC `h ↦ prune_{G,e}(h)` strictly preserves
       every `dupPos >< dupNeg` pair decision.
     - `theorem_gc_trace_projection`: Every mixed reduction+GC trace is bisimilar (`NetDynEq`) to a
       pure (GC-free) reduction trace.
     - `theorem_gc_preserves_confluence` & `theorem_gc_preserves_normal_form_uniqueness`:
       Arbitrary interleaved dynamic GC strictly preserves schedule-independent confluence and
       normal-form observable uniqueness!
-/

namespace MyhillNerodeBKQuotient

/-! ============================================================================
    SECTION 0 — Thompson-$F$ History Algebra & Constructive Pigeonhole Principle
    ============================================================================ -/

/-- Complemented infinite stream point `(slot, bits)`. -/
abbrev StreamPoint := Nat × (Nat → Bool)

/-- Canonical dyadic stream `0 · 1^∞` (representing `1/2` inside `(0, 1)`). -/
def stream0 : Nat → Bool
  | 0 => false
  | _ + 1 => true

/-- Elementary Thompson-$F$ generator `x_m^{+1}` (`inv = false`) or `x_m^{-1}` (`inv = true`). -/
structure Gen where
  m : Nat
  inv : Bool
  deriving Repr, DecidableEq

/-- Invert a single generator. -/
def Gen.rev (g : Gen) : Gen := { g with inv := !g.inv }

/-- Raw bookkeeping history: a finite word of Thompson-$F$ generators. -/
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

/-- Left-to-right (diagrammatic) evaluation of a generator history. -/
def evalWord : History → StreamPoint → StreamPoint
  | [], p => p
  | g :: gs, p => evalWord gs (evalGen g p)

/-- History reversal / group inverse. -/
def revWord (w : History) : History :=
  (w.map Gen.rev).reverse

/-- Shift all generator indices upward by `d`. -/
def liftWord (w : History) (d : Nat) : History :=
  w.map (fun g => { g with m := g.m + d })

/-- Group commutator `[a, b] = a · b · a⁻¹ · b⁻¹` in left-to-right order. -/
def commWord (a b : History) : History :=
  a ++ b ++ revWord a ++ revWord b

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

/-- Concrete Thompson-$F$ generators and compactly supported noncommuting pair `a0F, b0F`. -/
def gX0  : Gen := ⟨0, false⟩
def gX0i : Gen := ⟨0, true⟩
def gX1  : Gen := ⟨1, false⟩
def gX1i : Gen := ⟨1, true⟩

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

theorem theorem_b0F_in_F01Cpt : InF01Cpt b0F := by
  constructor
  · intro s f hs
    simp only [b0F, evalWord_append]
    have hstep1 : evalWord [gX0, gX1] (s, f) = (s + 2, f) := by
      simp only [evalWord, evalGen, gX0, gX1, Bool.not_false, ↓reduceIte,
        show ¬(s < 0) by omega, show ¬(s = 0) by omega,
        show ¬(s + 1 < 1) by omega, show ¬(s + 1 = 1) by omega]
    rw [hstep1, c01F_fixes_ge2 (s + 2) f (by omega)]
    have h1 : evalGen gX1i (s + 2, f) = (s + 1, f) := by
      simp only [evalGen, gX1i, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show ¬(s + 2 < 1) by omega, show ¬(s + 2 = 1) by omega, show ¬(s + 2 = 2) by omega]
      exact Prod.ext (by omega) rfl
    have h2 : evalGen gX0i (s + 1, f) = (s, f) := by
      simp only [evalGen, gX0i, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show ¬(s + 1 < 0) by omega, show ¬(s + 1 = 0) by omega, show ¬(s + 1 = 1) by omega]
      exact Prod.ext (by omega) rfl
    change evalGen gX0i (evalGen gX1i (s + 2, f)) = (s, f)
    rw [h1, h2]
  · intro f
    simp only [b0F, evalWord_append]
    have hstep0 : evalWord [gX0] (0, f) =
        if f 0 then (1, fun n => f (n + 1)) else (0, fun n => f (n + 1)) := by
      simp only [evalWord, evalGen, gX0, Bool.not_false, ↓reduceIte, Nat.lt_irrefl]
    have hstep1 : evalWord [gX0, gX1] (0, f) = evalGen gX1 (evalWord [gX0] (0, f)) := rfl
    rw [hstep1, hstep0]
    cases f 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hgx1 : evalGen gX1 (0, fun n => f (n + 1)) = (0, fun n => f (n + 1)) := by
        simp [evalGen, gX1]
      rw [hgx1]
      have hlt2 := c01F_lt2_stays_lt2 0 (fun n => f (n + 1)) (by omega)
      rcases hp : evalWord c01F (0, fun n => f (n + 1)) with ⟨r, rf⟩
      rw [hp] at hlt2
      have hr : r = 0 ∨ r = 1 := by omega
      rcases hr with rfl | rfl <;> simp [evalWord, evalGen, gX1i, gX0i]
    · simp only [↓reduceIte]
      have hgx1 : evalGen gX1 (1, fun n => f (n + 1)) =
          if f 1 then (2, fun n => f (n + 2)) else (1, fun n => f (n + 2)) := by
        simp only [evalGen, gX1, Bool.not_false, ↓reduceIte, Nat.lt_irrefl]
      rw [hgx1]
      cases f 1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt2 := c01F_lt2_stays_lt2 1 (fun n => f (n + 2)) (by omega)
        rcases hp : evalWord c01F (1, fun n => f (n + 2)) with ⟨r, rf⟩
        rw [hp] at hlt2
        have hr : r = 0 ∨ r = 1 := by omega
        rcases hr with rfl | rfl <;> simp [evalWord, evalGen, gX1i, gX0i]
      · simp only [↓reduceIte]
        rw [c01F_fixes_ge2 2 _ (by omega)]
        simp [evalWord, evalGen, gX1i, gX0i]

theorem theorem_a0F_moves_stream0 : evalWord a0F (0, stream0) ≠ (0, stream0) := by
  intro h
  have hb : (evalWord a0F (0, stream0)).2 1 = stream0 1 := congrArg (fun p => p.2 1) h
  revert hb
  decide

theorem theorem_a0F_b0F_noncommute_stream0 :
    evalWord (a0F ++ b0F) (0, stream0) ≠ evalWord (b0F ++ a0F) (0, stream0) := by
  intro h
  have hb : (evalWord (a0F ++ b0F) (0, stream0)).2 1 = (evalWord (b0F ++ a0F) (0, stream0)).2 1 :=
    congrArg (fun p => p.2 1) h
  revert hb
  decide

/-- Constructive Pigeonhole Principle on `Fin`: if `m < n`, every `f : Fin n → Fin m` collides. -/
theorem pigeonhole_fin_collision :
    ∀ {n m : Nat}, m < n → ∀ (f : Fin n → Fin m), ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
  intro n
  induction n with
  | zero =>
    intro m hlt; omega
  | succ n ih =>
    intro m hlt f
    cases m with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
    | succ m =>
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      by_cases hex : ∃ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
      · rcases hex with ⟨i, hi⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, hi⟩
        intro heq
        have hv : i.val = n := congrArg Fin.val heq
        omega
      · let g : Fin n → Fin m := fun i =>
          let v := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          if hltv : v.val < (f last).val then
            ⟨v.val, by omega⟩
          else
            ⟨v.val - 1, by
              have hne : v ≠ f last := fun heq => hex ⟨i, heq⟩
              have hvne : v.val ≠ (f last).val := fun hval => hne (Fin.ext hval)
              omega⟩
        rcases ih (by omega) g with ⟨i, j, hij, hge⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, ?_⟩
        · intro heq
          apply hij
          have hv : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)).val =
              (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)).val := congrArg Fin.val heq
          exact Fin.ext hv
        · have hval : (g i).val = (g j).val := congrArg Fin.val hge
          dsimp only [g] at hval
          have hnei : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (f last).val :=
            fun hv => hex ⟨i, Fin.ext hv⟩
          have hnej : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (f last).val :=
            fun hv => hex ⟨j, Fin.ext hv⟩
          by_cases hlti : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < (f last).val
          · by_cases hltj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < (f last).val
            · simp only [hlti, hltj, ↓reduceDIte] at hval; exact Fin.ext hval
            · simp only [hlti, hltj, ↓reduceDIte] at hval; exact Fin.ext (by omega)
          · by_cases hltj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < (f last).val
            · simp only [hlti, hltj, ↓reduceDIte] at hval; exact Fin.ext (by omega)
            · simp only [hlti, hltj, ↓reduceDIte] at hval; exact Fin.ext (by omega)

/-- Any injective function `Fin M → Fin K` forces `M ≤ K`. -/
theorem fin_injective_le {M K : Nat} (f : Fin M → Fin K)
    (hinj : ∀ i j : Fin M, f i = f j → i = j) : M ≤ K := by
  by_cases hle : M ≤ K
  · exact hle
  · exfalso
    have hlt : K < M := by omega
    rcases pigeonhole_fin_collision hlt f with ⟨i, j, hne, heq⟩
    exact hne (hinj i j heq)

/-- Monotonicity of powers of 2: `2^k ≤ 2^b → k ≤ b`. -/
theorem nat_le_of_pow2_le {k b : Nat} (h : 2 ^ k ≤ 2 ^ b) : k ≤ b := by
  by_cases hle : k ≤ b
  · exact hle
  · exfalso
    have hlt : b + 1 ≤ k := by omega
    have hpow : 2 ^ (b + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlt
    have hpos : 0 < 2 ^ b := Nat.pow_pos (by omega)
    rw [Nat.pow_succ] at hpow
    omega

/-! ============================================================================
    PART 1 — Exact Myhill–Nerode Quotient (`H / ~`), Universality Theorem, &
    Strict 5-Level Refinement Chain
    ============================================================================ -/

/-- General contextual equivalence for any history space `H`, context space `Ctx`,
    legal-context predicate `C_legal`, and observation map `Obs : Ctx → H → Ω`
    (universe-polymorphic in `Ω : Sort u`, covering both `Bool : Type` and `Prop : Sort 1`). -/
def GenCtxEquiv {H Ctx : Type} {Ω : Sort u} (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω)
    (h1 h2 : H) : Prop :=
  ∀ C : Ctx, C_legal C → Obs C h1 = Obs C h2

theorem genCtxEquiv_refl {H Ctx : Type} {Ω : Sort u} (C_legal : Ctx → Prop)
    (Obs : Ctx → H → Ω) (h : H) :
    GenCtxEquiv C_legal Obs h h :=
  fun _ _ => rfl

theorem genCtxEquiv_symm {H Ctx : Type} {Ω : Sort u} {C_legal : Ctx → Prop}
    {Obs : Ctx → H → Ω} {h1 h2 : H}
    (heq : GenCtxEquiv C_legal Obs h1 h2) : GenCtxEquiv C_legal Obs h2 h1 :=
  fun C hC => (heq C hC).symm

theorem genCtxEquiv_trans {H Ctx : Type} {Ω : Sort u} {C_legal : Ctx → Prop}
    {Obs : Ctx → H → Ω} {h1 h2 h3 : H}
    (h12 : GenCtxEquiv C_legal Obs h1 h2) (h23 : GenCtxEquiv C_legal Obs h2 h3) :
    GenCtxEquiv C_legal Obs h1 h3 :=
  fun C hC => (h12 C hC).trans (h23 C hC)

/-- Exact `Setoid` defining the Myhill–Nerode contextual quotient `H / ~`. -/
def mnSetoid {H Ctx : Type} {Ω : Sort u} (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω) :
    Setoid H where
  r := GenCtxEquiv C_legal Obs
  iseqv := ⟨genCtxEquiv_refl C_legal Obs,
            fun h => genCtxEquiv_symm h,
            fun h1 h2 => genCtxEquiv_trans h1 h2⟩

/-- The exact Myhill–Nerode Quotient Space `H / ~`. -/
abbrev MNQuotient {H Ctx : Type} {Ω : Sort u} (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω) : Type :=
  Quotient (mnSetoid C_legal Obs)

/-- Canonical quotient projection `π : H → H / ~`. -/
def mnProj {H Ctx : Type} {Ω : Sort u} (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω) (h : H) :
    MNQuotient C_legal Obs :=
  Quotient.mk (mnSetoid C_legal Obs) h

/-- Exact legal-context observer on the quotient `H / ~`. -/
def mnEval {H Ctx : Type} {Ω : Sort u} (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω)
    (q : MNQuotient C_legal Obs) (C : { c : Ctx // C_legal c }) : Ω :=
  Quotient.liftOn q (Obs C.1) (fun _ _ heq => heq C.1 C.2)

/-- A representation `R : H → S` is **sound** iff equal representations imply `~`. -/
def IsSoundRep {H Ctx S : Type} {Ω : Sort u} (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω)
    (R : H → S) : Prop :=
  ∀ h1 h2 : H, R h1 = R h2 → GenCtxEquiv C_legal Obs h1 h2

/-- A representation `R : H → S` is **sound on a fragment `Frag ⊆ H`** iff equal representations
    of fragment histories imply `~`. -/
def IsSoundRepOn {H Ctx S : Type} {Ω : Sort u} (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω)
    (Frag : H → Prop) (R : H → S) : Prop :=
  ∀ h1 h2 : H, Frag h1 → Frag h2 → R h1 = R h2 → GenCtxEquiv C_legal Obs h1 h2

/-- A representation `R : H → S` has a **sound decoder** iff every legal observation factors through `R`. -/
def HasSoundDecoder {H Ctx S : Type} {Ω : Sort u} (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω)
    (R : H → S) : Prop :=
  ∃ dec : S → { c : Ctx // C_legal c } → Ω, ∀ (C : { c : Ctx // C_legal c }) (h : H),
    dec (R h) C = Obs C.1 h

/-- Decoder-soundness implies representation soundness. -/
theorem hasSoundDecoder_implies_sound {H Ctx S : Type} {Ω : Sort u} {C_legal : Ctx → Prop}
    {Obs : Ctx → H → Ω} {R : H → S} (hd : HasSoundDecoder C_legal Obs R) :
    IsSoundRep C_legal Obs R := by
  rcases hd with ⟨dec, hdec⟩
  intro h1 h2 hR C hC
  have h1' := hdec ⟨C, hC⟩ h1
  have h2' := hdec ⟨C, hC⟩ h2
  rw [← h1', ← h2', hR]

/-- **Theorem 1.1 (`H / ~` Is Itself Sound and Decoder-Sound):** -/
theorem theorem_mn_quotient_sound {H Ctx : Type} {Ω : Sort u}
    (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω) :
    HasSoundDecoder C_legal Obs (mnProj C_legal Obs) ∧
    IsSoundRep C_legal Obs (mnProj C_legal Obs) := by
  have hd : HasSoundDecoder C_legal Obs (mnProj C_legal Obs) :=
    ⟨mnEval C_legal Obs, fun _ _ => rfl⟩
  exact ⟨hd, hasSoundDecoder_implies_sound hd⟩

/-- **Theorem 1.2 (Coarsest Sound Equivalence):**
    `GenCtxEquiv` is the coarsest sound equivalence relation on `H`:
    any relation `E` preserving all legal observations satisfies `E ⊆ ~`. -/
theorem theorem_mn_coarsest_sound_equiv {H Ctx : Type} {Ω : Sort u}
    (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω)
    (E : H → H → Prop)
    (hsound : ∀ h1 h2, E h1 h2 → ∀ C, C_legal C → Obs C h1 = Obs C h2) :
    ∀ h1 h2, E h1 h2 → GenCtxEquiv C_legal Obs h1 h2 :=
  fun h1 h2 hE C hC => hsound h1 h2 hE C hC

/-- **Theorem 1.3 (General Context Congruence):**
    Whenever an algebraic extension `ext : H → H` pulls every legal context `C ∈ C_legal`
    back to a legal context `pull C ∈ C_legal` satisfying `Obs C (ext h) = Obs (pull C) h`,
    `~` is a congruence with respect to `ext`! -/
theorem theorem_mn_congruence_general {H Ctx : Type} {Ω : Sort u}
    (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω)
    (ext : H → H) (pull : Ctx → Ctx)
    (hclosed : ∀ C, C_legal C → C_legal (pull C))
    (hpull : ∀ C h, C_legal C → Obs C (ext h) = Obs (pull C) h)
    {h1 h2 : H} (heq : GenCtxEquiv C_legal Obs h1 h2) :
    GenCtxEquiv C_legal Obs (ext h1) (ext h2) := by
  intro C hC
  rw [hpull C h1 hC, hpull C h2 hC]
  exact heq (pull C) (hclosed C hC)

/-- **Theorem 1.4 (Universal Factorization / Minimality of `H / ~`):**
    For ANY surjective sound representation `R : H → S`, there exists a **unique** map
    `φ : S → H / ~` such that `∀ h, φ (R h) = [h]_~`, and `φ` is surjective! -/
theorem theorem_mn_universal_factorization {H Ctx S : Type} {Ω : Sort u}
    (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω)
    (R : H → S) (hsound : IsSoundRep C_legal Obs R)
    (hsurj : ∀ s : S, ∃ h : H, R h = s) :
    (∃ φ : S → MNQuotient C_legal Obs,
      (∀ h : H, φ (R h) = mnProj C_legal Obs h) ∧
      (∀ q : MNQuotient C_legal Obs, ∃ s : S, φ s = q)) ∧
    (∀ φ1 φ2 : S → MNQuotient C_legal Obs,
      (∀ h : H, φ1 (R h) = mnProj C_legal Obs h) →
      (∀ h : H, φ2 (R h) = mnProj C_legal Obs h) →
      φ1 = φ2) := by
  constructor
  · let φ : S → MNQuotient C_legal Obs := fun s =>
      mnProj C_legal Obs (Classical.choose (hsurj s))
    refine ⟨φ, ?_, ?_⟩
    · intro h
      apply Quotient.sound
      apply hsound
      exact Classical.choose_spec (hsurj (R h))
    · intro q
      refine Quotient.inductionOn q (fun h => ⟨R h, ?_⟩)
      apply Quotient.sound
      apply hsound
      exact Classical.choose_spec (hsurj (R h))
  · intro φ1 φ2 h1 h2
    funext s
    rcases hsurj s with ⟨h, rfl⟩
    rw [h1 h, h2 h]

/-- **Theorem 1.4b (Universal Factorization on Image `{ s : S // ∃ h, R h = s }`):**
    Without even assuming `R` is surjective onto `S`, `R` factors uniquely and surjectively
    from its image `Img(R) ⊆ S` onto `H / ~`! -/
theorem theorem_mn_image_factorization {H Ctx S : Type} {Ω : Sort u}
    (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω)
    (R : H → S) (hsound : IsSoundRep C_legal Obs R) :
    let Img := { s : S // ∃ h : H, R h = s }
    let Rimg : H → Img := fun h => ⟨R h, ⟨h, rfl⟩⟩
    (∃ φ : Img → MNQuotient C_legal Obs,
      (∀ h : H, φ (Rimg h) = mnProj C_legal Obs h) ∧
      (∀ q : MNQuotient C_legal Obs, ∃ s : Img, φ s = q)) ∧
    (∀ φ1 φ2 : Img → MNQuotient C_legal Obs,
      (∀ h : H, φ1 (Rimg h) = mnProj C_legal Obs h) →
      (∀ h : H, φ2 (Rimg h) = mnProj C_legal Obs h) →
      φ1 = φ2) := by
  dsimp only
  exact theorem_mn_universal_factorization C_legal Obs
    (fun h => (⟨R h, ⟨h, rfl⟩⟩ : { s : S // ∃ h : H, R h = s }))
    (fun h1 h2 heq => hsound h1 h2 (congrArg Subtype.val heq))
    (fun ⟨s, h, hs⟩ => ⟨h, Subtype.ext hs⟩)

/-- **Theorem 1.5 (Exact Information-Theoretic Cardinality Lower Bound `|S| ≥ |H_u / ~|`):**
    If a fragment `Frag ⊆ H` contains `M` pairwise `~`-inequivalent histories `w : Fin M → H`,
    then ANY sound representation `R : H → Fin K` on `Frag` satisfies `M ≤ K`! -/
theorem theorem_mn_exact_card_lower_bound {H Ctx : Type} {Ω : Sort u}
    (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω)
    {Frag : H → Prop} {M K : Nat}
    (w : Fin M → H)
    (hmem : ∀ i : Fin M, Frag (w i))
    (hdist : ∀ i j : Fin M, i ≠ j → ¬ GenCtxEquiv C_legal Obs (w i) (w j))
    (R : H → Fin K) (hsound : IsSoundRepOn C_legal Obs Frag R) :
    M ≤ K := by
  apply fin_injective_le (fun i => R (w i))
  intro i j hR
  by_cases hij : i = j
  · exact hij
  · exfalso
    exact hdist i j hij (hsound (w i) (w j) (hmem i) (hmem j) hR)

/-- **Theorem 1.6 (Exact Bit-Width Lower Bound `b ≥ k` when `|H_u / ~| ≥ 2^k`):**
    Any `b`-bit local BK state (`Fin (2 ^ b)`) that is sound on a fragment with `≥ 2 ^ k`
    pairwise `~`-inequivalent histories MUST satisfy `k ≤ b`! -/
theorem theorem_mn_bit_lower_bound {H Ctx : Type} {Ω : Sort u}
    (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω)
    {Frag : H → Prop} {k b : Nat}
    (w : Fin (2 ^ k) → H)
    (hmem : ∀ i : Fin (2 ^ k), Frag (w i))
    (hdist : ∀ i j : Fin (2 ^ k), i ≠ j → ¬ GenCtxEquiv C_legal Obs (w i) (w j))
    (R : H → Fin (2 ^ b)) (hsound : IsSoundRepOn C_legal Obs Frag R) :
    k ≤ b :=
  nat_le_of_pow2_le (theorem_mn_exact_card_lower_bound C_legal Obs w hmem hdist R hsound)

/-- **Theorem 1.7 (Matching Achievability / Upper Bound for Finite Index `M`):**
    If every history in `Frag` is `~`-equivalent to one of `M` canonical representatives
    `rep : Fin M → H`, then there exists a sound representation `R : H → Fin M` on `Frag`! -/
theorem theorem_mn_finite_index_upper_bound {H Ctx : Type} {Ω : Sort u}
    (C_legal : Ctx → Prop) (Obs : Ctx → H → Ω)
    {Frag : H → Prop} {M : Nat} (hM : 0 < M)
    (rep : Fin M → H)
    (hcover : ∀ h, Frag h → ∃ i : Fin M, GenCtxEquiv C_legal Obs h (rep i)) :
    ∃ R : H → Fin M, IsSoundRepOn C_legal Obs Frag R := by
  classical
  let R : H → Fin M := fun h =>
    if hf : Frag h then Classical.choose (hcover h hf) else ⟨0, hM⟩
  refine ⟨R, ?_⟩
  intro h1 h2 hf1 hf2 hR
  have h1eq : GenCtxEquiv C_legal Obs h1 (rep (R h1)) := by
    dsimp only [R]; rw [dif_pos hf1]; exact Classical.choose_spec (hcover h1 hf1)
  have h2eq : GenCtxEquiv C_legal Obs h2 (rep (R h2)) := by
    dsimp only [R]; rw [dif_pos hf2]; exact Classical.choose_spec (hcover h2 hf2)
  rw [hR] at h1eq
  exact genCtxEquiv_trans h1eq (genCtxEquiv_symm h2eq)

/-! ### 1.2 Concrete S8S10 Observation Contexts & Strict 5-Level Refinement Chain -/

/-- A concrete S8S10 observation context `C[h]` wraps wire history `h` inside `pre · h · post`
    and tests a `dupPos >< dupNeg` annihilation collision from `pA` against `pB`. -/
structure ObsCtx where
  pre  : History
  post : History
  pA   : StreamPoint
  pB   : StreamPoint

/-- Exact S8S10 pair-decision observable: `dupPos` at `pA` annihilates `dupNeg` at `pB` across `C[h]`. -/
def S8S10Obs (C : ObsCtx) (h : History) : Prop :=
  evalWord (C.pre ++ h ++ C.post) C.pA = C.pB

/-- Level 1: Raw syntactic generator-word equality (`=`). -/
def RawWordEq (h1 h2 : History) : Prop := h1 = h2

/-- Level 2: Semantic group equality in Thompson's group `F` (`≡_F`). -/
def GroupEq (h1 h2 : History) : Prop :=
  ∀ p : StreamPoint, evalWord h1 p = evalWord h2 p

/-- Level 3: Reachable-domain action equality restricted to `D ⊆ StreamPoint`. -/
def ReachableDomainEq (D : StreamPoint → Prop) (h1 h2 : History) : Prop :=
  ∀ p : StreamPoint, D p → evalWord h1 p = evalWord h2 p

/-- Level 4: Myhill–Nerode contextual equivalence under legal contexts `C_legal`. -/
def MyhillNerodeEq (C_legal : ObsCtx → Prop) (h1 h2 : History) : Prop :=
  GenCtxEquiv C_legal S8S10Obs h1 h2

/-- Level 5: Dynamic net-aware observable equivalence under live contexts `C_Ge`. -/
def DynObsEquiv (C_Ge : ObsCtx → Prop) (h1 h2 : History) : Prop :=
  GenCtxEquiv C_Ge S8S10Obs h1 h2

/-- Upper-ray reachable query domain `UpRay m := { (s, f) | m ≤ s }`. -/
def UpRay (m : Nat) : StreamPoint → Prop := fun p => m ≤ p.1

/-- Empty query domain `∅` (no `dup` observers). -/
def EmptyObs : StreamPoint → Prop := fun _ => False

/-- Standard domain-respecting legal context class: every `C` whose pre-context lands `pA` in `D`. -/
def LegalCtxOn (D : StreamPoint → Prop) (C : ObsCtx) : Prop :=
  D (evalWord C.pre C.pA)

/-- Empty legal context class (e.g. `dup`-free or unpaired-polarity live component). -/
def EmptyCtx : ObsCtx → Prop := fun _ => False

/-- Helper: `S8S10Obs` equivalence implies equality of transported outputs when `LegalCtxOn D` is used. -/
theorem mn_on_domain_iff_reachable (D : StreamPoint → Prop) (h1 h2 : History) :
    MyhillNerodeEq (LegalCtxOn D) h1 h2 ↔ ReachableDomainEq D h1 h2 := by
  constructor
  · intro hmn p hp
    let C : ObsCtx := ⟨[], [], p, evalWord h2 p⟩
    have hC : LegalCtxOn D C := by simpa [LegalCtxOn, C, evalWord] using hp
    have hobs : S8S10Obs C h1 = S8S10Obs C h2 := hmn C hC
    have hr : S8S10Obs C h2 := by simp [S8S10Obs, C, List.append_nil]
    rw [← hobs] at hr
    simpa [S8S10Obs, C, List.append_nil] using hr
  · intro hdom C hC
    have heq : evalWord (C.pre ++ h1 ++ C.post) C.pA = evalWord (C.pre ++ h2 ++ C.post) C.pA := by
      simp only [evalWord_append]
      rw [hdom (evalWord C.pre C.pA) hC]
    simp only [S8S10Obs, heq]

/-- **Theorem 1.8 (S8S10 Congruence on Domain `D`):**
    If `u` preserves `D` (`∀ p, D p → D (evalWord u p)`), then `MyhillNerodeEq (LegalCtxOn D)`
    is preserved under arbitrary pre-composition by `u` and arbitrary post-composition by ANY `v`! -/
theorem theorem_s8s10_congruence_on_domain (D : StreamPoint → Prop) (u v : History)
    (hpres : ∀ p, D p → D (evalWord u p))
    {h1 h2 : History} (heq : MyhillNerodeEq (LegalCtxOn D) h1 h2) :
    MyhillNerodeEq (LegalCtxOn D) (u ++ h1 ++ v) (u ++ h2 ++ v) := by
  apply theorem_mn_congruence_general (LegalCtxOn D) S8S10Obs
    (fun h => u ++ h ++ v)
    (fun C => ⟨C.pre ++ u, v ++ C.post, C.pA, C.pB⟩)
  · intro C hC
    dsimp only [LegalCtxOn] at hC ⊢
    rw [evalWord_append]
    exact hpres (evalWord C.pre C.pA) hC
  · intro C h _
    simp only [S8S10Obs, List.append_assoc]
  · exact heq

/-- **Theorem 1.9 (5-Level Refinement Chain Monotonicity):**
    Whenever every context in `C_legal` lands in `D` (`∀ C, C_legal C → LegalCtxOn D C`) and
    every dynamically reachable context in `C_Ge` is legal (`∀ C, C_Ge C → C_legal C`):
    `RawWordEq ⊆ GroupEq ⊆ ReachableDomainEq D ⊆ MyhillNerodeEq C_legal ⊆ DynObsEquiv C_Ge`. -/
theorem theorem_refinement_chain_monotone
    {D : StreamPoint → Prop} {C_legal C_Ge : ObsCtx → Prop}
    (hLegalInD : ∀ C, C_legal C → LegalCtxOn D C)
    (hDynInLegal : ∀ C, C_Ge C → C_legal C)
    {h1 h2 : History} :
    (RawWordEq h1 h2 → GroupEq h1 h2) ∧
    (GroupEq h1 h2 → ReachableDomainEq D h1 h2) ∧
    (ReachableDomainEq D h1 h2 → MyhillNerodeEq C_legal h1 h2) ∧
    (MyhillNerodeEq C_legal h1 h2 → DynObsEquiv C_Ge h1 h2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h p; subst h; rfl
  · intro h p _; exact h p
  · intro hdom C hC
    have hD : D (evalWord C.pre C.pA) := hLegalInD C hC
    have heq : evalWord (C.pre ++ h1 ++ C.post) C.pA = evalWord (C.pre ++ h2 ++ C.post) C.pA := by
      simp only [evalWord_append]
      rw [hdom (evalWord C.pre C.pA) hD]
    simp only [S8S10Obs, heq]
  · intro hmn C hC
    exact hmn C (hDynInLegal C hC)

/-- **Theorem 1.10 (Strict Separation 1: `RawWordEq ⊊ GroupEq`):**
    `[gX0, gX0i]` and `[]` are equal in Thompson's group `F`, yet syntactically distinct. -/
theorem theorem_sep_raw_vs_group :
    ∃ h1 h2 : History, GroupEq h1 h2 ∧ ¬ RawWordEq h1 h2 := by
  refine ⟨[gX0, gX0i], [], ?_, fun h => by cases h⟩
  intro p
  simpa [evalWord, gX0, gX0i] using evalGen_rev_left gX0 p

/-- **Theorem 1.11 (Strict Separation 2: `GroupEq ⊊ ReachableDomainEq (UpRay 1)`):**
    `a0F ∈ F_{(0,1)}^{cpt}` agrees with `[]` on every point in `UpRay 1`, yet `a0F ≢_F []`. -/
theorem theorem_sep_group_vs_reachable :
    ∃ h1 h2 : History, ReachableDomainEq (UpRay 1) h1 h2 ∧ ¬ GroupEq h1 h2 := by
  refine ⟨a0F, [], ?_, ?_⟩
  · intro ⟨s, f⟩ hs
    exact theorem_a0F_in_F01Cpt.1 s f hs
  · intro hgrp
    exact theorem_a0F_moves_stream0 (hgrp (0, stream0))

/-- **Theorem 1.12 (Strict Separation 3: `ReachableDomainEq (UpRay 1) ⊊ MyhillNerodeEq C_slot`):**
    When legal contexts only observe targets outside slot `1` (e.g. `LegalCtxOn (UpRay 2)` inside
    `UpRay 1`), `liftWord a0F 1` and `[]` are Myhill–Nerode equivalent yet disagree on `UpRay 1`! -/
theorem theorem_sep_reachable_vs_mn_restricted :
    let C_sub : ObsCtx → Prop := LegalCtxOn (UpRay 2)
    (∀ C, C_sub C → LegalCtxOn (UpRay 1) C) ∧
    ∃ h1 h2 : History, MyhillNerodeEq C_sub h1 h2 ∧ ¬ ReachableDomainEq (UpRay 1) h1 h2 := by
  refine ⟨fun C hC => Nat.le_trans (by decide : 1 ≤ 2) hC, liftWord a0F 1, [], ?_, ?_⟩
  · rw [mn_on_domain_iff_reachable]
    intro ⟨s, f⟩ hs
    dsimp only [UpRay] at hs
    exact (theorem_lift_f01_disjoint_support theorem_a0F_in_F01Cpt 1).1 s f (by omega)
  · intro hdom
    have h1 := hdom (1, stream0) (Nat.le_refl 1)
    have hdisj := theorem_lift_f01_disjoint_support theorem_a0F_in_F01Cpt 1
    rw [hdisj.2 stream0] at h1
    apply theorem_a0F_moves_stream0
    have hsnd : (evalWord a0F (0, stream0)).2 = stream0 := congrArg Prod.snd h1
    exact Prod.ext (theorem_a0F_in_F01Cpt.2 stream0) hsnd

/-- **Theorem 1.13 (Strict Separation 4a: `MyhillNerodeEq (LegalCtxOn (UpRay 1)) ⊊ DynObsEquiv (LegalCtxOn (UpRay 2))`):**
    Dynamic depth lower bound `d_min = 2` strictly coarsens static `UpRay 1` contextual equivalence! -/
theorem theorem_sep_mn_vs_dyn_depth :
    ∃ h1 h2 : History,
      DynObsEquiv (LegalCtxOn (UpRay 2)) h1 h2 ∧
      ¬ MyhillNerodeEq (LegalCtxOn (UpRay 1)) h1 h2 := by
  rcases theorem_sep_reachable_vs_mn_restricted.2 with ⟨h1, h2, hdyn, hnotdom⟩
  refine ⟨h1, h2, hdyn, ?_⟩
  intro hmn
  exact hnotdom ((mn_on_domain_iff_reachable (UpRay 1) h1 h2).1 hmn)

/-- **Theorem 1.14 (Strict Separation 4b: `MyhillNerodeEq (LegalCtxOn (UpRay 1)) ⊊ DynObsEquiv EmptyCtx`):**
    When a live component has no observable `dupPos >< dupNeg` collisions (`EmptyCtx`),
    even `[gX0]` collapses to `[]` under `~_{G,e}` while remaining separated under `~`! -/
theorem theorem_sep_mn_vs_dyn_empty :
    ∃ h1 h2 : History,
      DynObsEquiv EmptyCtx h1 h2 ∧
      ¬ MyhillNerodeEq (LegalCtxOn (UpRay 1)) h1 h2 := by
  refine ⟨[gX0], [], fun _ h => False.elim h, ?_⟩
  intro hmn
  have hdom := (mn_on_domain_iff_reachable (UpRay 1) [gX0] []).1 hmn
  have h1 := hdom (1, stream0) (Nat.le_refl 1)
  have hslot := congrArg Prod.fst h1
  simp [evalWord, evalGen, gX0] at hslot

/-! ============================================================================
    PART 2 — Exact Asymptotic Index Classification across Fragments
    ============================================================================ -/

/-- Canonical S8S10 static legal context class: all contexts entering wire `h` on `UpRay 1`. -/
abbrev S8S10Legal : ObsCtx → Prop := LegalCtxOn (UpRay 1)

/-! ### 2A. EAL Fragment — Exact Myhill–Nerode Index `M(u) = 1` (`0` bits required!) -/

/-- EAL static-level wire histories: generated inductively by empty history, concatenation,
    and balanced cancellation pairs `w ++ revWord w` (zero non-trivial shift across boxes). -/
inductive IsEALHistory : History → Prop where
  | nil : IsEALHistory []
  | cancel (w : History) : IsEALHistory (w ++ revWord w)
  | append {h1 h2 : History} : IsEALHistory h1 → IsEALHistory h2 → IsEALHistory (h1 ++ h2)

theorem isEALHistory_groupEq_nil {h : History} (hEAL : IsEALHistory h) : GroupEq h [] := by
  induction hEAL with
  | nil => intro p; rfl
  | cancel w =>
    intro p
    rw [evalWord_append, evalWord_rev_left]
    rfl
  | append _ _ ih1 ih2 =>
    intro p
    rw [evalWord_append, ih1 p]
    exact ih2 p

/-- **Theorem 2.1 (EAL Fragment — Exact Index `M(u) = 1`, `0` Bits Sufficient & Necessary):**
    1. Every two EAL histories are Myhill–Nerode equivalent (`h1 ~ h2`).
    2. The constant `0`-bit (`Fin (2 ^ 0) = Fin 1`) representation is 100% sound on ALL EAL histories.
    3. Every sound representation on EAL has cardinality `≥ 1` (since `[]` is in EAL),
       pinning the exact index to `M(u) = 1` (`log_2 1 = 0` bits)! -/
theorem theorem_eal_exact_index_one :
    (∀ h1 h2, IsEALHistory h1 → IsEALHistory h2 → MyhillNerodeEq S8S10Legal h1 h2) ∧
    (∃ R : History → Fin (2 ^ 0), IsSoundRepOn S8S10Legal S8S10Obs IsEALHistory R) ∧
    (∀ (K : Nat) (R : History → Fin K), IsSoundRepOn S8S10Legal S8S10Obs IsEALHistory R → 1 ≤ K) := by
  have hall : ∀ h1 h2, IsEALHistory h1 → IsEALHistory h2 → MyhillNerodeEq S8S10Legal h1 h2 := by
    intro h1 h2 he1 he2
    rw [mn_on_domain_iff_reachable]
    intro p _
    rw [isEALHistory_groupEq_nil he1 p, isEALHistory_groupEq_nil he2 p]
  refine ⟨hall, ?_, ?_⟩
  · refine ⟨fun _ => ⟨0, by decide⟩, fun h1 h2 he1 he2 _ => hall h1 h2 he1 he2⟩
  · intro K R hsound
    exact theorem_mn_exact_card_lower_bound S8S10Legal S8S10Obs
      (fun _ : Fin 1 => [])
      (fun _ => IsEALHistory.nil)
      (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
      R hsound

/-- **Theorem 2.2 (Observer-Side EAL / `dup`-Free Fragment — `M(u) = 1`, `0` Bits on ALL Histories):**
    Under empty (`dup`-free) contexts `EmptyCtx`, ALL histories collapse to `1` class (`0` bits)! -/
theorem theorem_eal_dup_free_index_one :
    (∀ h1 h2 : History, MyhillNerodeEq EmptyCtx h1 h2) ∧
    (∃ R : History → Fin (2 ^ 0), IsSoundRep EmptyCtx S8S10Obs R) :=
  ⟨fun _ _ _ h => False.elim h, ⟨fun _ => ⟨0, by decide⟩, fun _ _ _ _ h => False.elim h⟩⟩

/-! ### 2B. Pure Abelian / `x_0`-Shift Fragment (`RC2^k`) &
        State-Index vs Compressed-DAG/Pow-Size Separation -/

/-- Pure positive `x_0`-shift word of height `k`: `x_0^k`. -/
def shiftWord (k : Nat) : History := List.replicate k gX0

theorem shiftWord_length (k : Nat) : (shiftWord k).length = k :=
  List.length_replicate

theorem shiftWord_add (a b : Nat) : shiftWord (a + b) = shiftWord a ++ shiftWord b := by
  induction a with
  | zero => simp [shiftWord]
  | succ a _ =>
    rw [Nat.succ_add]
    simp [shiftWord, List.replicate_succ]

/-- Exact action of `shiftWord k` on `UpRay 1`: `(s, f) ↦ (s + k, f)` for all `s ≥ 1`. -/
theorem evalWord_shiftWord_ge1 (k : Nat) (s : Nat) (f : Nat → Bool) (hs : 1 ≤ s) :
    evalWord (shiftWord k) (s, f) = (s + k, f) := by
  induction k generalizing s with
  | zero => simp [shiftWord, evalWord]
  | succ k ih =>
    simp only [shiftWord, List.replicate_succ, evalWord]
    have hstep : evalGen gX0 (s, f) = (s + 1, f) := by
      simp [evalGen, gX0, show ¬(s = 0) by omega]
    rw [hstep]
    change evalWord (shiftWord k) (s + 1, f) = (s + (k + 1), f)
    rw [ih (s + 1) (by omega)]
    exact Prod.ext (by omega) rfl

/-- Distinct positive `x_0`-shifts are ALWAYS Myhill–Nerode distinguishable under `S8S10Legal`! -/
theorem shiftWord_mn_distinguishable {k1 k2 : Nat} (hne : k1 ≠ k2) :
    ¬ MyhillNerodeEq S8S10Legal (shiftWord k1) (shiftWord k2) := by
  intro hmn
  have hdom := (mn_on_domain_iff_reachable (UpRay 1) (shiftWord k1) (shiftWord k2)).1 hmn
  have h1 := hdom (1, stream0) (Nat.le_refl 1)
  rw [evalWord_shiftWord_ge1 k1 1 stream0 (Nat.le_refl 1),
      evalWord_shiftWord_ge1 k2 1 stream0 (Nat.le_refl 1)] at h1
  have hslot : 1 + k1 = 1 + k2 := congrArg Prod.fst h1
  omega

/-- Linear-length pure `x_0`-shift fragment of word length `≤ u`. -/
def LinShiftFrag (u : Nat) (h : History) : Prop :=
  ∃ k : Nat, k ≤ u ∧ h = shiftWord k

/-- **Theorem 2.3 (Linear-Length `x_0`-Shift Fragment — Exact Index `M(u) = u + 1 = Θ(u)`):**
    1. Every sound representation on `LinShiftFrag u` requires at least `u + 1` states.
    2. There exists a sound representation on `LinShiftFrag u` using exactly `u + 1` states! -/
theorem theorem_linear_shift_exact_index (u : Nat) :
    (∀ (K : Nat) (R : History → Fin K),
      IsSoundRepOn S8S10Legal S8S10Obs (LinShiftFrag u) R → u + 1 ≤ K) ∧
    (∃ R : History → Fin (u + 1),
      IsSoundRepOn S8S10Legal S8S10Obs (LinShiftFrag u) R) := by
  constructor
  · intro K R hsound
    exact theorem_mn_exact_card_lower_bound S8S10Legal S8S10Obs
      (fun i : Fin (u + 1) => shiftWord i.val)
      (fun i => ⟨i.val, Nat.le_of_lt_succ i.isLt, rfl⟩)
      (fun i j hij => shiftWord_mn_distinguishable (fun hv => hij (Fin.ext hv)))
      R hsound
  · refine ⟨fun h =>
      if hle : h.length ≤ u then ⟨h.length, Nat.lt_succ_of_le hle⟩ else ⟨0, Nat.zero_lt_succ u⟩, ?_⟩
    rintro h1 h2 ⟨k1, hk1, rfl⟩ ⟨k2, hk2, rfl⟩ hR
    have hlen1 : (shiftWord k1).length ≤ u := by rw [shiftWord_length]; exact hk1
    have hlen2 : (shiftWord k2).length ≤ u := by rw [shiftWord_length]; exact hk2
    simp only [hlen1, hlen2, ↓reduceDIte] at hR
    have heq : k1 = k2 := by
      have hv := congrArg Fin.val hR
      simpa [shiftWord_length] using hv
    subst heq
    exact genCtxEquiv_refl S8S10Legal S8S10Obs _

/-- Compressed BK Shift Expression / DAG language supporting squaring (`dbl`) and `Pow` (`pow2`). -/
inductive ShiftExpr where
  | zero : ShiftExpr
  | one  : ShiftExpr
  | add  : ShiftExpr → ShiftExpr → ShiftExpr
  | dbl  : ShiftExpr → ShiftExpr           -- DAG sharing node: `e ↦ e · e` (1 node!)
  | pow2 : Nat → ShiftExpr                 -- `RC2^k` / `Pow` primitive: `x_0^{2^k}`
  deriving Repr, DecidableEq

/-- Semantic height (exponent of `x_0`) denoted by a `ShiftExpr`. -/
def ShiftExpr.height : ShiftExpr → Nat
  | .zero     => 0
  | .one      => 1
  | .add a b  => a.height + b.height
  | .dbl a    => 2 * a.height
  | .pow2 k   => 2 ^ k

/-- DAG node count of a `ShiftExpr` (`dbl` counts as 1 shared node, not 2 copies!). -/
def ShiftExpr.dagSize : ShiftExpr → Nat
  | .zero     => 1
  | .one      => 1
  | .add a b  => 1 + a.dagSize + b.dagSize
  | .dbl a    => 1 + a.dagSize
  | .pow2 _   => 1

/-- Uncompressed generator history denoted by a `ShiftExpr`. -/
def ShiftExpr.toHistory (e : ShiftExpr) : History :=
  shiftWord e.height

/-- Repeated-squaring DAG `sqDAG u`: `u` nested `dbl` nodes over `one`, height `2^u`, DAG size `u + 1`. -/
def sqDAG : Nat → ShiftExpr
  | 0     => .one
  | u + 1 => .dbl (sqDAG u)

theorem sqDAG_height (u : Nat) : (sqDAG u).height = 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    simp [sqDAG, ShiftExpr.height, ih, Nat.pow_succ, Nat.mul_comm]

theorem sqDAG_dagSize (u : Nat) : (sqDAG u).dagSize = u + 1 := by
  induction u with
  | zero => rfl
  | succ u ih => simp [sqDAG, ShiftExpr.dagSize, ih]; omega

/-- Binary Horner DAG encoding any `n : Nat` using `u` bit steps (DAG size `≤ 2 * u + 1`). -/
def binDAG : Nat → Nat → ShiftExpr
  | 0, _     => .zero
  | u + 1, n =>
    let q := binDAG u (n / 2)
    if n % 2 = 1 then .add (.dbl q) .one else .dbl q

theorem binDAG_height (u n : Nat) (hn : n < 2 ^ u) : (binDAG u n).height = n := by
  induction u generalizing n with
  | zero =>
    simp at hn
    subst hn
    rfl
  | succ u ih =>
    have hhalf : n / 2 < 2 ^ u := by
      rw [Nat.pow_succ] at hn
      omega
    simp only [binDAG]
    split
    · rename_i hmod
      simp only [ShiftExpr.height, ih (n / 2) hhalf]
      omega
    · rename_i hmod
      simp only [ShiftExpr.height, ih (n / 2) hhalf]
      omega

theorem binDAG_dagSize_le (u n : Nat) : (binDAG u n).dagSize ≤ 3 * u + 1 := by
  induction u generalizing n with
  | zero => simp [binDAG, ShiftExpr.dagSize]
  | succ u ih =>
    simp only [binDAG]
    split
    · simp only [ShiftExpr.dagSize]
      have h := ih (n / 2)
      omega
    · simp only [ShiftExpr.dagSize]
      have h := ih (n / 2)
      omega

/-- The full `u`-step binary-squaring shift family `{ shiftWord n | n < 2^u }`. -/
def BinShiftDAGFrag (u : Nat) (h : History) : Prop :=
  ∃ n : Nat, n < 2 ^ u ∧ h = (binDAG u n).toHistory

/-- **Theorem 2.4 (Binary-Squaring DAG Family — Exact Exponential Index `M(u) = 2^u`, `u` Bits Forced):**
    1. Every `n < 2^u` is produced by a `ShiftExpr` DAG of size `≤ 3 * u + 1 = O(u)`.
    2. All `2^u` resulting histories are pairwise Myhill–Nerode distinguishable under `S8S10Legal`.
    3. Any `b`-bit sound representation on `BinShiftDAGFrag u` MUST satisfy `u ≤ b`! -/
theorem theorem_binary_dag_shift_exp_index (u : Nat) :
    (∀ n : Nat, n < 2 ^ u → (binDAG u n).dagSize ≤ 3 * u + 1) ∧
    (∀ (b : Nat) (R : History → Fin (2 ^ b)),
      IsSoundRepOn S8S10Legal S8S10Obs (BinShiftDAGFrag u) R → u ≤ b) := by
  refine ⟨fun n _ => binDAG_dagSize_le u n, ?_⟩
  intro b R hsound
  apply theorem_mn_bit_lower_bound S8S10Legal S8S10Obs
    (fun i : Fin (2 ^ u) => (binDAG u i.val).toHistory)
    (fun i => ⟨i.val, i.isLt, rfl⟩)
    ?_ R hsound
  intro i j hij
  dsimp only [ShiftExpr.toHistory]
  rw [binDAG_height u i.val i.isLt, binDAG_height u j.val j.isLt]
  exact shiftWord_mn_distinguishable (fun hv => hij (Fin.ext hv))

/-- Pure `RC2^k` / `Pow` power-of-2 height subfamily for exponents `k < u`: `{ x_0^{2^k} | k < u }`. -/
def Pow2ShiftFrag (u : Nat) (h : History) : Prop :=
  ∃ k : Nat, k < u ∧ h = (ShiftExpr.pow2 k).toHistory

/-- **Theorem 2.5 (Crucial State-Index vs Compressed-DAG/Pow-Size Separation):**
    Let `u = 2 ^ b` (so `b = log_2 u` bits). Compare:
    1. **Ambient Shift Space (`BinShiftDAGFrag u`)**: Contains ALL `Pow2ShiftFrag u` histories
       (since `2^k < 2^u` for `k < u`), has maximum height `2^{u-1}` (exponential uncompressed word
       length `(shiftWord (2^(u-1))).length = 2^(u-1)`), and ambient Myhill–Nerode index `2^u`,
       forcing `≥ u = 2^b` bits on any representation sound over the full ambient shift space!
    2. **Compressed `Pow` Subfamily (`Pow2ShiftFrag (2^b)`)**: Despite containing heights up to
       `2^{2^b - 1}` inside an ambient `2^{2^b}`-state Myhill–Nerode quotient, the `Pow2` subfamily
       admits an EXACT sound **`b`-bit** (`Fin (2^b)`) compressed representation (`k ↦ k`)!
    3. **Exact `Pow` Lower Bound**: Moreover, all `2^b` powers `2^k` (`k < 2^b`) are pairwise
       Myhill–Nerode distinguishable, so `b` bits is BOTH necessary AND sufficient on `Pow2ShiftFrag (2^b)`! -/
theorem theorem_pow2_state_index_vs_compressed_size_separation (b : Nat) :
    let u := 2 ^ b
    -- (1) Every `Pow2` history lies inside the ambient `2^u`-index shift space `BinShiftDAGFrag u`:
    (∀ h, Pow2ShiftFrag u h → BinShiftDAGFrag u h) ∧
    -- (2) Ambient shift space forces `≥ u = 2^b` bits:
    (∀ (b_amb : Nat) (R : History → Fin (2 ^ b_amb)),
      IsSoundRepOn S8S10Legal S8S10Obs (BinShiftDAGFrag u) R → u ≤ b_amb) ∧
    -- (3) Uncompressed word length of the top `Pow2` element is exponential `2^(u - 1)`:
    (ShiftExpr.pow2 (u - 1)).toHistory.length = 2 ^ (u - 1) ∧
    -- (4) YET `Pow2ShiftFrag u` admits a sound compressed representation in ONLY `b` bits (`Fin (2^b)`):
    (∃ R_pow : History → Fin (2 ^ b),
      IsSoundRepOn S8S10Legal S8S10Obs (Pow2ShiftFrag u) R_pow) ∧
    -- (5) And `b` bits is exact (lower bound `2^b` distinguishable classes in `Pow2ShiftFrag u`):
    (∀ (b_sub : Nat) (R : History → Fin (2 ^ b_sub)),
      IsSoundRepOn S8S10Legal S8S10Obs (Pow2ShiftFrag u) R → b ≤ b_sub) := by
  intro u
  have hu_pos : 0 < u := Nat.pow_pos (by omega)
  have hpow2_inj : ∀ k1 k2 : Nat, 2 ^ k1 = 2 ^ k2 → k1 = k2 := by
    intro k1 k2 h
    have h1 : k1 ≤ k2 := nat_le_of_pow2_le (Nat.le_of_eq h)
    have h2 : k2 ≤ k1 := nat_le_of_pow2_le (Nat.le_of_eq h.symm)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro h ⟨k, hk, rfl⟩
    have hpow_lt : 2 ^ k < 2 ^ u := by
      have hle : 2 ^ (k + 1) ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) hk
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      rw [Nat.pow_succ] at hle
      omega
    refine ⟨2 ^ k, hpow_lt, ?_⟩
    simp only [ShiftExpr.toHistory, ShiftExpr.height]
    rw [binDAG_height u (2 ^ k) hpow_lt]
  · exact (theorem_binary_dag_shift_exp_index u).2
  · simp [ShiftExpr.toHistory, ShiftExpr.height, shiftWord_length]
  · -- Sound `b`-bit representation via `Nat.log2 h.length`!
    refine ⟨fun h =>
      let e := Nat.log2 h.length
      if he : e < 2 ^ b then ⟨e, he⟩ else ⟨0, hu_pos⟩, ?_⟩
    rintro h1 h2 ⟨k1, hk1, rfl⟩ ⟨k2, hk2, rfl⟩ hR
    have hlog : ∀ k : Nat, Nat.log2 (ShiftExpr.pow2 k).toHistory.length = k := by
      intro k
      simp only [ShiftExpr.toHistory, ShiftExpr.height, shiftWord_length]
      induction k with
      | zero => decide
      | succ k ih =>
        have hpos : 2 ≤ 2 ^ (k + 1) := by
          have : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
          rw [Nat.pow_succ]; omega
        rw [Nat.log2_eq_iff (by omega)]
        constructor
        · exact Nat.le_refl _
        · rw [Nat.pow_succ]
          have : 0 < 2 ^ (k + 1) := Nat.pow_pos (by omega)
          omega
    dsimp only at hR
    rw [hlog k1, hlog k2, dif_pos hk1, dif_pos hk2] at hR
    have hk : k1 = k2 := congrArg Fin.val hR
    subst hk
    exact genCtxEquiv_refl S8S10Legal S8S10Obs _
  · intro b_sub R hsound
    apply theorem_mn_bit_lower_bound S8S10Legal S8S10Obs
      (fun i : Fin (2 ^ b) => (ShiftExpr.pow2 i.val).toHistory)
      (fun i => ⟨i.val, i.isLt, rfl⟩)
      ?_ R hsound
    intro i j hij
    dsimp only [ShiftExpr.toHistory, ShiftExpr.height]
    apply shiftWord_mn_distinguishable
    intro heq
    exact hij (Fin.ext (hpow2_inj i.val j.val heq))

/-! ### 2C. Non-Abelian `B_b` Binary-Chain Fragment (`M(u) ≥ 2^u`, `≥ u` Bits Forced!) -/

/-- `B_b` Non-Abelian Binary-Chain history on `UpRay 1`:
    `bbChain u x = ∏_{i=0}^{u-1} lift(a0F, i + 1)^{x_i}`, where `a0F ∈ [F, F] ∩ F_{(0,1)}^{cpt}`. -/
def bbChain (x : Nat → Bool) : Nat → History
  | 0     => []
  | u + 1 => bbChain x u ++ (if x u then liftWord a0F (u + 1) else [])

/-- Word length of `bbChain x u` is strictly linear: `≤ 6 * u`. -/
theorem bbChain_length_le (x : Nat → Bool) (u : Nat) :
    (bbChain x u).length ≤ 6 * u := by
  induction u with
  | zero => simp [bbChain]
  | succ u ih =>
    simp only [bbChain, List.length_append]
    cases x u
    · simp; omega
    · have ha : (liftWord a0F (u + 1)).length = 6 := by
        rw [liftWord_length]; decide
      simp only [↓reduceIte, ha]
      omega

/-- Exact slot-by-slot action of `bbChain x u`:
    On slot `s = i + 1` (`i < u`), it acts as `a0F` iff `x i = true`, and fixes EVERY other slot
    (including slot `0` AND all slots `s ≥ u + 1` — zero net `x_0`-shift!). -/
theorem evalWord_bbChain_slot (x : Nat → Bool) (u : Nat) :
    ∀ s f,
      evalWord (bbChain x u) (s, f) =
        if 1 ≤ s ∧ s ≤ u ∧ x (s - 1) = true then
          (s, (evalWord a0F (0, f)).2)
        else (s, f) := by
  induction u with
  | zero =>
    intro s f
    have hnot : ¬(1 ≤ s ∧ s ≤ 0 ∧ x (s - 1) = true) := by omega
    simp only [bbChain, evalWord, hnot, ↓reduceIte]
  | succ u ih =>
    intro s f
    simp only [bbChain, evalWord_append]
    rw [ih s f]
    have hdisj := theorem_lift_f01_disjoint_support theorem_a0F_in_F01Cpt (u + 1)
    by_cases hband : 1 ≤ s ∧ s ≤ u
    · have hne : s ≠ u + 1 := by omega
      have hband1 : 1 ≤ s ∧ s ≤ u + 1 := by omega
      by_cases hx : x (s - 1) = true
      · simp only [hband.1, hband.2, hx, and_self, ↓reduceIte, hband1.2]
        cases x u <;> simp [evalWord, hdisj.1 s _ hne]
      · simp only [hband.1, hband.2, hx, hband1.2]
        cases x u <;> simp [evalWord, hdisj.1 s _ hne]
    · by_cases heq : s = u + 1
      · subst heq
        have hnot1 : ¬(1 ≤ u + 1 ∧ u + 1 ≤ u ∧ x (u + 1 - 1) = true) := by omega
        simp only [hnot1, ↓reduceIte]
        have h1 : 1 ≤ u + 1 := by omega
        have h2 : u + 1 ≤ u + 1 := Nat.le_refl _
        have hsub : u + 1 - 1 = u := by omega
        cases hxu : x u
        · simp [evalWord, hsub, hxu]
        · simp [h1, h2, hsub, hxu, hdisj.2 f]
      · have hnot1 : ¬(1 ≤ s ∧ s ≤ u ∧ x (s - 1) = true) := fun h => hband ⟨h.1, h.2.1⟩
        have hnot2 : ¬(1 ≤ s ∧ s ≤ u + 1 ∧ x (s - 1) = true) := by
          intro h; apply hband; omega
        simp only [hnot1, hnot2, ↓reduceIte]
        cases x u <;> simp [evalWord, hdisj.1 s _ heq]

/-- Decode `n : Fin (2 ^ u)` to its `u`-bit indicator function `Nat → Bool`. -/
def bitsOfNat (n : Nat) (i : Nat) : Bool :=
  (n / 2 ^ i) % 2 == 1

/-- Two distinct naturals `< 2 ^ u` differ at some bit position `i < u`. -/
theorem bitsOfNat_diff :
    ∀ {u m n : Nat}, m < 2 ^ u → n < 2 ^ u → m ≠ n → ∃ i : Nat, i < u ∧ bitsOfNat m i ≠ bitsOfNat n i := by
  intro u
  induction u with
  | zero =>
    intro m n hm hn hne
    simp at hm hn; omega
  | succ u ih =>
    intro m n hm hn hne
    by_cases hbit : m % 2 ≠ n % 2
    · refine ⟨0, Nat.zero_lt_succ u, ?_⟩
      simp only [bitsOfNat, Nat.pow_zero, Nat.div_one]
      have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
      have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hm2 with h0 | h1 <;> rcases hn2 with k0 | k1 <;> simp_all
    · have hdiv_ne : m / 2 ≠ n / 2 := by omega
      have hm' : m / 2 < 2 ^ u := by rw [Nat.pow_succ] at hm; omega
      have hn' : n / 2 < 2 ^ u := by rw [Nat.pow_succ] at hn; omega
      rcases ih hm' hn' hdiv_ne with ⟨i, hi, hdiff⟩
      refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
      simpa [bitsOfNat, Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul] using hdiff

/-- The `B_b` Binary-Chain fragment of parameter `u`. -/
def BBChainFrag (u : Nat) (h : History) : Prop :=
  ∃ n : Nat, n < 2 ^ u ∧ h = bbChain (bitsOfNat n) u

/-- **Theorem 2.6 (`B_b` Binary-Chain Fragment — Exponential Myhill–Nerode Index `M(u) ≥ 2^u` & `≥ u` Bits):**
    1. Every `h ∈ BBChainFrag u` has linear word length `≤ 6 * u` and fixes all slots `s ≥ u + 1`
       (and slot `0`), so its net `x_0`-shift / Abelian height is ZERO!
    2. All `2 ^ u` histories `bbChain (bitsOfNat n) u` (`n < 2 ^ u`) are **pairwise contextually
       distinguishable** under `S8S10Legal` (`UpRay 1`) contexts!
    3. Any sound representation `R : History → Fin K` requires `K ≥ 2 ^ u`, and any `b`-bit
       representation requires `b ≥ u` bits (`M(u) ≥ 2^{Ω(|h|)}`)! -/
theorem theorem_bbChain_exp_distinguishable (u : Nat) :
    (∀ h, BBChainFrag u h → h.length ≤ 6 * u ∧ ∀ s f, u + 1 ≤ s → evalWord h (s, f) = (s, f)) ∧
    (∀ (i j : Fin (2 ^ u)), i ≠ j →
      ¬ MyhillNerodeEq S8S10Legal (bbChain (bitsOfNat i.val) u) (bbChain (bitsOfNat j.val) u)) ∧
    (∀ (K : Nat) (R : History → Fin K),
      IsSoundRepOn S8S10Legal S8S10Obs (BBChainFrag u) R → 2 ^ u ≤ K) ∧
    (∀ (b : Nat) (R : History → Fin (2 ^ b)),
      IsSoundRepOn S8S10Legal S8S10Obs (BBChainFrag u) R → u ≤ b) := by
  have hdist : ∀ (i j : Fin (2 ^ u)), i ≠ j →
      ¬ MyhillNerodeEq S8S10Legal (bbChain (bitsOfNat i.val) u) (bbChain (bitsOfNat j.val) u) := by
    intro i j hij hmn
    have hvalne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
    rcases bitsOfNat_diff i.isLt j.isLt hvalne with ⟨k, hk, hdiff⟩
    have hdom := (mn_on_domain_iff_reachable (UpRay 1) _ _).1 hmn
    have hact := hdom (k + 1, stream0) (show 1 ≤ k + 1 by omega)
    rw [evalWord_bbChain_slot (bitsOfNat i.val) u (k + 1) stream0,
        evalWord_bbChain_slot (bitsOfNat j.val) u (k + 1) stream0] at hact
    have h1 : 1 ≤ k + 1 := by omega
    have h2 : k + 1 ≤ u := by omega
    have hsub : k + 1 - 1 = k := by omega
    simp only [h1, h2, hsub, true_and] at hact
    cases hbi : bitsOfNat i.val k <;> cases hbj : bitsOfNat j.val k
    · exact hdiff (hbi.trans hbj.symm)
    · rw [hbi, hbj] at hact
      simp only [Bool.false_eq_true, ↓reduceIte] at hact
      apply theorem_a0F_moves_stream0
      have hsnd : (evalWord a0F (0, stream0)).2 = stream0 := (congrArg Prod.snd hact).symm
      exact Prod.ext (theorem_a0F_in_F01Cpt.2 stream0) hsnd
    · rw [hbi, hbj] at hact
      simp only [Bool.false_eq_true, ↓reduceIte] at hact
      apply theorem_a0F_moves_stream0
      have hsnd : (evalWord a0F (0, stream0)).2 = stream0 := congrArg Prod.snd hact
      exact Prod.ext (theorem_a0F_in_F01Cpt.2 stream0) hsnd
    · exact hdiff (hbi.trans hbj.symm)
  refine ⟨?_, hdist, ?_, ?_⟩
  · rintro h ⟨n, _, rfl⟩
    refine ⟨bbChain_length_le _ u, fun s f hs => ?_⟩
    rw [evalWord_bbChain_slot]
    have hnot : ¬(1 ≤ s ∧ s ≤ u ∧ bitsOfNat n (s - 1) = true) := by omega
    simp [hnot]
  · intro K R hsound
    exact theorem_mn_exact_card_lower_bound S8S10Legal S8S10Obs
      (fun i : Fin (2 ^ u) => bbChain (bitsOfNat i.val) u)
      (fun i => ⟨i.val, i.isLt, rfl⟩)
      hdist R hsound
  · intro b R hsound
    exact theorem_mn_bit_lower_bound S8S10Legal S8S10Obs
      (fun i : Fin (2 ^ u) => bbChain (bitsOfNat i.val) u)
      (fun i => ⟨i.val, i.isLt, rfl⟩)
      hdist R hsound

/-- **Theorem 2.7 (Non-Abelian Witness inside `UpRay 1`):**
    `liftWord (a0F ++ b0F) 1` and `liftWord (b0F ++ a0F) 1` are strictly separated under
    `S8S10Legal` (`UpRay 1`), confirming that the `B_b` building blocks live in the non-Abelian core! -/
theorem theorem_bb_nonabelian_witness :
    ¬ MyhillNerodeEq S8S10Legal (liftWord (a0F ++ b0F) 1) (liftWord (b0F ++ a0F) 1) := by
  intro hmn
  have hdom := (mn_on_domain_iff_reachable (UpRay 1) _ _).1 hmn
  have h1 := hdom (1, stream0) (Nat.le_refl 1)
  have hL := evalWord_lift_ge (a0F ++ b0F) 1 0 stream0
  have hR := evalWord_lift_ge (b0F ++ a0F) 1 0 stream0
  simp only [Nat.zero_add] at hL hR
  rw [hL, hR] at h1
  apply theorem_a0F_b0F_noncommute_stream0
  have hfst : (evalWord (a0F ++ b0F) (0, stream0)).1 = (evalWord (b0F ++ a0F) (0, stream0)).1 := by
    have := congrArg Prod.fst h1; omega
  have hsnd : (evalWord (a0F ++ b0F) (0, stream0)).2 = (evalWord (b0F ++ a0F) (0, stream0)).2 :=
    by simpa using congrArg Prod.snd h1
  exact Prod.ext hfst hsnd

/-! ============================================================================
    PART 3 — Dynamic History-GC Soundness, `Omega` Contraction, &
    Schedule-Independent Confluence Preservation
    ============================================================================ -/

/-! ### 3.1 Approximation 1 — Polarity Mask (`PolMask`) & Schedule-Independent Invariants -/

/-- Conservative online polarity mask for a connected component. -/
structure PolMask where
  hasDupPos : Bool
  hasDupNeg : Bool
  deriving Repr, DecidableEq

/-- A polarity mask is `active` iff BOTH `dupPos` and `dupNeg` can potentially occur. -/
def PolMask.isActive (m : PolMask) : Bool := m.hasDupPos && m.hasDupNeg

/-- Dynamic context over-approximation derived from a polarity mask. -/
def CtxOfPolMask (m : PolMask) : ObsCtx → Prop :=
  if m.isActive then S8S10Legal else EmptyCtx

/-- Online polarity-mask GC pruner: erases any history in an inactive component to `[]` (`O(1)`). -/
def pruneByPolMask (m : PolMask) (h : History) : History :=
  if m.isActive then h else []

/-- **Theorem 3.1 (Polarity-Mask GC Soundness):** -/
theorem theorem_polMask_gc_sound (m : PolMask) (h : History) :
    DynObsEquiv (CtxOfPolMask m) h (pruneByPolMask m h) ∧
    (m.isActive = false → (pruneByPolMask m h).length = 0) := by
  cases ha : m.isActive
  · refine ⟨?_, fun _ => by simp [pruneByPolMask, ha]⟩
    simp only [CtxOfPolMask, pruneByPolMask, ha, Bool.false_eq_true, ↓reduceIte]
    intro _ hf; exact False.elim hf
  · refine ⟨?_, fun hc => by cases hc⟩
    simp only [pruneByPolMask, ha, ↓reduceIte]
    exact genCtxEquiv_refl _ S8S10Obs h

/-- 10-tag component node count vector `(dupPos, dupNeg, lam, app, lapp)`. -/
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
  | ctrl_noop  (c : CompCounts)                    : CompStep c c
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

/-- Reflexive-transitive closure of `CompStep` (arbitrary schedule). -/
inductive CompSteps : CompCounts → CompCounts → Prop where
  | refl (c : CompCounts) : CompSteps c c
  | step {c1 c2 c3 : CompCounts} : CompStep c1 c2 → CompSteps c2 c3 → CompSteps c1 c3

/-- **Theorem 3.2 (Schedule-Independent Polarity-Mask Invariants):**
    Zero-`dup`, no-`dupPos` (`dupPos = lam = lapp = 0`), and no-`dupNeg`
    (`dupNeg = app = lapp = 0`) are invariant under ALL future reduction schedules! -/
theorem theorem_polMask_inv_zero_dup {c1 c2 : CompCounts} (hs : CompSteps c1 c2)
    (h0 : c1.dupPos = 0 ∧ c1.dupNeg = 0) : c2.dupPos = 0 ∧ c2.dupNeg = 0 := by
  induction hs with
  | refl _ => exact h0
  | step hstep _ ih => apply ih; cases hstep <;> simp_all

theorem theorem_polMask_inv_no_dupPos {c1 c2 : CompCounts} (hs : CompSteps c1 c2)
    (h0 : c1.dupPos = 0 ∧ c1.lam = 0 ∧ c1.lapp = 0) :
    c2.dupPos = 0 ∧ c2.lam = 0 ∧ c2.lapp = 0 := by
  induction hs with
  | refl _ => exact h0
  | step hstep _ ih => apply ih; cases hstep <;> simp_all

theorem theorem_polMask_inv_no_dupNeg {c1 c2 : CompCounts} (hs : CompSteps c1 c2)
    (h0 : c1.dupNeg = 0 ∧ c1.app = 0 ∧ c1.lapp = 0) :
    c2.dupNeg = 0 ∧ c2.app = 0 ∧ c2.lapp = 0 := by
  induction hs with
  | refl _ => exact h0
  | step hstep _ ih => apply ih; cases hstep <;> simp_all

/-! ### 3.2 Approximation 2 — Reachable Depth Interval `[d_min, d_max]` -/

/-- Conservative online reachable slot-depth interval `[dMin, dMax]`. -/
structure DepthInterval where
  dMin   : Nat
  dMax   : Nat
  hValid : dMin ≤ dMax
  deriving Repr, DecidableEq

/-- Query point membership in `[I.dMin, I.dMax]`. -/
def InDepthInterval (I : DepthInterval) (p : StreamPoint) : Prop :=
  I.dMin ≤ p.1 ∧ p.1 ≤ I.dMax

/-- **Theorem 3.3 (Above-`d_max` Generator Invisibility):**
    Every generator `g` with `I.dMax < g.m` acts as the exact identity on EVERY point in
    `InDepthInterval I`! -/
theorem theorem_gen_gt_dmax_fixes_interval (I : DepthInterval) (g : Gen) (hgt : I.dMax < g.m)
    (p : StreamPoint) (hp : InDepthInterval I p) :
    evalGen g p = p := by
  rcases g with ⟨m, inv⟩
  rcases p with ⟨s, f⟩
  have hlt : s < m := Nat.lt_of_le_of_lt hp.2 hgt
  cases inv <;> simp [evalGen, hlt]

/-- Online pruning of any leading generators strictly above `I.dMax`. -/
def pruneLeadingAboveMax (I : DepthInterval) : History → History
  | [] => []
  | g :: gs => if I.dMax < g.m then pruneLeadingAboveMax I gs else g :: gs

/-- **Theorem 3.4 (Soundness of Leading Above-`d_max` Generator Pruning):** -/
theorem theorem_pruneLeadingAboveMax_sound (I : DepthInterval) (h : History) :
    DynObsEquiv (LegalCtxOn (InDepthInterval I)) h (pruneLeadingAboveMax I h) := by
  rw [show DynObsEquiv = MyhillNerodeEq from rfl, mn_on_domain_iff_reachable]
  induction h with
  | nil => intro p _; rfl
  | cons g gs ih =>
    intro p hp
    simp only [pruneLeadingAboveMax]
    split
    · rename_i hgt
      simp only [evalWord, theorem_gen_gt_dmax_fixes_interval I g hgt p hp]
      exact ih p hp
    · rfl

/-! ### 3.3 Approximation 3 — Thompson `SlotBBox` Disjointness Online Pruner -/

/-- Exact Thompson-$F$ slot support bounding box `[lo, hi)`. -/
structure SlotBBox where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

/-- Exact semantic invariant: `w` is supported strictly inside slots `[B.lo, B.hi)`,
    fixing every point outside `[B.lo, B.hi)` and mapping `[B.lo, B.hi)` into itself. -/
def HasSupportInBox (B : SlotBBox) (w : History) : Prop :=
  (∀ s f, (s < B.lo ∨ B.hi ≤ s) → evalWord w (s, f) = (s, f)) ∧
  (∀ s f, (B.lo ≤ s ∧ s < B.hi) →
    B.lo ≤ (evalWord w (s, f)).1 ∧ (evalWord w (s, f)).1 < B.hi)

/-- Decidable disjointness test between a `SlotBBox` `[lo, hi)` and a `DepthInterval` `[dMin, dMax]`. -/
def boxDisjointFromInterval (B : SlotBBox) (I : DepthInterval) : Bool :=
  decide (B.hi ≤ I.dMin ∨ I.dMax < B.lo)

/-- Conservative forward-propagated `DepthInterval` after passing through a non-disjoint `SlotBBox`. -/
def widenIntervalByBox (I : DepthInterval) (B : SlotBBox) : DepthInterval :=
  if hne : B.lo < B.hi then
    { dMin   := min I.dMin B.lo
      dMax   := max I.dMax (B.hi - 1)
      hValid := by
        have hv := I.hValid
        omega }
  else
    I

/-- Every `InF01Cpt` element lifted to slot `d` has exact `SlotBBox ⟨d, d + 1⟩`! -/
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

/-- Flatten a sequence of boxed blocks into a raw history. -/
def flattenBlocks : List BoxedBlock → History
  | [] => []
  | b :: bs => b.2 ++ flattenBlocks bs

/-- Online `BBox`-disjointness history-GC pruner with conservative forward interval propagation:
    drops every block whose `SlotBBox` is disjoint from the current reachable depth interval `I`! -/
def pruneDisjointBlocks (I : DepthInterval) : List BoxedBlock → List BoxedBlock
  | [] => []
  | b :: bs =>
    if boxDisjointFromInterval b.1 I then
      pruneDisjointBlocks I bs
    else
      b :: pruneDisjointBlocks (widenIntervalByBox I b.1) bs

/-- **Theorem 3.5 (Thompson `BBox` Disjointness Online GC Soundness):**
    If every block `(B, w)` respects its `SlotBBox` (`HasSupportInBox B w`), then
    `flattenBlocks (pruneDisjointBlocks I blocks)` is **100% dynamically observationally equivalent**
    (`~_{G,e}`) to `flattenBlocks blocks` on `LegalCtxOn (InDepthInterval I)`! -/
theorem theorem_pruneDisjointBlocks_sound (I : DepthInterval) (blocks : List BoxedBlock)
    (hboxes : ∀ b ∈ blocks, HasSupportInBox b.1 b.2) :
    DynObsEquiv (LegalCtxOn (InDepthInterval I))
      (flattenBlocks blocks) (flattenBlocks (pruneDisjointBlocks I blocks)) := by
  rw [show DynObsEquiv = MyhillNerodeEq from rfl, mn_on_domain_iff_reachable]
  induction blocks generalizing I with
  | nil => intro p _; rfl
  | cons b bs ih =>
    rcases b with ⟨B, w⟩
    have hB : HasSupportInBox B w := hboxes (B, w) List.mem_cons_self
    have hbs : ∀ b' ∈ bs, HasSupportInBox b'.1 b'.2 :=
      fun b' hb' => hboxes b' (List.mem_cons_of_mem _ hb')
    intro p hp
    simp only [pruneDisjointBlocks]
    cases hdisj : boxDisjointFromInterval B I
    · -- Kept block: widen interval conservatively and recurse!
      simp only [Bool.false_eq_true, ↓reduceIte, flattenBlocks, evalWord_append]
      apply ih (widenIntervalByBox I B) hbs
      rcases p with ⟨s, f⟩
      dsimp only [InDepthInterval] at hp ⊢
      dsimp only [widenIntervalByBox]
      split
      · rename_i hne
        by_cases hin : B.lo ≤ s ∧ s < B.hi
        · have hmap := hB.2 s f hin
          dsimp only
          constructor <;> omega
        · have hout : s < B.lo ∨ B.hi ≤ s := by omega
          rw [hB.1 s f hout]
          dsimp only
          constructor <;> omega
      · rename_i hempty
        have hout : s < B.lo ∨ B.hi ≤ s := by omega
        rw [hB.1 s f hout]
        exact hp
    · -- Disjoint block: `w` fixes `p` identically, so dropping `w` is 100% exact!
      simp only [↓reduceIte, flattenBlocks, evalWord_append]
      have hd : B.hi ≤ I.dMin ∨ I.dMax < B.lo := by
        simpa [boxDisjointFromInterval] using hdisj
      rcases p with ⟨s, f⟩
      dsimp only [InDepthInterval] at hp
      have hout : s < B.lo ∨ B.hi ≤ s := by omega
      rw [hB.1 s f hout]
      exact ih I hbs (s, f) hp

/-! ### 3.4 Approximation 4 — Dead-Suffix & Dead-Prefix Truncation -/

/-- **Theorem 3.6 (Dead-Suffix Truncation Soundness):**
    If `h_live` maps `D` into a post-domain `D_post` on which `h_dead` acts as the identity
    (`∀ q, D_post q → evalWord h_dead q = q`), then truncating `h_live ++ h_dead ↦ h_live`
    strictly preserves `DynObsEquiv (LegalCtxOn D)`! -/
theorem theorem_dead_suffix_truncation_sound
    (D D_post : StreamPoint → Prop) (h_live h_dead : History)
    (hmap : ∀ p, D p → D_post (evalWord h_live p))
    (hfix : ∀ q, D_post q → evalWord h_dead q = q) :
    DynObsEquiv (LegalCtxOn D) (h_live ++ h_dead) h_live := by
  rw [show DynObsEquiv = MyhillNerodeEq from rfl, mn_on_domain_iff_reachable]
  intro p hp
  rw [evalWord_append, hfix (evalWord h_live p) (hmap p hp)]

/-- **Theorem 3.7 (Dead-Prefix Truncation Soundness):**
    If `h_dead` fixes every point in `D`, then truncating `h_dead ++ h_live ↦ h_live`
    strictly preserves `DynObsEquiv (LegalCtxOn D)`! -/
theorem theorem_dead_prefix_truncation_sound
    (D : StreamPoint → Prop) (h_dead h_live : History)
    (hfix : ∀ p, D p → evalWord h_dead p = p) :
    DynObsEquiv (LegalCtxOn D) (h_dead ++ h_live) h_live := by
  rw [show DynObsEquiv = MyhillNerodeEq from rfl, mn_on_domain_iff_reachable]
  intro p hp
  rw [evalWord_append, hfix p hp]

/-! ### 3.5 `Omega` / Periodic Dead-Prefix Contraction from `Θ(t)` to `O(1)` -/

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

/-- **Theorem 3.8 (`Omega` Balanced Periodic Loop Contraction to `O(1)`):**
    Iterating a balanced `beta`-loop `[gX0, gX0i]` `t` times ahead of `liveTail` has raw word length
    `2 * t + liveTail.length` (`Θ(t)`), yet is strictly equivalent (even under static `GroupEq` and
    `S8S10Legal`) to `liveTail` of constant length `O(1)` for ALL `t : Nat`! -/
theorem theorem_omega_balanced_contracts_to_O1 (t : Nat) (liveTail : History) :
    let h := repeatWord [gX0, gX0i] t ++ liveTail
    h.length = 2 * t + liveTail.length ∧
    DynObsEquiv S8S10Legal h liveTail := by
  have hloop : ∀ p, evalWord (repeatWord [gX0, gX0i] t) p = p := by
    induction t with
    | zero => intro p; rfl
    | succ t ih =>
      intro p
      simp only [repeatWord, evalWord_append]
      have h1 : evalWord [gX0, gX0i] p = p := by
        simpa [evalWord, gX0, gX0i] using evalGen_rev_left gX0 p
      rw [h1, ih p]
  refine ⟨?_, ?_⟩
  · simp [List.length_append, repeatWord_length, Nat.mul_comm]
  · exact theorem_dead_prefix_truncation_sound (UpRay 1) _ liveTail (fun p _ => hloop p)

/-- **Theorem 3.9 (`Omega` Periodic Non-Trivial Dead-Prefix Contraction to `O(1)` via `BBox` GC!):**
    Consider an `Omega`-style periodic loop that accumulates `t` copies of the **non-trivial**
    Thompson-$F$ element `a0F ∈ F_{(0,1)}^{cpt}` (note `a0F ≢_F []`, so static group normalization
    CANNOT erase `a0F`!) ahead of a live `UpRay 1` payload `liftWord a0F 1`:
      `omegaDeadPrefix t := repeatBlock (⟨0, 1⟩, a0F) t ++ [(⟨1, 2⟩, liftWord a0F 1)]`.
    On ANY live depth interval `I = ⟨1, dMax, hValid⟩` (with `1 ≤ dMax`):
    1. Raw history length grows unboundedly as `6 * t + 6` (`Θ(t)`), and `a0F ≢_F []`;
    2. Online `BBox`-disjointness GC `pruneDisjointBlocks I` contracts `omegaDeadPrefix t` in ONE pass
       to the single block `[(⟨1, 2⟩, liftWord a0F 1)]` of **constant length `6 = O(1)`** for ALL `t`;
    3. The pruned history is **100% dynamically equivalent** (`~_{G,e}`) to the unpruned history! -/
private theorem mem_repeatBlock_eq {b0 b : BoxedBlock} {t : Nat}
    (h : b ∈ repeatBlock b0 t) : b = b0 := by
  induction t with
  | zero => cases h
  | succ t ih =>
    simp only [repeatBlock, List.mem_cons] at h
    rcases h with rfl | htail
    · rfl
    · exact ih htail

theorem theorem_omega_dead_prefix_contracts_to_O1 (dMax : Nat) (hd : 1 ≤ dMax) (t : Nat) :
    let I : DepthInterval := ⟨1, dMax, hd⟩
    let liveBlock : BoxedBlock := (⟨1, 2⟩, liftWord a0F 1)
    let deadBlock : BoxedBlock := (⟨0, 1⟩, a0F)
    let blocks := repeatBlock deadBlock t ++ [liveBlock]
    let pruned := pruneDisjointBlocks I blocks
    ¬ GroupEq a0F [] ∧
    (flattenBlocks blocks).length = 6 * t + 6 ∧
    pruned = [liveBlock] ∧
    (flattenBlocks pruned).length = 6 ∧
    DynObsEquiv (LegalCtxOn (InDepthInterval I)) (flattenBlocks blocks) (flattenBlocks pruned) := by
  intro I liveBlock deadBlock blocks pruned
  have hdead_disj : boxDisjointFromInterval ⟨0, 1⟩ I = true := by
    simp [boxDisjointFromInterval, I]
  have hlive_not_disj : boxDisjointFromInterval ⟨1, 2⟩ I = false := by
    simp [boxDisjointFromInterval, I]
    omega
  have hpruned_eq : pruned = [liveBlock] := by
    dsimp only [pruned, blocks]
    induction t with
    | zero =>
      simp [repeatBlock, pruneDisjointBlocks, liveBlock, hlive_not_disj]
    | succ t ih =>
      simp [repeatBlock, pruneDisjointBlocks, deadBlock, hdead_disj, ih]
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
  refine ⟨?_, ?_, hpruned_eq, ?_, theorem_pruneDisjointBlocks_sound I blocks hboxes⟩
  · intro hgrp
    exact theorem_a0F_moves_stream0 (hgrp (0, stream0))
  · simp only [blocks, flattenBlocks_append, flattenBlocks_repeatBlock, flattenBlocks,
      List.append_nil, List.length_append, repeatWord_length]
    have ha : deadBlock.2.length = 6 := by decide
    have hl : liveBlock.2.length = 6 := by decide
    rw [ha, hl, Nat.mul_comm]
  · rw [hpruned_eq]
    decide

/-! ### 3.6 Exact Pair-Decision Semantics & Schedule-Independent Confluence Preservation -/

/-- **Theorem 3.10 (Exact S8S10 Context Pullback under Wire Composition):**
    Whenever an S8S10 interaction step transforms wire `e` with history `h` into a successor wire
    `e'` with history `u ++ h ++ v`, every future observation context `C' ∈ C_{G', e'}` pulls back
    to `C = ⟨C'.pre ++ u, v ++ C'.post, C'.pA, C'.pB⟩` with identical observation!
    Hence if `C_{G, e}` conservatively contains all pullbacks of `C_{G', e'}`, then
    `h1 ~_{G,e} h2` ALWAYS implies `(u ++ h1 ++ v) ~_{G',e'} (u ++ h2 ++ v)`! -/
theorem theorem_s8s10_context_pullback_compose
    (C_Ge C_G'e' : ObsCtx → Prop) (u v : History)
    (hclosed : ∀ C', C_G'e' C' → C_Ge ⟨C'.pre ++ u, v ++ C'.post, C'.pA, C'.pB⟩)
    {h1 h2 : History} (heq : DynObsEquiv C_Ge h1 h2) :
    DynObsEquiv C_G'e' (u ++ h1 ++ v) (u ++ h2 ++ v) := by
  intro C' hC'
  have h1 := heq ⟨C'.pre ++ u, v ++ C'.post, C'.pA, C'.pB⟩ (hclosed C' hC')
  simpa [S8S10Obs, List.append_assoc] using h1

/-- **Theorem 3.11 (Exact Pair-Decision Preservation under Dynamic GC `h ↦ prune_{G,e}(h)`):**
    For any `dupPos >< dupNeg` active pair on edge `e` with endpoints `(pA, pB)`, the immediate
    collision test `C_pair := ⟨[], [], pA, pB⟩` is a live observation context (`C_Ge C_pair`).
    Therefore replacing `h ↦ prune_{G,e}(h)` whenever `h ~_{G,e} prune_{G,e}(h)` **strictly preserves**
    the exact pair decision (`evalWord h pA = pB ↔ evalWord (prune h) pA = pB`)! -/
theorem theorem_gc_preserves_pair_decision
    (C_Ge : ObsCtx → Prop) (prune : History → History)
    (hsound : ∀ h, DynObsEquiv C_Ge h (prune h))
    (h : History) (pA pB : StreamPoint)
    (hpair : C_Ge ⟨[], [], pA, pB⟩) :
    (evalWord h pA = pB) ↔ (evalWord (prune h) pA = pB) := by
  have heq := hsound h ⟨[], [], pA, pB⟩ hpair
  simpa [S8S10Obs, List.append_nil] using Eq.to_iff heq

/-- Abstract Interaction-Net Rewriting System equipped with Dynamic Net-Aware Equivalence `DynEq`
    and Observable Pair-Decision Semantics `PairDec`. -/
structure DynamicNetSystem where
  State    : Type
  PairId   : Type
  Step     : State → State → Prop
  DynEq    : State → State → Prop
  PairDec  : State → PairId → Prop
  refl     : ∀ s, DynEq s s
  symm     : ∀ {s1 s2}, DynEq s1 s2 → DynEq s2 s1
  trans    : ∀ {s1 s2 s3}, DynEq s1 s2 → DynEq s2 s3 → DynEq s1 s3
  /-- Pair decisions are invariant under `DynEq` (guaranteed by Theorem 3.11 on every wire!). -/
  decInv   : ∀ {s1 s2}, DynEq s1 s2 → ∀ p, PairDec s1 p ↔ PairDec s2 p
  /-- Bisimulation compatibility of interaction steps with `DynEq` (guaranteed by context pullback!). -/
  stepCompat : ∀ {s1 s2 s1'}, DynEq s1 s2 → Step s1 s1' → ∃ s2', Step s2 s2' ∧ DynEq s1' s2'

/-- Reflexive-transitive closure of pure (GC-free) reduction steps. -/
inductive PureSteps (sys : DynamicNetSystem) : sys.State → sys.State → Prop where
  | refl (s : sys.State) : PureSteps sys s s
  | step {s1 s2 s3 : sys.State} : sys.Step s1 s2 → PureSteps sys s2 s3 → PureSteps sys s1 s3

theorem pureSteps_trans {sys : DynamicNetSystem} {a b c : sys.State}
    (h1 : PureSteps sys a b) (h2 : PureSteps sys b c) : PureSteps sys a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact PureSteps.step hs (ih h2)

/-- Interleaved reduction + arbitrary sound dynamic GC step (`h ↦ prune_{G,e}(h)` with `h ~_{G,e} prune h`). -/
inductive GCStep (sys : DynamicNetSystem) : sys.State → sys.State → Prop where
  | reduce {s1 s2 : sys.State} : sys.Step s1 s2 → GCStep sys s1 s2
  | gc     {s1 s2 : sys.State} : sys.DynEq s1 s2 → GCStep sys s1 s2

/-- Reflexive-transitive closure of interleaved reduction + dynamic GC under arbitrary schedules! -/
inductive GCSteps (sys : DynamicNetSystem) : sys.State → sys.State → Prop where
  | refl (s : sys.State) : GCSteps sys s s
  | step {s1 s2 s3 : sys.State} : GCStep sys s1 s2 → GCSteps sys s2 s3 → GCSteps sys s1 s3

/-- Pure reduction traces embed directly into interleaved GC traces. -/
theorem pureSteps_to_gcSteps {sys : DynamicNetSystem} {a b : sys.State}
    (h : PureSteps sys a b) : GCSteps sys a b := by
  induction h with
  | refl s => exact GCSteps.refl s
  | step hs _ ih => exact GCSteps.step (GCStep.reduce hs) ih

/-- Multi-step bisimulation lifting of pure traces across `DynEq`. -/
theorem pureSteps_compat {sys : DynamicNetSystem} {s1 s2 s1' : sys.State}
    (heq : sys.DynEq s1 s2) (hsteps : PureSteps sys s1 s1') :
    ∃ s2', PureSteps sys s2 s2' ∧ sys.DynEq s1' s2' := by
  induction hsteps generalizing s2 with
  | refl _ => exact ⟨s2, PureSteps.refl s2, heq⟩
  | step hs _ ih =>
    rcases sys.stepCompat heq hs with ⟨s2_mid, hstep2, hmid_eq⟩
    rcases ih hmid_eq with ⟨s2', hrest2, hfinal_eq⟩
    exact ⟨s2', PureSteps.step hstep2 hrest2, hfinal_eq⟩

/-- **Theorem 3.12 (Dynamic GC Trace Projection / Standardization):**
    Every mixed reduction + dynamic-GC trace `s0 ⇒_GC* s1` (under ANY schedule and ANY sequence
    of `~_{G,e}`-sound GC prunings!) is dynamically equivalent (`DynEq`) to a **pure (GC-free)**
    reduction trace `s0 →* s1_pure` — hence preserves ALL pair decisions! -/
theorem theorem_gc_trace_projection {sys : DynamicNetSystem} {s0 s1 : sys.State}
    (hgc : GCSteps sys s0 s1) :
    ∃ s1_pure : sys.State,
      PureSteps sys s0 s1_pure ∧
      sys.DynEq s1_pure s1 ∧
      (∀ p : sys.PairId, sys.PairDec s1_pure p ↔ sys.PairDec s1 p) := by
  induction hgc with
  | refl s =>
    exact ⟨s, PureSteps.refl s, sys.refl s, fun _ => Iff.rfl⟩
  | step hstep _ ih =>
    rcases ih with ⟨s_pure, hpure, heq_end, _⟩
    cases hstep with
    | reduce hred =>
      exact ⟨s_pure, PureSteps.step hred hpure, heq_end, fun p => sys.decInv heq_end p⟩
    | gc hdyn =>
      rcases pureSteps_compat (sys.symm hdyn) hpure with ⟨s_pure', hpure', heq_mid⟩
      have hfinal : sys.DynEq s_pure' _ := sys.trans (sys.symm heq_mid) heq_end
      exact ⟨s_pure', hpure', hfinal, fun p => sys.decInv hfinal p⟩

/-- Confluence up to `DynEq` for a relation `R`. -/
def ConfluentMod {sys : DynamicNetSystem} (R : sys.State → sys.State → Prop) : Prop :=
  ∀ s0 a b, R s0 a → R s0 b → ∃ a' b', R a a' ∧ R b b' ∧ sys.DynEq a' b'

/-- Strict Church–Rosser confluence of pure reduction implies confluence up to `DynEq`. -/
theorem strict_confluent_implies_confluentMod {sys : DynamicNetSystem}
    (hconf : ∀ s0 a b, PureSteps sys s0 a → PureSteps sys s0 b →
      ∃ c, PureSteps sys a c ∧ PureSteps sys b c) :
    ConfluentMod (PureSteps sys) := by
  intro s0 a b ha hb
  rcases hconf s0 a b ha hb with ⟨c, hac, hbc⟩
  exact ⟨c, c, hac, hbc, sys.refl c⟩

/-- **Theorem 3.13 (Schedule-Independent Confluence Preservation under Dynamic History-GC):**
    If pure S8S10 interaction-net reduction is confluent (even just modulo `DynEq`, and in particular
    under standard Lafont Church–Rosser confluence), then **interleaved reduction + arbitrary
    `~_{G,e}`-sound dynamic history-GC (`GCSteps`) is STRICTLY CONFLUENT** (modulo `DynEq`,
    with 100% identical pair-decision semantics at the join states)! -/
theorem theorem_gc_preserves_confluence {sys : DynamicNetSystem}
    (hconf : ConfluentMod (PureSteps sys)) :
    ConfluentMod (GCSteps sys) := by
  intro s0 a b ha hb
  rcases theorem_gc_trace_projection ha with ⟨a0, ha0, hda, _⟩
  rcases theorem_gc_trace_projection hb with ⟨b0, hb0, hdb, _⟩
  rcases hconf s0 a0 b0 ha0 hb0 with ⟨c1, c2, hac1, hbc2, hdc⟩
  rcases pureSteps_compat hda hac1 with ⟨a', haa', hca'⟩
  rcases pureSteps_compat hdb hbc2 with ⟨b', hbb', hcb'⟩
  exact ⟨a', b', pureSteps_to_gcSteps haa', pureSteps_to_gcSteps hbb',
    sys.trans (sys.symm hca') (sys.trans hdc hcb')⟩

/-- Normal-form predicate: no further pure interaction step is enabled. -/
def IsNormalForm (sys : DynamicNetSystem) (s : sys.State) : Prop :=
  ∀ s', ¬ sys.Step s s'

/-- **Theorem 3.14 (Normal-Form Observable Uniqueness under Arbitrary GC Schedules):**
    If two arbitrary reduction+GC schedules from `s0` terminate in normal forms `nf1, nf2`,
    then `nf1` and `nf2` are dynamically equivalent (`DynEq nf1 nf2`) and agree on EVERY
    pair-decision observable! -/
theorem theorem_gc_preserves_normal_form_uniqueness {sys : DynamicNetSystem}
    (hconf : ConfluentMod (PureSteps sys))
    {s0 nf1 nf2 : sys.State}
    (h1 : GCSteps sys s0 nf1) (h2 : GCSteps sys s0 nf2)
    (hnf1 : IsNormalForm sys nf1) (hnf2 : IsNormalForm sys nf2) :
    sys.DynEq nf1 nf2 ∧ (∀ p : sys.PairId, sys.PairDec nf1 p ↔ sys.PairDec nf2 p) := by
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
  exact ⟨hfinal, fun p => sys.decInv hfinal p⟩

/-- **Theorem 3.15 (Concrete Instantiation of `DynamicNetSystem` on S8S10 Wire-Composition Nets):**
    Instantiates `DynamicNetSystem` concretely on a multi-wire S8S10 net state with wire histories,
    domain-preserving composition steps, exact `dupPos >< dupNeg` pair decisions, and dynamic
    `~_{G,e}` GC equivalence (witnessing non-vacuousness of Theorems 3.12–3.14)! -/
def concreteWireNetSystem (Edge : Type) (D : StreamPoint → Prop)
    (ruleU ruleV : Edge → History)
    (hpres : ∀ e p, D p → D (evalWord (ruleU e) p)) : DynamicNetSystem where
  State := Edge → History
  PairId := Edge × { p : StreamPoint // D p } × StreamPoint
  Step := fun s1 s2 =>
    ∃ e0 : Edge, ∀ e : Edge,
      s2 e = if Classical.propDecidable (e = e0) |>.decide then
        ruleU e ++ s1 e ++ ruleV e
      else s1 e
  DynEq := fun s1 s2 => ∀ e : Edge, DynObsEquiv (LegalCtxOn D) (s1 e) (s2 e)
  PairDec := fun s ⟨e, pA, pB⟩ => evalWord (s e) pA.1 = pB
  refl := fun s e => genCtxEquiv_refl _ S8S10Obs (s e)
  symm := fun h e => genCtxEquiv_symm (h e)
  trans := fun h1 h2 e => genCtxEquiv_trans (h1 e) (h2 e)
  decInv := by
    intro s1 s2 heq ⟨e, ⟨pA, hpA⟩, pB⟩
    have hpair : LegalCtxOn D ⟨[], [], pA, pB⟩ := by simpa [LegalCtxOn, evalWord] using hpA
    have h := heq e ⟨[], [], pA, pB⟩ hpair
    simpa [S8S10Obs, List.append_nil] using Eq.to_iff h
  stepCompat := by
    intro s1 s2 s1' heq ⟨e0, hstep⟩
    refine ⟨fun e =>
      if (Classical.propDecidable (e = e0)).decide then
        ruleU e ++ s2 e ++ ruleV e
      else s2 e, ⟨e0, fun _ => rfl⟩, ?_⟩
    intro e
    dsimp only
    rw [hstep e]
    cases (Classical.propDecidable (e = e0)).decide
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact heq e
    · simp only [↓reduceIte]
      exact theorem_s8s10_congruence_on_domain D (ruleU e) (ruleV e) (hpres e) (heq e)

end MyhillNerodeBKQuotient
