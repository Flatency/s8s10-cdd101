/-!
# Sprint 25 Track 25F (Lower Bound L1 — Candidate 101 / `s8s10-cdd101`):
# Single-Cut Concentration & Conservation Laws for Pure Closed UTLC vs. Pure-`F+`
# (`ClosedUTLCCutConcentration.lean`)

100% standalone (`Init`-only), zero-`sorry`, zero-warning, zero-custom-axiom, zero-`native_decide`
Lean 4.24.0 mechanization resolving the algebraic and structural boundary of Open Frontier #2:

1. **PART 1 — Exact Canonical Dyadic Pure-`F+` Semantics (`CanonPoint`, `Gen`, `evalWord`):**
   - Canonical dyadic points `CanonPoint = (slot, stk)` with `stripOnes stk = stk` (aligned with
     `LS10FusedNet` and `Wave4MonoInjBounds`).
   - Full infinite-rank Thompson-`F` generators `Gen = (m : Nat, inv : Bool)` (`x_m^{+1}`, `x_m^{-1}`),
     `evalGen`, `evalWord`, `liftWord`, and exact cancellation lemmas.

2. **PART 2 — Beta-Conjugation Exponential Support-Contraction & `dc > 0` `dup_lam` Blindness (`[机证]`):**
   - `theorem_betaConj_fixes_half_ray`: For ANY `w` fixing `UpRay 1` (such as EVERY closed 1-`lam`
     `B_b(x)` gadget in `F_{(0,1)}^{cpt}`), S8S10 `lam >< app` conjugation `betaConj w = x_0^{+1} · w · x_0^{-1}`
     NEVER escapes into `UpRay 1` and strictly fixes the entire half-ray `[1/2, ∞)`!
   - `theorem_betaConjIter_exponential_contraction`: Under `n` nested `beta`-reductions, support
     contracts exponentially into `(0, 2^{-n})` (`SupportedBelowPow2 n (betaConjIter n w)`).
   - `theorem_dup_lam_lift_blocks_F01Cpt`: Under S8S10 `lam >< dupNeg` (`dupLamLift p = (p.slot + 1, p.stk)`),
     EVEN sub-unit `dc > 0` `dup`s (`p.slot = 0, p.stk ≠ []`) are lifted into `UpRay 1`, so NO
     `F_{(0,1)}^{cpt}` family can be distinguished by ANY `CanonPoint` probe entering `lam >< dupNeg`!
   - `theorem_sound_same_nf_ann_comm_collapse`: Under sound S8S10 semantics where `ANN`/`COMM` and
     normal-form observables factor through the term's `β`-normal form, every `Same-NF` closed-`λ`
     family (including `B_b(x) ≡_β λf. f`) collapses to `1` contextual equivalence class.

3. **PART 3 — Readback Cut-Separation & Shift-Uniform `B`-Edge Conservation Law (`[机证]`):**
   - `theorem_readback_cut_separation`: On any identical-topology net differing only on `E_var`,
     any directed readback path avoiding `E_var` transports every fixed `iv` identically across
     the entire family; hence every varying `dupPos` matching must be cut by `E_var`.
   - `theorem_shift_uniform_B_edges_fits_modelW3`: Any identical-topology family whose `B` varying
     edges carry bounded uniform scope-shifts `c : Fin (2 * S_max + 1)` admits a 100% sound
     pointer-free local machine with `(2 * S_max + 1) ^ B` states (`1` word per varying edge,
     fitting inside `Model W3` for every `B = O(1)`!).
   - `theorem_shift_uniform_conservation_bound`: Any pairwise distinguishable family factoring
     through `B` bounded shift-uniform edges obeys the exact conservation law `M ≤ (2 * S_max + 1) ^ B`.
   - `theorem_exp_family_impossible_const_B_shift_uniform`: For ANY constant `B` and affine shift
     bound `S_max(k) ≤ A * k + B0`, NO shift-uniform family on `B` edges can realize `2^k`
     distinguishable states for all sufficiently large `k`!

4. **PART 4 — Sharp Positive Pure-`F+` `B = 1` Contrast (`h = x_0^2 x_2^{-1} x_1^{-1}`, ZERO `F_{(0,1)}^{cpt}`, `len ≤ 4k`):**
   - Mechanizes the exact 4-generator compact bump `hBump = [x_0, x_0, x_2^{-1}, x_1^{-1}]`
     (`SupportedOn [0, 2]`, mapping `(0, [false]) ↦ (1, [false])` via `decide`!), lifted to
     disjoint odd-slot intervals `[2r + 1, 2r + 3]` (`bumpWord k x`, length `≤ 4 * k`).
   - `theorem_pure_fplus_4k_bump_exact`: Exact `UpRay 1` monotone subset injection on `B = 1` wire
     with ZERO `F_{(0,1)}^{cpt}`!
   - `theorem_pure_fplus_4k_bump_kills_rep_independent_W3`: Unconditionally kills Representation-
     Independent `Model W3` on `B = 1` wire (`length ≤ 4 * k`), sharply contrasting Pure-`F+`
     against Parts 2–3's Pure Closed UTLC conservation laws.
-/

namespace S8S10.ClosedUTLCCutConcentration

/-! ============================================================================
    PART 1 — Canonical Dyadic Points (`CanonPoint`) & Thompson-`F` Word Semantics
    ============================================================================ -/

/-- Strip trailing `true`s from a bit-stack so `(slot, stk)` uniquely represents `slot + 0.stk 1^∞`. -/
def stripOnes : List Bool → List Bool
  | [] => []
  | b :: bs =>
    let r := stripOnes bs
    if b && r.isEmpty then [] else b :: r

theorem stripOnes_idempotent (stk : List Bool) : stripOnes (stripOnes stk) = stripOnes stk := by
  induction stk with
  | nil => rfl
  | cons b bs ih =>
    simp only [stripOnes]
    cases h : (b && (stripOnes bs).isEmpty)
    · simp only [Bool.false_eq_true, ↓reduceIte, stripOnes, ih]
      cases b with
      | false => simp
      | true =>
        simp only [Bool.true_and] at h
        simp [h]
    · rfl

theorem canon_of_cons_false {bs : List Bool} (h : stripOnes (false :: bs) = false :: bs) :
    stripOnes bs = bs := by
  simp only [stripOnes, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at h
  exact h

theorem canon_of_cons_true {bs : List Bool} (h : stripOnes (true :: bs) = true :: bs) :
    bs ≠ [] ∧ stripOnes bs = bs := by
  simp only [stripOnes, Bool.true_and] at h
  cases he : (stripOnes bs).isEmpty
  · simp only [he, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and] at h
    refine ⟨?_, h⟩
    intro hnil
    subst hnil
    simp [stripOnes] at he
  · simp only [he, ↓reduceIte] at h
    exact List.noConfusion h

/-- Canonical dyadic point `(slot, stk)` with `stripOnes stk = stk`. -/
structure CanonPoint where
  slot  : Nat
  stk   : List Bool
  canon : stripOnes stk = stk
  deriving DecidableEq

theorem CanonPoint.ext' {p q : CanonPoint} (hs : p.slot = q.slot) (hstk : p.stk = q.stk) : p = q := by
  cases p; cases q
  simp only at hs hstk
  subst hs; subst hstk
  rfl

/-- Elementary Thompson-`F` generator `x_m^{+1}` (`inv = false`) or `x_m^{-1}` (`inv = true`). -/
structure Gen where
  m   : Nat
  inv : Bool
  deriving Repr, DecidableEq

/-- Forward action of `x_m^{+1}` on `CanonPoint`. -/
def evalStepFwd (m : Nat) (p : CanonPoint) : CanonPoint :=
  if p.slot < m then p
  else if p.slot = m then
    match p.stk, p.canon with
    | [], _ => ⟨m + 1, [], rfl⟩
    | false :: bs, h => ⟨m, bs, canon_of_cons_false h⟩
    | true :: bs, h => ⟨m + 1, bs, (canon_of_cons_true h).2⟩
  else ⟨p.slot + 1, p.stk, p.canon⟩

/-- Backward action of `x_m^{-1}` on `CanonPoint`. -/
def evalStepBwd (m : Nat) (p : CanonPoint) : CanonPoint :=
  if p.slot < m then p
  else if p.slot = m then
    ⟨m, stripOnes (false :: p.stk), stripOnes_idempotent _⟩
  else if p.slot = m + 1 then
    ⟨m, stripOnes (true :: p.stk), stripOnes_idempotent _⟩
  else ⟨p.slot - 1, p.stk, p.canon⟩

def evalGen (g : Gen) (p : CanonPoint) : CanonPoint :=
  if g.inv then evalStepBwd g.m p else evalStepFwd g.m p

def evalWord : List Gen → CanonPoint → CanonPoint
  | [], p => p
  | g :: gs, p => evalWord gs (evalGen g p)

def liftWord (w : List Gen) (d : Nat) : List Gen :=
  w.map (fun g => { g with m := g.m + d })

theorem evalWord_append (w1 w2 : List Gen) (p : CanonPoint) :
    evalWord (w1 ++ w2) p = evalWord w2 (evalWord w1 p) := by
  induction w1 generalizing p with
  | nil => rfl
  | cons g gs ih => simp [evalWord, ih]

theorem evalStepFwd_eq_cons_false (m : Nat) (bs : List Bool) (h : stripOnes (false :: bs) = false :: bs) :
    evalStepFwd m ⟨m, false :: bs, h⟩ = ⟨m, bs, canon_of_cons_false h⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_eq_cons_true (m : Nat) (bs : List Bool) (h : stripOnes (true :: bs) = true :: bs) :
    evalStepFwd m ⟨m, true :: bs, h⟩ = ⟨m + 1, bs, (canon_of_cons_true h).2⟩ := by
  simp [evalStepFwd]

theorem evalStepFwd_bwd_cancel (m : Nat) (p : CanonPoint) :
    evalStepFwd m (evalStepBwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  unfold evalStepBwd; simp only []
  by_cases hlt : s < m
  · simp [hlt, evalStepFwd]
  · by_cases heq : s = m
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      have hstrip : stripOnes (false :: stk) = false :: stk := by simp [stripOnes, hcan]
      have hpt : (⟨s, stripOnes (false :: stk), stripOnes_idempotent _⟩ : CanonPoint) =
          ⟨s, false :: stk, hstrip⟩ := CanonPoint.ext' rfl hstrip
      rw [hpt, evalStepFwd_eq_cons_false]
    · by_cases heq1 : s = m + 1
      · subst heq1
        simp only [show ¬(m + 1 < m) by omega, show ¬(m + 1 = m) by omega, ↓reduceIte]
        cases stk with
        | nil => unfold evalStepFwd; simp [stripOnes]
        | cons b bs =>
          have hstrip : stripOnes (true :: b :: bs) = true :: b :: bs := by
            conv => lhs; unfold stripOnes
            rw [hcan]; rfl
          have hpt : (⟨m, stripOnes (true :: b :: bs), stripOnes_idempotent _⟩ : CanonPoint) =
              ⟨m, true :: b :: bs, hstrip⟩ := CanonPoint.ext' rfl hstrip
          rw [hpt, evalStepFwd_eq_cons_true]
      · simp only [hlt, heq, heq1, ↓reduceIte, evalStepFwd,
          show ¬(s - 1 < m) by omega, show ¬(s - 1 = m) by omega]
        exact CanonPoint.ext' (by simp; omega) rfl

theorem evalStepBwd_fwd_cancel (m : Nat) (p : CanonPoint) :
    evalStepBwd m (evalStepFwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  unfold evalStepFwd; simp only []
  by_cases hlt : s < m
  · simp [hlt, evalStepBwd]
  · by_cases heq : s = m
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte]
      cases stk with
      | nil => unfold evalStepBwd; simp [stripOnes]
      | cons b bs =>
        cases b
        · unfold evalStepBwd; simp only [Nat.lt_irrefl, ↓reduceIte]; exact CanonPoint.ext' rfl hcan
        · unfold evalStepBwd
          simp only [show ¬(s + 1 < s) by omega, show ¬(s + 1 = s) by omega, ↓reduceIte]
          exact CanonPoint.ext' rfl hcan
    · simp only [hlt, heq, ↓reduceIte, evalStepBwd,
        show ¬(s + 1 < m) by omega, show ¬(s + 1 = m) by omega, show ¬(s + 1 = m + 1) by omega]
      exact CanonPoint.ext' (by simp) rfl

theorem evalGen_lift (g : Gen) (d : Nat) (p : CanonPoint) :
    evalGen { g with m := g.m + d } p =
      if p.slot < d then p
      else
        let r := evalGen g ⟨p.slot - d, p.stk, p.canon⟩
        ⟨r.slot + d, r.stk, r.canon⟩ := by
  rcases g with ⟨m, inv⟩
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < d
  · simp only [hlt, ↓reduceIte, evalGen]
    cases inv <;> simp [evalStepFwd, evalStepBwd, show s < m + d by omega]
  · simp only [hlt, ↓reduceIte, evalGen]
    cases inv
    · simp only [Bool.false_eq_true, ↓reduceIte, evalStepFwd]
      by_cases h1 : s < m + d
      · have h1' : s - d < m := by omega
        simp only [h1, h1', ↓reduceIte]
        exact CanonPoint.ext' (by dsimp only; omega) rfl
      · by_cases h2 : s = m + d
        · subst h2
          simp only [Nat.lt_irrefl, Nat.add_sub_cancel, ↓reduceIte]
          cases stk with
          | nil => exact CanonPoint.ext' (by dsimp only; omega) rfl
          | cons b bs =>
            cases b
            · exact CanonPoint.ext' rfl rfl
            · exact CanonPoint.ext' (by dsimp only; omega) rfl
        · have h1' : ¬(s - d < m) := by omega
          have h2' : ¬(s - d = m) := by omega
          simp only [h1, h2, h1', h2', ↓reduceIte]
          exact CanonPoint.ext' (by dsimp only; omega) rfl
    · simp only [↓reduceIte, evalStepBwd]
      by_cases h1 : s < m + d
      · have h1' : s - d < m := by omega
        simp only [h1, h1', ↓reduceIte]
        exact CanonPoint.ext' (by dsimp only; omega) rfl
      · by_cases h2 : s = m + d
        · subst h2
          simp only [Nat.lt_irrefl, Nat.add_sub_cancel, ↓reduceIte]
        · by_cases h3 : s = m + d + 1
          · subst h3
            have hsub : m + d + 1 - d = m + 1 := by omega
            simp only [show ¬(m + d + 1 < m + d) by omega, show ¬(m + d + 1 = m + d) by omega,
                       hsub, show ¬(m + 1 < m) by omega, show ¬(m + 1 = m) by omega, ↓reduceIte]
          · have h1' : ¬(s - d < m) := by omega
            have h2' : ¬(s - d = m) := by omega
            have h3' : ¬(s - d = m + 1) := by omega
            simp only [h1, h2, h3, h1', h2', h3', ↓reduceIte]
            exact CanonPoint.ext' (by dsimp only; omega) rfl

theorem evalWord_lift (w : List Gen) (d : Nat) (p : CanonPoint) :
    evalWord (liftWord w d) p =
      if p.slot < d then p
      else
        let r := evalWord w ⟨p.slot - d, p.stk, p.canon⟩
        ⟨r.slot + d, r.stk, r.canon⟩ := by
  induction w generalizing p with
  | nil =>
    rcases p with ⟨s, stk, hcan⟩
    by_cases hlt : s < d
    · simp [liftWord, evalWord, hlt]
    · simp only [liftWord, List.map_nil, evalWord, hlt, ↓reduceIte]
      exact CanonPoint.ext' (by dsimp only; omega) rfl
  | cons g gs ih =>
    simp only [liftWord, List.map_cons, evalWord]
    rw [evalGen_lift]
    change evalWord (liftWord gs d) _ = _
    by_cases hlt : p.slot < d
    · simp only [hlt, ↓reduceIte]
      rw [ih p]; simp [hlt]
    · simp only [hlt, ↓reduceIte]
      let r := evalGen g ⟨p.slot - d, p.stk, p.canon⟩
      rw [ih ⟨r.slot + d, r.stk, r.canon⟩]
      have hge : ¬(r.slot + d < d) := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel]
      rfl

/-! ============================================================================
    PART 2 — Beta-Conjugation Exponential Support Contraction & `dc > 0` `dup_lam` Blindness
    ============================================================================ -/

def gX0f : Gen := ⟨0, false⟩
def gX0b : Gen := ⟨0, true⟩

/-- `w` fixes `UpRay m = {p | m ≤ p.slot}` pointwise. -/
def FixesUpRay (m : Nat) (w : List Gen) : Prop :=
  ∀ p : CanonPoint, m ≤ p.slot → evalWord w p = p

/-- `hasLeadZeros d stk = true` iff `stk` starts with at least `d` leading `false` bits. -/
def hasLeadZeros : Nat → List Bool → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | d + 1, false :: bs => hasLeadZeros d bs
  | _ + 1, true :: _ => false

/-- `w` is supported strictly inside `(0, 2^{-d})`: it fixes `UpRay 1` pointwise AND fixes every
    slot-0 point whose bit-stack does NOT begin with `d` leading `false` bits! -/
def SupportedBelowPow2 (d : Nat) (w : List Gen) : Prop :=
  FixesUpRay 1 w ∧
  ∀ (stk : List Bool) (hcan : stripOnes stk = stk),
    hasLeadZeros d stk = false → evalWord w ⟨0, stk, hcan⟩ = ⟨0, stk, hcan⟩

/-- Exact S8S10 `lam >< app` (`beta`) wire conjugation of a `λf. f` loop wire `w`:
    `app.1 -- x_0^{+1} --> lam.1 -- w --> lam.2 -- x_0^{-1} --> app.2`. -/
def betaConj (w : List Gen) : List Gen := [gX0f] ++ w ++ [gX0b]

def betaConjIter : Nat → List Gen → List Gen
  | 0, w => w
  | n + 1, w => betaConj (betaConjIter n w)

/-- **Theorem 2.1 (`theorem_betaConj_fixes_half_ray` `[机证]`):**
    Applying S8S10 `beta` (`lam >< app`) to ANY `w` fixing `UpRay 1` (e.g., any closed 1-`lam`
    `B_b(x)` gadget in `F_{(0,1)}^{cpt}`) NEVER escapes into `UpRay 1` and strictly shrinks
    support from `(0, 1)` into `(0, 1/2)` (fixing `[1/2, ∞)` pointwise!). -/
theorem theorem_betaConj_fixes_half_ray {w : List Gen} (hfix : FixesUpRay 1 w) :
    SupportedBelowPow2 1 (betaConj w) := by
  constructor
  · -- Part (a): `FixesUpRay 1 (betaConj w)`
    intro p hp
    unfold betaConj
    rw [evalWord_append, evalWord_append]
    have h1 : evalWord [gX0f] p = ⟨p.slot + 1, p.stk, p.canon⟩ := by
      simp [evalWord, evalGen, gX0f, evalStepFwd, show ¬(p.slot = 0) by omega]
    rw [h1, hfix ⟨p.slot + 1, p.stk, p.canon⟩ (by dsimp only; omega)]
    simp only [evalWord, evalGen, gX0b, evalStepBwd,
               show ¬(p.slot + 1 < 0) by omega, show ¬(p.slot + 1 = 0) by omega,
               show ¬(p.slot + 1 = 1) by omega, ↓reduceIte]
    exact CanonPoint.ext' (by simp) rfl
  · -- Part (b): Fixes every `(0, stk)` not starting with `false` (i.e. `[]` and `true :: bs`)!
    intro stk hcan hlz
    unfold betaConj
    rw [evalWord_append, evalWord_append]
    cases stk with
    | nil =>
      have h1 : evalWord [gX0f] ⟨0, [], hcan⟩ = ⟨1, [], rfl⟩ := by
        simp [evalWord, evalGen, gX0f, evalStepFwd]
      rw [h1, hfix ⟨1, [], rfl⟩ (Nat.le_refl 1)]
      simp [evalWord, evalGen, gX0b, evalStepBwd, stripOnes]
    | cons b bs =>
      cases b with
      | false =>
        simp [hasLeadZeros] at hlz
      | true =>
        have h1 : evalWord [gX0f] ⟨0, true :: bs, hcan⟩ =
            ⟨1, bs, (canon_of_cons_true hcan).2⟩ := by
          simp only [evalWord, evalGen, gX0f]
          exact evalStepFwd_eq_cons_true 0 bs hcan
        rw [h1, hfix ⟨1, bs, (canon_of_cons_true hcan).2⟩ (Nat.le_refl 1)]
        simp only [evalWord, evalGen, gX0b, evalStepBwd, show ¬(1 < 0) by omega,
                   show ¬(1 = 0) by omega, ↓reduceIte]
        exact CanonPoint.ext' rfl hcan

/-- Inductive contraction step: if `w` is supported below `2^{-d}`, then `betaConj w` is
    supported strictly below `2^{-(d+1)}`! -/
theorem theorem_betaConj_contracts_step {d : Nat} {w : List Gen} (h : SupportedBelowPow2 d w) :
    SupportedBelowPow2 (d + 1) (betaConj w) := by
  have hhalf := theorem_betaConj_fixes_half_ray h.1
  refine ⟨hhalf.1, ?_⟩
  intro stk hcan hlz
  cases stk with
  | nil => exact hhalf.2 [] hcan rfl
  | cons b bs =>
    cases b with
    | true => exact hhalf.2 (true :: bs) hcan rfl
    | false =>
      have hlz' : hasLeadZeros d bs = false := by simpa [hasLeadZeros] using hlz
      unfold betaConj
      rw [evalWord_append, evalWord_append]
      have h1 : evalWord [gX0f] ⟨0, false :: bs, hcan⟩ = ⟨0, bs, canon_of_cons_false hcan⟩ := by
        simp only [evalWord, evalGen, gX0f]
        exact evalStepFwd_eq_cons_false 0 bs hcan
      rw [h1, h.2 bs (canon_of_cons_false hcan) hlz']
      simp only [evalWord, evalGen, gX0b, evalStepBwd, Nat.lt_irrefl, ↓reduceIte]
      exact CanonPoint.ext' rfl hcan

/-- **Theorem 2.2 (`theorem_betaConjIter_exponential_contraction` `[机证]`):**
    After `n` nested S8S10 `beta`-reductions, ANY `F_{(0,1)}^{cpt}` wire weight `w` has its
    support exponentially contracted into `(0, 2^{-n})` — fixing `[2^{-n}, ∞)` pointwise! -/
theorem theorem_betaConjIter_exponential_contraction (n : Nat) {w : List Gen} (hfix : FixesUpRay 1 w) :
    SupportedBelowPow2 n (betaConjIter n w) := by
  induction n with
  | zero =>
    refine ⟨hfix, ?_⟩
    intro stk _ hlz
    simp [hasLeadZeros] at hlz
  | succ n ih =>
    exact theorem_betaConj_contracts_step ih

/-- Exact S8S10 `lam >< dupNeg` coordinate lift: maps EVERY `p = (s, stk)` (including sub-unit
    `dc > 0` points `(0, stk)`) to `jb_lifted = (s + 1, stk) ∈ UpRay 1`. -/
def dupLamLift (p : CanonPoint) : CanonPoint := ⟨p.slot + 1, p.stk, p.canon⟩

/-- Pairwise Myhill–Nerode future distinguishability on `Fin M`. -/
def PairwiseFutureDistinguishable {M : Nat} {Ctx Obs : Type} (sem : Fin M → Ctx → Obs) : Prop :=
  ∀ i j : Fin M, i ≠ j → ∃ c : Ctx, sem i c ≠ sem j c

/-- **Theorem 2.3 (`theorem_dup_lam_lift_blocks_F01Cpt` `[机证]`):**
    Under S8S10 `lam >< dupNeg`, EVERY incoming `CanonPoint` probe `p` — INCLUDING arbitrary
    sub-unit `dc > 0` `dup`s with `p.slot = 0` — is lifted to `slot ≥ 1`, so NO `F_{(0,1)}^{cpt}`
    family `W : Fin M → List Gen` can ever be distinguished across `lam >< dupNeg`! -/
theorem theorem_dup_lam_lift_blocks_F01Cpt {M : Nat}
    (W : Fin M → List Gen) (hfix : ∀ i : Fin M, FixesUpRay 1 (W i)) :
    (∀ (i : Fin M) (p : CanonPoint), evalWord (W i) (dupLamLift p) = dupLamLift p) ∧
    (2 ≤ M → ¬ PairwiseFutureDistinguishable (fun i p => evalWord (W i) (dupLamLift p))) := by
  have hconst : ∀ (i : Fin M) (p : CanonPoint), evalWord (W i) (dupLamLift p) = dupLamLift p := by
    intro i p
    exact hfix i (dupLamLift p) (by dsimp [dupLamLift]; omega)
  refine ⟨hconst, ?_⟩
  intro h2 hdist
  have hne : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ := by
    intro h; have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega
  rcases hdist ⟨0, by omega⟩ ⟨1, by omega⟩ hne with ⟨p, hdiff⟩
  exact hdiff (by dsimp only; rw [hconst _ p, hconst _ p])

/-- **Theorem 2.4 (`theorem_sound_same_nf_ann_comm_collapse` `[机证]`):**
    Under sound S8S10 reduction semantics where contextual outcomes (normal forms AND `ANN`/`COMM`
    rule traces) factor through a shared `β`-normal form `nf`, NO `Same-NF` closed-`λ` family
    (such as `B_b(x) ≡_β λf. f`, even with `2^k` distinct `F_{(0,1)}^{cpt}` wire weights!) can
    distinguish even 2 states! -/
theorem theorem_sound_same_nf_ann_comm_collapse
    {M : Nat} {NF Ctx Obs : Type}
    (nf : NF) (obsOfNF : NF → Ctx → Obs) (sem : Fin M → Ctx → Obs)
    (hsound : ∀ (i : Fin M) (c : Ctx), sem i c = obsOfNF nf c) :
    (∀ i j : Fin M, ∀ c : Ctx, sem i c = sem j c) ∧
    (2 ≤ M → ¬ PairwiseFutureDistinguishable sem) := by
  refine ⟨fun i j c => by rw [hsound i c, hsound j c], ?_⟩
  intro h2 hdist
  have hne : (⟨0, by omega⟩ : Fin M) ≠ ⟨1, by omega⟩ := by
    intro h; have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega
  rcases hdist ⟨0, by omega⟩ ⟨1, by omega⟩ hne with ⟨c, hdiff⟩
  exact hdiff (by rw [hsound _ c, hsound _ c])

/-! ============================================================================
    PART 3 — Readback Cut-Separation & Shift-Uniform `B`-Edge Conservation Law
    ============================================================================ -/

/-- Pure `Init`-only Pigeonhole Principle on `Fin`. -/
theorem pigeonhole_fin :
    ∀ {n m : Nat}, m < n → ∀ (f : Fin n → Fin m), ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
  intro n
  induction n with
  | zero => intro m hlt; omega
  | succ n ih =>
    intro m hlt f
    cases m with
    | zero => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ n⟩)
    | succ m =>
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      by_cases hex : ∃ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
      · rcases hex with ⟨i, hi⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, hi⟩
        intro heq; have hv : i.val = n := congrArg Fin.val heq; omega
      · let g : Fin n → Fin m := fun i =>
          let v := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          if hltv : v.val < (f last).val then ⟨v.val, by omega⟩
          else ⟨v.val - 1, by
            have hne : v ≠ f last := fun heq => hex ⟨i, heq⟩
            have hvne : v.val ≠ (f last).val := fun hval => hne (Fin.ext hval)
            omega⟩
        rcases ih (by omega : m < n) g with ⟨i, j, hij, hge⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, ?_⟩
        · intro heq; apply hij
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

/-- Representation-Independent Pointer-Free Local Machine with state space `Fin S`. -/
structure RepIndependentLocalMachine (M S : Nat) (Ctx Obs : Type) where
  encode : Fin M → Fin S
  eval   : Fin S → Ctx → Obs

def RepIndependentLocalMachine.Sound
    {M S : Nat} {Ctx Obs : Type}
    (mach : RepIndependentLocalMachine M S Ctx Obs)
    (sem : Fin M → Ctx → Obs) : Prop :=
  ∀ (i : Fin M) (c : Ctx), mach.eval (mach.encode i) c = sem i c

theorem rep_independent_pigeonhole_lower_bound
    {M S : Nat} {Ctx Obs : Type}
    (hSM : S < M)
    (sem : Fin M → Ctx → Obs)
    (hdist : PairwiseFutureDistinguishable sem)
    (mach : RepIndependentLocalMachine M S Ctx Obs) :
    ¬ mach.Sound sem := by
  intro hsound
  rcases pigeonhole_fin hSM mach.encode with ⟨i, j, hne, henc⟩
  rcases hdist i j hne with ⟨c, hobs⟩
  apply hobs
  calc sem i c = mach.eval (mach.encode i) c := (hsound i c).symm
    _ = mach.eval (mach.encode j) c := by rw [henc]
    _ = sem j c := hsound j c

/-- Transport a `CanonPoint` along a directed path of edges `γ : List E` in an interaction net. -/
def evalPath {E : Type} (edgeW : E → List Gen) : List E → CanonPoint → CanonPoint
  | [], p => p
  | e :: es, p => evalPath edgeW es (evalWord (edgeW e) p)

/-- **Theorem 3.1 (`theorem_readback_cut_separation` `[机证]`):**
    In an identical-topology family with varying edge mask `inVar : E → Bool`, any directed
    readback path `γ` avoiding `inVar` transports every fixed `iv : CanonPoint` identically
    across all snapshots `i, j : Fin M`!
    *(Hence every `dupPos` whose matched `dupNeg` varies must have EVERY readback path to its
    varying target cut by `inVar`!)* -/
theorem theorem_readback_cut_separation
    {M : Nat} {E : Type}
    (inVar : E → Bool)
    (edgeW : Fin M → E → List Gen)
    (hconst : ∀ (i j : Fin M) (e : E), inVar e = false → edgeW i e = edgeW j e)
    (γ : List E) (havoid : ∀ e ∈ γ, inVar e = false)
    (i j : Fin M) (iv : CanonPoint) :
    evalPath (edgeW i) γ iv = evalPath (edgeW j) γ iv := by
  induction γ generalizing iv with
  | nil => rfl
  | cons e es ih =>
    simp only [evalPath]
    have he : inVar e = false := havoid e (by simp)
    rw [hconst i j e he]
    exact ih (fun e' he' => havoid e' (by simp [he'])) _

/-- Bijective base-`R` packing of `B` coordinates `(Fin B → Fin R)` into `Fin (R ^ B)`. -/
def packTuple {R : Nat} : ∀ {B : Nat}, (Fin B → Fin R) → Fin (R ^ B)
  | 0, _ => ⟨0, by simp⟩
  | B + 1, f =>
    let rest : Fin (R ^ B) := packTuple (fun i : Fin B => f ⟨i.val + 1, by omega⟩)
    let head : Fin R := f ⟨0, Nat.zero_lt_succ B⟩
    ⟨rest.val * R + head.val, by
      rw [Nat.pow_succ]
      have h1 : rest.val + 1 ≤ R ^ B := rest.isLt
      have h2 : (rest.val + 1) * R ≤ R ^ B * R := Nat.mul_le_mul_right R h1
      have h3 : rest.val * R + R = (rest.val + 1) * R := by rw [Nat.add_mul, Nat.one_mul]
      have h4 := head.isLt
      omega⟩

/-- Inverse unpacking `Fin (R ^ B) → (Fin B → Fin R)` for `0 < R`. -/
def unpackTuple {R : Nat} (hR : 0 < R) : ∀ {B : Nat}, Fin (R ^ B) → (Fin B → Fin R)
  | 0, _, i => Fin.elim0 i
  | B + 1, code, i =>
    if h0 : i.val = 0 then
      ⟨code.val % R, Nat.mod_lt code.val hR⟩
    else
      let q : Fin (R ^ B) := ⟨code.val / R, by
        have hlt : code.val < R ^ B * R := by rw [← Nat.pow_succ]; exact code.isLt
        exact (Nat.div_lt_iff_lt_mul hR).2 hlt⟩
      unpackTuple hR q ⟨i.val - 1, by omega⟩

theorem unpack_pack_tuple {R : Nat} (hR : 0 < R) :
    ∀ {B : Nat} (f : Fin B → Fin R), unpackTuple hR (packTuple f) = f := by
  intro B
  induction B with
  | zero => intro f; funext i; exact Fin.elim0 i
  | succ B ih =>
    intro f
    funext i
    unfold unpackTuple packTuple
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (f ⟨0, Nat.zero_lt_succ B⟩).isLt]
      exact congrArg (fun x => (f x).val) (Fin.ext h0.symm)
    · simp only [h0, ↓reduceDIte]
      have hdiv : ((packTuple (fun j : Fin B => f ⟨j.val + 1, by omega⟩)).val * R +
            (f ⟨0, Nat.zero_lt_succ B⟩).val) / R =
          (packTuple (fun j : Fin B => f ⟨j.val + 1, by omega⟩)).val := by
        rw [Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt (f ⟨0, Nat.zero_lt_succ B⟩).isLt, Nat.add_zero]
      have hfin : (⟨((packTuple (fun j : Fin B => f ⟨j.val + 1, by omega⟩)).val * R +
            (f ⟨0, Nat.zero_lt_succ B⟩).val) / R, by
            rw [hdiv]; exact (packTuple (fun j : Fin B => f ⟨j.val + 1, by omega⟩)).isLt⟩ : Fin (R ^ B)) =
          packTuple (fun j : Fin B => f ⟨j.val + 1, by omega⟩) := Fin.ext hdiv
      rw [hfin, ih (fun j : Fin B => f ⟨j.val + 1, by omega⟩)]
      exact congrArg f (Fin.ext (by dsimp only; omega))

/-- **Theorem 3.2 (`theorem_shift_uniform_B_edges_fits_modelW3` `[机证]`):**
    Suppose an identical-topology family of `M` S8S10 snapshots varies on `B` edges whose weights
    are bounded uniform scope-shifts `shiftOf i : Fin B → Fin (2 * S_max + 1)` (as in
    `MonoClosed_k` and `MonoSelect_1_of_m`), and the snapshot semantics `sem i c` factors through
    `shiftOf i`. Then:
    (a) There exists a 100% sound pointer-free local machine with `(2 * S_max + 1) ^ B` total
        states (`1` bounded word per varying edge — cleanly inside `Model W3` for `B = O(1)`!);
    (b) **Exact Conservation Bound:** If `sem` is `PairwiseFutureDistinguishable`, then
        `M ≤ (2 * S_max + 1) ^ B`! -/
theorem theorem_shift_uniform_B_edges_fits_modelW3
    {M B S_max : Nat} {Ctx Obs : Type}
    (shiftOf : Fin M → (Fin B → Fin (2 * S_max + 1)))
    (evalOf  : (Fin B → Fin (2 * S_max + 1)) → Ctx → Obs)
    (sem : Fin M → Ctx → Obs)
    (hfactor : ∀ (i : Fin M) (c : Ctx), sem i c = evalOf (shiftOf i) c) :
    (∃ mach : RepIndependentLocalMachine M ((2 * S_max + 1) ^ B) Ctx Obs, mach.Sound sem) ∧
    (PairwiseFutureDistinguishable sem → M ≤ (2 * S_max + 1) ^ B) := by
  have hR : 0 < 2 * S_max + 1 := by omega
  let mach : RepIndependentLocalMachine M ((2 * S_max + 1) ^ B) Ctx Obs :=
    { encode := fun i => packTuple (shiftOf i)
      eval   := fun code c => evalOf (unpackTuple hR code) c }
  have hsound : mach.Sound sem := by
    intro i c
    dsimp only [mach]
    rw [unpack_pack_tuple hR (shiftOf i), hfactor i c]
  refine ⟨⟨mach, hsound⟩, ?_⟩
  intro hdist
  by_cases hle : M ≤ (2 * S_max + 1) ^ B
  · exact hle
  · exfalso
    have hlt : (2 * S_max + 1) ^ B < M := by omega
    exact rep_independent_pigeonhole_lower_bound hlt sem hdist mach hsound

/-! Asymptotic separation helpers (`2^k` beats every fixed-degree polynomial `(C0 + C1 * k) ^ D`). -/

private theorem two_pow_log2_le {n : Nat} (hn : 0 < n) : 2 ^ (Nat.log2 n) ≤ n := by
  rw [Nat.log2_def]
  split
  · next h =>
    have hrec : 2 ^ Nat.log2 (n / 2) ≤ n / 2 := two_pow_log2_le (by omega)
    rw [Nat.pow_succ]; omega
  · next h =>
    have : n = 1 := by omega
    subst this; decide

private theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) (d : Nat) : a ^ d ≤ b ^ d := by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ d ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih h

private theorem lt_two_pow_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

private theorem pow2_beats_linear (a b : Nat) : ∃ K : Nat, ∀ k : Nat, K ≤ k → a * k + b < 2 ^ k := by
  have hsq : ∀ n : Nat, 5 ≤ n → n * n < 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm5 : 5 ≤ m
      · have hm := ih hm5
        have h2m : 2 * m + 1 < m * m := by
          have : 3 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
          omega
        have hstep : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
        rw [Nat.pow_succ, hstep]; omega
      · have hm4 : m = 4 := by omega
        subst hm4; decide
  let K0 := a + b + 5
  refine ⟨K0, fun k hk => ?_⟩
  have hrec : ∀ d : Nat, a * (K0 + d) + b < 2 ^ (K0 + d) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      have hKsq : K0 * K0 < 2 ^ K0 := hsq K0 (by omega)
      have haK : a * K0 + b ≤ K0 * K0 := by
        have h1 : a * K0 ≤ (a + b) * K0 := Nat.mul_le_mul_right K0 (by omega)
        have h2 : b ≤ 5 * K0 := by omega
        have h3 : (a + b) * K0 + 5 * K0 = K0 * K0 := by rw [← Nat.add_mul]
        omega
      omega
    | succ d ih =>
      have hpow : 2 ^ (K0 + (d + 1)) = 2 ^ (K0 + d) * 2 := by
        rw [show K0 + (d + 1) = (K0 + d) + 1 by omega, Nat.pow_succ]
      have ha_lt : a < 2 ^ (K0 + d) := Nat.lt_trans (by omega) (lt_two_pow_self (K0 + d))
      have hmul : a * (K0 + (d + 1)) = a * (K0 + d) + a := by
        rw [show K0 + (d + 1) = (K0 + d) + 1 by omega, Nat.mul_add, Nat.mul_one]
      rw [hpow, hmul]; omega
  rw [show k = K0 + (k - K0) by omega]
  exact hrec (k - K0)

theorem pow2_eventually_beats_poly (C0 C1 D : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → (C0 + C1 * k) ^ D < 2 ^ k := by
  by_cases hD0 : D = 0
  · subst hD0
    refine ⟨1, fun k hk => ?_⟩
    simp only [Nat.pow_zero]
    have h1 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simp only [Nat.pow_one] at h1; omega
  · rcases pow2_beats_linear (C1 * D) (C0 + C1 * D) with ⟨Q0, hQ0⟩
    refine ⟨D * Q0, fun k hk => ?_⟩
    have hDpos : 0 < D := Nat.pos_of_ne_zero hD0
    let q := k / D
    have hq_ge : Q0 ≤ q := (Nat.le_div_iff_mul_le hDpos).2 (by rw [Nat.mul_comm]; exact hk)
    have hk_le : k ≤ D * q + D := by
      have hdiv := Nat.div_add_mod k D
      have hmod := Nat.mod_lt k hDpos
      change k ≤ D * (k / D) + D; omega
    have hbase : C0 + C1 * k < 2 ^ q := by
      have h1 : C0 + C1 * k ≤ C1 * D * q + (C0 + C1 * D) := by
        have hm : C1 * k ≤ C1 * (D * q + D) := Nat.mul_le_mul_left C1 hk_le
        rw [Nat.mul_add, ← Nat.mul_assoc] at hm; omega
      have h2 := hQ0 q hq_ge; omega
    have hpow_strict : ∀ {x y d : Nat}, 0 < d → x < y → x ^ d < y ^ d := by
      intro x y d hd hxy
      cases d with
      | zero => omega
      | succ d =>
        induction d with
        | zero => simpa using hxy
        | succ d ih =>
          rw [Nat.pow_succ, Nat.pow_succ]
          have h1 := ih (Nat.succ_pos d)
          have h2 : x ^ (d + 1) * x ≤ y ^ (d + 1) * x := Nat.mul_le_mul_right x (Nat.le_of_lt h1)
          have h3 : y ^ (d + 1) * x < y ^ (d + 1) * y :=
            Nat.mul_lt_mul_of_pos_left hxy (Nat.pow_pos (by omega))
          exact Nat.lt_of_le_of_lt h2 h3
    have hlt1 : (C0 + C1 * k) ^ D < (2 ^ q) ^ D := hpow_strict hDpos hbase
    have hDq_le : q * D ≤ k := by
      have hdiv := Nat.div_add_mod k D
      change (k / D) * D ≤ k; rw [Nat.mul_comm]; omega
    have hpow_le : (2 ^ q) ^ D ≤ 2 ^ k := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) hDq_le
    exact Nat.lt_of_lt_of_le hlt1 hpow_le

/-- **Theorem 3.3 (`theorem_exp_family_impossible_const_B_shift_uniform` `[机证]`):**
    For ANY constant varying-edge count `B` and ANY affine shift bound `S_max(k) ≤ A * k + B0`,
    there exists `K` such that for all `k ≥ K`, NO shift-uniform family on `B` varying edges
    can realize `2^k` pairwise future-distinguishable snapshots! -/
theorem theorem_exp_family_impossible_const_B_shift_uniform
    (B A B0 : Nat) (S_max : Nat → Nat) (hS : ∀ k, S_max k ≤ A * k + B0) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      ∀ (Ctx Obs : Type)
        (shiftOf : Fin (2 ^ k) → (Fin B → Fin (2 * S_max k + 1)))
        (evalOf  : (Fin B → Fin (2 * S_max k + 1)) → Ctx → Obs)
        (sem : Fin (2 ^ k) → Ctx → Obs),
        (∀ i c, sem i c = evalOf (shiftOf i) c) →
        ¬ PairwiseFutureDistinguishable sem := by
  rcases pow2_eventually_beats_poly (2 * B0 + 1) (2 * A) B with ⟨K, hK⟩
  refine ⟨K, fun k hk Ctx Obs shiftOf evalOf sem hfactor hdist => ?_⟩
  have hle := (theorem_shift_uniform_B_edges_fits_modelW3 shiftOf evalOf sem hfactor).2 hdist
  have hbase : 2 * S_max k + 1 ≤ (2 * B0 + 1) + (2 * A) * k := by
    have hs := hS k; rw [Nat.mul_assoc]; omega
  have hpoly : (2 * S_max k + 1) ^ B ≤ ((2 * B0 + 1) + (2 * A) * k) ^ B :=
    pow_le_pow_left_nat hbase B
  have hlt := hK k hk
  omega

/-! ============================================================================
    PART 4 — Positive Pure-`F+` `B = 1` Contrast (`h = x_0^2 x_2^{-1} x_1^{-1}`, `len ≤ 4k`, ZERO `F_{(0,1)}^{cpt}`)
    ============================================================================ -/

/-- Exact 4-generator compact bump `hBump = x_0^2 · x_2^{-1} · x_1^{-1}` supported on `[0, 2]`,
    mapping `(0, [false]) ↦ (1, [false])` and fixing ALL `(s, stk)` with `s ≥ 2`! -/
def hBump : List Gen := [⟨0, false⟩, ⟨0, false⟩, ⟨2, true⟩, ⟨1, true⟩]

theorem hBump_length : hBump.length = 4 := rfl

/-- `hBump` fixes every point with `slot ≥ 2` pointwise! -/
theorem hBump_fixes_ge2 (s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) (hs : 2 ≤ s) :
    evalWord hBump ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
  simp only [hBump, evalWord, evalGen, Bool.false_eq_true, ↓reduceIte, evalStepFwd, evalStepBwd,
    show ¬(s < 0) by omega, show ¬(s = 0) by omega,
    show ¬(s + 1 < 0) by omega, show ¬(s + 1 = 0) by omega,
    show ¬(s + 1 + 1 < 2) by omega, show ¬(s + 1 + 1 = 2) by omega, show ¬(s + 1 + 1 = 3) by omega,
    show ¬(s + 1 + 1 - 1 < 1) by omega, show ¬(s + 1 + 1 - 1 = 1) by omega, show ¬(s + 1 + 1 - 1 = 2) by omega]
  exact CanonPoint.ext' (by dsimp only; omega) rfl

/-- Axiom-free verification via `decide`: `hBump` maps `(0, [false]) ↦ (1, [false])`! -/
theorem hBump_moves_0_half :
    evalWord hBump ⟨0, [false], rfl⟩ = ⟨1, [false], rfl⟩ := by
  decide

/-- Disjoint-support `B = 1` single-wire Pure-`F+` word `bumpWord k x` of length `≤ 4 * k`
    using ZERO `F_{(0,1)}^{cpt}` (supported strictly inside `UpRay 1 = [1, 2k + 1]`)! -/
def bumpWordAux : Nat → (Nat → Bool) → List Gen
  | 0, _ => []
  | k + 1, f => bumpWordAux k f ++ (if f k then liftWord hBump (2 * k + 1) else [])

def natBit (x i : Nat) : Bool := (x / (2 ^ i)) % 2 == 1

def bumpWord (k x : Nat) : List Gen := bumpWordAux k (natBit x)

theorem bumpWord_length_le (k x : Nat) : (bumpWord k x).length ≤ 4 * k := by
  unfold bumpWord
  induction k with
  | zero => simp [bumpWordAux]
  | succ k ih =>
    simp only [bumpWordAux, List.length_append]
    cases natBit x k
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega
    · simp only [↓reduceIte, liftWord, List.length_map, hBump_length]; omega

/-- Disjointness of `liftWord hBump (2 * j + 1)` on points outside `[2 * j + 1, 2 * j + 3)`. -/
theorem lift_hBump_fixes_outside (j s : Nat) (stk : List Bool) (hcan : stripOnes stk = stk)
    (hout : s < 2 * j + 1 ∨ 2 * j + 3 ≤ s) :
    evalWord (liftWord hBump (2 * j + 1)) ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
  rw [evalWord_lift]
  rcases hout with hlt | hge
  · simp [hlt]
  · simp only [show ¬(s < 2 * j + 1) by omega, ↓reduceIte]
    rw [hBump_fixes_ge2 (s - (2 * j + 1)) stk hcan (by omega)]
    exact CanonPoint.ext' (by dsimp only; omega) rfl

/-- Exact coordinate action of `bumpWord k x` on `UpRay 1` odd-slot probe points
    `probePt i = (2 * i + 1, [false])` (`slot ≥ 1`, ZERO `F_{(0,1)}^{cpt}`!): -/
def probePt (i : Nat) : CanonPoint := ⟨2 * i + 1, [false], rfl⟩

theorem theorem_pure_fplus_4k_bump_exact (k x i : Nat) (hi : i < k) :
    evalWord (bumpWord k x) (probePt i) =
      if natBit x i then ⟨2 * i + 2, [false], rfl⟩ else ⟨2 * i + 1, [false], rfl⟩ := by
  unfold bumpWord probePt
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [bumpWordAux, evalWord_append]
    by_cases hlt : i < k
    · rw [ih hlt]
      cases natBit x i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases natBit x k
        · rfl
        · exact lift_hBump_fixes_outside k (2 * i + 1) [false] rfl (Or.inl (by omega))
      · simp only [↓reduceIte]
        cases natBit x k
        · rfl
        · exact lift_hBump_fixes_outside k (2 * i + 2) [false] rfl (Or.inl (by omega))
    · have hik : i = k := by omega
      subst hik
      -- All earlier bumps `j < i` have `2 * j + 3 ≤ 2 * i + 1`, so they fix `(2 * i + 1, [false])`!
      have hpref : ∀ m, m ≤ i → evalWord (bumpWordAux m (natBit x)) ⟨2 * i + 1, [false], rfl⟩ =
          ⟨2 * i + 1, [false], rfl⟩ := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [bumpWordAux, evalWord_append, ihm (by omega)]
          cases natBit x m
          · rfl
          · exact lift_hBump_fixes_outside m (2 * i + 1) [false] rfl (Or.inr (by omega))
      rw [hpref i (Nat.le_refl i)]
      cases natBit x i
      · simp [evalWord]
      · simp only [↓reduceIte, evalWord_lift, Nat.lt_irrefl, Nat.sub_self, hBump_moves_0_half]
        exact CanonPoint.ext' (by dsimp only; omega) rfl

private theorem nat_eq_of_natBit_eq :
    ∀ {k x y : Nat}, x < 2 ^ k → y < 2 ^ k →
      (∀ i : Nat, i < k → natBit x i = natBit y i) → x = y := by
  intro k
  induction k with
  | zero => intro x y hx hy _; simp at hx hy; omega
  | succ k ih =>
    intro x y hx hy hbits
    have h0 : natBit x 0 = natBit y 0 := hbits 0 (Nat.zero_lt_succ k)
    have hmod : x % 2 = y % 2 := by
      unfold natBit at h0
      simp only [Nat.pow_zero, Nat.div_one] at h0
      have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hx2 with h1 | h1 <;> rcases hy2 with h2 | h2 <;> simp [h1, h2] at h0 ⊢
    have hdiv : x / 2 = y / 2 := by
      apply ih (x := x / 2) (y := y / 2)
      · rw [Nat.pow_succ] at hx; omega
      · rw [Nat.pow_succ] at hy; omega
      · intro i hi
        have hsucc := hbits (i + 1) (Nat.succ_lt_succ hi)
        unfold natBit at hsucc ⊢
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hsucc
        exact hsucc
    omega

/-- 1-bit `ANN`/`COMM` probe observable on the `B = 1` wire `bumpWord k x` (`true` = `ANN`, `false` = `COMM`). -/
def bumpAnnObs (k : Nat) (x : Fin (2 ^ k)) (i : Fin k) : Bool :=
  decide (evalWord (bumpWord k x.val) (probePt i.val) = probePt i.val)

theorem bumpAnnObs_eq_not_bit (k : Nat) (x : Fin (2 ^ k)) (i : Fin k) :
    bumpAnnObs k x i = !(natBit x.val i.val) := by
  unfold bumpAnnObs
  rw [theorem_pure_fplus_4k_bump_exact k x.val i.val i.isLt]
  cases hb : natBit x.val i.val
  · simp [probePt]
  · simp only [↓reduceIte, Bool.not_true, decide_eq_false_iff_not]
    intro heq
    have hs : 2 * i.val + 2 = 2 * i.val + 1 := congrArg CanonPoint.slot heq
    omega

theorem bumpAnnObs_distinguishable (k : Nat) :
    PairwiseFutureDistinguishable (bumpAnnObs k) := by
  intro x y hne
  have hsearch : ∀ m (hm : m ≤ k),
      (∃ i : Fin k, i.val < m ∧ natBit x.val i.val ≠ natBit y.val i.val) ∨
      (∀ i : Fin k, i.val < m → natBit x.val i.val = natBit y.val i.val) := by
    intro m hm
    induction m with
    | zero => exact Or.inr (fun _ hi => by omega)
    | succ m' ihm =>
      rcases ihm (by omega) with ⟨i, hi, hdiff⟩ | hsame
      · exact Or.inl ⟨i, by omega, hdiff⟩
      · let cur : Fin k := ⟨m', by omega⟩
        by_cases hcur : natBit x.val m' = natBit y.val m'
        · refine Or.inr (fun i hi => ?_)
          by_cases hlt : i.val < m'
          · exact hsame i hlt
          · have heq : i.val = m' := by omega
            rw [heq]; exact hcur
        · exact Or.inl ⟨cur, Nat.lt_succ_self m', hcur⟩
  rcases hsearch k (Nat.le_refl k) with ⟨i, _, hdiff⟩ | hall
  · refine ⟨i, ?_⟩
    rw [bumpAnnObs_eq_not_bit, bumpAnnObs_eq_not_bit]
    intro heq
    apply hdiff
    cases hx : natBit x.val i.val <;> cases hy : natBit y.val i.val <;> simp [hx, hy] at heq ⊢
  · exfalso
    exact hne (Fin.ext (nat_eq_of_natBit_eq x.isLt y.isLt (fun i hi => hall ⟨i, hi⟩ hi)))

/-- Pointer-free `Model W3` region capacity on `B` edges/nodes with `(C_w, c_w)` words. -/
def ModelW3RegionStates (B C_w c_w N : Nat) : Nat :=
  2 ^ (B * C_w * (c_w * (Nat.log2 (2 + N) + 1)))

theorem modelW3_region_states_le_poly (B C_w c_w N : Nat) :
    ModelW3RegionStates B C_w c_w N ≤ (2 * (2 + N)) ^ (B * C_w * c_w) := by
  unfold ModelW3RegionStates
  have hmul : B * C_w * (c_w * (Nat.log2 (2 + N) + 1)) =
      (Nat.log2 (2 + N) + 1) * (B * C_w * c_w) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (B * C_w * c_w)]
  rw [hmul, Nat.pow_mul]
  have hbase : 2 ^ (Nat.log2 (2 + N) + 1) ≤ 2 * (2 + N) := by
    rw [Nat.pow_succ]
    have h := two_pow_log2_le (n := 2 + N) (by omega)
    omega
  exact pow_le_pow_left_nat hbase (B * C_w * c_w)

/-- **Theorem 4.1 (`theorem_pure_fplus_4k_bump_kills_rep_independent_W3` `[机证]`):**
    On `B = 1` single wire of length `≤ 4 * k` using ZERO `F_{(0,1)}^{cpt}` (all probes in `UpRay 1`!),
    Pure-`F+` unconditionally kills Representation-Independent `Model W3` — even for 1-bit `ANN`/`COMM`
    observables! Contrasts directly with Parts 2 & 3's conservation laws for Pure Closed UTLC. -/
theorem theorem_pure_fplus_4k_bump_kills_rep_independent_W3
    (C_w c_w A B0 n0 : Nat) (u : Nat → Nat) (hu : ∀ k, u k ≤ A * k + B0) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k →
      ∀ mach : RepIndependentLocalMachine (2 ^ k) (ModelW3RegionStates 1 C_w c_w (n0 + u k)) (Fin k) Bool,
        ¬ mach.Sound (bumpAnnObs k) := by
  let D := 1 * C_w * c_w
  let C0 := 2 * (2 + n0 + B0)
  let C1 := 2 * A
  rcases pow2_eventually_beats_poly C0 C1 D with ⟨K, hK⟩
  refine ⟨K, fun k hk mach => ?_⟩
  have hS_le : ModelW3RegionStates 1 C_w c_w (n0 + u k) ≤ (C0 + C1 * k) ^ D := by
    have h1 := modelW3_region_states_le_poly 1 C_w c_w (n0 + u k)
    have h2 : 2 * (2 + (n0 + u k)) ≤ C0 + C1 * k := by
      have huk := hu k; dsimp only [C0, C1]; rw [Nat.mul_assoc]; omega
    exact Nat.le_trans h1 (pow_le_pow_left_nat h2 D)
  have hlt : ModelW3RegionStates 1 C_w c_w (n0 + u k) < 2 ^ k :=
    Nat.lt_of_le_of_lt hS_le (hK k hk)
  exact rep_independent_pigeonhole_lower_bound hlt (bumpAnnObs k) (bumpAnnObs_distinguishable k) mach

end S8S10.ClosedUTLCCutConcentration
