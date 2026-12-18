/-
  Sprint 43 — Track 43B (`Candidate 101` / `s8s10-cdd101`)
  Pure-Semantic Boss-1 Geometry:
  Bound piece counts by direction changes and the log-slope band.
  Track 43B's historical names containing "osc" refer to Track 43C's
  turns (sign changes of jumps), not to sign changes of the exponents.
  The descriptor count in Part 3 does not establish a lossless SLP bound.
  Part 4 is conditional on the two independent OscSlopeNetModel couplings.

  Standalone `Init`-only Lean `4.24.0` formalization (zero extra modules,
  zero custom postulates, strictly standard kernel rules).

  Contents:
  - Part 0: Constructive `ilog2` & Power-of-Two / Polynomial Arithmetic Helpers
  - Part 1: Discrete Log-Slope Sequences, Monotone Runs & Theorem 1
            (`theorem_monotone_run_len_le_slope_span`)
  - Part 2: Piecewise-Affine Homeomorphisms, Exact Monotone-Run Decomposition & Theorem 2
            (`theorem_osc_and_maxSlope_bound_breakpoints`, plus sharp & full-cycle variants)
  - Part 3: Compressed Monotone-Ladder / SLP Atoms & Theorem 3
            (`theorem_osc_and_expSlope_slp_bound`, plus exponential-slope polynomial corollary)
  - Part 4: Closed-UTLC Semantic Execution Model & Theorem 4
            (`theorem_poly_osc_implies_full_utlc_detpolyram`)
  - Part 5: Constructive Non-Vacuity Witnesses (`BFLW` forced-oscillation lower bound,
            `SqAltF0F1`/`RC2^k` exponential-slope linear-SLP witness, concrete `DetPolyRAM` model)
            & Track 43B Master Capstone (`track43b_oscillation_bound_implies_polyram_master`)
-/

namespace S8S10.OscillationBoundImpliesPolyRAM

-- =============================================================================
-- PART 0: CONSTRUCTIVE `ilog2` & POWER-OF-TWO / POLYNOMIAL HELPERS
-- =============================================================================

/-- Constructive floor base-2 logarithm on `Nat` (`ilog2 0 = 0`, `ilog2 1 = 0`, `ilog2 2 = 1`, ...). -/
def ilog2 (n : Nat) : Nat :=
  if n < 2 then 0 else ilog2 (n / 2) + 1

theorem ilog2_lt_two {n : Nat} (h : n < 2) : ilog2 n = 0 := by
  unfold ilog2
  simp [h]

theorem ilog2_ge_two {n : Nat} (h : 2 ≤ n) : ilog2 n = ilog2 (n / 2) + 1 := by
  conv => lhs; unfold ilog2
  have hnot : ¬ (n < 2) := by omega
  simp [hnot]

theorem pow2_ilog2_le : ∀ n : Nat, 1 ≤ n → 2 ^ ilog2 n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1
    by_cases h2 : n < 2
    · rw [ilog2_lt_two h2, Nat.pow_zero]
      exact h1
    · have hge : 2 ≤ n := by omega
      rw [ilog2_ge_two hge, Nat.pow_succ]
      have hdiv_lt : n / 2 < n := by omega
      have hdiv_pos : 1 ≤ n / 2 := by omega
      have hrec := ih (n / 2) hdiv_lt hdiv_pos
      omega

theorem lt_pow2_ilog2_succ : ∀ n : Nat, n < 2 ^ (ilog2 n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : n < 2
    · rw [ilog2_lt_two h2]
      simp only [Nat.zero_add, Nat.pow_one]
      exact h2
    · have hge : 2 ≤ n := by omega
      rw [ilog2_ge_two hge, Nat.pow_succ]
      have hdiv_lt : n / 2 < n := by omega
      have hrec := ih (n / 2) hdiv_lt
      omega

theorem ilog2_le_of_lt_pow2_succ {n k : Nat} (h : n < 2 ^ (k + 1)) : ilog2 n ≤ k := by
  cases n with
  | zero =>
    rw [ilog2_lt_two (by omega)]
    exact Nat.zero_le k
  | succ m =>
    by_cases hle : ilog2 (m + 1) ≤ k
    · exact hle
    · exfalso
      have hgt : k + 1 ≤ ilog2 (m + 1) := by omega
      have hp1 : 2 ^ (k + 1) ≤ 2 ^ ilog2 (m + 1) := Nat.pow_le_pow_right (by omega) hgt
      have hp2 : 2 ^ ilog2 (m + 1) ≤ m + 1 := pow2_ilog2_le (m + 1) (by omega)
      omega

theorem ilog2_mono {a b : Nat} (h : a ≤ b) : ilog2 a ≤ ilog2 b := by
  apply ilog2_le_of_lt_pow2_succ
  have hb := lt_pow2_ilog2_succ b
  omega

theorem ilog2_pow2 : ∀ k : Nat, ilog2 (2 ^ k) = k := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.pow_zero]
    exact ilog2_lt_two (by omega)
  | succ k ih =>
    have hge : 2 ≤ 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    rw [ilog2_ge_two hge]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    rw [hdiv, ih]

theorem ilog2_double {m : Nat} (hm : 1 ≤ m) : ilog2 (2 * m) = ilog2 m + 1 := by
  have hge : 2 ≤ 2 * m := by omega
  rw [ilog2_ge_two hge]
  have hdiv : 2 * m / 2 = m := by omega
  rw [hdiv]

theorem ilog2_two_mul_add_one_le (S : Nat) : ilog2 (2 * S + 1) ≤ ilog2 (S + 2) + 1 := by
  have hle : 2 * S + 1 ≤ 2 * (S + 2) := by omega
  have h1 : ilog2 (2 * S + 1) ≤ ilog2 (2 * (S + 2)) := ilog2_mono hle
  rw [ilog2_double (by omega)] at h1
  exact h1

theorem pow2_add_two_lt (e : Nat) : 2 ^ e + 2 < 2 ^ (e + 2) := by
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
  have hpow : 2 ^ (e + 2) = 4 * 2 ^ e := by
    rw [Nat.pow_succ, Nat.pow_succ]
    omega
  omega

theorem ilog2_add_two_le_of_le_pow2 {S e : Nat} (hS : S ≤ 2 ^ e) :
    ilog2 (S + 2) ≤ e + 1 := by
  apply ilog2_le_of_lt_pow2_succ
  have hlt : 2 ^ e + 2 < 2 ^ (e + 2) := pow2_add_two_lt e
  have heq : e + 1 + 1 = e + 2 := by omega
  rw [heq]
  omega

/-- Sum of a list of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_append (xs ys : List Nat) :
    sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [List.cons_append, sumNat, ih]
    omega

theorem sumNat_le_length_mul_bound (xs : List Nat) (B : Nat)
    (hB : ∀ x ∈ xs, x ≤ B) :
    sumNat xs ≤ xs.length * B := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [sumNat, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx : x ≤ B := hB x (by simp)
    have hxs : sumNat xs ≤ xs.length * B :=
      ih (fun y hy => hB y (by simp [hy]))
    omega

theorem flatten_length_eq_sumNat {α : Type} (xss : List (List α)) :
    xss.flatten.length = sumNat (xss.map List.length) := by
  induction xss with
  | nil => simp [sumNat]
  | cons xs xss ih =>
    simp only [List.flatten_cons, List.length_append, List.map_cons, sumNat, ih]

theorem mem_flatten_of_mem {α : Type} {x : α} {xs : List α} {xss : List (List α)}
    (hx : x ∈ xs) (hxs : xs ∈ xss) : x ∈ xss.flatten := by
  induction xss with
  | nil => cases hxs
  | cons ys yss ih =>
    simp only [List.flatten_cons, List.mem_append]
    cases hxs with
    | head => exact Or.inl hx
    | tail _ htail => exact Or.inr (ih htail)


-- =============================================================================
-- PART 1: DISCRETE LOG-SLOPE SEQUENCES, MONOTONE RUNS & THEOREM 1
-- =============================================================================

/-- No two adjacent elements of the discrete log-slope sequence are equal
    (every breakpoint is genuine). -/
def NoAdjEq : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ NoAdjEq (b :: rest)

/-- Strictly increasing integer sequence. -/
def StrictlyInc : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlyInc (b :: rest)

/-- Strictly decreasing integer sequence. -/
def StrictlyDec : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b < a ∧ StrictlyDec (b :: rest)

/-- Strictly monotone integer sequence (either strictly increasing or strictly decreasing). -/
def StrictlyMono (es : List Int) : Prop :=
  StrictlyInc es ∨ StrictlyDec es

/-- Every log-slope `e` in `es` lies inside the symmetric band `[-S, S]` (i.e. `|e| ≤ S`). -/
def InSlopeBand (S : Nat) (es : List Int) : Prop :=
  ∀ e ∈ es, -(S : Int) ≤ e ∧ e ≤ (S : Int)

theorem inSlopeBand_natAbs {S : Nat} {es : List Int} (h : InSlopeBand S es) :
    ∀ e ∈ es, e.natAbs ≤ S := by
  intro e he
  have hb := h e he
  omega

theorem strictlyInc_head_le_mem :
    ∀ (x : Int) (xs : List Int), StrictlyInc (x :: xs) → ∀ y ∈ x :: xs, x ≤ y := by
  intro x xs
  induction xs generalizing x with
  | nil =>
    intro _ y hy
    simp only [List.mem_singleton] at hy
    omega
  | cons z zs ih =>
    intro hinc y hy
    rcases hinc with ⟨hxz, htail⟩
    cases hy with
    | head => exact Int.le_refl x
    | tail _ hmem =>
      have hzy : z ≤ y := ih z htail y hmem
      omega

theorem strictlyDec_mem_le_head :
    ∀ (x : Int) (xs : List Int), StrictlyDec (x :: xs) → ∀ y ∈ x :: xs, y ≤ x := by
  intro x xs
  induction xs generalizing x with
  | nil =>
    intro _ y hy
    simp only [List.mem_singleton] at hy
    omega
  | cons z zs ih =>
    intro hdec y hy
    rcases hdec with ⟨hzx, htail⟩
    cases hy with
    | head => exact Int.le_refl x
    | tail _ hmem =>
      have hyz : y ≤ z := ih z htail y hmem
      omega

theorem strictlyInc_len_le_span :
    ∀ (es : List Int) (lo hi : Int),
      StrictlyInc es →
      (∀ e ∈ es, lo ≤ e ∧ e ≤ hi) →
      es.length ≤ (hi - lo).toNat + 1 := by
  intro es
  induction es with
  | nil =>
    intro lo hi _ _
    simp
  | cons a rest ih =>
    intro lo hi hinc hband
    cases rest with
    | nil =>
      simp
    | cons b bs =>
      rcases hinc with ⟨hab, htail⟩
      have ha : lo ≤ a ∧ a ≤ hi := hband a (by simp)
      have hb : lo ≤ b ∧ b ≤ hi := hband b (by simp)
      have htail_band : ∀ e ∈ b :: bs, b ≤ e ∧ e ≤ hi := by
        intro e he
        refine ⟨strictlyInc_head_le_mem b bs htail e he, (hband e (by simp [he])).2⟩
      have hrec := ih b hi htail htail_band
      simp only [List.length_cons] at hrec ⊢
      omega

theorem strictlyDec_len_le_span :
    ∀ (es : List Int) (lo hi : Int),
      StrictlyDec es →
      (∀ e ∈ es, lo ≤ e ∧ e ≤ hi) →
      es.length ≤ (hi - lo).toNat + 1 := by
  intro es
  induction es with
  | nil =>
    intro lo hi _ _
    simp
  | cons a rest ih =>
    intro lo hi hdec hband
    cases rest with
    | nil =>
      simp
    | cons b bs =>
      rcases hdec with ⟨hba, htail⟩
      have ha : lo ≤ a ∧ a ≤ hi := hband a (by simp)
      have hb : lo ≤ b ∧ b ≤ hi := hband b (by simp)
      have htail_band : ∀ e ∈ b :: bs, lo ≤ e ∧ e ≤ b := by
        intro e he
        refine ⟨(hband e (by simp [he])).1, strictlyDec_mem_le_head b bs htail e he⟩
      have hrec := ih lo b htail htail_band
      simp only [List.length_cons] at hrec ⊢
      omega

/-- **Theorem 1 (`theorem_monotone_run_len_le_slope_span`)**:
    Every strictly monotone integer sequence inside `[-S, S]` has length `≤ 2 * S + 1`. -/
theorem theorem_monotone_run_len_le_slope_span
    (es : List Int) (S : Nat)
    (hMono : StrictlyMono es)
    (hBand : InSlopeBand S es) :
    es.length ≤ 2 * S + 1 := by
  have hspan : ((S : Int) - -(S : Int)).toNat = 2 * S := by omega
  rcases hMono with hInc | hDec
  · have h := strictlyInc_len_le_span es (-(S : Int)) (S : Int) hInc hBand
    rw [hspan] at h
    exact h
  · have h := strictlyDec_len_le_span es (-(S : Int)) (S : Int) hDec hBand
    rw [hspan] at h
    exact h


-- =============================================================================
-- PART 2: PIECEWISE-AFFINE HOMEOMORPHISMS, MONOTONE-RUN DECOMPOSITION & THEOREM 2
-- =============================================================================

/-- Step directions between adjacent log-slopes (`true` = slope-increasing, `false` = slope-decreasing). -/
def stepDirs : List Int → List Bool
  | [] => []
  | [_] => []
  | a :: b :: rest => decide (a < b) :: stepDirs (b :: rest)

/-- Number of direction flips (changes between slope-increasing and slope-decreasing) in a direction list. -/
def dirFlips : List Bool → Nat
  | [] => 0
  | [_] => 0
  | b₁ :: b₂ :: rest => (if b₁ = b₂ then 0 else 1) + dirFlips (b₂ :: rest)

/-- Number of direction flips starting from an active incoming direction `dir`. -/
def flipsFrom (dir : Bool) : List Bool → Nat
  | [] => 0
  | d :: ds => (if d = dir then 0 else 1) + flipsFrom d ds

theorem flipsFrom_cons_same (d : Bool) (ds : List Bool) :
    flipsFrom d (d :: ds) = dirFlips (d :: ds) := by
  induction ds generalizing d with
  | nil => simp [flipsFrom, dirFlips]
  | cons d₂ rest ih =>
    simp only [flipsFrom, dirFlips, ↓reduceIte, Nat.zero_add]
    have hrec := ih d₂
    simp only [flipsFrom, ↓reduceIte, Nat.zero_add] at hrec
    by_cases h : d = d₂
    · subst h
      simp [hrec]
    · have h' : d₂ ≠ d := Ne.symm h
      simp [h, h', hrec]

/-- Direction changes of log-slopes. With unequal neighbours this counts the
    sign changes of the nonzero jumps, as in Track 43C turns. -/
def turnsSeq (es : List Int) : Nat :=
  dirFlips (stepDirs es)

/-- Compatibility name for the original 43B API. -/
abbrev oscSeq := turnsSeq

/-- Canonical reduced log-slope profile of a piecewise-affine homeomorphism `g ∈ F`:
    `B(g) + 1` maximal affine pieces with slopes `2^{e_0}, ..., 2^{e_B}` and `e_i ≠ e_{i+1}`. -/
structure PiecewiseAffineHomeo where
  slopes   : List Int
  nonempty : slopes ≠ []
  noAdjEq  : NoAdjEq slopes

namespace PiecewiseAffineHomeo

/-- Number of maximal affine pieces of `g`. -/
def numPieces (g : PiecewiseAffineHomeo) : Nat :=
  g.slopes.length

/-- Number of genuine breakpoints `B(g) = numPieces(g) - 1`. -/
def breakpoints (g : PiecewiseAffineHomeo) : Nat :=
  g.slopes.length - 1

/-- Count turns, even if all log-slopes have the same sign. -/
def turns (g : PiecewiseAffineHomeo) : Nat :=
  turnsSeq g.slopes

/-- Compatibility name. The 43A/43C sign count cannot be substituted. -/
abbrev osc := turns

/-- Every log-slope of `g` lies in `[-S, S]`. -/
def boundedSlope (g : PiecewiseAffineHomeo) (S : Nat) : Prop :=
  InSlopeBand S g.slopes

end PiecewiseAffineHomeo

/-- Prepend `x` to the first run of a run-list. -/
def prependHead (x : Int) : List (List Int) → List (List Int)
  | [] => [[x]]
  | r :: rs => (x :: r) :: rs

/-- Exact partition of `prev :: rest` into strictly monotone runs given incoming direction `dir`. -/
def decomposeWithDir (dir : Bool) : Int → List Int → List (List Int)
  | prev, [] => [[prev]]
  | prev, y :: ys =>
    let d := decide (prev < y)
    if d = dir then
      prependHead prev (decomposeWithDir dir y ys)
    else
      [prev] :: decomposeWithDir d y ys

/-- Constructive decomposition of any discrete log-slope sequence into strictly monotone runs. -/
def decomposeRuns : List Int → List (List Int)
  | [] => []
  | [x] => [[x]]
  | x :: y :: ys => decomposeWithDir (decide (x < y)) x (y :: ys)

/-- Direction-tagged monotonicity: `true` means `StrictlyInc`, `false` means `StrictlyDec`. -/
def StrictlyMonoDir (dir : Bool) (r : List Int) : Prop :=
  if dir then StrictlyInc r else StrictlyDec r

theorem strictlyMono_of_dir {dir : Bool} {r : List Int} (h : StrictlyMonoDir dir r) :
    StrictlyMono r := by
  cases dir
  · exact Or.inr h
  · exact Or.inl h

/-- Structural invariant of `decomposeWithDir`:
    1. Exact partition: `runs.flatten = prev :: rest`.
    2. Exact run count: `runs.length = flipsFrom dir (stepDirs (prev :: rest)) + 1`.
    3. Nonempty first run starting with `prev`, strictly monotone in direction `dir`,
       and every subsequent run is nonempty and strictly monotone. -/
theorem decomposeWithDir_spec :
    ∀ (rest : List Int) (dir : Bool) (prev : Int),
      NoAdjEq (prev :: rest) →
      let runs := decomposeWithDir dir prev rest
      runs.flatten = prev :: rest ∧
      runs.length = flipsFrom dir (stepDirs (prev :: rest)) + 1 ∧
      ∃ rTail rs,
        runs = (prev :: rTail) :: rs ∧
        StrictlyMonoDir dir (prev :: rTail) ∧
        (∀ r ∈ rs, r ≠ [] ∧ StrictlyMono r) := by
  intro rest
  induction rest with
  | nil =>
    intro dir prev _
    refine ⟨by simp [decomposeWithDir], by simp [decomposeWithDir, stepDirs, flipsFrom],
            [], [], rfl, ?_, by simp⟩
    cases dir <;> simp [StrictlyMonoDir, StrictlyInc, StrictlyDec]
  | cons y ys ih =>
    intro dir prev hno
    rcases hno with ⟨hne, hno_tail⟩
    have hrec := ih (decide (prev < y)) y hno_tail
    rcases hrec with ⟨hflat, hlen, rTail, rs, hruns, hfirst, hrest⟩
    by_cases hdir : decide (prev < y) = dir
    · -- Same direction: prepend `prev` to the first run of `decomposeWithDir dir y ys`.
      have hrec_dir : decomposeWithDir dir y ys = (y :: rTail) :: rs := by
        rw [← hdir]
        exact hruns
      have hdecomp : decomposeWithDir dir prev (y :: ys) = (prev :: y :: rTail) :: rs := by
        simp only [decomposeWithDir, hdir, ↓reduceIte]
        rw [hrec_dir]
        rfl
      refine ⟨?_, ?_, y :: rTail, rs, hdecomp, ?_, hrest⟩
      · rw [hdecomp]
        have hflat' : ((y :: rTail) :: rs).flatten = y :: ys := by
          rw [← hruns]
          exact hflat
        simp only [List.flatten_cons, List.cons_append] at hflat' ⊢
        rw [hflat']
      · rw [hdecomp]
        simp only [stepDirs, flipsFrom, hdir, ↓reduceIte, Nat.zero_add]
        have hlen' : ((y :: rTail) :: rs).length = flipsFrom (decide (prev < y)) (stepDirs (y :: ys)) + 1 := by
          rw [← hruns]
          exact hlen
        simpa [hdir] using hlen'
      · cases hdir_val : dir
        · -- `dir = false`, so `decide (prev < y) = false`, hence `y < prev` (since `prev ≠ y`).
          have hd_false : decide (prev < y) = false := by rw [hdir, hdir_val]
          have hnotlt : ¬ (prev < y) := of_decide_eq_false hd_false
          have hlt : y < prev := by omega
          have hfirst_dec : StrictlyDec (y :: rTail) := by
            have := hfirst
            rw [hd_false] at this
            exact this
          exact ⟨hlt, hfirst_dec⟩
        · -- `dir = true`, so `decide (prev < y) = true`, hence `prev < y`.
          have hd_true : decide (prev < y) = true := by rw [hdir, hdir_val]
          have hlt : prev < y := of_decide_eq_true hd_true
          have hfirst_inc : StrictlyInc (y :: rTail) := by
            have := hfirst
            rw [hd_true] at this
            exact this
          exact ⟨hlt, hfirst_inc⟩
    · -- Direction flipped: close `[prev]` and start a new run at `y :: ys`.
      have hdecomp : decomposeWithDir dir prev (y :: ys) = [prev] :: decomposeWithDir (decide (prev < y)) y ys := by
        simp only [decomposeWithDir, hdir, ↓reduceIte]
      refine ⟨?_, ?_, [], decomposeWithDir (decide (prev < y)) y ys, hdecomp, ?_, ?_⟩
      · rw [hdecomp]
        simp only [List.flatten_cons, List.singleton_append, hflat]
      · rw [hdecomp]
        simp only [List.length_cons, stepDirs, flipsFrom, hdir, ↓reduceIte]
        omega
      · cases dir <;> simp [StrictlyMonoDir, StrictlyInc, StrictlyDec]
      · intro r hr
        rw [hruns] at hr
        cases hr with
        | head =>
          exact ⟨by simp, strictlyMono_of_dir hfirst⟩
        | tail _ hmem =>
          exact hrest r hmem

/-- Master specification of `decomposeRuns` for any nonempty `NoAdjEq` slope sequence. -/
theorem decomposeRuns_spec (es : List Int) (hne : es ≠ []) (hno : NoAdjEq es) :
    (decomposeRuns es).flatten = es ∧
    (decomposeRuns es).length = oscSeq es + 1 ∧
    ∀ r ∈ decomposeRuns es, r ≠ [] ∧ StrictlyMono r := by
  cases es with
  | nil => exact absurd rfl hne
  | cons x rest =>
    cases rest with
    | nil =>
      refine ⟨by simp [decomposeRuns], by simp [decomposeRuns, oscSeq, turnsSeq, stepDirs, dirFlips], ?_⟩
      intro r hr
      simp only [decomposeRuns, List.mem_singleton] at hr
      subst hr
      exact ⟨by simp, Or.inl trivial⟩
    | cons y ys =>
      have hspec := decomposeWithDir_spec (y :: ys) (decide (x < y)) x hno
      rcases hspec with ⟨hflat, hlen, rTail, rs, hruns, hfirst, hrest⟩
      refine ⟨hflat, ?_, ?_⟩
      · simp only [decomposeRuns]
        rw [hlen]
        have hosc : oscSeq (x :: y :: ys) = flipsFrom (decide (x < y)) (stepDirs (x :: y :: ys)) := by
          simp only [oscSeq, turnsSeq, stepDirs]
          exact (flipsFrom_cons_same (decide (x < y)) (stepDirs (y :: ys))).symm
        omega
      · intro r hr
        simp only [decomposeRuns] at hr
        rw [hruns] at hr
        cases hr with
        | head =>
          exact ⟨by simp, strictlyMono_of_dir hfirst⟩
        | tail _ hmem =>
          exact hrest r hmem

/-- Sharp piece-count bound: `g.numPieces ≤ (g.turns + 1) * (2 * S + 1)`. -/
theorem theorem_osc_and_maxSlope_bound_pieces_sharp
    (g : PiecewiseAffineHomeo) (S : Nat)
    (hBand : g.boundedSlope S) :
    g.numPieces ≤ (g.turns + 1) * (2 * S + 1) := by
  have hspec := decomposeRuns_spec g.slopes g.nonempty g.noAdjEq
  rcases hspec with ⟨hflat, hlen, hruns⟩
  have hpiece : g.numPieces = sumNat ((decomposeRuns g.slopes).map List.length) := by
    unfold PiecewiseAffineHomeo.numPieces
    have hl := congrArg List.length hflat
    rw [flatten_length_eq_sumNat] at hl
    exact hl.symm
  rw [hpiece]
  have hbound : ∀ m ∈ (decomposeRuns g.slopes).map List.length, m ≤ 2 * S + 1 := by
    intro m hm
    rcases List.mem_map.mp hm with ⟨r, hr, rfl⟩
    have hrMono : StrictlyMono r := (hruns r hr).2
    have hrBand : InSlopeBand S r := by
      intro e he
      apply hBand e
      rw [← hflat]
      exact mem_flatten_of_mem he hr
    exact theorem_monotone_run_len_le_slope_span r S hrMono hrBand
  have hsum := sumNat_le_length_mul_bound ((decomposeRuns g.slopes).map List.length) (2 * S + 1) hbound
  simp only [List.length_map] at hsum
  rw [hlen] at hsum
  exact hsum

/-- **Theorem 2 (`theorem_osc_and_maxSlope_bound_breakpoints`)**:
    For EVERY piecewise-affine homeomorphism `g` with `turns(g) ≤ K` and `∀ e ∈ g.slopes, |e| ≤ S`:
      `B(g) ≤ (2 * K + 2) * (2 * S + 1)`.
    (No `BFLW` `2^d` bushy explosion is ever possible at bounded `osc` + bounded `S`.) -/
theorem theorem_osc_and_maxSlope_bound_breakpoints
    (g : PiecewiseAffineHomeo) (K S : Nat)
    (hOsc : g.turns ≤ K)
    (hBand : g.boundedSlope S) :
    g.breakpoints ≤ (2 * K + 2) * (2 * S + 1) := by
  have hsharp := theorem_osc_and_maxSlope_bound_pieces_sharp g S hBand
  have hbp : g.breakpoints ≤ g.numPieces := Nat.sub_le g.slopes.length 1
  have hk : g.turns + 1 ≤ 2 * K + 2 := by omega
  have hmul : (g.turns + 1) * (2 * S + 1) ≤ (2 * K + 2) * (2 * S + 1) :=
    Nat.mul_le_mul_right (2 * S + 1) hk
  omega

/-- Full-cycle corollary: even if `K` counts full up-down oscillation cycles
    (so `g.turns ≤ 2 * K + 1` direction flips), `B(g) ≤ (2 * K + 2) * (2 * S + 1)` STILL holds! -/
theorem theorem_full_cycle_osc_bound_breakpoints
    (g : PiecewiseAffineHomeo) (K S : Nat)
    (hCycle : g.turns ≤ 2 * K + 1)
    (hBand : g.boundedSlope S) :
    g.breakpoints ≤ (2 * K + 2) * (2 * S + 1) := by
  have hsharp := theorem_osc_and_maxSlope_bound_pieces_sharp g S hBand
  have hbp : g.breakpoints ≤ g.numPieces := Nat.sub_le g.slopes.length 1
  have hk : g.turns + 1 ≤ 2 * K + 2 := by omega
  have hmul : (g.turns + 1) * (2 * S + 1) ≤ (2 * K + 2) * (2 * S + 1) :=
    Nat.mul_le_mul_right (2 * S + 1) hk
  omega


-- =============================================================================
-- PART 3: COMPRESSED MONOTONE-LADDER / SLP ATOMS & THEOREM 3
-- =============================================================================

/-- Shape descriptor of one monotone run. A decoder also needs a rule for its gaps. -/
structure MonotoneLadderAtom where
  dir        : Bool   -- `true` = increasing, `false` = decreasing
  startSlope : Int    -- starting log-slope `e_start`
  runLen     : Nat    -- number of pieces in this monotone run
  hLenPos    : 1 ≤ runLen
  templateSz : Nat    -- template size of the monotone-ladder generator

/-- Concrete SLP representation size of a single `MonotoneLadderAtom`:
    template overhead + binary encoding of `|startSlope|` + binary encoding of `runLen` + sign/dir bit. -/
def atomSLPSize (a : MonotoneLadderAtom) : Nat :=
  a.templateSz + (ilog2 a.startSlope.natAbs + 1) + (ilog2 a.runLen + 1) + 1

/-- List of run descriptors. The size below charges headers and template sizes. -/
abbrev MonotoneSLPDecomp := List MonotoneLadderAtom

/-- Total SLP size `P_slp(D)` of a monotone-ladder SLP decomposition. -/
def pSlpSize (D : MonotoneSLPDecomp) : Nat :=
  sumNat (D.map atomSLPSize)

/-- Total unfolded piece count covered by a monotone-ladder SLP decomposition. -/
def slpUnfoldedPieces (D : MonotoneSLPDecomp) : Nat :=
  sumNat (D.map MonotoneLadderAtom.runLen)

/-- A single `MonotoneLadderAtom` for a strictly monotone run in `[-S, S]` with template overhead
    `≤ cTpl` has SLP size `≤ (cTpl + 4) * (ilog2 (S + 2) + 1)`. -/
theorem atomSLPSize_le_log_slope (a : MonotoneLadderAtom) (S cTpl : Nat)
    (hStart : a.startSlope.natAbs ≤ S)
    (hLen : a.runLen ≤ 2 * S + 1)
    (hTpl : a.templateSz ≤ cTpl) :
    atomSLPSize a ≤ (cTpl + 4) * (ilog2 (S + 2) + 1) := by
  unfold atomSLPSize
  have h1 : ilog2 a.startSlope.natAbs ≤ ilog2 (S + 2) :=
    ilog2_mono (by omega)
  have h2 : ilog2 a.runLen ≤ ilog2 (S + 2) + 1 :=
    Nat.le_trans (ilog2_mono hLen) (ilog2_two_mul_add_one_le S)
  have hsum : a.templateSz + (ilog2 a.startSlope.natAbs + 1) + (ilog2 a.runLen + 1) + 1
      ≤ cTpl + 4 + 2 * ilog2 (S + 2) := by omega
  have hmul : cTpl + 4 + 2 * ilog2 (S + 2) ≤ (cTpl + 4) * (ilog2 (S + 2) + 1) := by
    have hge : 2 ≤ cTpl + 4 := by omega
    have hprod : 2 * ilog2 (S + 2) ≤ (cTpl + 4) * ilog2 (S + 2) :=
      Nat.mul_le_mul_right (ilog2 (S + 2)) hge
    rw [Nat.mul_add, Nat.mul_one]
    omega
  omega

/-- Compile a nonempty strictly monotone run into a `MonotoneLadderAtom` of template size `cTpl`. -/
def compileRunToAtom (cTpl : Nat) (r : List Int) (hne : r ≠ []) : MonotoneLadderAtom :=
  match r, hne with
  | x :: xs, _ =>
    let dir := match xs with
      | [] => true
      | y :: _ => decide (x < y)
    { dir := dir
      startSlope := x
      runLen := (x :: xs).length
      hLenPos := by simp
      templateSz := cTpl }

/-- Compile a list of nonempty runs into a `MonotoneSLPDecomp`. -/
def compileRunsToSLP (cTpl : Nat) : (runs : List (List Int)) → (∀ r ∈ runs, r ≠ []) → MonotoneSLPDecomp
  | [], _ => []
  | r :: rs, hne =>
    compileRunToAtom cTpl r (hne r (by simp)) ::
      compileRunsToSLP cTpl rs (fun r' hr' => hne r' (by simp [hr']))

theorem compileRunsToSLP_length (cTpl : Nat) (runs : List (List Int))
    (hne : ∀ r ∈ runs, r ≠ []) :
    (compileRunsToSLP cTpl runs hne).length = runs.length := by
  induction runs with
  | nil => simp [compileRunsToSLP]
  | cons r rs ih =>
    simp only [compileRunsToSLP, List.length_cons]
    rw [ih]

theorem compileRunsToSLP_unfoldedPieces (cTpl : Nat) (runs : List (List Int))
    (hne : ∀ r ∈ runs, r ≠ []) :
    slpUnfoldedPieces (compileRunsToSLP cTpl runs hne) = sumNat (runs.map List.length) := by
  induction runs with
  | nil => simp [compileRunsToSLP, slpUnfoldedPieces, sumNat]
  | cons r rs ih =>
    cases r with
    | nil => exact absurd rfl (hne [] (by simp))
    | cons x xs =>
      simp only [compileRunsToSLP, slpUnfoldedPieces, List.map_cons, sumNat, compileRunToAtom]
      have hrec := ih (fun r' hr' => hne r' (by simp [hr']))
      unfold slpUnfoldedPieces at hrec
      omega

theorem compileRunsToSLP_atom_bound (cTpl S : Nat) (runs : List (List Int))
    (hne : ∀ r ∈ runs, r ≠ [])
    (hMono : ∀ r ∈ runs, StrictlyMono r)
    (hBand : ∀ r ∈ runs, InSlopeBand S r) :
    ∀ a ∈ compileRunsToSLP cTpl runs hne,
      atomSLPSize a ≤ (cTpl + 4) * (ilog2 (S + 2) + 1) := by
  induction runs with
  | nil =>
    intro a ha
    cases ha
  | cons r rs ih =>
    intro a ha
    simp only [compileRunsToSLP, List.mem_cons] at ha
    rcases ha with rfl | htail
    · cases r with
      | nil => exact absurd rfl (hne [] (by simp))
      | cons x xs =>
        have hM := hMono (x :: xs) (by simp)
        have hB := hBand (x :: xs) (by simp)
        have hLen : (x :: xs).length ≤ 2 * S + 1 :=
          theorem_monotone_run_len_le_slope_span (x :: xs) S hM hB
        have hStart : x.natAbs ≤ S := inSlopeBand_natAbs hB x (by simp)
        exact atomSLPSize_le_log_slope (compileRunToAtom cTpl (x :: xs) _) S cTpl hStart hLen (Nat.le_refl cTpl)
    · exact ih (fun r' hr' => hne r' (by simp [hr']))
               (fun r' hr' => hMono r' (by simp [hr']))
               (fun r' hr' => hBand r' (by simp [hr'])) a htail

/-- **Theorem 3 (`theorem_osc_and_expSlope_slp_bound`)**:
    For EVERY piecewise-affine homeomorphism `g` with `turns(g) ≤ K` and `∀ e ∈ g.slopes, |e| ≤ S`,
    the descriptors account for all pieces by length. No decoding claim is made:
      `P_slp(D) ≤ (cTpl + 4) * (K + 1) * (ilog2 (S + 2) + 1)`.
    Even when `S` grows exponentially (`S ≤ 2^{poly(n+u)}`), `P_slp(D)` remains `O(poly(n+u))`! -/
theorem theorem_osc_and_expSlope_slp_bound
    (g : PiecewiseAffineHomeo) (K S cTpl : Nat)
    (hOsc : g.turns ≤ K)
    (hBand : g.boundedSlope S) :
    ∃ D : MonotoneSLPDecomp,
      D.length = g.turns + 1 ∧
      slpUnfoldedPieces D = g.numPieces ∧
      pSlpSize D ≤ (cTpl + 4) * (K + 1) * (ilog2 (S + 2) + 1) := by
  have hspec := decomposeRuns_spec g.slopes g.nonempty g.noAdjEq
  rcases hspec with ⟨hflat, hlen, hruns⟩
  let hne : ∀ r ∈ decomposeRuns g.slopes, r ≠ [] := fun r hr => (hruns r hr).1
  let hMono : ∀ r ∈ decomposeRuns g.slopes, StrictlyMono r := fun r hr => (hruns r hr).2
  let hRBand : ∀ r ∈ decomposeRuns g.slopes, InSlopeBand S r := fun r hr e he => by
    apply hBand e
    rw [← hflat]
    exact mem_flatten_of_mem he hr
  let D := compileRunsToSLP cTpl (decomposeRuns g.slopes) hne
  refine ⟨D, ?_, ?_, ?_⟩
  · rw [compileRunsToSLP_length, hlen]
    rfl
  · rw [compileRunsToSLP_unfoldedPieces]
    unfold PiecewiseAffineHomeo.numPieces
    have hl := congrArg List.length hflat
    rw [flatten_length_eq_sumNat] at hl
    exact hl
  · unfold pSlpSize
    have hatom := compileRunsToSLP_atom_bound cTpl S (decomposeRuns g.slopes) hne hMono hRBand
    have hmap : ∀ x ∈ D.map atomSLPSize, x ≤ (cTpl + 4) * (ilog2 (S + 2) + 1) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact hatom a ha
    have hsum := sumNat_le_length_mul_bound (D.map atomSLPSize) ((cTpl + 4) * (ilog2 (S + 2) + 1)) hmap
    simp only [List.length_map] at hsum
    have hDlen : D.length = g.turns + 1 := by
      rw [compileRunsToSLP_length, hlen]
      rfl
    rw [hDlen] at hsum
    have hk : g.turns + 1 ≤ K + 1 := by omega
    have hmul : (g.turns + 1) * ((cTpl + 4) * (ilog2 (S + 2) + 1))
        ≤ (K + 1) * ((cTpl + 4) * (ilog2 (S + 2) + 1)) :=
      Nat.mul_le_mul_right _ hk
    have hcomm : (K + 1) * ((cTpl + 4) * (ilog2 (S + 2) + 1))
        = (cTpl + 4) * (K + 1) * (ilog2 (S + 2) + 1) := by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
    omega

/-- Polynomial `P_slp` corollary under polynomial `turns(g)` and EXPONENTIAL `S ≤ 2^{C_s * N^m}`! -/
theorem theorem_poly_osc_and_exp_slope_implies_poly_pslp
    (g : PiecewiseAffineHomeo) (N C_o k C_s m cTpl : Nat)
    (hN : 1 ≤ N)
    (hOsc : g.turns ≤ C_o * N ^ k)
    (hExpS : ∃ S : Nat, g.boundedSlope S ∧ S ≤ 2 ^ (C_s * N ^ m)) :
    ∃ D : MonotoneSLPDecomp,
      slpUnfoldedPieces D = g.numPieces ∧
      pSlpSize D ≤ (cTpl + 4) * (C_o + 1) * (C_s + 2) * N ^ (k + m) := by
  rcases hExpS with ⟨S, hBand, hS⟩
  rcases theorem_osc_and_expSlope_slp_bound g (C_o * N ^ k) S cTpl hOsc hBand with
    ⟨D, _, hunf, hpslp⟩
  refine ⟨D, hunf, ?_⟩
  have hNk : 1 ≤ N ^ k := Nat.one_le_pow k N hN
  have hNm : 1 ≤ N ^ m := Nat.one_le_pow m N hN
  have h1 : C_o * N ^ k + 1 ≤ (C_o + 1) * N ^ k := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hlog : ilog2 (S + 2) ≤ C_s * N ^ m + 1 := ilog2_add_two_le_of_le_pow2 hS
  have h2 : ilog2 (S + 2) + 1 ≤ (C_s + 2) * N ^ m := by
    rw [Nat.add_mul]
    omega
  have h3 : (cTpl + 4) * (C_o * N ^ k + 1) ≤ (cTpl + 4) * ((C_o + 1) * N ^ k) :=
    Nat.mul_le_mul_left (cTpl + 4) h1
  have h4 : (cTpl + 4) * (C_o * N ^ k + 1) * (ilog2 (S + 2) + 1)
      ≤ ((cTpl + 4) * ((C_o + 1) * N ^ k)) * ((C_s + 2) * N ^ m) :=
    Nat.mul_le_mul h3 h2
  have hpow : ((cTpl + 4) * ((C_o + 1) * N ^ k)) * ((C_s + 2) * N ^ m)
      = (cTpl + 4) * (C_o + 1) * (C_s + 2) * N ^ (k + m) := by
    rw [Nat.pow_add]
    have hmul_assoc1 : (cTpl + 4) * ((C_o + 1) * N ^ k) * ((C_s + 2) * N ^ m)
        = (cTpl + 4) * (C_o + 1) * (N ^ k * ((C_s + 2) * N ^ m)) := by
      simp [Nat.mul_assoc]
    rw [hmul_assoc1, Nat.mul_left_comm (N ^ k) (C_s + 2) (N ^ m)]
    simp [Nat.mul_assoc]
  omega


-- =============================================================================
-- PART 4: CLOSED-UTLC SEMANTIC EXECUTION MODEL & THEOREM 4 (`DetPolyRAM`)
-- =============================================================================

/-- Concrete de Bruijn Untyped Lambda Calculus AST. -/
inductive UTerm : Type where
  | var : Nat → UTerm
  | lam : UTerm → UTerm
  | app : UTerm → UTerm → UTerm
deriving Repr, DecidableEq

/-- AST size of a `UTerm`. -/
def UTerm.size : UTerm → Nat
  | .var _   => 1
  | .lam t   => 1 + t.size
  | .app f a => 1 + f.size + a.size

/-- Closedness under `depth` enclosing binders. -/
def UTerm.ClosedAt (depth : Nat) : UTerm → Prop
  | .var k   => k < depth
  | .lam t   => t.ClosedAt (depth + 1)
  | .app f a => f.ClosedAt depth ∧ a.ClosedAt depth

/-- A closed untyped lambda term. -/
structure ClosedTerm where
  term   : UTerm
  closed : term.ClosedAt 0

/-- Semantic interaction-net execution model parameterized by the pure-semantic
    geometry invariants `osc(G)` (max log-slope direction-change count) and `S_max(G)`
    (max absolute log-slope), coupled to the hierarchical monotone-ladder SLP width
    `P_slp(G)` (additional hypothesis) and certificate bit-size `CertSize(G)`. -/
structure OscSlopeNetModel where
  State    : Type
  Reach    : ClosedTerm → Nat → State → Prop
  osc      : State → Nat
  sMax     : State → Nat
  pSlp     : State → Nat
  certBits : State → Nat
  cSlp     : Nat
  cCert    : Nat
  /-- Additional encoding hypothesis, independent of the descriptor count: `P_slp(G) ≤ cSlp * (osc(G) + 1) * (log₂(S_max(G) + 2) + 1)`. -/
  pSlp_le_osc_logS : ∀ ct u G, Reach ct u G →
    pSlp G ≤ cSlp * (osc G + 1) * (ilog2 (sMax G + 2) + 1)
  /-- Certificate bit-size coupling: `CertSize(G) ≤ cCert * (P_slp(G) + 1) * (log₂(S_max(G) + 2) + 1) * (n + u + 1)`. -/
  certBits_le_poly_pSlp : ∀ ct u G, Reach ct u G →
    certBits G ≤ cCert * (pSlp G + 1) * (ilog2 (sMax G + 2) + 1) * (ct.term.size + u + 1)

/-- Deterministic RAM simulation cost on a `u`-step closed-UTLC trace with
    hierarchical SLP width `P_slp(G)` and certificate bit-size `CertSize(G)`. -/
def FullUTLC_RAMCost (M : OscSlopeNetModel) (ct : ClosedTerm) (u : Nat) (G : M.State) : Nat :=
  (u + 1) * (M.pSlp G + 1) * (M.certBits G + 1) * (ct.term.size + u + 1)

/-- Full-UTLC `DetPolyRAM`: deterministic polynomial-time RAM simulation in `n + u`. -/
def FullUTLC_DetPolyRAM (M : OscSlopeNetModel) : Prop :=
  ∃ (C d : Nat), ∀ (ct : ClosedTerm) (u : Nat) (G : M.State),
    M.Reach ct u G →
    FullUTLC_RAMCost M ct u G ≤ C * (ct.term.size + u + 1) ^ d

/-- Polynomial log-slope direction-change bound: `osc(G) = O((n + u + 1)^k)`. -/
def PolyOscBound (M : OscSlopeNetModel) : Prop :=
  ∃ (C_o k : Nat), ∀ (ct : ClosedTerm) (u : Nat) (G : M.State),
    M.Reach ct u G →
    M.osc G ≤ C_o * (ct.term.size + u + 1) ^ k

/-- Polynomial log-slope bound: `log₂(S_max(G) + 2) = O((n + u + 1)^m)`. -/
def PolyLogSlopeBound (M : OscSlopeNetModel) : Prop :=
  ∃ (C_s m : Nat), ∀ (ct : ClosedTerm) (u : Nat) (G : M.State),
    M.Reach ct u G →
    ilog2 (M.sMax G + 2) ≤ C_s * (ct.term.size + u + 1) ^ m

/-- Exponential slope bound: `S_max(G) ≤ 2^{O((n + u + 1)^m)}`. -/
def ExpSlopeBound (M : OscSlopeNetModel) : Prop :=
  ∃ (C_s m : Nat), ∀ (ct : ClosedTerm) (u : Nat) (G : M.State),
    M.Reach ct u G →
    M.sMax G ≤ 2 ^ (C_s * (ct.term.size + u + 1) ^ m)

/-- Exponential slope bound `S_max ≤ 2^{O((n+u)^m)}` implies `PolyLogSlopeBound`. -/
theorem expSlopeBound_implies_polyLogSlopeBound (M : OscSlopeNetModel)
    (hExp : ExpSlopeBound M) :
    PolyLogSlopeBound M := by
  rcases hExp with ⟨C_s, m, hS⟩
  refine ⟨C_s + 1, m, ?_⟩
  intro ct u G hR
  have h1 := ilog2_add_two_le_of_le_pow2 (hS ct u G hR)
  have hN : 1 ≤ (ct.term.size + u + 1) ^ m := Nat.one_le_pow m _ (by omega)
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- **Theorem 4 (`theorem_poly_osc_implies_full_utlc_detpolyram`)**:
    Under the model couplings, combines `osc(G) = O((n + u)^k)` + `log₂(S_max(G) + 2) = O((n + u)^m)`
    ⇒ **`Full-UTLC DetPolyRAM`** with explicit degree `2 * k + 3 * m + 3`! -/
theorem theorem_poly_osc_implies_full_utlc_detpolyram (M : OscSlopeNetModel)
    (hOsc : PolyOscBound M)
    (hLogS : PolyLogSlopeBound M) :
    FullUTLC_DetPolyRAM M := by
  rcases hOsc with ⟨C_o, k, hO⟩
  rcases hLogS with ⟨C_s, m, hS⟩
  let C_p : Nat := M.cSlp * (C_o + 1) * (C_s + 1) + 1
  let C_c : Nat := M.cCert * C_p * (C_s + 1) + 1
  refine ⟨C_p * C_c, 2 * k + 3 * m + 3, ?_⟩
  intro ct u G hR
  let N : Nat := ct.term.size + u + 1
  have hNdef : ct.term.size + u + 1 = N := rfl
  have hNpos : 1 ≤ N := by omega
  have hNk : 1 ≤ N ^ k := Nat.one_le_pow k N hNpos
  have hNm : 1 ≤ N ^ m := Nat.one_le_pow m N hNpos
  have hNkm : 1 ≤ N ^ (k + m) := Nat.one_le_pow (k + m) N hNpos
  have hNcert : 1 ≤ N ^ (k + 2 * m + 1) := Nat.one_le_pow (k + 2 * m + 1) N hNpos
  -- Step 1: Bound `osc(G) + 1 ≤ (C_o + 1) * N^k`
  have hOsc1 : M.osc G + 1 ≤ (C_o + 1) * N ^ k := by
    have h : M.osc G ≤ C_o * N ^ k := hO ct u G hR
    rw [Nat.add_mul, Nat.one_mul]
    omega
  -- Step 2: Bound `ilog2(sMax(G) + 2) + 1 ≤ (C_s + 1) * N^m`
  have hLog1 : ilog2 (M.sMax G + 2) + 1 ≤ (C_s + 1) * N ^ m := by
    have h : ilog2 (M.sMax G + 2) ≤ C_s * N ^ m := hS ct u G hR
    rw [Nat.add_mul, Nat.one_mul]
    omega
  -- Step 3: Bound `pSlp(G) + 1 ≤ C_p * N^(k + m)`
  have hPSlp1 : M.pSlp G + 1 ≤ C_p * N ^ (k + m) := by
    have hraw := M.pSlp_le_osc_logS ct u G hR
    have hprod : M.cSlp * (M.osc G + 1) * (ilog2 (M.sMax G + 2) + 1)
        ≤ M.cSlp * ((C_o + 1) * N ^ k) * ((C_s + 1) * N ^ m) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left M.cSlp hOsc1) hLog1
    have hrearr : M.cSlp * ((C_o + 1) * N ^ k) * ((C_s + 1) * N ^ m)
        = (M.cSlp * (C_o + 1) * (C_s + 1)) * N ^ (k + m) := by
      rw [Nat.pow_add]
      have h2 : M.cSlp * ((C_o + 1) * N ^ k) * ((C_s + 1) * N ^ m)
          = M.cSlp * (C_o + 1) * (N ^ k * ((C_s + 1) * N ^ m)) := by
        simp [Nat.mul_assoc]
      rw [h2, Nat.mul_left_comm (N ^ k) (C_s + 1) (N ^ m)]
      simp [Nat.mul_assoc]
    have hadd : (M.cSlp * (C_o + 1) * (C_s + 1)) * N ^ (k + m) + 1 ≤ C_p * N ^ (k + m) := by
      show (M.cSlp * (C_o + 1) * (C_s + 1)) * N ^ (k + m) + 1
        ≤ (M.cSlp * (C_o + 1) * (C_s + 1) + 1) * N ^ (k + m)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  -- Step 4: Bound `certBits(G) + 1 ≤ C_c * N^(k + 2*m + 1)`
  have hCert1 : M.certBits G + 1 ≤ C_c * N ^ (k + 2 * m + 1) := by
    have hraw : M.certBits G ≤ M.cCert * (M.pSlp G + 1) * (ilog2 (M.sMax G + 2) + 1) * N :=
      M.certBits_le_poly_pSlp ct u G hR
    have hprod1 : M.cCert * (M.pSlp G + 1) * (ilog2 (M.sMax G + 2) + 1) * N
        ≤ M.cCert * (C_p * N ^ (k + m)) * ((C_s + 1) * N ^ m) * N := by
      apply Nat.mul_le_mul_right N
      exact Nat.mul_le_mul (Nat.mul_le_mul_left M.cCert hPSlp1) hLog1
    have hrearr : M.cCert * (C_p * N ^ (k + m)) * ((C_s + 1) * N ^ m) * N
        = (M.cCert * C_p * (C_s + 1)) * N ^ (k + 2 * m + 1) := by
      have hrhs : N ^ (k + 2 * m + 1) = N ^ (k + m) * N ^ m * N := by
        have hexp : k + 2 * m + 1 = (k + m) + m + 1 := by omega
        rw [hexp, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      rw [hrhs]
      ac_rfl
    have hadd : (M.cCert * C_p * (C_s + 1)) * N ^ (k + 2 * m + 1) + 1
        ≤ C_c * N ^ (k + 2 * m + 1) := by
      show (M.cCert * C_p * (C_s + 1)) * N ^ (k + 2 * m + 1) + 1
        ≤ (M.cCert * C_p * (C_s + 1) + 1) * N ^ (k + 2 * m + 1)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  -- Step 5: Assemble `FullUTLC_RAMCost M ct u G ≤ (C_p * C_c) * N^(2*k + 3*m + 3)`
  unfold FullUTLC_RAMCost
  rw [hNdef]
  have hu : u + 1 ≤ N := by omega
  have hcost1 : (u + 1) * (M.pSlp G + 1) ≤ N * (C_p * N ^ (k + m)) :=
    Nat.mul_le_mul hu hPSlp1
  have hcost2 : (u + 1) * (M.pSlp G + 1) * (M.certBits G + 1)
      ≤ (N * (C_p * N ^ (k + m))) * (C_c * N ^ (k + 2 * m + 1)) :=
    Nat.mul_le_mul hcost1 hCert1
  have hcost3 : (u + 1) * (M.pSlp G + 1) * (M.certBits G + 1) * N
      ≤ (N * (C_p * N ^ (k + m))) * (C_c * N ^ (k + 2 * m + 1)) * N :=
    Nat.mul_le_mul_right N hcost2
  have hfinal : (N * (C_p * N ^ (k + m))) * (C_c * N ^ (k + 2 * m + 1)) * N
      = (C_p * C_c) * N ^ (2 * k + 3 * m + 3) := by
    have hrhs : N ^ (2 * k + 3 * m + 3) = N * N ^ (k + m) * N ^ (k + 2 * m + 1) * N := by
      have hexp : 2 * k + 3 * m + 3 = 1 + (k + m) + (k + 2 * m + 1) + 1 := by omega
      rw [hexp, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    rw [hrhs]
    ac_rfl
  omega

/-- Direct exponential-slope corollary of Theorem 4:
    `PolyOscBound M` + `ExpSlopeBound M` ⇒ `FullUTLC_DetPolyRAM M`. -/
theorem theorem_poly_osc_and_exp_slope_implies_full_utlc_detpolyram (M : OscSlopeNetModel)
    (hOsc : PolyOscBound M)
    (hExp : ExpSlopeBound M) :
    FullUTLC_DetPolyRAM M :=
  theorem_poly_osc_implies_full_utlc_detpolyram M hOsc
    (expSlopeBound_implies_polyLogSlopeBound M hExp)


-- =============================================================================
-- PART 5: CONSTRUCTIVE NON-VACUITY WITNESSES & TRACK 43B MASTER CAPSTONE
-- =============================================================================

/-- **Witness 1 (Why `BFLW` MUST explode `turns(g)` at constant `S = 2`)**:
    For ANY piecewise-affine homeomorphism `g` with constant slope bound `S = 2`
    and `B(g) ≥ 2^d` breakpoints, Theorem 2 forces `2^d ≤ 5 * (turns(g) + 1)`
    (and `2^d ≤ (2 * turns(g) + 2) * 5`), so `turns(g)` MUST grow exponentially! -/
theorem witness_bflw_forced_osc_explosion (g : PiecewiseAffineHomeo) (d : Nat)
    (hS : g.boundedSlope 2)
    (hExpBP : 2 ^ d ≤ g.breakpoints) :
    2 ^ d ≤ 5 * (g.turns + 1) ∧ 2 ^ d ≤ (2 * g.turns + 2) * 5 := by
  have h1 := theorem_osc_and_maxSlope_bound_pieces_sharp g 2 hS
  have h2 := theorem_osc_and_maxSlope_bound_breakpoints g g.turns 2 (Nat.le_refl g.turns) hS
  have hbp : g.breakpoints ≤ g.numPieces := Nat.sub_le g.slopes.length 1
  omega

/-- Explicit monotone ladder sequence `[0, 1, 2, ..., L]` (strictly increasing, `osc = 0`). -/
def mkIncLadderFrom (start : Int) : Nat → List Int
  | 0 => [start]
  | n + 1 => start :: mkIncLadderFrom (start + 1) n

theorem mkIncLadderFrom_length (start : Int) (n : Nat) :
    (mkIncLadderFrom start n).length = n + 1 := by
  induction n generalizing start with
  | zero => simp [mkIncLadderFrom]
  | succ k ih =>
    simp only [mkIncLadderFrom, List.length_cons, ih]

theorem mkIncLadderFrom_strictlyInc (start : Int) (n : Nat) :
    StrictlyInc (mkIncLadderFrom start n) := by
  induction n generalizing start with
  | zero => simp [mkIncLadderFrom, StrictlyInc]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [mkIncLadderFrom, StrictlyInc]
      exact ⟨by omega, trivial⟩
    | succ m =>
      have hrec := ih (start + 1)
      simp only [mkIncLadderFrom, StrictlyInc] at hrec ⊢
      exact ⟨by omega, hrec⟩

theorem mkIncLadderFrom_noAdjEq (start : Int) (n : Nat) :
    NoAdjEq (mkIncLadderFrom start n) := by
  induction n generalizing start with
  | zero => simp [mkIncLadderFrom, NoAdjEq]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [mkIncLadderFrom, NoAdjEq]
      exact ⟨by omega, trivial⟩
    | succ m =>
      have hrec := ih (start + 1)
      simp only [mkIncLadderFrom, NoAdjEq] at hrec ⊢
      exact ⟨by omega, hrec⟩

theorem mkIncLadderFrom_mem_bounds (start : Int) (n : Nat) :
    ∀ e ∈ mkIncLadderFrom start n, start ≤ e ∧ e ≤ start + (n : Int) := by
  induction n generalizing start with
  | zero =>
    intro e he
    simp only [mkIncLadderFrom, List.mem_singleton] at he
    omega
  | succ k ih =>
    intro e he
    simp only [mkIncLadderFrom, List.mem_cons] at he
    rcases he with rfl | htail
    · omega
    · have h := ih (start + 1) e htail
      omega

theorem mkIncLadderFrom_stepDirs_all_true (start : Int) (n : Nat) :
    ∀ b ∈ stepDirs (mkIncLadderFrom start n), b = true := by
  induction n generalizing start with
  | zero =>
    intro b hb
    simp [mkIncLadderFrom, stepDirs] at hb
  | succ k ih =>
    cases k with
    | zero =>
      intro b hb
      simp only [mkIncLadderFrom, stepDirs, List.mem_singleton] at hb
      subst hb
      exact decide_eq_true (by omega)
    | succ m =>
      intro b hb
      simp only [mkIncLadderFrom, stepDirs, List.mem_cons] at hb
      rcases hb with rfl | htail
      · exact decide_eq_true (by omega)
      · exact ih (start + 1) b htail

theorem dirFlips_eq_zero_of_all_true :
    ∀ bs : List Bool, (∀ b ∈ bs, b = true) → dirFlips bs = 0 := by
  intro bs
  induction bs with
  | nil => intro _; rfl
  | cons b₁ rest ih =>
    cases rest with
    | nil => intro _; rfl
    | cons b₂ rs =>
      intro hall
      have h1 : b₁ = true := hall b₁ (by simp)
      have h2 : b₂ = true := hall b₂ (by simp)
      have htail : dirFlips (b₂ :: rs) = 0 := ih (fun x hx => hall x (by simp [hx]))
      subst h1
      subst h2
      simp only [dirFlips, ↓reduceIte, Nat.zero_add]
      exact htail

/-- Constructive exponential-slope monotone homeomorphism (`SqAltF0F1` / `RC2^k` analogue):
    `B(g_k) = 2^k` (exponential!), `S = 2^k` (exponential!), `osc(g_k) = 0` (constant!),
    yet its monotone-ladder SLP size is **linear** `P_slp(D) ≤ 5 * (k + 3)`! -/
def mkExpSlopeMonoHomeo (k : Nat) : PiecewiseAffineHomeo where
  slopes := mkIncLadderFrom 0 (2 ^ k)
  nonempty := by
    intro h
    have hlen := mkIncLadderFrom_length 0 (2 ^ k)
    rw [h] at hlen
    simp at hlen
  noAdjEq := mkIncLadderFrom_noAdjEq 0 (2 ^ k)

theorem witness_exp_slope_linear_slp (k : Nat) :
    (mkExpSlopeMonoHomeo k).breakpoints = 2 ^ k ∧
    (mkExpSlopeMonoHomeo k).turns = 0 ∧
    (mkExpSlopeMonoHomeo k).boundedSlope (2 ^ k) ∧
    ∃ D : MonotoneSLPDecomp,
      slpUnfoldedPieces D = 2 ^ k + 1 ∧
      pSlpSize D ≤ 5 * (k + 2) := by
  have hlen : (mkExpSlopeMonoHomeo k).slopes.length = 2 ^ k + 1 :=
    mkIncLadderFrom_length 0 (2 ^ k)
  have hosc : (mkExpSlopeMonoHomeo k).turns = 0 := by
    unfold PiecewiseAffineHomeo.turns turnsSeq mkExpSlopeMonoHomeo
    exact dirFlips_eq_zero_of_all_true _ (mkIncLadderFrom_stepDirs_all_true 0 (2 ^ k))
  have hband : (mkExpSlopeMonoHomeo k).boundedSlope (2 ^ k) := by
    intro e he
    have hb := mkIncLadderFrom_mem_bounds 0 (2 ^ k) e he
    omega
  refine ⟨by unfold PiecewiseAffineHomeo.breakpoints; rw [hlen]; exact Nat.add_sub_cancel _ _, hosc, hband, ?_⟩
  rcases theorem_osc_and_expSlope_slp_bound (mkExpSlopeMonoHomeo k) 0 (2 ^ k) 1
    (by omega) hband with ⟨D, _, hunf, hpslp⟩
  refine ⟨D, ?_, ?_⟩
  · unfold PiecewiseAffineHomeo.numPieces at hunf
    rw [hlen] at hunf
    exact hunf
  · have hlog : ilog2 (2 ^ k + 2) ≤ k + 1 := ilog2_add_two_le_of_le_pow2 (Nat.le_refl (2 ^ k))
    have hmul : (1 + 4) * (0 + 1) * (ilog2 (2 ^ k + 2) + 1) ≤ 5 * (k + 2) := by omega
    exact Nat.le_trans hpslp hmul

/-- Concrete non-vacuous `OscSlopeNetModel` witness with `osc = n + u` and `S_max = 2^(n + u)`
    illustrating the assumptions of Theorem 4 on an abstract numerical model. -/
def concreteExpSlopePolyOscModel : OscSlopeNetModel where
  State := Nat × Nat
  Reach := fun ct u G => G = (ct.term.size, u)
  osc := fun G => G.1 + G.2
  sMax := fun G => 2 ^ (G.1 + G.2)
  pSlp := fun G => 5 * (G.1 + G.2 + 1) * (ilog2 (2 ^ (G.1 + G.2) + 2) + 1)
  certBits := fun G =>
    (5 * (G.1 + G.2 + 1) * (ilog2 (2 ^ (G.1 + G.2) + 2) + 1) + 1) *
      (ilog2 (2 ^ (G.1 + G.2) + 2) + 1) * (G.1 + G.2 + 1)
  cSlp := 5
  cCert := 1
  pSlp_le_osc_logS := by
    intro ct u G hR
    subst hR
    exact Nat.le_refl _
  certBits_le_poly_pSlp := by
    intro ct u G hR
    subst hR
    simp [Nat.one_mul]

theorem witness_concrete_model_detPolyRAM :
    PolyOscBound concreteExpSlopePolyOscModel ∧
    ExpSlopeBound concreteExpSlopePolyOscModel ∧
    FullUTLC_DetPolyRAM concreteExpSlopePolyOscModel := by
  have hOsc : PolyOscBound concreteExpSlopePolyOscModel := by
    refine ⟨1, 1, ?_⟩
    intro ct u G hR
    subst hR
    simp [concreteExpSlopePolyOscModel]
  have hExp : ExpSlopeBound concreteExpSlopePolyOscModel := by
    refine ⟨1, 1, ?_⟩
    intro ct u G hR
    subst hR
    simp only [concreteExpSlopePolyOscModel, Nat.one_mul, Nat.pow_one]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨hOsc, hExp,
    theorem_poly_osc_and_exp_slope_implies_full_utlc_detpolyram
      concreteExpSlopePolyOscModel hOsc hExp⟩

/-- **Track 43B Grand Master Capstone (`track43b_oscillation_bound_implies_polyram_master`)**:
    Packages the geometric counts and conditional model implications. -/
theorem track43b_oscillation_bound_implies_polyram_master :
    -- (1) Theorem 1: Monotone run length bounded by `2 * S + 1`
    (∀ (es : List Int) (S : Nat), StrictlyMono es → InSlopeBand S es → es.length ≤ 2 * S + 1) ∧
    -- (2) Theorem 2: Bounded `turns(g) ≤ K` + bounded `S` ⇒ `B(g) ≤ (2*K + 2) * (2*S + 1)`
    (∀ (g : PiecewiseAffineHomeo) (K S : Nat),
      g.turns ≤ K → g.boundedSlope S → g.breakpoints ≤ (2 * K + 2) * (2 * S + 1)) ∧
    -- (3) Theorem 3: Monotone-ladder SLP size `P_slp(g) ≤ (cTpl + 4) * (K + 1) * (log₂(S + 2) + 1)`
    (∀ (g : PiecewiseAffineHomeo) (K S cTpl : Nat),
      g.turns ≤ K → g.boundedSlope S →
      ∃ D : MonotoneSLPDecomp,
        D.length = g.turns + 1 ∧
        slpUnfoldedPieces D = g.numPieces ∧
        pSlpSize D ≤ (cTpl + 4) * (K + 1) * (ilog2 (S + 2) + 1)) ∧
    -- (4) Theorem 4: `osc(G) = O((n+u)^k)` + `log₂(S_max + 2) = O((n+u)^m)` ⇒ `Full-UTLC DetPolyRAM`
    (∀ (M : OscSlopeNetModel), PolyOscBound M → PolyLogSlopeBound M → FullUTLC_DetPolyRAM M) ∧
    -- (5) Non-vacuity: concrete exponential-slope poly-osc model achieves `FullUTLC_DetPolyRAM`
    FullUTLC_DetPolyRAM concreteExpSlopePolyOscModel :=
  ⟨theorem_monotone_run_len_le_slope_span,
   theorem_osc_and_maxSlope_bound_breakpoints,
   theorem_osc_and_expSlope_slp_bound,
   theorem_poly_osc_implies_full_utlc_detpolyram,
   witness_concrete_model_detPolyRAM.2.2⟩

/-! ### Scope of the descriptor bound -/

/-- Every decoder of the original fields fails on some strictly increasing
    run. The two test runs even agree on their last exponent. -/
theorem no_uniform_run_decoder (c : Nat) :
    ¬ ∃ decode : MonotoneLadderAtom → List Int,
      ∀ (xs : List Int) (hne : xs ≠ []), StrictlyInc xs →
        decode (compileRunToAtom c xs hne) = xs := by
  rintro ⟨decode, h⟩
  have a := h [0,1,3] (by decide) (by simp [StrictlyInc])
  have b := h [0,2,3] (by decide) (by simp [StrictlyInc])
  have eq : ([0,1,3] : List Int) = [0,2,3] := a.symm.trans b
  exact absurd eq (by decide)

/-- Unit steps are one possible lossless template. This concerns exponents only. -/
def unitRun (a : MonotoneLadderAtom) : List Int :=
  (List.range a.runLen).map (fun (i : Nat) =>
    if a.dir then a.startSlope + (i : Int) else a.startSlope - (i : Int))

/-- Check the template on every run before using only its descriptor. -/
theorem decode_runs (decode : MonotoneLadderAtom → List Int)
    (c : Nat) (rs : List (List Int)) (hne : ∀ r ∈ rs, r ≠ [])
    (ok : ∀ r, ∀ hr : r ∈ rs, decode (compileRunToAtom c r (hne r hr)) = r) :
    (compileRunsToSLP c rs hne).map decode = rs := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    simp only [compileRunsToSLP, List.map_cons]
    rw [ok x (by simp)]
    exact congrArg (List.cons x) (ih _ (fun r hr => ok r (List.mem_cons_of_mem _ hr)))

theorem unitRun_examples :
    unitRun (compileRunToAtom 0 [2,1,0] (by decide)) = [2,1,0] ∧
    unitRun (compileRunToAtom 0 [0,1,3] (by decide)) ≠ [0,1,3] := by decide

end S8S10.OscillationBoundImpliesPolyRAM
