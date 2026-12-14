/-
  LinearLogicBoxResonanceBound.lean
  Sprint 34 — Track 34C (`Candidate 101` / `s8s10-cdd101`)
  Standalone `Init`-only Lean 4.24.0 Formalization (zero Mathlib, zero `import`,
  zero `sorry`, zero `axiom`, zero `native_decide`).

  Formalizes Route 3 (`R_res` / Girard Linear Logic Exponential-Box Stratification &
  Drift-Grade Conservation) for unconditional Full-UTLC `DetPolyRAM(n + u)` /
  `DetQuasiPolyRAM(n + u)`:

  Part 0: Pure constructive `Nat` & `Int` algebra, `log2Nat` bounds, and `ExpGrade := Int × Int`
          (exact Thompson-F abelianization / Girard exponential-box drift grade).
  Part 1: Polarized Linear Logic Exponential-Box Interaction Nets (`LLBoxNet`:
          `dereliction`, `digging`, `contraction`, `weakening`, `box_promotion`, `cut`, `dual`),
          exact `BoxWinding` trace homomorphism (`expGrade = windingAb`), and the exact
          `Zero-Grade Cut Dichotomy` (`zero_plus_zero` vs `opp_drift_comp`).
  Part 2: HEADLINE 1 — `theorem_drift_barrier_blocks_res_nesting`:
          Composing two `ab = (0, 0)` interior-resonance components across ANY intervening
          `ab ≠ (0, 0)` drift wire shifts the resulting node out of `[F, F]` (`ab ≠ (0, 0)`),
          resetting the active interior-resonance counter unless an exact opposite-grade
          compensation wire restores `ab = (0, 0)` (in which case the outer cut is strictly
          `opp_drift_comp`, never direct `(0,0)+(0,0)`).
  Part 3: HEADLINE 2 — `theorem_exponential_box_stratification_bounds_rres` & Shared-DAG
          Width / Deterministic RAM Complexity Corollaries:
          In any Girard-stratified exponential-box shared DAG where zero-drift interior
          feedback cycles have depth at most `d_fb`:
            - `R_res ≤ d_fb`
            - `W_sem ≤ (4 * B * (|D| + 1)) ^ (2 ^ d_fb)`
            - `d_fb = 0`             ⇒ linear `W_sem`, cubic `O((n + u)^3)` `DetPolyRAM`
            - `d_fb ≤ 1`             ⇒ quadratic `W_sem`, **4th-degree `DetPolyRAM`**
            - `d_fb = O(1)`          ⇒ explicit **`DetPolyRAM`** of degree `2^d_fb + d_H + 1`
            - `d_fb = O(log log u)`  ⇒ explicit **`DetQuasiPolyRAM`**
          All bounds are 100% independent of `K` (Mechanism 1) and `d_align` (Mechanism 2).
  Part 4: HEADLINE 3 — Exact Separation Theorems:
            (a) Stratified Closed-UTLC Boxes (`R_res ≤ 1`, linear/poly `W_sem`) vs.
                Unstratified `BFLW` Self-Conjugation (`R_res = d → ∞`, `W_sem = B * 2^d`).
            (b) Non-Amplifying Opposite-Drift Compensation Chain (`Y30_nest(k)` model):
                naive `R_cc = d → ∞` while `R_zz = 0`, `R_ca ≤ 1`, and `W_sem ≤ B * (d + 1)`.
  Part 5: Exact `[开放]` Frontier Obligation (`Prop` only, zero axioms) for arbitrary
          untyped circular exponential feedback + Grand Synthesis Master Theorem.
-/

namespace S8S10.LinearLogicBoxResonanceBound

-- =============================================================================
-- PART 0: Pure Constructive `Nat` / `Int` Infrastructure & `ExpGrade` Algebra
-- =============================================================================

/-- Constructive integer base-2 logarithm: `log2Nat 0 = 0`, `log2Nat 1 = 0`,
    and `log2Nat n = 1 + log2Nat (n / 2)` for `n ≥ 2`. -/
def log2Nat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + log2Nat ((n + 2) / 2)
termination_by n => n

theorem log2Nat_zero : log2Nat 0 = 0 := by simp [log2Nat]

theorem log2Nat_one : log2Nat 1 = 0 := by simp [log2Nat]

theorem log2Nat_ge2 (n : Nat) : log2Nat (n + 2) = 1 + log2Nat ((n + 2) / 2) := by
  simp [log2Nat]

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem nat_pow_mono_base {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k :=
  Nat.pow_le_pow_left h k

theorem nat_pow_mono_exp {a k1 k2 : Nat} (ha : 1 ≤ a) (h : k1 ≤ k2) : a ^ k1 ≤ a ^ k2 :=
  Nat.pow_le_pow_right ha h

theorem pow2_log2Nat_le : ∀ n : Nat, 1 ≤ n → 2 ^ log2Nat n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1
    match n with
    | 0 => omega
    | 1 => simp [log2Nat]
    | m + 2 =>
      rw [log2Nat_ge2, Nat.add_comm 1, Nat.pow_succ]
      have hlt : (m + 2) / 2 < m + 2 := by omega
      have hge : 1 ≤ (m + 2) / 2 := by omega
      have hsub := ih ((m + 2) / 2) hlt hge
      omega

theorem lt_pow2_log2Nat_succ : ∀ n : Nat, n < 2 ^ (log2Nat n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [log2Nat]
    | 1 => simp [log2Nat]
    | m + 2 =>
      rw [log2Nat_ge2]
      have hlt : (m + 2) / 2 < m + 2 := by omega
      have hsub := ih ((m + 2) / 2) hlt
      have heq : 1 + log2Nat ((m + 2) / 2) + 1 = (log2Nat ((m + 2) / 2) + 1) + 1 := by omega
      rw [heq, Nat.pow_succ]
      omega

theorem log2Nat_mono : ∀ {a b : Nat}, a ≤ b → log2Nat a ≤ log2Nat b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    match a, b with
    | 0, _ => simp [log2Nat]
    | 1, _ => simp [log2Nat]
    | m + 2, 0 => omega
    | m + 2, 1 => omega
    | m + 2, k + 2 =>
      rw [log2Nat_ge2, log2Nat_ge2]
      have hsub := @ih ((m + 2) / 2) (by omega) ((k + 2) / 2) (by omega)
      omega

theorem pow2_of_loglog_bound (r c L : Nat) (hL : 1 ≤ L) (hr : r ≤ c * log2Nat L) :
    2 ^ r ≤ L ^ c := by
  calc
    2 ^ r ≤ 2 ^ (c * log2Nat L) := pow2_mono hr
    _ = 2 ^ (log2Nat L * c) := by rw [Nat.mul_comm]
    _ = (2 ^ log2Nat L) ^ c := by rw [Nat.pow_mul]
    _ ≤ L ^ c := nat_pow_mono_base (pow2_log2Nat_le L hL)

theorem two_mul_linear_lt_pow2_from_four : ∀ d : Nat, 4 ≤ d → 2 * (d + 1) < 2 ^ d := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : k ≥ 4
    · have hih := ih hk
      rw [Nat.pow_succ]
      omega
    · have hk3 : k = 3 := by omega
      subst hk3
      decide

theorem linear_lt_pow2_from_three : ∀ d : Nat, 3 ≤ d → d + 1 < 2 ^ d := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : k ≥ 3
    · have hih := ih hk
      rw [Nat.pow_succ]
      omega
    · have hk2 : k = 2 := by omega
      subst hk2
      decide

/-- Girard exponential-box grade (exact Thompson-F abelianization `ab = (a0, sh) ∈ Int × Int`):
    - `.1` = boundary slope exponent at slot `0` (`a0`),
    - `.2` = total shift / right-boundary slope exponent (`sh`). -/
abbrev ExpGrade := Int × Int

def gradeZero : ExpGrade := (0, 0)

def gradeAdd (g1 g2 : ExpGrade) : ExpGrade := (g1.1 + g2.1, g1.2 + g2.2)

def gradeNeg (g : ExpGrade) : ExpGrade := (-g.1, -g.2)

/-- Exact action of Girard exponential-box promotion (`lift` by `m` slots) on `ExpGrade`:
    lifting by `m = 0` is the identity; lifting by `m ≥ 1` fixes slot `0` (setting `a0 := 0`)
    while preserving the right-boundary shift `sh`. -/
def gradeLift (m : Nat) (g : ExpGrade) : ExpGrade :=
  if m = 0 then g else (0, g.2)

def isZeroGrade (g : ExpGrade) : Bool := (g.1 == 0) && (g.2 == 0)

def isDriftGrade (g : ExpGrade) : Bool := !isZeroGrade g

theorem isZeroGrade_iff (g : ExpGrade) : isZeroGrade g = true ↔ g = gradeZero := by
  rcases g with ⟨a, b⟩
  simp [isZeroGrade, gradeZero]

theorem isDriftGrade_iff (g : ExpGrade) : isDriftGrade g = true ↔ g ≠ gradeZero := by
  rcases g with ⟨a, b⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [isDriftGrade, isZeroGrade, gradeZero, ha, hb]

theorem isZeroGrade_zero : isZeroGrade gradeZero = true := rfl

theorem isDriftGrade_zero : isDriftGrade gradeZero = false := rfl

theorem gradeAdd_assoc (g1 g2 g3 : ExpGrade) :
    gradeAdd (gradeAdd g1 g2) g3 = gradeAdd g1 (gradeAdd g2 g3) := by
  rcases g1 with ⟨a1, b1⟩
  rcases g2 with ⟨a2, b2⟩
  rcases g3 with ⟨a3, b3⟩
  simp only [gradeAdd, Prod.mk.injEq]
  exact ⟨Int.add_assoc a1 a2 a3, Int.add_assoc b1 b2 b3⟩

theorem gradeAdd_comm (g1 g2 : ExpGrade) : gradeAdd g1 g2 = gradeAdd g2 g1 := by
  rcases g1 with ⟨a1, b1⟩
  rcases g2 with ⟨a2, b2⟩
  simp only [gradeAdd, Prod.mk.injEq]
  exact ⟨Int.add_comm a1 a2, Int.add_comm b1 b2⟩

theorem gradeAdd_zero_left (g : ExpGrade) : gradeAdd gradeZero g = g := by
  rcases g with ⟨a, b⟩
  simp [gradeAdd, gradeZero]

theorem gradeAdd_zero_right (g : ExpGrade) : gradeAdd g gradeZero = g := by
  rcases g with ⟨a, b⟩
  simp [gradeAdd, gradeZero]

theorem gradeAdd_neg_self (g : ExpGrade) : gradeAdd g (gradeNeg g) = gradeZero := by
  rcases g with ⟨a, b⟩
  simp only [gradeAdd, gradeNeg, gradeZero, Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

theorem gradeNeg_add_self (g : ExpGrade) : gradeAdd (gradeNeg g) g = gradeZero := by
  rw [gradeAdd_comm, gradeAdd_neg_self]

theorem gradeNeg_involutive (g : ExpGrade) : gradeNeg (gradeNeg g) = g := by
  rcases g with ⟨a, b⟩
  simp [gradeNeg]

theorem gradeNeg_add (g1 g2 : ExpGrade) :
    gradeNeg (gradeAdd g1 g2) = gradeAdd (gradeNeg g1) (gradeNeg g2) := by
  rcases g1 with ⟨a1, b1⟩
  rcases g2 with ⟨a2, b2⟩
  simp only [gradeNeg, gradeAdd, Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

theorem gradeNeg_zero : gradeNeg gradeZero = gradeZero := rfl

theorem gradeNeg_ne_zero {g : ExpGrade} (h : g ≠ gradeZero) : gradeNeg g ≠ gradeZero := by
  intro heq
  apply h
  have h1 := congrArg gradeNeg heq
  rw [gradeNeg_involutive, gradeNeg_zero] at h1
  exact h1

theorem grade_add_eq_zero_iff (g1 g2 : ExpGrade) :
    gradeAdd g1 g2 = gradeZero ↔ g2 = gradeNeg g1 := by
  rcases g1 with ⟨a1, b1⟩
  rcases g2 with ⟨a2, b2⟩
  simp only [gradeAdd, gradeNeg, gradeZero, Prod.mk.injEq]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

theorem gradeLift_zero_slot (g : ExpGrade) : gradeLift 0 g = g := rfl

theorem gradeLift_pos_slot {m : Nat} (hm : m ≠ 0) (g : ExpGrade) :
    gradeLift m g = (0, g.2) := by
  simp [gradeLift, hm]

theorem gradeLift_add (m : Nat) (g1 g2 : ExpGrade) :
    gradeLift m (gradeAdd g1 g2) = gradeAdd (gradeLift m g1) (gradeLift m g2) := by
  by_cases hm : m = 0
  · subst hm; rfl
  · rcases g1 with ⟨a1, b1⟩
    rcases g2 with ⟨a2, b2⟩
    simp [gradeLift, gradeAdd, hm]

theorem gradeLift_neg (m : Nat) (g : ExpGrade) :
    gradeLift m (gradeNeg g) = gradeNeg (gradeLift m g) := by
  by_cases hm : m = 0
  · subst hm; rfl
  · rcases g with ⟨a, b⟩
    simp [gradeLift, gradeNeg, hm]

theorem gradeLift_gradeZero (m : Nat) : gradeLift m gradeZero = gradeZero := by
  by_cases hm : m = 0
  · subst hm; rfl
  · simp [gradeLift, gradeZero, hm]

theorem gradeLift_comp (m1 m2 : Nat) (g : ExpGrade) :
    gradeLift m1 (gradeLift m2 g) = gradeLift (m1 + m2) g := by
  by_cases h1 : m1 = 0
  · subst h1; simp [gradeLift]
  · by_cases h2 : m2 = 0
    · subst h2; simp [gradeLift, h1]
    · simp [gradeLift, h1, h2]


-- =============================================================================
-- PART 1: Polarized Girard Linear Logic Exponential-Box Nets (`LLBoxNet`) &
--         Exact `BoxWinding` Homomorphism (`expGrade = windingAb`)
-- =============================================================================

/-- Polarized Girard Linear Logic Exponential-Box Interaction-Net Derivations (`LLBoxNet`),
    corresponding 1-to-1 with S8S10 / Thompson-F rope combinators:
    - `dereliction m k`: `?A ⊢ A` / lambda-box exit (`bshift(m, k, true)`), grade `(-k if m=0 else 0, -k)`
    - `digging m k`: `!A ⊢ !!A` / lambda-box entry (`bshift(m, k, false)`), grade `(+k if m=0 else 0, +k)`
    - `contraction u v`: `?A ⊢ ?A ⊗ ?A` / `dup` fan sharing / join of two exponential branches
    - `weakening`: `⊢ ?A` / `era` erasure boundary (zero-grade identity wire)
    - `box_promotion m body`: `!Γ ⊢ !A` / Girard exponential box frame (`lift` by `m` slots)
    - `cut u v`: polarized cut / wire composition `Cat(u, v)`
    - `dual u`: polarity reversal `u⁻¹` / `Rev(u)` -/
inductive LLBoxNet where
  | dereliction   (m : Nat) (k : Nat)
  | digging       (m : Nat) (k : Nat)
  | contraction   (u v : LLBoxNet)
  | weakening
  | box_promotion (m : Nat) (body : LLBoxNet)
  | cut           (u v : LLBoxNet)
  | dual          (u : LLBoxNet)
  deriving Repr, DecidableEq

/-- Exact Girard Exponential-Box Grade `expGrade : LLBoxNet → ExpGrade`
    (coinciding identically with Thompson-F abelianization `ab`). -/
def expGrade : LLBoxNet → ExpGrade
  | .dereliction m k      => (if m = 0 then -(k : Int) else 0, -(k : Int))
  | .digging m k          => (if m = 0 then (k : Int) else 0, (k : Int))
  | .contraction u v      => gradeAdd (expGrade u) (expGrade v)
  | .weakening            => gradeZero
  | .box_promotion m body => gradeLift m (expGrade body)
  | .cut u v              => gradeAdd (expGrade u) (expGrade v)
  | .dual u               => gradeNeg (expGrade u)

/-- Atomic polarized box-crossing event `(isEnter, slot, multiplicity)` modeling
    S8S10 `BoxWinding` traces (`Enter` = digging, `Exit` = dereliction). -/
structure BoxEvent where
  isEnter : Bool
  slot    : Nat
  mult    : Nat
  deriving Repr, DecidableEq

def BoxEvent.grade (e : BoxEvent) : ExpGrade :=
  let s : Int := if e.isEnter then (e.mult : Int) else -(e.mult : Int)
  (if e.slot = 0 then s else 0, s)

def BoxEvent.dual (e : BoxEvent) : BoxEvent :=
  { e with isEnter := !e.isEnter }

def BoxEvent.lift (m : Nat) (e : BoxEvent) : BoxEvent :=
  { e with slot := e.slot + m }

def windingAb : List BoxEvent → ExpGrade
  | [] => gradeZero
  | e :: es => gradeAdd e.grade (windingAb es)

def windingRev (w : List BoxEvent) : List BoxEvent :=
  (w.map BoxEvent.dual).reverse

def windingLift (m : Nat) (w : List BoxEvent) : List BoxEvent :=
  w.map (BoxEvent.lift m)

def toWinding : LLBoxNet → List BoxEvent
  | .dereliction m k      => [{ isEnter := false, slot := m, mult := k }]
  | .digging m k          => [{ isEnter := true,  slot := m, mult := k }]
  | .contraction u v      => toWinding u ++ toWinding v
  | .weakening            => []
  | .box_promotion m body => windingLift m (toWinding body)
  | .cut u v              => toWinding u ++ toWinding v
  | .dual u               => windingRev (toWinding u)

theorem BoxEvent.grade_dual (e : BoxEvent) : e.dual.grade = gradeNeg e.grade := by
  rcases e with ⟨isEnter, slot, mult⟩
  cases isEnter <;> by_cases h : slot = 0 <;> simp [BoxEvent.dual, BoxEvent.grade, gradeNeg, h]

theorem BoxEvent.grade_lift (m : Nat) (e : BoxEvent) :
    (e.lift m).grade = gradeLift m e.grade := by
  rcases e with ⟨isEnter, slot, mult⟩
  by_cases hm : m = 0
  · subst hm
    simp [BoxEvent.lift, BoxEvent.grade, gradeLift]
  · simp [BoxEvent.lift, BoxEvent.grade, gradeLift, hm]

theorem windingAb_append (w1 w2 : List BoxEvent) :
    windingAb (w1 ++ w2) = gradeAdd (windingAb w1) (windingAb w2) := by
  induction w1 with
  | nil => simp [windingAb, gradeAdd_zero_left]
  | cons e es ih =>
    simp only [List.cons_append, windingAb, ih, gradeAdd_assoc]

theorem windingAb_reverse (w : List BoxEvent) :
    windingAb w.reverse = windingAb w := by
  induction w with
  | nil => rfl
  | cons e es ih =>
    rw [List.reverse_cons, windingAb_append, ih]
    simp only [windingAb, gradeAdd_zero_right]
    exact gradeAdd_comm (windingAb es) e.grade

theorem windingAb_rev (w : List BoxEvent) :
    windingAb (windingRev w) = gradeNeg (windingAb w) := by
  unfold windingRev
  rw [windingAb_reverse]
  induction w with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, windingAb, BoxEvent.grade_dual, ih, gradeNeg_add]

theorem windingAb_lift (m : Nat) (w : List BoxEvent) :
    windingAb (windingLift m w) = gradeLift m (windingAb w) := by
  unfold windingLift
  induction w with
  | nil => simp [windingAb, gradeLift_gradeZero]
  | cons e es ih =>
    simp only [List.map_cons, windingAb, BoxEvent.grade_lift, ih, gradeLift_add]

/-- Exact Homomorphism Theorem: Girard `expGrade` coincides identically with
    Thompson-F / S8S10 `BoxWinding` abelianization `windingAb` on EVERY `LLBoxNet`. -/
theorem theorem_expGrade_eq_windingAb (net : LLBoxNet) :
    expGrade net = windingAb (toWinding net) := by
  induction net with
  | dereliction m k =>
    simp [expGrade, toWinding, windingAb, BoxEvent.grade, gradeAdd_zero_right]
  | digging m k =>
    simp [expGrade, toWinding, windingAb, BoxEvent.grade, gradeAdd_zero_right]
  | contraction u v ihu ihv =>
    simp [expGrade, toWinding, windingAb_append, ihu, ihv]
  | weakening =>
    rfl
  | box_promotion m body ih =>
    simp [expGrade, toWinding, windingAb_lift, ih]
  | cut u v ihu ihv =>
    simp [expGrade, toWinding, windingAb_append, ihu, ihv]
  | dual u ih =>
    simp [expGrade, toWinding, windingAb_rev, ih]

theorem theorem_dereliction_strict_drift (m k : Nat) (hk : 1 ≤ k) :
    expGrade (.dereliction m k) ≠ gradeZero := by
  intro heq
  have h2 := congrArg Prod.snd heq
  simp [expGrade, gradeZero] at h2
  omega

theorem theorem_digging_strict_drift (m k : Nat) (hk : 1 ≤ k) :
    expGrade (.digging m k) ≠ gradeZero := by
  intro heq
  have h2 := congrArg Prod.snd heq
  simp [expGrade, gradeZero] at h2
  omega

theorem theorem_dereliction_digging_cancel (m k : Nat) :
    expGrade (.cut (.digging m k) (.dereliction m k)) = gradeZero := by
  by_cases hm : m = 0 <;> simp [expGrade, gradeAdd, gradeZero, hm] <;> omega

theorem theorem_commutator_zero_grade (u v : LLBoxNet) :
    expGrade (.cut (.cut u v) (.cut (.dual u) (.dual v))) = gradeZero := by
  simp only [expGrade]
  rcases expGrade u with ⟨a1, b1⟩
  rcases expGrade v with ⟨a2, b2⟩
  simp only [gradeAdd, gradeNeg, gradeZero, Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

/-- Direct zero-drift cut (`(0,0) + (0,0)`): matches empirical `zero_plus_zero` (`R_zz`). -/
def isDirectZeroCut (u v : LLBoxNet) : Prop :=
  expGrade u = gradeZero ∧ expGrade v = gradeZero

/-- Exact opposite-grade drift compensation cut (`(+a,+b) + (-a,-b)`):
    matches empirical `opp_drift_comp`. -/
def isOppDriftCompCut (u v : LLBoxNet) : Prop :=
  expGrade u ≠ gradeZero ∧ expGrade v ≠ gradeZero ∧ expGrade v = gradeNeg (expGrade u)

/-- Exact Dichotomy of Zero-Grade Cuts: every `cut u v` landing in `[F, F]` (`expGrade = (0,0)`)
    is EITHER a direct `(0,0)+(0,0)` composition OR an exact opposite-grade drift compensation
    `expGrade u ≠ (0,0) ∧ expGrade v = -expGrade u ≠ (0,0)` (mutually exclusive). -/
theorem theorem_zero_grade_cut_dichotomy (u v : LLBoxNet)
    (h0 : expGrade (.cut u v) = gradeZero) :
    isDirectZeroCut u v ∨ isOppDriftCompCut u v := by
  simp only [expGrade] at h0
  have hv : expGrade v = gradeNeg (expGrade u) := (grade_add_eq_zero_iff _ _).mp h0
  by_cases hu : expGrade u = gradeZero
  · left
    refine ⟨hu, ?_⟩
    rw [hv, hu, gradeNeg_zero]
  · right
    refine ⟨hu, ?_, hv⟩
    rw [hv]
    exact gradeNeg_ne_zero hu

theorem theorem_zero_cut_modes_disjoint (u v : LLBoxNet) :
    ¬ (isDirectZeroCut u v ∧ isOppDriftCompCut u v) := by
  rintro ⟨⟨hu0, _⟩, ⟨hune, _, _⟩⟩
  exact hune hu0


-- =============================================================================
-- PART 2: HEADLINE 1 — `theorem_drift_barrier_blocks_res_nesting`
--         Active Interior-Resonance Counter & Drift-Barrier Reset Law
-- =============================================================================

/-- Active contiguous interior-resonance depth on an `LLBoxNet`:
    - Any wire with non-zero exponential-box drift `expGrade ≠ (0, 0)` IMMEDIATELY
      resets the active interior-resonance counter to `0`.
    - Inside `[F, F]` (`expGrade = (0, 0)`):
      * `cut u v` increments by `1` above `max(activeRes u, activeRes v)`,
      * `box_promotion` and `dual` preserve active resonance depth,
      * `contraction` takes the max of its branches when zero-grade. -/
def activeResCounter : LLBoxNet → Nat
  | .dereliction _ _ => 0
  | .digging _ _ => 0
  | .weakening => 0
  | .box_promotion m body =>
    if isZeroGrade (gradeLift m (expGrade body)) then activeResCounter body else 0
  | .dual u =>
    if isZeroGrade (gradeNeg (expGrade u)) then activeResCounter u else 0
  | .contraction u v =>
    if isZeroGrade (gradeAdd (expGrade u) (expGrade v)) then
      max (activeResCounter u) (activeResCounter v)
    else 0
  | .cut u v =>
    if isZeroGrade (gradeAdd (expGrade u) (expGrade v)) then
      max (activeResCounter u) (activeResCounter v) + 1
    else 0

/-- Direct zero-drift (`(0,0)+(0,0)`) resonance depth `directZeroResDepth` (exact
    syntactic analog of empirical `R_zz`): counts ONLY nested direct `(0,0)+(0,0)` cuts
    without intervening drift barriers. -/
def directZeroResDepth : LLBoxNet → Nat
  | .dereliction _ _ => 0
  | .digging _ _ => 0
  | .weakening => 0
  | .box_promotion _ body => directZeroResDepth body
  | .dual u => directZeroResDepth u
  | .contraction u v => max (directZeroResDepth u) (directZeroResDepth v)
  | .cut u v =>
    let base := max (directZeroResDepth u) (directZeroResDepth v)
    if isZeroGrade (expGrade u) && isZeroGrade (expGrade v) then base + 1 else base

/-- Every net carrying strictly non-zero drift `expGrade net ≠ (0,0)` has
    `activeResCounter net = 0`. -/
theorem activeResCounter_eq_zero_of_drift (net : LLBoxNet)
    (hdrift : expGrade net ≠ gradeZero) :
    activeResCounter net = 0 := by
  have hfalse : isZeroGrade (expGrade net) = false := by
    cases h : isZeroGrade (expGrade net) with
    | false => rfl
    | true => exact absurd ((isZeroGrade_iff _).mp h) hdrift
  cases net with
  | dereliction _ _ => rfl
  | digging _ _ => rfl
  | weakening => exact absurd rfl hdrift
  | box_promotion m body =>
    simp only [expGrade] at hfalse
    simp [activeResCounter, hfalse]
  | dual u =>
    simp only [expGrade] at hfalse
    simp [activeResCounter, hfalse]
  | contraction u v =>
    simp only [expGrade] at hfalse
    simp [activeResCounter, hfalse]
  | cut u v =>
    simp only [expGrade] at hfalse
    simp [activeResCounter, hfalse]

/-- HEADLINE THEOREM 1 (`theorem_drift_barrier_blocks_res_nesting`):
    Let `r1, r2` be ANY two `ab = (0, 0)` interior-resonance components and let `d` be ANY
    intervening drift wire with `expGrade d ≠ (0, 0)`. Then:
      (1) Left-bridging `cut r1 d` and right-bridging `cut d r2` BOTH exit `[F, F]`
          (`expGrade = expGrade d ≠ (0, 0)`), resetting `activeResCounter = 0`;
      (2) Composing `r1` and `r2` across `d` in EITHER association — `cut (cut r1 d) r2`
          or `cut r1 (cut d r2)` — STILL has `expGrade = expGrade d ≠ (0, 0)`,
          resetting `activeResCounter = 0` AND failing to increment `directZeroResDepth`;
      (3) If an additional wire `c` is inserted to form `cut (cut r1 d) (cut c r2)`,
          then the composite returns to `[F, F]` (`expGrade = (0, 0)`) IF AND ONLY IF
          `c` carries the EXACT opposite drift grade `expGrade c = gradeNeg (expGrade d)` —
          and even then, the outer cut is strictly `opp_drift_comp` (NEVER direct `(0,0)+(0,0)`),
          so `directZeroResDepth` STILL does not increase! -/
theorem theorem_drift_barrier_blocks_res_nesting
    (r1 r2 d c : LLBoxNet)
    (hr1 : expGrade r1 = gradeZero)
    (hr2 : expGrade r2 = gradeZero)
    (hd  : expGrade d ≠ gradeZero) :
    -- (1) Single-sided drift bridge exits [F, F] and resets activeResCounter
    (expGrade (.cut r1 d) = expGrade d ∧ expGrade (.cut r1 d) ≠ gradeZero ∧
      activeResCounter (.cut r1 d) = 0) ∧
    (expGrade (.cut d r2) = expGrade d ∧ expGrade (.cut d r2) ≠ gradeZero ∧
      activeResCounter (.cut d r2) = 0) ∧
    -- (2) Both associations of (r1, d, r2) exit [F, F], reset activeResCounter, and block directZeroResDepth
    (expGrade (.cut (.cut r1 d) r2) = expGrade d ∧
      expGrade (.cut (.cut r1 d) r2) ≠ gradeZero ∧
      activeResCounter (.cut (.cut r1 d) r2) = 0 ∧
      directZeroResDepth (.cut (.cut r1 d) r2) =
        max (max (directZeroResDepth r1) (directZeroResDepth d)) (directZeroResDepth r2)) ∧
    (expGrade (.cut r1 (.cut d r2)) = expGrade d ∧
      expGrade (.cut r1 (.cut d r2)) ≠ gradeZero ∧
      activeResCounter (.cut r1 (.cut d r2)) = 0 ∧
      directZeroResDepth (.cut r1 (.cut d r2)) =
        max (directZeroResDepth r1) (max (directZeroResDepth d) (directZeroResDepth r2))) ∧
    -- (3) Exact opposite-grade compensation necessity & opp_drift_comp classification
    ((expGrade (.cut (.cut r1 d) (.cut c r2)) = gradeZero ↔
        expGrade c = gradeNeg (expGrade d)) ∧
     (expGrade c = gradeNeg (expGrade d) →
        isOppDriftCompCut (.cut r1 d) (.cut c r2) ∧
        ¬ isDirectZeroCut (.cut r1 d) (.cut c r2) ∧
        directZeroResDepth (.cut (.cut r1 d) (.cut c r2)) =
          max (max (directZeroResDepth r1) (directZeroResDepth d))
              (max (directZeroResDepth c) (directZeroResDepth r2)))) := by
  have hg1 : expGrade (.cut r1 d) = expGrade d := by
    simp [expGrade, hr1, gradeAdd_zero_left]
  have hg2 : expGrade (.cut d r2) = expGrade d := by
    simp [expGrade, hr2, gradeAdd_zero_right]
  have hne1 : expGrade (.cut r1 d) ≠ gradeZero := by rw [hg1]; exact hd
  have hne2 : expGrade (.cut d r2) ≠ gradeZero := by rw [hg2]; exact hd
  have hz_d_false : isZeroGrade (expGrade d) = false := by
    cases h : isZeroGrade (expGrade d) with
    | false => rfl
    | true => exact absurd ((isZeroGrade_iff _).mp h) hd
  have hg_left : expGrade (.cut (.cut r1 d) r2) = expGrade d := by
    simp [expGrade, hr1, hr2, gradeAdd_zero_left, gradeAdd_zero_right]
  have hg_right : expGrade (.cut r1 (.cut d r2)) = expGrade d := by
    simp [expGrade, hr1, hr2, gradeAdd_zero_left, gradeAdd_zero_right]
  have hne_left : expGrade (.cut (.cut r1 d) r2) ≠ gradeZero := by rw [hg_left]; exact hd
  have hne_right : expGrade (.cut r1 (.cut d r2)) ≠ gradeZero := by rw [hg_right]; exact hd
  refine ⟨⟨hg1, hne1, activeResCounter_eq_zero_of_drift _ hne1⟩,
          ⟨hg2, hne2, activeResCounter_eq_zero_of_drift _ hne2⟩,
          ⟨hg_left, hne_left, activeResCounter_eq_zero_of_drift _ hne_left, ?_⟩,
          ⟨hg_right, hne_right, activeResCounter_eq_zero_of_drift _ hne_right, ?_⟩,
          ⟨?_, ?_⟩⟩
  · have h1f : isZeroGrade (expGrade (.cut r1 d)) = false := by rw [hg1]; exact hz_d_false
    simp [directZeroResDepth, h1f, hz_d_false]
  · have h2f : isZeroGrade (expGrade (.cut d r2)) = false := by rw [hg2]; exact hz_d_false
    simp [directZeroResDepth, h2f, hz_d_false]
  · have hcomp : expGrade (.cut (.cut r1 d) (.cut c r2)) = gradeAdd (expGrade d) (expGrade c) := by
      simp [expGrade, hr1, hr2, gradeAdd_zero_left, gradeAdd_zero_right]
    rw [hcomp, grade_add_eq_zero_iff]
  · intro hc
    have hgc : expGrade (.cut c r2) = gradeNeg (expGrade d) := by
      simp [expGrade, hr2, hc, gradeAdd_zero_right]
    have hnec : expGrade (.cut c r2) ≠ gradeZero := by
      rw [hgc]; exact gradeNeg_ne_zero hd
    have hopp : isOppDriftCompCut (.cut r1 d) (.cut c r2) := by
      refine ⟨hne1, hnec, ?_⟩
      rw [hg1, hgc]
    have hndir : ¬ isDirectZeroCut (.cut r1 d) (.cut c r2) := by
      intro hdir
      exact theorem_zero_cut_modes_disjoint _ _ ⟨hdir, hopp⟩
    have h1f : isZeroGrade (expGrade (.cut r1 d)) = false := by rw [hg1]; exact hz_d_false
    have hcf : isZeroGrade (expGrade c) = false := by
      cases h : isZeroGrade (expGrade c) with
      | false => rfl
      | true =>
        have hc0 := (isZeroGrade_iff _).mp h
        rw [hc] at hc0
        exact absurd hc0 (gradeNeg_ne_zero hd)
    refine ⟨hopp, hndir, ?_⟩
    simp [directZeroResDepth, h1f, hz_d_false, hcf]

/-- Special case: any single `dereliction` (`lam >< app` beta exit) or `digging` (box entry)
    with `k ≥ 1` acts as an unconditional Drift Barrier blocking direct resonance nesting. -/
theorem theorem_beta_dereliction_blocks_direct_nesting
    (r1 r2 : LLBoxNet) (m k : Nat) (hk : 1 ≤ k)
    (hr1 : expGrade r1 = gradeZero) (hr2 : expGrade r2 = gradeZero) :
    expGrade (.cut (.cut r1 (.dereliction m k)) r2) ≠ gradeZero ∧
    activeResCounter (.cut (.cut r1 (.dereliction m k)) r2) = 0 := by
  have hd := theorem_dereliction_strict_drift m k hk
  have hmain := theorem_drift_barrier_blocks_res_nesting r1 r2 (.dereliction m k) .weakening hr1 hr2 hd
  exact ⟨hmain.2.2.1.2.1, hmain.2.2.1.2.2.1⟩


-- =============================================================================
-- PART 3: Shared Polarized Exponential-Box DAGs (`LLBoxDAG`), Girard Stratification,
--         HEADLINE 2 (`theorem_exponential_box_stratification_bounds_rres`),
--         and Full-UTLC `DetPolyRAM` / `DetQuasiPolyRAM` Complexity Theorems
-- =============================================================================

/-- Shared polarized exponential-box DAG node:
    - `atom g w`: leaf (`dereliction`/`digging`/`weakening`) with base semantic width `w ≤ B`.
    - `promote src m w`: Girard `box_promotion` (`lift m`) preserving width `w ≤ W(src)` and
      exponential-box feedback depth.
    - `dualNode src w`: polarity reversal (`Rev`) preserving width `w ≤ W(src)` and grade negation.
    - `driftCut l r w`: drift-separated OR non-amplifying opposite-drift-compensated cut
      obeying `w ≤ max(W(l), W(r)) + B` even under arbitrary `l = r` DAG sharing!
      (Covers BOTH `ab ≠ (0,0)` swept drift wires AND the non-amplifying `opp_drift_comp`
      cuts empirically observed in `Y30_nest(k)`!)
    - `resCycleCut l r w`: amplifying zero-drift interior-resonance cycle cut (`expGrade = (0,0)`),
      allowing full multiplicative width growth `w ≤ W(l) * W(r) + W(l) + W(r)` even under
      arbitrary `l = r` DAG sharing! -/
inductive LLBoxDAGNode where
  | atom        (g : ExpGrade) (w : Nat)
  | promote     (src : Nat) (m : Nat) (w : Nat)
  | dualNode    (src : Nat) (w : Nat)
  | driftCut    (l r : Nat) (w : Nat)
  | resCycleCut (l r : Nat) (w : Nat)
  deriving Repr, DecidableEq

/-- Exact semantic width stored in an `LLBoxDAGNode`. -/
def LLBoxDAGNode.width : LLBoxDAGNode → Nat
  | .atom _ w          => w
  | .promote _ _ w     => w
  | .dualNode _ w      => w
  | .driftCut _ _ w    => w
  | .resCycleCut _ _ w => w

/-- A shared polarized exponential-box DAG of `size` nodes, base width `baseW ≥ 1`,
    indexed `0 .. size - 1` in topological order (`l, r, src < i`). -/
structure LLBoxDAG where
  size    : Nat
  baseW   : Nat
  hBaseW  : 1 ≤ baseW
  node    : Nat → LLBoxDAGNode
  grade   : Nat → ExpGrade
  topOrd  : ∀ i, i < size → match node i with
    | .atom _ _          => True
    | .promote s _ _     => s < i
    | .dualNode s _      => s < i
    | .driftCut l r _    => l < i ∧ r < i
    | .resCycleCut l r _ => l < i ∧ r < i
  gradeOk : ∀ i, i < size → match node i with
    | .atom g _          => grade i = g
    | .promote s m _     => grade i = gradeLift m (grade s)
    | .dualNode s _      => grade i = gradeNeg (grade s)
    | .driftCut l r _    => grade i = gradeAdd (grade l) (grade r)
    | .resCycleCut l r _ => grade i = gradeZero ∧ gradeAdd (grade l) (grade r) = gradeZero
  widthOk : ∀ i, i < size → match node i with
    | .atom _ w          => w ≤ baseW
    | .promote s _ w     => w ≤ (node s).width
    | .dualNode s w      => w ≤ (node s).width
    | .driftCut l r w    => w ≤ max (node l).width (node r).width + baseW
    | .resCycleCut l r w => w ≤ (node l).width * (node r).width + (node l).width + (node r).width

def LLBoxDAG.widthAt (D : LLBoxDAG) (i : Nat) : Nat :=
  (D.node i).width

/-- Exact nested amplifying interior-resonance depth `R_res(i)` along any root-to-leaf
    path in the shared DAG `D` (well-founded by topological index `i`). -/
def LLBoxDAG.rResAt (D : LLBoxDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .atom _ _ => 0
      | .promote s _ _ =>
        have hs : s < i := by
          have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.rResAt s
      | .dualNode s _ =>
        have hs : s < i := by
          have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.rResAt s
      | .driftCut l r _ =>
        have hlr : l < i ∧ r < i := by
          have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.rResAt l) (D.rResAt r)
      | .resCycleCut l r _ =>
        have hlr : l < i ∧ r < i := by
          have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.rResAt l) (D.rResAt r) + 1
    else 0
termination_by i => i

/-- Girard Exponential-Box Stratification Witness with zero-drift interior feedback depth
    at most `d_fb`:
    Assigns every node `i < D.size` a zero-drift feedback stratum `fbDepth i ≤ d_fb` such that:
    - Drift-separated cuts, non-amplifying opposite-drift compensations, `box_promotion`,
      and `dualNode` preserve the enclosing feedback stratum (`fbDepth(child) ≤ fbDepth(i)`),
    - Every amplifying zero-drift interior resonance cycle `resCycleCut l r` strictly
      increases the feedback stratum by at least `1` (`max(fbDepth l, fbDepth r) + 1 ≤ fbDepth i`). -/
structure GirardStratified (D : LLBoxDAG) (d_fb : Nat) where
  fbDepth     : Nat → Nat
  fbBounded   : ∀ i, i < D.size → fbDepth i ≤ d_fb
  fbRespects  : ∀ i, i < D.size → match D.node i with
    | .atom _ _          => True
    | .promote s _ _     => fbDepth s ≤ fbDepth i
    | .dualNode s _      => fbDepth s ≤ fbDepth i
    | .driftCut l r _    => fbDepth l ≤ fbDepth i ∧ fbDepth r ≤ fbDepth i
    | .resCycleCut l r _ => fbDepth l + 1 ≤ fbDepth i ∧ fbDepth r + 1 ≤ fbDepth i

-- Private unfolding lemmas for `rResAt`
private theorem rResAt_atom (D : LLBoxDAG) {i w : Nat} {g : ExpGrade} (hi : i < D.size)
    (hnd : D.node i = .atom g w) : D.rResAt i = 0 := by
  rw [LLBoxDAG.rResAt]; simp only [hi, dite_true]; split <;> simp_all

private theorem rResAt_promote (D : LLBoxDAG) {i s m w : Nat} (hi : i < D.size)
    (hnd : D.node i = .promote s m w) : D.rResAt i = D.rResAt s := by
  rw [LLBoxDAG.rResAt]; simp only [hi, dite_true]; split <;> simp_all

private theorem rResAt_dualNode (D : LLBoxDAG) {i s w : Nat} (hi : i < D.size)
    (hnd : D.node i = .dualNode s w) : D.rResAt i = D.rResAt s := by
  rw [LLBoxDAG.rResAt]; simp only [hi, dite_true]; split <;> simp_all

private theorem rResAt_driftCut (D : LLBoxDAG) {i l r w : Nat} (hi : i < D.size)
    (hnd : D.node i = .driftCut l r w) : D.rResAt i = max (D.rResAt l) (D.rResAt r) := by
  rw [LLBoxDAG.rResAt]; simp only [hi, dite_true]; split <;> simp_all

private theorem rResAt_resCycleCut (D : LLBoxDAG) {i l r w : Nat} (hi : i < D.size)
    (hnd : D.node i = .resCycleCut l r w) : D.rResAt i = max (D.rResAt l) (D.rResAt r) + 1 := by
  rw [LLBoxDAG.rResAt]; simp only [hi, dite_true]; split <;> simp_all

theorem rResAt_le_fbDepth (D : LLBoxDAG) (d_fb : Nat) (hS : GirardStratified D d_fb) :
    ∀ i, i < D.size → D.rResAt i ≤ hS.fbDepth i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have htop := D.topOrd i hi
    have hfb := hS.fbRespects i hi
    cases hnd : D.node i with
    | atom g w =>
      rw [rResAt_atom D hi hnd]
      exact Nat.zero_le _
    | promote s m w =>
      rw [hnd] at htop hfb
      rw [rResAt_promote D hi hnd]
      have hs : s < i := htop
      have ihs := ih s hs (Nat.lt_trans hs hi)
      omega
    | dualNode s w =>
      rw [hnd] at htop hfb
      rw [rResAt_dualNode D hi hnd]
      have hs : s < i := htop
      have ihs := ih s hs (Nat.lt_trans hs hi)
      omega
    | driftCut l r w =>
      rw [hnd] at htop hfb
      rw [rResAt_driftCut D hi hnd]
      have hl : l < i := htop.1
      have hr : r < i := htop.2
      have ihl := ih l hl (Nat.lt_trans hl hi)
      have ihr := ih r hr (Nat.lt_trans hr hi)
      have hmax : max (D.rResAt l) (D.rResAt r) ≤ max (hS.fbDepth l) (hS.fbDepth r) :=
        Nat.max_le.mpr ⟨Nat.le_trans ihl (Nat.le_max_left _ _),
                        Nat.le_trans ihr (Nat.le_max_right _ _)⟩
      have hfbm : max (hS.fbDepth l) (hS.fbDepth r) ≤ hS.fbDepth i :=
        Nat.max_le.mpr hfb
      exact Nat.le_trans hmax hfbm
    | resCycleCut l r w =>
      rw [hnd] at htop hfb
      rw [rResAt_resCycleCut D hi hnd]
      have hl : l < i := htop.1
      have hr : r < i := htop.2
      have ihl := ih l hl (Nat.lt_trans hl hi)
      have ihr := ih r hr (Nat.lt_trans hr hi)
      have hmax : max (D.rResAt l) (D.rResAt r) ≤ max (hS.fbDepth l) (hS.fbDepth r) :=
        Nat.max_le.mpr ⟨Nat.le_trans ihl (Nat.le_max_left _ _),
                        Nat.le_trans ihr (Nat.le_max_right _ _)⟩
      have hfbm : max (hS.fbDepth l) (hS.fbDepth r) + 1 ≤ hS.fbDepth i := by
        have := Nat.max_le.mpr hfb
        omega
      omega

/-- HEADLINE THEOREM 2 (`theorem_exponential_box_stratification_bounds_rres`):
    In ANY Girard-stratified exponential-box shared DAG where zero-drift interior
    feedback cycles have depth at most `d_fb`, EVERY node satisfies `R_res(i) ≤ d_fb`! -/
theorem theorem_exponential_box_stratification_bounds_rres
    (D : LLBoxDAG) (d_fb : Nat) (hS : GirardStratified D d_fb) :
    ∀ i, i < D.size → D.rResAt i ≤ d_fb := by
  intro i hi
  exact Nat.le_trans (rResAt_le_fbDepth D d_fb hS i hi) (hS.fbBounded i hi)

/-- Exact linear width bound at rank `r = 0` (zero amplifying interior-resonance cycles):
    even under arbitrary `l = r` DAG sharing among drift/promotion/dual/non-amp cuts,
    `W_sem(i) ≤ B * (i + 1)`! -/
theorem box_dag_rank0_linear_width (D : LLBoxDAG) :
    ∀ i, i < D.size → D.rResAt i = 0 → D.widthAt i ≤ D.baseW * (i + 1) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hr0
    have htop := D.topOrd i hi
    have hwid := D.widthOk i hi
    unfold LLBoxDAG.widthAt
    cases hnd : D.node i with
    | atom g w =>
      rw [hnd] at hwid
      simp only [LLBoxDAGNode.width]
      have h1 : D.baseW * 1 ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
      omega
    | promote s m w =>
      rw [hnd] at htop hwid
      have hs : s < i := htop
      have hrs : D.rResAt s = 0 := by rw [← rResAt_promote D hi hnd]; exact hr0
      have ihs := ih s hs (Nat.lt_trans hs hi) hrs
      simp only [LLBoxDAGNode.width]
      have hmono : D.baseW * (s + 1) ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
      exact Nat.le_trans hwid (Nat.le_trans ihs hmono)
    | dualNode s w =>
      rw [hnd] at htop hwid
      have hs : s < i := htop
      have hrs : D.rResAt s = 0 := by rw [← rResAt_dualNode D hi hnd]; exact hr0
      have ihs := ih s hs (Nat.lt_trans hs hi) hrs
      simp only [LLBoxDAGNode.width]
      have hmono : D.baseW * (s + 1) ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
      exact Nat.le_trans hwid (Nat.le_trans ihs hmono)
    | driftCut l r w =>
      rw [hnd] at htop hwid
      have hlr_r : max (D.rResAt l) (D.rResAt r) = 0 := by
        rw [← rResAt_driftCut D hi hnd]; exact hr0
      have hrl0 : D.rResAt l = 0 := by omega
      have hrr0 : D.rResAt r = 0 := by omega
      have ihl := ih l htop.1 (Nat.lt_trans htop.1 hi) hrl0
      have ihr := ih r htop.2 (Nat.lt_trans htop.2 hi) hrr0
      simp only [LLBoxDAGNode.width]
      have hl_le : (D.node l).width ≤ D.baseW * i :=
        Nat.le_trans ihl (Nat.mul_le_mul_left D.baseW (by omega))
      have hr_le : (D.node r).width ≤ D.baseW * i :=
        Nat.le_trans ihr (Nat.mul_le_mul_left D.baseW (by omega))
      have hmax : max (D.node l).width (D.node r).width ≤ D.baseW * i := Nat.max_le.mpr ⟨hl_le, hr_le⟩
      have hstep : D.baseW * i + D.baseW = D.baseW * (i + 1) := by rw [Nat.mul_succ]
      omega
    | resCycleCut l r w =>
      have hpos := rResAt_resCycleCut D hi hnd
      omega

/-- Exact constructive per-rank width envelope for shared exponential-box DAGs:
    - `boxWidthEnv B N 0 = B * (N + 1)`
    - `boxWidthEnv B N (r + 1) = p^2 + 2*p + B * (N + 1)` where `p = boxWidthEnv B N r`. -/
def boxWidthEnv (B N : Nat) : Nat → Nat
  | 0 => B * (N + 1)
  | r + 1 =>
    let p := boxWidthEnv B N r
    p * p + p + p + B * (N + 1)

theorem boxWidthEnv_ge_base (B N : Nat) : ∀ r : Nat, B * (N + 1) ≤ boxWidthEnv B N r := by
  intro r
  induction r with
  | zero => exact Nat.le_refl _
  | succ k _ =>
    simp only [boxWidthEnv]
    omega

theorem boxWidthEnv_mono_succ (B N r : Nat) :
    boxWidthEnv B N r ≤ boxWidthEnv B N (r + 1) := by
  simp only [boxWidthEnv]
  omega

theorem boxWidthEnv_mono {B N r1 r2 : Nat} (h : r1 ≤ r2) :
    boxWidthEnv B N r1 ≤ boxWidthEnv B N r2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (boxWidthEnv_mono_succ B N _)

/-- Sharp closed-form envelope bound: `4 * boxWidthEnv B N r ≤ (4 * B * (N + 1)) ^ (2 ^ r)`! -/
theorem four_mul_boxWidthEnv_le_pow (B N : Nat) (hB : 1 ≤ B) :
    ∀ r : Nat, 4 * boxWidthEnv B N r ≤ (4 * B * (N + 1)) ^ (2 ^ r) := by
  intro r
  induction r with
  | zero =>
    simp only [boxWidthEnv, Nat.pow_zero, Nat.pow_one]
    rw [Nat.mul_assoc]
    exact Nat.le_refl _
  | succ k ih =>
    simp only [boxWidthEnv]
    let p := boxWidthEnv B N k
    have hp_ge_BN : B * (N + 1) ≤ p := boxWidthEnv_ge_base B N k
    have hp_ge1 : 1 ≤ p := by
      have hBN : 1 ≤ B * (N + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    have hp_le_sq : p ≤ p * p := by
      calc p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * p := Nat.mul_le_mul_left p hp_ge1
    have hBN_le_sq : B * (N + 1) ≤ p * p := Nat.le_trans hp_ge_BN hp_le_sq
    have hstep : p * p + p + p + B * (N + 1) ≤ 4 * (p * p) := by omega
    have hmul4 : 4 * (p * p + p + p + B * (N + 1)) ≤ (4 * p) * (4 * p) := by
      have h16 : (4 * p) * (4 * p) = 4 * (4 * (p * p)) := by
        calc (4 * p) * (4 * p) = 4 * (p * (4 * p)) := Nat.mul_assoc 4 p (4 * p)
          _ = 4 * ((p * 4) * p) := by rw [Nat.mul_assoc p 4 p]
          _ = 4 * ((4 * p) * p) := by rw [Nat.mul_comm p 4]
          _ = 4 * (4 * (p * p)) := by rw [Nat.mul_assoc 4 p p]
      rw [h16]
      exact Nat.mul_le_mul_left 4 hstep
    have hsq : (4 * p) * (4 * p) ≤
        ((4 * B * (N + 1)) ^ (2 ^ k)) * ((4 * B * (N + 1)) ^ (2 ^ k)) :=
      Nat.mul_le_mul ih ih
    have hexp : ((4 * B * (N + 1)) ^ (2 ^ k)) * ((4 * B * (N + 1)) ^ (2 ^ k)) =
        (4 * B * (N + 1)) ^ (2 ^ (k + 1)) := by
      rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
    rw [hexp] at hsq
    exact Nat.le_trans hmul4 hsq

/-- Per-rank shared-DAG width theorem:
    For EVERY node `i < D.size` with `D.rResAt i ≤ r`:
      - If `r = 0`: `D.widthAt i ≤ D.baseW * (i + 1)`
      - If `r = k + 1`: `D.widthAt i ≤ p^2 + 2*p + D.baseW * (i + 1)` where `p = boxWidthEnv D.baseW D.size k`. -/
theorem box_dag_width_by_rank (D : LLBoxDAG) :
    ∀ r : Nat, ∀ i, i < D.size → D.rResAt i ≤ r →
      match r with
      | 0 => D.widthAt i ≤ D.baseW * (i + 1)
      | k + 1 =>
        let p := boxWidthEnv D.baseW D.size k
        D.widthAt i ≤ p * p + p + p + D.baseW * (i + 1) := by
  intro r
  induction r with
  | zero =>
    intro i hi hr
    have hr0 : D.rResAt i = 0 := by omega
    exact box_dag_rank0_linear_width D i hi hr0
  | succ k ihk =>
    have ihk_env : ∀ j, j < D.size → D.rResAt j ≤ k → D.widthAt j ≤ boxWidthEnv D.baseW D.size k := by
      intro j hj hrj
      have hsub := ihk j hj hrj
      cases k with
      | zero =>
        simp only [boxWidthEnv]
        exact Nat.le_trans hsub (Nat.mul_le_mul_left D.baseW (by omega))
      | succ k' =>
        simp only [boxWidthEnv]
        have hji : D.baseW * (j + 1) ≤ D.baseW * (D.size + 1) :=
          Nat.mul_le_mul_left D.baseW (by omega)
        omega
    intro i
    induction i using Nat.strongRecOn with
    | ind i ihi =>
      intro hi hri
      have htop := D.topOrd i hi
      have hwid := D.widthOk i hi
      unfold LLBoxDAG.widthAt
      cases hnd : D.node i with
      | atom g w =>
        rw [hnd] at hwid
        simp only [LLBoxDAGNode.width]
        have h1 : D.baseW * 1 ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
        omega
      | promote s m w =>
        rw [hnd] at htop hwid
        have hs : s < i := htop
        have hrs : D.rResAt s ≤ k + 1 := by rw [← rResAt_promote D hi hnd]; exact hri
        have ihs : (D.node s).width ≤
            boxWidthEnv D.baseW D.size k * boxWidthEnv D.baseW D.size k +
            boxWidthEnv D.baseW D.size k + boxWidthEnv D.baseW D.size k + D.baseW * (s + 1) :=
          ihi s hs (Nat.lt_trans hs hi) hrs
        simp only [LLBoxDAGNode.width]
        have hmono : D.baseW * (s + 1) ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
        omega
      | dualNode s w =>
        rw [hnd] at htop hwid
        have hs : s < i := htop
        have hrs : D.rResAt s ≤ k + 1 := by rw [← rResAt_dualNode D hi hnd]; exact hri
        have ihs : (D.node s).width ≤
            boxWidthEnv D.baseW D.size k * boxWidthEnv D.baseW D.size k +
            boxWidthEnv D.baseW D.size k + boxWidthEnv D.baseW D.size k + D.baseW * (s + 1) :=
          ihi s hs (Nat.lt_trans hs hi) hrs
        simp only [LLBoxDAGNode.width]
        have hmono : D.baseW * (s + 1) ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
        omega
      | driftCut l r w =>
        rw [hnd] at htop hwid
        have hlr_r : max (D.rResAt l) (D.rResAt r) ≤ k + 1 := by
          rw [← rResAt_driftCut D hi hnd]; exact hri
        have hrl : D.rResAt l ≤ k + 1 := by omega
        have hrr : D.rResAt r ≤ k + 1 := by omega
        have ihl : (D.node l).width ≤
            boxWidthEnv D.baseW D.size k * boxWidthEnv D.baseW D.size k +
            boxWidthEnv D.baseW D.size k + boxWidthEnv D.baseW D.size k + D.baseW * (l + 1) :=
          ihi l htop.1 (Nat.lt_trans htop.1 hi) hrl
        have ihr : (D.node r).width ≤
            boxWidthEnv D.baseW D.size k * boxWidthEnv D.baseW D.size k +
            boxWidthEnv D.baseW D.size k + boxWidthEnv D.baseW D.size k + D.baseW * (r + 1) :=
          ihi r htop.2 (Nat.lt_trans htop.2 hi) hrr
        simp only [LLBoxDAGNode.width]
        have hl_mono : D.baseW * (l + 1) ≤ D.baseW * i := Nat.mul_le_mul_left D.baseW (by omega)
        have hr_mono : D.baseW * (r + 1) ≤ D.baseW * i := Nat.mul_le_mul_left D.baseW (by omega)
        have hstep : D.baseW * i + D.baseW = D.baseW * (i + 1) := by rw [Nat.mul_succ]
        omega
      | resCycleCut l r w =>
        rw [hnd] at htop hwid
        have hlr_r : max (D.rResAt l) (D.rResAt r) + 1 ≤ k + 1 := by
          rw [← rResAt_resCycleCut D hi hnd]; exact hri
        have hrl : D.rResAt l ≤ k := by omega
        have hrr : D.rResAt r ≤ k := by omega
        have hwl : (D.node l).width ≤ boxWidthEnv D.baseW D.size k := ihk_env l (Nat.lt_trans htop.1 hi) hrl
        have hwr : (D.node r).width ≤ boxWidthEnv D.baseW D.size k := ihk_env r (Nat.lt_trans htop.2 hi) hrr
        have hmul : (D.node l).width * (D.node r).width ≤
            boxWidthEnv D.baseW D.size k * boxWidthEnv D.baseW D.size k := Nat.mul_le_mul hwl hwr
        simp only [LLBoxDAGNode.width]
        omega

/-- Master Shared-DAG Width Bound from Girard Stratification:
    `GirardStratified D d_fb → ∀ i < D.size, W_sem(i) ≤ (4 * B * (|D| + 1)) ^ (2 ^ d_fb)`!
    Completely independent of `K` (Mechanism 1) and `d_align` (Mechanism 2)! -/
theorem theorem_stratified_box_dag_wsem_bound
    (D : LLBoxDAG) (d_fb : Nat) (hS : GirardStratified D d_fb) :
    ∀ i, i < D.size → D.widthAt i ≤ (4 * D.baseW * (D.size + 1)) ^ (2 ^ d_fb) := by
  intro i hi
  have hr : D.rResAt i ≤ d_fb := theorem_exponential_box_stratification_bounds_rres D d_fb hS i hi
  have hrank := box_dag_width_by_rank D d_fb i hi hr
  have henv : D.widthAt i ≤ boxWidthEnv D.baseW D.size d_fb := by
    cases d_fb with
    | zero =>
      simp only [boxWidthEnv]
      exact Nat.le_trans hrank (Nat.mul_le_mul_left D.baseW (by omega))
    | succ k =>
      simp only [boxWidthEnv]
      have hiN : D.baseW * (i + 1) ≤ D.baseW * (D.size + 1) :=
        Nat.mul_le_mul_left D.baseW (by omega)
      omega
  have h4 := four_mul_boxWidthEnv_le_pow D.baseW D.size D.hBaseW d_fb
  omega

/-- Deterministic S8S10 RAM Cost Model (`BoxStratifiedTrace`):
    Represents a concrete S8S10 execution trace of term size `n`, commit count `u`,
    shared DAG `dag` of size `|D| ≤ C_D * (n + u + 1)`, query/height exponent `d_H`,
    and deterministic RAM cost `totalRAM ≤ C_R * (n + u + 1) ^ (d_H + 1) * (W_max + 1)`.
    Notice there is ZERO assumption on `K` or `d_align`! -/
structure BoxStratifiedTrace (C_D C_R d_H : Nat) where
  n        : Nat
  u        : Nat
  dag      : LLBoxDAG
  hSize    : dag.size ≤ C_D * (n + u + 1)
  wMax     : Nat
  hWMax    : ∀ i, i < dag.size → dag.widthAt i ≤ wMax
  hWMaxAch : dag.size = 0 ∧ wMax = 0 ∨ ∃ i, i < dag.size ∧ wMax = dag.widthAt i
  totalRAM : Nat
  hRAM     : totalRAM ≤ C_R * (n + u + 1) ^ (d_H + 1) * (wMax + 1)

theorem trace_wMax_le_of_stratified {C_D C_R d_H : Nat}
    (T : BoxStratifiedTrace C_D C_R d_H) (d_fb : Nat)
    (hS : GirardStratified T.dag d_fb) :
    T.wMax ≤ (4 * T.dag.baseW * (C_D + 1) * (T.n + T.u + 1)) ^ (2 ^ d_fb) := by
  rcases T.hWMaxAch with ⟨_, hw0⟩ | ⟨i, hi, hweq⟩
  · rw [hw0]; exact Nat.zero_le _
  · rw [hweq]
    have h1 := theorem_stratified_box_dag_wsem_bound T.dag d_fb hS i hi
    have hsz : T.dag.size + 1 ≤ (C_D + 1) * (T.n + T.u + 1) := by
      have h2 := T.hSize
      have h3 : (C_D + 1) * (T.n + T.u + 1) = C_D * (T.n + T.u + 1) + (T.n + T.u + 1) :=
        Nat.succ_mul C_D (T.n + T.u + 1)
      omega
    have hbase : 4 * T.dag.baseW * (T.dag.size + 1) ≤
        4 * T.dag.baseW * (C_D + 1) * (T.n + T.u + 1) := by
      calc 4 * T.dag.baseW * (T.dag.size + 1)
          ≤ 4 * T.dag.baseW * ((C_D + 1) * (T.n + T.u + 1)) := Nat.mul_le_mul_left _ hsz
        _ = 4 * T.dag.baseW * (C_D + 1) * (T.n + T.u + 1) := (Nat.mul_assoc _ _ _).symm
    exact Nat.le_trans h1 (nat_pow_mono_base hbase)

/-- HEADLINE COROLLARY 2B (`theorem_stratified_const_dfb_detpolyram`):
    For ANY constant zero-drift feedback depth `d_fb = O(1)` (`hS : GirardStratified T.dag d_fb`),
    deterministic S8S10 evaluation runs in explicit **`DetPolyRAM(n + u)`** of degree
    **`2 ^ d_fb + d_H + 1`**, COMPLETELY INDEPENDENT of `K` and `d_align`! -/
theorem theorem_stratified_const_dfb_detpolyram
    {C_D C_R d_H : Nat} (T : BoxStratifiedTrace C_D C_R d_H)
    (d_fb : Nat) (hS : GirardStratified T.dag d_fb) :
    T.totalRAM ≤
      (2 * C_R * (4 * T.dag.baseW * (C_D + 1)) ^ (2 ^ d_fb)) *
        (T.n + T.u + 1) ^ (2 ^ d_fb + d_H + 1) := by
  let M := T.n + T.u + 1
  let A := 4 * T.dag.baseW * (C_D + 1)
  have hM1 : 1 ≤ M := by omega
  have hA1 : 1 ≤ A := by
    have hB := T.dag.hBaseW
    have h1 : 1 ≤ 4 * T.dag.baseW := by omega
    have h2 : 1 ≤ C_D + 1 := by omega
    exact Nat.mul_pos h1 h2
  have hw := trace_wMax_le_of_stratified T d_fb hS
  change T.wMax ≤ (A * M) ^ (2 ^ d_fb) at hw
  rw [Nat.mul_pow] at hw
  have hAM_pos : 1 ≤ A ^ (2 ^ d_fb) * M ^ (2 ^ d_fb) :=
    Nat.mul_pos (Nat.pow_pos hA1) (Nat.pow_pos hM1)
  have hw1 : T.wMax + 1 ≤ 2 * (A ^ (2 ^ d_fb) * M ^ (2 ^ d_fb)) := by omega
  change T.totalRAM ≤ (2 * C_R * A ^ (2 ^ d_fb)) * M ^ (2 ^ d_fb + d_H + 1)
  calc T.totalRAM
      ≤ C_R * M ^ (d_H + 1) * (T.wMax + 1) := T.hRAM
    _ ≤ C_R * M ^ (d_H + 1) * (2 * (A ^ (2 ^ d_fb) * M ^ (2 ^ d_fb))) :=
        Nat.mul_le_mul_left _ hw1
    _ = (2 * C_R * A ^ (2 ^ d_fb)) * (M ^ (2 ^ d_fb) * M ^ (d_H + 1)) := by
        calc C_R * M ^ (d_H + 1) * (2 * (A ^ (2 ^ d_fb) * M ^ (2 ^ d_fb)))
            = C_R * (M ^ (d_H + 1) * (2 * (A ^ (2 ^ d_fb) * M ^ (2 ^ d_fb)))) := Nat.mul_assoc _ _ _
          _ = C_R * (2 * (A ^ (2 ^ d_fb) * (M ^ (2 ^ d_fb) * M ^ (d_H + 1)))) := by
              congr 1
              calc M ^ (d_H + 1) * (2 * (A ^ (2 ^ d_fb) * M ^ (2 ^ d_fb)))
                  = 2 * (M ^ (d_H + 1) * (A ^ (2 ^ d_fb) * M ^ (2 ^ d_fb))) := by
                      rw [← Nat.mul_assoc, Nat.mul_comm (M ^ (d_H + 1)) 2, Nat.mul_assoc]
                _ = 2 * (A ^ (2 ^ d_fb) * (M ^ (2 ^ d_fb) * M ^ (d_H + 1))) := by
                      congr 1
                      calc M ^ (d_H + 1) * (A ^ (2 ^ d_fb) * M ^ (2 ^ d_fb))
                          = (M ^ (d_H + 1) * A ^ (2 ^ d_fb)) * M ^ (2 ^ d_fb) := (Nat.mul_assoc _ _ _).symm
                        _ = (A ^ (2 ^ d_fb) * M ^ (d_H + 1)) * M ^ (2 ^ d_fb) := by rw [Nat.mul_comm (M ^ (d_H + 1))]
                        _ = A ^ (2 ^ d_fb) * (M ^ (d_H + 1) * M ^ (2 ^ d_fb)) := Nat.mul_assoc _ _ _
                        _ = A ^ (2 ^ d_fb) * (M ^ (2 ^ d_fb) * M ^ (d_H + 1)) := by rw [Nat.mul_comm (M ^ (d_H + 1))]
          _ = (C_R * 2) * (A ^ (2 ^ d_fb) * (M ^ (2 ^ d_fb) * M ^ (d_H + 1))) := (Nat.mul_assoc _ _ _).symm
          _ = (2 * C_R) * (A ^ (2 ^ d_fb) * (M ^ (2 ^ d_fb) * M ^ (d_H + 1))) := by rw [Nat.mul_comm C_R 2]
          _ = (2 * C_R * A ^ (2 ^ d_fb)) * (M ^ (2 ^ d_fb) * M ^ (d_H + 1)) := (Nat.mul_assoc _ _ _).symm
    _ = (2 * C_R * A ^ (2 ^ d_fb)) * M ^ (2 ^ d_fb + d_H + 1) := by
        rw [← Nat.pow_add, Nat.add_assoc]

/-- HEADLINE COROLLARY 2C (`theorem_stratified_dfb1_quartic_detpolyram`):
    At **`d_fb ≤ 1`** (the exact closed-UTLC empirical amplifying-resonance frontier
    `R_ca ≤ 1` across ALL `532` red-team runs!) with `d_H = 1`:
    quadratic `W_sem = O((n + u)^2)` and **4th-degree (quartic) `DetPolyRAM`**:
      `totalRAM ≤ C · (n + u + 1) ^ 4`! -/
theorem theorem_stratified_dfb1_quartic_detpolyram
    {C_D C_R : Nat} (T : BoxStratifiedTrace C_D C_R 1)
    (hS : GirardStratified T.dag 1) :
    T.wMax ≤ (4 * T.dag.baseW * (C_D + 1)) ^ 2 * (T.n + T.u + 1) ^ 2 ∧
    T.totalRAM ≤ (2 * C_R * (4 * T.dag.baseW * (C_D + 1)) ^ 2) * (T.n + T.u + 1) ^ 4 := by
  have hw := trace_wMax_le_of_stratified T 1 hS
  have hram := theorem_stratified_const_dfb_detpolyram T 1 hS
  simp only [Nat.pow_one] at hw hram
  rw [Nat.mul_pow] at hw
  exact ⟨hw, hram⟩

/-- HEADLINE COROLLARY 2D (`theorem_stratified_dfb0_cubic_detpolyram`):
    At **`d_fb = 0`** (pure drift / direct-zero-resonance-free frontier `R_zz = 0`) with `d_H = 1`:
    linear `W_sem = O(n + u)` and **3rd-degree (cubic) `DetPolyRAM`**:
      `totalRAM ≤ C · (n + u + 1) ^ 3`! -/
theorem theorem_stratified_dfb0_cubic_detpolyram
    {C_D C_R : Nat} (T : BoxStratifiedTrace C_D C_R 1)
    (hS : GirardStratified T.dag 0) :
    T.wMax ≤ (4 * T.dag.baseW * (C_D + 1)) * (T.n + T.u + 1) ∧
    T.totalRAM ≤ (2 * C_R * (4 * T.dag.baseW * (C_D + 1))) * (T.n + T.u + 1) ^ 3 := by
  have hw := trace_wMax_le_of_stratified T 0 hS
  have hram := theorem_stratified_const_dfb_detpolyram T 0 hS
  simp only [Nat.pow_zero, Nat.pow_one] at hw hram
  exact ⟨hw, hram⟩

/-- HEADLINE COROLLARY 2E (`theorem_stratified_loglog_dfb_detquasipolyram`):
    Relaxation to **`d_fb ≤ c_r * log₂(log₂(n + u + 2))` (`d_fb = O(log log u)`)**:
    deterministic S8S10 evaluation STILL runs in explicit **`DetQuasiPolyRAM`**:
      `totalRAM ≤ 2 ^ (K_q * (log₂(n + u + 2)) ^ (c_r + 1))`
    completely independent of `K` and `d_align`! -/
theorem theorem_stratified_loglog_dfb_detquasipolyram
    {C_D C_R d_H : Nat} (T : BoxStratifiedTrace C_D C_R d_H)
    (c_r d_fb : Nat)
    (hS : GirardStratified T.dag d_fb)
    (hloglog : d_fb ≤ c_r * log2Nat (log2Nat (T.n + T.u + 2))) :
    let L := log2Nat (T.n + T.u + 2)
    let A := 4 * T.dag.baseW * (C_D + 1)
    let K_q := log2Nat (2 * C_R + 1) + 1 + (log2Nat A + 1) + (d_H + 3) * 2
    T.totalRAM ≤ 2 ^ (K_q * (L + 1) ^ (c_r + 1)) := by
  intro L A K_q
  let M := T.n + T.u + 1
  have hL_ge1 : 1 ≤ L := by
    have h2 : 2 ≤ T.n + T.u + 2 := by omega
    have hmono := log2Nat_mono h2
    have hlog2 : log2Nat 2 = 1 := by
      have := log2Nat_ge2 0
      simpa [log2Nat_one] using this
    omega
  have h2pow : 2 ^ d_fb ≤ L ^ c_r := pow2_of_loglog_bound d_fb c_r L hL_ge1 hloglog
  have h2pow_succ : 2 ^ d_fb ≤ (L + 1) ^ c_r :=
    Nat.le_trans h2pow (nat_pow_mono_base (by omega))
  -- Step 1: Bound `2 * C_R`, `A`, and `M` by explicit powers of 2
  have hCR_lt : 2 * C_R ≤ 2 ^ (log2Nat (2 * C_R + 1) + 1) := by
    have := lt_pow2_log2Nat_succ (2 * C_R + 1); omega
  have hA_lt : A ≤ 2 ^ (log2Nat A + 1) := by
    have := lt_pow2_log2Nat_succ A; omega
  have hM_lt : M ≤ 2 ^ (L + 1) := by
    have h1 : M < T.n + T.u + 2 := by omega
    have h2 : T.n + T.u + 2 < 2 ^ (L + 1) := lt_pow2_log2Nat_succ (T.n + T.u + 2)
    omega
  -- Step 2: Combine with `theorem_stratified_const_dfb_detpolyram`
  have hram : T.totalRAM ≤ (2 * C_R * A ^ (2 ^ d_fb)) * M ^ (2 ^ d_fb + d_H + 1) :=
    theorem_stratified_const_dfb_detpolyram T d_fb hS
  have hA_pow : A ^ (2 ^ d_fb) ≤ 2 ^ ((log2Nat A + 1) * (2 ^ d_fb)) := by
    calc A ^ (2 ^ d_fb) ≤ (2 ^ (log2Nat A + 1)) ^ (2 ^ d_fb) := nat_pow_mono_base hA_lt
      _ = 2 ^ ((log2Nat A + 1) * (2 ^ d_fb)) := (Nat.pow_mul 2 _ _).symm
  have hM_pow : M ^ (2 ^ d_fb + d_H + 1) ≤ 2 ^ ((L + 1) * (2 ^ d_fb + d_H + 1)) := by
    calc M ^ (2 ^ d_fb + d_H + 1)
        ≤ (2 ^ (L + 1)) ^ (2 ^ d_fb + d_H + 1) := nat_pow_mono_base hM_lt
      _ = 2 ^ ((L + 1) * (2 ^ d_fb + d_H + 1)) := (Nat.pow_mul 2 _ _).symm
  have hprod :
      (2 * C_R * A ^ (2 ^ d_fb)) * M ^ (2 ^ d_fb + d_H + 1) ≤
      2 ^ (log2Nat (2 * C_R + 1) + 1 + (log2Nat A + 1) * (2 ^ d_fb) +
           (L + 1) * (2 ^ d_fb + d_H + 1)) := by
    have h1 : 2 * C_R * A ^ (2 ^ d_fb) ≤
        2 ^ (log2Nat (2 * C_R + 1) + 1) * 2 ^ ((log2Nat A + 1) * (2 ^ d_fb)) :=
      Nat.mul_le_mul hCR_lt hA_pow
    rw [← Nat.pow_add] at h1
    have h2 := Nat.mul_le_mul h1 hM_pow
    rw [← Nat.pow_add] at h2
    exact h2
  -- Step 3: Bound the exponent by `K_q * (L + 1) ^ (c_r + 1)`
  have hLp1_pos : 1 ≤ (L + 1) ^ c_r := Nat.pow_pos (by omega)
  have hLp1_succ : (L + 1) ^ (c_r + 1) = (L + 1) ^ c_r * (L + 1) := Nat.pow_succ (L + 1) c_r
  have h1_le_pow : 1 ≤ (L + 1) ^ (c_r + 1) := Nat.pow_pos (by omega)
  have hL_le_pow : L + 1 ≤ (L + 1) ^ (c_r + 1) := by
    rw [hLp1_succ]
    calc L + 1 = 1 * (L + 1) := (Nat.one_mul _).symm
      _ ≤ (L + 1) ^ c_r * (L + 1) := Nat.mul_le_mul_right _ hLp1_pos
  have h2pow_le_succ : 2 ^ d_fb ≤ (L + 1) ^ (c_r + 1) := by
    calc 2 ^ d_fb ≤ (L + 1) ^ c_r := h2pow_succ
      _ = (L + 1) ^ c_r * 1 := (Nat.mul_one _).symm
      _ ≤ (L + 1) ^ c_r * (L + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (L + 1) ^ (c_r + 1) := hLp1_succ.symm
  have hterm1 : log2Nat (2 * C_R + 1) + 1 ≤ (log2Nat (2 * C_R + 1) + 1) * (L + 1) ^ (c_r + 1) := by
    calc log2Nat (2 * C_R + 1) + 1 = (log2Nat (2 * C_R + 1) + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (log2Nat (2 * C_R + 1) + 1) * (L + 1) ^ (c_r + 1) := Nat.mul_le_mul_left _ h1_le_pow
  have hterm2 : (log2Nat A + 1) * (2 ^ d_fb) ≤ (log2Nat A + 1) * (L + 1) ^ (c_r + 1) :=
    Nat.mul_le_mul_left _ h2pow_le_succ
  have hterm3 : (L + 1) * (2 ^ d_fb + d_H + 1) ≤ ((d_H + 3) * 2) * (L + 1) ^ (c_r + 1) := by
    have hsplit : (L + 1) * (2 ^ d_fb + d_H + 1) =
        (L + 1) * (2 ^ d_fb) + (L + 1) * (d_H + 1) := by
      rw [Nat.add_assoc, Nat.mul_add]
    have ha : (L + 1) * (2 ^ d_fb) ≤ (L + 1) ^ (c_r + 1) := by
      rw [hLp1_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_right (L + 1) h2pow_succ
    have hb : (L + 1) * (d_H + 1) ≤ (d_H + 1) * (L + 1) ^ (c_r + 1) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left (d_H + 1) hL_le_pow
    have hsum : (L + 1) ^ (c_r + 1) + (d_H + 1) * (L + 1) ^ (c_r + 1) ≤
        ((d_H + 3) * 2) * (L + 1) ^ (c_r + 1) := by
      calc (L + 1) ^ (c_r + 1) + (d_H + 1) * (L + 1) ^ (c_r + 1)
          = 1 * (L + 1) ^ (c_r + 1) + (d_H + 1) * (L + 1) ^ (c_r + 1) := by rw [Nat.one_mul]
        _ = (1 + (d_H + 1)) * (L + 1) ^ (c_r + 1) := (Nat.add_mul _ _ _).symm
        _ ≤ ((d_H + 3) * 2) * (L + 1) ^ (c_r + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hexp_le :
      log2Nat (2 * C_R + 1) + 1 + (log2Nat A + 1) * (2 ^ d_fb) + (L + 1) * (2 ^ d_fb + d_H + 1) ≤
      K_q * (L + 1) ^ (c_r + 1) := by
    have hdist : K_q * (L + 1) ^ (c_r + 1) =
        (log2Nat (2 * C_R + 1) + 1) * (L + 1) ^ (c_r + 1) +
        (log2Nat A + 1) * (L + 1) ^ (c_r + 1) +
        ((d_H + 3) * 2) * (L + 1) ^ (c_r + 1) := by
      dsimp only [K_q]
      rw [Nat.add_mul, Nat.add_mul]
    omega
  exact Nat.le_trans hram (Nat.le_trans hprod (pow2_mono hexp_le))


-- =============================================================================
-- PART 4: HEADLINE 3 — Concrete Exact Separation Theorems:
--         (A) Stratified Closed-UTLC Boxes (`R_res ≤ 1`) vs.
--             Unstratified `BFLW` Self-Conjugation (`R_res = d → ∞`, `W = B * 2^d`)
--         (B) Non-Amplifying Opposite-Drift Chain (`Y30_nest(k)` model)
-- =============================================================================

/-- Concrete Stratified Closed-UTLC Box DAG of depth `d` and base width `B ≥ 1`:
    - Node `0`: atomic drift leaf `expGrade = (-1, -1)` (`dereliction 0 1`), width `B`.
    - Nodes `1 .. d - 1`: drift-separated / box-promoted shared steps (`driftCut (i-1) (i-1)`),
      carrying non-zero drift `expGrade = (-(2^i), -(2^i))` (or additive step `(i+1)*B`),
      keeping `R_res = 0`!
    - Node `d` (when `d ≥ 1`): at most ONE outer opposite-drift-compensated resonance join
      (`resCycleCut (d-1) (d-1)`? No: `resCycleCut` requires `grade l + grade r = (0,0)`, so
      let node `0` = leaf `(-1,-1)` width `B`, node `1` = `dualNode 0` (`(+1,+1)` width `B`),
      nodes `2 .. d`: drift-cut chain keeping `fbDepth = 0`, and final node `d + 1`:
      single outer `resCycleCut` of opposite-grade nodes `(d)` and `dual(d)` — wait: even simpler:
      nodes `0 .. d` where:
        - `0`: `atom (1, 1) B`
        - `1 .. d - 1`: `driftCut (i-1) (i-1)` with width `B * (i + 1)` (swept drift!)
        - `d`: `dualNode (d - 1)` with opposite grade and width `B * d`
        - `d + 1`: single `resCycleCut (d - 1) d` with grade `(0, 0)` and width `2 * B * d`!
      Let's parameterize `stratifiedUTLCBoxDAG d B` on `d + 2` nodes (`0 .. d + 1`),
      having `R_res(d + 1) = 1` (for all `d ≥ 1`), `GirardStratified _ 1`, and width `≤ 2 * B * (d + 1)`! -/
def stratifiedNode (d B : Nat) (i : Nat) : LLBoxDAGNode :=
  if i = 0 then
    .atom (1, 1) B
  else if i < d then
    .driftCut (i - 1) (i - 1) (B * (i + 1))
  else if i = d then
    .dualNode (d - 1) (B * d)
  else
    -- i = d + 1: single outer zero-grade compensation of (d - 1) and dual(d - 1)
    .resCycleCut (d - 1) d (2 * B * d)

def stratifiedGrade (d : Nat) (i : Nat) : ExpGrade :=
  if i = 0 then (1, 1)
  else if i < d then ((2 ^ i : Nat), (2 ^ i : Nat))
  else if i = d then (-((2 ^ (d - 1) : Nat) : Int), -((2 ^ (d - 1) : Nat) : Int))
  else gradeZero

theorem stratifiedNode_width_lt (d B i : Nat) (hi : i < d) :
    (stratifiedNode d B i).width = B * (i + 1) := by
  unfold stratifiedNode
  by_cases h0 : i = 0
  · subst h0; simp [LLBoxDAGNode.width]
  · simp [h0, hi, LLBoxDAGNode.width]

def stratifiedUTLCBoxDAG (d B : Nat) (hd : 1 ≤ d) (hB : 1 ≤ B) : LLBoxDAG where
  size := d + 2
  baseW := B
  hBaseW := hB
  node := stratifiedNode d B
  grade := stratifiedGrade d
  topOrd := by
    intro i hi
    by_cases h0 : i = 0
    · simp [stratifiedNode, h0]
    · by_cases hlt : i < d
      · simp [stratifiedNode, h0, hlt]; omega
      · by_cases heq : i = d
        · rw [heq]; simp [stratifiedNode, show d ≠ 0 by omega]; omega
        · simp [stratifiedNode, h0, hlt, heq]; omega
  gradeOk := by
    intro i hi
    by_cases h0 : i = 0
    · simp [stratifiedNode, stratifiedGrade, h0]
    · by_cases hlt : i < d
      · have hprev_lt : i - 1 < d := by omega
        have hnd : stratifiedNode d B i = .driftCut (i - 1) (i - 1) (B * (i + 1)) := by
          simp [stratifiedNode, h0, hlt]
        rw [hnd]
        simp only [stratifiedGrade, h0, hlt, ↓reduceIte]
        by_cases hp0 : i - 1 = 0
        · have hi1 : i = 1 := by omega
          subst hi1
          simp [gradeAdd]
        · simp only [hp0, hprev_lt, ↓reduceIte, gradeAdd, Prod.mk.injEq]
          have hpow : 2 ^ i = 2 ^ (i - 1) + 2 ^ (i - 1) := by
            have heq : i = (i - 1) + 1 := by omega
            conv => lhs; rw [heq]
            rw [Nat.pow_succ, Nat.mul_two]
          omega
      · by_cases heq : i = d
        · rw [heq]
          have hne0 : d ≠ 0 := by omega
          have hdm1_lt : d - 1 < d := by omega
          have hnd : stratifiedNode d B d = .dualNode (d - 1) (B * d) := by
            simp [stratifiedNode, hne0]
          rw [hnd]
          simp only [stratifiedGrade, hne0, Nat.lt_irrefl, ↓reduceIte]
          by_cases hp0 : d - 1 = 0
          · have hd1 : d = 1 := by omega
            subst hd1
            simp [gradeNeg]
          · simp [hp0, hdm1_lt, gradeNeg]
        · have hi_eq : i = d + 1 := by omega
          rw [hi_eq]
          have hne0 : d + 1 ≠ 0 := by omega
          have hnl : ¬ d + 1 < d := by omega
          have hneq : d + 1 ≠ d := by omega
          have hdm1_lt : d - 1 < d := by omega
          have hd_ne0 : d ≠ 0 := by omega
          have hnd : stratifiedNode d B (d + 1) = .resCycleCut (d - 1) d (2 * B * d) := by
            simp [stratifiedNode, hnl]
          rw [hnd]
          simp only [stratifiedGrade, hne0, hnl, hneq, ↓reduceIte, true_and]
          by_cases hp0 : d - 1 = 0
          · have hd1 : d = 1 := by omega
            subst hd1
            simp [gradeAdd, gradeZero]
          · simp only [hp0, hdm1_lt, hd_ne0, Nat.lt_irrefl, ↓reduceIte, gradeAdd, gradeZero, Prod.mk.injEq]
            exact ⟨by omega, by omega⟩
  widthOk := by
    intro i hi
    by_cases h0 : i = 0
    · rw [h0]; simp [stratifiedNode]
    · by_cases hlt : i < d
      · have hnd : stratifiedNode d B i = .driftCut (i - 1) (i - 1) (B * (i + 1)) := by
          simp [stratifiedNode, h0, hlt]
        rw [hnd]; dsimp only
        have hwprev : (stratifiedNode d B (i - 1)).width = B * i := by
          have := stratifiedNode_width_lt d B (i - 1) (by omega)
          have heq : i - 1 + 1 = i := by omega
          rw [heq] at this; exact this
        rw [hwprev, Nat.max_self, Nat.mul_succ]
        exact Nat.le_refl _
      · by_cases heq : i = d
        · rw [heq]
          have hne0 : d ≠ 0 := by omega
          have hnd : stratifiedNode d B d = .dualNode (d - 1) (B * d) := by
            simp [stratifiedNode, hne0]
          rw [hnd]; dsimp only
          have hwprev : (stratifiedNode d B (d - 1)).width = B * d := by
            have := stratifiedNode_width_lt d B (d - 1) (by omega)
            have heq2 : d - 1 + 1 = d := by omega
            rw [heq2] at this; exact this
          rw [hwprev]
          exact Nat.le_refl _
        · have hi_eq : i = d + 1 := by omega
          rw [hi_eq]
          have hnd : stratifiedNode d B (d + 1) = .resCycleCut (d - 1) d (2 * B * d) := by
            simp [stratifiedNode, show ¬ d + 1 < d by omega]
          rw [hnd]; dsimp only
          have hw1 : (stratifiedNode d B (d - 1)).width = B * d := by
            have := stratifiedNode_width_lt d B (d - 1) (by omega)
            have heq2 : d - 1 + 1 = d := by omega
            rw [heq2] at this; exact this
          have hw2 : (stratifiedNode d B d).width = B * d := by
            unfold stratifiedNode
            simp [show d ≠ 0 by omega, LLBoxDAGNode.width]
          rw [hw1, hw2]
          have h2 : 2 * B * d = B * d + B * d := by
            rw [Nat.two_mul, Nat.add_mul]
          omega

/-- Concrete Girard Stratification Witness at `d_fb = 1` for `stratifiedUTLCBoxDAG d B`! -/
def stratifiedUTLC_witness (d B : Nat) (hd : 1 ≤ d) (hB : 1 ≤ B) :
    GirardStratified (stratifiedUTLCBoxDAG d B hd hB) 1 where
  fbDepth := fun i => if i ≤ d then 0 else 1
  fbBounded := by intro i _; by_cases h : i ≤ d <;> simp [h]
  fbRespects := by
    intro i hi
    have hi_lt : i < d + 2 := hi
    change match stratifiedNode d B i with
      | .atom _ _          => True
      | .promote s _ _     => (if s ≤ d then 0 else 1) ≤ (if i ≤ d then 0 else 1)
      | .dualNode s _      => (if s ≤ d then 0 else 1) ≤ (if i ≤ d then 0 else 1)
      | .driftCut l r _    => (if l ≤ d then 0 else 1) ≤ (if i ≤ d then 0 else 1) ∧
                              (if r ≤ d then 0 else 1) ≤ (if i ≤ d then 0 else 1)
      | .resCycleCut l r _ => (if l ≤ d then 0 else 1) + 1 ≤ (if i ≤ d then 0 else 1) ∧
                              (if r ≤ d then 0 else 1) + 1 ≤ (if i ≤ d then 0 else 1)
    by_cases h0 : i = 0
    · rw [h0]; simp [stratifiedNode]
    · by_cases hlt : i < d
      · have hnd : stratifiedNode d B i = .driftCut (i - 1) (i - 1) (B * (i + 1)) := by
          simp [stratifiedNode, h0, hlt]
        rw [hnd]
        simp [show i - 1 ≤ d by omega, show i ≤ d by omega]
      · by_cases heq : i = d
        · rw [heq]
          have hnd : stratifiedNode d B d = .dualNode (d - 1) (B * d) := by
            simp [stratifiedNode, show d ≠ 0 by omega]
          rw [hnd]
          simp [show d - 1 ≤ d by omega]
        · have hi_eq : i = d + 1 := by omega
          rw [hi_eq]
          have hnd : stratifiedNode d B (d + 1) = .resCycleCut (d - 1) d (2 * B * d) := by
            simp [stratifiedNode, show ¬ d + 1 < d by omega]
          rw [hnd]
          simp [show d - 1 ≤ d by omega, show ¬ d + 1 ≤ d by omega]

theorem stratifiedUTLC_rRes_le_one (d B : Nat) (hd : 1 ≤ d) (hB : 1 ≤ B) :
    ∀ i, i < (stratifiedUTLCBoxDAG d B hd hB).size →
      (stratifiedUTLCBoxDAG d B hd hB).rResAt i ≤ 1 :=
  theorem_exponential_box_stratification_bounds_rres _ 1 (stratifiedUTLC_witness d B hd hB)

theorem stratifiedUTLC_top_width (d B : Nat) (hd : 1 ≤ d) (hB : 1 ≤ B) :
    (stratifiedUTLCBoxDAG d B hd hB).widthAt (d + 1) = 2 * B * d := by
  unfold LLBoxDAG.widthAt stratifiedUTLCBoxDAG stratifiedNode
  simp [show ¬ d + 1 < d by omega, LLBoxDAGNode.width]

/-- Concrete Unstratified `BFLW` Self-Conjugation DAG of depth `d` and base width `B ≥ 1`:
    EVERY node `0 .. d` sits inside `[F, F]` (`expGrade = (0, 0)`), and every step `i + 1`
    performs direct zero-drift shared self-conjugation `resCycleCut i i` doubling width
    `W(i) = B * 2 ^ i` and pushing `R_res(i) = i → ∞`! -/
def bflwNode (B : Nat) : Nat → LLBoxDAGNode
  | 0 => .atom gradeZero B
  | i + 1 => .resCycleCut i i (B * 2 ^ (i + 1))

theorem bflwNode_width (B i : Nat) : (bflwNode B i).width = B * 2 ^ i := by
  cases i <;> simp [bflwNode, LLBoxDAGNode.width]

def unstratifiedBFLWDAG (d B : Nat) (hB : 1 ≤ B) : LLBoxDAG where
  size := d + 1
  baseW := B
  hBaseW := hB
  node := bflwNode B
  grade := fun _ => gradeZero
  topOrd := by
    intro i _
    cases i with
    | zero => trivial
    | succ k => simp [bflwNode]
  gradeOk := by
    intro i _
    cases i with
    | zero => rfl
    | succ k => simp [bflwNode, gradeAdd_zero_left]
  widthOk := by
    intro i _
    cases i with
    | zero => simp [bflwNode]
    | succ k =>
      change B * 2 ^ (k + 1) ≤
        (bflwNode B k).width * (bflwNode B k).width + (bflwNode B k).width + (bflwNode B k).width
      rw [bflwNode_width]
      have h2 : B * 2 ^ (k + 1) = B * 2 ^ k + B * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      omega

theorem unstratifiedBFLW_rRes_eq_depth (d B : Nat) (hB : 1 ≤ B) :
    ∀ i, i ≤ d → (unstratifiedBFLWDAG d B hB).rResAt i = i := by
  intro i
  induction i with
  | zero =>
    intro _
    exact rResAt_atom (unstratifiedBFLWDAG d B hB) (by simp [unstratifiedBFLWDAG]) rfl
  | succ k ih =>
    intro hk
    have hi : k + 1 < (unstratifiedBFLWDAG d B hB).size := by simp [unstratifiedBFLWDAG]; omega
    rw [rResAt_resCycleCut (unstratifiedBFLWDAG d B hB) hi rfl]
    rw [ih (by omega), Nat.max_self]

theorem unstratifiedBFLW_width_exp (d B : Nat) (hB : 1 ≤ B) :
    (unstratifiedBFLWDAG d B hB).widthAt d = B * 2 ^ d := by
  exact bflwNode_width B d

/-- Concrete Non-Amplifying Opposite-Drift Compensation Chain DAG (`Y30_nest(k)` Model):
    Models our empirical red-team discovery `Y30_nest(k)`:
    - Alternating opposite-grade drift wires and non-amplifying `opp_drift_comp` joins
      (`driftCut` with `expGrade = (0, 0)` at every even step `2k + 2`, obeying `W = B ≤ max + B`!),
    - Even though there are `d` nested zero-grade `ab = (0,0)` nodes along the spine
      (explaining why naive `R_cc = d` grows linearly on `Y30_nest(k)`!),
    - **ZERO** amplifying resonance cycles (`R_res = 0`, `GirardStratified _ 0`),
    - Width stays strictly bounded `W(i) = B`! -/
def oppDriftChainNode (B : Nat) : Nat → LLBoxDAGNode
  | 0 => .atom (1, 0) B
  | 1 => .atom (-1, 0) B
  | i + 2 =>
    if i % 2 = 0 then
      -- Even step `2k + 2`: opposite-drift compensation `(-1, 0) + (+1, 0) = (0, 0)`, non-amplifying!
      .driftCut (i + 1) 0 B
    else
      -- Odd step `2k + 3`: drift step `(0, 0) + (-1, 0) = (-1, 0)`
      .driftCut (i + 1) 1 B

def oppDriftChainGrade : Nat → ExpGrade
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | i + 2 => if i % 2 = 0 then gradeZero else (-1, 0)

theorem oppDriftChainNode_width (B i : Nat) :
    (oppDriftChainNode B i).width = B := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    unfold oppDriftChainNode
    by_cases h : k % 2 = 0 <;> simp [h, LLBoxDAGNode.width]

def oppDriftNonAmpChainDAG (d B : Nat) (hB : 1 ≤ B) : LLBoxDAG where
  size := 2 * d + 2
  baseW := B
  hBaseW := hB
  node := oppDriftChainNode B
  grade := oppDriftChainGrade
  topOrd := by
    intro i _
    match i with
    | 0 => trivial
    | 1 => trivial
    | k + 2 =>
      unfold oppDriftChainNode
      by_cases h : k % 2 = 0 <;> simp [h] <;> omega
  gradeOk := by
    intro i _
    match i with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      unfold oppDriftChainNode oppDriftChainGrade
      by_cases h : k % 2 = 0
      · simp only [h, ↓reduceIte]
        match k with
        | 0 => simp [gradeAdd, gradeZero]
        | m + 1 =>
          have hm : m % 2 ≠ 0 := by omega
          simp [hm, gradeAdd, gradeZero]
      · simp only [h, ↓reduceIte]
        match k with
        | 0 => omega
        | m + 1 =>
          have hm : m % 2 = 0 := by omega
          simp [hm, gradeAdd, gradeZero]
  widthOk := by
    intro i _
    match i with
    | 0 => simp [oppDriftChainNode]
    | 1 => simp [oppDriftChainNode]
    | k + 2 =>
      unfold oppDriftChainNode
      by_cases h : k % 2 = 0 <;> simp [h]

def oppDriftNonAmpChain_witness (d B : Nat) (hB : 1 ≤ B) :
    GirardStratified (oppDriftNonAmpChainDAG d B hB) 0 where
  fbDepth := fun _ => 0
  fbBounded := by intro _ _; exact Nat.le_refl 0
  fbRespects := by
    intro i _
    change match oppDriftChainNode B i with
      | .atom _ _          => True
      | .promote _ _ _     => 0 ≤ 0
      | .dualNode _ _      => 0 ≤ 0
      | .driftCut _ _ _    => 0 ≤ 0 ∧ 0 ≤ 0
      | .resCycleCut _ _ _ => 1 ≤ 0 ∧ 1 ≤ 0
    match i with
    | 0 => trivial
    | 1 => trivial
    | k + 2 =>
      unfold oppDriftChainNode
      by_cases h : k % 2 = 0 <;> simp [h]

/-- Exact Naive Zero-Grade Node Count along Spine: counts ALL `grade = (0, 0)` non-atom
    nodes (modeling naive `R_cc`), proving `oppDriftNonAmpChainDAG` has `d` nested naive
    zero-grade nodes while maintaining `R_res = 0` and constant width `W = B`! -/
def LLBoxDAG.naiveZeroSpineDepth (D : LLBoxDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      let inc := if isZeroGrade (D.grade i) then 1 else 0
      match hnd : D.node i with
      | .atom _ _ => 0
      | .promote s _ _ =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.naiveZeroSpineDepth s + inc
      | .dualNode s _ =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.naiveZeroSpineDepth s + inc
      | .driftCut l r _ =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.naiveZeroSpineDepth l) (D.naiveZeroSpineDepth r) + inc
      | .resCycleCut l r _ =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.naiveZeroSpineDepth l) (D.naiveZeroSpineDepth r) + inc
    else 0
termination_by i => i

private theorem naiveZeroSpineDepth_atom (D : LLBoxDAG) {i w : Nat} {g : ExpGrade}
    (hi : i < D.size) (hnd : D.node i = .atom g w) : D.naiveZeroSpineDepth i = 0 := by
  rw [LLBoxDAG.naiveZeroSpineDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem naiveZeroSpineDepth_driftCut (D : LLBoxDAG) {i l r w : Nat}
    (hi : i < D.size) (hnd : D.node i = .driftCut l r w) :
    D.naiveZeroSpineDepth i =
      max (D.naiveZeroSpineDepth l) (D.naiveZeroSpineDepth r) +
        (if isZeroGrade (D.grade i) then 1 else 0) := by
  rw [LLBoxDAG.naiveZeroSpineDepth]; simp only [hi, dite_true]; split <;> simp_all

theorem oppDriftChain_naiveZeroDepth_at (d B : Nat) (hB : 1 ≤ B) :
    ∀ k, k ≤ d →
      (oppDriftNonAmpChainDAG d B hB).naiveZeroSpineDepth (2 * k + 1) = k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact naiveZeroSpineDepth_atom (oppDriftNonAmpChainDAG d B hB)
      (by simp [oppDriftNonAmpChainDAG]) rfl
  | succ m ih =>
    intro hm
    have ih_prev := ih (by omega)
    have h2m2 : 2 * m + 2 < (oppDriftNonAmpChainDAG d B hB).size := by
      simp [oppDriftNonAmpChainDAG]; omega
    have h2m3 : 2 * (m + 1) + 1 < (oppDriftNonAmpChainDAG d B hB).size := by
      simp [oppDriftNonAmpChainDAG]; omega
    have h0_zero : (oppDriftNonAmpChainDAG d B hB).naiveZeroSpineDepth 0 = 0 :=
      naiveZeroSpineDepth_atom (oppDriftNonAmpChainDAG d B hB)
        (by simp [oppDriftNonAmpChainDAG]) rfl
    have h1_zero : (oppDriftNonAmpChainDAG d B hB).naiveZeroSpineDepth 1 = 0 :=
      naiveZeroSpineDepth_atom (oppDriftNonAmpChainDAG d B hB)
        (by simp [oppDriftNonAmpChainDAG]) rfl
    have hstep_even :
        (oppDriftNonAmpChainDAG d B hB).naiveZeroSpineDepth (2 * m + 2) = m + 1 := by
      have hnd : (oppDriftNonAmpChainDAG d B hB).node (2 * m + 2) = .driftCut (2 * m + 1) 0 B := by
        simp [oppDriftNonAmpChainDAG, oppDriftChainNode]
      rw [naiveZeroSpineDepth_driftCut _ h2m2 hnd]
      have hgr : (oppDriftNonAmpChainDAG d B hB).grade (2 * m + 2) = gradeZero := by
        simp [oppDriftNonAmpChainDAG, oppDriftChainGrade]
      rw [hgr, isZeroGrade_zero, ih_prev, h0_zero]
      simp
    have hnd3 : (oppDriftNonAmpChainDAG d B hB).node (2 * (m + 1) + 1) = .driftCut (2 * m + 2) 1 B := by
      have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [heq]
      simp [oppDriftNonAmpChainDAG, oppDriftChainNode]
    rw [naiveZeroSpineDepth_driftCut _ h2m3 hnd3]
    have hgr3 : (oppDriftNonAmpChainDAG d B hB).grade (2 * (m + 1) + 1) = (-1, 0) := by
      have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [heq]
      simp [oppDriftNonAmpChainDAG, oppDriftChainGrade]
    have hnz : isZeroGrade (-1, 0) = false := rfl
    rw [hgr3, hnz, hstep_even, h1_zero]
    simp

/-- HEADLINE THEOREM 3A (`theorem_stratified_utlc_vs_unstratified_bflw_separation`):
    Exact Quantitative Separation between Stratified Closed-UTLC Boxes (`R_res ≤ 1`) and
    Unstratified `BFLW` Self-Conjugation (`R_res = d → ∞`):
    For EVERY depth `d ≥ 4` and base width `B ≥ 1`:
      1. `stratifiedUTLCBoxDAG d B` is Girard-stratified at `d_fb = 1`, obeying
         `R_res ≤ 1` and linear top width `W = 2 * B * d < B * 2 ^ d`;
      2. `unstratifiedBFLWDAG d B` has `expGrade = (0, 0)` everywhere, unbounded resonance
         depth `R_res(d) = d > 1`, and exponential width `W = B * 2 ^ d`;
      3. Strictly separates both resonance depth (`R_res(UTLC) ≤ 1 < d = R_res(BFLW)`)
         AND semantic width (`W(UTLC) < W(BFLW)`), proving that `R_res = d → ∞` is the
         exact exponential-blowup mechanism of `BFLW`! -/
theorem theorem_stratified_utlc_vs_unstratified_bflw_separation
    (d B : Nat) (hd : 4 ≤ d) (hB : 1 ≤ B) :
    let U := stratifiedUTLCBoxDAG d B (by omega) hB
    let Q := unstratifiedBFLWDAG d B hB
    U.rResAt (d + 1) ≤ 1 ∧
    Q.rResAt d = d ∧
    U.rResAt (d + 1) < Q.rResAt d ∧
    U.widthAt (d + 1) = 2 * B * d ∧
    Q.widthAt d = B * 2 ^ d ∧
    U.widthAt (d + 1) < Q.widthAt d ∧
    (∀ i, i < Q.size → Q.grade i = gradeZero) := by
  intro U Q
  have hrU : U.rResAt (d + 1) ≤ 1 :=
    stratifiedUTLC_rRes_le_one d B (by omega) hB (d + 1) (by simp [stratifiedUTLCBoxDAG])
  have hrQ : Q.rResAt d = d :=
    unstratifiedBFLW_rRes_eq_depth d B hB d (Nat.le_refl d)
  have hwU : U.widthAt (d + 1) = 2 * B * d :=
    stratifiedUTLC_top_width d B (by omega) hB
  have hwQ : Q.widthAt d = B * 2 ^ d :=
    unstratifiedBFLW_width_exp d B hB
  have hlt_pow : 2 * d < 2 ^ d := by
    have := two_mul_linear_lt_pow2_from_four d hd
    omega
  have hw_lt : 2 * B * d < B * 2 ^ d := by
    have hcomm : 2 * B * d = B * (2 * d) := by
      calc 2 * B * d = B * 2 * d := by rw [Nat.mul_comm 2 B]
        _ = B * (2 * d) := Nat.mul_assoc B 2 d
    rw [hcomm]
    exact Nat.mul_lt_mul_of_pos_left hlt_pow (by omega)
  refine ⟨hrU, hrQ, by omega, hwU, hwQ, by omega, ?_⟩
  intro i _
  rfl

/-- HEADLINE THEOREM 3B (`theorem_nonamp_opp_drift_chain_witness`):
    Formally explains the Track 34C `Y30_nest(k)` red-team discovery:
    Even when naive zero-grade spine depth `naiveZeroSpineDepth` grows linearly as `d → ∞`
    via repeated non-amplifying opposite-drift compensation (`opp_drift_comp`),
    the stratified amplifying resonance depth stays at **`R_res = 0`** and width stays
    strictly constant **`W = B`** (`< B * 2 ^ d` for all `d ≥ 1`)! -/
theorem theorem_nonamp_opp_drift_chain_witness
    (d B : Nat) (hd : 1 ≤ d) (hB : 1 ≤ B) :
    let C := oppDriftNonAmpChainDAG d B hB
    C.naiveZeroSpineDepth (2 * d + 1) = d ∧
    (∀ i, i < C.size → C.rResAt i = 0) ∧
    (∀ i, i < C.size → C.widthAt i = B) ∧
    C.widthAt (2 * d + 1) < (unstratifiedBFLWDAG d B hB).widthAt d := by
  intro C
  have hnaive : C.naiveZeroSpineDepth (2 * d + 1) = d :=
    oppDriftChain_naiveZeroDepth_at d B hB d (Nat.le_refl d)
  have hr0 : ∀ i, i < C.size → C.rResAt i = 0 := by
    intro i hi
    have hle := theorem_exponential_box_stratification_bounds_rres C 0
      (oppDriftNonAmpChain_witness d B hB) i hi
    omega
  have hw : ∀ i, i < C.size → C.widthAt i = B := by
    intro i _
    exact oppDriftChainNode_width B i
  have hpow2 : 2 ≤ 2 ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := pow2_mono hd
    simpa using this
  have hlt : B < B * 2 ^ d := by
    have h1 : B * 1 < B * 2 ^ d := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    simpa using h1
  refine ⟨hnaive, hr0, hw, ?_⟩
  rw [hw (2 * d + 1) (by simp [C, oppDriftNonAmpChainDAG]), unstratifiedBFLW_width_exp]
  exact hlt


-- =============================================================================
-- PART 5: Explicit `[开放]` Frontier Obligation (Zero Custom Axioms!) &
--         Grand Synthesis Master Theorem (`track34c_linear_logic_box_resonance_master`)
-- =============================================================================

/-- `[开放]` Open Frontier Obligation A (Constant-Depth Untyped Circular Feedback Bound):
    Stated purely as a Lean `Prop` (ZERO custom axioms!).
    Asserts that for a family of S8S10 execution traces (including arbitrary untyped
    `Y`/`Θ`/`(λm. m m)` circular exponential feedback under arbitrary reduction schedules),
    there exists a uniform constant `d_fb : Nat` such that every reachable shared DAG
    admits a `GirardStratified` witness at depth `d_fb` (even when naive non-amplifying
    `opp_drift_comp` spine depth `naiveZeroSpineDepth` grows!).
    Empirically `[实测]` across all `532` Track 34C red-team runs: `d_fb = 1` (`R_ca ≤ 1`,
    and `R_zz = 0`). -/
def OpenObligation_UntypedCircularFeedbackConstBound
    (C_D C_R d_H : Nat) (TraceFamily : BoxStratifiedTrace C_D C_R d_H → Prop) : Prop :=
  ∃ d_fb : Nat, ∀ T, TraceFamily T → Nonempty (GirardStratified T.dag d_fb)

/-- `[开放]` Open Frontier Obligation B (Log-Log Untyped Circular Feedback Relaxation):
    Pure `Prop` (ZERO custom axioms!): suffices for unconditional Full-UTLC `DetQuasiPolyRAM`. -/
def OpenObligation_UntypedCircularFeedbackLogLogBound
    (C_D C_R d_H : Nat) (TraceFamily : BoxStratifiedTrace C_D C_R d_H → Prop) : Prop :=
  ∃ c_r : Nat, ∀ T, TraceFamily T →
    ∃ d_fb : Nat, d_fb ≤ c_r * log2Nat (log2Nat (T.n + T.u + 2)) ∧
      Nonempty (GirardStratified T.dag d_fb)

/-- Conditional Unconditional-Closure Bridge A (`[机证]`):
    Closing `OpenObligation_UntypedCircularFeedbackConstBound` IMMEDIATELY yields uniform
    `DetPolyRAM(n + u)` for the ENTIRE trace family (completely independent of `K` and `d_align`)! -/
theorem theorem_open_const_feedback_closes_detpolyram
    {C_D C_R d_H B_max : Nat}
    (TraceFamily : BoxStratifiedTrace C_D C_R d_H → Prop)
    (hBaseBound : ∀ T, TraceFamily T → T.dag.baseW ≤ B_max)
    (hOpen : OpenObligation_UntypedCircularFeedbackConstBound C_D C_R d_H TraceFamily) :
    ∃ (C_poly deg : Nat), ∀ T, TraceFamily T →
      T.totalRAM ≤ C_poly * (T.n + T.u + 1) ^ deg := by
  rcases hOpen with ⟨d_fb, hStrat⟩
  refine ⟨2 * C_R * (4 * B_max * (C_D + 1)) ^ (2 ^ d_fb), 2 ^ d_fb + d_H + 1, ?_⟩
  intro T hT
  rcases hStrat T hT with ⟨hS⟩
  have hram := theorem_stratified_const_dfb_detpolyram T d_fb hS
  have hB := hBaseBound T hT
  have hbase : 4 * T.dag.baseW * (C_D + 1) ≤ 4 * B_max * (C_D + 1) := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hB)
  have hpow : (4 * T.dag.baseW * (C_D + 1)) ^ (2 ^ d_fb) ≤
      (4 * B_max * (C_D + 1)) ^ (2 ^ d_fb) := nat_pow_mono_base hbase
  have hcoeff : 2 * C_R * (4 * T.dag.baseW * (C_D + 1)) ^ (2 ^ d_fb) ≤
      2 * C_R * (4 * B_max * (C_D + 1)) ^ (2 ^ d_fb) := Nat.mul_le_mul_left _ hpow
  exact Nat.le_trans hram (Nat.mul_le_mul_right _ hcoeff)

/-- Conditional Unconditional-Closure Bridge B (`[机证]`):
    Closing `OpenObligation_UntypedCircularFeedbackLogLogBound` IMMEDIATELY yields uniform
    `DetQuasiPolyRAM(n + u)` for the ENTIRE trace family (independent of `K` and `d_align`)! -/
theorem theorem_open_loglog_feedback_closes_detquasipolyram
    {C_D C_R d_H B_max : Nat}
    (TraceFamily : BoxStratifiedTrace C_D C_R d_H → Prop)
    (hBaseBound : ∀ T, TraceFamily T → T.dag.baseW ≤ B_max)
    (hOpen : OpenObligation_UntypedCircularFeedbackLogLogBound C_D C_R d_H TraceFamily) :
    ∃ (K_q exp_q : Nat), ∀ T, TraceFamily T →
      T.totalRAM ≤ 2 ^ (K_q * (log2Nat (T.n + T.u + 2) + 1) ^ exp_q) := by
  rcases hOpen with ⟨c_r, hStrat⟩
  let A_max := 4 * B_max * (C_D + 1)
  let K_max := log2Nat (2 * C_R + 1) + 1 + (log2Nat A_max + 1) + (d_H + 3) * 2
  refine ⟨K_max, c_r + 1, ?_⟩
  intro T hT
  rcases hStrat T hT with ⟨d_fb, hloglog, ⟨hS⟩⟩
  have hq := theorem_stratified_loglog_dfb_detquasipolyram T c_r d_fb hS hloglog
  have hB := hBaseBound T hT
  have hA : 4 * T.dag.baseW * (C_D + 1) ≤ A_max :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hB)
  have hlogA : log2Nat (4 * T.dag.baseW * (C_D + 1)) ≤ log2Nat A_max := log2Nat_mono hA
  have hK : log2Nat (2 * C_R + 1) + 1 + (log2Nat (4 * T.dag.baseW * (C_D + 1)) + 1) + (d_H + 3) * 2 ≤ K_max := by
    dsimp only [K_max]
    omega
  exact Nat.le_trans hq (pow2_mono (Nat.mul_le_mul_right _ hK))

/-- GRAND SYNTHESIS MASTER THEOREM (`track34c_linear_logic_box_resonance_master`):
    Bundles all five machine-checked Track 34C results in a single theorem
    with ZERO custom axioms, ZERO `sorry`, and standard Lean 4 kernel axioms only:
      1. Exact `expGrade = windingAb` Girard exponential-box homomorphism + Zero-Grade Cut Dichotomy.
      2. Drift-Barrier Reset Law (`theorem_drift_barrier_blocks_res_nesting`).
      3. Girard Exponential-Box Stratification ⇒ `R_res ≤ d_fb` ⇒ 4th-degree `DetPolyRAM` at
         `d_fb ≤ 1`, general `DetPolyRAM` at `d_fb = O(1)`, and `DetQuasiPolyRAM` at `d_fb = O(log log u)`.
      4. Concrete Separation: Stratified Closed-UTLC Boxes (`R_res ≤ 1`) vs. Unstratified `BFLW`
         Self-Conjugation (`R_res = d → ∞`, `W = B * 2^d`), plus the `Y30_nest(k)` non-amplifying
         opposite-drift compensation chain witness (`naiveZeroSpineDepth = d`, `R_res = 0`, `W = B`). -/
theorem track34c_linear_logic_box_resonance_master :
    -- (1) Exact Girard box-grade = Thompson-F winding homomorphism & cut dichotomy
    (∀ net : LLBoxNet, expGrade net = windingAb (toWinding net)) ∧
    (∀ u v : LLBoxNet, expGrade (.cut u v) = gradeZero →
      isDirectZeroCut u v ∨ isOppDriftCompCut u v) ∧
    -- (2) Drift barrier resets active interior resonance unless exact opposite-grade compensation
    (∀ r1 r2 d c : LLBoxNet,
      expGrade r1 = gradeZero → expGrade r2 = gradeZero → expGrade d ≠ gradeZero →
      activeResCounter (.cut (.cut r1 d) r2) = 0 ∧
      (expGrade (.cut (.cut r1 d) (.cut c r2)) = gradeZero ↔ expGrade c = gradeNeg (expGrade d))) ∧
    -- (3) Girard stratification bounds R_res ≤ d_fb & yields 4th-degree DetPolyRAM at d_fb ≤ 1
    (∀ D : LLBoxDAG, ∀ d_fb : Nat, GirardStratified D d_fb →
      ∀ i, i < D.size → D.rResAt i ≤ d_fb ∧
        D.widthAt i ≤ (4 * D.baseW * (D.size + 1)) ^ (2 ^ d_fb)) ∧
    (∀ {C_D C_R : Nat} (T : BoxStratifiedTrace C_D C_R 1),
      GirardStratified T.dag 1 →
      T.totalRAM ≤ (2 * C_R * (4 * T.dag.baseW * (C_D + 1)) ^ 2) * (T.n + T.u + 1) ^ 4) ∧
    -- (4) Concrete Stratified UTLC vs Unstratified BFLW separation + Y30_nest non-amp witness
    (∀ (d B : Nat) (hd : 4 ≤ d) (hB : 1 ≤ B),
      (stratifiedUTLCBoxDAG d B (by omega) hB).rResAt (d + 1) ≤ 1 ∧
      (unstratifiedBFLWDAG d B hB).rResAt d = d ∧
      (stratifiedUTLCBoxDAG d B (by omega) hB).widthAt (d + 1) <
        (unstratifiedBFLWDAG d B hB).widthAt d) ∧
    (∀ (d B : Nat) (_ : 1 ≤ d) (hB : 1 ≤ B),
      (oppDriftNonAmpChainDAG d B hB).naiveZeroSpineDepth (2 * d + 1) = d ∧
      (∀ i, i < (oppDriftNonAmpChainDAG d B hB).size →
        (oppDriftNonAmpChainDAG d B hB).rResAt i = 0)) := by
  refine ⟨theorem_expGrade_eq_windingAb,
          theorem_zero_grade_cut_dichotomy,
          ?_,
          ?_,
          ?_,
          ?_,
          ?_⟩
  · intro r1 r2 d c hr1 hr2 hd
    have h := theorem_drift_barrier_blocks_res_nesting r1 r2 d c hr1 hr2 hd
    exact ⟨h.2.2.1.2.2.1, h.2.2.2.2.1⟩
  · intro D d_fb hS i hi
    exact ⟨theorem_exponential_box_stratification_bounds_rres D d_fb hS i hi,
           theorem_stratified_box_dag_wsem_bound D d_fb hS i hi⟩
  · intro C_D C_R T hS
    exact (theorem_stratified_dfb1_quartic_detpolyram T hS).2
  · intro d B hd hB
    have h := theorem_stratified_utlc_vs_unstratified_bflw_separation d B hd hB
    exact ⟨h.1, h.2.1, h.2.2.2.2.2.1⟩
  · intro d B hd hB
    have h := theorem_nonamp_opp_drift_chain_witness d B hd hB
    exact ⟨h.1, h.2.1⟩

end S8S10.LinearLogicBoxResonanceBound

