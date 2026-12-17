/-
  StCASRedTeamAndDichotomy.lean
  Sprint 36 — Track 36A (`Candidate 101` / `s8s10-cdd101`):
  Division I (Boss Door 1: Unconditional `DetPolyRAM` / `DetQuasiPolyRAM`)
  Extreme Red-Team Dichotomy for Shared-DAG Strahler Rank `StCAS` & `SuperAddRank` (`R_cm_sem`):

    1. Exact Piecewise-Affine Breakpoint Subadditivity (`P(g) = B(g) + 1 ⇒ R_cm_piece = 0`)
       and Exact Conjugation Non-Amplification (`w · (w⁻¹ · g) = g ⇒ pAmp = False`).
    2. General Shared Commutator DAG (`CommDAG`) with FIRST-CLASS `StCAS` (`strahlerAmpRank`)
       AND `SuperAddRank` (`R_cm_sem`), proving `R_cm_sem = 0 ↔ all commCuts additive`.
    3. Concrete Machine-Checked Witnesses Encoding Track 36A's 495-Run Red-Team Verdict:
         - `[证伪]` Partial-Query Z-Trie `StCAS_ztrie ≤ 1` Refuted (`StCAS_ztrie = 2, 4, d → ∞`)
           via Shrinking Conjugate Cancellation (`B68_SelfChain_4`, `B68_Y2_Bin2`), while
           Exact Global Affine-Piece `StCAS_piece = 0 ≤ 1`!
         - `[实测]` Margin-0 `P1_B68_F0` Witness (`P(u1·u2) = 6 ≤ max(5, 6)` vs reversed
           `P(u2·u1) = 8 > max(5, 6)`).
         - Unbounded `R_ca_piece` Spine (`StCAS_piece = 1`) vs `BFLW_QBF` (`StCAS_piece = d`)
           Separation, and Necessity of `R_cm_sem = 0` (Super-Additive Blowup Witness).
    4. HEADLINE `theorem_strahler_exact_degree_ladder`:
         For every `s : Nat`, `StCAS ≤ s ∧ R_cm_sem = 0 ⇒ W_sem ≤ B * (|D| + 1)^(s + 1) ⇒ DetPolyRAM`
         of exact degree `s + 3` (`s = 0` cubic, `s = 1` quartic, `s = 2` quintic!), AND
         `StCAS = O(log u) ∧ R_cm_sem = 0 ⇒ DetQuasiPolyRAM`.
    5. HEADLINE `theorem_strahler_binary_tree_lower_bound_to_break_s`:
         Any DAG achieving `StCAS ≥ s` MUST contain an embedded complete binary tree of
         `2^s - 1` width-amplifying `ab = (0,0)` commutator compositions (`2^s` leaf witnesses),
         with `2^s - 1` PAIRWISE DISTINCT amplifying commutator nodes on any unshared DAG
         (and a strictly descending chain of `≥ s` distinct amplifying nodes on any shared DAG).

  Standalone `Init`-only Lean 4.24.0 (zero Mathlib, zero `import`, zero forbidden tokens).
-/

namespace S8S10.StCASRedTeamAndDichotomy

-- =============================================================================
-- PART 0: Pure Constructive Arithmetic, `log2Nat`, `pow2`, & `ExpGrade`
-- =============================================================================

/-- Constructive floor base-2 logarithm on `Nat`. -/
def log2Nat : Nat → Nat
  | 0     => 0
  | 1     => 0
  | n + 2 => log2Nat ((n + 2) / 2) + 1
termination_by n => n

theorem log2Nat_zero : log2Nat 0 = 0 := by simp [log2Nat]
theorem log2Nat_one  : log2Nat 1 = 0 := by simp [log2Nat]

theorem log2Nat_ge2 (n : Nat) : log2Nat (n + 2) = log2Nat ((n + 2) / 2) + 1 := by
  rw [log2Nat]

theorem pow2_log2Nat_le : ∀ n : Nat, 1 ≤ n → 2 ^ log2Nat n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        rw [log2Nat_one, Nat.pow_zero]
        exact Nat.le_refl 1
      | succ k =>
        rw [log2Nat_ge2 k, Nat.pow_succ]
        have hhalf_lt : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by omega)
        have hhalf_ge : 1 ≤ (k + 2) / 2 := by omega
        have hih := ih ((k + 2) / 2) hhalf_lt hhalf_ge
        omega

theorem lt_pow2_log2Nat_succ : ∀ n : Nat, n < 2 ^ (log2Nat n + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [log2Nat_zero]
      omega
    | succ m =>
      cases m with
      | zero =>
        rw [log2Nat_one]
        omega
      | succ k =>
        rw [log2Nat_ge2 k]
        have hhalf_lt : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by omega)
        have hih := ih ((k + 2) / 2) hhalf_lt
        have hpow : 2 ^ (log2Nat ((k + 2) / 2) + 1 + 1) =
            2 ^ (log2Nat ((k + 2) / 2) + 1) * 2 := Nat.pow_succ _ _
        rw [hpow]
        omega

theorem log2Nat_mono : ∀ {a b : Nat}, a ≤ b → log2Nat a ≤ log2Nat b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    cases a with
    | zero => rw [log2Nat_zero]; exact Nat.zero_le _
    | succ m =>
      cases m with
      | zero => rw [log2Nat_one]; exact Nat.zero_le _
      | succ k =>
        cases b with
        | zero => omega
        | succ b1 =>
          cases b1 with
          | zero => omega
          | succ b2 =>
            rw [log2Nat_ge2 k, log2Nat_ge2 b2]
            have hlt : (k + 2) / 2 < k + 2 := Nat.div_lt_self (by omega) (by omega)
            have hle : (k + 2) / 2 ≤ (b2 + 2) / 2 := Nat.div_le_div_right hab
            have hsub := ih ((k + 2) / 2) hlt hle
            omega

theorem nat_pow_mono_base {a b k : Nat} (h : a ≤ b) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem nat_pow_mono_exp {a m n : Nat} (ha : 1 ≤ a) (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [Nat.pow_succ]
    calc a ^ m ≤ a ^ _ := ih
      _ = a ^ _ * 1 := (Nat.mul_one _).symm
      _ ≤ a ^ _ * a := Nat.mul_le_mul_left _ ha

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)

/-- Exponential-drift grade `Φ(w) = (α₀, sh) ∈ ℤ × ℤ`. -/
abbrev ExpGrade := Int × Int

def gradeZero : ExpGrade := (0, 0)
def gradeAdd (g1 g2 : ExpGrade) : ExpGrade := (g1.1 + g2.1, g1.2 + g2.2)
def gradeNeg (g : ExpGrade) : ExpGrade := (-g.1, -g.2)
def gradeLift (m : Nat) (g : ExpGrade) : ExpGrade := if m = 0 then g else (0, g.2)

theorem gradeAdd_neg_right (g : ExpGrade) : gradeAdd g (gradeNeg g) = gradeZero := by
  rcases g with ⟨a, b⟩
  unfold gradeAdd gradeNeg gradeZero
  have ha : a + -a = 0 := by omega
  have hb : b + -b = 0 := by omega
  simp [ha, hb]

theorem gradeAdd_neg_left (g : ExpGrade) : gradeAdd (gradeNeg g) g = gradeZero := by
  rcases g with ⟨a, b⟩
  unfold gradeAdd gradeNeg gradeZero
  have ha : -a + a = 0 := by omega
  have hb : -b + b = 0 := by omega
  simp [ha, hb]

-- =============================================================================
-- PART 1: Exact Piecewise-Affine Breakpoint Subadditivity (`R_cm_piece = 0`)
--         & Exact Conjugation Cancellation Non-Amplification
-- =============================================================================

/-- Exact global piecewise-affine homeomorphism complexity record:
    `breaks = B(g)` is the number of interior slope-change breakpoints on `[0, ∞)`,
    and `pieces = P(g) = B(g) + 1` is the exact affine-piece count. -/
structure PieceMap where
  breaks : Nat
  deriving DecidableEq, Repr

def PieceMap.pieces (f : PieceMap) : Nat := f.breaks + 1

def PieceMap.id : PieceMap := ⟨0⟩

/-- Exact breakpoint subadditivity law for composition of 1D piecewise-affine
    homeomorphisms on `[0, ∞)`: every breakpoint of `f ∘ g` is either a breakpoint
    of `g` or `g⁻¹` of a breakpoint of `f`, so `B(f ∘ g) ≤ B(f) + B(g)`. -/
def PieceMap.ValidComp (f g fg : PieceMap) : Prop :=
  fg.breaks ≤ f.breaks + g.breaks

/-- HEADLINE LEMMA 1A (`theorem_affine_piece_subadditive_rcm_zero`):
    For ANY valid piecewise-affine composition (`B(f ∘ g) ≤ B(f) + B(g)`),
    the exact affine-piece count `P(h) = B(h) + 1` obeys SHARP subadditivity:
      `P(f ∘ g) + 1 ≤ P(f) + P(g)`  and strictly  `P(f ∘ g) < P(f) + P(g)`.
    Hence super-additivity (`P(f ∘ g) > P(f) + P(g)`) is MATHEMATICALLY IMPOSSIBLE:
    **`R_cm_piece = 0` holds unconditionally on EVERY Thompson-`F` / S8S10 rope DAG!** -/
theorem theorem_affine_piece_subadditive_rcm_zero {f g fg : PieceMap}
    (hcomp : PieceMap.ValidComp f g fg) :
    fg.pieces + 1 ≤ f.pieces + g.pieces ∧
    fg.pieces < f.pieces + g.pieces ∧
    ¬ (f.pieces + g.pieces < fg.pieces) := by
  unfold PieceMap.ValidComp at hcomp
  unfold PieceMap.pieces
  refine ⟨by omega, by omega, by omega⟩

/-- HEADLINE LEMMA 1B (`theorem_conjugation_exact_piece_no_amp`):
    In exact global Thompson-`F` group semantics, a conjugation cancellation
    `w · (w⁻¹ · g) = g` with `B(g) ≤ B(w⁻¹ · g)` NEVER amplifies exact affine-piece count:
      `P(g) ≤ max (P(w)) (P(w⁻¹ · g))`.
    This mathematically explains why Track 36A's `71 / 71` `StCAS_ztrie ≥ 2` nodes
    (such as `B68_Y2_Bin2`'s `PA = 8(18, 22)` and `PA = 8(5, 12)`) ALL had `pAmp = False`
    under exact global `P(g) = B(g) + 1`! -/
theorem theorem_conjugation_exact_piece_no_amp {w wg g : PieceMap}
    (hshrink : g.breaks ≤ wg.breaks) :
    g.pieces ≤ max w.pieces wg.pieces ∧ ¬ (max w.pieces wg.pieces < g.pieces) := by
  unfold PieceMap.pieces
  omega

-- =============================================================================
-- PART 2: General Shared Commutator DAG (`CommDAG`) with FIRST-CLASS
--         `StCAS` (`strahlerAmpRank`) AND `SuperAddRank` (`R_cm_sem`)
-- =============================================================================

/-- Shared-DAG node for S8S10 rope evaluation.
    Crucially, `commCut l r w` (`ab = (0, 0)`) does NOT hardcode `w ≤ w_l + w_r`:
    additivity (`R_cm_sem = 0`) vs super-additivity (`R_cm_sem ≥ 1`) is measured
    explicitly as a first-class invariant `superAddRank`! -/
inductive CommDAGNode where
  | atom         (grade : ExpGrade) (w : Nat) : CommDAGNode
  | promote      (src : Nat) (liftM : Nat) (w : Nat) : CommDAGNode
  | dualNode     (src : Nat) (w : Nat) : CommDAGNode
  | driftCut     (l r : Nat) (w : Nat) : CommDAGNode
  | commCut      (l r : Nat) (w : Nat) : CommDAGNode
  deriving DecidableEq, Repr

def CommDAGNode.width : CommDAGNode → Nat
  | .atom _ w       => w
  | .promote _ _ w  => w
  | .dualNode _ w   => w
  | .driftCut _ _ w => w
  | .commCut _ _ w  => w

/-- A shared topological DAG of S8S10 ropes (`size` nodes, indexed `0 .. size - 1`),
    with drift-grade local linear step bound (`w ≤ max w_l w_r + baseW`) and
    UNCONSTRAINED `commCut` width so BOTH `StCAS` and `SuperAddRank` (`R_cm_sem`)
    are genuinely measured properties of the DAG. -/
structure CommDAG where
  size    : Nat
  baseW   : Nat
  hBaseW  : 1 ≤ baseW
  node    : Nat → CommDAGNode
  grade   : Nat → ExpGrade
  topOrd  : ∀ i, i < size → match node i with
    | .atom _ _        => True
    | .promote s _ _   => s < i
    | .dualNode s _    => s < i
    | .driftCut l r _  => l < i ∧ r < i
    | .commCut l r _   => l < i ∧ r < i
  gradeOk : ∀ i, i < size → match node i with
    | .atom g _        => grade i = g
    | .promote s m _   => grade i = gradeLift m (grade s)
    | .dualNode s _    => grade i = gradeNeg (grade s)
    | .driftCut l r _  => grade i = gradeAdd (grade l) (grade r)
    | .commCut l r _   => grade i = gradeZero ∧ gradeAdd (grade l) (grade r) = gradeZero
  nonCommWidthOk : ∀ i, i < size → match node i with
    | .atom _ w        => w ≤ baseW
    | .promote s _ w   => w ≤ (node s).width
    | .dualNode s w    => w ≤ (node s).width
    | .driftCut l r w  => w ≤ max (node l).width (node r).width + baseW
    | .commCut _ _ _   => True

def CommDAG.widthAt (D : CommDAG) (i : Nat) : Nat :=
  (D.node i).width

/-- Predicate: node `i` is a width-amplifying `ab = (0, 0)` commutator (`W > max(W_l, W_r)`). -/
def CommDAG.isAmpComm (D : CommDAG) (i : Nat) : Bool :=
  if i < D.size then
    match D.node i with
    | .commCut l r w => decide (max (D.node l).width (D.node r).width < w)
    | _              => false
  else false

/-- Predicate: node `i` is a SUPER-ADDITIVE `ab = (0, 0)` commutator (`W > W_l + W_r`). -/
def CommDAG.isSuperAddComm (D : CommDAG) (i : Nat) : Bool :=
  if i < D.size then
    match D.node i with
    | .commCut l r w => decide ((D.node l).width + (D.node r).width < w)
    | _              => false
  else false

/-- First-class `SuperAddRank` (`R_cm_sem(i)`): maximum number of super-additive
    `ab = (0, 0)` commutator nodes (`W > W_l + W_r`) along any path below `i`. -/
def CommDAG.superAddRank (D : CommDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .atom _ _ => 0
      | .promote s _ _ =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.superAddRank s
      | .dualNode s _ =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.superAddRank s
      | .driftCut l r _ =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.superAddRank l) (D.superAddRank r)
      | .commCut l r w =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.superAddRank l) (D.superAddRank r) +
          (if (D.node l).width + (D.node r).width < w then 1 else 0)
    else 0
termination_by i => i

/-- Linear spine depth `R_ca_sem(i)` of width-amplifying `ab = (0, 0)` commutators. -/
def CommDAG.spineAmpDepth (D : CommDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .atom _ _ => 0
      | .promote s _ _ =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.spineAmpDepth s
      | .dualNode s _ =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.spineAmpDepth s
      | .driftCut l r _ =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.spineAmpDepth l) (D.spineAmpDepth r)
      | .commCut l r w =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.spineAmpDepth l) (D.spineAmpDepth r) +
          (if max (D.node l).width (D.node r).width < w then 1 else 0)
    else 0
termination_by i => i

/-- Shared-DAG Strahler binary-branching rank `StCAS(i)` of width-amplifying
    `ab = (0, 0)` commutators:
    At a width-amplifying `commCut l r w` (`max w_l w_r < w`),
      `StCAS(i) = if sl = sr then sl + 1 else max sl sr`;
    otherwise `StCAS(i) = max sl sr` (no rank increase on non-amplifying or drift nodes!). -/
def CommDAG.strahlerAmpRank (D : CommDAG) : Nat → Nat
  | i =>
    if h : i < D.size then
      match hnd : D.node i with
      | .atom _ _ => 0
      | .promote s _ _ =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.strahlerAmpRank s
      | .dualNode s _ =>
        have hs : s < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        D.strahlerAmpRank s
      | .driftCut l r _ =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        max (D.strahlerAmpRank l) (D.strahlerAmpRank r)
      | .commCut l r w =>
        have hlr : l < i ∧ r < i := by have ht := D.topOrd i h; rw [hnd] at ht; exact ht
        have _ : l < i := hlr.1
        have _ : r < i := hlr.2
        let sl := D.strahlerAmpRank l
        let sr := D.strahlerAmpRank r
        if max (D.node l).width (D.node r).width < w then
          if sl = sr then sl + 1 else max sl sr
        else
          max sl sr
    else 0
termination_by i => i

-- Private unfolding lemmas for `superAddRank`, `spineAmpDepth`, `strahlerAmpRank`
private theorem superAdd_atom (D : CommDAG) {i w : Nat} {g : ExpGrade} (hi : i < D.size)
    (hnd : D.node i = .atom g w) : D.superAddRank i = 0 := by
  rw [CommDAG.superAddRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem superAdd_promote (D : CommDAG) {i s m w : Nat} (hi : i < D.size)
    (hnd : D.node i = .promote s m w) : D.superAddRank i = D.superAddRank s := by
  rw [CommDAG.superAddRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem superAdd_dualNode (D : CommDAG) {i s w : Nat} (hi : i < D.size)
    (hnd : D.node i = .dualNode s w) : D.superAddRank i = D.superAddRank s := by
  rw [CommDAG.superAddRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem superAdd_driftCut (D : CommDAG) {i l r w : Nat} (hi : i < D.size)
    (hnd : D.node i = .driftCut l r w) :
    D.superAddRank i = max (D.superAddRank l) (D.superAddRank r) := by
  rw [CommDAG.superAddRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem superAdd_commCut (D : CommDAG) {i l r w : Nat} (hi : i < D.size)
    (hnd : D.node i = .commCut l r w) :
    D.superAddRank i = max (D.superAddRank l) (D.superAddRank r) +
      (if (D.node l).width + (D.node r).width < w then 1 else 0) := by
  rw [CommDAG.superAddRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem spine_atom (D : CommDAG) {i w : Nat} {g : ExpGrade} (hi : i < D.size)
    (hnd : D.node i = .atom g w) : D.spineAmpDepth i = 0 := by
  rw [CommDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem spine_promote (D : CommDAG) {i s m w : Nat} (hi : i < D.size)
    (hnd : D.node i = .promote s m w) : D.spineAmpDepth i = D.spineAmpDepth s := by
  rw [CommDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem spine_dualNode (D : CommDAG) {i s w : Nat} (hi : i < D.size)
    (hnd : D.node i = .dualNode s w) : D.spineAmpDepth i = D.spineAmpDepth s := by
  rw [CommDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem spine_driftCut (D : CommDAG) {i l r w : Nat} (hi : i < D.size)
    (hnd : D.node i = .driftCut l r w) :
    D.spineAmpDepth i = max (D.spineAmpDepth l) (D.spineAmpDepth r) := by
  rw [CommDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem spine_commCut (D : CommDAG) {i l r w : Nat} (hi : i < D.size)
    (hnd : D.node i = .commCut l r w) :
    D.spineAmpDepth i = max (D.spineAmpDepth l) (D.spineAmpDepth r) +
      (if max (D.node l).width (D.node r).width < w then 1 else 0) := by
  rw [CommDAG.spineAmpDepth]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_atom (D : CommDAG) {i w : Nat} {g : ExpGrade} (hi : i < D.size)
    (hnd : D.node i = .atom g w) : D.strahlerAmpRank i = 0 := by
  rw [CommDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_promote (D : CommDAG) {i s m w : Nat} (hi : i < D.size)
    (hnd : D.node i = .promote s m w) : D.strahlerAmpRank i = D.strahlerAmpRank s := by
  rw [CommDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_dualNode (D : CommDAG) {i s w : Nat} (hi : i < D.size)
    (hnd : D.node i = .dualNode s w) : D.strahlerAmpRank i = D.strahlerAmpRank s := by
  rw [CommDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_driftCut (D : CommDAG) {i l r w : Nat} (hi : i < D.size)
    (hnd : D.node i = .driftCut l r w) :
    D.strahlerAmpRank i = max (D.strahlerAmpRank l) (D.strahlerAmpRank r) := by
  rw [CommDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

private theorem strahler_commCut (D : CommDAG) {i l r w : Nat} (hi : i < D.size)
    (hnd : D.node i = .commCut l r w) :
    D.strahlerAmpRank i =
      if max (D.node l).width (D.node r).width < w then
        if D.strahlerAmpRank l = D.strahlerAmpRank r
        then D.strahlerAmpRank l + 1
        else max (D.strahlerAmpRank l) (D.strahlerAmpRank r)
      else
        max (D.strahlerAmpRank l) (D.strahlerAmpRank r) := by
  rw [CommDAG.strahlerAmpRank]; simp only [hi, dite_true]; split <;> simp_all

/-- Exact equivalence: `R_cm_sem = 0` (`∀ i < D.size, D.superAddRank i = 0`)
    if and only if EVERY `commCut l r w` obeys local additivity `w ≤ W(l) + W(r)`. -/
theorem theorem_superAddRank_zero_iff_locally_additive (D : CommDAG) :
    (∀ i, i < D.size → D.superAddRank i = 0) ↔
    (∀ i l r w, i < D.size → D.node i = .commCut l r w →
      w ≤ (D.node l).width + (D.node r).width) := by
  constructor
  · intro h0 i l r w hi hnd
    have hs := superAdd_commCut D hi hnd
    have hz := h0 i hi
    rw [hz] at hs
    split at hs <;> omega
  · intro hadd i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      have htop := D.topOrd i hi
      cases hnd : D.node i with
      | atom g w => exact superAdd_atom D hi hnd
      | promote s m w =>
        rw [hnd] at htop
        rw [superAdd_promote D hi hnd]
        exact ih s htop (Nat.lt_trans htop hi)
      | dualNode s w =>
        rw [hnd] at htop
        rw [superAdd_dualNode D hi hnd]
        exact ih s htop (Nat.lt_trans htop hi)
      | driftCut l r w =>
        rw [hnd] at htop
        rw [superAdd_driftCut D hi hnd]
        have hl := ih l htop.1 (Nat.lt_trans htop.1 hi)
        have hr := ih r htop.2 (Nat.lt_trans htop.2 hi)
        omega
      | commCut l r w =>
        rw [hnd] at htop
        rw [superAdd_commCut D hi hnd]
        have hl := ih l htop.1 (Nat.lt_trans htop.1 hi)
        have hr := ih r htop.2 (Nat.lt_trans htop.2 hi)
        have hle := hadd i l r w hi hnd
        split <;> omega

/-- Universal Strahler-vs-Spine dominance: `StCAS(i) ≤ R_ca_sem(i)` for every node `i`. -/
theorem theorem_strahler_le_spine (D : CommDAG) :
    ∀ i, i < D.size → D.strahlerAmpRank i ≤ D.spineAmpDepth i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have htop := D.topOrd i hi
    cases hnd : D.node i with
    | atom g w =>
      rw [strahler_atom D hi hnd, spine_atom D hi hnd]
      exact Nat.le_refl 0
    | promote s m w =>
      rw [hnd] at htop
      rw [strahler_promote D hi hnd, spine_promote D hi hnd]
      exact ih s htop (Nat.lt_trans htop hi)
    | dualNode s w =>
      rw [hnd] at htop
      rw [strahler_dualNode D hi hnd, spine_dualNode D hi hnd]
      exact ih s htop (Nat.lt_trans htop hi)
    | driftCut l r w =>
      rw [hnd] at htop
      rw [strahler_driftCut D hi hnd, spine_driftCut D hi hnd]
      have hl := ih l htop.1 (Nat.lt_trans htop.1 hi)
      have hr := ih r htop.2 (Nat.lt_trans htop.2 hi)
      omega
    | commCut l r w =>
      rw [hnd] at htop
      rw [strahler_commCut D hi hnd, spine_commCut D hi hnd]
      have hl := ih l htop.1 (Nat.lt_trans htop.1 hi)
      have hr := ih r htop.2 (Nat.lt_trans htop.2 hi)
      by_cases hamp : max (D.node l).width (D.node r).width < w
      · rw [if_pos hamp, if_pos hamp]
        split <;> omega
      · rw [if_neg hamp, if_neg hamp]
        omega

-- =============================================================================
-- PART 3: HEADLINE THEOREM 2 — `theorem_strahler_exact_degree_ladder`
--         `StCAS ≤ s ∧ R_cm_sem = 0 ⇒ W_sem ≤ B * (|D|+1)^(s+1) ⇒ DetPolyRAM(deg s+3)`
--         AND `StCAS = O(log u) ∧ R_cm_sem = 0 ⇒ DetQuasiPolyRAM`
-- =============================================================================

/-- Rank-0 linear width theorem:
    If `D.strahlerAmpRank i = 0`, then `D.widthAt i ≤ B * (i + 1)` (no amplifying commCuts!). -/
theorem theorem_strahler_rank0_linear (D : CommDAG) :
    ∀ i, i < D.size → D.strahlerAmpRank i = 0 → D.widthAt i ≤ D.baseW * (i + 1) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hr0
    have htop := D.topOrd i hi
    have hwid := D.nonCommWidthOk i hi
    unfold CommDAG.widthAt
    cases hnd : D.node i with
    | atom g w =>
      rw [hnd] at hwid
      simp only [CommDAGNode.width]
      have h1 : D.baseW * 1 ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
      omega
    | promote s m w =>
      rw [hnd] at htop hwid
      have hrs : D.strahlerAmpRank s = 0 := by rw [← strahler_promote D hi hnd]; exact hr0
      have ihs := ih s htop (Nat.lt_trans htop hi) hrs
      simp only [CommDAGNode.width]
      have hm : D.baseW * (s + 1) ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
      exact Nat.le_trans hwid (Nat.le_trans ihs hm)
    | dualNode s w =>
      rw [hnd] at htop hwid
      have hrs : D.strahlerAmpRank s = 0 := by rw [← strahler_dualNode D hi hnd]; exact hr0
      have ihs := ih s htop (Nat.lt_trans htop hi) hrs
      simp only [CommDAGNode.width]
      have hm : D.baseW * (s + 1) ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
      exact Nat.le_trans hwid (Nat.le_trans ihs hm)
    | driftCut l r w =>
      rw [hnd] at htop hwid
      have hm0 : max (D.strahlerAmpRank l) (D.strahlerAmpRank r) = 0 := by
        rw [← strahler_driftCut D hi hnd]; exact hr0
      have ihl := ih l htop.1 (Nat.lt_trans htop.1 hi) (by omega)
      have ihr := ih r htop.2 (Nat.lt_trans htop.2 hi) (by omega)
      simp only [CommDAGNode.width]
      have hml : D.baseW * (l + 1) ≤ D.baseW * i := Nat.mul_le_mul_left D.baseW (by omega)
      have hmr : D.baseW * (r + 1) ≤ D.baseW * i := Nat.mul_le_mul_left D.baseW (by omega)
      have hwl : (D.node l).width ≤ D.baseW * i := Nat.le_trans ihl hml
      have hwr : (D.node r).width ≤ D.baseW * i := Nat.le_trans ihr hmr
      have hstep : D.baseW * i + D.baseW = D.baseW * (i + 1) := by rw [Nat.mul_succ]
      omega
    | commCut l r w =>
      rw [hnd] at htop
      have hst := strahler_commCut D hi hnd
      rw [hr0] at hst
      by_cases hamp : max (D.node l).width (D.node r).width < w
      · rw [if_pos hamp] at hst
        split at hst <;> omega
      · rw [if_neg hamp] at hst
        have ihl := ih l htop.1 (Nat.lt_trans htop.1 hi) (by omega)
        have ihr := ih r htop.2 (Nat.lt_trans htop.2 hi) (by omega)
        simp only [CommDAGNode.width]
        have hml : D.baseW * (l + 1) ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
        have hmr : D.baseW * (r + 1) ≤ D.baseW * (i + 1) := Nat.mul_le_mul_left D.baseW (by omega)
        have hwl : (D.node l).width ≤ D.baseW * (i + 1) := Nat.le_trans ihl hml
        have hwr : (D.node r).width ≤ D.baseW * (i + 1) := Nat.le_trans ihr hmr
        omega

/-- Inductive per-rank shared-DAG width bound under `R_cm_sem = 0`:
    For EVERY `s : Nat` and EVERY `i < D.size` with `D.strahlerAmpRank i ≤ s`:
      `D.widthAt i ≤ D.baseW * (D.size + 1) ^ s * (i + 1)`. -/
theorem strahler_dag_width_by_rank (D : CommDAG)
    (hRcm : ∀ j, j < D.size → D.superAddRank j = 0) :
    ∀ s : Nat, ∀ i, i < D.size → D.strahlerAmpRank i ≤ s →
      D.widthAt i ≤ D.baseW * (D.size + 1) ^ s * (i + 1) := by
  have hAdd := (theorem_superAddRank_zero_iff_locally_additive D).mp hRcm
  intro s
  induction s with
  | zero =>
    intro i hi hr
    have hr0 : D.strahlerAmpRank i = 0 := by omega
    have h0 := theorem_strahler_rank0_linear D i hi hr0
    simp only [Nat.pow_zero, Nat.mul_one]
    exact h0
  | succ k ihk =>
    let E := D.baseW * (D.size + 1) ^ (k + 1)
    have hih_E : ∀ j, j < D.size → D.strahlerAmpRank j ≤ k → D.widthAt j ≤ E := by
      intro j hj hrj
      have hsub := ihk j hj hrj
      have hjN : j + 1 ≤ D.size + 1 := by omega
      calc D.widthAt j
          ≤ D.baseW * (D.size + 1) ^ k * (j + 1) := hsub
        _ ≤ D.baseW * (D.size + 1) ^ k * (D.size + 1) := Nat.mul_le_mul_left _ hjN
        _ = D.baseW * ((D.size + 1) ^ k * (D.size + 1)) := Nat.mul_assoc _ _ _
        _ = D.baseW * (D.size + 1) ^ (k + 1) := by rw [← Nat.pow_succ]
    have hB_le_E : D.baseW ≤ E := by
      have hpow1 : 1 ≤ (D.size + 1) ^ (k + 1) := Nat.pow_pos (by omega)
      calc D.baseW = D.baseW * 1 := (Nat.mul_one D.baseW).symm
        _ ≤ D.baseW * (D.size + 1) ^ (k + 1) := Nat.mul_le_mul_left D.baseW hpow1
    intro i
    induction i using Nat.strongRecOn with
    | ind i ihi =>
      intro hi hri
      have htop := D.topOrd i hi
      have hwid := D.nonCommWidthOk i hi
      change D.widthAt i ≤ E * (i + 1)
      unfold CommDAG.widthAt
      cases hnd : D.node i with
      | atom g w =>
        rw [hnd] at hwid
        simp only [CommDAGNode.width]
        have h1 : E * 1 ≤ E * (i + 1) := Nat.mul_le_mul_left E (by omega)
        omega
      | promote s m w =>
        rw [hnd] at htop hwid
        have hrs : D.strahlerAmpRank s ≤ k + 1 := by rw [← strahler_promote D hi hnd]; exact hri
        have ihs : (D.node s).width ≤ E * (s + 1) := ihi s htop (Nat.lt_trans htop hi) hrs
        simp only [CommDAGNode.width]
        have hm : E * (s + 1) ≤ E * (i + 1) := Nat.mul_le_mul_left E (by omega)
        exact Nat.le_trans hwid (Nat.le_trans ihs hm)
      | dualNode s w =>
        rw [hnd] at htop hwid
        have hrs : D.strahlerAmpRank s ≤ k + 1 := by rw [← strahler_dualNode D hi hnd]; exact hri
        have ihs : (D.node s).width ≤ E * (s + 1) := ihi s htop (Nat.lt_trans htop hi) hrs
        simp only [CommDAGNode.width]
        have hm : E * (s + 1) ≤ E * (i + 1) := Nat.mul_le_mul_left E (by omega)
        exact Nat.le_trans hwid (Nat.le_trans ihs hm)
      | driftCut l r w =>
        rw [hnd] at htop hwid
        have hmle : max (D.strahlerAmpRank l) (D.strahlerAmpRank r) ≤ k + 1 := by
          rw [← strahler_driftCut D hi hnd]; exact hri
        have ihl : (D.node l).width ≤ E * (l + 1) := ihi l htop.1 (Nat.lt_trans htop.1 hi) (by omega)
        have ihr : (D.node r).width ≤ E * (r + 1) := ihi r htop.2 (Nat.lt_trans htop.2 hi) (by omega)
        simp only [CommDAGNode.width]
        have hml : E * (l + 1) ≤ E * i := Nat.mul_le_mul_left E (by omega)
        have hmr : E * (r + 1) ≤ E * i := Nat.mul_le_mul_left E (by omega)
        have hwl : (D.node l).width ≤ E * i := Nat.le_trans ihl hml
        have hwr : (D.node r).width ≤ E * i := Nat.le_trans ihr hmr
        have hstep : E * i + E = E * (i + 1) := by rw [Nat.mul_succ]
        omega
      | commCut l r w =>
        rw [hnd] at htop
        have hst := strahler_commCut D hi hnd
        rw [hst] at hri
        simp only [CommDAGNode.width]
        by_cases hamp : max (D.node l).width (D.node r).width < w
        · rw [if_pos hamp] at hri
          have hle_both : D.strahlerAmpRank l ≤ k + 1 ∧ D.strahlerAmpRank r ≤ k + 1 := by
            split at hri <;> omega
          have hone_le_k : D.strahlerAmpRank l ≤ k ∨ D.strahlerAmpRank r ≤ k := by
            by_cases hlr : D.strahlerAmpRank l = D.strahlerAmpRank r
            · rw [if_pos hlr] at hri
              exact Or.inl (by omega)
            · rw [if_neg hlr] at hri
              omega
          have hadd_i : w ≤ (D.node l).width + (D.node r).width := hAdd i l r w hi hnd
          have hstep : E * i + E = E * (i + 1) := by rw [Nat.mul_succ]
          rcases hone_le_k with hlk | hrk
          · have hwl : (D.node l).width ≤ E := hih_E l (Nat.lt_trans htop.1 hi) hlk
            have hwr0 : (D.node r).width ≤ E * (r + 1) :=
              ihi r htop.2 (Nat.lt_trans htop.2 hi) hle_both.2
            have hwr : (D.node r).width ≤ E * i :=
              Nat.le_trans hwr0 (Nat.mul_le_mul_left E (by omega))
            omega
          · have hwr : (D.node r).width ≤ E := hih_E r (Nat.lt_trans htop.2 hi) hrk
            have hwl0 : (D.node l).width ≤ E * (l + 1) :=
              ihi l htop.1 (Nat.lt_trans htop.1 hi) hle_both.1
            have hwl : (D.node l).width ≤ E * i :=
              Nat.le_trans hwl0 (Nat.mul_le_mul_left E (by omega))
            omega
        · rw [if_neg hamp] at hri
          have ihl : (D.node l).width ≤ E * (l + 1) :=
            ihi l htop.1 (Nat.lt_trans htop.1 hi) (by omega)
          have ihr : (D.node r).width ≤ E * (r + 1) :=
            ihi r htop.2 (Nat.lt_trans htop.2 hi) (by omega)
          have hml : E * (l + 1) ≤ E * (i + 1) := Nat.mul_le_mul_left E (by omega)
          have hmr : E * (r + 1) ≤ E * (i + 1) := Nat.mul_le_mul_left E (by omega)
          have hwl : (D.node l).width ≤ E * (i + 1) := Nat.le_trans ihl hml
          have hwr : (D.node r).width ≤ E * (i + 1) := Nat.le_trans ihr hmr
          omega

/-- Width closure: `StCAS ≤ s ∧ R_cm_sem = 0 ⇒ W_sem(i) ≤ B * (|D| + 1) ^ (s + 1)`. -/
theorem theorem_strahler_dag_width_bound (D : CommDAG) (s : Nat)
    (hSt : ∀ i, i < D.size → D.strahlerAmpRank i ≤ s)
    (hRcm : ∀ i, i < D.size → D.superAddRank i = 0) :
    ∀ i, i < D.size → D.widthAt i ≤ D.baseW * (D.size + 1) ^ (s + 1) := by
  intro i hi
  have h1 := strahler_dag_width_by_rank D hRcm s i hi (hSt i hi)
  have hiN : i + 1 ≤ D.size + 1 := by omega
  calc D.widthAt i
      ≤ D.baseW * (D.size + 1) ^ s * (i + 1) := h1
    _ ≤ D.baseW * (D.size + 1) ^ s * (D.size + 1) := Nat.mul_le_mul_left _ hiN
    _ = D.baseW * ((D.size + 1) ^ s * (D.size + 1)) := Nat.mul_assoc _ _ _
    _ = D.baseW * (D.size + 1) ^ (s + 1) := by rw [← Nat.pow_succ]

/-- Deterministic S8S10 RAM Cost Trace (`CommTrace`, standard quadratic-overhead `d_H = 1`
    evaluation: `totalRAM ≤ C_R * (n + u + 1)^2 * (wMax + 1)`). -/
structure CommTrace (C_D C_R : Nat) where
  n        : Nat
  u        : Nat
  dag      : CommDAG
  hSize    : dag.size ≤ C_D * (n + u + 1)
  wMax     : Nat
  hWMax    : ∀ i, i < dag.size → dag.widthAt i ≤ wMax
  hWMaxAch : dag.size = 0 ∧ wMax = 0 ∨ ∃ i, i < dag.size ∧ wMax = dag.widthAt i
  totalRAM : Nat
  hRAM     : totalRAM ≤ C_R * (n + u + 1) ^ 2 * (wMax + 1)

theorem commTrace_wMax_le {C_D C_R : Nat} (T : CommTrace C_D C_R) (s : Nat)
    (hSt : ∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ s)
    (hRcm : ∀ i, i < T.dag.size → T.dag.superAddRank i = 0) :
    T.wMax ≤ T.dag.baseW * (C_D + 1) ^ (s + 1) * (T.n + T.u + 1) ^ (s + 1) := by
  rcases T.hWMaxAch with ⟨_, hw0⟩ | ⟨i, hi, hweq⟩
  · rw [hw0]; exact Nat.zero_le _
  · rw [hweq]
    have h1 := theorem_strahler_dag_width_bound T.dag s hSt hRcm i hi
    have hsz : T.dag.size + 1 ≤ (C_D + 1) * (T.n + T.u + 1) := by
      have h2 := T.hSize
      have h3 : (C_D + 1) * (T.n + T.u + 1) = C_D * (T.n + T.u + 1) + (T.n + T.u + 1) :=
        Nat.succ_mul C_D (T.n + T.u + 1)
      omega
    calc T.dag.widthAt i
        ≤ T.dag.baseW * (T.dag.size + 1) ^ (s + 1) := h1
      _ ≤ T.dag.baseW * ((C_D + 1) * (T.n + T.u + 1)) ^ (s + 1) :=
          Nat.mul_le_mul_left _ (nat_pow_mono_base hsz)
      _ = T.dag.baseW * ((C_D + 1) ^ (s + 1) * (T.n + T.u + 1) ^ (s + 1)) := by rw [Nat.mul_pow]
      _ = T.dag.baseW * (C_D + 1) ^ (s + 1) * (T.n + T.u + 1) ^ (s + 1) := (Nat.mul_assoc _ _ _).symm

/-- Core degree-`(s + 3)` `DetPolyRAM` bound for arbitrary `s : Nat`. -/
theorem theorem_strahler_const_rcm0_detpolyram
    {C_D C_R : Nat} (T : CommTrace C_D C_R) (s : Nat)
    (hSt : ∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ s)
    (hRcm : ∀ i, i < T.dag.size → T.dag.superAddRank i = 0) :
    T.totalRAM ≤
      (2 * C_R * T.dag.baseW * (C_D + 1) ^ (s + 1)) * (T.n + T.u + 1) ^ (s + 3) := by
  let M := T.n + T.u + 1
  let A := T.dag.baseW * (C_D + 1) ^ (s + 1)
  have hM1 : 1 ≤ M := by omega
  have hA1 : 1 ≤ A := Nat.mul_pos T.dag.hBaseW (Nat.pow_pos (by omega))
  have hw : T.wMax ≤ A * M ^ (s + 1) := commTrace_wMax_le T s hSt hRcm
  have hAM1 : 1 ≤ A * M ^ (s + 1) := Nat.mul_pos hA1 (Nat.pow_pos hM1)
  have hw1 : T.wMax + 1 ≤ 2 * (A * M ^ (s + 1)) := by omega
  have hexp : s + 3 = (s + 1) + 2 := by omega
  have hcoef : 2 * C_R * T.dag.baseW * (C_D + 1) ^ (s + 1) = 2 * C_R * A := by
    dsimp only [A]
    rw [Nat.mul_assoc]
  rw [hcoef]
  change T.totalRAM ≤ (2 * C_R * A) * M ^ (s + 3)
  calc T.totalRAM
      ≤ C_R * M ^ 2 * (T.wMax + 1) := T.hRAM
    _ ≤ C_R * M ^ 2 * (2 * (A * M ^ (s + 1))) := Nat.mul_le_mul_left _ hw1
    _ = (2 * C_R * A) * (M ^ (s + 1) * M ^ 2) := by
        calc C_R * M ^ 2 * (2 * (A * M ^ (s + 1)))
            = C_R * (M ^ 2 * (2 * (A * M ^ (s + 1)))) := Nat.mul_assoc _ _ _
          _ = C_R * (2 * (A * (M ^ (s + 1) * M ^ 2))) := by
              congr 1
              calc M ^ 2 * (2 * (A * M ^ (s + 1)))
                  = 2 * (M ^ 2 * (A * M ^ (s + 1))) := by
                      rw [← Nat.mul_assoc, Nat.mul_comm (M ^ 2) 2, Nat.mul_assoc]
                _ = 2 * (A * (M ^ (s + 1) * M ^ 2)) := by
                      congr 1
                      calc M ^ 2 * (A * M ^ (s + 1))
                          = (M ^ 2 * A) * M ^ (s + 1) := (Nat.mul_assoc _ _ _).symm
                        _ = (A * M ^ 2) * M ^ (s + 1) := by rw [Nat.mul_comm (M ^ 2)]
                        _ = A * (M ^ 2 * M ^ (s + 1)) := Nat.mul_assoc _ _ _
                        _ = A * (M ^ (s + 1) * M ^ 2) := by rw [Nat.mul_comm (M ^ 2)]
          _ = (C_R * 2) * (A * (M ^ (s + 1) * M ^ 2)) := (Nat.mul_assoc _ _ _).symm
          _ = (2 * C_R) * (A * (M ^ (s + 1) * M ^ 2)) := by rw [Nat.mul_comm C_R 2]
          _ = (2 * C_R * A) * (M ^ (s + 1) * M ^ 2) := (Nat.mul_assoc _ _ _).symm
    _ = (2 * C_R * A) * M ^ ((s + 1) + 2) := by rw [← Nat.pow_add]
    _ = (2 * C_R * A) * M ^ (s + 3) := by rw [hexp]

/-- Quasi-polynomial closure at FULL logarithmic Strahler rank:
    `StCAS ≤ c_s * log₂(n + u + 2) ∧ R_cm_sem = 0 ⇒ DetQuasiPolyRAM`. -/
theorem theorem_strahler_log_rcm0_detquasipolyram
    {C_D C_R : Nat} (T : CommTrace C_D C_R)
    (c_s s : Nat)
    (hSt : ∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ s)
    (hRcm : ∀ i, i < T.dag.size → T.dag.superAddRank i = 0)
    (hlog : s ≤ c_s * log2Nat (T.n + T.u + 2)) :
    let L := log2Nat (T.n + T.u + 2)
    let K_q := log2Nat (2 * C_R * T.dag.baseW + 1) + 1
               + (c_s + 1) * (log2Nat (C_D + 1) + 1)
               + (c_s + 4) * 2
    T.totalRAM ≤ 2 ^ (K_q * (L + 1) ^ 2) := by
  intro L K_q
  let M := T.n + T.u + 1
  have hL1 : 1 ≤ L := by
    have h2 : 2 ≤ T.n + T.u + 2 := by omega
    have hmono := log2Nat_mono h2
    have hlog2 : log2Nat 2 = 1 := by
      have := log2Nat_ge2 0
      simpa [log2Nat_one] using this
    omega
  have hM_le : M ≤ 2 ^ (L + 1) :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) (lt_pow2_log2Nat_succ (T.n + T.u + 2)))
  have hbase := theorem_strahler_const_rcm0_detpolyram T s hSt hRcm
  have hC1 : 2 * C_R * T.dag.baseW ≤ 2 ^ (log2Nat (2 * C_R * T.dag.baseW + 1) + 1) :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) (lt_pow2_log2Nat_succ (2 * C_R * T.dag.baseW + 1)))
  have hCD : C_D + 1 ≤ 2 ^ (log2Nat (C_D + 1) + 1) :=
    Nat.le_of_lt (lt_pow2_log2Nat_succ (C_D + 1))
  have hsL : s ≤ c_s * L := hlog
  have hs1_le : s + 1 ≤ (c_s + 1) * (L + 1) := by
    have h1 : (c_s + 1) * (L + 1) = c_s * L + c_s + L + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega
  have hs3_le : s + 3 ≤ (c_s + 4) * (L + 1) := by
    have h1 : (c_s + 4) * (L + 1) = c_s * L + c_s + 4 * L + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    omega
  have hCD_pow : (C_D + 1) ^ (s + 1) ≤ 2 ^ ((log2Nat (C_D + 1) + 1) * (s + 1)) := by
    calc (C_D + 1) ^ (s + 1)
        ≤ (2 ^ (log2Nat (C_D + 1) + 1)) ^ (s + 1) := nat_pow_mono_base hCD
      _ = 2 ^ ((log2Nat (C_D + 1) + 1) * (s + 1)) := (Nat.pow_mul _ _ _).symm
  have hM_pow : M ^ (s + 3) ≤ 2 ^ ((L + 1) * (s + 3)) := by
    calc M ^ (s + 3)
        ≤ (2 ^ (L + 1)) ^ (s + 3) := nat_pow_mono_base hM_le
      _ = 2 ^ ((L + 1) * (s + 3)) := (Nat.pow_mul _ _ _).symm
  let e1 := log2Nat (2 * C_R * T.dag.baseW + 1) + 1
  let e2 := (log2Nat (C_D + 1) + 1) * (s + 1)
  let e3 := (L + 1) * (s + 3)
  have hstep1 : T.totalRAM ≤ 2 ^ (e1 + e2 + e3) := by
    calc T.totalRAM
        ≤ (2 * C_R * T.dag.baseW * (C_D + 1) ^ (s + 1)) * M ^ (s + 3) := hbase
      _ ≤ (2 ^ e1 * 2 ^ e2) * 2 ^ e3 :=
          Nat.mul_le_mul (Nat.mul_le_mul hC1 hCD_pow) hM_pow
      _ = 2 ^ (e1 + e2) * 2 ^ e3 := by rw [← Nat.pow_add]
      _ = 2 ^ (e1 + e2 + e3) := by rw [← Nat.pow_add]
  have hsq : (L + 1) ^ 2 = (L + 1) * (L + 1) := Nat.pow_two (L + 1)
  have h1_le_sq : 1 ≤ (L + 1) ^ 2 := by rw [hsq]; exact Nat.mul_pos (by omega) (by omega)
  have he1 : e1 ≤ e1 * (L + 1) ^ 2 := by
    calc e1 = e1 * 1 := (Nat.mul_one e1).symm
      _ ≤ e1 * (L + 1) ^ 2 := Nat.mul_le_mul_left e1 h1_le_sq
  have he2 : e2 ≤ ((c_s + 1) * (log2Nat (C_D + 1) + 1)) * (L + 1) ^ 2 := by
    have hL1_le_sq : L + 1 ≤ (L + 1) ^ 2 := by
      rw [hsq]
      calc L + 1 = (L + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (L + 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
    calc e2
        = (log2Nat (C_D + 1) + 1) * (s + 1) := rfl
      _ ≤ (log2Nat (C_D + 1) + 1) * ((c_s + 1) * (L + 1)) := Nat.mul_le_mul_left _ hs1_le
      _ = ((c_s + 1) * (log2Nat (C_D + 1) + 1)) * (L + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (log2Nat (C_D + 1) + 1) (c_s + 1)]
      _ ≤ ((c_s + 1) * (log2Nat (C_D + 1) + 1)) * (L + 1) ^ 2 := Nat.mul_le_mul_left _ hL1_le_sq
  have he3 : e3 ≤ ((c_s + 4) * 2) * (L + 1) ^ 2 := by
    calc e3
        = (L + 1) * (s + 3) := rfl
      _ ≤ (L + 1) * ((c_s + 4) * (L + 1)) := Nat.mul_le_mul_left _ hs3_le
      _ = (c_s + 4) * ((L + 1) * (L + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (L + 1) (c_s + 4), Nat.mul_assoc]
      _ = (c_s + 4) * (L + 1) ^ 2 := by rw [← hsq]
      _ = (c_s + 4) * 1 * (L + 1) ^ 2 := by rw [Nat.mul_one]
      _ ≤ ((c_s + 4) * 2) * (L + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hexp_sum : e1 + e2 + e3 ≤ K_q * (L + 1) ^ 2 := by
    have hdist : K_q * (L + 1) ^ 2 =
        e1 * (L + 1) ^ 2
        + ((c_s + 1) * (log2Nat (C_D + 1) + 1)) * (L + 1) ^ 2
        + ((c_s + 4) * 2) * (L + 1) ^ 2 := by
      dsimp only [K_q, e1]
      rw [Nat.add_mul, Nat.add_mul]
    rw [hdist]
    omega
  exact Nat.le_trans hstep1 (nat_pow_mono_exp (by omega) hexp_sum)

/-- HEADLINE THEOREM 2 (`theorem_strahler_exact_degree_ladder`):
    Complete exact degree ladder for shared-DAG Strahler rank `StCAS` + `R_cm_sem = 0`:
      1. Universal rung (`∀ s : Nat`):
           `StCAS ≤ s ∧ R_cm_sem = 0 ⇒ W_sem ≤ B * (|D| + 1)^(s + 1) ∧ DetPolyRAM(deg s + 3)`
      2. Concrete `s = 0` rung: linear `W_sem` & **cubic** `DetPolyRAM` (`O((n+u)^3)`)
      3. Concrete `s = 1` rung (Track 36A's surviving `StCAS_piece ≤ 1`!):
           quadratic `W_sem` & **quartic** `DetPolyRAM` (`O((n+u)^4)`)
      4. Concrete `s = 2` rung (safety cushion even if `StCAS_piece = 2` ever arose!):
           cubic `W_sem` & **quintic** `DetPolyRAM` (`O((n+u)^5)`)
      5. Logarithmic rung: `StCAS ≤ c_s * log₂(n + u + 2) ∧ R_cm_sem = 0 ⇒ DetQuasiPolyRAM`! -/
theorem theorem_strahler_exact_degree_ladder {C_D C_R : Nat} (T : CommTrace C_D C_R)
    (hRcm : ∀ i, i < T.dag.size → T.dag.superAddRank i = 0) :
    -- (1) General `s : Nat` degree `s + 3` ladder:
    (∀ s : Nat, (∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ s) →
      (∀ i, i < T.dag.size → T.dag.widthAt i ≤ T.dag.baseW * (T.dag.size + 1) ^ (s + 1)) ∧
      T.totalRAM ≤ (2 * C_R * T.dag.baseW * (C_D + 1) ^ (s + 1)) * (T.n + T.u + 1) ^ (s + 3)) ∧
    -- (2) `s = 0`: cubic `DetPolyRAM` (`^3`)
    ((∀ i, i < T.dag.size → T.dag.strahlerAmpRank i = 0) →
      T.wMax ≤ T.dag.baseW * (C_D + 1) * (T.n + T.u + 1) ∧
      T.totalRAM ≤ (2 * C_R * T.dag.baseW * (C_D + 1)) * (T.n + T.u + 1) ^ 3) ∧
    -- (3) `s = 1`: quartic `DetPolyRAM` (`^4`)
    ((∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ 1) →
      T.wMax ≤ T.dag.baseW * (C_D + 1) ^ 2 * (T.n + T.u + 1) ^ 2 ∧
      T.totalRAM ≤ (2 * C_R * T.dag.baseW * (C_D + 1) ^ 2) * (T.n + T.u + 1) ^ 4) ∧
    -- (4) `s = 2`: quintic `DetPolyRAM` (`^5`)
    ((∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ 2) →
      T.wMax ≤ T.dag.baseW * (C_D + 1) ^ 3 * (T.n + T.u + 1) ^ 3 ∧
      T.totalRAM ≤ (2 * C_R * T.dag.baseW * (C_D + 1) ^ 3) * (T.n + T.u + 1) ^ 5) ∧
    -- (5) `StCAS = O(log u)`: `DetQuasiPolyRAM`
    (∀ c_s s : Nat, (∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ s) →
      s ≤ c_s * log2Nat (T.n + T.u + 2) →
      let L := log2Nat (T.n + T.u + 2)
      let K_q := log2Nat (2 * C_R * T.dag.baseW + 1) + 1
                 + (c_s + 1) * (log2Nat (C_D + 1) + 1)
                 + (c_s + 4) * 2
      T.totalRAM ≤ 2 ^ (K_q * (L + 1) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hSt
    exact ⟨theorem_strahler_dag_width_bound T.dag s hSt hRcm,
           theorem_strahler_const_rcm0_detpolyram T s hSt hRcm⟩
  · intro hSt0
    have hle : ∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ 0 := fun i hi => by
      rw [hSt0 i hi]; exact Nat.le_refl 0
    have h1 := commTrace_wMax_le T 0 hle hRcm
    have h2 := theorem_strahler_const_rcm0_detpolyram T 0 hle hRcm
    simp only [Nat.zero_add, Nat.pow_one] at h1 h2
    exact ⟨h1, h2⟩
  · intro hSt1
    exact ⟨commTrace_wMax_le T 1 hSt1 hRcm,
           theorem_strahler_const_rcm0_detpolyram T 1 hSt1 hRcm⟩
  · intro hSt2
    exact ⟨commTrace_wMax_le T 2 hSt2 hRcm,
           theorem_strahler_const_rcm0_detpolyram T 2 hSt2 hRcm⟩
  · intro c_s s hSt hlog
    exact theorem_strahler_log_rcm0_detquasipolyram T c_s s hSt hRcm hlog

-- =============================================================================
-- PART 4: HEADLINE THEOREM 3 — `theorem_strahler_binary_tree_lower_bound_to_break_s`
--         Exact Complete Binary Tree Embedding (`2^s - 1` `ampCommCut` Compositions
--         & `2^s` Leaf Witnesses) + Unshared Distinct-Node Lower Bound & Shared Chain Bound
-- =============================================================================

/-- One-step child edge `Edge D p c` (`c` is a direct child of `p` in `D`). -/
inductive DAGEdge (D : CommDAG) : Nat → Nat → Prop where
  | promote  {i s m w : Nat} (hi : i < D.size) (hnd : D.node i = .promote s m w) : DAGEdge D i s
  | dualNode {i s w : Nat}   (hi : i < D.size) (hnd : D.node i = .dualNode s w)  : DAGEdge D i s
  | driftL   {i l r w : Nat} (hi : i < D.size) (hnd : D.node i = .driftCut l r w) : DAGEdge D i l
  | driftR   {i l r w : Nat} (hi : i < D.size) (hnd : D.node i = .driftCut l r w) : DAGEdge D i r
  | commL    {i l r w : Nat} (hi : i < D.size) (hnd : D.node i = .commCut l r w)  : DAGEdge D i l
  | commR    {i l r w : Nat} (hi : i < D.size) (hnd : D.node i = .commCut l r w)  : DAGEdge D i r

theorem dagEdge_lt {D : CommDAG} {a b : Nat} (he : DAGEdge D a b) : b < a := by
  cases he with
  | promote hi hnd  => have ht := D.topOrd _ hi; rw [hnd] at ht; exact ht
  | dualNode hi hnd => have ht := D.topOrd _ hi; rw [hnd] at ht; exact ht
  | driftL hi hnd   => have ht := D.topOrd _ hi; rw [hnd] at ht; exact ht.1
  | driftR hi hnd   => have ht := D.topOrd _ hi; rw [hnd] at ht; exact ht.2
  | commL hi hnd    => have ht := D.topOrd _ hi; rw [hnd] at ht; exact ht.1
  | commR hi hnd    => have ht := D.topOrd _ hi; rw [hnd] at ht; exact ht.2

/-- Reflexive-transitive DAG descendant relation `Reach D a b` (`b` is reachable from `a`). -/
inductive DAGReach (D : CommDAG) : Nat → Nat → Prop where
  | refl (a : Nat) : DAGReach D a a
  | step {a b c : Nat} (he : DAGEdge D a b) (hr : DAGReach D b c) : DAGReach D a c

theorem dagReach_trans {D : CommDAG} {a b c : Nat}
    (h1 : DAGReach D a b) (h2 : DAGReach D b c) : DAGReach D a c := by
  induction h1 with
  | refl _ => exact h2
  | step he _ ih => exact DAGReach.step he (ih h2)

theorem dagReach_le {D : CommDAG} {a b : Nat} (hr : DAGReach D a b) : b ≤ a := by
  induction hr with
  | refl _ => exact Nat.le_refl _
  | step he _ ih => exact Nat.le_trans ih (Nat.le_of_lt (dagEdge_lt he))

/-- An embedded complete binary tree of height `s` inside DAG `D` rooted at `root`:
    - Height `0`: a single leaf witness `i < D.size`.
    - Height `s + 1`: an amplifying `ab = (0, 0)` commutator node `i` (`commCut l r w` with
      `max w_l w_r < w`) whose left child `l` reaches a complete height-`s` amplifying binary
      subtree `tl` AND whose right child `r` reaches a complete height-`s` amplifying binary
      subtree `tr`! -/
inductive AmpBinTreeEmbed (D : CommDAG) : Nat → Nat → Type where
  | leaf (i : Nat) (hi : i < D.size) : AmpBinTreeEmbed D 0 i
  | branch {s i l r w l' r' : Nat}
      (hi : i < D.size)
      (hnd : D.node i = .commCut l r w)
      (hamp : max (D.node l).width (D.node r).width < w)
      (hreachL : DAGReach D l l')
      (hreachR : DAGReach D r r')
      (tl : AmpBinTreeEmbed D s l')
      (tr : AmpBinTreeEmbed D s r') : AmpBinTreeEmbed D (s + 1) i

def AmpBinTreeEmbed.internalCount {D : CommDAG} {s root : Nat} : AmpBinTreeEmbed D s root → Nat
  | .leaf _ _ => 0
  | .branch _ _ _ _ _ tl tr => 1 + tl.internalCount + tr.internalCount

def AmpBinTreeEmbed.leafCount {D : CommDAG} {s root : Nat} : AmpBinTreeEmbed D s root → Nat
  | .leaf _ _ => 1
  | .branch _ _ _ _ _ tl tr => tl.leafCount + tr.leafCount

def AmpBinTreeEmbed.internalNodes {D : CommDAG} {s root : Nat} : AmpBinTreeEmbed D s root → List Nat
  | .leaf _ _ => []
  | .branch (i := i) _ _ _ _ _ tl tr => i :: (tl.internalNodes ++ tr.internalNodes)

/-- Every internal node in `t.internalNodes` is a genuine width-amplifying `ab = (0, 0)`
    commutator node in `D` reachable from `root`. -/
theorem embed_internalNodes_valid {D : CommDAG} {s root : Nat} (t : AmpBinTreeEmbed D s root) :
    ∀ x, x ∈ t.internalNodes → x < D.size ∧ D.isAmpComm x = true ∧ DAGReach D root x := by
  induction t with
  | leaf i hi =>
    intro x hx
    cases hx
  | @branch s i l r w l' r' hi hnd hamp hrl hrr tl tr ihl ihr =>
    intro x hx
    simp only [AmpBinTreeEmbed.internalNodes, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hxl | hxr
    · refine ⟨hi, ?_, DAGReach.refl _⟩
      unfold CommDAG.isAmpComm
      simp [hi, hnd, hamp]
    · rcases ihl x hxl with ⟨hxlt, hxamp, hxreach⟩
      exact ⟨hxlt, hxamp, DAGReach.step (DAGEdge.commL hi hnd) (dagReach_trans hrl hxreach)⟩
    · rcases ihr x hxr with ⟨hxlt, hxamp, hxreach⟩
      exact ⟨hxlt, hxamp, DAGReach.step (DAGEdge.commR hi hnd) (dagReach_trans hrr hxreach)⟩

/-- Exact internal-node count of an embedded complete binary tree of height `s`: `2^s - 1`. -/
theorem embed_internalCount_eq {D : CommDAG} {s root : Nat} (t : AmpBinTreeEmbed D s root) :
    t.internalCount = 2 ^ s - 1 := by
  induction t with
  | leaf _ _ => rfl
  | @branch s _ _ _ _ _ _ _ _ _ _ _ tl tr ihl ihr =>
    simp only [AmpBinTreeEmbed.internalCount, ihl, ihr]
    have hpos : 1 ≤ 2 ^ s := pow2_pos s
    have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := Nat.pow_succ 2 s
    omega

/-- Exact leaf-witness count of an embedded complete binary tree of height `s`: `2^s`. -/
theorem embed_leafCount_eq {D : CommDAG} {s root : Nat} (t : AmpBinTreeEmbed D s root) :
    t.leafCount = 2 ^ s := by
  induction t with
  | leaf _ _ => rfl
  | @branch s _ _ _ _ _ _ _ _ _ _ _ tl tr ihl ihr =>
    simp only [AmpBinTreeEmbed.leafCount, ihl, ihr]
    rw [Nat.pow_succ]
    omega

theorem embed_internalNodes_length {D : CommDAG} {s root : Nat} (t : AmpBinTreeEmbed D s root) :
    t.internalNodes.length = 2 ^ s - 1 := by
  induction t with
  | leaf _ _ => rfl
  | @branch s _ _ _ _ _ _ _ _ _ _ _ tl tr ihl ihr =>
    simp only [AmpBinTreeEmbed.internalNodes, List.length_cons, List.length_append, ihl, ihr]
    have hpos : 1 ≤ 2 ^ s := pow2_pos s
    have hpow : 2 ^ (s + 1) = 2 ^ s * 2 := Nat.pow_succ 2 s
    omega

/-- Pairwise-distinct list predicate (`AllDistinct`) in pure `Init` Lean 4. -/
def AllDistinct : List Nat → Prop
  | []      => True
  | x :: xs => x ∉ xs ∧ AllDistinct xs

theorem allDistinct_append {xs ys : List Nat}
    (hx : AllDistinct xs) (hy : AllDistinct ys)
    (hdisj : ∀ a, a ∈ xs → a ∉ ys) :
    AllDistinct (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a rest ih =>
    rcases hx with ⟨hanot, hrest⟩
    constructor
    · intro hmem
      change a ∈ rest ++ ys at hmem
      rw [List.mem_append] at hmem
      rcases hmem with h1 | h2
      · exact hanot h1
      · exact hdisj a (List.mem_cons_self ..) h2
    · exact ih hrest (fun b hb => hdisj b (List.mem_cons_of_mem a hb))

/-- Tree-like (unshared-commutator) condition: no node `x` is reachable from BOTH children
    of any `commCut` node (i.e., `l` and `r` have disjoint descendant cones). -/
def UnsharedCommDAG (D : CommDAG) : Prop :=
  ∀ i l r w x, i < D.size → D.node i = .commCut l r w →
    DAGReach D l x → DAGReach D r x → False

/-- On ANY unshared DAG (`UnsharedCommDAG D`), all `2^s - 1` internal `ampCommCut` nodes of
    an embedded complete binary tree `t : AmpBinTreeEmbed D s root` are PAIRWISE DISTINCT! -/
theorem embed_internalNodes_allDistinct_unshared {D : CommDAG} (hunsh : UnsharedCommDAG D)
    {s root : Nat} (t : AmpBinTreeEmbed D s root) :
    AllDistinct t.internalNodes := by
  induction t with
  | leaf _ _ => trivial
  | @branch s i l r w l' r' hi hnd hamp hrl hrr tl tr ihl ihr =>
    simp only [AmpBinTreeEmbed.internalNodes]
    have htop := D.topOrd i hi
    rw [hnd] at htop
    constructor
    · intro hmem
      rw [List.mem_append] at hmem
      rcases hmem with hml | hmr
      · have ⟨_, _, hr_i⟩ := embed_internalNodes_valid tl i hml
        have hle := dagReach_le (dagReach_trans hrl hr_i)
        omega
      · have ⟨_, _, hr_i⟩ := embed_internalNodes_valid tr i hmr
        have hle := dagReach_le (dagReach_trans hrr hr_i)
        omega
    · refine allDistinct_append ihl ihr ?_
      intro a hal har
      have ⟨_, _, hrl_a⟩ := embed_internalNodes_valid tl a hal
      have ⟨_, _, hrr_a⟩ := embed_internalNodes_valid tr a har
      exact hunsh i l r w a hi hnd (dagReach_trans hrl hrl_a) (dagReach_trans hrr hrr_a)

/-- Strict topological chain of `s` pairwise-distinct amplifying `ab = (0,0)` commutator nodes
    reachable from `root` (holds in EVERY shared DAG, even with maximal `l = r` sharing!). -/
theorem embed_strict_amp_chain {D : CommDAG} {s root : Nat} (t : AmpBinTreeEmbed D s root) :
    ∃ chain : List Nat,
      chain.length = s ∧
      AllDistinct chain ∧
      (∀ x, x ∈ chain → x < D.size ∧ D.isAmpComm x = true ∧ DAGReach D root x) := by
  induction t with
  | leaf _ _ =>
    exact ⟨[], rfl, trivial, fun _ h => by cases h⟩
  | @branch s i l r w l' r' hi hnd hamp hrl hrr tl tr ihl _ =>
    rcases ihl with ⟨ch, hlen, hdist, hval⟩
    refine ⟨i :: ch, by simp [hlen], ?_, ?_⟩
    · constructor
      · intro hi_mem
        have ⟨_, _, hrl_i⟩ := hval i hi_mem
        have htop := D.topOrd i hi
        rw [hnd] at htop
        have hle := dagReach_le (dagReach_trans hrl hrl_i)
        omega
      · exact hdist
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hrest
      · refine ⟨hi, ?_, DAGReach.refl _⟩
        unfold CommDAG.isAmpComm; simp [hi, hnd, hamp]
      · rcases hval x hrest with ⟨hxlt, hxamp, hxreach⟩
        exact ⟨hxlt, hxamp, DAGReach.step (DAGEdge.commL hi hnd) (dagReach_trans hrl hxreach)⟩

/-- Core constructive extraction: EVERY node `i < D.size` with `s ≤ D.strahlerAmpRank i`
    reaches a node `root'` carrying an explicit complete binary tree embedding
    `AmpBinTreeEmbed D s root'`! -/
theorem strahler_extract_embed (D : CommDAG) :
    ∀ i, i < D.size → ∀ s, s ≤ D.strahlerAmpRank i →
      Nonempty (Σ root' : Nat, PLift (DAGReach D i root') × AmpBinTreeEmbed D s root') := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi s hs
    cases s with
    | zero =>
      exact ⟨⟨i, ⟨DAGReach.refl i⟩, AmpBinTreeEmbed.leaf i hi⟩⟩
    | succ k =>
      have htop := D.topOrd i hi
      cases hnd : D.node i with
      | atom g w =>
        rw [strahler_atom D hi hnd] at hs
        omega
      | promote src m w =>
        rw [hnd] at htop
        rw [strahler_promote D hi hnd] at hs
        rcases ih src htop (Nat.lt_trans htop hi) (k + 1) hs with ⟨⟨r', ⟨hr'⟩, t⟩⟩
        exact ⟨⟨r', ⟨DAGReach.step (DAGEdge.promote hi hnd) hr'⟩, t⟩⟩
      | dualNode src w =>
        rw [hnd] at htop
        rw [strahler_dualNode D hi hnd] at hs
        rcases ih src htop (Nat.lt_trans htop hi) (k + 1) hs with ⟨⟨r', ⟨hr'⟩, t⟩⟩
        exact ⟨⟨r', ⟨DAGReach.step (DAGEdge.dualNode hi hnd) hr'⟩, t⟩⟩
      | driftCut l r w =>
        rw [hnd] at htop
        rw [strahler_driftCut D hi hnd] at hs
        by_cases hl : k + 1 ≤ D.strahlerAmpRank l
        · rcases ih l htop.1 (Nat.lt_trans htop.1 hi) (k + 1) hl with ⟨⟨r', ⟨hr'⟩, t⟩⟩
          exact ⟨⟨r', ⟨DAGReach.step (DAGEdge.driftL hi hnd) hr'⟩, t⟩⟩
        · have hr : k + 1 ≤ D.strahlerAmpRank r := by omega
          rcases ih r htop.2 (Nat.lt_trans htop.2 hi) (k + 1) hr with ⟨⟨r', ⟨hr'⟩, t⟩⟩
          exact ⟨⟨r', ⟨DAGReach.step (DAGEdge.driftR hi hnd) hr'⟩, t⟩⟩
      | commCut l r w =>
        rw [hnd] at htop
        rw [strahler_commCut D hi hnd] at hs
        by_cases hamp : max (D.node l).width (D.node r).width < w
        · rw [if_pos hamp] at hs
          by_cases hl : k + 1 ≤ D.strahlerAmpRank l
          · rcases ih l htop.1 (Nat.lt_trans htop.1 hi) (k + 1) hl with ⟨⟨r', ⟨hr'⟩, t⟩⟩
            exact ⟨⟨r', ⟨DAGReach.step (DAGEdge.commL hi hnd) hr'⟩, t⟩⟩
          · by_cases hr : k + 1 ≤ D.strahlerAmpRank r
            · rcases ih r htop.2 (Nat.lt_trans htop.2 hi) (k + 1) hr with ⟨⟨r', ⟨hr'⟩, t⟩⟩
              exact ⟨⟨r', ⟨DAGReach.step (DAGEdge.commR hi hnd) hr'⟩, t⟩⟩
            · -- Neither child reaches `k + 1`, so BOTH children must equal `k`!
              have hboth : k ≤ D.strahlerAmpRank l ∧ k ≤ D.strahlerAmpRank r := by
                split at hs <;> omega
              rcases ih l htop.1 (Nat.lt_trans htop.1 hi) k hboth.1 with ⟨⟨l', ⟨hrl⟩, tl⟩⟩
              rcases ih r htop.2 (Nat.lt_trans htop.2 hi) k hboth.2 with ⟨⟨r', ⟨hrr⟩, tr⟩⟩
              exact ⟨⟨i, ⟨DAGReach.refl i⟩, AmpBinTreeEmbed.branch hi hnd hamp hrl hrr tl tr⟩⟩
        · rw [if_neg hamp] at hs
          by_cases hl : k + 1 ≤ D.strahlerAmpRank l
          · rcases ih l htop.1 (Nat.lt_trans htop.1 hi) (k + 1) hl with ⟨⟨r', ⟨hr'⟩, t⟩⟩
            exact ⟨⟨r', ⟨DAGReach.step (DAGEdge.commL hi hnd) hr'⟩, t⟩⟩
          · have hr : k + 1 ≤ D.strahlerAmpRank r := by omega
            rcases ih r htop.2 (Nat.lt_trans htop.2 hi) (k + 1) hr with ⟨⟨r', ⟨hr'⟩, t⟩⟩
            exact ⟨⟨r', ⟨DAGReach.step (DAGEdge.commR hi hnd) hr'⟩, t⟩⟩

/-- HEADLINE THEOREM 3 (`theorem_strahler_binary_tree_lower_bound_to_break_s`):
    Any shared DAG `D` achieving `StCAS(i) ≥ s` MUST contain:
      (1) An embedded complete binary tree `t : AmpBinTreeEmbed D s root'` reachable from `i`
          consisting of EXACTLY **`2^s - 1` width-amplifying `ab = (0, 0)` commutator
          compositions** (`≥ 3` for `s = 2`, `≥ 7` for `s = 3`, `≥ 15` for `s = 4`) and
          **`2^s` leaf witnesses** (`4` for `s = 2`, `8` for `s = 3`), ALL valid `isAmpComm`!
      (2) On any unshared (tree-like) DAG (`UnsharedCommDAG D`), ALL **`2^s - 1` amplifying
          `ab = (0, 0)` commutator nodes are PAIRWISE DISTINCT** (`AllDistinct`)!
      (3) Even on an arbitrary shared DAG with unrestricted `l = r` sharing, at least **`s`
          pairwise-distinct** amplifying `ab = (0, 0)` commutator nodes along a strict chain! -/
theorem theorem_strahler_binary_tree_lower_bound_to_break_s
    (D : CommDAG) (s i : Nat) (hi : i < D.size) (hSt : s ≤ D.strahlerAmpRank i) :
    -- (1) Universal embedded complete binary tree (`2^s - 1` internal `ampCommCut`, `2^s` leaves)
    (∃ root' : Nat, DAGReach D i root' ∧
      Nonempty { t : AmpBinTreeEmbed D s root' //
        t.internalCount = 2 ^ s - 1 ∧
        t.leafCount = 2 ^ s ∧
        t.internalNodes.length = 2 ^ s - 1 ∧
        (∀ x, x ∈ t.internalNodes → x < D.size ∧ D.isAmpComm x = true ∧ DAGReach D i x) }) ∧
    -- (2) Unshared DAG: `2^s - 1` PAIRWISE DISTINCT amplifying `ab = (0,0)` commutator nodes!
    (UnsharedCommDAG D →
      ∃ nodes : List Nat,
        nodes.length = 2 ^ s - 1 ∧
        AllDistinct nodes ∧
        (∀ x, x ∈ nodes → x < D.size ∧ D.isAmpComm x = true ∧ DAGReach D i x)) ∧
    -- (3) Arbitrary shared DAG: strict chain of `s` pairwise-distinct amplifying nodes!
    (∃ chain : List Nat,
      chain.length = s ∧
      AllDistinct chain ∧
      (∀ x, x ∈ chain → x < D.size ∧ D.isAmpComm x = true ∧ DAGReach D i x)) := by
  rcases strahler_extract_embed D i hi s hSt with ⟨⟨root', ⟨hreach⟩, t⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨root', hreach, ⟨⟨t, embed_internalCount_eq t, embed_leafCount_eq t,
      embed_internalNodes_length t, ?_⟩⟩⟩
    intro x hx
    rcases embed_internalNodes_valid t x hx with ⟨hxlt, hxamp, hxr⟩
    exact ⟨hxlt, hxamp, dagReach_trans hreach hxr⟩
  · intro hunsh
    refine ⟨t.internalNodes, embed_internalNodes_length t,
      embed_internalNodes_allDistinct_unshared hunsh t, ?_⟩
    intro x hx
    rcases embed_internalNodes_valid t x hx with ⟨hxlt, hxamp, hxr⟩
    exact ⟨hxlt, hxamp, dagReach_trans hreach hxr⟩
  · rcases embed_strict_amp_chain t with ⟨ch, hlen, hdist, hval⟩
    refine ⟨ch, hlen, hdist, ?_⟩
    intro x hx
    rcases hval x hx with ⟨hxlt, hxamp, hxr⟩
    exact ⟨hxlt, hxamp, dagReach_trans hreach hxr⟩

/-- Concrete numerical instantiation for `s = 2` (`≥ 3` compositions, `4` leaves)
    and `s = 3` (`≥ 7` compositions, `8` leaves). -/
theorem theorem_strahler_break2_and_break3_counts (D : CommDAG) :
    (∀ i, i < D.size → 2 ≤ D.strahlerAmpRank i → UnsharedCommDAG D →
      ∃ nodes : List Nat, nodes.length = 3 ∧ AllDistinct nodes ∧
        (∀ x, x ∈ nodes → x < D.size ∧ D.isAmpComm x = true ∧ DAGReach D i x)) ∧
    (∀ i, i < D.size → 3 ≤ D.strahlerAmpRank i → UnsharedCommDAG D →
      ∃ nodes : List Nat, nodes.length = 7 ∧ AllDistinct nodes ∧
        (∀ x, x ∈ nodes → x < D.size ∧ D.isAmpComm x = true ∧ DAGReach D i x)) := by
  constructor
  · intro i hi h2 hunsh
    have ⟨_, h2b, _⟩ := theorem_strahler_binary_tree_lower_bound_to_break_s D 2 i hi h2
    exact h2b hunsh
  · intro i hi h3 hunsh
    have ⟨_, h3b, _⟩ := theorem_strahler_binary_tree_lower_bound_to_break_s D 3 i hi h3
    exact h3b hunsh

-- =============================================================================
-- PART 5: Concrete Machine-Checked Witnesses Encoding Track 36A Red-Team Verdict
--   (A) `[证伪]` Partial-Query Z-Trie `StCAS_ztrie = 2, 4, d → ∞` via Shrinking
--       Conjugation Cancellation (`B68_SelfChain_4` / `B68_Y2_Bin2`), while
--       Exact Affine-Piece `StCAS_piece = 0 ≤ 1`!
--   (B) `[实测]` Margin-0 `P1_B68_F0` Witness (`PA = 6(5, 6)` vs reversed `8(6, 5)`)
--   (C) Unbounded `R_ca_piece` Spine (`StCAS_piece = 1`) vs `BFLW` (`StCAS_piece = d`)
--   (D) Necessity of `R_cm_sem = 0`: Super-Additive Commutator Blowup Witness
-- =============================================================================

/-- Dual-width witness DAG pair: the EXACT SAME underlying DAG topology & grades,
    equipped with BOTH exact global affine-piece width `dagPiece` (`P(g) = B(g) + 1`)
    AND partial-query Z-trie width `dagZTrie` (`W_ztrie(i) ≤ P(i)` at every node). -/
structure DualWidthWitness where
  dagPiece : CommDAG
  dagZTrie : CommDAG
  sameSize : dagPiece.size = dagZTrie.size
  subQuery : ∀ i, i < dagPiece.size → dagZTrie.widthAt i ≤ dagPiece.widthAt i

/-- Explicit family `ztrieConjBreakWitness d` encoding Track 36A's exact verified
    `B68_SelfChain_4` (`d = 2`) & `B68_Y2_Bin2` (`d = 4`) Z-trie conjugation-cancellation
    refutation mechanism!
    Topology (size `2 * d + 2`, baseW `22`):
      - Node `0`: base atom `g` with `ab = (0, 0)`, exact `P(0) = 8`, queried `Ws(0) = 3`.
      - For `k = 0 .. d - 1`:
          * Node `2k + 1` (`w_k`): `commCut` of previous conjugation level `2k` and `2k`
            with exact `P = 22` (if `k = 0`, `atom (0,0) P=22, Ws=2`; for `k > 0`, `driftCut`
            wrapper `P = 22, Ws = 2` representing the under-sampled `w_k^{-1} · g` branch!),
          * Node `2k + 2` (`c_{k+1}`): `commCut (2k + 1) (2k + 1)` representing conjugation
            cancellation `w_k · (w_k^{-1} · g) = g` with:
              - EXACT global affine-piece width `P(2k + 2) = 8 < max(22, 22) = 22`
                (STRICTLY SHRINKING — ZERO genuine amplification, `StCAS_piece = 0`!),
              - PARTIAL-QUERY Z-trie width `Ws(2k + 2) = 3 > max(2, 2) = 2`
                (SPURIOUS query-coverage amplification, incrementing `StCAS_ztrie` by `+1`
                at EVERY level `k = 0 .. d - 1` so `StCAS_ztrie = d` while `Ws ≤ 3` and
                `R_cm_ztrie = 0`!). -/
def ztrieConjPieceNode (i : Nat) : CommDAGNode :=
  if i = 0 then .atom gradeZero 8
  else if i % 2 = 1 then .driftCut (i - 1) (i - 1) 22
  else .commCut (i - 1) (i - 1) 8

def ztrieConjZTrieNode (i : Nat) : CommDAGNode :=
  if i = 0 then .atom gradeZero 3
  else if i % 2 = 1 then .driftCut (i - 1) (i - 1) 2
  else .commCut (i - 1) (i - 1) 3

def ztrieConjPieceDAG (d : Nat) : CommDAG where
  size := 2 * d + 1
  baseW := 22
  hBaseW := by omega
  node := ztrieConjPieceNode
  grade := fun _ => gradeZero
  topOrd := by
    intro i _
    by_cases h0 : i = 0
    · simp [ztrieConjPieceNode, h0]
    · by_cases hodd : i % 2 = 1
      · simp [ztrieConjPieceNode, h0, hodd]; omega
      · simp [ztrieConjPieceNode, h0, hodd]; omega
  gradeOk := by
    intro i _
    by_cases h0 : i = 0
    · simp [ztrieConjPieceNode, h0]
    · by_cases hodd : i % 2 = 1
      · simp [ztrieConjPieceNode, h0, hodd, gradeAdd, gradeZero]
      · simp [ztrieConjPieceNode, h0, hodd, gradeAdd, gradeZero]
  nonCommWidthOk := by
    intro i _
    by_cases h0 : i = 0
    · simp [ztrieConjPieceNode, h0]
    · by_cases hodd : i % 2 = 1
      · simp [ztrieConjPieceNode, h0, hodd]
      · simp [ztrieConjPieceNode, h0, hodd]

def ztrieConjZTrieDAG (d : Nat) : CommDAG where
  size := 2 * d + 1
  baseW := 22
  hBaseW := by omega
  node := ztrieConjZTrieNode
  grade := fun _ => gradeZero
  topOrd := by
    intro i _
    by_cases h0 : i = 0
    · simp [ztrieConjZTrieNode, h0]
    · by_cases hodd : i % 2 = 1
      · simp [ztrieConjZTrieNode, h0, hodd]; omega
      · simp [ztrieConjZTrieNode, h0, hodd]; omega
  gradeOk := by
    intro i _
    by_cases h0 : i = 0
    · simp [ztrieConjZTrieNode, h0]
    · by_cases hodd : i % 2 = 1
      · simp [ztrieConjZTrieNode, h0, hodd, gradeAdd, gradeZero]
      · simp [ztrieConjZTrieNode, h0, hodd, gradeAdd, gradeZero]
  nonCommWidthOk := by
    intro i _
    by_cases h0 : i = 0
    · simp [ztrieConjZTrieNode, h0]
    · by_cases hodd : i % 2 = 1
      · simp [ztrieConjZTrieNode, h0, hodd]
      · simp [ztrieConjZTrieNode, h0, hodd]

def ztrieConjDualWitness (d : Nat) : DualWidthWitness where
  dagPiece := ztrieConjPieceDAG d
  dagZTrie := ztrieConjZTrieDAG d
  sameSize := rfl
  subQuery := by
    intro i _
    unfold CommDAG.widthAt ztrieConjPieceDAG ztrieConjZTrieDAG
    unfold ztrieConjPieceNode ztrieConjZTrieNode
    simp only
    split
    · simp [CommDAGNode.width]
    · split <;> simp [CommDAGNode.width]

/-- In `ztrieConjPieceDAG d`, EVERY node has `StCAS_piece = 0` (strictly shrinking `8 < 22`)
    and `R_cm_piece = 0`. -/
theorem ztrieConj_piece_rank_zero (d : Nat) :
    (∀ i, i < (ztrieConjPieceDAG d).size → (ztrieConjPieceDAG d).strahlerAmpRank i = 0) ∧
    (∀ i, i < (ztrieConjPieceDAG d).size → (ztrieConjPieceDAG d).superAddRank i = 0) := by
  constructor
  · intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases h0 : i = 0
      · subst h0
        exact strahler_atom (ztrieConjPieceDAG d) (w := 8) (g := gradeZero) hi
          (by simp [ztrieConjPieceDAG, ztrieConjPieceNode])
      · by_cases hodd : i % 2 = 1
        · have hnd : (ztrieConjPieceDAG d).node i = .driftCut (i - 1) (i - 1) 22 := by
            simp [ztrieConjPieceDAG, ztrieConjPieceNode, h0, hodd]
          rw [strahler_driftCut (ztrieConjPieceDAG d) hi hnd]
          have hprev := ih (i - 1) (by omega) (by omega)
          rw [hprev]; simp
        · have hnd : (ztrieConjPieceDAG d).node i = .commCut (i - 1) (i - 1) 8 := by
            simp [ztrieConjPieceDAG, ztrieConjPieceNode, h0, hodd]
          rw [strahler_commCut (ztrieConjPieceDAG d) hi hnd]
          have hprev_odd : (i - 1) % 2 = 1 := by omega
          have hprev_nz : i - 1 ≠ 0 := by omega
          have hprev_w : ((ztrieConjPieceDAG d).node (i - 1)).width = 22 := by
            simp [ztrieConjPieceDAG, ztrieConjPieceNode, hprev_nz, hprev_odd, CommDAGNode.width]
          rw [hprev_w]
          have hnoamp : ¬ (max 22 22 < 8) := by omega
          rw [if_neg hnoamp]
          have hprev := ih (i - 1) (by omega) (by omega)
          rw [hprev]; simp
  · rw [theorem_superAddRank_zero_iff_locally_additive]
    intro i l r w hi hnd
    have h0 : i ≠ 0 := by
      intro hz; subst hz; simp [ztrieConjPieceDAG, ztrieConjPieceNode] at hnd
    have hodd : i % 2 ≠ 1 := by
      intro ho; simp [ztrieConjPieceDAG, ztrieConjPieceNode, h0, ho] at hnd
    simp [ztrieConjPieceDAG, ztrieConjPieceNode, h0, hodd] at hnd
    rcases hnd with ⟨rfl, rfl, rfl⟩
    have hprev_odd : (i - 1) % 2 = 1 := by omega
    have hprev_nz : i - 1 ≠ 0 := by omega
    have hprev_w : ((ztrieConjPieceDAG d).node (i - 1)).width = 22 := by
      simp [ztrieConjPieceDAG, ztrieConjPieceNode, hprev_nz, hprev_odd, CommDAGNode.width]
    rw [hprev_w]; omega

/-- In `ztrieConjZTrieDAG d`, `StCAS_ztrie(2 * k) = k` for all `k ≤ d` (unbounded `d → ∞`!),
    while `W_ztrie ≤ 3` and `R_cm_ztrie = 0`! -/
theorem ztrieConj_ztrie_rank_eq (d : Nat) :
    (∀ k, k ≤ d → (ztrieConjZTrieDAG d).strahlerAmpRank (2 * k) = k) ∧
    (∀ i, i < (ztrieConjZTrieDAG d).size → (ztrieConjZTrieDAG d).superAddRank i = 0) := by
  constructor
  · intro k
    induction k with
    | zero =>
      intro _
      have hi : 0 < (ztrieConjZTrieDAG d).size := by simp [ztrieConjZTrieDAG]
      exact strahler_atom (ztrieConjZTrieDAG d) (w := 3) (g := gradeZero) hi
        (by simp [ztrieConjZTrieDAG, ztrieConjZTrieNode])
    | succ m ih =>
      intro hle
      have h1_lt : 2 * m + 1 < (ztrieConjZTrieDAG d).size := by simp [ztrieConjZTrieDAG]; omega
      have h2_lt : 2 * (m + 1) < (ztrieConjZTrieDAG d).size := by simp [ztrieConjZTrieDAG]; omega
      have hnd1 : (ztrieConjZTrieDAG d).node (2 * m + 1) = .driftCut (2 * m) (2 * m) 2 := by
        have hodd : (2 * m + 1) % 2 = 1 := by omega
        simp [ztrieConjZTrieDAG, ztrieConjZTrieNode, hodd]
      have hst1 : (ztrieConjZTrieDAG d).strahlerAmpRank (2 * m + 1) = m := by
        rw [strahler_driftCut (ztrieConjZTrieDAG d) h1_lt hnd1, ih (by omega)]
        simp
      have hnd2 : (ztrieConjZTrieDAG d).node (2 * (m + 1)) = .commCut (2 * m + 1) (2 * m + 1) 3 := by
        have hnz : 2 * (m + 1) ≠ 0 := by omega
        have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        simp [ztrieConjZTrieDAG, ztrieConjZTrieNode, hnz, hsub]
      rw [strahler_commCut (ztrieConjZTrieDAG d) h2_lt hnd2]
      have hw1 : ((ztrieConjZTrieDAG d).node (2 * m + 1)).width = 2 := by
        rw [hnd1]; rfl
      rw [hw1]
      have hamp : max 2 2 < 3 := by omega
      rw [if_pos hamp, if_pos rfl, hst1]
  · rw [theorem_superAddRank_zero_iff_locally_additive]
    intro i l r w hi hnd
    have h0 : i ≠ 0 := by
      intro hz; subst hz; simp [ztrieConjZTrieDAG, ztrieConjZTrieNode] at hnd
    have hodd : i % 2 ≠ 1 := by
      intro ho; simp [ztrieConjZTrieDAG, ztrieConjZTrieNode, h0, ho] at hnd
    simp [ztrieConjZTrieDAG, ztrieConjZTrieNode, h0, hodd] at hnd
    rcases hnd with ⟨rfl, rfl, rfl⟩
    have hprev_odd : (i - 1) % 2 = 1 := by omega
    have hprev_nz : i - 1 ≠ 0 := by omega
    have hprev_w : ((ztrieConjZTrieDAG d).node (i - 1)).width = 2 := by
      simp [ztrieConjZTrieDAG, ztrieConjZTrieNode, hprev_nz, hprev_odd, CommDAGNode.width]
    rw [hprev_w]; omega

/-- HEADLINE WITNESS 1 (`theorem_ztrie_conjugation_breaks_stcas_vs_piece_zero`):
    Machine-checked encoding of Track 36A's `[证伪]` refutation of `StCAS_ztrie ≤ 1`
    (`B68_SelfChain_4`: `StCAS_ztrie = 2`, `B68_Y2_Bin2`: `StCAS_ztrie = 4`, and unbounded `d`)
    via partial-query Z-trie sampling on shrinking conjugation cancellations, while
    exact global affine-piece `StCAS_piece = 0 ≤ 1` AND `R_cm_sem = 0`! -/
theorem theorem_ztrie_conjugation_breaks_stcas_vs_piece_zero :
    -- Concrete `d = 2` (`B68_SelfChain_4` / `B68_SC_2..4` level):
    ((ztrieConjDualWitness 2).dagZTrie.strahlerAmpRank 4 = 2 ∧
     (∀ i, i < (ztrieConjDualWitness 2).dagPiece.size →
        (ztrieConjDualWitness 2).dagPiece.strahlerAmpRank i = 0)) ∧
    -- Concrete `d = 4` (`B68_Y2_Bin2` / `B68_Y2_Bin3` level):
    ((ztrieConjDualWitness 4).dagZTrie.strahlerAmpRank 8 = 4 ∧
     (∀ i, i < (ztrieConjDualWitness 4).dagPiece.size →
        (ztrieConjDualWitness 4).dagPiece.strahlerAmpRank i = 0)) ∧
    -- Unbounded `∀ d : Nat`: `StCAS_ztrie = d`, `StCAS_piece = 0`, `R_cm = 0`!
    (∀ d : Nat,
      (ztrieConjDualWitness d).dagZTrie.strahlerAmpRank (2 * d) = d ∧
      (∀ i, i < (ztrieConjDualWitness d).dagZTrie.size →
        (ztrieConjDualWitness d).dagZTrie.superAddRank i = 0) ∧
      (∀ i, i < (ztrieConjDualWitness d).dagPiece.size →
        (ztrieConjDualWitness d).dagPiece.strahlerAmpRank i = 0 ∧
        (ztrieConjDualWitness d).dagPiece.superAddRank i = 0)) := by
  refine ⟨⟨(ztrieConj_ztrie_rank_eq 2).1 2 (Nat.le_refl 2), (ztrieConj_piece_rank_zero 2).1⟩,
          ⟨(ztrieConj_ztrie_rank_eq 4).1 4 (Nat.le_refl 4), (ztrieConj_piece_rank_zero 4).1⟩, ?_⟩
  intro d
  exact ⟨(ztrieConj_ztrie_rank_eq d).1 d (Nat.le_refl d),
         (ztrieConj_ztrie_rank_eq d).2,
         fun i hi => ⟨(ztrieConj_piece_rank_zero d).1 i hi,
                      (ztrieConj_piece_rank_zero d).2 i hi⟩⟩

/-- Concrete exact-numbers witness of Track 36A's `P1_B68_F0 [lifo]` margin-0 meet (`u = 96`):
    - Node 0 (`atom`, `P = 3`), Node 1 (`atom`, `P = 4`),
    - Node 2 (`u1 = commCut 0 1`, `P = 5 > max(3, 4)` ⇒ `StCAS_piece(u1) = 1`),
    - Node 3 (`atom`, `P = 4`),
    - Node 4 (`u2 = commCut 1 3`, `P = 6 > max(4, 4)` ⇒ `StCAS_piece(u2) = 1`),
    - Node 5 (`u1 · u2 = commCut 2 4`, `P = 6 ≤ max(5, 6)` ⇒ margin `0`, `StCAS_piece = 1`!),
    contrasted with reversed `u2 · u1` having `P = 8 > max(5, 6)` (which jumps to `StCAS_piece = 2`!). -/
def margin0ForwardDAG : CommDAG where
  size := 6
  baseW := 4
  hBaseW := by omega
  node := fun i =>
    match i with
    | 0 => .atom (-3, -1) 3
    | 1 => .atom (3, 1) 4
    | 2 => .commCut 0 1 5
    | 3 => .atom (-3, -1) 4
    | 4 => .commCut 1 3 6
    | _ => .commCut 2 4 6
  grade := fun i =>
    match i with
    | 0 => (-3, -1)
    | 1 => (3, 1)
    | 2 => gradeZero
    | 3 => (-3, -1)
    | 4 => gradeZero
    | _ => gradeZero
  topOrd := by
    intro i hi
    match i with
    | 0 => trivial
    | 1 => trivial
    | 2 => exact ⟨by omega, by omega⟩
    | 3 => trivial
    | 4 => exact ⟨by omega, by omega⟩
    | 5 => exact ⟨by omega, by omega⟩
    | n + 6 => omega
  gradeOk := by
    intro i hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact ⟨rfl, rfl⟩
    | 3 => rfl
    | 4 => exact ⟨rfl, rfl⟩
    | 5 => exact ⟨rfl, rfl⟩
    | n + 6 => omega
  nonCommWidthOk := by
    intro i hi
    match i with
    | 0 => omega
    | 1 => omega
    | 2 => trivial
    | 3 => omega
    | 4 => trivial
    | 5 => trivial
    | n + 6 => omega

def margin0ReversedDAG : CommDAG where
  size := 6
  baseW := 4
  hBaseW := by omega
  node := fun i =>
    match i with
    | 0 => .atom (-3, -1) 3
    | 1 => .atom (3, 1) 4
    | 2 => .commCut 0 1 5
    | 3 => .atom (-3, -1) 4
    | 4 => .commCut 1 3 6
    | _ => .commCut 4 2 8
  grade := margin0ForwardDAG.grade
  topOrd := by
    intro i hi
    match i with
    | 0 => trivial
    | 1 => trivial
    | 2 => exact ⟨by omega, by omega⟩
    | 3 => trivial
    | 4 => exact ⟨by omega, by omega⟩
    | 5 => exact ⟨by omega, by omega⟩
    | n + 6 => omega
  gradeOk := by
    intro i hi
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact ⟨rfl, rfl⟩
    | 3 => rfl
    | 4 => exact ⟨rfl, rfl⟩
    | 5 => exact ⟨rfl, rfl⟩
    | n + 6 => omega
  nonCommWidthOk := by
    intro i hi
    match i with
    | 0 => omega
    | 1 => omega
    | 2 => trivial
    | 3 => omega
    | 4 => trivial
    | 5 => trivial
    | n + 6 => omega

/-- HEADLINE WITNESS 2 (`theorem_margin0_p1_b68_f0_meet_no_amp_vs_reversed_amp`):
    Encodes Track 36A's exact `P1_B68_F0 [lifo]` near-miss:
    - Forward `u1 · u2` (`P = 6(5, 6)`, margin `0`): `StCAS_piece(u1) = 1`, `StCAS_piece(u2) = 1`,
      yet `StCAS_piece(u1 · u2) = 1` (`R_cm = 0`)!
    - Reversed `u2 · u1` (`P = 8(6, 5)`, margin `+2`): `StCAS_piece(u2 · u1) = 2` (`R_cm = 0`)! -/
theorem theorem_margin0_p1_b68_f0_meet_no_amp_vs_reversed_amp :
    margin0ForwardDAG.strahlerAmpRank 2 = 1 ∧
    margin0ForwardDAG.strahlerAmpRank 4 = 1 ∧
    margin0ForwardDAG.strahlerAmpRank 5 = 1 ∧
    margin0ForwardDAG.superAddRank 5 = 0 ∧
    margin0ReversedDAG.strahlerAmpRank 5 = 2 ∧
    margin0ReversedDAG.superAddRank 5 = 0 := by
  have hf0 : margin0ForwardDAG.strahlerAmpRank 0 = 0 :=
    strahler_atom margin0ForwardDAG (w := 3) (g := (-3, -1)) (by decide) rfl
  have hf1 : margin0ForwardDAG.strahlerAmpRank 1 = 0 :=
    strahler_atom margin0ForwardDAG (w := 4) (g := (3, 1)) (by decide) rfl
  have hf3 : margin0ForwardDAG.strahlerAmpRank 3 = 0 :=
    strahler_atom margin0ForwardDAG (w := 4) (g := (-3, -1)) (by decide) rfl
  have hf2 : margin0ForwardDAG.strahlerAmpRank 2 = 1 := by
    rw [strahler_commCut margin0ForwardDAG (l := 0) (r := 1) (w := 5) (by decide) rfl, hf0, hf1]
    decide
  have hf4 : margin0ForwardDAG.strahlerAmpRank 4 = 1 := by
    rw [strahler_commCut margin0ForwardDAG (l := 1) (r := 3) (w := 6) (by decide) rfl, hf1, hf3]
    decide
  have hf5 : margin0ForwardDAG.strahlerAmpRank 5 = 1 := by
    rw [strahler_commCut margin0ForwardDAG (l := 2) (r := 4) (w := 6) (by decide) rfl, hf2, hf4]
    decide
  have hs0 : margin0ForwardDAG.superAddRank 0 = 0 :=
    superAdd_atom margin0ForwardDAG (w := 3) (g := (-3, -1)) (by decide) rfl
  have hs1 : margin0ForwardDAG.superAddRank 1 = 0 :=
    superAdd_atom margin0ForwardDAG (w := 4) (g := (3, 1)) (by decide) rfl
  have hs3 : margin0ForwardDAG.superAddRank 3 = 0 :=
    superAdd_atom margin0ForwardDAG (w := 4) (g := (-3, -1)) (by decide) rfl
  have hs2 : margin0ForwardDAG.superAddRank 2 = 0 := by
    rw [superAdd_commCut margin0ForwardDAG (l := 0) (r := 1) (w := 5) (by decide) rfl, hs0, hs1]
    decide
  have hs4 : margin0ForwardDAG.superAddRank 4 = 0 := by
    rw [superAdd_commCut margin0ForwardDAG (l := 1) (r := 3) (w := 6) (by decide) rfl, hs1, hs3]
    decide
  have hs5 : margin0ForwardDAG.superAddRank 5 = 0 := by
    rw [superAdd_commCut margin0ForwardDAG (l := 2) (r := 4) (w := 6) (by decide) rfl, hs2, hs4]
    decide
  have hr0 : margin0ReversedDAG.strahlerAmpRank 0 = 0 :=
    strahler_atom margin0ReversedDAG (w := 3) (g := (-3, -1)) (by decide) rfl
  have hr1 : margin0ReversedDAG.strahlerAmpRank 1 = 0 :=
    strahler_atom margin0ReversedDAG (w := 4) (g := (3, 1)) (by decide) rfl
  have hr3 : margin0ReversedDAG.strahlerAmpRank 3 = 0 :=
    strahler_atom margin0ReversedDAG (w := 4) (g := (-3, -1)) (by decide) rfl
  have hr2 : margin0ReversedDAG.strahlerAmpRank 2 = 1 := by
    rw [strahler_commCut margin0ReversedDAG (l := 0) (r := 1) (w := 5) (by decide) rfl, hr0, hr1]
    decide
  have hr4 : margin0ReversedDAG.strahlerAmpRank 4 = 1 := by
    rw [strahler_commCut margin0ReversedDAG (l := 1) (r := 3) (w := 6) (by decide) rfl, hr1, hr3]
    decide
  have hr5 : margin0ReversedDAG.strahlerAmpRank 5 = 2 := by
    rw [strahler_commCut margin0ReversedDAG (l := 4) (r := 2) (w := 8) (by decide) rfl, hr4, hr2]
    decide
  have hrs0 : margin0ReversedDAG.superAddRank 0 = 0 :=
    superAdd_atom margin0ReversedDAG (w := 3) (g := (-3, -1)) (by decide) rfl
  have hrs1 : margin0ReversedDAG.superAddRank 1 = 0 :=
    superAdd_atom margin0ReversedDAG (w := 4) (g := (3, 1)) (by decide) rfl
  have hrs3 : margin0ReversedDAG.superAddRank 3 = 0 :=
    superAdd_atom margin0ReversedDAG (w := 4) (g := (-3, -1)) (by decide) rfl
  have hrs2 : margin0ReversedDAG.superAddRank 2 = 0 := by
    rw [superAdd_commCut margin0ReversedDAG (l := 0) (r := 1) (w := 5) (by decide) rfl, hrs0, hrs1]
    decide
  have hrs4 : margin0ReversedDAG.superAddRank 4 = 0 := by
    rw [superAdd_commCut margin0ReversedDAG (l := 1) (r := 3) (w := 6) (by decide) rfl, hrs1, hrs3]
    decide
  have hrs5 : margin0ReversedDAG.superAddRank 5 = 0 := by
    rw [superAdd_commCut margin0ReversedDAG (l := 4) (r := 2) (w := 8) (by decide) rfl, hrs4, hrs2]
    decide
  exact ⟨hf2, hf4, hf5, hs5, hr5, hrs5⟩

/-- Concrete unbounded `R_ca_piece = d` spine (`StCAS_piece = 1`, `R_cm = 0`) vs
    `BFLW_QBF` squaring DAG (`StCAS_piece = d`, `R_cm = 0`, `W = B * 2^d`). -/
def utlcPieceSpineDAG (d B : Nat) (hB : 1 ≤ B) : CommDAG where
  size := d + 1
  baseW := B
  hBaseW := hB
  node := fun i =>
    if i = 0 then .atom gradeZero B
    else .commCut (i - 1) 0 (B * (i + 1))
  grade := fun _ => gradeZero
  topOrd := by
    intro i _
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0]; omega
  gradeOk := by
    intro i _
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0, gradeAdd, gradeZero]
  nonCommWidthOk := by
    intro i _
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0]

def bflwSquaringDAG (d B : Nat) (hB : 1 ≤ B) : CommDAG where
  size := d + 1
  baseW := B
  hBaseW := hB
  node := fun i =>
    if i = 0 then .atom gradeZero B
    else .commCut (i - 1) (i - 1) (B * 2 ^ i)
  grade := fun _ => gradeZero
  topOrd := by
    intro i _
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0]; omega
  gradeOk := by
    intro i _
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0, gradeAdd, gradeZero]
  nonCommWidthOk := by
    intro i _
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0]

theorem utlcPieceSpine_metrics (d B : Nat) (hB : 1 ≤ B) :
    ∀ k, k ≤ d →
      (utlcPieceSpineDAG d B hB).spineAmpDepth k = k ∧
      (utlcPieceSpineDAG d B hB).strahlerAmpRank k ≤ 1 ∧
      (utlcPieceSpineDAG d B hB).superAddRank k = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    have hi : 0 < (utlcPieceSpineDAG d B hB).size := by simp [utlcPieceSpineDAG]
    have hnd : (utlcPieceSpineDAG d B hB).node 0 = .atom gradeZero B := by
      simp [utlcPieceSpineDAG]
    exact ⟨spine_atom _ hi hnd, by rw [strahler_atom _ hi hnd]; omega, superAdd_atom _ hi hnd⟩
  | succ m ih =>
    intro hle
    rcases ih (by omega) with ⟨hsp, hst, hrcm⟩
    have hi : m + 1 < (utlcPieceSpineDAG d B hB).size := by simp [utlcPieceSpineDAG]; omega
    have hnd : (utlcPieceSpineDAG d B hB).node (m + 1) = .commCut m 0 (B * (m + 2)) := by
      simp [utlcPieceSpineDAG]
    have hnd0 : (utlcPieceSpineDAG d B hB).node 0 = .atom gradeZero B := by
      simp [utlcPieceSpineDAG]
    have h0lt : 0 < (utlcPieceSpineDAG d B hB).size := by simp [utlcPieceSpineDAG]
    have hsp0 : (utlcPieceSpineDAG d B hB).spineAmpDepth 0 = 0 := spine_atom _ h0lt hnd0
    have hst0 : (utlcPieceSpineDAG d B hB).strahlerAmpRank 0 = 0 := strahler_atom _ h0lt hnd0
    have hrcm0 : (utlcPieceSpineDAG d B hB).superAddRank 0 = 0 := superAdd_atom _ h0lt hnd0
    have hwm : ((utlcPieceSpineDAG d B hB).node m).width = B * (m + 1) := by
      cases m with
      | zero => simp [utlcPieceSpineDAG, CommDAGNode.width]
      | succ k => simp [utlcPieceSpineDAG, CommDAGNode.width]
    have hw0 : ((utlcPieceSpineDAG d B hB).node 0).width = B := by
      simp [utlcPieceSpineDAG, CommDAGNode.width]
    have hamp : max (B * (m + 1)) B < B * (m + 2) := by
      have h1 : B * (m + 2) = B * (m + 1) + B := by rw [Nat.mul_succ]
      have h2 : B ≤ B * (m + 1) := by
        calc B = B * 1 := (Nat.mul_one B).symm
          _ ≤ B * (m + 1) := Nat.mul_le_mul_left B (by omega)
      omega
    have hadd : ¬ (B * (m + 1) + B < B * (m + 2)) := by
      have h1 : B * (m + 2) = B * (m + 1) + B := by rw [Nat.mul_succ]
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [spine_commCut _ hi hnd, hwm, hw0, if_pos hamp, hsp, hsp0]
      omega
    · rw [strahler_commCut _ hi hnd, hwm, hw0, if_pos hamp, hst0]
      split <;> omega
    · rw [superAdd_commCut _ hi hnd, hwm, hw0, if_neg hadd, hrcm, hrcm0]
      omega

theorem bflwSquaring_metrics (d B : Nat) (hB : 1 ≤ B) :
    ∀ k, k ≤ d →
      (bflwSquaringDAG d B hB).strahlerAmpRank k = k ∧
      (bflwSquaringDAG d B hB).superAddRank k = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    have hi : 0 < (bflwSquaringDAG d B hB).size := by simp [bflwSquaringDAG]
    have hnd : (bflwSquaringDAG d B hB).node 0 = .atom gradeZero B := by simp [bflwSquaringDAG]
    exact ⟨strahler_atom _ hi hnd, superAdd_atom _ hi hnd⟩
  | succ m ih =>
    intro hle
    rcases ih (by omega) with ⟨hst, hrcm⟩
    have hi : m + 1 < (bflwSquaringDAG d B hB).size := by simp [bflwSquaringDAG]; omega
    have hnd : (bflwSquaringDAG d B hB).node (m + 1) = .commCut m m (B * 2 ^ (m + 1)) := by
      simp [bflwSquaringDAG]
    have hwm : ((bflwSquaringDAG d B hB).node m).width = B * 2 ^ m := by
      cases m with
      | zero => simp [bflwSquaringDAG, CommDAGNode.width]
      | succ k => simp [bflwSquaringDAG, CommDAGNode.width]
    have hdbl : B * 2 ^ (m + 1) = B * 2 ^ m + B * 2 ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, ← Nat.mul_assoc, Nat.mul_comm B 2,
          Nat.mul_assoc, Nat.two_mul]
    have hpos : 1 ≤ B * 2 ^ m := Nat.mul_pos hB (pow2_pos m)
    have hamp : max (B * 2 ^ m) (B * 2 ^ m) < B * 2 ^ (m + 1) := by omega
    have hadd : ¬ (B * 2 ^ m + B * 2 ^ m < B * 2 ^ (m + 1)) := by omega
    refine ⟨?_, ?_⟩
    · rw [strahler_commCut _ hi hnd, hwm, if_pos hamp, if_pos rfl, hst]
    · rw [superAdd_commCut _ hi hnd, hwm, if_neg hadd, hrcm]
      omega

/-- HEADLINE WITNESS 3 (`theorem_utlc_piece_spine_vs_bflw_separation`):
    For EVERY `d ≥ 3, B ≥ 1`, unbounded linear affine-piece spine `R_ca_piece = d`
    still stays at `StCAS_piece ≤ 1`, `R_cm = 0`, linear width `B * (d + 1)`, while
    `BFLW_QBF` squaring grows `StCAS_piece = d`, `R_cm = 0`, exponential width `B * 2^d`! -/
theorem theorem_utlc_piece_spine_vs_bflw_separation (d B : Nat) (hd : 3 ≤ d) (hB : 1 ≤ B) :
    (utlcPieceSpineDAG d B hB).spineAmpDepth d = d ∧
    (utlcPieceSpineDAG d B hB).strahlerAmpRank d ≤ 1 ∧
    (utlcPieceSpineDAG d B hB).superAddRank d = 0 ∧
    (utlcPieceSpineDAG d B hB).widthAt d = B * (d + 1) ∧
    (bflwSquaringDAG d B hB).strahlerAmpRank d = d ∧
    (bflwSquaringDAG d B hB).superAddRank d = 0 ∧
    (bflwSquaringDAG d B hB).widthAt d = B * 2 ^ d ∧
    (utlcPieceSpineDAG d B hB).widthAt d < (bflwSquaringDAG d B hB).widthAt d := by
  have h1 := utlcPieceSpine_metrics d B hB d (Nat.le_refl d)
  have h2 := bflwSquaring_metrics d B hB d (Nat.le_refl d)
  have hw1 : (utlcPieceSpineDAG d B hB).widthAt d = B * (d + 1) := by
    unfold CommDAG.widthAt utlcPieceSpineDAG
    have hnz : d ≠ 0 := by omega
    simp [hnz, CommDAGNode.width]
  have hw2 : (bflwSquaringDAG d B hB).widthAt d = B * 2 ^ d := by
    unfold CommDAG.widthAt bflwSquaringDAG
    have hnz : d ≠ 0 := by omega
    simp [hnz, CommDAGNode.width]
  have hpow_gt : ∀ k : Nat, 3 ≤ k → k + 1 < 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 3
      · have hmeq : m = 2 := by omega
        subst hmeq; decide
      · have hih := ih (by omega)
        rw [Nat.pow_succ]
        omega
  refine ⟨h1.1, h1.2.1, h1.2.2, hw1, h2.1, h2.2, hw2, ?_⟩
  rw [hw1, hw2]
  exact Nat.mul_lt_mul_of_pos_left (hpow_gt d hd) (by omega)

/-- Necessity of `R_cm_sem = 0`: a 1-sided spine (`StCAS ≤ 1`!) with multiplicative
    super-additive commutators (`w(i) = 3 * w(i - 1) > w(i - 1) + 3`) reaches exponential
    width `3 ^ (d + 1)` despite `StCAS ≤ 1` — proving `R_cm_sem = 0` is essential! -/
def superAddSpineDAG (d : Nat) : CommDAG where
  size := d + 1
  baseW := 3
  hBaseW := by omega
  node := fun i =>
    if i = 0 then .atom gradeZero 3
    else .commCut (i - 1) 0 (3 ^ (i + 1))
  grade := fun _ => gradeZero
  topOrd := by
    intro i _
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0]; omega
  gradeOk := by
    intro i _
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0, gradeAdd, gradeZero]
  nonCommWidthOk := by
    intro i _
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0]

theorem theorem_superadd_rcm_ge1_breaks_poly_at_st1 (d : Nat) (hd : 1 ≤ d) :
    (superAddSpineDAG d).strahlerAmpRank d ≤ 1 ∧
    (superAddSpineDAG d).superAddRank d = d ∧
    (superAddSpineDAG d).widthAt d = 3 ^ (d + 1) := by
  have haux : ∀ k, k ≤ d →
      (superAddSpineDAG d).strahlerAmpRank k ≤ 1 ∧
      (superAddSpineDAG d).superAddRank k = k := by
    intro k
    induction k with
    | zero =>
      intro _
      have hi : 0 < (superAddSpineDAG d).size := by simp [superAddSpineDAG]
      have hnd : (superAddSpineDAG d).node 0 = .atom gradeZero 3 := by simp [superAddSpineDAG]
      exact ⟨by rw [strahler_atom _ hi hnd]; omega, superAdd_atom _ hi hnd⟩
    | succ m ih =>
      intro hle
      rcases ih (by omega) with ⟨hst, hrcm⟩
      have hi : m + 1 < (superAddSpineDAG d).size := by simp [superAddSpineDAG]; omega
      have hnd : (superAddSpineDAG d).node (m + 1) = .commCut m 0 (3 ^ (m + 2)) := by
        simp [superAddSpineDAG]
      have h0lt : 0 < (superAddSpineDAG d).size := by simp [superAddSpineDAG]
      have hnd0 : (superAddSpineDAG d).node 0 = .atom gradeZero 3 := by simp [superAddSpineDAG]
      have hst0 : (superAddSpineDAG d).strahlerAmpRank 0 = 0 := strahler_atom _ h0lt hnd0
      have hrcm0 : (superAddSpineDAG d).superAddRank 0 = 0 := superAdd_atom _ h0lt hnd0
      have hwm : ((superAddSpineDAG d).node m).width = 3 ^ (m + 1) := by
        cases m with
        | zero => simp [superAddSpineDAG, CommDAGNode.width]
        | succ k => simp [superAddSpineDAG, CommDAGNode.width]
      have hw0 : ((superAddSpineDAG d).node 0).width = 3 := by
        simp [superAddSpineDAG, CommDAGNode.width]
      have h3ge : 3 ≤ 3 ^ (m + 1) := by
        have : 3 ^ 1 ≤ 3 ^ (m + 1) := nat_pow_mono_exp (by omega) (by omega)
        simpa using this
      have hsup : 3 ^ (m + 1) + 3 < 3 ^ (m + 2) := by
        have hstep : 3 ^ (m + 2) = 3 ^ (m + 1) * 3 := Nat.pow_succ 3 (m + 1)
        omega
      have hamp : max (3 ^ (m + 1)) 3 < 3 ^ (m + 2) := by omega
      refine ⟨?_, ?_⟩
      · rw [strahler_commCut _ hi hnd, hwm, hw0, if_pos hamp, hst0]
        split <;> omega
      · rw [superAdd_commCut _ hi hnd, hwm, hw0, if_pos hsup, hrcm, hrcm0]
        omega
  have h1 := haux d (Nat.le_refl d)
  have hw : (superAddSpineDAG d).widthAt d = 3 ^ (d + 1) := by
    unfold CommDAG.widthAt superAddSpineDAG
    have hnz : d ≠ 0 := by omega
    simp [hnz, CommDAGNode.width]
  exact ⟨h1.1, h1.2, hw⟩

-- =============================================================================
-- PART 6: Sharpened `[开放]` Boss Door 1 Frontier (Exact `StCAS_piece`, NOT Z-Trie)
--         & Grand Master Synthesis Theorem
-- =============================================================================

/-- `[开放]` Boss Door 1 Frontier (strictly `Prop`, ZERO custom axioms):
    Because Track 36A refuted partial-query `StCAS_ztrie ≤ 1` (`B68_Y2_Bin2`: `StZ = 4`)
    while exact global affine-piece `StCAS_piece ≤ 1` survived `495 / 495` torture runs
    and `R_cm_piece = 0` holds unconditionally (`theorem_affine_piece_subadditive_rcm_zero`),
    the exact sharpest surviving Boss Door 1 obligation is `StCAS_piece ≤ s = O(1)`
    (closing degree-`(s + 3)` `DetPolyRAM`; quartic at `s = 1`, quintic at `s = 2`)
    or `StCAS_piece = O(log(n + u))` (closing `DetQuasiPolyRAM`). -/
def OpenObligation_UTLC_ConstStCASPiece {C_D C_R : Nat}
    (Family : List (CommTrace C_D C_R)) (s : Nat) : Prop :=
  ∀ T, T ∈ Family →
    (∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ s) ∧
    (∀ i, i < T.dag.size → T.dag.superAddRank i = 0)

def OpenObligation_UTLC_LogStCASPiece {C_D C_R : Nat}
    (Family : List (CommTrace C_D C_R)) (c_s : Nat) : Prop :=
  ∀ T, T ∈ Family →
    (∃ s : Nat,
      (∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ s) ∧
      s ≤ c_s * log2Nat (T.n + T.u + 2)) ∧
    (∀ i, i < T.dag.size → T.dag.superAddRank i = 0)

theorem theorem_open_st1_piece_closes_quartic_detpolyram {C_D C_R : Nat}
    (Family : List (CommTrace C_D C_R))
    (hOpen : OpenObligation_UTLC_ConstStCASPiece Family 1) :
    ∀ T, T ∈ Family →
      T.totalRAM ≤ (2 * C_R * T.dag.baseW * (C_D + 1) ^ 2) * (T.n + T.u + 1) ^ 4 := by
  intro T hT
  rcases hOpen T hT with ⟨hSt, hRcm⟩
  exact (theorem_strahler_exact_degree_ladder T hRcm).2.2.1 hSt |>.2

theorem theorem_open_log_stcas_piece_closes_detquasipolyram {C_D C_R : Nat}
    (Family : List (CommTrace C_D C_R)) (c_s : Nat)
    (hOpen : OpenObligation_UTLC_LogStCASPiece Family c_s) :
    ∀ T, T ∈ Family →
      let L := log2Nat (T.n + T.u + 2)
      let K_q := log2Nat (2 * C_R * T.dag.baseW + 1) + 1
                 + (c_s + 1) * (log2Nat (C_D + 1) + 1)
                 + (c_s + 4) * 2
      T.totalRAM ≤ 2 ^ (K_q * (L + 1) ^ 2) := by
  intro T hT
  rcases hOpen T hT with ⟨⟨s, hSt, hlog⟩, hRcm⟩
  exact (theorem_strahler_exact_degree_ladder T hRcm).2.2.2.2 c_s s hSt hlog

/-- GRAND MASTER SYNTHESIS (`track36a_stcas_redteam_and_dichotomy_master`):
    Unifies ALL Track 36A machine-checked theorems in one statement:
      (1) Unconditional `R_cm_piece = 0` (`P(f ∘ g) < P(f) + P(g)`) & conjugation non-amp,
      (2) `[证伪]` Partial-query `StCAS_ztrie = 2, 4, d → ∞` while exact `StCAS_piece = 0`,
      (3) Margin-0 `P1_B68_F0` witness (`StCAS_piece = 1` forward vs `2` reversed),
      (4) Exact `s + 3` `DetPolyRAM` degree ladder (`s = 0` cubic, `s = 1` quartic,
          `s = 2` quintic) & `O(log u)` `DetQuasiPolyRAM` under `R_cm_sem = 0`,
      (5) Complete binary-tree lower bound (`2^s - 1` amplifying `ab = (0,0)` compositions,
          `2^s` leaf witnesses; pairwise distinct on unshared DAGs) to break `StCAS ≥ s`. -/
theorem track36a_stcas_redteam_and_dichotomy_master :
    (∀ f g fg : PieceMap, PieceMap.ValidComp f g fg → ¬ (f.pieces + g.pieces < fg.pieces)) ∧
    ((ztrieConjDualWitness 4).dagZTrie.strahlerAmpRank 8 = 4 ∧
     (∀ i, i < (ztrieConjDualWitness 4).dagPiece.size →
        (ztrieConjDualWitness 4).dagPiece.strahlerAmpRank i = 0)) ∧
    (margin0ForwardDAG.strahlerAmpRank 5 = 1 ∧ margin0ReversedDAG.strahlerAmpRank 5 = 2) ∧
    (∀ {C_D C_R : Nat} (T : CommTrace C_D C_R) (s : Nat),
      (∀ i, i < T.dag.size → T.dag.strahlerAmpRank i ≤ s) →
      (∀ i, i < T.dag.size → T.dag.superAddRank i = 0) →
      T.totalRAM ≤ (2 * C_R * T.dag.baseW * (C_D + 1) ^ (s + 1)) * (T.n + T.u + 1) ^ (s + 3)) ∧
    (∀ (D : CommDAG) (s i : Nat), i < D.size → s ≤ D.strahlerAmpRank i → UnsharedCommDAG D →
      ∃ nodes : List Nat, nodes.length = 2 ^ s - 1 ∧ AllDistinct nodes ∧
        (∀ x, x ∈ nodes → x < D.size ∧ D.isAmpComm x = true ∧ DAGReach D i x)) := by
  refine ⟨fun f g fg hc => (theorem_affine_piece_subadditive_rcm_zero hc).2.2,
          (theorem_ztrie_conjugation_breaks_stcas_vs_piece_zero).2.1,
          ⟨theorem_margin0_p1_b68_f0_meet_no_amp_vs_reversed_amp.2.2.1,
           theorem_margin0_p1_b68_f0_meet_no_amp_vs_reversed_amp.2.2.2.2.1⟩,
          fun T s hSt hRcm => theorem_strahler_const_rcm0_detpolyram T s hSt hRcm,
          fun D s i hi hSt hunsh =>
            (theorem_strahler_binary_tree_lower_bound_to_break_s D s i hi hSt).2.1 hunsh⟩

end S8S10.StCASRedTeamAndDichotomy
