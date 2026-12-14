/-!
# Sprint 35 — Track 35D (`Candidate 101` / `s8s10-cdd101`):
# Faithful Embedding of Girard–Danos–Regnier Dynamic Algebra $\Lambda^*$ into Pure-$F^+$
# (`DynamicAlgebraThompsonEmbed.lean`)

Standalone `Init`-only Lean 4.24.0 formalization (zero Mathlib, zero `sorry`, zero custom
`axiom`, zero `native_decide`, zero compiler warnings, zero stdout).

Unifies 35 years of Geometry of Interaction (Girard 1989, GAL92, Danos–Regnier 1995,
Asperti–Guerrini 1998) directly with `Candidate 101`'s `Pure-F+` Thompson-$F$ action on
canonical complemented dyadic points $\mathcal{P} = \mathbb{N} \times \{0,1\}^*_{\text{canon}}$.

## Architecture (6 Parts)
1. **Part 1 — Pure-$F^+$ State Space $\mathcal{P}$ (`CanonPoint`), Dyadic Cylinders & Thompson-$F$ (`LSRope`)**:
   - Canonical trailing-`true`-stripped bitstrings `CanonBits`, complemented dyadic half-cylinder
     operations `push0`, `push1`, `pop0`, `pop1`, generalized `pushBits` / `popBits`, and the
     exact dyadic cylinder prefix-compatibility lemma (`cyl_prefix_compat`).
   - Exact Thompson-$F$ unit generators `evalStepFwd m` ($x_m$), `evalStepBwd m` ($x_m^{-1}$, with
     `del0 = evalStepBwd 0`), 5-kind `LSRope` (`id | bshift | cat | rev | lift`), Thompson's group $F$
     defining relation (`thompson_F_relation`), and explicit `LSRope` realizations of ALL affine
     dyadic cylinder isomorphisms (`slotShiftRope`, `leftHalfRope`, `rightHalfRope`,
     `pushBitsRope`, `cylIsoRope`).
2. **Part 2 — Exact 2-Adic Exponential Pairing & Inverse Semigroup of Partial Bijections (`PBijection`)**:
   - Constructive 2-adic pairing bijection `pairNat a s = 2^a * (2*s + 1) - 1` and fuel-based
     structural inverse `unpairNat`, proving exact two-sided inverse laws (`unpairNat_pairNat`,
     `pairNat_unpairNat`).
   - Generic partial bijections `PBijection α` with composition `comp`, involution `inv`, zero,
     identity, diagrammatic dual `dcomp`, and full Vagner–Preston **Inverse Semigroup** axioms
     (`pbijection_regular`, `pbijection_idempotents_commute`).
3. **Part 3 — Exact Girard–Danos–Regnier Dynamic Algebra $\Lambda^*$ (`LambdaTerm` & GoI Stack Model)**:
   - Complete syntax `LambdaTerm` (`zero`, `one`, `p`, `q`, `r`, `s`, `t`, `d`, `e`, `comp`, `inv`,
     `bang`) and partial-bijection semantics `evalGoI` over GoI stack addresses `GoIAddr := Nat × CanonBits`.
   - Machine-checks ALL standard $\Lambda^*$ algebraic axioms unconditionally:
     `p^*·p = 1`, `q^*·q = 1`, `p^*·q = 0`, `q^*·p = 0`, `r^*·r = 1`, `s^*·s = 1`, `r^*·s = 0`,
     `s^*·r = 0`, `d·d^* = 1`, `t^*·t = 1`, `t·t^* = 1`, `e^* = e`, `e·e = 1`,
     `!1 = 1`, `!0 = 0`, `!(u·v) = !u·!v`, `!(u^*) = (!u)^*`,
     `d·!u = u·d` (dereliction naturality), `t·!u = !!u·t` (digging naturality),
     `r·!u = !u·r` & `s·!u = !u·s` (contraction naturality), `e·!!u = !!u·e` (exchange naturality),
     plus non-degeneracy witnesses (`goi_r_bang_p_ne_r_bang_q`).
4. **Part 4 — Localized Thompson-$F$ Pseudogroup $\mathrm{PartialAct}(F, \mathcal{P})$ & Faithful Embedding $\Phi$**:
   - Defines `LocFAction` ($\mathrm{PartialAct}(F, \mathcal{P})$): partial bijections on `CanonPoint`
     such that around EVERY point in the domain there is an explicit dyadic cylinder `Cyl(n1, w1)`
     on which the action agrees identically with an explicit Pure-$F^+$ `LSRope` (`cylIsoRope`).
   - Proves closure of `LocFAction` under `id`, `zero`, `comp`, `inv`, `bang`, and all generators.
   - Defines $\Phi = \texttt{embedLambda} : \Lambda^* \hookrightarrow \mathrm{PartialAct}(F, \mathcal{P})$ and proves:
     * **`embed_homomorphism`**: $\Phi(u \cdot v) = \Phi(u) \circ_{\mathrm{part}} \Phi(v)$, $\Phi(u^*) = \Phi(u)^{-1}$,
       $\Phi(!u) = \mathrm{locBang}(\Phi(u))$;
     * **`embed_generator_thompson_witnesses`**: explicit `LSRope` formulas (`p` = $f_n^{-1}$,
       `q` = $f_n^{-1} \circ f_{n-1}$, `d` = $\mathrm{del}_0^s$ [and `del_0` at $s = 1$],
       `t, r, s, e` = powers of $x_0 / \mathrm{del}_0$);
     * **`embed_preserves_orthogonality`**: $u \cdot v = 0$ in $\Lambda^*$ iff Pure-$F^+$
       image/domain cylinders are disjoint (directly explaining Track 34A's orthogonal
       transition `p+ · q-` = `q^* · p = 0` inside Pure-$F^+$!);
     * **`embed_faithful_on_valid_paths`**: exact biconditional faithfulness on all canonical
       dyadic points $\mathcal{P}$.
5. **Part 5 — Direct Pure-$F^+$ Spine (`d = del_0`, `t = x_0`, `! = lift(1, ·)`, `p/q` Half-Cylinders) & Sharp Multiplicity-1 No-Go Theorem**:
   - Proves the exact global Pure-$F^+$ spine identities on ALL of `CanonPoint`:
     `x_0 ∘ lift(1, u) = lift(2, u) ∘ x_0` (`direct_t_digging_naturality`),
     `del_0 ∘ lift(1, u) = u ∘ del_0` for `FixesSlotZero u` (`direct_d_dereliction_naturality`),
     `del_0` half-cylinder decomposition of slots `0`/`1`, and slot-1 Thompson-$F$ `p, q` orthogonality.
   - Proves the **Multiplicity-1 No-Go Theorem (`lift1_no_orthogonal_commuting_rs`)**: no two
     orthogonal isometries `r, s` (`r^* · s = 0`) can commute with flat multiplicity-1 `lift(1, ·)`
     on $\mathcal{P}_{\ge 1}$, establishing that 2-adic slot-paired localized actions (Part 4) are
     both necessary and sufficient for full $\Lambda^*$.
6. **Part 6 — S8S10 Fan-Collision `ANN` ↔ GoI Non-Null Diagonal (`fan_pairing_iff_goi_nonzero_path`) & Master Synthesis**:
   - Proves both the raw Pure-$F^+$ `LSRope` equivalence (`pureFPlus_ann_iff_loop_fixes_base`)
     and the full $\Lambda^*$ / $\Phi$-embedded correspondence **`fan_pairing_iff_goi_nonzero_path`**:
     an S8S10 fan-collision `ANN` (`(p_A w)(o) = p_B(o)`) holds iff the composed GoI path weight
     `p_B^* · w · p_A` stabilizes the base point `o` (implying a non-null diagonal in $\Lambda^*$).
   - Proves **`orthogonal_goi_path_forbids_ann`** (zero GoI path forbids `ANN`) and the
     unified **`dynamic_algebra_thompson_embed_master`** theorem.
-/

namespace S8S10.DynamicAlgebraThompsonEmbed

/-! ============================================================================
    PART 1 — Pure-$F^+$ State Space $\mathcal{P}$ (`CanonPoint`), Dyadic
             Cylinders & Thompson-$F$ (`LSRope`)
    ============================================================================ -/

/-- Strip all trailing `true` bits from a finite bitstring (`stk · 1^∞` canonicalization). -/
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
  simp [stripOnes] at h
  exact h

theorem canon_of_cons_true {rest : List Bool} (h : stripOnes (true :: rest) = true :: rest) :
    rest ≠ [] ∧ stripOnes rest = rest := by
  simp only [stripOnes] at h
  cases hs : stripOnes rest with
  | nil => rw [hs] at h; cases h
  | cons c cs =>
    rw [hs] at h
    injection h with _ hrest
    refine ⟨?_, ?_⟩
    · intro hc
      rw [hc] at hrest
      cases hrest
    · exact hrest

theorem canon_cons_false {rest : List Bool} (h : stripOnes rest = rest) :
    stripOnes (false :: rest) = false :: rest := by
  simp [stripOnes, h]

theorem canon_cons_true_of_ne_nil {rest : List Bool} (h : stripOnes rest = rest) (hne : rest ≠ []) :
    stripOnes (true :: rest) = true :: rest := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [stripOnes, h]

/-- Canonical complemented bitstrings $\mathcal{B} = \{ \text{stk} \in \{0,1\}^* \mid \text{stripOnes}(\text{stk}) = \text{stk} \}$
    representing eventually-`1` dyadic streams $\text{stk} \cdot 1^\infty \in (0, 1] \cap \mathbb{Z}[1/2]$. -/
structure CanonBits where
  bits : List Bool
  canon : stripOnes bits = bits
  deriving DecidableEq

@[ext] theorem CanonBits.ext {a b : CanonBits} (h : a.bits = b.bits) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

/-- Canonical empty bitstring `[]` (representing $1^\infty$, i.e. right endpoint $1$). -/
def CanonBits.empty : CanonBits := ⟨[], rfl⟩

/-- Left dyadic half-cylinder injection `0 · (stk · 1^∞) ∈ (0, 1/2]`. -/
def push0 (b : CanonBits) : CanonBits :=
  ⟨false :: b.bits, canon_cons_false b.canon⟩

/-- Right dyadic half-cylinder injection `1 · (stk · 1^∞) ∈ (1/2, 1]`. -/
def push1 (b : CanonBits) : CanonBits :=
  match h : b.bits with
  | [] => ⟨[], rfl⟩
  | c :: rest =>
    ⟨true :: c :: rest,
      canon_cons_true_of_ne_nil (h ▸ b.canon) (by intro hc; cases hc)⟩

/-- Partial inverse of `push0` (defined strictly on left half-cylinder `false :: rest`). -/
def pop0 (b : CanonBits) : Option CanonBits :=
  match h : b.bits with
  | false :: rest => some ⟨rest, canon_of_cons_false (h ▸ b.canon)⟩
  | _ => none

/-- Partial inverse of `push1` (defined strictly on right half-cylinder `[]` or `true :: rest`). -/
def pop1 (b : CanonBits) : Option CanonBits :=
  match h : b.bits with
  | [] => some ⟨[], rfl⟩
  | true :: rest => some ⟨rest, (canon_of_cons_true (h ▸ b.canon)).2⟩
  | false :: _ => none

theorem pop0_push0 (b : CanonBits) : pop0 (push0 b) = some b := by
  rcases b with ⟨stk, h⟩
  rfl

theorem pop1_push1 (b : CanonBits) : pop1 (push1 b) = some b := by
  rcases b with ⟨stk, h⟩
  cases stk with
  | nil => rfl
  | cons c cs => rfl

theorem pop0_push1 (b : CanonBits) : pop0 (push1 b) = none := by
  rcases b with ⟨stk, h⟩
  cases stk with
  | nil => rfl
  | cons c cs => rfl

theorem pop1_push0 (b : CanonBits) : pop1 (push0 b) = none := by
  rcases b with ⟨stk, h⟩
  rfl

theorem push0_of_pop0 {x y : CanonBits} (h : pop0 x = some y) : push0 y = x := by
  rcases x with ⟨stk, hx⟩
  cases stk with
  | nil => simp [pop0] at h
  | cons c cs =>
    cases c
    · simp only [pop0, Option.some.injEq] at h
      subst h
      rfl
    · simp [pop0] at h

theorem push1_of_pop1 {x y : CanonBits} (h : pop1 x = some y) : push1 y = x := by
  rcases x with ⟨stk, hx⟩
  cases stk with
  | nil =>
    simp only [pop1, Option.some.injEq] at h
    subst h
    rfl
  | cons c cs =>
    cases c
    · simp [pop1] at h
    · simp only [pop1, Option.some.injEq] at h
      have hne := (canon_of_cons_true hx).1
      cases cs with
      | nil => exact absurd rfl hne
      | cons d ds =>
        subst h
        rfl

theorem pop0_eq_some_iff (x y : CanonBits) : pop0 x = some y ↔ push0 y = x :=
  ⟨push0_of_pop0, fun h => h ▸ pop0_push0 y⟩

theorem pop1_eq_some_iff (x y : CanonBits) : pop1 x = some y ↔ push1 y = x :=
  ⟨push1_of_pop1, fun h => h ▸ pop1_push1 y⟩

theorem push0_ne_push1 (a b : CanonBits) : push0 a ≠ push1 b := by
  intro h
  have := congrArg pop0 h
  rw [pop0_push0, pop0_push1] at this
  cases this

theorem pop0_or_pop1_some (x : CanonBits) :
    (∃ y, pop0 x = some y) ∨ (∃ y, pop1 x = some y) := by
  rcases x with ⟨stk, h⟩
  cases stk with
  | nil => exact Or.inr ⟨⟨[], rfl⟩, rfl⟩
  | cons b rest =>
    cases b
    · exact Or.inl ⟨⟨rest, canon_of_cons_false h⟩, rfl⟩
    · exact Or.inr ⟨⟨rest, (canon_of_cons_true h).2⟩, rfl⟩

/-- Push a finite dyadic bit-prefix `w` onto a canonical bitstring `b`. -/
def pushBits : List Bool → CanonBits → CanonBits
  | [], b => b
  | false :: ws, b => push0 (pushBits ws b)
  | true :: ws, b => push1 (pushBits ws b)

/-- Pop a finite dyadic bit-prefix `w` from a canonical bitstring `b`. -/
def popBits : List Bool → CanonBits → Option CanonBits
  | [], b => some b
  | false :: ws, b => (pop0 b).bind (popBits ws)
  | true :: ws, b => (pop1 b).bind (popBits ws)

@[simp] theorem pushBits_nil (b : CanonBits) : pushBits [] b = b := rfl

@[simp] theorem popBits_nil (b : CanonBits) : popBits [] b = some b := rfl

theorem pushBits_append (w1 w2 : List Bool) (b : CanonBits) :
    pushBits (w1 ++ w2) b = pushBits w1 (pushBits w2 b) := by
  induction w1 with
  | nil => rfl
  | cons c ws ih =>
    cases c <;> simp [pushBits, ih]

theorem popBits_pushBits (w : List Bool) (b : CanonBits) :
    popBits w (pushBits w b) = some b := by
  induction w with
  | nil => rfl
  | cons c ws ih =>
    cases c
    · simp [pushBits, popBits, pop0_push0, ih]
    · simp [pushBits, popBits, pop1_push1, ih]

theorem pushBits_of_popBits (w : List Bool) {x y : CanonBits} (h : popBits w x = some y) :
    pushBits w y = x := by
  induction w generalizing x with
  | nil =>
    simp only [popBits, Option.some.injEq] at h
    exact h.symm
  | cons c ws ih =>
    cases c
    · simp only [popBits] at h
      cases h0 : pop0 x with
      | none => rw [h0] at h; cases h
      | some z =>
        rw [h0] at h
        simp only [Option.bind_some] at h
        rw [pushBits, ih h, push0_of_pop0 h0]
    · simp only [popBits] at h
      cases h1 : pop1 x with
      | none => rw [h1] at h; cases h
      | some z =>
        rw [h1] at h
        simp only [Option.bind_some] at h
        rw [pushBits, ih h, push1_of_pop1 h1]

theorem pushBits_injective (w : List Bool) {a b : CanonBits}
    (h : pushBits w a = pushBits w b) : a = b := by
  have h1 := congrArg (popBits w) h
  rw [popBits_pushBits, popBits_pushBits] at h1
  injection h1

/-- **Dyadic Cylinder Prefix Compatibility (`cyl_prefix_compat`)**:
    If the same canonical bitstring lies in both cylinder `w1` and cylinder `w2`
    (`pushBits w1 b1 = pushBits w2 b2`), then one prefix extends the other and the
    tails satisfy the exact corresponding push equation! -/
theorem cyl_prefix_compat :
    ∀ (w1 w2 : List Bool) (b1 b2 : CanonBits),
      pushBits w1 b1 = pushBits w2 b2 →
      (∃ d : List Bool, w2 = w1 ++ d ∧ b1 = pushBits d b2) ∨
      (∃ d : List Bool, w1 = w2 ++ d ∧ b2 = pushBits d b1)
  | [], w2, b1, b2, h => Or.inl ⟨w2, rfl, h⟩
  | w1, [], b1, b2, h => Or.inr ⟨w1, rfl, h.symm⟩
  | c1 :: u1, c2 :: u2, b1, b2, h => by
    cases c1 <;> cases c2
    · simp only [pushBits] at h
      have hsub : pushBits u1 b1 = pushBits u2 b2 := by
        have hp := congrArg pop0 h
        rw [pop0_push0, pop0_push0] at hp
        injection hp
      rcases cyl_prefix_compat u1 u2 b1 b2 hsub with ⟨d, hw, hb⟩ | ⟨d, hw, hb⟩
      · exact Or.inl ⟨d, by simp [hw], hb⟩
      · exact Or.inr ⟨d, by simp [hw], hb⟩
    · simp only [pushBits] at h
      exact absurd h (push0_ne_push1 _ _)
    · simp only [pushBits] at h
      exact absurd h.symm (push0_ne_push1 _ _)
    · simp only [pushBits] at h
      have hsub : pushBits u1 b1 = pushBits u2 b2 := by
        have hp := congrArg pop1 h
        rw [pop1_push1, pop1_push1] at hp
        injection hp
      rcases cyl_prefix_compat u1 u2 b1 b2 hsub with ⟨d, hw, hb⟩ | ⟨d, hw, hb⟩
      · exact Or.inl ⟨d, by simp [hw], hb⟩
      · exact Or.inr ⟨d, by simp [hw], hb⟩

/-- **Pure-$F^+$ Canonical Dyadic State Space $\mathcal{P} = \mathbb{N} \times \{0,1\}^*_{\text{canon}}$**:
    Exact same `CanonPoint` representation as `S8S10.LambdascopeFPlus`. -/
structure CanonPoint where
  slot : Nat
  stk : List Bool
  canon : stripOnes stk = stk
  deriving DecidableEq

@[ext] theorem CanonPoint.ext {a b : CanonPoint} (hs : a.slot = b.slot) (hstk : a.stk = b.stk) :
    a = b := by
  cases a; cases b; simp only at hs hstk; subst hs; subst hstk; rfl

/-- Canonical origin `(0, [])` ($\Psi = 1$). -/
def CanonPoint.zero : CanonPoint := ⟨0, [], rfl⟩

/-- Canonical base point `(1, [])` ($\Psi = 2$, inside $\mathcal{P}_{\ge 1}$). -/
def CanonPoint.base1 : CanonPoint := ⟨1, [], rfl⟩

/-- Extract the `CanonBits` component of a `CanonPoint`. -/
def CanonPoint.toBits (x : CanonPoint) : CanonBits := ⟨x.stk, x.canon⟩

/-- Construct a `CanonPoint` from a slot and `CanonBits`. -/
def CanonPoint.ofBits (s : Nat) (b : CanonBits) : CanonPoint := ⟨s, b.bits, b.canon⟩

@[simp] theorem toBits_ofBits (s : Nat) (b : CanonBits) : (CanonPoint.ofBits s b).toBits = b := rfl

/-! ### Exact Thompson-$F$ Generators (`evalStepFwd`, `evalStepBwd`) & 5-Kind `LSRope` -/

/-- Exact action of Thompson's group $F$ generator $x_m = f_m$ (`bshift m +1`) on `CanonPoint`. -/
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

/-- Exact action of inverse Thompson's group $F$ generator $x_m^{-1} = f_m^{-1}$ (`bshift m -1`). -/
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
    evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
  simp [evalStepFwd, h]

theorem evalStepFwd_eq_nil (m : Nat) :
    evalStepFwd m ⟨m, [], rfl⟩ = ⟨m + 1, [], rfl⟩ := by
  simp [evalStepFwd]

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
    evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by
  simp [evalStepBwd, h]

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

theorem evalStepBwd_evalStepFwd (m : Nat) (x : CanonPoint) :
    evalStepBwd m (evalStepFwd m x) = x := by
  rcases x with ⟨s, stk, hcan⟩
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

theorem evalStepFwd_evalStepBwd (m : Nat) (x : CanonPoint) :
    evalStepFwd m (evalStepBwd m x) = x := by
  rcases x with ⟨s, stk, hcan⟩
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

/-- **Thompson's Group $F$ Defining Relation (`thompson_F_relation`)**:
    For `m1 < m2`, `f_{m1} (f_{m2} x) = f_{m2 + 1} (f_{m1} x)` on EVERY `CanonPoint`. -/
theorem thompson_F_relation {m1 m2 : Nat} (hlt : m1 < m2) (x : CanonPoint) :
    evalStepFwd m1 (evalStepFwd m2 x) = evalStepFwd (m2 + 1) (evalStepFwd m1 x) := by
  rcases x with ⟨s, stk, hcan⟩
  by_cases h1 : s < m1
  · rw [evalStepFwd_lt (by omega : s < m2), evalStepFwd_lt h1,
        evalStepFwd_lt (by omega : s < m2 + 1)]
  · by_cases he1 : s = m1
    · subst s
      rw [evalStepFwd_lt hlt]
      cases stk with
      | nil =>
        rw [evalStepFwd_eq_nil, evalStepFwd_lt (by omega : m1 + 1 < m2 + 1)]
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
          | nil =>
            rw [evalStepFwd_eq_nil, evalStepFwd_gt (by omega : m1 < m2 + 1), evalStepFwd_eq_nil]
          | cons b rest =>
            cases b
            · rw [evalStepFwd_eq_false, evalStepFwd_gt hlt, evalStepFwd_eq_false]
            · rw [evalStepFwd_eq_true, evalStepFwd_gt (by omega : m1 < m2 + 1), evalStepFwd_eq_true]
        · have hgt2 : m2 < s := by omega
          rw [evalStepFwd_gt hgt2, evalStepFwd_gt (by omega : m1 < s + 1),
              evalStepFwd_gt (by omega : m1 < s), evalStepFwd_gt (by omega : m2 + 1 < s + 1)]

/-- Iterated forward/backward unit Thompson-$F$ shifts. -/
def iterStepFwd (m : Nat) : Nat → CanonPoint → CanonPoint
  | 0, x => x
  | k + 1, x => evalStepFwd m (iterStepFwd m k x)

def iterStepBwd (m : Nat) : Nat → CanonPoint → CanonPoint
  | 0, x => x
  | k + 1, x => evalStepBwd m (iterStepBwd m k x)

theorem iterStepBwd_iterStepFwd (m k : Nat) (x : CanonPoint) :
    iterStepBwd m k (iterStepFwd m k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hstep : ∀ n y, iterStepFwd m (n + 1) y = iterStepFwd m n (evalStepFwd m y) := by
      intro n
      induction n with
      | zero => intro y; rfl
      | succ n ihn =>
        intro y
        change evalStepFwd m (iterStepFwd m (n + 1) y) =
          evalStepFwd m (iterStepFwd m n (evalStepFwd m y))
        rw [ihn]
    rw [hstep]
    simp only [iterStepBwd]
    rw [ih (evalStepFwd m x), evalStepBwd_evalStepFwd]

theorem iterStepFwd_iterStepBwd (m k : Nat) (x : CanonPoint) :
    iterStepFwd m k (iterStepBwd m k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hstep : ∀ n y, iterStepBwd m (n + 1) y = iterStepBwd m n (evalStepBwd m y) := by
      intro n
      induction n with
      | zero => intro y; rfl
      | succ n ihn =>
        intro y
        change evalStepBwd m (iterStepBwd m (n + 1) y) =
          evalStepBwd m (iterStepBwd m n (evalStepBwd m y))
        rw [ihn]
    rw [hstep]
    simp only [iterStepFwd]
    rw [ih (evalStepBwd m x), evalStepFwd_evalStepBwd]

/-- Signed Thompson-$F$ generator atom `f_m^k` (`bshift m k`). -/
structure BShiftOp where
  m : Nat
  k : Int
  deriving Repr, DecidableEq

def bshiftInv (op : BShiftOp) : BShiftOp := ⟨op.m, -op.k⟩

def evalBShift (op : BShiftOp) (x : CanonPoint) : CanonPoint :=
  if 0 ≤ op.k then iterStepFwd op.m op.k.toNat x
  else iterStepBwd op.m (-op.k).toNat x

theorem evalBShift_inv_right (op : BShiftOp) (x : CanonPoint) :
    evalBShift (bshiftInv op) (evalBShift op x) = x := by
  rcases op with ⟨m, k⟩
  unfold evalBShift bshiftInv
  simp only []
  by_cases h0 : k = 0
  · subst h0; simp [iterStepFwd]
  · by_cases hpos : 0 ≤ k
    · have hneg : ¬ (0 ≤ -k) := by omega
      simp only [hpos, hneg, ↓reduceIte, Int.neg_neg]
      exact iterStepBwd_iterStepFwd m k.toNat x
    · have hneg : 0 ≤ -k := by omega
      simp only [hpos, hneg, ↓reduceIte]
      exact iterStepFwd_iterStepBwd m (-k).toNat x

theorem evalBShift_inv_left (op : BShiftOp) (x : CanonPoint) :
    evalBShift op (evalBShift (bshiftInv op) x) = x := by
  have h := evalBShift_inv_right (bshiftInv op) x
  have hinv : bshiftInv (bshiftInv op) = op := by
    rcases op with ⟨m, k⟩
    simp [bshiftInv]
  rwa [hinv] at h

/-- Exact 5-kind Pure-$F^+$ `LSRope` AST (`id | bshift | cat | rev | lift`). -/
inductive LSRope where
  | id
  | bshift (op : BShiftOp)
  | cat (l r : LSRope)
  | rev (child : LSRope)
  | lift (child : LSRope) (d : Nat)
  deriving Repr, DecidableEq

/-- Directional total evaluator for `LSRope` (`cat l r` applies `l` first, then `r`). -/
def evalLSRopeDir : LSRope → Bool → CanonPoint → CanonPoint
  | .id, _, x => x
  | .bshift op, false, x => evalBShift op x
  | .bshift op, true, x => evalBShift (bshiftInv op) x
  | .cat l r, false, x => evalLSRopeDir r false (evalLSRopeDir l false x)
  | .cat l r, true, x => evalLSRopeDir l true (evalLSRopeDir r true x)
  | .rev child, isRev, x => evalLSRopeDir child (!isRev) x
  | .lift child d, isRev, x =>
    if x.slot < d then x
    else
      let y := evalLSRopeDir child isRev ⟨x.slot - d, x.stk, x.canon⟩
      ⟨y.slot + d, y.stk, y.canon⟩

/-- Total forward evaluation of `LSRope` on `CanonPoint`. -/
def evalLSRope (r : LSRope) (x : CanonPoint) : CanonPoint :=
  evalLSRopeDir r false x

@[simp] theorem evalLSRope_id (x : CanonPoint) : evalLSRope .id x = x := rfl

@[simp] theorem evalLSRope_bshift (op : BShiftOp) (x : CanonPoint) :
    evalLSRope (.bshift op) x = evalBShift op x := rfl

@[simp] theorem evalLSRope_cat (l r : LSRope) (x : CanonPoint) :
    evalLSRope (.cat l r) x = evalLSRope r (evalLSRope l x) := rfl

/-- Pure-$F^+$ canonical Thompson-$F$ generators `x0` ($f_0$) and `del0` ($f_0^{-1}$). -/
def x0Rope : LSRope := .bshift ⟨0, 1⟩
def del0Rope : LSRope := .bshift ⟨0, -1⟩

theorem evalLSRope_x0 (x : CanonPoint) : evalLSRope x0Rope x = evalStepFwd 0 x := rfl
theorem evalLSRope_del0 (x : CanonPoint) : evalLSRope del0Rope x = evalStepBwd 0 x := rfl

theorem evalLSRopeDir_inv (r : LSRope) (isRev : Bool) (x : CanonPoint) :
    evalLSRopeDir r (!isRev) (evalLSRopeDir r isRev x) = x := by
  induction r generalizing isRev x with
  | id => rfl
  | bshift op =>
    cases isRev
    · simp only [evalLSRopeDir, Bool.not_false]
      exact evalBShift_inv_right op x
    · simp only [evalLSRopeDir, Bool.not_true]
      exact evalBShift_inv_left op x
  | cat l r ihl ihr =>
    cases isRev
    · simp only [evalLSRopeDir, Bool.not_false]
      have h1 := ihr false (evalLSRopeDir l false x)
      simp only [Bool.not_false] at h1
      rw [h1]
      exact ihl false x
    · simp only [evalLSRopeDir, Bool.not_true]
      have h1 := ihl true (evalLSRopeDir r true x)
      simp only [Bool.not_true] at h1
      rw [h1]
      exact ihr true x
  | rev child ih =>
    simp only [evalLSRopeDir]
    exact ih (!isRev) x
  | lift child d ih =>
    simp only [evalLSRopeDir]
    by_cases hlt : x.slot < d
    · simp [hlt]
    · have hnot : ¬ ((evalLSRopeDir child isRev ⟨x.slot - d, x.stk, x.canon⟩).slot + d < d) := by
        omega
      simp only [hlt, hnot, ↓reduceIte, Nat.add_sub_cancel]
      have hinv := ih isRev ⟨x.slot - d, x.stk, x.canon⟩
      apply CanonPoint.ext
      · simp only [hinv]; omega
      · simp only [hinv]

theorem evalLSRope_rev_inv_right (r : LSRope) (x : CanonPoint) :
    evalLSRope (.cat r (.rev r)) x = x :=
  evalLSRopeDir_inv r false x

theorem evalLSRope_rev_inv_left (r : LSRope) (x : CanonPoint) :
    evalLSRope (.cat (.rev r) r) x = x := by
  simpa [evalLSRope, evalLSRopeDir] using evalLSRopeDir_inv r true x

theorem evalLSRope_lift_below (r : LSRope) (d : Nat) (x : CanonPoint) (hlt : x.slot < d) :
    evalLSRope (.lift r d) x = x := by
  simp [evalLSRope, evalLSRopeDir, hlt]

theorem evalLSRope_lift_equivariant (r : LSRope) (d s : Nat) (stk : List Bool)
    (hcan : stripOnes stk = stk) :
    let y := evalLSRope r ⟨s, stk, hcan⟩
    evalLSRope (.lift r d) ⟨s + d, stk, hcan⟩ = ⟨y.slot + d, y.stk, y.canon⟩ := by
  have hnot : ¬ (s + d < d) := by omega
  simp [evalLSRope, evalLSRopeDir, hnot]

theorem evalLSRope_lift_cat (a b : LSRope) (d : Nat) (x : CanonPoint) :
    evalLSRope (.lift (.cat a b) d) x = evalLSRope (.cat (.lift a d) (.lift b d)) x := by
  simp only [evalLSRope, evalLSRopeDir]
  by_cases hd : x.slot < d
  · simp [hd]
  · have hnot : ¬ ((evalLSRopeDir a false ⟨x.slot - d, x.stk, x.canon⟩).slot + d < d) := by omega
    simp [hd, hnot]

theorem evalLSRope_lift_rev (a : LSRope) (d : Nat) (x : CanonPoint) :
    evalLSRope (.lift (.rev a) d) x = evalLSRope (.rev (.lift a d)) x := rfl

theorem evalLSRope_lift_lift (a : LSRope) (d1 d2 : Nat) (x : CanonPoint) :
    evalLSRope (.lift (.lift a d1) d2) x = evalLSRope (.lift a (d1 + d2)) x := by
  simp only [evalLSRope, evalLSRopeDir]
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

/-! ### Explicit Pure-$F^+$ `LSRope` Constructions for Slot Shifts & Affine Dyadic Cylinder Isomorphisms -/

theorem iterStepFwd0_pos (k s : Nat) (hs : 1 ≤ s) (b : CanonBits) :
    iterStepFwd 0 k (CanonPoint.ofBits s b) = CanonPoint.ofBits (s + k) b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepFwd]
    rw [ih]
    simp only [CanonPoint.ofBits]
    rw [evalStepFwd_gt (by omega : 0 < s + k)]
    exact CanonPoint.ext (by simp; omega) rfl

theorem iterStepBwd0_pos (k s : Nat) (hs : k + 1 ≤ s) (b : CanonBits) :
    iterStepBwd 0 k (CanonPoint.ofBits s b) = CanonPoint.ofBits (s - k) b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterStepBwd]
    rw [ih (by omega : k + 1 ≤ s)]
    simp only [CanonPoint.ofBits]
    rw [evalStepBwd_gt1 (by omega : 0 + 1 < s - k)]
    exact CanonPoint.ext (by simp; omega) rfl

/-- Explicit Thompson-$F$ slot-shift rope $x_0^{n_2 - n_1}$ mapping slot `n1 ≥ 1` identically onto slot `n2 ≥ 1`. -/
def slotShiftRope (n1 n2 : Nat) : LSRope :=
  .bshift ⟨0, (n2 : Int) - (n1 : Int)⟩

theorem evalLSRope_slotShiftRope {n1 n2 : Nat} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2) (b : CanonBits) :
    evalLSRope (slotShiftRope n1 n2) (CanonPoint.ofBits n1 b) = CanonPoint.ofBits n2 b := by
  simp only [slotShiftRope, evalLSRope_bshift, evalBShift]
  by_cases hle : (0 : Int) ≤ (n2 : Int) - (n1 : Int)
  · simp only [hle, ↓reduceIte]
    rw [iterStepFwd0_pos _ n1 h1 b]
    have heq : n1 + ((n2 : Int) - (n1 : Int)).toNat = n2 := by omega
    rw [heq]
  · simp only [hle, ↓reduceIte]
    have hsub : (-((n2 : Int) - (n1 : Int))).toNat + 1 ≤ n1 := by omega
    rw [iterStepBwd0_pos _ n1 hsub b]
    have heq : n1 - (-((n2 : Int) - (n1 : Int))).toNat = n2 := by omega
    rw [heq]

/-- Explicit Thompson-$F$ left half-cylinder morphism $f_n^{-1}$ on slot `n ≥ 1`. -/
def leftHalfRope (n : Nat) : LSRope := .bshift ⟨n, -1⟩

/-- Explicit Thompson-$F$ right half-cylinder morphism $f_n^{-1} \circ f_{n-1}$ on slot `n ≥ 1`. -/
def rightHalfRope (n : Nat) : LSRope :=
  .cat (.bshift ⟨n - 1, 1⟩) (.bshift ⟨n, -1⟩)

theorem evalLSRope_leftHalfRope (n : Nat) (b : CanonBits) :
    evalLSRope (leftHalfRope n) (CanonPoint.ofBits n b) = CanonPoint.ofBits n (push0 b) := by
  rcases b with ⟨stk, hcan⟩
  simp only [leftHalfRope, evalLSRope_bshift, evalBShift, CanonPoint.ofBits, push0]
  have hneg : ¬ ((0 : Int) ≤ -1) := by omega
  simp only [hneg, ↓reduceIte]
  exact evalStepBwd_eq n stk hcan

theorem evalLSRope_rightHalfRope {n : Nat} (hn : 1 ≤ n) (b : CanonBits) :
    evalLSRope (rightHalfRope n) (CanonPoint.ofBits n b) = CanonPoint.ofBits n (push1 b) := by
  rcases b with ⟨stk, hcan⟩
  simp only [rightHalfRope, evalLSRope_cat, evalLSRope_bshift, evalBShift, CanonPoint.ofBits]
  have hpos : (0 : Int) ≤ 1 := by omega
  have hneg : ¬ ((0 : Int) ≤ -1) := by omega
  simp only [hpos, hneg, ↓reduceIte]
  change evalStepBwd n (evalStepFwd (n - 1) ⟨n, stk, hcan⟩) = _
  rw [evalStepFwd_gt (by omega : n - 1 < n)]
  cases stk with
  | nil =>
    rw [evalStepBwd_eq1_nil]
    rfl
  | cons c cs =>
    rw [evalStepBwd_eq1_cons]
    rfl

/-- Explicit Thompson-$F$ `LSRope` pushing a finite dyadic prefix `w` inside slot `n ≥ 1`. -/
def pushBitsRope (n : Nat) : List Bool → LSRope
  | [] => .id
  | false :: ws => .cat (pushBitsRope n ws) (leftHalfRope n)
  | true :: ws => .cat (pushBitsRope n ws) (rightHalfRope n)

theorem evalLSRope_pushBitsRope {n : Nat} (hn : 1 ≤ n) (w : List Bool) (b : CanonBits) :
    evalLSRope (pushBitsRope n w) (CanonPoint.ofBits n b) =
      CanonPoint.ofBits n (pushBits w b) := by
  induction w with
  | nil => rfl
  | cons c ws ih =>
    cases c
    · simp only [pushBitsRope, evalLSRope_cat, ih, pushBits]
      exact evalLSRope_leftHalfRope n (pushBits ws b)
    · simp only [pushBitsRope, evalLSRope_cat, ih, pushBits]
      exact evalLSRope_rightHalfRope hn (pushBits ws b)

/-- Explicit Pure-$F^+$ Thompson-$F$ morphism mapping any positive dyadic cylinder
    `Cyl(n1, w1)` affinely and bijectively onto `Cyl(n2, w2)` (`1 ≤ n1, 1 ≤ n2`). -/
def cylIsoRope (n1 : Nat) (w1 : List Bool) (n2 : Nat) (w2 : List Bool) : LSRope :=
  .cat (.rev (pushBitsRope n1 w1)) (.cat (slotShiftRope n1 n2) (pushBitsRope n2 w2))

/-- **Exact Affine Cylinder Isomorphism Theorem (`evalLSRope_cylIsoRope`)**:
    For ALL `1 ≤ n1, 1 ≤ n2`, ALL dyadic prefixes `w1, w2`, and ALL `b : CanonBits`,
    `cylIsoRope n1 w1 n2 w2` maps `(n1, pushBits w1 b)` to `(n2, pushBits w2 b)`! -/
theorem evalLSRope_cylIsoRope {n1 n2 : Nat} (h1 : 1 ≤ n1) (h2 : 1 ≤ n2)
    (w1 w2 : List Bool) (b : CanonBits) :
    evalLSRope (cylIsoRope n1 w1 n2 w2) (CanonPoint.ofBits n1 (pushBits w1 b)) =
      CanonPoint.ofBits n2 (pushBits w2 b) := by
  simp only [cylIsoRope, evalLSRope_cat]
  have hrev : evalLSRope (.rev (pushBitsRope n1 w1)) (CanonPoint.ofBits n1 (pushBits w1 b)) =
      CanonPoint.ofBits n1 b := by
    rw [← evalLSRope_pushBitsRope h1 w1 b]
    exact evalLSRope_rev_inv_right (pushBitsRope n1 w1) (CanonPoint.ofBits n1 b)
  rw [hrev, evalLSRope_slotShiftRope h1 h2 b, evalLSRope_pushBitsRope h2 w2 b]

/-! ============================================================================
    PART 2 — Exact 2-Adic Exponential Pairing & Inverse Semigroup `PBijection`
    ============================================================================ -/

theorem pow2_pos (a : Nat) : 0 < 2 ^ a :=
  Nat.pow_pos (by decide : 0 < 2)

theorem lt_two_pow (a : Nat) : a < 2 ^ a := by
  induction a with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have hp := pow2_pos k
    omega

/-- Exact 2-adic pairing bijection $\mathbb{N} \times \mathbb{N} \xrightarrow{\sim} \mathbb{N}$:
    `pairNat a s = 2^a * (2*s + 1) - 1`.
    Notice `pairNat 0 s = 2 * s ≥ s`, so dereliction `pairNat 0 s + 1 ↦ s + 1` is ALWAYS
    a pure non-positive shift `del0^s` (and literally `del0` at `s = 1`)! -/
def pairNat (a s : Nat) : Nat :=
  2 ^ a * (2 * s + 1) - 1

theorem pairNat_add_one (a s : Nat) : pairNat a s + 1 = 2 ^ a * (2 * s + 1) := by
  unfold pairNat
  have hp := pow2_pos a
  have hge : 1 ≤ 2 ^ a * (2 * s + 1) := by
    have : 2 ^ a * 1 ≤ 2 ^ a * (2 * s + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  omega

theorem pairNat_zero (s : Nat) : pairNat 0 s = 2 * s := by
  simp [pairNat]

/-- Fuel-based structural inverse of `k ↦ 2^a * (2*s + 1)` on positive naturals `k ≥ 1`. -/
def unpairPosFuel : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | fuel + 1, k =>
    if k % 2 = 0 then
      let res := unpairPosFuel fuel (k / 2)
      (res.1 + 1, res.2)
    else
      (0, k / 2)

/-- Exact inverse `unpairNat : Nat → Nat × Nat` of `pairNat`. -/
def unpairNat (n : Nat) : Nat × Nat :=
  unpairPosFuel (n + 1) (n + 1)

theorem unpairPosFuel_exact (fuel a s : Nat) (hfuel : a < fuel) :
    unpairPosFuel fuel (2 ^ a * (2 * s + 1)) = (a, s) := by
  induction a generalizing fuel with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [unpairPosFuel, Nat.pow_zero, Nat.one_mul]
      have hodd : (2 * s + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]
      have hdiv : (2 * s + 1) / 2 = s := by omega
      rw [hdiv]
  | succ a ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [unpairPosFuel, Nat.pow_succ]
      have hmul : 2 ^ a * 2 * (2 * s + 1) = (2 ^ a * (2 * s + 1)) * 2 := by ac_rfl
      rw [hmul]
      have heven : (2 ^ a * (2 * s + 1)) * 2 % 2 = 0 := by omega
      have hdiv : (2 ^ a * (2 * s + 1)) * 2 / 2 = 2 ^ a * (2 * s + 1) := by omega
      simp only [heven, ↓reduceIte, hdiv]
      rw [ih f (by omega)]

theorem unpairPosFuel_sound (fuel k : Nat) (hk : 0 < k) (hle : k ≤ fuel) :
    2 ^ (unpairPosFuel fuel k).1 * (2 * (unpairPosFuel fuel k).2 + 1) = k := by
  induction fuel generalizing k with
  | zero => omega
  | succ f ih =>
    simp only [unpairPosFuel]
    by_cases heven : k % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hpos : 0 < k / 2 := by omega
      have hle' : k / 2 ≤ f := by omega
      have hrec := ih (k / 2) hpos hle'
      rw [Nat.pow_succ]
      have hmul : 2 ^ (unpairPosFuel f (k / 2)).1 * 2 * (2 * (unpairPosFuel f (k / 2)).2 + 1) =
          (2 ^ (unpairPosFuel f (k / 2)).1 * (2 * (unpairPosFuel f (k / 2)).2 + 1)) * 2 := by
        ac_rfl
      rw [hmul, hrec]
      omega
    · simp only [heven, ↓reduceIte, Nat.pow_zero, Nat.one_mul]
      omega

theorem unpairNat_pairNat (a s : Nat) : unpairNat (pairNat a s) = (a, s) := by
  unfold unpairNat
  rw [pairNat_add_one]
  have hlt : a < 2 ^ a * (2 * s + 1) := by
    have h1 := lt_two_pow a
    have h2 : 2 ^ a * 1 ≤ 2 ^ a * (2 * s + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  exact unpairPosFuel_exact _ a s hlt

theorem pairNat_unpairNat (n : Nat) : pairNat (unpairNat n).1 (unpairNat n).2 = n := by
  have h := unpairPosFuel_sound (n + 1) (n + 1) (by omega) (Nat.le_refl _)
  have h1 := pairNat_add_one (unpairNat n).1 (unpairNat n).2
  unfold unpairNat at h1 ⊢
  omega

theorem pairNat_injective {a1 s1 a2 s2 : Nat} (h : pairNat a1 s1 = pairNat a2 s2) :
    a1 = a2 ∧ s1 = s2 := by
  have h1 := congrArg unpairNat h
  rw [unpairNat_pairNat, unpairNat_pairNat] at h1
  exact Prod.mk.inj h1

/-! ### Generic Inverse Semigroup of Partial Bijections `PBijection α` -/

/-- Exact partial bijection on a type `α`: a pair of partial maps `fwd, bwd : α → Option α`
    that are exact mutual partial inverses. -/
structure PBijection (α : Type) where
  fwd : α → Option α
  bwd : α → Option α
  fwd_bwd : ∀ x y, fwd x = some y → bwd y = some x
  bwd_fwd : ∀ x y, bwd y = some x → fwd x = some y

/-- Pointwise extensional equivalence of partial bijections. -/
def SemEq {α : Type} (u v : PBijection α) : Prop :=
  ∀ x, u.fwd x = v.fwd x

theorem SemEq.refl {α : Type} (u : PBijection α) : SemEq u u := fun _ => rfl

theorem SemEq.symm {α : Type} {u v : PBijection α} (h : SemEq u v) : SemEq v u :=
  fun x => (h x).symm

theorem SemEq.trans {α : Type} {u v w : PBijection α} (h1 : SemEq u v) (h2 : SemEq v w) :
    SemEq u w := fun x => (h1 x).trans (h2 x)

theorem SemEq.bwd_eq {α : Type} {u v : PBijection α} (h : SemEq u v) (y : α) :
    u.bwd y = v.bwd y := by
  cases hu : u.bwd y with
  | none =>
    cases hv : v.bwd y with
    | none => rfl
    | some x =>
      have hf : v.fwd x = some y := v.bwd_fwd x y hv
      rw [← h x] at hf
      have hb := u.fwd_bwd x y hf
      rw [hu] at hb
      cases hb
  | some x =>
    have hf : u.fwd x = some y := u.bwd_fwd x y hu
    rw [h x] at hf
    exact (v.fwd_bwd x y hf).symm

theorem PBijection.fwd_inj {α : Type} (u : PBijection α) {x1 x2 y : α}
    (h1 : u.fwd x1 = some y) (h2 : u.fwd x2 = some y) : x1 = x2 := by
  have hb1 := u.fwd_bwd x1 y h1
  have hb2 := u.fwd_bwd x2 y h2
  rw [hb1] at hb2
  injection hb2

/-- Identity partial bijection `1`. -/
def PBijection.id (α : Type) : PBijection α where
  fwd := some
  bwd := some
  fwd_bwd := fun _ _ h => by injection h with h; subst h; rfl
  bwd_fwd := fun _ _ h => by injection h with h; subst h; rfl

/-- Zero (empty) partial bijection `0`. -/
def PBijection.zero (α : Type) : PBijection α where
  fwd := fun _ => none
  bwd := fun _ => none
  fwd_bwd := fun _ _ h => by cases h
  bwd_fwd := fun _ _ h => by cases h

/-- Involution `u^*` (swapping `fwd` and `bwd`). -/
def PBijection.inv {α : Type} (u : PBijection α) : PBijection α where
  fwd := u.bwd
  bwd := u.fwd
  fwd_bwd := fun x y h => u.bwd_fwd y x h
  bwd_fwd := fun x y h => u.fwd_bwd y x h

/-- Functional composition `u · v` (`(u · v)(x) = u(v(x))`, matching Girard–Danos–Regnier $\Lambda^*$). -/
def PBijection.comp {α : Type} (u v : PBijection α) : PBijection α where
  fwd := fun x => (v.fwd x).bind u.fwd
  bwd := fun z => (u.bwd z).bind v.bwd
  fwd_bwd := fun x z h => by
    cases hv : v.fwd x with
    | none => rw [hv] at h; cases h
    | some y =>
      rw [hv] at h
      simp only [Option.bind_some] at h
      rw [u.fwd_bwd y z h]
      simp only [Option.bind_some]
      exact v.fwd_bwd x y hv
  bwd_fwd := fun x z h => by
    cases hu : u.bwd z with
    | none => rw [hu] at h; cases h
    | some y =>
      rw [hu] at h
      simp only [Option.bind_some] at h
      rw [v.bwd_fwd x y h]
      simp only [Option.bind_some]
      exact u.bwd_fwd y z hu

/-- Diagrammatic (path-traversal) composition `u ; v := v · u` (apply `u` first, then `v`). -/
def PBijection.dcomp {α : Type} (u v : PBijection α) : PBijection α :=
  PBijection.comp v u

theorem comp_congr {α : Type} {u1 u2 v1 v2 : PBijection α}
    (hu : SemEq u1 u2) (hv : SemEq v1 v2) : SemEq (u1.comp v1) (u2.comp v2) := by
  intro x
  simp only [PBijection.comp, hv x]
  cases v2.fwd x with
  | none => rfl
  | some y => exact hu y

theorem inv_congr {α : Type} {u v : PBijection α} (h : SemEq u v) :
    SemEq u.inv v.inv :=
  fun y => h.bwd_eq y

theorem comp_assoc {α : Type} (u v w : PBijection α) :
    SemEq ((u.comp v).comp w) (u.comp (v.comp w)) := by
  intro x
  simp only [PBijection.comp]
  cases w.fwd x with
  | none => rfl
  | some y => rfl

theorem comp_id_left {α : Type} (u : PBijection α) :
    SemEq ((PBijection.id α).comp u) u := by
  intro x
  simp only [PBijection.comp, PBijection.id]
  cases u.fwd x <;> rfl

theorem comp_id_right {α : Type} (u : PBijection α) :
    SemEq (u.comp (PBijection.id α)) u :=
  fun _ => rfl

theorem comp_zero_left {α : Type} (u : PBijection α) :
    SemEq ((PBijection.zero α).comp u) (PBijection.zero α) := by
  intro x
  simp only [PBijection.comp, PBijection.zero]
  cases u.fwd x <;> rfl

theorem comp_zero_right {α : Type} (u : PBijection α) :
    SemEq (u.comp (PBijection.zero α)) (PBijection.zero α) :=
  fun _ => rfl

theorem inv_inv {α : Type} (u : PBijection α) : SemEq u.inv.inv u :=
  fun _ => rfl

theorem inv_comp {α : Type} (u v : PBijection α) :
    SemEq (u.comp v).inv (v.inv.comp u.inv) :=
  fun _ => rfl

theorem inv_id (α : Type) : SemEq (PBijection.id α).inv (PBijection.id α) :=
  fun _ => rfl

theorem inv_zero (α : Type) : SemEq (PBijection.zero α).inv (PBijection.zero α) :=
  fun _ => rfl

/-- **Inverse Semigroup Regularity (`pbijection_regular`)**:
    `u · u^* · u = u` and `u^* · u · u^* = u^*` for EVERY partial bijection `u`. -/
theorem pbijection_regular {α : Type} (u : PBijection α) :
    SemEq ((u.comp u.inv).comp u) u ∧ SemEq ((u.inv.comp u).comp u.inv) u.inv := by
  refine ⟨?_, ?_⟩
  · intro x
    simp only [PBijection.comp, PBijection.inv]
    cases hu : u.fwd x with
    | none => rfl
    | some y =>
      simp only [Option.bind_some]
      rw [u.fwd_bwd x y hu]
      simpa using hu
  · intro y
    simp only [PBijection.comp, PBijection.inv]
    cases hu : u.bwd y with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      rw [u.bwd_fwd x y hu]
      simpa using hu

/-- **Inverse Semigroup Idempotent Commutativity (`pbijection_idempotents_commute`)**:
    All domain/range projections `u · u^*` and `v · v^*` commute pairwise! -/
theorem pbijection_idempotents_commute {α : Type} (u v : PBijection α) :
    SemEq ((u.comp u.inv).comp (v.comp v.inv)) ((v.comp v.inv).comp (u.comp u.inv)) := by
  intro x
  simp only [PBijection.comp, PBijection.inv]
  cases hu : u.bwd x with
  | none =>
    cases hv : v.bwd x with
    | none => rfl
    | some y =>
      simp only [Option.bind_some, v.bwd_fwd y x hv, hu, Option.bind_none]
  | some a =>
    cases hv : v.bwd x with
    | none =>
      simp only [Option.bind_some, u.bwd_fwd a x hu, hv, Option.bind_none]
    | some b =>
      simp only [Option.bind_some, u.bwd_fwd a x hu, v.bwd_fwd b x hv, hu, hv]

/-- Exact disjointness between the image (range) of `v` and the domain of `u`. -/
def DisjointRangeDom {α : Type} (v u : PBijection α) : Prop :=
  ∀ x y, v.fwd x = some y → u.fwd y = none

theorem comp_eq_zero_iff_disjoint {α : Type} (u v : PBijection α) :
    SemEq (u.comp v) (PBijection.zero α) ↔ DisjointRangeDom v u := by
  constructor
  · intro h x y hv
    have hx := h x
    simp only [PBijection.comp, PBijection.zero, hv, Option.bind_some] at hx
    exact hx
  · intro h x
    simp only [PBijection.comp, PBijection.zero]
    cases hv : v.fwd x with
    | none => rfl
    | some y =>
      simp only [Option.bind_some]
      exact h x y hv

/-- Non-zero predicate on partial bijections: has at least one point in its domain. -/
def NonZeroPB {α : Type} (u : PBijection α) : Prop :=
  ∃ x y, u.fwd x = some y

theorem nonZeroPB_iff_not_zero {α : Type} (u : PBijection α) :
    NonZeroPB u → ¬ SemEq u (PBijection.zero α) := by
  rintro ⟨x, y, hxy⟩ hzero
  have hx := hzero x
  rw [hxy] at hx
  cases hx

/-! ============================================================================
    PART 3 — Exact Girard–Danos–Regnier Dynamic Algebra $\Lambda^*$
             (`LambdaTerm` & GoI Stack Model)
    ============================================================================ -/

/-- Exact GoI stack address space $\mathcal{S}_{\text{GoI}} = \mathbb{N} \times \mathcal{B}$:
    - `box : Nat` — exponential box/copy address (operated on by `d, r, s, t, e, !`),
    - `fan : CanonBits` — multiplicative / binary-tree fan stack (operated on by `p, q`). -/
abbrev GoIAddr := Nat × CanonBits

/-- Base point `o_GoI = (0, [])` of the GoI stack space. -/
def goiOrigin : GoIAddr := (0, CanonBits.empty)

/-- **Girard–Danos–Regnier Dynamic Algebra $\Lambda^*$ Syntax (`LambdaTerm`)**:
    Generated by multiplicative selectors `p, q`, contraction selectors `r, s`, digging `t`,
    dereliction `d`, level-exchange `e`, exponential functor `bang` (`!`), involution `inv` (`^*`),
    composition `comp` (`·`), identity `one` (`1`), and zero `zero` (`0`). -/
inductive LambdaTerm where
  | zero
  | one
  | p
  | q
  | r
  | s
  | t
  | d
  | e
  | comp (u v : LambdaTerm)
  | inv (u : LambdaTerm)
  | bang (u : LambdaTerm)
  deriving Repr, DecidableEq

/-- Multiplicative left selector `p : (n, b) ↦ (n, push0 b)`. -/
def goiP : PBijection GoIAddr where
  fwd := fun ⟨n, b⟩ => some (n, push0 b)
  bwd := fun ⟨n, b⟩ => (pop0 b).map (fun b' => (n, b'))
  fwd_bwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    injection h with h
    have hn : n1 = n2 := congrArg Prod.fst h
    have hb : push0 b1 = b2 := congrArg Prod.snd h
    subst hn; subst hb
    simp [pop0_push0]
  bwd_fwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    cases hp : pop0 b2 with
    | none => simp [hp] at h
    | some b' =>
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only []
      rw [push0_of_pop0 hp]

/-- Multiplicative right selector `q : (n, b) ↦ (n, push1 b)`. -/
def goiQ : PBijection GoIAddr where
  fwd := fun ⟨n, b⟩ => some (n, push1 b)
  bwd := fun ⟨n, b⟩ => (pop1 b).map (fun b' => (n, b'))
  fwd_bwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    injection h with h
    have hn : n1 = n2 := congrArg Prod.fst h
    have hb : push1 b1 = b2 := congrArg Prod.snd h
    subst hn; subst hb
    simp [pop1_push1]
  bwd_fwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    cases hp : pop1 b2 with
    | none => simp [hp] at h
    | some b' =>
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only []
      rw [push1_of_pop1 hp]

/-- Contraction left copy selector `r : (pairNat a s, b) ↦ (pairNat (2*a) s, b)`. -/
def goiR : PBijection GoIAddr where
  fwd := fun ⟨n, b⟩ =>
    let as := unpairNat n
    some (pairNat (2 * as.1) as.2, b)
  bwd := fun ⟨n, b⟩ =>
    let as := unpairNat n
    if as.1 % 2 = 0 then some (pairNat (as.1 / 2) as.2, b) else none
  fwd_bwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    injection h with h
    have hn : pairNat (2 * (unpairNat n1).1) (unpairNat n1).2 = n2 := congrArg Prod.fst h
    have hb : b1 = b2 := congrArg Prod.snd h
    subst hb; subst hn
    simp only [unpairNat_pairNat]
    have hev : 2 * (unpairNat n1).1 % 2 = 0 := by omega
    have hdiv : 2 * (unpairNat n1).1 / 2 = (unpairNat n1).1 := by omega
    simp only [hev, ↓reduceIte, hdiv, pairNat_unpairNat]
  bwd_fwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    by_cases hev : (unpairNat n2).1 % 2 = 0
    · simp only [hev, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [unpairNat_pairNat]
      have hm : 2 * ((unpairNat n2).1 / 2) = (unpairNat n2).1 := by omega
      rw [hm, pairNat_unpairNat]
    · simp [hev] at h

/-- Contraction right copy selector `s : (pairNat a s, b) ↦ (pairNat (2*a + 1) s, b)`. -/
def goiS : PBijection GoIAddr where
  fwd := fun ⟨n, b⟩ =>
    let as := unpairNat n
    some (pairNat (2 * as.1 + 1) as.2, b)
  bwd := fun ⟨n, b⟩ =>
    let as := unpairNat n
    if as.1 % 2 = 1 then some (pairNat (as.1 / 2) as.2, b) else none
  fwd_bwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    injection h with h
    have hn : pairNat (2 * (unpairNat n1).1 + 1) (unpairNat n1).2 = n2 := congrArg Prod.fst h
    have hb : b1 = b2 := congrArg Prod.snd h
    subst hb; subst hn
    simp only [unpairNat_pairNat]
    have hodd : (2 * (unpairNat n1).1 + 1) % 2 = 1 := by omega
    have hdiv : (2 * (unpairNat n1).1 + 1) / 2 = (unpairNat n1).1 := by omega
    simp only [hodd, ↓reduceIte, hdiv, pairNat_unpairNat]
  bwd_fwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    by_cases hodd : (unpairNat n2).1 % 2 = 1
    · simp only [hodd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [unpairNat_pairNat]
      have hm : 2 * ((unpairNat n2).1 / 2) + 1 = (unpairNat n2).1 := by omega
      rw [hm, pairNat_unpairNat]
    · simp [hodd] at h

/-- Dereliction `d : (pairNat 0 s, b) ↦ (s, b)` (defined iff outer exponential tag is `0`). -/
def goiD : PBijection GoIAddr where
  fwd := fun ⟨n, b⟩ =>
    let as := unpairNat n
    if as.1 = 0 then some (as.2, b) else none
  bwd := fun ⟨s, b⟩ => some (pairNat 0 s, b)
  fwd_bwd := fun ⟨n1, b1⟩ ⟨s2, b2⟩ h => by
    by_cases h0 : (unpairNat n1).1 = 0
    · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only []
      rw [← h0, pairNat_unpairNat]
    · simp [h0] at h
  bwd_fwd := fun ⟨n1, b1⟩ ⟨s2, b2⟩ h => by
    injection h with h
    have hn : pairNat 0 s2 = n1 := congrArg Prod.fst h
    have hb : b2 = b1 := congrArg Prod.snd h
    subst hb; subst hn
    simp [unpairNat_pairNat]

/-- Digging `t : (pairNat (pairNat a1 a2) s, b) ↦ (pairNat a1 (pairNat a2 s), b)`. -/
def goiT : PBijection GoIAddr where
  fwd := fun ⟨n, b⟩ =>
    let as := unpairNat n
    let aa := unpairNat as.1
    some (pairNat aa.1 (pairNat aa.2 as.2), b)
  bwd := fun ⟨n, b⟩ =>
    let a1r := unpairNat n
    let a2s := unpairNat a1r.2
    some (pairNat (pairNat a1r.1 a2s.1) a2s.2, b)
  fwd_bwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    injection h with h
    have hn : pairNat (unpairNat (unpairNat n1).1).1
        (pairNat (unpairNat (unpairNat n1).1).2 (unpairNat n1).2) = n2 := congrArg Prod.fst h
    have hb : b1 = b2 := congrArg Prod.snd h
    subst hb; subst hn
    simp only [unpairNat_pairNat, pairNat_unpairNat]
  bwd_fwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    injection h with h
    have hn : pairNat (pairNat (unpairNat n2).1 (unpairNat (unpairNat n2).2).1)
        (unpairNat (unpairNat n2).2).2 = n1 := congrArg Prod.fst h
    have hb : b2 = b1 := congrArg Prod.snd h
    subst hb; subst hn
    simp only [unpairNat_pairNat, pairNat_unpairNat]

/-- Exponential level exchange `e : (pairNat a1 (pairNat a2 s), b) ↦ (pairNat a2 (pairNat a1 s), b)`. -/
def goiE : PBijection GoIAddr where
  fwd := fun ⟨n, b⟩ =>
    let a1r := unpairNat n
    let a2s := unpairNat a1r.2
    some (pairNat a2s.1 (pairNat a1r.1 a2s.2), b)
  bwd := fun ⟨n, b⟩ =>
    let a1r := unpairNat n
    let a2s := unpairNat a1r.2
    some (pairNat a2s.1 (pairNat a1r.1 a2s.2), b)
  fwd_bwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    injection h with h
    have hn : pairNat (unpairNat (unpairNat n1).2).1
        (pairNat (unpairNat n1).1 (unpairNat (unpairNat n1).2).2) = n2 := congrArg Prod.fst h
    have hb : b1 = b2 := congrArg Prod.snd h
    subst hb; subst hn
    simp only [unpairNat_pairNat, pairNat_unpairNat]
  bwd_fwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    injection h with h
    have hn : pairNat (unpairNat (unpairNat n2).2).1
        (pairNat (unpairNat n2).1 (unpairNat (unpairNat n2).2).2) = n1 := congrArg Prod.fst h
    have hb : b2 = b1 := congrArg Prod.snd h
    subst hb; subst hn
    simp only [unpairNat_pairNat, pairNat_unpairNat]

/-- Exponential functor `!u` on `PBijection GoIAddr`:
    acts on the inner `(s, b)` address uniformly across every outer exponential copy tag `a`. -/
def goiBang (u : PBijection GoIAddr) : PBijection GoIAddr where
  fwd := fun ⟨n, b⟩ =>
    let as := unpairNat n
    (u.fwd (as.2, b)).map (fun ⟨s', b'⟩ => (pairNat as.1 s', b'))
  bwd := fun ⟨n, b⟩ =>
    let as := unpairNat n
    (u.bwd (as.2, b)).map (fun ⟨s', b'⟩ => (pairNat as.1 s', b'))
  fwd_bwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    cases hu : u.fwd ((unpairNat n1).2, b1) with
    | none => simp [hu] at h
    | some sb =>
      rcases sb with ⟨s', b'⟩
      simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [unpairNat_pairNat]
      rw [u.fwd_bwd ((unpairNat n1).2, b1) (s', b') hu]
      simp only [Option.map_some, pairNat_unpairNat]
  bwd_fwd := fun ⟨n1, b1⟩ ⟨n2, b2⟩ h => by
    cases hu : u.bwd ((unpairNat n2).2, b2) with
    | none => simp [hu] at h
    | some sb =>
      rcases sb with ⟨s', b'⟩
      simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [unpairNat_pairNat]
      rw [u.bwd_fwd (s', b') ((unpairNat n2).2, b2) hu]
      simp only [Option.map_some, pairNat_unpairNat]

/-- Exact partial-bijection interpretation of $\Lambda^*$ over `GoIAddr`. -/
def evalGoI : LambdaTerm → PBijection GoIAddr
  | .zero => PBijection.zero GoIAddr
  | .one => PBijection.id GoIAddr
  | .p => goiP
  | .q => goiQ
  | .r => goiR
  | .s => goiS
  | .t => goiT
  | .d => goiD
  | .e => goiE
  | .comp u v => (evalGoI u).comp (evalGoI v)
  | .inv u => (evalGoI u).inv
  | .bang u => goiBang (evalGoI u)

/-! ### Complete Machine-Checked $\Lambda^*$ Algebraic Axioms on the GoI Model -/

/-- `p^* · p = 1`. -/
theorem goi_p_iso : SemEq (evalGoI (.comp (.inv .p) .p)) (evalGoI .one) := by
  rintro ⟨n, b⟩
  simp [evalGoI, PBijection.comp, PBijection.inv, PBijection.id, goiP, pop0_push0]

/-- `q^* · q = 1`. -/
theorem goi_q_iso : SemEq (evalGoI (.comp (.inv .q) .q)) (evalGoI .one) := by
  rintro ⟨n, b⟩
  simp [evalGoI, PBijection.comp, PBijection.inv, PBijection.id, goiQ, pop1_push1]

/-- `p^* · q = 0`. -/
theorem goi_p_q_orth : SemEq (evalGoI (.comp (.inv .p) .q)) (evalGoI .zero) := by
  rintro ⟨n, b⟩
  simp [evalGoI, PBijection.comp, PBijection.inv, PBijection.zero, goiP, goiQ, pop0_push1]

/-- `q^* · p = 0`. -/
theorem goi_q_p_orth : SemEq (evalGoI (.comp (.inv .q) .p)) (evalGoI .zero) := by
  rintro ⟨n, b⟩
  simp [evalGoI, PBijection.comp, PBijection.inv, PBijection.zero, goiP, goiQ, pop1_push0]

/-- Diagrammatic (34A path-traversal) orthogonality: `p ; q^* = q^* · p = 0` and `q ; p^* = p^* · q = 0`. -/
theorem goi_34A_diagrammatic_pq_orth :
    SemEq (PBijection.dcomp (evalGoI .p) (evalGoI (.inv .q))) (evalGoI .zero) ∧
    SemEq (PBijection.dcomp (evalGoI .q) (evalGoI (.inv .p))) (evalGoI .zero) :=
  ⟨goi_q_p_orth, goi_p_q_orth⟩

/-- Complete multiplicative partition of unity `p · p^* ⊔ q · q^* = 1`. -/
theorem goi_pq_partition (x : GoIAddr) :
    ((evalGoI (.comp .p (.inv .p))).fwd x = some x ∧
     (evalGoI (.comp .q (.inv .q))).fwd x = none) ∨
    ((evalGoI (.comp .p (.inv .p))).fwd x = none ∧
     (evalGoI (.comp .q (.inv .q))).fwd x = some x) := by
  rcases x with ⟨n, b⟩
  rcases pop0_or_pop1_some b with ⟨y, hy⟩ | ⟨y, hy⟩
  · left
    have hpx : push0 y = b := push0_of_pop0 hy
    have hq : pop1 b = none := by rw [← hpx, pop1_push0]
    simp [evalGoI, PBijection.comp, PBijection.inv, goiP, goiQ, hy, hq, hpx]
  · right
    have hqx : push1 y = b := push1_of_pop1 hy
    have hp : pop0 b = none := by rw [← hqx, pop0_push1]
    simp [evalGoI, PBijection.comp, PBijection.inv, goiP, goiQ, hy, hp, hqx]

/-- `r^* · r = 1`. -/
theorem goi_r_iso : SemEq (evalGoI (.comp (.inv .r) .r)) (evalGoI .one) := by
  rintro ⟨n, b⟩
  simp only [evalGoI, PBijection.comp, PBijection.inv, PBijection.id, goiR,
    Option.bind_some, unpairNat_pairNat]
  have hev : 2 * (unpairNat n).1 % 2 = 0 := by omega
  have hdiv : 2 * (unpairNat n).1 / 2 = (unpairNat n).1 := by omega
  simp [hev, hdiv, pairNat_unpairNat]

/-- `s^* · s = 1`. -/
theorem goi_s_iso : SemEq (evalGoI (.comp (.inv .s) .s)) (evalGoI .one) := by
  rintro ⟨n, b⟩
  simp only [evalGoI, PBijection.comp, PBijection.inv, PBijection.id, goiS,
    Option.bind_some, unpairNat_pairNat]
  have hodd : (2 * (unpairNat n).1 + 1) % 2 = 1 := by omega
  have hdiv : (2 * (unpairNat n).1 + 1) / 2 = (unpairNat n).1 := by omega
  simp [hodd, hdiv, pairNat_unpairNat]

/-- `r^* · s = 0`. -/
theorem goi_r_s_orth : SemEq (evalGoI (.comp (.inv .r) .s)) (evalGoI .zero) := by
  rintro ⟨n, b⟩
  simp only [evalGoI, PBijection.comp, PBijection.inv, PBijection.zero, goiR, goiS,
    Option.bind_some, unpairNat_pairNat]
  simp

/-- `s^* · r = 0`. -/
theorem goi_s_r_orth : SemEq (evalGoI (.comp (.inv .s) .r)) (evalGoI .zero) := by
  rintro ⟨n, b⟩
  simp only [evalGoI, PBijection.comp, PBijection.inv, PBijection.zero, goiR, goiS,
    Option.bind_some, unpairNat_pairNat]
  simp

/-- `d · d^* = 1` (dereliction co-isometry). -/
theorem goi_d_coiso : SemEq (evalGoI (.comp .d (.inv .d))) (evalGoI .one) := by
  rintro ⟨s, b⟩
  simp [evalGoI, PBijection.comp, PBijection.inv, PBijection.id, goiD, unpairNat_pairNat]

/-- `t^* · t = 1` and `t · t^* = 1` (digging unitary bijection). -/
theorem goi_t_unitary :
    SemEq (evalGoI (.comp (.inv .t) .t)) (evalGoI .one) ∧
    SemEq (evalGoI (.comp .t (.inv .t))) (evalGoI .one) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, b⟩
    simp [evalGoI, PBijection.comp, PBijection.inv, PBijection.id, goiT,
      unpairNat_pairNat, pairNat_unpairNat]
  · rintro ⟨n, b⟩
    simp [evalGoI, PBijection.comp, PBijection.inv, PBijection.id, goiT,
      unpairNat_pairNat, pairNat_unpairNat]

/-- `e^* = e` and `e · e = 1` (level-exchange self-adjoint involution). -/
theorem goi_e_invol :
    SemEq (evalGoI (.inv .e)) (evalGoI .e) ∧
    SemEq (evalGoI (.comp .e .e)) (evalGoI .one) := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨n, b⟩
  simp [evalGoI, PBijection.comp, PBijection.id, goiE, unpairNat_pairNat, pairNat_unpairNat]

/-- `!1 = 1`. -/
theorem goi_bang_one : SemEq (evalGoI (.bang .one)) (evalGoI .one) := by
  rintro ⟨n, b⟩
  simp [evalGoI, goiBang, PBijection.id, pairNat_unpairNat]

/-- `!0 = 0`. -/
theorem goi_bang_zero : SemEq (evalGoI (.bang .zero)) (evalGoI .zero) := by
  rintro ⟨n, b⟩
  simp [evalGoI, goiBang, PBijection.zero]

/-- `!(u · v) = !u · !v` (`!`-functoriality over composition). -/
theorem goi_bang_comp (u v : LambdaTerm) :
    SemEq (evalGoI (.bang (.comp u v))) (evalGoI (.comp (.bang u) (.bang v))) := by
  rintro ⟨n, b⟩
  simp only [evalGoI, goiBang, PBijection.comp]
  cases hv : (evalGoI v).fwd ((unpairNat n).2, b) with
  | none => rfl
  | some sb =>
    rcases sb with ⟨s', b'⟩
    simp only [Option.bind_some, Option.map_some, unpairNat_pairNat]

/-- `!(u^*) = (!u)^*` (`!`-functoriality over involution). -/
theorem goi_bang_inv (u : LambdaTerm) :
    SemEq (evalGoI (.bang (.inv u))) (evalGoI (.inv (.bang u))) :=
  fun _ => rfl

/-- **Dereliction Naturality (`goi_dereliction_naturality`)**:
    `d · !u = u · d` for EVERY `u : LambdaTerm`! -/
theorem goi_dereliction_naturality (u : LambdaTerm) :
    SemEq (evalGoI (.comp .d (.bang u))) (evalGoI (.comp u .d)) := by
  rintro ⟨n, b⟩
  simp only [evalGoI, PBijection.comp, goiD, goiBang]
  by_cases h0 : (unpairNat n).1 = 0
  · simp only [h0, ↓reduceIte, Option.bind_some]
    cases hu : (evalGoI u).fwd ((unpairNat n).2, b) with
    | none => rfl
    | some sb =>
      rcases sb with ⟨s', b'⟩
      simp [unpairNat_pairNat]
  · simp only [h0, ↓reduceIte, Option.bind_none]
    cases hu : (evalGoI u).fwd ((unpairNat n).2, b) with
    | none => rfl
    | some sb =>
      rcases sb with ⟨s', b'⟩
      simp [unpairNat_pairNat, h0]

/-- **Digging Naturality (`goi_digging_naturality`)**:
    `t · !u = !!u · t` for EVERY `u : LambdaTerm`! -/
theorem goi_digging_naturality (u : LambdaTerm) :
    SemEq (evalGoI (.comp .t (.bang u))) (evalGoI (.comp (.bang (.bang u)) .t)) := by
  rintro ⟨n, b⟩
  simp only [evalGoI, PBijection.comp, goiT, goiBang, Option.bind_some, unpairNat_pairNat]
  cases hu : (evalGoI u).fwd ((unpairNat n).2, b) with
  | none => rfl
  | some sb =>
    rcases sb with ⟨s', b'⟩
    simp [unpairNat_pairNat]

/-- **Contraction Naturality for `r` (`goi_contraction_naturality_r`)**:
    `r · !u = !u · r` for EVERY `u : LambdaTerm`! -/
theorem goi_contraction_naturality_r (u : LambdaTerm) :
    SemEq (evalGoI (.comp .r (.bang u))) (evalGoI (.comp (.bang u) .r)) := by
  rintro ⟨n, b⟩
  simp only [evalGoI, PBijection.comp, goiR, goiBang, Option.bind_some, unpairNat_pairNat]
  cases hu : (evalGoI u).fwd ((unpairNat n).2, b) with
  | none => rfl
  | some sb =>
    rcases sb with ⟨s', b'⟩
    simp [unpairNat_pairNat]

/-- **Contraction Naturality for `s` (`goi_contraction_naturality_s`)**:
    `s · !u = !u · s` for EVERY `u : LambdaTerm`! -/
theorem goi_contraction_naturality_s (u : LambdaTerm) :
    SemEq (evalGoI (.comp .s (.bang u))) (evalGoI (.comp (.bang u) .s)) := by
  rintro ⟨n, b⟩
  simp only [evalGoI, PBijection.comp, goiS, goiBang, Option.bind_some, unpairNat_pairNat]
  cases hu : (evalGoI u).fwd ((unpairNat n).2, b) with
  | none => rfl
  | some sb =>
    rcases sb with ⟨s', b'⟩
    simp [unpairNat_pairNat]

/-- **Exchange Naturality (`goi_exchange_naturality`)**:
    `e · !!u = !!u · e` for EVERY `u : LambdaTerm`! -/
theorem goi_exchange_naturality (u : LambdaTerm) :
    SemEq (evalGoI (.comp .e (.bang (.bang u)))) (evalGoI (.comp (.bang (.bang u)) .e)) := by
  rintro ⟨n, b⟩
  simp only [evalGoI, PBijection.comp, goiE, goiBang, Option.bind_some, unpairNat_pairNat]
  cases hu : (evalGoI u).fwd ((unpairNat (unpairNat n).2).2, b) with
  | none => rfl
  | some sb =>
    rcases sb with ⟨s', b'⟩
    simp [unpairNat_pairNat]

/-- **Dual Adjoint Naturality Laws (`goi_dual_naturality_laws`)**:
    Taking `^*` of dereliction and digging naturality yields `!u · d^* = d^* · u` and
    `!u · t^* = t^* · !!u` for EVERY `u : LambdaTerm`! -/
theorem goi_dual_naturality_laws (u : LambdaTerm) :
    SemEq (evalGoI (.comp (.bang u) (.inv .d))) (evalGoI (.comp (.inv .d) u)) ∧
    SemEq (evalGoI (.comp (.bang u) (.inv .t))) (evalGoI (.comp (.inv .t) (.bang (.bang u)))) := by
  refine ⟨?_, ?_⟩
  · have h := inv_congr (goi_dereliction_naturality (.inv u))
    simpa [evalGoI, PBijection.inv, PBijection.comp, goiBang] using h
  · have h := inv_congr (goi_digging_naturality (.inv u))
    simpa [evalGoI, PBijection.inv, PBijection.comp, goiBang] using h

/-- **Full Inverse Semigroup Laws on $\Lambda^*$ (`goi_inverse_semigroup_laws`)**:
    Associativity, involution anti-automorphism, regularity `u · u^* · u = u`, and
    pairwise commutativity of idempotent projections `(u · u^*)(v · v^*) = (v · v^*)(u · u^*)`. -/
theorem goi_inverse_semigroup_laws (u v w : LambdaTerm) :
    SemEq (evalGoI (.comp (.comp u v) w)) (evalGoI (.comp u (.comp v w))) ∧
    SemEq (evalGoI (.inv (.inv u))) (evalGoI u) ∧
    SemEq (evalGoI (.inv (.comp u v))) (evalGoI (.comp (.inv v) (.inv u))) ∧
    SemEq (evalGoI (.comp (.comp u (.inv u)) u)) (evalGoI u) ∧
    SemEq (evalGoI (.comp (.comp (.inv u) u) (.inv u))) (evalGoI (.inv u)) ∧
    SemEq (evalGoI (.comp (.comp u (.inv u)) (.comp v (.inv v))))
          (evalGoI (.comp (.comp v (.inv v)) (.comp u (.inv u)))) :=
  ⟨comp_assoc _ _ _, inv_inv _, inv_comp _ _,
   (pbijection_regular _).1, (pbijection_regular _).2,
   pbijection_idempotents_commute _ _⟩

/-- **Non-Degeneracy & Infinite-Multiplicity Separation Witnesses (`goi_nondegenerate_witnesses`)**:
    Certifies that the GoI model of $\Lambda^*$ is non-trivial and genuinely separates
    `1 ≠ 0`, `p ≠ q`, `r ≠ s`, `!p ≠ !q`, and `r · !p ≠ r · !q`! -/
theorem goi_nondegenerate_witnesses :
    ¬ SemEq (evalGoI .one) (evalGoI .zero) ∧
    ¬ SemEq (evalGoI .p) (evalGoI .q) ∧
    ¬ SemEq (evalGoI .r) (evalGoI .s) ∧
    ¬ SemEq (evalGoI (.bang .p)) (evalGoI (.bang .q)) ∧
    ¬ SemEq (evalGoI (.comp .r (.bang .p))) (evalGoI (.comp .r (.bang .q))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; have hx := h goiOrigin; cases hx
  · intro h; have hx := h goiOrigin; simp [evalGoI, goiP, goiQ, goiOrigin, push0, push1, CanonBits.empty] at hx
  · intro h; have hx := h goiOrigin; simp [evalGoI, goiR, goiS, goiOrigin, unpairNat, unpairPosFuel, pairNat] at hx
  · intro h; have hx := h goiOrigin; simp [evalGoI, goiBang, goiP, goiQ, goiOrigin, unpairNat, unpairPosFuel, push0, push1, CanonBits.empty] at hx
  · intro h; have hx := h goiOrigin; simp [evalGoI, PBijection.comp, goiR, goiBang, goiP, goiQ, goiOrigin, unpairNat, unpairPosFuel, push0, push1, CanonBits.empty] at hx

/-! ============================================================================
    PART 4 — Localized Thompson-$F$ Pseudogroup $\mathrm{PartialAct}(F, \mathcal{P})$
             & Exact Faithful Embedding $\Phi : \Lambda^* \hookrightarrow \mathrm{PartialAct}(F, \mathcal{P})$
    ============================================================================ -/

/-- Positive single-slot dyadic cylinder `Cyl(slot, bits)` (`1 ≤ slot`) inside $\mathcal{P}$. -/
structure SlotCyl where
  slot : Nat
  pos : 1 ≤ slot
  bits : List Bool

/-- Exact membership in a positive dyadic cylinder `c`: `x = (c.slot, pushBits c.bits b)`. -/
def InCyl (c : SlotCyl) (x : CanonPoint) : Prop :=
  ∃ b : CanonBits, x = CanonPoint.ofBits c.slot (pushBits c.bits b)

/-- **Localized Thompson-$F$ Action Predicate (`IsLocFAction`)**:
    A partial bijection `φ` on `CanonPoint` is a **partial localized action of Thompson's $F$
    on $\mathcal{P}$** iff:
    1. Its domain and range lie in $\mathcal{P}_{\ge 1}$ (`1 ≤ slot`);
    2. Around EVERY point `x` with `φ.fwd x = some y`, there exist positive dyadic cylinders
       `c1 ∋ x` and `c2 ∋ y` such that `φ` maps `c1` bijectively onto `c2` identically via the
       explicit Pure-$F^+$ Thompson-$F$ morphism `cylIsoRope c1.slot c1.bits c2.slot c2.bits`! -/
def IsLocFAction (φ : PBijection CanonPoint) : Prop :=
  (∀ x y, φ.fwd x = some y → 1 ≤ x.slot ∧ 1 ≤ y.slot) ∧
  (∀ x y, φ.fwd x = some y →
    ∃ (c1 c2 : SlotCyl),
      InCyl c1 x ∧
      (∀ b : CanonBits,
        φ.fwd (CanonPoint.ofBits c1.slot (pushBits c1.bits b)) =
          some (CanonPoint.ofBits c2.slot (pushBits c2.bits b))) ∧
      (∀ z, InCyl c1 z →
        φ.fwd z = some (evalLSRope (cylIsoRope c1.slot c1.bits c2.slot c2.bits) z)))

/-- **The Inverse Semigroup $\mathrm{PartialAct}(F, \mathcal{P})$ (`LocFAction`)**:
    Partial localized actions of Thompson's group $F$ on `CanonPoint`. -/
structure LocFAction where
  act : PBijection CanonPoint
  isLoc : IsLocFAction act

/-- Helper: constructing `IsLocFAction` from the affine cylinder chart condition automatically
    yields pointwise agreement with the explicit Thompson-$F$ `LSRope` `cylIsoRope`! -/
theorem mk_isLocFAction (φ : PBijection CanonPoint)
    (hdom : ∀ x y, φ.fwd x = some y → 1 ≤ x.slot ∧ 1 ≤ y.slot)
    (hchart : ∀ x y, φ.fwd x = some y →
      ∃ (c1 c2 : SlotCyl),
        InCyl c1 x ∧
        (∀ b : CanonBits,
          φ.fwd (CanonPoint.ofBits c1.slot (pushBits c1.bits b)) =
            some (CanonPoint.ofBits c2.slot (pushBits c2.bits b)))) :
    IsLocFAction φ := by
  refine ⟨hdom, fun x y hxy => ?_⟩
  rcases hchart x y hxy with ⟨c1, c2, hcx, haff⟩
  refine ⟨c1, c2, hcx, haff, ?_⟩
  rintro z ⟨b, rfl⟩
  rw [haff b, evalLSRope_cylIsoRope c1.pos c2.pos c1.bits c2.bits b]

/-- Identity on $\mathcal{P}_{\ge 1}$ inside $\mathrm{PartialAct}(F, \mathcal{P})$. -/
def locIdPB : PBijection CanonPoint where
  fwd := fun x => if 1 ≤ x.slot then some x else none
  bwd := fun x => if 1 ≤ x.slot then some x else none
  fwd_bwd := fun x y h => by
    by_cases hx : 1 ≤ x.slot
    · simp only [hx, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [hx]
    · simp [hx] at h
  bwd_fwd := fun x y h => by
    by_cases hy : 1 ≤ y.slot
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [hy]
    · simp [hy] at h

def locId : LocFAction where
  act := locIdPB
  isLoc := mk_isLocFAction locIdPB
    (fun x y h => by
      by_cases hx : 1 ≤ x.slot
      · simp only [locIdPB, hx, ↓reduceIte, Option.some.injEq] at h
        subst h; exact ⟨hx, hx⟩
      · simp [locIdPB, hx] at h)
    (fun x y h => by
      by_cases hx : 1 ≤ x.slot
      · simp only [locIdPB, hx, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨⟨x.slot, hx, []⟩, ⟨x.slot, hx, []⟩, ⟨x.toBits, rfl⟩, fun b => ?_⟩
        simp [locIdPB, hx, CanonPoint.ofBits]
      · simp [locIdPB, hx] at h)

/-- Zero (empty) action inside $\mathrm{PartialAct}(F, \mathcal{P})$. -/
def locZero : LocFAction where
  act := PBijection.zero CanonPoint
  isLoc := mk_isLocFAction _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)

/-- **Closure of $\mathrm{PartialAct}(F, \mathcal{P})$ under Involution (`locInv`)**. -/
def locInv (u : LocFAction) : LocFAction where
  act := u.act.inv
  isLoc := mk_isLocFAction u.act.inv
    (fun x y h => by
      have hf := u.act.bwd_fwd y x h
      have hd := u.isLoc.1 y x hf
      exact ⟨hd.2, hd.1⟩)
    (fun x y h => by
      have hf := u.act.bwd_fwd y x h
      rcases u.isLoc.2 y x hf with ⟨c1, c2, ⟨b0, hb0⟩, haff, _⟩
      have hx_eq : x = CanonPoint.ofBits c2.slot (pushBits c2.bits b0) := by
        have h1 := haff b0
        rw [← hb0, hf] at h1
        injection h1
      refine ⟨c2, c1, ⟨b0, hx_eq⟩, fun b => ?_⟩
      exact u.act.fwd_bwd _ _ (haff b))

/-- **Closure of $\mathrm{PartialAct}(F, \mathcal{P})$ under Composition (`locComp`)**:
    Uses `cyl_prefix_compat` to intersect intermediate cylinders and refine the Thompson-$F$ chart! -/
def locComp (u v : LocFAction) : LocFAction where
  act := u.act.comp v.act
  isLoc := mk_isLocFAction (u.act.comp v.act)
    (fun x z h => by
      cases hv : v.act.fwd x with
      | none => simp [PBijection.comp, hv] at h
      | some y =>
        simp only [PBijection.comp, hv, Option.bind_some] at h
        exact ⟨(v.isLoc.1 x y hv).1, (u.isLoc.1 y z h).2⟩)
    (fun x z h => by
      cases hv : v.act.fwd x with
      | none => simp [PBijection.comp, hv] at h
      | some y =>
        simp only [PBijection.comp, hv, Option.bind_some] at h
        rcases v.isLoc.2 x y hv with ⟨c1, c1', ⟨b1, hx1⟩, haffV, _⟩
        rcases u.isLoc.2 y z h with ⟨c2, c2', ⟨b2, hy2⟩, haffU, _⟩
        have hy1 : y = CanonPoint.ofBits c1'.slot (pushBits c1'.bits b1) := by
          have hv1 := haffV b1
          rw [← hx1, hv] at hv1
          injection hv1
        have hyeq : CanonPoint.ofBits c1'.slot (pushBits c1'.bits b1) =
            CanonPoint.ofBits c2.slot (pushBits c2.bits b2) := hy1.symm.trans hy2
        have hslot : c1'.slot = c2.slot := congrArg CanonPoint.slot hyeq
        have hbits : pushBits c1'.bits b1 = pushBits c2.bits b2 :=
          CanonBits.ext (congrArg CanonPoint.stk hyeq)
        rcases cyl_prefix_compat c1'.bits c2.bits b1 b2 hbits with
          ⟨d, hw2, hb1⟩ | ⟨d, hw1', hb2⟩
        · refine ⟨⟨c1.slot, c1.pos, c1.bits ++ d⟩, c2', ?_, ?_⟩
          · refine ⟨b2, ?_⟩
            rw [hx1, hb1, pushBits_append]
          · intro b
            simp only [PBijection.comp]
            rw [pushBits_append, haffV (pushBits d b)]
            simp only [Option.bind_some]
            rw [hslot, ← pushBits_append, ← hw2, haffU b]
        · refine ⟨c1, ⟨c2'.slot, c2'.pos, c2'.bits ++ d⟩, ⟨b1, hx1⟩, ?_⟩
          intro b
          simp only [PBijection.comp]
          rw [haffV b]
          simp only [Option.bind_some]
          rw [hslot, hw1', pushBits_append, haffU (pushBits d b), pushBits_append])

/-- Canonical embedding $\iota : \mathrm{GoIAddr} \hookrightarrow \mathcal{P}$:
    maps `(n, b)` to `CanonPoint ⟨n + 1, b.bits, b.canon⟩ ∈ P_{≥ 1}`. -/
def iota (x : GoIAddr) : CanonPoint :=
  CanonPoint.ofBits (x.1 + 1) x.2

/-- Partial left-inverse $\iota^{-1} : \mathcal{P} \rightharpoonup \mathrm{GoIAddr}$ (defined on `slot ≥ 1`). -/
def unIota (p : CanonPoint) : Option GoIAddr :=
  if 1 ≤ p.slot then some (p.slot - 1, p.toBits) else none

theorem unIota_iota (x : GoIAddr) : unIota (iota x) = some x := by
  rcases x with ⟨n, b⟩
  simp [iota, unIota, CanonPoint.ofBits, CanonPoint.toBits]

theorem iota_of_unIota {p : CanonPoint} {x : GoIAddr} (h : unIota p = some x) :
    iota x = p := by
  by_cases hp : 1 ≤ p.slot
  · simp only [unIota, hp, ↓reduceIte, Option.some.injEq] at h
    subst h
    rcases p with ⟨s, stk, hcan⟩
    simp only [iota, CanonPoint.ofBits, CanonPoint.toBits]
    exact CanonPoint.ext (by dsimp only at hp ⊢; omega) rfl
  · simp [unIota, hp] at h

theorem unIota_pos {p : CanonPoint} {x : GoIAddr} (h : unIota p = some x) : 1 ≤ p.slot := by
  by_cases hp : 1 ≤ p.slot
  · exact hp
  · simp [unIota, hp] at h

theorem iota_injective {x y : GoIAddr} (h : iota x = iota y) : x = y := by
  have h1 := congrArg unIota h
  rw [unIota_iota, unIota_iota] at h1
  injection h1

/-- Transport any partial bijection `u` on `GoIAddr` to `CanonPoint` via `iota`. -/
def transportPB (u : PBijection GoIAddr) : PBijection CanonPoint where
  fwd := fun p => (unIota p).bind (fun x => (u.fwd x).map iota)
  bwd := fun p => (unIota p).bind (fun x => (u.bwd x).map iota)
  fwd_bwd := fun p q h => by
    cases hp : unIota p with
    | none => simp [hp] at h
    | some x =>
      simp only [hp, Option.bind_some] at h
      cases hu : u.fwd x with
      | none => simp [hu] at h
      | some y =>
        simp only [hu, Option.map_some, Option.some.injEq] at h
        subst h
        rw [unIota_iota, Option.bind_some, u.fwd_bwd x y hu, Option.map_some, iota_of_unIota hp]
  bwd_fwd := fun p q h => by
    cases hq : unIota q with
    | none => simp [hq] at h
    | some y =>
      simp only [hq, Option.bind_some] at h
      cases hu : u.bwd y with
      | none => simp [hu] at h
      | some x =>
        simp only [hu, Option.map_some, Option.some.injEq] at h
        subst h
        rw [unIota_iota, Option.bind_some, u.bwd_fwd x y hu, Option.map_some, iota_of_unIota hq]

theorem transportPB_iota (u : PBijection GoIAddr) (x : GoIAddr) :
    (transportPB u).fwd (iota x) = (u.fwd x).map iota := by
  simp [transportPB, unIota_iota]

theorem transportPB_slot0 (u : PBijection GoIAddr) (stk : List Bool) (hcan : stripOnes stk = stk) :
    (transportPB u).fwd ⟨0, stk, hcan⟩ = none := by
  simp [transportPB, unIota]

theorem transportPB_id : SemEq (transportPB (PBijection.id GoIAddr)) locIdPB := by
  intro p
  by_cases hp : 1 ≤ p.slot
  · rcases p with ⟨s, stk, hcan⟩
    simp only [transportPB, PBijection.id, locIdPB, unIota, hp, ↓reduceIte,
      Option.bind_some, Option.map_some, iota, CanonPoint.ofBits, CanonPoint.toBits]
    congr 1
    exact CanonPoint.ext (by dsimp only at hp ⊢; omega) rfl
  · simp [transportPB, locIdPB, unIota, hp]

theorem transportPB_zero :
    SemEq (transportPB (PBijection.zero GoIAddr)) (PBijection.zero CanonPoint) := by
  intro p
  simp only [transportPB, PBijection.zero]
  cases unIota p <;> rfl

theorem transportPB_comp (u v : PBijection GoIAddr) :
    SemEq (transportPB (u.comp v)) ((transportPB u).comp (transportPB v)) := by
  intro p
  simp only [transportPB, PBijection.comp]
  cases hp : unIota p with
  | none => rfl
  | some x =>
    simp only [Option.bind_some]
    cases hv : v.fwd x with
    | none => rfl
    | some y =>
      simp only [Option.bind_some, Option.map_some, unIota_iota]

theorem transportPB_inv (u : PBijection GoIAddr) :
    SemEq (transportPB u.inv) (transportPB u).inv :=
  fun _ => rfl

/-- Exact exponential lifting `locBang` on $\mathrm{PartialAct}(F, \mathcal{P})$ (`LocFAction`):
    locally conjugates every Thompson-$F$ chart `(s + 1, w1) ↦ (s' + 1, w2)` into
    `(pairNat a s + 1, w1) ↦ (pairNat a s' + 1, w2)` via explicit slot shifts `x_0^Δ`! -/
def locBang (u : LocFAction) : LocFAction where
  act :=
    { fwd := fun p =>
        if 1 ≤ p.slot then
          let as := unpairNat (p.slot - 1)
          (u.act.fwd (CanonPoint.ofBits (as.2 + 1) p.toBits)).map
            (fun q => CanonPoint.ofBits (pairNat as.1 (q.slot - 1) + 1) q.toBits)
        else none
      bwd := fun p =>
        if 1 ≤ p.slot then
          let as := unpairNat (p.slot - 1)
          (u.act.bwd (CanonPoint.ofBits (as.2 + 1) p.toBits)).map
            (fun q => CanonPoint.ofBits (pairNat as.1 (q.slot - 1) + 1) q.toBits)
        else none
      fwd_bwd := fun p1 p2 h => by
        by_cases hp1 : 1 ≤ p1.slot
        · simp only [hp1, ↓reduceIte] at h
          cases hq : u.act.fwd (CanonPoint.ofBits ((unpairNat (p1.slot - 1)).2 + 1) p1.toBits) with
          | none => simp [hq] at h
          | some q =>
            simp only [hq, Option.map_some, Option.some.injEq] at h
            subst h
            have hqpos : 1 ≤ q.slot := (u.isLoc.1 _ _ hq).2
            have hqeq : (⟨q.slot - 1 + 1, q.stk, q.canon⟩ : CanonPoint) = q := by
              rcases q with ⟨qs, qstk, qcan⟩
              exact CanonPoint.ext (by dsimp only at hqpos ⊢; omega) rfl
            dsimp only
            rw [if_pos (by simp [CanonPoint.ofBits])]
            simp only [CanonPoint.ofBits, CanonPoint.toBits, Nat.add_sub_cancel, unpairNat_pairNat]
            rw [hqeq, u.act.fwd_bwd _ _ hq]
            simp only [Option.map_some, CanonPoint.ofBits, CanonPoint.toBits,
              Nat.add_sub_cancel, pairNat_unpairNat]
            congr 1
            rcases p1 with ⟨s1, stk1, can1⟩
            exact CanonPoint.ext (by dsimp only at hp1 ⊢; omega) rfl
        · simp [hp1] at h
      bwd_fwd := fun p1 p2 h => by
        by_cases hp2 : 1 ≤ p2.slot
        · simp only [hp2, ↓reduceIte] at h
          cases hq : u.act.bwd (CanonPoint.ofBits ((unpairNat (p2.slot - 1)).2 + 1) p2.toBits) with
          | none => simp [hq] at h
          | some q =>
            simp only [hq, Option.map_some, Option.some.injEq] at h
            subst h
            have hqf := u.act.bwd_fwd _ _ hq
            have hqpos : 1 ≤ q.slot := (u.isLoc.1 _ _ hqf).1
            have hqeq : (⟨q.slot - 1 + 1, q.stk, q.canon⟩ : CanonPoint) = q := by
              rcases q with ⟨qs, qstk, qcan⟩
              exact CanonPoint.ext (by dsimp only at hqpos ⊢; omega) rfl
            dsimp only
            rw [if_pos (by simp [CanonPoint.ofBits])]
            simp only [CanonPoint.ofBits, CanonPoint.toBits, Nat.add_sub_cancel, unpairNat_pairNat]
            rw [hqeq, hqf]
            simp only [Option.map_some, CanonPoint.ofBits, CanonPoint.toBits,
              Nat.add_sub_cancel, pairNat_unpairNat]
            congr 1
            rcases p2 with ⟨s2, stk2, can2⟩
            exact CanonPoint.ext (by dsimp only at hp2 ⊢; omega) rfl
        · simp [hp2] at h }
  isLoc := mk_isLocFAction _
    (fun p1 p2 h => by
      by_cases hp1 : 1 ≤ p1.slot
      · simp only [hp1, ↓reduceIte] at h
        cases hq : u.act.fwd (CanonPoint.ofBits ((unpairNat (p1.slot - 1)).2 + 1) p1.toBits) with
        | none => simp [hq] at h
        | some q =>
          simp only [hq, Option.map_some, Option.some.injEq] at h
          subst h
          exact ⟨hp1, by simp [CanonPoint.ofBits]⟩
      · simp [hp1] at h)
    (fun p1 p2 h => by
      by_cases hp1 : 1 ≤ p1.slot
      · simp only [hp1, ↓reduceIte] at h
        cases hq : u.act.fwd (CanonPoint.ofBits ((unpairNat (p1.slot - 1)).2 + 1) p1.toBits) with
        | none => simp [hq] at h
        | some q =>
          simp only [hq, Option.map_some, Option.some.injEq] at h
          subst h
          rcases u.isLoc.2 _ _ hq with ⟨c1, c2, ⟨b0, hb0⟩, haff, _⟩
          have hc1slot : c1.slot = (unpairNat (p1.slot - 1)).2 + 1 := by
            have := congrArg CanonPoint.slot hb0
            simpa [CanonPoint.ofBits] using this.symm
          have hp1bits : p1.toBits = pushBits c1.bits b0 := by
            have := congrArg CanonPoint.stk hb0
            exact CanonBits.ext (by simpa [CanonPoint.ofBits, CanonPoint.toBits] using this)
          let a := (unpairNat (p1.slot - 1)).1
          let s := (unpairNat (p1.slot - 1)).2
          let c1' : SlotCyl := ⟨pairNat a s + 1, by omega, c1.bits⟩
          let c2' : SlotCyl := ⟨pairNat a (c2.slot - 1) + 1, by omega, c2.bits⟩
          refine ⟨c1', c2', ?_, ?_⟩
          · refine ⟨b0, ?_⟩
            rcases p1 with ⟨ps, pstk, pcan⟩
            simp only [c1', a, s, CanonPoint.ofBits, pairNat_unpairNat]
            have hstk : pstk = (pushBits c1.bits b0).bits := congrArg CanonBits.bits hp1bits
            exact CanonPoint.ext (by simp at hp1 ⊢; omega) hstk
          · intro b
            have hpos1 : 1 ≤ (CanonPoint.ofBits c1'.slot (pushBits c1'.bits b)).slot := by
              simp [c1', CanonPoint.ofBits]
            simp only [hpos1, ↓reduceIte]
            simp only [c1', c2', CanonPoint.ofBits, CanonPoint.toBits,
              Nat.add_sub_cancel, unpairNat_pairNat]
            have harg : (⟨s + 1, (pushBits c1.bits b).bits, (pushBits c1.bits b).canon⟩ : CanonPoint) =
                CanonPoint.ofBits c1.slot (pushBits c1.bits b) :=
              CanonPoint.ext hc1slot.symm rfl
            rw [harg, haff b]
            simp [CanonPoint.ofBits]
      · simp [hp1] at h)

/-- Helper: every `transportPB` of a generator is a `LocFAction`. -/
def locP : LocFAction where
  act := transportPB goiP
  isLoc := mk_isLocFAction (transportPB goiP)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        simp only [transportPB, hp, Option.bind_some, goiP, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨unIota_pos hp, by simp [iota, CanonPoint.ofBits]⟩)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        rcases x with ⟨n, b0⟩
        have hp1 : p1 = iota (n, b0) := (iota_of_unIota hp).symm
        refine ⟨⟨n + 1, by omega, []⟩, ⟨n + 1, by omega, [false]⟩, ⟨b0, hp1⟩, ?_⟩
        intro b
        have hi : CanonPoint.ofBits (n + 1) (pushBits [] b) = iota (n, b) := rfl
        rw [hi, transportPB_iota]
        rfl)

def locQ : LocFAction where
  act := transportPB goiQ
  isLoc := mk_isLocFAction (transportPB goiQ)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        simp only [transportPB, hp, Option.bind_some, goiQ, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨unIota_pos hp, by simp [iota, CanonPoint.ofBits]⟩)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        rcases x with ⟨n, b0⟩
        have hp1 : p1 = iota (n, b0) := (iota_of_unIota hp).symm
        refine ⟨⟨n + 1, by omega, []⟩, ⟨n + 1, by omega, [true]⟩, ⟨b0, hp1⟩, ?_⟩
        intro b
        have hi : CanonPoint.ofBits (n + 1) (pushBits [] b) = iota (n, b) := rfl
        rw [hi, transportPB_iota]
        rfl)

def locR : LocFAction where
  act := transportPB goiR
  isLoc := mk_isLocFAction (transportPB goiR)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        simp only [transportPB, hp, Option.bind_some, goiR, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨unIota_pos hp, by simp [iota, CanonPoint.ofBits]⟩)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        rcases x with ⟨n, b0⟩
        have hp1 : p1 = iota (n, b0) := (iota_of_unIota hp).symm
        let n' := pairNat (2 * (unpairNat n).1) (unpairNat n).2
        refine ⟨⟨n + 1, by omega, []⟩, ⟨n' + 1, by omega, []⟩, ⟨b0, hp1⟩, ?_⟩
        intro b
        have hi : CanonPoint.ofBits (n + 1) (pushBits [] b) = iota (n, b) := rfl
        rw [hi, transportPB_iota]
        rfl)

def locS : LocFAction where
  act := transportPB goiS
  isLoc := mk_isLocFAction (transportPB goiS)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        simp only [transportPB, hp, Option.bind_some, goiS, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨unIota_pos hp, by simp [iota, CanonPoint.ofBits]⟩)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        rcases x with ⟨n, b0⟩
        have hp1 : p1 = iota (n, b0) := (iota_of_unIota hp).symm
        let n' := pairNat (2 * (unpairNat n).1 + 1) (unpairNat n).2
        refine ⟨⟨n + 1, by omega, []⟩, ⟨n' + 1, by omega, []⟩, ⟨b0, hp1⟩, ?_⟩
        intro b
        have hi : CanonPoint.ofBits (n + 1) (pushBits [] b) = iota (n, b) := rfl
        rw [hi, transportPB_iota]
        rfl)

def locT : LocFAction where
  act := transportPB goiT
  isLoc := mk_isLocFAction (transportPB goiT)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        simp only [transportPB, hp, Option.bind_some, goiT, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨unIota_pos hp, by simp [iota, CanonPoint.ofBits]⟩)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        rcases x with ⟨n, b0⟩
        have hp1 : p1 = iota (n, b0) := (iota_of_unIota hp).symm
        let as := unpairNat n
        let aa := unpairNat as.1
        let n' := pairNat aa.1 (pairNat aa.2 as.2)
        refine ⟨⟨n + 1, by omega, []⟩, ⟨n' + 1, by omega, []⟩, ⟨b0, hp1⟩, ?_⟩
        intro b
        have hi : CanonPoint.ofBits (n + 1) (pushBits [] b) = iota (n, b) := rfl
        rw [hi, transportPB_iota]
        rfl)

def locD : LocFAction where
  act := transportPB goiD
  isLoc := mk_isLocFAction (transportPB goiD)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        rcases x with ⟨n, b0⟩
        simp only [transportPB, hp, Option.bind_some, goiD] at h
        by_cases h0 : (unpairNat n).1 = 0
        · simp only [h0, ↓reduceIte, Option.map_some, Option.some.injEq] at h
          subst h
          exact ⟨unIota_pos hp, by simp [iota, CanonPoint.ofBits]⟩
        · simp [h0] at h)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        rcases x with ⟨n, b0⟩
        simp only [transportPB, hp, Option.bind_some, goiD] at h
        by_cases h0 : (unpairNat n).1 = 0
        · have hp1 : p1 = iota (n, b0) := (iota_of_unIota hp).symm
          refine ⟨⟨n + 1, by omega, []⟩, ⟨(unpairNat n).2 + 1, by omega, []⟩, ⟨b0, hp1⟩, ?_⟩
          intro b
          have hi : CanonPoint.ofBits (n + 1) (pushBits [] b) = iota (n, b) := rfl
          rw [hi, transportPB_iota]
          simp [goiD, h0, iota]
        · simp [h0] at h)

def locE : LocFAction where
  act := transportPB goiE
  isLoc := mk_isLocFAction (transportPB goiE)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        simp only [transportPB, hp, Option.bind_some, goiE, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨unIota_pos hp, by simp [iota, CanonPoint.ofBits]⟩)
    (fun p1 p2 h => by
      cases hp : unIota p1 with
      | none => simp [transportPB, hp] at h
      | some x =>
        rcases x with ⟨n, b0⟩
        have hp1 : p1 = iota (n, b0) := (iota_of_unIota hp).symm
        let a1r := unpairNat n
        let a2s := unpairNat a1r.2
        let n' := pairNat a2s.1 (pairNat a1r.1 a2s.2)
        refine ⟨⟨n + 1, by omega, []⟩, ⟨n' + 1, by omega, []⟩, ⟨b0, hp1⟩, ?_⟩
        intro b
        have hi : CanonPoint.ofBits (n + 1) (pushBits [] b) = iota (n, b) := rfl
        rw [hi, transportPB_iota]
        rfl)

/-- **Exact Embedding $\Phi : \Lambda^* \hookrightarrow \mathrm{PartialAct}(F, \mathcal{P})$ (`embedLambda`)**:
    Translates every $\Lambda^*$ term structurally into a partial localized Thompson-$F$ action
    on `CanonPoint`! -/
def embedLambda : LambdaTerm → LocFAction
  | .zero => locZero
  | .one => locId
  | .p => locP
  | .q => locQ
  | .r => locR
  | .s => locS
  | .t => locT
  | .d => locD
  | .e => locE
  | .comp u v => locComp (embedLambda u) (embedLambda v)
  | .inv u => locInv (embedLambda u)
  | .bang u => locBang (embedLambda u)

/-- Helper: `locBang` agrees identically with `transportPB ∘ goiBang`. -/
theorem locBang_semEq_transport (u : PBijection GoIAddr) (lu : LocFAction)
    (h : SemEq lu.act (transportPB u)) :
    SemEq (locBang lu).act (transportPB (goiBang u)) := by
  intro p
  by_cases hp : 1 ≤ p.slot
  · simp only [locBang, hp, ↓reduceIte, transportPB, unIota, Option.bind_some, goiBang]
    rw [h (CanonPoint.ofBits ((unpairNat (p.slot - 1)).2 + 1) p.toBits)]
    have hi : CanonPoint.ofBits ((unpairNat (p.slot - 1)).2 + 1) p.toBits =
        iota ((unpairNat (p.slot - 1)).2, p.toBits) := rfl
    rw [hi, transportPB_iota]
    cases hu : u.fwd ((unpairNat (p.slot - 1)).2, p.toBits) with
    | none => rfl
    | some sb =>
      rcases sb with ⟨s', b'⟩
      simp [iota, CanonPoint.ofBits, CanonPoint.toBits]
  · simp [locBang, transportPB, unIota, hp]

/-- **Core Coherence Lemma (`embedLambda_eq_transport`)**:
    For EVERY `u : LambdaTerm`, `(embedLambda u).act` coincides identically on ALL of
    `CanonPoint` with the canonical `iota`-transport of `evalGoI u`! -/
theorem embedLambda_eq_transport (u : LambdaTerm) :
    SemEq (embedLambda u).act (transportPB (evalGoI u)) := by
  induction u with
  | zero => exact transportPB_zero.symm
  | one => exact transportPB_id.symm
  | p => exact SemEq.refl _
  | q => exact SemEq.refl _
  | r => exact SemEq.refl _
  | s => exact SemEq.refl _
  | t => exact SemEq.refl _
  | d => exact SemEq.refl _
  | e => exact SemEq.refl _
  | comp u v ihu ihv =>
    exact (comp_congr ihu ihv).trans (transportPB_comp (evalGoI u) (evalGoI v)).symm
  | inv u ih =>
    exact (inv_congr ih).trans (transportPB_inv (evalGoI u)).symm
  | bang u ih =>
    exact locBang_semEq_transport (evalGoI u) (embedLambda u) ih

/-- **HEADLINE THEOREM 1 (`embed_homomorphism`)**:
    $\Phi : \Lambda^* \hookrightarrow \mathrm{PartialAct}(F, \mathcal{P})$ is an exact
    `^*`-inverse-semigroup and `!`-functor homomorphism! -/
theorem embed_homomorphism (u v : LambdaTerm) :
    SemEq (embedLambda (.comp u v)).act ((embedLambda u).act.comp (embedLambda v).act) ∧
    SemEq (embedLambda (.inv u)).act (embedLambda u).act.inv ∧
    SemEq (embedLambda .one).act locId.act ∧
    SemEq (embedLambda .zero).act locZero.act ∧
    SemEq (embedLambda (.bang u)).act (locBang (embedLambda u)).act :=
  ⟨SemEq.refl _, SemEq.refl _, SemEq.refl _, SemEq.refl _, SemEq.refl _⟩

/-- **HEADLINE THEOREM 2 (`embed_generator_thompson_witnesses`)**:
    Every $\Lambda^*$ generator acts on EVERY positive slot `n ≥ 1` identically as an
    EXPLICIT Pure-$F^+$ Thompson-$F$ `LSRope` morphism:
    - `p`: left half-cylinder `f_n^{-1}` (`leftHalfRope n`),
    - `q`: right half-cylinder `f_n^{-1} ∘ f_{n-1}` (`rightHalfRope n`),
    - `d` on slot `2*s + 1 = pairNat 0 s + 1`: pure dereliction power `del0^s` (`bshift ⟨0, -s⟩`),
      and at `s = 1` (slot `3 ↦ 2`) LITERALLY `del0Rope` (`del_0`)!
    - `t`, `r`, `s`, `e`: explicit Thompson-$F$ slot shifts `x_0^Δ` (`slotShiftRope`)! -/
theorem embed_generator_thompson_witnesses (n s : Nat) (hn : 1 ≤ n) (b : CanonBits) :
    (embedLambda .p).act.fwd (CanonPoint.ofBits n b) =
      some (evalLSRope (leftHalfRope n) (CanonPoint.ofBits n b)) ∧
    (embedLambda .q).act.fwd (CanonPoint.ofBits n b) =
      some (evalLSRope (rightHalfRope n) (CanonPoint.ofBits n b)) ∧
    (embedLambda .d).act.fwd (CanonPoint.ofBits (2 * s + 1) b) =
      some (evalLSRope (.bshift ⟨0, -(s : Int)⟩) (CanonPoint.ofBits (2 * s + 1) b)) ∧
    (embedLambda .d).act.fwd (CanonPoint.ofBits 3 b) =
      some (evalLSRope del0Rope (CanonPoint.ofBits 3 b)) ∧
    (embedLambda .t).act.fwd (CanonPoint.ofBits n b) =
      some (evalLSRope
        (slotShiftRope n (pairNat (unpairNat (unpairNat (n - 1)).1).1
          (pairNat (unpairNat (unpairNat (n - 1)).1).2 (unpairNat (n - 1)).2) + 1))
        (CanonPoint.ofBits n b)) ∧
    (embedLambda .r).act.fwd (CanonPoint.ofBits n b) =
      some (evalLSRope
        (slotShiftRope n (pairNat (2 * (unpairNat (n - 1)).1) (unpairNat (n - 1)).2 + 1))
        (CanonPoint.ofBits n b)) ∧
    (embedLambda .s).act.fwd (CanonPoint.ofBits n b) =
      some (evalLSRope
        (slotShiftRope n (pairNat (2 * (unpairNat (n - 1)).1 + 1) (unpairNat (n - 1)).2 + 1))
        (CanonPoint.ofBits n b)) := by
  have hi : CanonPoint.ofBits n b = iota (n - 1, b) := by
    simp only [iota, CanonPoint.ofBits]
    exact CanonPoint.ext (by dsimp only; omega) rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [evalLSRope_leftHalfRope, hi, embedLambda, locP, transportPB_iota]
    simp only [goiP, Option.map_some, iota, CanonPoint.ofBits]
    congr 1; exact CanonPoint.ext (by dsimp only; omega) rfl
  · rw [evalLSRope_rightHalfRope hn, hi, embedLambda, locQ, transportPB_iota]
    simp only [goiQ, Option.map_some, iota, CanonPoint.ofBits]
    congr 1; exact CanonPoint.ext (by dsimp only; omega) rfl
  · have hslot : CanonPoint.ofBits (2 * s + 1) b = iota (pairNat 0 s, b) := by
      simp [iota, pairNat_zero]
    have hsh := evalLSRope_slotShiftRope (n1 := 2 * s + 1) (n2 := s + 1) (by omega) (by omega) b
    have hdiff : ((s + 1 : Nat) : Int) - ((2 * s + 1 : Nat) : Int) = -(s : Int) := by omega
    simp only [slotShiftRope, hdiff] at hsh
    rw [hsh, hslot, embedLambda, locD, transportPB_iota]
    simp [goiD, unpairNat_pairNat, iota]
  · have hslot : CanonPoint.ofBits 3 b = iota (pairNat 0 1, b) := by
      simp [iota, pairNat_zero]
    have hsh := evalLSRope_slotShiftRope (n1 := 3) (n2 := 2) (by omega) (by omega) b
    have hdiff : ((2 : Nat) : Int) - ((3 : Nat) : Int) = -1 := by omega
    simp only [slotShiftRope, hdiff] at hsh
    change (embedLambda .d).act.fwd (CanonPoint.ofBits 3 b) =
      some (evalLSRope (.bshift ⟨0, -1⟩) (CanonPoint.ofBits 3 b))
    rw [hsh, hslot, embedLambda, locD, transportPB_iota]
    simp [goiD, unpairNat_pairNat, iota]
  · rw [evalLSRope_slotShiftRope hn (by omega), hi, embedLambda, locT, transportPB_iota]
    rfl
  · rw [evalLSRope_slotShiftRope hn (by omega), hi, embedLambda, locR, transportPB_iota]
    rfl
  · rw [evalLSRope_slotShiftRope hn (by omega), hi, embedLambda, locS, transportPB_iota]
    rfl

/-- **HEADLINE THEOREM 3 (`embed_faithful_on_valid_paths`)**:
    Two $\Lambda^*$ terms act identically on the GoI stack space `GoIAddr` IF AND ONLY IF
    their Pure-$F^+$ embeddings agree on ALL canonical dyadic points $\mathcal{P}$!
    In particular, a $\Lambda^*$ term is non-zero in $\Lambda^*$ iff its Pure-$F^+$ embedding
    is non-zero on $\mathcal{P}$! -/
theorem embed_faithful_on_valid_paths (u v : LambdaTerm) :
    (SemEq (evalGoI u) (evalGoI v) ↔ SemEq (embedLambda u).act (embedLambda v).act) ∧
    (NonZeroPB (evalGoI u) ↔ NonZeroPB (embedLambda u).act) := by
  have hu := embedLambda_eq_transport u
  have hv := embedLambda_eq_transport v
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro heq p
    rw [hu p, hv p]
    simp only [transportPB]
    cases unIota p with
    | none => rfl
    | some x => simp [heq x]
  · intro heq x
    have hp := heq (iota x)
    rw [hu (iota x), hv (iota x), transportPB_iota, transportPB_iota] at hp
    cases h1 : (evalGoI u).fwd x with
    | none =>
      rw [h1] at hp
      cases h2 : (evalGoI v).fwd x with
      | none => rfl
      | some y2 => rw [h2] at hp; cases hp
    | some y1 =>
      rw [h1] at hp
      cases h2 : (evalGoI v).fwd x with
      | none => rw [h2] at hp; cases hp
      | some y2 =>
        rw [h2] at hp
        simp only [Option.map_some, Option.some.injEq] at hp
        rw [iota_injective hp]
  · rintro ⟨x, y, hxy⟩
    refine ⟨iota x, iota y, ?_⟩
    rw [hu (iota x), transportPB_iota, hxy]
    rfl
  · rintro ⟨p, q, hpq⟩
    rw [hu p] at hpq
    simp only [transportPB] at hpq
    cases hp : unIota p with
    | none => rw [hp] at hpq; cases hpq
    | some x =>
      rw [hp] at hpq
      simp only [Option.bind_some] at hpq
      cases hfx : (evalGoI u).fwd x with
      | none => rw [hfx] at hpq; cases hpq
      | some y => exact ⟨x, y, hfx⟩

/-- **HEADLINE THEOREM 4 (`embed_preserves_orthogonality`)**:
    $u \cdot v = 0$ in $\Lambda^*$ IF AND ONLY IF the range of $\Phi(v)$ is disjoint from
    the domain of $\Phi(u)$ in Pure-$F^+$ (equivalently, no Pure-$F^+$ cylinder in the image
    of $\Phi(v)$ intersects the domain of $\Phi(u)$)! -/
theorem embed_preserves_orthogonality (u v : LambdaTerm) :
    SemEq (evalGoI (.comp u v)) (evalGoI .zero) ↔
      DisjointRangeDom (embedLambda v).act (embedLambda u).act := by
  have h1 := (embed_faithful_on_valid_paths (.comp u v) .zero).1
  have h2 : SemEq (embedLambda (.comp u v)).act (embedLambda .zero).act ↔
      SemEq ((embedLambda u).act.comp (embedLambda v).act) (PBijection.zero CanonPoint) :=
    Iff.rfl
  exact h1.trans (h2.trans (comp_eq_zero_iff_disjoint (embedLambda u).act (embedLambda v).act))

/-- **Track 34A Orthogonal `p · q^* = 0` Explanation Inside Pure-$F^+$**:
    Directly certifies that BOTH functional `p^* · q = 0` / `q^* · p = 0` AND Track 34A's
    diagrammatic path transition `p+ · q-` (`p ; q^* = q^* · p = 0`) arise from exact
    disjointness of Pure-$F^+$ left/right dyadic half-cylinders `Cyl(n, [false]) ∩ Cyl(n, [true]) = ∅`
    (and likewise for contraction `r^* · s = 0` via even/odd 2-adic slots)! -/
theorem embed_explains_34A_orthogonal_pq :
    DisjointRangeDom (embedLambda .p).act (embedLambda (.inv .q)).act ∧
    DisjointRangeDom (embedLambda .q).act (embedLambda (.inv .p)).act ∧
    DisjointRangeDom (embedLambda .s).act (embedLambda (.inv .r)).act ∧
    (∀ (n : Nat) (hn : 1 ≤ n) (x : CanonPoint),
      ¬ (InCyl ⟨n, hn, [false]⟩ x ∧ InCyl ⟨n, hn, [true]⟩ x)) := by
  refine ⟨(embed_preserves_orthogonality (.inv .q) .p).mp goi_q_p_orth,
          (embed_preserves_orthogonality (.inv .p) .q).mp goi_p_q_orth,
          (embed_preserves_orthogonality (.inv .r) .s).mp goi_r_s_orth, ?_⟩
  rintro n hn x ⟨⟨b1, h1⟩, ⟨b2, h2⟩⟩
  have hstk : push0 b1 = push1 b2 := by
    have := h1.symm.trans h2
    exact CanonBits.ext (congrArg CanonPoint.stk this)
  exact push0_ne_push1 b1 b2 hstk

/-- **All $\Lambda^*$ Algebraic Axioms Preserved Identically Inside $\mathrm{PartialAct}(F, \mathcal{P})$**:
    Transfers every single $\Lambda^*$ identity (`p, q, r, s, t, d, e, !`) across $\Phi$ via
    `embed_faithful_on_valid_paths`! -/
theorem embed_all_lambda_star_axioms (u v : LambdaTerm) :
    SemEq (embedLambda (.comp (.inv .p) .p)).act locId.act ∧
    SemEq (embedLambda (.comp (.inv .q) .q)).act locId.act ∧
    SemEq (embedLambda (.comp (.inv .p) .q)).act locZero.act ∧
    SemEq (embedLambda (.comp (.inv .q) .p)).act locZero.act ∧
    SemEq (embedLambda (.comp (.inv .r) .r)).act locId.act ∧
    SemEq (embedLambda (.comp (.inv .s) .s)).act locId.act ∧
    SemEq (embedLambda (.comp (.inv .r) .s)).act locZero.act ∧
    SemEq (embedLambda (.comp (.inv .s) .r)).act locZero.act ∧
    SemEq (embedLambda (.comp .d (.inv .d))).act locId.act ∧
    SemEq (embedLambda (.comp (.inv .t) .t)).act locId.act ∧
    SemEq (embedLambda (.bang (.comp u v))).act (embedLambda (.comp (.bang u) (.bang v))).act ∧
    SemEq (embedLambda (.bang (.inv u))).act (embedLambda (.inv (.bang u))).act ∧
    SemEq (embedLambda (.comp .d (.bang u))).act (embedLambda (.comp u .d)).act ∧
    SemEq (embedLambda (.comp .t (.bang u))).act (embedLambda (.comp (.bang (.bang u)) .t)).act ∧
    SemEq (embedLambda (.comp .r (.bang u))).act (embedLambda (.comp (.bang u) .r)).act ∧
    SemEq (embedLambda (.comp .s (.bang u))).act (embedLambda (.comp (.bang u) .s)).act ∧
    SemEq (embedLambda (.comp .e (.bang (.bang u)))).act (embedLambda (.comp (.bang (.bang u)) .e)).act := by
  refine ⟨(embed_faithful_on_valid_paths _ _).1.mp goi_p_iso,
          (embed_faithful_on_valid_paths _ _).1.mp goi_q_iso,
          (embed_faithful_on_valid_paths _ _).1.mp goi_p_q_orth,
          (embed_faithful_on_valid_paths _ _).1.mp goi_q_p_orth,
          (embed_faithful_on_valid_paths _ _).1.mp goi_r_iso,
          (embed_faithful_on_valid_paths _ _).1.mp goi_s_iso,
          (embed_faithful_on_valid_paths _ _).1.mp goi_r_s_orth,
          (embed_faithful_on_valid_paths _ _).1.mp goi_s_r_orth,
          (embed_faithful_on_valid_paths _ _).1.mp goi_d_coiso,
          (embed_faithful_on_valid_paths _ _).1.mp goi_t_unitary.1,
          (embed_faithful_on_valid_paths _ _).1.mp (goi_bang_comp u v),
          (embed_faithful_on_valid_paths _ _).1.mp (goi_bang_inv u),
          (embed_faithful_on_valid_paths _ _).1.mp (goi_dereliction_naturality u),
          (embed_faithful_on_valid_paths _ _).1.mp (goi_digging_naturality u),
          (embed_faithful_on_valid_paths _ _).1.mp (goi_contraction_naturality_r u),
          (embed_faithful_on_valid_paths _ _).1.mp (goi_contraction_naturality_s u),
          (embed_faithful_on_valid_paths _ _).1.mp (goi_exchange_naturality u)⟩

/-! ============================================================================
    PART 5 — Direct Pure-$F^+$ Spine (`d = del_0`, `t = x_0`, `! = lift(1, ·)`,
             `p/q` Half-Cylinders) & Sharp Multiplicity-1 No-Go Theorem
    ============================================================================ -/

/-- Semantic slot-0 fixing predicate (matching `S8S10.LambdascopeFPlus.FixesSlotZero`). -/
def FixesSlotZero (f : CanonPoint → CanonPoint) : Prop :=
  (∀ x : CanonPoint, x.slot = 0 → f x = x) ∧
  (∀ x : CanonPoint, 1 ≤ x.slot → 1 ≤ (f x).slot)

theorem lift1_fixesSlotZero (u : LSRope) : FixesSlotZero (evalLSRope (.lift u 1)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact evalLSRope_lift_below u 1 x (by omega)
  · simp only [evalLSRope, evalLSRopeDir]
    have hnot : ¬ x.slot < 1 := by omega
    simp [hnot]

/-- **Direct Pure-$F^+$ Digging Naturality (`direct_t_digging_naturality`)**:
    With `t = x0Rope` ($x_0$) and `! = lift(1, ·)`, the digging identity
    `x_0 ∘ lift(1, u) = lift(2, u) ∘ x_0` holds UNCONDITIONALLY on EVERY `CanonPoint`
    for EVERY Pure-$F^+$ rope `u : LSRope`! -/
theorem direct_t_digging_naturality (u : LSRope) (x : CanonPoint) :
    evalLSRope (.cat (.lift u 1) x0Rope) x =
      evalLSRope (.cat x0Rope (.lift (.lift u 1) 1)) x := by
  simp only [evalLSRope_cat, evalLSRope_x0]
  rw [evalLSRope_lift_lift]
  rcases x with ⟨s, stk, hcan⟩
  cases s with
  | zero =>
    rw [evalLSRope_lift_below u 1 ⟨0, stk, hcan⟩ (by simp)]
    cases stk with
    | nil =>
      rw [evalStepFwd_eq_nil 0, evalLSRope_lift_below u 2 ⟨1, [], rfl⟩ (by simp)]
    | cons b rest =>
      cases b
      · rw [evalStepFwd_eq_false 0, evalLSRope_lift_below u 2 ⟨0, rest, _⟩ (by simp)]
      · rw [evalStepFwd_eq_true 0, evalLSRope_lift_below u 2 ⟨1, rest, _⟩ (by simp)]
  | succ s' =>
    have h1 := evalLSRope_lift_equivariant u 1 s' stk hcan
    have h2 := evalLSRope_lift_equivariant u 2 s' stk hcan
    rw [h1, evalStepFwd_gt (by simp : 0 < (evalLSRope u ⟨s', stk, hcan⟩).slot + 1),
        evalStepFwd_gt (by omega : 0 < s' + 1)]
    have h2' : evalLSRope (u.lift (1 + 1)) ⟨s' + 1 + 1, stk, hcan⟩ =
        ⟨(evalLSRope u ⟨s', stk, hcan⟩).slot + 2, (evalLSRope u ⟨s', stk, hcan⟩).stk,
          (evalLSRope u ⟨s', stk, hcan⟩).canon⟩ := by
      simpa [Nat.add_assoc] using h2
    rw [h2']

/-- **Direct Pure-$F^+$ Dereliction Naturality (`direct_d_dereliction_naturality`)**:
    With `d = del0Rope` ($\mathrm{del}_0 = f_0^{-1}$) and `! = lift(1, ·)`,
    `del_0 ∘ lift(1, u) = u ∘ del_0` holds on EVERY `CanonPoint` for EVERY `u` satisfying
    `FixesSlotZero (evalLSRope u)` (in particular for EVERY `u = .lift v 1`)! -/
theorem direct_d_dereliction_naturality (u : LSRope) (hu : FixesSlotZero (evalLSRope u))
    (x : CanonPoint) :
    evalLSRope (.cat (.lift u 1) del0Rope) x = evalLSRope (.cat del0Rope u) x := by
  simp only [evalLSRope_cat, evalLSRope_del0]
  rcases x with ⟨s, stk, hcan⟩
  cases s with
  | zero =>
    rw [evalLSRope_lift_below u 1 ⟨0, stk, hcan⟩ (by simp), evalStepBwd_eq 0]
    exact (hu.1 _ rfl).symm
  | succ s' =>
    cases s' with
    | zero =>
      have h1 := evalLSRope_lift_equivariant u 1 0 stk hcan
      simp only [Nat.zero_add] at h1
      rw [h1, hu.1 ⟨0, stk, hcan⟩ rfl]
      cases stk with
      | nil =>
        rw [evalStepBwd_eq1_nil 0]
        exact (hu.1 _ rfl).symm
      | cons b rest =>
        rw [evalStepBwd_eq1_cons 0]
        exact (hu.1 _ rfl).symm
    | succ s'' =>
      have h2 := evalLSRope_lift_equivariant u 1 (s'' + 1) stk hcan
      rw [h2]
      have hy : 1 ≤ (evalLSRope u ⟨s'' + 1, stk, hcan⟩).slot :=
        hu.2 ⟨s'' + 1, stk, hcan⟩ (by simp)
      rw [evalStepBwd_gt1 (by omega : 0 + 1 < (evalLSRope u ⟨s'' + 1, stk, hcan⟩).slot + 1),
          evalStepBwd_gt1 (by omega : 0 + 1 < s'' + 1 + 1)]
      exact CanonPoint.ext (by simp) rfl

/-- Exact two-sided inverse between `del0Rope` and `x0Rope` on ALL `CanonPoint`. -/
theorem direct_del0_x0_inverse (x : CanonPoint) :
    evalLSRope (.cat del0Rope x0Rope) x = x ∧
    evalLSRope (.cat x0Rope del0Rope) x = x :=
  ⟨evalStepFwd_evalStepBwd 0 x, evalStepBwd_evalStepFwd 0 x⟩

/-- Direct Pure-$F^+$ `del_0` half-cylinder decomposition: `del_0` maps slot `0` onto
    `Cyl(0, [false])` and slot `1` onto `Cyl(0, [true])`! -/
theorem direct_del0_slot0_slot1_half_cylinders (b : CanonBits) :
    evalLSRope del0Rope (CanonPoint.ofBits 0 b) = CanonPoint.ofBits 0 (push0 b) ∧
    evalLSRope del0Rope (CanonPoint.ofBits 1 b) = CanonPoint.ofBits 0 (push1 b) := by
  rcases b with ⟨stk, hcan⟩
  refine ⟨evalStepBwd_eq 0 stk hcan, ?_⟩
  cases stk with
  | nil => exact evalStepBwd_eq1_nil 0
  | cons c cs => exact evalStepBwd_eq1_cons 0 c cs hcan

/-- Direct slot-1 restricted Thompson-$F$ half-cylinder operators `P1 = f_1^{-1}|_{slot 1}`
    and `Q1 = (f_1^{-1} ∘ f_0)|_{slot 1}`! -/
def slot1IdPB : PBijection CanonPoint where
  fwd := fun x => if x.slot = 1 then some x else none
  bwd := fun x => if x.slot = 1 then some x else none
  fwd_bwd := fun x y h => by
    by_cases hx : x.slot = 1
    · simp only [hx, ↓reduceIte, Option.some.injEq] at h; subst h; simp [hx]
    · simp [hx] at h
  bwd_fwd := fun x y h => by
    by_cases hy : y.slot = 1
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h; subst h; simp [hy]
    · simp [hy] at h

def directSlot1P : PBijection CanonPoint where
  fwd := fun x => if x.slot = 1 then some (evalLSRope (leftHalfRope 1) x) else none
  bwd := fun x =>
    if x.slot = 1 then
      match pop0 x.toBits with
      | some b' => some (CanonPoint.ofBits 1 b')
      | none => none
    else none
  fwd_bwd := fun x y h => by
    by_cases hx : x.slot = 1
    · simp only [hx, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hx' : x = CanonPoint.ofBits 1 x.toBits := by
        rcases x with ⟨s, stk, hcan⟩
        exact CanonPoint.ext hx rfl
      rw [hx', evalLSRope_leftHalfRope 1 x.toBits]
      simp only [toBits_ofBits, pop0_push0]
      simp [CanonPoint.ofBits]
    · simp [hx] at h
  bwd_fwd := fun x y h => by
    by_cases hy : y.slot = 1
    · simp only [hy, ↓reduceIte] at h
      cases hp : pop0 y.toBits with
      | none => rw [hp] at h; cases h
      | some b' =>
        rw [hp] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [CanonPoint.ofBits, ↓reduceIte]
        have h1 : evalLSRope (leftHalfRope 1) (CanonPoint.ofBits 1 b') =
            CanonPoint.ofBits 1 (push0 b') := evalLSRope_leftHalfRope 1 b'
        change some (evalLSRope (leftHalfRope 1) (CanonPoint.ofBits 1 b')) = some y
        rw [h1, push0_of_pop0 hp]
        rcases y with ⟨s, stk, hcan⟩
        exact congrArg some (CanonPoint.ext hy.symm rfl)
    · simp [hy] at h

def directSlot1Q : PBijection CanonPoint where
  fwd := fun x => if x.slot = 1 then some (evalLSRope (rightHalfRope 1) x) else none
  bwd := fun x =>
    if x.slot = 1 then
      match pop1 x.toBits with
      | some b' => some (CanonPoint.ofBits 1 b')
      | none => none
    else none
  fwd_bwd := fun x y h => by
    by_cases hx : x.slot = 1
    · simp only [hx, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hx' : x = CanonPoint.ofBits 1 x.toBits := by
        rcases x with ⟨s, stk, hcan⟩
        exact CanonPoint.ext hx rfl
      rw [hx', evalLSRope_rightHalfRope (by omega : 1 ≤ 1) x.toBits]
      simp only [toBits_ofBits, pop1_push1]
      simp [CanonPoint.ofBits]
    · simp [hx] at h
  bwd_fwd := fun x y h => by
    by_cases hy : y.slot = 1
    · simp only [hy, ↓reduceIte] at h
      cases hp : pop1 y.toBits with
      | none => rw [hp] at h; cases h
      | some b' =>
        rw [hp] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [CanonPoint.ofBits, ↓reduceIte]
        have h1 : evalLSRope (rightHalfRope 1) (CanonPoint.ofBits 1 b') =
            CanonPoint.ofBits 1 (push1 b') := evalLSRope_rightHalfRope (by omega : 1 ≤ 1) b'
        change some (evalLSRope (rightHalfRope 1) (CanonPoint.ofBits 1 b')) = some y
        rw [h1, push1_of_pop1 hp]
        rcases y with ⟨s, stk, hcan⟩
        exact congrArg some (CanonPoint.ext hy.symm rfl)
    · simp [hy] at h

/-- **Direct Slot-1 Thompson-$F$ Multiplicative Orthogonality (`direct_slot1_pq_orthogonality`)**:
    Directly on slot `1`, the restricted Thompson-$F$ morphisms `P1 = f_1^{-1}|_{slot 1}` and
    `Q1 = (f_1^{-1} ∘ f_0)|_{slot 1}` satisfy `P1^*·P1 = id_1`, `Q1^*·Q1 = id_1`,
    `P1^*·Q1 = 0`, and `Q1^*·P1 = 0`! -/
theorem direct_slot1_pq_orthogonality :
    SemEq (directSlot1P.inv.comp directSlot1P) slot1IdPB ∧
    SemEq (directSlot1Q.inv.comp directSlot1Q) slot1IdPB ∧
    SemEq (directSlot1P.inv.comp directSlot1Q) (PBijection.zero CanonPoint) ∧
    SemEq (directSlot1Q.inv.comp directSlot1P) (PBijection.zero CanonPoint) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x.slot = 1
    · have hx' : x = CanonPoint.ofBits 1 x.toBits := by
        rcases x with ⟨s, stk, hcan⟩; exact CanonPoint.ext hx rfl
      simp only [PBijection.comp, PBijection.inv, directSlot1P, slot1IdPB, hx, ↓reduceIte,
        Option.bind_some]
      rw [hx', evalLSRope_leftHalfRope 1 x.toBits]
      simp only [toBits_ofBits, pop0_push0]
      simp [CanonPoint.ofBits]
    · simp [PBijection.comp, PBijection.inv, directSlot1P, slot1IdPB, hx]
  · intro x
    by_cases hx : x.slot = 1
    · have hx' : x = CanonPoint.ofBits 1 x.toBits := by
        rcases x with ⟨s, stk, hcan⟩; exact CanonPoint.ext hx rfl
      simp only [PBijection.comp, PBijection.inv, directSlot1Q, slot1IdPB, hx, ↓reduceIte,
        Option.bind_some]
      rw [hx', evalLSRope_rightHalfRope (by omega : 1 ≤ 1) x.toBits]
      simp only [toBits_ofBits, pop1_push1]
      simp [CanonPoint.ofBits]
    · simp [PBijection.comp, PBijection.inv, directSlot1Q, slot1IdPB, hx]
  · intro x
    by_cases hx : x.slot = 1
    · have hx' : x = CanonPoint.ofBits 1 x.toBits := by
        rcases x with ⟨s, stk, hcan⟩; exact CanonPoint.ext hx rfl
      simp only [PBijection.comp, PBijection.inv, directSlot1P, directSlot1Q, PBijection.zero,
        hx, ↓reduceIte, Option.bind_some]
      rw [hx', evalLSRope_rightHalfRope (by omega : 1 ≤ 1) x.toBits]
      simp only [toBits_ofBits, pop0_push1]
      simp [CanonPoint.ofBits]
    · simp [PBijection.comp, PBijection.inv, directSlot1P, directSlot1Q, PBijection.zero, hx]
  · intro x
    by_cases hx : x.slot = 1
    · have hx' : x = CanonPoint.ofBits 1 x.toBits := by
        rcases x with ⟨s, stk, hcan⟩; exact CanonPoint.ext hx rfl
      simp only [PBijection.comp, PBijection.inv, directSlot1P, directSlot1Q, PBijection.zero,
        hx, ↓reduceIte, Option.bind_some]
      rw [hx', evalLSRope_leftHalfRope 1 x.toBits]
      simp only [toBits_ofBits, pop1_push0]
      simp [CanonPoint.ofBits]
    · simp [PBijection.comp, PBijection.inv, directSlot1P, directSlot1Q, PBijection.zero, hx]

/-- Flat multiplicity-1 lifting of a partial bijection on `CanonPoint`:
    acts on `slot ≥ 1` by shifting `slot ↦ slot + 1`, and is undefined on `slot = 0`. -/
def flatLift1 (u : PBijection CanonPoint) : PBijection CanonPoint where
  fwd := fun p =>
    if 1 ≤ p.slot then
      (u.fwd ⟨p.slot - 1, p.stk, p.canon⟩).map (fun q => ⟨q.slot + 1, q.stk, q.canon⟩)
    else none
  bwd := fun p =>
    if 1 ≤ p.slot then
      (u.bwd ⟨p.slot - 1, p.stk, p.canon⟩).map (fun q => ⟨q.slot + 1, q.stk, q.canon⟩)
    else none
  fwd_bwd := fun p1 p2 h => by
    by_cases hp1 : 1 ≤ p1.slot
    · simp only [hp1, ↓reduceIte] at h
      cases hq : u.fwd ⟨p1.slot - 1, p1.stk, p1.canon⟩ with
      | none => simp [hq] at h
      | some q =>
        simp only [hq, Option.map_some, Option.some.injEq] at h
        subst h
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
        rw [u.fwd_bwd _ _ hq]
        simp only [Option.map_some]
        congr 1
        rcases p1 with ⟨s1, stk1, can1⟩
        exact CanonPoint.ext (by simp at hp1 ⊢; omega) rfl
    · simp [hp1] at h
  bwd_fwd := fun p1 p2 h => by
    by_cases hp2 : 1 ≤ p2.slot
    · simp only [hp2, ↓reduceIte] at h
      cases hq : u.bwd ⟨p2.slot - 1, p2.stk, p2.canon⟩ with
      | none => simp [hq] at h
      | some q =>
        simp only [hq, Option.map_some, Option.some.injEq] at h
        subst h
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
        rw [u.bwd_fwd _ _ hq]
        simp only [Option.map_some]
        congr 1
        rcases p2 with ⟨s2, stk2, can2⟩
        exact CanonPoint.ext (by simp at hp2 ⊢; omega) rfl
    · simp [hp2] at h

/-- Single-point partial identity projection at `x0 : CanonPoint`. -/
def pointProj (x0 : CanonPoint) : PBijection CanonPoint where
  fwd := fun x => if x = x0 then some x0 else none
  bwd := fun x => if x = x0 then some x0 else none
  fwd_bwd := fun x y h => by
    by_cases hx : x = x0
    · simp only [hx, ↓reduceIte, Option.some.injEq] at h; subst h; simp [hx]
    · simp [hx] at h
  bwd_fwd := fun x y h => by
    by_cases hy : y = x0
    · simp only [hy, ↓reduceIte, Option.some.injEq] at h; subst h; simp [hy]
    · simp [hy] at h

/-- **Sharp Multiplicity-1 No-Go Theorem (`lift1_no_orthogonal_commuting_rs`)**:
    On $\mathcal{P}_{\ge 1}$, flat multiplicity-1 `flatLift1` (`slot ↦ slot + 1`) has TRIVIAL
    centralizer: ANY partial bijection `R` whose domain contains $\mathcal{P}_{\ge 1}$ and
    which commutes with `flatLift1 u` for all `u` MUST fix EVERY point of $\mathcal{P}_{\ge 1}$!
    Consequently, NO two isometries `R, S` commuting with flat `lift(1, ·)` can satisfy
    `R^* · S = 0` on $\mathcal{P}_{\ge 1}$ — formally proving why Part 4's 2-adic slot-paired
    localized Thompson-$F$ pseudogroup is BOTH necessary and sufficient for full $\Lambda^*$! -/
theorem lift1_no_orthogonal_commuting_rs
    (R S : PBijection CanonPoint)
    (hR_iso : SemEq (R.inv.comp R) locIdPB)
    (hS_iso : SemEq (S.inv.comp S) locIdPB)
    (hR_comm : ∀ u, SemEq (R.comp (flatLift1 u)) ((flatLift1 u).comp R))
    (hS_comm : ∀ u, SemEq (S.comp (flatLift1 u)) ((flatLift1 u).comp S)) :
    (∀ p : CanonPoint, 1 ≤ p.slot → R.fwd p = some p ∧ S.fwd p = some p) ∧
    ¬ SemEq (R.inv.comp S) (PBijection.zero CanonPoint) := by
  have hfix : ∀ (T : PBijection CanonPoint),
      SemEq (T.inv.comp T) locIdPB →
      (∀ u, SemEq (T.comp (flatLift1 u)) ((flatLift1 u).comp T)) →
      ∀ p : CanonPoint, 1 ≤ p.slot → T.fwd p = some p := by
    intro T hTiso hTcomm p hp
    have hdom : ∃ q, T.fwd p = some q := by
      have h1 := hTiso p
      simp only [PBijection.comp, PBijection.inv, locIdPB, hp, ↓reduceIte] at h1
      cases hfp : T.fwd p with
      | none => rw [hfp] at h1; cases h1
      | some q => exact ⟨q, rfl⟩
    rcases hdom with ⟨q, hq⟩
    let p0 : CanonPoint := ⟨p.slot - 1, p.stk, p.canon⟩
    have hc := hTcomm (pointProj p0) p
    simp only [PBijection.comp, flatLift1, hp, ↓reduceIte, pointProj, hq,
      Option.bind_some] at hc
    have hp0_eq : (⟨p.slot - 1, p.stk, p.canon⟩ : CanonPoint) = p0 := rfl
    simp only [hp0_eq, ↓reduceIte, Option.map_some, Option.bind_some] at hc
    have hp_eq : (⟨p0.slot + 1, p0.stk, p0.canon⟩ : CanonPoint) = p := by
      rcases p with ⟨s, stk, hcan⟩
      exact CanonPoint.ext (by dsimp only [p0] at hp ⊢; omega) rfl
    rw [hp_eq, hq] at hc
    by_cases hqpos : 1 ≤ q.slot
    · simp only [hqpos, ↓reduceIte] at hc
      by_cases hqp : (⟨q.slot - 1, q.stk, q.canon⟩ : CanonPoint) = p0
      · have hqeq : q = p := by
          have hs := congrArg CanonPoint.slot hqp
          have hstk := congrArg CanonPoint.stk hqp
          simp only [p0] at hs hstk
          exact CanonPoint.ext (by omega) hstk
        rw [hqeq] at hq; exact hq
      · simp [hqp] at hc
    · simp [hqpos] at hc
  have hRp := hfix R hR_iso hR_comm
  have hSp := hfix S hS_iso hS_comm
  refine ⟨fun p hp => ⟨hRp p hp, hSp p hp⟩, ?_⟩
  intro hzero
  have hb := hzero CanonPoint.base1
  have h1 : 1 ≤ CanonPoint.base1.slot := by decide
  have hR1 := hRp CanonPoint.base1 h1
  have hS1 := hSp CanonPoint.base1 h1
  simp only [PBijection.comp, PBijection.inv, PBijection.zero, hS1, Option.bind_some] at hb
  rw [R.fwd_bwd _ _ hR1] at hb
  cases hb

/-! ============================================================================
    PART 6 — S8S10 Fan-Collision `ANN` ↔ GoI Non-Null Diagonal
             (`fan_pairing_iff_goi_nonzero_path`) & Master Unification Theorem
    ============================================================================ -/

/-- **Pure-$F^+$ `LSRope` Fan-Collision `ANN` Criterion (`pureFPlus_ann_iff_loop_fixes_base`)**:
    In Pure-$F^+$ diagrammatic `cat` order (`cat pA w` = `p_A w`, applying `p_A` then `w`):
    an S8S10 fan-collision `ANN` (`evalLSRope (cat pA w) o = evalLSRope pB o`) holds IF AND
    ONLY IF the composed loop `cat (cat pA w) (rev pB)` (functional weight `p_B^* · w · p_A`)
    stabilizes the base point `o`! -/
theorem pureFPlus_ann_iff_loop_fixes_base (pA w pB : LSRope) (o : CanonPoint) :
    evalLSRope (.cat pA w) o = evalLSRope pB o ↔
      evalLSRope (.cat (.cat pA w) (.rev pB)) o = o := by
  constructor
  · intro h
    simp only [evalLSRope_cat] at h ⊢
    rw [h]
    exact evalLSRope_rev_inv_right pB o
  · intro h
    simp only [evalLSRope_cat] at h ⊢
    have h2 := congrArg (evalLSRope pB) h
    have hinv := evalLSRope_rev_inv_left pB (evalLSRope w (evalLSRope pA o))
    simp only [evalLSRope_cat] at hinv
    rwa [hinv] at h2

/-- **HEADLINE THEOREM 5 (`fan_pairing_iff_goi_nonzero_path`)**:
    Exact correspondence between S8S10 fan-collision `ANN` (`(p_A w)(o) = p_B(o)`) and the
    Girard–Danos–Regnier GoI path weight `p_B^* · w · p_A` stabilizing the base point `o`!
    For ANY $\Lambda^*$ terms `pA, w, pB : LambdaTerm` and base point `o : GoIAddr` where
    `pB` has a defined origin coordinate `evalGoI pB o = some xB` (automatically satisfied for
    every isometry `pB^* · pB = 1`):
    1. **Pure-$F^+$ `ANN`**: `(embedLambda (.comp w pA)).act.fwd (iota o) = (embedLambda pB).act.fwd (iota o)`
    2. **$\iff$ GoI diagonal stabilization**: `(evalGoI (.comp (.inv pB) (.comp w pA))).fwd o = some o`
    3. **$\iff$ Pure-$F^+$ embedded loop stabilization**:
       `(embedLambda (.comp (.inv pB) (.comp w pA))).act.fwd (iota o) = some (iota o)`
    4. **And implies non-null diagonal in $\Lambda^*$**:
       `NonZeroPB (evalGoI (.comp (.inv pB) (.comp w pA)))` and
       `¬ SemEq (evalGoI (.comp (.inv pB) (.comp w pA))) (evalGoI .zero)`! -/
theorem fan_pairing_iff_goi_nonzero_path
    (pA w pB : LambdaTerm) (o xB : GoIAddr)
    (hpB : (evalGoI pB).fwd o = some xB) :
    let loopTerm := LambdaTerm.comp (.inv pB) (.comp w pA)
    ((embedLambda (.comp w pA)).act.fwd (iota o) = (embedLambda pB).act.fwd (iota o) ↔
      (evalGoI loopTerm).fwd o = some o) ∧
    ((evalGoI loopTerm).fwd o = some o ↔
      (embedLambda loopTerm).act.fwd (iota o) = some (iota o)) ∧
    ((evalGoI loopTerm).fwd o = some o →
      NonZeroPB (evalGoI loopTerm) ∧ ¬ SemEq (evalGoI loopTerm) (evalGoI .zero)) := by
  intro loopTerm
  have hEqWP : (embedLambda (.comp w pA)).act.fwd (iota o) =
      ((evalGoI (.comp w pA)).fwd o).map iota := by
    rw [embedLambda_eq_transport (.comp w pA) (iota o), transportPB_iota]
  have hEqB : (embedLambda pB).act.fwd (iota o) = some (iota xB) := by
    rw [embedLambda_eq_transport pB (iota o), transportPB_iota, hpB]
    rfl
  have hEqLoop : (embedLambda loopTerm).act.fwd (iota o) =
      ((evalGoI loopTerm).fwd o).map iota := by
    rw [embedLambda_eq_transport loopTerm (iota o), transportPB_iota]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hann
      rw [hEqWP, hEqB] at hann
      cases hwp : (evalGoI (.comp w pA)).fwd o with
      | none => rw [hwp] at hann; cases hann
      | some y =>
        rw [hwp] at hann
        simp only [Option.map_some, Option.some.injEq] at hann
        have hy : y = xB := iota_injective hann
        subst hy
        change ((evalGoI (.comp w pA)).fwd o).bind (evalGoI pB).bwd = some o
        rw [hwp, Option.bind_some]
        exact (evalGoI pB).fwd_bwd o y hpB
    · intro hstab
      simp only [loopTerm, evalGoI, PBijection.comp, PBijection.inv] at hstab
      change ((evalGoI (.comp w pA)).fwd o).bind (evalGoI pB).bwd = some o at hstab
      cases hwp : (evalGoI (.comp w pA)).fwd o with
      | none => rw [hwp] at hstab; cases hstab
      | some y =>
        rw [hwp, Option.bind_some] at hstab
        have hy : (evalGoI pB).fwd o = some y := (evalGoI pB).bwd_fwd o y hstab
        rw [hpB] at hy
        injection hy with hy
        subst hy
        rw [hEqWP, hwp, hEqB]
        rfl
  · constructor
    · intro hstab
      rw [hEqLoop, hstab]
      rfl
    · intro hstab
      rw [hEqLoop] at hstab
      cases hl : (evalGoI loopTerm).fwd o with
      | none => rw [hl] at hstab; cases hstab
      | some y =>
        rw [hl] at hstab
        simp only [Option.map_some, Option.some.injEq] at hstab
        rw [iota_injective hstab]
  · intro hstab
    exact ⟨⟨o, o, hstab⟩, nonZeroPB_iff_not_zero _ ⟨o, o, hstab⟩⟩

/-- Every isometry `u` (`u^* · u = 1`) is automatically total at EVERY GoI address `o`! -/
theorem isometry_total_at (u : LambdaTerm) (hiso : SemEq (evalGoI (.comp (.inv u) u)) (evalGoI .one))
    (o : GoIAddr) : ∃ y, (evalGoI u).fwd o = some y := by
  have h := hiso o
  simp only [evalGoI, PBijection.comp, PBijection.inv, PBijection.id] at h
  cases hu : (evalGoI u).fwd o with
  | none => rw [hu] at h; cases h
  | some y => exact ⟨y, rfl⟩

/-- **Orthogonal GoI Path Forbids `ANN` (`orthogonal_goi_path_forbids_ann`)**:
    If `p_B^* · w · p_A = 0` in $\Lambda^*$ (disjoint Pure-$F^+$ cylinders), then S8S10 fan
    annihilation `ANN` is mathematically IMPOSSIBLE! -/
theorem orthogonal_goi_path_forbids_ann
    (pA w pB : LambdaTerm) (o xB : GoIAddr)
    (hpB : (evalGoI pB).fwd o = some xB)
    (horth : SemEq (evalGoI (.comp (.inv pB) (.comp w pA))) (evalGoI .zero)) :
    (embedLambda (.comp w pA)).act.fwd (iota o) ≠ (embedLambda pB).act.fwd (iota o) := by
  intro hann
  have hstab := (fan_pairing_iff_goi_nonzero_path pA w pB o xB hpB).1.mp hann
  have hz := horth o
  rw [hstab] at hz
  cases hz

/-- **Concrete Kernel-Verified `ANN` & Orthogonal-`COMM` Witnesses (`concrete_ann_and_orth_witnesses`)**:
    1. Same-branch fan collision `p_A = p, w = 1, p_B = p`: `ANN` holds & `p^* · 1 · p` stabilizes `o`;
    2. Orthogonal multiplicative branches `p_A = p, w = 1, p_B = q`: `q^* · 1 · p = 0` forbids `ANN`;
    3. Orthogonal contraction branches `p_A = r, w = 1, p_B = s`: `s^* · 1 · r = 0` forbids `ANN`;
    4. Dereliction naturality pairing `p_A = !p, w = d, p_B = p` at `o = (pairNat 0 0, []) = goiOrigin`:
       `d · !p = p · d` matches `ANN` at `o` (`d(0, push0 []) = (0, push0 []) = p(0, [])`)! -/
theorem concrete_ann_and_orth_witnesses :
    ((embedLambda (.comp .one .p)).act.fwd (iota goiOrigin) =
      (embedLambda .p).act.fwd (iota goiOrigin)) ∧
    ((embedLambda (.comp .one .p)).act.fwd (iota goiOrigin) ≠
      (embedLambda .q).act.fwd (iota goiOrigin)) ∧
    ((embedLambda (.comp .one .r)).act.fwd (iota goiOrigin) ≠
      (embedLambda .s).act.fwd (iota goiOrigin)) ∧
    ((embedLambda (.comp .d (.bang .p))).act.fwd (iota goiOrigin) =
      (embedLambda .p).act.fwd (iota goiOrigin)) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact orthogonal_goi_path_forbids_ann .p .one .q goiOrigin (0, push1 CanonBits.empty) rfl
      (fun x => by simpa [evalGoI, PBijection.comp, PBijection.id] using goi_q_p_orth x)
  · exact orthogonal_goi_path_forbids_ann .r .one .s goiOrigin
      (pairNat (2 * (unpairNat 0).1 + 1) (unpairNat 0).2, CanonBits.empty) rfl
      (fun x => by simpa [evalGoI, PBijection.comp, PBijection.id] using goi_s_r_orth x)
  · have hnat := (embed_all_lambda_star_axioms .p .one).2.2.2.2.2.2.2.2.2.2.2.2.1 (iota goiOrigin)
    rw [hnat]
    rfl

/-- **MASTER UNIFICATION THEOREM (`dynamic_algebra_thompson_embed_master`)**:
    Unites ALL 6 parts of Track 35D in a single machine-checked statement:
    1. Full inverse-semigroup & Girard–Danos–Regnier $\Lambda^*$ axioms (orthogonality,
       `!`-functoriality, dereliction/digging/contraction/exchange naturality);
    2. Exact faithful `^*`-inverse-semigroup embedding $\Phi : \Lambda^* \hookrightarrow \mathrm{PartialAct}(F, \mathcal{P})$
       into localized Thompson-$F$ actions on `CanonPoint` (`embed_homomorphism`,
       `embed_faithful_on_valid_paths`, `embed_preserves_orthogonality`);
    3. Direct global Pure-$F^+$ spine identities (`x_0 ∘ lift(1, u) = lift(2, u) ∘ x_0` and
       `del_0 ∘ lift(1, u) = u ∘ del_0` for `FixesSlotZero u`) + Multiplicity-1 No-Go Theorem;
    4. Exact S8S10 fan-collision `ANN` ↔ GoI non-null diagonal stabilization
       (`pureFPlus_ann_iff_loop_fixes_base` & `fan_pairing_iff_goi_nonzero_path`)! -/
theorem dynamic_algebra_thompson_embed_master (u v : LambdaTerm) (r : LSRope) (x : CanonPoint) :
    -- (1) Full $\Lambda^*$ naturality & orthogonality on GoI stack model
    (SemEq (evalGoI (.comp (.inv .p) .p)) (evalGoI .one) ∧
     SemEq (evalGoI (.comp (.inv .p) .q)) (evalGoI .zero) ∧
     SemEq (evalGoI (.comp (.inv .r) .s)) (evalGoI .zero) ∧
     SemEq (evalGoI (.comp .d (.bang u))) (evalGoI (.comp u .d)) ∧
     SemEq (evalGoI (.comp .t (.bang u))) (evalGoI (.comp (.bang (.bang u)) .t)) ∧
     SemEq (evalGoI (.comp .r (.bang u))) (evalGoI (.comp (.bang u) .r)) ∧
     SemEq (evalGoI (.comp .s (.bang u))) (evalGoI (.comp (.bang u) .s))) ∧
    -- (2) Exact homomorphism, faithfulness & orthogonality preservation of $\Phi$
    (SemEq (embedLambda (.comp u v)).act ((embedLambda u).act.comp (embedLambda v).act) ∧
     SemEq (embedLambda (.inv u)).act (embedLambda u).act.inv ∧
     (SemEq (evalGoI u) (evalGoI v) ↔ SemEq (embedLambda u).act (embedLambda v).act) ∧
     (SemEq (evalGoI (.comp u v)) (evalGoI .zero) ↔
       DisjointRangeDom (embedLambda v).act (embedLambda u).act)) ∧
    -- (3) Direct Pure-$F^+$ global spine identities (`t = x_0`, `d = del_0`, `! = lift(1, ·)`)
    (evalLSRope (.cat (.lift r 1) x0Rope) x =
       evalLSRope (.cat x0Rope (.lift (.lift r 1) 1)) x ∧
     (FixesSlotZero (evalLSRope r) →
       evalLSRope (.cat (.lift r 1) del0Rope) x = evalLSRope (.cat del0Rope r) x)) ∧
    -- (4) S8S10 fan-collision `ANN` ↔ GoI non-null diagonal stabilization
    (∀ (pA w pB : LambdaTerm) (o xB : GoIAddr),
      (evalGoI pB).fwd o = some xB →
      ((embedLambda (.comp w pA)).act.fwd (iota o) = (embedLambda pB).act.fwd (iota o) ↔
        (evalGoI (.comp (.inv pB) (.comp w pA))).fwd o = some o)) := by
  refine ⟨⟨goi_p_iso, goi_p_q_orth, goi_r_s_orth,
           goi_dereliction_naturality u, goi_digging_naturality u,
           goi_contraction_naturality_r u, goi_contraction_naturality_s u⟩,
          ⟨(embed_homomorphism u v).1, (embed_homomorphism u v).2.1,
           (embed_faithful_on_valid_paths u v).1,
           embed_preserves_orthogonality u v⟩,
          ⟨direct_t_digging_naturality r x, fun h => direct_d_dereliction_naturality r h x⟩,
          fun pA w pB o xB hpB => (fan_pairing_iff_goi_nonzero_path pA w pB o xB hpB).1⟩

end S8S10.DynamicAlgebraThompsonEmbed

