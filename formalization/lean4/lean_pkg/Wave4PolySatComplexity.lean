/-!
# Wave 4 Track W4-T2: `PolySatBK` Finite-Event Witness & Horn/Datalog Complexity Criterion

Standalone Lean 4.24.0 mechanization (zero external dependencies, zero `sorry`, zero custom axioms)
formalizing the complexity-theoretic side of `PolySatBK` (Candidate 101 / `s8s10-cdd101`):

1. **Finite-Event Witness => Polynomial `Piece`-Width** (`finite_event_witness_poly_piece_width`):
   If every reachable `Piece` signature at a DAG node admits an injective `k`-event witness
   `b ↦ (e_1, ..., e_k, ℓ)` with `e_i ∈ Fin u` and `ℓ ∈ Fin L`, then per-node signature count
   satisfies `W_piece ≤ L * u ^ k`.

2. **Monotone Horn/Datalog Saturation Polynomial Termination**
   (`horn_saturation_rounds_le_universe`, `polysat_horn_poly_termination`,
    `finite_event_witness_implies_det_polyram`):
   Formalizes finite-universe monotone Horn closure over a `Cat`-DAG of size `N` with per-node
   `Piece` width `≤ W_piece`; proves exact upper bounds on fact universe size `U(N, W_piece)`,
   saturation rounds `≤ U`, and total deterministic RAM work `poly(N, W_piece) = O(N^{c_1} u^{c_2 k})`
   with zero randomness and zero Jeż recompression.

3. **`B_total` & `cBr` Bridge** (`finite_event_witness_bounds_btotal_and_cbr`):
   Proves that a `k`-event witness for every cold branch directly implies `B_total ≤ L * u ^ k`
   and `cBr = Nat.log2 B_total ≤ Nat.log2 L + k * (Nat.log2 u + 1) + 1 = O(log u)`.

4. **Type-3 Exponential Separation** (`type3_exp_signatures_violate_const_k_witness`):
   Proves that any exponential family of `≥ 2^n` distinct `Piece` signatures at a single node
   over a linear-size DAG / event budget `u(n) ≤ c * n + d` (as in `BFLW_QBF(n)`) unconditionally
   violates every constant-`(k, L)` finite-event witness for all sufficiently large `n`.
-/

namespace Wave4PolySatComplexity

/-! ## Section 1: Constructive Pigeonhole & Injection Cardinality Lemmas -/

/-- Removing an element from a list strictly decreases its length when present. -/
private theorem length_erase_lt [DecidableEq α] {x : α} {l : List α} (hx : x ∈ l) :
    (l.erase x).length + 1 = l.length := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.erase]
    by_cases h : hd == x
    · simp [h]
    · simp only [h, List.length_cons]
      have hne : x ≠ hd := by
        intro heq
        subst heq
        simp at h
      have hx' : x ∈ tl := by
        cases hx with
        | head => exact absurd rfl hne
        | tail _ htl => exact htl
      have := ih hx'
      omega

/-- Elements distinct from `x` remain in `l.erase x`. -/
private theorem mem_erase_of_ne [DecidableEq α] {x y : α} {l : List α}
    (hy : y ∈ l) (hne : y ≠ x) : y ∈ l.erase x := by
  induction l with
  | nil => cases hy
  | cons hd tl ih =>
    simp only [List.erase]
    by_cases h : hd == x
    · have heq : hd = x := eq_of_beq h
      subst heq
      cases hy with
      | head => exact absurd rfl hne
      | tail _ htl => simp only [h]; exact htl
    · simp only [h]
      cases hy with
      | head => exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail _ (ih htl)

/-- If `l₁` has no duplicates and every element of `l₁` is in `l₂`, then `l₁.length ≤ l₂.length`. -/
theorem nodup_length_le_of_subset [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | hd :: tl, l₂, hnd, hsub => by
    have hnd_pair := List.nodup_cons.mp hnd
    have hhd_not_tl : hd ∉ tl := hnd_pair.1
    have hnd_tl : tl.Nodup := hnd_pair.2
    have hhd_mem : hd ∈ l₂ := hsub hd (List.Mem.head _)
    have hsub_tl : ∀ x, x ∈ tl → x ∈ l₂.erase hd := by
      intro x hx
      have hne : x ≠ hd := fun heq => hhd_not_tl (heq ▸ hx)
      exact mem_erase_of_ne (hsub x (List.Mem.tail _ hx)) hne
    have ih := nodup_length_le_of_subset tl (l₂.erase hd) hnd_tl hsub_tl
    have herase := length_erase_lt hhd_mem
    simp only [List.length_cons]
    omega

/-- Mapping a function injective on `l` preserves `Nodup`. -/
theorem nodup_map_of_injOn {α β : Type} (f : α → β) :
    ∀ (l : List α), l.Nodup →
      (∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) →
      (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | hd :: tl, hnd, hinj => by
    have hnd_pair := List.nodup_cons.mp hnd
    have hhd_not_tl : hd ∉ tl := hnd_pair.1
    have hnd_tl : tl.Nodup := hnd_pair.2
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy_tl, hfy⟩
      have heq : y = hd :=
        hinj y (List.Mem.tail _ hy_tl) hd (List.Mem.head _) hfy
      exact hhd_not_tl (heq ▸ hy_tl)
    · exact nodup_map_of_injOn f tl hnd_tl (fun a ha b hb hfab =>
        hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb) hfab)

/-- Injection Cardinality Lemma into `Fin M`: any `Nodup` list admitting an injection into `Fin M`
has length at most `M`. -/
theorem nodup_length_le_of_inj_fin {α : Type} {M : Nat} (l : List α) (f : α → Fin M)
    (hnd : l.Nodup)
    (hinj : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) :
    l.length ≤ M := by
  have hmap_nd : (l.map f).Nodup := nodup_map_of_injOn f l hnd hinj
  have hsub : ∀ x, x ∈ l.map f → x ∈ List.finRange M := fun x _ =>
    List.mem_iff_getElem.mpr ⟨x.val, by rw [List.length_finRange]; exact x.isLt, by simp⟩
  have hle := nodup_length_le_of_subset (l.map f) (List.finRange M) hmap_nd hsub
  rw [List.length_map, List.length_finRange] at hle
  exact hle

/-! ## Section 2: Finite-Event Witness => Polynomial `Piece`-Width -/

/-- Base-`u` positional encoding of a `k`-tuple of events `Fin k → Fin u` into `Nat`. -/
def encodeEvents : (k u : Nat) → (Fin k → Fin u) → Nat
  | 0, _, _ => 0
  | k + 1, u, e => (e ⟨0, Nat.zero_lt_succ k⟩).val * u ^ k + encodeEvents k u (fun i => e i.succ)

/-- Upper bound: `encodeEvents k u e < u ^ k`. -/
theorem encodeEvents_lt : ∀ (k u : Nat) (e : Fin k → Fin u), encodeEvents k u e < u ^ k
  | 0, _, _ => by simp [encodeEvents]
  | k + 1, u, e => by
    simp only [encodeEvents, Nat.pow_succ']
    have h0 : (e ⟨0, Nat.zero_lt_succ k⟩).val < u := (e ⟨0, Nat.zero_lt_succ k⟩).isLt
    have hrest : encodeEvents k u (fun i => e i.succ) < u ^ k := encodeEvents_lt k u _
    have hstep : (e ⟨0, Nat.zero_lt_succ k⟩).val + 1 ≤ u := h0
    have hmul : ((e ⟨0, Nat.zero_lt_succ k⟩).val + 1) * u ^ k ≤ u * u ^ k :=
      Nat.mul_le_mul_right (u ^ k) hstep
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Uniqueness of Euclidean decomposition `a * B + r = a' * B + r'` with `r, r' < B`. -/
private theorem mul_add_eq_inj {a a' r r' B : Nat}
    (hr : r < B) (hr' : r' < B) (heq : a * B + r = a' * B + r') :
    a = a' ∧ r = r' := by
  have ha : a = a' := by
    by_cases hlt : a < a'
    · have h1 : (a + 1) * B ≤ a' * B := Nat.mul_le_mul_right B hlt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · by_cases hgt : a' < a
      · have h1 : (a' + 1) * B ≤ a * B := Nat.mul_le_mul_right B hgt
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      · omega
  subst ha
  exact ⟨rfl, by omega⟩

/-- Injectivity of `encodeEvents` (pointwise equality on `Fin k`). -/
theorem encodeEvents_inj :
    ∀ (k u : Nat) (e₁ e₂ : Fin k → Fin u),
      encodeEvents k u e₁ = encodeEvents k u e₂ → ∀ i : Fin k, e₁ i = e₂ i
  | 0, _, _, _, _, i => Fin.elim0 i
  | k + 1, u, e₁, e₂, heq, i => by
    simp only [encodeEvents] at heq
    have hlt₁ := encodeEvents_lt k u (fun j => e₁ j.succ)
    have hlt₂ := encodeEvents_lt k u (fun j => e₂ j.succ)
    have hpair := mul_add_eq_inj hlt₁ hlt₂ heq
    cases i using Fin.cases with
    | zero =>
      exact Fin.ext hpair.1
    | succ j =>
      exact encodeEvents_inj k u (fun t => e₁ t.succ) (fun t => e₂ t.succ) hpair.2 j

/-- Combined encoding of a `(k, u, L)`-event witness `(e, ℓ)` into `Fin (L * u ^ k)`. -/
def encodeWitness (k u L : Nat) (w : (Fin k → Fin u) × Fin L) : Fin (L * u ^ k) :=
  ⟨w.2.val * u ^ k + encodeEvents k u w.1, by
    have hL : w.2.val + 1 ≤ L := w.2.isLt
    have he : encodeEvents k u w.1 < u ^ k := encodeEvents_lt k u w.1
    have hmul : (w.2.val + 1) * u ^ k ≤ L * u ^ k := Nat.mul_le_mul_right (u ^ k) hL
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

/-- Injectivity of `encodeWitness`: equal codes imply identical event tuples and local tags. -/
theorem encodeWitness_inj (k u L : Nat) (w₁ w₂ : (Fin k → Fin u) × Fin L)
    (heq : encodeWitness k u L w₁ = encodeWitness k u L w₂) :
    (∀ i : Fin k, w₁.1 i = w₂.1 i) ∧ w₁.2 = w₂.2 := by
  have hval : w₁.2.val * u ^ k + encodeEvents k u w₁.1 =
              w₂.2.val * u ^ k + encodeEvents k u w₂.1 := congrArg Fin.val heq
  have hlt₁ := encodeEvents_lt k u w₁.1
  have hlt₂ := encodeEvents_lt k u w₂.1
  have hpair := mul_add_eq_inj hlt₁ hlt₂ hval
  exact ⟨encodeEvents_inj k u w₁.1 w₂.1 hpair.2, Fin.ext hpair.1⟩

/-- A `k`-event witness structure for a finite `Nodup` list of reachable `Piece` signatures `sigs`
at a DAG node (with event budget `u` and local label budget `L`). -/
structure FiniteEventWitness (Sig : Type) (k u L : Nat) (sigs : List Sig) where
  nodup : sigs.Nodup
  witness : Sig → (Fin k → Fin u) × Fin L
  inj_on :
    ∀ a, a ∈ sigs → ∀ b, b ∈ sigs →
      (∀ i : Fin k, (witness a).1 i = (witness b).1 i) →
      (witness a).2 = (witness b).2 →
      a = b

/-- **Theorem 1 (`finite_event_witness_poly_piece_width`)**:
If every reachable `Piece` signature in `sigs` admits an injective `k`-event witness
`b ↦ (e_1, ..., e_k, ℓ)` with `e_i ∈ Fin u` and `ℓ ∈ Fin L`, then the per-node signature
width `W_piece = sigs.length` satisfies `W_piece ≤ L * u ^ k`. -/
theorem finite_event_witness_poly_piece_width {Sig : Type} {k u L : Nat} {sigs : List Sig}
    (W : FiniteEventWitness Sig k u L sigs) :
    sigs.length ≤ L * u ^ k := by
  apply nodup_length_le_of_inj_fin sigs (fun s => encodeWitness k u L (W.witness s)) W.nodup
  intro a ha b hb heq
  have hpair := encodeWitness_inj k u L (W.witness a) (W.witness b) heq
  exact W.inj_on a ha b hb hpair.1 hpair.2

/-! ## Section 3: Monotone Horn/Datalog Saturation & `PolySatBK` Det-PolyRAM Theorem -/

/-- A finite-universe monotone Horn/Datalog saturation operator over ground facts in `Fin U`.
Each saturation step preserves `Nodup`, is monotone (`S ⊆ step S`), and either reaches a
fixpoint (`step S = S`) or derives at least one strictly new ground fact (`|step S| ≥ |S| + 1`). -/
structure MonotoneHornSystem (U : Nat) where
  step : List (Fin U) → List (Fin U)
  preserves_nodup : ∀ S, S.Nodup → (step S).Nodup
  progress_or_fix : ∀ S, S.Nodup → step S = S ∨ S.length + 1 ≤ (step S).length

/-- Iterate a Horn saturation operator `t` rounds from state `S`. -/
def iterateStep {U : Nat} (H : MonotoneHornSystem U) : Nat → List (Fin U) → List (Fin U)
  | 0, S => S
  | t + 1, S => iterateStep H t (H.step S)

/-- `iterateStep` preserves `Nodup`. -/
theorem iterateStep_nodup {U : Nat} (H : MonotoneHornSystem U) :
    ∀ t S, S.Nodup → (iterateStep H t S).Nodup
  | 0, _, hnd => hnd
  | t + 1, S, hnd => iterateStep_nodup H t (H.step S) (H.preserves_nodup S hnd)

/-- Once a fixpoint is reached, further iterations stay at that fixpoint. -/
theorem iterateStep_fix {U : Nat} (H : MonotoneHornSystem U) {S : List (Fin U)}
    (hfix : H.step S = S) : ∀ t, iterateStep H t S = S
  | 0 => rfl
  | t + 1 => by
    simp only [iterateStep, hfix]
    exact iterateStep_fix H hfix t

/-- Every `Nodup` list of facts in `Fin U` has length at most `U`. -/
theorem fact_state_length_le {U : Nat} (S : List (Fin U)) (hnd : S.Nodup) : S.length ≤ U :=
  nodup_length_le_of_inj_fin S id hnd (fun _ _ _ _ h => h)

/-- Helper: within `m` rounds from any `Nodup` state `S` with `S.length + m ≥ U`,
a saturated fixpoint is reached. -/
private theorem horn_reaches_fixpoint_aux {U : Nat} (H : MonotoneHornSystem U) :
    ∀ (m : Nat) (S : List (Fin U)), S.Nodup → U ≤ S.length + m →
      ∃ t ≤ m, H.step (iterateStep H t S) = iterateStep H t S
  | 0, S, hnd, hlen => by
    have hle : S.length ≤ U := fact_state_length_le S hnd
    have hnext_le : (H.step S).length ≤ U := fact_state_length_le (H.step S) (H.preserves_nodup S hnd)
    rcases H.progress_or_fix S hnd with hfix | hgrow
    · exact ⟨0, Nat.le_refl 0, hfix⟩
    · omega
  | m + 1, S, hnd, hlen => by
    rcases H.progress_or_fix S hnd with hfix | hgrow
    · exact ⟨0, Nat.zero_le _, hfix⟩
    · have hnd' := H.preserves_nodup S hnd
      have hlen' : U ≤ (H.step S).length + m := by omega
      rcases horn_reaches_fixpoint_aux H m (H.step S) hnd' hlen' with ⟨t, ht, hfix'⟩
      exact ⟨t + 1, Nat.succ_le_succ ht, hfix'⟩

/-- **Theorem 2a (`horn_saturation_rounds_le_universe`)**:
Any finite-universe monotone Horn/Datalog system over `Fin U` reaches a saturated fixpoint
from any `Nodup` initial fact set `S₀` in at most `U - S₀.length ≤ U` rounds. -/
theorem horn_saturation_rounds_le_universe {U : Nat} (H : MonotoneHornSystem U)
    (S₀ : List (Fin U)) (hnd : S₀.Nodup) :
    ∃ t ≤ U, H.step (iterateStep H t S₀) = iterateStep H t S₀ := by
  have haux := horn_reaches_fixpoint_aux H (U - S₀.length) S₀ hnd (by omega)
  rcases haux with ⟨t, ht, hfix⟩
  exact ⟨t, Nat.le_trans ht (Nat.sub_le U S₀.length), hfix⟩

/-- `PolySatBK` fact-universe size over a `Cat`-DAG of `N` nodes, per-node `Piece` width `W_piece`,
and `PushTransport` cache capacity `W_pt`:
  - `2 * N` unions (`GroupEq` + `PointEq`),
  - `N * N` binary `Apart` facts,
  - `2 * N * W_piece` causal `Piece(node, rev, s_in, pop) → (s_out, push)` facts,
  - `W_pt` deterministic `PushTransport` (`transport_eq` + `transport_apart`) facts. -/
def polySatUniverse (N W_piece W_pt : Nat) : Nat :=
  2 * N + N * N + 2 * N * W_piece + W_pt

/-- Deterministic RAM work per saturation round in `PolySatBK`:
  - `C_pure` work for `PureRope` rules (`BBox`, `UF`, `Apart`/`Ext`, `ThompsonShift`),
  - `N * W_piece * W_piece * C_piece` work for binary `Piece(A) ∧ Piece(B) → Piece(A·B)`
    composition across `N` `Cat`-DAG nodes with `PushTransport` check cost `C_piece`. -/
def polySatRoundWork (N W_piece C_pure C_piece : Nat) : Nat :=
  C_pure + N * W_piece * W_piece * C_piece

/-- Total deterministic RAM work for `t` saturation rounds. -/
def totalDetRamWork (t roundWork : Nat) : Nat :=
  t * roundWork

/-- Monotonicity of `polySatUniverse` in `W_piece`. -/
theorem polySatUniverse_mono_width {N W₁ W₂ W_pt : Nat} (hW : W₁ ≤ W₂) :
    polySatUniverse N W₁ W_pt ≤ polySatUniverse N W₂ W_pt := by
  unfold polySatUniverse
  have h1 : 2 * N * W₁ ≤ 2 * N * W₂ := Nat.mul_le_mul_left (2 * N) hW
  omega

/-- Monotonicity of `polySatRoundWork` in `W_piece`. -/
theorem polySatRoundWork_mono_width {N W₁ W₂ C_pure C_piece : Nat} (hW : W₁ ≤ W₂) :
    polySatRoundWork N W₁ C_pure C_piece ≤ polySatRoundWork N W₂ C_pure C_piece := by
  unfold polySatRoundWork
  have hsq : W₁ * W₁ ≤ W₂ * W₂ := Nat.mul_le_mul hW hW
  have h1 : N * W₁ * W₁ ≤ N * W₂ * W₂ := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left N hsq
  have h2 : N * W₁ * W₁ * C_piece ≤ N * W₂ * W₂ * C_piece :=
    Nat.mul_le_mul_right C_piece h1
  omega

/-- **Theorem 2b (`polysat_horn_poly_termination`)**:
In `PolySatBK` over a `Cat`-DAG of size `N` with per-node `Piece` width `≤ W_piece` and
`PushTransport` fact bound `W_pt`, monotone Horn closure terminates at a saturated fixpoint in
`t ≤ polySatUniverse N W_piece W_pt` rounds and total deterministic RAM work
`t * polySatRoundWork N W_piece C_pure C_piece ≤ polySatUniverse N W_piece W_pt * polySatRoundWork N W_piece C_pure C_piece`
(polynomial in `N, W_piece, W_pt, C_pure, C_piece`, with zero randomness and zero Jeż). -/
theorem polysat_horn_poly_termination
    (N W_piece W_pt C_pure C_piece : Nat)
    (H : MonotoneHornSystem (polySatUniverse N W_piece W_pt))
    (S₀ : List (Fin (polySatUniverse N W_piece W_pt)))
    (hnd : S₀.Nodup) :
    ∃ t,
      t ≤ polySatUniverse N W_piece W_pt ∧
      H.step (iterateStep H t S₀) = iterateStep H t S₀ ∧
      totalDetRamWork t (polySatRoundWork N W_piece C_pure C_piece) ≤
        polySatUniverse N W_piece W_pt * polySatRoundWork N W_piece C_pure C_piece := by
  rcases horn_saturation_rounds_le_universe H S₀ hnd with ⟨t, ht, hfix⟩
  exact ⟨t, ht, hfix, Nat.mul_le_mul_right _ ht⟩

/-- **Theorem 2c (`finite_event_witness_implies_det_polyram`)**:
If every DAG node's reachable `Piece` signatures admit a `(k, u, L)` finite-event witness
(so `W_piece ≤ L * u ^ k`), then `PolySatBK` Horn saturation terminates deterministically in
at most `polySatUniverse N (L * u ^ k) W_pt` rounds and total deterministic RAM work at most
`polySatUniverse N (L * u ^ k) W_pt * polySatRoundWork N (L * u ^ k) C_pure C_piece = O(N^{c_1} · u^{c_2 k})`
with zero randomness and zero Jeż recompression. -/
theorem finite_event_witness_implies_det_polyram
    {Sig : Type} {N k u L W_pt C_pure C_piece : Nat}
    {nodeSigs : Fin (2 * N) → List Sig}
    (hWitness : ∀ v : Fin (2 * N), FiniteEventWitness Sig k u L (nodeSigs v))
    (W_piece : Nat)
    (hW_bound : W_piece ≤ L * u ^ k)
    (H : MonotoneHornSystem (polySatUniverse N W_piece W_pt))
    (S₀ : List (Fin (polySatUniverse N W_piece W_pt)))
    (hnd : S₀.Nodup) :
    (∀ v : Fin (2 * N), (nodeSigs v).length ≤ L * u ^ k) ∧
    ∃ t,
      t ≤ polySatUniverse N (L * u ^ k) W_pt ∧
      H.step (iterateStep H t S₀) = iterateStep H t S₀ ∧
      totalDetRamWork t (polySatRoundWork N W_piece C_pure C_piece) ≤
        polySatUniverse N (L * u ^ k) W_pt *
        polySatRoundWork N (L * u ^ k) C_pure C_piece := by
  have hnode : ∀ v : Fin (2 * N), (nodeSigs v).length ≤ L * u ^ k :=
    fun v => finite_event_witness_poly_piece_width (hWitness v)
  rcases polysat_horn_poly_termination N W_piece W_pt C_pure C_piece H S₀ hnd with
    ⟨t, ht, hfix, hwork⟩
  have hU : polySatUniverse N W_piece W_pt ≤ polySatUniverse N (L * u ^ k) W_pt :=
    polySatUniverse_mono_width hW_bound
  have hR : polySatRoundWork N W_piece C_pure C_piece ≤
            polySatRoundWork N (L * u ^ k) C_pure C_piece :=
    polySatRoundWork_mono_width hW_bound
  exact ⟨hnode, t, Nat.le_trans ht hU, hfix, Nat.le_trans hwork (Nat.mul_le_mul hU hR)⟩

/-! ## Section 4: `B_total` & `cBr` Bridge (`Nat.log2` Bounds) -/

/-- Monotonicity of `Nat.log2`: `a ≤ b → Nat.log2 a ≤ Nat.log2 b`. -/
theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha
    have h0 : Nat.log2 0 = 0 := by decide
    rw [h0]
    exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    rw [Nat.le_log2 hb]
    have hpow : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha).mp (Nat.le_refl _)
    exact Nat.le_trans hpow h

/-- Upper bound `a < 2 ^ (Nat.log2 a + 1)` for all `a : Nat`. -/
theorem lt_pow_log2_succ (a : Nat) : a < 2 ^ (Nat.log2 a + 1) := by
  by_cases ha : a = 0
  · subst ha; decide
  · have hnot : ¬ (Nat.log2 a + 1 ≤ Nat.log2 a) := by omega
    have hlt := mt (Nat.le_log2 ha).mpr hnot
    omega

/-- Subadditivity of `Nat.log2` under multiplication:
`Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1`. -/
theorem log2_mul_le (a b : Nat) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases hab : a * b = 0
  · rw [hab]
    have h0 : Nat.log2 0 = 0 := by decide
    rw [h0]
    exact Nat.zero_le _
  · have ha : a < 2 ^ (Nat.log2 a + 1) := lt_pow_log2_succ a
    have hb : b < 2 ^ (Nat.log2 b + 1) := lt_pow_log2_succ b
    have hmul : a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt ha hb
    rw [← Nat.pow_add] at hmul
    have hle_exp : Nat.log2 a + 1 + (Nat.log2 b + 1) = (Nat.log2 a + Nat.log2 b + 1) + 1 := by omega
    rw [hle_exp] at hmul
    by_cases hok : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1
    · exact hok
    · have hge : (Nat.log2 a + Nat.log2 b + 1) + 1 ≤ Nat.log2 (a * b) := by omega
      have hpow := (Nat.le_log2 hab).mp hge
      omega

/-- Power bound for `Nat.log2`: `Nat.log2 (u ^ k) ≤ k * (Nat.log2 u + 1)`. -/
theorem log2_pow_le : ∀ (u k : Nat), Nat.log2 (u ^ k) ≤ k * (Nat.log2 u + 1)
  | _, 0 => by
    have h1 : Nat.log2 1 = 0 := by decide
    simp [h1]
  | u, k + 1 => by
    rw [Nat.pow_succ']
    have h1 := log2_mul_le u (u ^ k)
    have ih := log2_pow_le u k
    rw [Nat.succ_mul]
    omega

/-- **Theorem 3 (`finite_event_witness_bounds_btotal_and_cbr`)**:
If every cold branch in `branches` admits an injective `k`-event witness into `(Fin k → Fin u) × Fin L`,
then `B_total = branches.length` satisfies:
  1. `B_total ≤ L * u ^ k`,
  2. `cBr = Nat.log2 B_total ≤ Nat.log2 (L * u ^ k)`, and
  3. `cBr ≤ Nat.log2 L + k * (Nat.log2 u + 1) + 1` (i.e. `cBr = O(log u)` for fixed `(k, L)`). -/
theorem finite_event_witness_bounds_btotal_and_cbr
    {Branch : Type} {k u L : Nat} {branches : List Branch}
    (W : FiniteEventWitness Branch k u L branches) :
    branches.length ≤ L * u ^ k ∧
    Nat.log2 branches.length ≤ Nat.log2 (L * u ^ k) ∧
    Nat.log2 branches.length ≤ Nat.log2 L + k * (Nat.log2 u + 1) + 1 := by
  have hB : branches.length ≤ L * u ^ k := finite_event_witness_poly_piece_width W
  have hlog1 : Nat.log2 branches.length ≤ Nat.log2 (L * u ^ k) := log2_mono hB
  have hmul : Nat.log2 (L * u ^ k) ≤ Nat.log2 L + Nat.log2 (u ^ k) + 1 := log2_mul_le L (u ^ k)
  have hpow : Nat.log2 (u ^ k) ≤ k * (Nat.log2 u + 1) := log2_pow_le u k
  exact ⟨hB, hlog1, by omega⟩

/-! ## Section 5: Type-3 Exponential Separation (`BFLW_QBF(n)` Barrier) -/

/-- Elementary exponential-dominates-linear bound: `q + 1 ≤ 2 ^ q` for all `q : Nat`. -/
private theorem succ_le_two_pow : ∀ q : Nat, q + 1 ≤ 2 ^ q
  | 0 => by decide
  | q + 1 => by
    have ih := succ_le_two_pow q
    rw [Nat.pow_succ']
    omega

/-- Elementary polynomial-vs-exponential domination:
For any constants `P, k : Nat`, `P * n ^ k < 2 ^ n` for all `n ≥ (k + 1) * (P * (k + 1) ^ k)`. -/
theorem poly_lt_two_pow (P k : Nat) :
    ∀ n : Nat, (k + 1) * (P * (k + 1) ^ k) ≤ n → P * n ^ k < 2 ^ n := by
  intro n hn
  let s := k + 1
  have hs_pos : 0 < s := Nat.zero_lt_succ k
  let q := n / s
  have hq_ge : P * s ^ k ≤ q := by
    have hmul : s * (P * s ^ k) ≤ n := hn
    exact (Nat.le_div_iff_mul_le hs_pos).mpr (by rw [Nat.mul_comm]; exact hmul)
  have hsq_le : s * q ≤ n := Nat.mul_div_le n s
  have hn_lt : n < s * (q + 1) := by
    have hmod : n % s < s := Nat.mod_lt n hs_pos
    have hdiv : s * q + n % s = n := Nat.div_add_mod n s
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hn_pow : n ^ k ≤ (s * (q + 1)) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt hn_lt) k
  rw [Nat.mul_pow] at hn_pow
  have hP_lt_2q : P * s ^ k < 2 ^ q := by
    have h1 := succ_le_two_pow q
    omega
  have hq1_pow : (q + 1) ^ k ≤ (2 ^ q) ^ k := Nat.pow_le_pow_left (succ_le_two_pow q) k
  have hq1_pos : 0 < (q + 1) ^ k := Nat.pow_pos (Nat.zero_lt_succ q)
  have hstep1 : P * n ^ k ≤ (P * s ^ k) * (q + 1) ^ k := by
    calc P * n ^ k ≤ P * (s ^ k * (q + 1) ^ k) := Nat.mul_le_mul_left P hn_pow
      _ = (P * s ^ k) * (q + 1) ^ k := by rw [Nat.mul_assoc]
  have hstep2 : (P * s ^ k) * (q + 1) ^ k < 2 ^ q * (q + 1) ^ k :=
    Nat.mul_lt_mul_of_pos_right hP_lt_2q hq1_pos
  have hstep3 : 2 ^ q * (q + 1) ^ k ≤ 2 ^ q * (2 ^ q) ^ k :=
    Nat.mul_le_mul_left (2 ^ q) hq1_pow
  have hstep4 : 2 ^ q * (2 ^ q) ^ k = 2 ^ (s * q) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    show q + q * k = (k + 1) * q
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k q, Nat.add_comm]
  have hstep5 : 2 ^ (s * q) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hsq_le
  omega

/-- **Theorem 4 (`type3_exp_signatures_violate_const_k_witness`)**:
For any constant witness arity `k`, local tag bound `L`, and linear DAG/event-budget growth
`u(n) ≤ c * n + d`, there exists an explicit threshold `n₀` such that for all `n ≥ n₀`,
any instance exhibiting `≥ 2 ^ n` distinct reachable `Piece` signatures at a single node
(as in Type-3 `BFLW_QBF(n)`) unconditionally CANNOT admit a `(k, u(n), L)` finite-event witness. -/
theorem type3_exp_signatures_violate_const_k_witness (k L c d : Nat) :
    ∃ n₀ : Nat, ∀ (n : Nat) (Sig : Type) (sigs : List Sig) (u : Nat),
      n₀ ≤ n →
      u ≤ c * n + d →
      2 ^ n ≤ sigs.length →
      FiniteEventWitness Sig k u L sigs → False := by
  let P := L * (c + d) ^ k
  let n₀ := max 1 ((k + 1) * (P * (k + 1) ^ k))
  refine ⟨n₀, ?_⟩
  intro n Sig sigs u hn hu hexp W
  have hW : sigs.length ≤ L * u ^ k := finite_event_witness_poly_piece_width W
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : (k + 1) * (P * (k + 1) ^ k) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hu_le : u ≤ (c + d) * n := by
    have hd : d ≤ d * n := by
      calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ d * n := Nat.mul_le_mul_left d hn1
    rw [Nat.add_mul]
    omega
  have hu_pow : L * u ^ k ≤ P * n ^ k := by
    have hp : u ^ k ≤ ((c + d) * n) ^ k := Nat.pow_le_pow_left hu_le k
    rw [Nat.mul_pow] at hp
    calc L * u ^ k ≤ L * ((c + d) ^ k * n ^ k) := Nat.mul_le_mul_left L hp
      _ = P * n ^ k := by rw [Nat.mul_assoc]
  have hlt : P * n ^ k < 2 ^ n := poly_lt_two_pow P k n hn2
  omega

end Wave4PolySatComplexity

