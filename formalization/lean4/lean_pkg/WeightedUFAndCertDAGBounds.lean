/-!
# Sprint 25 — Track 25D (Upper Bound U4): Non-Abelian Weighted Union-Find &
# Persistent Certificate-DAG Amortized Near-Linear Theory (`WeightedUFAndCertDAGBounds.lean`)

100% standalone (`Init`-only, zero Mathlib), zero-`sorry`, zero-custom-axiom,
zero-`native_decide`, zero-warning Lean 4.24.0 formalization covering:

1. **Part 1 — Non-Abelian Group-Weighted Disjoint-Set Forest (Correctness + Rank & $O(m \cdot \alpha(n))$ Potential)**:
   - General non-abelian group typeclass `NonAbelianGroup G`, instantiated concretely by
     bijections on `CanonPoint` containing Thompson's group $F$ (`thompsonGen m`, with
     machine-checked non-commutativity `x_0 * x_1 ≠ x_1 * x_0`).
   - Group-weighted forest `WForest G n` with path-composition invariant
     `weightToRoot x = w(x) * weightToRoot (parent x)` and relative group ratio
     `relRatio F y x = weightToRoot F y * (weightToRoot F x)⁻¹` (corresponding to $G_y^{-1} G_x$).
   - Machine-checked exact preservation of relative group ratios $G_y^{-1} G_x$, roots,
     and component sizes under:
     (a) `findCompress` (full path compression),
     (b) `findHalve` (path halving, matching `ls10_bk_rs_v36`),
     (c) `unionByRank` (union-by-rank with arbitrary non-abelian constraint $\delta$).
   - Exact **Logarithmic Rank Bound**: `2 ^ (rank x) ≤ componentSize (root x) ≤ n` and
     `rank x ≤ Nat.log2 n` (preserved by all three operations).
   - Full **Ackermann-Inverse Amortized Potential Bound $O(m \cdot \alpha(n))$**
     (CLRS / Tarjan–van Leeuwen level-iter potential $\Phi(F) = \sum_{x} \phi(x)$):
     exact per-operation amortized inequalities and full trace telescoping
     `totalSteps ≤ m * (3 * alpha n + 5)`.

2. **Part 2 — The Sharing Obstruction & Single-Owner (`rc == 1`) / `OnceLock` Rescue**:
   - Constructive valid union-by-rank `binomialForest k` on $n = 2^k$ nodes with a leaf at
     exact depth $k = \log_2 n$.
   - Machine-checked **Rollback / Persistent Sharing Obstruction (`rc > 1`)**: $m$ queries
     against a persistently shared snapshot incur exact cost $m \cdot (k + 1) = m \cdot (\log_2 n + 1)$,
     strictly defeating amortized $O(m \cdot \alpha(n))$ for every constant factor.
   - **Single-Owner (`rc == 1`) Rescue**: in-place compression reduces the exact same $m$-query
     workload on `binomialForest k` to $k + 2m - 1$ steps, and arbitrary $m$-op workloads to
     $m \cdot (3 \cdot \alpha(n) + 5)$.
   - **Monotonic Write-Once (`OnceLock`) & Semantically-Pure Interior Compression Rescue**:
     proves that write-once global memoization and semantically-pure interior path compression
     restore amortized bounds across arbitrarily many shared readers (`rc > 1`).

3. **Part 3 — Incremental Certificate-DAG Amortized Potential Theorem (Conjecture B Bridge)**:
   - Coupled `(HistoryDAG, CertDAG, QueryTrace)` machine combining write-once subproblem
     memoization (`OnceLock`), append-only linear-checked `CertDAG` steps (`checkCost ≤ 8 * len`),
     and internal weighted Union-Find potential.
   - Exact telescoping RAM-potential inequality:
       `∑_{i=1}^k Cost_i ≤ C_1 * |D| + C_2 * |R(D, Q)| * Nat.log2 (|D| + 1) + C_3 * |Q|`
     plus the UF-dominated $O(|D| + |R(D, Q)| \cdot (\alpha(|D|) + 1) + |Q|)$ variant and
     direct plug-in corollaries for Conjecture B (`|R(D, Q)| = O(|D| log^c |D|)`) and
     linear `|R(D, Q)| = O(|D|)` ($O(|D| \cdot \alpha(|D|) + |Q|)$).
-/

namespace S8S10.WeightedUFAndCertDAGBounds

/-! ============================================================================
    PART 0 — General Non-Abelian Group Algebra & Thompson's Group F Instance
    ============================================================================ -/

/-- Standalone (`Init`-only) typeclass for an arbitrary (not necessarily abelian) group. -/
class NonAbelianGroup (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one

namespace NonAbelianGroup

variable {G : Type} [NonAbelianGroup G]

theorem mul_left_cancel {a b c : G} (h : mul a b = mul a c) : b = c := by
  have h1 := congrArg (mul (inv a)) h
  rw [← mul_assoc, ← mul_assoc, inv_mul, one_mul, one_mul] at h1
  exact h1

theorem mul_right_cancel {a b c : G} (h : mul b a = mul c a) : b = c := by
  have h1 : mul (mul b a) (inv a) = mul (mul c a) (inv a) :=
    congrArg (fun x => mul x (inv a)) h
  rw [mul_assoc, mul_assoc, mul_inv, mul_one, mul_one] at h1
  exact h1

theorem inv_unique {a b : G} (h : mul a b = one) : inv a = b := by
  apply mul_left_cancel (a := a)
  rw [mul_inv, h]

theorem inv_one : inv (one : G) = one :=
  inv_unique (one_mul one)

theorem inv_inv (a : G) : inv (inv a) = a :=
  inv_unique (inv_mul a)

theorem inv_mul_rev (a b : G) : inv (mul a b) = mul (inv b) (inv a) := by
  apply inv_unique
  rw [mul_assoc, ← mul_assoc b (inv b) (inv a), mul_inv, one_mul, mul_inv]

theorem mul_inv_cancel_right (a b : G) : mul (mul a b) (inv b) = a := by
  rw [mul_assoc, mul_inv, mul_one]

theorem mul_inv_cancel_left (a b : G) : mul a (mul (inv a) b) = b := by
  rw [← mul_assoc, mul_inv, one_mul]

theorem inv_mul_cancel_left (a b : G) : mul (inv a) (mul a b) = b := by
  rw [← mul_assoc, inv_mul, one_mul]

theorem inv_mul_cancel_right (a b : G) : mul (mul a (inv b)) b = a := by
  rw [mul_assoc, inv_mul, mul_one]

/-- Key non-abelian cancellation identity for relative ratios under right-shift by `c`:
    `(a * c) * (b * c)⁻¹ = a * b⁻¹`. -/
theorem rel_ratio_right_shift (a b c : G) :
    mul (mul a c) (inv (mul b c)) = mul a (inv b) := by
  rw [inv_mul_rev, ← mul_assoc (mul a c) (inv c) (inv b), mul_inv_cancel_right]

end NonAbelianGroup

/-! ### Concrete Non-Abelian Instantiation: Bijections & Thompson's Group $F$ -/

/-- Total bijections on a type `α` (diagrammatic composition: `mul f g` applies `f` then `g`,
    matching `TransportCertKernel.act (.mul a b) p = act b (act a p)`). -/
structure Bijection (α : Type) where
  fwd : α → α
  bwd : α → α
  left_inv : ∀ x, bwd (fwd x) = x
  right_inv : ∀ x, fwd (bwd x) = x

theorem Bijection.ext {α : Type} {f g : Bijection α} (h : ∀ x, f.fwd x = g.fwd x) : f = g := by
  cases f with
  | mk ff fb fl fr =>
    cases g with
    | mk gf gb gl gr =>
      have hfwd : ff = gf := funext h
      subst hfwd
      have hbwd : fb = gb := by
        funext y
        have h1 : ff (fb y) = ff (gb y) := by rw [fr y, gr y]
        have h2 := congrArg fb h1
        rw [fl, fl] at h2
        exact h2
      subst hbwd
      rfl

instance (α : Type) : NonAbelianGroup (Bijection α) where
  one := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  mul f g :=
    ⟨fun x => g.fwd (f.fwd x),
     fun y => f.bwd (g.bwd y),
     fun x => by simp [g.left_inv, f.left_inv],
     fun y => by simp [f.right_inv, g.right_inv]⟩
  inv f := ⟨f.bwd, f.fwd, f.right_inv, f.left_inv⟩
  mul_assoc _ _ _ := Bijection.ext (fun _ => rfl)
  one_mul _ := Bijection.ext (fun _ => rfl)
  mul_one _ := Bijection.ext (fun _ => rfl)
  inv_mul f := Bijection.ext (fun x => f.right_inv x)
  mul_inv f := Bijection.ext (fun x => f.left_inv x)

/-- Canonical complemented dyadic points (from `TransportCertKernel.lean`) so Thompson's
    group $F$ acts directly as a concrete non-abelian instance of `NonAbelianGroup`. -/
def stripOnes : List Bool → List Bool
  | [] => []
  | false :: rest => false :: stripOnes rest
  | true :: rest =>
    match stripOnes rest with
    | [] => []
    | s => true :: s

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
    intro hc; rw [hc] at hrest; cases hrest

theorem canon_cons_false {rest : List Bool} (h : stripOnes rest = rest) :
    stripOnes (false :: rest) = false :: rest := by
  simp [stripOnes, h]

theorem canon_cons_true_of_ne_nil {rest : List Bool}
    (h : stripOnes rest = rest) (hne : rest ≠ []) :
    stripOnes (true :: rest) = true :: rest := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [stripOnes, h]

structure CanonPoint where
  slot : Nat
  stk : List Bool
  canon : stripOnes stk = stk

theorem CanonPoint.ext {x y : CanonPoint} (hs : x.slot = y.slot) (hk : x.stk = y.stk) : x = y := by
  cases x; cases y; simp only at hs hk; subst hs; subst hk; rfl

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

theorem evalStepBwd_evalStepFwd (m : Nat) (p : CanonPoint) :
    evalStepBwd m (evalStepFwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · simp [evalStepFwd, evalStepBwd, hlt]
  · by_cases heq : s = m
    · subst s
      cases stk with
      | nil =>
        have hf : evalStepFwd m ⟨m, [], hcan⟩ = ⟨m + 1, [], rfl⟩ := by simp [evalStepFwd]
        rw [hf]
        have h1 : ¬ m + 1 < m := by omega
        simp [evalStepBwd, h1]
      | cons b rest =>
        cases b
        · have hf : evalStepFwd m ⟨m, false :: rest, hcan⟩ =
              ⟨m, rest, canon_of_cons_false hcan⟩ := by simp [evalStepFwd]
          rw [hf]
          simp [evalStepBwd]
        · have hne := (canon_of_cons_true hcan).1
          cases rest with
          | nil => exact absurd rfl hne
          | cons c cs =>
            have hf : evalStepFwd m ⟨m, true :: c :: cs, hcan⟩ =
                ⟨m + 1, c :: cs, (canon_of_cons_true hcan).2⟩ := by simp [evalStepFwd]
            rw [hf]
            have h1 : ¬ m + 1 < m := by omega
            simp [evalStepBwd, h1]
    · have hgt : m < s := by omega
      have hf : evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s + 1, stk, hcan⟩ := by
        simp [evalStepFwd, hlt, heq]
      rw [hf]
      have h1 : ¬ s + 1 < m := by omega
      have h2 : s + 1 ≠ m := by omega
      have h3 : s + 1 ≠ m + 1 := by omega
      simp only [evalStepBwd, h1, h2, h3, ↓reduceIte]
      exact CanonPoint.ext (by simp) rfl

theorem evalStepFwd_evalStepBwd (m : Nat) (p : CanonPoint) :
    evalStepFwd m (evalStepBwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · simp [evalStepBwd, evalStepFwd, hlt]
  · by_cases heq : s = m
    · subst s
      have hb : evalStepBwd m ⟨m, stk, hcan⟩ =
          ⟨m, false :: stk, canon_cons_false hcan⟩ := by simp [evalStepBwd]
      rw [hb]
      simp [evalStepFwd]
    · by_cases heq1 : s = m + 1
      · subst s
        have h1 : ¬ m + 1 < m := by omega
        cases stk with
        | nil =>
          have hb : evalStepBwd m ⟨m + 1, [], hcan⟩ = ⟨m, [], rfl⟩ := by
            simp [evalStepBwd, h1]
          rw [hb]
          simp [evalStepFwd]
        | cons b rest =>
          have hb : evalStepBwd m ⟨m + 1, b :: rest, hcan⟩ =
              ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil hcan (by intro hc; cases hc)⟩ := by
            simp [evalStepBwd, h1]
          rw [hb]
          simp [evalStepFwd]
      · have hgt : m + 1 < s := by omega
        have hb : evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
          simp [evalStepBwd, hlt, heq, heq1]
        rw [hb]
        have h1 : ¬ s - 1 < m := by omega
        have h2 : s - 1 ≠ m := by omega
        simp only [evalStepFwd, h1, h2, ↓reduceIte]
        exact CanonPoint.ext (by dsimp only; omega) rfl

/-- Thompson's group $F$ generator `x_m` as an element of the concrete `NonAbelianGroup`
    `Bijection CanonPoint`. -/
def thompsonGen (m : Nat) : Bijection CanonPoint :=
  ⟨evalStepFwd m, evalStepBwd m, evalStepBwd_evalStepFwd m, evalStepFwd_evalStepBwd m⟩

/-- Machine-checked witness that Thompson's group $F$ is genuinely **non-abelian**:
    `x_0 * x_1 ≠ x_1 * x_0` (evaluated at `⟨0, [], rfl⟩`). -/
theorem thompsonF_nonabelian :
    NonAbelianGroup.mul (thompsonGen 0) (thompsonGen 1) ≠
    NonAbelianGroup.mul (thompsonGen 1) (thompsonGen 0) := by
  intro h
  have hp := congrArg (fun f => f.fwd ⟨0, [], rfl⟩) h
  have hslot := congrArg CanonPoint.slot hp
  simp [NonAbelianGroup.mul, thompsonGen, evalStepFwd] at hslot

/-! ============================================================================
    PART 1A — Non-Abelian Group-Weighted Disjoint-Set Forest:
              Correctness of `findCompress`, `findHalve`, `unionByRank`
              & Exact Logarithmic Rank Bound (`rank x ≤ Nat.log2 n`)
    ============================================================================ -/

/-- Auxiliary `Init`-only arithmetic & list lemmas. -/
theorem nat_lt_two_pow (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    omega

theorem nat_pow_two_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem nat_le_log2_of_pow_le {r n : Nat} (h : 2 ^ r ≤ n) : r ≤ Nat.log2 n := by
  by_cases hn : n = 0
  · subst hn
    have hpos : 1 ≤ 2 ^ r := Nat.pow_pos (by decide : 0 < 2)
    omega
  · exact (Nat.le_log2 hn).mpr h

theorem filter_length_congr {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) :
    (xs.filter p).length = (xs.filter q).length := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    have hx := h x (List.mem_cons_self ..)
    have htl := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons, hx]
    cases q x <;> simp [htl]

theorem filter_length_pos_of_mem {α : Type} {xs : List α} {p : α → Bool} {a : α}
    (hmem : a ∈ xs) (hp : p a = true) :
    1 ≤ (xs.filter p).length := by
  induction xs with
  | nil => cases hmem
  | cons x tl ih =>
    simp only [List.filter_cons]
    cases hmem with
    | head => simp [hp]
    | tail _ htl =>
      have h1 := ih htl
      cases p x <;> simp <;> omega

theorem filter_length_disjoint_or {α : Type} (xs : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ xs, ¬ (p x = true ∧ q x = true)) :
    (xs.filter (fun x => p x || q x)).length =
      (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    have hx := hdisj x (List.mem_cons_self ..)
    have htl := ih (fun y hy => hdisj y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x
    · simp [htl]
    · simp [htl]; omega
    · simp [htl]; omega
    · exact absurd ⟨hp, hq⟩ hx

theorem finRange_mem {n : Nat} (x : Fin n) : x ∈ List.finRange n := by
  have hlen : x.val < (List.finRange n).length := by rw [List.length_finRange]; exact x.isLt
  have hget : (List.finRange n)[x.val]'hlen = x := by simp
  rw [← hget]
  exact List.getElem_mem hlen

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp [List.finRange]
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨a, _, heq⟩
      have hv := congrArg Fin.val heq
      simp at hv
    · exact ih.map Fin.succ (fun a b h => by intro heq; exact h (Fin.succ_inj.mp heq))

theorem sum_map_update_fin {n : Nat} (f g : Fin n → Nat) (x : Fin n)
    (hother : ∀ z : Fin n, z ≠ x → g z = f z) :
    ((List.finRange n).map g).sum + f x = ((List.finRange n).map f).sum + g x := by
  have hgen : ∀ (xs : List (Fin n)), xs.Nodup →
      (x ∈ xs → (xs.map g).sum + f x = (xs.map f).sum + g x) ∧
      (x ∉ xs → (xs.map g).sum = (xs.map f).sum) := by
    intro xs hnd
    induction xs with
    | nil =>
      constructor
      · intro hmem; cases hmem
      · intro _; rfl
    | cons y tl ih =>
      have ⟨hy_not_tl, hnd_tl⟩ := List.nodup_cons.mp hnd
      have ⟨ih_in, ih_out⟩ := ih hnd_tl
      constructor
      · intro hmem
        simp only [List.map_cons, List.sum_cons]
        by_cases hyx : y = x
        · subst hyx
          have hout := ih_out hy_not_tl
          omega
        · have hxtl : x ∈ tl := by
            cases hmem with
            | head => exact absurd rfl hyx
            | tail _ h => exact h
          have hgy : g y = f y := hother y hyx
          have hin := ih_in hxtl
          omega
      · intro hnot
        have hyx : y ≠ x := fun h => hnot (h ▸ List.mem_cons_self ..)
        have hxtl : x ∉ tl := fun h => hnot (List.mem_cons_of_mem y h)
        simp only [List.map_cons, List.sum_cons, hother y hyx, ih_out hxtl]
  exact (hgen (List.finRange n) (finRange_nodup n)).1 (finRange_mem x)

theorem sum_map_le_of_pointwise {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self ..)
    have htl := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/-- Non-abelian group-weighted disjoint-set forest on `n` vertices (`Fin n`). -/
structure WForest (G : Type) (n : Nat) where
  parent : Fin n → Fin n
  weight : Fin n → G
  rank   : Fin n → Nat

/-- Rank-strictness and root-identity core invariant (guarantees acyclicity and fuel termination). -/
structure ValidRank {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) : Prop where
  root_weight : ∀ x : Fin n, F.parent x = x → F.weight x = NonAbelianGroup.one
  rank_lt_parent : ∀ x : Fin n, F.parent x ≠ x → F.rank x < F.rank (F.parent x)
  rank_lt_n : ∀ x : Fin n, F.rank x < n

/-- Fuel-bounded traversal computing `(root, weightToRoot)` with path-composition order
    `weightToRoot x = w(x) * weightToRoot (parent x)`. -/
def findAux {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) :
    Nat → Fin n → Fin n × G
  | 0, x => (x, NonAbelianGroup.one)
  | fuel + 1, x =>
    if F.parent x = x then
      (x, NonAbelianGroup.one)
    else
      let res := findAux F fuel (F.parent x)
      (res.1, NonAbelianGroup.mul (F.weight x) res.2)

/-- Exact fuel-independence of `findAux` once `fuel ≥ n - F.rank x`. -/
theorem findAux_fuel_indep {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) :
    ∀ (fuel1 fuel2 : Nat) (x : Fin n),
      n - F.rank x ≤ fuel1 → n - F.rank x ≤ fuel2 →
      findAux F fuel1 x = findAux F fuel2 x := by
  intro fuel1
  induction fuel1 with
  | zero =>
    intro fuel2 x h1 _
    have hlt := hV.rank_lt_n x
    omega
  | succ f1 ih =>
    intro fuel2 x h1 h2
    cases fuel2 with
    | zero =>
      have hlt := hV.rank_lt_n x
      omega
    | succ f2 =>
      simp only [findAux]
      by_cases hroot : F.parent x = x
      · simp [hroot]
      · simp only [hroot, ↓reduceIte]
        have hrp := hV.rank_lt_parent x hroot
        have hltp := hV.rank_lt_n (F.parent x)
        have hf1 : n - F.rank (F.parent x) ≤ f1 := by omega
        have hf2 : n - F.rank (F.parent x) ≤ f2 := by omega
        rw [ih f2 (F.parent x) hf1 hf2]

/-- Canonical root of vertex `x` in `F`. -/
def rootOf {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) (x : Fin n) : Fin n :=
  (findAux F n x).1

/-- Canonical path-composed weight from `x` to `rootOf F x`:
    `weightToRoot x = w(x) * weightToRoot (parent x)`. -/
def weightToRoot {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) (x : Fin n) : G :=
  (findAux F n x).2

/-- Relative non-abelian group ratio between `y` and `x`:
    under ground potential `w(z) = G_z⁻¹ * G_{p(z)}`, `relRatio F y x = G_y⁻¹ * G_x`. -/
def relRatio {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) (y x : Fin n) : G :=
  NonAbelianGroup.mul (weightToRoot F y) (NonAbelianGroup.inv (weightToRoot F x))

theorem findAux_eq_root_weight {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) {fuel : Nat} {x : Fin n} (hfuel : n - F.rank x ≤ fuel) :
    findAux F fuel x = (rootOf F x, weightToRoot F x) := by
  have h := findAux_fuel_indep hV fuel n x hfuel (Nat.sub_le n (F.rank x))
  rw [h]
  rfl

theorem rootOf_root {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) {x : Fin n} (hr : F.parent x = x) :
    rootOf F x = x := by
  have hlt := hV.rank_lt_n x
  have hstep : findAux F ((n - 1) + 1) x = (x, NonAbelianGroup.one) := by
    simp [findAux, hr]
  have hind := findAux_fuel_indep hV n ((n - 1) + 1) x (Nat.sub_le _ _) (by omega)
  unfold rootOf
  rw [hind, hstep]

theorem weightToRoot_root {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) {x : Fin n} (hr : F.parent x = x) :
    weightToRoot F x = NonAbelianGroup.one := by
  have hlt := hV.rank_lt_n x
  have hstep : findAux F ((n - 1) + 1) x = (x, NonAbelianGroup.one) := by
    simp [findAux, hr]
  have hind := findAux_fuel_indep hV n ((n - 1) + 1) x (Nat.sub_le _ _) (by omega)
  unfold weightToRoot
  rw [hind, hstep]

theorem rootOf_nonroot {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) {x : Fin n} (hnr : F.parent x ≠ x) :
    rootOf F x = rootOf F (F.parent x) := by
  have hlt := hV.rank_lt_n x
  have hrp := hV.rank_lt_parent x hnr
  have hind1 := findAux_fuel_indep hV n ((n - 1) + 1) x (Nat.sub_le _ _) (by omega)
  have hind2 := findAux_fuel_indep hV (n - 1) n (F.parent x) (by omega) (Nat.sub_le _ _)
  unfold rootOf
  rw [hind1]
  simp only [findAux, hnr, ↓reduceIte, hind2]

theorem weightToRoot_nonroot {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) {x : Fin n} (hnr : F.parent x ≠ x) :
    weightToRoot F x = NonAbelianGroup.mul (F.weight x) (weightToRoot F (F.parent x)) := by
  have hlt := hV.rank_lt_n x
  have hrp := hV.rank_lt_parent x hnr
  have hind1 := findAux_fuel_indep hV n ((n - 1) + 1) x (Nat.sub_le _ _) (by omega)
  have hind2 := findAux_fuel_indep hV (n - 1) n (F.parent x) (by omega) (Nat.sub_le _ _)
  unfold weightToRoot
  rw [hind1]
  simp only [findAux, hnr, ↓reduceIte, hind2]

/-- Unified path-composition equation holding for ALL nodes `x` (both roots and non-roots):
    `weightToRoot F x = w(x) * weightToRoot F (parent x)`. -/
theorem weightToRoot_eq_mul_parent {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) (x : Fin n) :
    weightToRoot F x = NonAbelianGroup.mul (F.weight x) (weightToRoot F (F.parent x)) := by
  by_cases hr : F.parent x = x
  · rw [hr, hV.root_weight x hr, weightToRoot_root hV hr, NonAbelianGroup.one_mul]
  · exact weightToRoot_nonroot hV hr

/-- Strong induction principle along parent pointers using `n - F.rank x`. -/
theorem forest_ind {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) (P : Fin n → Prop)
    (hstep : ∀ x : Fin n, (F.parent x ≠ x → P (F.parent x)) → P x) :
    ∀ x : Fin n, P x := by
  have haux : ∀ (k : Nat) (x : Fin n), n - F.rank x ≤ k → P x := by
    intro k
    induction k with
    | zero =>
      intro x hk
      have hlt := hV.rank_lt_n x
      omega
    | succ k ih =>
      intro x hk
      apply hstep x
      intro hnr
      have hrp := hV.rank_lt_parent x hnr
      exact ih (F.parent x) (by omega)
  intro x
  exact haux n x (Nat.sub_le _ _)

theorem rootOf_is_root {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) (x : Fin n) :
    F.parent (rootOf F x) = rootOf F x := by
  induction x using (forest_ind hV) with
  | hstep x ih =>
    by_cases hr : F.parent x = x
    · rw [rootOf_root hV hr]; exact hr
    · rw [rootOf_nonroot hV hr]; exact ih hr

theorem rank_le_rank_root {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) (x : Fin n) :
    F.rank x ≤ F.rank (rootOf F x) := by
  induction x using (forest_ind hV) with
  | hstep x ih =>
    by_cases hr : F.parent x = x
    · rw [rootOf_root hV hr]; exact Nat.le_refl _
    · rw [rootOf_nonroot hV hr]
      have h1 := hV.rank_lt_parent x hr
      have h2 := ih hr
      omega

theorem rank_lt_rank_root_of_nonroot {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) {x : Fin n} (hnr : F.parent x ≠ x) :
    F.rank x < F.rank (rootOf F x) := by
  rw [rootOf_nonroot hV hnr]
  have h1 := hV.rank_lt_parent x hnr
  have h2 := rank_le_rank_root hV (F.parent x)
  omega

/-- **Theorem 1.1 (Ground-Potential Interpretation — Exact Non-Abelian Ratio $G_y^{-1} G_x$):**
    Whenever every edge weight satisfies `w(x) = G_x⁻¹ * G_{parent x}` for a ground assignment
    `G_ : Fin n → G`, `weightToRoot F x = G_x⁻¹ * G_{root x}`, and for any `x, y` in the same
    component (`rootOf F x = rootOf F y`), `relRatio F y x = G_y⁻¹ * G_x`! -/
theorem weightToRoot_ground_potential {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) (val : Fin n → G)
    (hedge : ∀ x : Fin n, F.weight x = NonAbelianGroup.mul (NonAbelianGroup.inv (val x)) (val (F.parent x)))
    (x : Fin n) :
    weightToRoot F x = NonAbelianGroup.mul (NonAbelianGroup.inv (val x)) (val (rootOf F x)) := by
  induction x using (forest_ind hV) with
  | hstep x ih =>
    by_cases hr : F.parent x = x
    · rw [weightToRoot_root hV hr, rootOf_root hV hr, NonAbelianGroup.inv_mul]
    · rw [weightToRoot_nonroot hV hr, rootOf_nonroot hV hr, hedge x, ih hr]
      rw [NonAbelianGroup.mul_assoc, ← NonAbelianGroup.mul_assoc (val (F.parent x)),
          NonAbelianGroup.mul_inv, NonAbelianGroup.one_mul]

theorem relRatio_ground_potential {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) (val : Fin n → G)
    (hedge : ∀ x : Fin n, F.weight x = NonAbelianGroup.mul (NonAbelianGroup.inv (val x)) (val (F.parent x)))
    {x y : Fin n} (hsame : rootOf F x = rootOf F y) :
    relRatio F y x = NonAbelianGroup.mul (NonAbelianGroup.inv (val y)) (val x) := by
  unfold relRatio
  rw [weightToRoot_ground_potential hV val hedge y,
      weightToRoot_ground_potential hV val hedge x,
      hsame, NonAbelianGroup.rel_ratio_right_shift, NonAbelianGroup.inv_inv]

/-- Component size of root `r`: number of vertices `z : Fin n` with `rootOf F z = r`. -/
def componentSize {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) (r : Fin n) : Nat :=
  ((List.finRange n).filter (fun z => decide (rootOf F z = r))).length

theorem componentSize_le_n {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) (r : Fin n) :
    componentSize F r ≤ n := by
  unfold componentSize
  have h1 := List.length_filter_le (fun z => decide (rootOf F z = r)) (List.finRange n)
  rw [List.length_finRange] at h1
  exact h1

/-- Full invariant for a union-by-rank non-abelian group-weighted forest:
    combines `ValidRank` with the exact binomial size invariant `2 ^ rank r ≤ componentSize r`. -/
structure ValidWForest {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) : Prop where
  toValidRank : ValidRank F
  root_size_ge_pow : ∀ r : Fin n, F.parent r = r → 2 ^ (F.rank r) ≤ componentSize F r

/-- **Theorem 1.2 (Exact Logarithmic Rank Bound):**
    In every `ValidWForest F` on `n` vertices, every vertex `x` satisfies:
    `2 ^ (F.rank x) ≤ n` and `F.rank x ≤ Nat.log2 n`. -/
theorem validWForest_pow_rank_le_n {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidWForest F) (x : Fin n) :
    2 ^ (F.rank x) ≤ n := by
  have h1 : 2 ^ (F.rank x) ≤ 2 ^ (F.rank (rootOf F x)) :=
    nat_pow_two_mono (rank_le_rank_root hV.toValidRank x)
  have h2 : 2 ^ (F.rank (rootOf F x)) ≤ componentSize F (rootOf F x) :=
    hV.root_size_ge_pow (rootOf F x) (rootOf_is_root hV.toValidRank x)
  have h3 : componentSize F (rootOf F x) ≤ n := componentSize_le_n F (rootOf F x)
  omega

theorem validWForest_rank_le_log2 {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidWForest F) (x : Fin n) :
    F.rank x ≤ Nat.log2 n :=
  nat_le_log2_of_pow_le (validWForest_pow_rank_le_n hV x)

/-- Singleton initial forest on `n` vertices (every node is a root of rank 0, weight `1`). -/
def initForest (G : Type) [NonAbelianGroup G] (n : Nat) : WForest G n :=
  { parent := fun x => x
    weight := fun _ => NonAbelianGroup.one
    rank   := fun _ => 0 }

theorem initForest_valid (G : Type) [NonAbelianGroup G] (n : Nat) :
    ValidWForest (initForest G n) := by
  have hVR : ValidRank (initForest G n) := {
    root_weight := fun _ _ => rfl
    rank_lt_parent := fun _ h => absurd rfl h
    rank_lt_n := fun x => Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt
  }
  refine ⟨hVR, ?_⟩
  intro r _
  show 2 ^ 0 ≤ componentSize (initForest G n) r
  have hroot : rootOf (initForest G n) r = r := rootOf_root hVR rfl
  unfold componentSize
  exact filter_length_pos_of_mem (finRange_mem r) (by simp [hroot])

/-! ### 1.2 Full Path Compression (`findCompress`) — Exact Non-Abelian Correctness -/

/-- Recursive `find` with full path compression and exact step count (nodes visited on path). -/
def findCompressAux {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) :
    Nat → Fin n → WForest G n × Fin n × G × Nat
  | 0, x => (F, x, NonAbelianGroup.one, 1)
  | fuel + 1, x =>
    if F.parent x = x then
      (F, x, NonAbelianGroup.one, 1)
    else
      let res := findCompressAux F fuel (F.parent x)
      let F1 := res.1
      let r := res.2.1
      let wp := res.2.2.1
      let steps := res.2.2.2
      let wx := NonAbelianGroup.mul (F.weight x) wp
      let F2 : WForest G n := {
        parent := fun z => if z = x then r else F1.parent z
        weight := fun z => if z = x then wx else F1.weight z
        rank   := F1.rank
      }
      (F2, r, wx, steps + 1)

def findCompress {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) (x : Fin n) :
    WForest G n × Fin n × G × Nat :=
  findCompressAux F n x

/-- Helper: re-parenting a single non-root node `x` to a higher-rank target `target` with weight `wNew`
    satisfying `rootOf F target = rootOf F x` and `wNew * weightToRoot F target = weightToRoot F x`
    preserves `ValidRank`, ALL `rootOf`, and ALL `weightToRoot`! -/
theorem reparent_preserves_semantics {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidRank F)
    (x target : Fin n) (wNew : G)
    (hnr : F.parent x ≠ x)
    (hrk : F.rank x < F.rank target)
    (hroot : rootOf F target = rootOf F x)
    (hw : NonAbelianGroup.mul wNew (weightToRoot F target) = weightToRoot F x) :
    let F' : WForest G n := {
      parent := fun z => if z = x then target else F.parent z
      weight := fun z => if z = x then wNew else F.weight z
      rank   := F.rank
    }
    ValidRank F' ∧
    (∀ z, F'.parent z = z ↔ F.parent z = z) ∧
    (∀ z, rootOf F' z = rootOf F z) ∧
    (∀ z, weightToRoot F' z = weightToRoot F z) := by
  intro F'
  have htx : target ≠ x := fun h => by subst h; omega
  have hVR' : ValidRank F' := {
    root_weight := by
      intro z hz
      by_cases hzx : z = x
      · subst hzx
        simp only [F', ↓reduceIte] at hz
        exact absurd hz htx
      · simp only [F', hzx, ↓reduceIte] at hz ⊢
        exact hV.root_weight z hz
    rank_lt_parent := by
      intro z hznr
      by_cases hzx : z = x
      · subst hzx
        simp only [F', ↓reduceIte]
        exact hrk
      · simp only [F', hzx, ↓reduceIte] at hznr ⊢
        exact hV.rank_lt_parent z hznr
    rank_lt_n := hV.rank_lt_n
  }
  have hroots : ∀ z, F'.parent z = z ↔ F.parent z = z := by
    intro z
    by_cases hzx : z = x
    · subst hzx
      simp only [F', ↓reduceIte]
      constructor
      · intro h; exact absurd h htx
      · intro h; exact absurd h hnr
    · simp only [F', hzx, ↓reduceIte]
  have hsem : ∀ z, rootOf F' z = rootOf F z ∧ weightToRoot F' z = weightToRoot F z := by
    intro z
    induction z using (forest_ind hVR') with
    | hstep z ih =>
      by_cases hzx : z = x
      · subst z
        have hnr' : F'.parent x ≠ x := fun h => htx (by simpa [F'] using h)
        have hp' : F'.parent x = target := by simp [F']
        have hw' : F'.weight x = wNew := by simp [F']
        have hih := ih hnr'
        rw [hp'] at hih
        constructor
        · rw [rootOf_nonroot hVR' hnr', hp', hih.1, hroot]
        · rw [weightToRoot_nonroot hVR' hnr', hp', hw', hih.2, hw]
      · by_cases hrz : F.parent z = z
        · have hrz' : F'.parent z = z := (hroots z).mpr hrz
          exact ⟨by rw [rootOf_root hVR' hrz', rootOf_root hV hrz],
                 by rw [weightToRoot_root hVR' hrz', weightToRoot_root hV hrz]⟩
        · have hrz' : F'.parent z ≠ z := fun h => hrz ((hroots z).mp h)
          have hp' : F'.parent z = F.parent z := by simp [F', hzx]
          have hw' : F'.weight z = F.weight z := by simp [F', hzx]
          have hih := ih hrz'
          rw [hp'] at hih
          exact ⟨by rw [rootOf_nonroot hVR' hrz', hp', hih.1, rootOf_nonroot hV hrz],
                 by rw [weightToRoot_nonroot hVR' hrz', hp', hw', hih.2, weightToRoot_nonroot hV hrz]⟩
  exact ⟨hVR', hroots, fun z => (hsem z).1, fun z => (hsem z).2⟩

/-- Core correctness induction for `findCompressAux`. -/
theorem findCompressAux_spec {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidRank F) :
    ∀ (fuel : Nat) (x : Fin n), n - F.rank x ≤ fuel →
      let res := findCompressAux F fuel x
      let F' := res.1
      let r := res.2.1
      let w := res.2.2.1
      ValidRank F' ∧
      F'.rank = F.rank ∧
      r = rootOf F x ∧
      w = weightToRoot F x ∧
      (∀ z, F'.parent z = z ↔ F.parent z = z) ∧
      (∀ z, F.rank z < F.rank x → F'.parent z = F.parent z ∧ F'.weight z = F.weight z) ∧
      (∀ z, rootOf F' z = rootOf F z) ∧
      (∀ z, weightToRoot F' z = weightToRoot F z) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hfuel
    have hlt := hV.rank_lt_n x
    omega
  | succ f ih =>
    intro x hfuel
    simp only [findCompressAux]
    by_cases hr : F.parent x = x
    · rw [if_pos hr]
      exact ⟨hV, rfl, (rootOf_root hV hr).symm, (weightToRoot_root hV hr).symm,
             fun _ => Iff.rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩
    · rw [if_neg hr]
      have hrp := hV.rank_lt_parent x hr
      have hfp : n - F.rank (F.parent x) ≤ f := by omega
      have hih := ih (F.parent x) hfp
      rcases hih with ⟨hV1, hrk1, hr_eq, hw_eq, hroots1, hlow1, hroot1, hwt1⟩
      have hx_low := hlow1 x hrp
      have hnr1 : (findCompressAux F f (F.parent x)).1.parent x ≠ x := by
        rw [hx_low.1]; exact hr
      have hrk_r : (findCompressAux F f (F.parent x)).1.rank x <
          (findCompressAux F f (F.parent x)).1.rank (findCompressAux F f (F.parent x)).2.1 := by
        rw [hrk1, hr_eq, ← rootOf_nonroot hV hr]
        exact rank_lt_rank_root_of_nonroot hV hr
      have hr_root1 : (findCompressAux F f (F.parent x)).1.parent (findCompressAux F f (F.parent x)).2.1 =
          (findCompressAux F f (F.parent x)).2.1 :=
        (hroots1 _).mpr (by rw [hr_eq]; exact rootOf_is_root hV (F.parent x))
      have hroot_target :
          rootOf (findCompressAux F f (F.parent x)).1 (findCompressAux F f (F.parent x)).2.1 =
          rootOf (findCompressAux F f (F.parent x)).1 x := by
        rw [rootOf_root hV1 hr_root1, hroot1 x, hr_eq, rootOf_nonroot hV hr]
      have hwx_eq : NonAbelianGroup.mul (F.weight x) (findCompressAux F f (F.parent x)).2.2.1 =
          weightToRoot F x := by
        rw [hw_eq, ← weightToRoot_nonroot hV hr]
      have hw_target :
          NonAbelianGroup.mul (NonAbelianGroup.mul (F.weight x) (findCompressAux F f (F.parent x)).2.2.1)
            (weightToRoot (findCompressAux F f (F.parent x)).1 (findCompressAux F f (F.parent x)).2.1) =
          weightToRoot (findCompressAux F f (F.parent x)).1 x := by
        rw [weightToRoot_root hV1 hr_root1, NonAbelianGroup.mul_one, hwx_eq, hwt1 x]
      have hrep := reparent_preserves_semantics hV1 x (findCompressAux F f (F.parent x)).2.1
        (NonAbelianGroup.mul (F.weight x) (findCompressAux F f (F.parent x)).2.2.1)
        hnr1 hrk_r hroot_target hw_target
      rcases hrep with ⟨hV2, hroots2, hroot2, hwt2⟩
      refine ⟨hV2, hrk1, ?_, hwx_eq, ?_, ?_, ?_, ?_⟩
      · rw [hr_eq, rootOf_nonroot hV hr]
      · intro z; exact Iff.trans (hroots2 z) (hroots1 z)
      · intro z hz
        have hzx : z ≠ x := fun h => by subst h; omega
        have hz_lt_p : F.rank z < F.rank (F.parent x) := by omega
        have hl := hlow1 z hz_lt_p
        exact ⟨by simp [hzx, hl.1], by simp [hzx, hl.2]⟩
      · intro z; rw [hroot2 z, hroot1 z]
      · intro z; rw [hwt2 z, hwt1 z]

/-- **Theorem 1.3 (`findCompress` Exact Non-Abelian Correctness & Invariant Preservation):**
    Full path compression preserves `ValidWForest` (including logarithmic rank bound),
    returns exact `(rootOf F x, weightToRoot F x)`, and preserves EVERY node's `rootOf`,
    `weightToRoot`, and non-abelian relative group ratio `relRatio F y z` ($G_y^{-1} G_z$)! -/
theorem findCompress_correct {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F) (x : Fin n) :
    let res := findCompress F x
    let F' := res.1
    ValidWForest F' ∧
    res.2.1 = rootOf F x ∧
    res.2.2.1 = weightToRoot F x ∧
    (∀ z, rootOf F' z = rootOf F z) ∧
    (∀ z, weightToRoot F' z = weightToRoot F z) ∧
    (∀ y z, relRatio F' y z = relRatio F y z) := by
  unfold findCompress
  have hspec := findCompressAux_spec hV.toValidRank n x (Nat.sub_le _ _)
  rcases hspec with ⟨hVR', hrk', hr_eq, hw_eq, hroots', _, hroot', hwt'⟩
  have hVF' : ValidWForest (findCompressAux F n x).1 := by
    refine ⟨hVR', ?_⟩
    intro r hr
    have hr0 : F.parent r = r := (hroots' r).mp hr
    have hcs : componentSize (findCompressAux F n x).1 r = componentSize F r := by
      unfold componentSize
      exact filter_length_congr (List.finRange n) _ _ (fun z _ => by simp [hroot' z])
    rw [hcs, hrk']
    exact hV.root_size_ge_pow r hr0
  refine ⟨hVF', hr_eq, hw_eq, hroot', hwt', ?_⟩
  intro y z
  unfold relRatio
  rw [hwt' y, hwt' z]

/-! ### 1.3 Path Halving (`findHalve`, matching `ls10_bk_rs_v36`) — Exact Non-Abelian Correctness -/

/-- Single path-halving step: redirects `x` to grandparent `gp = parent (parent x)`
    with non-abelian composed edge weight `w(x) * w(parent x)`. -/
def findHalveStep {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) (x : Fin n) :
    WForest G n × Fin n × G :=
  let p := F.parent x
  let gp := F.parent p
  let wNew := NonAbelianGroup.mul (F.weight x) (F.weight p)
  let F1 : WForest G n := {
    parent := fun z => if z = x then gp else F.parent z
    weight := fun z => if z = x then wNew else F.weight z
    rank   := F.rank
  }
  (F1, gp, wNew)

/-- Iterative path-halving `find` (matching `ls10_bk_rs_v36`) returning `(F', root, weight, steps)`. -/
def findHalveAux {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) :
    Nat → Fin n → WForest G n × Fin n × G × Nat
  | 0, x => (F, x, NonAbelianGroup.one, 1)
  | fuel + 1, x =>
    if F.parent x = x then
      (F, x, NonAbelianGroup.one, 1)
    else
      let s := findHalveStep F x
      let res := findHalveAux s.1 fuel s.2.1
      (res.1, res.2.1, NonAbelianGroup.mul s.2.2 res.2.2.1, res.2.2.2 + 1)

def findHalve {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) (x : Fin n) :
    WForest G n × Fin n × G × Nat :=
  findHalveAux F n x

theorem findHalveStep_preserves {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidRank F) {x : Fin n} (hnr : F.parent x ≠ x) :
    let s := findHalveStep F x
    let F1 := s.1
    let gp := s.2.1
    let wNew := s.2.2
    ValidRank F1 ∧
    F1.rank = F.rank ∧
    F.rank x < F.rank gp ∧
    (∀ z, F1.parent z = z ↔ F.parent z = z) ∧
    (∀ z, rootOf F1 z = rootOf F z) ∧
    (∀ z, weightToRoot F1 z = weightToRoot F z) ∧
    NonAbelianGroup.mul wNew (weightToRoot F1 gp) = weightToRoot F x := by
  unfold findHalveStep
  dsimp only
  have hrp : F.rank x < F.rank (F.parent x) := hV.rank_lt_parent x hnr
  have hrgp : F.rank x < F.rank (F.parent (F.parent x)) := by
    by_cases hpr : F.parent (F.parent x) = F.parent x
    · rw [hpr]; exact hrp
    · have h2 := hV.rank_lt_parent (F.parent x) hpr; omega
  have hroot_gp : rootOf F (F.parent (F.parent x)) = rootOf F x := by
    rw [rootOf_nonroot hV hnr]
    by_cases hpr : F.parent (F.parent x) = F.parent x
    · rw [hpr]
    · exact (rootOf_nonroot hV hpr).symm
  have hw_gp :
      NonAbelianGroup.mul (NonAbelianGroup.mul (F.weight x) (F.weight (F.parent x)))
        (weightToRoot F (F.parent (F.parent x))) = weightToRoot F x := by
    rw [NonAbelianGroup.mul_assoc, ← weightToRoot_eq_mul_parent hV (F.parent x),
        ← weightToRoot_nonroot hV hnr]
  have hrep := reparent_preserves_semantics hV x (F.parent (F.parent x))
    (NonAbelianGroup.mul (F.weight x) (F.weight (F.parent x))) hnr hrgp hroot_gp hw_gp
  rcases hrep with ⟨hV1, hroots1, hroot1, hwt1⟩
  refine ⟨hV1, rfl, hrgp, hroots1, hroot1, hwt1, ?_⟩
  rw [hwt1 (F.parent (F.parent x))]
  exact hw_gp

theorem findHalveAux_spec {G : Type} [NonAbelianGroup G] {n : Nat} :
    ∀ (fuel : Nat) (F : WForest G n) (_hV : ValidRank F) (x : Fin n),
      n - F.rank x ≤ fuel →
      let res := findHalveAux F fuel x
      let F' := res.1
      ValidRank F' ∧
      F'.rank = F.rank ∧
      res.2.1 = rootOf F x ∧
      res.2.2.1 = weightToRoot F x ∧
      res.2.2.2 ≤ F.rank (rootOf F x) - F.rank x + 1 ∧
      (∀ z, F'.parent z = z ↔ F.parent z = z) ∧
      (∀ z, rootOf F' z = rootOf F z) ∧
      (∀ z, weightToRoot F' z = weightToRoot F z) := by
  intro fuel
  induction fuel with
  | zero =>
    intro F hV x hfuel
    have hlt := hV.rank_lt_n x
    omega
  | succ f ih =>
    intro F hV x hfuel
    simp only [findHalveAux]
    by_cases hr : F.parent x = x
    · rw [if_pos hr]
      exact ⟨hV, rfl, (rootOf_root hV hr).symm, (weightToRoot_root hV hr).symm,
             by dsimp only; omega, fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl⟩
    · rw [if_neg hr]
      have hst := findHalveStep_preserves hV hr
      rcases hst with ⟨hV1, hrk1, hrgp, hroots1, hroot1, hwt1, hwcomp⟩
      have hfgp : n - (findHalveStep F x).1.rank (findHalveStep F x).2.1 ≤ f := by
        rw [hrk1]; omega
      have hih := ih (findHalveStep F x).1 hV1 (findHalveStep F x).2.1 hfgp
      rcases hih with ⟨hV2, hrk2, hr2, hw2, hsteps2, hroots2, hroot2, hwt2⟩
      have hroot_gp : rootOf (findHalveStep F x).1 (findHalveStep F x).2.1 = rootOf F x := by
        rw [hroot1 (findHalveStep F x).2.1]
        show rootOf F (F.parent (F.parent x)) = rootOf F x
        rw [rootOf_nonroot hV hr]
        by_cases hpr : F.parent (F.parent x) = F.parent x
        · rw [hpr]
        · exact (rootOf_nonroot hV hpr).symm
      have hrk_r : F.rank (findHalveStep F x).2.1 ≤ F.rank (rootOf F x) := by
        have := rank_le_rank_root hV1 (findHalveStep F x).2.1
        rw [hrk1, hroot_gp] at this
        exact this
      refine ⟨hV2, by rw [hrk2, hrk1], by rw [hr2, hroot_gp], ?_, ?_, ?_, ?_, ?_⟩
      · rw [hw2, hwcomp]
      · dsimp only
        rw [hrk1, hroot_gp] at hsteps2
        omega
      · intro z; exact Iff.trans (hroots2 z) (hroots1 z)
      · intro z; rw [hroot2 z, hroot1 z]
      · intro z; rw [hwt2 z, hwt1 z]

/-- **Theorem 1.4 (`findHalve` Exact Non-Abelian Correctness, Ratio Preservation & Log-Depth Bound):**
    Path halving (matching `ls10_bk_rs_v36`) preserves `ValidWForest`, returns exact
    `(rootOf F x, weightToRoot F x)`, preserves ALL relative non-abelian group ratios $G_y^{-1} G_z$,
    and terminates in at most `Nat.log2 n + 1` steps! -/
theorem findHalve_correct {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F) (x : Fin n) :
    let res := findHalve F x
    let F' := res.1
    ValidWForest F' ∧
    res.2.1 = rootOf F x ∧
    res.2.2.1 = weightToRoot F x ∧
    res.2.2.2 ≤ Nat.log2 n + 1 ∧
    (∀ z, rootOf F' z = rootOf F z) ∧
    (∀ z, weightToRoot F' z = weightToRoot F z) ∧
    (∀ y z, relRatio F' y z = relRatio F y z) := by
  unfold findHalve
  have hspec := findHalveAux_spec n F hV.toValidRank x (Nat.sub_le _ _)
  rcases hspec with ⟨hVR', hrk', hr_eq, hw_eq, hsteps, hroots', hroot', hwt'⟩
  have hVF' : ValidWForest (findHalveAux F n x).1 := by
    refine ⟨hVR', ?_⟩
    intro r hr
    have hr0 : F.parent r = r := (hroots' r).mp hr
    have hcs : componentSize (findHalveAux F n x).1 r = componentSize F r := by
      unfold componentSize
      exact filter_length_congr (List.finRange n) _ _ (fun z _ => by simp [hroot' z])
    rw [hcs, hrk']
    exact hV.root_size_ge_pow r hr0
  have hlog : F.rank (rootOf F x) ≤ Nat.log2 n := validWForest_rank_le_log2 hV (rootOf F x)
  refine ⟨hVF', hr_eq, hw_eq, by omega, hroot', hwt', ?_⟩
  intro y z
  unfold relRatio
  rw [hwt' y, hwt' z]

/-! ### 1.4 Union-by-Rank (`linkRoots` & `unionByRank`) — Exact Non-Abelian Correctness -/

/-- Attach root `rChild` under distinct root `rParent` with edge weight `wLink`, optionally
    bumping `rParent`'s rank by `bump` (0 or 1). -/
def attachRoot {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n)
    (rChild rParent : Fin n) (wLink : G) (bump : Nat) : WForest G n :=
  { parent := fun z => if z = rChild then rParent else F.parent z
    weight := fun z => if z = rChild then wLink else F.weight z
    rank   := fun z => if z = rParent then F.rank rParent + bump else F.rank z }

theorem attachRoot_spec {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F)
    (rChild rParent : Fin n) (wLink : G) (bump : Nat)
    (hrc : F.parent rChild = rChild) (hrp : F.parent rParent = rParent)
    (hne : rChild ≠ rParent)
    (hrk_lt : F.rank rChild < F.rank rParent + bump)
    (hpow : 2 ^ (F.rank rParent + bump) ≤ componentSize F rChild + componentSize F rParent) :
    let F' := attachRoot F rChild rParent wLink bump
    ValidWForest F' ∧
    (∀ z, rootOf F' z = if rootOf F z = rChild then rParent else rootOf F z) ∧
    (∀ z, weightToRoot F' z =
      if rootOf F z = rChild then NonAbelianGroup.mul (weightToRoot F z) wLink
      else weightToRoot F z) := by
  intro F'
  have hVR := hV.toValidRank
  have hcs_le : componentSize F rChild + componentSize F rParent ≤ n := by
    have hdisj : ∀ z ∈ List.finRange n,
        ¬ (decide (rootOf F z = rChild) = true ∧ decide (rootOf F z = rParent) = true) := by
      intro z _ ⟨h1, h2⟩
      simp only [decide_eq_true_eq] at h1 h2
      exact hne (h1.symm.trans h2)
    have hor := filter_length_disjoint_or (List.finRange n)
      (fun z => decide (rootOf F z = rChild)) (fun z => decide (rootOf F z = rParent)) hdisj
    have hle := List.length_filter_le
      (fun z => decide (rootOf F z = rChild) || decide (rootOf F z = rParent)) (List.finRange n)
    rw [List.length_finRange] at hle
    unfold componentSize
    rw [← hor]
    exact hle
  have hrk_lt_n : F.rank rParent + bump < n := by
    have hlt2 := nat_lt_two_pow (F.rank rParent + bump)
    omega
  have hVR' : ValidRank F' := {
    root_weight := by
      intro z hz
      by_cases hzc : z = rChild
      · subst z; simp only [F', attachRoot, ↓reduceIte] at hz; exact absurd hz.symm hne
      · simp only [F', attachRoot, hzc, ↓reduceIte] at hz ⊢
        exact hVR.root_weight z hz
    rank_lt_parent := by
      intro z hznr
      by_cases hzc : z = rChild
      · subst hzc
        simp only [F', attachRoot, ↓reduceIte, hne]
        exact hrk_lt
      · simp only [F', attachRoot, hzc, ↓reduceIte] at hznr ⊢
        have hzp : z ≠ rParent := fun h => by subst h; exact hznr hrp
        simp only [hzp, ↓reduceIte]
        have h1 := hVR.rank_lt_parent z hznr
        by_cases hpp : F.parent z = rParent
        · simp only [hpp, ↓reduceIte]; rw [hpp] at h1; omega
        · simp only [hpp, ↓reduceIte]; exact h1
    rank_lt_n := by
      intro z
      by_cases hzp : z = rParent
      · subst hzp; simp only [F', attachRoot, ↓reduceIte]; exact hrk_lt_n
      · simp only [F', attachRoot, hzp, ↓reduceIte]; exact hVR.rank_lt_n z
  }
  have hsem : ∀ z,
      rootOf F' z = (if rootOf F z = rChild then rParent else rootOf F z) ∧
      weightToRoot F' z =
        (if rootOf F z = rChild then NonAbelianGroup.mul (weightToRoot F z) wLink
         else weightToRoot F z) := by
    intro z
    induction z using (forest_ind hVR) with
    | hstep z ih =>
      by_cases hzc : z = rChild
      · subst z
        have hnr' : F'.parent rChild ≠ rChild := by simp [F', attachRoot, hne.symm]
        have hp' : F'.parent rChild = rParent := by simp [F', attachRoot]
        have hw' : F'.weight rChild = wLink := by simp [F', attachRoot]
        have hrp' : F'.parent rParent = rParent := by simp [F', attachRoot, hne.symm, hrp]
        rw [rootOf_nonroot hVR' hnr', weightToRoot_nonroot hVR' hnr', hp', hw',
            rootOf_root hVR' hrp', weightToRoot_root hVR' hrp',
            rootOf_root hVR hrc, weightToRoot_root hVR hrc,
            NonAbelianGroup.mul_one, NonAbelianGroup.one_mul]
        simp
      · by_cases hrz : F.parent z = z
        · have hrz' : F'.parent z = z := by simp [F', attachRoot, hzc, hrz]
          rw [rootOf_root hVR' hrz', weightToRoot_root hVR' hrz',
              rootOf_root hVR hrz, weightToRoot_root hVR hrz]
          simp [hzc]
        · have hrz' : F'.parent z ≠ z := by simp [F', attachRoot, hzc, hrz]
          have hp' : F'.parent z = F.parent z := by simp [F', attachRoot, hzc]
          have hw' : F'.weight z = F.weight z := by simp [F', attachRoot, hzc]
          have hih := ih hrz
          rw [rootOf_nonroot hVR' hrz', weightToRoot_nonroot hVR' hrz', hp', hw',
              rootOf_nonroot hVR hrz, weightToRoot_nonroot hVR hrz, hih.1, hih.2]
          by_cases hrc_eq : rootOf F (F.parent z) = rChild
          · simp [hrc_eq, NonAbelianGroup.mul_assoc]
          · simp [hrc_eq]
  have hVF' : ValidWForest F' := by
    refine ⟨hVR', ?_⟩
    intro r hr'
    have hrc_ne : r ≠ rChild := fun h => by subst r; simp [F', attachRoot] at hr'; exact hne hr'.symm
    have hr0 : F.parent r = r := by simpa [F', attachRoot, hrc_ne] using hr'
    by_cases hrp_eq : r = rParent
    · subst r
      have hcs_eq : componentSize F' rParent = componentSize F rChild + componentSize F rParent := by
        unfold componentSize
        have hdisj : ∀ z ∈ List.finRange n,
            ¬ (decide (rootOf F z = rChild) = true ∧ decide (rootOf F z = rParent) = true) := by
          intro z _ ⟨h1, h2⟩
          simp only [decide_eq_true_eq] at h1 h2
          exact hne (h1.symm.trans h2)
        rw [← filter_length_disjoint_or (List.finRange n)
              (fun z => decide (rootOf F z = rChild)) (fun z => decide (rootOf F z = rParent)) hdisj]
        apply filter_length_congr
        intro z _
        rw [(hsem z).1]
        by_cases h1 : rootOf F z = rChild
        · simp [h1]
        · simp [h1]
      rw [hcs_eq]
      have hrk_eq : F'.rank rParent = F.rank rParent + bump := by simp [F', attachRoot]
      rw [hrk_eq]
      exact hpow
    · have hcs_eq : componentSize F' r = componentSize F r := by
        unfold componentSize
        apply filter_length_congr
        intro z _
        rw [(hsem z).1]
        by_cases h1 : rootOf F z = rChild
        · simp [h1, Ne.symm hrp_eq, hrc_ne.symm]
        · simp [h1]
      have hrk_eq : F'.rank r = F.rank r := by simp [F', attachRoot, hrp_eq]
      rw [hrk_eq, hcs_eq]
      exact hV.root_size_ge_pow r hr0
  exact ⟨hVF', fun z => (hsem z).1, fun z => (hsem z).2⟩

/-- Union-by-rank root linker given two roots `rx, ry` and desired edge weight `w_rx_to_ry`
    (representing $G_{rx}^{-1} G_{ry}$). -/
def linkRoots {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n)
    (rx ry : Fin n) (w_rx_to_ry : G) : WForest G n :=
  if rx = ry then F
  else if F.rank rx < F.rank ry then
    attachRoot F rx ry w_rx_to_ry 0
  else if F.rank ry < F.rank rx then
    attachRoot F ry rx (NonAbelianGroup.inv w_rx_to_ry) 0
  else
    attachRoot F rx ry w_rx_to_ry 1

/-- Non-abelian weighted `unionByRank F y x delta`: merges the components of `y` and `x`
    so that `relRatio F' y x = delta` (i.e. $G_y^{-1} G_x = \delta$), using `findCompress`
    and rank-guided linking, returning `(F', totalSteps)`. -/
def unionByRank {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n)
    (y x : Fin n) (delta : G) : WForest G n × Nat :=
  let resX := findCompress F x
  let F1 := resX.1
  let rx := resX.2.1
  let wx := resX.2.2.1
  let s1 := resX.2.2.2
  let resY := findCompress F1 y
  let F2 := resY.1
  let ry := resY.2.1
  let wy := resY.2.2.1
  let s2 := resY.2.2.2
  if rx = ry then
    (F2, s1 + s2 + 1)
  else
    let wLink := NonAbelianGroup.mul (NonAbelianGroup.inv wx)
                   (NonAbelianGroup.mul (NonAbelianGroup.inv delta) wy)
    (linkRoots F2 rx ry wLink, s1 + s2 + 1)

theorem linkRoots_spec {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F)
    {rx ry : Fin n} (hrx : F.parent rx = rx) (hry : F.parent ry = ry)
    (hne : rx ≠ ry) (wLink : G) :
    let F' := linkRoots F rx ry wLink
    ValidWForest F' ∧
    rootOf F' rx = rootOf F' ry ∧
    (∀ u v, rootOf F u = rootOf F v →
      rootOf F' u = rootOf F' v ∧ relRatio F' v u = relRatio F v u) ∧
    (∀ u v, rootOf F u = rx → rootOf F v = ry →
      rootOf F' u = rootOf F' v ∧
      relRatio F' v u =
        NonAbelianGroup.mul (weightToRoot F v)
          (NonAbelianGroup.mul (NonAbelianGroup.inv wLink)
            (NonAbelianGroup.inv (weightToRoot F u)))) := by
  unfold linkRoots
  simp only [hne, ↓reduceIte]
  have hpx := hV.root_size_ge_pow rx hrx
  have hpy := hV.root_size_ge_pow ry hry
  by_cases hlt1 : F.rank rx < F.rank ry
  · simp only [hlt1, ↓reduceIte]
    have hpow0 : 2 ^ (F.rank ry + 0) ≤ componentSize F rx + componentSize F ry := by
      rw [Nat.add_zero]; omega
    have hspec := attachRoot_spec hV rx ry wLink 0 hrx hry hne (by omega) hpow0
    rcases hspec with ⟨hV', hrt', hwt'⟩
    have hrx_r : rootOf F rx = rx := rootOf_root hV.toValidRank hrx
    have hry_r : rootOf F ry = ry := rootOf_root hV.toValidRank hry
    refine ⟨hV', ?_, ?_, ?_⟩
    · rw [hrt' rx, hrt' ry, hrx_r, hry_r]; simp [hne.symm]
    · intro u v huv
      constructor
      · rw [hrt' u, hrt' v, huv]
      · unfold relRatio
        rw [hwt' v, hwt' u, huv]
        by_cases hc : rootOf F v = rx
        · simp only [hc, ↓reduceIte]
          exact NonAbelianGroup.rel_ratio_right_shift _ _ _
        · simp [hc]
    · intro u v hu hv
      constructor
      · rw [hrt' u, hrt' v, hu, hv]; simp [hne.symm]
      · unfold relRatio
        rw [hwt' v, hwt' u, hu, hv]
        simp only [hne.symm, ↓reduceIte]
        rw [NonAbelianGroup.inv_mul_rev]
  · simp only [hlt1, ↓reduceIte]
    by_cases hlt2 : F.rank ry < F.rank rx
    · simp only [hlt2, ↓reduceIte]
      have hpow0 : 2 ^ (F.rank rx + 0) ≤ componentSize F ry + componentSize F rx := by
        rw [Nat.add_zero]; omega
      have hspec := attachRoot_spec hV ry rx (NonAbelianGroup.inv wLink) 0 hry hrx hne.symm
        (by omega) hpow0
      rcases hspec with ⟨hV', hrt', hwt'⟩
      have hrx_r : rootOf F rx = rx := rootOf_root hV.toValidRank hrx
      have hry_r : rootOf F ry = ry := rootOf_root hV.toValidRank hry
      refine ⟨hV', ?_, ?_, ?_⟩
      · rw [hrt' rx, hrt' ry, hrx_r, hry_r]; simp [hne]
      · intro u v huv
        constructor
        · rw [hrt' u, hrt' v, huv]
        · unfold relRatio
          rw [hwt' v, hwt' u, huv]
          by_cases hc : rootOf F v = ry
          · simp only [hc, ↓reduceIte]
            exact NonAbelianGroup.rel_ratio_right_shift _ _ _
          · simp [hc]
      · intro u v hu hv
        constructor
        · rw [hrt' u, hrt' v, hu, hv]; simp [hne]
        · unfold relRatio
          rw [hwt' v, hwt' u, hu, hv]
          simp only [hne, ↓reduceIte]
          rw [NonAbelianGroup.mul_assoc]
    · simp only [hlt2, ↓reduceIte]
      have heq : F.rank rx = F.rank ry := by omega
      have hpow : 2 ^ (F.rank ry + 1) ≤ componentSize F rx + componentSize F ry := by
        rw [Nat.pow_succ, Nat.mul_two]
        rw [heq] at hpx
        omega
      have hspec := attachRoot_spec hV rx ry wLink 1 hrx hry hne (by omega) hpow
      rcases hspec with ⟨hV', hrt', hwt'⟩
      have hrx_r : rootOf F rx = rx := rootOf_root hV.toValidRank hrx
      have hry_r : rootOf F ry = ry := rootOf_root hV.toValidRank hry
      refine ⟨hV', ?_, ?_, ?_⟩
      · rw [hrt' rx, hrt' ry, hrx_r, hry_r]; simp [hne.symm]
      · intro u v huv
        constructor
        · rw [hrt' u, hrt' v, huv]
        · unfold relRatio
          rw [hwt' v, hwt' u, huv]
          by_cases hc : rootOf F v = rx
          · simp only [hc, ↓reduceIte]
            exact NonAbelianGroup.rel_ratio_right_shift _ _ _
          · simp [hc]
      · intro u v hu hv
        constructor
        · rw [hrt' u, hrt' v, hu, hv]; simp [hne.symm]
        · unfold relRatio
          rw [hwt' v, hwt' u, hu, hv]
          simp only [hne.symm, ↓reduceIte]
          rw [NonAbelianGroup.inv_mul_rev]

/-- **Theorem 1.5 (`unionByRank` Exact Non-Abelian Correctness & Ratio Preservation):**
    Merging two distinct components `(y, x)` with constraint `delta` ($G_y^{-1} G_x = \delta$):
    1. Preserves `ValidWForest` (and therefore `rank z ≤ Nat.log2 n` for all `z`),
    2. Unites `rootOf F' x = rootOf F' y`,
    3. Establishes the exact non-abelian relative group ratio `relRatio F' y x = delta`,
    4. Preserves EVERY existing intra-component relative ratio `relRatio F' v u = relRatio F v u`,
    5. Establishes exact cross-component transitive composition:
       `relRatio F' v u = relRatio F v y * delta * relRatio F x u`! -/
theorem unionByRank_correct {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F)
    (y x : Fin n) (delta : G) (hdiff : rootOf F x ≠ rootOf F y) :
    let res := unionByRank F y x delta
    let F' := res.1
    ValidWForest F' ∧
    rootOf F' x = rootOf F' y ∧
    relRatio F' y x = delta ∧
    (∀ u v, rootOf F u = rootOf F v →
      rootOf F' u = rootOf F' v ∧ relRatio F' v u = relRatio F v u) ∧
    (∀ u v, rootOf F u = rootOf F x → rootOf F v = rootOf F y →
      rootOf F' u = rootOf F' v ∧
      relRatio F' v u =
        NonAbelianGroup.mul (relRatio F v y)
          (NonAbelianGroup.mul delta (relRatio F x u))) := by
  unfold unionByRank
  dsimp only
  have h1 := findCompress_correct hV x
  dsimp only at h1
  rcases h1 with ⟨hV1, hrx_eq, hwx_eq, hrt1, hwt1, hrel1⟩
  have h2 := findCompress_correct hV1 y
  dsimp only at h2
  rcases h2 with ⟨hV2, hry_eq, hwy_eq, hrt2, hwt2, hrel2⟩
  have hry_F : (findCompress (findCompress F x).1 y).2.1 = rootOf F y := by
    rw [hry_eq, hrt1 y]
  have hwy_F : (findCompress (findCompress F x).1 y).2.2.1 = weightToRoot F y := by
    rw [hwy_eq, hwt1 y]
  have hne : (findCompress F x).2.1 ≠ (findCompress (findCompress F x).1 y).2.1 := by
    rw [hrx_eq, hry_F]; exact hdiff
  rw [if_neg hne]
  have hrx_root : (findCompress (findCompress F x).1 y).1.parent (findCompress F x).2.1 =
      (findCompress F x).2.1 := by
    have : rootOf (findCompress (findCompress F x).1 y).1 x = (findCompress F x).2.1 := by
      rw [hrt2 x, hrt1 x, hrx_eq]
    rw [← this]
    exact rootOf_is_root hV2.toValidRank x
  have hry_root :
      (findCompress (findCompress F x).1 y).1.parent (findCompress (findCompress F x).1 y).2.1 =
      (findCompress (findCompress F x).1 y).2.1 := by
    have : rootOf (findCompress (findCompress F x).1 y).1 y =
        (findCompress (findCompress F x).1 y).2.1 := by
      rw [hrt2 y, hry_eq]
    rw [← this]
    exact rootOf_is_root hV2.toValidRank y
  have hlink := linkRoots_spec hV2 hrx_root hry_root hne
    (NonAbelianGroup.mul (NonAbelianGroup.inv (findCompress F x).2.2.1)
      (NonAbelianGroup.mul (NonAbelianGroup.inv delta)
        (findCompress (findCompress F x).1 y).2.2.1))
  dsimp only at hlink
  rcases hlink with ⟨hV', _, hintra, hcross⟩
  have hinv_wLink :
      NonAbelianGroup.inv
        (NonAbelianGroup.mul (NonAbelianGroup.inv (findCompress F x).2.2.1)
          (NonAbelianGroup.mul (NonAbelianGroup.inv delta)
            (findCompress (findCompress F x).1 y).2.2.1)) =
      NonAbelianGroup.mul (NonAbelianGroup.inv (findCompress (findCompress F x).1 y).2.2.1)
        (NonAbelianGroup.mul delta (findCompress F x).2.2.1) := by
    rw [NonAbelianGroup.inv_mul_rev, NonAbelianGroup.inv_mul_rev,
        NonAbelianGroup.inv_inv, NonAbelianGroup.inv_inv, NonAbelianGroup.mul_assoc]
  have hx2 : rootOf (findCompress (findCompress F x).1 y).1 x = (findCompress F x).2.1 := by
    rw [hrt2 x, hrt1 x, hrx_eq]
  have hy2 : rootOf (findCompress (findCompress F x).1 y).1 y =
      (findCompress (findCompress F x).1 y).2.1 := by
    rw [hrt2 y, hry_eq]
  have hxy := hcross x y hx2 hy2
  refine ⟨hV', hxy.1, ?_, ?_, ?_⟩
  · rw [hxy.2, hinv_wLink, hwt2 y, hwt1 y, ← hwy_F, hwt2 x, hwt1 x, ← hwx_eq]
    rw [NonAbelianGroup.mul_assoc, NonAbelianGroup.mul_inv_cancel_right,
        NonAbelianGroup.mul_inv_cancel_left]
  · intro u v huv
    have huv2 : rootOf (findCompress (findCompress F x).1 y).1 u =
        rootOf (findCompress (findCompress F x).1 y).1 v := by
      rw [hrt2 u, hrt1 u, hrt2 v, hrt1 v, huv]
    have hres := hintra u v huv2
    exact ⟨hres.1, by rw [hres.2, hrel2 v u, hrel1 v u]⟩
  · intro u v hu hv
    have hu2 : rootOf (findCompress (findCompress F x).1 y).1 u = (findCompress F x).2.1 := by
      rw [hrt2 u, hrt1 u, hu, hrx_eq]
    have hv2 : rootOf (findCompress (findCompress F x).1 y).1 v =
        (findCompress (findCompress F x).1 y).2.1 := by
      rw [hrt2 v, hrt1 v, hv, hry_F]
    have hres := hcross u v hu2 hv2
    refine ⟨hres.1, ?_⟩
    rw [hres.2, hinv_wLink, hwt2 v, hwt1 v, hwt2 u, hwt1 u, hwy_F, hwx_eq]
    unfold relRatio
    simp only [NonAbelianGroup.mul_assoc]

/-! ============================================================================
    PART 1B — Full Ackermann-Inverse Amortized Potential Bound $O(m \cdot \alpha(n))$
              (CLRS §21.4 / Tarjan–van Leeuwen Level-Iter Potential)
    ============================================================================ -/

/-- Iterate a unary `Nat` function `t` times: `iterNat f t x = f^t(x)`. -/
def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => f (iterNat f t x)

theorem iterNat_mono_x {f : Nat → Nat} (hf : ∀ a b, a ≤ b → f a ≤ f b)
    (t : Nat) {x y : Nat} (hxy : x ≤ y) :
    iterNat f t x ≤ iterNat f t y := by
  induction t with
  | zero => exact hxy
  | succ t ih => exact hf _ _ ih

theorem iterNat_le_succ_t {f : Nat → Nat} (hinc : ∀ a, a ≤ f a) (t x : Nat) :
    iterNat f t x ≤ iterNat f (t + 1) x :=
  hinc (iterNat f t x)

theorem iterNat_mono_t {f : Nat → Nat} (hinc : ∀ a, a ≤ f a) {t1 t2 : Nat}
    (ht : t1 ≤ t2) (x : Nat) :
    iterNat f t1 x ≤ iterNat f t2 x := by
  induction ht with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (iterNat_le_succ_t hinc _ x)

theorem iterNat_gt_of_gt {f : Nat → Nat} (hgt : ∀ a, a < f a)
    {t : Nat} (ht : 1 ≤ t) (x : Nat) :
    x < iterNat f t x := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero => exact hgt x
    | succ t' =>
      have h1 := ih (by omega)
      have h2 := hgt (iterNat f (t' + 1) x)
      exact Nat.lt_trans h1 h2

/-- Ackermann-like fast-growing hierarchy (CLRS §21.4):
    `ack 0 j = j + 1`, `ack (k + 1) j = (ack k)^(j + 1)(j)`. -/
def ack : Nat → Nat → Nat
  | 0, j => j + 1
  | k + 1, j => iterNat (ack k) (j + 1) j

theorem ack_gt (k j : Nat) : j < ack k j := by
  induction k generalizing j with
  | zero => simp [ack]
  | succ k ih =>
    simp only [ack]
    exact iterNat_gt_of_gt ih (by omega) j

theorem ack_le (k j : Nat) : j ≤ ack k j :=
  Nat.le_of_lt (ack_gt k j)

theorem ack_mono_j (k : Nat) {j1 j2 : Nat} (h : j1 ≤ j2) : ack k j1 ≤ ack k j2 := by
  induction k generalizing j1 j2 with
  | zero => simp only [ack]; omega
  | succ k ih =>
    simp only [ack]
    have h1 : iterNat (ack k) (j1 + 1) j1 ≤ iterNat (ack k) (j1 + 1) j2 :=
      iterNat_mono_x (fun _ _ hab => ih hab) (j1 + 1) h
    have h2 : iterNat (ack k) (j1 + 1) j2 ≤ iterNat (ack k) (j2 + 1) j2 :=
      iterNat_mono_t (ack_le k) (by omega) j2
    exact Nat.le_trans h1 h2

theorem ack_le_succ_k (k j : Nat) : ack k j ≤ ack (k + 1) j := by
  simp only [ack]
  have h1 : iterNat (ack k) 1 j = ack k j := rfl
  rw [← h1]
  exact iterNat_mono_t (ack_le k) (by omega) j

theorem ack_mono_k {k1 k2 : Nat} (h : k1 ≤ k2) (j : Nat) : ack k1 j ≤ ack k2 j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (ack_le_succ_k _ j)

theorem ack_one_strict (k : Nat) : ack k 1 < ack (k + 1) 1 := by
  change ack k 1 < ack k (ack k 1)
  exact ack_gt k (ack k 1)

theorem ack_one_ge (k : Nat) : k + 2 ≤ ack k 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := ack_one_strict k
    omega

theorem ack_one_eq_two_mul_add_one (j : Nat) : ack 1 j = 2 * j + 1 := by
  have haux : ∀ t x, iterNat (ack 0) t x = x + t := by
    intro t x
    induction t with
    | zero => rfl
    | succ t ih =>
      show ack 0 (iterNat (ack 0) t x) = x + (t + 1)
      rw [ih]; simp [ack]; omega
  show iterNat (ack 0) (j + 1) j = 2 * j + 1
  rw [haux]
  omega

theorem two_pow_lt_ack_one (k : Nat) : 2 ^ k < ack k 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      have h1 : ack 1 (ack (k' + 1) 1) ≤ ack (k' + 1) (ack (k' + 1) 1) :=
        ack_mono_k (by omega : 1 ≤ k' + 1) (ack (k' + 1) 1)
      have h2 : ack (k' + 1 + 1) 1 = ack (k' + 1) (ack (k' + 1) 1) := rfl
      rw [h2, ack_one_eq_two_mul_add_one] at *
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Computable inverse Ackermann function `alpha n = min { k | n ≤ ack k 1 }`. -/
def alphaAux (n : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if n ≤ ack k 1 then k else alphaAux n fuel (k + 1)

def alpha (n : Nat) : Nat := alphaAux n n 0

theorem alphaAux_spec (n : Nat) :
    ∀ fuel k, n ≤ ack (k + fuel) 1 → n ≤ ack (alphaAux n fuel k) 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk; simpa [alphaAux] using hk
  | succ f ih =>
    intro k hk
    simp only [alphaAux]
    split
    · assumption
    · apply ih (k + 1)
      have heq : k + 1 + f = k + (f + 1) := by omega
      rw [heq]; exact hk

theorem le_ack_alpha (n : Nat) : n ≤ ack (alpha n) 1 := by
  unfold alpha
  apply alphaAux_spec n n 0
  have h := ack_one_ge n
  simp only [Nat.zero_add]
  omega

theorem alphaAux_min (n : Nat) :
    ∀ fuel k j, (∀ i < k, ack i 1 < n) → j < alphaAux n fuel k → ack j 1 < n := by
  intro fuel
  induction fuel with
  | zero =>
    intro k j hprev hj
    simp only [alphaAux] at hj
    exact hprev j hj
  | succ f ih =>
    intro k j hprev hj
    simp only [alphaAux] at hj
    split at hj
    · exact hprev j hj
    · next hnot =>
      apply ih (k + 1) j _ hj
      intro i hi
      by_cases hik : i < k
      · exact hprev i hik
      · have heq : i = k := by omega
        subst heq; omega

/-- Minimality of `alpha n`: for every `j < alpha n`, `ack j 1 < n`. -/
theorem ack_lt_of_lt_alpha {n j : Nat} (hj : j < alpha n) : ack j 1 < n :=
  alphaAux_min n n 0 j (fun _ h => absurd h (Nat.not_lt_zero _)) hj

/-- Exact upper bound linking `alpha n` to `Nat.log2 n`: `alpha n ≤ Nat.log2 n + 1`. -/
theorem alpha_le_log2_succ (n : Nat) : alpha n ≤ Nat.log2 n + 1 := by
  cases h : alpha n with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlt : ack k 1 < n := ack_lt_of_lt_alpha (by omega)
    have hpow : 2 ^ k ≤ n := Nat.le_of_lt (Nat.lt_trans (two_pow_lt_ack_one k) hlt)
    have hlog := nat_le_log2_of_pow_le hpow
    omega

/-- Concrete machine-checked values of `ack` and `alpha n`
    (showing $\alpha(n) \le 3$ for all $n \le 2047$, and `ack 3 1 = 2047`). -/
theorem ack_two_eq_formula (j : Nat) :
    ack 2 j = 2 ^ (j + 1) * (j + 1) - 1 := by
  have haux : ∀ t x, iterNat (ack 1) t x = 2 ^ t * (x + 1) - 1 := by
    intro t x
    induction t with
    | zero => simp [iterNat]
    | succ t ih =>
      show ack 1 (iterNat (ack 1) t x) = 2 ^ (t + 1) * (x + 1) - 1
      rw [ih, ack_one_eq_two_mul_add_one]
      have hpos : 1 ≤ 2 ^ t * (x + 1) := by
        have h1 : 1 ≤ 2 ^ t := Nat.pow_pos (by decide : 0 < 2)
        have h2 : 1 ≤ x + 1 := Nat.succ_pos x
        exact Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul h1 h2)
      rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_two]
      omega
  show iterNat (ack 1) (j + 1) j = 2 ^ (j + 1) * (j + 1) - 1
  exact haux (j + 1) j

theorem ack_three_one : ack 3 1 = 2047 := by
  have h21 : ack 2 1 = 7 := by rw [ack_two_eq_formula]
  have h31 : ack 3 1 = ack 2 (ack 2 1) := by
    conv => lhs; unfold ack; simp only [iterNat]
  rw [h31, h21, ack_two_eq_formula]

theorem alpha_le_of_le_ack {n k : Nat} (h : n ≤ ack k 1) : alpha n ≤ k := by
  by_cases hlt : k < alpha n
  · have := ack_lt_of_lt_alpha hlt
    omega
  · omega

theorem alpha_concrete_values :
    alpha 1 = 0 ∧ alpha 2 = 0 ∧ alpha 3 = 1 ∧ alpha 7 = 2 ∧ alpha 2047 = 3 := by
  have hsmall : alpha 1 = 0 ∧ alpha 2 = 0 ∧ alpha 3 = 1 ∧ alpha 7 = 2 := by decide
  have h2047_le : alpha 2047 ≤ 3 := alpha_le_of_le_ack (by rw [ack_three_one]; exact Nat.le_refl _)
  have h2047_ge : 3 ≤ alpha 2047 := by
    by_cases hlt : alpha 2047 < 3
    · have hle2 : alpha 2047 ≤ 2 := by omega
      have h1 := le_ack_alpha 2047
      have h2 := ack_mono_k hle2 1
      have h21 : ack 2 1 = 7 := by rw [ack_two_eq_formula]
      omega
    · omega
  exact ⟨hsmall.1, hsmall.2.1, hsmall.2.2.1, hsmall.2.2.2, by omega⟩

/-! ### 1.5 `maxBelow`, `levelOf`, `iterOf`, and CLRS Node/Forest Potential -/

/-- Largest `j ≤ bound` such that `P j = true` (or `0` if none). -/
def maxBelow (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => if P (m + 1) then m + 1 else maxBelow P m

theorem maxBelow_le (P : Nat → Bool) (m : Nat) : maxBelow P m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [maxBelow]
    split
    · exact Nat.le_refl _
    · omega

theorem maxBelow_spec (P : Nat → Bool) (m : Nat) (h0 : P 0 = true) :
    P (maxBelow P m) = true := by
  induction m with
  | zero => exact h0
  | succ m ih =>
    simp only [maxBelow]
    split
    · assumption
    · exact ih

theorem maxBelow_ge (P : Nat → Bool) (m j : Nat) (hjm : j ≤ m) (hj : P j = true) :
    j ≤ maxBelow P m := by
  induction m with
  | zero =>
    have : j = 0 := by omega
    subst this; exact Nat.le_refl 0
  | succ m ih =>
    simp only [maxBelow]
    split
    · exact hjm
    · next hnot =>
      have hne : j ≠ m + 1 := fun heq => by subst heq; exact hnot hj
      exact ih (by omega)

theorem maxBelow_mono {P Q : Nat → Bool} (m : Nat)
    (himp : ∀ j ≤ m, P j = true → Q j = true) (h0 : P 0 = true) :
    maxBelow P m ≤ maxBelow Q m :=
  maxBelow_ge Q m (maxBelow P m) (maxBelow_le P m)
    (himp (maxBelow P m) (maxBelow_le P m) (maxBelow_spec P m h0))

/-- CLRS level of an edge `(rank x = r, rank (parent x) = rp)` bounded by `K`. -/
def levelOf (K r rp : Nat) : Nat :=
  maxBelow (fun k => decide (ack k r ≤ rp)) K

/-- CLRS iteration count of an edge `(rank x = r, rank (parent x) = rp)` at level `k`. -/
def iterOf (k r rp : Nat) : Nat :=
  maxBelow (fun i => decide (iterNat (ack k) i r ≤ rp)) r

/-- Potential of a non-root node with `rank = r ≥ 1` and parent `rank = rp`. -/
def nonRootPhi (K r rp : Nat) : Nat :=
  let k := levelOf K r rp
  let i := iterOf k r rp
  (K - k) * r - i

theorem levelOf_spec {K r rp : Nat} (hlt : r < rp) :
    ack (levelOf K r rp) r ≤ rp := by
  have h0 : decide (ack 0 r ≤ rp) = true := by simp [ack]; omega
  have h := maxBelow_spec (fun k => decide (ack k r ≤ rp)) K h0
  exact of_decide_eq_true h

theorem levelOf_lt {K r rp : Nat} (hlt : r < rp) (hbound : rp < ack K r) :
    levelOf K r rp < K := by
  have hle : levelOf K r rp ≤ K := maxBelow_le _ K
  have hne : levelOf K r rp ≠ K := by
    intro heq
    have hsp := levelOf_spec (K := K) hlt
    rw [heq] at hsp
    omega
  omega

theorem levelOf_mono {K r rp1 rp2 : Nat} (hlt : r < rp1) (hle : rp1 ≤ rp2) :
    levelOf K r rp1 ≤ levelOf K r rp2 := by
  apply maxBelow_mono K
  · intro j _ hj
    have hj' : ack j r ≤ rp1 := of_decide_eq_true hj
    exact decide_eq_true (Nat.le_trans hj' hle)
  · simp [ack]; omega

theorem iterOf_le (k r rp : Nat) : iterOf k r rp ≤ r :=
  maxBelow_le _ r

theorem iterOf_pos {K r rp : Nat} (hr : 1 ≤ r) (hlt : r < rp) :
    1 ≤ iterOf (levelOf K r rp) r rp := by
  apply maxBelow_ge _ r 1 hr
  exact decide_eq_true (levelOf_spec hlt)

theorem iterOf_spec {k r rp : Nat} (hle : r ≤ rp) :
    iterNat (ack k) (iterOf k r rp) r ≤ rp := by
  have h0 : decide (iterNat (ack k) 0 r ≤ rp) = true := by simp [iterNat, hle]
  have h := maxBelow_spec (fun i => decide (iterNat (ack k) i r ≤ rp)) r h0
  exact of_decide_eq_true h

theorem iterOf_mono {k r rp1 rp2 : Nat} (hle0 : r ≤ rp1) (hle : rp1 ≤ rp2) :
    iterOf k r rp1 ≤ iterOf k r rp2 := by
  apply maxBelow_mono r
  · intro j _ hj
    have hj' : iterNat (ack k) j r ≤ rp1 := of_decide_eq_true hj
    exact decide_eq_true (Nat.le_trans hj' hle)
  · simp [iterNat, hle0]

/-- Non-root node potential is strictly below `K * r` (in particular `≤ K * r`). -/
theorem nonRootPhi_le (K r rp : Nat) : nonRootPhi K r rp ≤ K * r := by
  unfold nonRootPhi
  dsimp only
  have h1 : (K - levelOf K r rp) * r ≤ K * r := Nat.mul_le_mul_right r (Nat.sub_le K _)
  omega

/-- **Monotonicity Lemma (`nonRootPhi_mono`):**
    Increasing the parent's rank (`rp1 ≤ rp2`) NEVER increases `nonRootPhi`. -/
theorem nonRootPhi_mono {K r rp1 rp2 : Nat} (hr : 1 ≤ r) (hlt : r < rp1)
    (hle : rp1 ≤ rp2) (hbound : rp2 < ack K r) :
    nonRootPhi K r rp2 ≤ nonRootPhi K r rp1 := by
  unfold nonRootPhi
  dsimp only
  have hk_le : levelOf K r rp1 ≤ levelOf K r rp2 := levelOf_mono hlt hle
  have hk2_lt : levelOf K r rp2 < K := levelOf_lt (by omega) hbound
  have hi1_le : iterOf (levelOf K r rp1) r rp1 ≤ r := iterOf_le _ r rp1
  have hi2_pos : 1 ≤ iterOf (levelOf K r rp2) r rp2 := iterOf_pos hr (by omega)
  by_cases hkeq : levelOf K r rp1 = levelOf K r rp2
  · rw [← hkeq]
    have hi_le : iterOf (levelOf K r rp1) r rp1 ≤ iterOf (levelOf K r rp1) r rp2 :=
      iterOf_mono (by omega) hle
    omega
  · have hk_lt : levelOf K r rp1 + 1 ≤ levelOf K r rp2 := by omega
    have hsub : K - levelOf K r rp2 + 1 ≤ K - levelOf K r rp1 := by omega
    have hmul : (K - levelOf K r rp2) * r + r ≤ (K - levelOf K r rp1) * r := by
      have : (K - levelOf K r rp2 + 1) * r ≤ (K - levelOf K r rp1) * r :=
        Nat.mul_le_mul_right r hsub
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega

/-- **CLRS Lemma 21.12 (`nonRootPhi_strict_drop`):**
    If `rp2 ≥ A_k^(i + 1)(r)` where `(k, i) = (levelOf K r rp1, iterOf k r rp1)`,
    then `nonRootPhi K r rp2` STRICTLY DROPS by at least `1`! -/
theorem nonRootPhi_strict_drop {K r rp1 rp2 : Nat} (hr : 1 ≤ r) (hlt : r < rp1)
    (hle : rp1 ≤ rp2) (hbound : rp2 < ack K r)
    (hjump : iterNat (ack (levelOf K r rp1)) (iterOf (levelOf K r rp1) r rp1 + 1) r ≤ rp2) :
    nonRootPhi K r rp2 + 1 ≤ nonRootPhi K r rp1 := by
  unfold nonRootPhi
  dsimp only
  have hk_le : levelOf K r rp1 ≤ levelOf K r rp2 := levelOf_mono hlt hle
  have hk1_lt : levelOf K r rp1 < K := levelOf_lt hlt (by omega)
  have hk2_lt : levelOf K r rp2 < K := levelOf_lt (by omega) hbound
  have hi1_le : iterOf (levelOf K r rp1) r rp1 ≤ r := iterOf_le _ r rp1
  have hi2_pos : 1 ≤ iterOf (levelOf K r rp2) r rp2 := iterOf_pos hr (by omega)
  by_cases hkeq : levelOf K r rp1 = levelOf K r rp2
  · have hi_lt_r : iterOf (levelOf K r rp1) r rp1 < r := by
      by_cases hlt_r : iterOf (levelOf K r rp1) r rp1 < r
      · exact hlt_r
      · have heq_r : iterOf (levelOf K r rp1) r rp1 = r := by omega
        rw [heq_r] at hjump
        have hack : ack (levelOf K r rp1 + 1) r ≤ rp2 := hjump
        have hge : levelOf K r rp1 + 1 ≤ levelOf K r rp2 :=
          maxBelow_ge (fun k => decide (ack k r ≤ rp2)) K (levelOf K r rp1 + 1)
            (by omega) (decide_eq_true hack)
        omega
    have hi2_ge : iterOf (levelOf K r rp1) r rp1 + 1 ≤ iterOf (levelOf K r rp1) r rp2 :=
      maxBelow_ge (fun i => decide (iterNat (ack (levelOf K r rp1)) i r ≤ rp2)) r
        (iterOf (levelOf K r rp1) r rp1 + 1) (by omega) (decide_eq_true hjump)
    have hprod_ge : r ≤ (K - levelOf K r rp1) * r := by
      have : 1 * r ≤ (K - levelOf K r rp1) * r := Nat.mul_le_mul_right r (by omega)
      simpa using this
    rw [← hkeq]
    omega
  · have hsub : K - levelOf K r rp2 + 1 ≤ K - levelOf K r rp1 := by omega
    have hmul : (K - levelOf K r rp2) * r + r ≤ (K - levelOf K r rp1) * r := by
      have : (K - levelOf K r rp2 + 1) * r ≤ (K - levelOf K r rp1) * r :=
        Nat.mul_le_mul_right r hsub
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have hi2_le : iterOf (levelOf K r rp2) r rp2 ≤ r := iterOf_le _ r rp2
    have hprod2_ge : r ≤ (K - levelOf K r rp2) * r := by
      have : 1 * r ≤ (K - levelOf K r rp2) * r := Nat.mul_le_mul_right r (by omega)
      simpa using this
    omega

/-- Node potential `nodePhi K F x` (with `K = alpha n`). -/
def nodePhi {G : Type} [NonAbelianGroup G] {n : Nat} (K : Nat) (F : WForest G n) (x : Fin n) : Nat :=
  if F.parent x = x ∨ F.rank x = 0 then
    K * F.rank x
  else
    nonRootPhi K (F.rank x) (F.rank (F.parent x))

/-- Total forest potential `Φ(F) = ∑_{x : Fin n} nodePhi (alpha n) F x`. -/
def forestPhi {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) : Nat :=
  ((List.finRange n).map (nodePhi (alpha n) F)).sum

theorem forestPhi_init (G : Type) [NonAbelianGroup G] (n : Nat) :
    forestPhi (initForest G n) = 0 := by
  unfold forestPhi
  have hzero : ∀ x ∈ List.finRange n, nodePhi (alpha n) (initForest G n) x = 0 := by
    intro x _
    simp [nodePhi, initForest]
  have hmap : (List.finRange n).map (nodePhi (alpha n) (initForest G n)) =
              (List.finRange n).map (fun _ => 0) :=
    List.map_congr_left hzero
  rw [hmap]
  clear hmap hzero
  induction (List.finRange n) with
  | nil => rfl
  | cons _ tl ih => simp [ih]

theorem rank_lt_ack_alpha {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) {x : Fin n} (hr : 1 ≤ F.rank x) (y : Fin n) :
    F.rank y < ack (alpha n) (F.rank x) := by
  have h1 : F.rank y < n := hV.rank_lt_n y
  have h2 : n ≤ ack (alpha n) 1 := le_ack_alpha n
  have h3 : ack (alpha n) 1 ≤ ack (alpha n) (F.rank x) := ack_mono_j (alpha n) hr
  omega

/-- **Theorem 1.6 (`attachRoot` & `linkRoots` Potential Bound):**
    Linking two roots increases `forestPhi` by at most `alpha n * bump` (hence `≤ alpha n`
    for `linkRoots`, since `bump ∈ {0, 1}`). -/
theorem attachRoot_phi_le {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F)
    (rChild rParent : Fin n) (wLink : G) (bump : Nat)
    (hrc : F.parent rChild = rChild) (hrp : F.parent rParent = rParent)
    (hne : rChild ≠ rParent)
    (hrk_lt : F.rank rChild < F.rank rParent + bump)
    (hpow : 2 ^ (F.rank rParent + bump) ≤ componentSize F rChild + componentSize F rParent) :
    forestPhi (attachRoot F rChild rParent wLink bump) ≤ forestPhi F + alpha n * bump := by
  have hspec := attachRoot_spec hV rChild rParent wLink bump hrc hrp hne hrk_lt hpow
  have hVR' := hspec.1.toValidRank
  have hVR := hV.toValidRank
  let F' := attachRoot F rChild rParent wLink bump
  let g : Fin n → Nat := fun z =>
    if z = rParent then nodePhi (alpha n) F rParent else nodePhi (alpha n) F' z
  have hupd := sum_map_update_fin (nodePhi (alpha n) F') g rParent (fun z hz => by simp [g, hz])
  have hgp : g rParent = nodePhi (alpha n) F rParent := by simp [g]
  have hle_sum : ((List.finRange n).map g).sum ≤ forestPhi F := by
    unfold forestPhi
    apply sum_map_le_of_pointwise
    intro z _
    by_cases hzp : z = rParent
    · subst z; simp [g]
    · simp only [g, hzp, ↓reduceIte]
      by_cases hzc : z = rChild
      · subst z
        have hr0 : nodePhi (alpha n) F rChild = alpha n * F.rank rChild := by
          simp [nodePhi, hrc]
        have hrk_eq : F'.rank rChild = F.rank rChild := by simp [F', attachRoot, hne]
        rw [hr0]
        unfold nodePhi
        rw [hrk_eq]
        split
        · exact Nat.le_refl _
        · exact nonRootPhi_le _ _ _
      · have hp_eq : F'.parent z = F.parent z := by simp [F', attachRoot, hzc]
        have hrk_eq : F'.rank z = F.rank z := by simp [F', attachRoot, hzp]
        by_cases hbase : F.parent z = z ∨ F.rank z = 0
        · have hbase' : F'.parent z = z ∨ F'.rank z = 0 := by rw [hp_eq, hrk_eq]; exact hbase
          unfold nodePhi
          rw [if_pos hbase', if_pos hbase, hrk_eq]
          exact Nat.le_refl _
        · have hbase' : ¬ (F'.parent z = z ∨ F'.rank z = 0) := by rw [hp_eq, hrk_eq]; exact hbase
          unfold nodePhi
          rw [if_neg hbase', if_neg hbase, hrk_eq, hp_eq]
          have hnr : F.parent z ≠ z := fun h => hbase (Or.inl h)
          have hrpos : 1 ≤ F.rank z := by
            have : F.rank z ≠ 0 := fun h => hbase (Or.inr h)
            omega
          have hrlt : F.rank z < F.rank (F.parent z) := hVR.rank_lt_parent z hnr
          have hrle : F.rank (F.parent z) ≤ F'.rank (F.parent z) := by
            by_cases hpp : F.parent z = rParent
            · simp [F', attachRoot, hpp]
            · simp [F', attachRoot, hpp]
          have hbd : F'.rank (F.parent z) < ack (alpha n) (F.rank z) := by
            have := rank_lt_ack_alpha hVR' (x := z) (by rw [hrk_eq]; exact hrpos) (F.parent z)
            rw [hrk_eq] at this
            exact this
          exact nonRootPhi_mono hrpos hrlt hrle hbd
  have hfp_old : nodePhi (alpha n) F rParent = alpha n * F.rank rParent := by
    simp [nodePhi, hrp]
  have hrp' : F'.parent rParent = rParent := by simp [F', attachRoot, hne.symm, hrp]
  have hfp_new : nodePhi (alpha n) F' rParent = alpha n * (F.rank rParent + bump) := by
    unfold nodePhi
    rw [if_pos (Or.inl hrp')]
    simp [F', attachRoot]
  rw [hgp, hfp_old, hfp_new, Nat.mul_add] at hupd
  change ((List.finRange n).map (nodePhi (alpha n) F')).sum ≤ forestPhi F + alpha n * bump
  omega

theorem linkRoots_phi_le {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F)
    {rx ry : Fin n} (hrx : F.parent rx = rx) (hry : F.parent ry = ry) (wLink : G) :
    forestPhi (linkRoots F rx ry wLink) ≤ forestPhi F + alpha n := by
  unfold linkRoots
  by_cases heq : rx = ry
  · rw [if_pos heq]; omega
  · rw [if_neg heq]
    have hpx := hV.root_size_ge_pow rx hrx
    have hpy := hV.root_size_ge_pow ry hry
    by_cases h1 : F.rank rx < F.rank ry
    · rw [if_pos h1]
      have hpow0 : 2 ^ (F.rank ry + 0) ≤ componentSize F rx + componentSize F ry := by
        rw [Nat.add_zero]; omega
      have h := attachRoot_phi_le hV rx ry wLink 0 hrx hry heq (by omega) hpow0
      omega
    · rw [if_neg h1]
      by_cases h2 : F.rank ry < F.rank rx
      · rw [if_pos h2]
        have hpow0 : 2 ^ (F.rank rx + 0) ≤ componentSize F ry + componentSize F rx := by
          rw [Nat.add_zero]; omega
        have h := attachRoot_phi_le hV ry rx (NonAbelianGroup.inv wLink) 0 hry hrx (Ne.symm heq)
          (by omega) hpow0
        omega
      · rw [if_neg h2]
        have hrkeq : F.rank rx = F.rank ry := by omega
        have hpow1 : 2 ^ (F.rank ry + 1) ≤ componentSize F rx + componentSize F ry := by
          rw [Nat.pow_succ, Nat.mul_two]
          rw [hrkeq] at hpx
          omega
        have h := attachRoot_phi_le hV rx ry wLink 1 hrx hry heq (by omega) hpow1
        rw [Nat.mul_one] at h
        exact h

/-! ### 1.6 Full Path-Compression Amortized Potential Theorem (`steps + Φ(F') ≤ Φ(F) + α(n) + 2`) -/

/-- Whether level `lvl` appears on the non-root positive-rank path from `x` to root in `F`. -/
def pathHasLevel {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) :
    Nat → Fin n → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, x, lvl =>
    if F.parent x = x then
      false
    else
      let here := decide (1 ≤ F.rank x ∧ levelOf (alpha n) (F.rank x) (F.rank (F.parent x)) = lvl)
      here || pathHasLevel F fuel (F.parent x) lvl

/-- Count of distinct levels `< alpha n` appearing on the path from `x` to root. -/
def pathLevelCount {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n)
    (fuel : Nat) (x : Fin n) : Nat :=
  ((List.range (alpha n)).filter (pathHasLevel F fuel x)).length

theorem pathLevelCount_le_alpha {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n)
    (fuel : Nat) (x : Fin n) :
    pathLevelCount F fuel x ≤ alpha n := by
  unfold pathLevelCount
  have h := List.length_filter_le (pathHasLevel F fuel x) (List.range (alpha n))
  rw [List.length_range] at h
  exact h

/-- Helper: adding one new element `lvl < K` (where `p lvl = false`) increases filter length
    on `List.range K` by exactly `1`. -/
theorem filter_range_add_one (K : Nat) (p : Nat → Bool) (lvl : Nat)
    (hlt : lvl < K) (hfalse : p lvl = false) :
    ((List.range K).filter (fun j => decide (j = lvl) || p j)).length =
      ((List.range K).filter p).length + 1 := by
  have hgen : ∀ (xs : List Nat), xs.Nodup →
      (lvl ∈ xs → (xs.filter (fun j => decide (j = lvl) || p j)).length = (xs.filter p).length + 1) ∧
      (lvl ∉ xs → (xs.filter (fun j => decide (j = lvl) || p j)).length = (xs.filter p).length) := by
    intro xs hnd
    induction xs with
    | nil =>
      exact ⟨(fun h => by cases h), (fun _ => rfl)⟩
    | cons a tl ih =>
      have hnd_pair := List.nodup_cons.mp hnd
      have ha_not := hnd_pair.1
      have hnd_tl := hnd_pair.2
      have hih := ih hnd_tl
      have ih_in := hih.1
      have ih_out := hih.2
      constructor
      · intro hmem
        simp only [List.filter_cons]
        by_cases hal : a = lvl
        · subst hal
          simp only [decide_true, Bool.true_or, hfalse, ↓reduceIte, Bool.false_eq_true, List.length_cons]
          rw [ih_out ha_not]
        · have htl : lvl ∈ tl := by
            cases hmem with
            | head => exact absurd rfl hal
            | tail _ h => exact h
          have hdec : decide (a = lvl) = false := decide_eq_false hal
          simp only [hdec, Bool.false_or]
          cases p a
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih_in htl
          · simp only [↓reduceIte, List.length_cons, ih_in htl]
      · intro hnot
        have hal : a ≠ lvl := fun h => hnot (h ▸ List.mem_cons_self ..)
        have htl : lvl ∉ tl := fun h => hnot (List.mem_cons_of_mem a h)
        have hdec : decide (a = lvl) = false := decide_eq_false hal
        simp only [List.filter_cons, hdec, Bool.false_or]
        cases p a
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih_out htl
        · simp only [↓reduceIte, List.length_cons, ih_out htl]
  exact (hgen (List.range K) List.nodup_range).1 (List.mem_range.mpr hlt)

/-- If `pathHasLevel F fuel x lvl = true`, there exists a non-root ancestor `y` on the path
    with `F.rank x ≤ F.rank y`, `1 ≤ F.rank y`, `levelOf (alpha n) (F.rank y) (F.rank (F.parent y)) = lvl`,
    and `F.rank (F.parent y) ≤ F.rank (rootOf F x)`. -/
theorem pathHasLevel_witness {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) :
    ∀ (fuel : Nat) (x : Fin n) (lvl : Nat),
      n - F.rank x ≤ fuel →
      pathHasLevel F fuel x lvl = true →
      ∃ y : Fin n,
        F.parent y ≠ y ∧
        F.rank x ≤ F.rank y ∧
        1 ≤ F.rank y ∧
        levelOf (alpha n) (F.rank y) (F.rank (F.parent y)) = lvl ∧
        F.rank (F.parent y) ≤ F.rank (rootOf F x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x lvl _ h
    simp [pathHasLevel] at h
  | succ f ih =>
    intro x lvl hfuel h
    simp only [pathHasLevel] at h
    by_cases hr : F.parent x = x
    · rw [if_pos hr] at h; cases h
    · rw [if_neg hr, Bool.or_eq_true] at h
      cases h with
      | inl hhere =>
        have hpair : 1 ≤ F.rank x ∧ levelOf (alpha n) (F.rank x) (F.rank (F.parent x)) = lvl :=
          of_decide_eq_true hhere
        refine ⟨x, hr, Nat.le_refl _, hpair.1, hpair.2, ?_⟩
        rw [rootOf_nonroot hV hr]
        exact rank_le_rank_root hV (F.parent x)
      | inr htail =>
        have hrp := hV.rank_lt_parent x hr
        have hfp : n - F.rank (F.parent x) ≤ f := by omega
        rcases ih (F.parent x) lvl hfp htail with ⟨y, hynr, hry, hypos, hylvl, hyp_le⟩
        refine ⟨y, hynr, by omega, hypos, hylvl, ?_⟩
        rw [rootOf_nonroot hV hr]
        exact hyp_le

/-- Core CLRS potential induction for `findCompressAux`:
    `steps + Φ(F') ≤ Φ(F) + pathLevelCount F fuel x + 1 + (if rank x = 0 ∧ parent x ≠ x then 1 else 0)`. -/
theorem findCompressAux_amortized {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidRank F) :
    ∀ (fuel : Nat) (x : Fin n), n - F.rank x ≤ fuel →
      let res := findCompressAux F fuel x
      res.2.2.2 + forestPhi res.1 ≤
        forestPhi F + pathLevelCount F fuel x + 1 +
          (if F.rank x = 0 ∧ F.parent x ≠ x then 1 else 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hfuel
    have hlt := hV.rank_lt_n x
    omega
  | succ f ih =>
    intro x hfuel
    simp only [findCompressAux]
    by_cases hr : F.parent x = x
    · rw [if_pos hr]
      dsimp only
      omega
    · rw [if_neg hr]
      dsimp only
      have hrp := hV.rank_lt_parent x hr
      have hfp : n - F.rank (F.parent x) ≤ f := by omega
      have hih := ih (F.parent x) hfp
      dsimp only at hih
      -- Since `F.rank x < F.rank (F.parent x)`, `F.rank (F.parent x) ≥ 1`, so the rank-0 indicator for `parent x` is `0`!
      have hrp_ne0 : ¬ (F.rank (F.parent x) = 0 ∧ F.parent (F.parent x) ≠ F.parent x) := by
        intro ⟨h0, _⟩; omega
      rw [if_neg hrp_ne0, Nat.add_zero] at hih
      have hspec1 := findCompressAux_spec hV f (F.parent x) hfp
      dsimp only at hspec1
      cases hres1 : findCompressAux F f (F.parent x) with
      | mk F1 rest1 =>
        cases rest1 with
        | mk r rest2 =>
          cases rest2 with
          | mk wp steps1 =>
            rw [hres1] at hih hspec1
            dsimp only at hih hspec1
            rcases hspec1 with ⟨hV1, hrk1, hr_eq, _, _, hlow1, _, _⟩
            have hx_low := hlow1 x hrp
            let F2 : WForest G n := {
              parent := fun z => if z = x then r else F1.parent z
              weight := fun z => if z = x then NonAbelianGroup.mul (F.weight x) wp else F1.weight z
              rank   := F1.rank
            }
            have hupd : forestPhi F2 + nodePhi (alpha n) F1 x =
                        forestPhi F1 + nodePhi (alpha n) F2 x := by
              unfold forestPhi
              apply sum_map_update_fin (nodePhi (alpha n) F1) (nodePhi (alpha n) F2) x
              intro z hzx
              simp [nodePhi, F2, hzx]
            have hphi1_x : nodePhi (alpha n) F1 x = nodePhi (alpha n) F x := by
              unfold nodePhi
              rw [hx_low.1, hrk1]
            have hrk_r : F.rank (F.parent x) ≤ F.rank r := by
              rw [hr_eq]; exact rank_le_rank_root hV (F.parent x)
            have hr_ne_x : r ≠ x := fun h => by rw [h] at hrk_r; omega
            by_cases hrx0 : F.rank x = 0
            · have hphi2_x : nodePhi (alpha n) F2 x = 0 := by
                have hrk2_x : F2.rank x = 0 := by show F1.rank x = 0; rw [hrk1]; exact hrx0
                simp [nodePhi, hrk2_x]
              have hphi0_x : nodePhi (alpha n) F x = 0 := by simp [nodePhi, hrx0]
              have hphi_eq : forestPhi F2 = forestPhi F1 := by
                rw [hphi1_x, hphi0_x, hphi2_x] at hupd; omega
              have hcnt_eq : pathLevelCount F (f + 1) x = pathLevelCount F f (F.parent x) := by
                unfold pathLevelCount
                apply filter_length_congr
                intro lvl _
                simp only [pathHasLevel, hr, ↓reduceIte, hrx0]
                have hf0 : decide (1 ≤ 0 ∧ levelOf (alpha n) 0 (F.rank (F.parent x)) = lvl) = false :=
                  decide_eq_false (by intro h; omega)
                rw [hf0, Bool.false_or]
              have hind_x : (if F.rank x = 0 ∧ F.parent x ≠ x then 1 else 0) = 1 :=
                if_pos ⟨hrx0, hr⟩
              rw [hind_x, hcnt_eq]
              show steps1 + 1 + forestPhi F2 ≤ forestPhi F + pathLevelCount F f (F.parent x) + 1 + 1
              omega
            · have hrx_pos : 1 ≤ F.rank x := by omega
              have hind_x : (if F.rank x = 0 ∧ F.parent x ≠ x then 1 else 0) = 0 :=
                if_neg (fun h => hrx0 h.1)
              rw [hind_x, Nat.add_zero]
              have hphi2_eq : nodePhi (alpha n) F2 x = nonRootPhi (alpha n) (F.rank x) (F.rank r) := by
                have hnr2 : ¬ (F2.parent x = x ∨ F2.rank x = 0) := by
                  intro h
                  cases h with
                  | inl hp2 =>
                    have : r = x := by simpa [F2] using hp2
                    exact hr_ne_x this
                  | inr hr2 =>
                    have : F.rank x = 0 := by show F.rank x = 0; rw [← hrk1]; exact hr2
                    exact hrx0 this
                unfold nodePhi
                rw [if_neg hnr2]
                have hp2 : F2.parent x = r := by simp [F2]
                have hr2x : F2.rank x = F.rank x := by show F1.rank x = F.rank x; rw [hrk1]
                have hr2r : F2.rank r = F.rank r := by show F1.rank r = F.rank r; rw [hrk1]
                rw [hp2, hr2x, hr2r]
              have hphi0_eq : nodePhi (alpha n) F x = nonRootPhi (alpha n) (F.rank x) (F.rank (F.parent x)) := by
                have hnr0 : ¬ (F.parent x = x ∨ F.rank x = 0) := by
                  intro h; cases h with | inl h1 => exact hr h1 | inr h2 => exact hrx0 h2
                unfold nodePhi
                rw [if_neg hnr0]
              have hbd_r : F.rank r < ack (alpha n) (F.rank x) := rank_lt_ack_alpha hV hrx_pos r
              have hlvlX_lt : levelOf (alpha n) (F.rank x) (F.rank (F.parent x)) < alpha n :=
                levelOf_lt hrp (rank_lt_ack_alpha hV hrx_pos (F.parent x))
              cases hseen : pathHasLevel F f (F.parent x) (levelOf (alpha n) (F.rank x) (F.rank (F.parent x))) with
              | false =>
                have hmono : nonRootPhi (alpha n) (F.rank x) (F.rank r) ≤
                             nonRootPhi (alpha n) (F.rank x) (F.rank (F.parent x)) :=
                  nonRootPhi_mono hrx_pos hrp hrk_r hbd_r
                have hphi_le : forestPhi F2 ≤ forestPhi F1 := by
                  rw [hphi1_x, hphi0_eq, hphi2_eq] at hupd; omega
                have hcnt_inc : pathLevelCount F (f + 1) x = pathLevelCount F f (F.parent x) + 1 := by
                  unfold pathLevelCount
                  have hcongr :
                      ((List.range (alpha n)).filter (pathHasLevel F (f + 1) x)).length =
                      ((List.range (alpha n)).filter
                        (fun j => decide (j = levelOf (alpha n) (F.rank x) (F.rank (F.parent x))) ||
                                  pathHasLevel F f (F.parent x) j)).length := by
                    apply filter_length_congr
                    intro j _
                    simp only [pathHasLevel, hr, ↓reduceIte]
                    have hdec : decide (1 ≤ F.rank x ∧ levelOf (alpha n) (F.rank x) (F.rank (F.parent x)) = j) =
                                decide (j = levelOf (alpha n) (F.rank x) (F.rank (F.parent x))) := by
                      by_cases hjeq : j = levelOf (alpha n) (F.rank x) (F.rank (F.parent x))
                      · subst hjeq; simp [hrx_pos]
                      · have hne' : levelOf (alpha n) (F.rank x) (F.rank (F.parent x)) ≠ j := Ne.symm hjeq
                        simp [hjeq, hne']
                    rw [hdec]
                  rw [hcongr]
                  exact filter_range_add_one (alpha n) (pathHasLevel F f (F.parent x))
                    (levelOf (alpha n) (F.rank x) (F.rank (F.parent x))) hlvlX_lt hseen
                rw [hcnt_inc]
                show steps1 + 1 + forestPhi F2 ≤ forestPhi F + (pathLevelCount F f (F.parent x) + 1) + 1
                omega
              | true =>
                rcases pathHasLevel_witness hV f (F.parent x)
                    (levelOf (alpha n) (F.rank x) (F.rank (F.parent x))) hfp hseen with
                  ⟨y, hynr, hpy_le, _, hylvl, hyp_le_root⟩
                have ht_spec :
                    iterNat (ack (levelOf (alpha n) (F.rank x) (F.rank (F.parent x))))
                      (iterOf (levelOf (alpha n) (F.rank x) (F.rank (F.parent x))) (F.rank x) (F.rank (F.parent x)))
                      (F.rank x) ≤ F.rank (F.parent x) :=
                  iterOf_spec (by omega)
                have hstep1 := Nat.le_trans ht_spec hpy_le
                have hstep2 := ack_mono_j (levelOf (alpha n) (F.rank x) (F.rank (F.parent x))) hstep1
                have hstep3 :
                    ack (levelOf (alpha n) (F.rank x) (F.rank (F.parent x))) (F.rank y) ≤
                    F.rank (F.parent y) := by
                  rw [← hylvl]
                  exact levelOf_spec (hV.rank_lt_parent y hynr)
                have hstep4 : F.rank (F.parent y) ≤ F.rank r := by
                  rw [hr_eq]; exact hyp_le_root
                have hjump :
                    iterNat (ack (levelOf (alpha n) (F.rank x) (F.rank (F.parent x))))
                      (iterOf (levelOf (alpha n) (F.rank x) (F.rank (F.parent x))) (F.rank x) (F.rank (F.parent x)) + 1)
                      (F.rank x) ≤ F.rank r :=
                  Nat.le_trans hstep2 (Nat.le_trans hstep3 hstep4)
                have hdrop : nonRootPhi (alpha n) (F.rank x) (F.rank r) + 1 ≤
                             nonRootPhi (alpha n) (F.rank x) (F.rank (F.parent x)) :=
                  nonRootPhi_strict_drop hrx_pos hrp hrk_r hbd_r hjump
                have hphi_drop : forestPhi F2 + 1 ≤ forestPhi F1 := by
                  rw [hphi1_x, hphi0_eq, hphi2_eq] at hupd; omega
                have hcnt_le : pathLevelCount F f (F.parent x) ≤ pathLevelCount F (f + 1) x := by
                  unfold pathLevelCount
                  have hsub : ∀ (xs : List Nat),
                      (xs.filter (pathHasLevel F f (F.parent x))).length ≤
                      (xs.filter (pathHasLevel F (f + 1) x)).length := by
                    intro xs
                    induction xs with
                    | nil => exact Nat.le_refl 0
                    | cons a tl ihtl =>
                      simp only [List.filter_cons]
                      have hstep_a :
                          pathHasLevel F (f + 1) x a =
                          (decide (1 ≤ F.rank x ∧ levelOf (alpha n) (F.rank x) (F.rank (F.parent x)) = a) ||
                           pathHasLevel F f (F.parent x) a) := by
                        simp [pathHasLevel, hr]
                      rw [hstep_a]
                      cases hpa : pathHasLevel F f (F.parent x) a
                      · cases decide (1 ≤ F.rank x ∧ levelOf (alpha n) (F.rank x) (F.rank (F.parent x)) = a) <;>
                          simp <;> omega
                      · simp; omega
                  exact hsub (List.range (alpha n))
                show steps1 + 1 + forestPhi F2 ≤ forestPhi F + pathLevelCount F (f + 1) x + 1
                omega

/-- **Theorem 1.7 (Full $O(\alpha(n))$ Amortized Bound for `findCompress`):**
    For every valid non-abelian weighted forest `F` on `n` vertices and every `x : Fin n`:
      `steps + forestPhi F' ≤ forestPhi F + alpha n + 2`. -/
theorem findCompress_amortized_alpha {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F) (x : Fin n) :
    let res := findCompress F x
    res.2.2.2 + forestPhi res.1 ≤ forestPhi F + alpha n + 2 := by
  unfold findCompress
  have h := findCompressAux_amortized hV.toValidRank n x (Nat.sub_le _ _)
  have hcnt := pathLevelCount_le_alpha F n x
  have hind : (if F.rank x = 0 ∧ F.parent x ≠ x then 1 else 0) ≤ 1 := by
    split <;> omega
  dsimp only at h ⊢
  omega

/-- **Theorem 1.8 (Full $O(\alpha(n))$ Amortized Bound for `unionByRank`):**
    For every valid non-abelian weighted forest `F` on `n` vertices, any `y x : Fin n`, and any `delta : G`:
      `ValidWForest F'` AND `steps + forestPhi F' ≤ forestPhi F + 3 * alpha n + 5`. -/
theorem unionByRank_amortized_alpha {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F) (y x : Fin n) (delta : G) :
    let res := unionByRank F y x delta
    ValidWForest res.1 ∧
    res.2 + forestPhi res.1 ≤ forestPhi F + 3 * alpha n + 5 := by
  unfold unionByRank
  dsimp only
  have h1c := findCompress_correct hV x
  dsimp only at h1c
  have h1a := findCompress_amortized_alpha hV x
  dsimp only at h1a
  have h2c := findCompress_correct h1c.1 y
  dsimp only at h2c
  have h2a := findCompress_amortized_alpha h1c.1 y
  dsimp only at h2a
  by_cases heq : (findCompress F x).2.1 = (findCompress (findCompress F x).1 y).2.1
  · rw [if_pos heq]
    refine ⟨h2c.1, ?_⟩
    dsimp only
    omega
  · rw [if_neg heq]
    have hrx_root : (findCompress (findCompress F x).1 y).1.parent (findCompress F x).2.1 =
        (findCompress F x).2.1 := by
      have : rootOf (findCompress (findCompress F x).1 y).1 x = (findCompress F x).2.1 := by
        rw [h2c.2.2.2.1 x, h1c.2.2.2.1 x, h1c.2.1]
      rw [← this]
      exact rootOf_is_root h2c.1.toValidRank x
    have hry_root :
        (findCompress (findCompress F x).1 y).1.parent (findCompress (findCompress F x).1 y).2.1 =
        (findCompress (findCompress F x).1 y).2.1 := by
      have : rootOf (findCompress (findCompress F x).1 y).1 y =
          (findCompress (findCompress F x).1 y).2.1 := by
        rw [h2c.2.2.2.1 y, h2c.2.1]
      rw [← this]
      exact rootOf_is_root h2c.1.toValidRank y
    have hlinkV := (linkRoots_spec h2c.1 hrx_root hry_root heq
      (NonAbelianGroup.mul (NonAbelianGroup.inv (findCompress F x).2.2.1)
        (NonAbelianGroup.mul (NonAbelianGroup.inv delta)
          (findCompress (findCompress F x).1 y).2.2.1))).1
    have hlinkP := linkRoots_phi_le h2c.1 hrx_root hry_root
      (NonAbelianGroup.mul (NonAbelianGroup.inv (findCompress F x).2.2.1)
        (NonAbelianGroup.mul (NonAbelianGroup.inv delta)
          (findCompress (findCompress F x).1 y).2.2.1))
    refine ⟨hlinkV, ?_⟩
    dsimp only
    omega

/-- Monotonicity of `forestPhi` under `findHalve` (every path-halving step is potential-non-increasing). -/
theorem findHalveStep_phi_le {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidRank F) {x : Fin n} (hnr : F.parent x ≠ x) :
    forestPhi (findHalveStep F x).1 ≤ forestPhi F := by
  have hst := findHalveStep_preserves hV hnr
  have hupd : forestPhi (findHalveStep F x).1 + nodePhi (alpha n) F x =
              forestPhi F + nodePhi (alpha n) (findHalveStep F x).1 x := by
    unfold forestPhi
    apply sum_map_update_fin (nodePhi (alpha n) F) (nodePhi (alpha n) (findHalveStep F x).1) x
    intro z hzx
    simp [nodePhi, findHalveStep, hzx]
  have hle_x : nodePhi (alpha n) (findHalveStep F x).1 x ≤ nodePhi (alpha n) F x := by
    by_cases hr0 : F.rank x = 0
    · have hr0' : (findHalveStep F x).1.rank x = 0 := by show F.rank x = 0; exact hr0
      simp [nodePhi, hr0, hr0']
    · have hrpos : 1 ≤ F.rank x := by omega
      have hnr1 : (findHalveStep F x).1.parent x ≠ x := fun h => hnr ((hst.2.2.2.1 x).mp h)
      have hnot0 : ¬ (F.parent x = x ∨ F.rank x = 0) := by
        intro h; cases h with | inl h1 => exact hnr h1 | inr h2 => exact hr0 h2
      have hnot1 : ¬ ((findHalveStep F x).1.parent x = x ∨ (findHalveStep F x).1.rank x = 0) := by
        intro h; cases h with | inl h1 => exact hnr1 h1 | inr h2 => exact hr0 h2
      unfold nodePhi
      rw [if_neg hnot0, if_neg hnot1]
      have hp1 : (findHalveStep F x).1.parent x = F.parent (F.parent x) := by simp [findHalveStep]
      have hr1x : (findHalveStep F x).1.rank x = F.rank x := rfl
      have hr1p : (findHalveStep F x).1.rank ((findHalveStep F x).1.parent x) =
                  F.rank (F.parent (F.parent x)) := by rw [hp1]; rfl
      rw [hr1x, hr1p]
      have hrp : F.rank x < F.rank (F.parent x) := hV.rank_lt_parent x hnr
      have hgp_ge : F.rank (F.parent x) ≤ F.rank (F.parent (F.parent x)) := by
        by_cases hpr : F.parent (F.parent x) = F.parent x
        · rw [hpr]; exact Nat.le_refl _
        · exact Nat.le_of_lt (hV.rank_lt_parent (F.parent x) hpr)
      have hbd : F.rank (F.parent (F.parent x)) < ack (alpha n) (F.rank x) :=
        rank_lt_ack_alpha hV hrpos (F.parent (F.parent x))
      exact nonRootPhi_mono hrpos hrp hgp_ge hbd
  omega

theorem findHalve_phi_le {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F) (x : Fin n) :
    forestPhi (findHalve F x).1 ≤ forestPhi F := by
  have haux : ∀ (fuel : Nat) (F0 : WForest G n), ValidRank F0 → ∀ y : Fin n,
      n - F0.rank y ≤ fuel → forestPhi (findHalveAux F0 fuel y).1 ≤ forestPhi F0 := by
    intro fuel
    induction fuel with
    | zero =>
      intro F0 hV0 y hfuel; have := hV0.rank_lt_n y; omega
    | succ f ih =>
      intro F0 hV0 y hfuel
      simp only [findHalveAux]
      by_cases hr : F0.parent y = y
      · rw [if_pos hr]; exact Nat.le_refl _
      · rw [if_neg hr]
        have hst := findHalveStep_preserves hV0 hr
        have hstep_le := findHalveStep_phi_le hV0 hr
        have hfgp : n - (findHalveStep F0 y).1.rank (findHalveStep F0 y).2.1 ≤ f := by
          rw [hst.2.1]; have := hst.2.2.1; omega
        have hih := ih (findHalveStep F0 y).1 hst.1 (findHalveStep F0 y).2.1 hfgp
        exact Nat.le_trans hih hstep_le
  exact haux n F hV.toValidRank x (Nat.sub_le _ _)

/-- Sequence of operations on a non-abelian group-weighted Union-Find forest. -/
inductive UFOp (G : Type) (n : Nat) where
  | find (x : Fin n)
  | union (y x : Fin n) (delta : G)

/-- Execute a sequence of `UFOp`s with full path compression and union-by-rank,
    returning `(finalForest, totalSteps)`. -/
def execUFTrace {G : Type} [NonAbelianGroup G] {n : Nat} :
    WForest G n → List (UFOp G n) → WForest G n × Nat
  | F, [] => (F, 0)
  | F, .find x :: rest =>
    let res := findCompress F x
    let tail := execUFTrace res.1 rest
    (tail.1, res.2.2.2 + tail.2)
  | F, .union y x delta :: rest =>
    let res := unionByRank F y x delta
    let tail := execUFTrace res.1 rest
    (tail.1, res.2 + tail.2)

theorem execUFTrace_telescope {G : Type} [NonAbelianGroup G] {n : Nat}
    (ops : List (UFOp G n)) :
    ∀ (F : WForest G n), ValidWForest F →
      let res := execUFTrace F ops
      ValidWForest res.1 ∧
      res.2 + forestPhi res.1 ≤ forestPhi F + ops.length * (3 * alpha n + 5) := by
  induction ops with
  | nil =>
    intro F hV
    exact ⟨hV, by simp [execUFTrace]⟩
  | cons op rest ih =>
    intro F hV
    cases op with
    | find x =>
      simp only [execUFTrace, List.length_cons]
      have hc := findCompress_correct hV x
      have ha := findCompress_amortized_alpha hV x
      have htail := ih (findCompress F x).1 hc.1
      dsimp only at hc ha htail ⊢
      refine ⟨htail.1, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | union y x delta =>
      simp only [execUFTrace, List.length_cons]
      have ha := unionByRank_amortized_alpha hV y x delta
      have htail := ih (unionByRank F y x delta).1 ha.1
      dsimp only at ha htail ⊢
      refine ⟨htail.1, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Theorem 1.9 (Full $O(m \cdot \alpha(n))$ Amortized Bound for Non-Abelian Group-Weighted Union-Find):**
    Starting from the singleton forest `initForest G n` over ANY non-abelian group `G` (including
    Thompson's group $F$), ANY sequence `ops` of `m` `findCompress` and `unionByRank` operations
    preserves `ValidWForest` (and `rank x ≤ Nat.log2 n`) and finishes in total deterministic steps:
      `totalSteps ≤ m * (3 * alpha n + 5)`. -/
theorem uf_amortized_alpha_bound {G : Type} [NonAbelianGroup G] (n : Nat)
    (ops : List (UFOp G n)) :
    let res := execUFTrace (initForest G n) ops
    ValidWForest res.1 ∧
    (∀ x : Fin n, res.1.rank x ≤ Nat.log2 n) ∧
    res.2 ≤ ops.length * (3 * alpha n + 5) := by
  have htel := execUFTrace_telescope ops (initForest G n) (initForest_valid G n)
  dsimp only at htel ⊢
  rw [forestPhi_init G n, Nat.zero_add] at htel
  refine ⟨htel.1, fun x => validWForest_rank_le_log2 htel.1 x, by omega⟩

/-! ============================================================================
    PART 2 — The Sharing Obstruction (`rc > 1`) & Single-Owner (`rc == 1`) /
             Monotonic Global `OnceLock` Rescue
    ============================================================================ -/

/-! ### 2.1 Standalone `Init`-only Finite Distinct-Count Lemma (`nodup_subset_length_le`) -/

theorem length_erase_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ (l : List α), a ∈ l → (l.erase a).length + 1 = l.length
  | [], h => by cases h
  | x :: tl, h => by
    simp only [List.erase_cons]
    cases hxa : (x == a)
    · have hne : x ≠ a := by intro heq; subst heq; simp at hxa
      have hmem : a ∈ tl := by
        cases h with
        | head => exact absurd rfl hne
        | tail _ ht => exact ht
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have ih := length_erase_of_mem a tl hmem
      omega
    · simp only [↓reduceIte, List.length_cons]

theorem mem_erase_of_ne {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ (l : List α), x ∈ l → x ∈ l.erase a
  | [], h => by cases h
  | y :: tl, h => by
    simp only [List.erase_cons]
    cases hya : (y == a)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h with
      | head => exact List.mem_cons_self ..
      | tail _ ht => exact List.mem_cons_of_mem y (mem_erase_of_ne hne tl ht)
    · have hy_eq : y = a := eq_of_beq hya
      simp only [↓reduceIte]
      cases h with
      | head => exact absurd hy_eq hne
      | tail _ ht => exact ht

/-- Standalone pigeonhole / cardinality bound: any `Nodup` list whose elements all lie in `U`
    has length `≤ U.length`. -/
theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, l2, hnd, hsub => by
    have hpair := List.nodup_cons.mp hnd
    have ha_not := hpair.1
    have hnd_tl := hpair.2
    have ha_in : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ tl, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => ha_not (heq ▸ hx)
      exact mem_erase_of_ne hne l2 (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_subset_length_le tl (l2.erase a) hnd_tl hsub'
    have hlen := length_erase_of_mem a l2 ha_in
    simp only [List.length_cons]
    omega

/-! ### 2.2 Constructive Valid Union-by-Rank `binomialForest G k` (Depth $k = \log_2 n$) -/

/-- Index of the unique root `2^k - 1` in `binomialForest G k`. -/
def binomRoot (k : Nat) : Fin (2 ^ k) :=
  ⟨2 ^ k - 1, by
    have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    omega⟩

/-- Index of the deepest leaf `0` in `binomialForest G k`. -/
def binomLeaf (k : Nat) : Fin (2 ^ k) :=
  ⟨0, Nat.pow_pos (by decide : 0 < 2)⟩

/-- Constructive valid union-by-rank binomial tree forest on `2^k` vertices:
    built inductively by linking two disjoint rank-`k` copies (equal-rank union),
    so `binomRoot k` has rank `k`, `componentSize = 2^k`, and `binomLeaf k` lies
    at exact depth `k = Nat.log2 (2^k)` from `binomRoot k`! -/
def binomialForest (G : Type) [NonAbelianGroup G] : (k : Nat) → WForest G (2 ^ k)
  | 0 => initForest G 1
  | k + 1 =>
    let F := binomialForest G k
    let m := 2 ^ k
    have hm_pos : 1 ≤ m := Nat.pow_pos (by decide : 0 < 2)
    have h2m : 2 ^ (k + 1) = m + m := by rw [Nat.pow_succ, Nat.mul_two]
    { parent := fun z =>
        if hlt : z.val < m then
          if z.val = m - 1 then
            ⟨2 ^ (k + 1) - 1, by omega⟩
          else
            let p := F.parent ⟨z.val, hlt⟩
            ⟨p.val, by omega⟩
        else
          let j : Fin m := ⟨z.val - m, by omega⟩
          let p := F.parent j
          ⟨m + p.val, by omega⟩
      weight := fun _ => NonAbelianGroup.one
      rank := fun z =>
        if hlt : z.val < m then
          F.rank ⟨z.val, hlt⟩
        else
          if z.val = 2 ^ (k + 1) - 1 then
            k + 1
          else
            F.rank ⟨z.val - m, by omega⟩ }

theorem nat_log2_two_pow (k : Nat) : Nat.log2 (2 ^ k) = k := by
  have h1 : k ≤ Nat.log2 (2 ^ k) := nat_le_log2_of_pow_le (Nat.le_refl (2 ^ k))
  have h2 : Nat.log2 (2 ^ k) < k + 1 := by
    have hne : 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))
    by_cases hlt : k + 1 ≤ Nat.log2 (2 ^ k)
    · have hpow : 2 ^ (k + 1) ≤ 2 ^ k := (Nat.le_log2 hne).mp hlt
      rw [Nat.pow_succ, Nat.mul_two] at hpow
      have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
      omega
    · omega
  omega

/-- Full structural specification of `binomialForest G k`:
    1. `ValidRank`,
    2. Unique root is `binomRoot k` of rank `k`,
    3. Every node `z` has `rootOf z = binomRoot k` (hence `componentSize (binomRoot k) = 2^k`),
    4. `findCompress` starting at `binomLeaf k` takes **EXACTLY `k + 1` steps**! -/
theorem binomialForest_spec (G : Type) [NonAbelianGroup G] (k : Nat) :
    let F := binomialForest G k
    ValidWForest F ∧
    F.parent (binomRoot k) = binomRoot k ∧
    F.rank (binomRoot k) = k ∧
    (∀ z : Fin (2 ^ k), F.parent z = z → z = binomRoot k) ∧
    (∀ z : Fin (2 ^ k), rootOf F z = binomRoot k) ∧
    (findCompress F (binomLeaf k)).2.2.2 = k + 1 := by
  induction k with
  | zero =>
    have hV := initForest_valid G 1
    refine ⟨hV, rfl, rfl, ?_, ?_, ?_⟩
    · intro z _
      apply Fin.ext
      have hz := z.isLt
      simp only [binomRoot]
      omega
    · intro z
      have hz : z = binomRoot 0 := by
        apply Fin.ext; have := z.isLt; simp only [binomRoot]; omega
      subst hz
      exact rootOf_root hV.toValidRank rfl
    · unfold findCompress findCompressAux
      simp [binomialForest, initForest]
  | succ k ih =>
    rcases ih with ⟨hVk, hroot_k, hrk_k, huniq_k, hall_k, hsteps_k⟩
    have hm_pos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    have h2m : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    have hrk_root' : (binomialForest G (k + 1)).rank (binomRoot (k + 1)) = k + 1 := by
      have hnot : ¬ (2 ^ (k + 1) - 1 < 2 ^ k) := by omega
      simp [binomialForest, binomRoot, hnot]
    have hp_root' : (binomialForest G (k + 1)).parent (binomRoot (k + 1)) = binomRoot (k + 1) := by
      have hnot : ¬ (2 ^ (k + 1) - 1 < 2 ^ k) := by omega
      apply Fin.ext
      simp only [binomialForest, binomRoot, hnot, ↓reduceDIte]
      have hsub : 2 ^ (k + 1) - 1 - 2 ^ k = 2 ^ k - 1 := by omega
      have hfin : (⟨2 ^ (k + 1) - 1 - 2 ^ k, by omega⟩ : Fin (2 ^ k)) = binomRoot k :=
        Fin.ext hsub
      have hpk : ((binomialForest G k).parent ⟨2 ^ (k + 1) - 1 - 2 ^ k, by omega⟩).val = 2 ^ k - 1 := by
        rw [hfin, hroot_k]; rfl
      rw [hpk]
      omega
    have hrk_lt_k : ∀ (j : Fin (2 ^ k)), (binomialForest G k).rank j ≤ k := by
      intro j
      have h1 := rank_le_rank_root hVk.toValidRank j
      rw [hall_k j, hrk_k] at h1
      exact h1
    have hrk_lt_strict : ∀ (j : Fin (2 ^ k)), j.val ≠ 2 ^ k - 1 → (binomialForest G k).rank j < k := by
      intro j hne
      have hnr : (binomialForest G k).parent j ≠ j := by
        intro hr
        have heq := huniq_k j hr
        exact hne (congrArg Fin.val heq)
      have h1 := rank_lt_rank_root_of_nonroot hVk.toValidRank hnr
      rw [hall_k j, hrk_k] at h1
      exact h1
    have hVR' : ValidRank (binomialForest G (k + 1)) := {
      root_weight := fun _ _ => rfl
      rank_lt_parent := by
        intro z hznr
        by_cases hlt : z.val < 2 ^ k
        · by_cases hm1 : z.val = 2 ^ k - 1
          · have hpz : (binomialForest G (k + 1)).parent z = binomRoot (k + 1) := by
              apply Fin.ext
              simp only [binomialForest, binomRoot]
              rw [dif_pos hlt, if_pos hm1]
            have hrz : (binomialForest G (k + 1)).rank z = k := by
              simp only [binomialForest]
              rw [dif_pos hlt]
              have hfin : (⟨z.val, hlt⟩ : Fin (2 ^ k)) = binomRoot k := Fin.ext hm1
              rw [hfin]; exact hrk_k
            rw [hpz, hrk_root', hrz]; omega
          · have hnrk : (binomialForest G k).parent ⟨z.val, hlt⟩ ≠ ⟨z.val, hlt⟩ := by
              intro hr
              exact hm1 (congrArg Fin.val (huniq_k ⟨z.val, hlt⟩ hr))
            have hpz_eq : (binomialForest G (k + 1)).parent z =
                ⟨((binomialForest G k).parent ⟨z.val, hlt⟩).val,
                 Nat.lt_trans ((binomialForest G k).parent ⟨z.val, hlt⟩).isLt (by omega)⟩ := by
              apply Fin.ext
              simp only [binomialForest]
              rw [dif_pos hlt, if_neg hm1]
            have hrz : (binomialForest G (k + 1)).rank z = (binomialForest G k).rank ⟨z.val, hlt⟩ := by
              simp only [binomialForest]; rw [dif_pos hlt]
            have hrp : (binomialForest G (k + 1)).rank ((binomialForest G (k + 1)).parent z) =
                (binomialForest G k).rank ((binomialForest G k).parent ⟨z.val, hlt⟩) := by
              rw [hpz_eq]
              have hp_lt := ((binomialForest G k).parent ⟨z.val, hlt⟩).isLt
              simp only [binomialForest]
              rw [dif_pos hp_lt]
            rw [hrz, hrp]
            exact hVk.toValidRank.rank_lt_parent ⟨z.val, hlt⟩ hnrk
        · have hz_ne_top : z.val ≠ 2 ^ (k + 1) - 1 := by
            intro heq
            have : z = binomRoot (k + 1) := Fin.ext heq
            subst this; exact hznr hp_root'
          have hj_ne : z.val - 2 ^ k ≠ 2 ^ k - 1 := by omega
          have hnrk : (binomialForest G k).parent ⟨z.val - 2 ^ k, by omega⟩ ≠
              ⟨z.val - 2 ^ k, by omega⟩ := by
            intro hr
            exact hj_ne (congrArg Fin.val (huniq_k ⟨z.val - 2 ^ k, by omega⟩ hr))
          have hpz_eq : (binomialForest G (k + 1)).parent z =
              ⟨2 ^ k + ((binomialForest G k).parent ⟨z.val - 2 ^ k, by omega⟩).val,
               by have := ((binomialForest G k).parent ⟨z.val - 2 ^ k, by omega⟩).isLt; omega⟩ := by
            apply Fin.ext
            simp only [binomialForest]; rw [dif_neg hlt]
          have hrz : (binomialForest G (k + 1)).rank z =
              (binomialForest G k).rank ⟨z.val - 2 ^ k, by omega⟩ := by
            simp only [binomialForest]; rw [dif_neg hlt, if_neg hz_ne_top]
          rw [hrz, hpz_eq]
          have hpz_not : ¬ (2 ^ k + ((binomialForest G k).parent ⟨z.val - 2 ^ k, by omega⟩).val < 2 ^ k) := by
            omega
          simp only [binomialForest]
          rw [dif_neg hpz_not]
          by_cases htop : 2 ^ k + ((binomialForest G k).parent ⟨z.val - 2 ^ k, by omega⟩).val = 2 ^ (k + 1) - 1
          · rw [if_pos htop]
            have := hrk_lt_strict ⟨z.val - 2 ^ k, by omega⟩ hj_ne
            omega
          · rw [if_neg htop]
            have hsub : 2 ^ k + ((binomialForest G k).parent ⟨z.val - 2 ^ k, by omega⟩).val - 2 ^ k =
                ((binomialForest G k).parent ⟨z.val - 2 ^ k, by omega⟩).val := by omega
            have hfin : (⟨2 ^ k + ((binomialForest G k).parent ⟨z.val - 2 ^ k, by omega⟩).val - 2 ^ k,
                          by have := ((binomialForest G k).parent ⟨z.val - 2 ^ k, by omega⟩).isLt; omega⟩ : Fin (2 ^ k)) =
                (binomialForest G k).parent ⟨z.val - 2 ^ k, by omega⟩ :=
              Fin.ext hsub
            rw [hfin]
            exact hVk.toValidRank.rank_lt_parent ⟨z.val - 2 ^ k, by omega⟩ hnrk
      rank_lt_n := by
        intro z
        have hlt2 := nat_lt_two_pow (k + 1)
        by_cases hlt : z.val < 2 ^ k
        · simp only [binomialForest]; rw [dif_pos hlt]
          have := hrk_lt_k ⟨z.val, hlt⟩; omega
        · simp only [binomialForest]; rw [dif_neg hlt]
          by_cases htop : z.val = 2 ^ (k + 1) - 1
          · rw [if_pos htop]; exact hlt2
          · rw [if_neg htop]; have := hrk_lt_k ⟨z.val - 2 ^ k, by omega⟩; omega
    }
    have huniq' : ∀ z : Fin (2 ^ (k + 1)), (binomialForest G (k + 1)).parent z = z → z = binomRoot (k + 1) := by
      intro z hz
      by_cases hlt : z.val < 2 ^ k
      · by_cases hm1 : z.val = 2 ^ k - 1
        · have hv := congrArg Fin.val hz
          simp only [binomialForest] at hv
          rw [dif_pos hlt, if_pos hm1] at hv
          dsimp only at hv
          omega
        · have hv := congrArg Fin.val hz
          simp only [binomialForest] at hv
          rw [dif_pos hlt, if_neg hm1] at hv
          dsimp only at hv
          have hrk : (binomialForest G k).parent ⟨z.val, hlt⟩ = ⟨z.val, hlt⟩ := Fin.ext hv
          have := huniq_k ⟨z.val, hlt⟩ hrk
          exact absurd (congrArg Fin.val this) hm1
      · have hv := congrArg Fin.val hz
        simp only [binomialForest] at hv
        rw [dif_neg hlt] at hv
        dsimp only at hv
        have hrk : (binomialForest G k).parent ⟨z.val - 2 ^ k, by omega⟩ =
            ⟨z.val - 2 ^ k, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hrootj := congrArg Fin.val (huniq_k ⟨z.val - 2 ^ k, by omega⟩ hrk)
        simp only [binomRoot] at hrootj
        exact Fin.ext (by simp only [binomRoot]; omega)
    have hall' : ∀ z : Fin (2 ^ (k + 1)), rootOf (binomialForest G (k + 1)) z = binomRoot (k + 1) :=
      fun z => huniq' (rootOf (binomialForest G (k + 1)) z) (rootOf_is_root hVR' z)
    have hVF' : ValidWForest (binomialForest G (k + 1)) := by
      refine ⟨hVR', ?_⟩
      intro r hr
      have hr_eq := huniq' r hr
      subst hr_eq
      rw [hrk_root']
      have hcs : componentSize (binomialForest G (k + 1)) (binomRoot (k + 1)) = 2 ^ (k + 1) := by
        unfold componentSize
        have hall_true :
            (List.finRange (2 ^ (k + 1))).filter
              (fun z => decide (rootOf (binomialForest G (k + 1)) z = binomRoot (k + 1))) =
            List.finRange (2 ^ (k + 1)) := by
          rw [List.filter_eq_self]
          intro z _; simp [hall' z]
        rw [hall_true, List.length_finRange]
      rw [hcs]
      exact Nat.le_refl _
    have hsteps_shift : ∀ (fuel : Nat) (x : Fin (2 ^ k)), 2 ^ k - (binomialForest G k).rank x ≤ fuel →
        (findCompressAux (binomialForest G (k + 1)) (fuel + 1) ⟨x.val, by omega⟩).2.2.2 =
        (findCompressAux (binomialForest G k) fuel x).2.2.2 + 1 := by
      intro fuel
      induction fuel with
      | zero =>
        intro x hf; have := hVk.toValidRank.rank_lt_n x; omega
      | succ f ihf =>
        intro x hf
        by_cases hxr : (binomialForest G k).parent x = x
        · have hx_val : x.val = 2 ^ k - 1 := congrArg Fin.val (huniq_k x hxr)
          have hnr' : (binomialForest G (k + 1)).parent ⟨x.val, by omega⟩ ≠ ⟨x.val, by omega⟩ := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [binomialForest] at hv
            rw [dif_pos x.isLt, if_pos hx_val] at hv
            dsimp only at hv
            omega
          have hp' : (binomialForest G (k + 1)).parent ⟨x.val, by omega⟩ = binomRoot (k + 1) := by
            apply Fin.ext
            simp only [binomialForest, binomRoot]
            rw [dif_pos x.isLt, if_pos hx_val]
          have hlhs : (findCompressAux (binomialForest G (k + 1)) (f + 1 + 1) ⟨x.val, by omega⟩).2.2.2 =
              (findCompressAux (binomialForest G (k + 1)) (f + 1) (binomRoot (k + 1))).2.2.2 + 1 := by
            conv => lhs; unfold findCompressAux
            rw [if_neg hnr', hp']
          have hrhs : (findCompressAux (binomialForest G k) (f + 1) x).2.2.2 = 1 := by
            unfold findCompressAux; rw [if_pos hxr]
          have hbase : (findCompressAux (binomialForest G (k + 1)) (f + 1) (binomRoot (k + 1))).2.2.2 = 1 := by
            unfold findCompressAux; rw [if_pos hp_root']
          rw [hlhs, hrhs, hbase]
        · have hx_ne : x.val ≠ 2 ^ k - 1 := by
            intro heq
            have hfin : x = binomRoot k := Fin.ext heq
            rw [hfin] at hxr; exact hxr hroot_k
          have hnr' : (binomialForest G (k + 1)).parent ⟨x.val, by omega⟩ ≠ ⟨x.val, by omega⟩ := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [binomialForest] at hv
            rw [dif_pos x.isLt, if_neg hx_ne] at hv
            dsimp only at hv
            exact hxr (Fin.ext hv)
          have hp' : (binomialForest G (k + 1)).parent ⟨x.val, by omega⟩ =
              ⟨((binomialForest G k).parent x).val, by omega⟩ := by
            apply Fin.ext
            simp only [binomialForest]
            rw [dif_pos x.isLt, if_neg hx_ne]
          have hlhs : (findCompressAux (binomialForest G (k + 1)) (f + 1 + 1) ⟨x.val, by omega⟩).2.2.2 =
              (findCompressAux (binomialForest G (k + 1)) (f + 1) ⟨((binomialForest G k).parent x).val, by omega⟩).2.2.2 + 1 := by
            conv => lhs; unfold findCompressAux
            rw [if_neg hnr', hp']
          have hrhs : (findCompressAux (binomialForest G k) (f + 1) x).2.2.2 =
              (findCompressAux (binomialForest G k) f ((binomialForest G k).parent x)).2.2.2 + 1 := by
            conv => lhs; unfold findCompressAux
            rw [if_neg hxr]
          have hrp := hVk.toValidRank.rank_lt_parent x hxr
          have hrec := ihf ((binomialForest G k).parent x) (by omega)
          rw [hlhs, hrhs, hrec]
    have hsteps_F_indep : ∀ (f1 f2 : Nat) (x : Fin (2 ^ k)),
        2 ^ k - (binomialForest G k).rank x ≤ f1 → 2 ^ k - (binomialForest G k).rank x ≤ f2 →
        (findCompressAux (binomialForest G k) f1 x).2.2.2 =
        (findCompressAux (binomialForest G k) f2 x).2.2.2 := by
      intro f1
      induction f1 with
      | zero => intro f2 x h1 _; have := hVk.toValidRank.rank_lt_n x; omega
      | succ f1 ih1 =>
        intro f2 x h1 h2
        cases f2 with
        | zero => have := hVk.toValidRank.rank_lt_n x; omega
        | succ f2 =>
          simp only [findCompressAux]
          by_cases hr : (binomialForest G k).parent x = x
          · rw [if_pos hr, if_pos hr]
          · rw [if_neg hr, if_neg hr]
            dsimp only
            have hrp := hVk.toValidRank.rank_lt_parent x hr
            have hrec := ih1 f2 ((binomialForest G k).parent x) (by omega) (by omega)
            rw [hrec]
    have hsteps' : (findCompress (binomialForest G (k + 1)) (binomLeaf (k + 1))).2.2.2 = (k + 1) + 1 := by
      unfold findCompress
      have hf_ge : 2 ^ k - (binomialForest G k).rank (binomLeaf k) ≤ 2 ^ (k + 1) - 1 := by omega
      have h1 := hsteps_shift (2 ^ (k + 1) - 1) (binomLeaf k) hf_ge
      have h2m1 : 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) := by omega
      rw [h2m1] at h1
      have hleaf_eq : (⟨(binomLeaf k).val, by omega⟩ : Fin (2 ^ (k + 1))) = binomLeaf (k + 1) := rfl
      rw [hleaf_eq] at h1
      have hf_eq := hsteps_F_indep (2 ^ (k + 1) - 1) (2 ^ k) (binomLeaf k) hf_ge (Nat.sub_le _ _)
      rw [h1, hf_eq]
      unfold findCompress at hsteps_k
      rw [hsteps_k]
    exact ⟨hVF', hp_root', hrk_root', huniq', hall', hsteps'⟩

/-! ### 2.3 Persistent Rollback / Copy-on-Write Sharing Obstruction (`rc > 1`) vs. `rc == 1` -/

/-- Under persistent copy-on-write / rollback sharing (`rc > 1`), each reader queries the
    shared immutable snapshot `F_snap` without mutating it in place. -/
def execSharedRollback {G : Type} [NonAbelianGroup G] {n : Nat}
    (F_snap : WForest G n) : List (Fin n) → Nat
  | [] => 0
  | q :: rest => (findCompress F_snap q).2.2.2 + execSharedRollback F_snap rest

/-- Under single-owner (`rc == 1`) in-place mutation, each `findCompress` updates the forest
    before the next query runs. -/
def execSingleOwnerFinds {G : Type} [NonAbelianGroup G] {n : Nat} :
    WForest G n → List (Fin n) → WForest G n × Nat
  | F, [] => (F, 0)
  | F, q :: rest =>
    let res := findCompress F q
    let tail := execSingleOwnerFinds res.1 rest
    (tail.1, res.2.2.2 + tail.2)

/-- **Theorem 2.1 (Exact Rollback Sharing Obstruction on Legal Union-by-Rank Forest):**
    On the legal union-by-rank forest `binomialForest G k` ($n = 2^k$, $\log_2 n = k$),
    `m` repeated queries on `binomLeaf k` under persistent sharing (`rc > 1`) incur exact work:
      `execSharedRollback (binomialForest G k) (List.replicate m (binomLeaf k)) = m * (Nat.log2 n + 1)`. -/
theorem sharing_obstruction_rollback_exact (G : Type) [NonAbelianGroup G] (k m : Nat) :
    let F := binomialForest G k
    ValidWForest F ∧
    execSharedRollback F (List.replicate m (binomLeaf k)) = m * (Nat.log2 (2 ^ k) + 1) := by
  have hspec := binomialForest_spec G k
  dsimp only at hspec
  refine ⟨hspec.1, ?_⟩
  rw [nat_log2_two_pow k]
  induction m with
  | zero => simp [execSharedRollback]
  | succ m ih =>
    simp only [List.replicate_succ, execSharedRollback, hspec.2.2.2.2.2, ih, Nat.succ_mul]
    omega

/-- Helper arithmetic: `C * (C + 4) ≤ 2 ^ (C + 2)` for all `C : Nat`. -/
theorem quadratic_le_two_pow (C : Nat) : C * (C + 4) ≤ 2 ^ (C + 2) := by
  induction C with
  | zero => decide
  | succ C ih =>
    cases C with
    | zero => decide
    | succ C' =>
      cases C' with
      | zero => decide
      | succ C'' =>
        have hstep : (C'' + 3) * (C'' + 7) ≤ 2 * ((C'' + 2) * (C'' + 6)) := by
          have h1 : (C'' + 3) * (C'' + 7) = C'' * C'' + 10 * C'' + 21 := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          have h2 : 2 * ((C'' + 2) * (C'' + 6)) = 2 * (C'' * C'') + 16 * C'' + 24 := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          omega
        have hpow : 2 ^ (C'' + 1 + 1 + 1 + 2) = 2 * 2 ^ (C'' + 1 + 1 + 2) := by
          have : C'' + 1 + 1 + 1 + 2 = (C'' + 1 + 1 + 2) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        have h1 : (C'' + 1 + 1 + 1) * (C'' + 1 + 1 + 1 + 4) = (C'' + 3) * (C'' + 7) := by rfl
        have h2 : (C'' + 1 + 1) * (C'' + 1 + 1 + 4) = (C'' + 2) * (C'' + 6) := by rfl
        rw [h2] at ih
        rw [hpow, h1]
        omega

/-- **Theorem 2.2 (Strict Asymptotic Separation — Persistent Sharing Breaks $O(m \cdot \alpha(n))$):**
    For EVERY constant `C : Nat`, there exists `k : Nat` and a valid union-by-rank forest `F`
    on `n = 2 ^ k` vertices such that for EVERY `m ≥ 1`, persistent rollback sharing (`rc > 1`)
    strictly exceeds `m * (C * (alpha n + 1))`! -/
theorem sharing_obstruction_breaks_alpha (G : Type) [NonAbelianGroup G] (C : Nat) :
    ∃ (k : Nat),
      let n := 2 ^ k
      let F := binomialForest G k
      ValidWForest F ∧
      ∀ (m : Nat), 1 ≤ m →
        m * (C * (alpha n + 1)) < execSharedRollback F (List.replicate m (binomLeaf k)) := by
  let k := ack (C + 2) 1
  refine ⟨k, ?_, ?_⟩
  · exact (binomialForest_spec G k).1
  · intro m hm
    have hcost := (sharing_obstruction_rollback_exact G k m).2
    rw [hcost, nat_log2_two_pow k]
    -- Show `alpha (2 ^ k) ≤ C + 3`
    have h2k_le : 2 ^ k ≤ ack (C + 3) 1 := by
      have h1 : 2 ^ k ≤ ack 2 k := by
        rw [ack_two_eq_formula]
        have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h3 : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
        rw [h2] at h3 ⊢
        rw [Nat.mul_one] at h3
        omega
      have h2 : ack 2 k ≤ ack (C + 2) k := ack_mono_k (by omega : 2 ≤ C + 2) k
      have h3 : ack (C + 2) k = ack (C + 3) 1 := by
        change ack (C + 2) (ack (C + 2) 1) = ack (C + 3) 1
        conv => rhs; unfold ack; simp only [iterNat]
      omega
    have halpha_le : alpha (2 ^ k) ≤ C + 3 := alpha_le_of_le_ack h2k_le
    have hk_gt : 2 ^ (C + 2) < k := two_pow_lt_ack_one (C + 2)
    have hquad : C * (C + 4) ≤ 2 ^ (C + 2) := quadratic_le_two_pow C
    have hper : C * (alpha (2 ^ k) + 1) < k + 1 := by
      have : C * (alpha (2 ^ k) + 1) ≤ C * (C + 4) := Nat.mul_le_mul_left C (by omega)
      omega
    have hmul : m * (C * (alpha (2 ^ k) + 1)) + m ≤ m * (k + 1) := by
      have : m * (C * (alpha (2 ^ k) + 1) + 1) ≤ m * (k + 1) := Nat.mul_le_mul_left m (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    omega

/-- After one `findCompress F x`, `x` points directly to `rootOf F x`, so any subsequent
    `findCompress` on `x` takes at most `2` steps AND leaves the forest unchanged! -/
theorem findCompress_parent_eq_root {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidRank F) (x : Fin n) :
    (findCompress F x).1.parent x = rootOf F x := by
  have haux : ∀ (fuel : Nat) (y : Fin n), n - F.rank y ≤ fuel →
      (findCompressAux F fuel y).1.parent y = rootOf F y := by
    intro fuel
    induction fuel with
    | zero => intro y hf; have := hV.rank_lt_n y; omega
    | succ f _ =>
      intro y hf
      simp only [findCompressAux]
      by_cases hr : F.parent y = y
      · rw [if_pos hr]; exact hr.trans (rootOf_root hV hr).symm
      · rw [if_neg hr]
        dsimp only
        simp only [↓reduceIte]
        have hrp := hV.rank_lt_parent y hr
        have hspec := findCompressAux_spec hV f (F.parent y) (by omega)
        rw [hspec.2.2.1, rootOf_nonroot hV hr]
  exact haux n x (Nat.sub_le _ _)

theorem findCompress_steps_le_two_of_direct {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidRank F) {x : Fin n}
    (hdir : F.parent (F.parent x) = F.parent x) :
    (findCompress F x).2.2.2 ≤ 2 ∧
    (findCompress F x).1.parent ((findCompress F x).1.parent x) = (findCompress F x).1.parent x := by
  have haux : ∀ (fuel : Nat), 2 ≤ fuel → (findCompressAux F fuel x).2.2.2 ≤ 2 := by
    intro fuel h2
    cases fuel with
    | zero => omega
    | succ f1 =>
      simp only [findCompressAux]
      by_cases hr : F.parent x = x
      · rw [if_pos hr]; dsimp only; omega
      · rw [if_neg hr]
        cases f1 with
        | zero => omega
        | succ f2 =>
          simp only [findCompressAux, hdir, ↓reduceIte]
          omega
  have hsteps : (findCompress F x).2.2.2 ≤ 2 := by
    unfold findCompress
    by_cases h2 : 2 ≤ n
    · exact haux n h2
    · have hlt := hV.rank_lt_n x
      have hn1 : n = 1 := by omega
      have hr : F.parent x = x := by
        by_cases h : F.parent x = x
        · exact h
        · have := hV.rank_lt_parent x h
          have := hV.rank_lt_n (F.parent x)
          omega
      have hroot_steps : ∀ fuel, (findCompressAux F fuel x).2.2.2 = 1 := by
        intro fuel
        cases fuel with
        | zero => rfl
        | succ _ => simp [findCompressAux, hr]
      rw [hroot_steps n]
      exact by decide
  have hp_eq := findCompress_parent_eq_root hV x
  have hspec := findCompressAux_spec hV n x (Nat.sub_le _ _)
  have hroot_is : (findCompress F x).1.parent (rootOf F x) = rootOf F x :=
    (hspec.2.2.2.2.1 (rootOf F x)).mpr (rootOf_is_root hV x)
  exact ⟨hsteps, by rw [hp_eq, hroot_is]⟩

/-- **Theorem 2.3 (Single-Owner `rc == 1` Rescue on `binomialForest G k` & General Traces):**
    1. On the exact same `binomialForest G k` and `m ≥ 1` repeated queries on `binomLeaf k`,
       single-owner (`rc == 1`) in-place compression drops total work from `m * (k + 1)` to
       `≤ (k + 1) + 2 * (m - 1)` = `O(m + log n)`!
    2. For ANY mixed sequence of `m` operations maintaining unique ownership (`rc == 1`),
       total work is bounded by `m * (3 * alpha n + 5)`! -/
theorem single_owner_rc1_rescue_binomial (G : Type) [NonAbelianGroup G] (k m : Nat) (hm : 1 ≤ m) :
    (execSingleOwnerFinds (binomialForest G k) (List.replicate m (binomLeaf k))).2 ≤
      (k + 1) + 2 * (m - 1) := by
  cases m with
  | zero => omega
  | succ m' =>
    simp only [List.replicate_succ, execSingleOwnerFinds]
    have hspec := binomialForest_spec G k
    have hV1 := (findCompress_correct hspec.1 (binomLeaf k)).1
    have hdir1 :
        (findCompress (binomialForest G k) (binomLeaf k)).1.parent
          ((findCompress (binomialForest G k) (binomLeaf k)).1.parent (binomLeaf k)) =
        (findCompress (binomialForest G k) (binomLeaf k)).1.parent (binomLeaf k) := by
      have hp := findCompress_parent_eq_root hspec.1.toValidRank (binomLeaf k)
      have hroot_is :
          (findCompress (binomialForest G k) (binomLeaf k)).1.parent
            (rootOf (binomialForest G k) (binomLeaf k)) =
          rootOf (binomialForest G k) (binomLeaf k) := by
        have hsp := findCompressAux_spec hspec.1.toValidRank (2 ^ k) (binomLeaf k) (Nat.sub_le _ _)
        exact (hsp.2.2.2.2.1 _).mpr (rootOf_is_root hspec.1.toValidRank (binomLeaf k))
      rw [hp, hroot_is]
    have htail_bound : ∀ (t : Nat) (F : WForest G (2 ^ k)),
        ValidWForest F → F.parent (F.parent (binomLeaf k)) = F.parent (binomLeaf k) →
        (execSingleOwnerFinds F (List.replicate t (binomLeaf k))).2 ≤ 2 * t := by
      intro t
      induction t with
      | zero => intro F _ _; simp [execSingleOwnerFinds]
      | succ t ih =>
        intro F hVF hdir
        simp only [List.replicate_succ, execSingleOwnerFinds]
        have hstep := findCompress_steps_le_two_of_direct hVF.toValidRank hdir
        have hVF' := (findCompress_correct hVF (binomLeaf k)).1
        have hih := ih (findCompress F (binomLeaf k)).1 hVF' hstep.2
        omega
    have htail := htail_bound m' (findCompress (binomialForest G k) (binomLeaf k)).1 hV1 hdir1
    have hfirst := hspec.2.2.2.2.2
    omega

/-! ### 2.4 Monotonic Global `OnceLock` Memoization & Semantically-Pure Shared Compression Rescue (`rc > 1`) -/

/-- Global monotonic write-once memoization store (`OnceLock` / append-only cache):
    entries are written at most once and NEVER modified or evicted. -/
structure OnceLockStore (Key Val : Type) where
  entries : List (Key × Val)
  nodupKeys : (entries.map Prod.fst).Nodup

def OnceLockStore.empty (Key Val : Type) : OnceLockStore Key Val :=
  ⟨[], List.nodup_nil⟩

def OnceLockStore.lookup {Key Val : Type} [DecidableEq Key]
    (s : OnceLockStore Key Val) (k : Key) : Option Val :=
  (s.entries.find? (fun p => decide (p.1 = k))).map Prod.snd

def OnceLockStore.keys {Key Val : Type} (s : OnceLockStore Key Val) : List Key :=
  s.entries.map Prod.fst

/-- Insert `(k, v)` into a `OnceLockStore` only if `k ∉ s.keys` (write-once semantics!). -/
def OnceLockStore.writeOnce {Key Val : Type} [DecidableEq Key]
    (s : OnceLockStore Key Val) (k : Key) (v : Val) : OnceLockStore Key Val :=
  if h : k ∈ s.keys then s
  else ⟨(k, v) :: s.entries, List.nodup_cons.mpr ⟨h, s.nodupKeys⟩⟩

theorem OnceLockStore.lookup_none_iff_not_mem {Key Val : Type} [DecidableEq Key]
    (s : OnceLockStore Key Val) (k : Key) :
    s.lookup k = none ↔ k ∉ s.keys := by
  unfold lookup keys
  induction s.entries with
  | nil => simp
  | cons p tl ih =>
    simp only [List.find?_cons, List.map_cons, List.mem_cons]
    by_cases hpk : p.1 = k
    · subst hpk; simp
    · have hdec : decide (p.1 = k) = false := decide_eq_false hpk
      simp only [hdec, ih]
      constructor
      · intro hnot hor; cases hor with | inl heq => exact hpk heq.symm | inr h => exact hnot h
      · intro hnot hmem; exact hnot (Or.inr hmem)

/-- **Monotonicity of `OnceLockStore`**: once `(k0, v0)` is present, `writeOnce` NEVER changes it! -/
theorem OnceLockStore.writeOnce_monotonic {Key Val : Type} [DecidableEq Key]
    (s : OnceLockStore Key Val) (k : Key) (v : Val) (k0 : Key) (v0 : Val)
    (h : s.lookup k0 = some v0) :
    (s.writeOnce k v).lookup k0 = some v0 := by
  unfold writeOnce
  by_cases hmem : k ∈ s.keys
  · rw [dif_pos hmem]; exact h
  · rw [dif_neg hmem]
    have hne : k ≠ k0 := by
      intro heq; subst heq
      have hnone := (s.lookup_none_iff_not_mem k).mpr hmem
      rw [h] at hnone; cases hnone
    unfold lookup
    simp only [List.find?_cons, decide_eq_false hne]
    exact h

/-- Multi-reader shared query execution (`rc > 1`) backed by a global monotonic `OnceLockStore`:
    every reader consults the shared `OnceLockStore`; on hit pays `hitCost`, on miss pays
    `missCost k` and commits `(k, sem k)` globally once for ALL readers! -/
def execOnceLockQueries {Key Val : Type} [DecidableEq Key]
    (sem : Key → Val) (hitCost : Nat) (missCost : Key → Nat) :
    OnceLockStore Key Val → List (Nat × Key) → OnceLockStore Key Val × Nat
  | s, [] => (s, 0)
  | s, (_, k) :: rest =>
    match s.lookup k with
    | some _ =>
      let tail := execOnceLockQueries sem hitCost missCost s rest
      (tail.1, hitCost + tail.2)
    | none =>
      let s' := s.writeOnce k (sem k)
      let tail := execOnceLockQueries sem hitCost missCost s' rest
      (tail.1, missCost k + tail.2)

/-- **Theorem 2.4 (Global Monotonic `OnceLock` Rescue Across Arbitrarily Many Shared Readers `rc > 1`):**
    Across ANY interleaved trace `qs : List (Nat × Key)` of `(readerId, key)` queries from
    arbitrarily many shared readers (`rc > 1`), if all queried keys lie in a finite reachable
    universe `U : List Key` and every miss costs `≤ maxMiss`:
      1. Every written entry is semantically sound (`∀ (k, v) ∈ entries, v = sem k`),
      2. Total work across ALL readers combined satisfies:
           `totalCost ≤ qs.length * hitCost + U.length * maxMiss`! -/
theorem onceLock_shared_readers_amortized {Key Val : Type} [DecidableEq Key]
    (sem : Key → Val) (hitCost maxMiss : Nat) (missCost : Key → Nat)
    (U : List Key)
    (hmiss : ∀ k ∈ U, missCost k ≤ maxMiss) :
    ∀ (qs : List (Nat × Key)) (s : OnceLockStore Key Val),
      (∀ rk ∈ qs, rk.2 ∈ U) →
      (∀ k ∈ s.keys, k ∈ U) →
      (∀ p ∈ s.entries, p.2 = sem p.1) →
      let res := execOnceLockQueries sem hitCost missCost s qs
      (∀ k ∈ res.1.keys, k ∈ U) ∧
      (∀ p ∈ res.1.entries, p.2 = sem p.1) ∧
      res.2 + s.keys.length * maxMiss ≤ qs.length * hitCost + res.1.keys.length * maxMiss := by
  intro qs
  induction qs with
  | nil =>
    intro s _ hsU hsound
    exact ⟨hsU, hsound, by simp [execOnceLockQueries]⟩
  | cons rk rest ih =>
    intro s hqsU hsU hsound
    have hkU : rk.2 ∈ U := hqsU rk (List.mem_cons_self ..)
    have hrestU : ∀ x ∈ rest, x.2 ∈ U := fun x hx => hqsU x (List.mem_cons_of_mem rk hx)
    simp only [execOnceLockQueries]
    cases hlk : s.lookup rk.2 with
    | some v =>
      dsimp only
      have htail := ih s hrestU hsU hsound
      dsimp only at htail
      refine ⟨htail.1, htail.2.1, ?_⟩
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    | none =>
      dsimp only
      have hnot : rk.2 ∉ s.keys := (s.lookup_none_iff_not_mem rk.2).mp hlk
      have hs'_eq : (s.writeOnce rk.2 (sem rk.2)).entries = (rk.2, sem rk.2) :: s.entries := by
        simp [OnceLockStore.writeOnce, hnot]
      have hs'_keys : (s.writeOnce rk.2 (sem rk.2)).keys = rk.2 :: s.keys := by
        unfold OnceLockStore.keys; rw [hs'_eq]; rfl
      have hs'_len : (s.writeOnce rk.2 (sem rk.2)).keys.length = s.keys.length + 1 := by
        rw [hs'_keys]; rfl
      have hs'U : ∀ k ∈ (s.writeOnce rk.2 (sem rk.2)).keys, k ∈ U := by
        intro k hk
        rw [hs'_keys, List.mem_cons] at hk
        cases hk with | inl heq => subst heq; exact hkU | inr h => exact hsU k h
      have hs'sound : ∀ p ∈ (s.writeOnce rk.2 (sem rk.2)).entries, p.2 = sem p.1 := by
        intro p hp
        rw [hs'_eq, List.mem_cons] at hp
        cases hp with | inl heq => subst heq; rfl | inr h => exact hsound p h
      have htail := ih (s.writeOnce rk.2 (sem rk.2)) hrestU hs'U hs'sound
      dsimp only at htail
      have hmk : missCost rk.2 ≤ maxMiss := hmiss rk.2 hkU
      refine ⟨htail.1, htail.2.1, ?_⟩
      rw [hs'_len, Nat.add_mul, Nat.one_mul] at htail
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Corollary 2.5 (Empty-Start `OnceLock` Bound & Direct Rescue of the `binomialForest G k` Counterexample):
    Starting from an empty `OnceLockStore`:
    1. General bound: `totalCost ≤ qs.length * hitCost + U.length * maxMiss`.
    2. On `binomialForest G k` with ANY `m` shared readers (`rc > 1`) querying `binomLeaf k`
       (`U = [binomLeaf k]`, `hitCost = 1`, `maxMiss = k + 1`):
       `totalCost ≤ m + (k + 1)` — completely eliminating the `m * (k + 1)` persistent blowup! -/
theorem onceLock_empty_bound {Key Val : Type} [DecidableEq Key]
    (sem : Key → Val) (hitCost maxMiss : Nat) (missCost : Key → Nat)
    (U : List Key) (qs : List (Nat × Key))
    (hmiss : ∀ k ∈ U, missCost k ≤ maxMiss)
    (hqsU : ∀ rk ∈ qs, rk.2 ∈ U) :
    (execOnceLockQueries sem hitCost missCost (OnceLockStore.empty Key Val) qs).2 ≤
      qs.length * hitCost + U.length * maxMiss := by
  have h := onceLock_shared_readers_amortized sem hitCost maxMiss missCost U hmiss qs
    (OnceLockStore.empty Key Val) hqsU (fun _ h => by cases h) (fun _ h => by cases h)
  dsimp only at h
  have hlen_le :
      (execOnceLockQueries sem hitCost missCost (OnceLockStore.empty Key Val) qs).1.keys.length ≤
      U.length :=
    nodup_subset_length_le _ U
      (execOnceLockQueries sem hitCost missCost (OnceLockStore.empty Key Val) qs).1.nodupKeys h.1
  have hmul := Nat.mul_le_mul_right maxMiss hlen_le
  have hempty : (OnceLockStore.empty Key Val).keys.length = 0 := rfl
  rw [hempty, Nat.zero_mul, Nat.add_zero] at h
  omega

theorem onceLock_rescues_binomial_sharing (G : Type) [NonAbelianGroup G] (k : Nat)
    (readers : List Nat) :
    let F := binomialForest G k
    let qs := readers.map (fun rid => (rid, binomLeaf k))
    let sem := fun x => (rootOf F x, weightToRoot F x)
    let missCost := fun x => (findCompress F x).2.2.2
    (execOnceLockQueries sem 1 missCost (OnceLockStore.empty _ _) qs).2 ≤
      readers.length + (k + 1) := by
  have hspec := binomialForest_spec G k
  have hbound := onceLock_empty_bound
    (sem := fun x => (rootOf (binomialForest G k) x, weightToRoot (binomialForest G k) x))
    (hitCost := 1) (maxMiss := k + 1)
    (missCost := fun x => (findCompress (binomialForest G k) x).2.2.2)
    (U := [binomLeaf k])
    (qs := readers.map (fun rid => (rid, binomLeaf k)))
    (by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      dsimp only
      rw [hspec.2.2.2.2.2]
      exact Nat.le_refl _)
    (by
      intro rk hrk
      rcases List.mem_map.mp hrk with ⟨rid, _, heq⟩
      subst heq
      simp)
  simp only [List.length_map, List.length_singleton, Nat.mul_one, Nat.one_mul] at hbound
  exact hbound

/-- **Theorem 2.6 (Semantically-Pure Interior Compression Across Shared Readers `rc > 1`):**
    Because `findCompress` preserves `rootOf`, `weightToRoot`, and `relRatio` for EVERY node,
    sharing a single interior-mutable forest across arbitrarily many readers (`rc > 1`) is
    100% observationally pure (every reader observes the exact same algebraic answers as on
    the original forest `F₀`) while restoring the full $O(m \cdot \alpha(n))$ amortized bound! -/
theorem interior_mutable_shared_find_pure_and_alpha {G : Type} [NonAbelianGroup G] {n : Nat}
    (F0 : WForest G n) (hV0 : ValidWForest F0) (qs : List (Fin n)) :
    let res := execSingleOwnerFinds F0 qs
    ValidWForest res.1 ∧
    (∀ z, rootOf res.1 z = rootOf F0 z) ∧
    (∀ z, weightToRoot res.1 z = weightToRoot F0 z) ∧
    (∀ y z, relRatio res.1 y z = relRatio F0 y z) ∧
    res.2 + forestPhi res.1 ≤ forestPhi F0 + qs.length * (alpha n + 2) := by
  induction qs generalizing F0 with
  | nil =>
    exact ⟨hV0, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, by simp [execSingleOwnerFinds]⟩
  | cons q rest ih =>
    simp only [execSingleOwnerFinds, List.length_cons]
    have hc := findCompress_correct hV0 q
    have ha := findCompress_amortized_alpha hV0 q
    dsimp only at hc ha
    have htail := ih (findCompress F0 q).1 hc.1
    dsimp only at htail
    refine ⟨htail.1,
            fun z => (htail.2.1 z).trans (hc.2.2.2.1 z),
            fun z => (htail.2.2.1 z).trans (hc.2.2.2.2.1 z),
            fun y z => (htail.2.2.2.1 y z).trans (hc.2.2.2.2.2 y z), ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ============================================================================
    PART 3 — Incremental Certificate-DAG Amortized Potential Theorem
             (Coupled `(HistoryDAG, CertDAG, QueryTrace)` Conjecture B Bridge)
    ============================================================================ -/

/-- History-DAG node constructors (matching `ls10_bk_rs_v36` / `TransportCertKernel`). -/
inductive HistNode where
  | id
  | gen (idx : Nat)
  | invGen (idx : Nat)
  | cat (l r : Nat)
  | rev (a : Nat)
  | lift (d a : Nat)
  deriving Repr, DecidableEq

/-- Immutable History DAG `D` of size `|D| = D.nodes.length`. -/
structure HistoryDAG where
  nodes : List HistNode
  deriving Repr, DecidableEq

def HistoryDAG.size (D : HistoryDAG) : Nat := D.nodes.length

/-- Helper: `1 ≤ Nat.log2 (n + 1)` whenever `1 ≤ n`. -/
theorem one_le_log2_succ {n : Nat} (hn : 1 ≤ n) : 1 ≤ Nat.log2 (n + 1) :=
  nat_le_log2_of_pow_le (by omega : 2 ^ 1 ≤ n + 1)

/-- Helper: `Nat.log2 n ≤ Nat.log2 (n + 1)` (monotonicity of `Nat.log2`). -/
theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hpow : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha).mp (Nat.le_refl _)
    exact nat_le_log2_of_pow_le (Nat.le_trans hpow h)

/-- Helper linking Part 1's `alpha n` to `Nat.log2 (n + 1)`:
    for `1 ≤ n`, `3 * alpha n + 5 ≤ 11 * Nat.log2 (n + 1)`. -/
theorem three_alpha_add_five_le_log2 {n : Nat} (hn : 1 ≤ n) :
    3 * alpha n + 5 ≤ 11 * Nat.log2 (n + 1) := by
  have h1 : 1 ≤ Nat.log2 (n + 1) := one_le_log2_succ hn
  have h2 : alpha n ≤ Nat.log2 n + 1 := alpha_le_log2_succ n
  have h3 : Nat.log2 n ≤ Nat.log2 (n + 1) := nat_log2_mono (Nat.le_succ n)
  omega

/-- Coupled machine state combining:
    - `histCommitted`: number of committed `HistoryDAG` nodes (`≤ |D|`),
    - `certSteps`: append-only `CertDAG` length (linear verification cost `≤ 8 * certSteps`,
      matching `TransportCertKernel.checkCertDAG_cost_linear`),
    - `uf`: live non-abelian group-weighted Union-Find forest on `D.size` nodes (Part 1),
    - `memo`: global write-once `OnceLockStore` of solved reachable subproblems `p ∈ R(D, Q)` (Part 2),
    - `auxPhi`: auxiliary non-negative RAM/rope/memory potential (`Φ_rope + Φ_mem`). -/
structure CoupledState (G : Type) (Subprob : Type) (D : HistoryDAG) where
  histCommitted : Nat
  certSteps     : Nat
  uf            : WForest G D.size
  memo          : OnceLockStore Subprob Nat
  auxPhi        : Nat

/-- Initial coupled state for `HistoryDAG D` (all counters 0, singleton forest, empty `OnceLock`). -/
def CoupledState.init (G : Type) [NonAbelianGroup G] (Subprob : Type) (D : HistoryDAG) :
    CoupledState G Subprob D :=
  { histCommitted := 0
    certSteps     := 0
    uf            := initForest G D.size
    memo          := OnceLockStore.empty Subprob Nat
    auxPhi        := 0 }

/-- Total coupled machine potential `Ψ(S) = Φ_UF(S.uf) + Φ_aux(S)`. -/
def coupledPsi {G : Type} [NonAbelianGroup G] {Subprob : Type} {D : HistoryDAG}
    (S : CoupledState G Subprob D) : Nat :=
  forestPhi S.uf + S.auxPhi

theorem coupledPsi_init (G : Type) [NonAbelianGroup G] (Subprob : Type) (D : HistoryDAG) :
    coupledPsi (CoupledState.init G Subprob D) = 0 := by
  unfold coupledPsi CoupledState.init
  rw [forestPhi_init G D.size]
  rfl

/-- Machine cost parameters:
    - `C1`: max amortized cost per `HistoryDAG` node commit,
    - `cCert`: max new `CertDAG` steps emitted per distinct reachable subproblem miss
      (each checked in `≤ 8` RAM steps, matching `TransportCertKernel.checkCost ≤ 8 * dag.length`),
    - `cUF`: max weighted Union-Find ops (`findCompress`/`unionByRank`) per subproblem miss,
    - `cExtra`: max extra per-miss search factor (multiplied by `log2(|D|+1)` in the general model,
      or `O(1)` in the UF-dominated model),
    - `C3`: max amortized cost per memoized query hit in `Q`. -/
structure MachineParams where
  C1     : Nat
  cCert  : Nat
  cUF    : Nat
  cExtra : Nat
  C3     : Nat

/-- Exact compiled `C2` constant for the `log2(|D| + 1)` Conjecture B Bridge:
    `C2 = 11 * cUF + 8 * cCert + cExtra` (accounting for `cUF` weighted UF ops each costing
    `≤ 3 * α(|D|) + 5 ≤ 11 * log₂(|D|+1)`, `cCert` CertDAG steps each costing `≤ 8`,
    and `cExtra * log₂(|D|+1)` auxiliary search). -/
def MachineParams.C2Log (P : MachineParams) : Nat :=
  11 * P.cUF + 8 * P.cCert + P.cExtra

/-- Exact compiled `C2'` constant for the UF-dominated inverse-Ackermann Bridge:
    `C2' = 5 * cUF + 8 * cCert + cExtra`. -/
def MachineParams.C2Alpha (P : MachineParams) : Nat :=
  5 * P.cUF + 8 * P.cCert + P.cExtra

/-- Coupled execution trace `(HistoryDAG, CertDAG, QueryTrace)` over reachable semantic subproblem
    universe `R : List Subprob`, tracking exact per-step RAM costs `costs : List Nat`,
    history commits `nHist`, memoized query hits `nHit`, and brand-new subproblem misses `nMiss`,
    running ACTUAL `execUFTrace` (Part 1) and `OnceLockStore.writeOnce` (Part 2) on every miss! -/
inductive ValidCoupledTrace {G : Type} [NonAbelianGroup G] {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R : List Subprob) (perMissExtraCap : Nat) :
    CoupledState G Subprob D → List Nat → Nat → Nat → Nat → CoupledState G Subprob D → Prop where
  | nil (S : CoupledState G Subprob D) :
      ValidCoupledTrace D P R perMissExtraCap S [] 0 0 0 S
  | commitHist {S Sk : CoupledState G Subprob D} {cost auxPhi' : Nat} {cs : List Nat}
      {nHist nHit nMiss : Nat}
      (hcost : cost + auxPhi' ≤ S.auxPhi + P.C1)
      (htail : ValidCoupledTrace D P R perMissExtraCap
        { S with histCommitted := S.histCommitted + 1, auxPhi := auxPhi' }
        cs nHist nHit nMiss Sk) :
      ValidCoupledTrace D P R perMissExtraCap S (cost :: cs) (nHist + 1) nHit nMiss Sk
  | queryHit {S Sk : CoupledState G Subprob D} {q : Subprob} {cost auxPhi' : Nat} {cs : List Nat}
      {nHist nHit nMiss : Nat}
      (hhit : S.memo.lookup q ≠ none)
      (hcost : cost + auxPhi' ≤ S.auxPhi + P.C3)
      (htail : ValidCoupledTrace D P R perMissExtraCap
        { S with auxPhi := auxPhi' }
        cs nHist nHit nMiss Sk) :
      ValidCoupledTrace D P R perMissExtraCap S (cost :: cs) nHist (nHit + 1) nMiss Sk
  | subproblemMiss {S Sk : CoupledState G Subprob D} {p : Subprob}
      {ops : List (UFOp G D.size)} {deltaCert checkStepCost extraCost auxPhi' : Nat}
      {cs : List Nat} {nHist nHit nMiss : Nat}
      (hpR : p ∈ R)
      (hmiss : S.memo.lookup p = none)
      (hops : ops.length ≤ P.cUF)
      (hcert : deltaCert ≤ P.cCert)
      (hchk : checkStepCost ≤ 8 * deltaCert)
      (hextra : extraCost + auxPhi' ≤ S.auxPhi + perMissExtraCap)
      (htail : ValidCoupledTrace D P R perMissExtraCap
        { histCommitted := S.histCommitted
          certSteps     := S.certSteps + deltaCert
          uf            := (execUFTrace S.uf ops).1
          memo          := S.memo.writeOnce p (S.certSteps + deltaCert)
          auxPhi        := auxPhi' }
        cs nHist nHit nMiss Sk) :
      ValidCoupledTrace D P R perMissExtraCap S
        (((execUFTrace S.uf ops).2 + checkStepCost + extraCost) :: cs)
        nHist nHit (nMiss + 1) Sk
  | silentCompress {S Sk : CoupledState G Subprob D} {cost auxPhi' : Nat} {cs : List Nat}
      {nHist nHit nMiss : Nat}
      (hcost : cost + auxPhi' ≤ S.auxPhi)
      (htail : ValidCoupledTrace D P R perMissExtraCap
        { S with auxPhi := auxPhi' }
        cs nHist nHit nMiss Sk) :
      ValidCoupledTrace D P R perMissExtraCap S (cost :: cs) nHist nHit nMiss Sk

/-- Core exact telescoping lemma for `ValidCoupledTrace`:
    tracks `ValidWForest`, `memo.keys ⊆ R`, exact `memo.keys.length = S0.memo.keys.length + nMiss`,
    `certSteps ≤ S0.certSteps + cCert * nMiss`, and the EXACT telescoping RAM potential inequality! -/
theorem validCoupledTrace_telescope {G : Type} [NonAbelianGroup G]
    {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R : List Subprob) (perMissExtraCap : Nat)
    {S0 Sk : CoupledState G Subprob D} {costs : List Nat} {nHist nHit nMiss : Nat}
    (htr : ValidCoupledTrace D P R perMissExtraCap S0 costs nHist nHit nMiss Sk)
    (hV0 : ValidWForest S0.uf)
    (hMemo0 : ∀ k ∈ S0.memo.keys, k ∈ R) :
    ValidWForest Sk.uf ∧
    (∀ k ∈ Sk.memo.keys, k ∈ R) ∧
    Sk.memo.keys.length = S0.memo.keys.length + nMiss ∧
    Sk.certSteps ≤ S0.certSteps + P.cCert * nMiss ∧
    costs.sum + coupledPsi Sk ≤
      coupledPsi S0 +
        P.C1 * nHist +
        nMiss * (P.cUF * (3 * alpha D.size + 5) + 8 * P.cCert + perMissExtraCap) +
        P.C3 * nHit := by
  induction htr with
  | nil S =>
    refine ⟨hV0, hMemo0, by simp, by simp, ?_⟩
    simp
  | @commitHist S Sk cost auxPhi' cs nHist nHit nMiss hcost _ ih =>
    rcases ih hV0 hMemo0 with ⟨hVk, hMemok, hLenk, hCertk, hSumk⟩
    refine ⟨hVk, hMemok, hLenk, hCertk, ?_⟩
    simp only [List.sum_cons, coupledPsi] at hSumk ⊢
    rw [Nat.mul_succ P.C1 nHist]
    omega
  | @queryHit S Sk q cost auxPhi' cs nHist nHit nMiss _ hcost _ ih =>
    rcases ih hV0 hMemo0 with ⟨hVk, hMemok, hLenk, hCertk, hSumk⟩
    refine ⟨hVk, hMemok, hLenk, hCertk, ?_⟩
    simp only [List.sum_cons, coupledPsi] at hSumk ⊢
    rw [Nat.mul_succ P.C3 nHit]
    omega
  | @subproblemMiss S Sk p ops deltaCert checkStepCost extraCost auxPhi' cs nHist nHit nMiss
      hpR hmiss hops hcert hchk hextra _ ih =>
    have huf := execUFTrace_telescope ops S.uf hV0
    dsimp only at huf
    have hnot : p ∉ S.memo.keys := (S.memo.lookup_none_iff_not_mem p).mp hmiss
    have hkeys' : (S.memo.writeOnce p (S.certSteps + deltaCert)).keys = p :: S.memo.keys := by
      unfold OnceLockStore.keys OnceLockStore.writeOnce
      rw [dif_neg hnot]; rfl
    have hMemo1 : ∀ k ∈ (S.memo.writeOnce p (S.certSteps + deltaCert)).keys, k ∈ R := by
      intro k hk
      rw [hkeys', List.mem_cons] at hk
      cases hk with | inl heq => subst heq; exact hpR | inr h => exact hMemo0 k h
    rcases ih huf.1 hMemo1 with ⟨hVk, hMemok, hLenk, hCertk, hSumk⟩
    dsimp only at hLenk hCertk hSumk
    have hlen' : (S.memo.writeOnce p (S.certSteps + deltaCert)).keys.length = S.memo.keys.length + 1 := by
      rw [hkeys']; rfl
    have hops_mul : ops.length * (3 * alpha D.size + 5) ≤ P.cUF * (3 * alpha D.size + 5) :=
      Nat.mul_le_mul_right _ hops
    refine ⟨hVk, hMemok, ?_, ?_, ?_⟩
    · rw [hlen'] at hLenk; omega
    · rw [Nat.mul_succ P.cCert nMiss]; omega
    · simp only [List.sum_cons, coupledPsi] at hSumk ⊢
      rw [Nat.succ_mul]
      omega
  | @silentCompress S Sk cost auxPhi' cs nHist nHit nMiss hcost _ ih =>
    rcases ih hV0 hMemo0 with ⟨hVk, hMemok, hLenk, hCertk, hSumk⟩
    refine ⟨hVk, hMemok, hLenk, hCertk, ?_⟩
    simp only [List.sum_cons, coupledPsi] at hSumk ⊢
    omega

/-- **Theorem 3.1 (Incremental Certificate-DAG Amortized Potential Theorem — Conjecture B Bridge):**
    For ANY coupled `(HistoryDAG D, CertDAG, QueryTrace Q)` execution starting from `CoupledState.init`
    with `1 ≤ |D|`, reachable semantic subproblem set `R : List Subprob`, at most `|D|` history commits,
    at most `|Q|` query hits, and per-miss extra search cap `P.cExtra * Nat.log2 (|D| + 1)`:
    1. `ValidWForest Sk.uf` and `∀ x, Sk.uf.rank x ≤ Nat.log2 |D|`,
    2. `nMiss ≤ |R|` (write-once `OnceLock` distinct-subproblem conservation),
    3. Append-only `CertDAG` size `≤ cCert * |R|` and total verification cost `≤ 8 * cCert * |R|`,
    4. **Exact Telescoping RAM Inequality**:
       `∑_{i=1}^k Cost_i ≤ C_1 * |D| + C_2 * |R| * Nat.log2 (|D| + 1) + C_3 * |Q|`
       where `C_2 = P.C2Log = 11 * cUF + 8 * cCert + cExtra`! -/
theorem certDAG_conjectureB_bridge {G : Type} [NonAbelianGroup G]
    {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R Q : List Subprob)
    {Sk : CoupledState G Subprob D} {costs : List Nat} {nHist nHit nMiss : Nat}
    (hD : 1 ≤ D.size)
    (htr : ValidCoupledTrace D P R (P.cExtra * Nat.log2 (D.size + 1))
      (CoupledState.init G Subprob D) costs nHist nHit nMiss Sk)
    (hHist : nHist ≤ D.size)
    (hHit : nHit ≤ Q.length) :
    ValidWForest Sk.uf ∧
    (∀ x : Fin D.size, Sk.uf.rank x ≤ Nat.log2 D.size) ∧
    nMiss ≤ R.length ∧
    Sk.certSteps ≤ P.cCert * R.length ∧
    8 * Sk.certSteps ≤ 8 * P.cCert * R.length ∧
    costs.sum ≤
      P.C1 * D.size +
      P.C2Log * R.length * Nat.log2 (D.size + 1) +
      P.C3 * Q.length := by
  have htel := validCoupledTrace_telescope D P R (P.cExtra * Nat.log2 (D.size + 1))
    htr (initForest_valid G D.size) (fun _ h => by cases h)
  rcases htel with ⟨hVk, hMemok, hLenk, hCertk, hSumk⟩
  have hinit_keys : (CoupledState.init G Subprob D).memo.keys.length = 0 := rfl
  have hinit_cert : (CoupledState.init G Subprob D).certSteps = 0 := rfl
  rw [hinit_keys, Nat.zero_add] at hLenk
  rw [hinit_cert, Nat.zero_add] at hCertk
  rw [coupledPsi_init G Subprob D, Nat.zero_add] at hSumk
  have hnMiss_le : nMiss ≤ R.length := by
    rw [← hLenk]
    exact nodup_subset_length_le Sk.memo.keys R Sk.memo.nodupKeys hMemok
  have hcert_R : Sk.certSteps ≤ P.cCert * R.length :=
    Nat.le_trans hCertk (Nat.mul_le_mul_left P.cCert hnMiss_le)
  have hchk_R : 8 * Sk.certSteps ≤ 8 * P.cCert * R.length := by
    have := Nat.mul_le_mul_left 8 hcert_R
    rw [← Nat.mul_assoc] at this
    exact this
  have hlog1 : 1 ≤ Nat.log2 (D.size + 1) := one_le_log2_succ hD
  have halpha_log := three_alpha_add_five_le_log2 hD
  have hperMiss :
      P.cUF * (3 * alpha D.size + 5) + 8 * P.cCert + P.cExtra * Nat.log2 (D.size + 1) ≤
      P.C2Log * Nat.log2 (D.size + 1) := by
    unfold MachineParams.C2Log
    have h1 : P.cUF * (3 * alpha D.size + 5) ≤ P.cUF * (11 * Nat.log2 (D.size + 1)) :=
      Nat.mul_le_mul_left P.cUF halpha_log
    have h2 : 8 * P.cCert ≤ (8 * P.cCert) * Nat.log2 (D.size + 1) := by
      calc 8 * P.cCert = (8 * P.cCert) * 1 := (Nat.mul_one _).symm
        _ ≤ (8 * P.cCert) * Nat.log2 (D.size + 1) := Nat.mul_le_mul_left _ hlog1
    have h1' : P.cUF * (11 * Nat.log2 (D.size + 1)) = (11 * P.cUF) * Nat.log2 (D.size + 1) := by
      ac_rfl
    rw [h1'] at h1
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have hterm1 : P.C1 * nHist ≤ P.C1 * D.size := Nat.mul_le_mul_left P.C1 hHist
  have hterm3 : P.C3 * nHit ≤ P.C3 * Q.length := Nat.mul_le_mul_left P.C3 hHit
  have hterm2 :
      nMiss * (P.cUF * (3 * alpha D.size + 5) + 8 * P.cCert + P.cExtra * Nat.log2 (D.size + 1)) ≤
      P.C2Log * R.length * Nat.log2 (D.size + 1) := by
    have ha := Nat.mul_le_mul hnMiss_le hperMiss
    have hre : R.length * (P.C2Log * Nat.log2 (D.size + 1)) =
               P.C2Log * R.length * Nat.log2 (D.size + 1) := by ac_rfl
    rw [hre] at ha
    exact ha
  refine ⟨hVk, fun x => validWForest_rank_le_log2 hVk x, hnMiss_le, hcert_R, hchk_R, ?_⟩
  omega

/-- **Theorem 3.2 (UF-Dominated Inverse-Ackermann Bridge — $O(|D| + |R(D, Q)| \cdot (\alpha(|D|) + 1) + |Q|)$):**
    When each subproblem miss performs `≤ cUF` weighted Union-Find ops, `≤ cCert` linear-checked
    `CertDAG` steps, and `≤ cExtra` (`O(1)`) auxiliary work (no extra $\log |D|$ factor),
    total deterministic RAM cost drops all the way to inverse-Ackermann overhead:
      `∑ Cost_i ≤ C_1 * |D| + C_2' * |R(D, Q)| * (alpha |D| + 1) + C_3 * |Q|`
    (holds for ALL `D`, including `D.size = 0`!). -/
theorem certDAG_alpha_bridge {G : Type} [NonAbelianGroup G]
    {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R Q : List Subprob)
    {Sk : CoupledState G Subprob D} {costs : List Nat} {nHist nHit nMiss : Nat}
    (htr : ValidCoupledTrace D P R P.cExtra
      (CoupledState.init G Subprob D) costs nHist nHit nMiss Sk)
    (hHist : nHist ≤ D.size)
    (hHit : nHit ≤ Q.length) :
    nMiss ≤ R.length ∧
    costs.sum ≤
      P.C1 * D.size +
      P.C2Alpha * R.length * (alpha D.size + 1) +
      P.C3 * Q.length := by
  have htel := validCoupledTrace_telescope D P R P.cExtra
    htr (initForest_valid G D.size) (fun _ h => by cases h)
  rcases htel with ⟨_, hMemok, hLenk, _, hSumk⟩
  have hinit_keys : (CoupledState.init G Subprob D).memo.keys.length = 0 := rfl
  rw [hinit_keys, Nat.zero_add] at hLenk
  rw [coupledPsi_init G Subprob D, Nat.zero_add] at hSumk
  have hnMiss_le : nMiss ≤ R.length := by
    rw [← hLenk]
    exact nodup_subset_length_le Sk.memo.keys R Sk.memo.nodupKeys hMemok
  have hperMiss :
      P.cUF * (3 * alpha D.size + 5) + 8 * P.cCert + P.cExtra ≤
      P.C2Alpha * (alpha D.size + 1) := by
    unfold MachineParams.C2Alpha
    rw [Nat.mul_add (5 * P.cUF + 8 * P.cCert + P.cExtra), Nat.mul_one, Nat.add_mul, Nat.add_mul]
    have h1 : P.cUF * (3 * alpha D.size + 5) = 3 * P.cUF * alpha D.size + 5 * P.cUF := by
      rw [Nat.mul_add]
      have ha : P.cUF * (3 * alpha D.size) = 3 * P.cUF * alpha D.size := by ac_rfl
      have hb : P.cUF * 5 = 5 * P.cUF := Nat.mul_comm _ _
      rw [ha, hb]
    have h2 : 3 * P.cUF * alpha D.size ≤ 5 * P.cUF * alpha D.size := by
      have : 3 * P.cUF ≤ 5 * P.cUF := Nat.mul_le_mul_right P.cUF (by decide)
      exact Nat.mul_le_mul_right (alpha D.size) this
    omega
  have hterm1 : P.C1 * nHist ≤ P.C1 * D.size := Nat.mul_le_mul_left P.C1 hHist
  have hterm3 : P.C3 * nHit ≤ P.C3 * Q.length := Nat.mul_le_mul_left P.C3 hHit
  have hterm2 :
      nMiss * (P.cUF * (3 * alpha D.size + 5) + 8 * P.cCert + P.cExtra) ≤
      P.C2Alpha * R.length * (alpha D.size + 1) := by
    have ha := Nat.mul_le_mul hnMiss_le hperMiss
    have hre : R.length * (P.C2Alpha * (alpha D.size + 1)) =
               P.C2Alpha * R.length * (alpha D.size + 1) := by ac_rfl
    rw [hre] at ha
    exact ha
  exact ⟨hnMiss_le, by omega⟩

/-! ### 3.2 Plug-In Compilers: From Reachable Subproblem Bounds `|R(D, Q)|` to Deterministic RAM Time -/

/-- **Corollary 3.3 (Conjecture B Compiler — Polylog `|R(D, Q)| ≤ cR * |D| * (log₂(|D|+1))^c`
    ⇒ Quasilinear $O(|D| \log^{c+1}|D| + |Q|)$ Deterministic RAM Time):** -/
theorem conjectureB_compiles_to_polylog_ram {G : Type} [NonAbelianGroup G]
    {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R Q : List Subprob) (cR c : Nat)
    {Sk : CoupledState G Subprob D} {costs : List Nat} {nHist nHit nMiss : Nat}
    (hD : 1 ≤ D.size)
    (htr : ValidCoupledTrace D P R (P.cExtra * Nat.log2 (D.size + 1))
      (CoupledState.init G Subprob D) costs nHist nHit nMiss Sk)
    (hHist : nHist ≤ D.size)
    (hHit : nHit ≤ Q.length)
    (hConjB : R.length ≤ cR * D.size * (Nat.log2 (D.size + 1)) ^ c) :
    costs.sum ≤
      (P.C1 + P.C2Log * cR) * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) +
      P.C3 * Q.length := by
  have hbase := (certDAG_conjectureB_bridge D P R Q hD htr hHist hHit).2.2.2.2.2
  have hlog1 : 1 ≤ Nat.log2 (D.size + 1) := one_le_log2_succ hD
  have hpow1 : 1 ≤ (Nat.log2 (D.size + 1)) ^ (c + 1) :=
    Nat.one_le_pow (c + 1) (Nat.log2 (D.size + 1)) hlog1
  have hterm1 : P.C1 * D.size ≤ P.C1 * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) := by
    calc P.C1 * D.size = (P.C1 * D.size) * 1 := (Nat.mul_one _).symm
      _ ≤ (P.C1 * D.size) * (Nat.log2 (D.size + 1)) ^ (c + 1) := Nat.mul_le_mul_left _ hpow1
  have hterm2 :
      P.C2Log * R.length * Nat.log2 (D.size + 1) ≤
      (P.C2Log * cR) * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) := by
    have ha := Nat.mul_le_mul_right (Nat.log2 (D.size + 1)) (Nat.mul_le_mul_left P.C2Log hConjB)
    have hre :
        P.C2Log * (cR * D.size * (Nat.log2 (D.size + 1)) ^ c) * Nat.log2 (D.size + 1) =
        (P.C2Log * cR) * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hre] at ha
    exact ha
  have hsum :
      P.C1 * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) +
      (P.C2Log * cR) * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) =
      (P.C1 + P.C2Log * cR) * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) := by
    rw [Nat.add_mul, Nat.add_mul]
  omega

/-- **Corollary 3.4 (Linear Reachability Compiler — `|R(D, Q)| ≤ cR * |D|`
    ⇒ Near-Linear Inverse-Ackermann $O(|D| \cdot \alpha(|D|) + |Q|)$ Deterministic RAM Time):** -/
theorem linear_reachability_compiles_to_alpha_ram {G : Type} [NonAbelianGroup G]
    {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R Q : List Subprob) (cR : Nat)
    {Sk : CoupledState G Subprob D} {costs : List Nat} {nHist nHit nMiss : Nat}
    (htr : ValidCoupledTrace D P R P.cExtra
      (CoupledState.init G Subprob D) costs nHist nHit nMiss Sk)
    (hHist : nHist ≤ D.size)
    (hHit : nHit ≤ Q.length)
    (hLinR : R.length ≤ cR * D.size) :
    costs.sum ≤
      (P.C1 + P.C2Alpha * cR) * D.size * (alpha D.size + 1) +
      P.C3 * Q.length := by
  have hbase := (certDAG_alpha_bridge D P R Q htr hHist hHit).2
  have hterm1 : P.C1 * D.size ≤ P.C1 * D.size * (alpha D.size + 1) := by
    calc P.C1 * D.size = (P.C1 * D.size) * 1 := (Nat.mul_one _).symm
      _ ≤ (P.C1 * D.size) * (alpha D.size + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
  have hterm2 :
      P.C2Alpha * R.length * (alpha D.size + 1) ≤
      (P.C2Alpha * cR) * D.size * (alpha D.size + 1) := by
    have ha := Nat.mul_le_mul_right (alpha D.size + 1) (Nat.mul_le_mul_left P.C2Alpha hLinR)
    have hre : P.C2Alpha * (cR * D.size) * (alpha D.size + 1) =
               (P.C2Alpha * cR) * D.size * (alpha D.size + 1) := by ac_rfl
    rw [hre] at ha
    exact ha
  have hsum :
      P.C1 * D.size * (alpha D.size + 1) +
      (P.C2Alpha * cR) * D.size * (alpha D.size + 1) =
      (P.C1 + P.C2Alpha * cR) * D.size * (alpha D.size + 1) := by
    rw [Nat.add_mul, Nat.add_mul]
  omega

/-- **Corollary 3.5 (General Sub-Quadratic / Polynomial Compiler — `|R(D, Q)| ≤ cR * |D|^p`
    ⇒ $O(|D| + |D|^p \log |D| + |Q|)$ Deterministic RAM Time):** -/
theorem polynomial_reachability_compiles_to_ram {G : Type} [NonAbelianGroup G]
    {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R Q : List Subprob) (cR p : Nat)
    {Sk : CoupledState G Subprob D} {costs : List Nat} {nHist nHit nMiss : Nat}
    (hD : 1 ≤ D.size)
    (htr : ValidCoupledTrace D P R (P.cExtra * Nat.log2 (D.size + 1))
      (CoupledState.init G Subprob D) costs nHist nHit nMiss Sk)
    (hHist : nHist ≤ D.size)
    (hHit : nHit ≤ Q.length)
    (hPolyR : R.length ≤ cR * D.size ^ p) :
    costs.sum ≤
      P.C1 * D.size +
      (P.C2Log * cR) * D.size ^ p * Nat.log2 (D.size + 1) +
      P.C3 * Q.length := by
  have hbase := (certDAG_conjectureB_bridge D P R Q hD htr hHist hHit).2.2.2.2.2
  have hterm2 :
      P.C2Log * R.length * Nat.log2 (D.size + 1) ≤
      (P.C2Log * cR) * D.size ^ p * Nat.log2 (D.size + 1) := by
    have ha := Nat.mul_le_mul_right (Nat.log2 (D.size + 1)) (Nat.mul_le_mul_left P.C2Log hPolyR)
    have hre : P.C2Log * (cR * D.size ^ p) * Nat.log2 (D.size + 1) =
               (P.C2Log * cR) * D.size ^ p * Nat.log2 (D.size + 1) := by ac_rfl
    rw [hre] at ha
    exact ha
  omega

end S8S10.WeightedUFAndCertDAGBounds
