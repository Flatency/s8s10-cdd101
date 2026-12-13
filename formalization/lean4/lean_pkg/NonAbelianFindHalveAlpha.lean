/-!
# Sprint 26 — Track 26C: Full $O(m \cdot \alpha(n))$ Amortized Potential Formalization
# for Non-Abelian Weighted Path Halving (`NonAbelianFindHalveAlpha.lean`)

100% standalone (`Init`-only, zero Mathlib), zero-`sorry`, zero-custom-axiom,
zero-`native_decide`, zero-warning Lean 4.24.0 formalization closing Track 25D's
open gap by proving the full inverse-Ackermann amortized bound $O(m \cdot \alpha(n))$
specifically for **single-pass path halving (`findHalve`)** + **union-by-rank
(`unionByRankHalve`)** over an arbitrary non-abelian group (instantiated by
Thompson's group $F$), and compiling it directly into the `OnceLock` / `rc == 1`
Conjecture B Certificate-DAG bridge used by `ls10_bk_rs_v36`.

## Mathematical Innovation (Grandparent CLRS Potential for Path Halving)
The standard single-edge CLRS §21.4 potential $\phi_1(x) = (\alpha(n) - \mathrm{level}(r(x), r(p(x)))) \cdot r(x) - \mathrm{iter}(r(x), r(p(x)))$
cannot bound `findHalve` per operation (an alternating-level path $k, 0, k, 0, \dots$
can execute arbitrarily many halving steps with $\Delta\Phi_1 = 0$).
Instead, we introduce the **scaled grandparent potential**:
$$\Phi_{\mathrm{halve}}(F) = 2 \cdot \sum_{x \in \mathrm{Fin}\,n} \phi_2(\alpha(n), F, x),$$
where for non-root positive-rank nodes,
$$\phi_2(K, F, x) = (K - \mathrm{level}(K, r(x), r(p(p(x))))) \cdot r(x) - \mathrm{iter}(\dots),$$
and prove:
1. **Pointwise Monotonicity under `findHalve`**: every node $z$ satisfies $\phi_2(F', z) \le \phi_2(F, z)$.
2. **Combined Strict + Level-Jump Drop**: for consecutive non-root positive-rank halving
   nodes $u_j \to u_{j+1} \to u_{j+2}$ with $k_j \le k_{j+1}$,
   $$2 \cdot \phi_2(F', u_j) + (k_{j+1} - k_j) + 1 \le 2 \cdot \phi_2(F, u_j),$$
   which telescopes with the strictly-decreasing steps ($k_j > k_{j+1}$) to give:
   - `findHalve_amortized_alpha`: $\mathrm{steps}(\mathrm{findHalve}) + \Phi_{\mathrm{halve}}(F') \le \Phi_{\mathrm{halve}}(F) + \alpha(n) + 2$,
   - `linkRoots_halvePhi_le`: $\Phi_{\mathrm{halve}}(\mathrm{linkRoots}) \le \Phi_{\mathrm{halve}}(F) + 2 \cdot \alpha(n)$,
   - `unionByRankHalve_amortized_alpha`: $\mathrm{steps}(\mathrm{unionByRankHalve}) + \Phi_{\mathrm{halve}}(F') \le \Phi_{\mathrm{halve}}(F) + 4 \cdot \alpha(n) + 5$,
   - `uf_halve_amortized_alpha_bound`: $\mathrm{totalHalveSteps} \le m \cdot (4 \cdot \alpha(n) + 5)$.
-/

namespace S8S10.NonAbelianFindHalveAlpha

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

/-- Total bijections on a type `α` (diagrammatic composition: `mul f g` applies `f` then `g`). -/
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

/-- Canonical complemented dyadic points so Thompson's group $F$ instantiates `NonAbelianGroup`. -/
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
    · have hf : evalStepFwd m ⟨s, stk, hcan⟩ = ⟨s + 1, stk, hcan⟩ := by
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
      · have hb : evalStepBwd m ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
          simp [evalStepBwd, hlt, heq, heq1]
        rw [hb]
        have h1 : ¬ s - 1 < m := by omega
        have h2 : s - 1 ≠ m := by omega
        simp only [evalStepFwd, h1, h2, ↓reduceIte]
        exact CanonPoint.ext (by dsimp only; omega) rfl

/-- Thompson's group $F$ generator `x_m` as an element of `Bijection CanonPoint`. -/
def thompsonGen (m : Nat) : Bijection CanonPoint :=
  ⟨evalStepFwd m, evalStepBwd m, evalStepBwd_evalStepFwd m, evalStepFwd_evalStepBwd m⟩

/-- Machine-checked witness that Thompson's group $F$ is genuinely non-abelian:
    `x_0 * x_1 ≠ x_1 * x_0` (evaluated at `⟨0, [], rfl⟩`). -/
theorem thompsonF_nonabelian :
    NonAbelianGroup.mul (thompsonGen 0) (thompsonGen 1) ≠
    NonAbelianGroup.mul (thompsonGen 1) (thompsonGen 0) := by
  intro h
  have hp := congrArg (fun f => f.fwd ⟨0, [], rfl⟩) h
  have hslot := congrArg CanonPoint.slot hp
  simp [NonAbelianGroup.mul, thompsonGen, evalStepFwd] at hslot

/-! ============================================================================
    PART 1 — Non-Abelian Group-Weighted Disjoint-Set Forest:
             Exact Single-Pass `findHalve`, `unionByRankHalve`,
             Group-Cocycle Preservation & Logarithmic Rank Bound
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

theorem one_le_log2_succ {n : Nat} (hn : 1 ≤ n) : 1 ≤ Nat.log2 (n + 1) :=
  nat_le_log2_of_pow_le (by omega : 2 ^ 1 ≤ n + 1)

theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hpow : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha).mp (Nat.le_refl _)
    exact nat_le_log2_of_pow_le (Nat.le_trans hpow h)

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

/-- Subtraction-free subset-drop inequality on `Fin n`:
    whenever `g z ≤ f z` pointwise for all `z : Fin n` and `L : List (Fin n)` is `Nodup`,
    the total drop over `L` is bounded by the total drop over all `Fin n`:
    `(L.map f).sum + (finRange.map g).sum ≤ (L.map g).sum + (finRange.map f).sum`. -/
theorem sum_subset_drop_le_fin {n : Nat} (L : List (Fin n)) (hnd : L.Nodup) :
    ∀ (f g : Fin n → Nat), (∀ z : Fin n, g z ≤ f z) →
      (L.map f).sum + ((List.finRange n).map g).sum ≤
      (L.map g).sum + ((List.finRange n).map f).sum := by
  induction L with
  | nil =>
    intro f g hle
    simp only [List.map_nil, List.sum_nil, Nat.zero_add]
    exact sum_map_le_of_pointwise (List.finRange n) g f (fun z _ => hle z)
  | cons a tl ih =>
    intro f g hle
    have ⟨ha_not, hnd_tl⟩ := List.nodup_cons.mp hnd
    let g' : Fin n → Nat := fun z => if z = a then f a else g z
    have hupd : ((List.finRange n).map g').sum + g a =
                ((List.finRange n).map g).sum + f a := by
      have h := sum_map_update_fin g g' a (fun z hz => by simp [g', hz])
      have hga : g' a = f a := by simp [g']
      rw [hga] at h
      exact h
    have hle' : ∀ z : Fin n, g' z ≤ f z := by
      intro z
      by_cases hza : z = a
      · subst hza; simp [g']
      · simp only [g', hza, ↓reduceIte]; exact hle z
    have htl_eq : tl.map g' = tl.map g := by
      apply List.map_congr_left
      intro z hz
      have hza : z ≠ a := fun h => ha_not (h ▸ hz)
      simp [g', hza]
    have hih := ih hnd_tl f g' hle'
    rw [htl_eq] at hih
    simp only [List.map_cons, List.sum_cons]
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

theorem ValidRank.rank_le_parent {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) (x : Fin n) :
    F.rank x ≤ F.rank (F.parent x) := by
  by_cases hr : F.parent x = x
  · rw [hr]; exact Nat.le_refl _
  · exact Nat.le_of_lt (hV.rank_lt_parent x hr)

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

/-- Relative non-abelian group cocycle ratio between `y` and `x`:
    under ground potential `w(z) = G_z⁻¹ * G_{p(z)}`, `relRatio F y x = G_y⁻¹ * G_x`. -/
def relRatio {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) (y x : Fin n) : G :=
  NonAbelianGroup.mul (weightToRoot F y) (NonAbelianGroup.inv (weightToRoot F x))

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

/-- Ground-potential cocycle theorem: whenever every edge satisfies `w(x) = G_x⁻¹ * G_{parent x}`,
    `relRatio F y x = G_y⁻¹ * G_x` for any `x, y` in the same component. -/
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
    `ValidRank` + binomial size invariant `2 ^ rank r ≤ componentSize r`. -/
structure ValidWForest {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) : Prop where
  toValidRank : ValidRank F
  root_size_ge_pow : ∀ r : Fin n, F.parent r = r → 2 ^ (F.rank r) ≤ componentSize F r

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

/-! ### 1.2 Exact Single-Pass Non-Abelian Path Halving (`findHalve`, matching `ls10_bk_rs_v36`) -/

/-- Helper: re-parenting a single non-root node `x` to a higher-rank target `target` with weight
    `wNew` satisfying `rootOf F target = rootOf F x` and `wNew * weightToRoot F target = weightToRoot F x`
    preserves `ValidRank`, ALL `rootOf`, and ALL `weightToRoot`. -/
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

/-- Single-pass iterative path-halving `find` (exact production algorithm of `ls10_bk_rs_v36`):
    replaces `parent(x) := parent(parent(x))`, `w(x) := w(x) * w(parent(x))`,
    advances `x := newParent(x)`, and returns `(F', root, weightToRoot, steps)`. -/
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
    have hle := hV.rank_le_parent (F.parent x)
    omega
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

/-- **Theorem 1.1 (`findHalve` Exact Non-Abelian Cocycle Preservation & Validity):**
    Single-pass path halving preserves `ValidWForest`, returns exact `(rootOf F x, weightToRoot F x)`,
    terminates in `≤ Nat.log2 n + 1` steps, and preserves EVERY `rootOf`, `weightToRoot`,
    and non-abelian relative group cocycle `relRatio F' y z = relRatio F y z` ($G_y^{-1} G_z$). -/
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

/-! ### 1.3 Union-by-Rank with Path Halving (`linkRoots` & `unionByRankHalve`) -/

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

/-- Union-by-rank root linker given two roots `rx, ry` and desired edge weight `w_rx_to_ry`. -/
def linkRoots {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n)
    (rx ry : Fin n) (w_rx_to_ry : G) : WForest G n :=
  if rx = ry then F
  else if F.rank rx < F.rank ry then
    attachRoot F rx ry w_rx_to_ry 0
  else if F.rank ry < F.rank rx then
    attachRoot F ry rx (NonAbelianGroup.inv w_rx_to_ry) 0
  else
    attachRoot F rx ry w_rx_to_ry 1

/-- Non-abelian weighted `unionByRankHalve F y x delta`: merges components of `y` and `x`
    so `relRatio F' y x = delta` ($G_y^{-1} G_x = \delta$), using **path halving (`findHalve`)**
    and rank-guided linking, returning `(F', totalSteps)`. -/
def unionByRankHalve {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n)
    (y x : Fin n) (delta : G) : WForest G n × Nat :=
  let resX := findHalve F x
  let F1 := resX.1
  let rx := resX.2.1
  let wx := resX.2.2.1
  let s1 := resX.2.2.2
  let resY := findHalve F1 y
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

/-- **Theorem 1.2 (`unionByRankHalve` Exact Non-Abelian Cocycle Correctness):**
    Merging two distinct components `(y, x)` with constraint `delta` via `findHalve` + `linkRoots`:
    1. Preserves `ValidWForest`,
    2. Unites `rootOf F' x = rootOf F' y`,
    3. Establishes exact `relRatio F' y x = delta`,
    4. Preserves EVERY intra-component `relRatio F' v u = relRatio F v u`,
    5. Establishes exact cross-component transitive composition:
       `relRatio F' v u = relRatio F v y * delta * relRatio F x u`. -/
theorem unionByRankHalve_correct {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F)
    (y x : Fin n) (delta : G) (hdiff : rootOf F x ≠ rootOf F y) :
    let res := unionByRankHalve F y x delta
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
  unfold unionByRankHalve
  dsimp only
  have h1 := findHalve_correct hV x
  dsimp only at h1
  rcases h1 with ⟨hV1, hrx_eq, hwx_eq, _, hrt1, hwt1, hrel1⟩
  have h2 := findHalve_correct hV1 y
  dsimp only at h2
  rcases h2 with ⟨hV2, hry_eq, hwy_eq, _, hrt2, hwt2, hrel2⟩
  have hry_F : (findHalve (findHalve F x).1 y).2.1 = rootOf F y := by
    rw [hry_eq, hrt1 y]
  have hwy_F : (findHalve (findHalve F x).1 y).2.2.1 = weightToRoot F y := by
    rw [hwy_eq, hwt1 y]
  have hne : (findHalve F x).2.1 ≠ (findHalve (findHalve F x).1 y).2.1 := by
    rw [hrx_eq, hry_F]; exact hdiff
  rw [if_neg hne]
  have hrx_root : (findHalve (findHalve F x).1 y).1.parent (findHalve F x).2.1 =
      (findHalve F x).2.1 := by
    have : rootOf (findHalve (findHalve F x).1 y).1 x = (findHalve F x).2.1 := by
      rw [hrt2 x, hrt1 x, hrx_eq]
    rw [← this]
    exact rootOf_is_root hV2.toValidRank x
  have hry_root :
      (findHalve (findHalve F x).1 y).1.parent (findHalve (findHalve F x).1 y).2.1 =
      (findHalve (findHalve F x).1 y).2.1 := by
    have : rootOf (findHalve (findHalve F x).1 y).1 y =
        (findHalve (findHalve F x).1 y).2.1 := by
      rw [hrt2 y, hry_eq]
    rw [← this]
    exact rootOf_is_root hV2.toValidRank y
  have hlink := linkRoots_spec hV2 hrx_root hry_root hne
    (NonAbelianGroup.mul (NonAbelianGroup.inv (findHalve F x).2.2.1)
      (NonAbelianGroup.mul (NonAbelianGroup.inv delta)
        (findHalve (findHalve F x).1 y).2.2.1))
  dsimp only at hlink
  rcases hlink with ⟨hV', _, hintra, hcross⟩
  have hinv_wLink :
      NonAbelianGroup.inv
        (NonAbelianGroup.mul (NonAbelianGroup.inv (findHalve F x).2.2.1)
          (NonAbelianGroup.mul (NonAbelianGroup.inv delta)
            (findHalve (findHalve F x).1 y).2.2.1)) =
      NonAbelianGroup.mul (NonAbelianGroup.inv (findHalve (findHalve F x).1 y).2.2.1)
        (NonAbelianGroup.mul delta (findHalve F x).2.2.1) := by
    rw [NonAbelianGroup.inv_mul_rev, NonAbelianGroup.inv_mul_rev,
        NonAbelianGroup.inv_inv, NonAbelianGroup.inv_inv, NonAbelianGroup.mul_assoc]
  have hx2 : rootOf (findHalve (findHalve F x).1 y).1 x = (findHalve F x).2.1 := by
    rw [hrt2 x, hrt1 x, hrx_eq]
  have hy2 : rootOf (findHalve (findHalve F x).1 y).1 y =
      (findHalve (findHalve F x).1 y).2.1 := by
    rw [hrt2 y, hry_eq]
  have hxy := hcross x y hx2 hy2
  refine ⟨hV', hxy.1, ?_, ?_, ?_⟩
  · rw [hxy.2, hinv_wLink, hwt2 y, hwt1 y, ← hwy_F, hwt2 x, hwt1 x, ← hwx_eq]
    rw [NonAbelianGroup.mul_assoc, NonAbelianGroup.mul_inv_cancel_right,
        NonAbelianGroup.mul_inv_cancel_left]
  · intro u v huv
    have huv2 : rootOf (findHalve (findHalve F x).1 y).1 u =
        rootOf (findHalve (findHalve F x).1 y).1 v := by
      rw [hrt2 u, hrt1 u, hrt2 v, hrt1 v, huv]
    have hres := hintra u v huv2
    exact ⟨hres.1, by rw [hres.2, hrel2 v u, hrel1 v u]⟩
  · intro u v hu hv
    have hu2 : rootOf (findHalve (findHalve F x).1 y).1 u = (findHalve F x).2.1 := by
      rw [hrt2 u, hrt1 u, hu, hrx_eq]
    have hv2 : rootOf (findHalve (findHalve F x).1 y).1 v =
        (findHalve (findHalve F x).1 y).2.1 := by
      rw [hrt2 v, hrt1 v, hv, hry_F]
    have hres := hcross u v hu2 hv2
    refine ⟨hres.1, ?_⟩
    rw [hres.2, hinv_wLink, hwt2 v, hwt1 v, hwt2 u, hwt1 u, hwy_F, hwx_eq]
    unfold relRatio
    simp only [NonAbelianGroup.mul_assoc]

/-! ============================================================================
    PART 2 — Full Ackermann-Inverse Amortized Potential Bound $O(m \cdot \alpha(n))$
             Specifically for Path Halving (`findHalve` + `unionByRankHalve`)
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

/-- Ackermann fast-growing hierarchy (CLRS §21.4):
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

theorem ack_lt_of_lt_alpha {n j : Nat} (hj : j < alpha n) : ack j 1 < n :=
  alphaAux_min n n 0 j (fun _ h => absurd h (Nat.not_lt_zero _)) hj

theorem alpha_le_log2_succ (n : Nat) : alpha n ≤ Nat.log2 n + 1 := by
  cases h : alpha n with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlt : ack k 1 < n := ack_lt_of_lt_alpha (by omega)
    have hpow : 2 ^ k ≤ n := Nat.le_of_lt (Nat.lt_trans (two_pow_lt_ack_one k) hlt)
    have hlog := nat_le_log2_of_pow_le hpow
    omega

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

/-! ### 2.1 `maxBelow`, `levelOf`, `iterOf`, `nonRootPhi` & Combined Halving Drop Lemma -/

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

def levelOf (K r rp : Nat) : Nat :=
  maxBelow (fun k => decide (ack k r ≤ rp)) K

def iterOf (k r rp : Nat) : Nat :=
  maxBelow (fun i => decide (iterNat (ack k) i r ≤ rp)) r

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

theorem nonRootPhi_le (K r rp : Nat) : nonRootPhi K r rp ≤ K * r := by
  unfold nonRootPhi
  dsimp only
  have h1 : (K - levelOf K r rp) * r ≤ K * r := Nat.mul_le_mul_right r (Nat.sub_le K _)
  omega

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

/-- **Key New Lemma (Level-Jump Drop for Path Halving):**
    If `k1 = levelOf K r rp1 ≤ k' = levelOf K rp1 rp2`, then jumping the target rank from
    `rp1` to `rp2` drops `nonRootPhi K r` by AT LEAST `k' - k1`! -/
theorem nonRootPhi_level_jump_drop {K r rp1 rp2 : Nat}
    (hr : 1 ≤ r) (hlt1 : r < rp1) (hlt2 : rp1 < rp2)
    (hbound : rp2 < ack K r)
    (hlev : levelOf K r rp1 ≤ levelOf K rp1 rp2) :
    nonRootPhi K r rp2 + (levelOf K rp1 rp2 - levelOf K r rp1) ≤ nonRootPhi K r rp1 := by
  by_cases hkeq : levelOf K r rp1 = levelOf K rp1 rp2
  · have hzero : levelOf K rp1 rp2 - levelOf K r rp1 = 0 := by omega
    rw [hzero, Nat.add_zero]
    exact nonRootPhi_mono hr hlt1 (Nat.le_of_lt hlt2) hbound
  · have hspec2 : ack (levelOf K rp1 rp2) rp1 ≤ rp2 := levelOf_spec hlt2
    have hack_r : ack (levelOf K rp1 rp2) r ≤ rp2 :=
      Nat.le_trans (ack_mono_j (levelOf K rp1 rp2) (Nat.le_of_lt hlt1)) hspec2
    have hk'_le_K : levelOf K rp1 rp2 ≤ K := maxBelow_le _ K
    have hk2_ge : levelOf K rp1 rp2 ≤ levelOf K r rp2 :=
      maxBelow_ge (fun k => decide (ack k r ≤ rp2)) K (levelOf K rp1 rp2) hk'_le_K
        (decide_eq_true hack_r)
    have hk2_lt : levelOf K r rp2 < K := levelOf_lt (by omega) hbound
    have hi1_le : iterOf (levelOf K r rp1) r rp1 ≤ r := iterOf_le _ r rp1
    have hi2_pos : 1 ≤ iterOf (levelOf K r rp2) r rp2 := iterOf_pos hr (by omega)
    have hi2_le : iterOf (levelOf K r rp2) r rp2 ≤ r := iterOf_le _ r rp2
    have hd_pos : 1 ≤ levelOf K r rp2 - levelOf K r rp1 := by omega
    have hsplit : (K - levelOf K r rp1) * r =
        (K - levelOf K r rp2) * r + (levelOf K r rp2 - levelOf K r rp1) * r := by
      have hk_add : K - levelOf K r rp1 =
          (K - levelOf K r rp2) + (levelOf K r rp2 - levelOf K r rp1) := by omega
      rw [hk_add, Nat.add_mul]
    have hprod2_ge : r ≤ (K - levelOf K r rp2) * r := by
      have : 1 * r ≤ (K - levelOf K r rp2) * r := Nat.mul_le_mul_right r (by omega)
      simpa using this
    -- Core arithmetic identity: `d + r ≤ d * r + 1` (equivalent to `0 ≤ (d - 1) * (r - 1)`).
    have hmul_id : (levelOf K r rp2 - levelOf K r rp1) + r ≤
        (levelOf K r rp2 - levelOf K r rp1) * r + 1 := by
      have h1 : (levelOf K r rp2 - levelOf K r rp1 - 1) * 1 ≤
          (levelOf K r rp2 - levelOf K r rp1 - 1) * r :=
        Nat.mul_le_mul_left _ hr
      have h2 : (levelOf K r rp2 - levelOf K r rp1) * r =
          (levelOf K r rp2 - levelOf K r rp1 - 1) * r + r := by
        have hdd : levelOf K r rp2 - levelOf K r rp1 =
            (levelOf K r rp2 - levelOf K r rp1 - 1) + 1 := by omega
        conv => lhs; rw [hdd]
        rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_one] at h1
      omega
    unfold nonRootPhi
    dsimp only
    omega

/-- **Combined Halving Drop Theorem (`nonRootPhi_combined_halve_drop`):**
    Whenever `r ≥ 1`, `r < rp1 < rp2 < ack K r`, and `levelOf K r rp1 ≤ levelOf K rp1 rp2`,
    doubling the potential gives BOTH the `+ 1` step credit AND the full `k1 - k0` level-jump credit:
      `2 * nonRootPhi K r rp2 + (levelOf K rp1 rp2 - levelOf K r rp1) + 1 ≤ 2 * nonRootPhi K r rp1`. -/
theorem nonRootPhi_combined_halve_drop {K r rp1 rp2 : Nat}
    (hr : 1 ≤ r) (hlt1 : r < rp1) (hlt2 : rp1 < rp2)
    (hbound : rp2 < ack K r)
    (hlev : levelOf K r rp1 ≤ levelOf K rp1 rp2) :
    2 * nonRootPhi K r rp2 + (levelOf K rp1 rp2 - levelOf K r rp1) + 1 ≤
      2 * nonRootPhi K r rp1 := by
  have hspec1 : iterNat (ack (levelOf K r rp1)) (iterOf (levelOf K r rp1) r rp1) r ≤ rp1 :=
    iterOf_spec (Nat.le_of_lt hlt1)
  have hstep1 :
      ack (levelOf K r rp1) (iterNat (ack (levelOf K r rp1)) (iterOf (levelOf K r rp1) r rp1) r) ≤
      ack (levelOf K r rp1) rp1 :=
    ack_mono_j (levelOf K r rp1) hspec1
  have hstep2 : ack (levelOf K r rp1) rp1 ≤ ack (levelOf K rp1 rp2) rp1 :=
    ack_mono_k hlev rp1
  have hstep3 : ack (levelOf K rp1 rp2) rp1 ≤ rp2 := levelOf_spec hlt2
  have hjump :
      iterNat (ack (levelOf K r rp1)) (iterOf (levelOf K r rp1) r rp1 + 1) r ≤ rp2 :=
    Nat.le_trans hstep1 (Nat.le_trans hstep2 hstep3)
  have hdrop1 : nonRootPhi K r rp2 + 1 ≤ nonRootPhi K r rp1 :=
    nonRootPhi_strict_drop hr hlt1 (Nat.le_of_lt hlt2) hbound hjump
  have hdrop2 : nonRootPhi K r rp2 + (levelOf K rp1 rp2 - levelOf K r rp1) ≤ nonRootPhi K r rp1 :=
    nonRootPhi_level_jump_drop hr hlt1 hlt2 hbound hlev
  omega

/-! ### 2.2 Grandparent Potential `nodePhi2`, `forestPhi2`, `halvePhi` & `linkRoots` Bound -/

/-- Grandparent CLRS node potential `nodePhi2 K F x`:
    uses `F.rank (F.parent (F.parent x))` for every positive-rank non-root node `x`. -/
def nodePhi2 {G : Type} [NonAbelianGroup G] {n : Nat} (K : Nat) (F : WForest G n) (x : Fin n) : Nat :=
  if F.parent x = x ∨ F.rank x = 0 then
    K * F.rank x
  else
    nonRootPhi K (F.rank x) (F.rank (F.parent (F.parent x)))

/-- Unscaled grandparent potential sum over all `n` vertices. -/
def forestPhi2 {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) : Nat :=
  ((List.finRange n).map (nodePhi2 (alpha n) F)).sum

/-- Scaled path-halving potential `Φ_halve(F) = 2 * forestPhi2 F`. -/
def halvePhi {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) : Nat :=
  2 * forestPhi2 F

theorem forestPhi2_init (G : Type) [NonAbelianGroup G] (n : Nat) :
    forestPhi2 (initForest G n) = 0 := by
  unfold forestPhi2
  have hzero : ∀ x ∈ List.finRange n, nodePhi2 (alpha n) (initForest G n) x = 0 := by
    intro x _
    simp [nodePhi2, initForest]
  have hmap : (List.finRange n).map (nodePhi2 (alpha n) (initForest G n)) =
              (List.finRange n).map (fun _ => 0) :=
    List.map_congr_left hzero
  rw [hmap]
  clear hmap hzero
  induction (List.finRange n) with
  | nil => rfl
  | cons _ tl ih => simp [ih]

theorem halvePhi_init (G : Type) [NonAbelianGroup G] (n : Nat) :
    halvePhi (initForest G n) = 0 := by
  unfold halvePhi
  rw [forestPhi2_init G n]

theorem rank_lt_ack_alpha {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) {x : Fin n} (hr : 1 ≤ F.rank x) (y : Fin n) :
    F.rank y < ack (alpha n) (F.rank x) := by
  have h1 : F.rank y < n := hV.rank_lt_n y
  have h2 : n ≤ ack (alpha n) 1 := le_ack_alpha n
  have h3 : ack (alpha n) 1 ≤ ack (alpha n) (F.rank x) := ack_mono_j (alpha n) hr
  omega

/-- **Theorem 2.1 (`attachRoot` & `linkRoots` Grandparent Potential Bound):**
    Linking two roots increases `forestPhi2` by at most `alpha n * bump`, and therefore
    increases `halvePhi` by at most `2 * alpha n` for `linkRoots` (`bump ∈ {0, 1}`). -/
theorem attachRoot_forestPhi2_le {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F)
    (rChild rParent : Fin n) (wLink : G) (bump : Nat)
    (hrc : F.parent rChild = rChild) (hrp : F.parent rParent = rParent)
    (hne : rChild ≠ rParent)
    (hrk_lt : F.rank rChild < F.rank rParent + bump)
    (hpow : 2 ^ (F.rank rParent + bump) ≤ componentSize F rChild + componentSize F rParent) :
    forestPhi2 (attachRoot F rChild rParent wLink bump) ≤ forestPhi2 F + alpha n * bump := by
  have hspec := attachRoot_spec hV rChild rParent wLink bump hrc hrp hne hrk_lt hpow
  have hVR' := hspec.1.toValidRank
  have hVR := hV.toValidRank
  let F' := attachRoot F rChild rParent wLink bump
  let g : Fin n → Nat := fun z =>
    if z = rParent then nodePhi2 (alpha n) F rParent else nodePhi2 (alpha n) F' z
  have hupd := sum_map_update_fin (nodePhi2 (alpha n) F') g rParent (fun z hz => by simp [g, hz])
  have hgp : g rParent = nodePhi2 (alpha n) F rParent := by simp [g]
  have hle_sum : ((List.finRange n).map g).sum ≤ forestPhi2 F := by
    unfold forestPhi2
    apply sum_map_le_of_pointwise
    intro z _
    by_cases hzp : z = rParent
    · subst z; simp [g]
    · simp only [g, hzp, ↓reduceIte]
      by_cases hzc : z = rChild
      · subst z
        have hr0 : nodePhi2 (alpha n) F rChild = alpha n * F.rank rChild := by
          simp [nodePhi2, hrc]
        have hrk_eq : F'.rank rChild = F.rank rChild := by simp [F', attachRoot, hne]
        rw [hr0]
        unfold nodePhi2
        rw [hrk_eq]
        split
        · exact Nat.le_refl _
        · exact nonRootPhi_le _ _ _
      · have hp_eq : F'.parent z = F.parent z := by simp [F', attachRoot, hzc]
        have hrk_eq : F'.rank z = F.rank z := by simp [F', attachRoot, hzp]
        by_cases hbase : F.parent z = z ∨ F.rank z = 0
        · have hbase' : F'.parent z = z ∨ F'.rank z = 0 := by rw [hp_eq, hrk_eq]; exact hbase
          unfold nodePhi2
          rw [if_pos hbase', if_pos hbase, hrk_eq]
          exact Nat.le_refl _
        · have hbase' : ¬ (F'.parent z = z ∨ F'.rank z = 0) := by rw [hp_eq, hrk_eq]; exact hbase
          unfold nodePhi2
          rw [if_neg hbase', if_neg hbase, hrk_eq, hp_eq]
          have hnr : F.parent z ≠ z := fun h => hbase (Or.inl h)
          have hrpos : 1 ≤ F.rank z := by
            have : F.rank z ≠ 0 := fun h => hbase (Or.inr h)
            omega
          have hgp_lt : F.rank z < F.rank (F.parent (F.parent z)) := by
            have h1 := hVR.rank_lt_parent z hnr
            have h2 := hVR.rank_le_parent (F.parent z)
            omega
          have hgp_mono : F.rank (F.parent (F.parent z)) ≤ F'.rank (F'.parent (F.parent z)) := by
            by_cases hpc : F.parent z = rChild
            · rw [hpc, hrc]
              have hfp : F'.parent rChild = rParent := by simp [F', attachRoot]
              rw [hfp]
              have hrp' : F'.rank rParent = F.rank rParent + bump := by simp [F', attachRoot]
              rw [hrp']
              omega
            · have hfp : F'.parent (F.parent z) = F.parent (F.parent z) := by
                simp [F', attachRoot, hpc]
              rw [hfp]
              by_cases hgp_p : F.parent (F.parent z) = rParent
              · simp [F', attachRoot, hgp_p]
              · simp [F', attachRoot, hgp_p]
          have hbd : F'.rank (F'.parent (F.parent z)) < ack (alpha n) (F.rank z) := by
            have := rank_lt_ack_alpha hVR' (x := z) (by rw [hrk_eq]; exact hrpos)
              (F'.parent (F.parent z))
            rw [hrk_eq] at this
            exact this
          exact nonRootPhi_mono hrpos hgp_lt hgp_mono hbd
  have hfp_old : nodePhi2 (alpha n) F rParent = alpha n * F.rank rParent := by
    simp [nodePhi2, hrp]
  have hrp' : F'.parent rParent = rParent := by simp [F', attachRoot, hne.symm, hrp]
  have hfp_new : nodePhi2 (alpha n) F' rParent = alpha n * (F.rank rParent + bump) := by
    unfold nodePhi2
    rw [if_pos (Or.inl hrp')]
    simp [F', attachRoot]
  rw [hgp, hfp_old, hfp_new, Nat.mul_add] at hupd
  change ((List.finRange n).map (nodePhi2 (alpha n) F')).sum ≤ forestPhi2 F + alpha n * bump
  omega

theorem linkRoots_halvePhi_le {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F)
    {rx ry : Fin n} (hrx : F.parent rx = rx) (hry : F.parent ry = ry) (wLink : G) :
    halvePhi (linkRoots F rx ry wLink) ≤ halvePhi F + 2 * alpha n := by
  unfold halvePhi linkRoots
  by_cases heq : rx = ry
  · rw [if_pos heq]; omega
  · rw [if_neg heq]
    have hpx := hV.root_size_ge_pow rx hrx
    have hpy := hV.root_size_ge_pow ry hry
    by_cases h1 : F.rank rx < F.rank ry
    · rw [if_pos h1]
      have hpow0 : 2 ^ (F.rank ry + 0) ≤ componentSize F rx + componentSize F ry := by
        rw [Nat.add_zero]; omega
      have h := attachRoot_forestPhi2_le hV rx ry wLink 0 hrx hry heq (by omega) hpow0
      omega
    · rw [if_neg h1]
      by_cases h2 : F.rank ry < F.rank rx
      · rw [if_pos h2]
        have hpow0 : 2 ^ (F.rank rx + 0) ≤ componentSize F ry + componentSize F rx := by
          rw [Nat.add_zero]; omega
        have h := attachRoot_forestPhi2_le hV ry rx (NonAbelianGroup.inv wLink) 0 hry hrx
          (Ne.symm heq) (by omega) hpow0
        omega
      · rw [if_neg h2]
        have hrkeq : F.rank rx = F.rank ry := by omega
        have hpow1 : 2 ^ (F.rank ry + 1) ≤ componentSize F rx + componentSize F ry := by
          rw [Nat.pow_succ, Nat.mul_two]
          rw [hrkeq] at hpx
          omega
        have h := attachRoot_forestPhi2_le hV rx ry wLink 1 hrx hry heq (by omega) hpow1
        rw [Nat.mul_one] at h
        omega

/-! ### 2.3 Exact `halvePath` Characterization, Pointwise `nodePhi2` Monotonicity & Telescoping -/

/-- Exact list of vertices visited by `findHalveAux F fuel x` (jumping two parent pointers per step). -/
def halvePath {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) :
    Nat → Fin n → List (Fin n)
  | 0, x => [x]
  | fuel + 1, x =>
    if F.parent x = x then [x]
    else x :: halvePath F fuel (F.parent (F.parent x))

theorem halvePath_congr_ge {G : Type} [NonAbelianGroup G] {n : Nat}
    (F F1 : WForest G n) (hV : ValidRank F) :
    ∀ (fuel : Nat) (y : Fin n),
      (∀ z : Fin n, F.rank y ≤ F.rank z → F1.parent z = F.parent z) →
      halvePath F1 fuel y = halvePath F fuel y := by
  intro fuel
  induction fuel with
  | zero => intro y _; rfl
  | succ f ih =>
    intro y hge
    simp only [halvePath]
    have hpy : F1.parent y = F.parent y := hge y (Nat.le_refl _)
    rw [hpy]
    by_cases hr : F.parent y = y
    · rw [if_pos hr, if_pos hr]
    · rw [if_neg hr, if_neg hr]
      have hrp : F.rank y < F.rank (F.parent y) := hV.rank_lt_parent y hr
      have hpp : F1.parent (F.parent y) = F.parent (F.parent y) := hge (F.parent y) (by omega)
      rw [hpp]
      have hrgp : F.rank y < F.rank (F.parent (F.parent y)) := by
        have := hV.rank_le_parent (F.parent y); omega
      congr 1
      apply ih (F.parent (F.parent y))
      intro z hz
      exact hge z (by omega)

/-- Structural specification of `findHalveAux F fuel x` relative to `halvePath F fuel x`:
    - exact step count `res.2.2.2 = (halvePath F fuel x).length`,
    - `Nodup` and rank lower bound on `halvePath`,
    - exact parent-pointer update on `halvePath` and invariance below `F.rank x`,
    - global parent dichotomy `F'.parent z = F.parent z ∨ (F.parent z ≠ z ∧ F'.parent z = F.parent (F.parent z))`. -/
theorem findHalveAux_path_spec {G : Type} [NonAbelianGroup G] {n : Nat} :
    ∀ (fuel : Nat) (F : WForest G n) (_hV : ValidRank F) (x : Fin n),
      n - F.rank x ≤ fuel →
      let res := findHalveAux F fuel x
      let F' := res.1
      let L := halvePath F fuel x
      res.2.2.2 = L.length ∧
      L.Nodup ∧
      (∀ z ∈ L, F.rank x ≤ F.rank z) ∧
      (∀ z : Fin n, F.rank z < F.rank x → F'.parent z = F.parent z) ∧
      (∀ z ∈ L, F.parent z ≠ z → F'.parent z = F.parent (F.parent z)) ∧
      (∀ z : Fin n, F'.parent z = F.parent z ∨
        (F.parent z ≠ z ∧ F'.parent z = F.parent (F.parent z))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro F hV x hfuel
    have hlt := hV.rank_lt_n x
    omega
  | succ f ih =>
    intro F hV x hfuel
    simp only [findHalveAux, halvePath]
    by_cases hr : F.parent x = x
    · rw [if_pos hr, if_pos hr]
      refine ⟨rfl, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_, fun _ _ => rfl, ?_, fun _ => Or.inl rfl⟩
      · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact Nat.le_refl _
      · intro z hz hznr; simp only [List.mem_singleton] at hz; subst hz; exact absurd hr hznr
    · rw [if_neg hr, if_neg hr]
      have hst := findHalveStep_preserves hV hr
      rcases hst with ⟨hV1, hrk1, hrgp, _, _, _, _⟩
      have hgp_eq : (findHalveStep F x).2.1 = F.parent (F.parent x) := rfl
      rw [hgp_eq] at hrgp
      have hfu1 : n - (findHalveStep F x).1.rank (F.parent (F.parent x)) ≤ f := by
        rw [hrk1]; omega
      have hih := ih (findHalveStep F x).1 hV1 (F.parent (F.parent x)) hfu1
      dsimp only at hih
      rcases hih with ⟨hlen1, hnd1, hge1, hlow1, hon1, hdich1⟩
      have hpath_eq : halvePath (findHalveStep F x).1 f (F.parent (F.parent x)) =
          halvePath F f (F.parent (F.parent x)) := by
        apply halvePath_congr_ge F (findHalveStep F x).1 hV f (F.parent (F.parent x))
        intro z hz
        have hzx : z ≠ x := fun h => by subst h; omega
        simp [findHalveStep, hzx]
      rw [hpath_eq] at hlen1 hnd1 hge1 hon1
      have hge1' : ∀ z ∈ halvePath F f (F.parent (F.parent x)),
          F.rank (F.parent (F.parent x)) ≤ F.rank z := by
        intro z hz; have := hge1 z hz; rw [hrk1] at this; exact this
      have hx_not_mem : x ∉ halvePath F f (F.parent (F.parent x)) := by
        intro hmem
        have := hge1' x hmem
        omega
      refine ⟨by dsimp only; rw [hgp_eq, List.length_cons, hlen1],
              List.nodup_cons.mpr ⟨hx_not_mem, hnd1⟩,
              ?_, ?_, ?_, ?_⟩
      · intro z hz
        rw [List.mem_cons] at hz
        cases hz with
        | inl heq => subst z; exact Nat.le_refl _
        | inr htl => have := hge1' z htl; omega
      · intro z hz
        dsimp only
        rw [hgp_eq]
        have hlowz := hlow1 z (by rw [hrk1]; omega)
        have hzx : z ≠ x := fun h => by subst z; omega
        have hp1 : (findHalveStep F x).1.parent z = F.parent z := by simp [findHalveStep, hzx]
        rw [hlowz, hp1]
      · intro z hz hznr
        dsimp only
        rw [hgp_eq]
        rw [List.mem_cons] at hz
        cases hz with
        | inl heq =>
          subst z
          have hlowx := hlow1 x (by rw [hrk1]; exact hrgp)
          have hp1x : (findHalveStep F x).1.parent x = F.parent (F.parent x) := by
            simp [findHalveStep]
          rw [hlowx, hp1x]
        | inr htl =>
          have hzu1 : F.rank (F.parent (F.parent x)) ≤ F.rank z := hge1' z htl
          have hzx : z ≠ x := fun h => by subst z; omega
          have hp1z : (findHalveStep F x).1.parent z = F.parent z := by simp [findHalveStep, hzx]
          have hznr1 : (findHalveStep F x).1.parent z ≠ z := by rw [hp1z]; exact hznr
          have honz := hon1 z htl hznr1
          have hpx : F.parent z ≠ x := by
            intro h
            have h1 := hV.rank_lt_parent z hznr
            rw [h] at h1
            omega
          have hp1pz : (findHalveStep F x).1.parent (F.parent z) = F.parent (F.parent z) := by
            simp [findHalveStep, hpx]
          rw [honz, hp1z, hp1pz]
      · intro z
        dsimp only
        rw [hgp_eq]
        by_cases hzx : z = x
        · subst z
          have hlowx := hlow1 x (by rw [hrk1]; exact hrgp)
          have hp1x : (findHalveStep F x).1.parent x = F.parent (F.parent x) := by
            simp [findHalveStep]
          exact Or.inr ⟨hr, by rw [hlowx, hp1x]⟩
        · have hp1z : (findHalveStep F x).1.parent z = F.parent z := by simp [findHalveStep, hzx]
          cases hdich1 z with
          | inl hsame =>
            exact Or.inl (by rw [hsame, hp1z])
          | inr hstep =>
            rcases hstep with ⟨hznr1, hgp1⟩
            have hznr : F.parent z ≠ z := by rw [← hp1z]; exact hznr1
            by_cases hpx : F.parent z = x
            · have hrz_lt : F.rank z < F.rank x := by
                have := hV.rank_lt_parent z hznr; rw [hpx] at this; exact this
              have hlowz := hlow1 z (by rw [hrk1]; omega)
              exact Or.inl (by rw [hlowz, hp1z])
            · have hp1pz : (findHalveStep F x).1.parent (F.parent z) = F.parent (F.parent z) := by
                simp [findHalveStep, hpx]
              exact Or.inr ⟨hznr, by rw [hgp1, hp1z, hp1pz]⟩

/-- **Pointwise Monotonicity of `nodePhi2` under `findHalve`:**
    For EVERY node `z : Fin n`, `nodePhi2 (alpha n) F' z ≤ nodePhi2 (alpha n) F z`. -/
theorem findHalve_nodePhi2_mono {G : Type} [NonAbelianGroup G] {n : Nat}
    {F F' : WForest G n} (hV : ValidRank F) (hV' : ValidRank F')
    (hrk : F'.rank = F.rank)
    (hroots : ∀ z, F'.parent z = z ↔ F.parent z = z)
    (hdich : ∀ z, F'.parent z = F.parent z ∨
      (F.parent z ≠ z ∧ F'.parent z = F.parent (F.parent z)))
    (z : Fin n) :
    nodePhi2 (alpha n) F' z ≤ nodePhi2 (alpha n) F z := by
  by_cases hbase : F.parent z = z ∨ F.rank z = 0
  · have hbase' : F'.parent z = z ∨ F'.rank z = 0 := by
      rw [hroots z, hrk]; exact hbase
    unfold nodePhi2
    rw [if_pos hbase', if_pos hbase, hrk]
    exact Nat.le_refl _
  · have hbase' : ¬ (F'.parent z = z ∨ F'.rank z = 0) := by
      rw [hroots z, hrk]; exact hbase
    unfold nodePhi2
    rw [if_neg hbase', if_neg hbase, hrk]
    have hnr : F.parent z ≠ z := fun h => hbase (Or.inl h)
    have hrpos : 1 ≤ F.rank z := by
      have : F.rank z ≠ 0 := fun h => hbase (Or.inr h)
      omega
    have hgp_lt : F.rank z < F.rank (F.parent (F.parent z)) := by
      have h1 := hV.rank_lt_parent z hnr
      have h2 := hV.rank_le_parent (F.parent z)
      omega
    have hparent_mono : ∀ y : Fin n, F.rank (F.parent y) ≤ F.rank (F'.parent y) := by
      intro y
      cases hdich y with
      | inl h => rw [h]; exact Nat.le_refl _
      | inr h => rw [h.2]; exact hV.rank_le_parent (F.parent y)
    have hself_mono : ∀ y : Fin n, F.rank y ≤ F.rank (F'.parent y) := by
      intro y
      have := hV'.rank_le_parent y
      rw [hrk] at this
      exact this
    have hgp_mono : F.rank (F.parent (F.parent z)) ≤ F.rank (F'.parent (F'.parent z)) := by
      cases hdich z with
      | inl h => rw [h]; exact hparent_mono (F.parent z)
      | inr h => rw [h.2]; exact hself_mono (F.parent (F.parent z))
    have hbd : F.rank (F'.parent (F'.parent z)) < ack (alpha n) (F.rank z) :=
      rank_lt_ack_alpha hV hrpos (F'.parent (F'.parent z))
    exact nonRootPhi_mono hrpos hgp_lt hgp_mono hbd

/-- **Core Path-Halving Telescoping Theorem (`halvePath_telescope`):**
    For any positive-rank non-root node `x` with `n - F.rank x ≤ fuel`, the length of
    `L = halvePath F fuel x` is bounded by `2 + levelOf(x, gp(x))` plus twice the drop
    of `nodePhi2` along `L`! -/
theorem halvePath_telescope {G : Type} [NonAbelianGroup G] {n : Nat}
    {F F' : WForest G n} (hV : ValidRank F)
    (hrk : F'.rank = F.rank)
    (hroots : ∀ z, F'.parent z = z ↔ F.parent z = z)
    (hmono : ∀ z, nodePhi2 (alpha n) F' z ≤ nodePhi2 (alpha n) F z) :
    ∀ (fuel : Nat) (x : Fin n),
      n - F.rank x ≤ fuel →
      F.parent x ≠ x →
      1 ≤ F.rank x →
      (∀ z ∈ halvePath F fuel x, F.parent z ≠ z → F'.parent z = F.parent (F.parent z)) →
      let L := halvePath F fuel x
      L.length + 2 * (L.map (nodePhi2 (alpha n) F')).sum ≤
        2 + levelOf (alpha n) (F.rank x) (F.rank (F.parent (F.parent x))) +
          2 * (L.map (nodePhi2 (alpha n) F)).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hfuel _ _ _
    have := hV.rank_lt_n x
    omega
  | succ f ih =>
    intro x hfuel hnr hrx hon
    have hLx : halvePath F (f + 1) x = x :: halvePath F f (F.parent (F.parent x)) := by
      simp [halvePath, hnr]
    have hrgp : F.rank x < F.rank (F.parent (F.parent x)) := by
      have h1 := hV.rank_lt_parent x hnr
      have h2 := hV.rank_le_parent (F.parent x)
      omega
    have hfu1 : n - F.rank (F.parent (F.parent x)) ≤ f := by omega
    by_cases hu1r : F.parent (F.parent (F.parent x)) = F.parent (F.parent x)
    · -- Base case: `gp(x)` is the root, so `halvePath F (f + 1) x = [x, gp(x)]` (length 2).
      have hfpos : 1 ≤ f := by
        have := hV.rank_lt_n (F.parent (F.parent x)); omega
      have hLu1 : halvePath F f (F.parent (F.parent x)) = [F.parent (F.parent x)] := by
        cases f with
        | zero => omega
        | succ f' => simp [halvePath, hu1r]
      have hmx := hmono x
      have hmu1 := hmono (F.parent (F.parent x))
      dsimp only
      rw [hLx, hLu1]
      simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
                 List.sum_nil]
      omega
    · -- Inductive step: `u1 = gp(x)` is non-root, so `u2 = gp(u1)` exists!
      have hru1_pos : 1 ≤ F.rank (F.parent (F.parent x)) := by omega
      have hon_tl : ∀ z ∈ halvePath F f (F.parent (F.parent x)),
          F.parent z ≠ z → F'.parent z = F.parent (F.parent z) := by
        intro z hz hznr
        apply hon z _ hznr
        rw [hLx]
        exact List.mem_cons_of_mem x hz
      have hih := ih (F.parent (F.parent x)) hfu1 hu1r hru1_pos hon_tl
      dsimp only at hih ⊢
      rw [hLx]
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      by_cases hcmp :
          levelOf (alpha n) (F.rank (F.parent (F.parent x)))
            (F.rank (F.parent (F.parent (F.parent (F.parent x))))) <
          levelOf (alpha n) (F.rank x) (F.rank (F.parent (F.parent x)))
      · -- Strictly decreasing level (`k1 + 1 ≤ k0`): pays for the `+ 1` step directly!
        have hmx := hmono x
        omega
      · -- Non-decreasing level (`k0 ≤ k1`): `nodePhi2` at `x` drops by BOTH `+ 1` and `k1 - k0`!
        have hlev :
            levelOf (alpha n) (F.rank x) (F.rank (F.parent (F.parent x))) ≤
            levelOf (alpha n) (F.rank (F.parent (F.parent x)))
              (F.rank (F.parent (F.parent (F.parent (F.parent x))))) := by omega
        have hx_in : x ∈ halvePath F (f + 1) x := by rw [hLx]; exact List.mem_cons_self ..
        have hu1_in : F.parent (F.parent x) ∈ halvePath F (f + 1) x := by
          rw [hLx]
          apply List.mem_cons_of_mem x
          cases f with
          | zero => simp [halvePath]
          | succ f' => simp [halvePath, hu1r]
        have hpx' : F'.parent x = F.parent (F.parent x) := hon x hx_in hnr
        have hpu1' : F'.parent (F.parent (F.parent x)) =
            F.parent (F.parent (F.parent (F.parent x))) := hon (F.parent (F.parent x)) hu1_in hu1r
        have hnotx : ¬ (F.parent x = x ∨ F.rank x = 0) := by
          intro h; cases h with | inl h1 => exact hnr h1 | inr h2 => omega
        have hnotx' : ¬ (F'.parent x = x ∨ F'.rank x = 0) := by
          rw [hroots x, hrk]; exact hnotx
        have hphi_x : nodePhi2 (alpha n) F x =
            nonRootPhi (alpha n) (F.rank x) (F.rank (F.parent (F.parent x))) := by
          unfold nodePhi2; rw [if_neg hnotx]
        have hphi_x' : nodePhi2 (alpha n) F' x =
            nonRootPhi (alpha n) (F.rank x)
              (F.rank (F.parent (F.parent (F.parent (F.parent x))))) := by
          unfold nodePhi2; rw [if_neg hnotx', hpx', hpu1', hrk]
        have hru12 : F.rank (F.parent (F.parent x)) <
            F.rank (F.parent (F.parent (F.parent (F.parent x)))) := by
          have h1 := hV.rank_lt_parent (F.parent (F.parent x)) hu1r
          have h2 := hV.rank_le_parent (F.parent (F.parent (F.parent x)))
          omega
        have hbd : F.rank (F.parent (F.parent (F.parent (F.parent x)))) < ack (alpha n) (F.rank x) :=
          rank_lt_ack_alpha hV hrx (F.parent (F.parent (F.parent (F.parent x))))
        have hdrop := nonRootPhi_combined_halve_drop hrx hrgp hru12 hbd hlev
        rw [hphi_x, hphi_x']
        omega

/-- **Theorem 2.2 (Full $O(\alpha(n))$ Amortized Bound for `findHalve`):**
    For EVERY valid non-abelian weighted forest `F` on `n` vertices and EVERY `x : Fin n`:
      `steps(findHalve F x) + halvePhi F' ≤ halvePhi F + alpha n + 2`. -/
theorem findHalve_amortized_alpha {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F) (x : Fin n) :
    let res := findHalve F x
    res.2.2.2 + halvePhi res.1 ≤ halvePhi F + alpha n + 2 := by
  unfold findHalve halvePhi
  have hVR := hV.toValidRank
  have hspec := findHalveAux_spec n F hVR x (Nat.sub_le _ _)
  have hpspec := findHalveAux_path_spec n F hVR x (Nat.sub_le _ _)
  dsimp only at hspec hpspec ⊢
  rcases hspec with ⟨hVR', hrk', _, _, _, hroots', _, _⟩
  rcases hpspec with ⟨hsteps_eq, hnd, _, _, hon, hdich⟩
  have hmono : ∀ z : Fin n, nodePhi2 (alpha n) (findHalveAux F n x).1 z ≤ nodePhi2 (alpha n) F z :=
    fun z => findHalve_nodePhi2_mono hVR hVR' hrk' hroots' hdich z
  have hphi_le : forestPhi2 (findHalveAux F n x).1 ≤ forestPhi2 F :=
    sum_map_le_of_pointwise (List.finRange n)
      (nodePhi2 (alpha n) (findHalveAux F n x).1) (nodePhi2 (alpha n) F)
      (fun z _ => hmono z)
  by_cases hxr : F.parent x = x
  · have hn_eq : n = (n - 1) + 1 := by have := x.isLt; omega
    have hsteps1 : (findHalveAux F n x).2.2.2 = 1 := by
      rw [hsteps_eq]
      have hL : halvePath F n x = [x] :=
        (congrArg (fun f => halvePath F f x) hn_eq).trans (by simp [halvePath, hxr])
      rw [hL]; rfl
    rw [hsteps1]
    omega
  · by_cases hrx0 : F.rank x = 0
    · -- `x` has rank 0; step once to `gp(x)` which has `1 ≤ F.rank (gp(x))`.
      have hrgp : F.rank x < F.rank (F.parent (F.parent x)) := by
        have h1 := hVR.rank_lt_parent x hxr
        have h2 := hVR.rank_le_parent (F.parent x)
        omega
      have hru1_pos : 1 ≤ F.rank (F.parent (F.parent x)) := by omega
      have hn_eq : n = (n - 1) + 1 := by have := x.isLt; omega
      have hLx : halvePath F n x = x :: halvePath F (n - 1) (F.parent (F.parent x)) :=
        (congrArg (fun f => halvePath F f x) hn_eq).trans (by simp [halvePath, hxr])
      have hnd_u1 : (halvePath F (n - 1) (F.parent (F.parent x))).Nodup := by
        rw [hLx] at hnd
        exact (List.nodup_cons.mp hnd).2
      have hon_u1 : ∀ z ∈ halvePath F (n - 1) (F.parent (F.parent x)),
          F.parent z ≠ z → (findHalveAux F n x).1.parent z = F.parent (F.parent z) := by
        intro z hz hznr
        apply hon z _ hznr
        rw [hLx]
        exact List.mem_cons_of_mem x hz
      by_cases hu1r : F.parent (F.parent (F.parent x)) = F.parent (F.parent x)
      · have hn1_eq : n - 1 = (n - 2) + 1 := by
          have := hVR.rank_lt_n (F.parent (F.parent x)); omega
        have hLu1 : halvePath F (n - 1) (F.parent (F.parent x)) = [F.parent (F.parent x)] :=
          (congrArg (fun f => halvePath F f (F.parent (F.parent x))) hn1_eq).trans
            (by simp [halvePath, hu1r])
        have hsteps2 : (findHalveAux F n x).2.2.2 = 2 := by
          rw [hsteps_eq, hLx, hLu1]; rfl
        rw [hsteps2]
        omega
      · have hfu1' : n - F.rank (F.parent (F.parent x)) ≤ n - 1 := by omega
        have htel := halvePath_telescope hVR hrk' hroots' hmono (n - 1) (F.parent (F.parent x))
          hfu1' hu1r hru1_pos hon_u1
        dsimp only at htel
        have hsub := sum_subset_drop_le_fin (halvePath F (n - 1) (F.parent (F.parent x))) hnd_u1
          (nodePhi2 (alpha n) F) (nodePhi2 (alpha n) (findHalveAux F n x).1) hmono
        have hlvl_lt :
            levelOf (alpha n) (F.rank (F.parent (F.parent x)))
              (F.rank (F.parent (F.parent (F.parent (F.parent x))))) < alpha n := by
          have hlt1 : F.rank (F.parent (F.parent x)) <
              F.rank (F.parent (F.parent (F.parent (F.parent x)))) := by
            have h1 := hVR.rank_lt_parent (F.parent (F.parent x)) hu1r
            have h2 := hVR.rank_le_parent (F.parent (F.parent (F.parent x)))
            omega
          exact levelOf_lt hlt1
            (rank_lt_ack_alpha hVR hru1_pos (F.parent (F.parent (F.parent (F.parent x)))))
        have hsteps_succ : (findHalveAux F n x).2.2.2 =
            (halvePath F (n - 1) (F.parent (F.parent x))).length + 1 := by
          rw [hsteps_eq, hLx, List.length_cons]
        unfold forestPhi2 at *
        omega
    · -- `1 ≤ F.rank x`: apply `halvePath_telescope` directly to `x`!
      have hrx_pos : 1 ≤ F.rank x := by omega
      have htel := halvePath_telescope hVR hrk' hroots' hmono n x (Nat.sub_le _ _) hxr hrx_pos hon
      dsimp only at htel
      have hsub := sum_subset_drop_le_fin (halvePath F n x) hnd
        (nodePhi2 (alpha n) F) (nodePhi2 (alpha n) (findHalveAux F n x).1) hmono
      have hlvl_lt : levelOf (alpha n) (F.rank x) (F.rank (F.parent (F.parent x))) < alpha n := by
        have hlt1 : F.rank x < F.rank (F.parent (F.parent x)) := by
          have h1 := hVR.rank_lt_parent x hxr
          have h2 := hVR.rank_le_parent (F.parent x)
          omega
        exact levelOf_lt hlt1 (rank_lt_ack_alpha hVR hrx_pos (F.parent (F.parent x)))
      unfold forestPhi2 at *
      omega

/-- **Theorem 2.3 (Full $O(\alpha(n))$ Amortized Bound for `unionByRankHalve`):**
    For EVERY valid non-abelian weighted forest `F` on `n` vertices, any `y x : Fin n`, and any `delta : G`:
      `ValidWForest F'` AND `steps + halvePhi F' ≤ halvePhi F + 4 * alpha n + 5`. -/
theorem unionByRankHalve_amortized_alpha {G : Type} [NonAbelianGroup G] {n : Nat}
    {F : WForest G n} (hV : ValidWForest F) (y x : Fin n) (delta : G) :
    let res := unionByRankHalve F y x delta
    ValidWForest res.1 ∧
    res.2 + halvePhi res.1 ≤ halvePhi F + 4 * alpha n + 5 := by
  unfold unionByRankHalve
  dsimp only
  have h1c := findHalve_correct hV x
  dsimp only at h1c
  have h1a := findHalve_amortized_alpha hV x
  dsimp only at h1a
  have h2c := findHalve_correct h1c.1 y
  dsimp only at h2c
  have h2a := findHalve_amortized_alpha h1c.1 y
  dsimp only at h2a
  by_cases heq : (findHalve F x).2.1 = (findHalve (findHalve F x).1 y).2.1
  · rw [if_pos heq]
    refine ⟨h2c.1, ?_⟩
    dsimp only
    omega
  · rw [if_neg heq]
    have hrx_root : (findHalve (findHalve F x).1 y).1.parent (findHalve F x).2.1 =
        (findHalve F x).2.1 := by
      have : rootOf (findHalve (findHalve F x).1 y).1 x = (findHalve F x).2.1 := by
        rw [h2c.2.2.2.2.1 x, h1c.2.2.2.2.1 x, h1c.2.1]
      rw [← this]
      exact rootOf_is_root h2c.1.toValidRank x
    have hry_root :
        (findHalve (findHalve F x).1 y).1.parent (findHalve (findHalve F x).1 y).2.1 =
        (findHalve (findHalve F x).1 y).2.1 := by
      have : rootOf (findHalve (findHalve F x).1 y).1 y =
          (findHalve (findHalve F x).1 y).2.1 := by
        rw [h2c.2.2.2.2.1 y, h2c.2.1]
      rw [← this]
      exact rootOf_is_root h2c.1.toValidRank y
    have hlinkV := (linkRoots_spec h2c.1 hrx_root hry_root heq
      (NonAbelianGroup.mul (NonAbelianGroup.inv (findHalve F x).2.2.1)
        (NonAbelianGroup.mul (NonAbelianGroup.inv delta)
          (findHalve (findHalve F x).1 y).2.2.1))).1
    have hlinkP := linkRoots_halvePhi_le h2c.1 hrx_root hry_root
      (NonAbelianGroup.mul (NonAbelianGroup.inv (findHalve F x).2.2.1)
        (NonAbelianGroup.mul (NonAbelianGroup.inv delta)
          (findHalve (findHalve F x).1 y).2.2.1))
    refine ⟨hlinkV, ?_⟩
    dsimp only
    omega

/-! ### 2.4 Interleaved Trace Telescoping: `totalHalveSteps ≤ m * (4 * alpha n + 5)` -/

/-- Sequence of operations on a non-abelian group-weighted Union-Find forest. -/
inductive UFOp (G : Type) (n : Nat) where
  | find (x : Fin n)
  | union (y x : Fin n) (delta : G)

/-- Execute an interleaved sequence of `findHalve` and `unionByRankHalve` operations,
    returning `(finalForest, totalHalveSteps)`. -/
def execUFHalveTrace {G : Type} [NonAbelianGroup G] {n : Nat} :
    WForest G n → List (UFOp G n) → WForest G n × Nat
  | F, [] => (F, 0)
  | F, .find x :: rest =>
    let res := findHalve F x
    let tail := execUFHalveTrace res.1 rest
    (tail.1, res.2.2.2 + tail.2)
  | F, .union y x delta :: rest =>
    let res := unionByRankHalve F y x delta
    let tail := execUFHalveTrace res.1 rest
    (tail.1, res.2 + tail.2)

theorem execUFHalveTrace_telescope {G : Type} [NonAbelianGroup G] {n : Nat}
    (ops : List (UFOp G n)) :
    ∀ (F : WForest G n), ValidWForest F →
      let res := execUFHalveTrace F ops
      ValidWForest res.1 ∧
      res.2 + halvePhi res.1 ≤ halvePhi F + ops.length * (4 * alpha n + 5) := by
  induction ops with
  | nil =>
    intro F hV
    exact ⟨hV, by simp [execUFHalveTrace]⟩
  | cons op rest ih =>
    intro F hV
    cases op with
    | find x =>
      simp only [execUFHalveTrace, List.length_cons]
      have hc := findHalve_correct hV x
      have ha := findHalve_amortized_alpha hV x
      have htail := ih (findHalve F x).1 hc.1
      dsimp only at hc ha htail ⊢
      refine ⟨htail.1, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | union y x delta =>
      simp only [execUFHalveTrace, List.length_cons]
      have ha := unionByRankHalve_amortized_alpha hV y x delta
      have htail := ih (unionByRankHalve F y x delta).1 ha.1
      dsimp only at ha htail ⊢
      refine ⟨htail.1, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Theorem 2.4 (Full $O(m \cdot \alpha(n))$ Amortized Bound for Non-Abelian Path Halving):**
    Starting from `initForest G n` over ANY non-abelian group `G` (including Thompson's group $F$),
    ANY interleaved sequence `ops` of `m` `findHalve` and `unionByRankHalve` operations preserves
    `ValidWForest` (and `rank x ≤ Nat.log2 n`) and finishes in total deterministic steps:
      `totalHalveSteps ≤ m * (4 * alpha n + 5)`. -/
theorem uf_halve_amortized_alpha_bound {G : Type} [NonAbelianGroup G] (n : Nat)
    (ops : List (UFOp G n)) :
    let res := execUFHalveTrace (initForest G n) ops
    ValidWForest res.1 ∧
    (∀ x : Fin n, res.1.rank x ≤ Nat.log2 n) ∧
    res.2 ≤ ops.length * (4 * alpha n + 5) := by
  have htel := execUFHalveTrace_telescope ops (initForest G n) (initForest_valid G n)
  dsimp only at htel ⊢
  rw [halvePhi_init G n, Nat.zero_add] at htel
  refine ⟨htel.1, fun x => validWForest_rank_le_log2 htel.1 x, by omega⟩

/-! ============================================================================
    PART 3 — Persistent Sharing Obstruction (`rc > 1`) vs. `rc == 1` &
             Monotonic Global `OnceLock` Rescue for Path Halving (`findHalve`)
    ============================================================================ -/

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

/-- Exact path depth (number of edges to root) of `x` in `F`. -/
def depthAux {G : Type} [NonAbelianGroup G] {n : Nat} (F : WForest G n) :
    Nat → Fin n → Nat
  | 0, _ => 0
  | fuel + 1, x =>
    if F.parent x = x then 0
    else 1 + depthAux F fuel (F.parent x)

theorem depthAux_fuel_indep {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) :
    ∀ (f1 f2 : Nat) (x : Fin n),
      n - F.rank x ≤ f1 → n - F.rank x ≤ f2 →
      depthAux F f1 x = depthAux F f2 x := by
  intro f1
  induction f1 with
  | zero => intro f2 x h1 _; have := hV.rank_lt_n x; omega
  | succ f1 ih =>
    intro f2 x h1 h2
    cases f2 with
    | zero => have := hV.rank_lt_n x; omega
    | succ f2 =>
      simp only [depthAux]
      by_cases hr : F.parent x = x
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        have hrp := hV.rank_lt_parent x hr
        rw [ih f2 (F.parent x) (by omega) (by omega)]

/-- Exact relation between `halvePath` length and `depthAux`:
    for every `ValidRank F`, `(halvePath F fuel x).length = (depthAux F fuel x + 1) / 2 + 1`. -/
theorem halvePath_length_eq_depth {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) :
    ∀ (fuel : Nat) (x : Fin n), n - F.rank x ≤ fuel →
      (halvePath F fuel x).length = (depthAux F fuel x + 1) / 2 + 1 := by
  intro fuel
  induction fuel with
  | zero => intro x hf; have := hV.rank_lt_n x; omega
  | succ f ih =>
    intro x hf
    simp only [halvePath, depthAux]
    by_cases hr : F.parent x = x
    · rw [if_pos hr, if_pos hr]; rfl
    · rw [if_neg hr, if_neg hr]
      have hrp := hV.rank_lt_parent x hr
      by_cases hpr : F.parent (F.parent x) = F.parent x
      · have hdp : depthAux F f (F.parent x) = 0 := by
          cases f with
          | zero => have := hV.rank_lt_n (F.parent x); omega
          | succ f' => simp [depthAux, hpr]
        have hlu : (halvePath F f (F.parent (F.parent x))).length = 1 := by
          rw [hpr]
          cases f with
          | zero => have := hV.rank_lt_n (F.parent x); omega
          | succ f' => simp [halvePath, hpr]
        rw [List.length_cons, hlu, hdp]
      · have hrgp := hV.rank_lt_parent (F.parent x) hpr
        cases f with
        | zero => have := hV.rank_lt_n (F.parent x); omega
        | succ f' =>
          have hdp : depthAux F (f' + 1) (F.parent x) = 1 + depthAux F f' (F.parent (F.parent x)) := by
            simp [depthAux, hpr]
          have hdep_indep : depthAux F f' (F.parent (F.parent x)) =
              depthAux F (f' + 1) (F.parent (F.parent x)) :=
            depthAux_fuel_indep hV f' (f' + 1) (F.parent (F.parent x)) (by omega) (by omega)
          have hrec := ih (F.parent (F.parent x)) (by omega)
          rw [List.length_cons, hrec, hdp, hdep_indep]
          omega

theorem findHalve_steps_eq_depth {G : Type} [NonAbelianGroup G] {n : Nat} {F : WForest G n}
    (hV : ValidRank F) (x : Fin n) :
    (findHalve F x).2.2.2 = (depthAux F n x + 1) / 2 + 1 := by
  unfold findHalve
  have h1 := (findHalveAux_path_spec n F hV x (Nat.sub_le _ _)).1
  have h2 := halvePath_length_eq_depth hV n x (Nat.sub_le _ _)
  rw [h1, h2]

/-! ### 3.1 Constructive Valid Union-by-Rank `binomialForest G k` & Exact `findHalve` Sharing Obstruction -/

def binomRoot (k : Nat) : Fin (2 ^ k) :=
  ⟨2 ^ k - 1, by
    have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    omega⟩

def binomLeaf (k : Nat) : Fin (2 ^ k) :=
  ⟨0, Nat.pow_pos (by decide : 0 < 2)⟩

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

theorem binomialForest_spec_halve (G : Type) [NonAbelianGroup G] (k : Nat) :
    let F := binomialForest G k
    ValidWForest F ∧
    F.parent (binomRoot k) = binomRoot k ∧
    F.rank (binomRoot k) = k ∧
    (∀ z : Fin (2 ^ k), F.parent z = z → z = binomRoot k) ∧
    (∀ z : Fin (2 ^ k), rootOf F z = binomRoot k) ∧
    depthAux F (2 ^ k) (binomLeaf k) = k := by
  induction k with
  | zero =>
    have hV := initForest_valid G 1
    refine ⟨hV, rfl, rfl, ?_, ?_, ?_⟩
    · intro z _
      apply Fin.ext; have := z.isLt; simp only [binomRoot]; omega
    · intro z
      have hz : z = binomRoot 0 := by
        apply Fin.ext; have := z.isLt; simp only [binomRoot]; omega
      subst hz
      exact rootOf_root hV.toValidRank rfl
    · simp [binomialForest, initForest, depthAux]
  | succ k ih =>
    rcases ih with ⟨hVk, hroot_k, hrk_k, huniq_k, hall_k, hdep_k⟩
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
    have hdep_shift : ∀ (fuel : Nat) (x : Fin (2 ^ k)), 2 ^ k - (binomialForest G k).rank x ≤ fuel →
        depthAux (binomialForest G (k + 1)) (fuel + 1) ⟨x.val, by omega⟩ =
        depthAux (binomialForest G k) fuel x + 1 := by
      intro fuel
      induction fuel with
      | zero => intro x hf; have := hVk.toValidRank.rank_lt_n x; omega
      | succ f ihf =>
        intro x hf
        by_cases hxr : (binomialForest G k).parent x = x
        · have hx_val : x.val = 2 ^ k - 1 := congrArg Fin.val (huniq_k x hxr)
          have hnr' : (binomialForest G (k + 1)).parent ⟨x.val, by omega⟩ ≠ ⟨x.val, by omega⟩ := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [binomialForest] at hv
            rw [dif_pos x.isLt, if_pos hx_val] at hv
            dsimp only at hv; omega
          have hp' : (binomialForest G (k + 1)).parent ⟨x.val, by omega⟩ = binomRoot (k + 1) := by
            apply Fin.ext; simp only [binomialForest, binomRoot]; rw [dif_pos x.isLt, if_pos hx_val]
          have hlhs : depthAux (binomialForest G (k + 1)) (f + 1 + 1) ⟨x.val, by omega⟩ =
              1 + depthAux (binomialForest G (k + 1)) (f + 1) (binomRoot (k + 1)) := by
            conv => lhs; unfold depthAux
            rw [if_neg hnr', hp']
          have hrhs : depthAux (binomialForest G k) (f + 1) x = 0 := by
            unfold depthAux; rw [if_pos hxr]
          have hbase : depthAux (binomialForest G (k + 1)) (f + 1) (binomRoot (k + 1)) = 0 := by
            unfold depthAux; rw [if_pos hp_root']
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
            apply Fin.ext; simp only [binomialForest]; rw [dif_pos x.isLt, if_neg hx_ne]
          have hlhs : depthAux (binomialForest G (k + 1)) (f + 1 + 1) ⟨x.val, by omega⟩ =
              1 + depthAux (binomialForest G (k + 1)) (f + 1) ⟨((binomialForest G k).parent x).val, by omega⟩ := by
            conv => lhs; unfold depthAux
            rw [if_neg hnr', hp']
          have hrhs : depthAux (binomialForest G k) (f + 1) x =
              1 + depthAux (binomialForest G k) f ((binomialForest G k).parent x) := by
            conv => lhs; unfold depthAux
            rw [if_neg hxr]
          have hrp := hVk.toValidRank.rank_lt_parent x hxr
          have hrec := ihf ((binomialForest G k).parent x) (by omega)
          rw [hlhs, hrhs, hrec]
          omega
    have hdep' : depthAux (binomialForest G (k + 1)) (2 ^ (k + 1)) (binomLeaf (k + 1)) = k + 1 := by
      have hf_ge : 2 ^ k - (binomialForest G k).rank (binomLeaf k) ≤ 2 ^ (k + 1) - 1 := by omega
      have h1 := hdep_shift (2 ^ (k + 1) - 1) (binomLeaf k) hf_ge
      have h2m1 : 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) := by omega
      rw [h2m1] at h1
      have hleaf_eq : (⟨(binomLeaf k).val, by omega⟩ : Fin (2 ^ (k + 1))) = binomLeaf (k + 1) := rfl
      rw [hleaf_eq] at h1
      have hf_eq := depthAux_fuel_indep hVk.toValidRank (2 ^ (k + 1) - 1) (2 ^ k) (binomLeaf k)
        hf_ge (Nat.sub_le _ _)
      rw [h1, hf_eq, hdep_k]
    exact ⟨hVF', hp_root', hrk_root', huniq', hall', hdep'⟩

/-- Under persistent copy-on-write / rollback sharing (`rc > 1`), each reader queries the
    immutable snapshot `F_snap` using `findHalve` without persisting its halving updates. -/
def execSharedRollbackHalve {G : Type} [NonAbelianGroup G] {n : Nat}
    (F_snap : WForest G n) : List (Fin n) → Nat
  | [] => 0
  | q :: rest => (findHalve F_snap q).2.2.2 + execSharedRollbackHalve F_snap rest

/-- Under single-owner (`rc == 1`) or semantically-pure interior-mutable sharing, each `findHalve`
    persists its halving updates before the next query runs. -/
def execSingleOwnerHalveFinds {G : Type} [NonAbelianGroup G] {n : Nat} :
    WForest G n → List (Fin n) → WForest G n × Nat
  | F, [] => (F, 0)
  | F, q :: rest =>
    let res := findHalve F q
    let tail := execSingleOwnerHalveFinds res.1 rest
    (tail.1, res.2.2.2 + tail.2)

/-- **Theorem 3.1 (Exact Persistent Sharing Obstruction for `findHalve`):**
    On `binomialForest G k` ($n = 2^k$), `m` repeated `findHalve` queries under persistent
    sharing (`rc > 1`) incur exact work `m * ((Nat.log2 n + 1) / 2 + 1)`. -/
theorem sharing_obstruction_halve_exact (G : Type) [NonAbelianGroup G] (k m : Nat) :
    let F := binomialForest G k
    ValidWForest F ∧
    execSharedRollbackHalve F (List.replicate m (binomLeaf k)) =
      m * ((Nat.log2 (2 ^ k) + 1) / 2 + 1) := by
  have hspec := binomialForest_spec_halve G k
  dsimp only at hspec
  have hsteps : (findHalve (binomialForest G k) (binomLeaf k)).2.2.2 = (k + 1) / 2 + 1 := by
    rw [findHalve_steps_eq_depth hspec.1.toValidRank, hspec.2.2.2.2.2]
  refine ⟨hspec.1, ?_⟩
  rw [nat_log2_two_pow k]
  induction m with
  | zero => simp [execSharedRollbackHalve]
  | succ m ih =>
    simp only [List.replicate_succ, execSharedRollbackHalve, hsteps, ih, Nat.succ_mul]
    omega

theorem quadratic_five_le_two_pow (C : Nat) : C * (C + 5) ≤ 2 ^ (C + 2) := by
  induction C with
  | zero => decide
  | succ C ih =>
    cases C with
    | zero => decide
    | succ C' =>
      cases C' with
      | zero => decide
      | succ C'' =>
        have hstep : (C'' + 3) * (C'' + 8) ≤ 2 * ((C'' + 2) * (C'' + 7)) := by
          have h1 : (C'' + 3) * (C'' + 8) = C'' * C'' + 11 * C'' + 24 := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          have h2 : 2 * ((C'' + 2) * (C'' + 7)) = 2 * (C'' * C'') + 18 * C'' + 28 := by
            simp only [Nat.add_mul, Nat.mul_add]; omega
          omega
        have hpow : 2 ^ (C'' + 1 + 1 + 1 + 2) = 2 * 2 ^ (C'' + 1 + 1 + 2) := by
          have : C'' + 1 + 1 + 1 + 2 = (C'' + 1 + 1 + 2) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        have h1 : (C'' + 1 + 1 + 1) * (C'' + 1 + 1 + 1 + 5) = (C'' + 3) * (C'' + 8) := rfl
        have h2 : (C'' + 1 + 1) * (C'' + 1 + 1 + 5) = (C'' + 2) * (C'' + 7) := rfl
        rw [h2] at ih
        rw [hpow, h1]
        omega

/-- **Theorem 3.2 (Strict Asymptotic Separation — Persistent Sharing Breaks $O(m \cdot \alpha(n))$ for `findHalve`):**
    For EVERY constant `C : Nat`, there exists `k : Nat` and a valid union-by-rank forest on
    `n = 2 ^ k` vertices such that for EVERY `m ≥ 1`, persistent rollback sharing (`rc > 1`)
    strictly exceeds `m * (C * (alpha n + 1))`. -/
theorem sharing_obstruction_halve_breaks_alpha (G : Type) [NonAbelianGroup G] (C : Nat) :
    ∃ (k : Nat),
      let n := 2 ^ k
      let F := binomialForest G k
      ValidWForest F ∧
      ∀ (m : Nat), 1 ≤ m →
        m * (C * (alpha n + 1)) < execSharedRollbackHalve F (List.replicate m (binomLeaf k)) := by
  let k := ack (C + 3) 1
  refine ⟨k, ?_, ?_⟩
  · exact (binomialForest_spec_halve G k).1
  · intro m hm
    have hcost := (sharing_obstruction_halve_exact G k m).2
    rw [hcost, nat_log2_two_pow k]
    have h2k_le : 2 ^ k ≤ ack (C + 4) 1 := by
      have h1 : 2 ^ k ≤ ack 2 k := by
        rw [ack_two_eq_formula]
        have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have h3 : 2 ^ (k + 1) * 1 ≤ 2 ^ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
        rw [h2] at h3 ⊢
        rw [Nat.mul_one] at h3
        omega
      have h2 : ack 2 k ≤ ack (C + 3) k := ack_mono_k (by omega : 2 ≤ C + 3) k
      have h3 : ack (C + 3) k = ack (C + 4) 1 := by
        change ack (C + 3) (ack (C + 3) 1) = ack (C + 4) 1
        conv => rhs; unfold ack; simp only [iterNat]
      omega
    have halpha_le : alpha (2 ^ k) ≤ C + 4 := alpha_le_of_le_ack h2k_le
    have hk_gt : 2 ^ (C + 3) < k := two_pow_lt_ack_one (C + 3)
    have hquad : C * (C + 5) ≤ 2 ^ (C + 2) := quadratic_five_le_two_pow C
    have hpow3 : 2 ^ (C + 3) = 2 * 2 ^ (C + 2) := by
      have : C + 3 = (C + 2) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hper : C * (alpha (2 ^ k) + 1) < (k + 1) / 2 + 1 := by
      have : C * (alpha (2 ^ k) + 1) ≤ C * (C + 5) := Nat.mul_le_mul_left C (by omega)
      omega
    have hmul : m * (C * (alpha (2 ^ k) + 1)) + m ≤ m * ((k + 1) / 2 + 1) := by
      have : m * (C * (alpha (2 ^ k) + 1) + 1) ≤ m * ((k + 1) / 2 + 1) :=
        Nat.mul_le_mul_left m (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    omega

/-- **Theorem 3.3 (Semantically-Pure Interior Path Halving Rescue Across Shared Readers):**
    Because `findHalve` preserves `rootOf`, `weightToRoot`, and `relRatio` for EVERY node,
    sharing a single interior-mutable forest across arbitrarily many readers (`rc > 1`) or
    running single-owner (`rc == 1`) is 100% observationally pure while achieving the full
    inverse-Ackermann amortized bound `steps + halvePhi F' ≤ halvePhi F0 + qs.length * (alpha n + 2)`! -/
theorem interior_mutable_shared_halve_pure_and_alpha {G : Type} [NonAbelianGroup G] {n : Nat}
    (F0 : WForest G n) (hV0 : ValidWForest F0) (qs : List (Fin n)) :
    let res := execSingleOwnerHalveFinds F0 qs
    ValidWForest res.1 ∧
    (∀ z, rootOf res.1 z = rootOf F0 z) ∧
    (∀ z, weightToRoot res.1 z = weightToRoot F0 z) ∧
    (∀ y z, relRatio res.1 y z = relRatio F0 y z) ∧
    res.2 + halvePhi res.1 ≤ halvePhi F0 + qs.length * (alpha n + 2) := by
  induction qs generalizing F0 with
  | nil =>
    exact ⟨hV0, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, by simp [execSingleOwnerHalveFinds]⟩
  | cons q rest ih =>
    simp only [execSingleOwnerHalveFinds, List.length_cons]
    have hc := findHalve_correct hV0 q
    have ha := findHalve_amortized_alpha hV0 q
    dsimp only at hc ha
    have htail := ih (findHalve F0 q).1 hc.1
    dsimp only at htail
    refine ⟨htail.1,
            fun z => (htail.2.1 z).trans (hc.2.2.2.2.1 z),
            fun z => (htail.2.2.1 z).trans (hc.2.2.2.2.2.1 z),
            fun y z => (htail.2.2.2.1 y z).trans (hc.2.2.2.2.2.2 y z), ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ### 3.2 Monotonic Global `OnceLock` Write-Once Store & Rescue -/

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

/-- **Theorem 3.4 (`OnceLock` Rescues Persistent Sharing for `findHalve`):**
    On `binomialForest G k` with ANY `m` shared readers (`rc > 1`) querying `binomLeaf k`,
    global write-once `OnceLock` drops total cost from `m * ((k + 1) / 2 + 1)` to
    `≤ m + ((k + 1) / 2 + 1)`. -/
theorem onceLock_rescues_binomial_halve_sharing (G : Type) [NonAbelianGroup G] (k : Nat)
    (readers : List Nat) :
    let F := binomialForest G k
    let qs := readers.map (fun rid => (rid, binomLeaf k))
    let sem := fun x => (rootOf F x, weightToRoot F x)
    let missCost := fun x => (findHalve F x).2.2.2
    (execOnceLockQueries sem 1 missCost (OnceLockStore.empty _ _) qs).2 ≤
      readers.length + ((k + 1) / 2 + 1) := by
  have hspec := binomialForest_spec_halve G k
  have hsteps : (findHalve (binomialForest G k) (binomLeaf k)).2.2.2 = (k + 1) / 2 + 1 := by
    rw [findHalve_steps_eq_depth hspec.1.toValidRank, hspec.2.2.2.2.2]
  have hbound := onceLock_empty_bound
    (sem := fun x => (rootOf (binomialForest G k) x, weightToRoot (binomialForest G k) x))
    (hitCost := 1) (maxMiss := (k + 1) / 2 + 1)
    (missCost := fun x => (findHalve (binomialForest G k) x).2.2.2)
    (U := [binomLeaf k])
    (qs := readers.map (fun rid => (rid, binomLeaf k)))
    (by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      dsimp only
      rw [hsteps]
      exact Nat.le_refl _)
    (by
      intro rk hrk
      rcases List.mem_map.mp hrk with ⟨rid, _, heq⟩
      subst heq
      simp)
  simp only [List.length_map, List.length_singleton, Nat.mul_one, Nat.one_mul] at hbound
  exact hbound

/-! ============================================================================
    PART 4 — Production `findHalve` + `OnceLock` / `rc == 1` Conjecture B Compiler
             (Coupled `(HistoryDAG, CertDAG, QueryTrace)` Bridge for `ls10_bk_rs_v36`)
    ============================================================================ -/

inductive HistNode where
  | id
  | gen (idx : Nat)
  | invGen (idx : Nat)
  | cat (l r : Nat)
  | rev (a : Nat)
  | lift (d a : Nat)
  deriving Repr, DecidableEq

structure HistoryDAG where
  nodes : List HistNode
  deriving Repr, DecidableEq

def HistoryDAG.size (D : HistoryDAG) : Nat := D.nodes.length

/-- Helper linking `4 * alpha n + 5` to `Nat.log2 (n + 1)`:
    for `1 ≤ n`, `4 * alpha n + 5 ≤ 13 * Nat.log2 (n + 1)`. -/
theorem four_alpha_add_five_le_log2 {n : Nat} (hn : 1 ≤ n) :
    4 * alpha n + 5 ≤ 13 * Nat.log2 (n + 1) := by
  have h1 : 1 ≤ Nat.log2 (n + 1) := one_le_log2_succ hn
  have h2 : alpha n ≤ Nat.log2 n + 1 := alpha_le_log2_succ n
  have h3 : Nat.log2 n ≤ Nat.log2 (n + 1) := nat_log2_mono (Nat.le_succ n)
  omega

/-- Coupled machine state backed by the production path-halving weighted Union-Find forest
    and write-once `OnceLockStore`. -/
structure CoupledHalveState (G : Type) (Subprob : Type) (D : HistoryDAG) where
  histCommitted : Nat
  certSteps     : Nat
  uf            : WForest G D.size
  memo          : OnceLockStore Subprob Nat
  auxPhi        : Nat

def CoupledHalveState.init (G : Type) [NonAbelianGroup G] (Subprob : Type) (D : HistoryDAG) :
    CoupledHalveState G Subprob D :=
  { histCommitted := 0
    certSteps     := 0
    uf            := initForest G D.size
    memo          := OnceLockStore.empty Subprob Nat
    auxPhi        := 0 }

/-- Total coupled machine potential `Ψ_halve(S) = halvePhi(S.uf) + S.auxPhi`. -/
def coupledPsiHalve {G : Type} [NonAbelianGroup G] {Subprob : Type} {D : HistoryDAG}
    (S : CoupledHalveState G Subprob D) : Nat :=
  halvePhi S.uf + S.auxPhi

theorem coupledPsiHalve_init (G : Type) [NonAbelianGroup G] (Subprob : Type) (D : HistoryDAG) :
    coupledPsiHalve (CoupledHalveState.init G Subprob D) = 0 := by
  unfold coupledPsiHalve CoupledHalveState.init
  rw [halvePhi_init G D.size]
  rfl

structure MachineParams where
  C1     : Nat
  cCert  : Nat
  cUF    : Nat
  cExtra : Nat
  C3     : Nat

/-- Exact compiled `C2` constant for the `log2(|D| + 1)` Conjecture B Bridge with `findHalve`:
    `C2LogHalve = 13 * cUF + 8 * cCert + cExtra`. -/
def MachineParams.C2LogHalve (P : MachineParams) : Nat :=
  13 * P.cUF + 8 * P.cCert + P.cExtra

/-- Exact compiled `C2'` constant for the UF-dominated inverse-Ackermann Bridge with `findHalve`:
    `C2AlphaHalve = 5 * cUF + 8 * cCert + cExtra` (since `4 * α(|D|) + 5 ≤ 5 * (α(|D|) + 1)`). -/
def MachineParams.C2AlphaHalve (P : MachineParams) : Nat :=
  5 * P.cUF + 8 * P.cCert + P.cExtra

/-- Coupled execution trace running ACTUAL `execUFHalveTrace` (`findHalve` + `unionByRankHalve`)
    and `OnceLockStore.writeOnce` on every subproblem miss. -/
inductive ValidCoupledHalveTrace {G : Type} [NonAbelianGroup G] {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R : List Subprob) (perMissExtraCap : Nat) :
    CoupledHalveState G Subprob D → List Nat → Nat → Nat → Nat → CoupledHalveState G Subprob D → Prop where
  | nil (S : CoupledHalveState G Subprob D) :
      ValidCoupledHalveTrace D P R perMissExtraCap S [] 0 0 0 S
  | commitHist {S Sk : CoupledHalveState G Subprob D} {cost auxPhi' : Nat} {cs : List Nat}
      {nHist nHit nMiss : Nat}
      (hcost : cost + auxPhi' ≤ S.auxPhi + P.C1)
      (htail : ValidCoupledHalveTrace D P R perMissExtraCap
        { S with histCommitted := S.histCommitted + 1, auxPhi := auxPhi' }
        cs nHist nHit nMiss Sk) :
      ValidCoupledHalveTrace D P R perMissExtraCap S (cost :: cs) (nHist + 1) nHit nMiss Sk
  | queryHit {S Sk : CoupledHalveState G Subprob D} {q : Subprob} {cost auxPhi' : Nat} {cs : List Nat}
      {nHist nHit nMiss : Nat}
      (hhit : S.memo.lookup q ≠ none)
      (hcost : cost + auxPhi' ≤ S.auxPhi + P.C3)
      (htail : ValidCoupledHalveTrace D P R perMissExtraCap
        { S with auxPhi := auxPhi' }
        cs nHist nHit nMiss Sk) :
      ValidCoupledHalveTrace D P R perMissExtraCap S (cost :: cs) nHist (nHit + 1) nMiss Sk
  | subproblemMiss {S Sk : CoupledHalveState G Subprob D} {p : Subprob}
      {ops : List (UFOp G D.size)} {deltaCert checkStepCost extraCost auxPhi' : Nat}
      {cs : List Nat} {nHist nHit nMiss : Nat}
      (hpR : p ∈ R)
      (hmiss : S.memo.lookup p = none)
      (hops : ops.length ≤ P.cUF)
      (hcert : deltaCert ≤ P.cCert)
      (hchk : checkStepCost ≤ 8 * deltaCert)
      (hextra : extraCost + auxPhi' ≤ S.auxPhi + perMissExtraCap)
      (htail : ValidCoupledHalveTrace D P R perMissExtraCap
        { histCommitted := S.histCommitted
          certSteps     := S.certSteps + deltaCert
          uf            := (execUFHalveTrace S.uf ops).1
          memo          := S.memo.writeOnce p (S.certSteps + deltaCert)
          auxPhi        := auxPhi' }
        cs nHist nHit nMiss Sk) :
      ValidCoupledHalveTrace D P R perMissExtraCap S
        (((execUFHalveTrace S.uf ops).2 + checkStepCost + extraCost) :: cs)
        nHist nHit (nMiss + 1) Sk
  | silentHalve {S Sk : CoupledHalveState G Subprob D} {cost auxPhi' : Nat} {cs : List Nat}
      {nHist nHit nMiss : Nat}
      (hcost : cost + auxPhi' ≤ S.auxPhi)
      (htail : ValidCoupledHalveTrace D P R perMissExtraCap
        { S with auxPhi := auxPhi' }
        cs nHist nHit nMiss Sk) :
      ValidCoupledHalveTrace D P R perMissExtraCap S (cost :: cs) nHist nHit nMiss Sk

theorem validCoupledHalveTrace_telescope {G : Type} [NonAbelianGroup G]
    {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R : List Subprob) (perMissExtraCap : Nat)
    {S0 Sk : CoupledHalveState G Subprob D} {costs : List Nat} {nHist nHit nMiss : Nat}
    (htr : ValidCoupledHalveTrace D P R perMissExtraCap S0 costs nHist nHit nMiss Sk)
    (hV0 : ValidWForest S0.uf)
    (hMemo0 : ∀ k ∈ S0.memo.keys, k ∈ R) :
    ValidWForest Sk.uf ∧
    (∀ k ∈ Sk.memo.keys, k ∈ R) ∧
    Sk.memo.keys.length = S0.memo.keys.length + nMiss ∧
    Sk.certSteps ≤ S0.certSteps + P.cCert * nMiss ∧
    costs.sum + coupledPsiHalve Sk ≤
      coupledPsiHalve S0 +
        P.C1 * nHist +
        nMiss * (P.cUF * (4 * alpha D.size + 5) + 8 * P.cCert + perMissExtraCap) +
        P.C3 * nHit := by
  induction htr with
  | nil S =>
    refine ⟨hV0, hMemo0, by simp, by simp, ?_⟩
    simp
  | @commitHist S Sk cost auxPhi' cs nHist nHit nMiss hcost _ ih =>
    rcases ih hV0 hMemo0 with ⟨hVk, hMemok, hLenk, hCertk, hSumk⟩
    refine ⟨hVk, hMemok, hLenk, hCertk, ?_⟩
    simp only [List.sum_cons, coupledPsiHalve] at hSumk ⊢
    rw [Nat.mul_succ P.C1 nHist]
    omega
  | @queryHit S Sk q cost auxPhi' cs nHist nHit nMiss _ hcost _ ih =>
    rcases ih hV0 hMemo0 with ⟨hVk, hMemok, hLenk, hCertk, hSumk⟩
    refine ⟨hVk, hMemok, hLenk, hCertk, ?_⟩
    simp only [List.sum_cons, coupledPsiHalve] at hSumk ⊢
    rw [Nat.mul_succ P.C3 nHit]
    omega
  | @subproblemMiss S Sk p ops deltaCert checkStepCost extraCost auxPhi' cs nHist nHit nMiss
      hpR hmiss hops hcert hchk hextra _ ih =>
    have huf := execUFHalveTrace_telescope ops S.uf hV0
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
    have hops_mul : ops.length * (4 * alpha D.size + 5) ≤ P.cUF * (4 * alpha D.size + 5) :=
      Nat.mul_le_mul_right _ hops
    refine ⟨hVk, hMemok, ?_, ?_, ?_⟩
    · rw [hlen'] at hLenk; omega
    · rw [Nat.mul_succ P.cCert nMiss]; omega
    · simp only [List.sum_cons, coupledPsiHalve] at hSumk ⊢
      rw [Nat.succ_mul]
      omega
  | @silentHalve S Sk cost auxPhi' cs nHist nHit nMiss hcost _ ih =>
    rcases ih hV0 hMemo0 with ⟨hVk, hMemok, hLenk, hCertk, hSumk⟩
    refine ⟨hVk, hMemok, hLenk, hCertk, ?_⟩
    simp only [List.sum_cons, coupledPsiHalve] at hSumk ⊢
    omega

/-- **Theorem 4.1 (Production `findHalve` + `OnceLock` Conjecture B Bridge):**
    For ANY coupled `(HistoryDAG D, CertDAG, QueryTrace Q)` trace executing `findHalve` +
    `unionByRankHalve` and `OnceLockStore`:
      `∑ Cost_i ≤ C_1 * |D| + C2LogHalve * |R(D, Q)| * Nat.log2 (|D| + 1) + C_3 * |Q|`. -/
theorem certDAG_halve_conjectureB_bridge {G : Type} [NonAbelianGroup G]
    {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R Q : List Subprob)
    {Sk : CoupledHalveState G Subprob D} {costs : List Nat} {nHist nHit nMiss : Nat}
    (hD : 1 ≤ D.size)
    (htr : ValidCoupledHalveTrace D P R (P.cExtra * Nat.log2 (D.size + 1))
      (CoupledHalveState.init G Subprob D) costs nHist nHit nMiss Sk)
    (hHist : nHist ≤ D.size)
    (hHit : nHit ≤ Q.length) :
    ValidWForest Sk.uf ∧
    (∀ x : Fin D.size, Sk.uf.rank x ≤ Nat.log2 D.size) ∧
    nMiss ≤ R.length ∧
    Sk.certSteps ≤ P.cCert * R.length ∧
    8 * Sk.certSteps ≤ 8 * P.cCert * R.length ∧
    costs.sum ≤
      P.C1 * D.size +
      P.C2LogHalve * R.length * Nat.log2 (D.size + 1) +
      P.C3 * Q.length := by
  have htel := validCoupledHalveTrace_telescope D P R (P.cExtra * Nat.log2 (D.size + 1))
    htr (initForest_valid G D.size) (fun _ h => by cases h)
  rcases htel with ⟨hVk, hMemok, hLenk, hCertk, hSumk⟩
  have hinit_keys : (CoupledHalveState.init G Subprob D).memo.keys.length = 0 := rfl
  have hinit_cert : (CoupledHalveState.init G Subprob D).certSteps = 0 := rfl
  rw [hinit_keys, Nat.zero_add] at hLenk
  rw [hinit_cert, Nat.zero_add] at hCertk
  rw [coupledPsiHalve_init G Subprob D, Nat.zero_add] at hSumk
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
  have halpha_log := four_alpha_add_five_le_log2 hD
  have hperMiss :
      P.cUF * (4 * alpha D.size + 5) + 8 * P.cCert + P.cExtra * Nat.log2 (D.size + 1) ≤
      P.C2LogHalve * Nat.log2 (D.size + 1) := by
    unfold MachineParams.C2LogHalve
    have h1 : P.cUF * (4 * alpha D.size + 5) ≤ P.cUF * (13 * Nat.log2 (D.size + 1)) :=
      Nat.mul_le_mul_left P.cUF halpha_log
    have h2 : 8 * P.cCert ≤ (8 * P.cCert) * Nat.log2 (D.size + 1) := by
      calc 8 * P.cCert = (8 * P.cCert) * 1 := (Nat.mul_one _).symm
        _ ≤ (8 * P.cCert) * Nat.log2 (D.size + 1) := Nat.mul_le_mul_left _ hlog1
    have h1' : P.cUF * (13 * Nat.log2 (D.size + 1)) = (13 * P.cUF) * Nat.log2 (D.size + 1) := by
      ac_rfl
    rw [h1'] at h1
    rw [Nat.add_mul, Nat.add_mul]
    omega
  have hterm1 : P.C1 * nHist ≤ P.C1 * D.size := Nat.mul_le_mul_left P.C1 hHist
  have hterm3 : P.C3 * nHit ≤ P.C3 * Q.length := Nat.mul_le_mul_left P.C3 hHit
  have hterm2 :
      nMiss * (P.cUF * (4 * alpha D.size + 5) + 8 * P.cCert + P.cExtra * Nat.log2 (D.size + 1)) ≤
      P.C2LogHalve * R.length * Nat.log2 (D.size + 1) := by
    have ha := Nat.mul_le_mul hnMiss_le hperMiss
    have hre : R.length * (P.C2LogHalve * Nat.log2 (D.size + 1)) =
               P.C2LogHalve * R.length * Nat.log2 (D.size + 1) := by ac_rfl
    rw [hre] at ha
    exact ha
  refine ⟨hVk, fun x => validWForest_rank_le_log2 hVk x, hnMiss_le, hcert_R, hchk_R, ?_⟩
  omega

/-- **Theorem 4.2 (Production `findHalve` UF-Dominated Inverse-Ackermann Bridge):**
    With `O(1)` extra per-miss work, total deterministic RAM cost for `findHalve` + `OnceLock` is:
      `∑ Cost_i ≤ C_1 * |D| + C2AlphaHalve * |R(D, Q)| * (alpha |D| + 1) + C_3 * |Q|`
    (matching the exact `C2AlphaHalve = 5 * cUF + 8 * cCert + cExtra` constant of full compression!). -/
theorem certDAG_halve_alpha_bridge {G : Type} [NonAbelianGroup G]
    {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R Q : List Subprob)
    {Sk : CoupledHalveState G Subprob D} {costs : List Nat} {nHist nHit nMiss : Nat}
    (htr : ValidCoupledHalveTrace D P R P.cExtra
      (CoupledHalveState.init G Subprob D) costs nHist nHit nMiss Sk)
    (hHist : nHist ≤ D.size)
    (hHit : nHit ≤ Q.length) :
    nMiss ≤ R.length ∧
    costs.sum ≤
      P.C1 * D.size +
      P.C2AlphaHalve * R.length * (alpha D.size + 1) +
      P.C3 * Q.length := by
  have htel := validCoupledHalveTrace_telescope D P R P.cExtra
    htr (initForest_valid G D.size) (fun _ h => by cases h)
  rcases htel with ⟨_, hMemok, hLenk, _, hSumk⟩
  have hinit_keys : (CoupledHalveState.init G Subprob D).memo.keys.length = 0 := rfl
  rw [hinit_keys, Nat.zero_add] at hLenk
  rw [coupledPsiHalve_init G Subprob D, Nat.zero_add] at hSumk
  have hnMiss_le : nMiss ≤ R.length := by
    rw [← hLenk]
    exact nodup_subset_length_le Sk.memo.keys R Sk.memo.nodupKeys hMemok
  have hperMiss :
      P.cUF * (4 * alpha D.size + 5) + 8 * P.cCert + P.cExtra ≤
      P.C2AlphaHalve * (alpha D.size + 1) := by
    unfold MachineParams.C2AlphaHalve
    rw [Nat.mul_add (5 * P.cUF + 8 * P.cCert + P.cExtra), Nat.mul_one, Nat.add_mul, Nat.add_mul]
    have h1 : P.cUF * (4 * alpha D.size + 5) = 4 * P.cUF * alpha D.size + 5 * P.cUF := by
      rw [Nat.mul_add]
      have ha : P.cUF * (4 * alpha D.size) = 4 * P.cUF * alpha D.size := by ac_rfl
      have hb : P.cUF * 5 = 5 * P.cUF := Nat.mul_comm _ _
      rw [ha, hb]
    have h2 : 4 * P.cUF * alpha D.size ≤ 5 * P.cUF * alpha D.size := by
      have : 4 * P.cUF ≤ 5 * P.cUF := Nat.mul_le_mul_right P.cUF (by decide)
      exact Nat.mul_le_mul_right (alpha D.size) this
    omega
  have hterm1 : P.C1 * nHist ≤ P.C1 * D.size := Nat.mul_le_mul_left P.C1 hHist
  have hterm3 : P.C3 * nHit ≤ P.C3 * Q.length := Nat.mul_le_mul_left P.C3 hHit
  have hterm2 :
      nMiss * (P.cUF * (4 * alpha D.size + 5) + 8 * P.cCert + P.cExtra) ≤
      P.C2AlphaHalve * R.length * (alpha D.size + 1) := by
    have ha := Nat.mul_le_mul hnMiss_le hperMiss
    have hre : R.length * (P.C2AlphaHalve * (alpha D.size + 1)) =
               P.C2AlphaHalve * R.length * (alpha D.size + 1) := by ac_rfl
    rw [hre] at ha
    exact ha
  exact ⟨hnMiss_le, by omega⟩

/-- **Corollary 4.3 (Production `findHalve` Conjecture B Compiler):**
    Polylog `|R(D, Q)| ≤ cR * |D| * (log₂(|D|+1))^c` compiles to deterministic RAM time
    `≤ (C1 + C2LogHalve * cR) * |D| * (log₂(|D|+1))^(c + 1) + C3 * |Q|`. -/
theorem conjectureB_halve_compiles_to_polylog_ram {G : Type} [NonAbelianGroup G]
    {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R Q : List Subprob) (cR c : Nat)
    {Sk : CoupledHalveState G Subprob D} {costs : List Nat} {nHist nHit nMiss : Nat}
    (hD : 1 ≤ D.size)
    (htr : ValidCoupledHalveTrace D P R (P.cExtra * Nat.log2 (D.size + 1))
      (CoupledHalveState.init G Subprob D) costs nHist nHit nMiss Sk)
    (hHist : nHist ≤ D.size)
    (hHit : nHit ≤ Q.length)
    (hConjB : R.length ≤ cR * D.size * (Nat.log2 (D.size + 1)) ^ c) :
    costs.sum ≤
      (P.C1 + P.C2LogHalve * cR) * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) +
      P.C3 * Q.length := by
  have hbase := (certDAG_halve_conjectureB_bridge D P R Q hD htr hHist hHit).2.2.2.2.2
  have hlog1 : 1 ≤ Nat.log2 (D.size + 1) := one_le_log2_succ hD
  have hpow1 : 1 ≤ (Nat.log2 (D.size + 1)) ^ (c + 1) :=
    Nat.one_le_pow (c + 1) (Nat.log2 (D.size + 1)) hlog1
  have hterm1 : P.C1 * D.size ≤ P.C1 * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) := by
    calc P.C1 * D.size = (P.C1 * D.size) * 1 := (Nat.mul_one _).symm
      _ ≤ (P.C1 * D.size) * (Nat.log2 (D.size + 1)) ^ (c + 1) := Nat.mul_le_mul_left _ hpow1
  have hterm2 :
      P.C2LogHalve * R.length * Nat.log2 (D.size + 1) ≤
      (P.C2LogHalve * cR) * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) := by
    have ha := Nat.mul_le_mul_right (Nat.log2 (D.size + 1)) (Nat.mul_le_mul_left P.C2LogHalve hConjB)
    have hre :
        P.C2LogHalve * (cR * D.size * (Nat.log2 (D.size + 1)) ^ c) * Nat.log2 (D.size + 1) =
        (P.C2LogHalve * cR) * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [hre] at ha
    exact ha
  have hsum :
      P.C1 * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) +
      (P.C2LogHalve * cR) * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) =
      (P.C1 + P.C2LogHalve * cR) * D.size * (Nat.log2 (D.size + 1)) ^ (c + 1) := by
    rw [Nat.add_mul, Nat.add_mul]
  omega

/-- **Corollary 4.4 (Production `findHalve` Linear Reachability Compiler):**
    Linear `|R(D, Q)| ≤ cR * |D|` compiles to near-linear inverse-Ackermann RAM time
    `≤ (C1 + C2AlphaHalve * cR) * |D| * (alpha |D| + 1) + C3 * |Q|`. -/
theorem linear_reachability_halve_compiles_to_alpha_ram {G : Type} [NonAbelianGroup G]
    {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R Q : List Subprob) (cR : Nat)
    {Sk : CoupledHalveState G Subprob D} {costs : List Nat} {nHist nHit nMiss : Nat}
    (htr : ValidCoupledHalveTrace D P R P.cExtra
      (CoupledHalveState.init G Subprob D) costs nHist nHit nMiss Sk)
    (hHist : nHist ≤ D.size)
    (hHit : nHit ≤ Q.length)
    (hLinR : R.length ≤ cR * D.size) :
    costs.sum ≤
      (P.C1 + P.C2AlphaHalve * cR) * D.size * (alpha D.size + 1) +
      P.C3 * Q.length := by
  have hbase := (certDAG_halve_alpha_bridge D P R Q htr hHist hHit).2
  have hterm1 : P.C1 * D.size ≤ P.C1 * D.size * (alpha D.size + 1) := by
    calc P.C1 * D.size = (P.C1 * D.size) * 1 := (Nat.mul_one _).symm
      _ ≤ (P.C1 * D.size) * (alpha D.size + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos _)
  have hterm2 :
      P.C2AlphaHalve * R.length * (alpha D.size + 1) ≤
      (P.C2AlphaHalve * cR) * D.size * (alpha D.size + 1) := by
    have ha := Nat.mul_le_mul_right (alpha D.size + 1) (Nat.mul_le_mul_left P.C2AlphaHalve hLinR)
    have hre : P.C2AlphaHalve * (cR * D.size) * (alpha D.size + 1) =
               (P.C2AlphaHalve * cR) * D.size * (alpha D.size + 1) := by ac_rfl
    rw [hre] at ha
    exact ha
  have hsum :
      P.C1 * D.size * (alpha D.size + 1) +
      (P.C2AlphaHalve * cR) * D.size * (alpha D.size + 1) =
      (P.C1 + P.C2AlphaHalve * cR) * D.size * (alpha D.size + 1) := by
    rw [Nat.add_mul, Nat.add_mul]
  omega

/-- **Corollary 4.5 (Production `findHalve` Polynomial Reachability Compiler):**
    Polynomial `|R(D, Q)| ≤ cR * |D|^p` compiles to deterministic RAM time
    `≤ C1 * |D| + (C2LogHalve * cR) * |D|^p * Nat.log2 (|D| + 1) + C3 * |Q|`. -/
theorem polynomial_reachability_halve_compiles_to_ram {G : Type} [NonAbelianGroup G]
    {Subprob : Type} [DecidableEq Subprob]
    (D : HistoryDAG) (P : MachineParams) (R Q : List Subprob) (cR p : Nat)
    {Sk : CoupledHalveState G Subprob D} {costs : List Nat} {nHist nHit nMiss : Nat}
    (hD : 1 ≤ D.size)
    (htr : ValidCoupledHalveTrace D P R (P.cExtra * Nat.log2 (D.size + 1))
      (CoupledHalveState.init G Subprob D) costs nHist nHit nMiss Sk)
    (hHist : nHist ≤ D.size)
    (hHit : nHit ≤ Q.length)
    (hPolyR : R.length ≤ cR * D.size ^ p) :
    costs.sum ≤
      P.C1 * D.size +
      (P.C2LogHalve * cR) * D.size ^ p * Nat.log2 (D.size + 1) +
      P.C3 * Q.length := by
  have hbase := (certDAG_halve_conjectureB_bridge D P R Q hD htr hHist hHit).2.2.2.2.2
  have hterm2 :
      P.C2LogHalve * R.length * Nat.log2 (D.size + 1) ≤
      (P.C2LogHalve * cR) * D.size ^ p * Nat.log2 (D.size + 1) := by
    have ha := Nat.mul_le_mul_right (Nat.log2 (D.size + 1)) (Nat.mul_le_mul_left P.C2LogHalve hPolyR)
    have hre : P.C2LogHalve * (cR * D.size ^ p) * Nat.log2 (D.size + 1) =
               (P.C2LogHalve * cR) * D.size ^ p * Nat.log2 (D.size + 1) := by ac_rfl
    rw [hre] at ha
    exact ha
  omega

end S8S10.NonAbelianFindHalveAlpha
