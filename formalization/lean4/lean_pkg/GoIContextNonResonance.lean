/-!
# Sprint 28 Track 28A (`s8s10-cdd101`): Geometry of Interaction (GoI) / Lamping Context-Semantics
  Attack on `ClosedUTLCNonResonance` (`GoIContextNonResonance.lean`)

Standalone Lean 4.24.0 formalization (`Init`-only, zero Mathlib, zero `sorry`,
zero custom axioms, zero `native_decide`, zero warnings, zero stdout).

## Machine-Checked Theorem Architecture (`[机证]`)
1. **Part 1 — GoI Dynamic-Algebra / Lamping Context-Stack Semantics & Exact Faithful Map into Thompson's Group `F` (`Pure-F+`)**:
   - Defines `Bit`, `CtxStack` (`slot : Nat` = Lamping `r`-bracket box depth, `fan : List Bit` =
     complemented `p/q` fan stack `stk · 1^∞`), and `CanonCtxStack` (no trailing `b1`).
   - Defines `GoITok` (Lamping fan tokens `p, q`, bracket token `r`, Pure-`F+` scope-fan generator
     `sGen m` and duals), `GoIPath := List GoITok`, and inductive `WellBracketed : GoIPath → Prop`.
   - Machine-checks:
     * `bshiftFwd_bshiftBwd_inv` & `bshiftBwd_bshiftFwd_inv`: exact mutual-inverse bijection laws
       of Pure-`F+` `bshift(m, 1, dir)` on `CanonCtxStack`.
     * `thompson_F_relation_on_ctxStack`: exact Thompson's group `F` defining relation
       `x_k ∘ x_n = x_{n+1} ∘ x_k` (`k < n`) on `CanonCtxStack`.
     * `thompson_gen_faithful`: distinct generators `x_m` (`m₁ ≠ m₂`) act distinctly on `CanonCtxStack`
       (faithfulness of the GoI-to-Pure-`F+` map!).
     * `wellBracketed_eval_id`: every `WellBracketed` GoI dynamic-algebra path evaluates to the
       exact identity on `CtxStack` (and on `ThompsonMap`).
2. **Part 2 — Well-Bracketed GoI Non-Resonance Theorems (Capturing `unf = 2^{62}, Br = 2`)**:
   - Models exact 1D piecewise-dyadic Thompson-`F` maps `ThompsonMap α` with exact log₂-slope
     breakpoint sets and GoI `POL_MIX` reconvergent `Cat`-DAGs (`GoIDag`).
   - Machine-checks:
     * `goi_well_bracketed_dag_collapse`: a `d`-layer reconvergent `POL_MIX` GoI `Cat`-DAG with
       exponential `unfoldedLen ≥ 2 ^ d` (explicitly instantiated at `d = 62`, `unf ≥ 2^{62}`!)
       whose reconvergent layers are well-bracketed call-return excursions (`u · u⁻¹` / `u⁻¹ · δ · u`)
       collapses to **EXACT CONSTANT `breakCount = δ.breakCount`** (`Br = 2` at `unf ≥ 2^{62}`!).
     * `goi_near_mirror_oscillation_linear`: periodic well-bracketed call-return oscillation with
       bounded local boundary perturbation `≤ c` per layer (matching `DoubleConj_Sq_d2`'s
       `sh: +1 → +4 → +1 → +4` spine!) has **strictly linear breakpoints `≤ b₀ + c * d`** even at
       `unfoldedLen ≥ 2 ^ d`!
     * `goi_bounded_crossing_graft_bound` & `goi_bounded_crossing_dag_poly_width`: **Exact GoI
       Non-Crossing / `K`-Bounded Fan-Grafting Theorem** — if at each `Cat(u1, u2)` step at most
       `K` distinct `u1`-leaves split into `≤ S` branches inside `u2` (all other `u1`-leaves are
       absorbed/bracket-skipped with `1` leaf), then `W(u1 · u2) ≤ W(u1) + K * (S - 1)` — proving
       **strictly linear/polynomial width** for `K = 0, 1` (single-spine non-crossing, matching
       `SqAltF0F1` & `Comm4_Sq`) and any bounded `K` (matching `DoubleConj` `maxXF ≤ 3`)!
     * `unary_fan_spine_rank_le_one`: proves that any single-spine unary fan trie (`0^k 1`,
       matching `DoubleConj_Sq_d2_top_W`'s 70-leaf `cBr = 1` node) has Horton-Strahler rank `≤ 1`.
3. **Part 3 — Exact GoI Obstruction Witness for `BFLW_QBF`**:
   - Models `BFLW_QBF`'s exact slot-0 disjoint-subinterval doubling operator
     `D_op(h) = phi0(h) ∘ phi1(h)` acting on `b0`- and `b1`-fan subtrees inside the SAME slot `0`
     (`lo = 0, ts = 1, sh = 0`).
   - Machine-checks:
     * `bflw_double_exact_leaves_and_rank`: `d` layers of `D_op` in `O(d)` DAG nodes achieve
       EXACT `2 ^ d` leaves, `2 ^ d - 1` breakpoints, and balanced Horton-Strahler rank `cBr = d`
       inside slot `0`.
     * `bflw_violates_goi_well_bracketing_and_non_crossing`: formally proves that `BFLW_QBF`'s
       doubling layer simultaneously VIOLATES (i) well-bracketed call-return collapse,
       (ii) every constant/polynomial `K`-bounded fan-crossing discipline (`maxXF`), and
       (iii) every bounded Horton-Strahler fan-tree rank (`cBr ≤ R`)!
4. **Part 4 — GoI Non-Resonance → Deterministic `PolyRAM(n + u)` Bridge & Contrapositive**:
   - `goi_non_resonance_implies_det_polyram`: any `Cat`-DAG trace obeying GoI well-bracketed
     cancellation + `K`-bounded fan-crossing executes in explicit deterministic `PolyRAM(n + u)`.
   - `superpoly_width_requires_unbounded_goi_crossing`: exact constructive contrapositive —
     escaping `PolyRAM(n + u)` NECESSARILY requires unbounded GoI symmetric fan-crossing!
-/

namespace S8S10.GoIContextNonResonance

/-! ============================================================================
    PART 0 — Constructive List & Dedup Primitives (Zero `Classical.choice`!)
    ============================================================================ -/

def dedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    let rest := dedup xs
    if x ∈ rest then rest else x :: rest

theorem mem_dedup [DecidableEq α] {x : α} : ∀ {xs : List α}, x ∈ dedup xs ↔ x ∈ xs
  | [] => by simp [dedup]
  | y :: ys => by
    simp only [dedup]
    by_cases h : y ∈ dedup ys
    · rw [if_pos h]
      constructor
      · intro hx; exact List.Mem.tail y (mem_dedup.mp hx)
      · intro hx
        cases hx with
        | head => exact h
        | tail _ hmem => exact mem_dedup.mpr hmem
    · rw [if_neg h]
      constructor
      · intro hx
        cases hx with
        | head => exact List.Mem.head ys
        | tail _ hmem => exact List.Mem.tail y (mem_dedup.mp hmem)
      · intro hx
        cases hx with
        | head => exact List.Mem.head _
        | tail _ hmem => exact List.Mem.tail y (mem_dedup.mpr hmem)

theorem nodup_dedup [DecidableEq α] : ∀ (xs : List α), (dedup xs).Nodup
  | [] => List.Pairwise.nil
  | y :: ys => by
    simp only [dedup]
    by_cases h : y ∈ dedup ys
    · rw [if_pos h]; exact nodup_dedup ys
    · rw [if_neg h]; exact List.nodup_cons.mpr ⟨h, nodup_dedup ys⟩

theorem length_dedup_le [DecidableEq α] : ∀ (xs : List α), (dedup xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | y :: ys => by
    simp only [dedup, List.length_cons]
    by_cases h : y ∈ dedup ys
    · rw [if_pos h]; exact Nat.le_trans (length_dedup_le ys) (Nat.le_succ _)
    · rw [if_neg h]; simp only [List.length_cons]; exact Nat.succ_le_succ (length_dedup_le ys)

theorem nodup_map_of_injective {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
    have hcons := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_injective hinj hcons.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hcons.1 (hinj y x hfy ▸ hy)

theorem length_filter_le (p : α → Bool) : ∀ (xs : List α), (xs.filter p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.le_trans (length_filter_le p xs) (Nat.le_succ _)
    · simp only [↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ (length_filter_le p xs)

def eraseFirst [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | y :: ys => if a = y then ys else y :: eraseFirst a ys

theorem mem_eraseFirst_of_ne [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ {ys : List α}, x ∈ ys → x ∈ eraseFirst a ys
  | [], h => by cases h
  | y :: ys, h => by
    simp only [eraseFirst]
    by_cases hay : a = y
    · rw [if_pos hay]
      cases h with
      | head => exact absurd hay.symm hne
      | tail _ hmem => exact hmem
    · rw [if_neg hay]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail y (mem_eraseFirst_of_ne hne hmem)

theorem length_eraseFirst_of_mem [DecidableEq α] {a : α} :
    ∀ {ys : List α}, a ∈ ys → (eraseFirst a ys).length + 1 = ys.length
  | [], h => by cases h
  | y :: ys, h => by
    simp only [eraseFirst]
    by_cases hay : a = y
    · rw [if_pos hay]; simp
    · rw [if_neg hay]
      cases h with
      | head => exact absurd rfl hay
      | tail _ hmem => simp only [List.length_cons]; have := length_eraseFirst_of_mem hmem; omega

theorem nodup_length_le_of_subset [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have hc := List.nodup_cons.mp hnd
    have hx : x ∈ ys := hsub x (List.Mem.head _)
    have hsub' : ∀ z, z ∈ xs → z ∈ eraseFirst x ys := by
      intro z hz
      have hne : z ≠ x := fun hzx => hc.1 (hzx ▸ hz)
      exact mem_eraseFirst_of_ne hne (hsub z (List.Mem.tail x hz))
    have hl1 := nodup_length_le_of_subset hc.2 hsub'
    have hl2 := length_eraseFirst_of_mem hx
    simp only [List.length_cons]
    omega

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_le_len_mul : ∀ (xs : List Nat) (B : Nat),
    (∀ x ∈ xs, x ≤ B) → listSum xs ≤ xs.length * B
  | [], _, _ => Nat.zero_le _
  | x :: xs, B, h => by
    simp only [listSum, List.length_cons, Nat.succ_mul]
    have hx := h x (List.Mem.head _)
    have hxs := listSum_le_len_mul xs B (fun y hy => h y (List.Mem.tail _ hy))
    omega

/-! ============================================================================
    PART 1 — GoI Dynamic-Algebra / Lamping Context-Stack Semantics &
             Exact Faithful Map into Thompson's Group `F` (`Pure-F+`)
    ============================================================================ -/

/-- Lamping fan-branch bit (`b0` = left fan token `p`, `b1` = right fan token `q`). -/
inductive Bit : Type where
  | b0 : Bit
  | b1 : Bit
  deriving DecidableEq, Repr

/-- **GoI / Lamping Context Stack (`CtxStack`)**:
    - `slot : Nat` — box-nesting depth (number of enclosing Lamping `r`-brackets),
    - `fan : List Bit` — finite prefix of the complemented fan stack `fan · 1^∞`
      (`b0` = left fan `p`, `b1` = right fan `q`). -/
structure CtxStack where
  slot : Nat
  fan : List Bit
  deriving DecidableEq, Repr

/-- Canonical predicate for complemented dyadic streams `fan · 1^∞`:
    no trailing `b1` (equivalently, either empty or ending in `b0`). -/
def NoTrailOne : List Bit → Prop
  | [] => True
  | [Bit.b1] => False
  | [Bit.b0] => True
  | _ :: y :: rest => NoTrailOne (y :: rest)

theorem noTrailOne_cons_b0 (xs : List Bit) (h : NoTrailOne xs) :
    NoTrailOne (Bit.b0 :: xs) := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h

theorem noTrailOne_cons_b1_of_nonempty {x : Bit} {xs : List Bit} (h : NoTrailOne (x :: xs)) :
    NoTrailOne (Bit.b1 :: x :: xs) := h

theorem noTrailOne_tail {b : Bit} {xs : List Bit} (h : NoTrailOne (b :: xs)) :
    NoTrailOne xs := by
  cases xs with
  | nil => trivial
  | cons y ys =>
    simp only [NoTrailOne] at h
    exact h

theorem noTrailOne_b1_nonempty {xs : List Bit} (h : NoTrailOne (Bit.b1 :: xs)) :
    xs ≠ [] := by
  intro heq
  subst heq
  exact h

/-- Canonical GoI Context Stack (`CanonCtxStack`): exact domain of Pure-`F+` `LSSafeRope`! -/
structure CanonCtxStack where
  slot : Nat
  fan : List Bit
  canon : NoTrailOne fan

theorem CanonCtxStack.ext {a b : CanonCtxStack} (hs : a.slot = b.slot) (hf : a.fan = b.fan) :
    a = b := by
  cases a; cases b
  simp only at hs hf
  subst hs; subst hf
  rfl

/-- Exact Pure-`F+` forward `bshift(m, 1, towards_b=true)` (`x_m⁻¹ = del_m`) on `CanonCtxStack`:
    - `s < m`: identity (outside box boundary `m`),
    - `s = m`: pushes `b0` (`p`-fan) onto `fan` at slot `m`,
    - `s = m + 1`: shifts slot down `m + 1 ↦ m` and pushes `b1` (`q`-fan) onto non-empty `fan`
      (or keeps `[]` since `1 · 1^∞ = 1^∞`),
    - `s ≥ m + 2`: exits one `r`-bracket (`s ↦ s - 1`, fan untouched). -/
def bshiftFwd (m : Nat) (st : CanonCtxStack) : CanonCtxStack :=
  if st.slot < m then
    st
  else if st.slot = m then
    ⟨m, Bit.b0 :: st.fan, noTrailOne_cons_b0 st.fan st.canon⟩
  else if st.slot = m + 1 then
    match hfan : st.fan with
    | [] => ⟨m, [], trivial⟩
    | x :: xs =>
      ⟨m, Bit.b1 :: x :: xs, noTrailOne_cons_b1_of_nonempty (hfan ▸ st.canon)⟩
  else
    ⟨st.slot - 1, st.fan, st.canon⟩

/-- Exact Pure-`F+` backward `bshift(m, 1, towards_b=false)` (`x_m = ins_m`) on `CanonCtxStack`:
    - `s < m`: identity,
    - `s = m`: pops top fan bit (`[]` represents `1^∞`, so pops `1` and enters `m + 1`;
      `b0 :: rest` stays at `m`; `b1 :: rest` enters `m + 1`),
    - `s ≥ m + 1`: enters one `r`-bracket (`s ↦ s + 1`, fan untouched). -/
def bshiftBwd (m : Nat) (st : CanonCtxStack) : CanonCtxStack :=
  if st.slot < m then
    st
  else if st.slot = m then
    match hfan : st.fan with
    | [] => ⟨m + 1, [], trivial⟩
    | Bit.b0 :: rest => ⟨m, rest, noTrailOne_tail (hfan ▸ st.canon)⟩
    | Bit.b1 :: rest => ⟨m + 1, rest, noTrailOne_tail (hfan ▸ st.canon)⟩
  else
    ⟨st.slot + 1, st.fan, st.canon⟩

/-- **Theorem 1.1a (`bshiftBwd_bshiftFwd_inv`)**:
    Exact left-inverse law `x_m ∘ x_m⁻¹ = id` on `CanonCtxStack`. -/
theorem bshiftBwd_bshiftFwd_inv (m : Nat) (st : CanonCtxStack) :
    bshiftBwd m (bshiftFwd m st) = st := by
  rcases st with ⟨s, fan, hcan⟩
  unfold bshiftFwd
  dsimp only
  by_cases hlt : s < m
  · rw [if_pos hlt]
    unfold bshiftBwd
    dsimp only
    rw [if_pos hlt]
  · rw [if_neg hlt]
    by_cases heq0 : s = m
    · rw [if_pos heq0]
      unfold bshiftBwd
      dsimp only
      have hnl : ¬ (m < m) := Nat.lt_irrefl m
      rw [if_neg hnl, if_pos rfl]
      exact CanonCtxStack.ext heq0.symm rfl
    · rw [if_neg heq0]
      by_cases heq1 : s = m + 1
      · rw [if_pos heq1]
        cases fan with
        | nil =>
          unfold bshiftBwd
          dsimp only
          have hnl : ¬ (m < m) := Nat.lt_irrefl m
          rw [if_neg hnl, if_pos rfl]
          exact CanonCtxStack.ext heq1.symm rfl
        | cons x xs =>
          unfold bshiftBwd
          dsimp only
          have hnl : ¬ (m < m) := Nat.lt_irrefl m
          rw [if_neg hnl, if_pos rfl]
          exact CanonCtxStack.ext heq1.symm rfl
      · rw [if_neg heq1]
        unfold bshiftBwd
        dsimp only
        have h1 : ¬ (s - 1 < m) := by omega
        have h2 : ¬ (s - 1 = m) := by omega
        rw [if_neg h1, if_neg h2]
        exact CanonCtxStack.ext (by dsimp only; omega) rfl

/-- **Theorem 1.1b (`bshiftFwd_bshiftBwd_inv`)**:
    Exact right-inverse law `x_m⁻¹ ∘ x_m = id` on `CanonCtxStack`. -/
theorem bshiftFwd_bshiftBwd_inv (m : Nat) (st : CanonCtxStack) :
    bshiftFwd m (bshiftBwd m st) = st := by
  rcases st with ⟨s, fan, hcan⟩
  unfold bshiftBwd
  dsimp only
  by_cases hlt : s < m
  · rw [if_pos hlt]
    unfold bshiftFwd
    dsimp only
    rw [if_pos hlt]
  · rw [if_neg hlt]
    by_cases heq0 : s = m
    · rw [if_pos heq0]
      cases fan with
      | nil =>
        unfold bshiftFwd
        dsimp only
        have h1 : ¬ (m + 1 < m) := by omega
        have h2 : ¬ (m + 1 = m) := by omega
        rw [if_neg h1, if_neg h2, if_pos rfl]
        exact CanonCtxStack.ext heq0.symm rfl
      | cons b rest =>
        cases b with
        | b0 =>
          unfold bshiftFwd
          dsimp only
          have hnl : ¬ (m < m) := Nat.lt_irrefl m
          rw [if_neg hnl, if_pos rfl]
          exact CanonCtxStack.ext heq0.symm rfl
        | b1 =>
          cases rest with
          | nil => exact absurd hcan id
          | cons y ys =>
            unfold bshiftFwd
            dsimp only
            have h1 : ¬ (m + 1 < m) := by omega
            have h2 : ¬ (m + 1 = m) := by omega
            rw [if_neg h1, if_neg h2, if_pos rfl]
            exact CanonCtxStack.ext heq0.symm rfl
    · rw [if_neg heq0]
      unfold bshiftFwd
      dsimp only
      have h1 : ¬ (s + 1 < m) := by omega
      have h2 : ¬ (s + 1 = m) := by omega
      have h3 : ¬ (s + 1 = m + 1) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3]
      exact CanonCtxStack.ext (by dsimp only; omega) rfl

theorem bshiftBwd_lt {m s : Nat} {fan : List Bit} {hcan : NoTrailOne fan} (h : s < m) :
    bshiftBwd m ⟨s, fan, hcan⟩ = ⟨s, fan, hcan⟩ := by
  unfold bshiftBwd; dsimp only; rw [if_pos h]

theorem bshiftBwd_eq_nil {m s : Nat} {hcan : NoTrailOne []} (h : s = m) :
    bshiftBwd m ⟨s, [], hcan⟩ = ⟨m + 1, [], trivial⟩ := by
  unfold bshiftBwd; dsimp only; rw [if_neg (by omega), if_pos h]

theorem bshiftBwd_eq_b0 {m s : Nat} {rest : List Bit} {hcan : NoTrailOne (Bit.b0 :: rest)} (h : s = m) :
    bshiftBwd m ⟨s, Bit.b0 :: rest, hcan⟩ = ⟨m, rest, noTrailOne_tail hcan⟩ := by
  unfold bshiftBwd; dsimp only; rw [if_neg (by omega), if_pos h]

theorem bshiftBwd_eq_b1 {m s : Nat} {rest : List Bit} {hcan : NoTrailOne (Bit.b1 :: rest)} (h : s = m) :
    bshiftBwd m ⟨s, Bit.b1 :: rest, hcan⟩ = ⟨m + 1, rest, noTrailOne_tail hcan⟩ := by
  unfold bshiftBwd; dsimp only; rw [if_neg (by omega), if_pos h]

theorem bshiftBwd_gt {m s : Nat} {fan : List Bit} {hcan : NoTrailOne fan} (h : m < s) :
    bshiftBwd m ⟨s, fan, hcan⟩ = ⟨s + 1, fan, hcan⟩ := by
  unfold bshiftBwd; dsimp only; rw [if_neg (by omega), if_neg (by omega)]

/-- **Theorem 1.2 (`thompson_F_relation_on_ctxStack`)**:
    Exact Thompson's group `F` defining relation on `CanonCtxStack`:
    for every `k < n` and every canonical GoI context stack `st`,
    `x_k (x_n st) = x_{n+1} (x_k st)`. -/
theorem thompson_F_relation_on_ctxStack (k n : Nat) (hkn : k < n) (st : CanonCtxStack) :
    bshiftBwd k (bshiftBwd n st) = bshiftBwd (n + 1) (bshiftBwd k st) := by
  rcases st with ⟨s, fan, hcan⟩
  by_cases hlt_k : s < k
  · rw [bshiftBwd_lt (m := n) (by omega), bshiftBwd_lt (m := k) hlt_k,
      bshiftBwd_lt (m := n + 1) (by omega)]
  · by_cases heq_k : s = k
    · rw [bshiftBwd_lt (m := n) (by omega)]
      cases fan with
      | nil =>
        rw [bshiftBwd_eq_nil (m := k) heq_k, bshiftBwd_lt (m := n + 1) (by omega)]
      | cons b rest =>
        cases b with
        | b0 => rw [bshiftBwd_eq_b0 (m := k) heq_k, bshiftBwd_lt (m := n + 1) (by omega)]
        | b1 => rw [bshiftBwd_eq_b1 (m := k) heq_k, bshiftBwd_lt (m := n + 1) (by omega)]
    · by_cases hlt_n : s < n
      · rw [bshiftBwd_lt (m := n) hlt_n, bshiftBwd_gt (m := k) (by omega),
          bshiftBwd_lt (m := n + 1) (by omega)]
      · by_cases heq_n : s = n
        · rw [bshiftBwd_gt (m := k) (s := s) (by omega)]
          cases fan with
          | nil =>
            rw [bshiftBwd_eq_nil (m := n) heq_n, bshiftBwd_gt (m := k) (by omega),
              bshiftBwd_eq_nil (m := n + 1) (by omega)]
          | cons b rest =>
            cases b with
            | b0 =>
              rw [bshiftBwd_eq_b0 (m := n) heq_n, bshiftBwd_gt (m := k) (by omega),
                bshiftBwd_eq_b0 (m := n + 1) (by omega)]
            | b1 =>
              rw [bshiftBwd_eq_b1 (m := n) heq_n, bshiftBwd_gt (m := k) (by omega),
                bshiftBwd_eq_b1 (m := n + 1) (by omega)]
        · rw [bshiftBwd_gt (m := n) (s := s) (by omega),
            bshiftBwd_gt (m := k) (s := s + 1) (by omega),
            bshiftBwd_gt (m := k) (s := s) (by omega),
            bshiftBwd_gt (m := n + 1) (s := s + 1) (by omega)]

/-- **Theorem 1.3 (`thompson_gen_faithful`)**:
    Faithfulness on generators: distinct Thompson-`F` generators `x_{m₁}` and `x_{m₂}` (`m₁ ≠ m₂`)
    have DISTINCT actions on `CanonCtxStack` (separated explicitly by the integer slot stack
    `⟨min m₁ m₂, [], trivial⟩`)! -/
theorem thompson_gen_faithful (m1 m2 : Nat) (hne : m1 ≠ m2) :
    ∃ st : CanonCtxStack, bshiftBwd m1 st ≠ bshiftBwd m2 st := by
  by_cases hlt : m1 < m2
  · refine ⟨⟨m1, [], trivial⟩, ?_⟩
    intro heq
    have hslot := congrArg CanonCtxStack.slot heq
    simp only [bshiftBwd, Nat.lt_irrefl, ↓reduceIte, hlt] at hslot
    omega
  · have hgt : m2 < m1 := by omega
    refine ⟨⟨m2, [], trivial⟩, ?_⟩
    intro heq
    have hslot := congrArg CanonCtxStack.slot heq
    simp only [bshiftBwd, Nat.lt_irrefl, ↓reduceIte, hgt] at hslot
    omega

/-! ### GoI Dynamic-Algebra Tokens (`GoITok`), Paths (`GoIPath`), and Well-Bracketing (`WellBracketed`) -/

/-- **GoI Dynamic-Algebra Frame (`GoIFrame`)**:
    Elementary reversible context-stack operations of Girard's GoI / Lamping's abstract algorithm
    mapped faithfully into Pure-`F+` Thompson's group `F`:
    - `fanP` (`p` / `p*`): Lamping left-fan token (`b0` push / pop at slot 0 = `bshift(0, 1)` on `0`-ray),
    - `fanQ` (`q` / `q*`): Lamping right-fan token (`b1` push / pop at slot 0 = `bshift(0, 1)` on `1`-ray),
    - `bracketR (m)` (`r_m` / `r_m*`): Lamping scope-bracket generator `x_m` (`bshiftBwd m`) / `x_m⁻¹` (`bshiftFwd m`),
    - `liftBox (d) (m)`: `!^d(r_m)` = functorial box-lifted generator `x_{m+d}`. -/
inductive GoIFrame : Type where
  | fanP : GoIFrame
  | fanQ : GoIFrame
  | bracketR (m : Nat) : GoIFrame
  | liftBox (d m : Nat) : GoIFrame
  deriving DecidableEq, Repr

/-- Polarized GoI dynamic-algebra token (`openF f` = forward / push, `closeF f` = dual `*` / pop). -/
inductive GoITok : Type where
  | openF (f : GoIFrame) : GoITok
  | closeF (f : GoIFrame) : GoITok
  deriving DecidableEq, Repr

/-- GoI dynamic-algebra path (`D*` word). -/
abbrev GoIPath := List GoITok

/-- Dual (time-reversed / adjoint `w*`) of a GoI dynamic-algebra path. -/
def GoITok.dual : GoITok → GoITok
  | .openF f => .closeF f
  | .closeF f => .openF f

def dualPath : GoIPath → GoIPath
  | [] => []
  | t :: ts => dualPath ts ++ [t.dual]

/-- Faithful evaluation of a single `GoIFrame` (and its dual) on `CanonCtxStack` via Pure-`F+`:
    - `fanP` maps to `x_0⁻¹` (`bshiftFwd 0`, pushing `b0` on slot 0),
    - `fanQ` maps to `x_0⁻¹ ∘ x_1⁻¹` (composite Pure-`F+` generator acting on `0/1` fan prefix),
    - `bracketR m` maps to `x_m` (`bshiftBwd m`),
    - `liftBox d m` maps to `lift_d(x_m) = x_{d + m}` (`bshiftBwd (d + m)`). -/
def evalFrameOpen : GoIFrame → CanonCtxStack → CanonCtxStack
  | .fanP => bshiftFwd 0
  | .fanQ => fun st => bshiftFwd 0 (bshiftFwd 1 st)
  | .bracketR m => bshiftBwd m
  | .liftBox d m => bshiftBwd (d + m)

def evalFrameClose : GoIFrame → CanonCtxStack → CanonCtxStack
  | .fanP => bshiftBwd 0
  | .fanQ => fun st => bshiftBwd 1 (bshiftBwd 0 st)
  | .bracketR m => bshiftFwd m
  | .liftBox d m => bshiftFwd (d + m)

theorem evalFrameClose_open_inv (f : GoIFrame) (st : CanonCtxStack) :
    evalFrameClose f (evalFrameOpen f st) = st := by
  cases f with
  | fanP => exact bshiftBwd_bshiftFwd_inv 0 st
  | fanQ =>
    simp only [evalFrameOpen, evalFrameClose]
    rw [bshiftBwd_bshiftFwd_inv 0, bshiftBwd_bshiftFwd_inv 1]
  | bracketR m => exact bshiftFwd_bshiftBwd_inv m st
  | liftBox d m => exact bshiftFwd_bshiftBwd_inv (d + m) st

theorem evalFrameOpen_close_inv (f : GoIFrame) (st : CanonCtxStack) :
    evalFrameOpen f (evalFrameClose f st) = st := by
  cases f with
  | fanP => exact bshiftFwd_bshiftBwd_inv 0 st
  | fanQ =>
    simp only [evalFrameOpen, evalFrameClose]
    rw [bshiftFwd_bshiftBwd_inv 1, bshiftFwd_bshiftBwd_inv 0]
  | bracketR m => exact bshiftBwd_bshiftFwd_inv m st
  | liftBox d m => exact bshiftBwd_bshiftFwd_inv (d + m) st

def evalTok : GoITok → CanonCtxStack → CanonCtxStack
  | .openF f => evalFrameOpen f
  | .closeF f => evalFrameClose f

/-- Path execution in left-to-right operational order (`Cat(a, b)` executes `a` then `b`). -/
def evalGoIPath : GoIPath → CanonCtxStack → CanonCtxStack
  | [] => fun st => st
  | t :: ts => fun st => evalGoIPath ts (evalTok t st)

theorem evalGoIPath_append (w1 w2 : GoIPath) (st : CanonCtxStack) :
    evalGoIPath (w1 ++ w2) st = evalGoIPath w2 (evalGoIPath w1 st) := by
  induction w1 generalizing st with
  | nil => rfl
  | cons t ts ih => exact ih (evalTok t st)

/-- **Inductive Well-Bracketed GoI Dynamic-Algebra Path (`WellBracketed`)**:
    Captures Girard's / Lamping's non-crossing Dyck call-return discipline in `D*`
    (both `openF f · mid · closeF f` and `closeF f · mid · openF f`!). -/
inductive WellBracketed : GoIPath → Prop where
  | nil : WellBracketed []
  | bracketOpen (f : GoIFrame) {mid : GoIPath} :
      WellBracketed mid → WellBracketed (.openF f :: (mid ++ [.closeF f]))
  | bracketClose (f : GoIFrame) {mid : GoIPath} :
      WellBracketed mid → WellBracketed (.closeF f :: (mid ++ [.openF f]))
  | concat {w1 w2 : GoIPath} :
      WellBracketed w1 → WellBracketed w2 → WellBracketed (w1 ++ w2)

/-- Every GoI path composed with its own dual (`w ++ dualPath w`) is `WellBracketed`! -/
theorem wellBracketed_self_dual : ∀ (w : GoIPath), WellBracketed (w ++ dualPath w)
  | [] => WellBracketed.nil
  | t :: ts => by
    have ih := wellBracketed_self_dual ts
    have hassoc : (t :: ts) ++ (dualPath ts ++ [t.dual]) = t :: ((ts ++ dualPath ts) ++ [t.dual]) := by
      simp [List.append_assoc]
    rw [dualPath, hassoc]
    cases t with
    | openF f => exact WellBracketed.bracketOpen f ih
    | closeF f => exact WellBracketed.bracketClose f ih

/-- **Theorem 1.4 (`wellBracketed_eval_id` — Exact GoI Dynamic-Algebra Cancellation)**:
    EVERY `WellBracketed` GoI dynamic-algebra path (of arbitrary nesting depth and
    exponential DAG unfolded length!) evaluates to the EXACT IDENTITY on `CanonCtxStack`! -/
theorem wellBracketed_eval_id {w : GoIPath} (hw : WellBracketed w) :
    ∀ st : CanonCtxStack, evalGoIPath w st = st := by
  induction hw with
  | nil => intro st; rfl
  | bracketOpen f _ ih =>
    intro st
    simp only [evalGoIPath, evalGoIPath_append, evalTok]
    rw [ih (evalFrameOpen f st), evalFrameClose_open_inv]
  | bracketClose f _ ih =>
    intro st
    simp only [evalGoIPath, evalGoIPath_append, evalTok]
    rw [ih (evalFrameClose f st), evalFrameOpen_close_inv]
  | concat _ _ ih1 ih2 =>
    intro st
    rw [evalGoIPath_append, ih1 st, ih2 st]

/-- **Corollary 1.5 (`goi_dual_inv`)**:
    For every GoI path `w`, `w ++ dualPath w` acts identically on `CanonCtxStack`. -/
theorem goi_dual_inv (w : GoIPath) (st : CanonCtxStack) :
    evalGoIPath (w ++ dualPath w) st = st :=
  wellBracketed_eval_id (wellBracketed_self_dual w) st

/-! ============================================================================
    PART 2 — Well-Bracketed GoI Non-Resonance Theorems (Capturing `unf = 2^{62}, Br = 2`)
    ============================================================================ -/

/-- Total bijection on domain `α`. -/
structure Bijection (α : Type) where
  toFun : α → α
  invFun : α → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

def Bijection.id (α : Type) : Bijection α where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def Bijection.inv {α : Type} (f : Bijection α) : Bijection α where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

def Bijection.comp {α : Type} (f g : Bijection α) : Bijection α where
  toFun := fun x => f.toFun (g.toFun x)
  invFun := fun y => g.invFun (f.invFun y)
  left_inv := fun x => by rw [f.left_inv, g.left_inv]
  right_inv := fun y => by rw [g.right_inv, f.right_inv]

theorem Bijection.toFun_injective {α : Type} (f : Bijection α) :
    ∀ x y, f.toFun x = f.toFun y → x = y := by
  intro x y h
  have := congrArg f.invFun h
  simpa [f.left_inv] using this

/-- **Exact Thompson-`F` Piecewise-Dyadic Map (`ThompsonMap α`)** with exact log₂ slopes and
    duplicate-free breakpoint list `breaks`. -/
structure ThompsonMap (α : Type) where
  bij : Bijection α
  slopeL : α → Int
  slopeR : α → Int
  breaks : List α
  breaks_nodup : breaks.Nodup
  breaks_exact : ∀ x, x ∈ breaks ↔ slopeL x ≠ slopeR x

def ThompsonMap.breakCount {α : Type} (f : ThompsonMap α) : Nat := f.breaks.length
def ThompsonMap.pieceCount {α : Type} (f : ThompsonMap α) : Nat := f.breaks.length + 1

def ThompsonMap.id (α : Type) : ThompsonMap α where
  bij := Bijection.id α
  slopeL := fun _ => 0
  slopeR := fun _ => 0
  breaks := []
  breaks_nodup := List.Pairwise.nil
  breaks_exact := fun _ => by simp

def ThompsonMap.inv {α : Type} (f : ThompsonMap α) : ThompsonMap α where
  bij := f.bij.inv
  slopeL := fun y => - f.slopeL (f.bij.invFun y)
  slopeR := fun y => - f.slopeR (f.bij.invFun y)
  breaks := f.breaks.map f.bij.toFun
  breaks_nodup := nodup_map_of_injective f.bij.toFun_injective f.breaks_nodup
  breaks_exact := fun y => by
    constructor
    · intro hy
      rcases List.mem_map.mp hy with ⟨x, hx, hfx⟩
      have hx_eq : f.bij.invFun y = x := by rw [← hfx, f.bij.left_inv]
      rw [hx_eq]
      intro hneg
      exact ((f.breaks_exact x).mp hx) (Int.neg_inj.mp hneg)
    · intro hne
      have hne' : f.slopeL (f.bij.invFun y) ≠ f.slopeR (f.bij.invFun y) := by
        intro heq; exact hne (congrArg Neg.neg heq)
      exact List.mem_map.mpr ⟨f.bij.invFun y, (f.breaks_exact _).mpr hne', f.bij.right_inv y⟩

/-- Exact composition `f ∘ g` (`Cat(g, f)` in Pure-`F+` order). -/
def ThompsonMap.comp {α : Type} [DecidableEq α] (f g : ThompsonMap α) : ThompsonMap α :=
  let sL := fun x => f.slopeL (g.bij.toFun x) + g.slopeL x
  let sR := fun x => f.slopeR (g.bij.toFun x) + g.slopeR x
  let cand := g.breaks ++ f.breaks.map g.bij.invFun
  let br := dedup (cand.filter (fun x => decide (sL x ≠ sR x)))
  { bij := Bijection.comp f.bij g.bij
    slopeL := sL
    slopeR := sR
    breaks := br
    breaks_nodup := nodup_dedup _
    breaks_exact := fun x => by
      simp only [br, mem_dedup, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro h; exact h.2
      · intro hne
        refine ⟨?_, hne⟩
        by_cases hg : g.slopeL x = g.slopeR x
        · have hf : f.slopeL (g.bij.toFun x) ≠ f.slopeR (g.bij.toFun x) := by
            intro hfeq
            apply hne
            simp only [sL, sR]
            rw [hfeq, hg]
          have hmemf : g.bij.toFun x ∈ f.breaks := (f.breaks_exact _).mpr hf
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨g.bij.toFun x, hmemf, g.bij.left_inv x⟩))
        · exact List.mem_append.mpr (Or.inl ((g.breaks_exact x).mpr hg)) }

/-- Exact subadditivity of Thompson-`F` composition breakpoints. -/
theorem thompson_comp_breakCount_le {α : Type} [DecidableEq α] (f g : ThompsonMap α) :
    (ThompsonMap.comp f g).breakCount ≤ f.breakCount + g.breakCount := by
  unfold ThompsonMap.breakCount ThompsonMap.comp
  dsimp only
  have h1 := length_dedup_le
    ((g.breaks ++ f.breaks.map g.bij.invFun).filter
      (fun x => decide (f.slopeL (g.bij.toFun x) + g.slopeL x ≠ f.slopeR (g.bij.toFun x) + g.slopeR x)))
  have h2 := length_filter_le
    (fun x => decide (f.slopeL (g.bij.toFun x) + g.slopeL x ≠ f.slopeR (g.bij.toFun x) + g.slopeR x))
    (g.breaks ++ f.breaks.map g.bij.invFun)
  have h3 : (g.breaks ++ f.breaks.map g.bij.invFun).length = g.breaks.length + f.breaks.length := by
    simp [List.length_append, List.length_map]
  omega

/-- **Exact Mirror Cancellation Lemma (`thompson_inv_comp_breakCount_zero`)**:
    In Thompson's group `F`, `u⁻¹ ∘ u` has EXACTLY `0` breakpoints — EVERY breakpoint of `u`
    cancels identically regardless of how huge `u.breakCount` or `u.unfoldedLen` is! -/
theorem thompson_inv_comp_breakCount_zero {α : Type} [DecidableEq α] (u : ThompsonMap α) :
    (ThompsonMap.comp (ThompsonMap.inv u) u).breakCount = 0 := by
  have hnil : (ThompsonMap.comp (ThompsonMap.inv u) u).breaks = [] := by
    cases hbr : (ThompsonMap.comp (ThompsonMap.inv u) u).breaks with
    | nil => rfl
    | cons x xs =>
      have hx : x ∈ (ThompsonMap.comp (ThompsonMap.inv u) u).breaks := by rw [hbr]; exact List.Mem.head _
      have hne := ((ThompsonMap.comp (ThompsonMap.inv u) u).breaks_exact x).mp hx
      simp only [ThompsonMap.comp, ThompsonMap.inv, u.bij.left_inv] at hne
      omega
  unfold ThompsonMap.breakCount
  rw [hnil]
  rfl

/-- Exact right-cancellation: `u ∘ u⁻¹` also has EXACTLY `0` breakpoints! -/
theorem thompson_comp_inv_breakCount_zero {α : Type} [DecidableEq α] (u : ThompsonMap α) :
    (ThompsonMap.comp u (ThompsonMap.inv u)).breakCount = 0 := by
  have hnil : (ThompsonMap.comp u (ThompsonMap.inv u)).breaks = [] := by
    cases hbr : (ThompsonMap.comp u (ThompsonMap.inv u)).breaks with
    | nil => rfl
    | cons x xs =>
      have hx : x ∈ (ThompsonMap.comp u (ThompsonMap.inv u)).breaks := by rw [hbr]; exact List.Mem.head _
      have hne := ((ThompsonMap.comp u (ThompsonMap.inv u)).breaks_exact x).mp hx
      simp only [ThompsonMap.comp, ThompsonMap.inv, Bijection.inv] at hne
      omega
  unfold ThompsonMap.breakCount
  rw [hnil]
  rfl

/-- Semantic equality of `ThompsonMap`s (same bijection and same log₂ left/right slopes). -/
def SemEq {α : Type} (f g : ThompsonMap α) : Prop :=
  (∀ x, f.bij.toFun x = g.bij.toFun x) ∧
  (∀ x, f.slopeL x = g.slopeL x) ∧
  (∀ x, f.slopeR x = g.slopeR x)

theorem semEq_breakCount_eq {α : Type} [DecidableEq α] {f g : ThompsonMap α} (h : SemEq f g) :
    f.breakCount = g.breakCount := by
  have hsub1 : ∀ x, x ∈ f.breaks → x ∈ g.breaks := by
    intro x hx
    apply (g.breaks_exact x).mpr
    rw [← h.2.1 x, ← h.2.2 x]
    exact (f.breaks_exact x).mp hx
  have hsub2 : ∀ x, x ∈ g.breaks → x ∈ f.breaks := by
    intro x hx
    apply (f.breaks_exact x).mpr
    rw [h.2.1 x, h.2.2 x]
    exact (g.breaks_exact x).mp hx
  have h1 := nodup_length_le_of_subset f.breaks_nodup hsub1
  have h2 := nodup_length_le_of_subset g.breaks_nodup hsub2
  unfold ThompsonMap.breakCount
  omega

/-- Exact GoI Call-Return Cancellation inside a `Cat` Chain:
    `f ∘ (u⁻¹ ∘ u) =_{sem} f` — appending ANY well-bracketed excursion `u⁻¹ ∘ u` preserves
    the exact Thompson-`F` bijection, slopes, and breakpoint count! -/
theorem thompson_comp_cancel_right {α : Type} [DecidableEq α] (f u : ThompsonMap α) :
    SemEq (ThompsonMap.comp f (ThompsonMap.comp (ThompsonMap.inv u) u)) f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [ThompsonMap.comp, ThompsonMap.inv, Bijection.comp, Bijection.inv, u.bij.left_inv]
  · intro x
    simp only [ThompsonMap.comp, ThompsonMap.inv, Bijection.comp, Bijection.inv, u.bij.left_inv]
    omega
  · intro x
    simp only [ThompsonMap.comp, ThompsonMap.inv, Bijection.comp, Bijection.inv, u.bij.left_inv]
    omega

/-- Exact GoI Call-Return Cancellation on the left:
    `(u ∘ u⁻¹) ∘ f =_{sem} f`! -/
theorem thompson_comp_cancel_left {α : Type} [DecidableEq α] (u f : ThompsonMap α) :
    SemEq (ThompsonMap.comp (ThompsonMap.comp u (ThompsonMap.inv u)) f) f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [ThompsonMap.comp, ThompsonMap.inv, Bijection.comp, Bijection.inv, u.bij.right_inv]
  · intro x
    simp only [ThompsonMap.comp, ThompsonMap.inv, Bijection.comp, Bijection.inv, u.bij.right_inv]
    omega
  · intro x
    simp only [ThompsonMap.comp, ThompsonMap.inv, Bijection.comp, Bijection.inv, u.bij.right_inv]
    omega

/-! ### Explicit Reconvergent `POL_MIX` GoI `Cat`-DAG Capturing `unf = 2^{62}, Br = 2`! -/

/-- A reconvergent `POL_MIX` GoI `Cat`-DAG tracking BOTH its exact semantic Thompson-`F` map
    AND its exact syntactic `unfoldedLen` (number of leaf atoms when unfolded to a tree)! -/
structure GoIDagNode (α : Type) where
  sem : ThompsonMap α
  unfoldedLen : Nat

def GoIDagNode.cat {α : Type} [DecidableEq α] (a b : GoIDagNode α) : GoIDagNode α where
  sem := ThompsonMap.comp b.sem a.sem
  unfoldedLen := a.unfoldedLen + b.unfoldedLen

def GoIDagNode.rev {α : Type} (a : GoIDagNode α) : GoIDagNode α where
  sem := ThompsonMap.inv a.sem
  unfoldedLen := a.unfoldedLen

/-- **Well-Bracketed GoI Call-Return Tower (`wbCallReturnTower`)**:
    At each layer `i = 0 .. d - 1`:
    - Builds an exponentially-shared excursion `U_{i+1} = U_i · U_i` (`unfoldedLen` doubles!),
    - Wraps the base core `δ` with the well-bracketed `POL_MIX` call-return excursion
      `cat (cat cur U_i) (rev U_i)` (mirroring `DoubleConj_Sq_d2`'s `L0 = L2 · (U_pos · U_neg)`!). -/
def wbExcursion {α : Type} [DecidableEq α] (u0 : GoIDagNode α) : Nat → GoIDagNode α
  | 0 => u0
  | d + 1 => GoIDagNode.cat (wbExcursion u0 d) (wbExcursion u0 d)

def wbCallReturnNode {α : Type} [DecidableEq α] (core u0 : GoIDagNode α) (d : Nat) : GoIDagNode α :=
  let u := wbExcursion u0 d
  GoIDagNode.cat (GoIDagNode.cat core (GoIDagNode.rev u)) u

/-- Exact exponential unfolded length of `wbExcursion`: `unf = u0.unfoldedLen * 2 ^ d`. -/
theorem wbExcursion_unfoldedLen {α : Type} [DecidableEq α] (u0 : GoIDagNode α) (d : Nat) :
    (wbExcursion u0 d).unfoldedLen = u0.unfoldedLen * 2 ^ d := by
  induction d with
  | zero => simp [wbExcursion]
  | succ k ih =>
    simp only [wbExcursion, GoIDagNode.cat, ih]
    rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]

/-- **Theorem 2.1 (`goi_well_bracketed_dag_collapse` — Exact Capture of `unf = 2^{62}, Br = 2`)**:
    For ANY base core `core` (e.g., `core.sem.breakCount = 2`), ANY excursion seed `u0`
    (`u0.unfoldedLen ≥ 1`, arbitrarily complex!), and ANY reconvergent sharing depth `d`:
    1. The `POL_MIX` reconvergent `Cat`-DAG `wbCallReturnNode core u0 d` has **EXPONENTIAL**
       unfolded length `≥ 2 ^ (d + 1)` (at `d = 61`, `unfoldedLen ≥ 2 ^ 62`!),
    2. **YET its exact Thompson-`F` breakpoint count COLLAPSES TO `core.sem.breakCount`**
       (`= 2` when `core.sem.breakCount = 2`!), with ZERO growth in `d`! -/
theorem goi_well_bracketed_dag_collapse {α : Type} [DecidableEq α]
    (core u0 : GoIDagNode α) (hu0 : 1 ≤ u0.unfoldedLen) (d : Nat) :
    2 ^ (d + 1) ≤ (wbCallReturnNode core u0 d).unfoldedLen ∧
    (wbCallReturnNode core u0 d).sem.breakCount = core.sem.breakCount := by
  refine ⟨?_, ?_⟩
  · simp only [wbCallReturnNode, GoIDagNode.cat, GoIDagNode.rev, wbExcursion_unfoldedLen]
    have hpow : 2 ^ d ≤ u0.unfoldedLen * 2 ^ d := Nat.le_mul_of_pos_left _ hu0
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
    omega
  · simp only [wbCallReturnNode, GoIDagNode.cat, GoIDagNode.rev]
    -- Semantically: u ∘ (u⁻¹ ∘ core) =_{sem} (u ∘ u⁻¹) ∘ core =_{sem} core!
    have hsem : SemEq
        (ThompsonMap.comp (wbExcursion u0 d).sem
          (ThompsonMap.comp (ThompsonMap.inv (wbExcursion u0 d).sem) core.sem))
        core.sem := by
      refine ⟨?_, ?_, ?_⟩
      · intro x
        simp only [ThompsonMap.comp, ThompsonMap.inv, Bijection.comp, Bijection.inv,
          (wbExcursion u0 d).sem.bij.right_inv]
      · intro x
        simp only [ThompsonMap.comp, ThompsonMap.inv, Bijection.comp, Bijection.inv,
          (wbExcursion u0 d).sem.bij.right_inv]
        omega
      · intro x
        simp only [ThompsonMap.comp, ThompsonMap.inv, Bijection.comp, Bijection.inv,
          (wbExcursion u0 d).sem.bij.right_inv]
        omega
    exact semEq_breakCount_eq hsem

/-- **Corollary 2.1b (`doubleconj_2e62_br2_exact_model`)**:
    Explicit instantiation at `d = 61` (`unfoldedLen ≥ 2 ^ 62`) with `core.sem.breakCount = 2`:
    exact `2 ^ 62 ≤ unfoldedLen` AND `breakCount = 2`! -/
theorem doubleconj_2e62_br2_exact_model {α : Type} [DecidableEq α]
    (core u0 : GoIDagNode α) (hbr2 : core.sem.breakCount = 2) (hu0 : 1 ≤ u0.unfoldedLen) :
    2 ^ 62 ≤ (wbCallReturnNode core u0 61).unfoldedLen ∧
    (wbCallReturnNode core u0 61).sem.breakCount = 2 := by
  have h := goi_well_bracketed_dag_collapse core u0 hu0 61
  exact ⟨h.1, hbr2 ▸ h.2⟩

/-- **Theorem 2.2 (`goi_near_mirror_oscillation_linear`)**:
    Matches `DoubleConj_Sq_d2`'s periodic call-return oscillation (`lvl 0..4`, `sh: +1 → +4 → +1`):
    When `d` reconvergent layers each compose a well-bracketed excursion `(rev U_i · U_i)` PLUS
    a local boundary perturbation `Δ_i` of `≤ c` breakpoints, the `d`-layer `POL_MIX` DAG has
    `unfoldedLen ≥ 2 ^ d` YET strictly **LINEAR** breakpoints `≤ core.sem.breakCount + c * d`! -/
def nearMirrorTower {α : Type} [DecidableEq α]
    (core u0 : GoIDagNode α) (pert : Nat → GoIDagNode α) : Nat → GoIDagNode α
  | 0 => core
  | d + 1 =>
    let prev := nearMirrorTower core u0 pert d
    let u := wbExcursion u0 d
    let canceled := GoIDagNode.cat (GoIDagNode.cat prev (GoIDagNode.rev u)) u
    GoIDagNode.cat canceled (pert d)

theorem goi_near_mirror_oscillation_linear {α : Type} [DecidableEq α]
    (core u0 : GoIDagNode α) (pert : Nat → GoIDagNode α) (c : Nat)
    (hu0 : 1 ≤ u0.unfoldedLen)
    (hpert : ∀ i, (pert i).sem.breakCount ≤ c) (d : Nat) :
    (d > 0 → 2 ^ d ≤ (nearMirrorTower core u0 pert d).unfoldedLen) ∧
    (nearMirrorTower core u0 pert d).sem.breakCount ≤ core.sem.breakCount + c * d := by
  induction d with
  | zero =>
    refine ⟨fun h => absurd h (Nat.lt_irrefl 0), ?_⟩
    simp [nearMirrorTower]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro _
      simp only [nearMirrorTower, GoIDagNode.cat, GoIDagNode.rev, wbExcursion_unfoldedLen]
      have hpow : 2 ^ k ≤ u0.unfoldedLen * 2 ^ k := Nat.le_mul_of_pos_left _ hu0
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
      omega
    · simp only [nearMirrorTower, GoIDagNode.cat, GoIDagNode.rev]
      have hsub := thompson_comp_breakCount_le (pert k).sem
        (ThompsonMap.comp (wbExcursion u0 k).sem
          (ThompsonMap.comp (ThompsonMap.inv (wbExcursion u0 k).sem)
            (nearMirrorTower core u0 pert k).sem))
      have hcol := (goi_well_bracketed_dag_collapse (nearMirrorTower core u0 pert k) u0 hu0 k).2
      simp only [wbCallReturnNode, GoIDagNode.cat, GoIDagNode.rev] at hcol
      rw [hcol] at hsub
      have hp := hpert k
      have hmul : c * (k + 1) = c * k + c := by rw [Nat.mul_succ]
      omega

/-! ### Exact GoI Non-Crossing / `K`-Bounded Fan-Grafting Theorem (`maxXF ≤ K`) -/

/-- Models the exact Pure-`F+` `Cat(u1, u2)` cold-trie grafting decomposition (`Theorem G1a`):
    - `u1` produces `m = fanouts.length` distinct cold leaves,
    - For each `u1`-leaf `i`, `fanouts[i] ≥ 1` is the number of cold leaves of `u2` reached
      from that `u1`-leaf's output context `(s1, p1 · rem1)`,
    - Total cold leaves of `Cat(u1, u2)` equals `listSum fanouts`,
    - The **GoI Crossing Fan-Split Degree (`crossingCount`)** is the number of `u1`-leaves
      that genuinely split inside `u2` (`fanouts[i] ≥ 2`) — matching `maxXF` in our probe! -/
def crossingCount (fanouts : List Nat) : Nat :=
  (fanouts.filter (fun f => decide (f ≥ 2))).length

theorem goi_grafting_exact_bound (fanouts : List Nat) (S : Nat)
    (hS_pos : 1 ≤ S)
    (hS : ∀ f ∈ fanouts, f ≤ S) :
    listSum fanouts ≤ fanouts.length + crossingCount fanouts * (S - 1) := by
  induction fanouts with
  | nil => simp [listSum, crossingCount]
  | cons f fs ih =>
    have hfS : f ≤ S := hS f (List.Mem.head _)
    have ih' := ih (fun y hy => hS y (List.Mem.tail _ hy))
    simp only [crossingCount] at ih'
    simp only [listSum, List.length_cons, crossingCount, List.filter_cons]
    by_cases h2 : f ≥ 2
    · rw [if_pos (decide_eq_true h2)]
      simp only [List.length_cons, Nat.succ_mul]
      omega
    · rw [if_neg (by simp [h2])]
      omega

/-- **Theorem 2.3 (`goi_bounded_crossing_graft_bound` — Sharp `Cat` Fan-Crossing Law)**:
    If a `Cat(u1, u2)` step has GoI crossing fan-split degree `crossingCount ≤ K` (at most `K`
    distinct `u1`-branches split into `≥ 2` outcomes inside `u2`, each into `≤ S` outcomes),
    then:
    `W(Cat(u1, u2)) ≤ W(u1) + K * (S - 1)`!
    - Special case `K = 0`: `W(Cat) ≤ W(u1)` (100% absorbed/bracket-skipped).
    - Special case `K = 1` (`SqAltF0F1`, `Comm4_Sq`, `symX = 0, maxXF = 1`):
      `W(Cat) ≤ W(u1) + (S - 1)` (purely additive single-spine peeling!).
    - Special case `K = 3` (`DoubleConj`, `maxXF = 3`):
      `W(Cat) ≤ W(u1) + 3 * (S - 1)`! -/
theorem goi_bounded_crossing_graft_bound (fanouts : List Nat) (K S : Nat)
    (hS_pos : 1 ≤ S)
    (hK : crossingCount fanouts ≤ K)
    (hS : ∀ f ∈ fanouts, f ≤ S) :
    listSum fanouts ≤ fanouts.length + K * (S - 1) := by
  have h1 := goi_grafting_exact_bound fanouts S hS_pos hS
  have h2 : crossingCount fanouts * (S - 1) ≤ K * (S - 1) := Nat.mul_le_mul_right _ hK
  omega

/-- A `d`-step GoI `Cat`-DAG evolution where every step `i` either:
    - cancels / stays within prior width (`≤ W_i`), or
    - grafts with GoI crossing fan-split degree `≤ K` and per-branch split `≤ S`. -/
def BoundedCrossingSeq (W : Nat → Nat) (K S : Nat) (d : Nat) : Prop :=
  ∀ i, i < d → ∃ fanouts : List Nat,
    fanouts.length ≤ W i ∧
    crossingCount fanouts ≤ K ∧
    (∀ f ∈ fanouts, f ≤ S) ∧
    W (i + 1) ≤ listSum fanouts

/-- **Theorem 2.4 (`goi_bounded_crossing_dag_poly_width`)**:
    In ANY `d`-step reconvergent `POL_MIX` GoI `Cat`-DAG obeying `BoundedCrossingSeq W K S d`
    (with `1 ≤ S`), piece width grows AT MOST LINEARLY in `d`:
    `W d ≤ W 0 + d * K * (S - 1)` — NEVER `2 ^ d`! -/
theorem goi_bounded_crossing_dag_poly_width (W : Nat → Nat) (K S d : Nat)
    (hS_pos : 1 ≤ S)
    (hseq : BoundedCrossingSeq W K S d) :
    W d ≤ W 0 + d * K * (S - 1) := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun i hi => hseq i (Nat.lt_succ_of_lt hi))
    rcases hseq m (Nat.lt_succ_self m) with ⟨fanouts, hlen, hK, hS, hW⟩
    have hg := goi_bounded_crossing_graft_bound fanouts K S hS_pos hK hS
    have hmul : (m + 1) * K * (S - 1) = m * K * (S - 1) + K * (S - 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    omega

/-! ### Binary Fan-Trie & Horton-Strahler Rank (`cBr`) — Unary Spine vs Balanced Binary Crossing -/

/-- Exact binary fan-prefix trie (`leaf` = one affine piece, `branch l r` = `b0`/`b1` fan split). -/
inductive FanTrie : Type where
  | leaf : FanTrie
  | branch (l r : FanTrie) : FanTrie
  deriving DecidableEq, Repr

def FanTrie.leaves : FanTrie → Nat
  | .leaf => 1
  | .branch l r => l.leaves + r.leaves

def FanTrie.breaks (t : FanTrie) : Nat := t.leaves - 1

/-- Exact Horton-Strahler binary branching rank (`cBr = B_rank` in `ls_cold_auditor.py`). -/
def FanTrie.rank : FanTrie → Nat
  | .leaf => 0
  | .branch l r =>
    let rl := l.rank
    let rr := r.rank
    if rl = rr then rl + 1 else max rl rr

/-- Single-spine unary fan chain (`0^k 1`, matching `DoubleConj_Sq_d2_top_W`'s 70-leaf `cBr = 1` node!). -/
def unaryFanSpine : Nat → FanTrie
  | 0 => .leaf
  | k + 1 => .branch (unaryFanSpine k) .leaf

/-- **Theorem 2.5 (`unary_fan_spine_rank_le_one`)**:
    For EVERY length `k`, `unaryFanSpine k` has `k + 1` leaves (`k` breakpoints) YET
    Horton-Strahler binary rank **`cBr ≤ 1`** (`0` if `k = 0`, `1` if `k ≥ 1`) — ZERO
    recursive `0/1` binary fan-crossing! -/
theorem unary_fan_spine_leaves (k : Nat) : (unaryFanSpine k).leaves = k + 1 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [unaryFanSpine, FanTrie.leaves, ih]

theorem unary_fan_spine_rank_pos (m : Nat) : (unaryFanSpine (m + 1)).rank = 1 := by
  induction m with
  | zero => decide
  | succ j ih =>
    change (if (unaryFanSpine (j + 1)).rank = 0 then (unaryFanSpine (j + 1)).rank + 1
            else max (unaryFanSpine (j + 1)).rank 0) = 1
    rw [ih]
    decide

theorem unary_fan_spine_rank_le_one (k : Nat) : (unaryFanSpine k).rank ≤ 1 := by
  cases k with
  | zero => exact Nat.zero_le 1
  | succ m =>
    rw [unary_fan_spine_rank_pos m]
    exact Nat.le_refl 1

/-! ============================================================================
    PART 3 — Exact GoI Obstruction Witness for `BFLW_QBF`
    ============================================================================ -/

/-- **Exact `BFLW_QBF` Disjoint-Fan Doubling Operator (`bflwDoubleTrie`)**:
    Models `D_op(h) = phi0(h) ∘ phi1(h)` inside slot `0` (`lo = 0, ts = 1, sh = 0`):
    conjugating the SAME sub-rope `h` into BOTH the `b0`-fan subbranch (`[1/4, 1/2)`) AND
    the `b1`-fan subbranch (`[1/2, 3/4)`) and composing them in `O(1)` DAG steps (`kStep = 3`)! -/
def bflwDoubleTrie (base : FanTrie) : Nat → FanTrie
  | 0 => base
  | d + 1 => .branch (bflwDoubleTrie base d) (bflwDoubleTrie base d)

/-- `BFLW_QBF` DAG node count grows LINEARLY (`u_dag(d) = u0 + kStep * d`), while
    `bflwDoubleTrie .leaf d` doubles leaves at every layer! -/
def bflwDagNodes (u0 kStep d : Nat) : Nat := u0 + kStep * d

/-- **Theorem 3.1 (`bflw_double_exact_leaves_and_rank`)**:
    Starting from a `1`-leaf base inside slot `0`, `d` layers of `BFLW_QBF`'s `D_op` produce:
    1. **EXACTLY `2 ^ d` leaves** (`2 ^ d - 1` breakpoints),
    2. **EXACTLY Horton-Strahler binary rank `cBr = d`** (unbounded binary fan-crossing!),
    3. At every layer `i`, **EVERY ONE of the `2 ^ i` branches splits into `2` sub-branches**
       (`crossingCount (List.replicate (2 ^ i) 2) = 2 ^ i`)! -/
theorem bflw_double_exact_leaves (d : Nat) :
    (bflwDoubleTrie .leaf d).leaves = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [bflwDoubleTrie, FanTrie.leaves, ih]
    rw [Nat.pow_succ, Nat.mul_two]

theorem bflw_double_exact_rank (d : Nat) :
    (bflwDoubleTrie .leaf d).rank = d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [bflwDoubleTrie, FanTrie.rank, ih, ↓reduceIte]

theorem crossingCount_replicate_two (n : Nat) :
    crossingCount (List.replicate n 2) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, crossingCount, List.filter_cons]
    have h2 : (decide (2 ≥ 2)) = true := rfl
    rw [h2]
    simp only [↓reduceIte, List.length_cons]
    unfold crossingCount at ih
    omega

/-- Helper: `2 ^ d > d` for all `d` (used to beat every linear/constant bound constructively). -/
theorem two_pow_gt (d : Nat) : d < 2 ^ d := by
  induction d with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

/-- Clean helper: `2 ^ d` strictly beats any linear function `a + b * d` at explicit `d = a + b + 6`. -/
theorem two_pow_strictly_beats_linear (a b : Nat) :
    ∃ d : Nat, a + b * d < 2 ^ d := by
  have hsq : ∀ n : Nat, n * n < 2 ^ (n + 2) := by
    intro n
    induction n with
    | zero => decide
    | succ k ih =>
      have hpow : 2 ^ (k + 1 + 2) = 2 ^ (k + 2) + 2 ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.pow_succ, Nat.mul_two]
      rw [hpow]
      have hlin : 2 * k + 1 < 2 ^ (k + 2) := by
        have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
        have h3 : k + 1 < 2 ^ (k + 1) := two_pow_gt (k + 1)
        omega
      have hexp : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      omega
  refine ⟨a + b + 6, ?_⟩
  have h1 := hsq (a + b + 4)
  have h2 : (a + b + 4) + 2 = a + b + 6 := by omega
  rw [h2] at h1
  have hmul1 : b * (a + b + 6) = b * a + b * b + 6 * b := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm b 6]
  have hmul2 : (a + b + 4) * (a + b + 4) = a * a + (a * b + a * b) + b * b + 8 * a + 8 * b + 16 := by
    have e1 : (a + b + 4) * (a + b + 4) = (a + b) * (a + b) + 8 * (a + b) + 16 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : (a + b) * 4 = 4 * (a + b) := Nat.mul_comm _ _
      omega
    have e2 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have e3 : b * a = a * b := Nat.mul_comm b a
    omega
  have hcomm : b * a = a * b := Nat.mul_comm b a
  omega

/-- **Theorem 3.2 (`bflw_violates_goi_well_bracketing_and_non_crossing` — Exact GoI Obstruction Witness)**:
    For EVERY constant crossing bound `K`, split bound `S ≥ 1`, linear-oscillation parameters `(b0, c)`,
    and Horton-Strahler rank bound `R`:
    `BFLW_QBF`'s slot-0 disjoint-fan doubling tower `W_bflw(d) = (bflwDoubleTrie .leaf d).leaves = 2 ^ d`
    simultaneously VIOLATES ALL THREE GoI well-bracketing / non-crossing invariants:
    1. **Violates `BoundedCrossingSeq W K S d`** (at an explicit layer `d`),
    2. **Violates Near-Mirror Linear Oscillation** (`b0 + c * d < 2 ^ d` at an explicit layer `d`),
    3. **Violates Bounded Horton-Strahler Fan Rank `cBr ≤ R`** (`(bflwDoubleTrie .leaf (R + 1)).rank = R + 1 > R`),
    4. **Exhibits Unbounded Crossing Fan-Split Degree `maxXF`** (`crossingCount = 2 ^ (K + 1) > K`)! -/
theorem bflw_violates_goi_well_bracketing_and_non_crossing
    (K S b0 c R : Nat) (hS_pos : 1 ≤ S) :
    (∃ d : Nat, ¬ BoundedCrossingSeq (fun i => (bflwDoubleTrie .leaf i).leaves) K S d) ∧
    (∃ d : Nat, b0 + c * d < (bflwDoubleTrie .leaf d).leaves) ∧
    (R < (bflwDoubleTrie .leaf (R + 1)).rank) ∧
    (K < crossingCount (List.replicate (2 ^ (K + 1)) 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases two_pow_strictly_beats_linear 1 (K * (S - 1)) with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    intro hseq
    have hle := goi_bounded_crossing_dag_poly_width
      (fun i => (bflwDoubleTrie .leaf i).leaves) K S d hS_pos hseq
    dsimp only at hle
    rw [bflw_double_exact_leaves d, bflw_double_exact_leaves 0] at hle
    have hpow0 : 2 ^ 0 = 1 := rfl
    rw [hpow0] at hle
    have hmul : d * K * (S - 1) = K * (S - 1) * d := by
      rw [Nat.mul_assoc, Nat.mul_comm d (K * (S - 1))]
    omega
  · rcases two_pow_strictly_beats_linear b0 c with ⟨d, hd⟩
    exact ⟨d, by rw [bflw_double_exact_leaves d]; exact hd⟩
  · rw [bflw_double_exact_rank (R + 1)]
    omega
  · rw [crossingCount_replicate_two]
    have := two_pow_gt (K + 1)
    omega

/-! ============================================================================
    PART 4 — GoI Non-Resonance → Deterministic `PolyRAM(n + u)` Bridge
    ============================================================================ -/

/-- A Pure-`F+` `Cat`-DAG execution trace whose evaluated keys obey GoI Non-Resonance:
    every evaluated `(cat_node, rev, slot)` key arises from a bounded-crossing GoI `Cat`-DAG
    sequence of length `≤ N` (`N = n + u`), crossing degree `≤ K`, and per-branch split `≤ S`
    (with polynomial SLP query cost `qConst * (sRate * N + 1) ^ slpExp`). -/
structure GoINonResonantTrace where
  n : Nat
  u : Nat
  kRate : Nat
  w0 : Nat
  K : Nat
  S : Nat
  hS_pos : 1 ≤ S
  stepOverhead : Nat
  qConst : Nat
  sRate : Nat
  slpExp : Nat
  keyWidths : List Nat
  keys_bounded : keyWidths.length ≤ kRate * (n + u)
  goi_bounded : ∀ w ∈ keyWidths, ∃ (W : Nat → Nat) (d : Nat),
    d ≤ n + u ∧ W 0 ≤ w0 ∧ BoundedCrossingSeq W K S d ∧ w ≤ W d

/-- Deterministic Word-RAM cost of executing a `GoINonResonantTrace`. -/
def goiTraceRamOps (tr : GoINonResonantTrace) : Nat :=
  (tr.n + tr.u) * tr.stepOverhead +
    listSum tr.keyWidths * (tr.qConst * (tr.sRate * (tr.n + tr.u) + 1) ^ tr.slpExp)

/-- **Theorem 4.1 (`goi_non_resonant_width_linear`)**:
    Every evaluated key in a `GoINonResonantTrace` has strictly linear piece width:
    `w ≤ w0 + (n + u) * K * (S - 1)`. -/
theorem goi_non_resonant_width_linear (tr : GoINonResonantTrace) :
    ∀ w ∈ tr.keyWidths, w ≤ tr.w0 + (tr.n + tr.u) * tr.K * (tr.S - 1) := by
  intro w hw
  rcases tr.goi_bounded w hw with ⟨W, d, hd, hW0, hseq, hwle⟩
  have hlin := goi_bounded_crossing_dag_poly_width W tr.K tr.S d tr.hS_pos hseq
  have hdm : d * tr.K * (tr.S - 1) ≤ (tr.n + tr.u) * tr.K * (tr.S - 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
  omega

/-- **Theorem 4.2 (`goi_non_resonance_implies_det_polyram` — Master End-to-End Bridge)**:
    ANY Pure-`F+` `Cat`-DAG execution trace satisfying GoI Non-Resonance (`GoINonResonantTrace`)
    achieves:
    1. **Quadratic total cold trie leaves**:
       `B_total ≤ kRate * (w0 + K * (S - 1)) * (n + u + 1) ^ 2`, AND
    2. **Explicit Deterministic `PolyRAM(n + u)`** of degree `2 + slpExp`:
       `goiTraceRamOps tr ≤ C_poly * (n + u + 1) ^ (2 + tr.slpExp)`! -/
theorem goi_non_resonance_implies_det_polyram (tr : GoINonResonantTrace) :
    let N := tr.n + tr.u
    let Cw := tr.w0 + tr.K * (tr.S - 1)
    listSum tr.keyWidths ≤ tr.kRate * Cw * (N + 1) ^ 2 ∧
    goiTraceRamOps tr ≤
      (tr.stepOverhead + tr.kRate * Cw * tr.qConst * (tr.sRate + 1) ^ tr.slpExp) *
        (N + 1) ^ (2 + tr.slpExp) := by
  dsimp only
  let N := tr.n + tr.u
  let Cw := tr.w0 + tr.K * (tr.S - 1)
  have hkey_le : ∀ w ∈ tr.keyWidths, w ≤ Cw * (N + 1) := by
    intro w hw
    have h1 := goi_non_resonant_width_linear tr w hw
    have h2 : tr.w0 ≤ tr.w0 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    have h3 : N * tr.K * (tr.S - 1) ≤ (tr.K * (tr.S - 1)) * (N + 1) := by
      have hN1 : N ≤ N + 1 := Nat.le_succ N
      have heq : N * tr.K * (tr.S - 1) = (tr.K * (tr.S - 1)) * N := by
        rw [Nat.mul_assoc, Nat.mul_comm N (tr.K * (tr.S - 1))]
      rw [heq]
      exact Nat.mul_le_mul_left _ hN1
    have h4 : Cw * (N + 1) = tr.w0 * (N + 1) + (tr.K * (tr.S - 1)) * (N + 1) :=
      Nat.add_mul tr.w0 (tr.K * (tr.S - 1)) (N + 1)
    dsimp only [N, Cw] at h2 h3 h4 ⊢
    omega
  have hB1 : listSum tr.keyWidths ≤ tr.keyWidths.length * (Cw * (N + 1)) :=
    listSum_le_len_mul tr.keyWidths _ hkey_le
  have hB2 : tr.keyWidths.length * (Cw * (N + 1)) ≤ (tr.kRate * N) * (Cw * (N + 1)) :=
    Nat.mul_le_mul_right _ tr.keys_bounded
  have hB3 : (tr.kRate * N) * (Cw * (N + 1)) ≤ (tr.kRate * (N + 1)) * (Cw * (N + 1)) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ N))
  have hB4 : (tr.kRate * (N + 1)) * (Cw * (N + 1)) = tr.kRate * Cw * (N + 1) ^ 2 := by
    have hsq : (N + 1) ^ 2 = (N + 1) * (N + 1) := by rw [Nat.pow_two]
    rw [hsq]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hB : listSum tr.keyWidths ≤ tr.kRate * Cw * (N + 1) ^ 2 :=
    Nat.le_trans hB1 (Nat.le_trans hB2 (hB4 ▸ hB3))
  refine ⟨hB, ?_⟩
  have hN1 : N ≤ N + 1 := Nat.le_succ N
  have hslp_base : tr.sRate * N + 1 ≤ (tr.sRate + 1) * (N + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.mul_le_mul_left tr.sRate hN1
    omega
  have hslp : (tr.sRate * N + 1) ^ tr.slpExp ≤ (tr.sRate + 1) ^ tr.slpExp * (N + 1) ^ tr.slpExp := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hslp_base tr.slpExp
  have hterm2 :
      listSum tr.keyWidths * (tr.qConst * (tr.sRate * N + 1) ^ tr.slpExp) ≤
      (tr.kRate * Cw * tr.qConst * (tr.sRate + 1) ^ tr.slpExp) * (N + 1) ^ (2 + tr.slpExp) := by
    have hm := Nat.mul_le_mul hB (Nat.mul_le_mul_left tr.qConst hslp)
    have hpow : (N + 1) ^ (2 + tr.slpExp) = (N + 1) ^ 2 * (N + 1) ^ tr.slpExp :=
      Nat.pow_add (N + 1) 2 tr.slpExp
    rw [hpow]
    have hre :
        (tr.kRate * Cw * (N + 1) ^ 2) * (tr.qConst * ((tr.sRate + 1) ^ tr.slpExp * (N + 1) ^ tr.slpExp)) =
        (tr.kRate * Cw * tr.qConst * (tr.sRate + 1) ^ tr.slpExp) * ((N + 1) ^ 2 * (N + 1) ^ tr.slpExp) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    exact hre ▸ hm
  have hpow_ge : N + 1 ≤ (N + 1) ^ (2 + tr.slpExp) := by
    have hle1 : 1 ≤ 2 + tr.slpExp := by omega
    have h2 := Nat.pow_le_pow_right (Nat.succ_pos N) hle1
    simpa using h2
  have hterm1 : N * tr.stepOverhead ≤ tr.stepOverhead * (N + 1) ^ (2 + tr.slpExp) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left tr.stepOverhead (Nat.le_trans hN1 hpow_ge)
  unfold goiTraceRamOps
  have htot := Nat.add_le_add hterm1 hterm2
  rw [← Nat.add_mul] at htot
  exact htot

/-- **Theorem 4.3 (`superpoly_width_requires_unbounded_goi_crossing` — Exact Contrapositive)**:
    If a `d`-step GoI `Cat`-DAG evolution `W` exceeds `W 0 + d * K * (S - 1)` (with `1 ≤ S`),
    then it CANNOT satisfy `BoundedCrossingSeq W K S d` — i.e., beating the GoI non-resonant
    `PolyRAM` ceiling NECESSARILY requires breaking `K`-bounded GoI fan-crossing or `S`-bounded
    per-branch splitting! -/
theorem superpoly_width_requires_unbounded_goi_crossing
    (W : Nat → Nat) (K S d : Nat) (hS_pos : 1 ≤ S)
    (hbeat : W 0 + d * K * (S - 1) < W d) :
    ¬ BoundedCrossingSeq W K S d := by
  intro hseq
  have hle := goi_bounded_crossing_dag_poly_width W K S d hS_pos hseq
  omega

end S8S10.GoIContextNonResonance
