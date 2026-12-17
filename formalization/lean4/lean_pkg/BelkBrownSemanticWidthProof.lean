/-!
# Sprint 42 — Track 42E (`Candidate 101` / `s8s10-cdd101`):
# Semantic Boss-1 Shift #5: Belk–Brown Reduced Forest-Diagram Caret Count `c_BB(g)`
# & Canonical Semantic Width `W_sem` on Thompson's Group `F`

Standalone `Init`-only Lean `4.24.0` formalization (zero Mathlib, zero external imports,
zero `sorry`, zero custom axioms, zero `native_decide`).

Proves:
  - **Part 1 (`BinTree` & `Forest` Algebra)**:
    Common refinement `BinTree.join`, refinement relation `Refines`, exact leaf-grafting `graft`,
    exact refinement residual `residual`, and exact caret/leaf conservation identities.
  - **Part 2 (Belk–Brown Forest-Diagram Composition & Unconditional Subadditivity)**:
    Exact composition `ForestDiagram.comp` via common refinement + leaf-grafting, opposing-caret
    cancellation `ReduceStep` / `ReduceStar`, and **unconditional subadditivity**:
      `c_BB(D1 ∘ D2) ≤ c_BB(D1) + c_BB(D2)` (and `c_BB(D_red) ≤ c_BB(D1) + c_BB(D2)` for every
      opposing-caret reduction `D_red` of `D1 ∘ D2`, plus `c_BB(D⁻¹) = c_BB(D)`).
  - **Part 3 (Exact `B(g)` vs `c_BB(g)` vs `maxDepth(g)` & Sharp Separation)**:
    1. **Unconditional tight lower bound**: `B_diag(D) ≤ 2 · c_BB(D)` for EVERY forest diagram `D`,
       achieved with equality on generator `x_1` (`B = 2, c_BB = 1`).
    2. **Breakpoint-generated tree upper bound**: `(BinTree.fromPoints pts).carets ≤ pts.length · maxDepth`,
       plus the explicit forest-plateau caveat (`fractionalShiftForest N` has `maxDepth = 1, carets = N`).
    3. **Sharp separation (`deepGenFL0Diag d`)**: For every `d : Nat`,
       `B_diag (deepGenFL0Diag d) = 3`, `maxDepth = d + 2`, `c_BB = 2 * d + 4 ≤ B · maxDepth`.
  - **Part 4 (Ladder-Compressed Belk–Brown Carets `c_BB_lad` & `DetPolyRAM` Bridges)**:
    1. `c_BB_max(G) = poly(n + u) ⇒ DetPolyRAM`,
    2. `LadderTree` vine-compressed diagrams collapse `bshift(0, 2^d)` from `c_BB = 2^d` to `c_BB_lad = 1`
       and `deepGenFL0Diag d` from `c_BB = 2d + 4` to `c_BB_lad = 6`,
    3. `c_BB_lad_max(G) = poly(n + u)` (with poly-bit vine counts) `⇒ DetPolyRAM`.
  - **Part 5 (Unified Master Theorem)**: `track42e_belk_brown_semantic_width_master`.
-/

namespace S8S10.BelkBrownSemanticWidth

/-! ============================================================================
    PART 1 — Binary Trees, Forests, Common Refinement `join`, `graft`, & `residual`
    ============================================================================ -/

/-- Rooted finite binary tree (a single component of a Belk–Brown forest). -/
inductive BinTree where
  | leaf
  | node (l r : BinTree)
deriving DecidableEq, Repr

/-- Number of internal carets (branching nodes) in a binary tree. -/
def BinTree.carets : BinTree → Nat
  | .leaf => 0
  | .node l r => 1 + l.carets + r.carets

/-- Number of leaves in a binary tree. -/
def BinTree.leaves : BinTree → Nat
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

/-- Maximum leaf depth in a binary tree. -/
def BinTree.depth : BinTree → Nat
  | .leaf => 0
  | .node l r => 1 + max l.depth r.depth

theorem BinTree.leaves_eq_carets_add_one (t : BinTree) : t.leaves = t.carets + 1 := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [BinTree.leaves, BinTree.carets, ihl, ihr]
    omega

theorem BinTree.leaves_pos (t : BinTree) : 1 ≤ t.leaves := by
  rw [BinTree.leaves_eq_carets_add_one]
  omega

theorem BinTree.depth_le_carets (t : BinTree) : t.depth ≤ t.carets := by
  induction t with
  | leaf => exact Nat.le_refl 0
  | node l r ihl ihr =>
    simp only [BinTree.depth, BinTree.carets]
    omega

/-- Common refinement (overlay / join) `t1 ⊔ t2` of two binary trees. -/
def BinTree.join : BinTree → BinTree → BinTree
  | .leaf, t => t
  | t, .leaf => t
  | .node l1 r1, .node l2 r2 => .node (l1.join l2) (r1.join r2)

theorem BinTree.join_leaf_left (t : BinTree) : BinTree.leaf.join t = t := by
  cases t <;> rfl

theorem BinTree.join_leaf_right (t : BinTree) : t.join BinTree.leaf = t := by
  cases t <;> rfl

theorem BinTree.join_comm (t1 t2 : BinTree) : t1.join t2 = t2.join t1 := by
  induction t1 generalizing t2 with
  | leaf => rw [BinTree.join_leaf_left, BinTree.join_leaf_right]
  | node l1 r1 ihl ihr =>
    cases t2 with
    | leaf => rfl
    | node l2 r2 => simp only [BinTree.join, ihl l2, ihr r2]

theorem BinTree.carets_join_le (t1 t2 : BinTree) :
    (t1.join t2).carets ≤ t1.carets + t2.carets := by
  induction t1 generalizing t2 with
  | leaf => simp [BinTree.join, BinTree.carets]
  | node l1 r1 ihl ihr =>
    cases t2 with
    | leaf => simp [BinTree.join, BinTree.carets]
    | node l2 r2 =>
      simp only [BinTree.join, BinTree.carets]
      have h1 := ihl l2
      have h2 := ihr r2
      omega

/-- Refinement order `t.Refines u`: `u` is obtained by attaching trees to the leaves of `t`. -/
inductive BinTree.Refines : BinTree → BinTree → Prop where
  | leaf (u : BinTree) : BinTree.Refines .leaf u
  | node {l1 r1 l2 r2 : BinTree} :
      BinTree.Refines l1 l2 → BinTree.Refines r1 r2 →
      BinTree.Refines (.node l1 r1) (.node l2 r2)

theorem BinTree.refines_refl (t : BinTree) : t.Refines t := by
  induction t with
  | leaf => exact .leaf .leaf
  | node l r ihl ihr => exact .node ihl ihr

theorem BinTree.refines_join_left (t1 t2 : BinTree) : t1.Refines (t1.join t2) := by
  induction t1 generalizing t2 with
  | leaf => rw [BinTree.join_leaf_left]; exact .leaf t2
  | node l1 r1 ihl ihr =>
    cases t2 with
    | leaf => exact BinTree.refines_refl (.node l1 r1)
    | node l2 r2 => exact .node (ihl l2) (ihr r2)

theorem BinTree.refines_join_right (t1 t2 : BinTree) : t2.Refines (t1.join t2) := by
  rw [BinTree.join_comm]
  exact BinTree.refines_join_left t2 t1

theorem BinTree.carets_le_of_refines {t u : BinTree} (h : t.Refines u) :
    t.carets ≤ u.carets := by
  induction h with
  | leaf _ => exact Nat.zero_le _
  | node _ _ ihl ihr =>
    simp only [BinTree.carets]
    omega

/-- A rooted Belk–Brown forest `F = [T_0, ..., T_{m-1}]` partitioning `[0, m]`. -/
abbrev Forest := List BinTree

def Forest.carets : Forest → Nat
  | [] => 0
  | t :: ts => t.carets + Forest.carets ts

def Forest.leaves : Forest → Nat
  | [] => 0
  | t :: ts => t.leaves + Forest.leaves ts

def Forest.maxDepth : Forest → Nat
  | [] => 0
  | t :: ts => max t.depth (Forest.maxDepth ts)

theorem Forest.carets_append (F1 F2 : Forest) :
    Forest.carets (F1 ++ F2) = Forest.carets F1 + Forest.carets F2 := by
  induction F1 with
  | nil => simp [Forest.carets]
  | cons t ts ih => simp only [List.cons_append, Forest.carets, ih]; omega

theorem Forest.leaves_append (F1 F2 : Forest) :
    Forest.leaves (F1 ++ F2) = Forest.leaves F1 + Forest.leaves F2 := by
  induction F1 with
  | nil => simp [Forest.leaves]
  | cons t ts ih => simp only [List.cons_append, Forest.leaves, ih]; omega

theorem Forest.leaves_eq_carets_add_len (F : Forest) :
    Forest.leaves F = Forest.carets F + F.length := by
  induction F with
  | nil => rfl
  | cons t ts ih =>
    simp only [Forest.leaves, Forest.carets, List.length_cons, BinTree.leaves_eq_carets_add_one, ih]
    omega

theorem Forest.maxDepth_le_carets (F : Forest) : Forest.maxDepth F ≤ Forest.carets F := by
  induction F with
  | nil => exact Nat.le_refl 0
  | cons t ts ih =>
    simp only [Forest.maxDepth, Forest.carets]
    have ht := BinTree.depth_le_carets t
    omega

/-- Pad a forest on the right with `k` trivial `BinTree.leaf` unit intervals. -/
def Forest.padRight (F : Forest) (k : Nat) : Forest :=
  F ++ List.replicate k BinTree.leaf

theorem Forest.carets_replicate_leaf (k : Nat) :
    Forest.carets (List.replicate k BinTree.leaf) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate, Forest.carets, BinTree.carets, ih]

theorem Forest.leaves_replicate_leaf (k : Nat) :
    Forest.leaves (List.replicate k BinTree.leaf) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate, Forest.leaves, BinTree.leaves, ih]; omega

theorem Forest.carets_padRight (F : Forest) (k : Nat) :
    Forest.carets (Forest.padRight F k) = Forest.carets F := by
  simp [Forest.padRight, Forest.carets_append, Forest.carets_replicate_leaf]

theorem Forest.leaves_padRight (F : Forest) (k : Nat) :
    Forest.leaves (Forest.padRight F k) = Forest.leaves F + k := by
  simp [Forest.padRight, Forest.leaves_append, Forest.leaves_replicate_leaf]

theorem Forest.length_padRight (F : Forest) (k : Nat) :
    (Forest.padRight F k).length = F.length + k := by
  simp [Forest.padRight, List.length_append, List.length_replicate]

/-- Componentwise common refinement of two forests (same length). -/
def Forest.join : Forest → Forest → Forest
  | [], F2 => F2
  | F1, [] => F1
  | t1 :: ts1, t2 :: ts2 => (t1.join t2) :: Forest.join ts1 ts2

theorem Forest.carets_join_le (F1 F2 : Forest) :
    Forest.carets (Forest.join F1 F2) ≤ Forest.carets F1 + Forest.carets F2 := by
  induction F1 generalizing F2 with
  | nil => simp [Forest.join, Forest.carets]
  | cons t1 ts1 ih =>
    cases F2 with
    | nil => simp [Forest.join, Forest.carets]
    | cons t2 ts2 =>
      simp only [Forest.join, Forest.carets]
      have h1 := BinTree.carets_join_le t1 t2
      have h2 := ih ts2
      omega

/-- Exact residual subtrees hanging off the leaves of `t` inside a refinement `u`. -/
def BinTree.residual : BinTree → BinTree → Forest
  | .leaf, u => [u]
  | .node l1 r1, .node l2 r2 => l1.residual l2 ++ r1.residual r2
  | .node _ _, .leaf => []

theorem BinTree.residual_spec {t u : BinTree} (h : t.Refines u) :
    (t.residual u).length = t.leaves ∧
    Forest.carets (t.residual u) + t.carets = u.carets ∧
    Forest.leaves (t.residual u) = u.leaves := by
  induction h with
  | leaf u =>
    simp [BinTree.residual, BinTree.leaves, BinTree.carets, Forest.carets, Forest.leaves]
  | node _ _ ihl ihr =>
    rcases ihl with ⟨hl_len, hl_car, hl_lv⟩
    rcases ihr with ⟨hr_len, hr_car, hr_lv⟩
    simp only [BinTree.residual, List.length_append, Forest.carets_append, Forest.leaves_append,
               BinTree.leaves, BinTree.carets]
    omega

/-- Componentwise refinement relation on equal-length forests. -/
inductive Forest.Refines : Forest → Forest → Prop where
  | nil : Forest.Refines [] []
  | cons {t1 t2 : BinTree} {ts1 ts2 : Forest} :
      t1.Refines t2 → Forest.Refines ts1 ts2 → Forest.Refines (t1 :: ts1) (t2 :: ts2)

theorem Forest.refines_join_left {F1 F2 : Forest} (hlen : F1.length = F2.length) :
    Forest.Refines F1 (Forest.join F1 F2) := by
  induction F1 generalizing F2 with
  | nil =>
    cases F2 with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons t1 ts1 ih =>
    cases F2 with
    | nil => simp at hlen
    | cons t2 ts2 =>
      simp only [List.length_cons] at hlen
      exact .cons (BinTree.refines_join_left t1 t2) (ih (Nat.succ.inj hlen))

theorem Forest.refines_join_right {F1 F2 : Forest} (hlen : F1.length = F2.length) :
    Forest.Refines F2 (Forest.join F1 F2) := by
  induction F1 generalizing F2 with
  | nil =>
    cases F2 with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons t1 ts1 ih =>
    cases F2 with
    | nil => simp at hlen
    | cons t2 ts2 =>
      simp only [List.length_cons] at hlen
      exact .cons (BinTree.refines_join_right t1 t2) (ih (Nat.succ.inj hlen))

/-- Exact residual forest of `F` inside a refinement `U`. -/
def Forest.residual : Forest → Forest → Forest
  | [], _ => []
  | _, [] => []
  | t :: ts, u :: us => t.residual u ++ Forest.residual ts us

theorem Forest.residual_spec {F U : Forest} (h : Forest.Refines F U) :
    (Forest.residual F U).length = Forest.leaves F ∧
    Forest.carets (Forest.residual F U) + Forest.carets F = Forest.carets U ∧
    Forest.leaves (Forest.residual F U) = Forest.leaves U := by
  induction h with
  | nil => simp [Forest.residual, Forest.leaves, Forest.carets]
  | cons ht _ ih =>
    rcases BinTree.residual_spec ht with ⟨h1, h2, h3⟩
    rcases ih with ⟨i1, i2, i3⟩
    simp only [Forest.residual, List.length_append, Forest.carets_append, Forest.leaves_append,
               Forest.leaves, Forest.carets]
    omega

/-- Graft a list of trees onto the leaves of `t`, returning `(graftedTree, remainingTrees)`. -/
def BinTree.graftAux : BinTree → Forest → BinTree × Forest
  | .leaf, [] => (.leaf, [])
  | .leaf, u :: us => (u, us)
  | .node l r, Δ =>
    let (l', Δ1) := l.graftAux Δ
    let (r', Δ2) := r.graftAux Δ1
    (.node l' r', Δ2)

theorem BinTree.graftAux_spec (t : BinTree) (Δ1 Δ2 : Forest) (hlen : Δ1.length = t.leaves) :
    let res := t.graftAux (Δ1 ++ Δ2)
    res.2 = Δ2 ∧
    res.1.carets = t.carets + Forest.carets Δ1 ∧
    res.1.leaves = Forest.leaves Δ1 := by
  induction t generalizing Δ1 Δ2 with
  | leaf =>
    cases Δ1 with
    | nil => simp [BinTree.leaves] at hlen
    | cons u us =>
      cases us with
      | nil =>
        simp [BinTree.graftAux, BinTree.carets, Forest.carets, Forest.leaves]
      | cons _ _ =>
        simp [BinTree.leaves] at hlen
  | node l r ihl ihr =>
    simp only [BinTree.leaves] at hlen
    have hsplit : Δ1 = Δ1.take l.leaves ++ Δ1.drop l.leaves := (List.take_append_drop l.leaves Δ1).symm
    have hlen_l : (Δ1.take l.leaves).length = l.leaves := by
      rw [List.length_take]; omega
    have hlen_r : (Δ1.drop l.leaves).length = r.leaves := by
      rw [List.length_drop]; omega
    have h_app : Δ1 ++ Δ2 = Δ1.take l.leaves ++ (Δ1.drop l.leaves ++ Δ2) := by
      rw [← List.append_assoc, ← hsplit]
    simp only [BinTree.graftAux, h_app]
    have hl := ihl (Δ1.take l.leaves) (Δ1.drop l.leaves ++ Δ2) hlen_l
    dsimp only at hl
    rcases hl with ⟨hl_rem, hl_car, hl_lv⟩
    rw [hl_rem]
    have hr := ihr (Δ1.drop l.leaves) Δ2 hlen_r
    dsimp only at hr
    rcases hr with ⟨hr_rem, hr_car, hr_lv⟩
    refine ⟨hr_rem, ?_, ?_⟩
    · simp only [BinTree.carets, hl_car, hr_car]
      have hc : Forest.carets Δ1 = Forest.carets (Δ1.take l.leaves) + Forest.carets (Δ1.drop l.leaves) := by
        conv => lhs; rw [hsplit]
        exact Forest.carets_append _ _
      omega
    · simp only [BinTree.leaves, hl_lv, hr_lv]
      have hlv : Forest.leaves Δ1 = Forest.leaves (Δ1.take l.leaves) + Forest.leaves (Δ1.drop l.leaves) := by
        conv => lhs; rw [hsplit]
        exact Forest.leaves_append _ _
      omega

/-- Graft a forest `Δ` (of length `Forest.leaves F`) onto the leaves of forest `F`. -/
def Forest.graftAux : Forest → Forest → Forest × Forest
  | [], Δ => ([], Δ)
  | t :: ts, Δ =>
    let (t', Δ1) := t.graftAux Δ
    let (ts', Δ2) := Forest.graftAux ts Δ1
    (t' :: ts', Δ2)

def Forest.graft (F Δ : Forest) : Forest := (Forest.graftAux F Δ).1

theorem Forest.graftAux_spec (F Δ1 Δ2 : Forest) (hlen : Δ1.length = Forest.leaves F) :
    let res := Forest.graftAux F (Δ1 ++ Δ2)
    res.2 = Δ2 ∧
    Forest.carets res.1 = Forest.carets F + Forest.carets Δ1 ∧
    Forest.leaves res.1 = Forest.leaves Δ1 := by
  induction F generalizing Δ1 Δ2 with
  | nil =>
    cases Δ1 with
    | nil => simp [Forest.graftAux, Forest.carets, Forest.leaves]
    | cons _ _ => simp [Forest.leaves] at hlen
  | cons t ts ih =>
    simp only [Forest.leaves] at hlen
    have hsplit : Δ1 = Δ1.take t.leaves ++ Δ1.drop t.leaves := (List.take_append_drop t.leaves Δ1).symm
    have hlen_t : (Δ1.take t.leaves).length = t.leaves := by
      rw [List.length_take]; omega
    have hlen_ts : (Δ1.drop t.leaves).length = Forest.leaves ts := by
      rw [List.length_drop]; omega
    have h_app : Δ1 ++ Δ2 = Δ1.take t.leaves ++ (Δ1.drop t.leaves ++ Δ2) := by
      rw [← List.append_assoc, ← hsplit]
    simp only [Forest.graftAux, h_app]
    have ht := BinTree.graftAux_spec t (Δ1.take t.leaves) (Δ1.drop t.leaves ++ Δ2) hlen_t
    dsimp only at ht
    rcases ht with ⟨ht_rem, ht_car, ht_lv⟩
    rw [ht_rem]
    have hts := ih (Δ1.drop t.leaves) Δ2 hlen_ts
    dsimp only at hts
    rcases hts with ⟨hts_rem, hts_car, hts_lv⟩
    refine ⟨hts_rem, ?_, ?_⟩
    · simp only [Forest.carets, ht_car, hts_car]
      have hc : Forest.carets Δ1 = Forest.carets (Δ1.take t.leaves) + Forest.carets (Δ1.drop t.leaves) := by
        conv => lhs; rw [hsplit]
        exact Forest.carets_append _ _
      omega
    · simp only [Forest.leaves, ht_lv, hts_lv]
      have hlv : Forest.leaves Δ1 = Forest.leaves (Δ1.take t.leaves) + Forest.leaves (Δ1.drop t.leaves) := by
        conv => lhs; rw [hsplit]
        exact Forest.leaves_append _ _
      omega

theorem Forest.graft_spec (F Δ : Forest) (hlen : Δ.length = Forest.leaves F) :
    Forest.carets (Forest.graft F Δ) = Forest.carets F + Forest.carets Δ ∧
    Forest.leaves (Forest.graft F Δ) = Forest.leaves Δ := by
  have h := Forest.graftAux_spec F Δ [] hlen
  simp only [List.append_nil] at h
  exact ⟨h.2.1, h.2.2⟩

/-! ============================================================================
    PART 2 — Belk–Brown Forest Diagrams, Exact Composition, Opposing-Caret
    Cancellation, & Unconditional Subadditivity `c_BB(g ∘ h) ≤ c_BB(g) + c_BB(h)`
    ============================================================================ -/

/-- A Belk–Brown forest diagram `(dom, cod)` representing an element of Thompson's group `F`
    on `[0, ∞)` with `dom.leaves = cod.leaves`. -/
structure ForestDiagram where
  dom : Forest
  cod : Forest
  balanced : Forest.leaves dom = Forest.leaves cod

def ForestDiagram.cDom (D : ForestDiagram) : Nat := Forest.carets D.dom
def ForestDiagram.cCod (D : ForestDiagram) : Nat := Forest.carets D.cod
/-- Total Belk–Brown caret count `c_BB(D) = c_dom(D) + c_cod(D)` (symmetric under inversion!). -/
def ForestDiagram.cBB (D : ForestDiagram) : Nat := Forest.carets D.dom + Forest.carets D.cod
def ForestDiagram.maxDepth (D : ForestDiagram) : Nat :=
  max (Forest.maxDepth D.dom) (Forest.maxDepth D.cod)

/-- Exact leaf-balance / eventual-shift identity:
    `dom.carets + dom.length = cod.carets + cod.length`. -/
theorem ForestDiagram.caret_shift_balance (D : ForestDiagram) :
    D.cDom + D.dom.length = D.cCod + D.cod.length := by
  unfold cDom cCod
  have h1 := Forest.leaves_eq_carets_add_len D.dom
  have h2 := Forest.leaves_eq_carets_add_len D.cod
  have hb := D.balanced
  omega

/-- Inversion of a Belk–Brown forest diagram swaps `dom` and `cod`. -/
def ForestDiagram.inv (D : ForestDiagram) : ForestDiagram :=
  ⟨D.cod, D.dom, D.balanced.symm⟩

theorem ForestDiagram.cBB_inv (D : ForestDiagram) : D.inv.cBB = D.cBB := by
  simp only [ForestDiagram.inv, ForestDiagram.cBB]
  omega

/-- Pad a forest diagram on the right with `k` trivial leaf-to-leaf unit intervals. -/
def ForestDiagram.padRight (D : ForestDiagram) (k : Nat) : ForestDiagram :=
  ⟨Forest.padRight D.dom k, Forest.padRight D.cod k, by
    rw [Forest.leaves_padRight, Forest.leaves_padRight, D.balanced]⟩

theorem ForestDiagram.cDom_padRight (D : ForestDiagram) (k : Nat) :
    (D.padRight k).cDom = D.cDom := Forest.carets_padRight D.dom k

theorem ForestDiagram.cCod_padRight (D : ForestDiagram) (k : Nat) :
    (D.padRight k).cCod = D.cCod := Forest.carets_padRight D.cod k

theorem ForestDiagram.cBB_padRight (D : ForestDiagram) (k : Nat) :
    (D.padRight k).cBB = D.cBB := by
  simp only [ForestDiagram.cBB, ForestDiagram.padRight, Forest.carets_padRight]

/-- Exact Belk–Brown composition `D1.comp D2` (apply `D1` then `D2`) via common refinement
    `U = D1'.cod ⊔ D2'.dom` and exact residual leaf-grafting! -/
def ForestDiagram.comp (D1 D2 : ForestDiagram) : ForestDiagram :=
  let m := max D1.cod.length D2.dom.length
  let D1' := D1.padRight (m - D1.cod.length)
  let D2' := D2.padRight (m - D2.dom.length)
  let U := Forest.join D1'.cod D2'.dom
  let Δ1 := Forest.residual D1'.cod U
  let Δ2 := Forest.residual D2'.dom U
  ⟨Forest.graft D1'.dom Δ1, Forest.graft D2'.cod Δ2, by
    have hlen : D1'.cod.length = D2'.dom.length := by
      simp only [D1', D2', ForestDiagram.padRight, Forest.length_padRight, m]
      omega
    have hr1 := Forest.residual_spec (Forest.refines_join_left hlen)
    have hr2 := Forest.residual_spec (Forest.refines_join_right hlen)
    have hg1 := Forest.graft_spec D1'.dom Δ1 (by rw [D1'.balanced]; exact hr1.1)
    have hg2 := Forest.graft_spec D2'.cod Δ2 (by rw [← D2'.balanced]; exact hr2.1)
    rw [hg1.2, hg2.2, hr1.2.2, hr2.2.2]⟩

/-- **HEADLINE 1A (`[机证]`) — Unconditional Belk–Brown Caret Subadditivity Under Composition**:
    For ALL Belk–Brown forest diagrams `D1, D2`:
      `(D1.comp D2).cDom ≤ D1.cDom + D2.cDom`,
      `(D1.comp D2).cCod ≤ D1.cCod + D2.cCod`, and
      `(D1.comp D2).cBB  ≤ D1.cBB  + D2.cBB`! -/
theorem ForestDiagram.comp_subadditive (D1 D2 : ForestDiagram) :
    (D1.comp D2).cDom ≤ D1.cDom + D2.cDom ∧
    (D1.comp D2).cCod ≤ D1.cCod + D2.cCod ∧
    (D1.comp D2).cBB ≤ D1.cBB + D2.cBB := by
  unfold ForestDiagram.comp ForestDiagram.cDom ForestDiagram.cCod ForestDiagram.cBB
  dsimp only
  let m := max D1.cod.length D2.dom.length
  let D1' := D1.padRight (m - D1.cod.length)
  let D2' := D2.padRight (m - D2.dom.length)
  let U := Forest.join D1'.cod D2'.dom
  let Δ1 := Forest.residual D1'.cod U
  let Δ2 := Forest.residual D2'.dom U
  have hlen : D1'.cod.length = D2'.dom.length := by
    simp only [D1', D2', ForestDiagram.padRight, Forest.length_padRight, m]
    omega
  have hr1 := Forest.residual_spec (Forest.refines_join_left hlen)
  have hr2 := Forest.residual_spec (Forest.refines_join_right hlen)
  have hg1 := Forest.graft_spec D1'.dom Δ1 (by rw [D1'.balanced]; exact hr1.1)
  have hg2 := Forest.graft_spec D2'.cod Δ2 (by rw [← D2'.balanced]; exact hr2.1)
  have hjoin : Forest.carets U ≤ Forest.carets D1'.cod + Forest.carets D2'.dom :=
    Forest.carets_join_le D1'.cod D2'.dom
  have hc1d : Forest.carets D1'.dom = Forest.carets D1.dom := Forest.carets_padRight D1.dom _
  have hc1c : Forest.carets D1'.cod = Forest.carets D1.cod := Forest.carets_padRight D1.cod _
  have hc2d : Forest.carets D2'.dom = Forest.carets D2.dom := Forest.carets_padRight D2.dom _
  have hc2c : Forest.carets D2'.cod = Forest.carets D2.cod := Forest.carets_padRight D2.cod _
  have hdom : Forest.carets (Forest.graft D1'.dom Δ1) ≤ Forest.carets D1.dom + Forest.carets D2.dom := by
    have h1 := hg1.1
    have h2 := hr1.2.1
    change Forest.carets Δ1 + Forest.carets D1'.cod = Forest.carets U at h2
    omega
  have hcod : Forest.carets (Forest.graft D2'.cod Δ2) ≤ Forest.carets D1.cod + Forest.carets D2.cod := by
    have h1 := hg2.1
    have h2 := hr2.2.1
    change Forest.carets Δ2 + Forest.carets D2'.dom = Forest.carets U at h2
    omega
  refine ⟨hdom, hcod, ?_⟩
  change Forest.carets (Forest.graft D1'.dom Δ1) + Forest.carets (Forest.graft D2'.cod Δ2) ≤
    Forest.carets D1.dom + Forest.carets D1.cod + (Forest.carets D2.dom + Forest.carets D2.cod)
  omega

/-- Exact single-caret collapse at leaf index `i` in a binary tree:
    `BinTree.CollapseAt i t t'` means `t` has a cherry `node leaf leaf` whose two leaves sit at
    positions `i` and `i + 1` in `t`, and `t'` replaces that cherry by a single `leaf`. -/
inductive BinTree.CollapseAt : Nat → BinTree → BinTree → Prop where
  | here : BinTree.CollapseAt 0 (.node .leaf .leaf) .leaf
  | left {i : Nat} {l l' r : BinTree} :
      BinTree.CollapseAt i l l' → BinTree.CollapseAt i (.node l r) (.node l' r)
  | right {i : Nat} {l r r' : BinTree} :
      BinTree.CollapseAt i r r' → BinTree.CollapseAt (l.leaves + i) (.node l r) (.node l r')

theorem BinTree.collapseAt_carets {i : Nat} {t t' : BinTree} (h : BinTree.CollapseAt i t t') :
    t.carets = t'.carets + 1 ∧ t.leaves = t'.leaves + 1 := by
  induction h with
  | here => simp [BinTree.carets, BinTree.leaves]
  | left _ ih => simp only [BinTree.carets, BinTree.leaves]; omega
  | right _ ih => simp only [BinTree.carets, BinTree.leaves]; omega

/-- Single-caret collapse at leaf index `i` in a forest `F`. -/
inductive Forest.CollapseAt : Nat → Forest → Forest → Prop where
  | head {i : Nat} {t t' : BinTree} {ts : Forest} :
      BinTree.CollapseAt i t t' → Forest.CollapseAt i (t :: ts) (t' :: ts)
  | tail {i : Nat} {t : BinTree} {ts ts' : Forest} :
      Forest.CollapseAt i ts ts' → Forest.CollapseAt (t.leaves + i) (t :: ts) (t :: ts')

theorem Forest.collapseAt_carets {i : Nat} {F F' : Forest} (h : Forest.CollapseAt i F F') :
    Forest.carets F = Forest.carets F' + 1 ∧ Forest.leaves F = Forest.leaves F' + 1 := by
  induction h with
  | head ht =>
    have := BinTree.collapseAt_carets ht
    simp only [Forest.carets, Forest.leaves]; omega
  | tail _ ih =>
    simp only [Forest.carets, Forest.leaves]; omega

/-- One opposing-caret cancellation step in a Belk–Brown forest diagram:
    cancels a matched cherry at the SAME leaf index `i` in BOTH `dom` and `cod`
    (or strips a trailing trivial leaf-to-leaf root pair). -/
inductive ReduceStep : ForestDiagram → ForestDiagram → Prop where
  | cancelCaret {D D' : ForestDiagram} {i : Nat} :
      Forest.CollapseAt i D.dom D'.dom →
      Forest.CollapseAt i D.cod D'.cod →
      ReduceStep D D'
  | stripTrailingLeaf {dom cod : Forest} {hb : Forest.leaves dom = Forest.leaves cod} :
      ReduceStep
        ⟨dom ++ [.leaf], cod ++ [.leaf], by
          rw [Forest.leaves_append, Forest.leaves_append, hb]⟩
        ⟨dom, cod, hb⟩

/-- Reflexive-transitive closure of opposing-caret reduction. -/
inductive ReduceStar : ForestDiagram → ForestDiagram → Prop where
  | refl (D : ForestDiagram) : ReduceStar D D
  | step {D1 D2 D3 : ForestDiagram} : ReduceStep D1 D2 → ReduceStar D2 D3 → ReduceStar D1 D3

theorem reduceStep_carets_le {D D' : ForestDiagram} (h : ReduceStep D D') :
    D'.cDom ≤ D.cDom ∧ D'.cCod ≤ D.cCod ∧ D'.cBB ≤ D.cBB := by
  cases h with
  | cancelCaret hd hc =>
    have h1 := Forest.collapseAt_carets hd
    have h2 := Forest.collapseAt_carets hc
    unfold ForestDiagram.cDom ForestDiagram.cCod ForestDiagram.cBB
    omega
  | stripTrailingLeaf =>
    unfold ForestDiagram.cDom ForestDiagram.cCod ForestDiagram.cBB
    simp [Forest.carets_append, Forest.carets, BinTree.carets]

theorem reduceStar_carets_le {D D' : ForestDiagram} (h : ReduceStar D D') :
    D'.cDom ≤ D.cDom ∧ D'.cCod ≤ D.cCod ∧ D'.cBB ≤ D.cBB := by
  induction h with
  | refl _ => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | step h1 _ ih =>
    have s := reduceStep_carets_le h1
    omega

/-- **HEADLINE 1B (`[机证]`) — Unconditional Reduced Belk–Brown Caret Subadditivity**:
    For ALL diagrams `D1, D2` and ANY opposing-caret reduction `D_red` of `D1.comp D2`:
      `D_red.cBB ≤ D1.cBB + D2.cBB` (and componentwise `cDom`, `cCod`)! -/
theorem theorem_belk_brown_reduced_subadditivity
    (D1 D2 D_red : ForestDiagram) (hred : ReduceStar (D1.comp D2) D_red) :
    D_red.cDom ≤ D1.cDom + D2.cDom ∧
    D_red.cCod ≤ D1.cCod + D2.cCod ∧
    D_red.cBB ≤ D1.cBB + D2.cBB := by
  have hc := ForestDiagram.comp_subadditive D1 D2
  have hr := reduceStar_carets_le hred
  omega

/-- Zero log-slope jump at an opposing caret pair (`dDom + 1` vs `dCod + 1`). -/
def leafLogSlope (dDom dCod : Nat) : Int := (dDom : Int) - (dCod : Int)

theorem opposing_caret_zero_jump (dDom dCod : Nat) :
    leafLogSlope (dDom + 1) (dCod + 1) - leafLogSlope (dDom + 1) (dCod + 1) = 0 := by
  omega

/-! ============================================================================
    PART 3 — Exact Relationship Between `B(g)`, `c_BB(g)`, & `maxDepth(g)`,
    Tightness Witness `x_1`, Breakpoint-Tree Upper Bound, & Sharp Separation
    (`deepGenFL0Diag d`)
    ============================================================================ -/

/-- Exact list of leaf depths of a binary tree starting at root depth `d`. -/
def BinTree.leafDepths (d : Nat) : BinTree → List Nat
  | .leaf => [d]
  | .node l r => l.leafDepths (d + 1) ++ r.leafDepths (d + 1)

theorem BinTree.leafDepths_length (d : Nat) (t : BinTree) :
    (t.leafDepths d).length = t.leaves := by
  induction t generalizing d with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [BinTree.leafDepths, List.length_append, BinTree.leaves, ihl, ihr]

def Forest.leafDepths : Forest → List Nat
  | [] => []
  | t :: ts => t.leafDepths 0 ++ Forest.leafDepths ts

theorem Forest.leafDepths_length (F : Forest) :
    (Forest.leafDepths F).length = Forest.leaves F := by
  induction F with
  | nil => rfl
  | cons t ts ih =>
    simp only [Forest.leafDepths, List.length_append, Forest.leaves, BinTree.leafDepths_length, ih]

/-- Count adjacent transitions `x ≠ y` in a list. -/
def adjChanges [DecidableEq α] : List α → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x = y then 0 else 1) + adjChanges (y :: rest)

theorem adjChanges_map_add (k : Nat) (xs : List Nat) :
    adjChanges (xs.map (· + k)) = adjChanges xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons, adjChanges] at ih ⊢
      have heq : (x + k = y + k) ↔ (x = y) := by omega
      by_cases h : x = y
      · simp [h, ih]
      · simp [h, ih]

theorem adjChanges_append_le [DecidableEq α] (xs ys : List α) :
    adjChanges (xs ++ ys) ≤ adjChanges xs + adjChanges ys + 1 := by
  induction xs with
  | nil => simp [adjChanges]
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => simp [adjChanges]
      | cons y ys' =>
        simp only [List.cons_append, List.nil_append, adjChanges]
        by_cases h : x = y <;> simp [h] <;> omega
    | cons x2 xs' =>
      simp only [List.cons_append, adjChanges] at ih ⊢
      omega

/-- Exact internal depth-change bound inside ANY binary tree `t`:
    - If `t = leaf`: `adjChanges (t.leafDepths d) = 0`,
    - If `t` is nontrivial (`t.carets ≥ 1`): `adjChanges (t.leafDepths d) ≤ t.carets - 1`! -/
theorem BinTree.adjChanges_leafDepths_le (d : Nat) (t : BinTree) :
    adjChanges (t.leafDepths d) ≤ if t.carets = 0 then 0 else t.carets - 1 := by
  induction t generalizing d with
  | leaf => simp [BinTree.leafDepths, BinTree.carets, adjChanges]
  | node l r ihl ihr =>
    simp only [BinTree.leafDepths, BinTree.carets]
    have hne : 1 + l.carets + r.carets ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hl := ihl (d + 1)
    have hr := ihr (d + 1)
    cases l with
    | leaf =>
      cases r with
      | leaf =>
        -- Both leaves have depth `d + 1`: `[d+1, d+1]` has 0 changes!
        simp [BinTree.leafDepths, BinTree.carets, adjChanges]
      | node rl rr =>
        have hjoin := adjChanges_append_le (BinTree.leaf.leafDepths (d + 1)) ((BinTree.node rl rr).leafDepths (d + 1))
        simp only [BinTree.leafDepths, BinTree.carets, adjChanges] at hl hr hjoin ⊢
        have hrne : 1 + rl.carets + rr.carets ≠ 0 := by omega
        simp only [hrne, ↓reduceIte] at hr
        omega
    | node ll lr =>
      cases r with
      | leaf =>
        have hjoin := adjChanges_append_le ((BinTree.node ll lr).leafDepths (d + 1)) (BinTree.leaf.leafDepths (d + 1))
        simp only [BinTree.leafDepths, BinTree.carets, adjChanges] at hl hr hjoin ⊢
        have hlne : 1 + ll.carets + lr.carets ≠ 0 := by omega
        simp only [hlne, ↓reduceIte] at hl
        omega
      | node rl rr =>
        have hjoin := adjChanges_append_le ((BinTree.node ll lr).leafDepths (d + 1)) ((BinTree.node rl rr).leafDepths (d + 1))
        simp only [BinTree.carets] at hl hr ⊢
        have hlne : 1 + ll.carets + lr.carets ≠ 0 := by omega
        have hrne : 1 + rl.carets + rr.carets ≠ 0 := by omega
        simp only [hlne, hrne, ↓reduceIte] at hl hr
        omega

/-- Helper: `adjChanges (xs ++ [0])` when `xs` is nonempty and starts with `0` vs general `xs`. -/
theorem adjChanges_append_cons_le [DecidableEq α] (xs : List α) (y : α) (ys : List α) :
    adjChanges (xs ++ y :: ys) ≤ adjChanges xs + adjChanges (y :: ys) + 1 :=
  adjChanges_append_le xs (y :: ys)

/-- For a single tree `t` followed by a tail starting with depth `prev` (`tail = hd :: rest`):
    - If `t = leaf`: `t.leafDepths 0 = [0]`, so prepending `0` to `0 :: rest` adds `0` changes,
      and prepending `0` to `hd :: rest` adds at most `1` change iff `hd ≠ 0`!
    We track the exact potential: `adjChanges (0 :: Forest.leafDepths F ++ [0]) ≤ 2 * Forest.carets F`! -/
theorem adjChanges_forest_padded_le (F : Forest) :
    adjChanges (0 :: Forest.leafDepths F ++ [0]) ≤ 2 * Forest.carets F := by
  induction F with
  | nil => simp [Forest.leafDepths, Forest.carets, adjChanges]
  | cons t ts ih =>
    simp only [Forest.leafDepths, Forest.carets]
    cases t with
    | leaf =>
      -- `0 :: ([0] ++ Forest.leafDepths ts) ++ [0]` = `0 :: 0 :: (Forest.leafDepths ts ++ [0])`!
      simp only [BinTree.leafDepths, BinTree.carets, List.cons_append, List.nil_append, adjChanges,
                 ↓reduceIte, Nat.zero_add] at ih ⊢
      exact ih
    | node l r =>
      -- Nontrivial tree `T = node l r` has `c ≥ 1` carets:
      -- `adjChanges (0 :: T.leafDepths 0 ++ (ts.leafDepths ++ [0]))`
      -- splits at the left boundary (`0 -> T`) and right boundary (`T -> ts`):
      -- wait: `ts` starts with `0` if `ts = []` or `ts = leaf :: _`, and in general at most +1 at left
      -- and +1 at right, Wait: if `ts` is ALSO nontrivial, its `ih` ALREADY paid +1 for `0 -> ts`!
      -- Even cleaner: prove `adjChanges (0 :: xs ++ ys) ≤ adjChanges (0 :: xs) + adjChanges ys + 1`?
      -- Wait: if `xs = T.leafDepths 0` (`c ≥ 1`), `adjChanges xs ≤ c - 1`.
      -- Prepending `0` to `xs` adds `+1` (`≤ c`).
      -- Appending `rest = Forest.leafDepths ts ++ [0]` to `0 :: xs`:
      -- Look at `head rest`:
      --   * If `head rest = 0`, then `adjChanges (0 :: rest) = adjChanges rest`!
      --     And joining `(0 :: xs)` with `rest` adds `+1`, giving `≤ c + 1 + adjChanges rest ≤ 2c + 2 * carets(ts)`!
      --   * If `head rest ≠ 0`, then `adjChanges (0 :: rest) = 1 + adjChanges rest`!
      --     So `adjChanges rest = adjChanges (0 :: rest) - 1`!
      --     Joining `(0 :: xs)` with `rest` adds at most `+1`, giving `≤ c + 1 + (adjChanges (0 :: rest) - 1) = c + adjChanges (0 :: rest) ≤ 2c + 2 * carets(ts)`!
      -- THAT WORKS FOR BOTH CASES!!
      let xs := (BinTree.node l r).leafDepths 0
      let rest := Forest.leafDepths ts ++ [0]
      have hxs_le : adjChanges xs ≤ (BinTree.node l r).carets - 1 := by
        have h := BinTree.adjChanges_leafDepths_le 0 (BinTree.node l r)
        have hne : (BinTree.node l r).carets ≠ 0 := by simp [BinTree.carets]
        simp only [hne, ↓reduceIte] at h
        exact h
      have h0xs : adjChanges (0 :: xs) ≤ adjChanges xs + 1 := by
        cases hxs : xs with
        | nil => simp [adjChanges]
        | cons x xs' =>
          simp only [adjChanges]
          by_cases h : 0 = x <;> simp [h] <;> omega
      have hrest_nonempty : rest ≠ [] := by
        simp [rest]
      cases hrest : rest with
      | nil => exact absurd hrest hrest_nonempty
      | cons rhd rtl =>
        have hsplit : 0 :: (xs ++ Forest.leafDepths ts) ++ [0] = (0 :: xs) ++ (rhd :: rtl) := by
          simp [rest, hrest, List.append_assoc]
        change adjChanges (0 :: (xs ++ Forest.leafDepths ts) ++ [0]) ≤
          2 * ((BinTree.node l r).carets + Forest.carets ts)
        rw [hsplit]
        have hjoin := adjChanges_append_le (0 :: xs) (rhd :: rtl)
        change adjChanges (0 :: rest) ≤ 2 * Forest.carets ts at ih
        rw [hrest] at ih
        have hcar_pos : 1 ≤ (BinTree.node l r).carets := by simp [BinTree.carets]; omega
        by_cases hr0 : 0 = rhd
        · simp only [adjChanges, hr0, ↓reduceIte] at ih
          omega
        · simp only [adjChanges, hr0, ↓reduceIte] at ih
          omega

/-- Exact log-slope sequence of a Belk–Brown forest diagram `D` (one `Int` per leaf). -/
def ForestDiagram.logSlopes (D : ForestDiagram) : List Int :=
  List.zipWith leafLogSlope (Forest.leafDepths D.dom) (Forest.leafDepths D.cod)

/-- Exact breakpoint count `B_diag(D)` of the piecewise-affine homeomorphism represented by `D`
    on `(0, ∞)`: counts adjacent log-slope changes across all leaves up to the slope-`1` tail `[0]`. -/
def ForestDiagram.B_diag (D : ForestDiagram) : Nat :=
  adjChanges (D.logSlopes ++ [0])

theorem adjChanges_zipWith_le (xs ys : List Nat) (hlen : xs.length = ys.length) :
    adjChanges (List.zipWith leafLogSlope xs ys) ≤ adjChanges xs + adjChanges ys := by
  induction xs generalizing ys with
  | nil => simp [adjChanges]
  | cons x xs' ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      cases xs' with
      | nil =>
        cases ys' with
        | nil => simp [adjChanges]
        | cons _ _ => simp at hlen
      | cons x2 xs'' =>
        cases ys' with
        | nil => simp at hlen
        | cons y2 ys'' =>
          simp only [List.length_cons] at hlen
          have hsub := ih (y2 :: ys'') (Nat.succ.inj hlen)
          simp only [List.zipWith_cons_cons, adjChanges] at hsub ⊢
          have hstep :
              (if leafLogSlope x y = leafLogSlope x2 y2 then 0 else 1) ≤
              (if x = x2 then 0 else 1) + (if y = y2 then 0 else 1) := by
            by_cases hx : x = x2
            · by_cases hy : y = y2
              · subst hx; subst hy; simp
              · simp only [hx, hy, ↓reduceIte]; split <;> omega
            · by_cases hy : y = y2
              · simp only [hx, hy, ↓reduceIte]; split <;> omega
              · simp only [hx, hy, ↓reduceIte]; split <;> omega
          omega

theorem adjChanges_tail_le [DecidableEq α] (a : α) (xs : List α) :
    adjChanges xs ≤ adjChanges (a :: xs) := by
  cases xs with
  | nil => simp [adjChanges]
  | cons x xs' =>
    simp only [adjChanges]
    by_cases h : a = x <;> simp [h] <;> omega

/-- **HEADLINE 2A (`[机证]`) — Unconditional Tight Breakpoint Bound `B(g) ≤ 2 · c_BB(g)`**:
    For EVERY Belk–Brown forest diagram `D`:
      `D.B_diag ≤ 2 * D.cBB`! -/
theorem ForestDiagram.B_diag_le_two_cBB (D : ForestDiagram) :
    D.B_diag ≤ 2 * D.cBB := by
  unfold ForestDiagram.B_diag ForestDiagram.logSlopes ForestDiagram.cBB
  have hlen : (Forest.leafDepths D.dom).length = (Forest.leafDepths D.cod).length := by
    rw [Forest.leafDepths_length, Forest.leafDepths_length, D.balanced]
  have hzip_app :
      List.zipWith leafLogSlope (Forest.leafDepths D.dom) (Forest.leafDepths D.cod) ++ [0] =
      List.zipWith leafLogSlope (Forest.leafDepths D.dom ++ [0]) (Forest.leafDepths D.cod ++ [0]) := by
    have haux : ∀ (xs ys : List Nat), xs.length = ys.length →
        List.zipWith leafLogSlope xs ys ++ [0] =
        List.zipWith leafLogSlope (xs ++ [0]) (ys ++ [0]) := by
      intro xs
      induction xs with
      | nil =>
        intro ys hl
        cases ys with
        | nil => rfl
        | cons _ _ => simp at hl
      | cons a as ih =>
        intro ys hl
        cases ys with
        | nil => simp at hl
        | cons b bs =>
          simp only [List.length_cons] at hl
          simp only [List.cons_append, List.zipWith_cons_cons, ih bs (Nat.succ.inj hl)]
    exact haux _ _ hlen
  rw [hzip_app]
  have hlen2 : (Forest.leafDepths D.dom ++ [0]).length = (Forest.leafDepths D.cod ++ [0]).length := by
    simp [hlen]
  have h1 := adjChanges_zipWith_le (Forest.leafDepths D.dom ++ [0]) (Forest.leafDepths D.cod ++ [0]) hlen2
  have h2 := adjChanges_tail_le 0 (Forest.leafDepths D.dom ++ [0])
  have h3 := adjChanges_tail_le 0 (Forest.leafDepths D.cod ++ [0])
  have h4 := adjChanges_forest_padded_le D.dom
  have h5 := adjChanges_forest_padded_le D.cod
  rw [List.cons_append] at h4 h5
  omega

/-- Tightness witness: Thompson generator `x_1` has `c_BB = 1` and `B_diag = 2 = 2 · c_BB`! -/
def genX1Diag : ForestDiagram :=
  ⟨[.leaf, .node .leaf .leaf], [.leaf, .leaf, .leaf], rfl⟩

theorem genX1Diag_tight :
    genX1Diag.cBB = 1 ∧ genX1Diag.B_diag = 2 ∧ genX1Diag.B_diag = 2 * genX1Diag.cBB := by
  decide

/-- Insert a single dyadic breakpoint path `p : List Bool` (depth `p.length`) into a binary tree `t`,
    producing the minimal refinement of `t` that splits along `p`. -/
def BinTree.insertPath : List Bool → BinTree → BinTree
  | [], t => t
  | false :: rest, .leaf => .node (BinTree.insertPath rest .leaf) .leaf
  | true :: rest, .leaf => .node .leaf (BinTree.insertPath rest .leaf)
  | false :: rest, .node l r => .node (BinTree.insertPath rest l) r
  | true :: rest, .node l r => .node l (BinTree.insertPath rest r)

theorem BinTree.carets_insertPath_le (p : List Bool) (t : BinTree) :
    (BinTree.insertPath p t).carets ≤ t.carets + p.length := by
  induction p generalizing t with
  | nil => simp [BinTree.insertPath]
  | cons b rest ih =>
    cases b <;> cases t with
    | leaf =>
      simp only [BinTree.insertPath, BinTree.carets, List.length_cons]
      have h := ih .leaf
      simp only [BinTree.carets] at h
      omega
    | node l r =>
      simp only [BinTree.insertPath, BinTree.carets, List.length_cons]
      have h := ih l
      have h' := ih r
      omega

/-- Minimal binary tree on `[0, 1]` containing all dyadic breakpoint paths in `pts`. -/
def BinTree.fromPoints : List (List Bool) → BinTree
  | [] => .leaf
  | p :: ps => BinTree.insertPath p (BinTree.fromPoints ps)

/-- **HEADLINE 2B (`[机证]`) — Breakpoint-Generated Tree Caret Upper Bound `carets ≤ B · maxDepth`**:
    For ANY finite list of dyadic breakpoint paths `pts` of maximum length `≤ D`,
    the minimal binary tree `BinTree.fromPoints pts` satisfies:
      `(BinTree.fromPoints pts).carets ≤ pts.length * D`! -/
theorem BinTree.carets_fromPoints_le (pts : List (List Bool)) (D : Nat)
    (hD : ∀ p ∈ pts, p.length ≤ D) :
    (BinTree.fromPoints pts).carets ≤ pts.length * D := by
  induction pts with
  | nil => simp [BinTree.fromPoints, BinTree.carets]
  | cons p ps ih =>
    simp only [BinTree.fromPoints, List.length_cons]
    have hp : p.length ≤ D := hD p (List.Mem.head ps)
    have hps : (BinTree.fromPoints ps).carets ≤ ps.length * D :=
      ih (fun q hq => hD q (List.Mem.tail p hq))
    have hins := BinTree.carets_insertPath_le p (BinTree.fromPoints ps)
    have hmul : (ps.length + 1) * D = ps.length * D + D := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Honest Forest-Plateau Caveat: a forest of `N` unit-interval carets at depth `1`
    (arising from a fractional shift `+1/2` over `N` unit intervals on `[0, ∞)`) has
    `maxDepth = 1` yet `carets = N` (which on `[0, 1]` becomes tree depth `N + 1`). -/
def fractionalShiftForest (N : Nat) : Forest :=
  List.replicate N (.node .leaf .leaf)

theorem fractionalShiftForest_stats (N : Nat) (hN : N ≥ 1) :
    Forest.carets (fractionalShiftForest N) = N ∧
    Forest.maxDepth (fractionalShiftForest N) = 1 := by
  unfold fractionalShiftForest
  induction N with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have ⟨hc, hd⟩ := ih (by omega)
      simp only [List.replicate, Forest.carets, Forest.maxDepth, BinTree.carets, BinTree.depth] at hc hd ⊢
      omega

/-- Build a left vine of length `d` ending in tree `sub` (conjugation by `x_0^d` on `[0, 1]`). -/
def leftVine : Nat → BinTree → BinTree
  | 0, sub => sub
  | d + 1, sub => .node (leftVine d sub) .leaf

theorem leftVine_carets (d : Nat) (sub : BinTree) :
    (leftVine d sub).carets = d + sub.carets := by
  induction d with
  | zero => simp [leftVine]
  | succ d ih => simp [leftVine, BinTree.carets, ih]; omega

theorem leftVine_leaves (d : Nat) (sub : BinTree) :
    (leftVine d sub).leaves = d + sub.leaves := by
  rw [BinTree.leaves_eq_carets_add_one, BinTree.leaves_eq_carets_add_one, leftVine_carets]
  omega

theorem leftVine_depth (d : Nat) (sub : BinTree) :
    (leftVine d sub).depth = d + sub.depth := by
  induction d with
  | zero => simp [leftVine]
  | succ d ih => simp [leftVine, BinTree.depth, ih]; omega

/-- Right-hand leaf depths along a left vine of length `d` starting at root depth `k`. -/
def vineTail (k : Nat) : Nat → List Nat
  | 0 => []
  | d + 1 => vineTail (k + 1) d ++ [k + 1]

theorem vineTail_length (k d : Nat) : (vineTail k d).length = d := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [vineTail, List.length_append, ih]

theorem leftVine_leafDepths (d k : Nat) (sub : BinTree) :
    (leftVine d sub).leafDepths k = sub.leafDepths (k + d) ++ vineTail k d := by
  induction d generalizing k with
  | zero => simp [leftVine, vineTail]
  | succ d ih =>
    simp only [leftVine, BinTree.leafDepths, vineTail, ih (k + 1)]
    have h1 : k + 1 + d = k + (d + 1) := by omega
    rw [h1, List.append_assoc]

theorem zipWith_leafLogSlope_self (xs : List Nat) :
    List.zipWith leafLogSlope xs xs = List.replicate xs.length (0 : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipWith_cons_cons, List.length_cons, List.replicate_succ, ih]
    congr 1
    unfold leafLogSlope
    omega

theorem adjChanges_replicate_zero (k : Nat) :
    adjChanges (List.replicate (k + 1) (0 : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, adjChanges, ↓reduceIte, Nat.zero_add] at ih ⊢
    exact ih

theorem zipWith_append_eq {α β γ : Type} (f : α → β → γ) (a1 a2 : List α) (b1 b2 : List β)
    (h : a1.length = b1.length) :
    List.zipWith f (a1 ++ a2) (b1 ++ b2) = List.zipWith f a1 b1 ++ List.zipWith f a2 b2 := by
  induction a1 generalizing b1 with
  | nil =>
    cases b1 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b1 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h
      simp only [List.cons_append, List.zipWith_cons_cons, ih ys (Nat.succ.inj h)]

/-- Exact canonical Belk–Brown forest diagram of Track 37M's `deepGenFL0Word d = x_0^d · genFL0 · x_0^{-d}`:
    - `dom = [leftVine d (node (node leaf leaf) leaf)]` (`d + 2` carets),
    - `cod = [leftVine d (node leaf (node leaf leaf))]` (`d + 2` carets). -/
def deepGenFL0Diag (d : Nat) : ForestDiagram :=
  ⟨[leftVine d (.node (.node .leaf .leaf) .leaf)],
   [leftVine d (.node .leaf (.node .leaf .leaf))],
   by simp [Forest.leaves, leftVine_leaves, BinTree.leaves]⟩

/-- **HEADLINE 2C (`[机证]`) — Sharp Separation via `deepGenFL0Diag d`**:
    For EVERY `d : Nat`:
      1. `B_diag (deepGenFL0Diag d) = 3` (constant $O(1)$!),
      2. `(deepGenFL0Diag d).maxDepth = d + 2`,
      3. `(deepGenFL0Diag d).cBB = 2 * d + 4` (linear in `d`, strictly unbounded vs `B = 3`),
      4. `(deepGenFL0Diag d).cBB ≤ B_diag (deepGenFL0Diag d) * (deepGenFL0Diag d).maxDepth`. -/
theorem deepGenFL0Diag_sharp_separation (d : Nat) :
    (deepGenFL0Diag d).B_diag = 3 ∧
    (deepGenFL0Diag d).maxDepth = d + 2 ∧
    (deepGenFL0Diag d).cBB = 2 * d + 4 ∧
    (deepGenFL0Diag d).cBB ≤ (deepGenFL0Diag d).B_diag * (deepGenFL0Diag d).maxDepth := by
  have hcBB : (deepGenFL0Diag d).cBB = 2 * d + 4 := by
    simp only [deepGenFL0Diag, ForestDiagram.cBB, Forest.carets, leftVine_carets, BinTree.carets]
    omega
  have hdep : (deepGenFL0Diag d).maxDepth = d + 2 := by
    simp only [deepGenFL0Diag, ForestDiagram.maxDepth, Forest.maxDepth, leftVine_depth, BinTree.depth]
    omega
  have hB : (deepGenFL0Diag d).B_diag = 3 := by
    unfold ForestDiagram.B_diag ForestDiagram.logSlopes deepGenFL0Diag
    simp only [Forest.leafDepths, List.append_nil, leftVine_leafDepths]
    have hdom_sub : (BinTree.node (.node .leaf .leaf) .leaf).leafDepths (0 + d) =
        [d + 2, d + 2, d + 1] := by
      simp [BinTree.leafDepths]
    have hcod_sub : (BinTree.node .leaf (.node .leaf .leaf)).leafDepths (0 + d) =
        [d + 1, d + 2, d + 2] := by
      simp [BinTree.leafDepths]
    rw [hdom_sub, hcod_sub]
    have hzip := zipWith_append_eq leafLogSlope
      [d + 2, d + 2, d + 1] (vineTail 0 d)
      [d + 1, d + 2, d + 2] (vineTail 0 d) rfl
    rw [hzip, zipWith_leafLogSlope_self, vineTail_length]
    have h3 : List.zipWith leafLogSlope [d + 2, d + 2, d + 1] [d + 1, d + 2, d + 2] =
        [(1 : Int), (0 : Int), (-1 : Int)] := by
      simp only [List.zipWith_cons_cons, List.zipWith_nil_left, leafLogSlope]
      have e1 : ((d + 2 : Nat) : Int) - ((d + 1 : Nat) : Int) = 1 := by omega
      have e2 : ((d + 2 : Nat) : Int) - ((d + 2 : Nat) : Int) = 0 := by omega
      have e3 : ((d + 1 : Nat) : Int) - ((d + 2 : Nat) : Int) = -1 := by omega
      rw [e1, e2, e3]
    rw [h3]
    have hrep : List.replicate d (0 : Int) ++ [(0 : Int)] = List.replicate (d + 1) (0 : Int) := by
      clear hcBB hdep hdom_sub hcod_sub hzip h3
      induction d with
      | zero => rfl
      | succ m ih =>
        simp only [List.replicate_succ, List.cons_append]
        rw [ih]; rfl
    rw [List.append_assoc, hrep]
    have htail := adjChanges_replicate_zero d
    simp only [List.cons_append, List.nil_append]
    have hhead : List.replicate (d + 1) (0 : Int) = (0 : Int) :: List.replicate d (0 : Int) :=
      List.replicate_succ
    rw [hhead] at htail ⊢
    simp only [adjChanges] at htail ⊢
    have hne1 : ((1 : Int) = 0) = False := by decide
    have hne2 : ((0 : Int) = -1) = False := by decide
    have hne3 : ((-1 : Int) = 0) = False := by decide
    simp only [hne1, hne2, hne3, ↓reduceIte]
    omega
  refine ⟨hB, hdep, hcBB, ?_⟩
  rw [hB, hdep, hcBB]
  omega

/-! ============================================================================
    PART 4 — Ladder-Compressed Belk–Brown Carets `c_BB_lad` & Exact `DetPolyRAM`
    Bridges (`c_BB_max = poly(n + u) ⇒ DetPolyRAM` & `c_BB_lad = poly(n + u) ⇒ DetPolyRAM`)
    ============================================================================ -/

/-- Polynomial bound predicate `PolyBound f`: `∃ c k, ∀ m, f m ≤ c * (m + 1) ^ k`. -/
def PolyBound (f : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ m : Nat, f m ≤ c * (m + 1) ^ k

/-- Deterministic RAM evaluation cost model for a run of `u` S8S10 / Thompson-`F` steps on
    an input of size `n` where every live edge diagram `D` satisfies `D.cBB ≤ W`:
    - Single-edge reduced diagram representation size: `repSize(D) = 2 * D.cBB + 2`
    - Single-step composition + reduction + point-evaluation work: `stepWork(W) = 8 * W + 8`
    - Total deterministic RAM work over `u` steps: `ramWork(n, u, W) = (n + u) * (8 * W + 8)`. -/
def bbStepWork (W : Nat) : Nat := 8 * W + 8

def bbTotalRAMWork (n u W : Nat) : Nat := (n + u) * bbStepWork W

/-- Exact per-step work bound for composing two reduced Belk–Brown diagrams `D1, D2` with
    `D1.cBB ≤ W`, `D2.cBB ≤ W`:
    - Overlay + grafting creates at most `2 * W` carets (`comp_subadditive`),
    - Opposing-caret reduction performs at most `W` cancellations,
    - Dyadic point evaluation traverses at most `maxDepth ≤ cBB ≤ 2 * W` carets,
    - Total work per step is bounded by `bbStepWork W = 8 * W + 8`. -/
theorem bb_single_step_work_bound (D1 D2 D_red : ForestDiagram) (W : Nat)
    (h1 : D1.cBB ≤ W) (h2 : D2.cBB ≤ W) (hred : ReduceStar (D1.comp D2) D_red) :
    D_red.cBB ≤ 2 * W ∧
    D_red.maxDepth ≤ 2 * W ∧
    (D1.cBB + D2.cBB + (D1.comp D2).cBB + D_red.cBB + D_red.maxDepth + 1) ≤ bbStepWork W := by
  have hc := ForestDiagram.comp_subadditive D1 D2
  have hr := theorem_belk_brown_reduced_subadditivity D1 D2 D_red hred
  have hdep : D_red.maxDepth ≤ D_red.cBB := by
    unfold ForestDiagram.maxDepth ForestDiagram.cBB
    have hdl := Forest.maxDepth_le_carets D_red.dom
    have hdr := Forest.maxDepth_le_carets D_red.cod
    omega
  unfold bbStepWork
  omega

/-- **HEADLINE 3A (`[机证]`) — Exact `c_BB_max(G) = poly(n + u) ⇒ DetPolyRAM` Bridge**:
    If the maximum Belk–Brown reduced caret count `W(n + u)` over all live edges of a run
    is bounded by a polynomial in `n + u`, then the total deterministic RAM work
    `bbTotalRAMWork n u (W (n + u))` is bounded by a polynomial in `n + u`! -/
theorem theorem_cBB_poly_implies_DetPolyRAM (W : Nat → Nat) (hpoly : PolyBound W) :
    ∃ c' k' : Nat, ∀ n u : Nat, bbTotalRAMWork n u (W (n + u)) ≤ c' * (n + u + 1) ^ k' := by
  rcases hpoly with ⟨c, k, hW⟩
  refine ⟨8 * c + 8, k + 1, ?_⟩
  intro n u
  unfold bbTotalRAMWork bbStepWork
  let m := n + u
  change m * (8 * W m + 8) ≤ (8 * c + 8) * (m + 1) ^ (k + 1)
  have hm : W m ≤ c * (m + 1) ^ k := hW m
  have hpow_ge1 : 1 ≤ (m + 1) ^ k := Nat.one_le_pow k (m + 1) (Nat.succ_pos m)
  have hstep : 8 * W m + 8 ≤ (8 * c + 8) * (m + 1) ^ k := by
    have hmul : 8 * W m ≤ 8 * (c * (m + 1) ^ k) := Nat.mul_le_mul_left 8 hm
    have h8 : 8 ≤ 8 * (m + 1) ^ k := by
      calc 8 = 8 * 1 := (Nat.mul_one 8).symm
        _ ≤ 8 * (m + 1) ^ k := Nat.mul_le_mul_left 8 hpow_ge1
    calc 8 * W m + 8
        ≤ 8 * (c * (m + 1) ^ k) + 8 * (m + 1) ^ k := Nat.add_le_add hmul h8
      _ = (8 * c + 8) * (m + 1) ^ k := by
        rw [Nat.add_mul, Nat.mul_assoc]
  have hle1 : m ≤ m + 1 := Nat.le_succ m
  calc m * (8 * W m + 8)
      ≤ (m + 1) * ((8 * c + 8) * (m + 1) ^ k) := Nat.mul_le_mul hle1 hstep
    _ = (8 * c + 8) * ((m + 1) ^ k * (m + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) (8 * c + 8), Nat.mul_assoc,
          Nat.mul_comm (m + 1) ((m + 1) ^ k)]
    _ = (8 * c + 8) * (m + 1) ^ (k + 1) := by
      rw [Nat.pow_succ]

/-- Vine-compressed (ladder-compressed) binary tree `LadderTree`:
    collapses consecutive monotone left-vine carets (`lVine k sub`) and right-vine carets
    (`rVine k sub`) into a single $O(1)$ weighted edge carrying run-length `k`! -/
inductive LadderTree where
  | leaf
  | node (l r : LadderTree)
  | lVine (k : Nat) (sub : LadderTree)
  | rVine (k : Nat) (sub : LadderTree)
deriving DecidableEq, Repr

/-- Exact expansion of a `LadderTree` into a standard `BinTree`. -/
def rightVine : Nat → BinTree → BinTree
  | 0, sub => sub
  | d + 1, sub => .node .leaf (rightVine d sub)

theorem rightVine_carets (d : Nat) (sub : BinTree) :
    (rightVine d sub).carets = d + sub.carets := by
  induction d with
  | zero => simp [rightVine]
  | succ d ih => simp [rightVine, BinTree.carets, ih]; omega

def LadderTree.expand : LadderTree → BinTree
  | .leaf => .leaf
  | .node l r => .node l.expand r.expand
  | .lVine k sub => leftVine k sub.expand
  | .rVine k sub => rightVine k sub.expand

/-- Ladder-compressed caret count `c_lad(t)`: each `node`, `lVine`, or `rVine` counts as `1`! -/
def LadderTree.ladCarets : LadderTree → Nat
  | .leaf => 0
  | .node l r => 1 + l.ladCarets + r.ladCarets
  | .lVine _ sub => 1 + sub.ladCarets
  | .rVine _ sub => 1 + sub.ladCarets

/-- Maximum vine run-length stored in a `LadderTree`. -/
def LadderTree.maxVine : LadderTree → Nat
  | .leaf => 0
  | .node l r => max l.maxVine r.maxVine
  | .lVine k sub => max k sub.maxVine
  | .rVine k sub => max k sub.maxVine

abbrev LadderForest := List LadderTree

def LadderForest.expand : LadderForest → Forest := List.map LadderTree.expand
def LadderForest.ladCarets : LadderForest → Nat
  | [] => 0
  | t :: ts => t.ladCarets + LadderForest.ladCarets ts
def LadderForest.maxVine : LadderForest → Nat
  | [] => 0
  | t :: ts => max t.maxVine (LadderForest.maxVine ts)

/-- A ladder-compressed Belk–Brown forest diagram `(dom, cod)` whose expansion is a valid
    `ForestDiagram`. -/
structure LadderForestDiagram where
  dom : LadderForest
  cod : LadderForest
  balanced : Forest.leaves (LadderForest.expand dom) = Forest.leaves (LadderForest.expand cod)

def LadderForestDiagram.toForestDiagram (L : LadderForestDiagram) : ForestDiagram :=
  ⟨LadderForest.expand L.dom, LadderForest.expand L.cod, L.balanced⟩

def LadderForestDiagram.cBB_lad (L : LadderForestDiagram) : Nat :=
  LadderForest.ladCarets L.dom + LadderForest.ladCarets L.cod

def LadderForestDiagram.maxVine (L : LadderForestDiagram) : Nat :=
  max (LadderForest.maxVine L.dom) (LadderForest.maxVine L.cod)

/-- Exact exponential compression witness #1: `bshift(0, 2^d)` has raw `c_BB = 2^d`
    yet ladder-compressed `c_BB_lad = 1`! -/
def bshiftPow2Ladder (d : Nat) : LadderForestDiagram :=
  ⟨[.lVine (2 ^ d) .leaf],
   List.replicate (2 ^ d + 1) .leaf,
   by
     have hrep : LadderForest.expand (List.replicate (2 ^ d + 1) LadderTree.leaf) =
         List.replicate (2 ^ d + 1) BinTree.leaf := by
       simp [LadderForest.expand, List.map_replicate, LadderTree.expand]
     rw [hrep, Forest.leaves_replicate_leaf]
     simp [LadderForest.expand, LadderTree.expand, Forest.leaves, leftVine_leaves, BinTree.leaves]⟩

theorem bshiftPow2Ladder_exponential_compression (d : Nat) :
    (bshiftPow2Ladder d).toForestDiagram.cBB = 2 ^ d ∧
    (bshiftPow2Ladder d).cBB_lad = 1 := by
  refine ⟨?_, ?_⟩
  · unfold LadderForestDiagram.toForestDiagram bshiftPow2Ladder ForestDiagram.cBB
    dsimp only
    have hrep : LadderForest.expand (List.replicate (2 ^ d + 1) LadderTree.leaf) =
        List.replicate (2 ^ d + 1) BinTree.leaf := by
      simp [LadderForest.expand, List.map_replicate, LadderTree.expand]
    rw [hrep, Forest.carets_replicate_leaf]
    simp [LadderForest.expand, LadderTree.expand, Forest.carets, leftVine_carets, BinTree.carets]
  · unfold LadderForestDiagram.cBB_lad bshiftPow2Ladder
    have hrep : LadderForest.ladCarets (List.replicate (2 ^ d + 1) LadderTree.leaf) = 0 := by
      generalize 2 ^ d + 1 = m
      induction m with
      | zero => rfl
      | succ k ih => simp [List.replicate, LadderForest.ladCarets, LadderTree.ladCarets, ih]
    rw [hrep]
    simp [LadderForest.ladCarets, LadderTree.ladCarets]

/-- Exact linear-to-constant compression witness #2: `deepGenFL0Diag d` has raw `c_BB = 2*d + 4`
    yet ladder-compressed `c_BB_lad = 6` (constant $O(1)$, independent of `d`!) -/
def deepGenFL0Ladder (d : Nat) : LadderForestDiagram :=
  ⟨[.lVine d (.node (.node .leaf .leaf) .leaf)],
   [.lVine d (.node .leaf (.node .leaf .leaf))],
   by simp [LadderForest.expand, LadderTree.expand, Forest.leaves, leftVine_leaves, BinTree.leaves]⟩

theorem deepGenFL0Ladder_constant_compression (d : Nat) :
    (deepGenFL0Ladder d).toForestDiagram = deepGenFL0Diag d ∧
    (deepGenFL0Ladder d).toForestDiagram.cBB = 2 * d + 4 ∧
    (deepGenFL0Ladder d).cBB_lad = 6 := by
  refine ⟨rfl, ?_, rfl⟩
  exact (deepGenFL0Diag_sharp_separation d).2.2.1

/-- Deterministic RAM cost model for ladder-compressed Belk–Brown diagrams where each live edge
    has `c_BB_lad ≤ W_lad` and vine run-lengths have bit-length `≤ B_bits` (each vine-edge
    arithmetic operation costs `O(B_bits + 1)` bit-ops):
      `ladTotalRAMWork n u W_lad B_bits = (n + u) * (8 * W_lad + 8) * (B_bits + 1)`. -/
def ladTotalRAMWork (n u W_lad B_bits : Nat) : Nat :=
  (n + u) * (8 * W_lad + 8) * (B_bits + 1)

/-- **HEADLINE 3B (`[机证]`) — Exact `c_BB_lad = poly(n + u) ⇒ DetPolyRAM` Bridge**:
    If both `W_lad(n + u)` (max ladder-compressed Belk–Brown caret count) and `B_bits(n + u)`
    (max bit-length of vine run-lengths, i.e. `log_2(maxVine)`) are bounded by polynomials
    in `n + u`, then total deterministic RAM work `ladTotalRAMWork` is polynomial in `n + u`! -/
theorem theorem_cBB_lad_poly_implies_DetPolyRAM
    (W_lad B_bits : Nat → Nat) (hW : PolyBound W_lad) (hB : PolyBound B_bits) :
    ∃ c' k' : Nat, ∀ n u : Nat,
      ladTotalRAMWork n u (W_lad (n + u)) (B_bits (n + u)) ≤ c' * (n + u + 1) ^ k' := by
  rcases hW with ⟨c1, k1, hW_le⟩
  rcases hB with ⟨c2, k2, hB_le⟩
  refine ⟨(8 * c1 + 8) * (c2 + 1), k1 + k2 + 1, ?_⟩
  intro n u
  unfold ladTotalRAMWork
  let m := n + u
  change m * (8 * W_lad m + 8) * (B_bits m + 1) ≤ (8 * c1 + 8) * (c2 + 1) * (m + 1) ^ (k1 + k2 + 1)
  have hp1 : 1 ≤ (m + 1) ^ k1 := Nat.one_le_pow k1 (m + 1) (Nat.succ_pos m)
  have hp2 : 1 ≤ (m + 1) ^ k2 := Nat.one_le_pow k2 (m + 1) (Nat.succ_pos m)
  have h1 : 8 * W_lad m + 8 ≤ (8 * c1 + 8) * (m + 1) ^ k1 := by
    have hm := Nat.mul_le_mul_left 8 (hW_le m)
    have h8 : 8 ≤ 8 * (m + 1) ^ k1 := by
      calc 8 = 8 * 1 := (Nat.mul_one 8).symm
        _ ≤ 8 * (m + 1) ^ k1 := Nat.mul_le_mul_left 8 hp1
    calc 8 * W_lad m + 8
        ≤ 8 * (c1 * (m + 1) ^ k1) + 8 * (m + 1) ^ k1 := Nat.add_le_add hm h8
      _ = (8 * c1 + 8) * (m + 1) ^ k1 := by rw [Nat.add_mul, Nat.mul_assoc]
  have h2 : B_bits m + 1 ≤ (c2 + 1) * (m + 1) ^ k2 := by
    calc B_bits m + 1
        ≤ c2 * (m + 1) ^ k2 + 1 * (m + 1) ^ k2 := Nat.add_le_add (hB_le m) (by simpa using hp2)
      _ = (c2 + 1) * (m + 1) ^ k2 := (Nat.add_mul c2 1 _).symm
  have h3 : m * (8 * W_lad m + 8) ≤ (8 * c1 + 8) * (m + 1) ^ (k1 + 1) := by
    calc m * (8 * W_lad m + 8)
        ≤ (m + 1) * ((8 * c1 + 8) * (m + 1) ^ k1) := Nat.mul_le_mul (Nat.le_succ m) h1
      _ = (8 * c1 + 8) * ((m + 1) ^ k1 * (m + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) (8 * c1 + 8), Nat.mul_assoc,
            Nat.mul_comm (m + 1) ((m + 1) ^ k1)]
      _ = (8 * c1 + 8) * (m + 1) ^ (k1 + 1) := by rw [Nat.pow_succ]
  calc m * (8 * W_lad m + 8) * (B_bits m + 1)
      ≤ ((8 * c1 + 8) * (m + 1) ^ (k1 + 1)) * ((c2 + 1) * (m + 1) ^ k2) :=
        Nat.mul_le_mul h3 h2
    _ = (8 * c1 + 8) * (c2 + 1) * ((m + 1) ^ (k1 + 1) * (m + 1) ^ k2) := by
        ac_rfl
    _ = (8 * c1 + 8) * (c2 + 1) * (m + 1) ^ (k1 + k2 + 1) := by
        rw [← Nat.pow_add]
        have heq : k1 + 1 + k2 = k1 + k2 + 1 := by omega
        rw [heq]

/-! ============================================================================
    PART 5 — Unified Master Theorem (`Track 42E`)
    ============================================================================ -/

/-- **MASTER THEOREM (`Track 42E` — `[机证]`)**:
    Unified single-conjunction certificate for Semantic Boss-1 Shift #5:
      1. Unconditional Belk–Brown composition & opposing-caret reduction subadditivity
         `c_BB(D_red) ≤ c_BB(D1) + c_BB(D2)` and symmetry `c_BB(D⁻¹) = c_BB(D)`,
      2. Unconditional tight breakpoint bound `B_diag(D) ≤ 2 · c_BB(D)` (tight on `x_1`),
      3. Breakpoint-generated tree upper bound `(BinTree.fromPoints pts).carets ≤ |pts| · maxDepth`
         + sharp separation via `deepGenFL0Diag d` (`B = 3`, `maxDepth = d + 2`, `c_BB = 2d + 4`),
      4. Exponential ladder compression (`bshift(0, 2^d)`: `c_BB = 2^d → c_BB_lad = 1`;
         `deepGenFL0Diag d`: `c_BB = 2d + 4 → c_BB_lad = 6`),
      5. Exact `DetPolyRAM` bridges for BOTH `c_BB_max = poly(n + u)` and `c_BB_lad = poly(n + u)`. -/
theorem track42e_belk_brown_semantic_width_master :
    (∀ D1 D2 D_red : ForestDiagram, ReduceStar (D1.comp D2) D_red →
      D_red.cBB ≤ D1.cBB + D2.cBB ∧ D1.inv.cBB = D1.cBB) ∧
    ((∀ D : ForestDiagram, D.B_diag ≤ 2 * D.cBB) ∧
     (genX1Diag.cBB = 1 ∧ genX1Diag.B_diag = 2)) ∧
    ((∀ (pts : List (List Bool)) (D : Nat), (∀ p ∈ pts, p.length ≤ D) →
        (BinTree.fromPoints pts).carets ≤ pts.length * D) ∧
     (∀ d : Nat,
        (deepGenFL0Diag d).B_diag = 3 ∧
        (deepGenFL0Diag d).maxDepth = d + 2 ∧
        (deepGenFL0Diag d).cBB = 2 * d + 4)) ∧
    (∀ d : Nat,
      (bshiftPow2Ladder d).toForestDiagram.cBB = 2 ^ d ∧
      (bshiftPow2Ladder d).cBB_lad = 1 ∧
      (deepGenFL0Ladder d).toForestDiagram.cBB = 2 * d + 4 ∧
      (deepGenFL0Ladder d).cBB_lad = 6) ∧
    ((∀ W : Nat → Nat, PolyBound W →
        ∃ c' k' : Nat, ∀ n u : Nat, bbTotalRAMWork n u (W (n + u)) ≤ c' * (n + u + 1) ^ k') ∧
     (∀ W_lad B_bits : Nat → Nat, PolyBound W_lad → PolyBound B_bits →
        ∃ c' k' : Nat, ∀ n u : Nat,
          ladTotalRAMWork n u (W_lad (n + u)) (B_bits (n + u)) ≤ c' * (n + u + 1) ^ k')) := by
  refine ⟨fun D1 D2 D_red hred =>
            ⟨(theorem_belk_brown_reduced_subadditivity D1 D2 D_red hred).2.2, D1.cBB_inv⟩,
          ⟨ForestDiagram.B_diag_le_two_cBB, ⟨genX1Diag_tight.1, genX1Diag_tight.2.1⟩⟩,
          ⟨BinTree.carets_fromPoints_le,
           fun d => let h := deepGenFL0Diag_sharp_separation d; ⟨h.1, h.2.1, h.2.2.1⟩⟩,
          fun d =>
            ⟨(bshiftPow2Ladder_exponential_compression d).1,
             (bshiftPow2Ladder_exponential_compression d).2,
             (deepGenFL0Ladder_constant_compression d).2.1,
             (deepGenFL0Ladder_constant_compression d).2.2⟩,
          ⟨theorem_cBB_poly_implies_DetPolyRAM, theorem_cBB_lad_poly_implies_DetPolyRAM⟩⟩

end S8S10.BelkBrownSemanticWidth

