/-
  Wave 3 Track 3 — Standalone Machine-Checked Lemmas for Narrow-Cut Communication Bounds
  (Pure Lean 4.24 Core, zero external dependencies, zero `sorry`).
-/

namespace Wave3CommBounds

/-- Exact 1-bit Disjointness truth table: `true` iff `!(x && y)`. -/
def disj1 (x y : Bool) : Bool := !(x && y)

/-- **Theorem 1 (`disj1_eq_impossible`):**
    No functions `f : Bool -> α`, `g : Bool -> α` into ANY type `α` can realize `DISJ_1`
    via exact equality `f x = g y` (immediate corollary of transitivity of equality;
    applies directly to `evalLSRope w_A(x) p_A(x) = evalLSRope (rev w_B(y)) p_B(y)`). -/
theorem disj1_eq_impossible {α : Type u} (f g : Bool → α) :
    ¬ (∀ x y : Bool, (f x = g y) ↔ disj1 x y = true) := by
  intro h
  have h00 : f false = g false := (h false false).2 rfl
  have h01 : f false = g true := (h false true).2 rfl
  have h10 : f true = g false := (h true false).2 rfl
  have h11_eq : f true = g true := h10.trans (h00.symm.trans h01)
  have h11 : disj1 true true = true := (h true true).1 h11_eq
  cases h11

/-- **Theorem 2 (`disj1_equiv_impossible`):**
    Generalization to ANY equivalence relation `R : α → α → Prop` (in particular,
    coset equality `a(x) · H = b(y) · H` modulo any subgroup `H ≤ F`, or any stabilizer). -/
theorem disj1_equiv_impossible {α : Type u} (R : α → α → Prop)
    (hsym : ∀ a b, R a b → R b a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (f g : Bool → α) :
    ¬ (∀ x y : Bool, R (f x) (g y) ↔ disj1 x y = true) := by
  intro h
  have h00 : R (f false) (g false) := (h false false).2 rfl
  have h01 : R (f false) (g true) := (h false true).2 rfl
  have h10 : R (f true) (g false) := (h true false).2 rfl
  have h11_rel : R (f true) (g true) := htrans _ _ _ h10 (htrans _ _ _ (hsym _ _ h00) h01)
  have h11 : disj1 true true = true := (h true true).1 h11_rel
  cases h11

/-- **Theorem 3 (`bijective_dup_collision_not_disj1`):**
    In any single `dupPos >< dupNeg` collision over a bijection `evalB y : α → α`
    (`evalLSRope` is bijective, proved in `Wave2BreakthroughSpec.lean`),
    the collision predicate `evalB y (pA x) = pB y` reduces to equality `pA x = evalB_inv y (pB y)`,
    hence cannot realize `DISJ_1` (nor `DISJ_k` for any `k ≥ 1`). -/
theorem bijective_dup_collision_not_disj1 {α : Type u}
    (evalB evalB_inv : Bool → α → α)
    (hlinv : ∀ y z, evalB_inv y (evalB y z) = z)
    (hrinv : ∀ y z, evalB y (evalB_inv y z) = z)
    (pA pB : Bool → α) :
    ¬ (∀ x y : Bool, evalB y (pA x) = pB y ↔ disj1 x y = true) := by
  intro h
  apply disj1_eq_impossible pA (fun y => evalB_inv y (pB y))
  intro x y
  constructor
  · intro heq
    apply (h x y).1
    calc
      evalB y (pA x) = evalB y (evalB_inv y (pB y)) := congrArg (evalB y) heq
      _ = pB y := hrinv y (pB y)
  · intro hd
    have heq := (h x y).2 hd
    calc
      pA x = evalB_inv y (evalB y (pA x)) := (hlinv y (pA x)).symm
      _ = evalB_inv y (pB y) := congrArg (evalB_inv y) heq

/-! **Theorem 4 (`comm_disj_support_abstract`):**
    Disjoint-support commutator criterion for `DISJ_k`:
    Suppose `α` is partitioned into `k` regions via slot selector `slot : α → Nat`
    (representing dyadic intervals `I_0, ..., I_{k-1}`), where `a i` and `b i` act
    as the identity outside region `i`, and `[a i, b i]` moves at least one point `p_i` in region `i`.
    Define `applyProd ops x p` sequentially over `i = 0 .. k-1` (applying `ops i` iff `x[i] = true`).
    Then the commutator `[A(x), B(y)]` fixes every point iff `x` and `y` are disjoint! -/
section CommDisj

/-- Helper: apply a list of Bool-gated transforms sequentially. -/
def applyMask {α : Type} (gens : Nat → α → α) (mask : List Bool) (off : Nat) (p : α) : α :=
  match mask with
  | [] => p
  | b :: rest =>
    let p' := if b then gens off p else p
    applyMask gens rest (off + 1) p'

/-- If `gens j` fixes every point whose `slot` differs from `j`, and preserves `slot`,
    then `applyMask gens mask off` fixes every point with `slot p < off`. -/
theorem applyMask_fixes_below {α : Type} (slot : α → Nat)
    (gens : Nat → α → α)
    (hfix : ∀ j p, slot p ≠ j → gens j p = p)
    (mask : List Bool) (off : Nat) (p : α) (hlt : slot p < off) :
    applyMask gens mask off p = p := by
  induction mask generalizing off with
  | nil => rfl
  | cons b rest ih =>
    simp only [applyMask]
    have hp' : (if b then gens off p else p) = p := by
      cases b
      · rfl
      · exact hfix off p (by omega)
    rw [hp']
    exact ih (off + 1) (by omega)

/-- If `gens j` preserves `slot` and fixes outside `j`, then `applyMask gens mask off`
    reduces on `slot p = off + idx` to ONLY the single step `gens (off + idx)`! -/
theorem applyMask_at_idx {α : Type} (slot : α → Nat)
    (gens : Nat → α → α)
    (hpres : ∀ j p, slot (gens j p) = slot p)
    (hfix : ∀ j p, slot p ≠ j → gens j p = p)
    (mask : List Bool) (off idx : Nat) (p : α)
    (hslot : slot p = off + idx) (hidx : idx < mask.length) :
    applyMask gens mask off p =
      if mask[idx] then gens (off + idx) p else p := by
  induction mask generalizing off idx p with
  | nil => contradiction
  | cons b rest ih =>
    cases idx with
    | zero =>
      simp only [applyMask, Nat.add_zero, List.getElem_cons_zero]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact applyMask_fixes_below slot gens hfix rest (off + 1) p (by omega)
      · simp only [↓reduceIte]
        have hs : slot (gens off p) = off := by rw [hpres, hslot]; omega
        exact applyMask_fixes_below slot gens hfix rest (off + 1) (gens off p) (by omega)
    | succ idx' =>
      simp only [applyMask, List.getElem_cons_succ]
      have hne : slot p ≠ off := by omega
      have hp' : (if b then gens off p else p) = p := by
        cases b
        · rfl
        · exact hfix off p hne
      rw [hp']
      have ih' := ih (off + 1) idx' p (by omega) (by simp at hidx; omega)
      have heq : off + (idx' + 1) = (off + 1) + idx' := by omega
      simpa only [heq] using ih'

/-- **Exact Commutator `DISJ_k` Theorem (`comm_disj_iff`):**
    If `A(x) = applyMask a_gens x 0`, `B(y) = applyMask b_gens y 0` (with inverses `a_inv, b_inv`),
    and for each `i`, `[a_i, b_i]` is non-identity on at least one `witness i` of slot `i`,
    then `[A(x), B(y)] = id` (fixes every `p : α`) iff `∀ i < k, !(x[i] && y[i])` (`DISJ_k`)! -/
theorem comm_disj_iff {α : Type} (slot : α → Nat)
    (aF aI bF bI : Nat → α → α)
    (ha_pres : ∀ j p, slot (aF j p) = slot p)
    (haI_pres : ∀ j p, slot (aI j p) = slot p)
    (hb_pres : ∀ j p, slot (bF j p) = slot p)
    (hbI_pres : ∀ j p, slot (bI j p) = slot p)
    (ha_fix : ∀ j p, slot p ≠ j → aF j p = p)
    (haI_fix : ∀ j p, slot p ≠ j → aI j p = p)
    (hb_fix : ∀ j p, slot p ≠ j → bF j p = p)
    (hbI_fix : ∀ j p, slot p ≠ j → bI j p = p)
    (ha_inv : ∀ j p, aI j (aF j p) = p)
    (hb_inv : ∀ j p, bI j (bF j p) = p)
    (witness : Nat → α)
    (hw_slot : ∀ i, slot (witness i) = i)
    (hnoncomm : ∀ i, bI i (aI i (bF i (aF i (witness i)))) ≠ witness i)
    (x y : List Bool) (hlen : x.length = y.length) :
    (∀ p : α,
      applyMask bI y 0 (applyMask aI x 0 (applyMask bF y 0 (applyMask aF x 0 p))) = p)
    ↔ (∀ (i : Nat) (hx : i < x.length) (hy : i < y.length), !(x[i] && y[i]) = true) := by
  let commXY (p : α) := applyMask bI y 0 (applyMask aI x 0 (applyMask bF y 0 (applyMask aF x 0 p)))
  have hslot_out : ∀ gens (hpres : ∀ j p, slot (gens j p) = slot p) m off p,
      slot (applyMask gens m off p) = slot p := by
    intro gens hpres m off p
    induction m generalizing off p with
    | nil => rfl
    | cons b rest ih =>
      simp only [applyMask]
      rw [ih (off + 1)]
      cases b <;> simp [hpres]
  have happly_hi : ∀ gens (hfix : ∀ j p, slot p ≠ j → gens j p = p) m off p,
      off + m.length ≤ slot p → applyMask gens m off p = p := by
    intro gens hfix m off p hhi
    induction m generalizing off with
    | nil => rfl
    | cons b rest ih =>
      simp only [applyMask]
      have hne : slot p ≠ off := by simp at hhi; omega
      have hp' : (if b then gens off p else p) = p := by
        cases b
        · rfl
        · exact hfix off p hne
      rw [hp']
      exact ih (off + 1) (by simp at hhi; omega)
  constructor
  · intro hall i hx hy
    cases hxval : x[i] <;> cases hyval : y[i]
    · simp
    · simp
    · simp
    · exfalso
      have h1 := hall (witness i)
      have hs := hw_slot i
      have s1 : applyMask aF x 0 (witness i) = aF i (witness i) := by
        rw [applyMask_at_idx slot aF ha_pres ha_fix x 0 i (witness i) (by omega) hx]
        simp [hxval]
      have s2 : applyMask bF y 0 (aF i (witness i)) = bF i (aF i (witness i)) := by
        have hs2 : slot (aF i (witness i)) = 0 + i := by rw [ha_pres, hs]; omega
        rw [applyMask_at_idx slot bF hb_pres hb_fix y 0 i _ hs2 hy]
        simp [hyval]
      have s3 : applyMask aI x 0 (bF i (aF i (witness i))) = aI i (bF i (aF i (witness i))) := by
        have hs3 : slot (bF i (aF i (witness i))) = 0 + i := by rw [hb_pres, ha_pres, hs]; omega
        rw [applyMask_at_idx slot aI haI_pres haI_fix x 0 i _ hs3 hx]
        simp [hxval]
      have s4 : applyMask bI y 0 (aI i (bF i (aF i (witness i)))) = bI i (aI i (bF i (aF i (witness i)))) := by
        have hs4 : slot (aI i (bF i (aF i (witness i)))) = 0 + i := by
          rw [haI_pres, hb_pres, ha_pres, hs]; omega
        rw [applyMask_at_idx slot bI hbI_pres hbI_fix y 0 i _ hs4 hy]
        simp [hyval]
      rw [s1, s2, s3, s4] at h1
      exact hnoncomm i h1
  · intro hdisj p
    by_cases hlt : slot p < x.length
    · have hlt_y : slot p < y.length := by omega
      have s1 : applyMask aF x 0 p =
          if x[slot p] then aF (slot p) p else p := by
        rw [applyMask_at_idx slot aF ha_pres ha_fix x 0 (slot p) p (by omega) hlt, Nat.zero_add]
      have s2 : applyMask bF y 0 (applyMask aF x 0 p) =
          if y[slot p] then bF (slot p) (applyMask aF x 0 p) else applyMask aF x 0 p := by
        have hs2 : slot (applyMask aF x 0 p) = 0 + slot p := by
          rw [hslot_out aF ha_pres x 0 p]; omega
        rw [applyMask_at_idx slot bF hb_pres hb_fix y 0 (slot p) _ hs2 hlt_y, Nat.zero_add]
      have hdisj_i := hdisj (slot p) hlt hlt_y
      rw [s2, s1]
      cases hx_i : x[slot p] <;> cases hy_i : y[slot p]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have s3 : applyMask aI x 0 p = p := by
          rw [applyMask_at_idx slot aI haI_pres haI_fix x 0 (slot p) p (by omega) hlt, hx_i]
          rfl
        have s4 : applyMask bI y 0 p = p := by
          rw [applyMask_at_idx slot bI hbI_pres hbI_fix y 0 (slot p) p (by omega) hlt_y, hy_i]
          rfl
        rw [s3, s4]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hs_b : slot (bF (slot p) p) = 0 + slot p := by rw [hb_pres]; omega
        have s3 : applyMask aI x 0 (bF (slot p) p) = bF (slot p) p := by
          rw [applyMask_at_idx slot aI haI_pres haI_fix x 0 (slot p) _ hs_b hlt, hx_i]
          rfl
        have s4 : applyMask bI y 0 (bF (slot p) p) = bI (slot p) (bF (slot p) p) := by
          rw [applyMask_at_idx slot bI hbI_pres hbI_fix y 0 (slot p) _ hs_b hlt_y, hy_i, Nat.zero_add]
          rfl
        rw [s3, s4, hb_inv]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hs_a : slot (aF (slot p) p) = 0 + slot p := by rw [ha_pres]; omega
        have s3 : applyMask aI x 0 (aF (slot p) p) = aI (slot p) (aF (slot p) p) := by
          rw [applyMask_at_idx slot aI haI_pres haI_fix x 0 (slot p) _ hs_a hlt, hx_i, Nat.zero_add]
          rfl
        rw [s3, ha_inv]
        have s4 : applyMask bI y 0 p = p := by
          rw [applyMask_at_idx slot bI hbI_pres hbI_fix y 0 (slot p) p (by omega) hlt_y, hy_i]
          rfl
        exact s4
      · simp [hx_i, hy_i] at hdisj_i
    · have hge : 0 + x.length ≤ slot p := by omega
      have hge_y : 0 + y.length ≤ slot p := by omega
      rw [happly_hi aF ha_fix x 0 p hge, happly_hi bF hb_fix y 0 p hge_y,
          happly_hi aI haI_fix x 0 p hge, happly_hi bI hbI_fix y 0 p hge_y]

end CommDisj


end Wave3CommBounds
