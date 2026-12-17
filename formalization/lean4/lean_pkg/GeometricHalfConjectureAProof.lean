/-!
# Sprint 38 — Track 38H (`Candidate 101` / `s8s10-cdd101`):
# Boss 2 Theoretical Core — Geometric Half of Conjecture A (`Q_active_core = O(u)`)
# Under the Co-Generated Query Discipline

Standalone `Init`-only Lean `4.24.0` formalization (zero Mathlib, zero external
dependencies, zero custom postulates, 100% constructive).

Architecture:
  - **Part 0**: Constructive `dedup`, `imgCard`, `log2Nat`, and finite-set union bounds.
  - **Part 1**: Concrete `CatRope` AST, recursive local-`id` stripping `stripLocalId`,
    internal evaluation trace `activeCoresOf`, bilateral active splits `bilatSplitsOf`,
    and the **Anchor-Split Decomposition Theorem** proving that unary/inert wrappers
    contribute ZERO new active cores.
  - **Part 2**: Formalization of the **Co-Generated Query Discipline** (`CG-0` commit-bounded
    DAG size, `CG-1` commit-bounded top-level query budget, `CG-2` bounded/logarithmic
    bilateral-split cascade budget) and unconditional proofs for 4 progressively larger
    S8S10 fragments:
      - Fragment I   : Constant-Basepoint / Dualized `BetaQuery` (`Q_dual = O(n + u)`)
      - Fragment II  : Disjoint-Support & `k`-Bounded-Overlap Wrapper Cascades (`AltS1`)
      - Fragment III : Co-Generated Bounded-Depth & Log-Depth Bilateral-Split Nets
      - Fragment IV  : Amortized Commit-Charging Co-Generated Nets
  - **Part 3**: End-to-End Composition with Track 37I's 4-Component Word-RAM Potential
    Bound ⇒ Conjecture A (`O((n+u) log(n+u))` / `O((n+u) log²(n+u))`).
  - **Part 4**: Exact Two-Level Separation Against Unconstrained Pure-`F⁺`:
      - Barrier 1 (`AddSplitPureF`, Track 37K): satisfies `CG-2` (`B = 1`), violates `CG-1`!
      - Barrier 2 (`ChainedBilatPureF`, NEW!): satisfies `CG-1` (`|Q_top| = m² = O(u)`),
        violates `CG-2` (bilateral split depth `= m`), forcing `Q_tree_core ≥ m³ = Θ(u^{3/2})`!
  - **Part 5**: Unified Master Synthesis Theorem (`theorem_geometric_half_conjecture_a_master`).
-/

namespace S8S10.GeometricHalfConjectureA

/-! ============================================================================
    PART 0: Constructive Finite Image Cardinality (`dedup`, `imgCard`) & `log2Nat`
    ============================================================================ -/

section FiniteImage

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedup xs
      if x ∈ rest then rest else x :: rest

def imgCard {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) : Nat :=
  (dedup (xs.map f)).length

theorem mem_dedup_iff {α : Type} [DecidableEq α] (x : α) :
    ∀ xs : List α, x ∈ dedup xs ↔ x ∈ xs
  | [] => by simp [dedup]
  | y :: ys => by
      simp only [dedup]
      by_cases h : y ∈ dedup ys
      · rw [if_pos h]
        constructor
        · intro hx
          exact List.mem_cons_of_mem y ((mem_dedup_iff x ys).mp hx)
        · intro hx
          cases List.mem_cons.mp hx with
          | inl hxy => exact hxy ▸ h
          | inr hxs => exact (mem_dedup_iff x ys).mpr hxs
      · rw [if_neg h]
        constructor
        · intro hx
          cases List.mem_cons.mp hx with
          | inl hxy => exact hxy ▸ List.mem_cons_self
          | inr hxs => exact List.mem_cons_of_mem y ((mem_dedup_iff x ys).mp hxs)
        · intro hx
          cases List.mem_cons.mp hx with
          | inl hxy => exact hxy ▸ List.mem_cons_self
          | inr hxs => exact List.mem_cons_of_mem y ((mem_dedup_iff x ys).mpr hxs)

theorem nodup_dedup {α : Type} [DecidableEq α] : ∀ xs : List α, (dedup xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      simp only [dedup]
      by_cases h : x ∈ dedup xs
      · rw [if_pos h]
        exact nodup_dedup xs
      · rw [if_neg h]
        exact List.nodup_cons.mpr ⟨h, nodup_dedup xs⟩

theorem dedup_length_le {α : Type} [DecidableEq α] : ∀ xs : List α, (dedup xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      simp only [dedup]
      by_cases h : x ∈ dedup xs
      · rw [if_pos h]
        exact Nat.le_trans (dedup_length_le xs) (Nat.le_succ _)
      · rw [if_neg h]
        exact Nat.succ_le_succ (dedup_length_le xs)

theorem dedup_eq_self_of_nodup {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup → dedup xs = xs
  | [], _ => rfl
  | x :: xs, h => by
      have ⟨hnot, hxs⟩ := List.nodup_cons.mp h
      have ih := dedup_eq_self_of_nodup hxs
      simp only [dedup, ih, if_neg hnot]

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ a, a ∈ xs → a ∈ ys) → xs.length ≤ ys.length
  | [], ys, _, _ => Nat.zero_le ys.length
  | x :: xs, ys, hnd, hsub => by
      have ⟨hxnot, hxsnd⟩ := List.nodup_cons.mp hnd
      have hxys : x ∈ ys := hsub x List.mem_cons_self
      let ys' := ys.erase x
      have hlen : ys'.length + 1 = ys.length := by
        have h1 : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hxys
        have hpos : 0 < ys.length := List.length_pos_of_mem hxys
        change (ys.erase x).length + 1 = ys.length
        omega
      have hsub' : ∀ a, a ∈ xs → a ∈ ys' := by
        intro a ha
        have hne : a ≠ x := fun heq => hxnot (heq ▸ ha)
        have hay : a ∈ ys := hsub a (List.mem_cons_of_mem x ha)
        exact (List.mem_erase_of_ne hne).mpr hay
      have ih := nodup_length_le_of_subset hxsnd hsub'
      simp only [List.length_cons]
      omega

theorem imgCard_le_length {α β : Type} [DecidableEq β] (f : α → β) (xs : List α) :
    imgCard f xs ≤ xs.length := by
  unfold imgCard
  have h1 := dedup_length_le (xs.map f)
  rw [List.length_map] at h1
  exact h1

theorem imgCard_le_of_factors {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (f : α → γ) (g : α → β) (h : β → γ) (xs : List α)
    (hfac : ∀ x, x ∈ xs → f x = h (g x)) :
    imgCard f xs ≤ imgCard g xs := by
  unfold imgCard
  have hnd : (dedup (xs.map f)).Nodup := nodup_dedup _
  have hsub : ∀ c, c ∈ dedup (xs.map f) → c ∈ (dedup (xs.map g)).map h := by
    intro c hc
    have hc' : c ∈ xs.map f := (mem_dedup_iff c _).mp hc
    rcases List.mem_map.mp hc' with ⟨a, ha, rfl⟩
    rw [hfac a ha]
    refine List.mem_map.mpr ⟨g a, ?_, rfl⟩
    exact (mem_dedup_iff (g a) _).mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hle := nodup_length_le_of_subset hnd hsub
  rw [List.length_map] at hle
  exact hle

theorem imgCard_le_of_mem_bound {α β : Type} [DecidableEq β]
    (f : α → β) (xs : List α) (ys : List β)
    (hmem : ∀ x, x ∈ xs → f x ∈ ys) :
    imgCard f xs ≤ ys.length := by
  unfold imgCard
  have hnd : (dedup (xs.map f)).Nodup := nodup_dedup _
  have hsub : ∀ b, b ∈ dedup (xs.map f) → b ∈ ys := by
    intro b hb
    have hb' : b ∈ xs.map f := (mem_dedup_iff b _).mp hb
    rcases List.mem_map.mp hb' with ⟨a, ha, rfl⟩
    exact hmem a ha
  exact nodup_length_le_of_subset hnd hsub

theorem imgCard_ge_of_witness_subset {α β : Type} [DecidableEq β]
    (f : α → β) (xs : List α) (ws : List β)
    (hnd : ws.Nodup) (hsub : ∀ b, b ∈ ws → ∃ a, a ∈ xs ∧ f a = b) :
    ws.length ≤ imgCard f xs := by
  unfold imgCard
  refine nodup_length_le_of_subset hnd ?_
  intro b hb
  rcases hsub b hb with ⟨a, ha, rfl⟩
  exact (mem_dedup_iff (f a) _).mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)

theorem imgCard_eq_length_of_nodup_inj {α β : Type} [DecidableEq β]
    (f : α → β) (xs : List α) (hnd : xs.Nodup)
    (hinj : ∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y) :
    imgCard f xs = xs.length := by
  unfold imgCard
  have hmap : (xs.map f).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons a tl ih =>
        have ⟨hanot, htlnd⟩ := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨?_, ih htlnd (fun x y hx hy hxy =>
          hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hxy)⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
        have heq := hinj b a (List.mem_cons_of_mem a hb) List.mem_cons_self hba
        exact hanot (heq ▸ hb)
  rw [dedup_eq_self_of_nodup hmap, List.length_map]

theorem flatMap_length_le_mul {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (hbound : ∀ a, a ∈ xs → (f a).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hbound a List.mem_cons_self
      have h2 := ih (fun x hx => hbound x (List.mem_cons_of_mem a hx))
      have hmul : (tl.length + 1) * B = tl.length * B + B := Nat.succ_mul tl.length B
      omega

theorem nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
      rw [List.range_succ]
      refine List.nodup_append.mpr ⟨ih, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro a ha b hb
      rw [List.mem_range] at ha
      rw [List.mem_singleton] at hb
      omega

theorem nodup_product {α β : Type} (xs : List α) (ys : List β)
    (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap (fun a => ys.map (fun b => (a, b)))).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
      have ⟨hanot, htl⟩ := List.nodup_cons.mp hx
      simp only [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, ih htl, ?_⟩
      · clear ih htl hanot
        induction ys with
        | nil => exact List.nodup_nil
        | cons b bs ihy =>
            have ⟨hbnot, hbs⟩ := List.nodup_cons.mp hy
            refine List.nodup_cons.mpr ⟨?_, ihy hbs⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨b', hb', hpair⟩
            have hbb : b' = b := (Prod.mk.inj hpair).2
            exact hbnot (hbb ▸ hb')
      · intro p hp q hq heq
        subst heq
        rcases List.mem_map.mp hp with ⟨b, _, rfl⟩
        rcases List.mem_flatMap.mp hq with ⟨a', ha', hq'⟩
        rcases List.mem_map.mp hq' with ⟨b', _, hpair⟩
        have haa : a' = a := (Prod.mk.inj hpair).1
        exact hanot (haa ▸ ha')

theorem length_product {α β : Type} (xs : List α) (ys : List β) :
    (xs.flatMap (fun a => ys.map (fun b => (a, b)))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
      rw [Nat.succ_mul, Nat.add_comm]

theorem nodup_triple_aux (xs ys zs : List Nat)
    (hx : xs.Nodup) (hy : ys.Nodup) (hz : zs.Nodup) :
    (xs.flatMap fun a => ys.flatMap fun b => zs.map fun r => (a, b, r)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
      have ⟨hanot, htl⟩ := List.nodup_cons.mp hx
      simp only [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, ih htl, ?_⟩
      · clear ih htl hanot
        induction ys with
        | nil => exact List.nodup_nil
        | cons b btl ihy =>
            have ⟨hbnot, hbtl⟩ := List.nodup_cons.mp hy
            simp only [List.flatMap_cons]
            refine List.nodup_append.mpr ⟨?_, ihy hbtl, ?_⟩
            · clear ihy hbtl hbnot
              induction zs with
              | nil => exact List.nodup_nil
              | cons r rtl ihz =>
                  have ⟨hrnot, hrtl⟩ := List.nodup_cons.mp hz
                  refine List.nodup_cons.mpr ⟨?_, ihz hrtl⟩
                  intro hmem
                  rcases List.mem_map.mp hmem with ⟨r', hr', hpair⟩
                  have hrr : r' = r := by simp only [Prod.mk.injEq] at hpair; exact hpair.2.2
                  exact hrnot (hrr ▸ hr')
            · intro x hx' y hy' heq
              subst heq
              rcases List.mem_map.mp hx' with ⟨r, _, rfl⟩
              rcases List.mem_flatMap.mp hy' with ⟨b', hb', hy''⟩
              rcases List.mem_map.mp hy'' with ⟨r', _, hpair⟩
              have hbb : b' = b := by simp only [Prod.mk.injEq] at hpair; exact hpair.2.1
              exact hbnot (hbb ▸ hb')
      · intro x hx' y hy' heq
        subst heq
        rcases List.mem_flatMap.mp hx' with ⟨b, _, hx''⟩
        rcases List.mem_map.mp hx'' with ⟨r, _, rfl⟩
        rcases List.mem_flatMap.mp hy' with ⟨a', ha', hy''⟩
        rcases List.mem_flatMap.mp hy'' with ⟨b', _, hy'''⟩
        rcases List.mem_map.mp hy''' with ⟨r', _, hpair⟩
        have haa : a' = a := by simp only [Prod.mk.injEq] at hpair; exact hpair.1
        exact hanot (haa ▸ ha')

def tripleGrid (m : Nat) : List (Nat × Nat × Nat) :=
  (List.range m).flatMap fun a =>
    (List.range m).flatMap fun b =>
      (List.range m).map fun r => (a, b, r)

theorem nodup_tripleGrid (m : Nat) : (tripleGrid m).Nodup :=
  nodup_triple_aux (List.range m) (List.range m) (List.range m)
    (nodup_range m) (nodup_range m) (nodup_range m)

theorem length_tripleGrid (m : Nat) : (tripleGrid m).length = m * m * m := by
  unfold tripleGrid
  have h1 : ∀ a : Nat, ((List.range m).flatMap fun b => (List.range m).map fun r => (a, b, r)).length = m * m := by
    intro a
    have aux : ∀ (bs rs : List Nat),
        (bs.flatMap fun b => rs.map fun r => (a, b, r)).length = bs.length * rs.length := by
      intro bs rs
      induction bs with
      | nil => simp
      | cons b tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
          rw [Nat.succ_mul, Nat.add_comm]
    rw [aux, List.length_range]
  have aux2 : ∀ (xs : List Nat),
      (xs.flatMap fun a => (List.range m).flatMap fun b => (List.range m).map fun r => (a, b, r)).length =
      xs.length * (m * m) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a tl ih =>
        simp only [List.flatMap_cons, List.length_append, h1 a, ih, List.length_cons]
        rw [Nat.succ_mul, Nat.add_comm]
  rw [aux2, List.length_range, Nat.mul_assoc]

theorem mem_tripleGrid_iff (m a b r : Nat) :
    (a, b, r) ∈ tripleGrid m ↔ a < m ∧ b < m ∧ r < m := by
  unfold tripleGrid
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', r', hr', rfl, rfl, rfl⟩
    exact ⟨ha', hb', hr'⟩
  · rintro ⟨ha, hb, hr⟩
    exact ⟨a, ha, b, hb, r, hr, rfl, rfl, rfl⟩

def pairGrid (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun a => (List.range m).map fun r => (a, r)

theorem length_pairGrid (m : Nat) : (pairGrid m).length = m * m := by
  unfold pairGrid
  rw [length_product, List.length_range]

theorem mem_pairGrid_iff (m a r : Nat) :
    (a, r) ∈ pairGrid m ↔ a < m ∧ r < m := by
  unfold pairGrid
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', r', hr', rfl, rfl⟩
    exact ⟨ha', hr'⟩
  · rintro ⟨ha, hr⟩
    exact ⟨a, ha, r, hr, rfl, rfl⟩

def log2Nat (n : Nat) : Nat :=
  if _h : n < 2 then 0
  else 1 + log2Nat (n / 2)
termination_by n
decreasing_by omega

theorem log2Nat_zero : log2Nat 0 = 0 := by unfold log2Nat; rfl
theorem log2Nat_one : log2Nat 1 = 0 := by unfold log2Nat; rfl

end FiniteImage

/-! ============================================================================
    PART 1: Concrete `CatRope` AST, `stripLocalId`, & Anchor-Split Decomposition
    ============================================================================ -/

section CatRopeAndAnchorSplit

inductive CatRope where
  | id   : CatRope
  | leaf : Nat → Nat → Int → CatRope   -- (leafId, activeSlot, deltaSlope)
  | cat  : CatRope → CatRope → CatRope
  deriving DecidableEq

/-- Local log-slope action of a `CatRope` at query slot `r`. -/
def evalSlope (r : Nat) : CatRope → Int
  | .id => 0
  | .leaf _ slot dk => if slot = r then dk else 0
  | .cat u1 u2 => evalSlope r u1 + evalSlope r u2

/-- Exact recursive local-`id` stabilizer-wrapper stripper (`DyadPrefix37` / `Q_tree_core`). -/
def stripLocalId (r : Nat) : CatRope → CatRope
  | .id => .id
  | .leaf lid slot dk =>
      if slot = r ∧ dk ≠ 0 then .leaf lid slot dk else .id
  | .cat u1 u2 =>
      let c1 := stripLocalId r u1
      let c2 := stripLocalId r u2
      match c1, c2 with
      | .id, c => c
      | c, .id => c
      | a, b   =>
          if evalSlope r a + evalSlope r b = 0 then .id else .cat a b

theorem stripLocalId_sound (r : Nat) :
    ∀ t : CatRope, evalSlope r (stripLocalId r t) = evalSlope r t
  | .id => rfl
  | .leaf lid slot dk => by
      simp only [stripLocalId, evalSlope]
      by_cases hs : slot = r
      · subst hs
        by_cases hk : dk = 0
        · simp [hk, evalSlope]
        · simp [hk, evalSlope]
      · simp [hs, evalSlope]
  | .cat u1 u2 => by
      have ih1 := stripLocalId_sound r u1
      have ih2 := stripLocalId_sound r u2
      simp only [stripLocalId]
      have hcomb : ∀ a b : CatRope,
          evalSlope r (match a, b with
            | .id, c => c
            | c, .id => c
            | x, y => if evalSlope r x + evalSlope r y = 0 then .id else .cat x y) =
          evalSlope r a + evalSlope r b := by
        intro a b
        cases a with
        | id => simp [evalSlope]
        | leaf lid1 s1 dk1 =>
            cases b with
            | id => simp [evalSlope]
            | leaf lid2 s2 dk2 =>
                dsimp only
                by_cases h0 : evalSlope r (.leaf lid1 s1 dk1) + evalSlope r (.leaf lid2 s2 dk2) = 0
                · rw [if_pos h0, h0]; rfl
                · rw [if_neg h0]; rfl
            | cat x2 y2 =>
                dsimp only
                by_cases h0 : evalSlope r (.leaf lid1 s1 dk1) + evalSlope r (.cat x2 y2) = 0
                · rw [if_pos h0, h0]; rfl
                · rw [if_neg h0]; rfl
        | cat x1 y1 =>
            cases b with
            | id => simp [evalSlope]
            | leaf lid2 s2 dk2 =>
                dsimp only
                by_cases h0 : evalSlope r (.cat x1 y1) + evalSlope r (.leaf lid2 s2 dk2) = 0
                · rw [if_pos h0, h0]; rfl
                · rw [if_neg h0]; rfl
            | cat x2 y2 =>
                dsimp only
                by_cases h0 : evalSlope r (.cat x1 y1) + evalSlope r (.cat x2 y2) = 0
                · rw [if_pos h0, h0]; rfl
                · rw [if_neg h0]; rfl
      rw [hcomb, ih1, ih2]
      rfl

theorem stripLocalId_inert_left (r : Nat) (W H : CatRope)
    (hW : stripLocalId r W = .id) :
    stripLocalId r (.cat W H) = stripLocalId r H := by
  simp [stripLocalId, hW]

theorem stripLocalId_inert_right (r : Nat) (H W : CatRope)
    (hW : stripLocalId r W = .id) :
    stripLocalId r (.cat H W) = stripLocalId r H := by
  simp only [stripLocalId, hW]
  cases stripLocalId r H <;> rfl

theorem stripLocalId_bilateral_eq (r : Nat) (u1 u2 : CatRope)
    (h1 : stripLocalId r u1 ≠ .id)
    (h2 : stripLocalId r u2 ≠ .id)
    (hsum : evalSlope r (stripLocalId r u1) + evalSlope r (stripLocalId r u2) ≠ 0) :
    stripLocalId r (.cat u1 u2) = .cat (stripLocalId r u1) (stripLocalId r u2) := by
  simp only [stripLocalId]
  cases hc1 : stripLocalId r u1 with
  | id => exact False.elim (h1 hc1)
  | leaf lid1 s1 dk1 =>
      rw [hc1] at hsum
      cases hc2 : stripLocalId r u2 with
      | id => exact False.elim (h2 hc2)
      | leaf lid2 s2 dk2 =>
          rw [hc2] at hsum
          simp [hsum]
      | cat a2 b2 =>
          rw [hc2] at hsum
          simp [hsum]
  | cat a1 b1 =>
      rw [hc1] at hsum
      cases hc2 : stripLocalId r u2 with
      | id => exact False.elim (h2 hc2)
      | leaf lid2 s2 dk2 =>
          rw [hc2] at hsum
          simp [hsum]
      | cat a2 b2 =>
          rw [hc2] at hsum
          simp [hsum]

/-- Predicate: `w` is a leaf node. -/
def isLeaf : CatRope → Bool
  | .leaf _ _ _ => true
  | _ => false

/-- Predicate: `w` is a `cat` node. -/
def isCat : CatRope → Bool
  | .cat _ _ => true
  | _ => false

/-- Predicate: `w` is a **bilateral active split** at slot `r` — i.e., `w = cat u1 u2`
    where BOTH children act non-trivially at `r` and their slopes do not cancel. -/
def isBilateralSplit (r : Nat) : CatRope → Bool
  | .cat u1 u2 =>
      let c1 := stripLocalId r u1
      let c2 := stripLocalId r u2
      decide (c1 ≠ .id ∧ c2 ≠ .id ∧ evalSlope r c1 + evalSlope r c2 ≠ 0)
  | _ => false

/-- All sub-ropes (nodes) reachable inside a `CatRope` AST. -/
def subRopes : CatRope → List CatRope
  | .id => [.id]
  | .leaf lid slot dk => [.leaf lid slot dk]
  | .cat u1 u2 => .cat u1 u2 :: (subRopes u1 ++ subRopes u2)

theorem self_mem_subRopes : ∀ t : CatRope, t ∈ subRopes t
  | .id => List.mem_cons_self
  | .leaf _ _ _ => List.mem_cons_self
  | .cat _ _ => List.mem_cons_self

/-- All bilateral active splits encountered when evaluating `stripLocalId r t`. -/
def bilatSplitsOf (r : Nat) : CatRope → List CatRope
  | .id => []
  | .leaf _ _ _ => []
  | .cat u1 u2 =>
      let here := if isBilateralSplit r (.cat u1 u2) then [.cat u1 u2] else []
      here ++ bilatSplitsOf r u1 ++ bilatSplitsOf r u2

/-- All `(subnode, r)` evaluation events triggered by a single top-level query `(t, r)`. -/
def evalEventsOf (t : CatRope) (r : Nat) : List (CatRope × Nat) :=
  (subRopes t).map fun w => (w, r)

/-- **Anchor-Split Decomposition Theorem (`[机证]`):**
    For EVERY query slot `r` and EVERY `CatRope` `t`, its active core `stripLocalId r t`
    is ALWAYS either:
      1. `.id`, OR
      2. a leaf node `.leaf lid r dk ∈ subRopes t`, OR
      3. anchored at a **bilateral active split** `w ∈ bilatSplitsOf r t`
         (`isBilateralSplit r w = true ∧ stripLocalId r t = stripLocalId r w`).
    In particular, unary / inert-wrapper `cat` nodes contribute **ZERO** new active cores! -/
theorem theorem_anchor_split_decomposition (r : Nat) :
    ∀ t : CatRope,
      stripLocalId r t = .id ∨
      (∃ lid dk, .leaf lid r dk ∈ subRopes t ∧ stripLocalId r t = .leaf lid r dk) ∨
      (∃ w, w ∈ bilatSplitsOf r t ∧ isBilateralSplit r w = true ∧ stripLocalId r t = stripLocalId r w)
  | .id => Or.inl rfl
  | .leaf lid slot dk => by
      simp only [stripLocalId]
      by_cases hcond : slot = r ∧ dk ≠ 0
      · rcases hcond with ⟨rfl, hdk⟩
        rw [if_pos ⟨rfl, hdk⟩]
        exact Or.inr (Or.inl ⟨lid, dk, List.mem_cons_self, rfl⟩)
      · rw [if_neg hcond]
        exact Or.inl rfl
  | .cat u1 u2 => by
      have ih1 := theorem_anchor_split_decomposition r u1
      have ih2 := theorem_anchor_split_decomposition r u2
      by_cases h1 : stripLocalId r u1 = .id
      · rw [stripLocalId_inert_left r u1 u2 h1]
        rcases ih2 with h2id | ⟨lid, dk, hmem, heq⟩ | ⟨w, hw, hbs, heq⟩
        · exact Or.inl h2id
        · exact Or.inr (Or.inl ⟨lid, dk,
            List.mem_cons_of_mem _ (List.mem_append_right _ hmem), heq⟩)
        · exact Or.inr (Or.inr ⟨w,
            List.mem_append_right _ hw, hbs, heq⟩)
      · by_cases h2 : stripLocalId r u2 = .id
        · rw [stripLocalId_inert_right r u1 u2 h2]
          rcases ih1 with h1id | ⟨lid, dk, hmem, heq⟩ | ⟨w, hw, hbs, heq⟩
          · exact Or.inl h1id
          · exact Or.inr (Or.inl ⟨lid, dk,
              List.mem_cons_of_mem _ (List.mem_append_left _ hmem), heq⟩)
          · exact Or.inr (Or.inr ⟨w,
              List.mem_append_left _ (List.mem_append_right _ hw), hbs, heq⟩)
        · by_cases hsum : evalSlope r (stripLocalId r u1) + evalSlope r (stripLocalId r u2) = 0
          · refine Or.inl ?_
            simp only [stripLocalId]
            cases hc1 : stripLocalId r u1 with
            | id => exact False.elim (h1 hc1)
            | leaf _ _ _ =>
                rw [hc1] at hsum
                cases hc2 : stripLocalId r u2 with
                | id => exact False.elim (h2 hc2)
                | leaf _ _ _ => rw [hc2] at hsum; simp [hsum]
                | cat _ _ => rw [hc2] at hsum; simp [hsum]
            | cat _ _ =>
                rw [hc1] at hsum
                cases hc2 : stripLocalId r u2 with
                | id => exact False.elim (h2 hc2)
                | leaf _ _ _ => rw [hc2] at hsum; simp [hsum]
                | cat _ _ => rw [hc2] at hsum; simp [hsum]
          · have hbs : isBilateralSplit r (.cat u1 u2) = true := by
              simp [isBilateralSplit, h1, h2, hsum]
            refine Or.inr (Or.inr ⟨.cat u1 u2, ?_, hbs, rfl⟩)
            simp [bilatSplitsOf, hbs]

/-- Monotonicity of `subRopes`: sub-ropes of a sub-rope are sub-ropes. -/
theorem subRopes_trans : ∀ {t w x : CatRope}, w ∈ subRopes t → x ∈ subRopes w → x ∈ subRopes t
  | .id, w, x, hw, hx => by
      simp only [subRopes, List.mem_singleton] at hw
      subst hw; exact hx
  | .leaf _ _ _, w, x, hw, hx => by
      simp only [subRopes, List.mem_singleton] at hw
      subst hw; exact hx
  | .cat u1 u2, w, x, hw, hx => by
      simp only [subRopes, List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | h1 | h2
      · exact hx
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (subRopes_trans h1 hx))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (subRopes_trans h2 hx))

/-- Monotonicity of `bilatSplitsOf`: bilateral splits of a sub-rope are bilateral splits of the parent. -/
theorem bilatSplitsOf_subRope (r : Nat) :
    ∀ {t w x : CatRope}, w ∈ subRopes t → x ∈ bilatSplitsOf r w → x ∈ bilatSplitsOf r t
  | .id, w, x, hw, hx => by
      simp only [subRopes, List.mem_singleton] at hw
      subst hw; exact hx
  | .leaf _ _ _, w, x, hw, hx => by
      simp only [subRopes, List.mem_singleton] at hw
      subst hw; exact hx
  | .cat u1 u2, w, x, hw, hx => by
      simp only [subRopes, List.mem_cons, List.mem_append] at hw
      rcases hw with rfl | h1 | h2
      · exact hx
      · exact List.mem_append_left _ (List.mem_append_right _ (bilatSplitsOf_subRope r h1 hx))
      · exact List.mem_append_right _ (bilatSplitsOf_subRope r h2 hx)

theorem bilatSplitsOf_mem_subRopes (r : Nat) :
    ∀ {t w : CatRope}, w ∈ bilatSplitsOf r t → w ∈ subRopes t
  | .id, _, hw => by simp [bilatSplitsOf] at hw
  | .leaf _ _ _, _, hw => by simp [bilatSplitsOf] at hw
  | .cat u1 u2, w, hw => by
      simp only [bilatSplitsOf, List.mem_append] at hw
      rcases hw with (hhere | h1) | h2
      · by_cases hbs : isBilateralSplit r (.cat u1 u2) = true
        · rw [if_pos hbs] at hhere
          simp only [List.mem_singleton] at hhere
          subst hhere; exact List.mem_cons_self
        · rw [if_neg hbs] at hhere
          exact False.elim (List.not_mem_nil hhere)
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (bilatSplitsOf_mem_subRopes r h1))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (bilatSplitsOf_mem_subRopes r h2))

theorem bilatSplitsOf_isBilateral (r : Nat) :
    ∀ {t w : CatRope}, w ∈ bilatSplitsOf r t → isBilateralSplit r w = true
  | .id, _, hw => by simp [bilatSplitsOf] at hw
  | .leaf _ _ _, _, hw => by simp [bilatSplitsOf] at hw
  | .cat u1 u2, w, hw => by
      simp only [bilatSplitsOf, List.mem_append] at hw
      rcases hw with (hhere | h1) | h2
      · by_cases hbs : isBilateralSplit r (.cat u1 u2) = true
        · rw [if_pos hbs] at hhere
          simp only [List.mem_singleton] at hhere
          subst hhere; exact hbs
        · rw [if_neg hbs] at hhere
          exact False.elim (List.not_mem_nil hhere)
      · exact bilatSplitsOf_isBilateral r h1
      · exact bilatSplitsOf_isBilateral r h2

end CatRopeAndAnchorSplit

/-! ============================================================================
    PART 2: Co-Generated Query Discipline & 4 Progressive Fragment Theorems
    ============================================================================ -/

section CoGeneratedDiscipline

/-- Tree-core covering number `Q_tree_core` of any query event list `(node, slot)`. -/
def Q_tree_core_of (evts : List (CatRope × Nat)) : Nat :=
  imgCard (fun e => stripLocalId e.2 e.1) evts

/-- Associative active-core covering number `Q_active_core` induced by any sound quotient
    `assocNorm : CatRope → β` that factors through `stripLocalId`. -/
def Q_active_core_of {β : Type} [DecidableEq β] (assocNorm : CatRope → β)
    (evts : List (CatRope × Nat)) : Nat :=
  imgCard (fun e => assocNorm (stripLocalId e.2 e.1)) evts

theorem Q_active_core_le_Q_tree_core {β : Type} [DecidableEq β]
    (assocNorm : CatRope → β) (evts : List (CatRope × Nat)) :
    Q_active_core_of assocNorm evts ≤ Q_tree_core_of evts :=
  imgCard_le_of_factors _ _ assocNorm evts (fun _ _ => rfl)

/-- An S8S10 DAG trace recording:
    - `nInit` (`n`): initial net size;
    - `uCommits` (`u`): structural commits;
    - `dagNodes` (`V`): finite list of rope DAG nodes (closed under sub-ropes);
    - `topQueries`: top-level `PairQuery`/`BetaQuery` calls `(v, r)`;
    - `events`: all evaluated `(node, slot)` events (including internal recursive sub-queries). -/
structure S8S10Trace where
  nInit      : Nat
  uCommits   : Nat
  dagNodes   : List CatRope
  topQueries : List (CatRope × Nat)
  events     : List (CatRope × Nat)
  hClosed    : ∀ t, t ∈ dagNodes → ∀ w, w ∈ subRopes t → w ∈ dagNodes
  hEvInDag   : ∀ e, e ∈ events → e.1 ∈ dagNodes

/-- Leaf nodes in the DAG (`V_leaf`). -/
def leafNodesOf (dag : List CatRope) : List CatRope :=
  dag.filter isLeaf

/-- `cat` nodes in the DAG (`V_cat`). -/
def catNodesOf (dag : List CatRope) : List CatRope :=
  dag.filter isCat

theorem leaf_plus_cat_le_dag (dag : List CatRope) :
    (leafNodesOf dag).length + (catNodesOf dag).length ≤ dag.length := by
  induction dag with
  | nil => simp [leafNodesOf, catNodesOf]
  | cons x tl ih =>
      cases x with
      | id =>
          simp [leafNodesOf, catNodesOf, isLeaf, isCat] at ih ⊢
          omega
      | leaf _ _ _ =>
          simp [leafNodesOf, catNodesOf, isLeaf, isCat] at ih ⊢
          omega
      | cat _ _ =>
          simp [leafNodesOf, catNodesOf, isLeaf, isCat] at ih ⊢
          omega

/-- **Fragment I (`[机证]` — Unconditional Single/Constant-Basepoint & `BetaQuery` Closure):**
    If every event `(v, r)` in a trace queries only a constant set of canonical basepoints
    `basePts` of size `K` (e.g., `K = 1` for dualized `BetaQuery(o)` in Track 37I),
    then `Q_tree_core ≤ dagNodes.length * K`!
    Under Commit-Bounded DAG Size (`CG-0`: `|V| ≤ n + kNode * u`), this proves
    **`Q_dual = O(n + u)` unconditionally for ALL nets (even unconstrained Pure-`F⁺`)**! -/
theorem theorem_fragment1_constant_basepoint_Qdual
    (T : S8S10Trace) (basePts : List Nat)
    (hPts : ∀ e, e ∈ T.events → e.2 ∈ basePts) :
    Q_tree_core_of T.events ≤ T.dagNodes.length * basePts.length := by
  let pool : List CatRope :=
    T.dagNodes.flatMap fun w => basePts.map fun r => stripLocalId r w
  have hlen : pool.length = T.dagNodes.length * basePts.length := by
    have haux : ∀ (ws : List CatRope) (rs : List Nat),
        (ws.flatMap fun w => rs.map fun r => stripLocalId r w).length = ws.length * rs.length := by
      intro ws rs
      induction ws with
      | nil => simp
      | cons w tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
          rw [Nat.succ_mul, Nat.add_comm]
    exact haux T.dagNodes basePts
  rw [← hlen]
  refine imgCard_le_of_mem_bound _ _ pool ?_
  intro e he
  refine List.mem_flatMap.mpr ⟨e.1, T.hEvInDag e he, ?_⟩
  exact List.mem_map.mpr ⟨e.2, hPts e he, rfl⟩

/-- **Fragment II (`[机证]` — Disjoint-Support & `B`-Bounded-Overlap Wrapper Cascades):**
    Suppose every `cat` node `w ∈ V_cat` has at most `B` distinct queried slots in `T.events`
    at which `w` is a bilateral active split (`bilatSlots w` has length `≤ B`).
    (In particular, `B = 0` for disjoint-support wrapper cascades like `AltB68B0101_S1`!)
    Then:
      `Q_tree_core ≤ 1 + |V_leaf| + B * |V_cat| ≤ 1 + max(1, B) * |V| = O(n + u)`! -/
theorem theorem_fragment2_bounded_overlap_cascades
    (T : S8S10Trace) (B : Nat)
    (bilatSlots : CatRope → List Nat)
    (hBilatCov : ∀ w r, w ∈ catNodesOf T.dagNodes →
      isBilateralSplit r w = true →
      (∃ e, e ∈ T.events ∧ w ∈ subRopes e.1 ∧ e.2 = r) →
      r ∈ bilatSlots w)
    (hBilatBound : ∀ w, w ∈ catNodesOf T.dagNodes → (bilatSlots w).length ≤ B) :
    Q_tree_core_of T.events ≤ 1 + (leafNodesOf T.dagNodes).length + (catNodesOf T.dagNodes).length * B := by
  let bilatPool : List CatRope :=
    (catNodesOf T.dagNodes).flatMap fun w => (bilatSlots w).map fun r => stripLocalId r w
  let pool : List CatRope := .id :: (leafNodesOf T.dagNodes ++ bilatPool)
  have hmem : ∀ e, e ∈ T.events → stripLocalId e.2 e.1 ∈ pool := by
    intro e he
    rcases theorem_anchor_split_decomposition e.2 e.1 with hid | ⟨lid, dk, hleafSub, heq⟩ | ⟨w, hwSplit, hbs, heq⟩
    · rw [hid]; exact List.mem_cons_self
    · rw [heq]
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      have hdag : .leaf lid e.2 dk ∈ T.dagNodes := T.hClosed e.1 (T.hEvInDag e he) _ hleafSub
      exact List.mem_filter.mpr ⟨hdag, rfl⟩
    · rw [heq]
      refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      have hwSub : w ∈ subRopes e.1 := bilatSplitsOf_mem_subRopes e.2 hwSplit
      have hwDag : w ∈ T.dagNodes := T.hClosed e.1 (T.hEvInDag e he) w hwSub
      have hwCat : isCat w = true := by
        cases w with
        | id => simp [isBilateralSplit] at hbs
        | leaf _ _ _ => simp [isBilateralSplit] at hbs
        | cat _ _ => rfl
      have hwInCat : w ∈ catNodesOf T.dagNodes := List.mem_filter.mpr ⟨hwDag, hwCat⟩
      have hrIn : e.2 ∈ bilatSlots w := hBilatCov w e.2 hwInCat hbs ⟨e, he, hwSub, rfl⟩
      refine List.mem_flatMap.mpr ⟨w, hwInCat, ?_⟩
      exact List.mem_map.mpr ⟨e.2, hrIn, rfl⟩
  have h1 : Q_tree_core_of T.events ≤ pool.length :=
    imgCard_le_of_mem_bound _ _ pool hmem
  have hbilatLen : bilatPool.length ≤ (catNodesOf T.dagNodes).length * B := by
    refine flatMap_length_le_mul (catNodesOf T.dagNodes) _ B ?_
    intro w hw
    rw [List.length_map]
    exact hBilatBound w hw
  have hpoolLen : pool.length = 1 + (leafNodesOf T.dagNodes).length + bilatPool.length := by
    simp only [pool, List.length_cons, List.length_append]
    omega
  omega

/-- Corollary for `B = 0` (Disjoint-Support Wrapper Cascades): ZERO `cat` nodes contribute! -/
theorem theorem_fragment2_disjoint_support_zero_cat
    (T : S8S10Trace)
    (hNoBilat : ∀ e, e ∈ T.events → ∀ w, w ∈ subRopes e.1 → isBilateralSplit e.2 w = false) :
    Q_tree_core_of T.events ≤ 1 + (leafNodesOf T.dagNodes).length := by
  have h := theorem_fragment2_bounded_overlap_cascades T 0 (fun _ => [])
    (by
      intro w r _ hbs ⟨e, he, hwSub, hrEq⟩
      subst hrEq
      have hf := hNoBilat e he w hwSub
      rw [hf] at hbs
      cases hbs)
    (fun _ _ => Nat.le_refl 0)
  omega

/-- The expanded internal + top-level query trace generated by evaluating every top-level
    query `(v, r) ∈ topQueries` down through all its sub-ropes. -/
def expandTopQueries (topQueries : List (CatRope × Nat)) : List (CatRope × Nat) :=
  topQueries.flatMap fun q => evalEventsOf q.1 q.2

/-- **Co-Generated Query Discipline (`[机证]` — Fragment III, General Top-Level Budget):**
    Given ANY S8S10 trace whose events are generated by `expandTopQueries T.topQueries`,
    if:
      - **Axiom CG-0 (Commit-Bounded DAG):** `|V| ≤ n + kNode * u`
      - **Axiom CG-1 (Commit-Bounded Top-Level Queries):** `|Q_top| ≤ kQ * (n + u)`
      - **Axiom CG-2 (Per-Query Bilateral-Split Budget `B`):** Every top-level query
        `(v, r) ∈ topQueries` encounters at most `B` bilateral active splits (`(bilatSplitsOf r v).length ≤ B`),
    then EVERY active core in the ENTIRE expanded trace (top-level + all internal recursive queries!)
    belongs to `{.id} ∪ V_leaf ∪ ⋃_{(v,r) ∈ Q_top} strip(r, bilatSplitsOf r v)`, proving:
      `Q_tree_core ≤ 1 + |V_leaf| + |Q_top| * B ≤ 1 + (n + kNode * u) + kQ * (n + u) * B`! -/
theorem theorem_fragment3_cogen_master_bound
    (T : S8S10Trace) (B : Nat)
    (hExpand : ∀ e, e ∈ T.events → ∃ q, q ∈ T.topQueries ∧ e.1 ∈ subRopes q.1 ∧ e.2 = q.2)
    (hCG2 : ∀ q, q ∈ T.topQueries → (bilatSplitsOf q.2 q.1).length ≤ B) :
    Q_tree_core_of T.events ≤ 1 + (leafNodesOf T.dagNodes).length + T.topQueries.length * B := by
  let splitPool : List CatRope :=
    T.topQueries.flatMap fun q => (bilatSplitsOf q.2 q.1).map fun w => stripLocalId q.2 w
  let pool : List CatRope := .id :: (leafNodesOf T.dagNodes ++ splitPool)
  have hmem : ∀ e, e ∈ T.events → stripLocalId e.2 e.1 ∈ pool := by
    intro e he
    rcases theorem_anchor_split_decomposition e.2 e.1 with hid | ⟨lid, dk, hleafSub, heq⟩ | ⟨w, hwSplit, _, heq⟩
    · rw [hid]; exact List.mem_cons_self
    · rw [heq]
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      have hdag : .leaf lid e.2 dk ∈ T.dagNodes := T.hClosed e.1 (T.hEvInDag e he) _ hleafSub
      exact List.mem_filter.mpr ⟨hdag, rfl⟩
    · rw [heq]
      refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      rcases hExpand e he with ⟨q, hqTop, heSub, hrEq⟩
      have hwInQ : w ∈ bilatSplitsOf q.2 q.1 := by
        rw [← hrEq]
        exact bilatSplitsOf_subRope e.2 heSub hwSplit
      refine List.mem_flatMap.mpr ⟨q, hqTop, ?_⟩
      rw [hrEq]
      exact List.mem_map.mpr ⟨w, hwInQ, rfl⟩
  have h1 : Q_tree_core_of T.events ≤ pool.length :=
    imgCard_le_of_mem_bound _ _ pool hmem
  have hsplitLen : splitPool.length ≤ T.topQueries.length * B := by
    refine flatMap_length_le_mul T.topQueries _ B ?_
    intro q hq
    rw [List.length_map]
    exact hCG2 q hq
  have hpoolLen : pool.length = 1 + (leafNodesOf T.dagNodes).length + splitPool.length := by
    simp only [pool, List.length_cons, List.length_append]
    omega
  omega

/-- **Fragment III-A (`[机证]` — Linear Co-Generated Query Discipline ⇒ `Q_active_core = O(n + u)`):** -/
theorem theorem_fragment3_cogen_linear
    (T : S8S10Trace) (kNode kQ B : Nat)
    (hCG0 : T.dagNodes.length ≤ T.nInit + kNode * T.uCommits)
    (hCG1 : T.topQueries.length ≤ kQ * (T.nInit + T.uCommits))
    (hExpand : ∀ e, e ∈ T.events → ∃ q, q ∈ T.topQueries ∧ e.1 ∈ subRopes q.1 ∧ e.2 = q.2)
    (hCG2 : ∀ q, q ∈ T.topQueries → (bilatSplitsOf q.2 q.1).length ≤ B) :
    Q_tree_core_of T.events ≤
      1 + (T.nInit + kNode * T.uCommits) + kQ * B * (T.nInit + T.uCommits) := by
  have h1 := theorem_fragment3_cogen_master_bound T B hExpand hCG2
  have hleaf : (leafNodesOf T.dagNodes).length ≤ T.dagNodes.length := by
    have := leaf_plus_cat_le_dag T.dagNodes; omega
  have hmul : T.topQueries.length * B ≤ kQ * B * (T.nInit + T.uCommits) := by
    calc T.topQueries.length * B
        ≤ (kQ * (T.nInit + T.uCommits)) * B := Nat.mul_le_mul_right B hCG1
      _ = kQ * ((T.nInit + T.uCommits) * B) := Nat.mul_assoc _ _ _
      _ = kQ * (B * (T.nInit + T.uCommits)) := by rw [Nat.mul_comm (T.nInit + T.uCommits) B]
      _ = kQ * B * (T.nInit + T.uCommits)   := (Nat.mul_assoc _ _ _).symm
  omega

/-- **Fragment III-B (`[机证]` — Logarithmic-Depth Co-Generated Discipline ⇒ `Q_active_core = O((n + u) log(n + u))`):** -/
theorem theorem_fragment3_cogen_log
    (T : S8S10Trace) (kNode kQ B : Nat)
    (hCG0 : T.dagNodes.length ≤ T.nInit + kNode * T.uCommits)
    (hCG1 : T.topQueries.length ≤ kQ * (T.nInit + T.uCommits))
    (hExpand : ∀ e, e ∈ T.events → ∃ q, q ∈ T.topQueries ∧ e.1 ∈ subRopes q.1 ∧ e.2 = q.2)
    (hCG2Log : ∀ q, q ∈ T.topQueries →
      (bilatSplitsOf q.2 q.1).length ≤ B * (log2Nat (T.nInit + T.uCommits + 2) + 1)) :
    Q_tree_core_of T.events ≤
      1 + (T.nInit + kNode * T.uCommits) +
      kQ * B * (T.nInit + T.uCommits) * (log2Nat (T.nInit + T.uCommits + 2) + 1) := by
  let L := log2Nat (T.nInit + T.uCommits + 2) + 1
  have h1 := theorem_fragment3_cogen_master_bound T (B * L) hExpand hCG2Log
  have hleaf : (leafNodesOf T.dagNodes).length ≤ T.dagNodes.length := by
    have := leaf_plus_cat_le_dag T.dagNodes; omega
  have hmul : T.topQueries.length * (B * L) ≤ kQ * B * (T.nInit + T.uCommits) * L := by
    calc T.topQueries.length * (B * L)
        ≤ (kQ * (T.nInit + T.uCommits)) * (B * L) := Nat.mul_le_mul_right (B * L) hCG1
      _ = ((kQ * (T.nInit + T.uCommits)) * B) * L := (Nat.mul_assoc _ _ _).symm
      _ = (kQ * ((T.nInit + T.uCommits) * B)) * L := by rw [Nat.mul_assoc kQ]
      _ = (kQ * (B * (T.nInit + T.uCommits))) * L := by rw [Nat.mul_comm (T.nInit + T.uCommits) B]
      _ = kQ * B * (T.nInit + T.uCommits) * L     := by rw [Nat.mul_assoc kQ B]
  change Q_tree_core_of T.events ≤ 1 + (T.nInit + kNode * T.uCommits) + kQ * B * (T.nInit + T.uCommits) * L
  omega

/-- **Fragment IV (`[机证]` — Amortized Commit-Charging Law):**
    Even without a uniform worst-case per-query bound `B`, if the *sum* of bilateral splits
    across all top-level queries is bounded by an amortized budget `totalBilatBudget`:
      `∑_{q ∈ topQueries} |bilatSplitsOf q| ≤ totalBilatBudget`,
    then `Q_tree_core ≤ 1 + |V_leaf| + totalBilatBudget`! -/
def totalBilatSplits (topQueries : List (CatRope × Nat)) : Nat :=
  (topQueries.map fun q => (bilatSplitsOf q.2 q.1).length).sum

theorem length_flatMap_eq_sum_map {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map fun x => (f x).length).sum := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

theorem theorem_fragment4_amortized_commit_charging
    (T : S8S10Trace) (budget : Nat)
    (hExpand : ∀ e, e ∈ T.events → ∃ q, q ∈ T.topQueries ∧ e.1 ∈ subRopes q.1 ∧ e.2 = q.2)
    (hAmort : totalBilatSplits T.topQueries ≤ budget) :
    Q_tree_core_of T.events ≤ 1 + (leafNodesOf T.dagNodes).length + budget := by
  let splitPool : List CatRope :=
    T.topQueries.flatMap fun q => (bilatSplitsOf q.2 q.1).map fun w => stripLocalId q.2 w
  let pool : List CatRope := .id :: (leafNodesOf T.dagNodes ++ splitPool)
  have hmem : ∀ e, e ∈ T.events → stripLocalId e.2 e.1 ∈ pool := by
    intro e he
    rcases theorem_anchor_split_decomposition e.2 e.1 with hid | ⟨lid, dk, hleafSub, heq⟩ | ⟨w, hwSplit, _, heq⟩
    · rw [hid]; exact List.mem_cons_self
    · rw [heq]
      refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
      have hdag : .leaf lid e.2 dk ∈ T.dagNodes := T.hClosed e.1 (T.hEvInDag e he) _ hleafSub
      exact List.mem_filter.mpr ⟨hdag, rfl⟩
    · rw [heq]
      refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
      rcases hExpand e he with ⟨q, hqTop, heSub, hrEq⟩
      have hwInQ : w ∈ bilatSplitsOf q.2 q.1 := by
        rw [← hrEq]
        exact bilatSplitsOf_subRope e.2 heSub hwSplit
      refine List.mem_flatMap.mpr ⟨q, hqTop, ?_⟩
      rw [hrEq]
      exact List.mem_map.mpr ⟨w, hwInQ, rfl⟩
  have h1 : Q_tree_core_of T.events ≤ pool.length :=
    imgCard_le_of_mem_bound _ _ pool hmem
  have hsplitLen : splitPool.length = totalBilatSplits T.topQueries := by
    unfold splitPool totalBilatSplits
    rw [length_flatMap_eq_sum_map]
    have hmap : (T.topQueries.map fun q => ((bilatSplitsOf q.2 q.1).map fun w => stripLocalId q.2 w).length) =
        (T.topQueries.map fun q => (bilatSplitsOf q.2 q.1).length) := by
      congr 1
      funext q
      exact List.length_map _
    rw [hmap]
  have hpoolLen : pool.length = 1 + (leafNodesOf T.dagNodes).length + splitPool.length := by
    simp only [pool, List.length_cons, List.length_append]
    omega
  omega

end CoGeneratedDiscipline

/-! ============================================================================
    PART 3: End-to-End Composition with Track 37I ⇒ Conjecture A
    ============================================================================ -/

section ConjectureAClosure

/-- Interface summarizing Track 37I's machine-verified 4-component deterministic Word-RAM
    potential theorem (`DyadPrefixPotentialConjectureA.lean`):
      `T_RAM ≤ C_ram * (n + u + Q_active_core + Q_dual) * (log2Nat (n + u + 2) + 1)`. -/
structure Track37IRAMBound (n u qCore qDual : Nat) where
  totalWork : Nat
  cRam      : Nat
  hBound    : totalWork ≤ cRam * (n + u + qCore + qDual) * (log2Nat (n + u + 2) + 1)

/-- **End-to-End Conjecture A Closure (Linear Co-Generated Regime, `[机证]`):**
    Composing Fragment I (`Q_dual ≤ K * (n + kNode * u)`), Fragment IV (Amortized Linear
    Bilateral-Split Budget `totalBilatSplits ≤ B * (n + u)`), and Track 37I's 4-component
    Word-RAM potential bound immediately yields:
      `T_RAM ≤ C_total * (n + u + 1) * (log2Nat (n + u + 2) + 1) = O((n + u) log(n + u))`! -/
theorem theorem_conjecture_a_closed_under_cogen_linear
    (T : S8S10Trace) (Tdual : S8S10Trace) (basePts : List Nat)
    (kNode B : Nat) (ram : Track37IRAMBound T.nInit T.uCommits (Q_tree_core_of T.events) (Q_tree_core_of Tdual.events))
    (hCG0 : T.dagNodes.length ≤ T.nInit + kNode * T.uCommits)
    (hCG0Dual : Tdual.dagNodes.length ≤ T.nInit + kNode * T.uCommits)
    (hDualPts : ∀ e, e ∈ Tdual.events → e.2 ∈ basePts)
    (hExpand : ∀ e, e ∈ T.events → ∃ q, q ∈ T.topQueries ∧ e.1 ∈ subRopes q.1 ∧ e.2 = q.2)
    (hAmort : totalBilatSplits T.topQueries ≤ B * (T.nInit + T.uCommits)) :
    ram.totalWork ≤
      ram.cRam * (1 + (kNode + 1) * (basePts.length + 1) + B + 1) *
      (T.nInit + T.uCommits + 1) * (log2Nat (T.nInit + T.uCommits + 2) + 1) := by
  have hQcore := theorem_fragment4_amortized_commit_charging T (B * (T.nInit + T.uCommits)) hExpand hAmort
  have hQdual := theorem_fragment1_constant_basepoint_Qdual Tdual basePts hDualPts
  have hleaf : (leafNodesOf T.dagNodes).length ≤ T.dagNodes.length := by
    have := leaf_plus_cat_le_dag T.dagNodes; omega
  have hNu : T.nInit + kNode * T.uCommits ≤ (kNode + 1) * (T.nInit + T.uCommits) := by
    have h1 : (kNode + 1) * (T.nInit + T.uCommits) =
        (kNode + 1) * T.nInit + (kNode + 1) * T.uCommits := Nat.mul_add _ _ _
    have h2 : T.nInit ≤ (kNode + 1) * T.nInit := Nat.le_mul_of_pos_left T.nInit (by omega)
    have h3 : kNode * T.uCommits ≤ (kNode + 1) * T.uCommits := Nat.mul_le_mul_right T.uCommits (by omega)
    omega
  have hDualLe : Q_tree_core_of Tdual.events ≤ (kNode + 1) * basePts.length * (T.nInit + T.uCommits) := by
    calc Q_tree_core_of Tdual.events
        ≤ Tdual.dagNodes.length * basePts.length := hQdual
      _ ≤ (T.nInit + kNode * T.uCommits) * basePts.length := Nat.mul_le_mul_right _ hCG0Dual
      _ ≤ ((kNode + 1) * (T.nInit + T.uCommits)) * basePts.length := Nat.mul_le_mul_right _ hNu
      _ = (kNode + 1) * ((T.nInit + T.uCommits) * basePts.length) := Nat.mul_assoc _ _ _
      _ = (kNode + 1) * (basePts.length * (T.nInit + T.uCommits)) := by rw [Nat.mul_comm (T.nInit + T.uCommits) basePts.length]
      _ = (kNode + 1) * basePts.length * (T.nInit + T.uCommits) := (Nat.mul_assoc _ _ _).symm
  have hCoreLe : Q_tree_core_of T.events ≤ 1 + (kNode + 1) * (T.nInit + T.uCommits) + B * (T.nInit + T.uCommits) := by
    omega
  have hSum : T.nInit + T.uCommits + Q_tree_core_of T.events + Q_tree_core_of Tdual.events ≤
      (1 + (kNode + 1) * (basePts.length + 1) + B + 1) * (T.nInit + T.uCommits + 1) := by
    have hExp : (1 + (kNode + 1) * (basePts.length + 1) + B + 1) * (T.nInit + T.uCommits + 1) =
        (1 + (kNode + 1) * (basePts.length + 1) + B + 1) * (T.nInit + T.uCommits) +
        (1 + (kNode + 1) * (basePts.length + 1) + B + 1) := Nat.mul_succ _ _
    have hDist : (kNode + 1) * (basePts.length + 1) * (T.nInit + T.uCommits) =
        (kNode + 1) * basePts.length * (T.nInit + T.uCommits) + (kNode + 1) * (T.nInit + T.uCommits) := by
      rw [Nat.mul_succ, Nat.add_mul]
    have hDist2 : (1 + (kNode + 1) * (basePts.length + 1) + B + 1) * (T.nInit + T.uCommits) =
        (T.nInit + T.uCommits) + (kNode + 1) * (basePts.length + 1) * (T.nInit + T.uCommits) +
        B * (T.nInit + T.uCommits) + (T.nInit + T.uCommits) := by
      simp only [Nat.add_mul, Nat.one_mul]
    omega
  let L := log2Nat (T.nInit + T.uCommits + 2) + 1
  change ram.totalWork ≤ ram.cRam * (1 + (kNode + 1) * (basePts.length + 1) + B + 1) * (T.nInit + T.uCommits + 1) * L
  calc ram.totalWork
      ≤ ram.cRam * (T.nInit + T.uCommits + Q_tree_core_of T.events + Q_tree_core_of Tdual.events) * L := ram.hBound
    _ ≤ ram.cRam * ((1 + (kNode + 1) * (basePts.length + 1) + B + 1) * (T.nInit + T.uCommits + 1)) * L := by
        exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left ram.cRam hSum)
    _ = ram.cRam * (1 + (kNode + 1) * (basePts.length + 1) + B + 1) * (T.nInit + T.uCommits + 1) * L := by
        simp only [Nat.mul_assoc]

/-- **End-to-End Conjecture A Closure (Logarithmic-Depth Co-Generated Regime, `[机证]`):**
    Even if the amortized bilateral-split budget is `O((n + u) log(n + u))`, Track 37I's
    4-component potential bound still yields quasilinear `O((n + u) log²(n + u))`! -/
theorem theorem_conjecture_a_closed_under_cogen_log
    (T : S8S10Trace) (Tdual : S8S10Trace) (basePts : List Nat)
    (kNode B : Nat) (ram : Track37IRAMBound T.nInit T.uCommits (Q_tree_core_of T.events) (Q_tree_core_of Tdual.events))
    (hCG0 : T.dagNodes.length ≤ T.nInit + kNode * T.uCommits)
    (hCG0Dual : Tdual.dagNodes.length ≤ T.nInit + kNode * T.uCommits)
    (hDualPts : ∀ e, e ∈ Tdual.events → e.2 ∈ basePts)
    (hExpand : ∀ e, e ∈ T.events → ∃ q, q ∈ T.topQueries ∧ e.1 ∈ subRopes q.1 ∧ e.2 = q.2)
    (hAmortLog : totalBilatSplits T.topQueries ≤
      B * (T.nInit + T.uCommits) * (log2Nat (T.nInit + T.uCommits + 2) + 1)) :
    ram.totalWork ≤
      ram.cRam * (1 + (kNode + 1) * (basePts.length + 1) + B + 1) *
      (T.nInit + T.uCommits + 1) *
      ((log2Nat (T.nInit + T.uCommits + 2) + 1) * (log2Nat (T.nInit + T.uCommits + 2) + 1)) := by
  let L := log2Nat (T.nInit + T.uCommits + 2) + 1
  have hLpos : 1 ≤ L := by omega
  have hQcore := theorem_fragment4_amortized_commit_charging T (B * (T.nInit + T.uCommits) * L) hExpand hAmortLog
  have hQdual := theorem_fragment1_constant_basepoint_Qdual Tdual basePts hDualPts
  have hleaf : (leafNodesOf T.dagNodes).length ≤ T.dagNodes.length := by
    have := leaf_plus_cat_le_dag T.dagNodes; omega
  have hNu : T.nInit + kNode * T.uCommits ≤ (kNode + 1) * (T.nInit + T.uCommits) := by
    have h1 : (kNode + 1) * (T.nInit + T.uCommits) =
        (kNode + 1) * T.nInit + (kNode + 1) * T.uCommits := Nat.mul_add _ _ _
    have h2 : T.nInit ≤ (kNode + 1) * T.nInit := Nat.le_mul_of_pos_left T.nInit (by omega)
    have h3 : kNode * T.uCommits ≤ (kNode + 1) * T.uCommits := Nat.mul_le_mul_right T.uCommits (by omega)
    omega
  have hDualLe : Q_tree_core_of Tdual.events ≤ (kNode + 1) * basePts.length * (T.nInit + T.uCommits) := by
    calc Q_tree_core_of Tdual.events
        ≤ Tdual.dagNodes.length * basePts.length := hQdual
      _ ≤ (T.nInit + kNode * T.uCommits) * basePts.length := Nat.mul_le_mul_right _ hCG0Dual
      _ ≤ ((kNode + 1) * (T.nInit + T.uCommits)) * basePts.length := Nat.mul_le_mul_right _ hNu
      _ = (kNode + 1) * ((T.nInit + T.uCommits) * basePts.length) := Nat.mul_assoc _ _ _
      _ = (kNode + 1) * (basePts.length * (T.nInit + T.uCommits)) := by rw [Nat.mul_comm (T.nInit + T.uCommits) basePts.length]
      _ = (kNode + 1) * basePts.length * (T.nInit + T.uCommits) := (Nat.mul_assoc _ _ _).symm
  have hSum : T.nInit + T.uCommits + Q_tree_core_of T.events + Q_tree_core_of Tdual.events ≤
      (1 + (kNode + 1) * (basePts.length + 1) + B + 1) * (T.nInit + T.uCommits + 1) * L := by
    have hBase : (T.nInit + T.uCommits) + 1 + (kNode + 1) * (T.nInit + T.uCommits) +
        (kNode + 1) * basePts.length * (T.nInit + T.uCommits) ≤
        (1 + (kNode + 1) * (basePts.length + 1) + 1) * (T.nInit + T.uCommits + 1) := by
      have hExp : (1 + (kNode + 1) * (basePts.length + 1) + 1) * (T.nInit + T.uCommits + 1) =
          (1 + (kNode + 1) * (basePts.length + 1) + 1) * (T.nInit + T.uCommits) +
          (1 + (kNode + 1) * (basePts.length + 1) + 1) := Nat.mul_succ _ _
      have hDist : (kNode + 1) * (basePts.length + 1) * (T.nInit + T.uCommits) =
          (kNode + 1) * basePts.length * (T.nInit + T.uCommits) + (kNode + 1) * (T.nInit + T.uCommits) := by
        rw [Nat.mul_succ, Nat.add_mul]
      have hDist2 : (1 + (kNode + 1) * (basePts.length + 1) + 1) * (T.nInit + T.uCommits) =
          (T.nInit + T.uCommits) + (kNode + 1) * (basePts.length + 1) * (T.nInit + T.uCommits) +
          (T.nInit + T.uCommits) := by
        simp only [Nat.add_mul, Nat.one_mul]
      omega
    have hBaseL : (1 + (kNode + 1) * (basePts.length + 1) + 1) * (T.nInit + T.uCommits + 1) ≤
        (1 + (kNode + 1) * (basePts.length + 1) + 1) * (T.nInit + T.uCommits + 1) * L :=
      Nat.le_mul_of_pos_right _ hLpos
    have hBL : B * (T.nInit + T.uCommits) * L ≤ B * (T.nInit + T.uCommits + 1) * L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_left B (Nat.le_succ _))
    have hCombine : (1 + (kNode + 1) * (basePts.length + 1) + 1) * (T.nInit + T.uCommits + 1) * L +
        B * (T.nInit + T.uCommits + 1) * L =
        (1 + (kNode + 1) * (basePts.length + 1) + B + 1) * (T.nInit + T.uCommits + 1) * L := by
      have hC : 1 + (kNode + 1) * (basePts.length + 1) + 1 + B =
          1 + (kNode + 1) * (basePts.length + 1) + B + 1 := by omega
      rw [← Nat.add_mul, ← Nat.add_mul, hC]
    omega
  change ram.totalWork ≤ ram.cRam * (1 + (kNode + 1) * (basePts.length + 1) + B + 1) * (T.nInit + T.uCommits + 1) * (L * L)
  calc ram.totalWork
      ≤ ram.cRam * (T.nInit + T.uCommits + Q_tree_core_of T.events + Q_tree_core_of Tdual.events) * L := ram.hBound
    _ ≤ ram.cRam * ((1 + (kNode + 1) * (basePts.length + 1) + B + 1) * (T.nInit + T.uCommits + 1) * L) * L := by
        exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left ram.cRam hSum)
    _ = ram.cRam * (1 + (kNode + 1) * (basePts.length + 1) + B + 1) * (T.nInit + T.uCommits + 1) * (L * L) := by
        simp only [Nat.mul_assoc]

end ConjectureAClosure

/-! ============================================================================
    PART 4: Two-Level Contrast with Unconstrained Pure-`F⁺`
            (`AddSplitPureF` Violates `CG-1`; `ChainedBilatPureF` Violates `CG-2`)
    ============================================================================ -/

section PureFContrast

/-- Slot-disjoint chain of `n` leaves `leaf (baseId + j) j (kFn j)` for `j < n`. -/
def mkSlotChain (baseId : Nat) (kFn : Nat → Int) : Nat → CatRope
  | 0 => .id
  | n + 1 => .cat (mkSlotChain baseId kFn n) (.leaf (baseId + n) n (kFn n))

theorem stripLocalId_mkSlotChain_ge (baseId : Nat) (kFn : Nat → Int) :
    ∀ (n r : Nat), n ≤ r → stripLocalId r (mkSlotChain baseId kFn n) = .id
  | 0, _, _ => rfl
  | n + 1, r, hle => by
      have hne : n ≠ r := by omega
      have hleaf : stripLocalId r (.leaf (baseId + n) n (kFn n)) = .id := by
        simp [stripLocalId, hne]
      simp only [mkSlotChain]
      rw [stripLocalId_inert_right r _ _ hleaf]
      exact stripLocalId_mkSlotChain_ge baseId kFn n r (by omega)

theorem stripLocalId_mkSlotChain_lt (baseId : Nat) (kFn : Nat → Int)
    (hpos : ∀ j, kFn j ≠ 0) :
    ∀ (n r : Nat), r < n → stripLocalId r (mkSlotChain baseId kFn n) = .leaf (baseId + r) r (kFn r)
  | 0, _, hlt => False.elim (Nat.not_lt_zero _ hlt)
  | n + 1, r, hlt => by
      simp only [mkSlotChain]
      by_cases heq : r = n
      · subst heq
        have hleft := stripLocalId_mkSlotChain_ge baseId kFn r r (Nat.le_refl r)
        rw [stripLocalId_inert_left r _ _ hleft]
        simp [stripLocalId, hpos r]
      · have hlt' : r < n := by omega
        have hne : n ≠ r := by omega
        have hleaf : stripLocalId r (.leaf (baseId + n) n (kFn n)) = .id := by
          simp [stripLocalId, hne]
        rw [stripLocalId_inert_right r _ _ hleaf]
        exact stripLocalId_mkSlotChain_lt baseId kFn hpos n r hlt'

/-- A slot-disjoint chain `mkSlotChain` has ZERO bilateral active splits at every slot `r`! -/
theorem bilatSplitsOf_mkSlotChain_nil (baseId : Nat) (kFn : Nat → Int) :
    ∀ (n r : Nat), bilatSplitsOf r (mkSlotChain baseId kFn n) = []
  | 0, _ => rfl
  | n + 1, r => by
      simp only [mkSlotChain, bilatSplitsOf]
      have ih := bilatSplitsOf_mkSlotChain_nil baseId kFn n r
      rw [ih]
      have hno : isBilateralSplit r (.cat (mkSlotChain baseId kFn n) (.leaf (baseId + n) n (kFn n))) = false := by
        by_cases hnr : n = r
        · subst hnr
          have hleft := stripLocalId_mkSlotChain_ge baseId kFn n n (Nat.le_refl n)
          simp [isBilateralSplit, hleft]
        · have hright : stripLocalId r (.leaf (baseId + n) n (kFn n)) = .id := by
            simp [stripLocalId, hnr]
          simp [isBilateralSplit, hright]
      simp [hno]

/-! #### Barrier 1: `Synth2D_AddSplit_PureF(m)` (Track 37K) — Satisfies `CG-2` (`B = 1`), Violates `CG-1`! -/

def addSplitLeft (a m : Nat) : CatRope :=
  mkSlotChain (a * m) (fun _ => ((a + 1 : Nat) : Int)) m

def addSplitRight (b m : Nat) : CatRope :=
  mkSlotChain (m * m + b * m) (fun _ => ((b + 1 : Nat) : Int)) m

def addSplitNode (a b m : Nat) : CatRope :=
  .cat (addSplitLeft a m) (addSplitRight b m)

theorem addSplitNode_strip_exact (a b r m : Nat) (hr : r < m) :
    stripLocalId r (addSplitNode a b m) =
    .cat (.leaf (a * m + r) r ((a + 1 : Nat) : Int)) (.leaf (m * m + b * m + r) r ((b + 1 : Nat) : Int)) := by
  have hL := stripLocalId_mkSlotChain_lt (a * m) (fun _ => ((a + 1 : Nat) : Int))
    (fun _ => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero a)) m r hr
  have hR := stripLocalId_mkSlotChain_lt (m * m + b * m) (fun _ => ((b + 1 : Nat) : Int))
    (fun _ => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero b)) m r hr
  unfold addSplitNode addSplitLeft addSplitRight
  have hBi := stripLocalId_bilateral_eq r
    (mkSlotChain (a * m) (fun _ => ((a + 1 : Nat) : Int)) m)
    (mkSlotChain (m * m + b * m) (fun _ => ((b + 1 : Nat) : Int)) m)
    (by rw [hL]; intro hc; cases hc)
    (by rw [hR]; intro hc; cases hc)
    (by rw [hL, hR]; simp [evalSlope]; omega)
  rw [hBi, hL, hR]

/-- **Exact Diagnosis of `Synth2D_AddSplit_PureF` (`[机证]`):**
    Every `addSplitNode a b m` has **EXACTLY `1`** bilateral active split (`CG-2` holds with `B = 1`!). -/
theorem addSplitNode_bilatSplits_length_eq_one (a b r m : Nat) (hr : r < m) :
    (bilatSplitsOf r (addSplitNode a b m)).length = 1 := by
  unfold addSplitNode
  simp only [bilatSplitsOf]
  have hLnil : bilatSplitsOf r (addSplitLeft a m) = [] := bilatSplitsOf_mkSlotChain_nil _ _ m r
  have hRnil : bilatSplitsOf r (addSplitRight b m) = [] := bilatSplitsOf_mkSlotChain_nil _ _ m r
  rw [hLnil, hRnil]
  have hL := stripLocalId_mkSlotChain_lt (a * m) (fun _ => ((a + 1 : Nat) : Int))
    (fun _ => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero a)) m r hr
  have hR := stripLocalId_mkSlotChain_lt (m * m + b * m) (fun _ => ((b + 1 : Nat) : Int))
    (fun _ => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero b)) m r hr
  have hbs : isBilateralSplit r (.cat (addSplitLeft a m) (addSplitRight b m)) = true := by
    simp only [isBilateralSplit, decide_eq_true_eq, addSplitLeft, addSplitRight]
    rw [hL, hR]
    refine ⟨(by intro hc; cases hc), (by intro hc; cases hc), ?_⟩
    simp [evalSlope]; omega
  simp [hbs]

/-- Therefore `Synth2D_AddSplit_PureF(m)` breaks `Q_active_core = m³` while satisfying `CG-2 (B = 1)`
    **SOLELY because it violates `CG-1`** (`|Q_top| = m³` exceeds `kQ * (2m²)` for all `kQ`)! -/
theorem theorem_addSplit_satisfies_CG2_violates_CG1 :
    (∀ m a b r, r < m → (bilatSplitsOf r (addSplitNode a b m)).length = 1) ∧
    (∀ m, Q_tree_core_of ((tripleGrid m).map fun t => (addSplitNode t.1 t.2.1 m, t.2.2)) = m * m * m) ∧
    (∀ kQ : Nat, ∃ m : Nat, 2 ≤ m ∧
      kQ * (2 * m * m) < ((tripleGrid m).map fun t => (addSplitNode t.1 t.2.1 m, t.2.2)).length) := by
  refine ⟨fun m a b r hr => addSplitNode_bilatSplits_length_eq_one a b r m hr, ?_, ?_⟩
  · intro m
    unfold Q_tree_core_of
    have hmap : (((tripleGrid m).map fun t => (addSplitNode t.1 t.2.1 m, t.2.2)).map
        fun e => stripLocalId e.2 e.1) =
        ((tripleGrid m).map fun t => stripLocalId t.2.2 (addSplitNode t.1 t.2.1 m)) := by
      rw [List.map_map]; rfl
    change (dedup _).length = m * m * m
    rw [hmap]
    change imgCard (fun t : Nat × Nat × Nat => stripLocalId t.2.2 (addSplitNode t.1 t.2.1 m)) (tripleGrid m) = m * m * m
    refine (imgCard_eq_length_of_nodup_inj _ _ (nodup_tripleGrid m) ?_).trans (length_tripleGrid m)
    intro x y hx hy heq
    rcases x with ⟨a1, b1, r1⟩
    rcases y with ⟨a2, b2, r2⟩
    dsimp only at heq
    have ⟨_, _, hr1⟩ := (mem_tripleGrid_iff m a1 b1 r1).mp hx
    have ⟨_, _, hr2⟩ := (mem_tripleGrid_iff m a2 b2 r2).mp hy
    rw [addSplitNode_strip_exact a1 b1 r1 m hr1, addSplitNode_strip_exact a2 b2 r2 m hr2] at heq
    injection heq with hL hR
    injection hL with _ hrEq haEq
    injection hR with _ _ hbEq
    have ha : a1 = a2 := by omega
    have hb : b1 = b2 := by omega
    subst ha; subst hb; subst hrEq; rfl
  · intro kQ
    let m := 2 * kQ + 2
    refine ⟨m, by omega, ?_⟩
    rw [List.length_map, length_tripleGrid]
    have hpos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
    have hlt : 2 * kQ < m := by omega
    have hre : kQ * (2 * m * m) = m * m * (2 * kQ) := by
      calc kQ * (2 * m * m)
          = kQ * (2 * (m * m)) := by rw [Nat.mul_assoc]
        _ = (kQ * 2) * (m * m) := by rw [Nat.mul_assoc]
        _ = (2 * kQ) * (m * m) := by rw [Nat.mul_comm kQ 2]
        _ = m * m * (2 * kQ)   := by rw [Nat.mul_comm]
    rw [hre]
    exact Nat.mul_lt_mul_of_pos_left hlt hpos

/-! #### Barrier 2: `ChainedBilatPureF(m)` (NEW!) — Satisfies `CG-1`, Violates `CG-2`! -/

/-- Chained bilateral cascade: row `a`, depth `b`:
    `chainedBilatRow a 0 m = addSplitLeft a m`,
    `chainedBilatRow a (b + 1) m = cat (chainedBilatRow a b m) (addSplitRight b m)`.
    Every spine node has strictly positive local slope at every slot `r < m`, so EVERY
    step along the chain is a bilateral active split! -/
def chainedBilatRow (a : Nat) : Nat → Nat → CatRope
  | 0, m => addSplitLeft a m
  | b + 1, m => .cat (chainedBilatRow a b m) (addSplitRight b m)

theorem chainedBilatRow_evalSlope_pos (a m r : Nat) (hr : r < m) :
    ∀ b : Nat, 0 < evalSlope r (chainedBilatRow a b m)
  | 0 => by
      unfold chainedBilatRow addSplitLeft
      rw [← stripLocalId_sound r, stripLocalId_mkSlotChain_lt (a * m) (fun _ => ((a + 1 : Nat) : Int))
        (fun _ => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero a)) m r hr]
      simp [evalSlope]
  | b + 1 => by
      have ih := chainedBilatRow_evalSlope_pos a m r hr b
      have hR : 0 < evalSlope r (addSplitRight b m) := by
        unfold addSplitRight
        rw [← stripLocalId_sound r, stripLocalId_mkSlotChain_lt (m * m + b * m) (fun _ => ((b + 1 : Nat) : Int))
          (fun _ => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero b)) m r hr]
        simp [evalSlope]
      simp only [chainedBilatRow, evalSlope]
      omega

theorem chainedBilatRow_strip_ne_id (a m r : Nat) (hr : r < m) (b : Nat) :
    stripLocalId r (chainedBilatRow a b m) ≠ .id := by
  intro hid
  have hpos := chainedBilatRow_evalSlope_pos a m r hr b
  have hz : evalSlope r (chainedBilatRow a b m) = 0 := by
    rw [← stripLocalId_sound r, hid]; rfl
  omega

theorem chainedBilatRow_strip_step (a b r m : Nat) (hr : r < m) :
    stripLocalId r (chainedBilatRow a (b + 1) m) =
    .cat (stripLocalId r (chainedBilatRow a b m)) (.leaf (m * m + b * m + r) r ((b + 1 : Nat) : Int)) := by
  have hLne := chainedBilatRow_strip_ne_id a m r hr b
  have hLpos := chainedBilatRow_evalSlope_pos a m r hr b
  have hR : stripLocalId r (addSplitRight b m) = .leaf (m * m + b * m + r) r ((b + 1 : Nat) : Int) :=
    stripLocalId_mkSlotChain_lt (m * m + b * m) (fun _ => ((b + 1 : Nat) : Int))
      (fun _ => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero b)) m r hr
  simp only [chainedBilatRow]
  have hRes := stripLocalId_bilateral_eq r (chainedBilatRow a b m) (addSplitRight b m) hLne
    (by rw [hR]; intro hc; cases hc)
    (by
      rw [stripLocalId_sound r (chainedBilatRow a b m), hR]
      simp [evalSlope]; omega)
  rw [hRes, hR]

/-- Left-spine depth of a `CatRope`: recovers `b` uniquely from `stripLocalId r (chainedBilatRow a b m)`! -/
def leftDepth : CatRope → Nat
  | .cat l _ => leftDepth l + 1
  | _ => 0

/-- Leftmost leaf of a `CatRope`: recovers `(a, r)` uniquely from `stripLocalId r (chainedBilatRow a b m)`! -/
def leftmostLeaf : CatRope → CatRope
  | .cat l _ => leftmostLeaf l
  | x => x

theorem chainedBilatRow_strip_leftDepth (a r m : Nat) (hr : r < m) :
    ∀ b : Nat, leftDepth (stripLocalId r (chainedBilatRow a b m)) = b
  | 0 => by
      unfold chainedBilatRow addSplitLeft
      rw [stripLocalId_mkSlotChain_lt (a * m) (fun _ => ((a + 1 : Nat) : Int))
        (fun _ => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero a)) m r hr]
      rfl
  | b + 1 => by
      rw [chainedBilatRow_strip_step a b r m hr]
      simp only [leftDepth]
      rw [chainedBilatRow_strip_leftDepth a r m hr b]

theorem chainedBilatRow_strip_leftmostLeaf (a r m : Nat) (hr : r < m) :
    ∀ b : Nat, leftmostLeaf (stripLocalId r (chainedBilatRow a b m)) =
      .leaf (a * m + r) r ((a + 1 : Nat) : Int)
  | 0 => by
      unfold chainedBilatRow addSplitLeft
      rw [stripLocalId_mkSlotChain_lt (a * m) (fun _ => ((a + 1 : Nat) : Int))
        (fun _ => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero a)) m r hr]
      rfl
  | b + 1 => by
      rw [chainedBilatRow_strip_step a b r m hr]
      simp only [leftmostLeaf]
      exact chainedBilatRow_strip_leftmostLeaf a r m hr b

theorem chainedBilatRow_mem_subRopes (a m : Nat) :
    ∀ (b k : Nat), b ≤ k → chainedBilatRow a b m ∈ subRopes (chainedBilatRow a k m)
  | b, 0, hle => by
      have hb : b = 0 := by omega
      subst hb; exact self_mem_subRopes _
  | b, k + 1, hle => by
      by_cases heq : b = k + 1
      · subst heq; exact self_mem_subRopes _
      · have hle' : b ≤ k := by omega
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (chainedBilatRow_mem_subRopes a m b k hle'))

/-- Exact bilateral-split count of `chainedBilatRow a b m` at slot `r < m` is `b`! -/
theorem chainedBilatRow_bilatSplits_length (a r m : Nat) (hr : r < m) :
    ∀ b : Nat, (bilatSplitsOf r (chainedBilatRow a b m)).length = b
  | 0 => by
      unfold chainedBilatRow addSplitLeft
      rw [bilatSplitsOf_mkSlotChain_nil]; rfl
  | b + 1 => by
      have ih := chainedBilatRow_bilatSplits_length a r m hr b
      have hLne := chainedBilatRow_strip_ne_id a m r hr b
      have hLpos := chainedBilatRow_evalSlope_pos a m r hr b
      have hR : stripLocalId r (addSplitRight b m) = .leaf (m * m + b * m + r) r ((b + 1 : Nat) : Int) :=
        stripLocalId_mkSlotChain_lt (m * m + b * m) (fun _ => ((b + 1 : Nat) : Int))
          (fun _ => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero b)) m r hr
      have hbs : isBilateralSplit r (.cat (chainedBilatRow a b m) (addSplitRight b m)) = true := by
        simp only [isBilateralSplit, decide_eq_true_eq]
        rw [hR]
        refine ⟨hLne, (by intro hc; cases hc), ?_⟩
        rw [stripLocalId_sound r (chainedBilatRow a b m)]
        simp [evalSlope]; omega
      simp only [chainedBilatRow, bilatSplitsOf, hbs, ↓reduceIte]
      unfold addSplitRight
      rw [bilatSplitsOf_mkSlotChain_nil]
      simp only [List.length_append, List.length_singleton, List.length_nil]
      omega

/-- The `m²` top-level queries of `ChainedBilatPureF(m)`: ONLY `m² = O(u)` top-level queries! -/
def chainedBilatTopQueries (m : Nat) : List (CatRope × Nat) :=
  (pairGrid m).map fun p => (chainedBilatRow p.1 m m, p.2)

theorem chainedBilatTopQueries_length (m : Nat) :
    (chainedBilatTopQueries m).length = m * m := by
  unfold chainedBilatTopQueries
  rw [List.length_map, length_pairGrid]

/-- **Barrier 2 Theorem (`[机证]` — `ChainedBilatPureF` Satisfies `CG-1`, Violates `CG-2`, Breaks `Q_tree_core ≥ m³`):**
    Even when restricted to **ONLY `m² = O(u)` top-level queries** (`CG-1` satisfied with `kQ = 1`!),
    an unconstrained Pure-`F⁺` chained bilateral cascade has bilateral split depth `= m` (violating `CG-2`
    for every constant `B`) and forces `Q_tree_core ≥ m³ = Θ(u^{3/2})` on the expanded internal trace! -/
theorem theorem_chainedBilat_satisfies_CG1_violates_CG2 (m : Nat) :
    (chainedBilatTopQueries m).length = m * m ∧
    (∀ a r, a < m → r < m → (bilatSplitsOf r (chainedBilatRow a m m)).length = m) ∧
    m * m * m ≤ Q_tree_core_of (expandTopQueries (chainedBilatTopQueries m)) := by
  refine ⟨chainedBilatTopQueries_length m,
    fun a r _ hr => chainedBilatRow_bilatSplits_length a r m hr m, ?_⟩
  let ws : List CatRope :=
    (tripleGrid m).map fun t => stripLocalId t.2.2 (chainedBilatRow t.1 t.2.1 m)
  have hlen : ws.length = m * m * m := by
    rw [List.length_map, length_tripleGrid]
  have hinj : ∀ x y, x ∈ tripleGrid m → y ∈ tripleGrid m →
      stripLocalId x.2.2 (chainedBilatRow x.1 x.2.1 m) =
      stripLocalId y.2.2 (chainedBilatRow y.1 y.2.1 m) → x = y := by
    intro x y hx hy heq
    rcases x with ⟨a1, b1, r1⟩
    rcases y with ⟨a2, b2, r2⟩
    dsimp only at heq
    have ⟨_, _, hr1⟩ := (mem_tripleGrid_iff m a1 b1 r1).mp hx
    have ⟨_, _, hr2⟩ := (mem_tripleGrid_iff m a2 b2 r2).mp hy
    have hb : b1 = b2 := by
      have h1 := chainedBilatRow_strip_leftDepth a1 r1 m hr1 b1
      have h2 := chainedBilatRow_strip_leftDepth a2 r2 m hr2 b2
      rw [heq] at h1; omega
    have hlf : leftmostLeaf (stripLocalId r1 (chainedBilatRow a1 b1 m)) =
        leftmostLeaf (stripLocalId r2 (chainedBilatRow a2 b2 m)) := by rw [heq]
    rw [chainedBilatRow_strip_leftmostLeaf a1 r1 m hr1 b1,
        chainedBilatRow_strip_leftmostLeaf a2 r2 m hr2 b2] at hlf
    injection hlf with _ hrEq haEq
    have ha : a1 = a2 := by omega
    subst ha; subst hb; subst hrEq; rfl
  have hnd : ws.Nodup := by
    have hmap : ∀ (xs : List (Nat × Nat × Nat)),
        xs.Nodup →
        (∀ x y, x ∈ xs → y ∈ xs →
          stripLocalId x.2.2 (chainedBilatRow x.1 x.2.1 m) =
          stripLocalId y.2.2 (chainedBilatRow y.1 y.2.1 m) → x = y) →
        (xs.map fun t => stripLocalId t.2.2 (chainedBilatRow t.1 t.2.1 m)).Nodup := by
      intro xs hndxs hinjxs
      induction xs with
      | nil => exact List.nodup_nil
      | cons a tl ih =>
          have ⟨hanot, htlnd⟩ := List.nodup_cons.mp hndxs
          refine List.nodup_cons.mpr ⟨?_, ih htlnd (fun x y hx hy hxy =>
            hinjxs x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hxy)⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
          have heq := hinjxs b a (List.mem_cons_of_mem a hb) List.mem_cons_self hba
          exact hanot (heq ▸ hb)
    exact hmap (tripleGrid m) (nodup_tripleGrid m) hinj
  rw [← hlen]
  refine imgCard_ge_of_witness_subset _ _ ws hnd ?_
  intro c hc
  rcases List.mem_map.mp hc with ⟨⟨a, b, r⟩, hmem, rfl⟩
  have ⟨ha, hb, hr⟩ := (mem_tripleGrid_iff m a b r).mp hmem
  refine ⟨(chainedBilatRow a b m, r), ?_, rfl⟩
  unfold expandTopQueries chainedBilatTopQueries evalEventsOf
  refine List.mem_flatMap.mpr ⟨(chainedBilatRow a m m, r), ?_, ?_⟩
  · refine List.mem_map.mpr ⟨(a, r), (mem_pairGrid_iff m a r).mpr ⟨ha, hr⟩, rfl⟩
  · refine List.mem_map.mpr ⟨chainedBilatRow a b m, ?_, rfl⟩
    exact chainedBilatRow_mem_subRopes a m b m (Nat.le_of_lt hb)

end PureFContrast

/-! ============================================================================
    PART 5: Unified Track 38H Master Synthesis Theorem
    ============================================================================ -/

/-- **Unified Track 38H Master Theorem (`[机证]`):**
    Synthesizes all 5 pillars of the Geometric Half of Conjecture A:
      1. **Anchor-Split Decomposition:** Every non-`id`, non-leaf active core is anchored
         at a bilateral active split; unary/inert wrappers contribute ZERO active cores.
      2. **Fragment I (`Q_dual = O(n + u)`):** Constant-basepoint / dualized `BetaQuery`
         traces unconditionally satisfy `Q_tree_core ≤ |V| · K = O(n + u)`.
      3. **Fragment II & III (`CoGenDiscipline ⇒ Q_active_core = O(n + u)`):**
         Bounded-overlap cascades AND Co-Generated Query Discipline (`CG-0 + CG-1 + CG-2`)
         unconditionally imply `Q_active_core ≤ Q_tree_core = O(n + u)` (and `O((n+u)log(n+u))`
         under logarithmic bilateral-split depth).
      4. **Conjecture A Closure (Composition with Track 37I):**
         Combining Fragments I + IV with Track 37I's 4-component Word-RAM potential closes
         Conjecture A at `O((n + u) log(n + u))` (and `O((n + u) log²(n + u))` for log depth).
      5. **Two-Level Pure-`F⁺` Sharpness Barriers:**
         - `AddSplitPureF(m)` satisfies `CG-2` (`B = 1`), violates `CG-1` (`|Q_top| = m³`);
         - `ChainedBilatPureF(m)` satisfies `CG-1` (`|Q_top| = m² = O(u)`), violates `CG-2`
           (bilateral depth `= m`), forcing `Q_tree_core ≥ m³ = Θ(u^{3/2})`. -/
theorem theorem_geometric_half_conjecture_a_master :
    (∀ r t,
      stripLocalId r t = .id ∨
      (∃ lid dk, .leaf lid r dk ∈ subRopes t ∧ stripLocalId r t = .leaf lid r dk) ∨
      (∃ w, w ∈ bilatSplitsOf r t ∧ isBilateralSplit r w = true ∧ stripLocalId r t = stripLocalId r w)) ∧
    (∀ (T : S8S10Trace) (basePts : List Nat),
      (∀ e, e ∈ T.events → e.2 ∈ basePts) →
      Q_tree_core_of T.events ≤ T.dagNodes.length * basePts.length) ∧
    (∀ (T : S8S10Trace) (kNode kQ B : Nat),
      T.dagNodes.length ≤ T.nInit + kNode * T.uCommits →
      T.topQueries.length ≤ kQ * (T.nInit + T.uCommits) →
      (∀ e, e ∈ T.events → ∃ q, q ∈ T.topQueries ∧ e.1 ∈ subRopes q.1 ∧ e.2 = q.2) →
      (∀ q, q ∈ T.topQueries → (bilatSplitsOf q.2 q.1).length ≤ B) →
      Q_tree_core_of T.events ≤ 1 + (T.nInit + kNode * T.uCommits) + kQ * B * (T.nInit + T.uCommits)) ∧
    (∀ (T Tdual : S8S10Trace) (basePts : List Nat) (kNode B : Nat)
       (ram : Track37IRAMBound T.nInit T.uCommits (Q_tree_core_of T.events) (Q_tree_core_of Tdual.events)),
      T.dagNodes.length ≤ T.nInit + kNode * T.uCommits →
      Tdual.dagNodes.length ≤ T.nInit + kNode * T.uCommits →
      (∀ e, e ∈ Tdual.events → e.2 ∈ basePts) →
      (∀ e, e ∈ T.events → ∃ q, q ∈ T.topQueries ∧ e.1 ∈ subRopes q.1 ∧ e.2 = q.2) →
      totalBilatSplits T.topQueries ≤ B * (T.nInit + T.uCommits) →
      ram.totalWork ≤
        ram.cRam * (1 + (kNode + 1) * (basePts.length + 1) + B + 1) *
        (T.nInit + T.uCommits + 1) * (log2Nat (T.nInit + T.uCommits + 2) + 1)) ∧
    ((∀ m a b r, r < m → (bilatSplitsOf r (addSplitNode a b m)).length = 1) ∧
     (∀ m, Q_tree_core_of ((tripleGrid m).map fun t => (addSplitNode t.1 t.2.1 m, t.2.2)) = m * m * m) ∧
     (∀ kQ : Nat, ∃ m : Nat, 2 ≤ m ∧
       kQ * (2 * m * m) < ((tripleGrid m).map fun t => (addSplitNode t.1 t.2.1 m, t.2.2)).length)) ∧
    (∀ m : Nat,
      (chainedBilatTopQueries m).length = m * m ∧
      (∀ a r, a < m → r < m → (bilatSplitsOf r (chainedBilatRow a m m)).length = m) ∧
      m * m * m ≤ Q_tree_core_of (expandTopQueries (chainedBilatTopQueries m))) := by
  exact ⟨
    theorem_anchor_split_decomposition,
    theorem_fragment1_constant_basepoint_Qdual,
    theorem_fragment3_cogen_linear,
    theorem_conjecture_a_closed_under_cogen_linear,
    theorem_addSplit_satisfies_CG2_violates_CG1,
    theorem_chainedBilat_satisfies_CG1_violates_CG2
  ⟩

end S8S10.GeometricHalfConjectureA
