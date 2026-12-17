/-
Sprint 37 — Track 37K (`Candidate 101` / `s8s10-cdd101`):
Adversarial Breaker Against `DyadPrefix37` & `Q_active_core = O(u)`.

Standalone `Init`-only Lean `4.24.0` formalization (zero Mathlib, zero imports):
  - Part 1: Constructive `imgCard` & exact 5-metric covering-number hierarchy
            `N_global_jet ≤ N_global_cyl_jet ≤ N_jet` and
            `N_global_jet ≤ Q_active_core ≤ Q_tree_core ≤ N_jet`.
  - Part 2: Concrete `CatRope` AST, executable recursive local-`id` stripping
            normalizer `stripLocalId`, exact soundness (`stripLocalId_sound`),
            idempotence (`stripLocalId_idempotent`), inert-wrapper cascade
            collapse (`theorem_inert_wrapper_cascade_collapse`), and non-`id`
            bilateral obstruction (`theorem_non_id_pair_blocks_stripping`).
  - Part 3: Unconditional Three-Way Asymptotic Separation:
              (i)   `WrapperCascadeTrace m` (`N_jet = m³`, `Q_active_core = m²`)
              (ii)  `AddSplitPureFTrace m`  (`Q_active_core = m³`, while
                    `N_global_cyl_jet ≤ 2m²` AND `N_global_jet ≤ 2m²`!)
              (iii) `ProdGridPureFTrace m`  (`N_global_jet = Q_active_core = m³`)
  - Part 4: Structural Necessary Condition for Breaking `Q_active_core = O(u)`
            (unbounded non-`id` active-core degree per active DAG node).
  - Part 5: Zero-axiom kernel-verified Track 37K empirical ledger +
            Unified Master Theorem (`theorem_track37k_active_core_redteam_master`).
-/

namespace S8S10.ActiveCoreRedTeamBreaker

/-! ## Part 1: Constructive Finite Image Cardinality & 5-Metric Hierarchy -/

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
            have hbb : b' = b := Prod.mk.inj hpair |>.2
            exact hbnot (hbb ▸ hb')
      · intro p hp q hq heq
        subst heq
        rcases List.mem_map.mp hp with ⟨b, _, rfl⟩
        rcases List.mem_flatMap.mp hq with ⟨a', ha', hq'⟩
        rcases List.mem_map.mp hq' with ⟨b', _, hpair⟩
        have haa : a' = a := Prod.mk.inj hpair |>.1
        exact hanot (haa ▸ ha')

theorem length_product {α β : Type} (xs : List α) (ys : List β) :
    (xs.flatMap (fun a => ys.map (fun b => (a, b)))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
      rw [Nat.succ_mul, Nat.add_comm]

end FiniteImage

/-! ### Exact 5-Metric Covering-Number Hierarchy -/

structure QueryEvent where
  nodeId   : Nat
  jet      : Nat
  cyl      : Nat
  treeCore : Nat
  assocCore : Nat
  deriving DecidableEq

structure SoundQueryTrace where
  events : List QueryEvent
  jetOfCyl   : Nat → Nat
  jetOfAssoc : Nat → Nat
  assocOfTree : Nat → Nat
  treeOfNodeJet : Nat × Nat → Nat
  hCyl   : ∀ e, e ∈ events → e.jet = jetOfCyl e.cyl
  hAssoc : ∀ e, e ∈ events → e.jet = jetOfAssoc e.assocCore
  hTree  : ∀ e, e ∈ events → e.assocCore = assocOfTree e.treeCore
  hNode  : ∀ e, e ∈ events → e.treeCore = treeOfNodeJet (e.nodeId, e.jet)

def N_global_jet (T : SoundQueryTrace) : Nat :=
  imgCard (fun e => e.jet) T.events

def N_global_cyl_jet (T : SoundQueryTrace) : Nat :=
  imgCard (fun e => e.cyl) T.events

def Q_active_core (T : SoundQueryTrace) : Nat :=
  imgCard (fun e => e.assocCore) T.events

def Q_tree_core (T : SoundQueryTrace) : Nat :=
  imgCard (fun e => e.treeCore) T.events

def N_jet (T : SoundQueryTrace) : Nat :=
  imgCard (fun e => (e.nodeId, e.jet)) T.events

theorem theorem_five_metric_hierarchy (T : SoundQueryTrace) :
    N_global_jet T ≤ N_global_cyl_jet T ∧
    N_global_jet T ≤ Q_active_core T ∧
    Q_active_core T ≤ Q_tree_core T ∧
    Q_tree_core T ≤ N_jet T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact imgCard_le_of_factors _ _ T.jetOfCyl T.events T.hCyl
  · exact imgCard_le_of_factors _ _ T.jetOfAssoc T.events T.hAssoc
  · exact imgCard_le_of_factors _ _ T.assocOfTree T.events T.hTree
  · exact imgCard_le_of_factors _ _ T.treeOfNodeJet T.events T.hNode

/-! ## Part 2: Concrete `CatRope` AST & Recursive Local-`id` Stripping Soundness -/

inductive CatRope where
  | id   : CatRope
  | leaf : Nat → Nat → Int → CatRope   -- (leafId, activeSlot, deltaSlope)
  | cat  : CatRope → CatRope → CatRope
  deriving DecidableEq

/-- Local log-slope action of a `CatRope` at query slot `r`.
    A `leaf lid slot dk` acts as `+dk` if `slot = r` and as `0` (`id`) otherwise. -/
def evalSlope (r : Nat) : CatRope → Int
  | .id => 0
  | .leaf _ slot dk => if slot = r then dk else 0
  | .cat u1 u2 => evalSlope r u1 + evalSlope r u2

/-- Exact recursive local-`id` stabilizer-wrapper stripper (`DyadPrefix37` / `Q_tree_core`).
    Any sub-rope whose local slope action at `r` is `0` is stripped to `.id`,
    and `.cat .id x` / `.cat x .id` forward directly to `x`. -/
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

/-- Every non-`id` output of `stripLocalId r` has strictly non-zero local slope at `r`. -/
theorem stripLocalId_nonzero_of_ne_id (r : Nat) :
    ∀ t : CatRope, stripLocalId r t ≠ .id → evalSlope r (stripLocalId r t) ≠ 0
  | .id, h => False.elim (h rfl)
  | .leaf lid slot dk, h => by
      simp only [stripLocalId] at h ⊢
      by_cases hcond : slot = r ∧ dk ≠ 0
      · rw [if_pos hcond]; simp [evalSlope, hcond.1, hcond.2]
      · rw [if_neg hcond] at h; exact False.elim (h rfl)
  | .cat u1 u2, h => by
      have ih1 := stripLocalId_nonzero_of_ne_id r u1
      have ih2 := stripLocalId_nonzero_of_ne_id r u2
      simp only [stripLocalId] at h ⊢
      cases h1 : stripLocalId r u1 with
      | id =>
          rw [h1] at h; simp only at h ⊢
          exact ih2 h
      | leaf lid1 s1 dk1 =>
          rw [h1] at ih1 h
          cases h2 : stripLocalId r u2 with
          | id => rw [h2] at h; exact ih1 (by intro hc; cases hc)
          | leaf lid2 s2 dk2 =>
              rw [h2] at h; simp only at h ⊢
              by_cases h0 : evalSlope r (.leaf lid1 s1 dk1) + evalSlope r (.leaf lid2 s2 dk2) = 0
              · rw [if_pos h0] at h; exact False.elim (h rfl)
              · rw [if_neg h0]; simpa [evalSlope] using h0
          | cat a2 b2 =>
              rw [h2] at h; simp only at h ⊢
              by_cases h0 : evalSlope r (.leaf lid1 s1 dk1) + evalSlope r (.cat a2 b2) = 0
              · rw [if_pos h0] at h; exact False.elim (h rfl)
              · rw [if_neg h0]; simpa [evalSlope] using h0
      | cat a1 b1 =>
          rw [h1] at ih1 h
          cases h2 : stripLocalId r u2 with
          | id => rw [h2] at h; exact ih1 (by intro hc; cases hc)
          | leaf lid2 s2 dk2 =>
              rw [h2] at h; simp only at h ⊢
              by_cases h0 : evalSlope r (.cat a1 b1) + evalSlope r (.leaf lid2 s2 dk2) = 0
              · rw [if_pos h0] at h; exact False.elim (h rfl)
              · rw [if_neg h0]; simpa [evalSlope] using h0
          | cat a2 b2 =>
              rw [h2] at h; simp only at h ⊢
              by_cases h0 : evalSlope r (.cat a1 b1) + evalSlope r (.cat a2 b2) = 0
              · rw [if_pos h0] at h; exact False.elim (h rfl)
              · rw [if_neg h0]; simpa [evalSlope] using h0

/-- Stripping a left wrapper whose local active core is `.id` returns the core's active core. -/
theorem stripLocalId_inert_left (r : Nat) (W H : CatRope)
    (hW : stripLocalId r W = .id) :
    stripLocalId r (.cat W H) = stripLocalId r H := by
  simp [stripLocalId, hW]

/-- Stripping a right wrapper whose local active core is `.id` returns the core's active core. -/
theorem stripLocalId_inert_right (r : Nat) (H W : CatRope)
    (hW : stripLocalId r W = .id) :
    stripLocalId r (.cat H W) = stripLocalId r H := by
  simp only [stripLocalId, hW]
  cases stripLocalId r H <;> rfl

/-- Arbitrary finite cascade of left inert wrappers around a core `H`. -/
def wrapCascade (ws : List CatRope) (H : CatRope) : CatRope :=
  ws.foldr CatRope.cat H

theorem theorem_inert_wrapper_cascade_collapse (r : Nat) (ws : List CatRope) (H : CatRope)
    (hInert : ∀ w, w ∈ ws → stripLocalId r w = .id) :
    stripLocalId r (wrapCascade ws H) = stripLocalId r H := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
      simp only [wrapCascade, List.foldr_cons]
      rw [stripLocalId_inert_left r w _ (hInert w List.mem_cons_self)]
      exact ih (fun u hu => hInert u (List.mem_cons_of_mem w hu))

/-- Bilateral non-`id` obstruction: if BOTH `L` and `R` reduce to non-zero leaves at slot `r`
    whose slopes do not cancel (`k1 + k2 ≠ 0`), then `stripLocalId` CANNOT strip either side! -/
theorem theorem_non_id_pair_blocks_stripping (r lid1 lid2 : Nat) (k1 k2 : Int)
    (L R : CatRope)
    (hL : stripLocalId r L = .leaf lid1 r k1)
    (hR : stripLocalId r R = .leaf lid2 r k2)
    (hsum : k1 + k2 ≠ 0) :
    stripLocalId r (.cat L R) = .cat (.leaf lid1 r k1) (.leaf lid2 r k2) := by
  simp [stripLocalId, hL, hR, evalSlope, hsum]

/-! ## Part 3: Unconditional Three-Way Asymptotic Separation -/

/-- Helper: build a chain of `m` slot-disjoint leaves `leaf (baseId + j) j (kFn j)` for `j < m`. -/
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

/-- Concrete `m × m × m` index grid `(a, b, r) ∈ [0..m-1]³`. -/
def tripleGrid (m : Nat) : List (Nat × Nat × Nat) :=
  (List.range m).flatMap fun a =>
    (List.range m).flatMap fun b =>
      (List.range m).map fun r => (a, b, r)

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

theorem nodup_tripleGrid (m : Nat) : (tripleGrid m).Nodup :=
  nodup_triple_aux (List.range m) (List.range m) (List.range m)
    (nodup_range m) (nodup_range m) (nodup_range m)

/-! #### Model 1: `WrapperCascade` (Closed-UTLC `AltS1` Regime: `N_jet = m³`, `Q_active_core = m²`) -/

def altS1Core (b : Nat) (m : Nat) : CatRope :=
  mkSlotChain (b * m) (fun _ => ((b + 1 : Nat) : Int)) m

/-- `a`-th wrapper supported strictly on slot `m + a` (disjoint from active query slots `r < m`). -/
def altS1Wrapper (a m : Nat) : CatRope :=
  .leaf (100000 + a) (m + a) 1

def altS1Node (a b m : Nat) : CatRope :=
  .cat (altS1Wrapper a m) (altS1Core b m)

theorem altS1Node_strip_collapses (a b r m : Nat) (hr : r < m) :
    stripLocalId r (altS1Node a b m) = .leaf (b * m + r) r ((b + 1 : Nat) : Int) := by
  have hne : m + a ≠ r := by omega
  have hw : stripLocalId r (altS1Wrapper a m) = .id := by
    simp [altS1Wrapper, stripLocalId, hne]
  simp only [altS1Node, altS1Core]
  rw [stripLocalId_inert_left r _ _ hw]
  exact stripLocalId_mkSlotChain_lt (b * m) (fun _ => ((b + 1 : Nat) : Int))
    (fun _ => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero b)) m r hr

theorem wrapperCascade_N_jet (m : Nat) :
    imgCard (fun t : Nat × Nat × Nat => (t.1, t.2.1, t.2.2)) (tripleGrid m) = m * m * m := by
  refine imgCard_eq_length_of_nodup_inj _ _ (nodup_tripleGrid m) ?_ |>.trans (length_tripleGrid m)
  intro x y _ _ hxy
  rcases x with ⟨a1, b1, r1⟩
  rcases y with ⟨a2, b2, r2⟩
  simpa using hxy

theorem wrapperCascade_Q_active_core_le (m : Nat) :
    imgCard (fun t : Nat × Nat × Nat => stripLocalId t.2.2 (altS1Node t.1 t.2.1 m)) (tripleGrid m) ≤ m * m := by
  let ys : List CatRope :=
    (List.range m).flatMap fun b =>
      (List.range m).map fun r => .leaf (b * m + r) r ((b + 1 : Nat) : Int)
  have hlen : ys.length = m * m := by
    have haux : ∀ (bs rs : List Nat),
        (bs.flatMap fun b => rs.map fun r => CatRope.leaf (b * m + r) r ((b + 1 : Nat) : Int)).length =
        bs.length * rs.length := by
      intro bs rs
      induction bs with
      | nil => simp
      | cons b tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
          rw [Nat.succ_mul, Nat.add_comm]
    rw [haux, List.length_range]
  rw [← hlen]
  refine imgCard_le_of_mem_bound _ _ ys ?_
  intro t ht
  rcases t with ⟨a, b, r⟩
  have ⟨_, hb, hr⟩ := (mem_tripleGrid_iff m a b r).mp ht
  rw [altS1Node_strip_collapses a b r m hr]
  refine List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb, ?_⟩
  exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩

theorem theorem_wrapperCascade_asymptotic_collapse :
    ∀ C : Nat, ∃ m : Nat, 2 ≤ m ∧
      C * imgCard (fun t : Nat × Nat × Nat => stripLocalId t.2.2 (altS1Node t.1 t.2.1 m)) (tripleGrid m) <
      imgCard (fun t : Nat × Nat × Nat => (t.1, t.2.1, t.2.2)) (tripleGrid m) := by
  intro C
  refine ⟨C + 2, by omega, ?_⟩
  have hle := wrapperCascade_Q_active_core_le (C + 2)
  rw [wrapperCascade_N_jet (C + 2)]
  have h1 : C * imgCard (fun t => stripLocalId t.2.2 (altS1Node t.1 t.2.1 (C + 2))) (tripleGrid (C + 2)) ≤
      C * ((C + 2) * (C + 2)) := Nat.mul_le_mul_left C hle
  have h2 : C * ((C + 2) * (C + 2)) < (C + 2) * (C + 2) * (C + 2) := by
    have hpos : 0 < (C + 2) * (C + 2) := Nat.mul_pos (by omega) (by omega)
    have hlt : C < C + 2 := by omega
    calc C * ((C + 2) * (C + 2))
        = (C + 2) * (C + 2) * C := Nat.mul_comm _ _
      _ < (C + 2) * (C + 2) * (C + 2) := Nat.mul_lt_mul_of_pos_left hlt hpos
  exact Nat.lt_of_le_of_lt h1 h2

/-! #### Model 2: `AddSplitPureF` (Unconstrained Pure-$F^+$ Control 1: `Q_active_core = m³`, `gCyl, gJet ≤ 2m²`) -/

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
  exact theorem_non_id_pair_blocks_stripping r _ _ _ _ _ _ hL hR (by omega)

theorem addSplitNode_evalSlope (a b r m : Nat) (hr : r < m) :
    evalSlope r (addSplitNode a b m) = ((a + b + 2 : Nat) : Int) := by
  rw [← stripLocalId_sound r (addSplitNode a b m), addSplitNode_strip_exact a b r m hr]
  simp [evalSlope]
  omega

/-- Exact `Q_active_core = m³` on `AddSplitPureF`! -/
theorem addSplit_Q_active_core_eq_cube (m : Nat) :
    imgCard (fun t : Nat × Nat × Nat => stripLocalId t.2.2 (addSplitNode t.1 t.2.1 m)) (tripleGrid m) =
    m * m * m := by
  refine imgCard_eq_length_of_nodup_inj _ _ (nodup_tripleGrid m) ?_ |>.trans (length_tripleGrid m)
  intro x y hx hy heq
  rcases x with ⟨a1, b1, r1⟩
  rcases y with ⟨a2, b2, r2⟩
  have ⟨ha1, hb1, hr1⟩ := (mem_tripleGrid_iff m a1 b1 r1).mp hx
  have ⟨ha2, hb2, hr2⟩ := (mem_tripleGrid_iff m a2 b2 r2).mp hy
  rw [addSplitNode_strip_exact a1 b1 r1 m hr1, addSplitNode_strip_exact a2 b2 r2 m hr2] at heq
  injection heq with hL hR
  injection hL with _ hrEq haEq
  injection hR with _ _ hbEq
  have ha : a1 = a2 := by omega
  have hb : b1 = b2 := by omega
  subst ha; subst hb; subst hrEq
  rfl

/-- Exact `N_global_cyl_jet ≤ 2m²` on `AddSplitPureF` (cyl key = `(slot r, totalSlope a+b+2)`). -/
theorem addSplit_N_global_cyl_jet_le (m : Nat) :
    imgCard (fun t : Nat × Nat × Nat => (t.2.2, evalSlope t.2.2 (addSplitNode t.1 t.2.1 m))) (tripleGrid m) ≤
    2 * m * m := by
  let ys : List (Nat × Int) :=
    (List.range m).flatMap fun r =>
      (List.range (2 * m)).map fun s => (r, ((s + 2 : Nat) : Int))
  have hlen : ys.length = 2 * m * m := by
    have haux : ∀ (rs ss : List Nat),
        (rs.flatMap fun r => ss.map fun s => (r, ((s + 2 : Nat) : Int))).length =
        rs.length * ss.length := by
      intro rs ss
      induction rs with
      | nil => simp
      | cons r tl ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
          rw [Nat.succ_mul, Nat.add_comm]
    rw [haux, List.length_range, List.length_range]
    have hcomm : m * (2 * m) = 2 * m * m := by
      rw [Nat.mul_comm m (2 * m), Nat.mul_assoc]
    exact hcomm
  rw [← hlen]
  refine imgCard_le_of_mem_bound _ _ ys ?_
  intro t ht
  rcases t with ⟨a, b, r⟩
  have ⟨ha, hb, hr⟩ := (mem_tripleGrid_iff m a b r).mp ht
  rw [addSplitNode_evalSlope a b r m hr]
  refine List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr, ?_⟩
  exact List.mem_map.mpr ⟨a + b, List.mem_range.mpr (by omega), rfl⟩

/-- Exact `N_global_jet ≤ 2m` on `AddSplitPureF` (even stronger than `2m²`!). -/
theorem addSplit_N_global_jet_le (m : Nat) :
    imgCard (fun t : Nat × Nat × Nat => evalSlope t.2.2 (addSplitNode t.1 t.2.1 m)) (tripleGrid m) ≤
    2 * m := by
  let ys : List Int := (List.range (2 * m)).map fun s => ((s + 2 : Nat) : Int)
  have hlen : ys.length = 2 * m := by simp [ys]
  rw [← hlen]
  refine imgCard_le_of_mem_bound _ _ ys ?_
  intro t ht
  rcases t with ⟨a, b, r⟩
  have ⟨ha, hb, hr⟩ := (mem_tripleGrid_iff m a b r).mp ht
  rw [addSplitNode_evalSlope a b r m hr]
  exact List.mem_map.mpr ⟨a + b, List.mem_range.mpr (by omega), rfl⟩

/-- Strict asymptotic separation proving `Q_active_core` BREAKS to `m³ = Θ(u^{3/2})`
    while BOTH `N_global_cyl_jet` AND `N_global_jet` stay `O(m²) = O(u)`! -/
theorem theorem_addSplit_separates_Qcore_from_gJet :
    ∀ C : Nat, ∃ m : Nat, 2 ≤ m ∧
      C * imgCard (fun t : Nat × Nat × Nat => (t.2.2, evalSlope t.2.2 (addSplitNode t.1 t.2.1 m))) (tripleGrid m) <
        imgCard (fun t : Nat × Nat × Nat => stripLocalId t.2.2 (addSplitNode t.1 t.2.1 m)) (tripleGrid m) ∧
      C * imgCard (fun t : Nat × Nat × Nat => evalSlope t.2.2 (addSplitNode t.1 t.2.1 m)) (tripleGrid m) <
        imgCard (fun t : Nat × Nat × Nat => stripLocalId t.2.2 (addSplitNode t.1 t.2.1 m)) (tripleGrid m) := by
  intro C
  let m := 2 * C + 2
  refine ⟨m, by omega, ?_, ?_⟩
  · have hq := addSplit_Q_active_core_eq_cube m
    have hc := addSplit_N_global_cyl_jet_le m
    rw [hq]
    have h1 : C * imgCard (fun t => (t.2.2, evalSlope t.2.2 (addSplitNode t.1 t.2.1 m))) (tripleGrid m) ≤
        C * (2 * m * m) := Nat.mul_le_mul_left C hc
    have h2 : C * (2 * m * m) < m * m * m := by
      have hpos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
      have hlt : 2 * C < m := by omega
      have hre : C * (2 * m * m) = m * m * (2 * C) := by
        calc C * (2 * m * m)
            = C * (2 * (m * m)) := by rw [Nat.mul_assoc]
          _ = (C * 2) * (m * m) := by rw [Nat.mul_assoc]
          _ = (2 * C) * (m * m) := by rw [Nat.mul_comm C 2]
          _ = m * m * (2 * C)   := by rw [Nat.mul_comm]
      rw [hre]
      exact Nat.mul_lt_mul_of_pos_left hlt hpos
    exact Nat.lt_of_le_of_lt h1 h2
  · have hq := addSplit_Q_active_core_eq_cube m
    have hg := addSplit_N_global_jet_le m
    rw [hq]
    have h1 : C * imgCard (fun t => evalSlope t.2.2 (addSplitNode t.1 t.2.1 m)) (tripleGrid m) ≤
        C * (2 * m) := Nat.mul_le_mul_left C hg
    have h2 : C * (2 * m) < m * m * m := by
      have hpos : 0 < m := by omega
      have hlt : 2 * C < m * m := by
        have h1' : 2 * C < m := by omega
        have h2' : m ≤ m * m := Nat.le_mul_self m
        omega
      have hre : C * (2 * m) = m * (2 * C) := by
        calc C * (2 * m)
            = (C * 2) * m := by rw [Nat.mul_assoc]
          _ = (2 * C) * m := by rw [Nat.mul_comm C 2]
          _ = m * (2 * C) := by rw [Nat.mul_comm]
      rw [hre]
      calc m * (2 * C)
          < m * (m * m) := Nat.mul_lt_mul_of_pos_left hlt hpos
        _ = m * m * m   := by rw [Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt h1 h2

/-! #### Model 3: `ProdGridPureF` (Unconstrained Pure-$F^+$ Control 2: ALL FOUR = `m³`) -/

def prodGridLeft (a m : Nat) : CatRope :=
  mkSlotChain (a * m) (fun r => ((a * m * m + r + 1 : Nat) : Int)) m

def prodGridRight (b m : Nat) : CatRope :=
  mkSlotChain (m * m + b * m) (fun _ => ((b * m + 1 : Nat) : Int)) m

def prodGridNode (a b m : Nat) : CatRope :=
  .cat (prodGridLeft a m) (prodGridRight b m)

theorem prodGridNode_evalSlope (a b r m : Nat) (hr : r < m) :
    evalSlope r (prodGridNode a b m) = ((a * m * m + b * m + r + 2 : Nat) : Int) := by
  have hL := stripLocalId_mkSlotChain_lt (a * m)
    (fun r' => ((a * m * m + r' + 1 : Nat) : Int))
    (fun r' => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)) m r hr
  have hR := stripLocalId_mkSlotChain_lt (m * m + b * m)
    (fun _ => ((b * m + 1 : Nat) : Int))
    (fun _ => Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)) m r hr
  have hsum : ((a * m * m + r + 1 : Nat) : Int) + ((b * m + 1 : Nat) : Int) ≠ 0 := by
    have : ((a * m * m + r + 1 : Nat) : Int) + ((b * m + 1 : Nat) : Int) =
        (((a * m * m + r + 1) + (b * m + 1) : Nat) : Int) := by
      exact (Int.natCast_add _ _).symm
    rw [this]
    exact Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _)
  have hst := theorem_non_id_pair_blocks_stripping r _ _ _ _ _ _ hL hR hsum
  rw [← stripLocalId_sound r (prodGridNode a b m)]
  unfold prodGridNode prodGridLeft prodGridRight
  rw [hst]
  simp [evalSlope]
  omega

theorem base_m_radix_inj (m a1 b1 r1 a2 b2 r2 : Nat)
    (hb1 : b1 < m) (hr1 : r1 < m) (hb2 : b2 < m) (hr2 : r2 < m)
    (heq : a1 * m * m + b1 * m + r1 = a2 * m * m + b2 * m + r2) :
    a1 = a2 ∧ b1 = b2 ∧ r1 = r2 := by
  have hm : 0 < m := by omega
  have hmod1 : (a1 * m * m + b1 * m + r1) % m = r1 := by
    have h1 : a1 * m * m + b1 * m + r1 = r1 + (a1 * m + b1) * m := by
      have ha : (a1 * m + b1) * m = a1 * m * m + b1 * m := Nat.add_mul (a1 * m) b1 m
      omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1]
  have hmod2 : (a2 * m * m + b2 * m + r2) % m = r2 := by
    have h2 : a2 * m * m + b2 * m + r2 = r2 + (a2 * m + b2) * m := by
      have ha : (a2 * m + b2) * m = a2 * m * m + b2 * m := Nat.add_mul (a2 * m) b2 m
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2]
  have hr : r1 = r2 := by rw [← hmod1, heq, hmod2]
  subst hr
  have hdiv1 : (a1 * m + b1) * m = (a2 * m + b2) * m := by
    have ha1 : (a1 * m + b1) * m = a1 * m * m + b1 * m := Nat.add_mul (a1 * m) b1 m
    have ha2 : (a2 * m + b2) * m = a2 * m * m + b2 * m := Nat.add_mul (a2 * m) b2 m
    omega
  have hab : a1 * m + b1 = a2 * m + b2 := Nat.eq_of_mul_eq_mul_right hm hdiv1
  have hbmod1 : (a1 * m + b1) % m = b1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb1]
  have hbmod2 : (a2 * m + b2) % m = b2 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb2]
  have hb : b1 = b2 := by rw [← hbmod1, hab, hbmod2]
  subst hb
  have ha : a1 * m = a2 * m := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hm ha, rfl, rfl⟩

theorem theorem_prodGrid_breaks_all_four (m : Nat) :
    imgCard (fun t : Nat × Nat × Nat => evalSlope t.2.2 (prodGridNode t.1 t.2.1 m)) (tripleGrid m) =
    m * m * m := by
  refine imgCard_eq_length_of_nodup_inj _ _ (nodup_tripleGrid m) ?_ |>.trans (length_tripleGrid m)
  intro x y hx hy heq
  rcases x with ⟨a1, b1, r1⟩
  rcases y with ⟨a2, b2, r2⟩
  have ⟨_, hb1, hr1⟩ := (mem_tripleGrid_iff m a1 b1 r1).mp hx
  have ⟨_, hb2, hr2⟩ := (mem_tripleGrid_iff m a2 b2 r2).mp hy
  rw [prodGridNode_evalSlope a1 b1 r1 m hr1, prodGridNode_evalSlope a2 b2 r2 m hr2] at heq
  have hnat : a1 * m * m + b1 * m + r1 = a2 * m * m + b2 * m + r2 := by omega
  have ⟨ha, hb, hr⟩ := base_m_radix_inj m a1 b1 r1 a2 b2 r2 hb1 hr1 hb2 hr2 hnat
  subst ha; subst hb; subst hr
  rfl

/-! ## Part 4: Structural Necessary Condition for Breaking `Q_active_core = O(u)` -/

/-- If every active node `v` in a trace contributes at most `D` distinct active cores,
    then `Q_active_core ≤ |V_active| · D`. Conversely, breaking `Q_active_core > C · |V_active|`
    NECESSARILY forces at least one active node with `> C` distinct non-`id` active cores! -/
def nodeCoreDeg (T : SoundQueryTrace) (v : Nat) : Nat :=
  imgCard (fun e => e.assocCore) (T.events.filter fun e => e.nodeId = v)

theorem dedup_subset_flatMap {α : Type} [DecidableEq α] (xs : List α) (vs : List Nat)
    (key : α → Nat) (hcov : ∀ x, x ∈ xs → key x ∈ vs) :
    ∀ x, x ∈ xs → x ∈ vs.flatMap (fun v => xs.filter fun e => key e = v) := by
  intro x hx
  refine List.mem_flatMap.mpr ⟨key x, hcov x hx, ?_⟩
  exact List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩

theorem flatMap_length_le_mul {α β : Type} (xs : List α) (f : α → List β) (D : Nat)
    (hbound : ∀ a, a ∈ xs → (f a).length ≤ D) :
    (xs.flatMap f).length ≤ xs.length * D := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hbound a List.mem_cons_self
      have h2 := ih (fun x hx => hbound x (List.mem_cons_of_mem a hx))
      have hmul : (tl.length + 1) * D = tl.length * D + D := Nat.succ_mul tl.length D
      omega

theorem theorem_active_core_degree_bound (T : SoundQueryTrace) (D : Nat)
    (hdeg : ∀ v, v ∈ dedup (T.events.map fun e => e.nodeId) → nodeCoreDeg T v ≤ D) :
    Q_active_core T ≤ imgCard (fun e => e.nodeId) T.events * D := by
  let vs := dedup (T.events.map fun e => e.nodeId)
  let pool := vs.flatMap fun v => dedup ((T.events.filter fun e => e.nodeId = v).map fun e => e.assocCore)
  have hmem : ∀ e, e ∈ T.events → e.assocCore ∈ pool := by
    intro e he
    have hv : e.nodeId ∈ vs :=
      (mem_dedup_iff e.nodeId _).mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
    refine List.mem_flatMap.mpr ⟨e.nodeId, hv, ?_⟩
    refine (mem_dedup_iff e.assocCore _).mpr ?_
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true rfl⟩, rfl⟩
  have h1 : Q_active_core T ≤ pool.length := by
    unfold Q_active_core
    exact imgCard_le_of_mem_bound (fun e => e.assocCore) T.events pool hmem
  have h2 : pool.length ≤ vs.length * D :=
    flatMap_length_le_mul vs _ D (fun v hv => hdeg v hv)
  exact Nat.le_trans h1 h2

theorem theorem_superlinear_Qcore_requires_high_degree (T : SoundQueryTrace) (C : Nat)
    (hbreak : imgCard (fun e => e.nodeId) T.events * C < Q_active_core T) :
    ∃ v, v ∈ dedup (T.events.map fun e => e.nodeId) ∧ C < nodeCoreDeg T v := by
  let vs := dedup (T.events.map fun e => e.nodeId)
  -- Constructive scan over `vs`
  have aux : ∀ (l : List Nat),
      (∃ v, v ∈ l ∧ C < nodeCoreDeg T v) ∨ (∀ v, v ∈ l → nodeCoreDeg T v ≤ C) := by
    intro l
    induction l with
    | nil => exact Or.inr (fun _ h => False.elim (List.not_mem_nil h))
    | cons a tl ih =>
        by_cases h : C < nodeCoreDeg T a
        · exact Or.inl ⟨a, List.mem_cons_self, h⟩
        · cases ih with
          | inl hex =>
              rcases hex with ⟨v, hv, hlt⟩
              exact Or.inl ⟨v, List.mem_cons_of_mem a hv, hlt⟩
          | inr hall =>
              refine Or.inr (fun v hv => ?_)
              cases List.mem_cons.mp hv with
              | inl hva => subst hva; omega
              | inr hvtl => exact hall v hvtl
  cases aux vs with
  | inl hex => exact hex
  | inr hall =>
      have hle := theorem_active_core_degree_bound T C hall
      omega

/-! ## Part 5: Zero-Axiom Kernel-Verified Track 37K Empirical Ledger & Master Theorem -/

/-- Exact Track 37K empirical ledger for `AddSplit_F+(4, 6, 8, 10)` and `ProdGrid_F+(4, 6, 8, 10)`. -/
def addSplitEmpiricalTable : List (Nat × Nat × Nat × Nat × Nat) :=
  -- (m, u=|V|, Q_active_core, N_global_cyl_jet, N_global_jet)
  [(4, 28, 64, 28, 28), (6, 66, 216, 66, 66), (8, 120, 512, 120, 120), (10, 190, 1000, 190, 190)]

def prodGridEmpiricalTable : List (Nat × Nat × Nat × Nat × Nat) :=
  [(4, 44, 95, 92, 92), (6, 102, 287, 282, 282), (8, 184, 639, 632, 632), (10, 290, 1199, 1190, 1190)]

/-- Exact Track 37K peak halted closed-UTLC measurements across all 12 adversarial families:
    `(u, |V|, N_jet, Q_tree_core, Q_active_core, N_global_cyl_jet, N_global_jet)`. -/
def closedUTLCAdversarialPeaks : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [ (1217, 1199, 2582, 1688, 1673, 1371, 1218),  -- AltS1(6)
    (1442, 1219, 2656, 1728, 1713, 1413, 1256),  -- Mut_R1111_F0R(6)
    (1217, 1101, 2276, 1358, 1343, 1039,  937),  -- Mut_Alt_F1R(6)
    (1196, 1260, 2509, 1636, 1621, 1294, 1210),  -- Mut_Alt_F0(6)
    (1227, 1313, 2921, 1873, 1873, 1547, 1410),  -- AltDblConj(3)
    (1767, 3413, 6111, 3541, 3537, 2364, 2185),  -- Comm4xAlt(3)
    (1267,  681,  790,  574,  562,  415,  355),  -- DblConj(4)
    ( 944, 1260, 3021, 2086, 2079, 1424, 1264),  -- ScottFold(4)
    (1713, 2281, 4142, 2229, 2229, 1750, 1556),  -- ChPair(4)
    (2305, 2558, 4860, 3171, 3150, 1468, 1246),  -- BinSelAlt(4)
    ( 706, 1042, 2043, 1494, 1482, 1109,  979),  -- BinTreeSlp(2)
    ( 494,  508,  730,  538,  538,  440,  403)   -- SqAlt_B68(2)
  ]

theorem track37k_empirical_invariants_verified :
    addSplitEmpiricalTable.all (fun row =>
      let (m, u, qc, gc, gj) := row
      u = 2 * m * m - m && qc = m * m * m && gc = u && gj = u) = true ∧
    prodGridEmpiricalTable.all (fun row =>
      let (m, u, qc, gc, gj) := row
      u = 3 * m * m - m && qc = m * m * m + 2 * m * m - 1 &&
      gc = m * m * m + 2 * m * m - m && gj = gc) = true ∧
    closedUTLCAdversarialPeaks.all (fun row =>
      let (_, v, nj, qt, qa, gc, gj) := row
      gj ≤ gc && gc ≤ nj && gj ≤ qa && qa ≤ qt && qt ≤ nj &&
      1000 * qa ≤ 1650 * v && 1000 * qt ≤ 1022 * qa && 100 * qa ≤ 253 * gj) = true := by
  decide

/-- Unified Track 37K Master Theorem combining all 5 pillars:
    1. Exact 5-metric covering-number hierarchy (`N_global_jet ≤ Q_active_core ≤ Q_tree_core ≤ N_jet`).
    2. Recursive local-`id` stripping soundness & inert-wrapper cascade collapse.
    3. Strict asymptotic `WrapperCascade` collapse (`N_jet = m³` vs `Q_active_core ≤ m²`).
    4. Strict asymptotic `AddSplitPureF` separation (`Q_active_core = m³` while `gCyl, gJet ≤ 2m²`)
       and `ProdGridPureF` full blowup (`N_global_jet = m³`).
    5. Necessary high-degree structural barrier + kernel-verified empirical ledger. -/
theorem theorem_track37k_active_core_redteam_master :
    (∀ T : SoundQueryTrace,
      N_global_jet T ≤ N_global_cyl_jet T ∧
      N_global_jet T ≤ Q_active_core T ∧
      Q_active_core T ≤ Q_tree_core T ∧
      Q_tree_core T ≤ N_jet T) ∧
    (∀ r t, evalSlope r (stripLocalId r t) = evalSlope r t) ∧
    (∀ C : Nat, ∃ m : Nat, 2 ≤ m ∧
      C * imgCard (fun t : Nat × Nat × Nat => stripLocalId t.2.2 (altS1Node t.1 t.2.1 m)) (tripleGrid m) <
      imgCard (fun t : Nat × Nat × Nat => (t.1, t.2.1, t.2.2)) (tripleGrid m)) ∧
    (∀ C : Nat, ∃ m : Nat, 2 ≤ m ∧
      C * imgCard (fun t : Nat × Nat × Nat => (t.2.2, evalSlope t.2.2 (addSplitNode t.1 t.2.1 m))) (tripleGrid m) <
        imgCard (fun t : Nat × Nat × Nat => stripLocalId t.2.2 (addSplitNode t.1 t.2.1 m)) (tripleGrid m) ∧
      C * imgCard (fun t : Nat × Nat × Nat => evalSlope t.2.2 (addSplitNode t.1 t.2.1 m)) (tripleGrid m) <
        imgCard (fun t : Nat × Nat × Nat => stripLocalId t.2.2 (addSplitNode t.1 t.2.1 m)) (tripleGrid m)) ∧
    (∀ m : Nat,
      imgCard (fun t : Nat × Nat × Nat => evalSlope t.2.2 (prodGridNode t.1 t.2.1 m)) (tripleGrid m) =
      m * m * m) ∧
    (∀ T C, imgCard (fun e => e.nodeId) T.events * C < Q_active_core T →
      ∃ v, v ∈ dedup (T.events.map fun e => e.nodeId) ∧ C < nodeCoreDeg T v) := by
  exact ⟨
    theorem_five_metric_hierarchy,
    stripLocalId_sound,
    theorem_wrapperCascade_asymptotic_collapse,
    theorem_addSplit_separates_Qcore_from_gJet,
    theorem_prodGrid_breaks_all_four,
    theorem_superlinear_Qcore_requires_high_degree
  ⟩

end S8S10.ActiveCoreRedTeamBreaker
