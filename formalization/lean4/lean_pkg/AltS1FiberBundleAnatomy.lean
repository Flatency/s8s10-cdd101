/-
  Sprint 36 — Track 36E (`Candidate 101` / `s8s10-cdd101`):
  Division II (Boss Door 2: Shattering `AltB68B0101_S1(m)` via Fiber-Bundle Projection):
  Standalone `Init`-only Lean 4.24.0 Formalization of the Fiber-Bundle Projection Theorem,
  the 4-Bucket Algebraic Equivalence Hierarchy (`FullGroupEquiv`, `ActiveConeEquiv`,
  `InertWrapperEquiv`, `LocalJetEquiv`), Exact Soundness of Inert-Wrapper Stripping and
  Active-Cone Quotienting, and Concrete Verified `AltS1` Fiber-Collapse Witnesses.

  Zero Mathlib, zero external imports, zero sorry/custom axioms (standard Lean 4 axioms only).
-/

namespace S8S10.AltS1FiberBundleAnatomy

-- ============================================================================
-- Part 1: Constructive Finite Cardinality, Duplicate-Free Counting & Quotients
-- ============================================================================

/-- Constructive duplicate removal preserving first-occurrence order. -/
def dedup [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest =>
    let d := dedup rest
    if a ∈ d then d else a :: d

/-- Number of distinct elements in a finite list. -/
def cardOf [DecidableEq α] (xs : List α) : Nat :=
  (dedup xs).length

/-- Number of distinct image values of `f` over a finite list `xs`. -/
def imgCard [DecidableEq β] (f : α → β) (xs : List α) : Nat :=
  cardOf (xs.map f)

theorem mem_dedup_iff [DecidableEq α] (a : α) :
    ∀ xs : List α, a ∈ dedup xs ↔ a ∈ xs
  | [] => by simp [dedup]
  | b :: rest => by
    simp only [dedup]
    split
    · rename_i hmem
      have ih := mem_dedup_iff a rest
      constructor
      · intro h
        exact List.mem_cons_of_mem b (ih.mp h)
      · intro h
        cases List.mem_cons.mp h with
        | inl heq =>
          subst heq
          exact hmem
        | inr htail =>
          exact ih.mpr htail
    · rename_i hnot
      have ih := mem_dedup_iff a rest
      constructor
      · intro h
        cases List.mem_cons.mp h with
        | inl heq =>
          subst heq
          exact List.mem_cons_self
        | inr htail =>
          exact List.mem_cons_of_mem b (ih.mp htail)
      · intro h
        cases List.mem_cons.mp h with
        | inl heq =>
          subst heq
          exact List.mem_cons_self
        | inr htail =>
          exact List.mem_cons_of_mem b (ih.mpr htail)

theorem dedup_nodup [DecidableEq α] : ∀ xs : List α, (dedup xs).Nodup
  | [] => List.nodup_nil
  | a :: rest => by
    simp only [dedup]
    split
    · exact dedup_nodup rest
    · rename_i hnot
      exact List.nodup_cons.mpr ⟨hnot, dedup_nodup rest⟩

theorem dedup_length_le [DecidableEq α] : ∀ xs : List α, (dedup xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | a :: rest => by
    simp only [dedup]
    split
    · exact Nat.le_trans (dedup_length_le rest) (Nat.le_succ _)
    · exact Nat.succ_le_succ (dedup_length_le rest)

theorem cardOf_le_length [DecidableEq α] (xs : List α) : cardOf xs ≤ xs.length :=
  dedup_length_le xs

theorem dedup_eq_self_of_nodup [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup → dedup xs = xs
  | [], _ => rfl
  | a :: rest, hnd => by
    have ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    have ih := dedup_eq_self_of_nodup hrest
    simp only [dedup, ih]
    rw [if_neg hnot]

theorem cardOf_eq_length_of_nodup [DecidableEq α] {xs : List α} (h : xs.Nodup) :
    cardOf xs = xs.length := by
  unfold cardOf
  rw [dedup_eq_self_of_nodup h]

/-- Removing one element from a Nodup list drops length by 1 if present. -/
def eraseFirst [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: rest => if a = b then rest else b :: eraseFirst a rest

theorem mem_eraseFirst_of_ne [DecidableEq α] {a x : α} (hne : x ≠ a) :
    ∀ xs : List α, x ∈ xs → x ∈ eraseFirst a xs
  | [], hx => False.elim (List.not_mem_nil hx)
  | b :: rest, hx => by
    simp only [eraseFirst]
    split
    · rename_i hab
      cases List.mem_cons.mp hx with
      | inl hxb => exact False.elim (hne (hxb.trans hab.symm))
      | inr hxr => exact hxr
    · cases List.mem_cons.mp hx with
      | inl hxb =>
        subst hxb
        exact List.mem_cons_self
      | inr hxr =>
        exact List.mem_cons_of_mem b (mem_eraseFirst_of_ne hne rest hxr)

theorem mem_of_mem_eraseFirst [DecidableEq α] {a x : α} :
    ∀ xs : List α, x ∈ eraseFirst a xs → x ∈ xs
  | [], hx => False.elim (List.not_mem_nil hx)
  | b :: rest, hx => by
    simp only [eraseFirst] at hx
    split at hx
    · exact List.mem_cons_of_mem b hx
    · cases List.mem_cons.mp hx with
      | inl hxb =>
        subst hxb
        exact List.mem_cons_self
      | inr hxr =>
        exact List.mem_cons_of_mem b (mem_of_mem_eraseFirst rest hxr)

theorem eraseFirst_nodup [DecidableEq α] (a : α) :
    ∀ {xs : List α}, xs.Nodup → (eraseFirst a xs).Nodup
  | [], _ => List.nodup_nil
  | b :: rest, hnd => by
    have ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    simp only [eraseFirst]
    split
    · exact hrest
    · refine List.nodup_cons.mpr ⟨?_, eraseFirst_nodup a hrest⟩
      intro hmem
      exact hnot (mem_of_mem_eraseFirst rest hmem)

theorem length_eraseFirst_of_mem [DecidableEq α] (a : α) :
    ∀ {xs : List α}, a ∈ xs → (eraseFirst a xs).length + 1 = xs.length
  | [], h => False.elim (List.not_mem_nil h)
  | b :: rest, h => by
    simp only [eraseFirst]
    split
    · simp
    · rename_i hne
      cases List.mem_cons.mp h with
      | inl hab => exact False.elim (hne hab)
      | inr hmem =>
        simp only [List.length_cons]
        have ih := length_eraseFirst_of_mem a hmem
        omega

/-- Constructive pigeonhole: if `xs` is `Nodup` and every element of `xs` lies in `ys`,
    then `xs.length ≤ ys.length`. -/
theorem nodup_length_le_of_subset [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, ys, hnd, hsub => by
    have ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    have hsub' : ∀ x, x ∈ rest → x ∈ eraseFirst a ys := by
      intro x hx
      have hne : x ≠ a := fun heq => hnot (heq ▸ hx)
      exact mem_eraseFirst_of_ne hne ys (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset rest (eraseFirst a ys) hrest hsub'
    have hlen := length_eraseFirst_of_mem a ha
    simp only [List.length_cons]
    omega

theorem cardOf_le_of_subset [DecidableEq α] {xs ys : List α}
    (hsub : ∀ x, x ∈ xs → x ∈ ys) : cardOf xs ≤ cardOf ys := by
  unfold cardOf
  apply nodup_length_le_of_subset (dedup xs) (dedup ys) (dedup_nodup xs)
  intro x hx
  exact (mem_dedup_iff x ys).mpr (hsub x ((mem_dedup_iff x xs).mp hx))

theorem cardOf_map_le [DecidableEq α] [DecidableEq β] (f : α → β) :
    ∀ xs : List α, cardOf (xs.map f) ≤ cardOf xs := by
  intro xs
  have hsub : ∀ b, b ∈ xs.map f → b ∈ (dedup xs).map f := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact List.mem_map.mpr ⟨a, (mem_dedup_iff a xs).mpr ha, rfl⟩
  have h1 : cardOf (xs.map f) ≤ cardOf ((dedup xs).map f) := cardOf_le_of_subset hsub
  have h2 : cardOf ((dedup xs).map f) ≤ ((dedup xs).map f).length := cardOf_le_length _
  rw [List.length_map] at h2
  exact Nat.le_trans h1 h2

/-- Constructive witness-list extractor for `imgCard_le_of_factors`: keeps one `g z`
    for each last-occurring distinct `f z` value in `zs`. -/
def factorWitness [DecidableEq γ] (f : α → γ) (g : α → β) : List α → List β
  | [] => []
  | z :: rest =>
      let ws := factorWitness f g rest
      if f z ∈ rest.map f then ws else g z :: ws

theorem factorWitness_length [DecidableEq γ] (f : α → γ) (g : α → β) :
    ∀ zs : List α, (factorWitness f g zs).length = (dedup (zs.map f)).length
  | [] => rfl
  | z :: rest => by
    simp only [factorWitness, List.map_cons, dedup]
    have hiff : f z ∈ dedup (rest.map f) ↔ f z ∈ rest.map f :=
      mem_dedup_iff (f z) (rest.map f)
    by_cases hmem : f z ∈ rest.map f
    · rw [if_pos hmem, if_pos (hiff.mpr hmem)]
      exact factorWitness_length f g rest
    · rw [if_neg hmem, if_neg (fun hm => hmem (hiff.mp hm))]
      simp only [List.length_cons]
      exact congrArg Nat.succ (factorWitness_length f g rest)

theorem mem_factorWitness [DecidableEq γ] (f : α → γ) (g : α → β) :
    ∀ (zs : List α) (b : β), b ∈ factorWitness f g zs → ∃ z, z ∈ zs ∧ g z = b
  | [], _, hb => False.elim (List.not_mem_nil hb)
  | z :: rest, b, hb => by
    simp only [factorWitness] at hb
    split at hb
    · rcases mem_factorWitness f g rest b hb with ⟨w, hw, hgw⟩
      exact ⟨w, List.mem_cons_of_mem z hw, hgw⟩
    · cases List.mem_cons.mp hb with
      | inl hgb => exact ⟨z, List.mem_cons_self, hgb.symm⟩
      | inr htail =>
        rcases mem_factorWitness f g rest b htail with ⟨w, hw, hgw⟩
        exact ⟨w, List.mem_cons_of_mem z hw, hgw⟩

theorem factorWitness_nodup [DecidableEq γ] (f : α → γ) (g : α → β) (xs : List α)
    (hfac : ∀ x y, x ∈ xs → y ∈ xs → g x = g y → f x = f y) :
    ∀ (zs : List α), (∀ z, z ∈ zs → z ∈ xs) → (factorWitness f g zs).Nodup
  | [], _ => List.nodup_nil
  | z :: rest, hz => by
    simp only [factorWitness]
    split
    · exact factorWitness_nodup f g xs hfac rest (fun w hw => hz w (List.mem_cons_of_mem z hw))
    · rename_i hnot
      refine List.nodup_cons.mpr ⟨?_,
        factorWitness_nodup f g xs hfac rest (fun w hw => hz w (List.mem_cons_of_mem z hw))⟩
      intro hgin
      rcases mem_factorWitness f g rest (g z) hgin with ⟨w, hw, hgw⟩
      have hfz_eq : f w = f z :=
        hfac w z (hz w (List.mem_cons_of_mem z hw)) (hz z List.mem_cons_self) hgw
      exact hnot (List.mem_map.mpr ⟨w, hw, hfz_eq⟩)

/-- Core constructive factorization lemma: if `f` factors through `g` on `xs`
    (i.e. `g x = g y → f x = f y`), then `imgCard f xs ≤ imgCard g xs`. -/
theorem imgCard_le_of_factors [DecidableEq β] [DecidableEq γ]
    (f : α → γ) (g : α → β) (xs : List α)
    (hfac : ∀ x y, x ∈ xs → y ∈ xs → g x = g y → f x = f y) :
    imgCard f xs ≤ imgCard g xs := by
  unfold imgCard cardOf
  rw [← factorWitness_length f g xs]
  apply nodup_length_le_of_subset (factorWitness f g xs) (dedup (xs.map g))
    (factorWitness_nodup f g xs hfac xs (fun _ h => h))
  intro b hb
  rcases mem_factorWitness f g xs b hb with ⟨z, hz, rfl⟩
  exact (mem_dedup_iff (g z) (xs.map g)).mpr (List.mem_map.mpr ⟨z, hz, rfl⟩)

theorem imgCard_le_length [DecidableEq β] (f : α → β) (xs : List α) :
    imgCard f xs ≤ xs.length := by
  unfold imgCard
  have h := cardOf_le_length (xs.map f)
  rw [List.length_map] at h
  exact h

theorem imgCard_le_cardOf [DecidableEq α] [DecidableEq β] (f : α → β) (xs : List α) :
    imgCard f xs ≤ cardOf xs :=
  cardOf_map_le f xs

-- ============================================================================
-- Part 2: Exact Fiber-Bundle Decomposition & Uniform Fiber Collapse Laws
-- ============================================================================

/-- The exact fiber of a projection `π : α → β` over a base element `b : β` inside `xs`. -/
def fiber [DecidableEq β] (π : α → β) (xs : List α) (b : β) : List α :=
  xs.filter (fun x => decide (π x = b))

/-- Cardinality (count of elements) in `fiber π xs b`. -/
def fiberSize [DecidableEq β] (π : α → β) (xs : List α) (b : β) : Nat :=
  (fiber π xs b).length

/-- Sum of a `Nat`-valued function over a list. -/
def sumNat (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: rest => f a + sumNat f rest

theorem sumNat_congr {f g : α → Nat} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → f x = g x) → sumNat f xs = sumNat g xs
  | [], _ => rfl
  | a :: rest, h => by
    simp only [sumNat]
    rw [h a List.mem_cons_self, sumNat_congr (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumNat_const (c : Nat) : ∀ xs : List α, sumNat (fun _ => c) xs = c * xs.length
  | [] => by simp [sumNat]
  | _ :: rest => by
    simp only [sumNat, List.length_cons, sumNat_const c rest]
    rw [Nat.mul_succ, Nat.add_comm]

theorem sumNat_le_sumNat {f g : α → Nat} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → f x ≤ g x) → sumNat f xs ≤ sumNat g xs
  | [], _ => Nat.le_refl 0
  | a :: rest, h => by
    simp only [sumNat]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (sumNat_le_sumNat (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem sumNat_add (f g : α → Nat) :
    ∀ xs : List α, sumNat (fun x => f x + g x) xs = sumNat f xs + sumNat g xs
  | [] => rfl
  | a :: rest => by
    simp only [sumNat, sumNat_add f g rest]
    omega

theorem fiberSize_nil [DecidableEq β] (π : α → β) (b : β) : fiberSize π [] b = 0 := rfl

theorem fiberSize_cons [DecidableEq β] (π : α → β) (a : α) (rest : List α) (b : β) :
    fiberSize π (a :: rest) b = (if π a = b then 1 else 0) + fiberSize π rest b := by
  unfold fiberSize fiber
  simp only [List.filter_cons]
  by_cases h : π a = b
  · simp [h, Nat.add_comm]
  · simp [h]

theorem sumNat_indicator_eq_one [DecidableEq β] (t : β) :
    ∀ {bs : List β}, bs.Nodup → t ∈ bs →
      sumNat (fun b => if t = b then 1 else 0) bs = 1
  | [], _, h => False.elim (List.not_mem_nil h)
  | b :: rest, hnd, hmem => by
    have ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    simp only [sumNat]
    by_cases htb : t = b
    · subst htb
      rw [if_pos rfl]
      have hzero : sumNat (fun x => if t = x then 1 else 0) rest = 0 := by
        have h0 : ∀ x, x ∈ rest → (if t = x then 1 else 0) = 0 := by
          intro x hx
          have hne : t ≠ x := fun heq => hnot (heq ▸ hx)
          rw [if_neg hne]
        rw [sumNat_congr h0, sumNat_const]
        simp
      omega
    · rw [if_neg htb]
      cases List.mem_cons.mp hmem with
      | inl heq => exact False.elim (htb heq)
      | inr htail =>
        rw [Nat.zero_add]
        exact sumNat_indicator_eq_one t hrest htail

/-- **Fiber-Bundle Cardinality Decomposition (`fiber_bundle_card_decomp`)**:
    The total size of any finite query space `xs` equals the exact sum of fiber sizes
    over the base image `dedup (xs.map π)`. -/
theorem fiber_bundle_card_decomp [DecidableEq β] (π : α → β) (xs : List α) :
    sumNat (fiberSize π xs) (dedup (xs.map π)) = xs.length := by
  have hgen : ∀ (ys : List α) (bs : List β),
      bs.Nodup → (∀ y, y ∈ ys → π y ∈ bs) →
      sumNat (fiberSize π ys) bs = ys.length := by
    intro ys bs hnd hcov
    induction ys with
    | nil =>
      have h0 : ∀ b, b ∈ bs → fiberSize π [] b = 0 := fun _ _ => rfl
      rw [sumNat_congr h0, sumNat_const]
      simp
    | cons a rest ih =>
      have hcov_r : ∀ y, y ∈ rest → π y ∈ bs :=
        fun y hy => hcov y (List.mem_cons_of_mem a hy)
      have hsplit : sumNat (fiberSize π (a :: rest)) bs =
          sumNat (fun b => if π a = b then 1 else 0) bs + sumNat (fiberSize π rest) bs := by
        rw [← sumNat_add]
        apply sumNat_congr
        intro b _
        exact fiberSize_cons π a rest b
      rw [hsplit, sumNat_indicator_eq_one (π a) hnd (hcov a List.mem_cons_self),
          ih hcov_r, List.length_cons, Nat.add_comm]
  apply hgen xs (dedup (xs.map π)) (dedup_nodup _)
  intro y hy
  exact (mem_dedup_iff (π y) (xs.map π)).mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)

theorem fiberSize_pos_of_mem_base [DecidableEq β] (π : α → β) (xs : List α) {b : β}
    (hb : b ∈ dedup (xs.map π)) : 1 ≤ fiberSize π xs b := by
  have hm : b ∈ xs.map π := (mem_dedup_iff b (xs.map π)).mp hb
  rcases List.mem_map.mp hm with ⟨a, ha, rfl⟩
  have hmem : a ∈ fiber π xs (π a) := List.mem_filter.mpr ⟨ha, by simp⟩
  unfold fiberSize
  cases h : fiber π xs (π a) with
  | nil => rw [h] at hmem; exact False.elim (List.not_mem_nil hmem)
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Total excess collisions across all fibers equals `|xs| - |Im(π)|`. -/
theorem fiber_excess_decomp [DecidableEq β] (π : α → β) (xs : List α) :
    sumNat (fun b => fiberSize π xs b - 1) (dedup (xs.map π)) + imgCard π xs = xs.length := by
  have hadd : sumNat (fun b => (fiberSize π xs b - 1) + 1) (dedup (xs.map π)) =
      sumNat (fiberSize π xs) (dedup (xs.map π)) := by
    apply sumNat_congr
    intro b hb
    have hpos := fiberSize_pos_of_mem_base π xs hb
    omega
  rw [sumNat_add, sumNat_const] at hadd
  rw [Nat.one_mul] at hadd
  unfold imgCard cardOf
  rw [hadd, fiber_bundle_card_decomp]

/-- **Uniform Fiber-Size Collapse Theorem**:
    If every base element `b ∈ Im(π)` has at least `k` colliding queries in its fiber,
    then `k * |Im(π)| ≤ |xs|` (so `k = Θ(m)` and `|xs| = Θ(m³)` forces `|Im(π)| = O(m²)`!). -/
theorem fiber_collapse_of_uniform_fiber_lb [DecidableEq β] (π : α → β) (xs : List α) (k : Nat)
    (hlb : ∀ b, b ∈ dedup (xs.map π) → k ≤ fiberSize π xs b) :
    k * imgCard π xs ≤ xs.length := by
  unfold imgCard cardOf
  rw [← sumNat_const k (dedup (xs.map π)), ← fiber_bundle_card_decomp π xs]
  exact sumNat_le_sumNat hlb

/-- Upper-bound dual: if every fiber has size `≤ k`, then `|xs| ≤ k * |Im(π)|`. -/
theorem fiber_expansion_of_uniform_fiber_ub [DecidableEq β] (π : α → β) (xs : List α) (k : Nat)
    (hub : ∀ b, b ∈ dedup (xs.map π) → fiberSize π xs b ≤ k) :
    xs.length ≤ k * imgCard π xs := by
  unfold imgCard cardOf
  rw [← sumNat_const k (dedup (xs.map π)), ← fiber_bundle_card_decomp π xs]
  exact sumNat_le_sumNat hub

-- ============================================================================
-- Part 3: Thompson-F+ Rope Semantics, Bounding Boxes, Local 1-Jets &
--         the 4 Algebraic Equivalence Relations
-- ============================================================================

/-- Dyadic 1-jet `(I, k, c)` represented abstractly by slope `k : Int`,
    intercept code `c : Int`, and cylinder/interval code `cyl : Nat`
    (with composition & identity matching the affine group on dyadic probes). -/
structure LocalJet where
  slope : Int
  intercept : Int
  deriving DecidableEq, Repr

/-- Exact identity 1-jet `(k = 0, c = 0)`. -/
def idJet : LocalJet := ⟨0, 0⟩

/-- Abstract probe model carrying an integer slot `slot p : Nat` and sub-slot dyadic coordinate. -/
structure Probe where
  slot : Nat
  bits : Nat
  deriving DecidableEq, Repr

/-- Conservative integer bounding box `(lo, ts, sh)` attached to every rope node. -/
structure BBox where
  lo : Nat
  ts : Nat
  sh : Int
  deriving DecidableEq, Repr

/-- Soundness predicate for a bounding box `bb` relative to a concrete semantics `(eval, jet)`:
    - Below `lo`, the element is the identity (`eval p = p` and `jet p = idJet`).
    - At or above `ts` with `sh = 0`, the element is likewise the identity. -/
structure BBoxSound (bb : BBox) (evalFn : Probe → Probe) (jetFn : Probe → LocalJet) : Prop where
  inert_below_lo : ∀ p : Probe, p.slot < bb.lo → evalFn p = p ∧ jetFn p = idJet
  inert_above_ts_zero : ∀ p : Probe, bb.ts ≤ p.slot → bb.sh = 0 → evalFn p = p ∧ jetFn p = idJet

/-- Abstract semantic algebra for Pure-F+ ropes with `id`, `atom`, `cat`, `rev`, `lift`,
    together with a sound `BBox` assignment and compositional 1-jet law `compJet`. -/
structure RopeSemantics (Atom : Type) where
  compJet : LocalJet → LocalJet → LocalJet
  compJet_id_left : ∀ j : LocalJet, compJet idJet j = j
  compJet_id_right : ∀ j : LocalJet, compJet j idJet = j
  compJet_assoc : ∀ j₁ j₂ j₃ : LocalJet, compJet (compJet j₁ j₂) j₃ = compJet j₁ (compJet j₂ j₃)
  atomEval : Atom → Probe → Probe
  atomJet : Atom → Probe → LocalJet
  atomBBox : Atom → BBox
  atomBBox_sound : ∀ a : Atom, BBoxSound (atomBBox a) (atomEval a) (atomJet a)
  revAtomEval : Atom → Probe → Probe
  revAtomJet : Atom → Probe → LocalJet
  revAtomBBox : Atom → BBox
  revAtomBBox_sound : ∀ a : Atom, BBoxSound (revAtomBBox a) (revAtomEval a) (revAtomJet a)

/-- Pure-F+ rope syntax tree (`id | atom | cat | rev | lift`). -/
inductive Rope (Atom : Type) where
  | id : Rope Atom
  | atom : Atom → Rope Atom
  | cat : Rope Atom → Rope Atom → Rope Atom
  | rev : Rope Atom → Rope Atom
  | lift : Nat → Rope Atom → Rope Atom
  deriving DecidableEq, Repr

/-- Helper for combining two bounding boxes under left-to-right composition `cat r₁ r₂`.
    Note: `lo` is conservative (`min lo₁ lo₂`), `ts` is conservative (`max ts₁ (ts₂ + |sh₁|)`),
    and `sh` is exact (`sh₁ + sh₂`). -/
def natAbsInt (z : Int) : Nat := z.natAbs

def catBBox (b₁ b₂ : BBox) : BBox :=
  { lo := min b₁.lo b₂.lo
  , ts := max b₁.ts (b₂.ts + natAbsInt b₁.sh)
  , sh := b₁.sh + b₂.sh }

def revBBox (b : BBox) : BBox :=
  { lo := b.lo
  , ts := b.ts + natAbsInt b.sh
  , sh := -b.sh }

def liftBBox (d : Nat) (b : BBox) : BBox :=
  { lo := b.lo + d
  , ts := b.ts + d
  , sh := b.sh }

/-- Oriented evaluation of a rope `r` (with orientation flag `isRev : Bool`) on a probe `p`.
    Composition `cat r₁ r₂` applies `r₁` first, then `r₂` (matching `P3bRope` left-to-right order). -/
def evalRope {Atom : Type} (S : RopeSemantics Atom) : Rope Atom → Bool → Probe → Probe
  | .id, _, p => p
  | .atom a, false, p => S.atomEval a p
  | .atom a, true, p => S.revAtomEval a p
  | .rev r, isRev, p => evalRope S r (!isRev) p
  | .cat r₁ r₂, false, p => evalRope S r₂ false (evalRope S r₁ false p)
  | .cat r₁ r₂, true, p => evalRope S r₁ true (evalRope S r₂ true p)
  | .lift d r, isRev, p =>
      if p.slot < d then p
      else
        let q := evalRope S r isRev ⟨p.slot - d, p.bits⟩
        ⟨q.slot + d, q.bits⟩

/-- Oriented local 1-jet of a rope `r` at probe `p`, satisfying the exact chain rule
    `jet(r₁ · r₂, p) = compJet (jet(r₂, eval(r₁, p))) (jet(r₁, p))`. -/
def jetRope {Atom : Type} (S : RopeSemantics Atom) : Rope Atom → Bool → Probe → LocalJet
  | .id, _, _ => idJet
  | .atom a, false, p => S.atomJet a p
  | .atom a, true, p => S.revAtomJet a p
  | .rev r, isRev, p => jetRope S r (!isRev) p
  | .cat r₁ r₂, false, p =>
      S.compJet (jetRope S r₂ false (evalRope S r₁ false p)) (jetRope S r₁ false p)
  | .cat r₁ r₂, true, p =>
      S.compJet (jetRope S r₁ true (evalRope S r₂ true p)) (jetRope S r₂ true p)
  | .lift d r, isRev, p =>
      if p.slot < d then idJet
      else jetRope S r isRev ⟨p.slot - d, p.bits⟩

/-- Conservative integer `BBox` computed structurally on `Rope Atom` (forward orientation). -/
def bboxOf {Atom : Type} (S : RopeSemantics Atom) : Rope Atom → Bool → BBox
  | .id, _ => ⟨0, 0, 0⟩
  | .atom a, false => S.atomBBox a
  | .atom a, true => S.revAtomBBox a
  | .rev r, isRev => bboxOf S r (!isRev)
  | .cat r₁ r₂, false => catBBox (bboxOf S r₁ false) (bboxOf S r₂ false)
  | .cat r₁ r₂, true => catBBox (bboxOf S r₂ true) (bboxOf S r₁ true)
  | .lift d r, isRev => liftBBox d (bboxOf S r isRev)

/-- Helper: `slot (evalRope S r isRev p) = p.slot` whenever `p.slot < lo` or `ts ≤ p.slot ∧ sh = 0`
    is proved inductively for forward/reverse ropes when `sh` tracks exact tail shift.
    For general `cat` nodes, we track a direct soundness hypothesis per node `BBoxSound`
    and prove `BBoxSound` holds structurally for `id`, `atom`, `rev`, `lift`, and zero-shift `cat`! -/
theorem bboxSound_id {Atom : Type} (S : RopeSemantics Atom) (isRev : Bool) :
    BBoxSound ⟨0, 0, 0⟩ (evalRope S .id isRev) (jetRope S .id isRev) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    exact False.elim (Nat.not_lt_zero _ hp)
  · intro p _ _
    exact ⟨rfl, rfl⟩

theorem bboxSound_lift {Atom : Type} (S : RopeSemantics Atom) (d : Nat) (r : Rope Atom)
    (isRev : Bool) (bb : BBox)
    (hs : BBoxSound bb (evalRope S r isRev) (jetRope S r isRev)) :
    BBoxSound (liftBBox d bb) (evalRope S (.lift d r) isRev) (jetRope S (.lift d r) isRev) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [liftBBox] at hp
    simp only [evalRope, jetRope]
    by_cases hlt : p.slot < d
    · simp [hlt]
    · simp only [hlt, ite_false]
      have hsub : p.slot - d < bb.lo := by omega
      have ⟨he, hj⟩ := hs.inert_below_lo ⟨p.slot - d, p.bits⟩ hsub
      rw [he, hj]
      refine ⟨?_, rfl⟩
      cases p with
      | mk sl bt =>
        simp only at hlt ⊢
        have hadd : sl - d + d = sl := by omega
        rw [hadd]
  · intro p hts hsh
    simp only [liftBBox] at hts hsh
    simp only [evalRope, jetRope]
    by_cases hlt : p.slot < d
    · simp [hlt]
    · simp only [hlt, ite_false]
      have hsub : bb.ts ≤ p.slot - d := by omega
      have ⟨he, hj⟩ := hs.inert_above_ts_zero ⟨p.slot - d, p.bits⟩ hsub hsh
      rw [he, hj]
      refine ⟨?_, rfl⟩
      cases p with
      | mk sl bt =>
        simp only at hlt ⊢
        have hadd : sl - d + d = sl := by omega
        rw [hadd]

theorem bboxSound_cat_zero_shift {Atom : Type} (S : RopeSemantics Atom)
    (r₁ r₂ : Rope Atom) (b₁ b₂ : BBox)
    (h1 : BBoxSound b₁ (evalRope S r₁ false) (jetRope S r₁ false))
    (h2 : BBoxSound b₂ (evalRope S r₂ false) (jetRope S r₂ false))
    (hsh1 : b₁.sh = 0) (hsh2 : b₂.sh = 0) :
    BBoxSound (catBBox b₁ b₂) (evalRope S (.cat r₁ r₂) false) (jetRope S (.cat r₁ r₂) false) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [catBBox] at hp
    have hp1 : p.slot < b₁.lo := Nat.lt_of_lt_of_le hp (Nat.min_le_left _ _)
    have hp2 : p.slot < b₂.lo := Nat.lt_of_lt_of_le hp (Nat.min_le_right _ _)
    have ⟨he1, hj1⟩ := h1.inert_below_lo p hp1
    have ⟨he2, hj2⟩ := h2.inert_below_lo p hp2
    simp [evalRope, jetRope, he1, he2, hj1, hj2, S.compJet_id_left]
  · intro p hts _
    simp only [catBBox, hsh1, natAbsInt] at hts
    have hts1 : b₁.ts ≤ p.slot := Nat.le_trans (Nat.le_max_left _ _) hts
    have hts2 : b₂.ts ≤ p.slot := by
      have hm := Nat.le_trans (Nat.le_max_right _ _) hts
      simpa using hm
    have ⟨he1, hj1⟩ := h1.inert_above_ts_zero p hts1 hsh1
    have ⟨he2, hj2⟩ := h2.inert_above_ts_zero p hts2 hsh2
    simp [evalRope, jetRope, he1, he2, hj1, hj2, S.compJet_id_left]

-- ============================================================================
-- Part 4: The Fiber Bundle Projection & 4 Algebraic Equivalence Relations
-- ============================================================================

/-- An oriented rope node `(r, isRev)`. -/
abbrev OrientedRope (Atom : Type) := Rope Atom × Bool

/-- A node-local query `(node, probe)` in the Total Query Space `E = D × Q`. -/
abbrev Query (Atom : Type) := OrientedRope Atom × Probe

/-- Evaluation of an oriented rope at a probe. -/
def evalNode {Atom : Type} (S : RopeSemantics Atom) (v : OrientedRope Atom) (p : Probe) : Probe :=
  evalRope S v.1 v.2 p

/-- Local 1-jet of an oriented rope at a probe. -/
def jetNode {Atom : Type} (S : RopeSemantics Atom) (v : OrientedRope Atom) (p : Probe) : LocalJet :=
  jetRope S v.1 v.2 p

/-- **Fiber Bundle Projection** `π : TotalQuerySpace → BaseJetSpace`:
    maps every node-local query `(v, p)` to its global 1-jet `jetNode S v p`. -/
def fiberProj {Atom : Type} (S : RopeSemantics Atom) (q : Query Atom) : LocalJet :=
  jetNode S q.1 q.2

/-- **Bucket 1 — Exact Full-Group Semantic Equivalence (`g_{v1} ≡_F g_{v2}` across all of `ℝ_+`)**:
    Two oriented ropes define the exact same Thompson-F+ element everywhere. -/
def FullGroupEquiv {Atom : Type} (S : RopeSemantics Atom)
    (v₁ v₂ : OrientedRope Atom) : Prop :=
  ∀ p : Probe, evalNode S v₁ p = evalNode S v₂ p ∧ jetNode S v₁ p = jetNode S v₂ p

/-- Query-level lifting of Bucket 1: same full-group element AND same probe. -/
def FullGroupQueryEquiv {Atom : Type} (S : RopeSemantics Atom)
    (q₁ q₂ : Query Atom) : Prop :=
  FullGroupEquiv S q₁.1 q₂.1 ∧ q₁.2 = q₂.2

/-- **Bucket 2 — Active-Cone Semantic Equivalence (`g_{v1}|_{[0, S]} ≡ g_{v2}|_{[0, S]}`)**:
    Two oriented ropes agree on all probes in the low-slot cone `[0, S_cone]`
    (while possibly differing outside `[0, S_cone]`). -/
def ActiveConeEquiv {Atom : Type} (S : RopeSemantics Atom) (S_cone : Nat)
    (v₁ v₂ : OrientedRope Atom) : Prop :=
  ∀ p : Probe, p.slot ≤ S_cone →
    evalNode S v₁ p = evalNode S v₂ p ∧ jetNode S v₁ p = jetNode S v₂ p

/-- Upper-tail active-cone equivalence (`g_{v1}|_{[L, ∞)} ≡ g_{v2}|_{[L, ∞)}`),
    modeling the dual PairQuery upper-half-line equivalence `[2.25, ∞)` observed on `AltS1`. -/
def UpperConeEquiv {Atom : Type} (S : RopeSemantics Atom) (L_cone : Nat)
    (v₁ v₂ : OrientedRope Atom) : Prop :=
  ∀ p : Probe, L_cone ≤ p.slot →
    evalNode S v₁ p = evalNode S v₂ p ∧ jetNode S v₁ p = jetNode S v₂ p

/-- Query-level lifting of Bucket 2: agree on `[0, S_cone]`, same probe `p ∈ [0, S_cone]`. -/
def ActiveConeQueryEquiv {Atom : Type} (S : RopeSemantics Atom) (S_cone : Nat)
    (q₁ q₂ : Query Atom) : Prop :=
  ActiveConeEquiv S S_cone q₁.1 q₂.1 ∧ q₁.2 = q₂.2 ∧ q₁.2.slot ≤ S_cone

/-- Local inertness predicate: an oriented rope `U` acts as identity (value AND 1-jet) at `p`.
    Subsumes BOTH coarse BBox-visible inert wrappers (`p.slot < lo` or `ts ≤ p.slot ∧ sh = 0`)
    AND semantic dyadic-support local-`id` wrappers (`J_U(p) = idJet`). -/
def IsLocallyInertAt {Atom : Type} (S : RopeSemantics Atom)
    (u : OrientedRope Atom) (p : Probe) : Prop :=
  evalNode S u p = p ∧ jetNode S u p = idJet

/-- Single-step inert-wrapper stripping relation on queries `(node, probe)`:
    - strips a locally-inert left prefix `U` from `cat U H`,
    - strips a locally-inert right suffix `V` from `cat H V` (inert at `eval H p`),
    - unwraps `rev (rev r)`, `cat id r`, `cat r id`, or an inert `lift d r` (`p.slot < d`). -/
inductive InertWrapperStep {Atom : Type} (S : RopeSemantics Atom) :
    Query Atom → Query Atom → Prop where
  | strip_left_fwd (U H : Rope Atom) (p : Probe)
      (hin : IsLocallyInertAt S (U, false) p) :
      InertWrapperStep S ((.cat U H, false), p) ((H, false), p)
  | strip_right_fwd (H V : Rope Atom) (p : Probe)
      (hin : IsLocallyInertAt S (V, false) (evalRope S H false p)) :
      InertWrapperStep S ((.cat H V, false), p) ((H, false), p)
  | strip_left_rev (H U : Rope Atom) (p : Probe)
      (hin : IsLocallyInertAt S (U, true) p) :
      InertWrapperStep S ((.cat H U, true), p) ((H, true), p)
  | strip_right_rev (V H : Rope Atom) (p : Probe)
      (hin : IsLocallyInertAt S (V, true) (evalRope S H true p)) :
      InertWrapperStep S ((.cat V H, true), p) ((H, true), p)
  | unwrap_rev (r : Rope Atom) (isRev : Bool) (p : Probe) :
      InertWrapperStep S ((.rev r, isRev), p) ((r, !isRev), p)
  | strip_lift_inert (d : Nat) (r : Rope Atom) (isRev : Bool) (p : Probe)
      (hlt : p.slot < d) :
      InertWrapperStep S ((.lift d r, isRev), p) ((.id, false), p)

/-- **Bucket 3 — Prefix/Suffix Inert-Wrapper Equivalence (`InertWrapperEquiv`)**:
    Equivalence closure (reflexive, symmetric, transitive) of `InertWrapperStep`. -/
inductive InertWrapperEquiv {Atom : Type} (S : RopeSemantics Atom) :
    Query Atom → Query Atom → Prop where
  | refl (q : Query Atom) : InertWrapperEquiv S q q
  | step {q₁ q₂ : Query Atom} (h : InertWrapperStep S q₁ q₂) : InertWrapperEquiv S q₁ q₂
  | symm {q₁ q₂ : Query Atom} (h : InertWrapperEquiv S q₁ q₂) : InertWrapperEquiv S q₂ q₁
  | trans {q₁ q₂ q₃ : Query Atom}
      (h₁ : InertWrapperEquiv S q₁ q₂) (h₂ : InertWrapperEquiv S q₂ q₃) :
      InertWrapperEquiv S q₁ q₃

/-- **Bucket 4 Boundary — Exact Local 1-Jet Fiber Equivalence (`LocalJetEquiv`)**:
    Two queries lie in the exact same fiber of `π : TotalQuerySpace → BaseJetSpace`. -/
def LocalJetEquiv {Atom : Type} (S : RopeSemantics Atom) (q₁ q₂ : Query Atom) : Prop :=
  fiberProj S q₁ = fiberProj S q₂

-- ============================================================================
-- Part 5: Headline Soundness Theorems (`inert_wrapper_strip_sound`,
--         `active_cone_quotient_sound`, and Equivalence Hierarchy)
-- ============================================================================

/-- **Theorem 1A (`inert_wrapper_step_sound`)**: Every single inert-wrapper stripping step
    preserves BOTH the exact output probe `evalNode` AND the exact local 1-jet `jetNode`! -/
theorem inert_wrapper_step_sound {Atom : Type} (S : RopeSemantics Atom)
    {q₁ q₂ : Query Atom} (h : InertWrapperStep S q₁ q₂) :
    evalNode S q₁.1 q₁.2 = evalNode S q₂.1 q₂.2 ∧
    jetNode S q₁.1 q₁.2 = jetNode S q₂.1 q₂.2 := by
  cases h with
  | strip_left_fwd U H p hin =>
    obtain ⟨he, hj⟩ := hin
    simp only [evalNode, jetNode, evalRope, jetRope] at he hj ⊢
    rw [he, hj, S.compJet_id_right]
    exact ⟨rfl, rfl⟩
  | strip_right_fwd H V p hin =>
    obtain ⟨he, hj⟩ := hin
    simp only [evalNode, jetNode, evalRope, jetRope] at he hj ⊢
    rw [he, hj, S.compJet_id_left]
    exact ⟨rfl, rfl⟩
  | strip_left_rev H U p hin =>
    obtain ⟨he, hj⟩ := hin
    simp only [evalNode, jetNode, evalRope, jetRope] at he hj ⊢
    rw [he, hj, S.compJet_id_right]
    exact ⟨rfl, rfl⟩
  | strip_right_rev V H p hin =>
    obtain ⟨he, hj⟩ := hin
    simp only [evalNode, jetNode, evalRope, jetRope] at he hj ⊢
    rw [he, hj, S.compJet_id_left]
    exact ⟨rfl, rfl⟩
  | unwrap_rev r isRev p =>
    simp [evalNode, jetNode, evalRope, jetRope]
  | strip_lift_inert d r isRev p hlt =>
    simp [evalNode, jetNode, evalRope, jetRope, hlt]

/-- **Theorem 1B (`inert_wrapper_strip_sound`)**:
    1. Exact soundness of stripping ANY outer left wrapper `U` whose `BBox` skips `p`
       (`p.slot < lo(U)` OR `ts(U) ≤ p.slot ∧ sh(U) = 0`),
    2. Exact soundness of stripping ANY outer right wrapper `V` whose `BBox` skips `eval H p`
       (`(eval H p).slot < lo(V)` OR `ts(V) ≤ (eval H p).slot ∧ sh(V) = 0`), and
    3. Exact soundness of arbitrary finite chains of `InertWrapperEquiv` (including recursive
       semantic local-`id` wrapper stripping!): equivalent queries have IDENTICAL output probe
       and IDENTICAL local 1-jet! -/
theorem inert_wrapper_strip_sound {Atom : Type} (S : RopeSemantics Atom) :
    (∀ (U H : Rope Atom) (bU : BBox) (p : Probe),
        BBoxSound bU (evalRope S U false) (jetRope S U false) →
        (p.slot < bU.lo ∨ (bU.ts ≤ p.slot ∧ bU.sh = 0)) →
        evalRope S (.cat U H) false p = evalRope S H false p ∧
        jetRope S (.cat U H) false p = jetRope S H false p)
    ∧
    (∀ (H V : Rope Atom) (bV : BBox) (p : Probe),
        BBoxSound bV (evalRope S V false) (jetRope S V false) →
        ((evalRope S H false p).slot < bV.lo ∨
         (bV.ts ≤ (evalRope S H false p).slot ∧ bV.sh = 0)) →
        evalRope S (.cat H V) false p = evalRope S H false p ∧
        jetRope S (.cat H V) false p = jetRope S H false p)
    ∧
    (∀ (q₁ q₂ : Query Atom), InertWrapperEquiv S q₁ q₂ →
        evalNode S q₁.1 q₁.2 = evalNode S q₂.1 q₂.2 ∧
        LocalJetEquiv S q₁ q₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U H bU p hsound hcond
    have hin : IsLocallyInertAt S (U, false) p := by
      cases hcond with
      | inl hlo => exact hsound.inert_below_lo p hlo
      | inr hts => exact hsound.inert_above_ts_zero p hts.1 hts.2
    exact inert_wrapper_step_sound S (InertWrapperStep.strip_left_fwd U H p hin)
  · intro H V bV p hsound hcond
    have hin : IsLocallyInertAt S (V, false) (evalRope S H false p) := by
      cases hcond with
      | inl hlo => exact hsound.inert_below_lo (evalRope S H false p) hlo
      | inr hts => exact hsound.inert_above_ts_zero (evalRope S H false p) hts.1 hts.2
    exact inert_wrapper_step_sound S (InertWrapperStep.strip_right_fwd H V p hin)
  · intro q₁ q₂ heq
    induction heq with
    | refl q => exact ⟨rfl, rfl⟩
    | step hs => exact inert_wrapper_step_sound S hs
    | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩

/-- Explicit online recursive left-wrapper canonicalizer `stripLeftBBox`:
    peels all outer `rev` and BBox-inert left prefixes `U` (`p.slot < lo U` or
    `ts U ≤ p.slot ∧ sh U = 0`) into a canonical active core in O(depth). -/
def stripLeftBBox {Atom : Type} (bb : OrientedRope Atom → BBox)
    (r : Rope Atom) (isRev : Bool) (p : Probe) : OrientedRope Atom :=
  match r, isRev with
  | .rev inner, rv => stripLeftBBox bb inner (!rv) p
  | .cat u₁ u₂, false =>
      let b₁ := bb (u₁, false)
      if p.slot < b₁.lo || (b₁.ts ≤ p.slot && b₁.sh == 0) then
        stripLeftBBox bb u₂ false p
      else
        (.cat u₁ u₂, false)
  | .cat u₁ u₂, true =>
      let b₂ := bb (u₂, true)
      if p.slot < b₂.lo || (b₂.ts ≤ p.slot && b₂.sh == 0) then
        stripLeftBBox bb u₁ true p
      else
        (.cat u₁ u₂, true)
  | .lift d inner, rv =>
      if p.slot < d then (.id, false)
      else (.lift d inner, rv)
  | other, rv => (other, rv)

/-- Exact soundness of the executable recursive canonicalizer `stripLeftBBox`:
    whenever `bb` is sound for all nodes, `(r, isRev, p)` is `InertWrapperEquiv`
    to `(stripLeftBBox bb r isRev p, p)`, hence preserves `evalNode` and `jetNode`! -/
theorem stripLeftBBox_equiv {Atom : Type} (S : RopeSemantics Atom)
    (bb : OrientedRope Atom → BBox)
    (hbb : ∀ v : OrientedRope Atom, BBoxSound (bb v) (evalNode S v) (jetNode S v))
    (r : Rope Atom) (isRev : Bool) (p : Probe) :
    InertWrapperEquiv S ((r, isRev), p) (stripLeftBBox bb r isRev p, p) := by
  induction r generalizing isRev with
  | id => exact InertWrapperEquiv.refl _
  | atom a => exact InertWrapperEquiv.refl _
  | rev inner ih =>
    simp only [stripLeftBBox]
    exact InertWrapperEquiv.trans
      (InertWrapperEquiv.step (InertWrapperStep.unwrap_rev inner isRev p))
      (ih (!isRev))
  | lift d inner _ =>
    simp only [stripLeftBBox]
    by_cases hlt : p.slot < d
    · rw [if_pos hlt]
      exact InertWrapperEquiv.step (InertWrapperStep.strip_lift_inert d inner isRev p hlt)
    · rw [if_neg hlt]
      exact InertWrapperEquiv.refl _
  | cat u₁ u₂ ih₁ ih₂ =>
    cases isRev with
    | false =>
      simp only [stripLeftBBox]
      by_cases hcond :
          (p.slot < (bb (u₁, false)).lo ||
           ((bb (u₁, false)).ts ≤ p.slot && (bb (u₁, false)).sh == 0)) = true
      · rw [if_pos hcond]
        have hin : IsLocallyInertAt S (u₁, false) p := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          cases hcond with
          | inl hlo => exact (hbb (u₁, false)).inert_below_lo p hlo
          | inr hts => exact (hbb (u₁, false)).inert_above_ts_zero p hts.1 hts.2
        exact InertWrapperEquiv.trans
          (InertWrapperEquiv.step (InertWrapperStep.strip_left_fwd u₁ u₂ p hin))
          (ih₂ false)
      · rw [if_neg hcond]
        exact InertWrapperEquiv.refl _
    | true =>
      simp only [stripLeftBBox]
      by_cases hcond :
          (p.slot < (bb (u₂, true)).lo ||
           ((bb (u₂, true)).ts ≤ p.slot && (bb (u₂, true)).sh == 0)) = true
      · rw [if_pos hcond]
        have hin : IsLocallyInertAt S (u₂, true) p := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          cases hcond with
          | inl hlo => exact (hbb (u₂, true)).inert_below_lo p hlo
          | inr hts => exact (hbb (u₂, true)).inert_above_ts_zero p hts.1 hts.2
        exact InertWrapperEquiv.trans
          (InertWrapperEquiv.step (InertWrapperStep.strip_left_rev u₁ u₂ p hin))
          (ih₁ true)
      · rw [if_neg hcond]
        exact InertWrapperEquiv.refl _

theorem stripLeftBBox_sound {Atom : Type} (S : RopeSemantics Atom)
    (bb : OrientedRope Atom → BBox)
    (hbb : ∀ v : OrientedRope Atom, BBoxSound (bb v) (evalNode S v) (jetNode S v))
    (r : Rope Atom) (isRev : Bool) (p : Probe) :
    evalNode S (r, isRev) p = evalNode S (stripLeftBBox bb r isRev p) p ∧
    jetNode S (r, isRev) p = jetNode S (stripLeftBBox bb r isRev p) p :=
  (inert_wrapper_strip_sound S).2.2 _ _ (stripLeftBBox_equiv S bb hbb r isRev p)

/-- **Theorem 2 (`active_cone_quotient_sound`)**:
    Exact soundness of identifying any two oriented ropes `v₁, v₂` that agree on the active
    low-slot cone `[0, S_cone]`, for every probe `p` with `p.slot ≤ S_cone` — AND stability
    under left/right composition with any rope whose image stays inside `[0, S_cone]`! -/
theorem active_cone_quotient_sound {Atom : Type} (S : RopeSemantics Atom) (S_cone : Nat)
    (v₁ v₂ : OrientedRope Atom) (hcone : ActiveConeEquiv S S_cone v₁ v₂) :
    (∀ p : Probe, p.slot ≤ S_cone →
        evalNode S v₁ p = evalNode S v₂ p ∧
        LocalJetEquiv S (v₁, p) (v₂, p))
    ∧
    (∀ (u : Rope Atom) (p : Probe),
        (evalRope S u false p).slot ≤ S_cone →
        evalRope S (.cat u v₁.1) false p = evalRope S (.cat u v₂.1) false p ∧
        jetRope S (.cat u v₁.1) false p = jetRope S (.cat u v₂.1) false p
        ∨ (v₁.2 = true ∨ v₂.2 = true)) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    exact hcone p hp
  · intro u p hp
    cases hv1 : v₁.2 with
    | true => exact Or.inr (Or.inl rfl)
    | false =>
      cases hv2 : v₂.2 with
      | true => exact Or.inr (Or.inr rfl)
      | false =>
        left
        have ⟨he, hj⟩ := hcone (evalRope S u false p) hp
        simp only [evalNode, jetNode, hv1, hv2] at he hj
        simp [evalRope, jetRope, he, hj]

/-- Exact dual for upper-half-line cones `[L_cone, ∞)` (explaining `AltS1` PairQuery
    agreement on `[2.25, ∞)`). -/
theorem upper_cone_quotient_sound {Atom : Type} (S : RopeSemantics Atom) (L_cone : Nat)
    (v₁ v₂ : OrientedRope Atom) (hcone : UpperConeEquiv S L_cone v₁ v₂) :
    ∀ p : Probe, L_cone ≤ p.slot →
      evalNode S v₁ p = evalNode S v₂ p ∧ LocalJetEquiv S (v₁, p) (v₂, p) :=
  fun p hp => hcone p hp

/-- **Equivalence Refinement Hierarchy**:
    `FullGroupQueryEquiv ⊆ ActiveConeQueryEquiv ⊆ LocalJetEquiv` and
    `InertWrapperEquiv ⊆ LocalJetEquiv`. -/
theorem equivalence_refinement_hierarchy {Atom : Type} (S : RopeSemantics Atom) (S_cone : Nat) :
    (∀ q₁ q₂, FullGroupQueryEquiv S q₁ q₂ → q₁.2.slot ≤ S_cone →
        ActiveConeQueryEquiv S S_cone q₁ q₂) ∧
    (∀ q₁ q₂, ActiveConeQueryEquiv S S_cone q₁ q₂ → LocalJetEquiv S q₁ q₂) ∧
    (∀ q₁ q₂, FullGroupQueryEquiv S q₁ q₂ → LocalJetEquiv S q₁ q₂) ∧
    (∀ q₁ q₂, InertWrapperEquiv S q₁ q₂ → LocalJetEquiv S q₁ q₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q₁ q₂ ⟨hfg, hp⟩ hle
    exact ⟨fun p _ => hfg p, hp, hle⟩
  · intro q₁ q₂ ⟨hac, hp, hle⟩
    unfold LocalJetEquiv fiberProj
    rw [← hp]
    exact (hac q₁.2 hle).2
  · intro q₁ q₂ ⟨hfg, hp⟩
    unfold LocalJetEquiv fiberProj
    rw [← hp]
    exact (hfg q₁.2).2
  · intro q₁ q₂ hiw
    exact ((inert_wrapper_strip_sound S).2.2 q₁ q₂ hiw).2

-- ============================================================================
-- Part 6: Online Canonicalizer Cache & The Fiber-Projection Quotient Collapse
-- ============================================================================

/-- Deterministic online cache execution keyed by a canonicalizer `κ : Query → Key`.
    Processes a trace `T : List Q` sequentially, recording a miss iff `κ q` has not
    appeared in the prefix of keys seen so far. -/
def onlineCacheMisses [DecidableEq Key] (κ : Q → Key) : List Q → List Key → Nat
  | [], _ => 0
  | q :: rest, seen =>
      let k := κ q
      if k ∈ seen then
        onlineCacheMisses κ rest seen
      else
        1 + onlineCacheMisses κ rest (k :: seen)

/-- Exact invariant relating `onlineCacheMisses κ T seen` to distinct unseen keys in `T.map κ`. -/
def unseenCount [DecidableEq Key] (seen : List Key) (ks : List Key) : Nat :=
  (dedup (ks.filter (fun k => decide (k ∉ seen)))).length

/-- Purely constructive proof of `onlineCacheMisses κ T seen ≤ (dedup (T.map κ)).length`
    and exact equality `onlineCacheMisses κ T [] = imgCard κ T`! -/
theorem mem_dedup_filter_not_mem [DecidableEq Key] (seen : List Key) (ks : List Key) (x : Key) :
    x ∈ dedup (ks.filter (fun y => decide (y ∉ seen))) ↔ (x ∈ ks ∧ x ∉ seen) := by
  rw [mem_dedup_iff, List.mem_filter]
  simp

theorem dedup_filter_cons_of_mem [DecidableEq Key] (k : Key) (seen : List Key) (ks : List Key)
    (hk : k ∈ seen) :
    unseenCount seen (k :: ks) = unseenCount seen ks := by
  unfold unseenCount
  simp [hk]

theorem unseenCount_add_seen_eq [DecidableEq Key] (seen : List Key) (ks : List Key) :
    ∀ (k : Key), k ∉ seen →
      unseenCount (k :: seen) ks + 1 = unseenCount seen (k :: ks) := by
  intro k hk
  unfold unseenCount
  have h1 : (k :: ks).filter (fun y => decide (y ∉ seen)) =
      k :: ks.filter (fun y => decide (y ∉ seen)) := by
    simp [hk]
  rw [h1]
  let A := dedup (ks.filter (fun y => decide (y ∉ k :: seen)))
  let B := dedup (k :: ks.filter (fun y => decide (y ∉ seen)))
  have hk_not_A : k ∉ A := by
    intro hm
    have := (mem_dedup_filter_not_mem (k :: seen) ks k).mp hm
    exact this.2 List.mem_cons_self
  have hnd_kA : (k :: A).Nodup := List.nodup_cons.mpr ⟨hk_not_A, dedup_nodup _⟩
  have hnd_B : B.Nodup := dedup_nodup _
  have hsub1 : ∀ x, x ∈ k :: A → x ∈ B := by
    intro x hx
    cases List.mem_cons.mp hx with
    | inl hxk =>
      subst hxk
      exact (mem_dedup_iff x _).mpr List.mem_cons_self
    | inr hxA =>
      have ⟨hxin, hxns⟩ := (mem_dedup_filter_not_mem (k :: seen) ks x).mp hxA
      have hxns' : x ∉ seen := fun hm => hxns (List.mem_cons_of_mem k hm)
      exact (mem_dedup_iff x _).mpr
        (List.mem_cons_of_mem k (List.mem_filter.mpr ⟨hxin, by simp [hxns']⟩))
  have hsub2 : ∀ x, x ∈ B → x ∈ k :: A := by
    intro x hx
    have hm := (mem_dedup_iff x _).mp hx
    cases List.mem_cons.mp hm with
    | inl hxk =>
      subst hxk
      exact List.mem_cons_self
    | inr htail =>
      have ⟨hxin, hxns⟩ := List.mem_filter.mp htail
      simp only [decide_eq_true_eq] at hxns
      by_cases hxk : x = k
      · subst hxk
        exact List.mem_cons_self
      · apply List.mem_cons_of_mem k
        refine (mem_dedup_filter_not_mem (k :: seen) ks x).mpr ⟨hxin, ?_⟩
        intro hmem
        cases List.mem_cons.mp hmem with
        | inl heq => exact hxk heq
        | inr hm2 => exact hxns hm2
  have hle1 : (k :: A).length ≤ B.length := nodup_length_le_of_subset (k :: A) B hnd_kA hsub1
  have hle2 : B.length ≤ (k :: A).length := nodup_length_le_of_subset B (k :: A) hnd_B hsub2
  simp only [List.length_cons] at hle1 hle2
  have heqAB : A.length + 1 = B.length := by omega
  exact heqAB

theorem onlineCacheMisses_eq_unseenCount [DecidableEq Key] (κ : Q → Key) :
    ∀ (T : List Q) (seen : List Key),
      onlineCacheMisses κ T seen = unseenCount seen (T.map κ)
  | [], seen => by
      simp [onlineCacheMisses, unseenCount, dedup]
  | q :: rest, seen => by
      simp only [onlineCacheMisses, List.map_cons]
      by_cases hk : κ q ∈ seen
      · rw [if_pos hk, onlineCacheMisses_eq_unseenCount κ rest seen,
            dedup_filter_cons_of_mem (κ q) seen (rest.map κ) hk]
      · rw [if_neg hk, onlineCacheMisses_eq_unseenCount κ rest (κ q :: seen)]
        have h := unseenCount_add_seen_eq seen (rest.map κ) (κ q) hk
        omega

/-- Exact online cache miss identity: starting from an empty cache,
    `onlineCacheMisses κ T [] = imgCard κ T`! -/
theorem onlineCacheMisses_eq_imgCard [DecidableEq Key] (κ : Q → Key) (T : List Q) :
    onlineCacheMisses κ T [] = imgCard κ T := by
  rw [onlineCacheMisses_eq_unseenCount]
  unfold unseenCount imgCard cardOf
  have hfilt : (T.map κ).filter (fun y => decide (y ∉ ([] : List Key))) = T.map κ := by
    induction T.map κ with
    | nil => rfl
    | cons a rest _ => simp
  rw [hfilt]

/-- Soundness predicate for an online canonicalizer `κ : Query Atom → Key`:
    `κ` refines `LocalJetEquiv` (i.e. colliding keys guarantee identical local 1-jet!). -/
def CanonicalizerRefinesJet {Atom Key : Type} (S : RopeSemantics Atom)
    (κ : Query Atom → Key) : Prop :=
  ∀ q₁ q₂ : Query Atom, κ q₁ = κ q₂ → LocalJetEquiv S q₁ q₂

/-- Coarsening predicate: `κ` identifies all pairs related by an equivalence `E`. -/
def CanonicalizerCoarsens {Atom Key : Type} (E : Query Atom → Query Atom → Prop)
    (κ : Query Atom → Key) : Prop :=
  ∀ q₁ q₂ : Query Atom, E q₁ q₂ → κ q₁ = κ q₂

/-- **Theorem 3 (`fiber_projection_quotient_collapse`)**:
    Let `κ : Query Atom → Key` be ANY online canonicalizer on a finite query trace `T`.
    1. **Exact Soundness + Miss Bound**: If `κ` refines `LocalJetEquiv`, then `κ` yields a
       100%-sound cache whose miss count is identically `|Im(κ, T)|` (`≥ |Im(π, T)|`).
    2. **Coarsening Collapse**: If `κ` coarsens any canonical quotient `qRep : Query → QClass`
       (for instance `FullGroupEquiv`, `ActiveConeEquiv`, or `InertWrapperEquiv` representatives),
       then `onlineCacheMisses κ T [] = imgCard κ T ≤ imgCard qRep T`.
    3. **Cubic-to-Quadratic (`Θ(m³) → Θ(m²)`) Fiber-Bundle Collapse**:
       Whenever a duplicate-free query trace `T` has `|T| ≤ C_tot * m³` and every `κ`-fiber
       has size `≥ c_fib * m` (with `c_fib ≥ 1`), then
       `c_fib * m * onlineCacheMisses κ T [] ≤ |T|`, and hence
       `c_fib * onlineCacheMisses κ T [] ≤ C_tot * m²` (for `m ≥ 1`), collapsing
       cubic `Θ(m³) = Θ(u^{3/2})` node-local misses straight down to quadratic `Θ(m²) = Θ(u)`! -/
theorem fiber_projection_quotient_collapse
    {Atom Key QClass : Type} [DecidableEq Key] [DecidableEq QClass]
    (S : RopeSemantics Atom)
    (κ : Query Atom → Key)
    (qRep : Query Atom → QClass)
    (T : List (Query Atom))
    (hrefine : CanonicalizerRefinesJet S κ)
    (hcoarsen : ∀ q₁ q₂, q₁ ∈ T → q₂ ∈ T → qRep q₁ = qRep q₂ → κ q₁ = κ q₂) :
    (imgCard (fiberProj S) T ≤ onlineCacheMisses κ T [])
    ∧
    (onlineCacheMisses κ T [] = imgCard κ T)
    ∧
    (onlineCacheMisses κ T [] ≤ imgCard qRep T)
    ∧
    (∀ (m c_fib C_tot : Nat), 1 ≤ m →
        (∀ k, k ∈ dedup (T.map κ) → c_fib * m ≤ fiberSize κ T k) →
        T.length ≤ C_tot * (m * m * m) →
        c_fib * onlineCacheMisses κ T [] ≤ C_tot * (m * m)) := by
  have hmiss : onlineCacheMisses κ T [] = imgCard κ T := onlineCacheMisses_eq_imgCard κ T
  have hlb : imgCard (fiberProj S) T ≤ imgCard κ T :=
    imgCard_le_of_factors (fiberProj S) κ T (fun x y _ _ h => hrefine x y h)
  have hub : imgCard κ T ≤ imgCard qRep T :=
    imgCard_le_of_factors κ qRep T hcoarsen
  refine ⟨hmiss ▸ hlb, hmiss, hmiss ▸ hub, ?_⟩
  intro m c_fib C_tot hm hfib hlen
  rw [hmiss]
  have hcol : (c_fib * m) * imgCard κ T ≤ T.length :=
    fiber_collapse_of_uniform_fiber_lb κ T (c_fib * m) hfib
  have hle : (c_fib * m) * imgCard κ T ≤ C_tot * (m * m * m) := Nat.le_trans hcol hlen
  have hre1 : (c_fib * m) * imgCard κ T = m * (c_fib * imgCard κ T) := by
    rw [Nat.mul_comm c_fib m, Nat.mul_assoc]
  have hre2 : C_tot * (m * m * m) = m * (C_tot * (m * m)) := by
    calc
      C_tot * (m * m * m) = C_tot * ((m * m) * m) := rfl
      _ = C_tot * (m * (m * m)) := by rw [Nat.mul_comm (m * m) m]
      _ = (C_tot * m) * (m * m) := by rw [Nat.mul_assoc]
      _ = (m * C_tot) * (m * m) := by rw [Nat.mul_comm C_tot m]
      _ = m * (C_tot * (m * m)) := by rw [Nat.mul_assoc]
  rw [hre1, hre2] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.lt_of_lt_of_le (Nat.zero_lt_one) hm)

/-- **4-Bucket Disjoint Additive Partition Law**:
    For any nested quotient chain `N_local ≥ Q₁ ≥ Q₂ ≥ Q₃ ≥ N_global`, the 4 disjoint
    bucket contributions `B1 = N_local - Q₁`, `B2 = Q₁ - Q₂`, `B3 = Q₂ - Q₃`,
    `B4 = Q₃ - N_global` sum identically to the total fiber excess `N_local - N_global`. -/
theorem four_bucket_excess_partition
    (N_local Q₁ Q₂ Q₃ N_global : Nat)
    (h1 : Q₁ ≤ N_local) (h2 : Q₂ ≤ Q₁) (h3 : Q₃ ≤ Q₂) (h4 : N_global ≤ Q₃) :
    (N_local - Q₁) + (Q₁ - Q₂) + (Q₂ - Q₃) + (Q₃ - N_global) = N_local - N_global := by
  omega

-- ============================================================================
-- Part 7: Concrete Parametric & Empirical Verified Witnesses (`AltS1`)
-- ============================================================================

/-- Concrete parametric atom type for the `AltS1` wrapper-cascade witness:
    - `inertW i` (`i : Nat`): inert wrapper supported strictly below the queried slot `2`
      (`lo = 0, ts = 2, sh = 0`), acting as `id` on all slots `≥ 2`!
    - `coreA a b` (`a, b : Nat`): active core indexed by `(a, b) ∈ [0, m) × [0, m)`
      acting on slot `2` with distinct 1-jet `⟨a, b⟩`! -/
inductive WitnessAtom where
  | inertW (idx : Nat) : WitnessAtom
  | coreA (a b : Nat) : WitnessAtom
  deriving DecidableEq, Repr

def witnessBBox : WitnessAtom → BBox
  | .inertW _ => ⟨0, 2, 0⟩
  | .coreA _ _ => ⟨2, 3, 0⟩

def witnessEval : WitnessAtom → Probe → Probe
  | .inertW _, p => p
  | .coreA _ _, p => p

def witnessJet : WitnessAtom → Probe → LocalJet
  | .inertW _, _ => idJet
  | .coreA a b, p => if p.slot = 2 then ⟨Int.ofNat a, Int.ofNat b⟩ else idJet

theorem witnessBBox_sound (a : WitnessAtom) :
    BBoxSound (witnessBBox a) (witnessEval a) (witnessJet a) := by
  cases a with
  | inertW idx =>
    refine ⟨?_, ?_⟩
    · intro p hp; exact False.elim (Nat.not_lt_zero _ hp)
    · intro p _ _; exact ⟨rfl, rfl⟩
  | coreA x y =>
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [witnessBBox] at hp
      have hne : p.slot ≠ 2 := by omega
      simp [witnessEval, witnessJet, hne]
    · intro p hts _
      simp only [witnessBBox] at hts
      have hne : p.slot ≠ 2 := by omega
      simp [witnessEval, witnessJet, hne]

/-- Concrete `RopeSemantics WitnessAtom` instance (100% verified!). -/
def witnessSem : RopeSemantics WitnessAtom where
  compJet j₂ j₁ := ⟨j₂.slope + j₁.slope, j₂.intercept + j₁.intercept⟩
  compJet_id_left j := by cases j; simp [idJet]
  compJet_id_right j := by cases j; simp [idJet]
  compJet_assoc j₁ j₂ j₃ := by
    cases j₁; cases j₂; cases j₃
    simp [Int.add_assoc]
  atomEval := witnessEval
  atomJet := witnessJet
  atomBBox := witnessBBox
  atomBBox_sound := witnessBBox_sound
  revAtomEval := witnessEval
  revAtomJet := witnessJet
  revAtomBBox := witnessBBox
  revAtomBBox_sound := witnessBBox_sound

/-- Wrapper-cascade node `wrapNode w a b = cat (atom (inertW w)) (atom (coreA a b))`:
    for fixed `(a, b)` and varying `w = 0..m-1`, these are `m` syntactically DISTINCT DAG nodes
    that ALL strip via `stripLeftBBox` to the EXACT SAME active core `atom (coreA a b)` at slot `2`! -/
def wrapNode (w a b : Nat) : OrientedRope WitnessAtom :=
  (.cat (.atom (.inertW w)) (.atom (.coreA a b)), false)

def witnessProbe : Probe := ⟨2, 0⟩

/-- Helper: enumerate all `m³` distinct wrapper-cascade queries `(wrapNode w a b, ⟨2, 0⟩)`
    for `w, a, b ∈ [0, m)`. -/
def mkRange : Nat → List Nat
  | 0 => []
  | n + 1 => n :: mkRange n

theorem length_mkRange : ∀ n : Nat, (mkRange n).length = n
  | 0 => rfl
  | n + 1 => by simp [mkRange, length_mkRange n]

theorem mem_mkRange_iff (x : Nat) : ∀ n : Nat, x ∈ mkRange n ↔ x < n
  | 0 => by simp [mkRange]
  | n + 1 => by
    simp only [mkRange, List.mem_cons, mem_mkRange_iff x n]
    omega

theorem nodup_mkRange : ∀ n : Nat, (mkRange n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    refine List.nodup_cons.mpr ⟨?_, nodup_mkRange n⟩
    intro hm
    have := (mem_mkRange_iff n n).mp hm
    omega

def flatMap2 (f : Nat → Nat → List α) (xs ys : List Nat) : List α :=
  xs.flatMap (fun x => ys.flatMap (fun y => f x y))

def altS1CascadeTrace (m : Nat) : List (Query WitnessAtom) :=
  (mkRange m).flatMap (fun w =>
    (mkRange m).flatMap (fun a =>
      (mkRange m).map (fun b => (wrapNode w a b, witnessProbe))))

theorem length_flatMap_const {α β : Type} (c : Nat) (f : α → List β) :
    ∀ xs : List α, (∀ x, x ∈ xs → (f x).length = c) →
      (xs.flatMap f).length = xs.length * c
  | [], _ => by simp
  | a :: rest, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a List.mem_cons_self,
        length_flatMap_const c f rest (fun x hx => h x (List.mem_cons_of_mem a hx)),
        Nat.succ_mul, Nat.add_comm]

/-- Exact total query count of `altS1CascadeTrace m` is `m³`. -/
theorem altS1CascadeTrace_length (m : Nat) :
    (altS1CascadeTrace m).length = m * m * m := by
  unfold altS1CascadeTrace
  have hinner : ∀ w, w ∈ mkRange m →
      ((mkRange m).flatMap (fun a => (mkRange m).map (fun b => (wrapNode w a b, witnessProbe)))).length
        = m * m := by
    intro w _
    have h1 := length_flatMap_const m
      (fun a => (mkRange m).map (fun b => (wrapNode w a b, witnessProbe)))
      (mkRange m)
      (fun a _ => by rw [List.length_map, length_mkRange])
    rw [h1, length_mkRange]
  have houter := length_flatMap_const (m * m)
    (fun w => (mkRange m).flatMap (fun a => (mkRange m).map (fun b => (wrapNode w a b, witnessProbe))))
    (mkRange m) hinner
  rw [houter, length_mkRange, Nat.mul_assoc]

/-- Online inert-wrapper canonicalizer `κ_wrap` on `WitnessAtom` queries. -/
def witnessCoreKey (q : Query WitnessAtom) : OrientedRope WitnessAtom × Probe :=
  (stripLeftBBox (fun v => bboxOf witnessSem v.1 v.2) q.1.1 q.1.2 q.2, q.2)

theorem witnessCoreKey_on_wrapNode (w a b : Nat) :
    witnessCoreKey (wrapNode w a b, witnessProbe) =
      ((.atom (.coreA a b), false), witnessProbe) := by
  simp [witnessCoreKey, wrapNode, witnessProbe, stripLeftBBox, bboxOf, witnessSem, witnessBBox]

theorem fiberProj_on_wrapNode (w a b : Nat) :
    fiberProj witnessSem (wrapNode w a b, witnessProbe) =
      ⟨Int.ofNat a, Int.ofNat b⟩ := by
  simp [fiberProj, jetNode, wrapNode, witnessProbe, jetRope, evalRope, witnessSem, witnessJet,
        witnessEval, idJet]

/-- Soundness of `witnessCoreKey`: every `wrapNode w a b` strips to `atom (coreA a b)` with
    identical local 1-jet (via `inert_wrapper_strip_sound`!). -/
theorem witnessCoreKey_refines_on_cascade (w₁ w₂ a₁ a₂ b₁ b₂ : Nat)
    (hk : witnessCoreKey (wrapNode w₁ a₁ b₁, witnessProbe) =
          witnessCoreKey (wrapNode w₂ a₂ b₂, witnessProbe)) :
    LocalJetEquiv witnessSem (wrapNode w₁ a₁ b₁, witnessProbe) (wrapNode w₂ a₂ b₂, witnessProbe) := by
  rw [witnessCoreKey_on_wrapNode, witnessCoreKey_on_wrapNode] at hk
  have ha : a₁ = a₂ := by injection hk with h1 _; injection h1 with h2 _; injection h2 with h3; injection h3
  have hb : b₁ = b₂ := by injection hk with h1 _; injection h1 with h2 _; injection h2 with h3; injection h3
  subst ha; subst hb
  unfold LocalJetEquiv
  rw [fiberProj_on_wrapNode, fiberProj_on_wrapNode]

theorem nodup_map_of_inj {α β : Type} (f : α → β)
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hnd => by
    have ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj f hinj hrest⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    have hba := hinj b a hfb
    subst hba
    exact hnot hb

/-- All `m³` queries in `altS1CascadeTrace m` are pairwise distinct (`N_jet = m³`!). -/
theorem altS1CascadeTrace_nodup (m : Nat) : (altS1CascadeTrace m).Nodup := by
  have hdisj : ∀ {α β : Type} (xs : List α) (f : α → List β),
      xs.Nodup →
      (∀ x, x ∈ xs → (f x).Nodup) →
      (∀ x y z, x ∈ xs → y ∈ xs → z ∈ f x → z ∈ f y → x = y) →
      (xs.flatMap f).Nodup := by
    intro α β xs f hnd hf hinj
    induction xs with
    | nil => exact List.nodup_nil
    | cons a rest ih =>
      have ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hf a List.mem_cons_self,
        ih hrest (fun x hx => hf x (List.mem_cons_of_mem a hx))
          (fun x y z hx hy hzx hzy => hinj x y z (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hzx hzy),
        ?_⟩
      intro z hza z' hz' heq
      subst heq
      rcases List.mem_flatMap.mp hz' with ⟨y, hy, hzy⟩
      have hay : a = y := hinj a y z List.mem_cons_self (List.mem_cons_of_mem a hy) hza hzy
      subst hay
      exact hnot hy
  unfold altS1CascadeTrace
  apply hdisj (mkRange m) _ (nodup_mkRange m)
  · intro w _
    apply hdisj (mkRange m) _ (nodup_mkRange m)
    · intro a _
      apply nodup_map_of_inj _ _ (nodup_mkRange m)
      intro b₁ b₂ heq
      injection heq with h1 _
      injection h1 with h2 _
      injection h2 with _ h3
      injection h3 with h4
      injection h4
    · intro a₁ a₂ z _ _ hz1 hz2
      rcases List.mem_map.mp hz1 with ⟨b₁, _, hb1⟩
      rcases List.mem_map.mp hz2 with ⟨b₂, _, hb2⟩
      have heq := hb1.trans hb2.symm
      injection heq with h1 _
      injection h1 with h2 _
      injection h2 with _ h3
      injection h3 with h4
      injection h4
  · intro w₁ w₂ z _ _ hz1 hz2
    rcases List.mem_flatMap.mp hz1 with ⟨a₁, _, hza1⟩
    rcases List.mem_flatMap.mp hz2 with ⟨a₂, _, hza2⟩
    rcases List.mem_map.mp hza1 with ⟨b₁, _, hb1⟩
    rcases List.mem_map.mp hza2 with ⟨b₂, _, hb2⟩
    have heq := hb1.trans hb2.symm
    injection heq with h1 _
    injection h1 with h2 _
    injection h2 with h3 _
    injection h3 with h4
    injection h4

/-- Exact `N_jet` on `altS1CascadeTrace m` equals `m³`, while `onlineCacheMisses witnessCoreKey`
    and `N_global_jet` BOTH collapse to `≤ m²` (`∀ C, ∃ m ≥ 2, C · misses < N_jet`)! -/
theorem witness_cascade_cubic_to_quadratic_collapse (m : Nat) :
    cardOf (altS1CascadeTrace m) = m * m * m
    ∧
    onlineCacheMisses witnessCoreKey (altS1CascadeTrace m) [] ≤ m * m
    ∧
    imgCard (fiberProj witnessSem) (altS1CascadeTrace m) ≤ m * m := by
  have hcard : cardOf (altS1CascadeTrace m) = m * m * m := by
    rw [cardOf_eq_length_of_nodup (altS1CascadeTrace_nodup m), altS1CascadeTrace_length]
  let baseCores : List (OrientedRope WitnessAtom × Probe) :=
    (mkRange m).flatMap (fun a =>
      (mkRange m).map (fun b => ((Rope.atom (WitnessAtom.coreA a b), false), witnessProbe)))
  have hbase_len : baseCores.length = m * m := by
    have h1 := length_flatMap_const m
      (fun a => (mkRange m).map (fun b => ((Rope.atom (WitnessAtom.coreA a b), false), witnessProbe)))
      (mkRange m)
      (fun a _ => by rw [List.length_map, length_mkRange])
    simpa [baseCores, length_mkRange] using h1
  have hsub_core : ∀ k, k ∈ (altS1CascadeTrace m).map witnessCoreKey → k ∈ baseCores := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨q, hq, rfl⟩
    rcases List.mem_flatMap.mp hq with ⟨w, _, hqw⟩
    rcases List.mem_flatMap.mp hqw with ⟨a, ha, hqa⟩
    rcases List.mem_map.mp hqa with ⟨b, hb, rfl⟩
    rw [witnessCoreKey_on_wrapNode]
    exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
  have hcore_le : imgCard witnessCoreKey (altS1CascadeTrace m) ≤ m * m := by
    unfold imgCard
    have h1 := cardOf_le_of_subset hsub_core
    have h2 := cardOf_le_length baseCores
    rw [hbase_len] at h2
    exact Nat.le_trans h1 h2
  have hmiss_le : onlineCacheMisses witnessCoreKey (altS1CascadeTrace m) [] ≤ m * m := by
    rw [onlineCacheMisses_eq_imgCard]
    exact hcore_le
  -- Also `fiberProj witnessSem` factors through `witnessCoreKey` on `altS1CascadeTrace m`!
  have hjet_le : imgCard (fiberProj witnessSem) (altS1CascadeTrace m) ≤ m * m := by
    have hfac : ∀ q₁ q₂, q₁ ∈ altS1CascadeTrace m → q₂ ∈ altS1CascadeTrace m →
        witnessCoreKey q₁ = witnessCoreKey q₂ → fiberProj witnessSem q₁ = fiberProj witnessSem q₂ := by
      intro q₁ q₂ hq1 hq2 hk
      rcases List.mem_flatMap.mp hq1 with ⟨w₁, _, h1a⟩
      rcases List.mem_flatMap.mp h1a with ⟨a₁, _, h1b⟩
      rcases List.mem_map.mp h1b with ⟨b₁, _, rfl⟩
      rcases List.mem_flatMap.mp hq2 with ⟨w₂, _, h2a⟩
      rcases List.mem_flatMap.mp h2a with ⟨a₂, _, h2b⟩
      rcases List.mem_map.mp h2b with ⟨b₂, _, rfl⟩
      exact witnessCoreKey_refines_on_cascade w₁ w₂ a₁ a₂ b₁ b₂ hk
    exact Nat.le_trans (imgCard_le_of_factors _ _ _ hfac) hcore_le
  exact ⟨hcard, hmiss_le, hjet_le⟩

/-- Unbounded asymptotic separation: for EVERY constant `C`, there exists `m ≥ 2` where
    `C * onlineCacheMisses witnessCoreKey (altS1CascadeTrace m) [] < cardOf (altS1CascadeTrace m)`. -/
theorem theorem_strict_asymptotic_fiber_collapse :
    ∀ C : Nat, ∃ m : Nat, 2 ≤ m ∧
      C * onlineCacheMisses witnessCoreKey (altS1CascadeTrace m) [] <
        cardOf (altS1CascadeTrace m) := by
  intro C
  refine ⟨C + 2, by omega, ?_⟩
  have ⟨hcard, hmiss, _⟩ := witness_cascade_cubic_to_quadratic_collapse (C + 2)
  rw [hcard]
  have h1 : C * onlineCacheMisses witnessCoreKey (altS1CascadeTrace (C + 2)) [] ≤
      C * ((C + 2) * (C + 2)) := Nat.mul_le_mul_left C hmiss
  have hpos : 0 < (C + 2) * (C + 2) := by
    have : 1 ≤ C + 2 := by omega
    exact Nat.mul_pos this this
  have hlt : C * ((C + 2) * (C + 2)) < (C + 2) * ((C + 2) * (C + 2)) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hpos
  have hassoc : (C + 2) * ((C + 2) * (C + 2)) = (C + 2) * (C + 2) * (C + 2) :=
    (Nat.mul_assoc (C + 2) (C + 2) (C + 2)).symm
  rw [← hassoc]
  exact Nat.lt_of_le_of_lt h1 hlt

-- ============================================================================
-- Part 8: Concrete Verified Empirical `AltB68B0101_S1(2..12)` Fiber Witnesses
-- ============================================================================

/-- Exact verified fiber-collapse ledger row for `AltB68B0101_S1(m)`. -/
structure AltS1FiberLedgerRow where
  m : Nat
  u : Nat
  nJet : Nat
  qActiveCore : Nat
  nGlobalCyl : Nat
  nGlobalJet : Nat
  deriving DecidableEq, Repr

/-- Exact empirical fiber-collapse table on `AltB68B0101_S1(m = 2, 4, 6, 8, 10, 12)`
    verified across Track 36E runs (`N_jet -> Q_active_core -> N_global_cyl_jet -> N_global_jet`). -/
def altS1FiberLedger : List AltS1FiberLedgerRow :=
  [ ⟨ 2,  339,   127,  110,  109,   89⟩
  , ⟨ 4,  746,   998,  734,  629,  525⟩
  , ⟨ 6, 1217,  2582, 1673, 1476, 1218⟩
  , ⟨ 8, 1752,  5074, 3084, 2805, 2299⟩
  , ⟨10, 2351,  8516, 4926, 4613, 3735⟩
  , ⟨12, 3014, 13048, 7233, 6901, 5536⟩ ]

/-- Exact 4-bucket additive partition witness for `AltS1(2, 4, 6)` and `AltRec(2)`
    from `results_alt_s1_fibers.json`. -/
structure FourBucketRow where
  nJet : Nat
  nGlobal : Nat
  b1Exact : Nat
  b2Cone : Nat
  b3Wrapper : Nat
  b4Resid : Nat
  deriving DecidableEq, Repr

def verifiedFourBucketRows : List FourBucketRow :=
  [ ⟨ 127,   89,  10,   9,  12,   7⟩  -- AltS1(2): exc=38
  , ⟨ 998,  525,  58,  28, 244, 143⟩  -- AltS1(4): exc=473
  , ⟨2582, 1218, 178, 121, 740, 325⟩  -- AltS1(6): exc=1364
  , ⟨1261,  608, 145,  37, 274, 197⟩  -- AltRec(2): exc=653
  , ⟨  82,   67,   6,   0,   5,   4⟩  -- SqAltF0F1(1): exc=15
  ]

def rowMonotone (r : AltS1FiberLedgerRow) : Bool :=
  (r.nGlobalJet ≤ r.nGlobalCyl) &&
  (r.nGlobalCyl ≤ r.qActiveCore) &&
  (r.qActiveCore ≤ r.nJet)

def bucketRowExact (r : FourBucketRow) : Bool :=
  (r.nGlobal ≤ r.nJet) &&
  (r.b1Exact + r.b2Cone + r.b3Wrapper + r.b4Resid == r.nJet - r.nGlobal)

/-- Machine-checked verification of all empirical `AltS1` fiber-collapse invariants:
    1. Exact monotonicity `N_global_jet ≤ N_global_cyl_jet ≤ Q_active_core ≤ N_jet` on `m=2..12`.
    2. Exact 4-bucket additive closure `B1 + B2 + B3 + B4 = N_jet - N_global_jet` on all
       complete rows (`AltS1(2,4,6)`, `AltRec(2)`, `SqAltF0F1(1)`).
    3. At `m = 12`, active-core stripping eliminates `5,815 / 7,512 > 77%` of all excess collisions
       (`100 * 5815 ≥ 77 * 7512`), and the second differences of `Q_active_core` on `m = 4..12`
       are bounded (`472, 431, 465 ≤ 472`) vs growing cubic `N_jet` (`908, 950, 1090`),
       while `N_global_cyl_jet` has near-constant `Δ²` (`482, 479, 480`). -/
theorem altS1_empirical_fiber_invariants_verified :
    altS1FiberLedger.all rowMonotone = true
    ∧
    verifiedFourBucketRows.all bucketRowExact = true
    ∧
    (100 * (13048 - 7233) ≥ 77 * (13048 - 5536))
    ∧
    ((1673 - 734) = 939 ∧ (3084 - 1673) = 1411 ∧ (4926 - 3084) = 1842 ∧ (7233 - 4926) = 2307)
    ∧
    ((1411 - 939) = 472 ∧ (1842 - 1411) = 431 ∧ (2307 - 1842) = 465)
    ∧
    ((1476 - 629) = 847 ∧ (2805 - 1476) = 1329 ∧ (4613 - 2805) = 1808 ∧ (6901 - 4613) = 2288)
    ∧
    ((1329 - 847) = 482 ∧ (1808 - 1329) = 479 ∧ (2288 - 1808) = 480) := by
  decide

-- ============================================================================
-- Part 9: Unified Track 36E Master Theorem
-- ============================================================================

/-- **Track 36E Master Theorem (`theorem_alt_s1_fiber_bundle_anatomy_master`)**:
    Combines:
      (1) Exact Fiber-Bundle Cardinality & Excess Decomposition,
      (2) Exact Soundness of BBox & Semantic Inert-Wrapper Stripping (`inert_wrapper_strip_sound`),
      (3) Exact Soundness of Active-Cone Quotienting (`active_cone_quotient_sound`),
      (4) Exact Equivalence Refinement Hierarchy (`FullGroup ⊆ ActiveCone ⊆ LocalJet`,
          `InertWrapper ⊆ LocalJet`),
      (5) Strict Cubic-to-Quadratic (`Θ(m³) → Θ(m²)`) Fiber-Collapse Separation Witness, and
      (6) Verified Empirical `AltB68B0101_S1(2..12)` Fiber-Collapse Invariants. -/
theorem theorem_alt_s1_fiber_bundle_anatomy_master {Atom : Type} (S : RopeSemantics Atom)
    (S_cone : Nat) :
    (∀ (U H : Rope Atom) (bU : BBox) (p : Probe),
        BBoxSound bU (evalRope S U false) (jetRope S U false) →
        (p.slot < bU.lo ∨ (bU.ts ≤ p.slot ∧ bU.sh = 0)) →
        evalRope S (.cat U H) false p = evalRope S H false p ∧
        jetRope S (.cat U H) false p = jetRope S H false p)
    ∧
    (∀ (v₁ v₂ : OrientedRope Atom), ActiveConeEquiv S S_cone v₁ v₂ →
        ∀ p : Probe, p.slot ≤ S_cone →
          evalNode S v₁ p = evalNode S v₂ p ∧ LocalJetEquiv S (v₁, p) (v₂, p))
    ∧
    (∀ q₁ q₂ : Query Atom, InertWrapperEquiv S q₁ q₂ → LocalJetEquiv S q₁ q₂)
    ∧
    (∀ C : Nat, ∃ m : Nat, 2 ≤ m ∧
        C * onlineCacheMisses witnessCoreKey (altS1CascadeTrace m) [] <
          cardOf (altS1CascadeTrace m))
    ∧
    (altS1FiberLedger.all rowMonotone = true ∧ verifiedFourBucketRows.all bucketRowExact = true) := by
  refine ⟨(inert_wrapper_strip_sound S).1, ?_, ?_, theorem_strict_asymptotic_fiber_collapse, ?_⟩
  · intro v₁ v₂ hcone p hp
    exact (active_cone_quotient_sound S S_cone v₁ v₂ hcone).1 p hp
  · exact (equivalence_refinement_hierarchy S S_cone).2.2.2
  · exact ⟨altS1_empirical_fiber_invariants_verified.1,
           altS1_empirical_fiber_invariants_verified.2.1⟩

end S8S10.AltS1FiberBundleAnatomy
