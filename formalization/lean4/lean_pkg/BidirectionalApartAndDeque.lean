/-!
# Bidirectional Pure-$F^+$ `Apart` Preservation & Persistent Buffered Catenable Deque
# (`BidirectionalApartAndDeque.lean` — Sprint 22 Track 22C, Candidate 101 / `s8s10-cdd101`)

Standalone, `Init`-only, zero-`sorry`, zero-custom-axiom, zero-`native_decide` Lean 4.24.0
formalization mechanizing two foundational bridges for Candidate 101:

## Part 1: Lifting Tail-Anchored Permanent Separation (`Apart`) into Bidirectional Pure-$F^+$
1. **Concrete `CanonPoint` Dyadic Stream Model & Exact Strict Total Order (`cpLt`, `cpLe`)**:
   - Canonical trailing-`true`-stripped dyadic points `CanonPoint` (`stripOnes stk = stk`),
     exact total generators `evalStepFwd m` ($x_m$) and `evalStepBwd m` ($x_m^{-1}$),
     exact two-sided inverse laws, and exact 5-kind bidirectional Pure-$F^+$ ropes
     `LSRope` (`id | bshift | cat | rev | lift`).
   - Exact strict total order `cpLt` / `cpLe` on `CanonPoint` (`irrefl`, `trans`, `trichotomy`),
     proved strictly preserved by every `LSRope` (`evalLSRope_cpLt_iff`, `evalLSRope_injective`).
   - Syntactic **Polarity** (`HasPolarity .pos` / `HasPolarity .neg`, fully supporting `rev`!)
     proved to imply global monotonicity (`HasPolarity .pos r → p ≤ eval r p`;
     `HasPolarity .neg r → eval r p ≤ p`), strictly subsuming all monotone forward `PosRope`s
     (`bshift` positive, `lift`, forward `cat`).
2. **Dyadic Bounding Boxes (`BBox`), Suffix Inheritance (`Ext`), and Tail-Anchored `Apart`**:
   - `PureHistory` pairs a bidirectional `LSRope` transformation with an `intervalBase` anchor
     `BBox`, with live dyadic image `evalImage h = actBox h.rope h.anchor`.
   - `Ext h' h` (`intervalBase`-style narrowing) and `Apart h₁ h₂` (disjoint dyadic images,
     implying pointwise separation on every anchor point).
   - **Positive Theorems (`[机证]`)**:
     * `apart_preserved_ext` & `apart_preserved_intervalBaseNarrow`: `Apart` survives all
       `intervalBase`-style narrowing (`Ext`).
     * `apart_preserved_shared_ext` & `apart_preserved_pos_forward`: `Apart` survives all shared
       extensions AND all asymmetric monotone forward extensions (`bshift` positive, `lift`,
       forward `cat`) on the upper branch.
     * `apart_preserved_polarized`: exact **Polarized Bidirectional Preservation** — even WITH
       `rev`, if `OrderedApart h₁ h₂`, `HasPolarity .neg e₁`, and `HasPolarity .pos e₂`, then
       `Apart` survives!
     * `apart_preserved_bbox_guarded` & `apart_preserved_ts_ge_2`: exact **`BBox`-Disjointness /
       `ts ≥ 2` Lifted Subinterval Preservation** — even with arbitrary unconstrained `rev` inside
       `lift r ts`, if `h₁` remains in `slotLt ts` and `h₂` starts in `slotGe ts` (`ts ≥ 2`),
       `Apart` is permanently preserved!
   - Also formalizes monotone tail-anchored `MonoHistory` and proves `Front.split_forever`
     (`mono_split_forever`) to contrast directly with the bidirectional setting.
3. **Exact Bidirectional `rev`-Cancellation Counterexample (`[机证]` + `[证伪]`)**:
   - Concrete axiom-free witness (`a = x_0`, `b = x_0^2`, `c = x_2`, anchor `[1/2, 1]`):
     `a * b` and `a * c` are pure positive (`IsPosRope`) and strictly `Apart`, yet extending by
     `b⁻¹ * a⁻¹` and `c⁻¹ * a⁻¹` collapses BOTH to `id` (`GroupEq` to `.id`), erasing `Apart`!
   - Also proves the universal falsification `rev_erases_any_same_anchor_split`.

## Part 2: Verified Persistent Buffered Catenable Deque (`BufDeque`) & `Transport` Compatibility
1. **Balanced AVL Middle Spine (`Spine`)** with exact cached `height` and `bitLen`, leaf chunk
   bounds `1 ≤ len ≤ 64`, AVL rebalance (`balance`), arbitrary-height `spineConcat`,
   `spinePopFront`, and `spineDrop`.
2. **Persistent Buffered Catenable Deque (`BufDeque`)** (`front` 64-bit buffer + balanced `mid`
   spine + `rear` 64-bit buffer), implementing `empty`, `singleton`, `pushFront`, `concat`,
   `dropFront`, `toBits`, and explicit RAM cost / spine-descent counters.
3. **Machine-Checked Functional Correctness, Invariants, Cost Bounds & `Transport` Compatibility**:
   - `toBits_pushFront : toBits (pushFront b d) = b :: toBits d`
   - `toBits_concat : toBits (concat d1 d2) = toBits d1 ++ toBits d2`
   - `toBits_dropFront : toBits (dropFront k d) = (toBits d).drop k`
   - `wf_empty`, `wf_singleton`, `wf_pushFront`, `wf_concat`, `wf_dropFront`
   - `dropFront_fast_head_cost`, `dropFront_full_head64_k_le_20`,
     `dropFront_three_consecutive_le_20`, `dropFront_head_ge_k_empty_mid`,
     and `dropFront_spineSteps_le_height`
   - `BitSlp` → `BufDeque` verified conversion (`toBits_ofBitSlp`, `wf_ofBitSlp`) and exact
     `Transport(L, X, Y, R)` compatibility (`transport_slp_iff_deque`,
     `transportDeque_dropFront`, `transportDeque_pushFront`, `transportDeque_concat_left`,
     `transportDeque_concat_right`, `transportDeque_conjugate_pow`).
-/

namespace S8S10.BidirectionalApartAndDeque

/-! ============================================================================
    PART 1 — Lifting Tail-Anchored Permanent Separation (`Apart`) into
             Bidirectional Pure-$F^+$ (With `rev`)
    ============================================================================ -/

/-! ### 1.1 Concrete `CanonPoint` Dyadic Stream Model & Exact Strict Total Order -/

/-- Strip trailing `true` bits from a bitstring (`stk · 1^∞` canonicalization). -/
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
    intro hc
    rw [hc] at hrest
    cases hrest

theorem canon_cons_false {rest : List Bool} (h : stripOnes rest = rest) :
    stripOnes (false :: rest) = false :: rest := by
  simp [stripOnes, h]

theorem canon_cons_true_of_ne_nil {rest : List Bool}
    (h : stripOnes rest = rest) (hne : rest ≠ []) :
    stripOnes (true :: rest) = true :: rest := by
  cases rest with
  | nil => exact absurd rfl hne
  | cons _ _ => simp [stripOnes, h]

/-- Canonical complemented dyadic point `Ψ(slot, stk · 1^∞) ∈ (slot, slot + 1]`. -/
structure CanonPoint where
  slot : Nat
  stk : List Bool
  canon : stripOnes stk = stk
  deriving Repr

theorem CanonPoint.ext {x y : CanonPoint} (hslot : x.slot = y.slot) (hstk : x.stk = y.stk) :
    x = y := by
  cases x; cases y; simp only at hslot hstk; subst hslot; subst hstk; rfl

instance : DecidableEq CanonPoint := fun x y =>
  if hs : x.slot = y.slot then
    if hk : x.stk = y.stk then
      isTrue (CanonPoint.ext hs hk)
    else
      isFalse (fun h => hk (congrArg CanonPoint.stk h))
  else
    isFalse (fun h => hs (congrArg CanonPoint.slot h))

/-- Standard integer dyadic point `⟨s, [], rfl⟩` ($\Psi = s + 1$). -/
def CanonPoint.ofSlot (s : Nat) : CanonPoint := ⟨s, [], rfl⟩

/-- Sub-unit dyadic midpoint `⟨0, [false], rfl⟩` ($\Psi = 1/2$). -/
def CanonPoint.half : CanonPoint := ⟨0, [false], rfl⟩

/-- Exact strict lexicographic order on canonical complemented bitstrings (`[]` represents `1^∞`,
    the strict maximum of `(0, 1]`). -/
def stkLt : List Bool → List Bool → Bool
  | [], [] => false
  | [], _ :: _ => false
  | _ :: _, [] => true
  | false :: _, true :: _ => true
  | true :: _, false :: _ => false
  | false :: xs, false :: ys => stkLt xs ys
  | true :: xs, true :: ys => stkLt xs ys

@[simp] theorem stkLt_cons_nil (b : Bool) (xs : List Bool) : stkLt (b :: xs) [] = true := by
  cases b <;> rfl

theorem stkLt_irrefl (s : List Bool) : stkLt s s = false := by
  induction s with
  | nil => rfl
  | cons b rest ih => cases b <;> exact ih

theorem stkLt_asymm {a b : List Bool} (h : stkLt a b = true) : stkLt b a = false := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp [stkLt] at h
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases x <;> cases y <;> simp [stkLt] at h ⊢
      · exact ih h
      · exact ih h

theorem stkLt_trans {a b c : List Bool}
    (hab : stkLt a b = true) (hbc : stkLt b c = true) : stkLt a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b <;> simp [stkLt] at hab
  | cons x xs ih =>
    cases b with
    | nil =>
      cases c <;> simp [stkLt] at hbc
    | cons y ys =>
      cases c with
      | nil => exact stkLt_cons_nil x xs
      | cons z zs =>
        cases x <;> cases y <;> cases z <;> simp [stkLt] at hab hbc ⊢
        · exact ih hab hbc
        · exact ih hab hbc

theorem stkLt_trichotomy (a b : List Bool) :
    stkLt a b = true ∨ a = b ∨ stkLt b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons y ys => exact Or.inr (Or.inr (stkLt_cons_nil y ys))
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inl (stkLt_cons_nil x xs)
    | cons y ys =>
      cases x <;> cases y
      · rcases ih ys with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · rcases ih ys with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)

theorem stkLt_false_cons (s : List Bool) : stkLt (false :: s) s = true := by
  induction s with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · exact ih
    · rfl

/-- Exact strict total order on `CanonPoint` matching dyadic rational order $\Psi(p) < \Psi(q)$. -/
def cpLt (p q : CanonPoint) : Bool :=
  decide (p.slot < q.slot) || (decide (p.slot = q.slot) && stkLt p.stk q.stk)

/-- Exact non-strict total order on `CanonPoint` matching $\Psi(p) \le \Psi(q)$. -/
def cpLe (p q : CanonPoint) : Bool :=
  decide (p = q) || cpLt p q

theorem cpLt_irrefl (p : CanonPoint) : cpLt p p = false := by
  simp [cpLt, stkLt_irrefl]

theorem cpLt_asymm {p q : CanonPoint} (h : cpLt p q = true) : cpLt q p = false := by
  simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [cpLt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rcases h with hlt | ⟨heq, hstk⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr (stkLt_asymm hstk)⟩

theorem cpLt_ne {p q : CanonPoint} (h : cpLt p q = true) : p ≠ q := by
  intro heq
  subst heq
  rw [cpLt_irrefl] at h
  cases h

theorem cpLt_trans {p q r : CanonPoint}
    (hpq : cpLt p q = true) (hqr : cpLt q r = true) : cpLt p r = true := by
  simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpq hqr ⊢
  rcases hpq with h1 | ⟨e1, s1⟩
  · rcases hqr with h2 | ⟨e2, _⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · rcases hqr with h2 | ⟨e2, s2⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, stkLt_trans s1 s2⟩

theorem cpLt_trichotomy (p q : CanonPoint) :
    cpLt p q = true ∨ p = q ∨ cpLt q p = true := by
  by_cases hlt : p.slot < q.slot
  · exact Or.inl (by simp [cpLt, hlt])
  · by_cases hgt : q.slot < p.slot
    · exact Or.inr (Or.inr (by simp [cpLt, hgt]))
    · have heq : p.slot = q.slot := by omega
      rcases stkLt_trichotomy p.stk q.stk with hs | hs | hs
      · exact Or.inl (by simp [cpLt, heq, hs])
      · exact Or.inr (Or.inl (CanonPoint.ext heq hs))
      · exact Or.inr (Or.inr (by simp [cpLt, heq, hs]))

theorem cpLe_refl (p : CanonPoint) : cpLe p p = true := by
  simp [cpLe]

theorem cpLe_of_lt {p q : CanonPoint} (h : cpLt p q = true) : cpLe p q = true := by
  simp [cpLe, h]

theorem cpLe_iff {p q : CanonPoint} : cpLe p q = true ↔ p = q ∨ cpLt p q = true := by
  simp [cpLe]

theorem cpLe_trans {p q r : CanonPoint}
    (hpq : cpLe p q = true) (hqr : cpLe q r = true) : cpLe p r = true := by
  rw [cpLe_iff] at hpq hqr ⊢
  rcases hpq with rfl | h1
  · exact hqr
  · rcases hqr with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (cpLt_trans h1 h2)

theorem cpLt_of_lt_of_le {p q r : CanonPoint}
    (hpq : cpLt p q = true) (hqr : cpLe q r = true) : cpLt p r = true := by
  rw [cpLe_iff] at hqr
  rcases hqr with rfl | h2
  · exact hpq
  · exact cpLt_trans hpq h2

theorem cpLt_of_le_of_lt {p q r : CanonPoint}
    (hpq : cpLe p q = true) (hqr : cpLt q r = true) : cpLt p r = true := by
  rw [cpLe_iff] at hpq
  rcases hpq with rfl | h1
  · exact hqr
  · exact cpLt_trans h1 hqr

theorem cpLt_of_slot_lt {p q : CanonPoint} (h : p.slot < q.slot) : cpLt p q = true := by
  simp [cpLt, h]

theorem slot_le_of_cpLe {p q : CanonPoint} (h : cpLe p q = true) : p.slot ≤ q.slot := by
  rw [cpLe_iff] at h
  rcases h with rfl | hlt
  · exact Nat.le_refl _
  · simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
    rcases hlt with h1 | ⟨h1, _⟩ <;> omega

/-! ### 1.2 Exact Thompson-$F$ Generators, `BShiftOp`, and 5-Kind Bidirectional `LSRope` -/

/-- Exact total action of Thompson-$F$ generator $x_m$ (`evalStepFwd m`) on `CanonPoint`. -/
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

/-- Exact total action of inverse Thompson-$F$ generator $x_m^{-1}$ (`evalStepBwd m`). -/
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

/-- Exact right-inverse: `x_m^{-1}(x_m p) = p`. -/
theorem evalStepBwd_evalStepFwd (m : Nat) (p : CanonPoint) :
    evalStepBwd m (evalStepFwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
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

/-- Exact left-inverse: `x_m(x_m^{-1} p) = p`. -/
theorem evalStepFwd_evalStepBwd (m : Nat) (p : CanonPoint) :
    evalStepFwd m (evalStepBwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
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

/-- `evalStepFwd m` strictly preserves `cpLt`. -/
theorem evalStepFwd_cpLt (m : Nat) {p q : CanonPoint} (h : cpLt p q = true) :
    cpLt (evalStepFwd m p) (evalStepFwd m q) = true := by
  rcases p with ⟨s1, k1, c1⟩
  rcases q with ⟨s2, k2, c2⟩
  simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with hslot | ⟨heq, hstk⟩
  · by_cases h1 : s1 < m
    · rw [evalStepFwd_lt h1]
      by_cases h2 : s2 < m
      · rw [evalStepFwd_lt h2]; exact cpLt_of_slot_lt (by dsimp only; omega)
      · by_cases h2e : s2 = m
        · subst s2
          cases k2 with
          | nil => rw [evalStepFwd_eq_nil]; exact cpLt_of_slot_lt (by dsimp only; omega)
          | cons b rest =>
            cases b
            · rw [evalStepFwd_eq_false]; exact cpLt_of_slot_lt (by dsimp only; omega)
            · rw [evalStepFwd_eq_true]; exact cpLt_of_slot_lt (by dsimp only; omega)
        · rw [evalStepFwd_gt (by omega : m < s2)]; exact cpLt_of_slot_lt (by dsimp only; omega)
    · by_cases h1e : s1 = m
      · subst s1
        have h2gt : m < s2 := by omega
        rw [evalStepFwd_gt h2gt]
        cases k1 with
        | nil => rw [evalStepFwd_eq_nil]; exact cpLt_of_slot_lt (by dsimp only; omega)
        | cons b rest =>
          cases b
          · rw [evalStepFwd_eq_false]; exact cpLt_of_slot_lt (by dsimp only; omega)
          · rw [evalStepFwd_eq_true]; exact cpLt_of_slot_lt (by dsimp only; omega)
      · have h1gt : m < s1 := by omega
        have h2gt : m < s2 := by omega
        rw [evalStepFwd_gt h1gt, evalStepFwd_gt h2gt]
        exact cpLt_of_slot_lt (by dsimp only; omega)
  · subst heq
    by_cases h1 : s1 < m
    · rw [evalStepFwd_lt h1, evalStepFwd_lt h1]
      simp [cpLt, hstk]
    · by_cases h1e : s1 = m
      · subst s1
        cases k1 with
        | nil =>
          cases k2 <;> simp [stkLt] at hstk
        | cons b1 r1 =>
          cases k2 with
          | nil =>
            cases b1
            · rw [evalStepFwd_eq_false, evalStepFwd_eq_nil]
              exact cpLt_of_slot_lt (by dsimp only; omega)
            · rw [evalStepFwd_eq_true, evalStepFwd_eq_nil]
              have hne := (canon_of_cons_true c1).1
              cases r1 with
              | nil => exact absurd rfl hne
              | cons c cs => simp [cpLt, stkLt_cons_nil]
          | cons b2 r2 =>
            cases b1 <;> cases b2
            · rw [evalStepFwd_eq_false, evalStepFwd_eq_false]
              simp [cpLt, stkLt] at hstk ⊢
              exact hstk
            · rw [evalStepFwd_eq_false, evalStepFwd_eq_true]
              exact cpLt_of_slot_lt (by dsimp only; omega)
            · simp [stkLt] at hstk
            · rw [evalStepFwd_eq_true, evalStepFwd_eq_true]
              simp [cpLt, stkLt] at hstk ⊢
              exact hstk
      · have h1gt : m < s1 := by omega
        rw [evalStepFwd_gt h1gt, evalStepFwd_gt h1gt]
        simp [cpLt, hstk]

/-- `evalStepBwd m` strictly preserves `cpLt`. -/
theorem evalStepBwd_cpLt (m : Nat) {p q : CanonPoint} (h : cpLt p q = true) :
    cpLt (evalStepBwd m p) (evalStepBwd m q) = true := by
  rcases cpLt_trichotomy (evalStepBwd m p) (evalStepBwd m q) with hlt | heq | hgt
  · exact hlt
  · have := congrArg (evalStepFwd m) heq
    rw [evalStepFwd_evalStepBwd, evalStepFwd_evalStepBwd] at this
    exact absurd this (cpLt_ne h)
  · have hback := evalStepFwd_cpLt m hgt
    rw [evalStepFwd_evalStepBwd, evalStepFwd_evalStepBwd] at hback
    rw [cpLt_asymm h] at hback
    cases hback

/-- Every forward generator `x_m` is inflationary: `p ≤ x_m(p)`. -/
theorem evalStepFwd_inflationary (m : Nat) (p : CanonPoint) :
    cpLe p (evalStepFwd m p) = true := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [evalStepFwd_lt hlt]; exact cpLe_refl _
  · by_cases heq : s = m
    · subst s
      cases stk with
      | nil =>
        rw [evalStepFwd_eq_nil]
        exact cpLe_of_lt (cpLt_of_slot_lt (by dsimp only; omega))
      | cons b rest =>
        cases b
        · rw [evalStepFwd_eq_false]
          exact cpLe_of_lt (by simp [cpLt, stkLt_false_cons])
        · rw [evalStepFwd_eq_true]
          exact cpLe_of_lt (cpLt_of_slot_lt (by dsimp only; omega))
    · have hgt : m < s := by omega
      rw [evalStepFwd_gt hgt]
      exact cpLe_of_lt (cpLt_of_slot_lt (by dsimp only; omega))

/-- Every backward generator `x_m^{-1}` is deflationary: `x_m^{-1}(p) ≤ p`. -/
theorem evalStepBwd_deflationary (m : Nat) (p : CanonPoint) :
    cpLe (evalStepBwd m p) p = true := by
  have h := evalStepFwd_inflationary m (evalStepBwd m p)
  rw [evalStepFwd_evalStepBwd] at h
  exact h

/-- Iterate a function `n` times. -/
def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterFn f n (f x)

theorem iterFn_cpLt {f : CanonPoint → CanonPoint}
    (hf : ∀ {p q}, cpLt p q = true → cpLt (f p) (f q) = true)
    (n : Nat) {p q : CanonPoint} (h : cpLt p q = true) :
    cpLt (iterFn f n p) (iterFn f n q) = true := by
  induction n generalizing p q with
  | zero => exact h
  | succ n ih => exact ih (hf h)

theorem iterFn_inflationary {f : CanonPoint → CanonPoint}
    (hf : ∀ p, cpLe p (f p) = true) (n : Nat) (p : CanonPoint) :
    cpLe p (iterFn f n p) = true := by
  induction n generalizing p with
  | zero => exact cpLe_refl p
  | succ n ih => exact cpLe_trans (hf p) (ih (f p))

theorem iterFn_deflationary {f : CanonPoint → CanonPoint}
    (hf : ∀ p, cpLe (f p) p = true) (n : Nat) (p : CanonPoint) :
    cpLe (iterFn f n p) p = true := by
  induction n generalizing p with
  | zero => exact cpLe_refl p
  | succ n ih => exact cpLe_trans (ih (f p)) (hf p)

theorem iterFn_succ_right {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterFn f (n + 1) x = f (iterFn f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

theorem iterFn_inv {f g : CanonPoint → CanonPoint}
    (hfg : ∀ x, g (f x) = x) (n : Nat) (x : CanonPoint) :
    iterFn g n (iterFn f n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterFn_succ_right g n]
    change g (iterFn g n (iterFn f n (f x))) = x
    rw [ih (f x), hfg]

/-- Bidirectional `bshift(m, k)` operation representing $x_m^k$ for $k \in \mathbb{Z}$. -/
structure BShiftOp where
  m : Nat
  k : Int
  deriving Repr, DecidableEq

/-- Exact inverse of a `BShiftOp`. -/
def bshiftInv (op : BShiftOp) : BShiftOp := ⟨op.m, -op.k⟩

@[simp] theorem bshiftInv_inv (op : BShiftOp) : bshiftInv (bshiftInv op) = op := by
  cases op; simp [bshiftInv]

/-- Total action of `BShiftOp` on `CanonPoint`. -/
def evalBShift (op : BShiftOp) (p : CanonPoint) : CanonPoint :=
  match op.k with
  | Int.ofNat n => iterFn (evalStepFwd op.m) n p
  | Int.negSucc n => iterFn (evalStepBwd op.m) (n + 1) p

theorem evalBShift_inv_right (op : BShiftOp) (p : CanonPoint) :
    evalBShift (bshiftInv op) (evalBShift op p) = p := by
  rcases op with ⟨m, k⟩
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change iterFn (evalStepBwd m) (n + 1) (iterFn (evalStepFwd m) (n + 1) p) = p
      exact iterFn_inv (evalStepBwd_evalStepFwd m) (n + 1) p
  | negSucc n =>
    change iterFn (evalStepFwd m) (n + 1) (iterFn (evalStepBwd m) (n + 1) p) = p
    exact iterFn_inv (evalStepFwd_evalStepBwd m) (n + 1) p

theorem evalBShift_cpLt (op : BShiftOp) {p q : CanonPoint} (h : cpLt p q = true) :
    cpLt (evalBShift op p) (evalBShift op q) = true := by
  rcases op with ⟨m, k⟩
  cases k with
  | ofNat n => exact iterFn_cpLt (evalStepFwd_cpLt m) n h
  | negSucc n => exact iterFn_cpLt (evalStepBwd_cpLt m) (n + 1) h

theorem evalBShift_nonneg_inflationary {op : BShiftOp} (hk : 0 ≤ op.k) (p : CanonPoint) :
    cpLe p (evalBShift op p) = true := by
  rcases op with ⟨m, k⟩
  dsimp only at hk
  cases k with
  | ofNat n => exact iterFn_inflationary (evalStepFwd_inflationary m) n p
  | negSucc n => exact absurd hk (by omega)

theorem evalBShift_nonpos_deflationary {op : BShiftOp} (hk : op.k ≤ 0) (p : CanonPoint) :
    cpLe (evalBShift op p) p = true := by
  rcases op with ⟨m, k⟩
  dsimp only at hk
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact cpLe_refl p
    | succ n =>
      have hpos : (0 : Int) < Int.ofNat (n + 1) := Int.natCast_pos.mpr (Nat.succ_pos n)
      exact absurd hk (Int.not_le.mpr hpos)
  | negSucc n => exact iterFn_deflationary (evalStepBwd_deflationary m) (n + 1) p

/-- Exact 5-kind Pure-$F^+$ bidirectional `LSRope` AST (`id | bshift | cat | rev | lift`). -/
inductive LSRope where
  | id
  | bshift (op : BShiftOp)
  | cat (l r : LSRope)
  | rev (child : LSRope)
  | lift (child : LSRope) (d : Nat)
  deriving Repr, DecidableEq

/-- Directional total evaluator for `LSRope` (`isRev = false` forward, `isRev = true` inverse). -/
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

/-- Exact total two-sided inverse law for bidirectional `LSRope`. -/
theorem evalLSRopeDir_inv (r : LSRope) (isRev : Bool) (x : CanonPoint) :
    evalLSRopeDir r (!isRev) (evalLSRopeDir r isRev x) = x := by
  induction r generalizing isRev x with
  | id => rfl
  | bshift op =>
    cases isRev
    · exact evalBShift_inv_right op x
    · simpa [evalLSRopeDir, bshiftInv_inv] using evalBShift_inv_right (bshiftInv op) x
  | cat l r ihl ihr =>
    cases isRev
    · simp only [evalLSRopeDir, Bool.not_false]
      have h1 := ihr false (evalLSRopeDir l false x)
      simp only [Bool.not_false] at h1
      rw [h1]
      simpa using ihl false x
    · simp only [evalLSRopeDir, Bool.not_true]
      have h1 := ihl true (evalLSRopeDir r true x)
      simp only [Bool.not_true] at h1
      rw [h1]
      simpa using ihr true x
  | rev child ih =>
    simp only [evalLSRopeDir]
    exact ih (!isRev) x
  | lift child d ih =>
    by_cases hlt : x.slot < d
    · simp [evalLSRopeDir, hlt]
    · let y := evalLSRopeDir child isRev ⟨x.slot - d, x.stk, x.canon⟩
      have h1 : evalLSRopeDir (.lift child d) isRev x = ⟨y.slot + d, y.stk, y.canon⟩ := by
        simp [evalLSRopeDir, hlt, y]
      rw [h1]
      have hnot : ¬ y.slot + d < d := by omega
      have h2 : evalLSRopeDir (.lift child d) (!isRev) ⟨y.slot + d, y.stk, y.canon⟩ =
          ⟨(evalLSRopeDir child (!isRev) ⟨y.slot + d - d, y.stk, y.canon⟩).slot + d,
           (evalLSRopeDir child (!isRev) ⟨y.slot + d - d, y.stk, y.canon⟩).stk,
           (evalLSRopeDir child (!isRev) ⟨y.slot + d - d, y.stk, y.canon⟩).canon⟩ := by
        simp [evalLSRopeDir, hnot]
      rw [h2]
      have hsub : (⟨y.slot + d - d, y.stk, y.canon⟩ : CanonPoint) = y :=
        CanonPoint.ext (Nat.add_sub_cancel y.slot d) rfl
      have hback : evalLSRopeDir child (!isRev) ⟨y.slot + d - d, y.stk, y.canon⟩ =
          ⟨x.slot - d, x.stk, x.canon⟩ := by
        rw [hsub]
        exact ih isRev ⟨x.slot - d, x.stk, x.canon⟩
      exact CanonPoint.ext (by rw [hback]; dsimp only; omega) (by rw [hback])

theorem evalLSRope_rev_right (r : LSRope) (x : CanonPoint) :
    evalLSRope (.cat r (.rev r)) x = x := by
  simpa [evalLSRope, evalLSRopeDir] using evalLSRopeDir_inv r false x

theorem evalLSRope_rev_left (r : LSRope) (x : CanonPoint) :
    evalLSRope (.cat (.rev r) r) x = x := by
  simpa [evalLSRope, evalLSRopeDir] using evalLSRopeDir_inv r true x

/-- Every bidirectional `LSRope` (including arbitrary `rev`) strictly preserves `cpLt`. -/
theorem evalLSRopeDir_cpLt (r : LSRope) (isRev : Bool) {p q : CanonPoint}
    (h : cpLt p q = true) :
    cpLt (evalLSRopeDir r isRev p) (evalLSRopeDir r isRev q) = true := by
  induction r generalizing isRev p q with
  | id => exact h
  | bshift op =>
    cases isRev
    · exact evalBShift_cpLt op h
    · exact evalBShift_cpLt (bshiftInv op) h
  | cat l r ihl ihr =>
    cases isRev
    · exact ihr false (ihl false h)
    · exact ihl true (ihr true h)
  | rev child ih => exact ih (!isRev) h
  | lift child d ih =>
    simp only [evalLSRopeDir]
    split <;> split
    · exact h
    · rename_i hp hq
      exact cpLt_of_slot_lt (by dsimp only; omega)
    · rename_i hp hq
      have hslot := slot_le_of_cpLe (cpLe_of_lt h)
      omega
    · rename_i hp hq
      have hsub : cpLt ⟨p.slot - d, p.stk, p.canon⟩ ⟨q.slot - d, q.stk, q.canon⟩ = true := by
        simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        rcases h with h1 | ⟨e1, s1⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, s1⟩
      have hres := ih isRev hsub
      simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hres ⊢
      rcases hres with h1 | ⟨e1, s1⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, s1⟩

theorem evalLSRope_cpLt (r : LSRope) {p q : CanonPoint} (h : cpLt p q = true) :
    cpLt (evalLSRope r p) (evalLSRope r q) = true :=
  evalLSRopeDir_cpLt r false h

theorem evalLSRope_cpLt_iff (r : LSRope) (p q : CanonPoint) :
    cpLt (evalLSRope r p) (evalLSRope r q) = true ↔ cpLt p q = true := by
  constructor
  · intro h
    have hback := evalLSRope_cpLt (.rev r) h
    have h1 := evalLSRope_rev_right r p
    have h2 := evalLSRope_rev_right r q
    simp only [evalLSRope_cat] at h1 h2
    rw [h1, h2] at hback
    exact hback
  · exact evalLSRope_cpLt r

theorem evalLSRope_cpLe_iff (r : LSRope) (p q : CanonPoint) :
    cpLe (evalLSRope r p) (evalLSRope r q) = true ↔ cpLe p q = true := by
  rw [cpLe_iff, cpLe_iff, evalLSRope_cpLt_iff]
  constructor
  · rintro (heq | hlt)
    · left
      have := congrArg (evalLSRope (.rev r)) heq
      have h1 := evalLSRope_rev_right r p
      have h2 := evalLSRope_rev_right r q
      simp only [evalLSRope_cat] at h1 h2
      rw [h1, h2] at this
      exact this
    · exact Or.inr hlt
  · rintro (rfl | hlt)
    · exact Or.inl rfl
    · exact Or.inr hlt

theorem evalLSRope_injective (r : LSRope) {p q : CanonPoint}
    (h : evalLSRope r p = evalLSRope r q) : p = q := by
  have := congrArg (evalLSRope (.rev r)) h
  have h1 := evalLSRope_rev_right r p
  have h2 := evalLSRope_rev_right r q
  simp only [evalLSRope_cat] at h1 h2
  rw [h1, h2] at this
  exact this

/-- Semantic group equivalence of two `LSRope`s across all `CanonPoint`s. -/
def GroupEq (r1 r2 : LSRope) : Prop :=
  ∀ p : CanonPoint, evalLSRope r1 p = evalLSRope r2 p

/-- Monotone forward Pure-$F^+$ rope predicate (`id`, positive `bshift`, `lift`, forward `cat`,
    NO `rev` and NO negative `bshift`). -/
inductive IsPosRope : LSRope → Prop where
  | id : IsPosRope .id
  | bshift (m : Nat) (n : Nat) : IsPosRope (.bshift ⟨m, Int.ofNat n⟩)
  | cat {l r : LSRope} : IsPosRope l → IsPosRope r → IsPosRope (.cat l r)
  | lift {r : LSRope} (d : Nat) : IsPosRope r → IsPosRope (.lift r d)

/-- Polarity for bidirectional `LSRope`s (including `rev`!). -/
inductive RopePol where
  | pos  -- net inflationary: `∀ x, x ≤ eval r x`
  | neg  -- net deflationary: `∀ x, eval r x ≤ x`
  deriving Repr, DecidableEq

def RopePol.flip : RopePol → RopePol
  | .pos => .neg
  | .neg => .pos

/-- Syntactic polarity judgment on arbitrary bidirectional `LSRope`s (handling `rev` via parity flip!). -/
def hasPolarity : RopePol → LSRope → Prop
  | _, .id => True
  | .pos, .bshift op => 0 ≤ op.k
  | .neg, .bshift op => op.k ≤ 0
  | pol, .cat l r => hasPolarity pol l ∧ hasPolarity pol r
  | pol, .rev c => hasPolarity pol.flip c
  | pol, .lift c _ => hasPolarity pol c

theorem isPosRope_hasPolarity {r : LSRope} (h : IsPosRope r) : hasPolarity .pos r := by
  induction h with
  | id => trivial
  | bshift m n => exact Int.natCast_nonneg n
  | cat _ _ ihl ihr => exact ⟨ihl, ihr⟩
  | lift _ _ ih => exact ih

/-- **Polarity Monotonicity Theorem (with `rev`!):**
    Every bidirectional `LSRope` of positive polarity is globally inflationary, and every
    bidirectional `LSRope` of negative polarity is globally deflationary. -/
theorem evalLSRopeDir_polarity (r : LSRope) (isRev : Bool) :
    (hasPolarity (if isRev then .neg else .pos) r → ∀ p, cpLe p (evalLSRopeDir r isRev p) = true) ∧
    (hasPolarity (if isRev then .pos else .neg) r → ∀ p, cpLe (evalLSRopeDir r isRev p) p = true) := by
  induction r generalizing isRev with
  | id =>
    exact ⟨fun _ p => cpLe_refl p, fun _ p => cpLe_refl p⟩
  | bshift op =>
    cases isRev
    · constructor
      · intro h p; exact evalBShift_nonneg_inflationary h p
      · intro h p; exact evalBShift_nonpos_deflationary h p
    · constructor
      · intro h p
        have hk : 0 ≤ (bshiftInv op).k := by
          have h' : op.k ≤ 0 := h
          show 0 ≤ -op.k
          omega
        exact evalBShift_nonneg_inflationary hk p
      · intro h p
        have hk : (bshiftInv op).k ≤ 0 := by
          have h' : 0 ≤ op.k := h
          show -op.k ≤ 0
          omega
        exact evalBShift_nonpos_deflationary hk p
  | cat l r ihl ihr =>
    cases isRev
    · constructor
      · rintro ⟨hl, hr⟩ p
        exact cpLe_trans ((ihl false).1 hl p) ((ihr false).1 hr _)
      · rintro ⟨hl, hr⟩ p
        exact cpLe_trans ((ihr false).2 hr _) ((ihl false).2 hl p)
    · constructor
      · rintro ⟨hl, hr⟩ p
        exact cpLe_trans ((ihr true).1 hr p) ((ihl true).1 hl _)
      · rintro ⟨hl, hr⟩ p
        exact cpLe_trans ((ihl true).2 hl _) ((ihr true).2 hr p)
  | rev c ih =>
    cases isRev
    · simpa [evalLSRopeDir, hasPolarity, RopePol.flip] using ih true
    · simpa [evalLSRopeDir, hasPolarity, RopePol.flip] using ih false
  | lift c d ih =>
    constructor
    · intro h p
      by_cases hlt : p.slot < d
      · simp [evalLSRopeDir, hlt, cpLe_refl]
      · have hpol : hasPolarity (if isRev then .neg else .pos) c := by
          cases isRev <;> exact h
        have hstep := (ih isRev).1 hpol ⟨p.slot - d, p.stk, p.canon⟩
        simp only [evalLSRopeDir, hlt, ↓reduceIte]
        rw [cpLe_iff] at hstep ⊢
        rcases hstep with heq | hlt'
        · left
          exact CanonPoint.ext (by rw [← heq]; dsimp only; omega) (by rw [← heq])
        · right
          simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlt' ⊢
          rcases hlt' with h1 | ⟨e1, s1⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, s1⟩
    · intro h p
      by_cases hlt : p.slot < d
      · simp [evalLSRopeDir, hlt, cpLe_refl]
      · have hpol : hasPolarity (if isRev then .pos else .neg) c := by
          cases isRev <;> exact h
        have hstep := (ih isRev).2 hpol ⟨p.slot - d, p.stk, p.canon⟩
        simp only [evalLSRopeDir, hlt, ↓reduceIte]
        rw [cpLe_iff] at hstep ⊢
        rcases hstep with heq | hlt'
        · left
          exact CanonPoint.ext (by rw [heq]; dsimp only; omega) (by rw [heq])
        · right
          simp only [cpLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hlt' ⊢
          rcases hlt' with h1 | ⟨e1, s1⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, s1⟩

theorem evalLSRope_pos_inflationary {r : LSRope} (h : hasPolarity .pos r) (p : CanonPoint) :
    cpLe p (evalLSRope r p) = true :=
  (evalLSRopeDir_polarity r false).1 h p

theorem evalLSRope_neg_deflationary {r : LSRope} (h : hasPolarity .neg r) (p : CanonPoint) :
    cpLe (evalLSRope r p) p = true :=
  (evalLSRopeDir_polarity r false).2 h p

theorem evalLSRope_isPosRope_inflationary {r : LSRope} (h : IsPosRope r) (p : CanonPoint) :
    cpLe p (evalLSRope r p) = true :=
  evalLSRope_pos_inflationary (isPosRope_hasPolarity h) p

/-- `lift r d` fixes every point with `slot < d` (for ANY bidirectional `r`, even with `rev`!). -/
theorem evalLSRope_lift_below (r : LSRope) (d : Nat) (p : CanonPoint) (h : p.slot < d) :
    evalLSRope (.lift r d) p = p := by
  simp [evalLSRope, evalLSRopeDir, h]

/-- `lift r d` maps every point with `slot ≥ d` into `slot ≥ d` (for ANY bidirectional `r`!). -/
theorem evalLSRope_lift_above_slot (r : LSRope) (d : Nat) (p : CanonPoint) (h : d ≤ p.slot) :
    d ≤ (evalLSRope (.lift r d) p).slot := by
  have hnot : ¬ p.slot < d := by omega
  simp [evalLSRope, evalLSRopeDir, hnot]

/-! ### 1.3 Dyadic Bounding Boxes (`BBox`), `PureHistory`, Suffix Inheritance (`Ext`), and `Apart` -/

/-- Closed dyadic bounding box `[lo, hi]` over `CanonPoint`. -/
structure BBox where
  lo : CanonPoint
  hi : CanonPoint
  valid : cpLe lo hi = true
  deriving Repr

/-- Point membership in a dyadic bounding box. -/
def BBox.mem (B : BBox) (p : CanonPoint) : Prop :=
  cpLe B.lo p = true ∧ cpLe p B.hi = true

/-- Sub-box containment (`B' ⊆ B`), modeling `intervalBase` dyadic narrowing. -/
def BBox.Sub (B' B : BBox) : Prop :=
  cpLe B.lo B'.lo = true ∧ cpLe B'.hi B.hi = true

/-- Ordered strict separation (`B1` lies strictly to the left/below `B2`). -/
def BBox.OrderedDisjoint (B1 B2 : BBox) : Prop :=
  cpLt B1.hi B2.lo = true

/-- Symmetric strict bounding-box disjointness (`B1 ∩ B2 = ∅`). -/
def BBox.Disjoint (B1 B2 : BBox) : Prop :=
  BBox.OrderedDisjoint B1 B2 ∨ BBox.OrderedDisjoint B2 B1

/-- Exact image of a bounding box under any bidirectional `LSRope`. -/
def actBox (r : LSRope) (B : BBox) : BBox :=
  ⟨evalLSRope r B.lo, evalLSRope r B.hi, (evalLSRope_cpLe_iff r B.lo B.hi).mpr B.valid⟩

theorem actBox_cat (r1 r2 : LSRope) (B : BBox) :
    actBox (.cat r1 r2) B = actBox r2 (actBox r1 B) := rfl

theorem mem_actBox_iff (r : LSRope) (B : BBox) (p : CanonPoint) :
    (actBox r B).mem (evalLSRope r p) ↔ B.mem p := by
  simp [BBox.mem, actBox, evalLSRope_cpLe_iff]

theorem actBox_sub {r : LSRope} {B' B : BBox} (h : BBox.Sub B' B) :
    BBox.Sub (actBox r B') (actBox r B) :=
  ⟨(evalLSRope_cpLe_iff r B.lo B'.lo).mpr h.1, (evalLSRope_cpLe_iff r B'.hi B.hi).mpr h.2⟩

theorem actBox_disjoint_iff (r : LSRope) (B1 B2 : BBox) :
    BBox.Disjoint (actBox r B1) (actBox r B2) ↔ BBox.Disjoint B1 B2 := by
  simp [BBox.Disjoint, BBox.OrderedDisjoint, actBox, evalLSRope_cpLt_iff]

theorem bbox_disjoint_points {B1 B2 : BBox} (h : BBox.Disjoint B1 B2)
    {p1 p2 : CanonPoint} (h1 : B1.mem p1) (h2 : B2.mem p2) : p1 ≠ p2 := by
  rcases h with h12 | h21
  · exact cpLt_ne (cpLt_of_le_of_lt h1.2 (cpLt_of_lt_of_le h12 h2.1))
  · exact Ne.symm (cpLt_ne (cpLt_of_le_of_lt h2.2 (cpLt_of_lt_of_le h21 h1.1)))

theorem bbox_disjoint_sub {B1 B2 B1' B2' : BBox}
    (h : BBox.Disjoint B1 B2) (h1 : BBox.Sub B1' B1) (h2 : BBox.Sub B2' B2) :
    BBox.Disjoint B1' B2' := by
  rcases h with h12 | h21
  · exact Or.inl (cpLt_of_le_of_lt h1.2 (cpLt_of_lt_of_le h12 h2.1))
  · exact Or.inr (cpLt_of_le_of_lt h2.2 (cpLt_of_lt_of_le h21 h1.1))

/-- Semantic box invariance: `r` maps `src` inside `dst`. -/
def MapsIntoBox (r : LSRope) (src dst : BBox) : Prop :=
  BBox.Sub (actBox r src) dst

/-- A bidirectional Pure-$F^+$ branch history: accumulated `LSRope` transformation anchored on
    a base dyadic `BBox` (`intervalBase`). -/
structure PureHistory where
  rope : LSRope
  anchor : BBox
  deriving Repr

/-- Live dyadic bounding box of a `PureHistory` in the `CanonPoint` model. -/
def PureHistory.evalImage (h : PureHistory) : BBox :=
  actBox h.rope h.anchor

/-- Extend a `PureHistory` by appending a bidirectional `LSRope` step `e`. -/
def PureHistory.extend (h : PureHistory) (e : LSRope) : PureHistory :=
  ⟨.cat h.rope e, h.anchor⟩

/-- `intervalBase`-style narrowing of a `PureHistory` to a sub-box of its anchor. -/
def PureHistory.intervalBaseNarrow (h : PureHistory) (sub : BBox) : PureHistory :=
  ⟨h.rope, sub⟩

/-- Suffix inheritance / dyadic narrowing relation `Ext h' h` (`h'` refines `h`'s live image). -/
def Ext (h' h : PureHistory) : Prop :=
  BBox.Sub h'.evalImage h.evalImage

/-- Tail-anchored ordered permanent separation (`h₁` lies strictly left of `h₂`). -/
def OrderedApart (h1 h2 : PureHistory) : Prop :=
  BBox.OrderedDisjoint h1.evalImage h2.evalImage

/-- Tail-anchored permanent separation (`Apart h1 h2`): disjoint live dyadic bounding boxes. -/
def Apart (h1 h2 : PureHistory) : Prop :=
  BBox.Disjoint h1.evalImage h2.evalImage

theorem apart_symm {h1 h2 : PureHistory} (h : Apart h1 h2) : Apart h2 h1 :=
  h.symm

theorem orderedApart_to_apart {h1 h2 : PureHistory} (h : OrderedApart h1 h2) : Apart h1 h2 :=
  Or.inl h

/-- Semantic soundness: `Apart h1 h2` guarantees every anchor point of `h1` maps to a strictly
    distinct `CanonPoint` from every anchor point of `h2`. -/
theorem apart_implies_pointwise_ne {h1 h2 : PureHistory} (h : Apart h1 h2)
    {p1 p2 : CanonPoint} (hp1 : h1.anchor.mem p1) (hp2 : h2.anchor.mem p2) :
    evalLSRope h1.rope p1 ≠ evalLSRope h2.rope p2 :=
  bbox_disjoint_points h
    ((mem_actBox_iff h1.rope h1.anchor p1).mpr hp1)
    ((mem_actBox_iff h2.rope h2.anchor p2).mpr hp2)

/-- `Apart` on a shared anchor rules out `GroupEq`. -/
theorem apart_not_groupEq {h1 h2 : PureHistory} (h : Apart h1 h2)
    (hanch : h1.anchor = h2.anchor) : ¬ GroupEq h1.rope h2.rope := by
  intro heq
  have hmem1 : h1.anchor.mem h1.anchor.lo := ⟨cpLe_refl _, h1.anchor.valid⟩
  have hmem2 : h2.anchor.mem h1.anchor.lo := by rw [← hanch]; exact hmem1
  exact apart_implies_pointwise_ne h hmem1 hmem2 (heq h1.anchor.lo)

/-! ### 1.4 Positive Preservation Theorems (`[机证]`) -/

/-- **Theorem 1 (`Ext` / `intervalBase` Narrowing Preservation):**
    Suffix inheritance (`Ext`) preserves `Apart`. -/
theorem apart_preserved_ext {h1 h2 h1' h2' : PureHistory}
    (hap : Apart h1 h2) (he1 : Ext h1' h1) (he2 : Ext h2' h2) :
    Apart h1' h2' :=
  bbox_disjoint_sub hap he1 he2

/-- Explicit `intervalBase`-style narrowing induces `Ext`. -/
theorem intervalBaseNarrow_ext (h : PureHistory) (sub : BBox) (hsub : BBox.Sub sub h.anchor) :
    Ext (h.intervalBaseNarrow sub) h :=
  actBox_sub hsub

/-- **Theorem 2 (`intervalBase` Narrowing):**
    Narrowing both histories' anchors preserves `Apart`. -/
theorem apart_preserved_intervalBaseNarrow {h1 h2 : PureHistory} {sub1 sub2 : BBox}
    (hap : Apart h1 h2) (hs1 : BBox.Sub sub1 h1.anchor) (hs2 : BBox.Sub sub2 h2.anchor) :
    Apart (h1.intervalBaseNarrow sub1) (h2.intervalBaseNarrow sub2) :=
  apart_preserved_ext hap (intervalBaseNarrow_ext h1 sub1 hs1) (intervalBaseNarrow_ext h2 sub2 hs2)

/-- **Theorem 3 (Shared Extension Preservation):**
    Any shared Pure-$F^+$ extension `e` (including `bshift`, `lift`, `cat`, AND `rev`) preserves
    `Apart`. -/
theorem apart_preserved_shared_ext {h1 h2 : PureHistory} (hap : Apart h1 h2) (e : LSRope) :
    Apart (h1.extend e) (h2.extend e) :=
  (actBox_disjoint_iff e h1.evalImage h2.evalImage).mpr hap

/-- **Theorem 4 (Asymmetric Monotone Forward Preservation — `bshift` positive, `lift`, forward `cat`):**
    If `OrderedApart h1 h2`, extending the upper branch by ANY monotone forward `PosRope`
    (positive `bshift`, `lift`, forward `cat`) permanently preserves `OrderedApart` and `Apart`. -/
theorem apart_preserved_pos_forward {h1 h2 : PureHistory} (hap : OrderedApart h1 h2)
    {e2 : LSRope} (hpos : IsPosRope e2) :
    OrderedApart h1 (h2.extend e2) ∧ Apart h1 (h2.extend e2) := by
  have hge : cpLe h2.evalImage.lo (evalLSRope e2 h2.evalImage.lo) = true :=
    evalLSRope_isPosRope_inflationary hpos h2.evalImage.lo
  have hord : OrderedApart h1 (h2.extend e2) :=
    cpLt_of_lt_of_le hap hge
  exact ⟨hord, orderedApart_to_apart hord⟩

/-- **Theorem 5 (Polarized Bidirectional Preservation — WITH `rev`!):**
    Even when BOTH extensions `e1, e2` contain `rev`, if `OrderedApart h1 h2`, `hasPolarity .neg e1`,
    and `hasPolarity .pos e2`, then `OrderedApart` and `Apart` survive unconditionally! -/
theorem apart_preserved_polarized {h1 h2 : PureHistory} (hap : OrderedApart h1 h2)
    {e1 e2 : LSRope} (hneg : hasPolarity .neg e1) (hpos : hasPolarity .pos e2) :
    OrderedApart (h1.extend e1) (h2.extend e2) ∧ Apart (h1.extend e1) (h2.extend e2) := by
  have hle1 : cpLe (evalLSRope e1 h1.evalImage.hi) h1.evalImage.hi = true :=
    evalLSRope_neg_deflationary hneg h1.evalImage.hi
  have hge2 : cpLe h2.evalImage.lo (evalLSRope e2 h2.evalImage.lo) = true :=
    evalLSRope_pos_inflationary hpos h2.evalImage.lo
  have hord : OrderedApart (h1.extend e1) (h2.extend e2) :=
    cpLt_of_le_of_lt hle1 (cpLt_of_lt_of_le hap hge2)
  exact ⟨hord, orderedApart_to_apart hord⟩

/-- **Theorem 6 (`BBox`-Disjointness Guard for Arbitrary Bidirectional `LSRope`s with `rev`):**
    If opposing bidirectional extensions `e1, e2` (with arbitrary `rev`!) map the two live images
    into disjoint target boxes `T1, T2`, then `Apart` is preserved! -/
theorem apart_preserved_bbox_guarded {h1 h2 : PureHistory} {e1 e2 : LSRope} {T1 T2 : BBox}
    (hm1 : MapsIntoBox e1 h1.evalImage T1)
    (hm2 : MapsIntoBox e2 h2.evalImage T2)
    (hdisj : BBox.Disjoint T1 T2) :
    Apart (h1.extend e1) (h2.extend e2) :=
  bbox_disjoint_sub hdisj hm1 hm2

/-- Predicate that a bidirectional `LSRope` keeps slots `< d` strictly below `d`. -/
def PreservesSlotLt (d : Nat) (r : LSRope) : Prop :=
  ∀ p : CanonPoint, p.slot < d → (evalLSRope r p).slot < d

theorem preservesSlotLt_lift_above (d : Nat) (r : LSRope) :
    PreservesSlotLt d (.lift r d) := by
  intro p hp
  rw [evalLSRope_lift_below r d p hp]
  exact hp

theorem preservesSlotLt_id (d : Nat) : PreservesSlotLt d .id :=
  fun _ hp => hp

theorem preservesSlotLt_cat {d : Nat} {r1 r2 : LSRope}
    (h1 : PreservesSlotLt d r1) (h2 : PreservesSlotLt d r2) :
    PreservesSlotLt d (.cat r1 r2) :=
  fun p hp => h2 (evalLSRope r1 p) (h1 p hp)

/-- **Theorem 7 (`ts ≥ 2` / Disjoint-Subinterval Bidirectional Separation Preservation):**
    If threshold `ts ≥ 2` separates `h1` (`hi.slot < ts`) from `h2` (`ts ≤ lo.slot`), then for
    ANY `e1` preserving `slot < ts` and ANY completely arbitrary bidirectional `r2` (with
    arbitrary `rev`!) lifted above `ts` (`LSRope.lift r2 ts`), `OrderedApart` and `Apart` are
    permanently preserved! -/
theorem apart_preserved_ts_ge_2 {ts : Nat} (_hts : 2 ≤ ts) {h1 h2 : PureHistory}
    (h1_low : h1.evalImage.hi.slot < ts)
    (h2_high : ts ≤ h2.evalImage.lo.slot)
    {e1 : LSRope} (he1 : PreservesSlotLt ts e1)
    (r2 : LSRope) :
    OrderedApart (h1.extend e1) (h2.extend (.lift r2 ts)) ∧
    Apart (h1.extend e1) (h2.extend (.lift r2 ts)) := by
  have hlow' : (evalLSRope e1 h1.evalImage.hi).slot < ts := he1 h1.evalImage.hi h1_low
  have hhigh' : ts ≤ (evalLSRope (.lift r2 ts) h2.evalImage.lo).slot :=
    evalLSRope_lift_above_slot r2 ts h2.evalImage.lo h2_high
  have hord : OrderedApart (h1.extend e1) (h2.extend (.lift r2 ts)) := by
    change cpLt (evalLSRope e1 h1.evalImage.hi) (evalLSRope (.lift r2 ts) h2.evalImage.lo) = true
    exact cpLt_of_slot_lt (by omega)
  exact ⟨hord, orderedApart_to_apart hord⟩

/-! ### 1.5 Monotone Tail-Anchored `Front.split_forever` (Reference Baseline) -/

/-- Tail-anchored monotone branch history (new choices pushed on the front; tail is oldest). -/
abbrev MonoHistory := List Bool

/-- Suffix inheritance on monotone histories: `h` is a suffix of `h'`. -/
def ExtMono (h' h : MonoHistory) : Prop :=
  ∃ pref : List Bool, h' = pref ++ h

/-- Tail-anchored monotone separation: `h1` and `h2` diverge at a shared tail (`false` vs `true`). -/
def ApartMono (h1 h2 : MonoHistory) : Prop :=
  ∃ tail p1 p2 : List Bool,
    (h1 = p1 ++ false :: tail ∧ h2 = p2 ++ true :: tail) ∨
    (h1 = p1 ++ true :: tail ∧ h2 = p2 ++ false :: tail)

theorem list_suffix_same_tail_head_eq {p1 p2 tail : List Bool} {b1 b2 : Bool}
    (heq : p1 ++ b1 :: tail = p2 ++ b2 :: tail) : b1 = b2 := by
  have hrev := congrArg List.reverse heq
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc] at hrev
  have hcancel := List.append_cancel_left hrev
  injection hcancel

/-- **Monotone `Front.split_forever` (`[机证]`):**
    In a pure monotone (no-`rev`) branch history, once `ApartMono h1 h2` holds, ALL independent
    monotone extensions `ExtMono h1' h1` and `ExtMono h2' h2` remain permanently `ApartMono` and
    distinct (`h1' ≠ h2'`). -/
theorem mono_split_forever {h1 h2 h1' h2' : MonoHistory}
    (hap : ApartMono h1 h2) (he1 : ExtMono h1' h1) (he2 : ExtMono h2' h2) :
    ApartMono h1' h2' ∧ h1' ≠ h2' := by
  rcases hap with ⟨tail, p1, p2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rcases he1 with ⟨q1, rfl⟩
    rcases he2 with ⟨q2, rfl⟩
    refine ⟨⟨tail, q1 ++ p1, q2 ++ p2, Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩, ?_⟩
    intro heq
    rw [← List.append_assoc, ← List.append_assoc] at heq
    have hb := list_suffix_same_tail_head_eq heq
    cases hb
  · rcases he1 with ⟨q1, rfl⟩
    rcases he2 with ⟨q2, rfl⟩
    refine ⟨⟨tail, q1 ++ p1, q2 ++ p2, Or.inr ⟨by simp [List.append_assoc], by simp [List.append_assoc]⟩⟩, ?_⟩
    intro heq
    rw [← List.append_assoc, ← List.append_assoc] at heq
    have hb := list_suffix_same_tail_head_eq heq
    cases hb

/-! ### 1.6 Exact Bidirectional `rev`-Cancellation Counterexample (`[机证]` + `[证伪]`) -/

/-- Concrete anchor box `[1/2, 1]` = `[⟨0, [false]⟩, ⟨0, []⟩]`. -/
def witnessBox : BBox :=
  ⟨CanonPoint.half, CanonPoint.ofSlot 0, by decide⟩

/-- Shared prefix `a = x_0`. -/
def witnessA : LSRope := .bshift ⟨0, 1⟩

/-- Branch 1 suffix `b = x_0^2`. -/
def witnessB : LSRope := .bshift ⟨0, 2⟩

/-- Branch 2 suffix `c = x_2`. -/
def witnessC : LSRope := .bshift ⟨2, 1⟩

/-- Initial branch 1 history: `a · b` anchored on `[1/2, 1]`. -/
def witnessH1 : PureHistory := ⟨.cat witnessA witnessB, witnessBox⟩

/-- Initial branch 2 history: `a · c` anchored on `[1/2, 1]`. -/
def witnessH2 : PureHistory := ⟨.cat witnessA witnessC, witnessBox⟩

/-- Explicit inverse cancellation suffix for branch 1: `b⁻¹ · a⁻¹`. -/
def witnessCancel1 : LSRope := .cat (.rev witnessB) (.rev witnessA)

/-- Explicit inverse cancellation suffix for branch 2: `c⁻¹ · a⁻¹`. -/
def witnessCancel2 : LSRope := .cat (.rev witnessC) (.rev witnessA)

theorem witness_branches_pos :
    IsPosRope (.cat witnessA witnessB) ∧ IsPosRope (.cat witnessA witnessC) :=
  ⟨.cat (.bshift 0 1) (.bshift 0 2), .cat (.bshift 0 1) (.bshift 2 1)⟩

/-- Initially, `a · b` maps `[1/2, 1]` to `[2, 3]` and `a · c` maps `[1/2, 1]` to `[1, 2]`:
    strictly `Apart` (and non-`GroupEq`)! -/
theorem witness_initially_apart :
    Apart witnessH1 witnessH2 ∧ ¬ GroupEq witnessH1.rope witnessH2.rope := by
  have hap : Apart witnessH1 witnessH2 :=
    Or.inr (show cpLt witnessH2.evalImage.hi witnessH1.evalImage.lo = true by decide)
  exact ⟨hap, apart_not_groupEq hap rfl⟩

/-- `(a · b) · (b⁻¹ · a⁻¹) = id` identically on ALL `CanonPoint`s. -/
theorem witness_cancel1_eq_id :
    GroupEq (witnessH1.extend witnessCancel1).rope .id := by
  intro p
  change evalLSRope (.rev witnessA) (evalLSRope (.rev witnessB) (evalLSRope witnessB (evalLSRope witnessA p))) = p
  have hb := evalLSRope_rev_right witnessB (evalLSRope witnessA p)
  simp only [evalLSRope_cat] at hb
  rw [hb]
  have ha := evalLSRope_rev_right witnessA p
  simp only [evalLSRope_cat] at ha
  exact ha

/-- `(a · c) · (c⁻¹ · a⁻¹) = id` identically on ALL `CanonPoint`s. -/
theorem witness_cancel2_eq_id :
    GroupEq (witnessH2.extend witnessCancel2).rope .id := by
  intro p
  change evalLSRope (.rev witnessA) (evalLSRope (.rev witnessC) (evalLSRope witnessC (evalLSRope witnessA p))) = p
  have hc := evalLSRope_rev_right witnessC (evalLSRope witnessA p)
  simp only [evalLSRope_cat] at hc
  rw [hc]
  have ha := evalLSRope_rev_right witnessA p
  simp only [evalLSRope_cat] at ha
  exact ha

/-- **Exact Bidirectional `rev`-Cancellation Counterexample (`[机证]` + `[证伪]`):**
    Proves unconditionally (zero axioms!) that two initially `Apart`, pure-positive Pure-$F^+$
    histories `a * b` and `a * c` reconverge to `id` under unconstrained `rev` extensions
    `b⁻¹ * a⁻¹` and `c⁻¹ * a⁻¹`, completely erasing `Apart`!
    Therefore monotone `Front.split_forever` does NOT transfer unconditionally to arbitrary
    bidirectional group words without a polarity / `BBox`-disjointness / `ts ≥ 2` guard. -/
theorem rev_breaks_unconditional_split_forever :
    ∃ (h1 h2 : PureHistory) (e1 e2 : LSRope),
      IsPosRope h1.rope ∧ IsPosRope h2.rope ∧
      Apart h1 h2 ∧
      GroupEq (h1.extend e1).rope .id ∧
      GroupEq (h2.extend e2).rope .id ∧
      GroupEq (h1.extend e1).rope (h2.extend e2).rope ∧
      ¬ Apart (h1.extend e1) (h2.extend e2) := by
  refine ⟨witnessH1, witnessH2, witnessCancel1, witnessCancel2,
    witness_branches_pos.1, witness_branches_pos.2,
    witness_initially_apart.1,
    witness_cancel1_eq_id, witness_cancel2_eq_id, ?_, ?_⟩
  · intro p
    rw [witness_cancel1_eq_id p, witness_cancel2_eq_id p]
  · intro hap
    have hmem : witnessBox.mem witnessBox.lo := ⟨cpLe_refl _, witnessBox.valid⟩
    have hne := apart_implies_pointwise_ne hap hmem hmem
    have h1 := witness_cancel1_eq_id witnessBox.lo
    have h2 := witness_cancel2_eq_id witnessBox.lo
    exact hne (h1.trans h2.symm)

/-- **Universal Erasure Theorem (`[证伪]`):**
    For ANY two `PureHistory` instances sharing an anchor that are `Apart`, unconstrained `rev`
    extensions `e1 = .rev h1.rope` and `e2 = .rev h2.rope` ALWAYS erase `Apart` and reconverge
    both branches to `.id`. -/
theorem rev_erases_any_same_anchor_split {h1 h2 : PureHistory}
    (hanch : h1.anchor = h2.anchor) :
    GroupEq (h1.extend (.rev h1.rope)).rope .id ∧
    GroupEq (h2.extend (.rev h2.rope)).rope .id ∧
    ¬ Apart (h1.extend (.rev h1.rope)) (h2.extend (.rev h2.rope)) := by
  have hg1 : GroupEq (h1.extend (.rev h1.rope)).rope .id := evalLSRope_rev_right h1.rope
  have hg2 : GroupEq (h2.extend (.rev h2.rope)).rope .id := evalLSRope_rev_right h2.rope
  refine ⟨hg1, hg2, ?_⟩
  intro hap
  have hmem1 : h1.anchor.mem h1.anchor.lo := ⟨cpLe_refl _, h1.anchor.valid⟩
  have hmem2 : h2.anchor.mem h1.anchor.lo := by rw [← hanch]; exact hmem1
  exact apart_implies_pointwise_ne hap hmem1 hmem2 ((hg1 h1.anchor.lo).trans (hg2 h1.anchor.lo).symm)


/-! ============================================================================
    PART 2 — Verified Persistent Buffered Catenable Deque (`BufDeque`) &
             `Transport` Compatibility for `BitSlp`
    ============================================================================ -/

/-! ### 2.1 Balanced AVL Middle Spine (`Spine`) -/

/-- Front/rear buffer capacity matching `ls10_bk_rs_v35`'s `head64` / `tail64` register buffers. -/
def BUF_CAP : Nat := 64

/-- Hysteresis spill keep size (`32` bits kept in `front`, `33` bits flushed into `mid`/`rear`). -/
def SPILL_KEEP : Nat := 32

/-- Balanced AVL binary spine storing non-empty bit chunks (`1..=64` bits per leaf). -/
inductive Spine where
  | empty
  | leaf (bits : List Bool)
  | node (h : Nat) (len : Nat) (left right : Spine)
  deriving Repr, DecidableEq

/-- Flatten a `Spine` to its exact bitstring. -/
def Spine.toBits : Spine → List Bool
  | .empty => []
  | .leaf bs => bs
  | .node _ _ l r => l.toBits ++ r.toBits

/-- Cached height of a `Spine`. -/
def Spine.height : Spine → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node h _ _ _ => h

@[simp] theorem Spine.height_empty : Spine.empty.height = 0 := rfl
@[simp] theorem Spine.height_leaf (bs : List Bool) : (Spine.leaf bs).height = 1 := rfl
@[simp] theorem Spine.height_node (h len : Nat) (l r : Spine) :
    (Spine.node h len l r).height = h := rfl

/-- Cached bit-length of a `Spine`. -/
def Spine.bitLen : Spine → Nat
  | .empty => 0
  | .leaf bs => bs.length
  | .node _ len _ _ => len

@[simp] theorem Spine.bitLen_empty : Spine.empty.bitLen = 0 := rfl
@[simp] theorem Spine.bitLen_leaf (bs : List Bool) : (Spine.leaf bs).bitLen = bs.length := rfl
@[simp] theorem Spine.bitLen_node (h len : Nat) (l r : Spine) :
    (Spine.node h len l r).bitLen = len := rfl

/-- Structural node count (for well-founded termination of `spineConcat`). -/
def Spine.treeSize : Spine → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node _ _ l r => 1 + l.treeSize + r.treeSize

def Spine.isEmpty : Spine → Bool
  | .empty => true
  | _ => false

theorem Spine.isEmpty_iff {s : Spine} : s.isEmpty = true ↔ s = .empty := by
  cases s <;> simp [Spine.isEmpty]

/-- Structural well-formedness and AVL balance invariant for `Spine`. -/
inductive Spine.WF : Spine → Prop where
  | empty : Spine.WF .empty
  | leaf {bs : List Bool} (hne : bs ≠ []) (hle : bs.length ≤ BUF_CAP) : Spine.WF (.leaf bs)
  | node {h len : Nat} {l r : Spine}
      (hl : Spine.WF l) (hr : Spine.WF r)
      (hl_ne : l ≠ .empty) (hr_ne : r ≠ .empty)
      (hh : h = 1 + max l.height r.height)
      (hlen : len = l.bitLen + r.bitLen)
      (hbal1 : l.height ≤ r.height + 1)
      (hbal2 : r.height ≤ l.height + 1) :
      Spine.WF (.node h len l r)

theorem Spine.bitLen_eq_toBits_length {s : Spine} (h : s.WF) :
    s.bitLen = s.toBits.length := by
  induction h with
  | empty => rfl
  | leaf _ _ => rfl
  | @node h len l r _ _ _ _ _ hlen _ _ ihl ihr =>
    rw [Spine.bitLen_node, Spine.toBits, List.length_append, hlen, ihl, ihr]

theorem Spine.height_pos_of_ne_empty {s : Spine} (hwf : s.WF) (hne : s ≠ .empty) :
    1 ≤ s.height := by
  cases hwf with
  | empty => exact absurd rfl hne
  | leaf _ _ => exact Nat.le_refl 1
  | @node h len l r _ _ _ _ hh _ _ _ => simp only [Spine.height_node, hh]; omega

theorem Spine.height_eq_zero_iff {s : Spine} (hwf : s.WF) :
    s.height = 0 ↔ s = .empty := by
  constructor
  · intro hz
    by_cases hne : s = .empty
    · exact hne
    · have := Spine.height_pos_of_ne_empty hwf hne
      omega
  · rintro rfl; rfl

theorem Spine.bitLen_pos_of_ne_empty {s : Spine} (hwf : s.WF) (hne : s ≠ .empty) :
    0 < s.bitLen := by
  induction hwf with
  | empty => exact absurd rfl hne
  | @leaf bs hne_bs _ =>
    rw [Spine.bitLen_leaf]
    cases bs with
    | nil => exact absurd rfl hne_bs
    | cons _ _ => exact Nat.succ_pos _
  | @node h len l r _ _ hl_ne _ _ hlen _ _ ihl _ =>
    have := ihl hl_ne
    rw [Spine.bitLen_node, hlen]
    omega

/-- Smart node constructor maintaining cached height and bit-length. -/
def Spine.mkNode (l r : Spine) : Spine :=
  .node (1 + max l.height r.height) (l.bitLen + r.bitLen) l r

@[simp] theorem Spine.toBits_mkNode (l r : Spine) :
    (Spine.mkNode l r).toBits = l.toBits ++ r.toBits := rfl

@[simp] theorem Spine.height_mkNode (l r : Spine) :
    (Spine.mkNode l r).height = 1 + max l.height r.height := rfl

@[simp] theorem Spine.bitLen_mkNode (l r : Spine) :
    (Spine.mkNode l r).bitLen = l.bitLen + r.bitLen := rfl

theorem Spine.mkNode_ne_empty (l r : Spine) : Spine.mkNode l r ≠ .empty := by
  intro h; cases h

/-- Single/double AVL rebalancing constructor for two non-empty spines whose heights differ
    by at most 2. -/
def Spine.balance (l r : Spine) : Spine :=
  if l.height > r.height + 1 then
    match l with
    | .node _ _ ll lr =>
      if ll.height ≥ lr.height then
        Spine.mkNode ll (Spine.mkNode lr r)
      else
        match lr with
        | .node _ _ lrl lrr => Spine.mkNode (Spine.mkNode ll lrl) (Spine.mkNode lrr r)
        | _ => Spine.mkNode l r
    | _ => Spine.mkNode l r
  else if r.height > l.height + 1 then
    match r with
    | .node _ _ rl rr =>
      if rr.height ≥ rl.height then
        Spine.mkNode (Spine.mkNode l rl) rr
      else
        match rl with
        | .node _ _ rll rlr => Spine.mkNode (Spine.mkNode l rll) (Spine.mkNode rlr rr)
        | _ => Spine.mkNode l r
    | _ => Spine.mkNode l r
  else
    Spine.mkNode l r

theorem Spine.toBits_balance (l r : Spine) :
    (Spine.balance l r).toBits = l.toBits ++ r.toBits := by
  unfold Spine.balance
  split
  · cases l with
    | empty => rfl
    | leaf _ => rfl
    | node _ _ ll lr =>
      dsimp only
      split
      · simp [Spine.toBits, List.append_assoc]
      · cases lr with
        | empty => rfl
        | leaf _ => rfl
        | node _ _ lrl lrr => simp [Spine.toBits, List.append_assoc]
  · split
    · cases r with
      | empty => rfl
      | leaf _ => rfl
      | node _ _ rl rr =>
        dsimp only
        split
        · simp [Spine.toBits, List.append_assoc]
        · cases rl with
          | empty => rfl
          | leaf _ => rfl
          | node _ _ rll rlr => simp [Spine.toBits, List.append_assoc]
    · rfl

theorem Spine.balance_ne_empty (l r : Spine) : Spine.balance l r ≠ .empty := by
  unfold Spine.balance
  split
  · cases l with
    | empty => exact Spine.mkNode_ne_empty _ _
    | leaf _ => exact Spine.mkNode_ne_empty _ _
    | node _ _ ll lr =>
      dsimp only
      split
      · exact Spine.mkNode_ne_empty _ _
      · cases lr <;> exact Spine.mkNode_ne_empty _ _
  · split
    · cases r with
      | empty => exact Spine.mkNode_ne_empty _ _
      | leaf _ => exact Spine.mkNode_ne_empty _ _
      | node _ _ rl rr =>
        dsimp only
        split
        · exact Spine.mkNode_ne_empty _ _
        · cases rl <;> exact Spine.mkNode_ne_empty _ _
    · exact Spine.mkNode_ne_empty _ _

/-- AVL balance and sharp height-envelope theorem for `Spine.balance`. -/
theorem Spine.wf_and_height_balance {l r : Spine}
    (hl : l.WF) (hr : r.WF) (hl_ne : l ≠ .empty) (hr_ne : r ≠ .empty)
    (hd1 : l.height ≤ r.height + 2) (hd2 : r.height ≤ l.height + 2) :
    (Spine.balance l r).WF ∧
    max l.height r.height ≤ (Spine.balance l r).height ∧
    (Spine.balance l r).height ≤ max l.height r.height + 1 ∧
    (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
      (Spine.balance l r).height = max l.height r.height + 1) := by
  unfold Spine.balance
  split
  · rename_i hgt
    cases hl with
    | empty => exact absurd rfl hl_ne
    | leaf _ _ =>
      have hrp := Spine.height_pos_of_ne_empty hr hr_ne
      simp only [Spine.height_leaf] at hgt
      omega
    | @node hl_h hl_len ll lr hll hlr hll_ne hlr_ne hh_l _ hbal_l1 hbal_l2 =>
      dsimp only
      simp only [Spine.height_node, hh_l] at hgt hd1 ⊢
      split
      · rename_i hge
        have hr_wf : (Spine.mkNode lr r).WF :=
          .node hlr hr hlr_ne hr_ne rfl rfl (by omega) (by omega)
        have htop_wf : (Spine.mkNode ll (Spine.mkNode lr r)).WF :=
          .node hll hr_wf hll_ne (Spine.mkNode_ne_empty _ _) rfl rfl
            (by simp only [Spine.height_mkNode]; omega)
            (by simp only [Spine.height_mkNode]; omega)
        refine ⟨htop_wf, by simp only [Spine.height_mkNode]; omega,
          by simp only [Spine.height_mkNode]; omega, fun h _ => by omega⟩
      · rename_i hlt_lr
        cases hlr with
        | empty => exact absurd rfl hlr_ne
        | leaf _ _ =>
          have hll_p := Spine.height_pos_of_ne_empty hll hll_ne
          simp only [Spine.height_leaf] at hlt_lr
          omega
        | @node hlr_h hlr_len lrl lrr hlrl hlrr hlrl_ne hlrr_ne hh_lr _ hbal_lr1 hbal_lr2 =>
          dsimp only
          simp only [Spine.height_node, hh_lr] at hlt_lr hgt hd1 hbal_l1 hbal_l2 ⊢
          have hleft_wf : (Spine.mkNode ll lrl).WF :=
            .node hll hlrl hll_ne hlrl_ne rfl rfl (by omega) (by omega)
          have hright_wf : (Spine.mkNode lrr r).WF :=
            .node hlrr hr hlrr_ne hr_ne rfl rfl (by omega) (by omega)
          have htop_wf : (Spine.mkNode (Spine.mkNode ll lrl) (Spine.mkNode lrr r)).WF :=
            .node hleft_wf hright_wf (Spine.mkNode_ne_empty _ _) (Spine.mkNode_ne_empty _ _) rfl rfl
              (by simp only [Spine.height_mkNode]; omega)
              (by simp only [Spine.height_mkNode]; omega)
          refine ⟨htop_wf, by simp only [Spine.height_mkNode]; omega,
            by simp only [Spine.height_mkNode]; omega, fun h _ => by omega⟩
  · rename_i hnot_l
    split
    · rename_i hgt
      cases hr with
      | empty => exact absurd rfl hr_ne
      | leaf _ _ =>
        have hlp := Spine.height_pos_of_ne_empty hl hl_ne
        simp only [Spine.height_leaf] at hgt
        omega
      | @node hr_h hr_len rl rr hrl hrr hrl_ne hrr_ne hh_r _ hbal_r1 hbal_r2 =>
        dsimp only
        simp only [Spine.height_node, hh_r] at hgt hd2 ⊢
        split
        · rename_i hge
          have hl_wf : (Spine.mkNode l rl).WF :=
            .node hl hrl hl_ne hrl_ne rfl rfl (by omega) (by omega)
          have htop_wf : (Spine.mkNode (Spine.mkNode l rl) rr).WF :=
            .node hl_wf hrr (Spine.mkNode_ne_empty _ _) hrr_ne rfl rfl
              (by simp only [Spine.height_mkNode]; omega)
              (by simp only [Spine.height_mkNode]; omega)
          refine ⟨htop_wf, by simp only [Spine.height_mkNode]; omega,
            by simp only [Spine.height_mkNode]; omega, fun _ h => by omega⟩
        · rename_i hlt_rl
          cases hrl with
          | empty => exact absurd rfl hrl_ne
          | leaf _ _ =>
            have hrr_p := Spine.height_pos_of_ne_empty hrr hrr_ne
            simp only [Spine.height_leaf] at hlt_rl
            omega
          | @node hrl_h hrl_len rll rlr hrll hrlr hrll_ne hrlr_ne hh_rl _ hbal_rl1 hbal_rl2 =>
            dsimp only
            simp only [Spine.height_node, hh_rl] at hlt_rl hgt hd2 hbal_r1 hbal_r2 ⊢
            have hleft_wf : (Spine.mkNode l rll).WF :=
              .node hl hrll hl_ne hrll_ne rfl rfl (by omega) (by omega)
            have hright_wf : (Spine.mkNode rlr rr).WF :=
              .node hrlr hrr hrlr_ne hrr_ne rfl rfl (by omega) (by omega)
            have htop_wf : (Spine.mkNode (Spine.mkNode l rll) (Spine.mkNode rlr rr)).WF :=
              .node hleft_wf hright_wf (Spine.mkNode_ne_empty _ _) (Spine.mkNode_ne_empty _ _) rfl rfl
                (by simp only [Spine.height_mkNode]; omega)
                (by simp only [Spine.height_mkNode]; omega)
            refine ⟨htop_wf, by simp only [Spine.height_mkNode]; omega,
              by simp only [Spine.height_mkNode]; omega, fun _ h => by omega⟩
    · rename_i hnot_r
      have hwf : (Spine.mkNode l r).WF :=
        .node hl hr hl_ne hr_ne rfl rfl (by omega) (by omega)
      refine ⟨hwf, by simp only [Spine.height_mkNode]; omega,
        by simp only [Spine.height_mkNode]; omega,
        fun _ _ => by simp only [Spine.height_mkNode]; omega⟩

/-- Arbitrary-height AVL-balanced concatenation of two spines. -/
def spineConcat (s1 s2 : Spine) : Spine :=
  match s1, s2 with
  | .empty, s2 => s2
  | s1, .empty => s1
  | s1, s2 =>
    if s1.height > s2.height + 1 then
      match s1 with
      | .node _ _ l1 r1 => Spine.balance l1 (spineConcat r1 s2)
      | _ => Spine.mkNode s1 s2
    else if s2.height > s1.height + 1 then
      match s2 with
      | .node _ _ l2 r2 => Spine.balance (spineConcat s1 l2) r2
      | _ => Spine.mkNode s1 s2
    else
      Spine.mkNode s1 s2
termination_by s1.treeSize + s2.treeSize
decreasing_by
  all_goals simp [Spine.treeSize]; omega

theorem toBits_spineConcat (s1 s2 : Spine) :
    (spineConcat s1 s2).toBits = s1.toBits ++ s2.toBits := by
  induction hn : s1.treeSize + s2.treeSize using Nat.strongRecOn generalizing s1 s2 with
  | _ n ih =>
    unfold spineConcat
    cases s1 with
    | empty => simp [Spine.toBits]
    | leaf bs1 =>
      cases s2 with
      | empty => simp [Spine.toBits]
      | leaf bs2 =>
        dsimp only
        split
        · rfl
        · split
          · rfl
          · rfl
      | node h2 len2 l2 r2 =>
        dsimp only
        split
        · rfl
        · split
          · rw [Spine.toBits_balance]
            have hrec := ih ((Spine.leaf bs1).treeSize + l2.treeSize)
              (by simp [Spine.treeSize] at hn ⊢; omega) (.leaf bs1) l2 rfl
            rw [hrec]
            simp [Spine.toBits, List.append_assoc]
          · rfl
    | node h1 len1 l1 r1 =>
      cases s2 with
      | empty => simp [Spine.toBits]
      | leaf bs2 =>
        dsimp only
        split
        · rw [Spine.toBits_balance]
          have hrec := ih (r1.treeSize + (Spine.leaf bs2).treeSize)
            (by simp [Spine.treeSize] at hn ⊢; omega) r1 (.leaf bs2) rfl
          rw [hrec]
          simp [Spine.toBits, List.append_assoc]
        · split
          · rfl
          · rfl
      | node h2 len2 l2 r2 =>
        dsimp only
        split
        · rw [Spine.toBits_balance]
          have hrec := ih (r1.treeSize + (Spine.node h2 len2 l2 r2).treeSize)
            (by simp [Spine.treeSize] at hn ⊢; omega) r1 (.node h2 len2 l2 r2) rfl
          rw [hrec]
          simp [Spine.toBits, List.append_assoc]
        · split
          · rw [Spine.toBits_balance]
            have hrec := ih ((Spine.node h1 len1 l1 r1).treeSize + l2.treeSize)
              (by simp [Spine.treeSize] at hn ⊢; omega) (.node h1 len1 l1 r1) l2 rfl
            rw [hrec]
            simp [Spine.toBits, List.append_assoc]
          · rfl

theorem spineConcat_ne_empty_of_left {s1 s2 : Spine} (h : s1 ≠ .empty) :
    spineConcat s1 s2 ≠ .empty := by
  unfold spineConcat
  cases s1 with
  | empty => exact absurd rfl h
  | leaf _ =>
    cases s2 with
    | empty => exact h
    | leaf _ =>
      dsimp only
      split
      · exact Spine.mkNode_ne_empty _ _
      · split
        · exact Spine.mkNode_ne_empty _ _
        · exact Spine.mkNode_ne_empty _ _
    | node _ _ _ _ =>
      dsimp only
      split
      · exact Spine.mkNode_ne_empty _ _
      · split
        · exact Spine.balance_ne_empty _ _
        · exact Spine.mkNode_ne_empty _ _
  | node _ _ _ _ =>
    cases s2 with
    | empty => exact h
    | leaf _ =>
      dsimp only
      split
      · exact Spine.balance_ne_empty _ _
      · split
        · exact Spine.mkNode_ne_empty _ _
        · exact Spine.mkNode_ne_empty _ _
    | node _ _ _ _ =>
      dsimp only
      split
      · exact Spine.balance_ne_empty _ _
      · split
        · exact Spine.balance_ne_empty _ _
        · exact Spine.mkNode_ne_empty _ _

theorem spineConcat_ne_empty_of_right {s1 s2 : Spine} (h : s2 ≠ .empty) :
    spineConcat s1 s2 ≠ .empty := by
  cases s1 with
  | empty => simp [spineConcat]; exact h
  | leaf _ => exact spineConcat_ne_empty_of_left (by intro hc; cases hc)
  | node _ _ _ _ => exact spineConcat_ne_empty_of_left (by intro hc; cases hc)

/-- Full AVL well-formedness & height-envelope preservation for `spineConcat`. -/
theorem wf_and_height_spineConcat {s1 s2 : Spine} (h1 : s1.WF) (h2 : s2.WF) :
    (spineConcat s1 s2).WF ∧
    max s1.height s2.height ≤ (spineConcat s1 s2).height ∧
    (spineConcat s1 s2).height ≤ max s1.height s2.height + 1 := by
  induction hn : s1.treeSize + s2.treeSize using Nat.strongRecOn generalizing s1 s2 with
  | _ n ih =>
    cases h1 with
    | empty =>
      simp only [spineConcat, Spine.height_empty]
      exact ⟨h2, by omega, by omega⟩
    | @leaf bs1 hne1 hle1 =>
      cases h2 with
      | empty =>
        simp only [spineConcat, Spine.height_empty]
        exact ⟨.leaf hne1 hle1, by omega, by omega⟩
      | @leaf bs2 hne2 hle2 =>
        unfold spineConcat
        dsimp only
        have hif : (if (Spine.leaf bs1).height > (Spine.leaf bs2).height + 1 then
            Spine.mkNode (.leaf bs1) (.leaf bs2)
          else if (Spine.leaf bs2).height > (Spine.leaf bs1).height + 1 then
            Spine.mkNode (.leaf bs1) (.leaf bs2)
          else Spine.mkNode (.leaf bs1) (.leaf bs2)) = Spine.mkNode (.leaf bs1) (.leaf bs2) := by
          simp [Spine.height_leaf]
        rw [hif]
        have hwf : (Spine.mkNode (.leaf bs1) (.leaf bs2)).WF :=
          .node (.leaf hne1 hle1) (.leaf hne2 hle2) (by intro hc; cases hc) (by intro hc; cases hc)
            rfl rfl (by simp only [Spine.height_leaf]; omega) (by simp only [Spine.height_leaf]; omega)
        exact ⟨hwf, by simp only [Spine.height_mkNode, Spine.height_leaf]; omega,
          by simp only [Spine.height_mkNode, Spine.height_leaf]; omega⟩
      | @node h2v len2v l2 r2 hl2 hr2 hl2_ne hr2_ne hh2 hlen2 hbal21 hbal22 =>
        unfold spineConcat
        dsimp only
        have hnot1 : ¬ (Spine.leaf bs1).height > (Spine.node h2v len2v l2 r2).height + 1 := by
          simp only [Spine.height_leaf, Spine.height_node, hh2]; omega
        simp only [hnot1, ↓reduceIte]
        split
        · rename_i hgt2
          have hrec := ih ((Spine.leaf bs1).treeSize + l2.treeSize)
            (by simp [Spine.treeSize] at hn ⊢; omega) (.leaf hne1 hle1) hl2 rfl
          rcases hrec with ⟨hm_wf, hm_lo, hm_hi⟩
          have hm_ne : spineConcat (.leaf bs1) l2 ≠ .empty :=
            spineConcat_ne_empty_of_left (by intro hc; cases hc)
          have hhl2_pos := Spine.height_pos_of_ne_empty hl2 hl2_ne
          have hhr2_pos := Spine.height_pos_of_ne_empty hr2 hr2_ne
          simp only [Spine.height_leaf, Spine.height_node, hh2] at hgt2 hm_lo hm_hi ⊢
          have hbal := Spine.wf_and_height_balance hm_wf hr2 hm_ne hr2_ne (by omega) (by omega)
          rcases hbal with ⟨hb_wf, hb_lo, hb_hi, hb_eq⟩
          refine ⟨hb_wf, ?_, by omega⟩
          by_cases hcase : (spineConcat (.leaf bs1) l2).height ≤ r2.height + 1
          · have heq := hb_eq hcase (by omega)
            omega
          · omega
        · rename_i hnot2
          have hwf : (Spine.mkNode (.leaf bs1) (.node h2v len2v l2 r2)).WF :=
            .node (.leaf hne1 hle1) (.node hl2 hr2 hl2_ne hr2_ne hh2 hlen2 hbal21 hbal22)
              (by intro hc; cases hc) (by intro hc; cases hc) rfl rfl
              (by simp only [Spine.height_leaf, Spine.height_node, hh2]; omega)
              (by simp only [Spine.height_leaf, Spine.height_node, hh2] at hnot2 ⊢; omega)
          exact ⟨hwf, by simp only [Spine.height_mkNode, Spine.height_leaf, Spine.height_node]; omega,
            by simp only [Spine.height_mkNode, Spine.height_leaf, Spine.height_node]; omega⟩
    | @node h1v len1v l1 r1 hl1 hr1 hl1_ne hr1_ne hh1 hlen1 hbal11 hbal12 =>
      cases h2 with
      | empty =>
        simp only [spineConcat, Spine.height_empty]
        exact ⟨.node hl1 hr1 hl1_ne hr1_ne hh1 hlen1 hbal11 hbal12, by omega, by omega⟩
      | @leaf bs2 hne2 hle2 =>
        unfold spineConcat
        dsimp only
        split
        · rename_i hgt1
          have hrec := ih (r1.treeSize + (Spine.leaf bs2).treeSize)
            (by simp [Spine.treeSize] at hn ⊢; omega) hr1 (.leaf hne2 hle2) rfl
          rcases hrec with ⟨hm_wf, hm_lo, hm_hi⟩
          have hm_ne : spineConcat r1 (.leaf bs2) ≠ .empty :=
            spineConcat_ne_empty_of_right (by intro hc; cases hc)
          have hhl1_pos := Spine.height_pos_of_ne_empty hl1 hl1_ne
          have hhr1_pos := Spine.height_pos_of_ne_empty hr1 hr1_ne
          simp only [Spine.height_leaf, Spine.height_node, hh1] at hgt1 hm_lo hm_hi ⊢
          have hbal := Spine.wf_and_height_balance hl1 hm_wf hl1_ne hm_ne (by omega) (by omega)
          rcases hbal with ⟨hb_wf, hb_lo, hb_hi, hb_eq⟩
          refine ⟨hb_wf, ?_, by omega⟩
          by_cases hcase : (spineConcat r1 (.leaf bs2)).height ≤ l1.height + 1
          · have heq := hb_eq (by omega) hcase
            omega
          · omega
        · rename_i hnot1
          have hnot2 : ¬ (Spine.leaf bs2).height > (Spine.node h1v len1v l1 r1).height + 1 := by
            simp only [Spine.height_leaf, Spine.height_node, hh1]; omega
          simp only [hnot2, ↓reduceIte]
          have hwf : (Spine.mkNode (.node h1v len1v l1 r1) (.leaf bs2)).WF :=
            .node (.node hl1 hr1 hl1_ne hr1_ne hh1 hlen1 hbal11 hbal12) (.leaf hne2 hle2)
              (by intro hc; cases hc) (by intro hc; cases hc) rfl rfl
              (by simp only [Spine.height_leaf, Spine.height_node, hh1] at hnot1 ⊢; omega)
              (by simp only [Spine.height_leaf, Spine.height_node, hh1]; omega)
          exact ⟨hwf, by simp only [Spine.height_mkNode, Spine.height_leaf, Spine.height_node]; omega,
            by simp only [Spine.height_mkNode, Spine.height_leaf, Spine.height_node]; omega⟩
      | @node h2v len2v l2 r2 hl2 hr2 hl2_ne hr2_ne hh2 hlen2 hbal21 hbal22 =>
        subst hh1; subst hh2
        unfold spineConcat
        dsimp only
        split
        · rename_i hgt1
          have hrec := ih (r1.treeSize + (Spine.node (1 + max l2.height r2.height) len2v l2 r2).treeSize)
            (by simp [Spine.treeSize] at hn ⊢; omega)
            hr1 (.node hl2 hr2 hl2_ne hr2_ne rfl hlen2 hbal21 hbal22) rfl
          rcases hrec with ⟨hm_wf, hm_lo, hm_hi⟩
          have hm_ne : spineConcat r1 (.node (1 + max l2.height r2.height) len2v l2 r2) ≠ .empty :=
            spineConcat_ne_empty_of_right (by intro hc; cases hc)
          simp only [Spine.height_node] at hgt1 hm_lo hm_hi ⊢
          have hbal := Spine.wf_and_height_balance hl1 hm_wf hl1_ne hm_ne (by omega) (by omega)
          rcases hbal with ⟨hb_wf, hb_lo, hb_hi, hb_eq⟩
          refine ⟨hb_wf, ?_, by omega⟩
          by_cases hcase : (spineConcat r1 (.node (1 + max l2.height r2.height) len2v l2 r2)).height ≤ l1.height + 1
          · have heq := hb_eq (by omega) hcase
            omega
          · omega
        · rename_i hnot1
          split
          · rename_i hgt2
            have hrec := ih ((Spine.node (1 + max l1.height r1.height) len1v l1 r1).treeSize + l2.treeSize)
              (by simp [Spine.treeSize] at hn ⊢; omega)
              (.node hl1 hr1 hl1_ne hr1_ne rfl hlen1 hbal11 hbal12) hl2 rfl
            rcases hrec with ⟨hm_wf, hm_lo, hm_hi⟩
            have hm_ne : spineConcat (.node (1 + max l1.height r1.height) len1v l1 r1) l2 ≠ .empty :=
              spineConcat_ne_empty_of_left (by intro hc; cases hc)
            simp only [Spine.height_node] at hgt2 hm_lo hm_hi ⊢
            have hbal := Spine.wf_and_height_balance hm_wf hr2 hm_ne hr2_ne (by omega) (by omega)
            rcases hbal with ⟨hb_wf, hb_lo, hb_hi, hb_eq⟩
            refine ⟨hb_wf, ?_, by omega⟩
            by_cases hcase : (spineConcat (.node (1 + max l1.height r1.height) len1v l1 r1) l2).height ≤ r2.height + 1
            · have heq := hb_eq hcase (by omega)
              omega
            · omega
          · rename_i hnot2
            have hwf : (Spine.mkNode (.node (1 + max l1.height r1.height) len1v l1 r1)
                (.node (1 + max l2.height r2.height) len2v l2 r2)).WF :=
              .node (.node hl1 hr1 hl1_ne hr1_ne rfl hlen1 hbal11 hbal12)
                (.node hl2 hr2 hl2_ne hr2_ne rfl hlen2 hbal21 hbal22)
                (by intro hc; cases hc) (by intro hc; cases hc) rfl rfl
                (by simp only [Spine.height_node] at hnot1 ⊢; omega)
                (by simp only [Spine.height_node] at hnot2 ⊢; omega)
            exact ⟨hwf, by simp only [Spine.height_mkNode, Spine.height_node]; omega,
              by simp only [Spine.height_mkNode, Spine.height_node]; omega⟩

theorem wf_spineConcat {s1 s2 : Spine} (h1 : s1.WF) (h2 : s2.WF) :
    (spineConcat s1 s2).WF :=
  (wf_and_height_spineConcat h1 h2).1

/-- Pop the leftmost leaf chunk (`1..=64` bits) from a non-empty `Spine`. -/
def spinePopFront : Spine → Option (List Bool × Spine)
  | .empty => none
  | .leaf bs => some (bs, .empty)
  | .node _ _ l r =>
    match spinePopFront l with
    | none => spinePopFront r
    | some (hd, l') => some (hd, spineConcat l' r)

/-- Spine-descent step count of `spinePopFront`. -/
def spinePopFrontSteps : Spine → Nat
  | .empty => 0
  | .leaf _ => 1
  | .node _ _ l _ => 1 + spinePopFrontSteps l

theorem spinePopFrontSteps_le_height {s : Spine} (hwf : s.WF) :
    spinePopFrontSteps s ≤ s.height := by
  induction hwf with
  | empty => exact Nat.le_refl 0
  | leaf _ _ => exact Nat.le_refl 1
  | @node h len l r _ _ _ _ hh _ _ _ ihl _ =>
    simp only [spinePopFrontSteps, Spine.height_node, hh]
    omega

theorem spinePopFront_spec {s : Spine} (hwf : s.WF) (hne : s ≠ .empty) :
    ∃ hd rest, spinePopFront s = some (hd, rest) ∧
      hd ≠ [] ∧ hd.length ≤ BUF_CAP ∧ rest.WF ∧
      s.toBits = hd ++ rest.toBits := by
  induction hwf with
  | empty => exact absurd rfl hne
  | @leaf bs hne_bs hle_bs =>
    exact ⟨bs, .empty, rfl, hne_bs, hle_bs, .empty, by simp [Spine.toBits]⟩
  | @node h len l r hl hr hl_ne _ _ _ _ _ ihl _ =>
    rcases ihl hl_ne with ⟨hd, l', hpop, hhd_ne, hhd_le, hl'_wf, hbits⟩
    refine ⟨hd, spineConcat l' r, ?_, hhd_ne, hhd_le, wf_spineConcat hl'_wf hr, ?_⟩
    · simp [spinePopFront, hpop]
    · rw [Spine.toBits, hbits, toBits_spineConcat, List.append_assoc]

/-- Drop `k` bits from a `Spine`, returning a balanced `Spine`. -/
def spineDrop (k : Nat) (s : Spine) : Spine :=
  if k == 0 then s
  else
    match s with
    | .empty => .empty
    | .leaf bs =>
      let r := bs.drop k
      if r.isEmpty then .empty else .leaf r
    | .node _ _ l r =>
      if k < l.bitLen then
        spineConcat (spineDrop k l) r
      else
        spineDrop (k - l.bitLen) r

/-- Spine-descent step count of `spineDrop`. -/
def spineDropSteps (k : Nat) (s : Spine) : Nat :=
  if k == 0 then 0
  else
    match s with
    | .empty => 0
    | .leaf _ => 1
    | .node _ _ l r =>
      if k < l.bitLen then 1 + spineDropSteps k l
      else 1 + spineDropSteps (k - l.bitLen) r

theorem spineDropSteps_le_height (k : Nat) {s : Spine} (hwf : s.WF) :
    spineDropSteps k s ≤ s.height := by
  induction hwf generalizing k with
  | empty => simp [spineDropSteps]
  | leaf _ _ =>
    unfold spineDropSteps
    split <;> simp [Spine.height_leaf]
  | @node h len l r _ _ _ _ hh _ _ _ ihl ihr =>
    unfold spineDropSteps
    split
    · simp only [Spine.height_node]; omega
    · dsimp only
      split
      · have := ihl k
        simp only [Spine.height_node, hh]; omega
      · have := ihr (k - l.bitLen)
        simp only [Spine.height_node, hh]; omega

theorem wf_spineDrop (k : Nat) {s : Spine} (hwf : s.WF) :
    (spineDrop k s).WF := by
  induction hwf generalizing k with
  | empty =>
    unfold spineDrop
    split <;> exact .empty
  | @leaf bs hne hle =>
    unfold spineDrop
    split
    · exact .leaf hne hle
    · dsimp only
      split
      · exact .empty
      · rename_i hne_r
        have hnotnil : bs.drop k ≠ [] := by
          intro hc; rw [hc] at hne_r; simp at hne_r
        have hlen_le : (bs.drop k).length ≤ BUF_CAP := by
          have : (bs.drop k).length ≤ bs.length := by simp
          omega
        exact .leaf hnotnil hlen_le
  | @node h len l r hl hr hl_ne hr_ne hh hlen hbal1 hbal2 ihl ihr =>
    unfold spineDrop
    split
    · exact .node hl hr hl_ne hr_ne hh hlen hbal1 hbal2
    · dsimp only
      split
      · exact wf_spineConcat (ihl k) hr
      · exact ihr (k - l.bitLen)

theorem toBits_spineDrop (k : Nat) {s : Spine} (hwf : s.WF) :
    (spineDrop k s).toBits = s.toBits.drop k := by
  induction hwf generalizing k with
  | empty =>
    unfold spineDrop
    split <;> simp [Spine.toBits]
  | @leaf bs _ _ =>
    unfold spineDrop
    split
    · rename_i hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0; simp [Spine.toBits]
    · dsimp only
      split
      · rename_i hempty
        have hnil : bs.drop k = [] := List.isEmpty_iff.mp hempty
        simp [Spine.toBits, hnil]
      · rfl
  | @node h len l r hl hr _ _ _ _ _ _ ihl ihr =>
    unfold spineDrop
    split
    · rename_i hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0; simp [Spine.toBits]
    · dsimp only
      split
      · rename_i hlt
        rw [toBits_spineConcat, ihl k]
        have hbl : l.bitLen = l.toBits.length := Spine.bitLen_eq_toBits_length hl
        rw [hbl] at hlt
        simp only [Spine.toBits, List.drop_append]
        have hsub : k - l.toBits.length = 0 := by omega
        rw [hsub, List.drop_zero]
      · rename_i hge
        rw [ihr (k - l.bitLen)]
        have hbl : l.bitLen = l.toBits.length := Spine.bitLen_eq_toBits_length hl
        rw [hbl] at hge ⊢
        simp only [Spine.toBits, List.drop_append]
        have hdrop_l : l.toBits.drop k = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop_l, List.nil_append]

theorem spineDrop_ne_empty_of_lt {k : Nat} {s : Spine} (hwf : s.WF) (h : k < s.bitLen) :
    spineDrop k s ≠ .empty := by
  intro hemp
  have hbits := toBits_spineDrop k hwf
  rw [hemp] at hbits
  have hlen := congrArg List.length hbits
  simp only [Spine.toBits, List.length_nil, List.length_drop] at hlen
  have hbl := Spine.bitLen_eq_toBits_length hwf
  omega

/-! ### 2.2 Persistent Buffered Catenable Deque (`BufDeque`) -/

/-- Persistent Buffered Catenable Deque: 64-bit `front` buffer (`head64`) + balanced AVL `mid`
    spine + 64-bit `rear` buffer (`tail64`). -/
structure BufDeque where
  front : List Bool
  mid   : Spine
  rear  : List Bool
  deriving Repr, DecidableEq

/-- Exact bitstring semantics of `BufDeque`. -/
def BufDeque.toBits (d : BufDeque) : List Bool :=
  d.front ++ d.mid.toBits ++ d.rear

/-- Structural well-formedness invariant for `BufDeque`. -/
def BufDeque.WellFormed (d : BufDeque) : Prop :=
  d.front.length ≤ BUF_CAP ∧
  d.rear.length ≤ BUF_CAP ∧
  d.mid.WF ∧
  (d.front = [] → d.mid = .empty ∧ d.rear = []) ∧
  (d.mid ≠ .empty → d.front ≠ [] ∧ d.rear ≠ [])

/-- Empty `BufDeque`. -/
def BufDeque.empty : BufDeque := ⟨[], .empty, []⟩

/-- Singleton 1-bit `BufDeque`. -/
def BufDeque.singleton (b : Bool) : BufDeque := ⟨[b], .empty, []⟩

/-- Push a single bit onto the front of a `BufDeque` in $O(1)$ amortized (with hysteresis spill
    when `front` hits `BUF_CAP = 64`). -/
def BufDeque.pushFront (b : Bool) (d : BufDeque) : BufDeque :=
  if d.front.length < BUF_CAP then
    ⟨b :: d.front, d.mid, d.rear⟩
  else
    let newFront := (b :: d.front).take SPILL_KEEP
    let spill := (b :: d.front).drop SPILL_KEEP
    if d.rear.isEmpty && d.mid.isEmpty then
      ⟨newFront, .empty, spill⟩
    else
      ⟨newFront, spineConcat (.leaf spill) d.mid, d.rear⟩

/-- Concatenate two `BufDeque`s preserving `front` and `rear` buffers and joining middle spines. -/
def BufDeque.concat (d1 d2 : BufDeque) : BufDeque :=
  if d1.front.isEmpty && d1.mid.isEmpty && d1.rear.isEmpty then
    d2
  else if d2.front.isEmpty && d2.mid.isEmpty && d2.rear.isEmpty then
    d1
  else
    let m1 := if d1.rear.isEmpty then d1.mid else spineConcat d1.mid (.leaf d1.rear)
    if d2.mid.isEmpty && d2.rear.isEmpty then
      ⟨d1.front, m1, d2.front⟩
    else
      let m2 := if d2.front.isEmpty then d2.mid else spineConcat (.leaf d2.front) d2.mid
      ⟨d1.front, spineConcat m1 m2, d2.rear⟩

/-- Drop `k` bits from the front of a `BufDeque`:
    - **Fast Path (`k < d.front.length`, including every `k ≤ 20` on a full 64-bit `front`!)**:
      slices `d.front.drop k` directly in $O(1)$ with ZERO spine descent!
    - **Empty-Spine Boundary (`k = d.front.length ∧ d.mid = .empty`)**:
      promotes `d.rear` to `d.front` in $O(1)$ with ZERO spine descent!
    - **Slow Path (`k ≥ d.front.length`, non-empty spine)**:
      descends balanced `d.mid` via `spineDrop` and refills `d.front` via `spinePopFront`. -/
def BufDeque.dropFront (k : Nat) (d : BufDeque) : BufDeque :=
  if k == 0 then
    d
  else if k < d.front.length then
    ⟨d.front.drop k, d.mid, d.rear⟩
  else
    let k' := k - d.front.length
    if k' < d.mid.bitLen then
      let m' := spineDrop k' d.mid
      match spinePopFront m' with
      | some (hd, m'') => ⟨hd, m'', d.rear⟩
      | none => ⟨d.rear, .empty, []⟩
    else
      let k'' := k' - d.mid.bitLen
      ⟨d.rear.drop k'', .empty, []⟩

/-- Exact spine-descent step counter for `BufDeque.dropFront` (0 on every fast-head hit!). -/
def BufDeque.dropFrontSpineSteps (k : Nat) (d : BufDeque) : Nat :=
  if k == 0 then 0
  else if k < d.front.length then 0
  else
    let k' := k - d.front.length
    if k' < d.mid.bitLen then
      spineDropSteps k' d.mid + spinePopFrontSteps (spineDrop k' d.mid)
    else
      0

/-- Exact abstract RAM step cost for `BufDeque.dropFront` (`1` on every fast-head hit!). -/
def BufDeque.dropFrontCost (k : Nat) (d : BufDeque) : Nat :=
  1 + BufDeque.dropFrontSpineSteps k d

/-! ### 2.3 Full Functional Correctness & Invariant Preservation (`[机证]`) -/

@[simp] theorem toBits_empty : BufDeque.empty.toBits = [] := rfl

@[simp] theorem toBits_singleton (b : Bool) : (BufDeque.singleton b).toBits = [b] := rfl

theorem wf_empty : BufDeque.empty.WellFormed := by
  refine ⟨by decide, by decide, .empty, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩

theorem wf_singleton (b : Bool) : (BufDeque.singleton b).WellFormed := by
  refine ⟨by simp [BufDeque.singleton, BUF_CAP], by simp [BufDeque.singleton, BUF_CAP], .empty,
    (fun h => by cases h), fun h => absurd rfl h⟩

/-- **Functional Correctness 1 (`pushFront`):** unconditional for ALL `BufDeque`s! -/
theorem toBits_pushFront (b : Bool) (d : BufDeque) :
    (BufDeque.pushFront b d).toBits = b :: d.toBits := by
  unfold BufDeque.pushFront
  split
  · simp [BufDeque.toBits]
  · dsimp only
    split
    · rename_i hempty
      simp only [Bool.and_eq_true, List.isEmpty_iff, Spine.isEmpty_iff] at hempty
      rcases hempty with ⟨hrear, hmid⟩
      simp only [BufDeque.toBits, Spine.toBits, hrear, hmid, List.append_nil]
      exact List.take_append_drop SPILL_KEEP (b :: d.front)
    · simp only [BufDeque.toBits, toBits_spineConcat, Spine.toBits]
      rw [← List.append_assoc ((b :: d.front).take SPILL_KEEP),
          List.take_append_drop SPILL_KEEP (b :: d.front)]
      simp [List.append_assoc]

/-- **Invariant Preservation 1 (`pushFront`):** -/
theorem wf_pushFront (b : Bool) {d : BufDeque} (hwf : d.WellFormed) :
    (BufDeque.pushFront b d).WellFormed := by
  rcases hwf with ⟨hflen, hrlen, hmid_wf, hfront_empty, hmid_ne⟩
  unfold BufDeque.pushFront
  split
  · rename_i hlt
    refine ⟨by simp; omega, hrlen, hmid_wf, (fun h => by cases h), ?_⟩
    intro hm
    exact ⟨(by intro hc; cases hc), (hmid_ne hm).2⟩
  · rename_i hge
    have hfeq : d.front.length = BUF_CAP := by omega
    have hnew_len : ((b :: d.front).take SPILL_KEEP).length = SPILL_KEEP := by
      simp [BUF_CAP, SPILL_KEEP, hfeq]
    have hspill_len : ((b :: d.front).drop SPILL_KEEP).length = BUF_CAP + 1 - SPILL_KEEP := by
      simp [BUF_CAP, SPILL_KEEP, hfeq]
    have hnew_ne : (b :: d.front).take SPILL_KEEP ≠ [] := by
      intro hc; rw [hc] at hnew_len; simp [SPILL_KEEP] at hnew_len
    have hspill_ne : (b :: d.front).drop SPILL_KEEP ≠ [] := by
      intro hc; rw [hc] at hspill_len; simp [BUF_CAP, SPILL_KEEP] at hspill_len
    dsimp only
    split
    · refine ⟨by rw [hnew_len]; decide, by rw [hspill_len]; decide, .empty,
        fun h => absurd h hnew_ne, fun h => absurd rfl h⟩
    · rename_i hnot_empty
      have hrear_ne : d.rear ≠ [] := by
        intro hr
        have hm : d.mid = .empty := by
          by_cases hm0 : d.mid = .empty
          · exact hm0
          · exact absurd hr (hmid_ne hm0).2
        simp [hr, hm, Spine.isEmpty] at hnot_empty
      have hleaf_wf : (Spine.leaf ((b :: d.front).drop SPILL_KEEP)).WF :=
        .leaf hspill_ne (by rw [hspill_len]; decide)
      refine ⟨by rw [hnew_len]; decide, hrlen, wf_spineConcat hleaf_wf hmid_wf,
        fun h => absurd h hnew_ne, fun _ => ⟨hnew_ne, hrear_ne⟩⟩

/-- **Functional Correctness 2 (`concat`):** unconditional for ALL `BufDeque`s! -/
theorem toBits_concat (d1 d2 : BufDeque) :
    (BufDeque.concat d1 d2).toBits = d1.toBits ++ d2.toBits := by
  unfold BufDeque.concat
  split
  · rename_i h1
    simp only [Bool.and_eq_true, List.isEmpty_iff, Spine.isEmpty_iff] at h1
    rcases h1 with ⟨⟨hf1, hm1⟩, hr1⟩
    simp [BufDeque.toBits, hf1, hm1, hr1, Spine.toBits]
  · split
    · rename_i h2
      simp only [Bool.and_eq_true, List.isEmpty_iff, Spine.isEmpty_iff] at h2
      rcases h2 with ⟨⟨hf2, hm2⟩, hr2⟩
      simp [BufDeque.toBits, hf2, hm2, hr2, Spine.toBits]
    · dsimp only
      split
      · rename_i h2mr
        simp only [Bool.and_eq_true, List.isEmpty_iff, Spine.isEmpty_iff] at h2mr
        rcases h2mr with ⟨hm2, hr2⟩
        split
        · rename_i hr1
          have hr1' : d1.rear = [] := List.isEmpty_iff.mp hr1
          simp [BufDeque.toBits, hr1', hm2, hr2, Spine.toBits, List.append_assoc]
        · simp [BufDeque.toBits, toBits_spineConcat, hm2, hr2, Spine.toBits, List.append_assoc]
      · split <;> split
        · rename_i hr1 hf2
          have hr1' : d1.rear = [] := List.isEmpty_iff.mp hr1
          have hf2' : d2.front = [] := List.isEmpty_iff.mp hf2
          simp [BufDeque.toBits, toBits_spineConcat, hr1', hf2', List.append_assoc]
        · rename_i hr1 _
          have hr1' : d1.rear = [] := List.isEmpty_iff.mp hr1
          simp [BufDeque.toBits, toBits_spineConcat, hr1', Spine.toBits, List.append_assoc]
        · rename_i _ hf2
          have hf2' : d2.front = [] := List.isEmpty_iff.mp hf2
          simp [BufDeque.toBits, toBits_spineConcat, hf2', Spine.toBits, List.append_assoc]
        · simp [BufDeque.toBits, toBits_spineConcat, Spine.toBits, List.append_assoc]

/-- **Invariant Preservation 2 (`concat`):** -/
theorem wf_concat {d1 d2 : BufDeque} (hwf1 : d1.WellFormed) (hwf2 : d2.WellFormed) :
    (BufDeque.concat d1 d2).WellFormed := by
  unfold BufDeque.concat
  split
  · exact hwf2
  · rename_i h1_ne
    split
    · exact hwf1
    · rename_i h2_ne
      rcases hwf1 with ⟨hf1_le, hr1_le, hm1_wf, hf1_emp, hm1_ne⟩
      rcases hwf2 with ⟨hf2_le, hr2_le, hm2_wf, hf2_emp, hm2_ne⟩
      have hf1_ne : d1.front ≠ [] := by
        intro hc
        rcases hf1_emp hc with ⟨hm, hr⟩
        simp [hc, hm, hr, Spine.isEmpty] at h1_ne
      have hf2_ne : d2.front ≠ [] := by
        intro hc
        rcases hf2_emp hc with ⟨hm, hr⟩
        simp [hc, hm, hr, Spine.isEmpty] at h2_ne
      have hm1'_wf : (if d1.rear.isEmpty then d1.mid else spineConcat d1.mid (.leaf d1.rear)).WF := by
        split
        · exact hm1_wf
        · rename_i hr1_ne
          have hr1_nnil : d1.rear ≠ [] := by
            intro hc; rw [hc] at hr1_ne; simp at hr1_ne
          exact wf_spineConcat hm1_wf (.leaf hr1_nnil hr1_le)
      dsimp only
      split
      · refine ⟨hf1_le, hf2_le, hm1'_wf, fun h => absurd h hf1_ne, fun _ => ⟨hf1_ne, hf2_ne⟩⟩
      · rename_i h2mr_ne
        have hr2_ne : d2.rear ≠ [] := by
          intro hr2
          have hm2_e : d2.mid = .empty := by
            by_cases hm : d2.mid = .empty
            · exact hm
            · exact absurd hr2 (hm2_ne hm).2
          simp [hm2_e, hr2, Spine.isEmpty] at h2mr_ne
        have hm2'_wf : (if d2.front.isEmpty then d2.mid else spineConcat (.leaf d2.front) d2.mid).WF := by
          split
          · exact hm2_wf
          · exact wf_spineConcat (.leaf hf2_ne hf2_le) hm2_wf
        refine ⟨hf1_le, hr2_le, wf_spineConcat hm1'_wf hm2'_wf,
          fun h => absurd h hf1_ne, fun _ => ⟨hf1_ne, hr2_ne⟩⟩

/-- **Functional Correctness 3 (`dropFront`):** exact match with `(toBits d).drop k`! -/
theorem toBits_dropFront (k : Nat) {d : BufDeque} (hwf : d.WellFormed) :
    (BufDeque.dropFront k d).toBits = d.toBits.drop k := by
  rcases hwf with ⟨_, _, hmid_wf, _, _⟩
  unfold BufDeque.dropFront
  split
  · rename_i hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  · split
    · rename_i hlt
      simp only [BufDeque.toBits, List.append_assoc, List.drop_append]
      have hsub : k - d.front.length = 0 := by omega
      rw [hsub, Nat.zero_sub, List.drop_zero, List.drop_zero]
    · rename_i hge
      dsimp only
      split
      · rename_i hlt_mid
        have hm'_wf : (spineDrop (k - d.front.length) d.mid).WF :=
          wf_spineDrop (k - d.front.length) hmid_wf
        have hm'_ne : spineDrop (k - d.front.length) d.mid ≠ .empty :=
          spineDrop_ne_empty_of_lt hmid_wf hlt_mid
        rcases spinePopFront_spec hm'_wf hm'_ne with ⟨hd, m'', hpop, _, _, _, hbits⟩
        rw [hpop]
        simp only [BufDeque.toBits]
        rw [← hbits, toBits_spineDrop (k - d.front.length) hmid_wf]
        simp only [List.append_assoc, List.drop_append]
        have hf_nil : d.front.drop k = [] := List.drop_eq_nil_of_le (by omega)
        have hbl : d.mid.bitLen = d.mid.toBits.length := Spine.bitLen_eq_toBits_length hmid_wf
        have hsub : k - d.front.length - d.mid.toBits.length = 0 := by omega
        rw [hf_nil, List.nil_append, hsub, List.drop_zero]
      · rename_i hge_mid
        simp only [BufDeque.toBits, Spine.toBits, List.append_nil, List.append_assoc, List.drop_append]
        have hf_nil : d.front.drop k = [] := List.drop_eq_nil_of_le (by omega)
        have hbl : d.mid.bitLen = d.mid.toBits.length := Spine.bitLen_eq_toBits_length hmid_wf
        have hm_nil : d.mid.toBits.drop (k - d.front.length) = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hf_nil, hm_nil, List.nil_append, List.nil_append, hbl]

/-- **Invariant Preservation 3 (`dropFront`):** -/
theorem wf_dropFront (k : Nat) {d : BufDeque} (hwf : d.WellFormed) :
    (BufDeque.dropFront k d).WellFormed := by
  rcases hwf with ⟨hflen, hrlen, hmid_wf, hfront_empty, hmid_ne⟩
  unfold BufDeque.dropFront
  split
  · exact ⟨hflen, hrlen, hmid_wf, hfront_empty, hmid_ne⟩
  · split
    · rename_i hlt
      have hne : d.front.drop k ≠ [] := by
        intro hc
        have hlen := congrArg List.length hc
        simp only [List.length_drop, List.length_nil] at hlen
        omega
      refine ⟨by simp; omega, hrlen, hmid_wf, fun h => absurd h hne, ?_⟩
      intro hm
      exact ⟨hne, (hmid_ne hm).2⟩
    · dsimp only
      split
      · rename_i hlt_mid
        have hm'_wf : (spineDrop (k - d.front.length) d.mid).WF :=
          wf_spineDrop (k - d.front.length) hmid_wf
        have hm'_ne : spineDrop (k - d.front.length) d.mid ≠ .empty :=
          spineDrop_ne_empty_of_lt hmid_wf hlt_mid
        rcases spinePopFront_spec hm'_wf hm'_ne with ⟨hd, m'', hpop, hhd_ne, hhd_le, hm''_wf, _⟩
        rw [hpop]
        have hd_mid_ne : d.mid ≠ .empty := by
          intro hc; rw [hc] at hlt_mid; simp [Spine.bitLen] at hlt_mid
        refine ⟨hhd_le, hrlen, hm''_wf, fun h => absurd h hhd_ne, ?_⟩
        intro _
        exact ⟨hhd_ne, (hmid_ne hd_mid_ne).2⟩
      · refine ⟨by simp; omega, by simp [BUF_CAP], .empty, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩

/-! ### 2.4 Exact $O(1)$ Fast-Head Cost Theorems (Zero Spine Descent!) -/

/-- **Theorem (`dropFront_fast_head_cost`):**
    Whenever the front buffer strictly holds `k` bits (`k < d.front.length`), `dropFront k d`
    executes in $O(1)$ (cost = `1`) with **ZERO spine descent** (`dropFrontSpineSteps = 0`)
    and directly slices `d.front.drop k` without touching `d.mid`! -/
theorem dropFront_fast_head_cost {k : Nat} {d : BufDeque} (h : k < d.front.length) :
    BufDeque.dropFrontSpineSteps k d = 0 ∧
    BufDeque.dropFrontCost k d = 1 ∧
    BufDeque.dropFront k d = ⟨d.front.drop k, d.mid, d.rear⟩ := by
  by_cases hk : k = 0
  · subst hk
    simp [BufDeque.dropFrontSpineSteps, BufDeque.dropFrontCost, BufDeque.dropFront]
  · have hne : (k == 0) = false := beq_false_of_ne hk
    simp [BufDeque.dropFrontSpineSteps, BufDeque.dropFrontCost, BufDeque.dropFront, hne, h]

/-- **Theorem (`dropFront_head_ge_k_empty_mid`):**
    When `k ≤ d.front.length` and `d.mid = .empty`, `dropFront k d` ALSO executes in $O(1)$
    (cost = `1`, **ZERO spine descent**), even at the exact boundary `k = d.front.length`! -/
theorem dropFront_head_ge_k_empty_mid {k : Nat} {d : BufDeque}
    (_hle : k ≤ d.front.length) (hmid : d.mid = .empty) :
    BufDeque.dropFrontSpineSteps k d = 0 ∧
    BufDeque.dropFrontCost k d = 1 := by
  unfold BufDeque.dropFrontCost BufDeque.dropFrontSpineSteps
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · simp [hmid, Spine.bitLen]

/-- **Theorem (`dropFront_full_head64_k_le_20`):**
    For every Track 20B hot-path drop `k ≤ 20` on a full 64-bit `head64` front buffer
    (`d.front.length = BUF_CAP`), `dropFront k` executes in **strictly $O(1)$ (cost = 1, 0 spine
    steps)** AND leaves at least `44` bits in `front`! -/
theorem dropFront_full_head64_k_le_20 {k : Nat} {d : BufDeque}
    (hfull : d.front.length = BUF_CAP) (hk : k ≤ 20) :
    BufDeque.dropFrontSpineSteps k d = 0 ∧
    BufDeque.dropFrontCost k d = 1 ∧
    44 ≤ (BufDeque.dropFront k d).front.length := by
  have hlt : k < d.front.length := by simp [BUF_CAP] at hfull; omega
  rcases dropFront_fast_head_cost hlt with ⟨hs, hc, hval⟩
  refine ⟨hs, hc, ?_⟩
  rw [hval]
  simp only [List.length_drop, hfull, BUF_CAP]
  omega

/-- **Theorem (`dropFront_three_consecutive_le_20`):**
    On a full 64-bit `head64` buffer, THREE consecutive `k ≤ 20` drops ALL execute with
    **ZERO spine descent** (cost = 1 each)! -/
theorem dropFront_three_consecutive_le_20 {k1 k2 k3 : Nat} {d : BufDeque}
    (hfull : d.front.length = BUF_CAP) (h1 : k1 ≤ 20) (h2 : k2 ≤ 20) (h3 : k3 ≤ 20) :
    let d1 := BufDeque.dropFront k1 d
    let d2 := BufDeque.dropFront k2 d1
    BufDeque.dropFrontSpineSteps k1 d = 0 ∧
    BufDeque.dropFrontSpineSteps k2 d1 = 0 ∧
    BufDeque.dropFrontSpineSteps k3 d2 = 0 := by
  have hlt1 : k1 < d.front.length := by simp [BUF_CAP] at hfull; omega
  rcases dropFront_fast_head_cost hlt1 with ⟨hs1, _, hd1⟩
  have hlen1 : (BufDeque.dropFront k1 d).front.length = 64 - k1 := by
    rw [hd1]; simp [hfull, BUF_CAP]
  have hlt2 : k2 < (BufDeque.dropFront k1 d).front.length := by omega
  rcases dropFront_fast_head_cost hlt2 with ⟨hs2, _, hd2⟩
  have hlen2 : (BufDeque.dropFront k2 (BufDeque.dropFront k1 d)).front.length = 64 - k1 - k2 := by
    rw [hd2]; simp [hlen1]
  have hlt3 : k3 < (BufDeque.dropFront k2 (BufDeque.dropFront k1 d)).front.length := by omega
  rcases dropFront_fast_head_cost hlt3 with ⟨hs3, _, _⟩
  exact ⟨hs1, hs2, hs3⟩

/-- **General Slow-Path Spine Bound (`dropFront_spineSteps_le`):**
    Even on a slow-path miss (dropping across the middle spine), total spine descent is bounded
    by `d.mid.height + (spineDrop (k - d.front.length) d.mid).height`. -/
theorem dropFront_spineSteps_le (k : Nat) {d : BufDeque} (hwf : d.WellFormed) :
    BufDeque.dropFrontSpineSteps k d ≤
      d.mid.height + (spineDrop (k - d.front.length) d.mid).height := by
  rcases hwf with ⟨_, _, hmid_wf, _, _⟩
  unfold BufDeque.dropFrontSpineSteps
  split
  · omega
  · split
    · omega
    · dsimp only
      split
      · have h1 := spineDropSteps_le_height (k - d.front.length) hmid_wf
        have h2 := spinePopFrontSteps_le_height (wf_spineDrop (k - d.front.length) hmid_wf)
        omega
      · omega

/-! ### 2.5 `BitSlp` Conversion & Exact `Transport(L, X, Y, R)` Compatibility -/

/-- General balanced or unbalanced `BitSlp` AST. -/
inductive BitSlp where
  | empty
  | leaf (bits : List Bool)
  | cat (l r : BitSlp)
  | repeatBit (b : Bool) (n : Nat)
  deriving Repr, DecidableEq

/-- Exact bitstring semantics of `BitSlp`. -/
def BitSlp.toBits : BitSlp → List Bool
  | .empty => []
  | .leaf bs => bs
  | .cat l r => l.toBits ++ r.toBits
  | .repeatBit b n => List.replicate n b

/-- Construct a `WellFormed` `BufDeque` from any bit list. -/
def BufDeque.ofList : List Bool → BufDeque
  | [] => BufDeque.empty
  | b :: bs => BufDeque.pushFront b (BufDeque.ofList bs)

theorem toBits_ofList (bs : List Bool) : (BufDeque.ofList bs).toBits = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih => rw [BufDeque.ofList, toBits_pushFront, ih]

theorem wf_ofList (bs : List Bool) : (BufDeque.ofList bs).WellFormed := by
  induction bs with
  | nil => exact wf_empty
  | cons b rest ih => exact wf_pushFront b ih

/-- Convert any balanced or unbalanced `BitSlp` into a `WellFormed` `BufDeque`. -/
def BitSlp.toBufDeque : BitSlp → BufDeque
  | .empty => BufDeque.empty
  | .leaf bs => BufDeque.ofList bs
  | .cat l r => BufDeque.concat l.toBufDeque r.toBufDeque
  | .repeatBit b n => BufDeque.ofList (List.replicate n b)

theorem toBits_ofBitSlp (s : BitSlp) : s.toBufDeque.toBits = s.toBits := by
  induction s with
  | empty => rfl
  | leaf bs => exact toBits_ofList bs
  | cat l r ihl ihr => rw [BitSlp.toBufDeque, toBits_concat, ihl, ihr]; rfl
  | repeatBit b n => exact toBits_ofList (List.replicate n b)

theorem wf_ofBitSlp (s : BitSlp) : s.toBufDeque.WellFormed := by
  induction s with
  | empty => exact wf_empty
  | leaf bs => exact wf_ofList bs
  | cat l r ihl ihr => exact wf_concat ihl ihr
  | repeatBit b n => exact wf_ofList (List.replicate n b)

/-- 4-sided algebraic `Transport` relation on bitstrings: `L ++ X = Y ++ R`. -/
def TransportBits (L X Y R : List Bool) : Prop :=
  L ++ X = Y ++ R

/-- `Transport` lifted to `BitSlp`. -/
def TransportSlp (L X Y R : BitSlp) : Prop :=
  TransportBits L.toBits X.toBits Y.toBits R.toBits

/-- `Transport` lifted to `BufDeque`. -/
def TransportDeque (L X Y R : BufDeque) : Prop :=
  TransportBits L.toBits X.toBits Y.toBits R.toBits

/-- **Exact `Transport` Compatibility (`transport_slp_iff_deque`):**
    Replacing any balanced or unbalanced `BitSlp`s `(sL, sX, sY, sR)` by `BufDeque`s
    `(dL, dX, dY, dR)` with identical `toBits` preserves `Transport(L, X, Y, R)` identically! -/
theorem transport_slp_iff_deque {sL sX sY sR : BitSlp} {dL dX dY dR : BufDeque}
    (hL : dL.toBits = sL.toBits) (hX : dX.toBits = sX.toBits)
    (hY : dY.toBits = sY.toBits) (hR : dR.toBits = sR.toBits) :
    TransportDeque dL dX dY dR ↔ TransportSlp sL sX sY sR := by
  simp only [TransportDeque, TransportSlp, TransportBits, hL, hX, hY, hR]

/-- Direct corollary for `BitSlp.toBufDeque`. -/
theorem transport_ofBitSlp_iff (sL sX sY sR : BitSlp) :
    TransportDeque sL.toBufDeque sX.toBufDeque sY.toBufDeque sR.toBufDeque ↔
    TransportSlp sL sX sY sR :=
  transport_slp_iff_deque
    (toBits_ofBitSlp sL) (toBits_ofBitSlp sX) (toBits_ofBitSlp sY) (toBits_ofBitSlp sR)

/-- `TransportDeque` is preserved by prepending a shared bit via `pushFront`. -/
theorem transportDeque_pushFront (b : Bool) {L X Y R : BufDeque}
    (h : TransportDeque L X Y R) :
    TransportDeque (BufDeque.pushFront b L) X (BufDeque.pushFront b Y) R := by
  simp only [TransportDeque, TransportBits, toBits_pushFront, List.cons_append] at h ⊢
  exact congrArg (List.cons b) h

/-- `TransportDeque` is preserved by right-concatenation of any suffix `Z`. -/
theorem transportDeque_concat_right {L X Y R : BufDeque} (Z : BufDeque)
    (h : TransportDeque L X Y R) :
    TransportDeque L (BufDeque.concat X Z) Y (BufDeque.concat R Z) := by
  simp only [TransportDeque, TransportBits, toBits_concat, ← List.append_assoc] at h ⊢
  exact congrArg (· ++ Z.toBits) h

/-- `TransportDeque` is preserved by left-concatenation of any prefix `W`. -/
theorem transportDeque_concat_left (W : BufDeque) {L X Y R : BufDeque}
    (h : TransportDeque L X Y R) :
    TransportDeque (BufDeque.concat W L) X (BufDeque.concat W Y) R := by
  simp only [TransportDeque, TransportBits, toBits_concat, List.append_assoc] at h ⊢
  exact congrArg (W.toBits ++ ·) h

/-- `TransportDeque` is preserved by dropping `k` bits from both sides (`dropFront k`)
    whenever `k ≤ L.toBits.length` and `k ≤ Y.toBits.length`! -/
theorem transportDeque_dropFront (k : Nat) {L X Y R : BufDeque}
    (hL : L.WellFormed) (hY : Y.WellFormed)
    (hkL : k ≤ L.toBits.length) (hkY : k ≤ Y.toBits.length)
    (h : TransportDeque L X Y R) :
    TransportDeque (BufDeque.dropFront k L) X (BufDeque.dropFront k Y) R := by
  simp only [TransportDeque, TransportBits] at h ⊢
  rw [toBits_dropFront k hL, toBits_dropFront k hY]
  have hdrop := congrArg (List.drop k) h
  simp only [List.drop_append] at hdrop
  have hsubL : k - L.toBits.length = 0 := by omega
  have hsubY : k - Y.toBits.length = 0 := by omega
  rw [hsubL, hsubY, List.drop_zero, List.drop_zero] at hdrop
  exact hdrop

/-- Iterate `BufDeque.concat` `m` times (`d^m`). -/
def BufDeque.pow (d : BufDeque) : Nat → BufDeque
  | 0 => BufDeque.empty
  | m + 1 => BufDeque.concat d (BufDeque.pow d m)

theorem toBits_pow_succ_right (d : BufDeque) (m : Nat) :
    (BufDeque.pow d (m + 1)).toBits = (BufDeque.pow d m).toBits ++ d.toBits := by
  induction m with
  | zero => simp [BufDeque.pow, toBits_concat]
  | succ m ih =>
    simp only [BufDeque.pow, toBits_concat] at ih ⊢
    rw [ih, ← List.append_assoc, ih]

theorem wf_pow {d : BufDeque} (hwf : d.WellFormed) (m : Nat) :
    (BufDeque.pow d m).WellFormed := by
  induction m with
  | zero => exact wf_empty
  | succ m ih => exact wf_concat hwf ih

/-- **Conjugate-Power `Transport` Rule on `BufDeque`:**
    `(U · V)^m · U = U · (V · U)^m` for ALL `m : Nat` and ALL `U, V : BufDeque`! -/
theorem transportDeque_conjugate_pow (U V : BufDeque) (m : Nat) :
    TransportDeque (BufDeque.pow (BufDeque.concat U V) m) U
                   U (BufDeque.pow (BufDeque.concat V U) m) := by
  induction m with
  | zero =>
    simp [TransportDeque, TransportBits, BufDeque.pow]
  | succ m ih =>
    simp only [TransportDeque, TransportBits, BufDeque.pow, toBits_concat] at ih ⊢
    calc U.toBits ++ V.toBits ++ (BufDeque.pow (BufDeque.concat U V) m).toBits ++ U.toBits
        = U.toBits ++ V.toBits ++ ((BufDeque.pow (BufDeque.concat U V) m).toBits ++ U.toBits) := by
            simp [List.append_assoc]
      _ = U.toBits ++ V.toBits ++ (U.toBits ++ (BufDeque.pow (BufDeque.concat V U) m).toBits) := by
            rw [ih]
      _ = U.toBits ++ (V.toBits ++ U.toBits ++ (BufDeque.pow (BufDeque.concat V U) m).toBits) := by
            simp [List.append_assoc]

end S8S10.BidirectionalApartAndDeque
