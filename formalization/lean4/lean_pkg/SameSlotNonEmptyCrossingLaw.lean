/-!
# Sprint 30 Track 30B (`s8s10-cdd101`): Keystone G2 — Same-Slot Non-Empty-Push Fan-Crossing
  Conservation Law & Prefix-Cone Disjointness Width Bound (`SameSlotNonEmptyCrossingLaw.lean`)

Standalone Lean 4.24.0 formalization (`Init`-only, zero Mathlib, zero `sorry`,
zero custom axioms, zero `native_decide`, zero warnings, zero stdout, standard Lean 4 axioms only).

## Machine-Checked Theorem Architecture (`[机证]`)
1. **Part 1 — Prefix-Cone Partitioning at Target Slot `s1` & Pure-$F^+$ Bijective Cone-Disjointness**:
   - Exact per-slot decomposition `xfAtSlot_eq_empty_add_nonEmpty`:
     `xfAtSlot bs s = xfEmptyAtSlot bs s + xfNonEmptyAtSlot bs s`.
   - Exact window summation `xfDeg_eq_sum_slots_in_window`:
     `xfDeg bs = listSum ((slotRange lo span).map (xfAtSlot bs))`.
   - **Pure-$F^+$ Bijective Cone-Disjointness Law (`bijective_same_slot_cones_disjoint`)**:
     For ANY injective Pure-$F^+$ rope `u1 : CanonCtxStack → CanonCtxStack`, two branches on
     disjoint input cones landing on the SAME intermediate slot `s1` MUST have pairwise disjoint
     dyadic output cones (`ConesDisjoint pA pB`)!
   - **Empty-Excludes-All Corollary (`bijective_empty_excludes_other_at_slot`)**:
     Strictly generalizes Track 29D's `bijective_empty_push_unique_slot`: if an empty-push branch
     lands on `s1`, NO other disjoint input cone (empty OR non-empty!) can land on `s1`!
   - Formalizes `PrefixDisjointCones` vs `OverlappingCones`, `coneCoverCount`, `BoundedConeOverlap`,
     and proves `prefixDisjoint_implies_overlap_le_one`.
2. **Part 2 — Prefix-Disjointness & Bounded-Overlap Additive Width Bounds**:
   - Exact constructive double-counting identity `sum_leavesInCone_eq_sum_coneCoverCount`:
     `listSum (ps.map (leavesInCone L2)) = listSum (L2.map (coneCoverCount ps))`.
   - `bounded_overlap_same_slot_leaves`: Under `BoundedConeOverlap ps kOv`,
     `listSum (ps.map (leavesInCone L2)) ≤ kOv * L2.length`.
   - **`disjoint_cone_same_slot_additive_leaves`**: Whenever non-empty splitting pushes landing on
     the same slot `s1` occupy pairwise disjoint dyadic cones (`PrefixDisjointCones bs s1`), their
     semantic leaf contribution is strictly **ADDITIVE** (`≤ u2Leaves.length`, NOT multiplicative!),
     eliminating exponential `2^d` blowup across `d`-step serial composition even when
     `xfNonEmptyAtSlot bs s1 > 1`!
   - `disjoint_cone_serial_composition_linear_width`: `W d ≤ W 0 + d * C` for `d`-step serial
     disjoint-cone composition (and `W d ≤ W 0 + d * kOv * C` for `kOv`-bounded overlap).
3. **Part 3 — Upgraded Same-Slot Crossing → `PolyRAM(n + u)` Master Theorems (No `cPf`!)**:
   - Removes Track 29D's abstract global `cPf` assumption completely, replacing it with concrete
     geometric same-slot bounds (`span`, `maxNonEmptySameSlot`, `maxSameSlotOverlap`).
   - `slot_window_xfDeg_bound_from_same_slot`: `xfDeg bs ≤ span * (1 + maxNE)`.
   - **`same_slot_crossing_implies_poly_width`**:
     In ANY `d`-step GoI `Cat`-DAG obeying `SameSlotBoundedDag W span maxNE kOv S d`,
     `W d ≤ W 0 + d * span * (1 + maxNE) * (S - 1)`!
   - **`same_slot_crossing_implies_det_polyram`**:
     End-to-end deterministic `PolyRAM(n + u)` bound — BOTH for constant `maxNE` (matching
     closed UTLC's empirical `maxNE ≤ 2`: degree `3 + slpExp`) AND even for linearly growing
     `maxNE ≤ mRate * (n + u) + mConst` (degree `4 + slpExp`)!
4. **Part 4 — Sharp Separation Witnesses (`WIT_Conj_d1m3_dup_first` vs `BFLW_QBF` Slot-0 Barrier)**:
   - `utlc_slc2_witness_breaks_slc1_yet_disjoint_additive`: Exact Lean encoding of Task 1's minimal
     halted `slC = 2` closed-UTLC witness `WIT_Conj_d1m3_dup_first` (`u = 329`, halted, cold pushes
     `['01', '0000']` on `s1 = 0`), proving `slC = 2 > 1` (refuting naive `slC ≤ 1`!),
     `PrefixDisjointCones`, and exact additive leaf bound `4 ≤ 6 = |L_2|`.
   - **`bflw_overlapping_slot0_exp_lower_bound`**: Proves `BFLW_QBF(d)`'s exponential slot-0 barrier:
     `2 ^ d` non-empty splitting branches inside single slot `s1 = 0`, exact `2 ^ d` width under
     overlapping self-conjugation, unbounded overlap depth `d` on nested slot-0 cones, strictly
     defeating every constant cap `M`, every linear same-slot cap `a + b * d`, and every constant
     cone-overlap cap `kOv`!
-/

namespace S8S10.SameSlotNonEmptyCrossingLaw

/-! ============================================================================
    PART 0 — Constructive Primitives & Dyadic Prefix-Cone Geometry
    ============================================================================ -/

/-- Lamping fan-branch bit (`b0` = left fan `p`, `b1` = right fan `q`). -/
inductive Bit : Type where
  | b0 : Bit
  | b1 : Bit
  deriving DecidableEq, Repr

/-- Canonical predicate for complemented dyadic streams `fan · 1^∞` (no trailing `b1`). -/
def NoTrailOne : List Bit → Prop
  | [] => True
  | [Bit.b1] => False
  | [Bit.b0] => True
  | _ :: y :: rest => NoTrailOne (y :: rest)

theorem noTrailOne_append_b0 (xs : List Bit) : NoTrailOne (xs ++ [Bit.b0]) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => simp [NoTrailOne]
    | cons b bs =>
      simpa [List.cons_append, NoTrailOne] using ih

/-- Canonical GoI Context Stack (`slot` = box-nesting depth, `fan` = canonical bit prefix). -/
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

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_append (xs ys : List Nat) : listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih => simp [listSum, ih, Nat.add_assoc]

theorem listSum_le_len_mul : ∀ (xs : List Nat) (B : Nat),
    (∀ x ∈ xs, x ≤ B) → listSum xs ≤ xs.length * B
  | [], _, _ => Nat.zero_le _
  | x :: xs, B, h => by
    simp only [listSum, List.length_cons, Nat.succ_mul]
    have hx := h x (List.Mem.head _)
    have hxs := listSum_le_len_mul xs B (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem listSum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    simp only [List.map_cons, listSum]
    have hx := h x (List.Mem.head _)
    have hr := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

theorem listSum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    listSum (xs.map (fun x => f x + g x)) = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, listSum, ih]
    omega

theorem length_filter_partition {α : Type} (p q : α → Bool) :
    ∀ (xs : List α),
      (xs.filter p).length =
        (xs.filter (fun x => p x && q x)).length +
        (xs.filter (fun x => p x && !(q x))).length
  | [] => rfl
  | x :: xs => by
    have ih := length_filter_partition p q xs
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [ih] <;> omega

/-- Constructive range `[lo, lo + span)`. -/
def slotRange (lo : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => (lo + n) :: slotRange lo n

theorem slotRange_length (lo span : Nat) : (slotRange lo span).length = span := by
  induction span with
  | zero => rfl
  | succ k ih => simp [slotRange, ih]

theorem mem_slotRange_iff (lo span s : Nat) :
    s ∈ slotRange lo span ↔ lo ≤ s ∧ s < lo + span := by
  induction span with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; omega
  | succ k ih =>
    simp only [slotRange, List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | hmem
      · omega
      · have := ih.mp hmem; omega
    · intro ⟨hlo, hhi⟩
      by_cases heq : s = lo + k
      · exact Or.inl heq
      · exact Or.inr (ih.mpr ⟨hlo, by omega⟩)

theorem slotRange_nodup (lo span : Nat) : (slotRange lo span).Nodup := by
  induction span with
  | zero => exact List.nodup_nil
  | succ k ih =>
    simp only [slotRange]
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro hmem
    have := (mem_slotRange_iff lo k (lo + k)).mp hmem
    omega

theorem two_pow_gt (d : Nat) : d < 2 ^ d := by
  induction d with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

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

/-! ### Dyadic Prefix-Cone Geometry on `List Bit` -/

/-- Decidable prefix test `p ⪯ q` (`Cone(q) ⊆ Cone(p)`). -/
def isPrefix : List Bit → List Bit → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a = b) && isPrefix as bs

/-- Propositional prefix relation `IsPrefix p q := ∃ suf, p ++ suf = q`. -/
def IsPrefix (p q : List Bit) : Prop :=
  ∃ suf : List Bit, p ++ suf = q

theorem isPrefix_iff_IsPrefix : ∀ (p q : List Bit), isPrefix p q = true ↔ IsPrefix p q
  | [], q => ⟨fun _ => ⟨q, rfl⟩, fun _ => rfl⟩
  | _ :: _, [] => by
    constructor
    · intro h; cases h
    · rintro ⟨_, hs⟩; cases hs
  | a :: as, b :: bs => by
    simp only [isPrefix, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨rfl, hp⟩
      rcases (isPrefix_iff_IsPrefix as bs).mp hp with ⟨suf, hs⟩
      exact ⟨suf, by simp [hs]⟩
    · rintro ⟨suf, hs⟩
      simp only [List.cons_append, List.cons.injEq] at hs
      rcases hs with ⟨rfl, htail⟩
      exact ⟨rfl, (isPrefix_iff_IsPrefix as bs).mpr ⟨suf, htail⟩⟩

/-- Two dyadic cones `Cone(p)` and `Cone(q)` overlap iff one prefix extends the other. -/
def conesOverlap (p q : List Bit) : Bool :=
  isPrefix p q || isPrefix q p

/-- Two dyadic cones `Cone(p)` and `Cone(q)` are pairwise disjoint iff neither is a prefix of the other. -/
def ConesDisjoint (p q : List Bit) : Prop :=
  ¬ IsPrefix p q ∧ ¬ IsPrefix q p

theorem conesDisjoint_symm {p q : List Bit} (h : ConesDisjoint p q) : ConesDisjoint q p :=
  ⟨h.2, h.1⟩

/-- **Dyadic Tree Comparability Lemma (`isPrefix_comparable_of_common_ext`)**:
    In the binary dyadic tree, any two prefixes `p, q` of a common bitstring `w` are comparable:
    `IsPrefix p q ∨ IsPrefix q p`! -/
theorem isPrefix_comparable_of_common_ext :
    ∀ {p q w : List Bit}, IsPrefix p w → IsPrefix q w → IsPrefix p q ∨ IsPrefix q p
  | [], _, _, _, _ => Or.inl ⟨_, rfl⟩
  | _, [], _, _, _ => Or.inr ⟨_, rfl⟩
  | a :: as, b :: bs, w, ⟨sa, hsa⟩, ⟨sb, hsb⟩ => by
    cases w with
    | nil => cases hsa
    | cons c cs =>
      simp only [List.cons_append, List.cons.injEq] at hsa hsb
      rcases hsa with ⟨rfl, hta⟩
      rcases hsb with ⟨rfl, htb⟩
      rcases isPrefix_comparable_of_common_ext ⟨sa, hta⟩ ⟨sb, htb⟩ with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact Or.inl ⟨s, by simp [hs]⟩
      · exact Or.inr ⟨s, by simp [hs]⟩

/-- Immediate geometric corollary: disjoint dyadic cones cannot share ANY common leaf `w`! -/
theorem disjoint_cones_no_common_leaf {p q w : List Bit}
    (hdisj : ConesDisjoint p q) (hp : IsPrefix p w) (hq : IsPrefix q w) : False := by
  rcases isPrefix_comparable_of_common_ext hp hq with h1 | h2
  · exact hdisj.1 h1
  · exact hdisj.2 h2

/-! ============================================================================
    PART 1 — Prefix-Cone Partitioning at Target Slot `s1` &
             Pure-$F^+$ Bijective Cone-Disjointness Law
    ============================================================================ -/

/-- A single `u1`-branch outcome inside a `Cat(u1, u2)` composition at fixed `(node, rev, s_in)`. -/
structure U1Branch where
  pop1  : List Bit
  s1    : Nat
  p1    : List Bit
  u2Fan : Nat
  deriving DecidableEq, Repr

/-- Total GoI crossing fan-split degree (`xfDeg`). -/
def xfDeg (bs : List U1Branch) : Nat :=
  (bs.filter (fun b => decide (b.u2Fan ≥ 2))).length

/-- Total empty-push crossing degree (`p1 = []`). -/
def xfEmpty (bs : List U1Branch) : Nat :=
  (bs.filter (fun b => decide (b.u2Fan ≥ 2) && b.p1.isEmpty)).length

/-- Total non-empty-push crossing degree (`p1 ≠ []`). -/
def xfNonEmpty (bs : List U1Branch) : Nat :=
  (bs.filter (fun b => decide (b.u2Fan ≥ 2) && !b.p1.isEmpty)).length

/-- Same-slot crossing degree at target intermediate slot `s`. -/
def xfAtSlot (bs : List U1Branch) (s : Nat) : Nat :=
  (bs.filter (fun b => decide (b.u2Fan ≥ 2) && decide (b.s1 = s))).length

/-- Same-slot empty-push crossing degree at target intermediate slot `s`. -/
def xfEmptyAtSlot (bs : List U1Branch) (s : Nat) : Nat :=
  (bs.filter (fun b => decide (b.u2Fan ≥ 2) && decide (b.s1 = s) && b.p1.isEmpty)).length

/-- Same-slot non-empty-push crossing degree at target intermediate slot `s`. -/
def xfNonEmptyAtSlot (bs : List U1Branch) (s : Nat) : Nat :=
  (bs.filter (fun b => decide (b.u2Fan ≥ 2) && decide (b.s1 = s) && !b.p1.isEmpty)).length

/-- List of non-empty splitting `u1`-branches targeting intermediate slot `s`. -/
def nonEmptyAtSlot (bs : List U1Branch) (s : Nat) : List U1Branch :=
  bs.filter (fun b => decide (b.u2Fan ≥ 2) && decide (b.s1 = s) && !b.p1.isEmpty)

theorem nonEmptyAtSlot_length (bs : List U1Branch) (s : Nat) :
    (nonEmptyAtSlot bs s).length = xfNonEmptyAtSlot bs s := rfl

/-- **Theorem 1.1 (`xfAtSlot_eq_empty_add_nonEmpty` — Exact Per-Slot Decomposition)**:
    At EVERY target intermediate slot `s`, same-slot crossing splits cleanly into
    empty-push plus non-empty-push crossing:
    `xfAtSlot bs s = xfEmptyAtSlot bs s + xfNonEmptyAtSlot bs s`. -/
theorem xfAtSlot_eq_empty_add_nonEmpty (bs : List U1Branch) (s : Nat) :
    xfAtSlot bs s = xfEmptyAtSlot bs s + xfNonEmptyAtSlot bs s := by
  unfold xfAtSlot xfEmptyAtSlot xfNonEmptyAtSlot
  exact length_filter_partition
    (fun b => decide (b.u2Fan ≥ 2) && decide (b.s1 = s))
    (fun b => b.p1.isEmpty) bs

private def natMem (a : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (a = y) || natMem a ys

private def boolNat : Bool → Nat
  | false => 0
  | true  => 1

private theorem natMem_eq_true_iff (a : Nat) : ∀ (xs : List Nat), natMem a xs = true ↔ a ∈ xs
  | [] => by
    constructor
    · intro h; cases h
    · intro h; cases h
  | y :: ys => by
    simp only [natMem, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, natMem_eq_true_iff]

/-- Exact per-slot summation identity over any duplicate-free slot list covering all splitting branches. -/
private theorem sum_filter_eq_slot_of_nodup (slots : List Nat) (hnd : slots.Nodup) :
    ∀ (bs : List U1Branch),
      (∀ b ∈ bs, b.u2Fan ≥ 2 → b.s1 ∈ slots) →
      listSum (slots.map (fun s => xfAtSlot bs s)) = xfDeg bs := by
  intro bs hcov
  induction bs with
  | nil =>
    have hzero : ∀ xs : List Nat, listSum (xs.map (fun _ => 0)) = 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ rest ih => simp [listSum, ih]
    simpa [xfAtSlot, xfDeg] using hzero slots
  | cons b rest ih =>
    have hcov_rest : ∀ x ∈ rest, x.u2Fan ≥ 2 → x.s1 ∈ slots :=
      fun x hx hf => hcov x (List.Mem.tail _ hx) hf
    have ihr := ih hcov_rest
    by_cases h2 : b.u2Fan ≥ 2
    · have hbs : natMem b.s1 slots = true :=
        (natMem_eq_true_iff b.s1 slots).mpr (hcov b (List.Mem.head _) h2)
      have hstep : ∀ (xs : List Nat), xs.Nodup →
          listSum (xs.map (fun s => xfAtSlot (b :: rest) s)) =
          boolNat (natMem b.s1 xs) + listSum (xs.map (fun s => xfAtSlot rest s)) := by
        intro xs hxs
        induction xs with
        | nil => simp [natMem, boolNat, listSum]
        | cons y ys ihy =>
          have hcons := List.nodup_cons.mp hxs
          have ihys := ihy hcons.2
          simp only [List.map_cons, listSum, natMem]
          have hfx : xfAtSlot (b :: rest) y =
              boolNat (decide (b.s1 = y)) + xfAtSlot rest y := by
            unfold xfAtSlot
            simp only [List.filter_cons, decide_eq_true h2, Bool.true_and]
            by_cases heq : b.s1 = y
            · simp [heq, boolNat]; omega
            · simp [heq, boolNat]
          rw [hfx, ihys]
          by_cases heq : b.s1 = y
          · have hnotmem : natMem b.s1 ys = false := by
              cases hm : natMem b.s1 ys with
              | false => rfl
              | true =>
                have := (natMem_eq_true_iff b.s1 ys).mp hm
                exact absurd (heq ▸ this) hcons.1
            rw [decide_eq_true heq, hnotmem]
            simp only [Bool.true_or, boolNat]
            omega
          · rw [decide_eq_false heq]
            simp only [Bool.false_or, boolNat]
            omega
      rw [hstep slots hnd, hbs, ihr]
      unfold xfDeg boolNat
      simp only [List.filter_cons, decide_eq_true h2, ↓reduceIte, List.length_cons]
      omega
    · have hsame : ∀ s, xfAtSlot (b :: rest) s = xfAtSlot rest s := by
        intro s
        unfold xfAtSlot
        simp [h2]
      have hmap : slots.map (fun s => xfAtSlot (b :: rest) s) = slots.map (fun s => xfAtSlot rest s) := by
        congr 1; funext s; exact hsame s
      rw [hmap, ihr]
      unfold xfDeg
      simp [h2]

/-- Predicate asserting that every splitting branch in `bs` lands inside `[lo, lo + span)`. -/
def SplittingInSlotWindow (bs : List U1Branch) (lo span : Nat) : Prop :=
  ∀ b ∈ bs, b.u2Fan ≥ 2 → lo ≤ b.s1 ∧ b.s1 < lo + span

/-- **Theorem 1.2 (`xfDeg_eq_sum_slots_in_window` — Exact Window Summation Law)**:
    When all splitting `u1`-branches land in active slot window `[lo, lo + span)`,
    total crossing equals the exact sum of per-slot crossings:
    `xfDeg bs = listSum ((slotRange lo span).map (xfAtSlot bs))`. -/
theorem xfDeg_eq_sum_slots_in_window (bs : List U1Branch) (lo span : Nat)
    (hwin : SplittingInSlotWindow bs lo span) :
    xfDeg bs = listSum ((slotRange lo span).map (fun s => xfAtSlot bs s)) := by
  symm
  apply sum_filter_eq_slot_of_nodup (slotRange lo span) (slotRange_nodup lo span) bs
  intro b hb h2
  exact (mem_slotRange_iff lo span b.s1).mpr (hwin b hb h2)

/-- **Theorem 1.3 (`bijective_same_slot_cones_disjoint` — Pure-$F^+$ Bijective Cone-Disjointness Law)**:
    Let `u1 : CanonCtxStack → CanonCtxStack` be ANY injective Pure-$F^+$ rope action.
    Suppose two branches at input slot `sIn` act on disjoint input cones `Cone(popA)` and `Cone(popB)`
    (`ConesDisjoint popA popB`) by mapping `popA ++ w ↦ (s1, pA ++ w)` and `popB ++ w ↦ (s1, pB ++ w)`
    onto the **SAME** intermediate slot `s1`.
    Then their output cones at `s1` **MUST BE PAIRWISE DISJOINT** (`ConesDisjoint pA pB`)!
    *(Explains why `ovNE_C = 1, ovPairsNE_C = 0` held across 100% of all 81 empirical runs!)* -/
theorem bijective_same_slot_cones_disjoint
    (u1 : CanonCtxStack → CanonCtxStack)
    (hinj : ∀ x y, u1 x = u1 y → x = y)
    (sIn s1 : Nat)
    (popA pA popB pB : List Bit)
    (hdisjIn : ConesDisjoint popA popB)
    (hActA : ∀ (w : List Bit) (hcIn : NoTrailOne (popA ++ w)) (hcOut : NoTrailOne (pA ++ w)),
      u1 ⟨sIn, popA ++ w, hcIn⟩ = ⟨s1, pA ++ w, hcOut⟩)
    (hActB : ∀ (w : List Bit) (hcIn : NoTrailOne (popB ++ w)) (hcOut : NoTrailOne (pB ++ w)),
      u1 ⟨sIn, popB ++ w, hcIn⟩ = ⟨s1, pB ++ w, hcOut⟩) :
    ConesDisjoint pA pB := by
  constructor
  · rintro ⟨suf, hsuf⟩
    have hcInA : NoTrailOne (popA ++ (suf ++ [Bit.b0])) := by
      rw [← List.append_assoc]; exact noTrailOne_append_b0 (popA ++ suf)
    have hcOutA : NoTrailOne (pA ++ (suf ++ [Bit.b0])) := by
      rw [← List.append_assoc]; exact noTrailOne_append_b0 (pA ++ suf)
    have hcInB : NoTrailOne (popB ++ [Bit.b0]) := noTrailOne_append_b0 popB
    have hcOutB : NoTrailOne (pB ++ [Bit.b0]) := noTrailOne_append_b0 pB
    have hEqOut : (⟨s1, pA ++ (suf ++ [Bit.b0]), hcOutA⟩ : CanonCtxStack) =
        ⟨s1, pB ++ [Bit.b0], hcOutB⟩ :=
      CanonCtxStack.ext rfl (by dsimp only; rw [← List.append_assoc, hsuf])
    have hEqIn : (⟨sIn, popA ++ (suf ++ [Bit.b0]), hcInA⟩ : CanonCtxStack) =
        ⟨sIn, popB ++ [Bit.b0], hcInB⟩ := by
      apply hinj
      rw [hActA (suf ++ [Bit.b0]) hcInA hcOutA, hActB [Bit.b0] hcInB hcOutB]
      exact hEqOut
    have hfanIn : popA ++ (suf ++ [Bit.b0]) = popB ++ [Bit.b0] :=
      congrArg CanonCtxStack.fan hEqIn
    have hcomp := isPrefix_comparable_of_common_ext
      ⟨suf ++ [Bit.b0], hfanIn⟩ ⟨[Bit.b0], rfl⟩
    rcases hcomp with h1 | h2
    · exact hdisjIn.1 h1
    · exact hdisjIn.2 h2
  · rintro ⟨suf, hsuf⟩
    have hcInB : NoTrailOne (popB ++ (suf ++ [Bit.b0])) := by
      rw [← List.append_assoc]; exact noTrailOne_append_b0 (popB ++ suf)
    have hcOutB : NoTrailOne (pB ++ (suf ++ [Bit.b0])) := by
      rw [← List.append_assoc]; exact noTrailOne_append_b0 (pB ++ suf)
    have hcInA : NoTrailOne (popA ++ [Bit.b0]) := noTrailOne_append_b0 popA
    have hcOutA : NoTrailOne (pA ++ [Bit.b0]) := noTrailOne_append_b0 pA
    have hEqOut : (⟨s1, pB ++ (suf ++ [Bit.b0]), hcOutB⟩ : CanonCtxStack) =
        ⟨s1, pA ++ [Bit.b0], hcOutA⟩ :=
      CanonCtxStack.ext rfl (by dsimp only; rw [← List.append_assoc, hsuf])
    have hEqIn : (⟨sIn, popB ++ (suf ++ [Bit.b0]), hcInB⟩ : CanonCtxStack) =
        ⟨sIn, popA ++ [Bit.b0], hcInA⟩ := by
      apply hinj
      rw [hActB (suf ++ [Bit.b0]) hcInB hcOutB, hActA [Bit.b0] hcInA hcOutA]
      exact hEqOut
    have hfanIn : popB ++ (suf ++ [Bit.b0]) = popA ++ [Bit.b0] :=
      congrArg CanonCtxStack.fan hEqIn
    have hcomp := isPrefix_comparable_of_common_ext
      ⟨[Bit.b0], rfl⟩ ⟨suf ++ [Bit.b0], hfanIn⟩
    rcases hcomp with h1 | h2
    · exact hdisjIn.1 h1
    · exact hdisjIn.2 h2

/-- **Corollary 1.4 (`bijective_empty_excludes_other_at_slot`)**:
    If an injective Pure-$F^+$ rope maps input cone `popA` onto `(s1, pA = [])` (empty push),
    then NO disjoint input cone `popB` can land on `s1` with ANY push `pB` (empty OR non-empty)! -/
theorem bijective_empty_excludes_other_at_slot
    (u1 : CanonCtxStack → CanonCtxStack)
    (hinj : ∀ x y, u1 x = u1 y → x = y)
    (sIn s1 : Nat)
    (popA popB pB : List Bit)
    (hdisjIn : ConesDisjoint popA popB)
    (hActA : ∀ (w : List Bit) (hcIn : NoTrailOne (popA ++ w)) (hcOut : NoTrailOne w),
      u1 ⟨sIn, popA ++ w, hcIn⟩ = ⟨s1, w, hcOut⟩)
    (hActB : ∀ (w : List Bit) (hcIn : NoTrailOne (popB ++ w)) (hcOut : NoTrailOne (pB ++ w)),
      u1 ⟨sIn, popB ++ w, hcIn⟩ = ⟨s1, pB ++ w, hcOut⟩) :
    False := by
  have hdisjOut := bijective_same_slot_cones_disjoint u1 hinj sIn s1 popA [] popB pB hdisjIn
    (fun w hcIn hcOut => hActA w hcIn hcOut) hActB
  exact hdisjOut.1 ⟨pB, rfl⟩

/-! ### `PrefixDisjointCones`, `OverlappingCones`, & `BoundedConeOverlap` -/

/-- Pairwise prefix-disjointness of a list of dyadic cone prefixes. -/
def PrefixDisjointList : List (List Bit) → Prop
  | [] => True
  | p :: rest => (∀ q ∈ rest, ConesDisjoint p q) ∧ PrefixDisjointList rest

/-- Non-empty splitting pushes at target slot `s` occupy pairwise disjoint dyadic cones. -/
def PrefixDisjointCones (bs : List U1Branch) (s : Nat) : Prop :=
  PrefixDisjointList ((nonEmptyAtSlot bs s).map U1Branch.p1)

/-- Non-empty splitting pushes at target slot `s` contain at least one overlapping pair of cones. -/
def OverlappingCones (bs : List U1Branch) (s : Nat) : Prop :=
  ¬ PrefixDisjointCones bs s

/-- Number of cones in `ps` that cover the dyadic leaf `w` (`p ⪯ w`). -/
def coneCoverCount (ps : List (List Bit)) (w : List Bit) : Nat :=
  (ps.filter (fun p => isPrefix p w)).length

/-- Point-overlap multiplicity bound: every leaf `w` is covered by at most `kOv` cones in `ps`. -/
def BoundedConeOverlap (ps : List (List Bit)) (kOv : Nat) : Prop :=
  ∀ w : List Bit, coneCoverCount ps w ≤ kOv

/-- **Theorem 1.5 (`prefixDisjoint_implies_overlap_le_one`)**:
    Every pairwise prefix-disjoint cone family has point-overlap multiplicity `≤ 1`! -/
theorem prefixDisjoint_implies_overlap_le_one :
    ∀ (ps : List (List Bit)), PrefixDisjointList ps → BoundedConeOverlap ps 1
  | [], _, _ => Nat.zero_le 1
  | p :: rest, ⟨hdisj, hrest⟩, w => by
    simp only [coneCoverCount, List.filter_cons]
    by_cases hp : isPrefix p w = true
    · rw [if_pos hp]
      have hpw : IsPrefix p w := (isPrefix_iff_IsPrefix p w).mp hp
      have hzero : rest.filter (fun q => isPrefix q w) = [] := by
        clear hrest
        induction rest with
        | nil => rfl
        | cons q qs ih =>
          have hqdisj : ConesDisjoint p q := hdisj q (List.Mem.head _)
          have hnot : isPrefix q w = false := by
            cases hqw : isPrefix q w with
            | false => rfl
            | true =>
              exact absurd ((isPrefix_iff_IsPrefix q w).mp hqw)
                (fun h => disjoint_cones_no_common_leaf hqdisj hpw h)
          simp only [List.filter_cons, hnot, Bool.false_eq_true, ↓reduceIte]
          exact ih (fun z hz => hdisj z (List.Mem.tail _ hz))
      rw [hzero]
      exact Nat.le_refl 1
    · rw [if_neg hp]
      exact prefixDisjoint_implies_overlap_le_one rest hrest w

/-! ============================================================================
    PART 2 — Prefix-Disjointness & Bounded-Overlap Additive Width Bounds
    ============================================================================ -/

/-- Number of `u2`-leaves in `u2Leaves` that lie inside dyadic cone `Cone(p)` (`p ⪯ w`). -/
def leavesInCone (u2Leaves : List (List Bit)) (p : List Bit) : Nat :=
  (u2Leaves.filter (fun w => isPrefix p w)).length

/-- **Theorem 2.1 (`sum_leavesInCone_eq_sum_coneCoverCount` — Exact Double-Counting Identity)**:
    Counting pairs `(p ∈ ps, w ∈ u2Leaves)` with `p ⪯ w` in both orders gives:
    `listSum (ps.map (leavesInCone u2Leaves)) = listSum (u2Leaves.map (coneCoverCount ps))`. -/
theorem sum_leavesInCone_eq_sum_coneCoverCount (ps u2Leaves : List (List Bit)) :
    listSum (ps.map (leavesInCone u2Leaves)) = listSum (u2Leaves.map (coneCoverCount ps)) := by
  induction ps with
  | nil =>
    have hzero : ∀ xs : List (List Bit), listSum (xs.map (fun _ => 0)) = 0 := by
      intro xs; induction xs with | nil => rfl | cons _ r ih => simp [listSum, ih]
    simpa [listSum, coneCoverCount] using (hzero u2Leaves).symm
  | cons p rest ih =>
    simp only [List.map_cons, listSum, ih]
    have hstep : ∀ (ls : List (List Bit)),
        listSum (ls.map (coneCoverCount (p :: rest))) =
        leavesInCone ls p + listSum (ls.map (coneCoverCount rest)) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons w ws ihw =>
        simp only [List.map_cons, listSum, coneCoverCount, leavesInCone, List.filter_cons] at ihw ⊢
        cases isPrefix p w <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    rw [hstep u2Leaves]

/-- **Theorem 2.2 (`bounded_overlap_same_slot_leaves`)**:
    When non-empty pushes `ps` targeting slot `s1` have cone overlap multiplicity `≤ kOv`,
    their total `u2`-leaf footprint is bounded by `kOv * u2Leaves.length`! -/
theorem bounded_overlap_same_slot_leaves
    (ps u2Leaves : List (List Bit)) (kOv : Nat)
    (hov : BoundedConeOverlap ps kOv) :
    listSum (ps.map (leavesInCone u2Leaves)) ≤ kOv * u2Leaves.length := by
  rw [sum_leavesInCone_eq_sum_coneCoverCount]
  have hle := listSum_le_len_mul (u2Leaves.map (coneCoverCount ps)) kOv (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨w, _, rfl⟩
    exact hov w)
  rw [List.length_map, Nat.mul_comm] at hle
  exact hle

/-- **Theorem 2.3 (`disjoint_cone_same_slot_additive_leaves` — HEADLINE!)**:
    Whenever non-empty splitting pushes landing on the SAME intermediate slot `s1` occupy
    pairwise disjoint dyadic cones (`PrefixDisjointCones bs s1`), and each branch's fanout
    is bounded by the `u2`-leaves inside its output cone (`b.u2Fan ≤ leavesInCone u2Leaves b.p1`):
    1. **Exact Additive Footprint (`≤ 1 * |L_2|`, independent of `xfNonEmptyAtSlot bs s1`!)**:
       `listSum ((nonEmptyAtSlot bs s1).map U1Branch.u2Fan) ≤ u2Leaves.length`!
    2. **Additive Single-Step Composition**:
       Combining `nonSplitCount` non-splitting branches (contributing `1` leaf each) with all
       disjoint-cone splitting branches at `s1` yields `nonSplitCount + listSum (...) ≤ nonSplitCount + u2Leaves.length`
       (strictly **ADDITIVE**, NOT multiplicative `nonSplitCount * u2Leaves.length`, even when
       `xfNonEmptyAtSlot bs s1 > 1`!) -/
theorem disjoint_cone_same_slot_additive_leaves
    (bs : List U1Branch) (s1 : Nat) (u2Leaves : List (List Bit))
    (hdisj : PrefixDisjointCones bs s1)
    (hfan : ∀ b ∈ nonEmptyAtSlot bs s1, b.u2Fan ≤ leavesInCone u2Leaves b.p1) :
    listSum ((nonEmptyAtSlot bs s1).map U1Branch.u2Fan) ≤ u2Leaves.length ∧
    ∀ nonSplitCount : Nat,
      nonSplitCount + listSum ((nonEmptyAtSlot bs s1).map U1Branch.u2Fan) ≤
        nonSplitCount + u2Leaves.length := by
  have h1 : listSum ((nonEmptyAtSlot bs s1).map U1Branch.u2Fan) ≤
      listSum (((nonEmptyAtSlot bs s1).map U1Branch.p1).map (leavesInCone u2Leaves)) := by
    rw [List.map_map]
    exact listSum_map_le (nonEmptyAtSlot bs s1) U1Branch.u2Fan
      (fun b => leavesInCone u2Leaves b.p1) hfan
  have hov : BoundedConeOverlap ((nonEmptyAtSlot bs s1).map U1Branch.p1) 1 :=
    prefixDisjoint_implies_overlap_le_one _ hdisj
  have h2 := bounded_overlap_same_slot_leaves ((nonEmptyAtSlot bs s1).map U1Branch.p1) u2Leaves 1 hov
  rw [Nat.one_mul] at h2
  have hbound : listSum ((nonEmptyAtSlot bs s1).map U1Branch.u2Fan) ≤ u2Leaves.length :=
    Nat.le_trans h1 h2
  exact ⟨hbound, fun _ => by omega⟩

/-- **Theorem 2.4 (`disjoint_cone_serial_composition_linear_width`)**:
    Across `d` serial compositions where each step `i < d` has pairwise-disjoint cones (or overlap
    `≤ kOv`) hitting a `u2`-gadget of width `≤ C` on slot `s1`:
    - Disjoint cones (`kOv = 1`): `W d ≤ W 0 + d * C` (strictly linear — ZERO `2^d` blowup even
      if `xfNonEmptyAtSlot s1` is arbitrarily large at every step!),
    - Bounded overlap (`kOv`): `W d ≤ W 0 + d * kOv * C`! -/
theorem disjoint_cone_serial_composition_linear_width
    (W : Nat → Nat) (kOv C d : Nat)
    (hstep : ∀ i, i < d → ∃ (bs : List U1Branch) (s1 : Nat) (u2Leaves : List (List Bit)),
      u2Leaves.length ≤ C ∧
      BoundedConeOverlap ((nonEmptyAtSlot bs s1).map U1Branch.p1) kOv ∧
      (∀ b ∈ nonEmptyAtSlot bs s1, b.u2Fan ≤ leavesInCone u2Leaves b.p1) ∧
      W (i + 1) ≤ W i + listSum ((nonEmptyAtSlot bs s1).map U1Branch.u2Fan)) :
    W d ≤ W 0 + d * (kOv * C) := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    rcases hstep m (Nat.lt_succ_self m) with ⟨bs, s1, u2Leaves, hC, hov, hfan, hW⟩
    have h1 : listSum ((nonEmptyAtSlot bs s1).map U1Branch.u2Fan) ≤
        listSum (((nonEmptyAtSlot bs s1).map U1Branch.p1).map (leavesInCone u2Leaves)) := by
      rw [List.map_map]
      exact listSum_map_le (nonEmptyAtSlot bs s1) U1Branch.u2Fan
        (fun b => leavesInCone u2Leaves b.p1) hfan
    have h2 := bounded_overlap_same_slot_leaves ((nonEmptyAtSlot bs s1).map U1Branch.p1) u2Leaves kOv hov
    have h3 : kOv * u2Leaves.length ≤ kOv * C := Nat.mul_le_mul_left kOv hC
    have hmul : (m + 1) * (kOv * C) = m * (kOv * C) + kOv * C := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ============================================================================
    PART 3 — Upgraded Same-Slot Crossing → `PolyRAM(n + u)` Master Theorems
             (Completely Removes Track 29D's Global `cPf` Assumption!)
    ============================================================================ -/

/-- Exact `Cat` grafting bound from `xfDeg`. -/
theorem graft_bound_from_xfDeg (bs : List U1Branch) (S : Nat)
    (hS_pos : 1 ≤ S)
    (hS : ∀ b ∈ bs, b.u2Fan ≤ S) :
    listSum (bs.map U1Branch.u2Fan) ≤ bs.length + xfDeg bs * (S - 1) := by
  induction bs with
  | nil => simp [listSum, xfDeg]
  | cons b rest ih =>
    have hbS : b.u2Fan ≤ S := hS b (List.Mem.head _)
    have ih' := ih (fun y hy => hS y (List.Mem.tail _ hy))
    simp only [List.map_cons, listSum, List.length_cons, xfDeg, List.filter_cons] at ih' ⊢
    by_cases h2 : b.u2Fan ≥ 2
    · rw [if_pos (decide_eq_true h2)]
      simp only [List.length_cons, Nat.succ_mul]
      omega
    · rw [if_neg (by simp [h2])]
      omega

/-- **Theorem 3.1 (`slot_window_xfDeg_bound_from_same_slot` — Zero-`cPf` Slot-Window Law)**:
    If every splitting branch in `bs` lands in active slot window `[lo, lo + span)`,
    empty-push same-slot crossing satisfies `∀ s, xfEmptyAtSlot bs s ≤ 1` (pure bijectivity!),
    and non-empty same-slot crossing satisfies `∀ s, xfNonEmptyAtSlot bs s ≤ maxNE`:
    1. `∀ s, xfAtSlot bs s ≤ 1 + maxNE`, AND
    2. `xfDeg bs ≤ span * (1 + maxNE)`! -/
theorem slot_window_xfDeg_bound_from_same_slot
    (bs : List U1Branch) (lo span maxNE : Nat)
    (hwin : SplittingInSlotWindow bs lo span)
    (hemp : ∀ s, xfEmptyAtSlot bs s ≤ 1)
    (hne  : ∀ s, xfNonEmptyAtSlot bs s ≤ maxNE) :
    (∀ s, xfAtSlot bs s ≤ 1 + maxNE) ∧
    xfDeg bs ≤ span * (1 + maxNE) := by
  have hslot : ∀ s, xfAtSlot bs s ≤ 1 + maxNE := by
    intro s
    rw [xfAtSlot_eq_empty_add_nonEmpty]
    have h1 := hemp s
    have h2 := hne s
    omega
  refine ⟨hslot, ?_⟩
  rw [xfDeg_eq_sum_slots_in_window bs lo span hwin]
  have hle := listSum_le_len_mul ((slotRange lo span).map (fun s => xfAtSlot bs s)) (1 + maxNE) (by
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, _, rfl⟩
    exact hslot s)
  rw [List.length_map, slotRange_length] at hle
  exact hle

/-- A `d`-step GoI `Cat`-DAG evolution parameterized purely by geometric same-slot invariants
    (NO `cPf` assumption!):
    - `span`  : active intermediate slot window width,
    - `maxNE` : maximum same-slot non-empty-push crossing (`xfNonEmptyAtSlot bs s ≤ maxNE`),
    - `kOv`   : maximum dyadic prefix-cone overlap multiplicity at any slot `s`,
    - `S`     : per-branch fanout bound inside `u2`. -/
def SameSlotBoundedDag (W : Nat → Nat) (span maxNE kOv S d : Nat) : Prop :=
  ∀ i, i < d → ∃ (bs : List U1Branch) (lo : Nat),
    bs.length ≤ W i ∧
    SplittingInSlotWindow bs lo span ∧
    (∀ s, xfEmptyAtSlot bs s ≤ 1) ∧
    (∀ s, xfNonEmptyAtSlot bs s ≤ maxNE) ∧
    (∀ s, BoundedConeOverlap ((nonEmptyAtSlot bs s).map U1Branch.p1) kOv) ∧
    (∀ b ∈ bs, b.u2Fan ≤ S) ∧
    W (i + 1) ≤ listSum (bs.map U1Branch.u2Fan)

/-- **Theorem 3.2 (`same_slot_crossing_implies_poly_width` — Upgraded Master Width Bound, No `cPf`!)**:
    In ANY `d`-step GoI `Cat`-DAG obeying `SameSlotBoundedDag W span maxNE kOv S d` (`1 ≤ S`):
    `W d ≤ W 0 + d * span * (1 + maxNE) * (S - 1)`!
    - Replaces Track 29D's abstract `cPf` completely with the concrete measurable quantities
      `span` and `maxNonEmptySameSlot = maxNE`!
    - Even on arbitrary shared DAGs (`u_{k+1} = Cat(u_k, u_k)`), bounded `maxNE` kills exponential
      `2^d` blowup completely! -/
theorem same_slot_crossing_implies_poly_width
    (W : Nat → Nat) (span maxNE kOv S d : Nat)
    (hS_pos : 1 ≤ S)
    (hdag : SameSlotBoundedDag W span maxNE kOv S d) :
    W d ≤ W 0 + d * span * (1 + maxNE) * (S - 1) := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun i hi => hdag i (Nat.lt_succ_of_lt hi))
    rcases hdag m (Nat.lt_succ_self m) with ⟨bs, lo, hlen, hwin, hemp, hne, _hov, hS, hW⟩
    have hxf := (slot_window_xfDeg_bound_from_same_slot bs lo span maxNE hwin hemp hne).2
    have hg := graft_bound_from_xfDeg bs S hS_pos hS
    have hxfm : xfDeg bs * (S - 1) ≤ span * (1 + maxNE) * (S - 1) :=
      Nat.mul_le_mul_right (S - 1) hxf
    have hmul : (m + 1) * span * (1 + maxNE) * (S - 1) =
        m * span * (1 + maxNE) * (S - 1) + span * (1 + maxNE) * (S - 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul]
    omega

/-- End-to-end S8S10 Same-Slot-Bounded Execution Trace (NO `cPf` assumption!):
    - Allows active slot window `maxSpan ≤ spanRate * (n + u) + spanConst` to grow linearly with `(n + u)`,
    - Allows same-slot non-empty crossing `maxNE ≤ neRate * (n + u) + neConst` (covering BOTH
      closed UTLC's empirical `O(1)` saturation `neRate = 0, neConst = 2` AND hypothetical `O(n + u)`
      linear growth!),
    - Tracks `kOv` dyadic cone overlap multiplicity across all steps. -/
structure SameSlotBoundedTrace where
  n            : Nat
  u            : Nat
  maxSpan      : Nat
  spanRate     : Nat
  spanConst    : Nat
  hspan_le     : maxSpan ≤ spanRate * (n + u) + spanConst
  maxNE        : Nat
  neRate       : Nat
  neConst      : Nat
  hne_le       : maxNE ≤ neRate * (n + u) + neConst
  kOv          : Nat
  kRate        : Nat
  w0           : Nat
  S            : Nat
  hS_pos       : 1 ≤ S
  stepOverhead : Nat
  qConst       : Nat
  sRate        : Nat
  slpExp       : Nat
  keyWidths    : List Nat
  keys_bounded : keyWidths.length ≤ kRate * (n + u)
  dag_bounded  : ∀ w ∈ keyWidths, ∃ (W : Nat → Nat) (d : Nat),
    d ≤ n + u ∧ W 0 ≤ w0 ∧ SameSlotBoundedDag W maxSpan maxNE kOv S d ∧ w ≤ W d

/-- Deterministic Word-RAM cost of executing a `SameSlotBoundedTrace`. -/
def sameSlotTraceRamOps (tr : SameSlotBoundedTrace) : Nat :=
  (tr.n + tr.u) * tr.stepOverhead +
    listSum tr.keyWidths * (tr.qConst * (tr.sRate * (tr.n + tr.u) + 1) ^ tr.slpExp)

/-- **Theorem 3.3 (`same_slot_crossing_implies_det_polyram` — Upgraded Master `PolyRAM(n + u)` Theorem)**:
    Completely eliminates Track 29D's `cPf` assumption!
    Even if BOTH active slot window `maxSpan` AND same-slot non-empty crossing `maxNE` grow up to
    linearly in `(n + u)` (`maxSpan ≤ spanRate*(n+u) + spanConst`, `maxNE ≤ neRate*(n+u) + neConst`):
    1. Every key obeys quartic-free cubic width `w ≤ Cw * (N + 1) ^ 3`,
    2. Total cold-trie leaves obey `B_total ≤ kRate * Cw * (N + 1) ^ 4`, AND
    3. Total deterministic Word-RAM cost obeys explicit **`PolyRAM(n + u)`** of degree `4 + slpExp`:
       `sameSlotTraceRamOps tr ≤ C_poly * (N + 1) ^ (4 + tr.slpExp)`! -/
theorem same_slot_crossing_implies_det_polyram (tr : SameSlotBoundedTrace) :
    let N := tr.n + tr.u
    let Csp := tr.spanRate + tr.spanConst
    let Cne := 1 + tr.neRate + tr.neConst
    let Cw  := tr.w0 + Csp * Cne * (tr.S - 1)
    (∀ w ∈ tr.keyWidths, w ≤ Cw * (N + 1) ^ 3) ∧
    listSum tr.keyWidths ≤ tr.kRate * Cw * (N + 1) ^ 4 ∧
    sameSlotTraceRamOps tr ≤
      (tr.stepOverhead + tr.kRate * Cw * tr.qConst * (tr.sRate + 1) ^ tr.slpExp) *
        (N + 1) ^ (4 + tr.slpExp) := by
  dsimp only
  let N := tr.n + tr.u
  let Csp := tr.spanRate + tr.spanConst
  let Cne := 1 + tr.neRate + tr.neConst
  let Cw  := tr.w0 + Csp * Cne * (tr.S - 1)
  have hN1 : N ≤ N + 1 := Nat.le_succ N
  have hsp_le : tr.maxSpan ≤ Csp * (N + 1) := by
    have h1 : tr.spanRate * N ≤ tr.spanRate * (N + 1) := Nat.mul_le_mul_left _ hN1
    have h2 : tr.spanConst ≤ tr.spanConst * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    have hd : Csp * (N + 1) = tr.spanRate * (N + 1) + tr.spanConst * (N + 1) :=
      Nat.add_mul tr.spanRate tr.spanConst (N + 1)
    have hsp := tr.hspan_le
    dsimp only [N] at h1 h2 hd ⊢
    omega
  have hne_le : 1 + tr.maxNE ≤ Cne * (N + 1) := by
    have h1 : tr.neRate * N ≤ tr.neRate * (N + 1) := Nat.mul_le_mul_left _ hN1
    have h2 : 1 + tr.neConst ≤ (1 + tr.neConst) * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    have hd : Cne * (N + 1) = (1 + tr.neConst) * (N + 1) + tr.neRate * (N + 1) := by
      have heq : Cne = (1 + tr.neConst) + tr.neRate := by dsimp only [Cne]; omega
      rw [heq, Nat.add_mul]
    have hne := tr.hne_le
    dsimp only [N] at h1 h2 hd ⊢
    omega
  have hkey_le : ∀ w ∈ tr.keyWidths, w ≤ Cw * (N + 1) ^ 3 := by
    intro w hw
    rcases tr.dag_bounded w hw with ⟨W, d, hd, hW0, hdag, hwle⟩
    have hlin := same_slot_crossing_implies_poly_width W tr.maxSpan tr.maxNE tr.kOv tr.S d tr.hS_pos hdag
    have hd1 : d ≤ N + 1 := Nat.le_trans hd hN1
    have hterm_d : d * tr.maxSpan * (1 + tr.maxNE) * (tr.S - 1) ≤
        (Csp * Cne * (tr.S - 1)) * (N + 1) ^ 3 := by
      have hm1 : d * tr.maxSpan ≤ (N + 1) * (Csp * (N + 1)) := Nat.mul_le_mul hd1 hsp_le
      have hm2 : d * tr.maxSpan * (1 + tr.maxNE) ≤
          ((N + 1) * (Csp * (N + 1))) * (Cne * (N + 1)) := Nat.mul_le_mul hm1 hne_le
      have hm3 : d * tr.maxSpan * (1 + tr.maxNE) * (tr.S - 1) ≤
          (((N + 1) * (Csp * (N + 1))) * (Cne * (N + 1))) * (tr.S - 1) :=
        Nat.mul_le_mul_right _ hm2
      have hcube : (N + 1) ^ 3 = (N + 1) * ((N + 1) * (N + 1)) := by
        rw [show (3 : Nat) = 2 + 1 by rfl, Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
      have hre :
          (((N + 1) * (Csp * (N + 1))) * (Cne * (N + 1))) * (tr.S - 1) =
          (Csp * Cne * (tr.S - 1)) * (N + 1) ^ 3 := by
        rw [hcube]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      exact hre ▸ hm3
    have hpow3_pos : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow 3 (N + 1) (Nat.succ_pos N)
    have hw0_le : tr.w0 ≤ tr.w0 * (N + 1) ^ 3 := Nat.le_mul_of_pos_right _ hpow3_pos
    have hdist : Cw * (N + 1) ^ 3 = tr.w0 * (N + 1) ^ 3 + (Csp * Cne * (tr.S - 1)) * (N + 1) ^ 3 :=
      Nat.add_mul tr.w0 (Csp * Cne * (tr.S - 1)) ((N + 1) ^ 3)
    dsimp only [Cw] at hdist ⊢
    omega
  have hB1 : listSum tr.keyWidths ≤ tr.keyWidths.length * (Cw * (N + 1) ^ 3) :=
    listSum_le_len_mul tr.keyWidths _ hkey_le
  have hB2 : tr.keyWidths.length * (Cw * (N + 1) ^ 3) ≤ (tr.kRate * N) * (Cw * (N + 1) ^ 3) :=
    Nat.mul_le_mul_right _ tr.keys_bounded
  have hB3 : (tr.kRate * N) * (Cw * (N + 1) ^ 3) ≤ (tr.kRate * (N + 1)) * (Cw * (N + 1) ^ 3) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN1)
  have hB4 : (tr.kRate * (N + 1)) * (Cw * (N + 1) ^ 3) = tr.kRate * Cw * (N + 1) ^ 4 := by
    have h4 : (N + 1) ^ 4 = (N + 1) * (N + 1) ^ 3 := by
      rw [show (4 : Nat) = 3 + 1 by rfl, Nat.pow_succ, Nat.mul_comm]
    rw [h4]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have hB : listSum tr.keyWidths ≤ tr.kRate * Cw * (N + 1) ^ 4 :=
    Nat.le_trans hB1 (Nat.le_trans hB2 (hB4 ▸ hB3))
  refine ⟨hkey_le, hB, ?_⟩
  have hslp_base : tr.sRate * N + 1 ≤ (tr.sRate + 1) * (N + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.mul_le_mul_left tr.sRate hN1
    omega
  have hslp : (tr.sRate * N + 1) ^ tr.slpExp ≤ (tr.sRate + 1) ^ tr.slpExp * (N + 1) ^ tr.slpExp := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hslp_base tr.slpExp
  have hterm2 :
      listSum tr.keyWidths * (tr.qConst * (tr.sRate * N + 1) ^ tr.slpExp) ≤
      (tr.kRate * Cw * tr.qConst * (tr.sRate + 1) ^ tr.slpExp) * (N + 1) ^ (4 + tr.slpExp) := by
    have hm := Nat.mul_le_mul hB (Nat.mul_le_mul_left tr.qConst hslp)
    have hpow : (N + 1) ^ (4 + tr.slpExp) = (N + 1) ^ 4 * (N + 1) ^ tr.slpExp :=
      Nat.pow_add (N + 1) 4 tr.slpExp
    rw [hpow]
    have hre :
        (tr.kRate * Cw * (N + 1) ^ 4) * (tr.qConst * ((tr.sRate + 1) ^ tr.slpExp * (N + 1) ^ tr.slpExp)) =
        (tr.kRate * Cw * tr.qConst * (tr.sRate + 1) ^ tr.slpExp) * ((N + 1) ^ 4 * (N + 1) ^ tr.slpExp) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    exact hre ▸ hm
  have hpow_ge : N + 1 ≤ (N + 1) ^ (4 + tr.slpExp) := by
    have hle1 : 1 ≤ 4 + tr.slpExp := by omega
    have h2 := Nat.pow_le_pow_right (Nat.succ_pos N) hle1
    simpa using h2
  have hterm1 : N * tr.stepOverhead ≤ tr.stepOverhead * (N + 1) ^ (4 + tr.slpExp) := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left tr.stepOverhead (Nat.le_trans hN1 hpow_ge)
  unfold sameSlotTraceRamOps
  have htot := Nat.add_le_add hterm1 hterm2
  rw [← Nat.add_mul] at htot
  exact htot

/-- **Corollary 3.4 (`const_same_slot_utlc_specialization_cubic_btotal`)**:
    When `maxNE ≤ M` is constant (`neRate = 0`, matching closed UTLC's empirical `M = 2`!),
    the width degree drops by 1: `w ≤ Cw2 * (N + 1) ^ 2` (quadratic width!),
    `B_total ≤ kRate * Cw2 * (N + 1) ^ 3` (cubic leaves!), and deterministic `PolyRAM` of
    degree `3 + slpExp`! -/
theorem const_same_slot_utlc_specialization_cubic_btotal
    (tr : SameSlotBoundedTrace) (M : Nat) (hconst : tr.maxNE ≤ M) :
    let N := tr.n + tr.u
    let Csp := tr.spanRate + tr.spanConst
    let Cw2 := tr.w0 + Csp * (1 + M) * (tr.S - 1)
    (∀ w ∈ tr.keyWidths, w ≤ Cw2 * (N + 1) ^ 2) ∧
    listSum tr.keyWidths ≤ tr.kRate * Cw2 * (N + 1) ^ 3 := by
  dsimp only
  let N := tr.n + tr.u
  let Csp := tr.spanRate + tr.spanConst
  let Cw2 := tr.w0 + Csp * (1 + M) * (tr.S - 1)
  have hN1 : N ≤ N + 1 := Nat.le_succ N
  have hsp_le : tr.maxSpan ≤ Csp * (N + 1) := by
    have h1 : tr.spanRate * N ≤ tr.spanRate * (N + 1) := Nat.mul_le_mul_left _ hN1
    have h2 : tr.spanConst ≤ tr.spanConst * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    have hd : Csp * (N + 1) = tr.spanRate * (N + 1) + tr.spanConst * (N + 1) :=
      Nat.add_mul tr.spanRate tr.spanConst (N + 1)
    have hsp := tr.hspan_le
    dsimp only [N] at h1 h2 hd ⊢
    omega
  have hkey_le : ∀ w ∈ tr.keyWidths, w ≤ Cw2 * (N + 1) ^ 2 := by
    intro w hw
    rcases tr.dag_bounded w hw with ⟨W, d, hd, hW0, hdag, hwle⟩
    have hlin := same_slot_crossing_implies_poly_width W tr.maxSpan tr.maxNE tr.kOv tr.S d tr.hS_pos hdag
    have hd1 : d ≤ N + 1 := Nat.le_trans hd hN1
    have h1M : 1 + tr.maxNE ≤ 1 + M := Nat.add_le_add_left hconst 1
    have hterm_d : d * tr.maxSpan * (1 + tr.maxNE) * (tr.S - 1) ≤
        (Csp * (1 + M) * (tr.S - 1)) * (N + 1) ^ 2 := by
      have hm1 : d * tr.maxSpan ≤ (N + 1) * (Csp * (N + 1)) := Nat.mul_le_mul hd1 hsp_le
      have hm2 : d * tr.maxSpan * (1 + tr.maxNE) ≤
          ((N + 1) * (Csp * (N + 1))) * (1 + M) := Nat.mul_le_mul hm1 h1M
      have hm3 : d * tr.maxSpan * (1 + tr.maxNE) * (tr.S - 1) ≤
          (((N + 1) * (Csp * (N + 1))) * (1 + M)) * (tr.S - 1) :=
        Nat.mul_le_mul_right _ hm2
      have hsq : (N + 1) ^ 2 = (N + 1) * (N + 1) := Nat.pow_two (N + 1)
      have hre :
          (((N + 1) * (Csp * (N + 1))) * (1 + M)) * (tr.S - 1) =
          (Csp * (1 + M) * (tr.S - 1)) * (N + 1) ^ 2 := by
        rw [hsq]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      exact hre ▸ hm3
    have hpow2_pos : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 (N + 1) (Nat.succ_pos N)
    have hw0_le : tr.w0 ≤ tr.w0 * (N + 1) ^ 2 := Nat.le_mul_of_pos_right _ hpow2_pos
    have hdist : Cw2 * (N + 1) ^ 2 = tr.w0 * (N + 1) ^ 2 + (Csp * (1 + M) * (tr.S - 1)) * (N + 1) ^ 2 :=
      Nat.add_mul tr.w0 (Csp * (1 + M) * (tr.S - 1)) ((N + 1) ^ 2)
    dsimp only [Cw2] at hdist ⊢
    omega
  have hB1 : listSum tr.keyWidths ≤ tr.keyWidths.length * (Cw2 * (N + 1) ^ 2) :=
    listSum_le_len_mul tr.keyWidths _ hkey_le
  have hB2 : tr.keyWidths.length * (Cw2 * (N + 1) ^ 2) ≤ (tr.kRate * N) * (Cw2 * (N + 1) ^ 2) :=
    Nat.mul_le_mul_right _ tr.keys_bounded
  have hB3 : (tr.kRate * N) * (Cw2 * (N + 1) ^ 2) ≤ (tr.kRate * (N + 1)) * (Cw2 * (N + 1) ^ 2) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN1)
  have hB4 : (tr.kRate * (N + 1)) * (Cw2 * (N + 1) ^ 2) = tr.kRate * Cw2 * (N + 1) ^ 3 := by
    have h3 : (N + 1) ^ 3 = (N + 1) * (N + 1) ^ 2 := by
      rw [show (3 : Nat) = 2 + 1 by rfl, Nat.pow_succ, Nat.mul_comm]
    rw [h3]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  exact ⟨hkey_le, Nat.le_trans hB1 (Nat.le_trans hB2 (hB4 ▸ hB3))⟩

/-! ============================================================================
    PART 4 — Concrete Closed-UTLC `slC = 2` Witness (`WIT_Conj_d1m3_dup_first`)
             vs `BFLW_QBF` Overlapping Slot-0 Exponential Lower Bound
    ============================================================================ -/

/-- Exact Lean encoding of Task 1's minimal halted `slC = 2` closed-UTLC witness:
    `WIT_Conj_d1m3_dup_first = (λG. G (G (G BBASE2)) C3 C2) (λf. B68 (F0 (B68 (F3 f))))`
    under `dup_first` schedule (`u = 329`, halted, key `rev = false, s_in = 0, s1 = 0, rule = lam_app`):
    - Cold branch 1: `p1 = [b0, b1]` (`"01"`), `s1 = 0`, `u2Fan = 2`
    - Cold branch 2: `p1 = [b0, b0, b0, b0]` (`"0000"`), `s1 = 0`, `u2Fan = 2`
    Both land on the SAME slot `s1 = 0` (`slC = 2 > 1`!), YET their dyadic cones are
    **pairwise disjoint** (`PrefixDisjointCones`) and hit only `4 ≤ 6` leaves of `u2`! -/
def utlcSlC2Witness : List U1Branch :=
  [ { pop1 := [.b1],                s1 := 0, p1 := [.b0, .b1],           u2Fan := 2 }
  , { pop1 := [.b0, .b0, .b1, .b0], s1 := 0, p1 := [.b0, .b0, .b0, .b0], u2Fan := 2 }
  ]

/-- Concrete 6-leaf `u2` partition at slot `s1 = 0` covering the 4 splitting leaves of `utlcSlC2Witness`. -/
def utlcSlC2U2Leaves : List (List Bit) :=
  [ [.b0, .b1, .b0]
  , [.b0, .b1, .b1]
  , [.b0, .b0, .b0, .b0, .b0]
  , [.b0, .b0, .b0, .b0, .b1]
  , [.b0, .b0, .b1]
  , [.b1]
  ]

/-- **Theorem 4.1 (`utlc_slc2_witness_breaks_slc1_yet_disjoint_additive`)**:
    Constructive verification of Task 1's `slC = 2` refutation witness `WIT_Conj_d1m3_dup_first`:
    1. `xfAtSlot utlcSlC2Witness 0 = 2` (`1 < 2` — formally falsifies Track 29D's naive `slC ≤ 1`!),
    2. `xfEmptyAtSlot utlcSlC2Witness 0 = 0` and `xfNonEmptyAtSlot utlcSlC2Witness 0 = 2`,
    3. `PrefixDisjointCones utlcSlC2Witness 0` (cold pushes `"01"` and `"0000"` are pairwise disjoint!),
    4. Exact additive leaf footprint `listSum ((nonEmptyAtSlot utlcSlC2Witness 0).map U1Branch.u2Fan) = 4 ≤ 6 = utlcSlC2U2Leaves.length`! -/
theorem utlc_slc2_witness_breaks_slc1_yet_disjoint_additive :
    xfAtSlot utlcSlC2Witness 0 = 2 ∧
    1 < xfAtSlot utlcSlC2Witness 0 ∧
    xfEmptyAtSlot utlcSlC2Witness 0 = 0 ∧
    xfNonEmptyAtSlot utlcSlC2Witness 0 = 2 ∧
    PrefixDisjointCones utlcSlC2Witness 0 ∧
    listSum ((nonEmptyAtSlot utlcSlC2Witness 0).map U1Branch.u2Fan) = 4 ∧
    listSum ((nonEmptyAtSlot utlcSlC2Witness 0).map U1Branch.u2Fan) ≤ utlcSlC2U2Leaves.length := by
  have h1 : xfAtSlot utlcSlC2Witness 0 = 2 := by decide
  have h2 : 1 < xfAtSlot utlcSlC2Witness 0 := by decide
  have h3 : xfEmptyAtSlot utlcSlC2Witness 0 = 0 := by decide
  have h4 : xfNonEmptyAtSlot utlcSlC2Witness 0 = 2 := by decide
  have hne_eq : nonEmptyAtSlot utlcSlC2Witness 0 = utlcSlC2Witness := rfl
  have h5 : PrefixDisjointCones utlcSlC2Witness 0 := by
    unfold PrefixDisjointCones
    rw [hne_eq]
    simp only [utlcSlC2Witness, List.map_cons, List.map_nil, PrefixDisjointList]
    refine ⟨?_, ?_, trivial⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      constructor
      · rintro ⟨suf, hs⟩; cases hs
      · rintro ⟨suf, hs⟩; cases hs
    · intro q hq; cases hq
  have h6 : listSum ((nonEmptyAtSlot utlcSlC2Witness 0).map U1Branch.u2Fan) = 4 := by decide
  have h7 : listSum ((nonEmptyAtSlot utlcSlC2Witness 0).map U1Branch.u2Fan) ≤ utlcSlC2U2Leaves.length := by
    apply (disjoint_cone_same_slot_additive_leaves utlcSlC2Witness 0 utlcSlC2U2Leaves h5 ?_).1
    intro b hb
    rw [hne_eq] at hb
    simp only [utlcSlC2Witness, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> decide
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ### `BFLW_QBF` Overlapping Slot-0 Exponential Lower Bound -/

/-- Exact `BFLW_QBF(d)` slot-0 non-empty splitting layer: `2 ^ d` non-empty splitting branches
    packed inside the SINGLE slot `s1 = 0`, where every branch splits into `2` outcomes inside `u2`. -/
def bflwSlot0Branch : U1Branch :=
  { pop1 := [.b0], s1 := 0, p1 := [.b0], u2Fan := 2 }

def bflwSlot0Layer (d : Nat) : List U1Branch :=
  List.replicate (2 ^ d) bflwSlot0Branch

/-- Nested overlapping dyadic cones `[0^1, 0^2, ..., 0^d]` inside single slot `s1 = 0`
    (modeling `d`-fold overlapping self-conjugation cones covering spine leaf `0^d`). -/
def bflwNestedOverlapCones : Nat → List (List Bit)
  | 0 => []
  | k + 1 => List.replicate (k + 1) Bit.b0 :: bflwNestedOverlapCones k

/-- Self-conjugation DAG width recurrence `W(0) = 1`, `W(k + 1) = W(k) + W(k)` when `u_k`'s
    `2^k` slot-0 cones overlap `u_k`'s `2^k` input cones inside `s1 = 0`. -/
def bflwSelfConjWidth : Nat → Nat
  | 0 => 1
  | k + 1 => bflwSelfConjWidth k + bflwSelfConjWidth k

theorem bflwSelfConjWidth_eq_pow (d : Nat) : bflwSelfConjWidth d = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [bflwSelfConjWidth, ih, Nat.pow_succ, Nat.mul_two]

private theorem filter_replicate_true {α : Type} (p : α → Bool) (x : α) (hp : p x = true) (n : Nat) :
    ((List.replicate n x).filter p).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.filter_cons, hp, ↓reduceIte, List.length_cons, ih]

private theorem isPrefix_replicate_le (m n : Nat) (hle : m ≤ n) :
    isPrefix (List.replicate m Bit.b0) (List.replicate n Bit.b0) = true := by
  induction m generalizing n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ r =>
      simp only [List.replicate_succ, isPrefix, decide_true, Bool.true_and]
      exact ih r (by omega)

theorem bflwNestedOverlap_cover_eq (d : Nat) :
    coneCoverCount (bflwNestedOverlapCones d) (List.replicate d Bit.b0) = d := by
  have haux : ∀ (k n : Nat), k ≤ n →
      coneCoverCount (bflwNestedOverlapCones k) (List.replicate n Bit.b0) = k := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro n hle
      simp only [bflwNestedOverlapCones, coneCoverCount, List.filter_cons]
      rw [isPrefix_replicate_le (m + 1) n hle]
      simp only [↓reduceIte, List.length_cons]
      have := ih n (by omega)
      unfold coneCoverCount at this
      omega
  exact haux d d (Nat.le_refl d)

theorem bflwSlot0Layer_overlapping (d : Nat) (hd : 1 ≤ d) :
    OverlappingCones (bflwSlot0Layer d) 0 := by
  intro hdisj
  have h2ge : 2 ≤ 2 ^ d := by
    cases d with
    | zero => omega
    | succ k =>
      have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [Nat.pow_succ, Nat.mul_two]
      omega
  have hcov : coneCoverCount ((nonEmptyAtSlot (bflwSlot0Layer d) 0).map U1Branch.p1) [Bit.b0] = 2 ^ d := by
    have hfilt : nonEmptyAtSlot (bflwSlot0Layer d) 0 = bflwSlot0Layer d := by
      unfold nonEmptyAtSlot bflwSlot0Layer
      have hrep : ∀ n, (List.replicate n bflwSlot0Branch).filter
          (fun b => decide (b.u2Fan ≥ 2) && decide (b.s1 = 0) && !b.p1.isEmpty) =
          List.replicate n bflwSlot0Branch := by
        intro n
        induction n with
        | zero => rfl
        | succ k ih =>
          simp only [List.replicate_succ, List.filter_cons, ih]
          rfl
      exact hrep (2 ^ d)
    rw [hfilt]
    unfold bflwSlot0Layer coneCoverCount
    have hmap : (List.replicate (2 ^ d) bflwSlot0Branch).map U1Branch.p1 =
        List.replicate (2 ^ d) [Bit.b0] := by
      have hm : ∀ n, (List.replicate n bflwSlot0Branch).map U1Branch.p1 = List.replicate n [Bit.b0] := by
        intro n
        induction n with
        | zero => rfl
        | succ k _ => simp [List.replicate_succ, bflwSlot0Branch]
      exact hm (2 ^ d)
    rw [hmap]
    exact filter_replicate_true (fun p => isPrefix p [Bit.b0]) [Bit.b0] rfl (2 ^ d)
  have hle1 : coneCoverCount ((nonEmptyAtSlot (bflwSlot0Layer d) 0).map U1Branch.p1) [Bit.b0] ≤ 1 :=
    prefixDisjoint_implies_overlap_le_one _ hdisj [Bit.b0]
  omega

/-- **Theorem 4.2 (`bflw_overlapping_slot0_exp_lower_bound` — HEADLINE!)**:
    Exact exponential contrast with closed UTLC (`maxNE ≤ 2`, `ovNE_C = 1`, `ovNE_S ≤ 2`):
    In `BFLW_QBF(d)`, overlapping self-conjugations inside SINGLE slot `s1 = 0` force:
    1. `∀ d, xfAtSlot (bflwSlot0Layer d) 0 = 2 ^ d` AND `xfNonEmptyAtSlot (bflwSlot0Layer d) 0 = 2 ^ d`,
    2. `∀ d ≥ 1, OverlappingCones (bflwSlot0Layer d) 0` (2^d overlapping cones inside `s1 = 0`!),
    3. `∀ d, bflwSelfConjWidth d = 2 ^ d` (exact exponential width under slot-0 self-conjugation!),
    4. `∀ d, coneCoverCount (bflwNestedOverlapCones d) (List.replicate d Bit.b0) = d` (unbounded
       slot-0 cone overlap!),
    5. Defeats EVERY constant same-slot bound `M`, EVERY linear same-slot bound `a + b * d`,
       AND EVERY constant cone-overlap cap `kOv`! -/
theorem bflw_overlapping_slot0_exp_lower_bound (M a b kOv : Nat) :
    (∀ d, xfAtSlot (bflwSlot0Layer d) 0 = 2 ^ d) ∧
    (∀ d, xfNonEmptyAtSlot (bflwSlot0Layer d) 0 = 2 ^ d) ∧
    (∀ d, 1 ≤ d → OverlappingCones (bflwSlot0Layer d) 0) ∧
    (∀ d, bflwSelfConjWidth d = 2 ^ d) ∧
    (∀ d, coneCoverCount (bflwNestedOverlapCones d) (List.replicate d Bit.b0) = d) ∧
    (∃ d1, M < xfNonEmptyAtSlot (bflwSlot0Layer d1) 0) ∧
    (∃ d2, a + b * d2 < xfNonEmptyAtSlot (bflwSlot0Layer d2) 0) ∧
    (∃ d3, kOv < coneCoverCount (bflwNestedOverlapCones d3) (List.replicate d3 Bit.b0)) := by
  have hslot : ∀ d, xfAtSlot (bflwSlot0Layer d) 0 = 2 ^ d := fun d =>
    filter_replicate_true _ bflwSlot0Branch rfl (2 ^ d)
  have hne : ∀ d, xfNonEmptyAtSlot (bflwSlot0Layer d) 0 = 2 ^ d := fun d =>
    filter_replicate_true _ bflwSlot0Branch rfl (2 ^ d)
  refine ⟨hslot, hne, bflwSlot0Layer_overlapping, bflwSelfConjWidth_eq_pow,
    bflwNestedOverlap_cover_eq, ?_, ?_, ?_⟩
  · refine ⟨M + 1, ?_⟩
    rw [hne (M + 1)]
    have := two_pow_gt (M + 1)
    omega
  · rcases two_pow_strictly_beats_linear a b with ⟨d2, hd2⟩
    exact ⟨d2, by rw [hne d2]; exact hd2⟩
  · refine ⟨kOv + 1, ?_⟩
    rw [bflwNestedOverlap_cover_eq (kOv + 1)]
    omega

end S8S10.SameSlotNonEmptyCrossingLaw
