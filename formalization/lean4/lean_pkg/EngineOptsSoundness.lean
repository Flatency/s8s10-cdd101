import LambdascopeFPlusSoundness
import UnifiedSafeRopeSoundness

/-!
# Production Engine Optimization Soundness
# (`EngineOptsSoundness.lean` — Module 13: Sprint 17A, 17B & 17E Formalization)

Self-contained, `Init`-only, zero-`sorry`, zero-custom-axiom Lean 4.24.0 formalization of
the three major production engine optimizations discovered and deployed in Sprint 17,
building directly on Module 6 (`S8S10.UnifiedSafeRope`) and Module 9
(`S8S10.LambdascopeFPlus`):

1. **Part 1 — Sprint 17B Brown–Geoghegan Thompson-$F$ Normal-Form Sorting (`bgSort`):**
   - Defines diagrammatic shift-list evaluation `evalBShiftList`, polarity predicates
     `IsPolLList` (`k > 0`, `POL_L`) and `IsPolRList` (`k < 0`, `POL_R`), and strict
     sortedness + coalescing postconditions `StrictlyAscM` and `StrictlyDescM`.
   - Derives the generalized polarized Thompson-$F$ swap laws (`bshift_polL_swap` and
     `bshift_polR_swap`) directly from Module 9's `thompson_F_relation`.
   - Implements verified insertion normalizers `bgSortPolL` (strictly ascending `m`) and
     `bgSortPolR` (strictly descending `m`), coalescing equal-`m` entries, and proves:
     * **Exact Semantic Preservation (`bgSortPolL_sound`, `bgSortPolR_sound`)**:
       `evalBShiftList (bgSortPolL xs) p = evalBShiftList xs p` and
       `evalBShiftList (bgSortPolR xs) p = evalBShiftList xs p` for EVERY `CanonPoint p`.
     * **Strict Sortedness & Polarity Preservation (`bgSortPolL_spec`, `bgSortPolR_spec`)**:
       output is strictly sorted (hence coalesced on equal `m`), preserves polarity, and
       never increases list length.

2. **Part 2 — Sprint 17A AG98 `Always-Move-Dup` One-Sided `POL_MIX` Gauge Invariance:**
   - Formalizes on Module 6's exact partial-bijection `evalSafeRope` semantics:
     * `evalSafeRope_cat_assoc`, `evalSafeRope_injective`, and `evalSafeRope_rev_injective`.
     * Exact two-sided vs one-sided `Always-Move-Dup` transport for:
       - `DupPos >< DupNeg` annihilation (`alwaysMoveDup_dup_ann_sound`),
       - `DupPos >< DupNeg` commutation (`alwaysMoveDup_dup_comm_sound`),
       - `DupPos >< App` forward transport (`alwaysMoveDup_dupPos_app_sound`),
       - `Lam / Lapp >< DupNeg` backward transport (`alwaysMoveDup_lam_dupNeg_sound`),
       - Closed `I`-combinator fusion (`closed_I_fusion_sound`).
     * Proves BOTH exact interval-relation equivalence (`ia' = ib ↔ ia = ib'`) AND exact
       4-wire end-to-end `evalSafeRope` equivalence with `SafeRope.id` on all inner wires!

3. **Part 3 — Sprint 17E 1-Bit `solo` `dupNeg`-`eraNeg` Shortcut Soundness & Necessity:**
   - Defines `DupSoloState` tracking active `dupNeg` cells (`orig`, `solo : Bool`) and
     matching `dupPos` counts (`dupPosCount : Nat → Nat`), with `SoloInvariant`:
     `solo = true → dupPosCount orig = 0`.
   - Proves exact `SoloInvariant` preservation across all 6 interaction rules:
     `compileDupNeg`, `dup_comm`, `lapp_dupNeg`, `nfrcPos_dupNeg`, `DynClone`,
     `lam_dupNeg` (safely clearing `solo`), and `dupPos_app` (safely clearing `solo`).
   - Defines concrete polarized positive-term evaluation `PosTerm` + `evalDupNeg` over
     arbitrary `POL_MIX` `SafeRope` wires, proving:
     * **Exact `solo` Shortcut Soundness (`solo_shortcut_sound_port1`, `solo_shortcut_sound_port2`,
       `solo_shortcut_rev_wire_equiv`)**: when `solo = true` (hence `countDupPos orig v = 0`),
       short-circuiting `dupNeg` to a direct wire on the surviving auxiliary port yields
       EXACT observational equivalence for ANY `POL_MIX` ropes `w0, w1, w2`!
     * **Necessity Counterexample (`unsound_without_solo`)**: constructs an explicit finite
       net with `countDupPos 0 v = 1` (`solo = false`) where blind `dupNeg`-`eraNeg`
       short-circuiting fails to erase the second branch of `dupPos` and produces a
       strictly different readback!
-/

namespace S8S10.EngineOptsSoundness

open S8S10.LambdascopeFPlus
open S8S10.UnifiedSafeRope

/-! ============================================================================
    PART 1 — Sprint 17B Brown–Geoghegan Thompson-$F$ Normal-Form Sorting
    ============================================================================ -/

/-- Diagrammatic evaluation of a list of `BShiftOp`s (head applied first). -/
def evalBShiftList : List BShiftOp → CanonPoint → CanonPoint
  | [], p => p
  | op :: rest, p => evalBShiftList rest (evalBShift op p)

@[simp] theorem evalBShiftList_nil (p : CanonPoint) :
    evalBShiftList [] p = p := rfl

@[simp] theorem evalBShiftList_cons (op : BShiftOp) (rest : List BShiftOp) (p : CanonPoint) :
    evalBShiftList (op :: rest) p = evalBShiftList rest (evalBShift op p) := rfl

theorem evalBShiftList_append (xs ys : List BShiftOp) (p : CanonPoint) :
    evalBShiftList (xs ++ ys) p = evalBShiftList ys (evalBShiftList xs p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons op rest ih => simp [evalBShiftList, ih]

/-- Positive (`POL_L`, `towards_b = false`) shift operator (`k > 0`). -/
def IsPolLOp (op : BShiftOp) : Prop := 0 < op.k

/-- Negative (`POL_R`, `towards_b = true`) shift operator (`k < 0`). -/
def IsPolROp (op : BShiftOp) : Prop := op.k < 0

/-- Pure `POL_L` shift list: every entry has `k > 0`. -/
def IsPolLList (xs : List BShiftOp) : Prop := ∀ op ∈ xs, IsPolLOp op

/-- Pure `POL_R` shift list: every entry has `k < 0`. -/
def IsPolRList (xs : List BShiftOp) : Prop := ∀ op ∈ xs, IsPolROp op

/-- Strictly ascending in `m` (implies coalesced: no duplicate `m` values). -/
def StrictlyAscM : List BShiftOp → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.m < b.m ∧ StrictlyAscM (b :: rest)

/-- Strictly descending in `m` (implies coalesced: no duplicate `m` values). -/
def StrictlyDescM : List BShiftOp → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b.m < a.m ∧ StrictlyDescM (b :: rest)

/-! ### 1.1 Generalized Polarized Thompson-$F$ Swap Laws -/

/-- One forward step at `m1 < m2` commutes past `k2` steps at `m2`, shifting `m2 ↦ m2 + 1`. -/
theorem evalStepFwd_iterStepFwd_lt {m1 m2 : Nat} (hlt : m1 < m2) (k2 : Nat) (x : CanonPoint) :
    evalStepFwd m1 (iterStepFwd m2 k2 x) = iterStepFwd (m2 + 1) k2 (evalStepFwd m1 x) := by
  induction k2 generalizing x with
  | zero => rfl
  | succ k2 ih =>
    simp only [iterStepFwd]
    rw [thompson_F_relation hlt, ih]

/-- Generalized `POL_L` Thompson-$F$ swap:
    for `m1 < m2` and `k1, k2 : Nat`,
    `f_{m1}^{k1} (f_{m2}^{k2} x) = f_{m2 + k1}^{k2} (f_{m1}^{k1} x)`. -/
theorem iterStepFwd_commute_lt {m1 m2 : Nat} (hlt : m1 < m2) (k1 k2 : Nat) (x : CanonPoint) :
    iterStepFwd m1 k1 (iterStepFwd m2 k2 x) = iterStepFwd (m2 + k1) k2 (iterStepFwd m1 k1 x) := by
  induction k1 generalizing m2 x with
  | zero => simp [iterStepFwd]
  | succ k1 ih =>
    simp only [iterStepFwd]
    rw [ih hlt, evalStepFwd_iterStepFwd_lt (by omega : m1 < m2 + k1)]
    have hadd : m2 + k1 + 1 = m2 + (k1 + 1) := by omega
    rw [hadd]

/-- Generalized `POL_R` Thompson-$F$ swap (exact inverse of `iterStepFwd_commute_lt`):
    for `m1 < m2` and `k1, k2 : Nat`,
    `f_{m2}^{-k2} (f_{m1}^{-k1} x) = f_{m1}^{-k1} (f_{m2 + k1}^{-k2} x)`. -/
theorem iterStepBwd_commute_lt {m1 m2 : Nat} (hlt : m1 < m2) (k1 k2 : Nat) (x : CanonPoint) :
    iterStepBwd m2 k2 (iterStepBwd m1 k1 x) = iterStepBwd m1 k1 (iterStepBwd (m2 + k1) k2 x) := by
  have h1 := iterStepFwd_commute_lt hlt k1 k2 (iterStepBwd m2 k2 (iterStepBwd m1 k1 x))
  rw [iterStepFwd_iterStepBwd, iterStepFwd_iterStepBwd] at h1
  have h2 := congrArg (iterStepBwd (m2 + k1) k2) h1
  rw [iterStepBwd_iterStepFwd] at h2
  have h3 := congrArg (iterStepBwd m1 k1) h2
  rw [iterStepBwd_iterStepFwd] at h3
  exact h3.symm

/-- Signed `BShiftOp` `POL_L` swap (`m1 < m2`, `k1 > 0`, `k2 > 0`):
    diagrammatic `[⟨m2, k2⟩, ⟨m1, k1⟩]` equals `[⟨m1, k1⟩, ⟨m2 + k1, k2⟩]`. -/
theorem bshift_polL_swap {m1 m2 : Nat} {k1 k2 : Int}
    (hlt : m1 < m2) (hk1 : 0 < k1) (hk2 : 0 < k2) (x : CanonPoint) :
    evalBShift ⟨m1, k1⟩ (evalBShift ⟨m2, k2⟩ x) =
      evalBShift ⟨m2 + k1.toNat, k2⟩ (evalBShift ⟨m1, k1⟩ x) := by
  have h1 : 0 ≤ k1 := by omega
  have h2 : 0 ≤ k2 := by omega
  simp only [evalBShift, h1, h2, ↓reduceIte]
  exact iterStepFwd_commute_lt hlt k1.toNat k2.toNat x

/-- Signed `BShiftOp` `POL_R` swap (`m1 < m2`, `k1 < 0`, `k2 < 0`):
    diagrammatic `[⟨m1, k1⟩, ⟨m2, k2⟩]` equals `[⟨m2 + (-k1), k2⟩, ⟨m1, k1⟩]`. -/
theorem bshift_polR_swap {m1 m2 : Nat} {k1 k2 : Int}
    (hlt : m1 < m2) (hk1 : k1 < 0) (hk2 : k2 < 0) (x : CanonPoint) :
    evalBShift ⟨m2, k2⟩ (evalBShift ⟨m1, k1⟩ x) =
      evalBShift ⟨m1, k1⟩ (evalBShift ⟨m2 + (-k1).toNat, k2⟩ x) := by
  have h1 : ¬ (0 ≤ k1) := by omega
  have h2 : ¬ (0 ≤ k2) := by omega
  simp only [evalBShift, h1, h2, ↓reduceIte]
  exact iterStepBwd_commute_lt hlt (-k1).toNat (-k2).toNat x

/-! ### 1.2 Verified Brown–Geoghegan `POL_L` Normal-Form Sorter (Strictly Ascending `m`) -/

/-- Insert a `POL_L` operator at the front of a strictly ascending `POL_L` list,
    using the exact Thompson-$F$ swap when `y.m < op.m` and coalescing on `op.m = y.m`. -/
def bgInsertPolL (op : BShiftOp) : List BShiftOp → List BShiftOp
  | [] => [op]
  | y :: ys =>
    if op.m < y.m then
      op :: y :: ys
    else if op.m = y.m then
      ⟨y.m, op.k + y.k⟩ :: ys
    else
      y :: bgInsertPolL ⟨op.m + y.k.toNat, op.k⟩ ys

/-- Brown–Geoghegan normal-form sorter for `POL_L` shift lists (`k > 0`). -/
def bgSortPolL : List BShiftOp → List BShiftOp
  | [] => []
  | op :: rest => bgInsertPolL op (bgSortPolL rest)

theorem bgInsertPolL_polL {op : BShiftOp} {xs : List BShiftOp}
    (hop : IsPolLOp op) (hxs : IsPolLList xs) :
    IsPolLList (bgInsertPolL op xs) := by
  induction xs generalizing op with
  | nil =>
    intro z hz
    simp only [bgInsertPolL, List.mem_singleton] at hz
    subst hz; exact hop
  | cons y ys ih =>
    have hy : IsPolLOp y := hxs y (List.mem_cons_self ..)
    have hys : IsPolLList ys := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
    unfold bgInsertPolL
    split
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hmem
      · exact hop
      · exact hy
      · exact hys z hmem
    · split
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hmem
        · unfold IsPolLOp at hop hy ⊢; simp only []; omega
        · exact hys z hmem
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hmem
        · exact hy
        · exact ih (op := ⟨op.m + y.k.toNat, op.k⟩) hop hys z hmem

theorem bgInsertPolL_lower_bound {op : BShiftOp} {xs : List BShiftOp} {b : Nat}
    (hb_op : b < op.m) (hb_xs : ∀ z ∈ xs, b < z.m) :
    ∀ z ∈ bgInsertPolL op xs, b < z.m := by
  induction xs generalizing op with
  | nil =>
    intro z hz
    simp only [bgInsertPolL, List.mem_singleton] at hz
    subst hz; exact hb_op
  | cons y ys ih =>
    have hb_y : b < y.m := hb_xs y (List.mem_cons_self ..)
    have hb_ys : ∀ z ∈ ys, b < z.m := fun z hz => hb_xs z (List.mem_cons_of_mem _ hz)
    unfold bgInsertPolL
    split
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hmem
      · exact hb_op
      · exact hb_y
      · exact hb_ys z hmem
    · split
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hmem
        · exact hb_y
        · exact hb_ys z hmem
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hmem
        · exact hb_y
        · exact ih (by simp only []; omega) hb_ys z hmem

theorem strictlyAscM_all_gt {y : BShiftOp} {ys : List BShiftOp}
    (h : StrictlyAscM (y :: ys)) : ∀ z ∈ ys, y.m < z.m := by
  induction ys generalizing y with
  | nil => intro z hz; cases hz
  | cons w ws ih =>
    rcases h with ⟨hyw, hws⟩
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hmem
    · exact hyw
    · exact Nat.lt_trans hyw (ih hws z hmem)

theorem strictlyAscM_cons_of_all_gt {y : BShiftOp} {ys : List BShiftOp}
    (hall : ∀ z ∈ ys, y.m < z.m) (hys : StrictlyAscM ys) :
    StrictlyAscM (y :: ys) := by
  cases ys with
  | nil => trivial
  | cons w ws => exact ⟨hall w (List.mem_cons_self ..), hys⟩

theorem bgInsertPolL_sorted {op : BShiftOp} {xs : List BShiftOp}
    (hxs : StrictlyAscM xs) :
    StrictlyAscM (bgInsertPolL op xs) := by
  induction xs generalizing op with
  | nil => trivial
  | cons y ys ih =>
    unfold bgInsertPolL
    split
    · next hlt => exact ⟨hlt, hxs⟩
    · split
      · next _ =>
        have hall := strictlyAscM_all_gt hxs
        have hys : StrictlyAscM ys := by
          cases ys with
          | nil => trivial
          | cons _ _ => exact hxs.2
        exact strictlyAscM_cons_of_all_gt (by simpa using hall) hys
      · next hnotlt hne =>
        have hgt : y.m < op.m := by omega
        have hall_ys := strictlyAscM_all_gt hxs
        have hys : StrictlyAscM ys := by
          cases ys with
          | nil => trivial
          | cons _ _ => exact hxs.2
        have hrec_sorted := ih (op := ⟨op.m + y.k.toNat, op.k⟩) hys
        have hrec_gt := bgInsertPolL_lower_bound (op := ⟨op.m + y.k.toNat, op.k⟩)
          (b := y.m) (by simp only []; omega) hall_ys
        exact strictlyAscM_cons_of_all_gt hrec_gt hrec_sorted

theorem bgInsertPolL_length_le (op : BShiftOp) (xs : List BShiftOp) :
    (bgInsertPolL op xs).length ≤ xs.length + 1 := by
  induction xs generalizing op with
  | nil => simp [bgInsertPolL]
  | cons y ys ih =>
    unfold bgInsertPolL
    split
    · simp
    · split
      · simp
      · simp only [List.length_cons]
        have := ih ⟨op.m + y.k.toNat, op.k⟩
        omega

/-- **Semantic Preservation of `bgInsertPolL`**:
    inserting `op` into any `POL_L` list preserves `evalBShiftList` on EVERY `CanonPoint`. -/
theorem bgInsertPolL_sound {op : BShiftOp} {xs : List BShiftOp}
    (hop : IsPolLOp op) (hxs : IsPolLList xs) (p : CanonPoint) :
    evalBShiftList (bgInsertPolL op xs) p = evalBShiftList (op :: xs) p := by
  induction xs generalizing op p with
  | nil => rfl
  | cons y ys ih =>
    have hy : IsPolLOp y := hxs y (List.mem_cons_self ..)
    have hys : IsPolLList ys := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
    unfold bgInsertPolL
    split
    · rfl
    · split
      · next _ heq =>
        simp only [evalBShiftList_cons]
        rcases op with ⟨om, ok⟩
        rcases y with ⟨ym, yk⟩
        simp only [] at heq
        subst heq
        rw [bshift_coalesce]
      · next hnotlt hne =>
        have hgt : y.m < op.m := by omega
        simp only [evalBShiftList_cons]
        rw [ih (op := ⟨op.m + y.k.toNat, op.k⟩) hop hys (evalBShift y p)]
        simp only [evalBShiftList_cons]
        rcases op with ⟨om, ok⟩
        rcases y with ⟨ym, yk⟩
        simp only [IsPolLOp] at hop hy
        simp only [] at hgt ⊢
        rw [bshift_polL_swap hgt hy hop p]

/-- **Theorem 1B (`bgSortPolL_spec`)**:
    `bgSortPolL` produces a strictly ascending (coalesced) `POL_L` list of length `≤ xs.length`. -/
theorem bgSortPolL_spec {xs : List BShiftOp} (hxs : IsPolLList xs) :
    StrictlyAscM (bgSortPolL xs) ∧ IsPolLList (bgSortPolL xs) ∧
    (bgSortPolL xs).length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨trivial, (fun _ h => by cases h), Nat.le_refl 0⟩
  | cons op rest ih =>
    have hop : IsPolLOp op := hxs op (List.mem_cons_self ..)
    have hrest : IsPolLList rest := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
    rcases ih hrest with ⟨hsort, hpol, hlen⟩
    refine ⟨bgInsertPolL_sorted hsort, bgInsertPolL_polL hop hpol, ?_⟩
    have h1 := bgInsertPolL_length_le op (bgSortPolL rest)
    simp only [bgSortPolL, List.length_cons]
    omega

/-- **Theorem 1A (`bgSortPolL_sound`)**:
    Sprint 17B Brown–Geoghegan `POL_L` sorting preserves exact `evalBShiftList` semantics
    on EVERY `CanonPoint`! -/
theorem bgSortPolL_sound {xs : List BShiftOp} (hxs : IsPolLList xs) (p : CanonPoint) :
    evalBShiftList (bgSortPolL xs) p = evalBShiftList xs p := by
  induction xs generalizing p with
  | nil => rfl
  | cons op rest ih =>
    have hop : IsPolLOp op := hxs op (List.mem_cons_self ..)
    have hrest : IsPolLList rest := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
    have hsorted_pol : IsPolLList (bgSortPolL rest) := (bgSortPolL_spec hrest).2.1
    simp only [bgSortPolL]
    rw [bgInsertPolL_sound hop hsorted_pol p, evalBShiftList_cons, ih hrest (evalBShift op p),
      evalBShiftList_cons]

/-! ### 1.3 Verified Brown–Geoghegan `POL_R` Normal-Form Sorter (Strictly Descending `m`) -/

/-- Insert a `POL_R` operator at the front of a strictly descending `POL_R` list,
    using the exact inverse Thompson-$F$ swap when `op.m < y.m` and coalescing on `op.m = y.m`. -/
def bgInsertPolR (op : BShiftOp) : List BShiftOp → List BShiftOp
  | [] => [op]
  | y :: ys =>
    if y.m < op.m then
      op :: y :: ys
    else if op.m = y.m then
      ⟨y.m, op.k + y.k⟩ :: ys
    else
      ⟨y.m + (-op.k).toNat, y.k⟩ :: bgInsertPolR op ys

/-- Brown–Geoghegan normal-form sorter for `POL_R` shift lists (`k < 0`). -/
def bgSortPolR : List BShiftOp → List BShiftOp
  | [] => []
  | op :: rest => bgInsertPolR op (bgSortPolR rest)

theorem bgInsertPolR_polR {op : BShiftOp} {xs : List BShiftOp}
    (hop : IsPolROp op) (hxs : IsPolRList xs) :
    IsPolRList (bgInsertPolR op xs) := by
  induction xs with
  | nil =>
    intro z hz
    simp only [bgInsertPolR, List.mem_singleton] at hz
    subst hz; exact hop
  | cons y ys ih =>
    have hy : IsPolROp y := hxs y (List.mem_cons_self ..)
    have hys : IsPolRList ys := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
    unfold bgInsertPolR
    split
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hmem
      · exact hop
      · exact hy
      · exact hys z hmem
    · split
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hmem
        · unfold IsPolROp at hop hy ⊢; simp only []; omega
        · exact hys z hmem
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hmem
        · exact hy
        · exact ih hys z hmem

/-- Key upper-bound propagation lemma for `bgInsertPolR`:
    if `op.m < b` and every `z ∈ xs` satisfies `z.m < b`, then every `w ∈ bgInsertPolR op xs`
    satisfies `w.m < b + (-op.k).toNat`! -/
theorem bgInsertPolR_upper_bound {op : BShiftOp} {xs : List BShiftOp} {b : Nat}
    (hb_op : op.m < b) (hb_xs : ∀ z ∈ xs, z.m < b) :
    ∀ w ∈ bgInsertPolR op xs, w.m < b + (-op.k).toNat := by
  induction xs with
  | nil =>
    intro w hw
    simp only [bgInsertPolR, List.mem_singleton] at hw
    subst hw; omega
  | cons y ys ih =>
    have hb_y : y.m < b := hb_xs y (List.mem_cons_self ..)
    have hb_ys : ∀ z ∈ ys, z.m < b := fun z hz => hb_xs z (List.mem_cons_of_mem _ hz)
    unfold bgInsertPolR
    split
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hmem
      · omega
      · omega
      · have := hb_ys w hmem; omega
    · split
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hmem
        · simp only []; omega
        · have := hb_ys w hmem; omega
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hmem
        · simp only []; omega
        · exact ih hb_ys w hmem

theorem strictlyDescM_all_lt {y : BShiftOp} {ys : List BShiftOp}
    (h : StrictlyDescM (y :: ys)) : ∀ z ∈ ys, z.m < y.m := by
  induction ys generalizing y with
  | nil => intro z hz; cases hz
  | cons w ws ih =>
    rcases h with ⟨hwy, hws⟩
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hmem
    · exact hwy
    · exact Nat.lt_trans (ih hws z hmem) hwy

theorem strictlyDescM_cons_of_all_lt {y : BShiftOp} {ys : List BShiftOp}
    (hall : ∀ z ∈ ys, z.m < y.m) (hys : StrictlyDescM ys) :
    StrictlyDescM (y :: ys) := by
  cases ys with
  | nil => trivial
  | cons w ws => exact ⟨hall w (List.mem_cons_self ..), hys⟩

theorem bgInsertPolR_sorted {op : BShiftOp} {xs : List BShiftOp}
    (hxs : StrictlyDescM xs) :
    StrictlyDescM (bgInsertPolR op xs) := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    unfold bgInsertPolR
    split
    · next hlt => exact ⟨hlt, hxs⟩
    · split
      · next _ =>
        have hall := strictlyDescM_all_lt hxs
        have hys : StrictlyDescM ys := by
          cases ys with
          | nil => trivial
          | cons _ _ => exact hxs.2
        exact strictlyDescM_cons_of_all_lt (by simpa using hall) hys
      · next hnotgt hne =>
        have hlt : op.m < y.m := by omega
        have hall_ys := strictlyDescM_all_lt hxs
        have hys : StrictlyDescM ys := by
          cases ys with
          | nil => trivial
          | cons _ _ => exact hxs.2
        have hrec_sorted := ih hys
        have hrec_lt := bgInsertPolR_upper_bound hlt hall_ys
        exact strictlyDescM_cons_of_all_lt hrec_lt hrec_sorted

theorem bgInsertPolR_length_le (op : BShiftOp) (xs : List BShiftOp) :
    (bgInsertPolR op xs).length ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [bgInsertPolR]
  | cons y ys ih =>
    unfold bgInsertPolR
    split
    · simp
    · split
      · simp
      · simp only [List.length_cons]; omega

/-- **Semantic Preservation of `bgInsertPolR`**:
    inserting `op` into any `POL_R` list preserves `evalBShiftList` on EVERY `CanonPoint`. -/
theorem bgInsertPolR_sound {op : BShiftOp} {xs : List BShiftOp}
    (hop : IsPolROp op) (hxs : IsPolRList xs) (p : CanonPoint) :
    evalBShiftList (bgInsertPolR op xs) p = evalBShiftList (op :: xs) p := by
  induction xs generalizing p with
  | nil => rfl
  | cons y ys ih =>
    have hy : IsPolROp y := hxs y (List.mem_cons_self ..)
    have hys : IsPolRList ys := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
    unfold bgInsertPolR
    split
    · rfl
    · split
      · next _ heq =>
        simp only [evalBShiftList_cons]
        rcases op with ⟨om, ok⟩
        rcases y with ⟨ym, yk⟩
        simp only [] at heq
        subst heq
        rw [bshift_coalesce]
      · next hnotgt hne =>
        have hlt : op.m < y.m := by omega
        simp only [evalBShiftList_cons]
        rw [ih hys (evalBShift ⟨y.m + (-op.k).toNat, y.k⟩ p)]
        simp only [evalBShiftList_cons]
        rcases op with ⟨om, ok⟩
        rcases y with ⟨ym, yk⟩
        simp only [IsPolROp] at hop hy
        simp only [] at hlt ⊢
        rw [← bshift_polR_swap hlt hop hy p]

/-- **Theorem 1D (`bgSortPolR_spec`)**:
    `bgSortPolR` produces a strictly descending (coalesced) `POL_R` list of length `≤ xs.length`. -/
theorem bgSortPolR_spec {xs : List BShiftOp} (hxs : IsPolRList xs) :
    StrictlyDescM (bgSortPolR xs) ∧ IsPolRList (bgSortPolR xs) ∧
    (bgSortPolR xs).length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨trivial, (fun _ h => by cases h), Nat.le_refl 0⟩
  | cons op rest ih =>
    have hop : IsPolROp op := hxs op (List.mem_cons_self ..)
    have hrest : IsPolRList rest := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
    rcases ih hrest with ⟨hsort, hpol, hlen⟩
    refine ⟨bgInsertPolR_sorted hsort, bgInsertPolR_polR hop hpol, ?_⟩
    have h1 := bgInsertPolR_length_le op (bgSortPolR rest)
    simp only [bgSortPolR, List.length_cons]
    omega

/-- **Theorem 1C (`bgSortPolR_sound`)**:
    Sprint 17B Brown–Geoghegan `POL_R` sorting preserves exact `evalBShiftList` semantics
    on EVERY `CanonPoint`! -/
theorem bgSortPolR_sound {xs : List BShiftOp} (hxs : IsPolRList xs) (p : CanonPoint) :
    evalBShiftList (bgSortPolR xs) p = evalBShiftList xs p := by
  induction xs generalizing p with
  | nil => rfl
  | cons op rest ih =>
    have hop : IsPolROp op := hxs op (List.mem_cons_self ..)
    have hrest : IsPolRList rest := fun z hz => hxs z (List.mem_cons_of_mem _ hz)
    have hsorted_pol : IsPolRList (bgSortPolR rest) := (bgSortPolR_spec hrest).2.1
    simp only [bgSortPolR]
    rw [bgInsertPolR_sound hop hsorted_pol p, evalBShiftList_cons, ih hrest (evalBShift op p),
      evalBShiftList_cons]

/-! ============================================================================
    PART 2 — Sprint 17A AG98 `Always-Move-Dup` One-Sided `POL_MIX` Gauge Invariance
    ============================================================================ -/

/-! ### 2.1 Algebraic Properties of Module 6's `evalSafeRope` Partial Bijection -/

theorem evalSafeRope_cat (a b : SafeRope) (iv : DyadicInterval) :
    evalSafeRope (.cat a b) iv = (evalSafeRope a iv).bind (evalSafeRope b) := rfl

theorem evalSafeRope_cat_assoc (a b c : SafeRope) (iv : DyadicInterval) :
    evalSafeRope (.cat (.cat a b) c) iv = evalSafeRope (.cat a (.cat b c)) iv := by
  simp only [evalSafeRope_cat]
  cases evalSafeRope a iv with
  | none => rfl
  | some mid => rfl

/-- Exact partial injectivity of `evalSafeRope`: if `evalSafeRope r iv1 = some out` and
    `evalSafeRope r iv2 = some out`, then `iv1 = iv2`. -/
theorem evalSafeRope_injective (r : SafeRope) {iv1 iv2 out : DyadicInterval}
    (h1 : evalSafeRope r iv1 = some out) (h2 : evalSafeRope r iv2 = some out) :
    iv1 = iv2 := by
  have hr1 := (evalSafeRope_rev_iff r iv1 out).mp h1
  have hr2 := (evalSafeRope_rev_iff r iv2 out).mp h2
  rw [hr1] at hr2
  exact Option.some.inj hr2

/-- Exact two-sided interval-equality invariance across ANY arbitrary `POL_MIX` `SafeRope` `w`:
    moving `ia` forward (`ia' = eval w ia`) and comparing with `ib` is IDENTICAL to
    moving `ib` backward (`ib' = eval (revSafe w) ib`) and comparing with `ia`! -/
theorem gauge_interval_eq_iff (w : SafeRope) {ia ia' ib ib' : DyadicInterval}
    (ha : evalSafeRope w ia = some ia')
    (hb : evalSafeRope (revSafe w) ib = some ib') :
    ia' = ib ↔ ia = ib' := by
  rw [revSafe_sound] at hb
  have hb_fwd : evalSafeRope w ib' = some ib := (evalSafeRope_rev_iff w ib' ib).mpr hb
  constructor
  · intro heq
    subst heq
    exact evalSafeRope_injective w ha hb_fwd
  · intro heq
    subst heq
    rw [ha] at hb_fwd
    exact Option.some.inj hb_fwd

/-- Forward gauge-transport invariance for arbitrary queries `q`:
    if `evalSafeRope w q = some q'` and `evalSafeRope w ia = some ia'`, then
    `q' = ia' ↔ q = ia` (and `q' = ib ↔ q = ib'`). -/
theorem forward_gauge_query_iff (w : SafeRope) {q q' ia ia' ib ib' : DyadicInterval}
    (hq : evalSafeRope w q = some q')
    (ha : evalSafeRope w ia = some ia')
    (hb : evalSafeRope (revSafe w) ib = some ib') :
    (q' = ia' ↔ q = ia) ∧ (q' = ib ↔ q = ib') := by
  refine ⟨?_, gauge_interval_eq_iff w hq hb⟩
  constructor
  · intro heq
    rw [heq] at hq
    exact evalSafeRope_injective w hq ha
  · intro heq
    subst heq
    rw [hq] at ha
    exact Option.some.inj ha

/-! ### 2.2 Two-Sided vs One-Sided `Always-Move-Dup` Wiring Models -/

/-- A 4-wire cross-connection matrix `(w11, w12, w21, w22)` between two external ports
    `A.1, A.2` on the positive side and `B.1, B.2` on the negative side. -/
structure CrossWires where
  w11 : SafeRope
  w12 : SafeRope
  w21 : SafeRope
  w22 : SafeRope
  deriving Repr, DecidableEq

/-- Exact pointwise semantic equivalence of two 4-wire cross-connection matrices
    on EVERY `DyadicInterval`. -/
def CrossWires.Equiv (c1 c2 : CrossWires) : Prop :=
  ∀ iv : DyadicInterval,
    evalSafeRope c1.w11 iv = evalSafeRope c2.w11 iv ∧
    evalSafeRope c1.w12 iv = evalSafeRope c2.w12 iv ∧
    evalSafeRope c1.w21 iv = evalSafeRope c2.w21 iv ∧
    evalSafeRope c1.w22 iv = evalSafeRope c2.w22 iv

/-- Standard two-sided v1 transport (`w_ext_a = Id`, `w_ext_b = Id`, `w_inner = w`):
    copies the arbitrary `POL_MIX` rope `w` onto all 4 inner wires. -/
def twoSidedCrossWires (wa1 wa2 wb1 wb2 w : SafeRope) : CrossWires :=
  { w11 := .cat wa1 (.cat w wb1)
    w12 := .cat wa1 (.cat w wb2)
    w21 := .cat wa2 (.cat w wb1)
    w22 := .cat wa2 (.cat w wb2) }

/-- Sprint 17A `Always-Move-Dup` forward one-sided transport (`DupPos >< {DupNeg, App}`):
    gauge-shifts `DupPos` forward across `w`, placing `w` on `A`'s 2 external wires and
    `SafeRope.id` on all 4 inner wires and `B`'s external wires! -/
def alwaysMoveDupFwdCrossWires (wa1 wa2 wb1 wb2 w : SafeRope) : CrossWires :=
  { w11 := .cat (.cat wa1 w) (.cat .id wb1)
    w12 := .cat (.cat wa1 w) (.cat .id wb2)
    w21 := .cat (.cat wa2 w) (.cat .id wb1)
    w22 := .cat (.cat wa2 w) (.cat .id wb2) }

/-- Sprint 17A `Always-Move-Dup` backward one-sided transport (`{Lam, Lapp} >< DupNeg`):
    gauge-shifts `DupNeg` backward across `w`, keeping `Lam`/`Lapp` stationary with
    `SafeRope.id` on all 4 inner wires and placing `w` on `B`'s 2 external wires! -/
def alwaysMoveDupBwdCrossWires (wa1 wa2 wb1 wb2 w : SafeRope) : CrossWires :=
  { w11 := .cat wa1 (.cat .id (.cat w wb1))
    w12 := .cat wa1 (.cat .id (.cat w wb2))
    w21 := .cat wa2 (.cat .id (.cat w wb1))
    w22 := .cat wa2 (.cat .id (.cat w wb2)) }

theorem evalSafeRope_cat_fwd_wire (wa w wb : SafeRope) (iv : DyadicInterval) :
    evalSafeRope (.cat (.cat wa w) (.cat .id wb)) iv = evalSafeRope (.cat wa (.cat w wb)) iv := by
  rw [evalSafeRope_cat_assoc]
  simp only [evalSafeRope_cat]
  cases evalSafeRope wa iv with
  | none => rfl
  | some m =>
    simp only [Option.bind_some, evalSafeRope_cat]
    cases evalSafeRope w m <;> rfl

theorem evalSafeRope_cat_bwd_wire (wa w wb : SafeRope) (iv : DyadicInterval) :
    evalSafeRope (.cat wa (.cat .id (.cat w wb))) iv = evalSafeRope (.cat wa (.cat w wb)) iv := by
  simp only [evalSafeRope_cat]
  cases evalSafeRope wa iv <;> rfl

/-- **Theorem 2A (`alwaysMoveDup_dup_ann_sound`)**:
    On `DupPos >< DupNeg` annihilation (`ia' = ib`), one-sided forward transport
    (`cat (cat wa_k w) (cat .id wb_k)`) agrees with two-sided annihilation
    (`cat wa_k (cat w wb_k)`) on EVERY `DyadicInterval`, AND triggers under the
    EXACT same condition as two-sided comparison (`ia' = ib ↔ ia = ib'`)! -/
theorem alwaysMoveDup_dup_ann_sound (wa1 wa2 wb1 wb2 w : SafeRope)
    {ia ia' ib ib' : DyadicInterval}
    (ha : evalSafeRope w ia = some ia')
    (hb : evalSafeRope (revSafe w) ib = some ib') :
    (ia' = ib ↔ ia = ib') ∧
    (∀ iv : DyadicInterval,
      evalSafeRope (.cat (.cat wa1 w) (.cat .id wb1)) iv =
        evalSafeRope (.cat wa1 (.cat w wb1)) iv ∧
      evalSafeRope (.cat (.cat wa2 w) (.cat .id wb2)) iv =
        evalSafeRope (.cat wa2 (.cat w wb2)) iv) := by
  refine ⟨gauge_interval_eq_iff w ha hb, fun iv =>
    ⟨evalSafeRope_cat_fwd_wire wa1 w wb1 iv, evalSafeRope_cat_fwd_wire wa2 w wb2 iv⟩⟩

/-- **Theorem 2B (`alwaysMoveDup_dup_comm_sound`)**:
    On `DupPos >< DupNeg` commutation (`ia' ≠ ib`) across ANY arbitrary `POL_MIX` rope `w`,
    one-sided `Always-Move-Dup` forward transport (1 forward eval, 0 `rev` evals,
    `SafeRope.id` on all 4 inner wires) is EXACTLY equivalent to two-sided transport:
    1. Exact commutation condition equivalence (`ia' ≠ ib ↔ ia ≠ ib'`),
    2. Exact 4-wire end-to-end `evalSafeRope` equivalence on EVERY `DyadicInterval`,
    3. Exact gauge-transported interval matching for any query transported across `w`. -/
theorem alwaysMoveDup_dup_comm_sound (wa1 wa2 wb1 wb2 w : SafeRope)
    {ia ia' ib ib' : DyadicInterval}
    (ha : evalSafeRope w ia = some ia')
    (hb : evalSafeRope (revSafe w) ib = some ib') :
    (ia' ≠ ib ↔ ia ≠ ib') ∧
    CrossWires.Equiv (alwaysMoveDupFwdCrossWires wa1 wa2 wb1 wb2 w)
                     (twoSidedCrossWires wa1 wa2 wb1 wb2 w) ∧
    (∀ q q' : DyadicInterval, evalSafeRope w q = some q' →
      (q' = ia' ↔ q = ia) ∧ (q' = ib ↔ q = ib')) := by
  refine ⟨not_congr (gauge_interval_eq_iff w ha hb), ?_, ?_⟩
  · intro iv
    simp only [alwaysMoveDupFwdCrossWires, twoSidedCrossWires]
    exact ⟨evalSafeRope_cat_fwd_wire wa1 w wb1 iv,
           evalSafeRope_cat_fwd_wire wa1 w wb2 iv,
           evalSafeRope_cat_fwd_wire wa2 w wb1 iv,
           evalSafeRope_cat_fwd_wire wa2 w wb2 iv⟩
  · intro q q' hq
    exact forward_gauge_query_iff w hq ha hb

/-- **Theorem 2C (`alwaysMoveDup_dupPos_app_sound`)**:
    On `DupPos >< App` across ANY `POL_MIX` rope `w`, moving ONLY `DupPos` forward
    (`ja = evalSafeRope w ia = some ia'`, leaving `App` stationary at `ib` with
    `SafeRope.id` on all 4 inner wires) preserves all 4 end-to-end wires AND exact
    gauge equivalence without ever evaluating `revSafe w` on `App`! -/
theorem alwaysMoveDup_dupPos_app_sound (wa1 wa2 wb1 wb2 w : SafeRope)
    {ia ia' : DyadicInterval}
    (ha : evalSafeRope w ia = some ia') :
    CrossWires.Equiv (alwaysMoveDupFwdCrossWires wa1 wa2 wb1 wb2 w)
                     (twoSidedCrossWires wa1 wa2 wb1 wb2 w) ∧
    (∀ q q' : DyadicInterval, evalSafeRope w q = some q' → (q' = ia' ↔ q = ia)) := by
  refine ⟨?_, ?_⟩
  · intro iv
    simp only [alwaysMoveDupFwdCrossWires, twoSidedCrossWires]
    exact ⟨evalSafeRope_cat_fwd_wire wa1 w wb1 iv,
           evalSafeRope_cat_fwd_wire wa1 w wb2 iv,
           evalSafeRope_cat_fwd_wire wa2 w wb1 iv,
           evalSafeRope_cat_fwd_wire wa2 w wb2 iv⟩
  · intro q q' hq
    constructor
    · intro heq; rw [heq] at hq; exact evalSafeRope_injective w hq ha
    · intro heq; subst heq; rw [hq] at ha; exact Option.some.inj ha

/-- **Theorem 2D (`alwaysMoveDup_lam_dupNeg_sound`)**:
    On `{Lam, Lapp} >< DupNeg` across ANY `POL_MIX` rope `w`, moving ONLY `DupNeg` backward
    (`jb = evalSafeRope (revSafe w) ib = some ib'`, keeping `Lam`/`Lapp` stationary at `ia`
    with pure integer interval and `SafeRope.id` on all 4 inner wires) preserves all 4
    end-to-end wires AND exact backward gauge-transported interval matching! -/
theorem alwaysMoveDup_lam_dupNeg_sound (wa1 wa2 wb1 wb2 w : SafeRope)
    {ib ib' : DyadicInterval}
    (hb : evalSafeRope (revSafe w) ib = some ib') :
    CrossWires.Equiv (alwaysMoveDupBwdCrossWires wa1 wa2 wb1 wb2 w)
                     (twoSidedCrossWires wa1 wa2 wb1 wb2 w) ∧
    (∀ qb qa : DyadicInterval, evalSafeRope (revSafe w) qb = some qa →
      (qa = ib' ↔ qb = ib)) := by
  refine ⟨?_, ?_⟩
  · intro iv
    simp only [alwaysMoveDupBwdCrossWires, twoSidedCrossWires]
    exact ⟨evalSafeRope_cat_bwd_wire wa1 w wb1 iv,
           evalSafeRope_cat_bwd_wire wa1 w wb2 iv,
           evalSafeRope_cat_bwd_wire wa2 w wb1 iv,
           evalSafeRope_cat_bwd_wire wa2 w wb2 iv⟩
  · intro qb qa hq
    constructor
    · intro heq
      rw [heq] at hq
      exact evalSafeRope_injective (revSafe w) hq hb
    · intro heq
      subst heq
      rw [hq] at hb
      exact Option.some.inj hb

/-- **Theorem 2E (`closed_I_fusion_sound`)**:
    Sprint 17A Closed `I`-combinator fusion (`lam.1 --Id-- lam.2` meeting `dupNeg` across
    ANY `POL_MIX` rope `w`): the intermediate `dupPos >< dupNeg` wire
    `cat (cat (revSafe w) .id) w` acts as the exact identity on every interval in the
    domain of `revSafe w`, justifying 1-step fusion with zero `dup` allocations and zero evals! -/
theorem closed_I_fusion_sound (w : SafeRope) {iv iv' : DyadicInterval}
    (h : evalSafeRope (revSafe w) iv = some iv') :
    evalSafeRope (.cat (.cat (revSafe w) .id) w) iv = some iv := by
  rw [evalSafeRope_cat_assoc]
  simp only [evalSafeRope_cat]
  rw [h, Option.bind_some, evalSafeRope_id_cat]
  rw [revSafe_sound] at h
  exact (evalSafeRope_rev_iff w iv' iv).mpr h

/-! ============================================================================
    PART 3 — Sprint 17E 1-Bit `solo` `dupNeg`-`eraNeg` Shortcut Soundness & Necessity
    ============================================================================ -/

/-! ### 3.1 Abstract Polarized `DupSoloState` & 1-Bit `solo` Invariant Preservation -/

/-- A tracked `dupNeg` cell carrying its origin/interval ID and 1-bit `solo` flag. -/
structure DupNegCell where
  orig : Nat
  solo : Bool
  deriving Repr, DecidableEq

/-- Abstract state of active `dupNeg` cells and matching `dupPos` multiplicity per origin. -/
structure DupSoloState where
  dupNegs : List DupNegCell
  dupPosCount : Nat → Nat

/-- **Sprint 17E 1-Bit `solo` Invariant**:
    whenever a `dupNeg` cell has `solo = true`, there are ZERO matching `dupPos` cells
    of the same origin anywhere in the net (`dupPosCount d.orig = 0`). -/
def SoloInvariant (st : DupSoloState) : Prop :=
  ∀ d ∈ st.dupNegs, d.solo = true → st.dupPosCount d.orig = 0

/-- Initial empty net state. -/
def DupSoloState.empty : DupSoloState :=
  { dupNegs := [], dupPosCount := fun _ => 0 }

theorem soloInvariant_empty : SoloInvariant DupSoloState.empty := by
  intro d hd; cases hd

/-- Compiling a fresh `dupNeg` at an origin `o` with no existing `dupPos` sets `solo = true`. -/
def stepCompileDupNeg (st : DupSoloState) (o : Nat) : DupSoloState :=
  { dupNegs := ⟨o, true⟩ :: st.dupNegs
    dupPosCount := st.dupPosCount }

theorem soloInvariant_compileDupNeg {st : DupSoloState} {o : Nat}
    (hinv : SoloInvariant st) (hzero : st.dupPosCount o = 0) :
    SoloInvariant (stepCompileDupNeg st o) := by
  intro d hd hsolo
  simp only [stepCompileDupNeg, List.mem_cons] at hd ⊢
  rcases hd with rfl | hmem
  · exact hzero
  · exact hinv d hmem hsolo

/-- `dup_comm`: `dupPos(oPos) >< dupNeg(d)` with `oPos ≠ d.orig`.
    Duplicates `dupPos(oPos)` (count `oPos` increases by 1) and replaces `d` with two
    `dupNeg` clones preserving `d.solo`! -/
def stepDupComm (st : DupSoloState) (oPos : Nat) (d : DupNegCell)
    (rest : List DupNegCell) : DupSoloState :=
  { dupNegs := d :: d :: rest
    dupPosCount := fun o => if o = oPos then st.dupPosCount o + 1 else st.dupPosCount o }

theorem soloInvariant_dupComm {st : DupSoloState} {oPos : Nat} {d : DupNegCell}
    {rest : List DupNegCell}
    (hinv : SoloInvariant st)
    (hpos_exists : 1 ≤ st.dupPosCount oPos)
    (hmem_d : d ∈ st.dupNegs)
    (hsub_rest : ∀ x ∈ rest, x ∈ st.dupNegs)
    (hne : oPos ≠ d.orig) :
    SoloInvariant (stepDupComm st oPos d rest) := by
  intro x hx hsolo
  simp only [stepDupComm, List.mem_cons] at hx ⊢
  rcases hx with rfl | rfl | hmem
  · have hne' : x.orig ≠ oPos := Ne.symm hne
    simp only [hne', ↓reduceIte]
    exact hinv x hmem_d hsolo
  · have hne' : x.orig ≠ oPos := Ne.symm hne
    simp only [hne', ↓reduceIte]
    exact hinv x hmem_d hsolo
  · have hzero := hinv x (hsub_rest x hmem) hsolo
    by_cases heq : x.orig = oPos
    · rw [heq] at hzero; omega
    · simp only [heq, ↓reduceIte]; exact hzero

/-- `lapp >< dupNeg(d)`: produces 2 `dupNeg` clones with the same `orig` and `solo`,
    creating ZERO `dupPos` cells. -/
def stepLappDupNeg (st : DupSoloState) (d : DupNegCell)
    (rest : List DupNegCell) : DupSoloState :=
  { dupNegs := d :: d :: rest
    dupPosCount := st.dupPosCount }

theorem soloInvariant_lappDupNeg {st : DupSoloState} {d : DupNegCell}
    {rest : List DupNegCell}
    (hinv : SoloInvariant st)
    (hmem_d : d ∈ st.dupNegs)
    (hsub_rest : ∀ x ∈ rest, x ∈ st.dupNegs) :
    SoloInvariant (stepLappDupNeg st d rest) := by
  intro x hx hsolo
  simp only [stepLappDupNeg, List.mem_cons] at hx ⊢
  rcases hx with rfl | rfl | hmem
  · exact hinv x hmem_d hsolo
  · exact hinv x hmem_d hsolo
  · exact hinv x (hsub_rest x hmem) hsolo

/-- `nfrcPos >< dupNeg(d)`: transparent rule preserving `d` (same `orig` and `solo`),
    creating ZERO `dupPos` cells. -/
def stepNfrcPosDupNeg (st : DupSoloState) (d : DupNegCell)
    (rest : List DupNegCell) : DupSoloState :=
  { dupNegs := d :: rest
    dupPosCount := st.dupPosCount }

theorem soloInvariant_nfrcPosDupNeg {st : DupSoloState} {d : DupNegCell}
    {rest : List DupNegCell}
    (hinv : SoloInvariant st)
    (hmem_d : d ∈ st.dupNegs)
    (hsub_rest : ∀ x ∈ rest, x ∈ st.dupNegs) :
    SoloInvariant (stepNfrcPosDupNeg st d rest) := by
  intro x hx hsolo
  simp only [stepNfrcPosDupNeg, List.mem_cons] at hx ⊢
  rcases hx with rfl | hmem
  · exact hinv x hmem_d hsolo
  · exact hinv x (hsub_rest x hmem) hsolo

/-- `DynClone`: atomically clones a closed 1-port subgraph `comp` whose `dupNeg`s are
    `compDups`, remapping every cloned origin via an injective `remap` disjoint from all
    existing origins in `st` (preserving `solo` on every cloned `dupNeg`!). -/
def stepDynClone (st : DupSoloState) (compDups : List DupNegCell)
    (remap : Nat → Nat) (compPosCount : Nat → Nat) : DupSoloState :=
  { dupNegs := compDups.map (fun c => ⟨remap c.orig, c.solo⟩) ++ st.dupNegs
    dupPosCount := fun o =>
      st.dupPosCount o + compPosCount o }

theorem soloInvariant_dynClone {st : DupSoloState} {compDups : List DupNegCell}
    {remap : Nat → Nat} {compPosCount : Nat → Nat}
    (hinv : SoloInvariant st)
    (hfresh_st : ∀ c ∈ compDups, st.dupPosCount (remap c.orig) = 0)
    (hfresh_comp : ∀ d ∈ st.dupNegs, d.solo = true → compPosCount d.orig = 0)
    (hcomp_solo : ∀ c ∈ compDups, c.solo = true → compPosCount (remap c.orig) = 0) :
    SoloInvariant (stepDynClone st compDups remap compPosCount) := by
  intro x hx hsolo
  simp only [stepDynClone, List.mem_append, List.mem_map] at hx ⊢
  rcases hx with ⟨c, hc, rfl⟩ | hmem
  · simp only [] at hsolo ⊢
    have h1 := hfresh_st c hc
    have h2 := hcomp_solo c hc hsolo
    omega
  · have h1 := hinv x hmem hsolo
    have h2 := hfresh_comp x hmem hsolo
    omega

/-- `lam >< dupNeg(d)`: creates a matching `dupPos(d.orig)` (`dupPosCount d.orig + 1`)
    and a body `dupNeg` with `solo := false`, safely clearing `solo` on origin `d.orig`. -/
def stepLamDupNeg (st : DupSoloState) (d : DupNegCell)
    (rest : List DupNegCell) : DupSoloState :=
  { dupNegs := ⟨d.orig, false⟩ ::
      rest.map (fun x => if x.orig = d.orig then ⟨x.orig, false⟩ else x)
    dupPosCount := fun o => if o = d.orig then st.dupPosCount o + 1 else st.dupPosCount o }

theorem soloInvariant_lamDupNeg {st : DupSoloState} {d : DupNegCell}
    {rest : List DupNegCell}
    (hinv : SoloInvariant st)
    (hsub_rest : ∀ x ∈ rest, x ∈ st.dupNegs) :
    SoloInvariant (stepLamDupNeg st d rest) := by
  intro x hx hsolo
  simp only [stepLamDupNeg, List.mem_cons, List.mem_map] at hx ⊢
  rcases hx with rfl | ⟨y, hy, rfl⟩
  · cases hsolo
  · by_cases heq : y.orig = d.orig
    · simp only [heq, ↓reduceIte] at hsolo
      cases hsolo
    · simp only [heq, ↓reduceIte] at hsolo ⊢
      exact hinv y (hsub_rest y hy) hsolo

/-- `dupPos(oPos) >< app`: requires an existing `dupPos(oPos)` (`1 ≤ dupPosCount oPos`),
    creates a second `dupPos(oPos)` and a fresh `dupNeg(oPos)` with **`solo := false`**!
    Preserves `SoloInvariant` WITHOUT modifying any existing `dupNeg`! -/
def stepDupPosApp (st : DupSoloState) (oPos : Nat) : DupSoloState :=
  { dupNegs := ⟨oPos, false⟩ :: st.dupNegs
    dupPosCount := fun o => if o = oPos then st.dupPosCount o + 1 else st.dupPosCount o }

theorem soloInvariant_dupPosApp {st : DupSoloState} {oPos : Nat}
    (hinv : SoloInvariant st)
    (hpos_exists : 1 ≤ st.dupPosCount oPos) :
    SoloInvariant (stepDupPosApp st oPos) := by
  intro x hx hsolo
  simp only [stepDupPosApp, List.mem_cons] at hx ⊢
  rcases hx with rfl | hmem
  · cases hsolo
  · have hzero := hinv x hmem hsolo
    by_cases heq : x.orig = oPos
    · rw [heq] at hzero; omega
    · simp only [heq, ↓reduceIte]; exact hzero

/-! ### 3.2 Concrete Polarized Positive-Term Semantics & Exact `solo` Shortcut Soundness -/

/-- Positive subgraph arriving at `dupNeg.0`, carrying arbitrary `POL_MIX` `SafeRope`s
    on leaves and positive fan cells `dupPos orig v1 v2`. -/
inductive PosTerm where
  | atom (tag : Nat) (w : SafeRope) (iv : DyadicInterval)
  | node (tag : Nat) (l r : PosTerm)
  | dupPos (orig : Nat) (v1 v2 : PosTerm)
  deriving Repr, DecidableEq

/-- Push an arbitrary `POL_MIX` `SafeRope` `w` onto all external leaf wires of `v`. -/
def pushRope (w : SafeRope) : PosTerm → PosTerm
  | .atom t w0 iv => .atom t (.cat w0 w) iv
  | .node t l r => .node t (pushRope w l) (pushRope w r)
  | .dupPos o v1 v2 => .dupPos o (pushRope w v1) (pushRope w v2)

/-- Exact observational equivalence on `PosTerm`: matching structure and identical
    `evalSafeRope` semantics on every atom! -/
def PosTerm.Equiv : PosTerm → PosTerm → Prop
  | .atom t1 w1 iv1, .atom t2 w2 iv2 => t1 = t2 ∧ evalSafeRope w1 iv1 = evalSafeRope w2 iv2
  | .node t1 l1 r1, .node t2 l2 r2 => t1 = t2 ∧ l1.Equiv l2 ∧ r1.Equiv r2
  | .dupPos o1 a1 b1, .dupPos o2 a2 b2 => o1 = o2 ∧ a1.Equiv a2 ∧ b1.Equiv b2
  | _, _ => False

theorem PosTerm.Equiv.refl (v : PosTerm) : v.Equiv v := by
  induction v with
  | atom t w iv => exact ⟨rfl, rfl⟩
  | node t l r ihl ihr => exact ⟨rfl, ihl, ihr⟩
  | dupPos o v1 v2 ih1 ih2 => exact ⟨rfl, ih1, ih2⟩

theorem pushRope_congr {w1 w2 : SafeRope}
    (hw : ∀ iv : DyadicInterval, evalSafeRope w1 iv = evalSafeRope w2 iv)
    (v : PosTerm) :
    (pushRope w1 v).Equiv (pushRope w2 v) := by
  induction v with
  | atom t w0 iv =>
    refine ⟨rfl, ?_⟩
    simp only [evalSafeRope_cat]
    cases evalSafeRope w0 iv with
    | none => rfl
    | some mid => exact hw mid
  | node t l r ihl ihr => exact ⟨rfl, ihl, ihr⟩
  | dupPos o v1 v2 ih1 ih2 => exact ⟨rfl, ih1, ih2⟩

/-- Number of matching `dupPos` cells with origin `orig` inside a `PosTerm`. -/
def countDupPos (orig : Nat) : PosTerm → Nat
  | .atom _ _ _ => 0
  | .node _ l r => countDupPos orig l + countDupPos orig r
  | .dupPos o v1 v2 => (if o = orig then 1 else 0) + countDupPos orig v1 + countDupPos orig v2

/-- Exact reduction of `dupNeg(orig)` meeting `v : PosTerm` across arbitrary `POL_MIX`
    principal wire `w0` and auxiliary wires `w1, w2`, returning `(outPort1, outPort2)`:
    - On `dupPos o v1 v2` with `o = orig`: **annihilates**, sending `v1` to port 1 and
      `v2` to port 2!
    - On `dupPos o v1 v2` with `o ≠ orig`: **commutes** into both branches!
    - On `atom` / `node`: **duplicates** into both ports! -/
def evalDupNeg (orig : Nat) (w0 w1 w2 : SafeRope) : PosTerm → PosTerm × PosTerm
  | .atom t wa iv =>
    (.atom t (.cat wa (.cat w0 w1)) iv, .atom t (.cat wa (.cat w0 w2)) iv)
  | .node t l r =>
    let (l1, l2) := evalDupNeg orig w0 w1 w2 l
    let (r1, r2) := evalDupNeg orig w0 w1 w2 r
    (.node t l1 r1, .node t l2 r2)
  | .dupPos o v1 v2 =>
    if o = orig then
      (pushRope (.cat w0 w1) v1, pushRope (.cat w0 w2) v2)
    else
      let (a1, a2) := evalDupNeg orig w0 w1 w2 v1
      let (b1, b2) := evalDupNeg orig w0 w1 w2 v2
      (.dupPos o a1 b1, .dupPos o a2 b2)

/-- **Theorem 3A (`solo_shortcut_sound_both_ports`)**:
    When `countDupPos orig v = 0` (guaranteed by `solo = true` under `SoloInvariant`),
    for ANY arbitrary `POL_MIX` ropes `w0, w1, w2 : SafeRope`, `evalDupNeg` outputs
    EXACTLY `(pushRope (.cat w0 w1) v, pushRope (.cat w0 w2) v)`! -/
theorem solo_shortcut_sound_both_ports (orig : Nat) (w0 w1 w2 : SafeRope) (v : PosTerm)
    (hzero : countDupPos orig v = 0) :
    evalDupNeg orig w0 w1 w2 v =
      (pushRope (.cat w0 w1) v, pushRope (.cat w0 w2) v) := by
  induction v with
  | atom t wa iv => rfl
  | node t l r ihl ihr =>
    simp only [countDupPos] at hzero
    have hl : countDupPos orig l = 0 := by omega
    have hr : countDupPos orig r = 0 := by omega
    simp only [evalDupNeg, pushRope, ihl hl, ihr hr]
  | dupPos o v1 v2 ih1 ih2 =>
    simp only [countDupPos] at hzero
    have hne : o ≠ orig := by
      intro heq
      rw [if_pos heq] at hzero
      omega
    have h1 : countDupPos orig v1 = 0 := by
      rw [if_neg hne] at hzero; omega
    have h2 : countDupPos orig v2 = 0 := by
      rw [if_neg hne] at hzero; omega
    simp only [evalDupNeg, hne, ↓reduceIte, pushRope, ih1 h1, ih2 h2]

/-- **Theorem 3B (`solo_shortcut_sound_port1`)**:
    When port 2 of `dupNeg` is connected to `eraNeg` and `solo = true`
    (`countDupPos orig v = 0`), short-circuiting `dupNeg` directly to port 1 via
    `cat w0 w1` yields EXACT structural & observational equivalence for ANY `POL_MIX`
    ropes `w0, w1, w2`! -/
theorem solo_shortcut_sound_port1 (orig : Nat) (w0 w1 w2 : SafeRope) (v : PosTerm)
    (hzero : countDupPos orig v = 0) :
    (evalDupNeg orig w0 w1 w2 v).1 = pushRope (.cat w0 w1) v := by
  rw [solo_shortcut_sound_both_ports orig w0 w1 w2 v hzero]

/-- **Theorem 3C (`solo_shortcut_sound_port2`)**:
    Symmetric soundness when port 1 of `dupNeg` is connected to `eraNeg` and `solo = true`:
    short-circuiting `dupNeg` directly to port 2 via `cat w0 w2` yields EXACT equivalence! -/
theorem solo_shortcut_sound_port2 (orig : Nat) (w0 w1 w2 : SafeRope) (v : PosTerm)
    (hzero : countDupPos orig v = 0) :
    (evalDupNeg orig w0 w1 w2 v).2 = pushRope (.cat w0 w2) v := by
  rw [solo_shortcut_sound_both_ports orig w0 w1 w2 v hzero]

theorem evalSafeRope_revSafe_revSafe (w : SafeRope) (iv : DyadicInterval) :
    evalSafeRope (revSafe (revSafe w)) iv = evalSafeRope w iv := by
  cases h : evalSafeRope w iv with
  | none =>
    cases h2 : evalSafeRope (revSafe (revSafe w)) iv with
    | none => rfl
    | some out =>
      rw [revSafe_sound] at h2
      have h1 := (evalSafeRope_rev_iff (revSafe w) out iv).mpr h2
      rw [revSafe_sound] at h1
      have h0 := (evalSafeRope_rev_iff w iv out).mpr h1
      rw [h] at h0; cases h0
  | some out =>
    have h1 := (evalSafeRope_rev_iff w iv out).mp h
    rw [← revSafe_sound] at h1
    have h2 := (evalSafeRope_rev_iff (revSafe w) out iv).mp h1
    rwa [← revSafe_sound] at h2

/-- **Theorem 3D (`solo_shortcut_rev_wire_equiv`)**:
    Matches `test_accelerators.py` line 900 (`link(ep0, epk, cat(rev(w0_dup), wk))`):
    storing the principal wire as `w0_dup = revSafe w0` at `dupNeg.0`, the spliced
    shortcut wire `cat (revSafe w0_dup) w_keep` is observationally equivalent to the
    exact `evalDupNeg` output on EVERY `POL_MIX` rope `w0`! -/
theorem solo_shortcut_rev_wire_equiv (orig : Nat) (w0 w1 w2 : SafeRope) (v : PosTerm)
    (hzero : countDupPos orig v = 0) :
    (evalDupNeg orig w0 w1 w2 v).1.Equiv (pushRope (.cat (revSafe (revSafe w0)) w1) v) := by
  rw [solo_shortcut_sound_port1 orig w0 w1 w2 v hzero]
  apply pushRope_congr
  intro iv
  simp only [evalSafeRope_cat, evalSafeRope_revSafe_revSafe]

/-! ### 3.3 Necessity Counterexample (`unsound_without_solo`) -/

/-- Simple readback collecting all surviving observable atom tags in a `PosTerm`. -/
def readbackTags : PosTerm → List Nat
  | .atom t _ _ => [t]
  | .node _ l r => readbackTags l ++ readbackTags r
  | .dupPos _ v1 v2 => readbackTags v1 ++ readbackTags v2

/-- Explicit counterexample net: a matching `dupPos 0` carrying two distinct branches
    (`atom 1` and `atom 2`), with `countDupPos 0 counterexampleNet = 1` (`solo = false`). -/
def soloCounterexampleNet : PosTerm :=
  .dupPos 0 (.atom 1 .id (0, [])) (.atom 2 .id (0, []))

/-- **Theorem 3E (`unsound_without_solo`)**:
    On `soloCounterexampleNet` (where `countDupPos 0 = 1`, so `solo = false`):
    1. Exact interaction (`dupPos 0 >< dupNeg 0` annihilation with `eraNeg` on port 2)
       erases branch 2 (`atom 2`) and reads back `[1]`;
    2. Blind `dupNeg`-`eraNeg` shortcutting (ignoring `solo`) leaves `dupPos 0` un-annihilated,
       failing to erase branch 2 and reading back `[1, 2] ≠ [1]`;
    3. Both observational equivalence (`PosTerm.Equiv`) AND `readbackTags` strictly diverge
       (on BOTH port 1 and port 2)! -/
theorem unsound_without_solo :
    countDupPos 0 soloCounterexampleNet = 1 ∧
    readbackTags (evalDupNeg 0 .id .id .id soloCounterexampleNet).1 = [1] ∧
    readbackTags (evalDupNeg 0 .id .id .id soloCounterexampleNet).2 = [2] ∧
    readbackTags (pushRope (.cat .id .id) soloCounterexampleNet) = [1, 2] ∧
    ¬ (evalDupNeg 0 .id .id .id soloCounterexampleNet).1.Equiv
        (pushRope (.cat .id .id) soloCounterexampleNet) ∧
    ¬ (evalDupNeg 0 .id .id .id soloCounterexampleNet).2.Equiv
        (pushRope (.cat .id .id) soloCounterexampleNet) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    (simp [soloCounterexampleNet, evalDupNeg, pushRope, PosTerm.Equiv])

end S8S10.EngineOptsSoundness
