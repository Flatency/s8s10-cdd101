/-!
# Unified SafeRope Soundness (Candidate E1/E2 / Prototype 6 Formalization)

Self-contained, zero-`sorry`, zero-custom-axiom Lean 4.24.0 formalization of the
4-constructor Unified Single-Tier `SafeRope` algebra from `unified_safe_rope.py` (E1)
and `gc_local_safe_rope.py` (E2), eliminating the Fast-Path / Heavy-Path split completely.

## Exact 4-Kind Unified AST
```lean
inductive SafeRope where
  | id
  | shift (op : ShiftOp)
  | cat (l r : SafeRope)
  | rev (child : SafeRope)
```

## Main Machine-Checked Theorems (Zero `sorry`, Zero Custom Axioms)
1. **`bbox_valid` & `bbox_sound`**:
   For EVERY `r : SafeRope` and EVERY `DyadicInterval (s, bs)`:
   - `belowLo (bbox r).lo s → evalSafeRope r (s, bs) = some (s, bs)`
   - `(bbox r).ts ≤ (s : Int) → evalSafeRope r (s, bs) = some (((s : Int) + (bbox r).sh).toNat, bs)`
2. **`revSafe_sound` & `revSafe_inv_sound`**:
   Exact partial-inverse cancellation:
   `evalSafeRope r iv = some iv' → evalSafeRope (.cat r (revSafe r)) iv = some iv`
   (plus symmetric `evalSafeRope (.cat (revSafe r) r) iv = some iv` and `bbox_revSafe`).
3. **Inline Peephole Soundness**:
   - `inline_branchA_sound` (positive comonad 3-cell collapse, push & pull orientations)
   - `inline_guarded_branchB_sound` (**12B-guarded BOHM Branch B** `lo_lo ≤ n + 1 ∧ lo_up ≤ m + 1 + i`,
     push & pull orientations)
   - `inline_disjoint_headon_sound` (disjoint head-on commute & cancel for ALL `DyadicInterval`s,
     plus `disjoint_headon_nontight_counterexample` proving the necessity of the non-tight guard
     `lo_pull ≤ lo_push + delta_pull` discovered during formalization!)
4. **`catSafe_valid` & `catSafe_sound`**:
   Full validity preservation and semantic soundness of unified `catSafe` (combining `id`,
   `R · rev(R) = id`, `revSafe` mirror cancel, opposite-dir shift cancel, disjoint head-on
   commute, inline Branch A, and inline 12B-guarded Branch B).
5. **`allSafe_fast_eval_eq` & `allSafe_evalChain_eq`**:
   Whenever `r.allSafe = true` (and push-oriented), fast integer-only push evaluation
   (`evalFastSafeRope` and `evalChain`) agrees EXACTLY with full dyadic `evalSafeRope`
   on every legal integer interval `(s, [])`!
-/

namespace S8S10.UnifiedSafeRope

/-! ## 1. Dyadic Intervals, Directions & `ShiftOp` -/

abbrev DyadicInterval := Nat × List Bool

inductive Dir where
  | push
  | pull
  deriving Repr, DecidableEq, Inhabited

def Dir.flip : Dir → Dir
  | .push => .pull
  | .pull => .push

@[simp] theorem Dir.flip_flip (d : Dir) : d.flip.flip = d := by
  cases d <;> rfl

/-- Generalized unary shift `ShiftOp(m, delta, lo, safe, towardsB)` unifying
    elementary `B`/`C`, `spos`/`sneg`, and collapsed `t-safe` shifts in ONE struct. -/
structure ShiftOp where
  m        : Nat
  delta    : Int
  lo       : Nat
  safe     : Bool
  towardsB : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Exact structural invariants of a `ShiftOp`. -/
def ShiftOp.Valid (op : ShiftOp) : Prop :=
  op.delta ≠ 0 ∧
  op.lo ≤ op.m ∧
  (op.delta > 0 → op.lo = op.m) ∧
  (op.delta < 0 → (op.lo : Int) + (-op.delta) ≥ (op.m : Int) + 1)

/-- Tight invariant (`lo + (-delta) = m + 1` for negative shifts). -/
def ShiftOp.Tight (op : ShiftOp) : Prop :=
  op.Valid ∧ (op.delta < 0 → (op.lo : Int) + (-op.delta) = (op.m : Int) + 1)

def ShiftOp.flipped (op : ShiftOp) : ShiftOp :=
  { op with towardsB := !op.towardsB }

@[simp] theorem ShiftOp.flipped_flipped (op : ShiftOp) : op.flipped.flipped = op := by
  cases op; simp [ShiftOp.flipped]

theorem ShiftOp.flipped_valid {op : ShiftOp} (h : op.Valid) : op.flipped.Valid := h

/-- Integer-level action of a `ShiftOp` (matching `push_through` in `unified_safe_rope.py`). -/
def ShiftOp.eval (op : ShiftOp) (L : Nat) : Option Nat :=
  if L < op.lo then some L
  else if L > op.m then
    let r : Int := (L : Int) + op.delta
    if r ≥ 0 then some r.toNat else none
  else none

/-- Exact legal integer domain for `ShiftOp` under dyadic evaluation. -/
def ShiftOp.LegalDom (op : ShiftOp) (s : Nat) : Prop :=
  s < op.lo ∨ (s > op.m ∧ (op.delta < 0 → (op.lo : Int) + (-op.delta) ≤ (s : Int)))

def evalChain : List ShiftOp → Nat → Option Nat
  | [], L => some L
  | op :: ops, L => (op.eval L).bind (evalChain ops)

theorem evalChain_append (xs ys : List ShiftOp) (L : Nat) :
    evalChain (xs ++ ys) L = (evalChain xs L).bind (evalChain ys) := by
  induction xs generalizing L with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.cons_append, evalChain]
    cases op.eval L with
    | none => rfl
    | some mid => exact ih mid

/-! ## 2. Exact Bijective Dyadic Semantics of `spos` & `sneg` -/

def popZeros : Nat → Nat → List Bool → Option DyadicInterval
  | m, 0, bs => some (m, bs)
  | _, _ + 1, [] => none
  | m, k + 1, false :: bs => popZeros m k bs
  | m, k + 1, true  :: bs => some (m + k + 1, bs)

def evalSpos : Dir → Nat → Nat → DyadicInterval → Option DyadicInterval
  | .push, m, k, (s, bs) =>
    if s < m then some (s, bs)
    else if s = m then popZeros m k bs
    else some (s + k, bs)
  | .pull, m, k, (s, bs) =>
    if s < m then some (s, bs)
    else if s = m then some (m, List.replicate k false ++ bs)
    else if s ≤ m + k then some (m, List.replicate (m + k - s) false ++ (true :: bs))
    else some (s - k, bs)

def evalSneg : Dir → Nat → Nat → DyadicInterval → Option DyadicInterval
  | .push, lo, k, (s, bs) =>
    if s < lo then some (s, bs)
    else if s < lo + k then none
    else some (s - k, bs)
  | .pull, lo, k, (s, bs) =>
    if s < lo then some (s, bs)
    else some (s + k, bs)

private theorem popZeros_cancel_push (m k : Nat) {bs : List Bool} {iv' : DyadicInterval}
    (h : popZeros m k bs = some iv') :
    evalSpos .pull m k iv' = some (m, bs) := by
  induction k generalizing bs iv' with
  | zero =>
    simp only [popZeros, Option.some.injEq] at h
    subst h
    simp [evalSpos]
  | succ k ih =>
    cases bs with
    | nil => simp [popZeros] at h
    | cons b bs' =>
      cases b
      · simp only [popZeros] at h
        have h1 := ih h
        rcases iv' with ⟨s', bs''⟩
        simp only [evalSpos] at h1 ⊢
        by_cases hlt : s' < m
        · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
          omega
        · by_cases heq : s' = m
          · subst heq
            simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
            simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
            rw [List.replicate_succ, List.cons_append, h1.2]
          · by_cases hle : s' ≤ m + k
            · have hle' : s' ≤ m + (k + 1) := by omega
              have hsub : m + (k + 1) - s' = (m + k - s') + 1 := by omega
              simp only [hlt, heq, hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
              simp only [hlt, heq, hle', hsub, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
              rw [List.replicate_succ, List.cons_append, h1.2]
            · simp only [hlt, heq, hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1
              omega
      · simp only [popZeros, Option.some.injEq] at h
        subst h
        have h1 : ¬ (m + k + 1 < m) := by omega
        have h2 : ¬ (m + k + 1 = m) := by omega
        have h3 : m + k + 1 ≤ m + (k + 1) := by omega
        have h4 : m + (k + 1) - (m + k + 1) = 0 := by omega
        simp [evalSpos, h1, h2, h3, h4]

private theorem popZeros_replicate_false (m k : Nat) (bs : List Bool) :
    popZeros m k (List.replicate k false ++ bs) = some (m, bs) := by
  induction k with
  | zero => simp [popZeros]
  | succ k ih => simp [List.replicate_succ, popZeros, ih]

private theorem popZeros_replicate_true (m k r : Nat) (hr : r < k) (bs : List Bool) :
    popZeros m k (List.replicate r false ++ (true :: bs)) = some (m + (k - r), bs) := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    cases r with
    | zero => simp [popZeros]; omega
    | succ r =>
      have hr' : r < k := by omega
      have hsub : k + 1 - (r + 1) = k - r := by omega
      simpa [List.replicate_succ, popZeros, hsub] using ih r hr'

theorem evalSpos_cancel (d : Dir) (m k : Nat) {iv iv' : DyadicInterval}
    (h : evalSpos d m k iv = some iv') :
    evalSpos d.flip m k iv' = some iv := by
  rcases iv with ⟨s, bs⟩
  cases d <;> simp only [evalSpos, Dir.flip] at h ⊢
  · by_cases hlt : s < m
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h; simp [hlt]
    · by_cases heq : s = m
      · subst heq; simp only [hlt, ↓reduceIte] at h
        exact popZeros_cancel_push s k h
      · simp only [hlt, heq, ↓reduceIte, Option.some.injEq] at h; subst h
        have h1 : ¬ (s + k < m) := by omega
        have h2 : ¬ (s + k = m) := by omega
        have h3 : ¬ (s + k ≤ m + k) := by omega
        have h4 : s + k - k = s := by omega
        simp [h1, h2, h3, h4]
  · by_cases hlt : s < m
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h; simp [hlt]
    · by_cases heq : s = m
      · subst heq; simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
        simp [popZeros_replicate_false]
      · by_cases hle : s ≤ m + k
        · simp only [hlt, heq, hle, ↓reduceIte, Option.some.injEq] at h; subst h
          have hr : m + k - s < k := by omega
          have hsub : m + (k - (m + k - s)) = s := by omega
          simp [popZeros_replicate_true m k (m + k - s) hr bs, hsub]
        · simp only [hlt, heq, hle, ↓reduceIte, Option.some.injEq] at h; subst h
          have h1 : ¬ (s - k < m) := by omega
          have h2 : ¬ (s - k = m) := by omega
          have h3 : s - k + k = s := by omega
          simp [h1, h2, h3]

theorem evalSneg_cancel (d : Dir) (lo k : Nat) {iv iv' : DyadicInterval}
    (h : evalSneg d lo k iv = some iv') :
    evalSneg d.flip lo k iv' = some iv := by
  rcases iv with ⟨s, bs⟩
  cases d <;> simp only [evalSneg, Dir.flip] at h ⊢
  · by_cases hlt : s < lo
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h; simp [hlt]
    · by_cases hkill : s < lo + k
      · simp [hlt, hkill] at h
      · simp only [hlt, hkill, ↓reduceIte, Option.some.injEq] at h; subst h
        have h1 : ¬ (s - k < lo) := by omega
        have h2 : s - k + k = s := by omega
        simp [h1, h2]
  · by_cases hlt : s < lo
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h; simp [hlt]
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
      have h1 : ¬ (s + k < lo) := by omega
      have h2 : ¬ (s + k < lo + k) := by omega
      have h3 : s + k - k = s := by omega
      simp [h1, h2, h3]

/-! ## 3. Exact 4-Kind Unified `SafeRope` AST, Dyadic Semantics, `BBox` & `allSafe` -/

/-- Exact 4-constructor Unified Single-Tier `SafeRope` AST matching `unified_safe_rope.py` (E1)
    and `gc_local_safe_rope.py` (E2). -/
inductive SafeRope where
  | id
  | shift (op : ShiftOp)
  | cat (l r : SafeRope)
  | rev (child : SafeRope)
  deriving Repr, DecidableEq, Inhabited

/-- Structural validity of a `SafeRope`: every `shift` leaf satisfies `ShiftOp.Valid`. -/
def SafeRope.Valid : SafeRope → Prop
  | .id        => True
  | .shift op  => op.Valid
  | .cat l r   => l.Valid ∧ r.Valid
  | .rev child => child.Valid

/-- `allSafe` predicate: true iff every `shift` leaf carries `op.safe = true`. -/
def SafeRope.allSafe : SafeRope → Bool
  | .id        => true
  | .shift op  => op.safe
  | .cat l r   => l.allSafe && r.allSafe
  | .rev child => child.allSafe

/-- Directed dyadic-interval semantics of a single `ShiftOp` (bijectively `spos` when
    `delta > 0` and `sneg` when `delta ≤ 0`, with zero Fast/Heavy promotion layer). -/
def evalShiftOpDir (flipped : Bool) (op : ShiftOp) (iv : DyadicInterval) : Option DyadicInterval :=
  let tb : Bool := if flipped then !op.towardsB else op.towardsB
  let d : Dir := if tb then .pull else .push
  if op.delta > 0 then evalSpos d op.m op.delta.toNat iv
  else evalSneg d op.lo (-op.delta).toNat iv

/-- Directed dyadic-interval evaluation of any `SafeRope`. -/
def evalSafeRopeDir (flipped : Bool) : SafeRope → DyadicInterval → Option DyadicInterval
  | .id, iv => some iv
  | .shift op, iv => evalShiftOpDir flipped op iv
  | .cat l r, iv =>
    if flipped then (evalSafeRopeDir true r iv).bind (evalSafeRopeDir true l)
    else (evalSafeRopeDir false l iv).bind (evalSafeRopeDir false r)
  | .rev child, iv => evalSafeRopeDir (!flipped) child iv

/-- Forward dyadic-interval semantics `evalSafeRope : SafeRope → DyadicInterval → Option DyadicInterval`. -/
def evalSafeRope (r : SafeRope) (iv : DyadicInterval) : Option DyadicInterval :=
  evalSafeRopeDir false r iv

theorem evalShiftOpDir_cancel (op : ShiftOp) (f : Bool) {iv iv' : DyadicInterval}
    (h : evalShiftOpDir f op iv = some iv') :
    evalShiftOpDir (!f) op iv' = some iv := by
  unfold evalShiftOpDir at h ⊢
  by_cases hpos : op.delta > 0
  · simp only [hpos, ↓reduceIte] at h ⊢
    cases f <;> cases htb : op.towardsB <;> simp only [htb] at h ⊢
    · simpa [Dir.flip] using evalSpos_cancel .push op.m op.delta.toNat h
    · simpa [Dir.flip] using evalSpos_cancel .pull op.m op.delta.toNat h
    · simpa [Dir.flip] using evalSpos_cancel .pull op.m op.delta.toNat h
    · simpa [Dir.flip] using evalSpos_cancel .push op.m op.delta.toNat h
  · simp only [hpos, ↓reduceIte] at h ⊢
    cases f <;> cases htb : op.towardsB <;> simp only [htb] at h ⊢
    · simpa [Dir.flip] using evalSneg_cancel .push op.lo (-op.delta).toNat h
    · simpa [Dir.flip] using evalSneg_cancel .pull op.lo (-op.delta).toNat h
    · simpa [Dir.flip] using evalSneg_cancel .pull op.lo (-op.delta).toNat h
    · simpa [Dir.flip] using evalSneg_cancel .push op.lo (-op.delta).toNat h

theorem evalSafeRopeDir_cancel (r : SafeRope) :
    ∀ (f : Bool) {iv iv' : DyadicInterval},
      evalSafeRopeDir f r iv = some iv' → evalSafeRopeDir (!f) r iv' = some iv := by
  induction r with
  | id =>
    intro f iv iv' h
    simp [evalSafeRopeDir] at h ⊢
    exact h.symm
  | shift op =>
    intro f iv iv' h
    exact evalShiftOpDir_cancel op f h
  | cat l r ihl ihr =>
    intro f iv iv' h
    cases f
    · simp only [evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
      cases h1 : evalSafeRopeDir false l iv with
      | none => rw [h1] at h; cases h
      | some mid =>
        rw [h1] at h; simp only [Option.bind_some] at h
        have hr : evalSafeRopeDir true r iv' = some mid := by simpa using ihr false h
        have hl : evalSafeRopeDir true l mid = some iv := by simpa using ihl false h1
        rw [hr, Option.bind_some, hl]
    · simp only [evalSafeRopeDir, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
      cases h1 : evalSafeRopeDir true r iv with
      | none => rw [h1] at h; cases h
      | some mid =>
        rw [h1] at h; simp only [Option.bind_some] at h
        have hl : evalSafeRopeDir false l iv' = some mid := by simpa using ihl true h
        have hr : evalSafeRopeDir false r mid = some iv := by simpa using ihr true h1
        rw [hl, Option.bind_some, hr]
  | rev child ih =>
    intro f iv iv' h
    simp only [evalSafeRopeDir, Bool.not_not] at h ⊢
    simpa [Bool.not_not] using ih (!f) h

theorem evalSafeRope_rev_iff (r : SafeRope) (iv iv' : DyadicInterval) :
    evalSafeRope r iv = some iv' ↔ evalSafeRope (.rev r) iv' = some iv := by
  constructor
  · intro h
    simpa [evalSafeRope, evalSafeRopeDir] using evalSafeRopeDir_cancel r false h
  · intro h
    simpa [evalSafeRope, evalSafeRopeDir] using evalSafeRopeDir_cancel r true h

theorem evalSafeRope_shift_flipped (op : ShiftOp) (iv : DyadicInterval) :
    evalSafeRope (.shift op.flipped) iv = evalSafeRope (.rev (.shift op)) iv := by
  unfold evalSafeRope evalSafeRopeDir evalShiftOpDir ShiftOp.flipped
  cases htb : op.towardsB <;> by_cases hpos : op.delta > 0 <;>
    simp [evalSafeRopeDir, evalShiftOpDir, htb, hpos]

theorem evalSafeRope_id_cat (r : SafeRope) (iv : DyadicInterval) :
    evalSafeRope (.cat .id r) iv = evalSafeRope r iv := rfl

theorem evalSafeRope_cat_id (r : SafeRope) (iv : DyadicInterval) :
    evalSafeRope (.cat r .id) iv = evalSafeRope r iv := by
  simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte]
  cases evalSafeRopeDir false r iv <;> rfl

/-! ## 4. Exact 3-Integer Tropical Bounding Box (`bbox`) & Unconditional `bbox_sound` -/

/-- Exact 3-integer tropical bounding box matching `SafeRope.(lo, ts, sh)` in
    `unified_safe_rope.py` and `gc_local_safe_rope.py` (`lo = none` represents `+∞`). -/
structure BBox where
  lo : Option Nat
  ts : Int
  sh : Int
  deriving Repr, DecidableEq, Inhabited

def belowLo : Option Nat → Nat → Prop
  | none, _ => True
  | some lo, s => s < lo

def minOpt : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

theorem belowLo_minOpt_left {a b : Option Nat} {s : Nat} (h : belowLo (minOpt a b) s) :
    belowLo a s := by
  cases a <;> cases b <;> (simp [minOpt, belowLo] at h ⊢; try omega)

theorem belowLo_minOpt_right {a b : Option Nat} {s : Nat} (h : belowLo (minOpt a b) s) :
    belowLo b s := by
  cases a <;> cases b <;> (simp [minOpt, belowLo] at h ⊢; try omega)

def bboxId : BBox := ⟨none, 0, 0⟩

def bboxShift (op : ShiftOp) : BBox :=
  if op.delta > 0 then
    if op.towardsB then ⟨some op.m, (op.m : Int) + op.delta + 1, -op.delta⟩
    else ⟨some op.m, (op.m : Int) + 1, op.delta⟩
  else
    if op.towardsB then ⟨some op.lo, (op.lo : Int), -op.delta⟩
    else ⟨some op.lo, (op.lo : Int) - op.delta, op.delta⟩

def bboxCat (a b : BBox) : BBox :=
  ⟨minOpt a.lo b.lo, max a.ts (b.ts - a.sh), a.sh + b.sh⟩

def bboxRev (a : BBox) : BBox :=
  ⟨a.lo, a.ts + a.sh, -a.sh⟩

/-- Exact O(1)-updatable 3-integer bounding box for any `SafeRope`. -/
def bbox : SafeRope → BBox
  | .id        => bboxId
  | .shift op  => bboxShift op
  | .cat l r   => bboxCat (bbox l) (bbox r)
  | .rev child => bboxRev (bbox child)

/-- On every `Valid` `ShiftOp`, `(bbox (.shift op)).lo = some op.lo` (matching Python's `mk_shift`). -/
theorem bboxShift_lo_valid {op : ShiftOp} (hv : op.Valid) :
    (bboxShift op).lo = some op.lo := by
  rcases hv with ⟨_, _, hpos_lo, _⟩
  unfold bboxShift
  by_cases hpos : op.delta > 0
  · have hEq := hpos_lo hpos
    cases op.towardsB <;> simp [hpos, hEq]
  · cases op.towardsB <;> simp [hpos]

theorem bboxCat_assoc (a b c : BBox) :
    bboxCat (bboxCat a b) c = bboxCat a (bboxCat b c) := by
  rcases a with ⟨la, ta, sa⟩
  rcases b with ⟨lb, tb, sb⟩
  rcases c with ⟨lc, tc, sc⟩
  simp only [bboxCat, BBox.mk.injEq]
  refine ⟨?_, by omega, by omega⟩
  cases la <;> cases lb <;> cases lc <;> (simp [minOpt]; try omega)

theorem bboxRev_rev (a : BBox) : bboxRev (bboxRev a) = a := by
  rcases a with ⟨l, t, s⟩
  simp only [bboxRev, BBox.mk.injEq]
  exact ⟨trivial, by omega, by omega⟩

/-- Every `SafeRope`'s bounding box satisfies `0 ≤ ts ∧ 0 ≤ ts + sh` unconditionally. -/
theorem bbox_valid (r : SafeRope) :
    0 ≤ (bbox r).ts ∧ 0 ≤ (bbox r).ts + (bbox r).sh := by
  induction r with
  | id => simp [bbox, bboxId]
  | shift op =>
    unfold bbox bboxShift
    by_cases hpos : op.delta > 0 <;> cases op.towardsB <;> simp [hpos] <;> omega
  | cat l r ihl ihr =>
    simp only [bbox, bboxCat]
    omega
  | rev child ih =>
    simp only [bbox, bboxRev]
    omega

/-- **Theorem 1 (`bbox_sound`):**
    For EVERY `SafeRope` `r` and EVERY dyadic interval `(s, bs)`:
    1. Below support (`belowLo (bbox r).lo s`, i.e., `s < lo`):
       `evalSafeRope r (s, bs) = some (s, bs)`.
    2. On tail ray (`(bbox r).ts ≤ (s : Int)`, i.e., `s ≥ ts`):
       `evalSafeRope r (s, bs) = some (((s : Int) + (bbox r).sh).toNat, bs)`. -/
theorem bbox_sound (r : SafeRope) :
    (∀ (s : Nat) (bs : List Bool), belowLo (bbox r).lo s →
      evalSafeRope r (s, bs) = some (s, bs)) ∧
    (∀ (s : Nat) (bs : List Bool), (bbox r).ts ≤ (s : Int) →
      evalSafeRope r (s, bs) = some (((s : Int) + (bbox r).sh).toNat, bs)) := by
  induction r with
  | id =>
    constructor
    · intro s bs _; rfl
    · intro s bs _; simp [bbox, bboxId, evalSafeRope, evalSafeRopeDir]
  | shift op =>
    unfold bbox bboxShift evalSafeRope evalSafeRopeDir evalShiftOpDir
    by_cases hpos : op.delta > 0 <;> cases op.towardsB <;> constructor
    · intro s bs hlo
      simp [hpos, belowLo] at hlo
      simp [hpos, evalSpos, hlo]
    · intro s bs hts
      simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hts ⊢
      have h1 : ¬ (s < op.m) := by omega
      have h2 : ¬ (s = op.m) := by omega
      have h3 : ((s : Int) + op.delta).toNat = s + op.delta.toNat := by omega
      simp [evalSpos, h1, h2, h3]
    · intro s bs hlo
      simp [hpos, belowLo] at hlo
      simp [hpos, evalSpos, hlo]
    · intro s bs hts
      simp only [hpos, ↓reduceIte] at hts ⊢
      have h1 : ¬ (s < op.m) := by omega
      have h2 : ¬ (s = op.m) := by omega
      have h3 : ¬ (s ≤ op.m + op.delta.toNat) := by omega
      have h4 : ((s : Int) + -op.delta).toNat = s - op.delta.toNat := by omega
      simp [evalSpos, h1, h2, h3, h4]
    · intro s bs hlo
      simp [hpos, belowLo] at hlo
      simp [hpos, evalSneg, hlo]
    · intro s bs hts
      simp only [hpos, Bool.false_eq_true, ↓reduceIte] at hts ⊢
      have h1 : ¬ (s < op.lo) := by omega
      have h2 : ¬ (s < op.lo + (-op.delta).toNat) := by omega
      have h3 : ((s : Int) + op.delta).toNat = s - (-op.delta).toNat := by omega
      simp [evalSneg, h1, h2, h3]
    · intro s bs hlo
      simp [hpos, belowLo] at hlo
      simp [hpos, evalSneg, hlo]
    · intro s bs hts
      simp only [hpos, ↓reduceIte] at hts ⊢
      have h1 : ¬ (s < op.lo) := by omega
      have h2 : ((s : Int) + -op.delta).toNat = s + (-op.delta).toNat := by omega
      simp [evalSneg, h1, h2]
  | cat l r ihl ihr =>
    have hvl := bbox_valid l
    constructor
    · intro s bs hlo
      simp only [bbox, bboxCat] at hlo
      have h1 := ihl.1 s bs (belowLo_minOpt_left hlo)
      have h2 := ihr.1 s bs (belowLo_minOpt_right hlo)
      simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [h1]; exact h2
    · intro s bs hts
      simp only [bbox, bboxCat] at hts ⊢
      have hts1 : (bbox l).ts ≤ (s : Int) := by omega
      have h1 := ihl.2 s bs hts1
      let s1 : Nat := ((s : Int) + (bbox l).sh).toNat
      have hs1_eq : (s1 : Int) = (s : Int) + (bbox l).sh := by omega
      have hts2 : (bbox r).ts ≤ (s1 : Int) := by omega
      have h2 := ihr.2 s1 bs hts2
      have hfin : ((s1 : Int) + (bbox r).sh).toNat =
          ((s : Int) + ((bbox l).sh + (bbox r).sh)).toNat := by omega
      simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [h1, Option.bind_some]
      change evalSafeRopeDir false r (s1, bs) = _
      rw [h2, hfin]
  | rev child ih =>
    have hvc := bbox_valid child
    constructor
    · intro s bs hlo
      simp only [bbox, bboxRev] at hlo
      have h1 := ih.1 s bs hlo
      simp only [evalSafeRope, evalSafeRopeDir, Bool.not_false] at h1 ⊢
      exact evalSafeRopeDir_cancel child false h1
    · intro s bs hts
      simp only [bbox, bboxRev] at hts ⊢
      let s0 : Nat := ((s : Int) + -(bbox child).sh).toNat
      have hs0_eq : (s0 : Int) = (s : Int) - (bbox child).sh := by omega
      have hts0 : (bbox child).ts ≤ (s0 : Int) := by omega
      have h1 := ih.2 s0 bs hts0
      have hback : ((s0 : Int) + (bbox child).sh).toNat = s := by omega
      rw [hback] at h1
      simp only [evalSafeRope, evalSafeRopeDir, Bool.not_false] at h1 ⊢
      exact evalSafeRopeDir_cancel child false h1

/-! ## 5. Unified `revSafe` & Exact Inverse Cancellation (`revSafe_inv_sound`) -/

/-- O(1) peephole-optimized reversal matching `SafeRopeArena.rev` / `GCSafeRopeOps.rev`. -/
def revSafe : SafeRope → SafeRope
  | .id        => .id
  | .shift op  => .shift op.flipped
  | .rev child => child
  | r          => .rev r

theorem revSafe_valid {r : SafeRope} (hv : r.Valid) : (revSafe r).Valid := by
  cases r with
  | id => trivial
  | shift op => exact hv
  | rev child => exact hv
  | cat l r => exact hv

theorem revSafe_allSafe (r : SafeRope) : (revSafe r).allSafe = r.allSafe := by
  cases r with
  | id => rfl
  | shift op => rfl
  | rev child => rfl
  | cat l r => rfl

theorem bbox_revSafe (r : SafeRope) : bbox (revSafe r) = bboxRev (bbox r) := by
  cases r with
  | id => simp [revSafe, bbox, bboxId, bboxRev]
  | shift op =>
    unfold revSafe bbox bboxShift bboxRev ShiftOp.flipped
    by_cases hpos : op.delta > 0 <;> cases op.towardsB <;> simp [hpos] <;> omega
  | rev child =>
    simp [revSafe, bbox, bboxRev_rev]
  | cat l r => rfl

/-- `revSafe` agrees pointwise with `.rev` on EVERY `DyadicInterval`. -/
theorem revSafe_sound (r : SafeRope) (iv : DyadicInterval) :
    evalSafeRope (revSafe r) iv = evalSafeRope (.rev r) iv := by
  cases r with
  | id => rfl
  | shift op => exact evalSafeRope_shift_flipped op iv
  | rev child => simp [revSafe, evalSafeRope, evalSafeRopeDir]
  | cat l r => rfl

/-- **Theorem 2 (`revSafe_inv_sound`):**
    Exact inverse cancellation `evalSafeRope r iv = some iv' → evalSafeRope (.cat r (revSafe r)) iv = some iv`. -/
theorem revSafe_inv_sound (r : SafeRope) {iv iv' : DyadicInterval}
    (h : evalSafeRope r iv = some iv') :
    evalSafeRope (.cat r (revSafe r)) iv = some iv := by
  simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte]
  change (evalSafeRope r iv).bind (evalSafeRope (revSafe r)) = some iv
  rw [h, Option.bind_some, revSafe_sound]
  exact (evalSafeRope_rev_iff r iv iv').mp h

/-- Symmetric inverse cancellation `evalSafeRope (revSafe r) iv = some iv' → evalSafeRope (.cat (revSafe r) r) iv = some iv`. -/
theorem revSafe_inv_sound_left (r : SafeRope) {iv iv' : DyadicInterval}
    (h : evalSafeRope (revSafe r) iv = some iv') :
    evalSafeRope (.cat (revSafe r) r) iv = some iv := by
  simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte]
  change (evalSafeRope (revSafe r) iv).bind (evalSafeRope r) = some iv
  rw [h, Option.bind_some]
  rw [revSafe_sound] at h
  exact (evalSafeRope_rev_iff r iv' iv).mpr h

/-! ## 6. Inline Peepholes in `catSafe`: Branch A, 12B-Guarded Branch B & Disjoint Head-On Commute -/

/-- Inline Branch A collapse (`i > 0`, `m ≤ n ≤ m + i`) matching `_collapse_same` in `unified_safe_rope.py`. -/
def tryBranchA (loOp upOp : ShiftOp) : Option SafeRope :=
  if loOp.delta > 0 && loOp.safe && loOp.m ≤ upOp.m && (upOp.m : Int) ≤ (loOp.m : Int) + loOp.delta then
    let ni := loOp.delta + upOp.delta
    if ni ≥ 0 then
      if upOp.delta < 0 && upOp.lo < loOp.m then none
      else if ni = 0 then some .id
      else some (.shift ⟨loOp.m, ni, loOp.m, true, loOp.towardsB⟩)
    else
      let nlo := min loOp.m upOp.lo
      if (nlo : Int) + (-ni) ≥ (loOp.m : Int) + 1 then
        some (.shift ⟨loOp.m, ni, nlo, true, loOp.towardsB⟩)
      else none
  else none

/-- Inline **12B-guarded BOHM Branch B** collapse (`i < 0`, `m + i ≤ n ≤ m`,
    `lo_lo ≤ n + 1`, `lo_up ≤ m + 1 + i`) matching `_collapse_same` in `unified_safe_rope.py`. -/
def tryGuardedBranchB (loOp upOp : ShiftOp) : Option SafeRope :=
  if loOp.delta < 0 && loOp.safe && upOp.safe &&
     (loOp.m : Int) + loOp.delta ≤ (upOp.m : Int) && upOp.m ≤ loOp.m &&
     loOp.lo ≤ upOp.m + 1 && (upOp.lo : Int) ≤ (loOp.m : Int) + 1 + loOp.delta then
    let ni := loOp.delta + upOp.delta
    if ni = 0 then some .id
    else if ni < 0 then
      let nlo := min loOp.lo upOp.lo
      if (nlo : Int) + (-ni) ≥ (loOp.m : Int) + 1 then
        some (.shift ⟨loOp.m, ni, nlo, true, loOp.towardsB⟩)
      else none
    else if upOp.m = loOp.m && loOp.lo = loOp.m then
      some (.shift ⟨loOp.m, ni, loOp.m, true, loOp.towardsB⟩)
    else none
  else none

/-- Unified same-direction collapse (`tryBranchA` then `tryGuardedBranchB`). -/
def collapseSameShift (loOp upOp : ShiftOp) : Option SafeRope :=
  match tryBranchA loOp upOp with
  | some r => some r
  | none   => tryGuardedBranchB loOp upOp

/-- Inline disjoint head-on commute/cancel for `op1` (`towardsB = true`) meeting `op2` (`towardsB = false`),
    including the Lean-verified non-tight guard `op1.lo ≤ op2.lo + op1.delta` (resp. `op2.lo ≤ op1.lo + op2.delta`)
    which holds automatically whenever the negative shift is `Tight`! -/
def tryDisjointHeadOn (op1 op2 : ShiftOp) : Option SafeRope :=
  if op1.towardsB && !op2.towardsB then
    if op1.m == op2.m && op1.delta == op2.delta && op1.lo == op2.lo then
      some .id
    else if op1.m < op2.lo && (op1.lo : Int) ≤ (op2.lo : Int) + op1.delta &&
            0 ≤ (op2.m : Int) + op1.delta then
      some (.cat
        (.shift ⟨((op2.m : Int) + op1.delta).toNat, op2.delta,
                 ((op2.lo : Int) + op1.delta).toNat, op2.safe, false⟩)
        (.shift op1))
    else if op2.m < op1.lo && (op2.lo : Int) ≤ (op1.lo : Int) + op2.delta &&
            0 ≤ (op1.m : Int) + op2.delta then
      some (.cat
        (.shift op2)
        (.shift ⟨((op1.m : Int) + op2.delta).toNat, op1.delta,
                 ((op1.lo : Int) + op2.delta).toNat, op1.safe, true⟩))
    else none
  else none

/-- **Unified `catSafe`** combining all E1/E2 inline peepholes:
    1. `id` identities,
    2. `R · rev(R) = id`, `rev(R) · R = id`, and `revSafe` mirror cancellation,
    3. opposite-direction shift cancel & disjoint head-on commute (`tryDisjointHeadOn`),
    4. same-direction inline Branch A + 12B-guarded BOHM Branch B (`collapseSameShift`),
    5. O(1) lazy `.cat a b` fallback. -/
def catSafe (a b : SafeRope) : SafeRope :=
  if a == .id then b
  else if b == .id then a
  else if a == revSafe b || b == revSafe a then .id
  else match a, b with
  | .rev x, y => if x == y then .id else .cat (.rev x) y
  | x, .rev y => if x == y then .id else .cat x (.rev y)
  | .shift op1, .shift op2 =>
    if op1.towardsB && !op2.towardsB then
      (tryDisjointHeadOn op1 op2).getD (.cat (.shift op1) (.shift op2))
    else if !op1.towardsB && op2.towardsB then
      if op1.m == op2.m && op1.delta == op2.delta && op1.lo == op2.lo then .id
      else .cat (.shift op1) (.shift op2)
    else
      let (loOp, upOp) := if op1.towardsB then (op2, op1) else (op1, op2)
      (collapseSameShift loOp upOp).getD (.cat (.shift op1) (.shift op2))
  | x, y => .cat x y

/-! ### 6A. Validity Preservation of All Inline Peepholes -/

theorem tryBranchA_valid {loOp upOp : ShiftOp} {r : SafeRope}
    (h : tryBranchA loOp upOp = some r) : r.Valid := by
  unfold tryBranchA at h
  dsimp only at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    split at h
    · split at h
      · cases h
      · split at h
        · cases h; trivial
        · cases h
          dsimp [SafeRope.Valid, ShiftOp.Valid]
          exact ⟨by omega, by omega, fun _ => rfl, fun hneg => by omega⟩
    · split at h
      · cases h
        dsimp [SafeRope.Valid, ShiftOp.Valid]
        exact ⟨by omega, by omega, fun hpos => by omega, fun _ => by omega⟩
      · cases h
  · cases h

theorem tryGuardedBranchB_valid {loOp upOp : ShiftOp} {r : SafeRope}
    (hlo : loOp.Valid) (h : tryGuardedBranchB loOp upOp = some r) : r.Valid := by
  rcases hlo with ⟨_, hlo_m, _, _⟩
  unfold tryGuardedBranchB at h
  dsimp only at h
  split at h
  · split at h
    · cases h; trivial
    · split at h
      · split at h
        · cases h
          dsimp [SafeRope.Valid, ShiftOp.Valid]
          exact ⟨by omega, by omega, fun hpos => by omega, fun _ => by omega⟩
        · cases h
      · split at h
        · cases h
          dsimp [SafeRope.Valid, ShiftOp.Valid]
          exact ⟨by omega, by omega, fun _ => rfl, fun hneg => by omega⟩
        · cases h
  · cases h

theorem tryDisjointHeadOn_valid {op1 op2 : ShiftOp} {r : SafeRope}
    (h1 : op1.Valid) (h2 : op2.Valid) (h : tryDisjointHeadOn op1 op2 = some r) : r.Valid := by
  rcases h1 with ⟨h1_ne, h1_lo, h1_pos, h1_neg⟩
  rcases h2 with ⟨h2_ne, h2_lo, h2_pos, h2_neg⟩
  unfold tryDisjointHeadOn at h
  split at h
  · split at h
    · cases h; trivial
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        cases h
        refine ⟨?_, ⟨h1_ne, h1_lo, h1_pos, h1_neg⟩⟩
        dsimp [SafeRope.Valid, ShiftOp.Valid]
        refine ⟨h2_ne, by omega, fun hp => ?_, fun hn => ?_⟩
        · have := h2_pos hp; omega
        · have := h2_neg hn; omega
      · split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          cases h
          refine ⟨⟨h2_ne, h2_lo, h2_pos, h2_neg⟩, ?_⟩
          dsimp [SafeRope.Valid, ShiftOp.Valid]
          refine ⟨h1_ne, by omega, fun hp => ?_, fun hn => ?_⟩
          · have := h1_pos hp; omega
          · have := h1_neg hn; omega
        · cases h
  · cases h

theorem catSafe_valid {a b : SafeRope} (ha : a.Valid) (hb : b.Valid) : (catSafe a b).Valid := by
  unfold catSafe
  split
  · exact hb
  · split
    · exact ha
    · split
      · trivial
      · split
        · split
          · trivial
          · exact ⟨ha, hb⟩
        · split
          · trivial
          · exact ⟨ha, hb⟩
        · rename_i op1 op2 _ _ _
          split
          · cases h : tryDisjointHeadOn op1 op2 with
            | none => exact ⟨ha, hb⟩
            | some r => exact tryDisjointHeadOn_valid ha hb h
          · split
            · split
              · trivial
              · exact ⟨ha, hb⟩
            · cases htb : op1.towardsB
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases h : collapseSameShift op1 op2 with
                | none => exact ⟨ha, hb⟩
                | some r =>
                  unfold collapseSameShift at h
                  cases hA : tryBranchA op1 op2 with
                  | some rA => rw [hA] at h; cases h; exact tryBranchA_valid hA
                  | none => rw [hA] at h; exact tryGuardedBranchB_valid ha h
              · simp only [↓reduceIte]
                cases h : collapseSameShift op2 op1 with
                | none => exact ⟨ha, hb⟩
                | some r =>
                  unfold collapseSameShift at h
                  cases hA : tryBranchA op2 op1 with
                  | some rA => rw [hA] at h; cases h; exact tryBranchA_valid hA
                  | none => rw [hA] at h; exact tryGuardedBranchB_valid hb h
        · exact ⟨ha, hb⟩

/-! ### 6B. Theorem 3a: Inline Branch A Soundness (`inline_branchA_sound`) -/

/-- **Theorem 3a (`inline_branchA_sound`):**
    Inline Branch A preserves exact dyadic-interval semantics on ALL legal integer
    intervals `(s, [])` (push orientation `towardsB = false`). -/
theorem inline_branchA_sound (loOp upOp : ShiftOp) (r : SafeRope)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hdir1 : loOp.towardsB = false) (hdir2 : upOp.towardsB = false)
    (hA : tryBranchA loOp upOp = some r)
    {s : Nat} {iv' : DyadicInterval}
    (hleg : evalSafeRope (.cat (.shift loOp) (.shift upOp)) (s, []) = some iv') :
    evalSafeRope r (s, []) = some iv' := by
  rcases hlo with ⟨_, hlo_m, hlo_pos, _⟩
  rcases hup with ⟨hup_ne, hup_lo_m, hup_pos, hup_neg⟩
  unfold tryBranchA at hA
  dsimp only at hA
  split at hA
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hi, _⟩, hmn⟩, hnmi⟩
    have hlo_eq : loOp.lo = loOp.m := hlo_pos hi
    simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte,
               evalShiftOpDir, hdir1, hi] at hleg
    change (evalSpos .push loOp.m loOp.delta.toNat (s, [])).bind
      (evalShiftOpDir false upOp) = some iv' at hleg
    simp only [evalSpos] at hleg
    by_cases hlt : s < loOp.m
    · -- Case 1: s < m
      simp only [hlt, ↓reduceIte, Option.bind_some] at hleg
      split at hA
      · rename_i hge0
        split at hA
        · cases hA
        · rename_i hnot_bad
          have hlo_guard : loOp.m ≤ upOp.lo := by
            by_cases hup_neg' : upOp.delta < 0
            · by_cases hge : loOp.m ≤ upOp.lo
              · exact hge
              · exfalso
                have hbad : (decide (upOp.delta < 0) && decide (upOp.lo < loOp.m)) = true := by
                  simp [hup_neg', Nat.lt_of_not_ge hge]
                exact hnot_bad hbad
            · have hup_p : upOp.delta > 0 := by omega
              have := hup_pos hup_p
              omega
          have hup_id : evalShiftOpDir false upOp (s, []) = some (s, []) := by
            unfold evalShiftOpDir
            by_cases hup_p : upOp.delta > 0
            · have := hup_pos hup_p
              have hs_m : s < upOp.m := by omega
              simp [hdir2, hup_p, evalSpos, hs_m]
            · have hs_lo : s < upOp.lo := by omega
              simp [hdir2, hup_p, evalSneg, hs_lo]
          rw [hup_id] at hleg; cases hleg
          split at hA
          · cases hA; rfl
          · rename_i hne0
            cases hA
            have hpos_sum : loOp.delta + upOp.delta > 0 := by omega
            simp [evalSafeRope, evalSafeRopeDir, evalShiftOpDir, hdir1, hpos_sum, evalSpos, hlt]
      · rename_i hlt0
        have hneg_sum : loOp.delta + upOp.delta < 0 := by omega
        have hup_neg' : upOp.delta < 0 := by omega
        have hnp : ¬ (upOp.delta > 0) := by omega
        split at hA
        · cases hA
          simp only [evalShiftOpDir, hdir2, hnp, Bool.false_eq_true, ↓reduceIte, evalSneg] at hleg
          by_cases hs_up : s < upOp.lo
          · simp only [hs_up, ↓reduceIte, Option.some.injEq] at hleg; subst hleg
            have hs_min : s < min loOp.m upOp.lo := by omega
            have hnp_sum : ¬ (loOp.delta + upOp.delta > 0) := by omega
            simp [evalSafeRope, evalSafeRopeDir, evalShiftOpDir, hdir1, hnp_sum, evalSneg, hs_min]
          · have hbound := hup_neg hup_neg'
            have hs_kill : s < upOp.lo + (-upOp.delta).toNat := by omega
            simp [hs_up, hs_kill] at hleg
        · cases hA
    · by_cases heq : s = loOp.m
      · -- Case 2: s = m (forbidden!)
        subst heq
        obtain ⟨k', hk'⟩ : ∃ k', loOp.delta.toNat = k' + 1 := ⟨loOp.delta.toNat - 1, by omega⟩
        simp [hlt, hk', popZeros] at hleg
      · -- Case 3: s > m
        simp only [hlt, heq, ↓reduceIte, Option.bind_some] at hleg
        let s1 : Nat := s + loOp.delta.toNat
        have hs1_gt : s1 > upOp.m := by omega
        have hs1_nlt_lo : ¬ (s1 < upOp.lo) := by omega
        by_cases hup_p : upOp.delta > 0
        · simp only [evalShiftOpDir, hdir2, hup_p, Bool.false_eq_true, ↓reduceIte, evalSpos] at hleg
          change (if s1 < upOp.m then some (s1, []) else if s1 = upOp.m then popZeros upOp.m upOp.delta.toNat []
            else some (s1 + upOp.delta.toNat, [])) = some iv' at hleg
          have h1 : ¬ (s1 < upOp.m) := by omega
          have h2 : ¬ (s1 = upOp.m) := by omega
          simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hleg
          subst hleg
          have hge0 : loOp.delta + upOp.delta ≥ 0 := by omega
          have hnbad : ¬ (decide (upOp.delta < 0) && decide (upOp.lo < loOp.m)) = true := by
            have hnn : ¬ (upOp.delta < 0) := by omega
            simp [hnn]
          have hne0 : ¬ (loOp.delta + upOp.delta = 0) := by omega
          simp only [hge0, hnbad, hne0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hA
          subst hA
          have hpos_sum : loOp.delta + upOp.delta > 0 := by omega
          have hadd : s + (loOp.delta + upOp.delta).toNat = s1 + upOp.delta.toNat := by omega
          simp [evalSafeRope, evalSafeRopeDir, evalShiftOpDir, hdir1, hpos_sum, evalSpos, hlt, heq, hadd]
        · have hup_neg' : upOp.delta < 0 := by omega
          simp only [evalShiftOpDir, hdir2, hup_p, Bool.false_eq_true, ↓reduceIte, evalSneg] at hleg
          change (if s1 < upOp.lo then some (s1, [])
            else if s1 < upOp.lo + (-upOp.delta).toNat then none
            else some (s1 - (-upOp.delta).toNat, [])) = some iv' at hleg
          simp only [hs1_nlt_lo, ↓reduceIte] at hleg
          by_cases hkill : s1 < upOp.lo + (-upOp.delta).toNat
          · simp [hkill] at hleg
          · simp only [hkill, ↓reduceIte, Option.some.injEq] at hleg
            subst hleg
            split at hA
            · split at hA
              · cases hA
              · split at hA
                · rename_i h0
                  cases hA
                  have hEqS : s = s1 - (-upOp.delta).toNat := by omega
                  simp [evalSafeRope, evalSafeRopeDir, hEqS]
                · rename_i hge0 _ hne0
                  cases hA
                  have hpos_sum : loOp.delta + upOp.delta > 0 := by omega
                  have hEqS : s + (loOp.delta + upOp.delta).toNat = s1 - (-upOp.delta).toNat := by omega
                  simp [evalSafeRope, evalSafeRopeDir, evalShiftOpDir, hdir1, hpos_sum,
                        evalSpos, hlt, heq, hEqS]
            · rename_i hlt0
              split at hA
              · cases hA
                have hnp_sum : ¬ (loOp.delta + upOp.delta > 0) := by omega
                have hn1 : ¬ (s < min loOp.m upOp.lo) := by omega
                have hn2 : ¬ (s < min loOp.m upOp.lo + (-(loOp.delta + upOp.delta)).toNat) := by omega
                have hEqS : s - (-(loOp.delta + upOp.delta)).toNat = s1 - (-upOp.delta).toNat := by omega
                simp [evalSafeRope, evalSafeRopeDir, evalShiftOpDir, hdir1, hnp_sum,
                      evalSneg, hn1, hn2, hEqS]
              · cases hA
  · cases hA

/-! ### 6C. Theorem 3b: Inline 12B-Guarded BOHM Branch B Soundness (`inline_guarded_branchB_sound`) -/

/-- **Theorem 3b (`inline_guarded_branchB_sound`):**
    Inline **12B-guarded BOHM Branch B** (`lo_lo ≤ n + 1 ∧ lo_up ≤ m + 1 + i`) preserves
    exact dyadic-interval semantics on ALL legal integer intervals `(s, [])`! -/
theorem inline_guarded_branchB_sound (loOp upOp : ShiftOp) (r : SafeRope)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hdir1 : loOp.towardsB = false) (hdir2 : upOp.towardsB = false)
    (hB : tryGuardedBranchB loOp upOp = some r)
    {s : Nat} {iv' : DyadicInterval}
    (hleg : evalSafeRope (.cat (.shift loOp) (.shift upOp)) (s, []) = some iv') :
    evalSafeRope r (s, []) = some iv' := by
  rcases hlo with ⟨_, hlo_m, _, hlo_neg⟩
  rcases hup with ⟨hup_ne, hup_lo_m, hup_pos, hup_neg⟩
  unfold tryGuardedBranchB at hB
  dsimp only at hB
  split at hB
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨hi, _⟩, _⟩, hwin1⟩, hwin2⟩, hguard_lo⟩, hguard_up⟩
    have hlo_bound := hlo_neg hi
    have hnp_lo : ¬ (loOp.delta > 0) := by omega
    simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte,
               evalShiftOpDir, hdir1, hnp_lo] at hleg
    change (evalSneg .push loOp.lo (-loOp.delta).toNat (s, [])).bind
      (evalShiftOpDir false upOp) = some iv' at hleg
    simp only [evalSneg] at hleg
    by_cases hlt_lo : s < loOp.lo
    · -- Case 1: s < lo_lo
      simp only [hlt_lo, ↓reduceIte, Option.bind_some] at hleg
      have hs_lt_up : s < upOp.lo ∧ iv' = (s, []) := by
        unfold evalShiftOpDir at hleg
        by_cases hup_p : upOp.delta > 0
        · have hup_lo_eq : upOp.lo = upOp.m := hup_pos hup_p
          simp only [hdir2, hup_p, Bool.false_eq_true, ↓reduceIte, evalSpos] at hleg
          by_cases hlt_m : s < upOp.m
          · simp only [hlt_m, ↓reduceIte, Option.some.injEq] at hleg
            exact ⟨by omega, hleg.symm⟩
          · have heq_m : s = upOp.m := by omega
            obtain ⟨k', hk'⟩ : ∃ k', upOp.delta.toNat = k' + 1 := ⟨upOp.delta.toNat - 1, by omega⟩
            simp [heq_m, hk', popZeros] at hleg
        · have hup_neg' : upOp.delta < 0 := by omega
          have hup_b := hup_neg hup_neg'
          simp only [hdir2, hup_p, Bool.false_eq_true, ↓reduceIte, evalSneg] at hleg
          by_cases hlt_u : s < upOp.lo
          · simp only [hlt_u, ↓reduceIte, Option.some.injEq] at hleg
            exact ⟨hlt_u, hleg.symm⟩
          · have hkill : s < upOp.lo + (-upOp.delta).toNat := by omega
            simp [hlt_u, hkill] at hleg
      rcases hs_lt_up with ⟨hs_up, rfl⟩
      split at hB
      · cases hB; rfl
      · split at hB
        · rename_i hneg_sum
          split at hB
          · cases hB
            have hnp_sum : ¬ (loOp.delta + upOp.delta > 0) := by omega
            have hs_min : s < min loOp.lo upOp.lo := by omega
            simp [evalSafeRope, evalSafeRopeDir, evalShiftOpDir, hdir1, hnp_sum, evalSneg, hs_min]
          · cases hB
        · rename_i hne0 hnn
          split at hB
          · cases hB
            have hpos_sum : loOp.delta + upOp.delta > 0 := by omega
            have hs_m : s < loOp.m := by omega
            simp [evalSafeRope, evalSafeRopeDir, evalShiftOpDir, hdir1, hpos_sum, evalSpos, hs_m]
          · cases hB
    · by_cases hkill_lo : s < loOp.lo + (-loOp.delta).toNat
      · -- Case 2: lo_lo ≤ s < lo_lo + (-i) (forbidden!)
        simp [hlt_lo, hkill_lo] at hleg
      · -- Case 3: s ≥ lo_lo + (-i) ≥ m + 1
        simp only [hlt_lo, hkill_lo, ↓reduceIte, Option.bind_some] at hleg
        let s1 : Nat := s - (-loOp.delta).toNat
        have hs_gt_m : s > loOp.m := by omega
        have hs1_ge_up : s1 ≥ upOp.lo := by omega
        by_cases hup_p : upOp.delta > 0
        · have hup_lo_eq : upOp.lo = upOp.m := hup_pos hup_p
          simp only [evalShiftOpDir, hdir2, hup_p, Bool.false_eq_true, ↓reduceIte, evalSpos] at hleg
          change (if s1 < upOp.m then some (s1, []) else if s1 = upOp.m then popZeros upOp.m upOp.delta.toNat []
            else some (s1 + upOp.delta.toNat, [])) = some iv' at hleg
          have h1 : ¬ (s1 < upOp.m) := by omega
          simp only [h1, ↓reduceIte] at hleg
          by_cases h2 : s1 = upOp.m
          · obtain ⟨k', hk'⟩ : ∃ k', upOp.delta.toNat = k' + 1 := ⟨upOp.delta.toNat - 1, by omega⟩
            simp [h2, hk', popZeros] at hleg
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hleg
            subst hleg
            split at hB
            · rename_i h0
              cases hB
              have hEqS : s = s1 + upOp.delta.toNat := by omega
              simp [evalSafeRope, evalSafeRopeDir, hEqS]
            · split at hB
              · rename_i hne0 hneg_sum
                split at hB
                · cases hB
                  have hnp_sum : ¬ (loOp.delta + upOp.delta > 0) := by omega
                  have hn1 : ¬ (s < min loOp.lo upOp.lo) := by omega
                  have hn2 : ¬ (s < min loOp.lo upOp.lo + (-(loOp.delta + upOp.delta)).toNat) := by omega
                  have hEqS : s - (-(loOp.delta + upOp.delta)).toNat = s1 + upOp.delta.toNat := by omega
                  simp [evalSafeRope, evalSafeRopeDir, evalShiftOpDir, hdir1, hnp_sum,
                        evalSneg, hn1, hn2, hEqS]
                · cases hB
              · rename_i hne0 hnn
                split at hB
                · cases hB
                  have hpos_sum : loOp.delta + upOp.delta > 0 := by omega
                  have hn1 : ¬ (s < loOp.m) := by omega
                  have hn2 : ¬ (s = loOp.m) := by omega
                  have hEqS : s + (loOp.delta + upOp.delta).toNat = s1 + upOp.delta.toNat := by omega
                  simp [evalSafeRope, evalSafeRopeDir, evalShiftOpDir, hdir1, hpos_sum,
                        evalSpos, hn1, hn2, hEqS]
                · cases hB
        · have hup_neg' : upOp.delta < 0 := by omega
          simp only [evalShiftOpDir, hdir2, hup_p, Bool.false_eq_true, ↓reduceIte, evalSneg] at hleg
          change (if s1 < upOp.lo then some (s1, [])
            else if s1 < upOp.lo + (-upOp.delta).toNat then none
            else some (s1 - (-upOp.delta).toNat, [])) = some iv' at hleg
          have h1 : ¬ (s1 < upOp.lo) := by omega
          simp only [h1, ↓reduceIte] at hleg
          by_cases h2 : s1 < upOp.lo + (-upOp.delta).toNat
          · simp [h2] at hleg
          · simp only [h2, ↓reduceIte, Option.some.injEq] at hleg
            subst hleg
            have hne0 : ¬ (loOp.delta + upOp.delta = 0) := by omega
            have hneg_sum : loOp.delta + upOp.delta < 0 := by omega
            simp only [hne0, hneg_sum, ↓reduceIte] at hB
            split at hB
            · cases hB
              have hnp_sum : ¬ (loOp.delta + upOp.delta > 0) := by omega
              have hn1 : ¬ (s < min loOp.lo upOp.lo) := by omega
              have hn2 : ¬ (s < min loOp.lo upOp.lo + (-(loOp.delta + upOp.delta)).toNat) := by omega
              have hEqS : s - (-(loOp.delta + upOp.delta)).toNat = s1 - (-upOp.delta).toNat := by omega
              simp [evalSafeRope, evalSafeRopeDir, evalShiftOpDir, hdir1, hnp_sum,
                    evalSneg, hn1, hn2, hEqS]
            · cases hB
  · cases hB

private theorem tryBranchA_flipped (loOp upOp : ShiftOp) :
    tryBranchA loOp.flipped upOp.flipped = (tryBranchA loOp upOp).map revSafe := by
  unfold tryBranchA
  dsimp only [ShiftOp.flipped]
  split
  · split
    · split
      · rfl
      · split <;> rfl
    · split <;> rfl
  · rfl

private theorem tryGuardedBranchB_flipped (loOp upOp : ShiftOp) :
    tryGuardedBranchB loOp.flipped upOp.flipped = (tryGuardedBranchB loOp upOp).map revSafe := by
  unfold tryGuardedBranchB
  dsimp only [ShiftOp.flipped]
  split
  · split
    · rfl
    · split
      · split <;> rfl
      · split <;> rfl
  · rfl

/-- Symmetric pull-orientation (`towardsB = true`) helper for `collapseSameShift`. -/
private theorem collapseSameShift_flipped (loOp upOp : ShiftOp) (r : SafeRope)
    (h : collapseSameShift loOp upOp = some r) :
    collapseSameShift loOp.flipped upOp.flipped = some (revSafe r) := by
  unfold collapseSameShift at h ⊢
  rw [tryBranchA_flipped, tryGuardedBranchB_flipped]
  cases hA : tryBranchA loOp upOp with
  | some rA => rw [hA] at h; cases h; rfl
  | none => rw [hA] at h; simp [h]

/-- Combined push-orientation soundness of `collapseSameShift`. -/
theorem collapseSameShift_push_sound (loOp upOp : ShiftOp) (r : SafeRope)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hdir1 : loOp.towardsB = false) (hdir2 : upOp.towardsB = false)
    (hcol : collapseSameShift loOp upOp = some r)
    {s : Nat} {iv' : DyadicInterval}
    (hleg : evalSafeRope (.cat (.shift loOp) (.shift upOp)) (s, []) = some iv') :
    evalSafeRope r (s, []) = some iv' := by
  unfold collapseSameShift at hcol
  cases hA : tryBranchA loOp upOp with
  | some rA =>
    rw [hA] at hcol; cases hcol
    exact inline_branchA_sound loOp upOp r hlo hup hdir1 hdir2 hA hleg
  | none =>
    rw [hA] at hcol
    exact inline_guarded_branchB_sound loOp upOp r hlo hup hdir1 hdir2 hcol hleg

/-- Combined pull-orientation soundness of `collapseSameShift` on legal integer intervals. -/
theorem collapseSameShift_pull_sound (loOp upOp : ShiftOp) (r : SafeRope)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hdir1 : loOp.towardsB = true) (hdir2 : upOp.towardsB = true)
    (hcol : collapseSameShift loOp upOp = some r)
    {s s' : Nat}
    (hleg : evalSafeRope (.cat (.shift upOp) (.shift loOp)) (s, []) = some (s', [])) :
    evalSafeRope r (s, []) = some (s', []) := by
  have hrev := (evalSafeRope_rev_iff (.cat (.shift upOp) (.shift loOp)) (s, []) (s', [])).mp hleg
  have hpush : evalSafeRope (.cat (.shift loOp.flipped) (.shift upOp.flipped)) (s', []) = some (s, []) := by
    have hfl1 : evalSafeRopeDir false (.shift loOp.flipped) = evalSafeRopeDir true (.shift loOp) := by
      funext iv; exact evalSafeRope_shift_flipped loOp iv
    have hfl2 : evalSafeRopeDir false (.shift upOp.flipped) = evalSafeRopeDir true (.shift upOp) := by
      funext iv; exact evalSafeRope_shift_flipped upOp iv
    simpa [evalSafeRope, evalSafeRopeDir, hfl1, hfl2] using hrev
  have hcol' := collapseSameShift_flipped loOp upOp r hcol
  have hres := collapseSameShift_push_sound loOp.flipped upOp.flipped (revSafe r) hlo hup
    (by simp [ShiftOp.flipped, hdir1]) (by simp [ShiftOp.flipped, hdir2]) hcol' hpush
  rw [revSafe_sound] at hres
  exact (evalSafeRope_rev_iff r (s, []) (s', [])).mpr hres

/-! ### 6D. Theorem 3c: Inline Disjoint Head-On Commute/Cancel Soundness (`inline_disjoint_headon_sound`) -/

private theorem popZeros_shift_slot (m k d : Nat) (bs : List Bool) :
    popZeros (m + d) k bs = (popZeros m k bs).map (fun iv => (iv.1 + d, iv.2)) := by
  induction k generalizing bs with
  | zero => simp [popZeros]
  | succ k ih =>
    cases bs with
    | nil => simp [popZeros]
    | cons b bs' =>
      cases b
      · simpa [popZeros] using ih bs'
      · simp [popZeros]; omega

private theorem popZeros_slot_ge {m k : Nat} {bs : List Bool} {s' : Nat} {bs' : List Bool}
    (h : popZeros m k bs = some (s', bs')) : m ≤ s' := by
  induction k generalizing bs with
  | zero => simp [popZeros] at h; omega
  | succ k ih =>
    cases bs with
    | nil => simp [popZeros] at h
    | cons b bs'' =>
      cases b
      · exact ih h
      · simp [popZeros] at h; omega

private theorem evalSpos_push_shift (m k d s : Nat) (bs : List Bool) (hs : s ≥ d) :
    evalSpos .push (m + d) k (s, bs) =
      (evalSpos .push m k (s - d, bs)).map (fun iv => (iv.1 + d, iv.2)) := by
  simp only [evalSpos]
  by_cases hlt : s < m + d
  · have h1 : s - d < m := by omega
    have h2 : s - d + d = s := by omega
    simp [hlt, h1, h2]
  · by_cases heq : s = m + d
    · subst heq
      have h2 : m + d - d = m := by omega
      simp [hlt, h2, popZeros_shift_slot]
    · have h1 : ¬ (s - d < m) := by omega
      have h2 : ¬ (s - d = m) := by omega
      have h3 : s - d + k + d = s + k := by omega
      simp [hlt, heq, h1, h2, h3]

private theorem evalSneg_push_shift (lo k d s : Nat) (bs : List Bool) (hs : s ≥ d) :
    evalSneg .push (lo + d) k (s, bs) =
      (evalSneg .push lo k (s - d, bs)).map (fun iv => (iv.1 + d, iv.2)) := by
  simp only [evalSneg]
  by_cases hlt : s < lo + d
  · have h1 : s - d < lo := by omega
    have h2 : s - d + d = s := by omega
    simp [hlt, h1, h2]
  · by_cases hkill : s < lo + d + k
    · have h1 : ¬ (s - d < lo) := by omega
      have h2 : s - d < lo + k := by omega
      simp [hlt, hkill, h1, h2]
    · have h1 : ¬ (s - d < lo) := by omega
      have h2 : ¬ (s - d < lo + k) := by omega
      have h3 : s - d - k + d = s - k := by omega
      simp [hlt, hkill, h1, h2, h3]

private theorem evalShiftOp_push_shift (op : ShiftOp) (d : Nat) (hdir : op.towardsB = false)
    (s : Nat) (bs : List Bool) (hs : s ≥ d) :
    evalShiftOpDir false ⟨op.m + d, op.delta, op.lo + d, op.safe, false⟩ (s, bs) =
      (evalShiftOpDir false op (s - d, bs)).map (fun iv => (iv.1 + d, iv.2)) := by
  unfold evalShiftOpDir
  by_cases hpos : op.delta > 0
  · simp only [hpos, hdir, Bool.false_eq_true, ↓reduceIte]
    exact evalSpos_push_shift op.m op.delta.toNat d s bs hs
  · simp only [hpos, hdir, Bool.false_eq_true, ↓reduceIte]
    exact evalSneg_push_shift op.lo (-op.delta).toNat d s bs hs

private theorem evalShiftOp_push_ge_lo {op : ShiftOp} (hv : op.Valid) (hdir : op.towardsB = false)
    {s s' : Nat} {bs bs' : List Bool} (hs : s ≥ op.lo)
    (h : evalShiftOpDir false op (s, bs) = some (s', bs')) : op.lo ≤ s' := by
  rcases hv with ⟨_, hlo_m, hpos_lo, _⟩
  unfold evalShiftOpDir at h
  by_cases hpos : op.delta > 0
  · have hlo_eq := hpos_lo hpos
    simp only [hpos, hdir, Bool.false_eq_true, ↓reduceIte, evalSpos] at h
    by_cases hlt : s < op.m
    · omega
    · by_cases heq : s = op.m
      · simp only [heq, Nat.lt_irrefl, ↓reduceIte] at h
        have hge : op.m ≤ s' := popZeros_slot_ge h
        omega
      · simp only [hlt, heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        omega
  · simp only [hpos, hdir, Bool.false_eq_true, ↓reduceIte, evalSneg] at h
    have h1 : ¬ (s < op.lo) := by omega
    simp only [h1, ↓reduceIte] at h
    by_cases hkill : s < op.lo + (-op.delta).toNat
    · simp [hkill] at h
    · simp only [hkill, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      omega

private theorem disjoint_headon_case1 (op1 op2 : ShiftOp)
    (h1 : op1.Valid) (h2 : op2.Valid)
    (htb1 : op1.towardsB = true) (htb2 : op2.towardsB = false)
    (hdisj : op1.m < op2.lo)
    (hlo_guard : (op1.lo : Int) ≤ (op2.lo : Int) + op1.delta)
    (hm_nonneg : 0 ≤ (op2.m : Int) + op1.delta)
    (iv : DyadicInterval) :
    let op2' : ShiftOp := ⟨((op2.m : Int) + op1.delta).toNat, op2.delta,
                           ((op2.lo : Int) + op1.delta).toNat, op2.safe, false⟩
    evalSafeRope (.cat (.shift op2') (.shift op1)) iv =
      evalSafeRope (.cat (.shift op1) (.shift op2)) iv := by
  rcases iv with ⟨s, bs⟩
  rcases h1 with ⟨h1_ne, h1_lo, h1_pos, h1_neg⟩
  rcases h2 with ⟨h2_ne, h2_lo, h2_pos, h2_neg⟩
  dsimp only
  let op2' : ShiftOp := ⟨((op2.m : Int) + op1.delta).toNat, op2.delta,
                         ((op2.lo : Int) + op1.delta).toNat, op2.safe, false⟩
  have hop2'_v : op2'.Valid := by
    dsimp [op2', ShiftOp.Valid]
    refine ⟨h2_ne, by omega, fun hp => ?_, fun hn => ?_⟩
    · have := h2_pos hp; omega
    · have := h2_neg hn; omega
  have hop2'_lo : (bboxShift op2').lo = some op2'.lo := bboxShift_lo_valid hop2'_v
  have hop2_lo : (bboxShift op2).lo = some op2.lo := bboxShift_lo_valid ⟨h2_ne, h2_lo, h2_pos, h2_neg⟩
  simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte]
  by_cases hp1 : op1.delta > 0
  · -- Subcase 1a: op1.delta > 0 (pull spos at m1 = lo1, d = op1.delta.toNat)
    have hlo1_eq : op1.lo = op1.m := h1_pos hp1
    let d : Nat := op1.delta.toNat
    have hop2'_eq : op2' = ⟨op2.m + d, op2.delta, op2.lo + d, op2.safe, false⟩ := by
      dsimp [op2', d]
      congr 1 <;> omega
    by_cases hs_lt : s < op2.lo + d
    · -- s < op2'.lo: op2' is identity on (s, bs), and op1 maps s to slot < op2.lo!
      have hbelow' : belowLo (bbox (.shift op2')).lo s := by
        simpa [bbox, hop2'_lo, op2', belowLo, d] using (by omega : s < ((op2.lo : Int) + op1.delta).toNat)
      have hop2'_id : evalShiftOpDir false op2' (s, bs) = some (s, bs) := (bbox_sound (.shift op2')).1 s bs hbelow'
      rw [hop2'_id, Option.bind_some]
      -- Now show op1(s, bs) has slot < op2.lo, so op2 is identity on it!
      have hop2_below : ∀ (s0 : Nat) (bs0 : List Bool), s0 < op2.lo →
          evalShiftOpDir false op2 (s0, bs0) = some (s0, bs0) := by
        intro s0 bs0 hs0
        have hbel : belowLo (bbox (.shift op2)).lo s0 := by simp [bbox, hop2_lo, belowLo]; omega
        exact (bbox_sound (.shift op2)).1 s0 bs0 hbel
      have h1_eval : evalShiftOpDir false op1 (s, bs) = evalSpos .pull op1.m op1.delta.toNat (s, bs) := by
        simp [evalShiftOpDir, hp1, htb1]
      rw [h1_eval]
      simp only [evalSpos]
      by_cases h1lt : s < op1.m
      · simp only [h1lt, ↓reduceIte, Option.bind_some]
        exact (hop2_below s bs (by omega)).symm
      · by_cases h1eq : s = op1.m
        · simp only [h1eq, Nat.lt_irrefl, ↓reduceIte, Option.bind_some]
          exact (hop2_below op1.m (List.replicate op1.delta.toNat false ++ bs) (by omega)).symm
        · by_cases h1le : s ≤ op1.m + op1.delta.toNat
          · simp only [h1lt, h1eq, h1le, ↓reduceIte, Option.bind_some]
            exact (hop2_below op1.m (List.replicate (op1.m + op1.delta.toNat - s) false ++ true :: bs) (by omega)).symm
          · simp only [h1lt, h1eq, h1le, ↓reduceIte, Option.bind_some]
            exact (hop2_below (s - op1.delta.toNat) bs (by omega)).symm
    · -- s ≥ op2.lo + d > op1.m + d
      have hs_ge_d : s ≥ d := by omega
      have hshift := evalShiftOp_push_shift op2 d htb2 s bs hs_ge_d
      have hop2'_eval : evalShiftOpDir false op2' (s, bs) =
          (evalShiftOpDir false op2 (s - d, bs)).map (fun iv => (iv.1 + d, iv.2)) := by
        rw [hop2'_eq]; exact hshift
      rw [hop2'_eval]
      have h1a : ¬ (s < op1.m) := by omega
      have h1b : ¬ (s = op1.m) := by omega
      have h1c : ¬ (s ≤ op1.m + op1.delta.toNat) := by omega
      have hop1_s : evalShiftOpDir false op1 (s, bs) = some (s - d, bs) := by
        simp [evalShiftOpDir, hp1, htb1, evalSpos, h1a, h1b, h1c, d]
      rw [hop1_s, Option.bind_some]
      cases hev : evalShiftOpDir false op2 (s - d, bs) with
      | none => rfl
      | some iv2 =>
        rcases iv2 with ⟨s2, bs2⟩
        simp only [Option.map_some, Option.bind_some]
        have hs2_ge : op2.lo ≤ s2 :=
          evalShiftOp_push_ge_lo ⟨h2_ne, h2_lo, h2_pos, h2_neg⟩ htb2 (by omega) hev
        have hn1 : ¬ (s2 + d < op1.m) := by omega
        have hn2 : ¬ (s2 + d = op1.m) := by omega
        have hn3 : ¬ (s2 + d ≤ op1.m + op1.delta.toNat) := by omega
        have hsub : s2 + d - op1.delta.toNat = s2 := by omega
        simp [evalShiftOpDir, hp1, htb1, evalSpos, hn1, hn2, hn3, hsub]
  · -- Subcase 1b: op1.delta < 0 (pull sneg at lo1, k = (-op1.delta).toNat)
    have hneg1 : op1.delta < 0 := by omega
    let k : Nat := (-op1.delta).toNat
    have hop2_eq : op2 = ⟨op2'.m + k, op2'.delta, op2'.lo + k, op2'.safe, false⟩ := by
      rcases op2 with ⟨m2, d2, lo2, sf2, tb2⟩
      dsimp only [op2', k] at htb2 hlo_guard hm_nonneg ⊢
      subst htb2
      congr 1 <;> omega
    by_cases hs_lt : s < op2'.lo
    · -- s < op2'.lo: op2' is identity on (s, bs), and op1(s) < op2.lo so op2 is identity on op1(s)!
      have hbelow' : belowLo (bbox (.shift op2')).lo s := by
        simpa [bbox, hop2'_lo, belowLo] using hs_lt
      have hop2'_id : evalShiftOpDir false op2' (s, bs) = some (s, bs) := (bbox_sound (.shift op2')).1 s bs hbelow'
      rw [hop2'_id, Option.bind_some]
      have hop2_below : ∀ (s0 : Nat) (bs0 : List Bool), s0 < op2.lo →
          evalShiftOpDir false op2 (s0, bs0) = some (s0, bs0) := by
        intro s0 bs0 hs0
        have hbel : belowLo (bbox (.shift op2)).lo s0 := by simp [bbox, hop2_lo, belowLo]; omega
        exact (bbox_sound (.shift op2)).1 s0 bs0 hbel
      have h1_eval : evalShiftOpDir false op1 (s, bs) = evalSneg .pull op1.lo (-op1.delta).toNat (s, bs) := by
        simp [evalShiftOpDir, hp1, htb1]
      rw [h1_eval]
      simp only [evalSneg]
      by_cases h1lt : s < op1.lo
      · simp only [h1lt, ↓reduceIte, Option.bind_some]
        exact (hop2_below s bs (by omega)).symm
      · simp only [h1lt, ↓reduceIte, Option.bind_some]
        have hs_add : s + (-op1.delta).toNat < op2.lo := by dsimp [op2'] at hs_lt; omega
        exact (hop2_below (s + (-op1.delta).toNat) bs hs_add).symm
    · -- s ≥ op2'.lo ≥ op1.lo
      have hs_ge_lo1 : ¬ (s < op1.lo) := by dsimp [op2'] at hs_lt; omega
      have hop1_s : evalShiftOpDir false op1 (s, bs) = some (s + k, bs) := by
        simp [evalShiftOpDir, hp1, htb1, evalSneg, hs_ge_lo1, k]
      rw [hop1_s, Option.bind_some]
      have hshift := evalShiftOp_push_shift op2' k rfl (s + k) bs (by omega)
      have hsub : s + k - k = s := by omega
      rw [hsub] at hshift
      have hop2_rhs : evalShiftOpDir false op2 (s + k, bs) =
          (evalShiftOpDir false op2' (s, bs)).map (fun iv => (iv.1 + k, iv.2)) := by
        have hEq := congrArg (fun o => evalShiftOpDir false o (s + k, bs)) hop2_eq
        exact hEq.trans hshift
      rw [hop2_rhs]
      cases hev : evalShiftOpDir false op2' (s, bs) with
      | none => rfl
      | some iv2 =>
        rcases iv2 with ⟨s2, bs2⟩
        simp only [Option.map_some, Option.bind_some]
        have hs2_ge : op2'.lo ≤ s2 := evalShiftOp_push_ge_lo hop2'_v rfl (by omega) hev
        have hn1 : ¬ (s2 < op1.lo) := by dsimp [op2'] at hs2_ge; omega
        simp [evalShiftOpDir, hp1, htb1, evalSneg, hn1, k]

/-- **Theorem 3c (`inline_disjoint_headon_sound`):**
    Inline disjoint head-on commute/cancel preserves exact dyadic-interval semantics on
    EVERY `DyadicInterval` `iv = (s, bs)` (not even restricted to integer intervals!). -/
theorem inline_disjoint_headon_sound (op1 op2 : ShiftOp) (r : SafeRope)
    (h1 : op1.Valid) (h2 : op2.Valid)
    (hdisj : tryDisjointHeadOn op1 op2 = some r)
    {iv iv' : DyadicInterval}
    (hleg : evalSafeRope (.cat (.shift op1) (.shift op2)) iv = some iv') :
    evalSafeRope r iv = some iv' := by
  unfold tryDisjointHeadOn at hdisj
  split at hdisj
  · rename_i hdirs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdirs
    rcases hdirs with ⟨htb1, htb2⟩
    split at hdisj
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨⟨hm, hd⟩, hlo⟩
      cases hdisj
      have hop2_eq : evalShiftOpDir false op2 = evalShiftOpDir true op1 := by
        funext x; unfold evalShiftOpDir
        simp [htb1, htb2, hm, hd, hlo]
      simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte] at hleg ⊢
      rw [hop2_eq] at hleg
      cases h1ev : evalShiftOpDir false op1 iv with
      | none => rw [h1ev] at hleg; cases hleg
      | some mid =>
        rw [h1ev, Option.bind_some] at hleg
        have hc := evalShiftOpDir_cancel op1 false h1ev
        simp only [Bool.not_false] at hc
        rw [hc] at hleg
        exact hleg
    · split at hdisj
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨hm, hlo_g⟩, hmn⟩
        cases hdisj
        rw [disjoint_headon_case1 op1 op2 h1 h2 htb1 htb2 hm hlo_g hmn iv]
        exact hleg
      · split at hdisj
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨hm, hlo_g⟩, hmn⟩
          cases hdisj
          -- Case 2 is the exact dual of Case 1 under `rev`!
          have hrev := (evalSafeRope_rev_iff (.cat (.shift op1) (.shift op2)) iv iv').mp hleg
          have hfl1 : evalSafeRopeDir false (.shift op1.flipped) = evalSafeRopeDir true (.shift op1) := by
            funext x; exact evalSafeRope_shift_flipped op1 x
          have hfl2 : evalSafeRopeDir false (.shift op2.flipped) = evalSafeRopeDir true (.shift op2) := by
            funext x; exact evalSafeRope_shift_flipped op2 x
          have hrev' : evalSafeRope (.cat (.shift op2.flipped) (.shift op1.flipped)) iv' = some iv := by
            simpa [evalSafeRope, evalSafeRopeDir, hfl1, hfl2] using hrev
          have hcomm := disjoint_headon_case1 op2.flipped op1.flipped h2 h1
            (by simp [ShiftOp.flipped, htb2]) (by simp [ShiftOp.flipped, htb1]) hm hlo_g hmn iv'
          rw [← hcomm] at hrev'
          let op1' : ShiftOp := ⟨((op1.m : Int) + op2.delta).toNat, op1.delta,
                                 ((op1.lo : Int) + op2.delta).toNat, op1.safe, true⟩
          have hfl1' : evalSafeRopeDir true (.shift op1') =
              evalSafeRopeDir false (.shift ⟨((op1.m : Int) + op2.delta).toNat, op1.delta,
                ((op1.lo : Int) + op2.delta).toNat, op1.safe, false⟩) := by
            funext x
            simpa [op1', ShiftOp.flipped] using (evalSafeRope_shift_flipped op1' x).symm
          have hrev_out : evalSafeRope (.rev (.cat (.shift op2) (.shift op1'))) iv' = some iv := by
            simpa [evalSafeRope, evalSafeRopeDir, hfl1', hfl2, ShiftOp.flipped] using hrev'
          exact (evalSafeRope_rev_iff (.cat (.shift op2) (.shift op1')) iv iv').mpr hrev_out
        · cases hdisj
  · cases hdisj

/-- **Formalization Discovery (Machine-Checked Counterexample):**
    Proves why the non-tight guard `(op1.lo : Int) ≤ (op2.lo : Int) + op1.delta` is strictly
    required in `tryDisjointHeadOn` when `op1` is a non-tight negative shift:
    for `op1 = T(5, -2, 5, towardsB=true)` (`lo1 = 5, m1 = 5, d1 = -2`) and
    `op2 = T(6, +1, 6, towardsB=false)` (`lo2 = 6, m2 = 6, d2 = +1`), we have `op1.m < op2.lo`
    and `0 ≤ op2.m + op1.delta`, yet at `(4, [])` the original rope gives `some (4, [])`
    while the unguarded commuted rope gives `none`! -/
theorem disjoint_headon_nontight_counterexample :
    let op1 : ShiftOp := ⟨5, -2, 5, true, true⟩
    let op2 : ShiftOp := ⟨6, 1, 6, true, false⟩
    let op2_unguarded : ShiftOp := ⟨4, 1, 4, true, false⟩
    op1.Valid ∧ op2.Valid ∧ op1.m < op2.lo ∧
    evalSafeRope (.cat (.shift op1) (.shift op2)) (4, []) = some (4, []) ∧
    evalSafeRope (.cat (.shift op2_unguarded) (.shift op1)) (4, []) = none := by
  dsimp [ShiftOp.Valid]
  refine ⟨⟨by omega, by omega, fun h => by omega, fun _ => by omega⟩,
          ⟨by omega, by omega, fun _ => rfl, fun h => by omega⟩,
          by omega, by decide, by decide⟩

/-! ## 7. Theorem 4: Full Soundness of Unified `catSafe` (`catSafe_sound`) -/

/-- **Theorem 4 (`catSafe_sound`):**
    Full soundness of unified `catSafe`: for ALL valid `SafeRope`s `a, b` and EVERY legal
    integer-to-integer transport `evalSafeRope (.cat a b) (s, []) = some (s', [])`,
    `evalSafeRope (catSafe a b) (s, []) = some (s', [])`! -/
theorem catSafe_sound (a b : SafeRope) (ha : a.Valid) (hb : b.Valid)
    {s s' : Nat} (h : evalSafeRope (.cat a b) (s, []) = some (s', [])) :
    evalSafeRope (catSafe a b) (s, []) = some (s', []) := by
  unfold catSafe
  by_cases ha_id : (a == .id) = true
  · have hEq : a = .id := beq_iff_eq.mp ha_id
    subst hEq; simpa [evalSafeRope_id_cat] using h
  · simp only [ha_id, Bool.false_eq_true, ↓reduceIte]
    by_cases hb_id : (b == .id) = true
    · have hEq : b = .id := beq_iff_eq.mp hb_id
      subst hEq; simpa [evalSafeRope_cat_id] using h
    · simp only [hb_id, Bool.false_eq_true, ↓reduceIte]
      by_cases hmir : (a == revSafe b || b == revSafe a) = true
      · simp only [hmir, ↓reduceIte]
        simp only [Bool.or_eq_true, beq_iff_eq] at hmir
        rcases hmir with rfl | rfl
        · -- a = revSafe b
          simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte] at h
          cases h1 : evalSafeRopeDir false (revSafe b) (s, []) with
          | none => rw [h1] at h; cases h
          | some mid =>
            have hc := revSafe_inv_sound_left b h1
            simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte] at hc
            rw [hc] at h; exact h
        · -- b = revSafe a
          simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte] at h
          cases h1 : evalSafeRopeDir false a (s, []) with
          | none => rw [h1] at h; cases h
          | some mid =>
            have hc := revSafe_inv_sound a h1
            simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte] at hc
            rw [hc] at h; exact h
      · simp only [hmir, Bool.false_eq_true, ↓reduceIte]
        cases a with
        | id => exact absurd rfl ha_id
        | rev x =>
          by_cases hxy : (x == b) = true
          · have hEq : x = b := beq_iff_eq.mp hxy
            subst hEq
            simp only [hxy, ↓reduceIte]
            simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h
            cases h1 : evalSafeRopeDir true x (s, []) with
            | none => rw [h1] at h; cases h
            | some mid =>
              rw [h1, Option.bind_some] at h
              have hc := evalSafeRopeDir_cancel x true h1
              simp only [Bool.not_true] at hc
              rw [hc] at h; exact h
          · simp only [hxy, Bool.false_eq_true, ↓reduceIte]; exact h
        | shift op1 =>
          cases b with
          | id => exact absurd rfl hb_id
          | rev y =>
            by_cases hxy : (SafeRope.shift op1 == y) = true
            · have hEq : SafeRope.shift op1 = y := beq_iff_eq.mp hxy
              subst hEq
              simp only [hxy, ↓reduceIte]
              have hcat : (evalSafeRopeDir false (.shift op1) (s, [])).bind
                  (evalSafeRopeDir true (.shift op1)) = some (s', []) := h
              cases h1 : evalSafeRopeDir false (.shift op1) (s, []) with
              | none => rw [h1] at hcat; cases hcat
              | some mid =>
                rw [h1, Option.bind_some] at hcat
                have hc := evalSafeRopeDir_cancel (.shift op1) false h1
                simp only [Bool.not_false] at hc
                rw [hc] at hcat; exact hcat
            · simp only [hxy, Bool.false_eq_true, ↓reduceIte]; exact h
          | shift op2 =>
            by_cases h12 : (op1.towardsB && !op2.towardsB) = true
            · simp only [h12, ↓reduceIte]
              cases hd : tryDisjointHeadOn op1 op2 with
              | none => simpa [Option.getD] using h
              | some r =>
                simpa [Option.getD] using inline_disjoint_headon_sound op1 op2 r ha hb hd h
            · simp only [h12, Bool.false_eq_true, ↓reduceIte]
              by_cases h21 : (!op1.towardsB && op2.towardsB) = true
              · simp only [h21, ↓reduceIte]
                by_cases heq : (op1.m == op2.m && op1.delta == op2.delta && op1.lo == op2.lo) = true
                · simp only [heq, ↓reduceIte]
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h21
                  simp only [Bool.and_eq_true, beq_iff_eq] at heq
                  rcases heq with ⟨⟨hm, hd⟩, hlo⟩
                  have hop2_eq : evalShiftOpDir false op2 = evalShiftOpDir true op1 := by
                    funext x; unfold evalShiftOpDir
                    simp [h21.1, h21.2, hm, hd, hlo]
                  simp only [evalSafeRope, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  rw [hop2_eq] at h
                  cases h1ev : evalShiftOpDir false op1 (s, []) with
                  | none => rw [h1ev] at h; cases h
                  | some mid =>
                    rw [h1ev, Option.bind_some] at h
                    have hc := evalShiftOpDir_cancel op1 false h1ev
                    simp only [Bool.not_false] at hc
                    rw [hc] at h; exact h
                · simp only [heq, Bool.false_eq_true, ↓reduceIte]; exact h
              · simp only [h21, Bool.false_eq_true, ↓reduceIte]
                cases htb1 : op1.towardsB <;> cases htb2 : op2.towardsB
                · -- both false (push)
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hc : collapseSameShift op1 op2 with
                  | none => simpa [Option.getD] using h
                  | some r =>
                    simpa [Option.getD] using
                      collapseSameShift_push_sound op1 op2 r ha hb htb1 htb2 hc h
                · simp [htb1, htb2] at h21
                · simp [htb1, htb2] at h12
                · -- both true (pull)
                  simp only [↓reduceIte]
                  cases hc : collapseSameShift op2 op1 with
                  | none => simpa [Option.getD] using h
                  | some r =>
                    simpa [Option.getD] using
                      collapseSameShift_pull_sound op2 op1 r hb ha htb2 htb1 hc h
          | cat l2 r2 => exact h
        | cat l1 r1 =>
          cases b with
          | rev y =>
            by_cases hxy : (SafeRope.cat l1 r1 == y) = true
            · have hEq : SafeRope.cat l1 r1 = y := beq_iff_eq.mp hxy
              subst hEq
              simp only [hxy, ↓reduceIte]
              have hcat : (evalSafeRopeDir false (.cat l1 r1) (s, [])).bind
                  (evalSafeRopeDir true (.cat l1 r1)) = some (s', []) := h
              cases h1 : evalSafeRopeDir false (.cat l1 r1) (s, []) with
              | none => rw [h1] at hcat; cases hcat
              | some mid =>
                rw [h1, Option.bind_some] at hcat
                have hc := evalSafeRopeDir_cancel (.cat l1 r1) false h1
                simp only [Bool.not_false] at hc
                rw [hc] at hcat; exact hcat
            · simp only [hxy, Bool.false_eq_true, ↓reduceIte]; exact h
          | _ => exact h

/-! ## 8. Theorem 5: Fast Integer-Only Push Evaluation vs Full Dyadic `evalSafeRope` (`allSafe_fast_eval_eq`) -/

/-- Effective push-orientation predicate: every `shift` leaf in `r` evaluates in the
    forward `push` direction (`towardsB = false` under effective flip parity). -/
def SafeRope.isPushDir (flipped : Bool) : SafeRope → Bool
  | .id        => true
  | .shift op  => if flipped then op.towardsB else !op.towardsB
  | .cat l r   => l.isPushDir flipped && r.isPushDir flipped
  | .rev child => child.isPushDir (!flipped)

def SafeRope.isPushOnly (r : SafeRope) : Bool :=
  r.isPushDir false

/-- Fast integer-only evaluator for a single `ShiftOp` (zero `List Bool` / zero `BitSLP`!). -/
def evalFastShiftDir (flipped : Bool) (op : ShiftOp) (s : Nat) : Option Nat :=
  let tb : Bool := if flipped then !op.towardsB else op.towardsB
  if !tb then
    if op.delta > 0 then
      if s < op.m then some s
      else if s = op.m then none
      else some (s + op.delta.toNat)
    else
      if s < op.lo then some s
      else if s < op.lo + (-op.delta).toNat then none
      else some (s - (-op.delta).toNat)
  else
    if op.delta > 0 then
      if s < op.m then some s
      else if s ≤ op.m + op.delta.toNat then none
      else some (s - op.delta.toNat)
    else
      if s < op.lo then some s
      else some (s + (-op.delta).toNat)

/-- Fast integer-only evaluator for any `SafeRope` (zero dyadic bit-strings!). -/
def evalFastDir (flipped : Bool) : SafeRope → Nat → Option Nat
  | .id, s => some s
  | .shift op, s => evalFastShiftDir flipped op s
  | .cat l r, s =>
    if flipped then (evalFastDir true r s).bind (evalFastDir true l)
    else (evalFastDir false l s).bind (evalFastDir false r)
  | .rev child, s => evalFastDir (!flipped) child s

def evalFastSafeRope (r : SafeRope) (s : Nat) : Option Nat :=
  evalFastDir false r s

/-- Soundness of fast integer-only evaluation on ANY `SafeRope` (even mixed polarity!):
    whenever `evalFastSafeRope r s = some s'`, full dyadic `evalSafeRope r (s, []) = some (s', [])`. -/
theorem evalFastDir_sound (r : SafeRope) :
    ∀ (f : Bool) {s s' : Nat},
      evalFastDir f r s = some s' → evalSafeRopeDir f r (s, []) = some (s', []) := by
  induction r with
  | id =>
    intro f s s' h; simp [evalFastDir, evalSafeRopeDir] at h ⊢; exact h
  | shift op =>
    intro f s s' h
    unfold evalFastDir evalFastShiftDir at h
    unfold evalSafeRopeDir evalShiftOpDir
    cases f <;> cases htb : op.towardsB <;> by_cases hpos : op.delta > 0 <;>
      simp only [htb, hpos, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
                 evalSpos, evalSneg] at h ⊢
    · -- f=false, tb=false (push), delta>0
      by_cases h1 : s < op.m
      · simp [h1] at h ⊢; exact h
      · by_cases h2 : s = op.m
        · simp [h2] at h
        · simp [h1, h2] at h ⊢; exact h
    · -- f=false, tb=false (push), delta<=0
      by_cases h1 : s < op.lo
      · simp [h1] at h ⊢; exact h
      · by_cases h2 : s < op.lo + (-op.delta).toNat
        · simp [h1, h2] at h
        · simp [h1, h2] at h ⊢; exact h
    · -- f=false, tb=true (pull), delta>0
      by_cases h1 : s < op.m
      · simp [h1] at h ⊢; exact h
      · by_cases h2 : s ≤ op.m + op.delta.toNat
        · simp [h1, h2] at h
        · have hne : ¬ (s = op.m) := by omega
          simp [h1, h2, hne] at h ⊢; exact h
    · -- f=false, tb=true (pull), delta<=0
      by_cases h1 : s < op.lo <;> (simp [h1] at h ⊢; exact h)
    · -- f=true, tb=false (pull), delta>0
      by_cases h1 : s < op.m
      · simp [h1] at h ⊢; exact h
      · by_cases h2 : s ≤ op.m + op.delta.toNat
        · simp [h1, h2] at h
        · have hne : ¬ (s = op.m) := by omega
          simp [h1, h2, hne] at h ⊢; exact h
    · -- f=true, tb=false (pull), delta<=0
      by_cases h1 : s < op.lo <;> (simp [h1] at h ⊢; exact h)
    · -- f=true, tb=true (push), delta>0
      by_cases h1 : s < op.m
      · simp [h1] at h ⊢; exact h
      · by_cases h2 : s = op.m
        · simp [h2] at h
        · simp [h1, h2] at h ⊢; exact h
    · -- f=true, tb=true (push), delta<=0
      by_cases h1 : s < op.lo
      · simp [h1] at h ⊢; exact h
      · by_cases h2 : s < op.lo + (-op.delta).toNat
        · simp [h1, h2] at h
        · simp [h1, h2] at h ⊢; exact h
  | cat l r ihl ihr =>
    intro f s s' h
    cases f
    · simp only [evalFastDir, evalSafeRopeDir, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h1 : evalFastDir false l s with
      | none => rw [h1] at h; cases h
      | some mid =>
        rw [h1, Option.bind_some] at h
        rw [ihl false h1, Option.bind_some]
        exact ihr false h
    · simp only [evalFastDir, evalSafeRopeDir, ↓reduceIte] at h ⊢
      cases h1 : evalFastDir true r s with
      | none => rw [h1] at h; cases h
      | some mid =>
        rw [h1, Option.bind_some] at h
        rw [ihr true h1, Option.bind_some]
        exact ihl true h
  | rev child ih =>
    intro f s s' h
    exact ih (!f) h

/-- Exact equivalence of fast integer-only push evaluation and full dyadic evaluation
    for every push-oriented `SafeRope` (including `none = none`!). -/
private theorem evalSafeRopeDir_eq_fast_push (r : SafeRope) :
    ∀ (f : Bool), r.isPushDir f = true → ∀ (s : Nat),
      evalSafeRopeDir f r (s, []) = (evalFastDir f r s).map (fun s' => (s', [])) := by
  induction r with
  | id => intro f _ s; rfl
  | shift op =>
    intro f hpush s
    unfold SafeRope.isPushDir at hpush
    unfold evalSafeRopeDir evalShiftOpDir evalFastDir evalFastShiftDir
    cases f <;> cases htb : op.towardsB <;> simp only [htb] at hpush
    · -- f=false, tb=false (push)
      by_cases hpos : op.delta > 0
      · simp only [hpos, Bool.false_eq_true, Bool.not_false, ↓reduceIte, evalSpos]
        by_cases h1 : s < op.m
        · simp [h1]
        · by_cases h2 : s = op.m
          · obtain ⟨k', hk'⟩ : ∃ k', op.delta.toNat = k' + 1 := ⟨op.delta.toNat - 1, by omega⟩
            simp [h2, hk', popZeros]
          · simp [h1, h2]
      · simp only [hpos, Bool.false_eq_true, Bool.not_false, ↓reduceIte, evalSneg]
        by_cases h1 : s < op.lo
        · simp [h1]
        · by_cases h2 : s < op.lo + (-op.delta).toNat <;> simp [h1, h2]
    · cases hpush
    · cases hpush
    · -- f=true, tb=true (effective push)
      by_cases hpos : op.delta > 0
      · simp only [hpos, Bool.not_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte, evalSpos]
        by_cases h1 : s < op.m
        · simp [h1]
        · by_cases h2 : s = op.m
          · obtain ⟨k', hk'⟩ : ∃ k', op.delta.toNat = k' + 1 := ⟨op.delta.toNat - 1, by omega⟩
            simp [h2, hk', popZeros]
          · simp [h1, h2]
      · simp only [hpos, Bool.not_true, Bool.false_eq_true, Bool.not_false, ↓reduceIte, evalSneg]
        by_cases h1 : s < op.lo
        · simp [h1]
        · by_cases h2 : s < op.lo + (-op.delta).toNat <;> simp [h1, h2]
  | cat l r ihl ihr =>
    intro f hpush s
    simp only [SafeRope.isPushDir, Bool.and_eq_true] at hpush
    cases f
    · simp only [evalSafeRopeDir, evalFastDir, Bool.false_eq_true, ↓reduceIte]
      rw [ihl false hpush.1 s]
      cases evalFastDir false l s with
      | none => rfl
      | some mid => exact ihr false hpush.2 mid
    · simp only [evalSafeRopeDir, evalFastDir, ↓reduceIte]
      rw [ihr true hpush.2 s]
      cases evalFastDir true r s with
      | none => rfl
      | some mid => exact ihl true hpush.1 mid
  | rev child ih =>
    intro f hpush s
    exact ih (!f) hpush s

/-- **Theorem 5a (`allSafe_fast_eval_eq`):**
    Whenever `r.allSafe = true` and `r.isPushOnly = true` (every `t-safe` push rope),
    fast integer-only push evaluation `evalFastSafeRope r s` agrees EXACTLY with full
    dyadic `evalSafeRope r (s, [])` on EVERY integer interval `(s, [])`! -/
theorem allSafe_fast_eval_eq (r : SafeRope) (_hsafe : r.allSafe = true)
    (hpush : r.isPushOnly = true) (s : Nat) :
    evalSafeRope r (s, []) = (evalFastSafeRope r s).map (fun s' => (s', [])) :=
  evalSafeRopeDir_eq_fast_push r false hpush s

/-- Flatten any `SafeRope` into its oriented list of `ShiftOp`s (matching `SafeRopeArena._flatten`). -/
def SafeRope.flattenDir (flipped : Bool) : SafeRope → List ShiftOp
  | .id        => []
  | .shift op  => [if flipped then op.flipped else op]
  | .cat l r   => if flipped then r.flattenDir true ++ l.flattenDir true
                  else l.flattenDir false ++ r.flattenDir false
  | .rev child => child.flattenDir (!flipped)

def SafeRope.flatten (r : SafeRope) : List ShiftOp :=
  r.flattenDir false

/-- Legal integer domain predicate along a chain of `ShiftOp`s. -/
def ChainLegalDom : List ShiftOp → Nat → Prop
  | [], _ => True
  | op :: ops, s =>
    op.Valid ∧ op.towardsB = false ∧ op.LegalDom s ∧
    ∀ s', op.eval s = some s' → ChainLegalDom ops s'

private theorem evalFastShift_eq_shiftEval (op : ShiftOp) (hv : op.Valid)
    (hdir : op.towardsB = false) {s : Nat} (hleg : op.LegalDom s) :
    evalFastShiftDir false op s = op.eval s := by
  rcases hv with ⟨_, hlo_m, hpos_lo, _⟩
  unfold evalFastShiftDir ShiftOp.eval
  simp only [hdir, Bool.not_false]
  by_cases hpos : op.delta > 0
  · have hlo_eq := hpos_lo hpos
    simp only [hpos, ↓reduceIte]
    rcases hleg with hlt | ⟨hgt, _⟩
    · have h1 : s < op.m := by omega
      simp [hlt, h1]
    · have h1 : ¬ (s < op.m) := by omega
      have h2 : ¬ (s = op.m) := by omega
      have h3 : ¬ (s < op.lo) := by omega
      have hr : (s : Int) + op.delta ≥ 0 := by omega
      have hto : ((s : Int) + op.delta).toNat = s + op.delta.toNat := by omega
      simp [h1, h2, h3, hgt, hr, hto]
  · have hneg : op.delta < 0 := by omega
    simp only [hpos, ↓reduceIte]
    rcases hleg with hlt | ⟨hgt, hdom⟩
    · simp [hlt]
    · have hge := hdom hneg
      have h1 : ¬ (s < op.lo) := by omega
      have h2 : ¬ (s < op.lo + (-op.delta).toNat) := by omega
      have hr : (s : Int) + op.delta ≥ 0 := by omega
      have hto : ((s : Int) + op.delta).toNat = s - (-op.delta).toNat := by omega
      simp [h1, h2, hgt, hr, hto]

private theorem evalFastDir_eq_evalChain (r : SafeRope) :
    ∀ (f : Bool) {s : Nat},
      ChainLegalDom (r.flattenDir f) s →
      evalFastDir f r s = evalChain (r.flattenDir f) s := by
  induction r with
  | id => intro f s _; rfl
  | shift op =>
    intro f s hleg
    simp only [SafeRope.flattenDir, ChainLegalDom] at hleg
    rcases hleg with ⟨hv, hdir, hdom, _⟩
    simp only [evalFastDir, SafeRope.flattenDir, evalChain]
    have h1 : evalFastShiftDir f op s = evalFastShiftDir false (if f then op.flipped else op) s := by
      cases f <;> simp [evalFastShiftDir, ShiftOp.flipped]
    rw [h1, evalFastShift_eq_shiftEval _ hv hdir hdom]
    cases (if f then op.flipped else op).eval s <;> rfl
  | cat l r ihl ihr =>
    intro f s hleg
    have chainAppend : ∀ xs ys s, ChainLegalDom (xs ++ ys) s →
        ChainLegalDom xs s ∧ ∀ s', evalChain xs s = some s' → ChainLegalDom ys s' := by
      intro xs ys
      induction xs with
      | nil => intro s h; exact ⟨trivial, fun s' hs' => by cases hs'; exact h⟩
      | cons x xs ih =>
        intro s h
        rcases h with ⟨hv, hd, hdom, hnext⟩
        refine ⟨⟨hv, hd, hdom, fun s1 hs1 => (ih s1 (hnext s1 hs1)).1⟩, fun s' hs' => ?_⟩
        simp only [evalChain] at hs'
        cases h1 : x.eval s with
        | none => rw [h1] at hs'; cases hs'
        | some mid =>
          rw [h1, Option.bind_some] at hs'
          exact (ih mid (hnext mid h1)).2 s' hs'
    cases f
    · simp only [SafeRope.flattenDir, Bool.false_eq_true, ↓reduceIte] at hleg ⊢
      have ⟨hl, hr⟩ := chainAppend _ _ s hleg
      simp only [evalFastDir, Bool.false_eq_true, ↓reduceIte, evalChain_append]
      rw [ihl false hl]
      cases h1 : evalChain (l.flattenDir false) s with
      | none => rfl
      | some mid => exact ihr false (hr mid h1)
    · simp only [SafeRope.flattenDir, ↓reduceIte] at hleg ⊢
      have ⟨hr, hl⟩ := chainAppend _ _ s hleg
      simp only [evalFastDir, ↓reduceIte, evalChain_append]
      rw [ihr true hr]
      cases h1 : evalChain (r.flattenDir true) s with
      | none => rfl
      | some mid => exact ihl true (hl mid h1)
  | rev child ih =>
    intro f s hleg
    exact ih (!f) hleg

/-- **Theorem 5b (`allSafe_evalChain_eq`):**
    Whenever `r.allSafe = true`, `r.isPushOnly = true`, and `s` lies in the legal integer
    domain `ChainLegalDom r.flatten s` of `r`'s flattened `ShiftOp` sequence, `SafeRopeArena.push_through`'s
    integer `ShiftOp.eval` loop (`evalChain r.flatten s`) equals full dyadic `evalSafeRope r (s, [])`! -/
theorem allSafe_evalChain_eq (r : SafeRope) (hsafe : r.allSafe = true)
    (hpush : r.isPushOnly = true) {s : Nat} (hleg : ChainLegalDom r.flatten s) :
    evalSafeRope r (s, []) = (evalChain r.flatten s).map (fun s' => (s', [])) := by
  rw [allSafe_fast_eval_eq r hsafe hpush s, evalFastSafeRope, evalFastDir_eq_evalChain r false hleg]
  rfl

end S8S10.UnifiedSafeRope
