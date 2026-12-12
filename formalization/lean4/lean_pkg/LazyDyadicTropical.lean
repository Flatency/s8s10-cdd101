/-!
# Lazy Dyadic Tropical Ropes: Formalization of Theorem A, 3-Int Bounding Box & Exact `spos`/`sneg` Bijectivity

Self-contained, zero-`sorry` Lean 4.24.0 formalization module for Track A of the
S8S10 optimal-reduction bookkeeping project (`proto5_s8s10.py` & Sprint 10 Subagent 8).

## Main Formalized Results
1. **Dyadic Interval Algebra (`DyadicInterval := Nat × List Bool`)**:
   - Exact lexicographic disjointness `ivLt` and strict dyadic overlap `ivOverlap`,
     with complete four-way partition (`iv_partition`: equal / `ivLt` / `ivGt` / `ivOverlap`).
2. **Elementary AG98 Generators & Exact Partial Inverses**:
   - `evalGen : Dir → Gen → Nat → DyadicInterval → Option DyadicInterval`.
   - `evalGen_rev_cancel`: `push` (`'<'`, pushforward) and `pull` (`'>'`, pullback) of the
     same generator are exact partial inverses.
3. **Lazy Dyadic Tropical Rope DAG AST (`Rope`)**:
   - Constructors `id`, `leaf`, `spos`, `sneg`, `cat`, `rev` matching `RopeArena` in `proto5_s8s10.py`.
   - `evalRope_cat_rev_cancel` & `evalRope_rev_cat_cancel`: exact inverse cancellation
     justifying Prototype 5's `R · rev(R) = id` peephole.
4. **Exact 3-Integer Tropical Bounding Box (`bbox`)**:
   - Exact `O(1)`-updatable triple `(lo : Option Nat, ts : Int, sh : Int)` matching `RopeNode`.
   - `bbox_valid` (`0 ≤ ts ∧ 0 ≤ ts + sh`), `bboxCat_assoc`.
   - `bbox_sound`: for EVERY `Rope` and EVERY `iv = (s, bs)`:
     * `belowLo (bbox r).lo s → evalRope r (s, bs) = some (s, bs)`
     * `(bbox r).ts ≤ (s : Int) → evalRope r (s, bs) = some (((s : Int) + (bbox r).sh).toNat, bs)`
5. **Exact Pointwise Bijectivity of `O(1)` Promoted Leaves `spos` & `sneg`**:
   - `eval_spos_eq_iter_B`: `spos d m k` is pointwise identical to `k`-fold iterated `B_m`.
   - `eval_sneg_eq_iter_C`: `sneg d lo k` is pointwise identical to `k`-fold iterated `C_lo`.
6. **Theorem A (Core Ore-Crossing & Multi-Step Reduction Invariance)**:
   - `ore_cross_invariance`: for EVERY legal elementary AG98 head-on pair `(g1, i1)` vs `(g2, i2)`,
     evaluating the unreduced head-on zig-zag `[(.pull, g1, i1), (.push, g2, i2)]` is
     pointwise identical (including exact domain / `none` preservation!) to evaluating its
     Ore-crossed normal form `oreCross g1 i1 g2 i2`.
   - `theoremA_ore_reduction_invariance`: multi-step Ore reduction of ANY unreduced
     bi-directional word preserves `evalOps` pointwise.
   - `evalRope_eq_flatten` & `theoremA_rope_invariance`: lifting Theorem A to arbitrary DAG `Rope`s.

## Orientation Convention (Matching `proto5_s8s10.py` & Sprint 10 Report 08)
Along a canonical directed wire `A ---> B` evaluated Left-to-Right:
- `Dir.push` (`'<'`): pushforward `φ_g` (entering principal port, exiting auxiliary port).
- `Dir.pull` (`'>'`): pullback `φ_g^♯` (entering auxiliary port, exiting principal port).
Thus a **head-on redex** `(g1 -->) (<-- g2)` is `[(.pull, g1, i1), (.push, g2, i2)]`,
and its **Ore-crossed normal form** `(<-- g2') (g1' -->)` is `[(.push, g2', i2'), (.pull, g1', i1')]`
(or `[]` on same-index cancellation `B_i >< B_i` and `C_i >< C_i`).
-/

namespace S8S10.LazyDyadicTropical

/-! ## 1. Dyadic Intervals, Disjoint Order & Strict Overlap -/

/-- A dyadic sub-interval `[s + 0.bs₂, s + 0.bs₂ + 2^{-|bs|}] ⊆ [s, s + 1]`.
    `false` encodes bit `0` (lower half); `true` encodes bit `1` (upper half). -/
abbrev DyadicInterval := Nat × List Bool

/-- `bitsOverlap a b = true` iff one of `a, b` is a strict prefix of the other. -/
def bitsOverlap : List Bool → List Bool → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => true
  | a :: as, b :: bs => if a == b then bitsOverlap as bs else false

/-- `bitsLt a b = true` iff `a` and `b` are disjoint (neither is a prefix of the other)
    and `a` is lexicographically strictly less than `b`. -/
def bitsLt : List Bool → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a == b then bitsLt as bs
    else (!a) && b

/-- Strict overlap of two dyadic intervals (same integer slot, strict prefix bitstrings). -/
def ivOverlap (a b : DyadicInterval) : Bool :=
  a.1 == b.1 && bitsOverlap a.2 b.2

/-- Strict lexicographic disjoint order on dyadic intervals (`a` lies strictly left of `b`). -/
def ivLt (a b : DyadicInterval) : Bool :=
  decide (a.1 < b.1) || (a.1 == b.1 && bitsLt a.2 b.2)

theorem bitsOverlap_symm (a b : List Bool) : bitsOverlap a b = bitsOverlap b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases x <;> cases y <;> simp [bitsOverlap, ih]

theorem ivOverlap_symm (a b : DyadicInterval) : ivOverlap a b = ivOverlap b a := by
  rcases a with ⟨sa, ba⟩
  rcases b with ⟨sb, bb⟩
  simp only [ivOverlap, bitsOverlap_symm ba bb]
  by_cases h : sa = sb
  · subst h; simp
  · have h1 : (sa == sb) = false := beq_false_of_ne h
    have h2 : (sb == sa) = false := beq_false_of_ne (Ne.symm h)
    simp [h1, h2]

theorem bits_partition (a b : List Bool) :
    (a = b ∧ bitsLt a b = false ∧ bitsLt b a = false ∧ bitsOverlap a b = false) ∨
    (a ≠ b ∧ bitsLt a b = true  ∧ bitsLt b a = false ∧ bitsOverlap a b = false) ∨
    (a ≠ b ∧ bitsLt a b = false ∧ bitsLt b a = true  ∧ bitsOverlap a b = false) ∨
    (a ≠ b ∧ bitsLt a b = false ∧ bitsLt b a = false ∧ bitsOverlap a b = true) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => left; simp [bitsLt, bitsOverlap]
    | cons y ys => right; right; right; simp [bitsLt, bitsOverlap]
  | cons x xs ih =>
    cases b with
    | nil => right; right; right; simp [bitsLt, bitsOverlap]
    | cons y ys =>
      cases x <;> cases y
      · rcases ih ys with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · left; subst h1; simp [bitsLt, bitsOverlap, h2, h4]
        · right; left; refine ⟨by intro h; cases h; exact h1 rfl, ?_, ?_, ?_⟩ <;> simp [bitsLt, bitsOverlap, h2, h3, h4]
        · right; right; left; refine ⟨by intro h; cases h; exact h1 rfl, ?_, ?_, ?_⟩ <;> simp [bitsLt, bitsOverlap, h2, h3, h4]
        · right; right; right; refine ⟨by intro h; cases h; exact h1 rfl, ?_, ?_, ?_⟩ <;> simp [bitsLt, bitsOverlap, h2, h3, h4]
      · right; left; simp [bitsLt, bitsOverlap]
      · right; right; left; simp [bitsLt, bitsOverlap]
      · rcases ih ys with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · left; subst h1; simp [bitsLt, bitsOverlap, h2, h4]
        · right; left; refine ⟨by intro h; cases h; exact h1 rfl, ?_, ?_, ?_⟩ <;> simp [bitsLt, bitsOverlap, h2, h3, h4]
        · right; right; left; refine ⟨by intro h; cases h; exact h1 rfl, ?_, ?_, ?_⟩ <;> simp [bitsLt, bitsOverlap, h2, h3, h4]
        · right; right; right; refine ⟨by intro h; cases h; exact h1 rfl, ?_, ?_, ?_⟩ <;> simp [bitsLt, bitsOverlap, h2, h3, h4]

/-- Complete four-way partition of any two dyadic intervals: equal, disjoint `<`,
    disjoint `>`, or strictly overlapping. -/
theorem iv_partition (a b : DyadicInterval) :
    (a = b ∧ ivLt a b = false ∧ ivLt b a = false ∧ ivOverlap a b = false) ∨
    (a ≠ b ∧ ivLt a b = true  ∧ ivLt b a = false ∧ ivOverlap a b = false) ∨
    (a ≠ b ∧ ivLt a b = false ∧ ivLt b a = true  ∧ ivOverlap a b = false) ∨
    (a ≠ b ∧ ivLt a b = false ∧ ivLt b a = false ∧ ivOverlap a b = true) := by
  rcases a with ⟨sa, ba⟩
  rcases b with ⟨sb, bb⟩
  by_cases hlt : sa < sb
  · right; left
    have hne : sa ≠ sb := by omega
    have hgt : ¬ (sb < sa) := by omega
    simp [ivLt, ivOverlap, hlt, hgt, hne, beq_false_of_ne hne, beq_false_of_ne (Ne.symm hne)]
  · by_cases hgt : sb < sa
    · right; right; left
      have hne : sa ≠ sb := by omega
      simp [ivLt, ivOverlap, hlt, hgt, hne, beq_false_of_ne hne, beq_false_of_ne (Ne.symm hne)]
    · have heq : sa = sb := by omega
      subst heq
      rcases bits_partition ba bb with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · left; subst h1; simp [ivLt, ivOverlap, h2, h4]
      · right; left; refine ⟨by intro h; cases h; exact h1 rfl, ?_, ?_, ?_⟩ <;> simp [ivLt, ivOverlap, h2, h3, h4]
      · right; right; left; refine ⟨by intro h; cases h; exact h1 rfl, ?_, ?_, ?_⟩ <;> simp [ivLt, ivOverlap, h2, h3, h4]
      · right; right; right; refine ⟨by intro h; cases h; exact h1 rfl, ?_, ?_, ?_⟩ <;> simp [ivLt, ivOverlap, h2, h3, h4]

/-! ## 2. Elementary AG98 Generators & Exact Partial Inverse Cancellation -/

/-- Traversal direction of an elementary AG98 generator along a directed wire:
    - `push` (`'<'`): pushforward `φ_g` (principal → aux)
    - `pull` (`'>'`): pullback `φ_g^♯` (aux → principal) -/
inductive Dir where
  | push
  | pull
  deriving Repr, DecidableEq, Inhabited

def Dir.flip : Dir → Dir
  | .push => .pull
  | .pull => .push

@[simp] theorem Dir.flip_flip (d : Dir) : d.flip.flip = d := by
  cases d <;> rfl

/-- Elementary AG98 unary control generator: bracket (`B`) or croissant (`C`). -/
inductive Gen where
  | B
  | C
  deriving Repr, DecidableEq, Inhabited

abbrev ElemOp := Dir × Gen × Nat

/-- Single-step partial transition of an elementary AG98 generator on a dyadic interval. -/
def evalGen : Dir → Gen → Nat → DyadicInterval → Option DyadicInterval
  | .push, .B, i, (s, bs) =>
    if s < i then some (s, bs)
    else if s = i then
      match bs with
      | [] => none
      | false :: bs' => some (i, bs')
      | true  :: bs' => some (i + 1, bs')
    else some (s + 1, bs)
  | .push, .C, i, (s, bs) =>
    if s < i then some (s, bs)
    else if s = i then none
    else some (s - 1, bs)
  | .pull, .B, i, (s, bs) =>
    if s < i then some (s, bs)
    else if s = i then some (i, false :: bs)
    else if s = i + 1 then some (i, true :: bs)
    else some (s - 1, bs)
  | .pull, .C, i, (s, bs) =>
    if s < i then some (s, bs)
    else some (s + 1, bs)

/-- `evalGen` inverse cancellation: applying `d` then `d.flip` recovers the input. -/
theorem evalGen_cancel (d : Dir) (g : Gen) (i : Nat) {iv iv' : DyadicInterval}
    (h : evalGen d g i iv = some iv') :
    evalGen d.flip g i iv' = some iv := by
  rcases iv with ⟨s, bs⟩
  cases d <;> cases g <;> simp only [evalGen, Dir.flip] at h ⊢
  · -- push, B
    by_cases hlt : s < i
    · simp only [hlt, ite_true, Option.some.injEq] at h; subst h
      simp [hlt]
    · by_cases heq : s = i
      · subst heq
        simp only [hlt, ite_false, ite_true] at h
        cases bs with
        | nil => cases h
        | cons b bs' =>
          cases b <;> simp only [Option.some.injEq] at h <;> subst h
          · simp
          · have h1 : ¬ (s + 1 < s) := by omega
            simp [h1]
      · simp only [hlt, heq, ite_false, Option.some.injEq] at h; subst h
        have h1 : ¬ (s + 1 < i) := by omega
        have h2 : ¬ (s + 1 = i) := by omega
        simp [h1, h2, heq]
  · -- push, C
    by_cases hlt : s < i
    · simp only [hlt, ite_true, Option.some.injEq] at h; subst h
      simp [hlt]
    · by_cases heq : s = i
      · simp [heq] at h
      · simp only [hlt, heq, ite_false, Option.some.injEq] at h; subst h
        have h1 : ¬ (s - 1 < i) := by omega
        have h2 : s - 1 + 1 = s := by omega
        simp [h1, h2]
  · -- pull, B
    by_cases hlt : s < i
    · simp only [hlt, ite_true, Option.some.injEq] at h; subst h
      simp [hlt]
    · by_cases heq : s = i
      · subst heq
        simp only [hlt, ite_false, ite_true, Option.some.injEq] at h; subst h
        simp
      · by_cases heq1 : s = i + 1
        · subst heq1
          simp only [hlt, heq, ite_false, ite_true, Option.some.injEq] at h; subst h
          simp
        · simp only [hlt, heq, heq1, ite_false, Option.some.injEq] at h; subst h
          have h1 : ¬ (s - 1 < i) := by omega
          have h2 : ¬ (s - 1 = i) := by omega
          have h3 : s - 1 + 1 = s := by omega
          simp [h1, h2, h3]
  · -- pull, C
    by_cases hlt : s < i
    · simp only [hlt, ite_true, Option.some.injEq] at h; subst h
      simp [hlt]
    · simp only [hlt, ite_false, Option.some.injEq] at h; subst h
      have h1 : ¬ (s + 1 < i) := by omega
      have h2 : ¬ (s + 1 = i) := by omega
      simp [h1, h2]

/-- Symmetric form of `evalGen_cancel`: `pull` and `push` of the same generator are
    exact partial inverses. -/
theorem evalGen_rev_cancel (d : Dir) (g : Gen) (i : Nat) {iv iv' : DyadicInterval}
    (h : evalGen d.flip g i iv = some iv') :
    evalGen d g i iv' = some iv := by
  have hc := evalGen_cancel d.flip g i h
  simpa [Dir.flip_flip] using hc

/-! ## 3. Flat Word Evaluation & Promoted Leaves (`spos` / `sneg`) -/

def evalOps : List ElemOp → DyadicInterval → Option DyadicInterval
  | [], iv => some iv
  | (d, g, i) :: ops, iv => (evalGen d g i iv).bind (evalOps ops)

def revOp (op : ElemOp) : ElemOp := (op.1.flip, op.2.1, op.2.2)

def revOps (ops : List ElemOp) : List ElemOp :=
  (ops.reverse).map revOp

theorem evalOps_append (xs ys : List ElemOp) (iv : DyadicInterval) :
    evalOps (xs ++ ys) iv = (evalOps xs iv).bind (evalOps ys) := by
  induction xs generalizing iv with
  | nil => rfl
  | cons op ops ih =>
    rcases op with ⟨d, g, i⟩
    simp only [List.cons_append, evalOps]
    cases h : evalGen d g i iv with
    | none => rfl
    | some mid => exact ih mid

theorem revOps_nil : revOps [] = [] := rfl

theorem revOps_cons (op : ElemOp) (ops : List ElemOp) :
    revOps (op :: ops) = revOps ops ++ [revOp op] := by
  simp [revOps, List.reverse_cons, List.map_append]

theorem revOps_append (xs ys : List ElemOp) :
    revOps (xs ++ ys) = revOps ys ++ revOps xs := by
  simp [revOps, List.reverse_append, List.map_append]

theorem revOp_revOp (op : ElemOp) : revOp (revOp op) = op := by
  rcases op with ⟨d, g, i⟩
  simp [revOp]

theorem revOps_revOps (ops : List ElemOp) : revOps (revOps ops) = ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [revOps_cons, revOps_append, ih]
    simp [revOps, revOp_revOp]

theorem evalOps_rev_cancel (ops : List ElemOp) {iv iv' : DyadicInterval}
    (h : evalOps ops iv = some iv') :
    evalOps (revOps ops) iv' = some iv := by
  induction ops generalizing iv iv' with
  | nil =>
    simp [evalOps] at h
    subst h
    rfl
  | cons op ops ih =>
    rcases op with ⟨d, g, i⟩
    simp only [evalOps] at h
    cases h1 : evalGen d g i iv with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      rw [revOps_cons, evalOps_append, ih h]
      simp only [Option.bind_some, evalOps, revOp]
      rw [evalGen_cancel d g i h1]
      rfl

/-- Pop up to `k` leading `false` bits from `bs` for `B_m^k` pushforward on slot `m`.
    Stopping early on a `true` bit after `z` zeros jumps to slot `m + (k - z)`. -/
def popZeros : Nat → Nat → List Bool → Option DyadicInterval
  | m, 0, bs => some (m, bs)
  | _, _ + 1, [] => none
  | m, k + 1, false :: bs => popZeros m k bs
  | m, k + 1, true  :: bs => some (m + k + 1, bs)

/-- O(1) promoted positive shift `spos d m k` (`B_m^k`). -/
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

/-- O(1) promoted negative shift `sneg d lo k` (`C_lo^k`). -/
def evalSneg : Dir → Nat → Nat → DyadicInterval → Option DyadicInterval
  | .push, lo, k, (s, bs) =>
    if s < lo then some (s, bs)
    else if s < lo + k then none
    else some (s - k, bs)
  | .pull, lo, k, (s, bs) =>
    if s < lo then some (s, bs)
    else some (s + k, bs)

private theorem replicate_append_cons (k : Nat) (a : α) (xs : List α) :
    List.replicate k a ++ (a :: xs) = List.replicate (k + 1) a ++ xs := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- **Exact `spos` Bijectivity:** `evalSpos d m k` is pointwise identical to
    `k`-fold iterated `B_m` (`evalOps (List.replicate k (d, .B, m))`). -/
theorem evalSpos_eq_iter_B (d : Dir) (m k : Nat) (iv : DyadicInterval) :
    evalSpos d m k iv = evalOps (List.replicate k (d, .B, m)) iv := by
  cases d
  · -- push
    induction k generalizing iv with
    | zero =>
      rcases iv with ⟨s, bs⟩
      simp only [evalSpos, List.replicate_zero, evalOps, popZeros, Nat.add_zero]
      by_cases hlt : s < m
      · simp [hlt]
      · by_cases heq : s = m
        · subst heq; simp
        · simp [hlt, heq]
    | succ k ih =>
      rcases iv with ⟨s, bs⟩
      simp only [List.replicate_succ, evalOps]
      by_cases hlt : s < m
      · simp only [evalSpos, evalGen, hlt, ite_true, Option.bind_some]
        rw [← ih (s, bs)]
        simp [evalSpos, hlt]
      · by_cases heq : s = m
        · subst heq
          simp only [evalSpos, evalGen, hlt, ite_false, ite_true]
          cases bs with
          | nil => rfl
          | cons b bs' =>
            cases b
            · simp only [popZeros, Option.bind_some]
              rw [← ih (s, bs')]
              simp [evalSpos]
            · simp only [popZeros, Option.bind_some]
              rw [← ih (s + 1, bs')]
              have h1 : ¬ (s + 1 < s) := by omega
              have h3 : s + 1 + k = s + k + 1 := by omega
              simp [evalSpos, h1, h3]
        · simp only [evalSpos, evalGen, hlt, heq, ite_false, Option.bind_some]
          rw [← ih (s + 1, bs)]
          have h1 : ¬ (s + 1 < m) := by omega
          have h2 : ¬ (s + 1 = m) := by omega
          have h3 : s + 1 + k = s + (k + 1) := by omega
          simp [evalSpos, h1, h2, h3]
  · -- pull
    induction k generalizing iv with
    | zero =>
      rcases iv with ⟨s, bs⟩
      simp only [evalSpos, List.replicate_zero, evalOps, Nat.add_zero, Nat.sub_zero,
        List.nil_append]
      by_cases hlt : s < m
      · simp [hlt]
      · by_cases heq : s = m
        · subst heq; simp
        · have hng : ¬ (s ≤ m) := by omega
          simp [hlt, heq, hng]
    | succ k ih =>
      rcases iv with ⟨s, bs⟩
      simp only [List.replicate_succ, evalOps]
      by_cases hlt : s < m
      · simp only [evalSpos, evalGen, hlt, ite_true, Option.bind_some]
        rw [← ih (s, bs)]
        simp [evalSpos, hlt]
      · by_cases heq : s = m
        · subst heq
          simp only [evalSpos, evalGen, hlt, ite_false, ite_true, Option.bind_some]
          rw [← ih (s, false :: bs)]
          simp [evalSpos, replicate_append_cons]
        · by_cases heq1 : s = m + 1
          · subst heq1
            have hle : m + 1 ≤ m + (k + 1) := by omega
            have hsub : m + (k + 1) - (m + 1) = k := by omega
            simp only [evalSpos, evalGen, hlt, heq, hle, hsub, ite_false, ite_true, Option.bind_some]
            rw [← ih (m, true :: bs)]
            simp [evalSpos]
          · simp only [evalGen, hlt, heq, heq1, ite_false, Option.bind_some]
            rw [← ih (s - 1, bs)]
            by_cases hle : s ≤ m + (k + 1)
            · have h1 : ¬ (s - 1 < m) := by omega
              have h2 : ¬ (s - 1 = m) := by omega
              have h3 : s - 1 ≤ m + k := by omega
              have h4 : m + k - (s - 1) = m + (k + 1) - s := by omega
              simp [evalSpos, hlt, heq, hle, h1, h2, h3, h4]
            · have h1 : ¬ (s - 1 < m) := by omega
              have h2 : ¬ (s - 1 = m) := by omega
              have h3 : ¬ (s - 1 ≤ m + k) := by omega
              have h4 : s - 1 - k = s - (k + 1) := by omega
              simp [evalSpos, hlt, heq, hle, h1, h2, h3, h4]

/-- **Exact `sneg` Bijectivity:** `evalSneg d lo k` is pointwise identical to
    `k`-fold iterated `C_lo` (`evalOps (List.replicate k (d, .C, lo))`). -/
theorem evalSneg_eq_iter_C (d : Dir) (lo k : Nat) (iv : DyadicInterval) :
    evalSneg d lo k iv = evalOps (List.replicate k (d, .C, lo)) iv := by
  cases d
  · -- push
    induction k generalizing iv with
    | zero =>
      rcases iv with ⟨s, bs⟩
      simp only [evalSneg, List.replicate_zero, evalOps, Nat.add_zero, Nat.sub_zero]
      by_cases hlt : s < lo <;> simp [hlt]
    | succ k ih =>
      rcases iv with ⟨s, bs⟩
      simp only [List.replicate_succ, evalOps]
      by_cases hlt : s < lo
      · simp only [evalSneg, evalGen, hlt, ite_true, Option.bind_some]
        rw [← ih (s, bs)]
        simp [evalSneg, hlt]
      · by_cases heq : s = lo
        · subst heq
          have h1 : s < s + (k + 1) := by omega
          simp [evalSneg, evalGen, hlt, h1]
        · simp only [evalGen, hlt, heq, ite_false, Option.bind_some]
          rw [← ih (s - 1, bs)]
          by_cases hmid : s < lo + (k + 1)
          · have h1 : ¬ (s - 1 < lo) := by omega
            have h2 : s - 1 < lo + k := by omega
            simp [evalSneg, hlt, hmid, h1, h2]
          · have h1 : ¬ (s - 1 < lo) := by omega
            have h2 : ¬ (s - 1 < lo + k) := by omega
            have h3 : s - 1 - k = s - (k + 1) := by omega
            simp [evalSneg, hlt, hmid, h1, h2, h3]
  · -- pull
    induction k generalizing iv with
    | zero =>
      rcases iv with ⟨s, bs⟩
      simp [evalSneg, evalOps]
    | succ k ih =>
      rcases iv with ⟨s, bs⟩
      simp only [List.replicate_succ, evalOps]
      by_cases hlt : s < lo
      · simp only [evalSneg, evalGen, hlt, ite_true, Option.bind_some]
        rw [← ih (s, bs)]
        simp [evalSneg, hlt]
      · simp only [evalSneg, evalGen, hlt, ite_false, Option.bind_some]
        rw [← ih (s + 1, bs)]
        have h1 : ¬ (s + 1 < lo) := by omega
        have h2 : s + 1 + k = s + (k + 1) := by omega
        simp [evalSneg, h1, h2]

theorem revOps_replicate (k : Nat) (op : ElemOp) :
    revOps (List.replicate k op) = List.replicate k (revOp op) := by
  simp [revOps, List.reverse_replicate, List.map_replicate]

theorem evalSpos_cancel (d : Dir) (m k : Nat) {iv iv' : DyadicInterval}
    (h : evalSpos d m k iv = some iv') :
    evalSpos d.flip m k iv' = some iv := by
  rw [evalSpos_eq_iter_B] at h ⊢
  have hc := evalOps_rev_cancel (List.replicate k (d, .B, m)) h
  simpa [revOps_replicate, revOp] using hc

theorem evalSneg_cancel (d : Dir) (lo k : Nat) {iv iv' : DyadicInterval}
    (h : evalSneg d lo k iv = some iv') :
    evalSneg d.flip lo k iv' = some iv := by
  rw [evalSneg_eq_iter_C] at h ⊢
  have hc := evalOps_rev_cancel (List.replicate k (d, .C, lo)) h
  simpa [revOps_replicate, revOp] using hc

/-! ## 4. Lazy Dyadic Tropical Rope DAG AST & Exact Inverse Cancellation -/

/-- Immutable Lazy Dyadic Tropical Rope AST matching `RopeNode` in `proto5_s8s10.py`. -/
inductive Rope where
  | id   : Rope
  | leaf : List ElemOp → Rope
  | spos : Dir → Nat → Nat → Rope
  | sneg : Dir → Nat → Nat → Rope
  | cat  : Rope → Rope → Rope
  | rev  : Rope → Rope
  deriving Repr, DecidableEq, Inhabited

/-- Directed evaluation of a `Rope`: `flipped = false` evaluates forward (L → R),
    `flipped = true` evaluates the reverse rope (R → L), matching `PersistentA3RopeEval._eval_sub`. -/
def evalRopeDir (flipped : Bool) : Rope → DyadicInterval → Option DyadicInterval
  | .id, iv => some iv
  | .leaf ops, iv => evalOps (if flipped then revOps ops else ops) iv
  | .spos d m k, iv => evalSpos (if flipped then d.flip else d) m k iv
  | .sneg d lo k, iv => evalSneg (if flipped then d.flip else d) lo k iv
  | .cat a b, iv =>
    if flipped then (evalRopeDir true b iv).bind (evalRopeDir true a)
    else (evalRopeDir false a iv).bind (evalRopeDir false b)
  | .rev a, iv => evalRopeDir (!flipped) a iv

/-- Forward evaluation of a `Rope` on a dyadic interval. -/
def evalRope (r : Rope) (iv : DyadicInterval) : Option DyadicInterval :=
  evalRopeDir false r iv

/-- Pointwise identity of `Rope.spos` and `k`-fold iterated `B_m`. -/
theorem eval_spos_eq_iter_B (d : Dir) (m k : Nat) (iv : DyadicInterval) :
    evalRope (.spos d m k) iv = evalRope (.leaf (List.replicate k (d, .B, m))) iv :=
  evalSpos_eq_iter_B d m k iv

/-- Pointwise identity of `Rope.sneg` and `k`-fold iterated `C_lo`. -/
theorem eval_sneg_eq_iter_C (d : Dir) (lo k : Nat) (iv : DyadicInterval) :
    evalRope (.sneg d lo k) iv = evalRope (.leaf (List.replicate k (d, .C, lo))) iv :=
  evalSneg_eq_iter_C d lo k iv

/-- Exact partial-inverse cancellation for `evalRopeDir` under orientation flip. -/
theorem evalRopeDir_cancel (r : Rope) :
    ∀ (f : Bool) {iv iv' : DyadicInterval},
      evalRopeDir f r iv = some iv' → evalRopeDir (!f) r iv' = some iv := by
  induction r with
  | id =>
    intro f iv iv' h
    simp [evalRopeDir] at h ⊢
    exact h.symm
  | leaf ops =>
    intro f iv iv' h
    cases f
    · simp only [evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
      exact evalOps_rev_cancel ops h
    · simp only [evalRopeDir, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
      have hc := evalOps_rev_cancel (revOps ops) h
      simpa [revOps_revOps] using hc
  | spos d m k =>
    intro f iv iv' h
    cases f
    · simp only [evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
      exact evalSpos_cancel d m k h
    · simp only [evalRopeDir, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
      have hc := evalSpos_cancel d.flip m k h
      simpa [Dir.flip_flip] using hc
  | sneg d lo k =>
    intro f iv iv' h
    cases f
    · simp only [evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
      exact evalSneg_cancel d lo k h
    · simp only [evalRopeDir, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
      have hc := evalSneg_cancel d.flip lo k h
      simpa [Dir.flip_flip] using hc
  | cat a b iha ihb =>
    intro f iv iv' h
    cases f
    · simp only [evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
      cases h1 : evalRopeDir false a iv with
      | none => rw [h1] at h; cases h
      | some mid =>
        rw [h1] at h
        simp only [Option.bind_some] at h
        have hb : evalRopeDir true b iv' = some mid := by simpa using ihb false h
        have ha : evalRopeDir true a mid = some iv := by simpa using iha false h1
        rw [hb, Option.bind_some, ha]
    · simp only [evalRopeDir, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
      cases h1 : evalRopeDir true b iv with
      | none => rw [h1] at h; cases h
      | some mid =>
        rw [h1] at h
        simp only [Option.bind_some] at h
        have ha : evalRopeDir false a iv' = some mid := by simpa using iha true h
        have hb : evalRopeDir false b mid = some iv := by simpa using ihb true h1
        rw [ha, Option.bind_some, hb]
  | rev a iha =>
    intro f iv iv' h
    simp only [evalRopeDir, Bool.not_not] at h ⊢
    have hc := iha (!f) h
    simpa [Bool.not_not] using hc

/-- **Exact Peephole Cancellation (`R · rev(R) = id`):**
    Justifies Prototype 5's `RopeArena.mk_cat` peephole `R · rev(R) → id`. -/
theorem evalRope_cat_rev_cancel (r : Rope) {iv iv' : DyadicInterval}
    (h : evalRope r iv = some iv') :
    evalRope (.cat r (.rev r)) iv = some iv := by
  unfold evalRope at h ⊢
  simp only [evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  rw [h, Option.bind_some]
  exact evalRopeDir_cancel r false h

/-- Symmetric cancellation (`rev(R) · R = id`). -/
theorem evalRope_rev_cat_cancel (r : Rope) {iv iv' : DyadicInterval}
    (h : evalRope (.rev r) iv = some iv') :
    evalRope (.cat (.rev r) r) iv = some iv := by
  unfold evalRope at h ⊢
  simp only [evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
  rw [h, Option.bind_some]
  exact evalRopeDir_cancel r true h

/-- Flatten a `Rope` DAG into its semantically equivalent flat `List ElemOp`. -/
def Rope.flatten : Rope → List ElemOp
  | .id => []
  | .leaf ops => ops
  | .spos d m k => List.replicate k (d, .B, m)
  | .sneg d lo k => List.replicate k (d, .C, lo)
  | .cat a b => a.flatten ++ b.flatten
  | .rev a => revOps a.flatten

theorem evalRopeDir_eq_flatten (r : Rope) :
    ∀ (f : Bool) (iv : DyadicInterval),
      evalRopeDir f r iv = evalOps (if f then revOps r.flatten else r.flatten) iv := by
  induction r with
  | id =>
    intro f iv; cases f <;> rfl
  | leaf ops =>
    intro f iv; cases f <;> rfl
  | spos d m k =>
    intro f iv
    cases f
    · simpa [evalRopeDir, Rope.flatten] using evalSpos_eq_iter_B d m k iv
    · simp only [evalRopeDir, Rope.flatten, ↓reduceIte, revOps_replicate, revOp]
      exact evalSpos_eq_iter_B d.flip m k iv
  | sneg d lo k =>
    intro f iv
    cases f
    · simpa [evalRopeDir, Rope.flatten] using evalSneg_eq_iter_C d lo k iv
    · simp only [evalRopeDir, Rope.flatten, ↓reduceIte, revOps_replicate, revOp]
      exact evalSneg_eq_iter_C d.flip lo k iv
  | cat a b iha ihb =>
    intro f iv
    cases f
    · simp only [evalRopeDir, Rope.flatten, Bool.false_eq_true, ↓reduceIte, evalOps_append]
      have ha : evalRopeDir false a iv = evalOps a.flatten iv := by simpa using iha false iv
      rw [ha]
      cases evalOps a.flatten iv with
      | none => rfl
      | some mid => simpa using ihb false mid
    · simp only [evalRopeDir, Rope.flatten, ↓reduceIte, revOps_append, evalOps_append]
      have hb : evalRopeDir true b iv = evalOps (revOps b.flatten) iv := by simpa using ihb true iv
      rw [hb]
      cases evalOps (revOps b.flatten) iv with
      | none => rfl
      | some mid => simpa using iha true mid
  | rev a iha =>
    intro f iv
    cases f
    · simpa [evalRopeDir, Rope.flatten] using iha true iv
    · simpa [evalRopeDir, Rope.flatten, revOps_revOps] using iha false iv

theorem evalRope_eq_flatten (r : Rope) (iv : DyadicInterval) :
    evalRope r iv = evalOps r.flatten iv :=
  evalRopeDir_eq_flatten r false iv

/-! ## 5. Exact 3-Integer Tropical Bounding Box (`bbox`) & Soundness Proof -/

/-- Exact 3-integer tropical bounding box matching `RopeNode.(lo, ts, sh)` in `proto5_s8s10.py`.
    `lo = none` represents `+∞` (empty support, as in `Rope.id`). -/
structure BBox where
  lo : Option Nat
  ts : Int
  sh : Int
  deriving Repr, DecidableEq, Inhabited

/-- Predicate `s < lo` where `none` represents `+∞` (so every `s : Nat` is below `none`). -/
def belowLo : Option Nat → Nat → Prop
  | none, _ => True
  | some lo, s => s < lo

/-- Minimum on `Option Nat` where `none = +∞`. -/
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

def bboxGen : Dir → Gen → Nat → BBox
  | .push, .B, i => ⟨some i, (i : Int) + 1,  1⟩
  | .push, .C, i => ⟨some i, (i : Int) + 1, -1⟩
  | .pull, .B, i => ⟨some i, (i : Int) + 2, -1⟩
  | .pull, .C, i => ⟨some i, (i : Int),      1⟩

def bboxCat (a b : BBox) : BBox :=
  ⟨minOpt a.lo b.lo, max a.ts (b.ts - a.sh), a.sh + b.sh⟩

def bboxRev (a : BBox) : BBox :=
  ⟨a.lo, a.ts + a.sh, -a.sh⟩

def bboxOps : List ElemOp → BBox
  | [] => bboxId
  | (d, g, i) :: ops => bboxCat (bboxGen d g i) (bboxOps ops)

/-- Exact `O(1)`-updatable 3-integer bounding box for any `Rope`. -/
def bbox : Rope → BBox
  | .id => bboxId
  | .leaf ops => bboxOps ops
  | .spos .push m k => ⟨some m, (m : Int) + 1, (k : Int)⟩
  | .spos .pull m k => ⟨some m, (m : Int) + (k : Int) + 1, -(k : Int)⟩
  | .sneg .push lo k => ⟨some lo, (lo : Int) + (k : Int), -(k : Int)⟩
  | .sneg .pull lo k => ⟨some lo, (lo : Int), (k : Int)⟩
  | .cat a b => bboxCat (bbox a) (bbox b)
  | .rev a => bboxRev (bbox a)

/-- Associativity of `bboxCat` (justifying left-fold vs right-fold equivalence in `mk_leaf`). -/
theorem bboxCat_assoc (a b c : BBox) :
    bboxCat (bboxCat a b) c = bboxCat a (bboxCat b c) := by
  rcases a with ⟨la, ta, sa⟩
  rcases b with ⟨lb, tb, sb⟩
  rcases c with ⟨lc, tc, sc⟩
  simp only [bboxCat, BBox.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · cases la <;> cases lb <;> cases lc <;> (simp [minOpt]; try omega)
  · omega
  · omega

theorem bboxGen_valid (d : Dir) (g : Gen) (i : Nat) :
    0 ≤ (bboxGen d g i).ts ∧ 0 ≤ (bboxGen d g i).ts + (bboxGen d g i).sh := by
  cases d <;> cases g <;> simp [bboxGen] <;> omega

theorem bboxCat_valid {a b : BBox}
    (ha : 0 ≤ a.ts ∧ 0 ≤ a.ts + a.sh) (hb : 0 ≤ b.ts ∧ 0 ≤ b.ts + b.sh) :
    0 ≤ (bboxCat a b).ts ∧ 0 ≤ (bboxCat a b).ts + (bboxCat a b).sh := by
  simp only [bboxCat]
  omega

theorem bboxRev_valid {a : BBox} (ha : 0 ≤ a.ts ∧ 0 ≤ a.ts + a.sh) :
    0 ≤ (bboxRev a).ts ∧ 0 ≤ (bboxRev a).ts + (bboxRev a).sh := by
  simp only [bboxRev]
  omega

theorem bboxOps_valid (ops : List ElemOp) :
    0 ≤ (bboxOps ops).ts ∧ 0 ≤ (bboxOps ops).ts + (bboxOps ops).sh := by
  induction ops with
  | nil => simp [bboxOps, bboxId]
  | cons op ops ih =>
    rcases op with ⟨d, g, i⟩
    exact bboxCat_valid (bboxGen_valid d g i) ih

/-- Invariant: every `Rope`'s bounding box satisfies `0 ≤ ts` AND `0 ≤ ts + sh`,
    guaranteeing exact non-negative tail shifts without truncation. -/
theorem bbox_valid (r : Rope) :
    0 ≤ (bbox r).ts ∧ 0 ≤ (bbox r).ts + (bbox r).sh := by
  induction r with
  | id => simp [bbox, bboxId]
  | leaf ops => exact bboxOps_valid ops
  | spos d m k => cases d <;> simp [bbox] <;> omega
  | sneg d lo k => cases d <;> simp [bbox] <;> omega
  | cat a b iha ihb => exact bboxCat_valid iha ihb
  | rev a iha => exact bboxRev_valid iha

theorem bboxGen_sound (d : Dir) (g : Gen) (i : Nat) :
    (∀ (s : Nat) (bs : List Bool), belowLo (bboxGen d g i).lo s → evalGen d g i (s, bs) = some (s, bs)) ∧
    (∀ (s : Nat) (bs : List Bool), (bboxGen d g i).ts ≤ (s : Int) →
      evalGen d g i (s, bs) = some (((s : Int) + (bboxGen d g i).sh).toNat, bs)) := by
  cases d <;> cases g <;> constructor
  · intro s bs hlo; simp [bboxGen, belowLo] at hlo; simp [evalGen, hlo]
  · intro s bs hts; simp [bboxGen] at hts ⊢
    have h1 : ¬ (s < i) := by omega
    have h2 : ¬ (s = i) := by omega
    simp [evalGen, h1, h2]
  · intro s bs hlo; simp [bboxGen, belowLo] at hlo; simp [evalGen, hlo]
  · intro s bs hts; simp [bboxGen] at hts ⊢
    have h1 : ¬ (s < i) := by omega
    have h2 : ¬ (s = i) := by omega
    have h3 : ((s : Int) + -1).toNat = s - 1 := by omega
    simp [evalGen, h1, h2, h3]
  · intro s bs hlo; simp [bboxGen, belowLo] at hlo; simp [evalGen, hlo]
  · intro s bs hts; simp [bboxGen] at hts ⊢
    have h1 : ¬ (s < i) := by omega
    have h2 : ¬ (s = i) := by omega
    have h3 : ¬ (s = i + 1) := by omega
    have h4 : ((s : Int) + -1).toNat = s - 1 := by omega
    simp [evalGen, h1, h2, h3, h4]
  · intro s bs hlo; simp [bboxGen, belowLo] at hlo; simp [evalGen, hlo]
  · intro s bs hts; simp [bboxGen] at hts ⊢
    have h1 : ¬ (s < i) := by omega
    simp [evalGen, h1]

theorem bboxOps_sound (ops : List ElemOp) :
    (∀ (s : Nat) (bs : List Bool), belowLo (bboxOps ops).lo s → evalOps ops (s, bs) = some (s, bs)) ∧
    (∀ (s : Nat) (bs : List Bool), (bboxOps ops).ts ≤ (s : Int) →
      evalOps ops (s, bs) = some (((s : Int) + (bboxOps ops).sh).toNat, bs)) := by
  induction ops with
  | nil =>
    constructor
    · intro s bs _; rfl
    · intro s bs _; simp [bboxOps, bboxId, evalOps]
  | cons op ops ih =>
    rcases op with ⟨d, g, i⟩
    have hg := bboxGen_sound d g i
    have hgv := bboxGen_valid d g i
    constructor
    · intro s bs hlo
      simp only [bboxOps, bboxCat] at hlo
      have h1 := hg.1 s bs (belowLo_minOpt_left hlo)
      have h2 := ih.1 s bs (belowLo_minOpt_right hlo)
      simp [evalOps, h1, h2]
    · intro s bs hts
      simp only [bboxOps, bboxCat] at hts ⊢
      have hts1 : (bboxGen d g i).ts ≤ (s : Int) := by omega
      have h1 := hg.2 s bs hts1
      let s1 : Nat := ((s : Int) + (bboxGen d g i).sh).toNat
      have hs1_eq : (s1 : Int) = (s : Int) + (bboxGen d g i).sh := by omega
      have hts2 : (bboxOps ops).ts ≤ (s1 : Int) := by omega
      have h2 := ih.2 s1 bs hts2
      have hfin : ((s1 : Int) + (bboxOps ops).sh).toNat =
          ((s : Int) + ((bboxGen d g i).sh + (bboxOps ops).sh)).toNat := by omega
      simp only [evalOps]
      rw [h1, Option.bind_some]
      change evalOps ops (s1, bs) = _
      rw [h2, hfin]

/-- **Main Bounding-Box Soundness Theorem (`bbox_sound`):**
    For EVERY `Rope` `r` and EVERY dyadic interval `(s, bs)`:
    1. Below support (`belowLo (bbox r).lo s`): `evalRope r (s, bs) = some (s, bs)`.
    2. On tail ray (`(bbox r).ts ≤ (s : Int)`): `evalRope r (s, bs) = some (((s : Int) + (bbox r).sh).toNat, bs)`. -/
theorem bbox_sound (r : Rope) :
    (∀ (s : Nat) (bs : List Bool), belowLo (bbox r).lo s → evalRope r (s, bs) = some (s, bs)) ∧
    (∀ (s : Nat) (bs : List Bool), (bbox r).ts ≤ (s : Int) →
      evalRope r (s, bs) = some (((s : Int) + (bbox r).sh).toNat, bs)) := by
  induction r with
  | id =>
    constructor
    · intro s bs _; rfl
    · intro s bs _; simp [bbox, bboxId, evalRope, evalRopeDir]
  | leaf ops =>
    exact bboxOps_sound ops
  | spos d m k =>
    cases d <;> constructor
    · intro s bs hlo; simp [bbox, belowLo] at hlo
      simp [evalRope, evalRopeDir, evalSpos, hlo]
    · intro s bs hts; simp [bbox] at hts ⊢
      have h1 : ¬ (s < m) := by omega
      have h2 : ¬ (s = m) := by omega
      have h3 : ((s : Int) + (k : Int)).toNat = s + k := by omega
      simp [evalRope, evalRopeDir, evalSpos, h1, h2, h3]
    · intro s bs hlo; simp [bbox, belowLo] at hlo
      simp [evalRope, evalRopeDir, evalSpos, hlo]
    · intro s bs hts; simp [bbox] at hts ⊢
      have h1 : ¬ (s < m) := by omega
      have h2 : ¬ (s = m) := by omega
      have h3 : ¬ (s ≤ m + k) := by omega
      have h4 : ((s : Int) + -(k : Int)).toNat = s - k := by omega
      simp [evalRope, evalRopeDir, evalSpos, h1, h2, h3, h4]
  | sneg d lo k =>
    cases d <;> constructor
    · intro s bs hlo; simp [bbox, belowLo] at hlo
      simp [evalRope, evalRopeDir, evalSneg, hlo]
    · intro s bs hts; simp [bbox] at hts ⊢
      have h1 : ¬ (s < lo) := by omega
      have h2 : ¬ (s < lo + k) := by omega
      have h3 : ((s : Int) + -(k : Int)).toNat = s - k := by omega
      simp [evalRope, evalRopeDir, evalSneg, h1, h2, h3]
    · intro s bs hlo; simp [bbox, belowLo] at hlo
      simp [evalRope, evalRopeDir, evalSneg, hlo]
    · intro s bs hts; simp [bbox] at hts ⊢
      have h1 : ¬ (s < lo) := by omega
      have h2 : ((s : Int) + (k : Int)).toNat = s + k := by omega
      simp [evalRope, evalRopeDir, evalSneg, h1, h2]
  | cat a b iha ihb =>
    have hva := bbox_valid a
    constructor
    · intro s bs hlo
      simp only [bbox, bboxCat] at hlo
      have h1 := iha.1 s bs (belowLo_minOpt_left hlo)
      have h2 := ihb.1 s bs (belowLo_minOpt_right hlo)
      simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [h1]; exact h2
    · intro s bs hts
      simp only [bbox, bboxCat] at hts ⊢
      have hts1 : (bbox a).ts ≤ (s : Int) := by omega
      have h1 := iha.2 s bs hts1
      let s1 : Nat := ((s : Int) + (bbox a).sh).toNat
      have hs1_eq : (s1 : Int) = (s : Int) + (bbox a).sh := by omega
      have hts2 : (bbox b).ts ≤ (s1 : Int) := by omega
      have h2 := ihb.2 s1 bs hts2
      have hfin : ((s1 : Int) + (bbox b).sh).toNat =
          ((s : Int) + ((bbox a).sh + (bbox b).sh)).toNat := by omega
      simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [h1, Option.bind_some]
      change evalRopeDir false b (s1, bs) = _
      rw [h2, hfin]
  | rev a iha =>
    have hva := bbox_valid a
    constructor
    · intro s bs hlo
      simp only [bbox, bboxRev] at hlo
      have h1 := iha.1 s bs hlo
      simp only [evalRope, evalRopeDir, Bool.not_false] at h1 ⊢
      exact evalRopeDir_cancel a false h1
    · intro s bs hts
      simp only [bbox, bboxRev] at hts ⊢
      let s0 : Nat := ((s : Int) + -(bbox a).sh).toNat
      have hs0_eq : (s0 : Int) = (s : Int) - (bbox a).sh := by omega
      have hts0 : (bbox a).ts ≤ (s0 : Int) := by omega
      have h1 := iha.2 s0 bs hts0
      have hback : ((s0 : Int) + (bbox a).sh).toNat = s := by omega
      rw [hback] at h1
      simp only [evalRope, evalRopeDir, Bool.not_false] at h1 ⊢
      exact evalRopeDir_cancel a false h1

/-! ## 6. Core of Theorem A: Exact AG98 Ore-Crossing & Multi-Step Reduction Invariance -/

/-- Complete AG98 Ore crossing table for a head-on elementary pair
    `[(.pull, g1, i1), (.push, g2, i2)]` (diagrammatically `(g1 -->) (<-- g2)`).
    Returns `some crossed` on all legal pairs (`[]` on same-index `B/B` or `C/C`
    cancellation; `[(.push, g2', i2'), (.pull, g1', i1')]` on distinct indices)
    and `none` on illegal `B_i >< C_i` / `C_i >< B_i` clashes. -/
def oreCross (g1 : Gen) (i1 : Nat) (g2 : Gen) (i2 : Nat) : Option (List ElemOp) :=
  match g1, g2 with
  | .B, .B =>
    if i1 = i2 then some []
    else if i1 < i2 then some [(.push, .B, i2 + 1), (.pull, .B, i1)]
    else some [(.push, .B, i2), (.pull, .B, i1 + 1)]
  | .C, .C =>
    if i1 = i2 then some []
    else if i1 < i2 then some [(.push, .C, i2 - 1), (.pull, .C, i1)]
    else some [(.push, .C, i2), (.pull, .C, i1 - 1)]
  | .B, .C =>
    if i1 = i2 then none
    else if i1 < i2 then some [(.push, .C, i2 + 1), (.pull, .B, i1)]
    else some [(.push, .C, i2), (.pull, .B, i1 - 1)]
  | .C, .B =>
    if i1 = i2 then none
    else if i1 < i2 then some [(.push, .B, i2 - 1), (.pull, .C, i1)]
    else some [(.push, .B, i2), (.pull, .C, i1 + 1)]

/-- `pull` is total on all dyadic intervals (for both `B` and `C`). -/
theorem evalGen_pull_isSome (g : Gen) (i : Nat) (iv : DyadicInterval) :
    ∃ iv', evalGen .pull g i iv = some iv' := by
  rcases iv with ⟨s, bs⟩
  cases g
  · simp only [evalGen]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩
  · simp only [evalGen]
    split <;> exact ⟨_, rfl⟩

/-- **Core of Theorem A (`ore_cross_invariance`):**
    For EVERY legal AG98 head-on elementary pair `(g1, i1)` and `(g2, i2)`, evaluating the
    unreduced zig-zag `[(.pull, g1, i1), (.push, g2, i2)]` equals evaluating the Ore-crossed
    pair `crossed` **on EVERY dyadic interval `iv`** (exact output AND exact `none`-domain
    equality — no spurious split or plateau failure can ever arise!). -/
theorem ore_cross_invariance (g1 : Gen) (i1 : Nat) (g2 : Gen) (i2 : Nat)
    (crossed : List ElemOp) (h : oreCross g1 i1 g2 i2 = some crossed)
    (iv : DyadicInterval) :
    evalOps [(.pull, g1, i1), (.push, g2, i2)] iv = evalOps crossed iv := by
  rcases iv with ⟨s, bs⟩
  cases g1 <;> cases g2 <;> simp only [oreCross] at h
  · -- B >< B
    by_cases heq : i1 = i2
    · subst heq; simp only [ite_true, Option.some.injEq] at h; subst h
      obtain ⟨mid, h1⟩ := evalGen_pull_isSome .B i1 (s, bs)
      have hc := evalGen_cancel .pull .B i1 h1
      simp only [evalOps, h1, Option.bind_some]
      simpa [Dir.flip] using hc
    · by_cases hlt : i1 < i2
      · simp only [heq, hlt, ite_false, ite_true, Option.some.injEq] at h; subst h
        simp only [evalOps, evalGen]
        by_cases c1 : s < i1
        · have c2 : s < i2 := by omega
          have c3 : s < i2 + 1 := by omega
          simp [c1, c2, c3]
        · by_cases c2 : s = i1
          · subst c2
            have c3 : s < i2 := by omega
            have c4 : s < i2 + 1 := by omega
            simp [c1, c3, c4]
          · by_cases c3 : s = i1 + 1
            · subst c3
              have c4 : i1 < i2 := hlt
              have c5 : i1 + 1 < i2 + 1 := by omega
              simp [c1, c4, c5]
            · by_cases c4 : s < i2 + 1
              · have c5 : s - 1 < i2 := by omega
                simp [c1, c2, c3, c4, c5]
              · by_cases c5 : s = i2 + 1
                · subst c5
                  have c6 : ¬ (i2 < i2) := by omega
                  have c7 : i2 + 1 - 1 = i2 := by omega
                  simp only [c1, c2, c3, c4, c6, c7, ite_false, ite_true, Option.bind_some]
                  cases bs with
                  | nil => rfl
                  | cons b bs' =>
                    cases b
                    · have d1 : ¬ (i2 + 1 < i1) := by omega
                      have d2 : ¬ (i2 + 1 = i1) := by omega
                      have d3 : ¬ (i2 = i1) := by omega
                      simp [d1, d2, d3]
                    · have d1 : ¬ (i2 + 2 < i1) := by omega
                      have d2 : ¬ (i2 + 2 = i1) := by omega
                      have d3 : ¬ (i2 + 1 = i1) := by omega
                      simp [d1, d2, d3]
                · have d1 : ¬ (s - 1 < i2) := by omega
                  have d2 : ¬ (s - 1 = i2) := by omega
                  have d3 : ¬ (s + 1 < i1) := by omega
                  have d4 : ¬ (s + 1 = i1) := by omega
                  have d6 : s - 1 + 1 = s := by omega
                  simp [c1, c2, c3, c4, c5, d1, d2, d3, d4, d6]
      · simp only [heq, hlt, ite_false, Option.some.injEq] at h; subst h
        have hgt : i2 < i1 := by omega
        simp only [evalOps, evalGen]
        by_cases c1 : s < i2
        · have c2 : s < i1 := by omega
          have c3 : s < i1 + 1 := by omega
          simp [c1, c2, c3]
        · by_cases c2 : s = i2
          · subst c2
            have c3 : s < i1 := by omega
            simp only [c1, c3, ite_false, ite_true, Option.bind_some]
            cases bs with
            | nil => rfl
            | cons b bs' =>
              cases b
              · have d1 : s < i1 + 1 := by omega
                simp [d1]
              · have d1 : s + 1 < i1 + 1 := by omega
                simp [d1]
          · by_cases c3 : s < i1
            · have d1 : s + 1 < i1 + 1 := by omega
              simp [c1, c2, c3, d1]
            · by_cases c4 : s = i1
              · subst c4
                have d3 : ¬ (s + 1 < s + 1) := by omega
                simp [c1, c2, c3, d3]
              · by_cases c5 : s = i1 + 1
                · subst c5
                  have d1 : ¬ (i1 < i2) := by omega
                  have d2 : ¬ (i1 = i2) := by omega
                  have d3 : ¬ (i1 + 2 < i1 + 1) := by omega
                  simp [c1, c2, c3, d1, d2, d3]
                · have d1 : ¬ (s - 1 < i2) := by omega
                  have d2 : ¬ (s - 1 = i2) := by omega
                  have d3 : ¬ (s + 1 < i1 + 1) := by omega
                  have d6 : s - 1 + 1 = s := by omega
                  simp [c1, c2, c3, c4, c5, d1, d2, d3, d6]
  · -- B >< C
    by_cases heq : i1 = i2
    · simp [heq] at h
    · by_cases hlt : i1 < i2
      · simp only [heq, hlt, ite_false, ite_true, Option.some.injEq] at h; subst h
        simp only [evalOps, evalGen]
        by_cases c1 : s < i1
        · have c2 : s < i2 := by omega
          have c3 : s < i2 + 1 := by omega
          simp [c1, c2, c3]
        · by_cases c2 : s = i1
          · subst c2
            have c3 : s < i2 := by omega
            have c4 : s < i2 + 1 := by omega
            simp [c1, c3, c4]
          · by_cases c3 : s = i1 + 1
            · subst c3
              have c4 : i1 < i2 := hlt
              have c5 : i1 + 1 < i2 + 1 := by omega
              simp [c1, c4, c5]
            · by_cases c4 : s < i2 + 1
              · have c5 : s - 1 < i2 := by omega
                simp [c1, c2, c3, c4, c5]
              · by_cases c5 : s = i2 + 1
                · subst c5
                  have c7 : i2 + 1 - 1 = i2 := by omega
                  have c8 : ¬ (i2 = i1) := by omega
                  simp [c1, c2, c4, c7, c8]
                · have d1 : ¬ (s - 1 < i2) := by omega
                  have d2 : ¬ (s - 1 = i2) := by omega
                  have d3 : ¬ (s - 1 < i1) := by omega
                  have d4 : ¬ (s - 1 = i1) := by omega
                  have d5 : ¬ (s - 1 = i1 + 1) := by omega
                  simp [c1, c2, c3, c4, c5, d1, d2, d3, d4, d5]
      · simp only [heq, hlt, ite_false, Option.some.injEq] at h; subst h
        have hgt : i2 < i1 := by omega
        simp only [evalOps, evalGen]
        by_cases c1 : s < i2
        · have c2 : s < i1 := by omega
          have c3 : s < i1 - 1 := by omega
          simp [c1, c2, c3]
        · by_cases c2 : s = i2
          · subst c2
            have c3 : s < i1 := by omega
            simp [c1, c3]
          · by_cases c3 : s < i1
            · have d1 : s - 1 < i1 - 1 := by omega
              simp [c1, c2, c3, d1]
            · by_cases c4 : s = i1
              · subst c4
                have d3 : ¬ (s - 1 < s - 1) := by omega
                simp [c1, c2, c3, d3]
              · by_cases c5 : s = i1 + 1
                · subst c5
                  have d1 : ¬ (i1 < i2) := by omega
                  have d2 : ¬ (i1 = i2) := by omega
                  have d3 : ¬ (i1 < i1 - 1) := by omega
                  have d4 : ¬ (i1 = i1 - 1) := by omega
                  have d5 : i1 - 1 + 1 = i1 := by omega
                  simp [c1, c2, c3, d1, d2, d3, d4, d5]
                · have d1 : ¬ (s - 1 < i2) := by omega
                  have d2 : ¬ (s - 1 = i2) := by omega
                  have d3 : ¬ (s - 1 < i1 - 1) := by omega
                  have d4 : ¬ (s - 1 = i1 - 1) := by omega
                  have d5 : ¬ (s - 1 = i1 - 1 + 1) := by omega
                  simp [c1, c2, c3, c4, c5, d1, d2, d3, d4, d5]
  · -- C >< B
    by_cases heq : i1 = i2
    · simp [heq] at h
    · by_cases hlt : i1 < i2
      · simp only [heq, hlt, ite_false, ite_true, Option.some.injEq] at h; subst h
        simp only [evalOps, evalGen]
        by_cases c1 : s < i1
        · have c2 : s < i2 := by omega
          have c3 : s < i2 - 1 := by omega
          simp [c1, c2, c3]
        · by_cases c2 : s < i2 - 1
          · have c3 : s + 1 < i2 := by omega
            simp [c1, c2, c3]
          · by_cases c3 : s = i2 - 1
            · subst c3
              have c5 : i2 - 1 + 1 = i2 := by omega
              simp only [c1, c2, c5, ite_false, ite_true, Option.bind_some]
              have c4' : ¬ (i2 < i2) := by omega
              simp only [c4', ite_false]
              cases bs with
              | nil => rfl
              | cons b bs' =>
                cases b
                · have d1 : ¬ (i2 - 1 < i1) := by omega
                  simp [d1, c5]
                · have d1 : ¬ (i2 < i1) := by omega
                  simp [d1]
            · have d1 : ¬ (s + 1 < i2) := by omega
              have d2 : ¬ (s + 1 = i2) := by omega
              have d3 : ¬ (s + 1 < i1) := by omega
              simp [c1, c2, c3, d1, d2, d3]
      · simp only [heq, hlt, ite_false, Option.some.injEq] at h; subst h
        have hgt : i2 < i1 := by omega
        simp only [evalOps, evalGen]
        by_cases c1 : s < i2
        · have c2 : s < i1 := by omega
          have c3 : s < i1 + 1 := by omega
          simp [c1, c2, c3]
        · by_cases c2 : s = i2
          · subst c2
            have c3 : s < i1 := by omega
            simp only [c1, c3, ite_false, ite_true, Option.bind_some]
            cases bs with
            | nil => rfl
            | cons b bs' =>
              cases b
              · have d1 : s < i1 + 1 := by omega
                simp [d1]
              · have d1 : s + 1 < i1 + 1 := by omega
                simp [d1]
          · by_cases c3 : s < i1
            · have d1 : s + 1 < i1 + 1 := by omega
              simp [c1, c2, c3, d1]
            · have d1 : ¬ (s + 1 < i2) := by omega
              have d2 : ¬ (s + 1 = i2) := by omega
              have d3 : ¬ (s + 1 < i1 + 1) := by omega
              simp [c1, c2, c3, d1, d2, d3]
  · -- C >< C
    by_cases heq : i1 = i2
    · subst heq; simp only [ite_true, Option.some.injEq] at h; subst h
      obtain ⟨mid, h1⟩ := evalGen_pull_isSome .C i1 (s, bs)
      have hc := evalGen_cancel .pull .C i1 h1
      simp only [evalOps, h1, Option.bind_some]
      simpa [Dir.flip] using hc
    · by_cases hlt : i1 < i2
      · simp only [heq, hlt, ite_false, ite_true, Option.some.injEq] at h; subst h
        simp only [evalOps, evalGen]
        by_cases c1 : s < i1
        · have c2 : s < i2 := by omega
          have c3 : s < i2 - 1 := by omega
          simp [c1, c2, c3]
        · by_cases c2 : s < i2 - 1
          · have c3 : s + 1 < i2 := by omega
            simp [c1, c2, c3]
          · by_cases c3 : s = i2 - 1
            · subst c3
              have c5 : i2 - 1 + 1 = i2 := by omega
              simp [c1, c2, c5]
            · have d1 : ¬ (s + 1 < i2) := by omega
              have d2 : ¬ (s + 1 = i2) := by omega
              have d3 : ¬ (s - 1 < i1) := by omega
              have d4 : s - 1 + 1 = s := by omega
              simp [c1, c2, c3, d1, d2, d3, d4]
      · simp only [heq, hlt, ite_false, Option.some.injEq] at h; subst h
        have hgt : i2 < i1 := by omega
        simp only [evalOps, evalGen]
        by_cases c1 : s < i2
        · have c2 : s < i1 := by omega
          have c3 : s < i1 - 1 := by omega
          simp [c1, c2, c3]
        · by_cases c2 : s = i2
          · subst c2
            have c3 : s < i1 := by omega
            simp [c1, c3]
          · by_cases c3 : s < i1
            · have d1 : s - 1 < i1 - 1 := by omega
              simp [c1, c2, c3, d1]
            · have d1 : ¬ (s + 1 < i2) := by omega
              have d2 : ¬ (s + 1 = i2) := by omega
              have d3 : ¬ (s - 1 < i1 - 1) := by omega
              have d4 : s - 1 + 1 = s := by omega
              simp [c1, c2, c3, d1, d2, d3, d4]

/-- One local Ore head-on crossing step inside an arbitrary bi-directional rope word. -/
inductive OreStep : List ElemOp → List ElemOp → Prop where
  | cross (pre post : List ElemOp) (g1 : Gen) (i1 : Nat) (g2 : Gen) (i2 : Nat)
      (crossed : List ElemOp) (h : oreCross g1 i1 g2 i2 = some crossed) :
      OreStep (pre ++ [(.pull, g1, i1), (.push, g2, i2)] ++ post)
              (pre ++ crossed ++ post)

/-- Reflexive-transitive closure of local Ore crossing steps. -/
inductive OreReduces : List ElemOp → List ElemOp → Prop where
  | refl (w : List ElemOp) : OreReduces w w
  | step {w1 w2 w3 : List ElemOp} : OreStep w1 w2 → OreReduces w2 w3 → OreReduces w1 w3

theorem oreStep_invariance {w1 w2 : List ElemOp} (h : OreStep w1 w2) (iv : DyadicInterval) :
    evalOps w1 iv = evalOps w2 iv := by
  cases h with
  | cross pre post g1 i1 g2 i2 crossed hc =>
    simp only [evalOps_append]
    cases evalOps pre iv with
    | none => rfl
    | some mid =>
      simp only [Option.bind_some]
      rw [ore_cross_invariance g1 i1 g2 i2 crossed hc mid]

/-- **Theorem A (Full Multi-Step Lazy Rope-Transport Invariance):**
    Whenever an arbitrary unreduced bi-directional rope word `w` Ore-reduces in any
    number of steps to its Ore normal form `w'`, direct step-by-step evaluation `evalOps w iv`
    produces the EXACT same result (and never triggers an illegal intermediate split or
    plateau collapse on any interval legal for `w'`). -/
theorem theoremA_ore_reduction_invariance {w w' : List ElemOp}
    (h : OreReduces w w') (iv : DyadicInterval) :
    evalOps w iv = evalOps w' iv := by
  induction h with
  | refl _ => rfl
  | step hs _ ih => exact (oreStep_invariance hs iv).trans ih

/-- Corollary lifting Theorem A directly to arbitrary DAG `Rope`s. -/
theorem theoremA_rope_invariance (r : Rope) {w_nf : List ElemOp}
    (h : OreReduces r.flatten w_nf) (iv : DyadicInterval) :
    evalRope r iv = evalOps w_nf iv := by
  rw [evalRope_eq_flatten, theoremA_ore_reduction_invariance h]

end S8S10.LazyDyadicTropical
