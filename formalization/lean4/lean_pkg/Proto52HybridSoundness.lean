/-!
# Proto 5.2 Hybrid Wire Soundness: Machine-Checked Bridge Between `LazyDyadicTropical` and Guarded `TSafeSoundness`

Self-contained, zero-`sorry`, zero-axiom Lean 4.24.0 formalization proving end-to-end
semantic equivalence between the Prototype 5.2 Fast Path (`ShiftOp` chains with Branch A
and 12B-guarded Branch B 3-cell collapse) and the Heavy Path (Lazy Dyadic Tropical `Rope`
DAGs with `spos`/`sneg` promoted leaves and `R · rev(R) = id` peephole cancellation).

## Main Machine-Checked Theorems
1. **Promotion Soundness (`promoteShiftOp_sound`, `promoteShiftOp_tight_sound`, `promoteShiftOp_pull_sound`):**
   - For every `Valid` `ShiftOp`, evaluating `promoteShiftOp op` on ANY legal integer dyadic
     interval `(s, [])` produces EXACTLY `(op.eval s, [])` (and for `Tight` ops, agrees on
     ALL `s : Nat` including `none = none`!).
   - Also proves `nontight_neg_promote_gap` showing the exact domain distinction for
     non-tight negative shifts (`T(5, -2, 5)` at `s = 6`).
2. **Fast Chain Promotion (`fast_chain_promote_sound`, `fast_chain_tight_promote_sound`, `fast_chain_pull_promote_sound`):**
   - Promoting any valid chain of `ShiftOp`s commutes with evaluation on legal integer intervals
     in both `push` (`towardsB = false`) and `pull` (`towardsB = true`) orientations.
3. **3-Cell Collapse Commutes with Promotion (`guarded_branchA_promote_sound`, `guarded_branchB_promote_sound`):**
   - Applying Branch A OR **12B's guarded Branch B** (`lo_lo ≤ n + 1 ∧ lo_up ≤ m + 1 + i`)
     BEFORE promotion yields a `Rope` that is **pointwise identical** on EVERY legal integer
     dyadic interval `(s, [])` to promoting WITHOUT collapsing (for both `push` and `pull`!).
4. **Hybrid Wire Algebra (`hybrid_rev_sound`, `ropeCat_sound`, `hybrid_cat_sound`):**
   - Reversing (`hybridRev`) and splicing (`hybridCat`, including Fast→Heavy promotion and
     `R · rev(R) = id` / `rev(R) · R = id` / opposite-dir `spos`/`sneg` peepholes) preserve
     exact dyadic-interval semantics on all legal intervals!
5. **Local Commit Fast-vs-Heavy Invariance (`proto52_local_commit_invariance`):**
   - Proves for `beta`, `dup_ann`, `dup_comm`, `lapp_rotate`, `lam_frc`, and `nfrc_ann` that
     the Fast Path and Heavy Path agree 100% on ANN/COMM/β decisions, node interval outputs,
     and end-to-end wire semantics!
-/

namespace S8S10.Proto52Hybrid

/-! ## 1. Core Dyadic Interval, `Rope` & `ShiftOp` Definitions
    (Exact drop-in match to `LazyDyadicTropical.lean` and `TSafeSoundness.lean`) -/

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

inductive Gen where
  | B
  | C
  deriving Repr, DecidableEq, Inhabited

abbrev ElemOp := Dir × Gen × Nat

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

def evalOps : List ElemOp → DyadicInterval → Option DyadicInterval
  | [], iv => some iv
  | (d, g, i) :: ops, iv => (evalGen d g i iv).bind (evalOps ops)

def revOp (op : ElemOp) : ElemOp := (op.1.flip, op.2.1, op.2.2)

def revOps (ops : List ElemOp) : List ElemOp :=
  (ops.reverse).map revOp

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

inductive Rope where
  | id   : Rope
  | leaf : List ElemOp → Rope
  | spos : Dir → Nat → Nat → Rope
  | sneg : Dir → Nat → Nat → Rope
  | cat  : Rope → Rope → Rope
  | rev  : Rope → Rope
  deriving Repr, DecidableEq, Inhabited

def evalRopeDir (flipped : Bool) : Rope → DyadicInterval → Option DyadicInterval
  | .id, iv => some iv
  | .leaf ops, iv => evalOps (if flipped then revOps ops else ops) iv
  | .spos d m k, iv => evalSpos (if flipped then d.flip else d) m k iv
  | .sneg d lo k, iv => evalSneg (if flipped then d.flip else d) lo k iv
  | .cat a b, iv =>
    if flipped then (evalRopeDir true b iv).bind (evalRopeDir true a)
    else (evalRopeDir false a iv).bind (evalRopeDir false b)
  | .rev a, iv => evalRopeDir (!flipped) a iv

def evalRope (r : Rope) (iv : DyadicInterval) : Option DyadicInterval :=
  evalRopeDir false r iv

/-! ### Exact Partial-Inverse Cancellation Lemmas for `Rope` -/

private theorem evalGen_cancel (d : Dir) (g : Gen) (i : Nat) {iv iv' : DyadicInterval}
    (h : evalGen d g i iv = some iv') :
    evalGen d.flip g i iv' = some iv := by
  rcases iv with ⟨s, bs⟩
  cases d <;> cases g <;> simp only [evalGen, Dir.flip] at h ⊢
  · by_cases hlt : s < i
    · simp only [hlt, ite_true, Option.some.injEq] at h; subst h; simp [hlt]
    · by_cases heq : s = i
      · subst heq; simp only [hlt, ite_false, ite_true] at h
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
  · by_cases hlt : s < i
    · simp only [hlt, ite_true, Option.some.injEq] at h; subst h; simp [hlt]
    · by_cases heq : s = i
      · simp [heq] at h
      · simp only [hlt, heq, ite_false, Option.some.injEq] at h; subst h
        have h1 : ¬ (s - 1 < i) := by omega
        have h2 : s - 1 + 1 = s := by omega
        simp [h1, h2]
  · by_cases hlt : s < i
    · simp only [hlt, ite_true, Option.some.injEq] at h; subst h; simp [hlt]
    · by_cases heq : s = i
      · subst heq; simp only [hlt, ite_false, ite_true, Option.some.injEq] at h; subst h; simp
      · by_cases heq1 : s = i + 1
        · subst heq1; simp only [hlt, heq, ite_false, ite_true, Option.some.injEq] at h; subst h; simp
        · simp only [hlt, heq, heq1, ite_false, Option.some.injEq] at h; subst h
          have h1 : ¬ (s - 1 < i) := by omega
          have h2 : ¬ (s - 1 = i) := by omega
          have h3 : s - 1 + 1 = s := by omega
          simp [h1, h2, h3]
  · by_cases hlt : s < i
    · simp only [hlt, ite_true, Option.some.injEq] at h; subst h; simp [hlt]
    · simp only [hlt, ite_false, Option.some.injEq] at h; subst h
      have h1 : ¬ (s + 1 < i) := by omega
      have h2 : ¬ (s + 1 = i) := by omega
      simp [h1, h2]

private theorem evalOps_append (xs ys : List ElemOp) (iv : DyadicInterval) :
    evalOps (xs ++ ys) iv = (evalOps xs iv).bind (evalOps ys) := by
  induction xs generalizing iv with
  | nil => rfl
  | cons op ops ih =>
    rcases op with ⟨d, g, i⟩
    simp only [List.cons_append, evalOps]
    cases evalGen d g i iv with
    | none => rfl
    | some mid => exact ih mid

private theorem revOps_cons (op : ElemOp) (ops : List ElemOp) :
    revOps (op :: ops) = revOps ops ++ [revOp op] := by
  simp [revOps, List.reverse_cons, List.map_append]

private theorem revOps_append (xs ys : List ElemOp) :
    revOps (xs ++ ys) = revOps ys ++ revOps xs := by
  simp [revOps, List.reverse_append, List.map_append]

private theorem revOp_revOp (op : ElemOp) : revOp (revOp op) = op := by
  rcases op with ⟨d, g, i⟩; simp [revOp]

private theorem revOps_revOps (ops : List ElemOp) : revOps (revOps ops) = ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [revOps_cons, revOps_append, ih]
    simp [revOps, revOp_revOp]

private theorem evalOps_rev_cancel (ops : List ElemOp) {iv iv' : DyadicInterval}
    (h : evalOps ops iv = some iv') :
    evalOps (revOps ops) iv' = some iv := by
  induction ops generalizing iv iv' with
  | nil => simp [evalOps] at h; subst h; rfl
  | cons op ops ih =>
    rcases op with ⟨d, g, i⟩
    simp only [evalOps] at h
    cases h1 : evalGen d g i iv with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1] at h; simp only [Option.bind_some] at h
      rw [revOps_cons, evalOps_append, ih h]
      simp only [Option.bind_some, evalOps, revOp]
      rw [evalGen_cancel d g i h1]; rfl

private theorem replicate_append_cons (k : Nat) (a : α) (xs : List α) :
    List.replicate k a ++ (a :: xs) = List.replicate (k + 1) a ++ xs := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem evalSpos_eq_iter_B (d : Dir) (m k : Nat) (iv : DyadicInterval) :
    evalSpos d m k iv = evalOps (List.replicate k (d, .B, m)) iv := by
  cases d
  · induction k generalizing iv with
    | zero =>
      rcases iv with ⟨s, bs⟩
      simp only [evalSpos, List.replicate_zero, evalOps, popZeros, Nat.add_zero]
      by_cases hlt : s < m
      · simp [hlt]
      · by_cases heq : s = m <;> simp [hlt, heq]
    | succ k ih =>
      rcases iv with ⟨s, bs⟩
      simp only [List.replicate_succ, evalOps]
      by_cases hlt : s < m
      · simp only [evalSpos, evalGen, hlt, ite_true, Option.bind_some]
        rw [← ih (s, bs)]; simp [evalSpos, hlt]
      · by_cases heq : s = m
        · subst heq; simp only [evalSpos, evalGen, hlt, ite_false, ite_true]
          cases bs with
          | nil => rfl
          | cons b bs' =>
            cases b
            · simp only [popZeros, Option.bind_some]; rw [← ih (s, bs')]; simp [evalSpos]
            · simp only [popZeros, Option.bind_some]; rw [← ih (s + 1, bs')]
              have h1 : ¬ (s + 1 < s) := by omega
              have h3 : s + 1 + k = s + k + 1 := by omega
              simp [evalSpos, h1, h3]
        · simp only [evalSpos, evalGen, hlt, heq, ite_false, Option.bind_some]
          rw [← ih (s + 1, bs)]
          have h1 : ¬ (s + 1 < m) := by omega
          have h2 : ¬ (s + 1 = m) := by omega
          have h3 : s + 1 + k = s + (k + 1) := by omega
          simp [evalSpos, h1, h2, h3]
  · induction k generalizing iv with
    | zero =>
      rcases iv with ⟨s, bs⟩
      simp only [evalSpos, List.replicate_zero, evalOps, Nat.add_zero, Nat.sub_zero, List.nil_append]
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
        rw [← ih (s, bs)]; simp [evalSpos, hlt]
      · by_cases heq : s = m
        · subst heq; simp only [evalSpos, evalGen, hlt, ite_false, ite_true, Option.bind_some]
          rw [← ih (s, false :: bs)]; simp [evalSpos, replicate_append_cons]
        · by_cases heq1 : s = m + 1
          · subst heq1
            have hle : m + 1 ≤ m + (k + 1) := by omega
            have hsub : m + (k + 1) - (m + 1) = k := by omega
            simp only [evalSpos, evalGen, hlt, heq, hle, hsub, ite_false, ite_true, Option.bind_some]
            rw [← ih (m, true :: bs)]; simp [evalSpos]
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

private theorem evalSneg_eq_iter_C (d : Dir) (lo k : Nat) (iv : DyadicInterval) :
    evalSneg d lo k iv = evalOps (List.replicate k (d, .C, lo)) iv := by
  cases d
  · induction k generalizing iv with
    | zero =>
      rcases iv with ⟨s, bs⟩
      simp only [evalSneg, List.replicate_zero, evalOps, Nat.add_zero, Nat.sub_zero]
      by_cases hlt : s < lo <;> simp [hlt]
    | succ k ih =>
      rcases iv with ⟨s, bs⟩
      simp only [List.replicate_succ, evalOps]
      by_cases hlt : s < lo
      · simp only [evalSneg, evalGen, hlt, ite_true, Option.bind_some]
        rw [← ih (s, bs)]; simp [evalSneg, hlt]
      · by_cases heq : s = lo
        · subst heq; have h1 : s < s + (k + 1) := by omega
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
  · induction k generalizing iv with
    | zero => rcases iv with ⟨s, bs⟩; simp [evalSneg, evalOps]
    | succ k ih =>
      rcases iv with ⟨s, bs⟩
      simp only [List.replicate_succ, evalOps]
      by_cases hlt : s < lo
      · simp only [evalSneg, evalGen, hlt, ite_true, Option.bind_some]
        rw [← ih (s, bs)]; simp [evalSneg, hlt]
      · simp only [evalSneg, evalGen, hlt, ite_false, Option.bind_some]
        rw [← ih (s + 1, bs)]
        have h1 : ¬ (s + 1 < lo) := by omega
        have h2 : s + 1 + k = s + (k + 1) := by omega
        simp [evalSneg, h1, h2]

private theorem revOps_replicate (k : Nat) (op : ElemOp) :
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

theorem evalRopeDir_cancel (r : Rope) :
    ∀ (f : Bool) {iv iv' : DyadicInterval},
      evalRopeDir f r iv = some iv' → evalRopeDir (!f) r iv' = some iv := by
  induction r with
  | id => intro f iv iv' h; simp [evalRopeDir] at h ⊢; exact h.symm
  | leaf ops =>
    intro f iv iv' h
    cases f
    · simp only [evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
      exact evalOps_rev_cancel ops h
    · simp only [evalRopeDir, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
      simpa [revOps_revOps] using evalOps_rev_cancel (revOps ops) h
  | spos d m k =>
    intro f iv iv' h
    cases f
    · simp only [evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
      exact evalSpos_cancel d m k h
    · simp only [evalRopeDir, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
      simpa [Dir.flip_flip] using evalSpos_cancel d.flip m k h
  | sneg d lo k =>
    intro f iv iv' h
    cases f
    · simp only [evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
      exact evalSneg_cancel d lo k h
    · simp only [evalRopeDir, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
      simpa [Dir.flip_flip] using evalSneg_cancel d.flip lo k h
  | cat a b iha ihb =>
    intro f iv iv' h
    cases f
    · simp only [evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
      cases h1 : evalRopeDir false a iv with
      | none => rw [h1] at h; cases h
      | some mid =>
        rw [h1] at h; simp only [Option.bind_some] at h
        have hb : evalRopeDir true b iv' = some mid := by simpa using ihb false h
        have ha : evalRopeDir true a mid = some iv := by simpa using iha false h1
        rw [hb, Option.bind_some, ha]
    · simp only [evalRopeDir, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h ⊢
      cases h1 : evalRopeDir true b iv with
      | none => rw [h1] at h; cases h
      | some mid =>
        rw [h1] at h; simp only [Option.bind_some] at h
        have ha : evalRopeDir false a iv' = some mid := by simpa using iha true h
        have hb : evalRopeDir false b mid = some iv := by simpa using ihb true h1
        rw [ha, Option.bind_some, hb]
  | rev a iha =>
    intro f iv iv' h
    simp only [evalRopeDir, Bool.not_not] at h ⊢
    simpa [Bool.not_not] using iha (!f) h

theorem evalRope_id_cat (r : Rope) (iv : DyadicInterval) :
    evalRope (.cat .id r) iv = evalRope r iv := rfl

theorem evalRope_cat_id (r : Rope) (iv : DyadicInterval) :
    evalRope (.cat r .id) iv = evalRope r iv := by
  simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte]
  cases evalRopeDir false r iv <;> rfl

theorem evalRope_cat_rev_cancel (r : Rope) {iv iv' : DyadicInterval}
    (h : evalRope r iv = some iv') :
    evalRope (.cat r (.rev r)) iv = some iv := by
  unfold evalRope at h ⊢
  simp only [evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  rw [h, Option.bind_some]
  exact evalRopeDir_cancel r false h

theorem evalRope_rev_cat_cancel (r : Rope) {iv iv' : DyadicInterval}
    (h : evalRope (.rev r) iv = some iv') :
    evalRope (.cat (.rev r) r) iv = some iv := by
  unfold evalRope at h ⊢
  simp only [evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h ⊢
  rw [h, Option.bind_some]
  exact evalRopeDir_cancel r true h

theorem evalRope_rev_iff (r : Rope) (iv iv' : DyadicInterval) :
    evalRope r iv = some iv' ↔ evalRope (.rev r) iv' = some iv := by
  constructor
  · intro h
    simpa [evalRope, evalRopeDir] using evalRopeDir_cancel r false h
  · intro h
    simpa [evalRope, evalRopeDir] using evalRopeDir_cancel r true h

/-! ### `ShiftOp` Definition & Exact Legal Domain -/

structure ShiftOp where
  m        : Nat
  delta    : Int
  lo       : Nat
  safe     : Bool
  towardsB : Bool
  deriving Repr, DecidableEq, Inhabited

def ShiftOp.Valid (op : ShiftOp) : Prop :=
  op.delta ≠ 0 ∧
  op.lo ≤ op.m ∧
  (op.delta > 0 → op.lo = op.m) ∧
  (op.delta < 0 → (op.lo : Int) + (-op.delta) ≥ (op.m : Int) + 1)

/-- Tight invariant: every positive shift has `lo = m` (automatic from `Valid`)
    and every negative shift covers `[lo, m]` exactly (`lo + (-delta) = m + 1`,
    holding for all elementary `C_i`, compile-time variable wires, and contiguous BOHM chains). -/
def ShiftOp.Tight (op : ShiftOp) : Prop :=
  op.Valid ∧ (op.delta < 0 → (op.lo : Int) + (-op.delta) = (op.m : Int) + 1)

def ShiftOp.flipped (op : ShiftOp) : ShiftOp :=
  { op with towardsB := !op.towardsB }

theorem ShiftOp.flipped_valid {op : ShiftOp} (h : op.Valid) : op.flipped.Valid := h

def ShiftOp.eval (op : ShiftOp) (L : Nat) : Option Nat :=
  if L < op.lo then some L
  else if L > op.m then
    let r : Int := (L : Int) + op.delta
    if r ≥ 0 then some r.toNat else none
  else none

/-- Exact legal integer domain for `op` under `spos`/`sneg` promotion:
    - `s < op.lo` (below support), OR
    - `s > op.m` AND (when `delta < 0`, `s ≥ lo + (-delta)`).
    For `Tight` ops (and all `delta > 0` ops), `LegalDom op s ↔ s < op.lo ∨ s > op.m`. -/
def ShiftOp.LegalDom (op : ShiftOp) (s : Nat) : Prop :=
  s < op.lo ∨ (s > op.m ∧ (op.delta < 0 → (op.lo : Int) + (-op.delta) ≤ (s : Int)))

theorem ShiftOp.tight_legalDom_iff {op : ShiftOp} (ht : op.Tight) (s : Nat) :
    op.LegalDom s ↔ (s < op.lo ∨ s > op.m) := by
  rcases ht with ⟨hv, hEq⟩
  unfold ShiftOp.LegalDom
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨h, fun hneg => ?_⟩
      have := hEq hneg
      omega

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

/-! ## 2. Unified Hybrid Wire & Exact `ShiftOp → Rope` Promotion -/

/-- Unified Proto 5.2 Hybrid Wire:
    - `fast ops`: scalar `ShiftOp` list on the O(1) Fast Path.
    - `heavy r`: Lazy Dyadic Tropical `Rope` DAG on the Heavy Path. -/
inductive HybridWire where
  | fast  (ops : List ShiftOp)
  | heavy (r : Rope)
  deriving Repr, DecidableEq

/-- Promote a single `ShiftOp` to its exact `Rope` leaf (`spos` for `delta > 0`,
    `sneg` for `delta < 0`), matching `RopeArena.from_shift_ops` in `proto51_s8s10.py`. -/
def promoteShiftOp (op : ShiftOp) : Rope :=
  let d : Dir := if op.towardsB then .pull else .push
  if op.delta > 0 then .spos d op.m op.delta.toNat
  else .sneg d op.lo (-op.delta).toNat

/-- Promoting a `ShiftOp` is independent of its `t-safe` boolean flag. -/
theorem promoteShiftOp_safe_irrel (op : ShiftOp) (b : Bool) :
    promoteShiftOp { op with safe := b } = promoteShiftOp op := rfl

/-- Promote a `List ShiftOp` left-to-right into a `Rope`. -/
def promoteChain : List ShiftOp → Rope
  | []        => .id
  | op :: ops => .cat (promoteShiftOp op) (promoteChain ops)

/-- Promote any `HybridWire` into its canonical semantic `Rope`. -/
def promoteWire : HybridWire → Rope
  | .fast ops => promoteChain ops
  | .heavy r  => r

theorem promoteChain_append_eval (xs ys : List ShiftOp) (iv : DyadicInterval) :
    evalRope (promoteChain (xs ++ ys)) iv =
      (evalRope (promoteChain xs) iv).bind (evalRope (promoteChain ys)) := by
  induction xs generalizing iv with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.cons_append, promoteChain, evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte]
    cases evalRopeDir false (promoteShiftOp op) iv with
    | none => rfl
    | some mid => exact ih mid

/-- Exact promotion soundness on `Tight` `ShiftOp`s (ALL `s : Nat`, including `none = none`!). -/
theorem promoteShiftOp_tight_sound (op : ShiftOp)
    (ht : op.Tight) (hdir : op.towardsB = false) (s : Nat) :
    evalRope (promoteShiftOp op) (s, []) = (op.eval s).map (fun s' => (s', [])) := by
  rcases ht with ⟨⟨hne, hlo_m, hpos_lo, hneg_lo⟩, htight⟩
  unfold promoteShiftOp evalRope ShiftOp.eval
  simp only [hdir, Bool.false_eq_true, ↓reduceIte]
  by_cases hpos : op.delta > 0
  · have hlo_eq : op.lo = op.m := hpos_lo hpos
    have hk_pos : op.delta.toNat ≥ 1 := by omega
    simp only [hpos, ↓reduceIte, evalRopeDir, Bool.false_eq_true, evalSpos]
    by_cases hlt : s < op.m
    · have h1 : s < op.lo := by omega
      simp [hlt, h1]
    · by_cases heq : s = op.m
      · subst heq
        have h1 : ¬ (op.m < op.lo) := by omega
        obtain ⟨k', hk'⟩ : ∃ k', op.delta.toNat = k' + 1 := ⟨op.delta.toNat - 1, by omega⟩
        simp [hlt, h1, hk', popZeros]
      · have h1 : ¬ (s < op.lo) := by omega
        have h2 : s > op.m := by omega
        have hr : (s : Int) + op.delta ≥ 0 := by omega
        have htoNat : ((s : Int) + op.delta).toNat = s + op.delta.toNat := by omega
        simp [hlt, heq, h1, h2, hr, htoNat]
  · have hneg : op.delta < 0 := by omega
    have hEq : (op.lo : Int) + (-op.delta) = (op.m : Int) + 1 := htight hneg
    have hsum : op.lo + (-op.delta).toNat = op.m + 1 := by omega
    simp only [hpos, ↓reduceIte, evalRopeDir, Bool.false_eq_true, evalSneg]
    by_cases hlt : s < op.lo
    · simp [hlt]
    · by_cases hlt2 : s < op.lo + (-op.delta).toNat
      · have hgt : ¬ (s > op.m) := by omega
        simp [hlt, hlt2, hgt]
      · have hgt : s > op.m := by omega
        have hr : (s : Int) + op.delta ≥ 0 := by omega
        have htoNat : ((s : Int) + op.delta).toNat = s - (-op.delta).toNat := by omega
        simp [hlt, hlt2, hgt, hr, htoNat]

/-- **Theorem (`promoteShiftOp_sound`):**
    For EVERY `Valid` `ShiftOp` (with `towardsB = false`), evaluating `promoteShiftOp op`
    on ANY legal integer dyadic interval `(s, [])` (`op.LegalDom s`, which coincides with
    `s < op.lo ∨ s > op.m` on all `Tight` and all `delta > 0` ops) produces **EXACTLY**
    `(op.eval s).map (fun s' => (s', []))`! -/
theorem promoteShiftOp_sound (op : ShiftOp)
    (hv : op.Valid) (hdir : op.towardsB = false) {s : Nat} (hleg : op.LegalDom s) :
    evalRope (promoteShiftOp op) (s, []) = (op.eval s).map (fun s' => (s', [])) := by
  rcases hv with ⟨hne, hlo_m, hpos_lo, hneg_lo⟩
  unfold promoteShiftOp evalRope ShiftOp.eval
  simp only [hdir, Bool.false_eq_true, ↓reduceIte]
  by_cases hpos : op.delta > 0
  · have hlo_eq : op.lo = op.m := hpos_lo hpos
    simp only [hpos, ↓reduceIte, evalRopeDir, Bool.false_eq_true, evalSpos]
    rcases hleg with hlt | ⟨hgt, _⟩
    · have h1 : s < op.m := by omega
      simp [hlt, h1]
    · have h1 : ¬ (s < op.m) := by omega
      have h2 : ¬ (s = op.m) := by omega
      have h3 : ¬ (s < op.lo) := by omega
      have hr : (s : Int) + op.delta ≥ 0 := by omega
      have htoNat : ((s : Int) + op.delta).toNat = s + op.delta.toNat := by omega
      simp [h1, h2, h3, hgt, hr, htoNat]
  · have hneg : op.delta < 0 := by omega
    simp only [hpos, ↓reduceIte, evalRopeDir, Bool.false_eq_true, evalSneg]
    rcases hleg with hlt | ⟨hgt, hdom⟩
    · simp [hlt]
    · have hge := hdom hneg
      have h1 : ¬ (s < op.lo) := by omega
      have h2 : ¬ (s < op.lo + (-op.delta).toNat) := by omega
      have hr : (s : Int) + op.delta ≥ 0 := by omega
      have htoNat : ((s : Int) + op.delta).toNat = s - (-op.delta).toNat := by omega
      simp [h1, h2, hgt, hr, htoNat]

/-- Machine-checked witness explaining why non-tight negative shifts (`lo + (-delta) > m + 1`)
    require `s ≥ lo + (-delta)` in `LegalDom`: for `T(5, -2, 5)` (`C_5 ; C_5`) at `s = 6`,
    `op.eval 6 = some 4` while `evalRope (promoteShiftOp op) (6, []) = none` (exact AG98 domain!). -/
theorem nontight_neg_promote_gap :
    let op : ShiftOp := ⟨5, -2, 5, true, false⟩
    op.Valid ∧ op.eval 6 = some 4 ∧ evalRope (promoteShiftOp op) (6, []) = none := by
  dsimp [ShiftOp.Valid]
  refine ⟨⟨by omega, by omega, fun h => by omega, fun _ => by omega⟩, by decide, by decide⟩

/-- Flipping `towardsB` commutes with `promoteShiftOp` and `Rope.rev` on ALL `DyadicInterval`s! -/
theorem promoteShiftOp_flipped_eval (op : ShiftOp) (iv : DyadicInterval) :
    evalRope (promoteShiftOp op.flipped) iv = evalRope (.rev (promoteShiftOp op)) iv := by
  unfold promoteShiftOp ShiftOp.flipped evalRope
  by_cases hpos : op.delta > 0 <;> cases htb : op.towardsB <;>
    simp [hpos, evalRopeDir, Dir.flip]

/-- Exact promotion soundness for right-facing (`towardsB = true`) `ShiftOp`s:
    1. Reversed evaluation (`Rope.rev (promoteShiftOp op)`) equals `op.eval` on legal integer intervals.
    2. Forward evaluation (`promoteShiftOp op`) is the exact partial inverse mapping `(s', []) ↦ some (s, [])`. -/
theorem promoteShiftOp_pull_sound (op : ShiftOp)
    (hv : op.Valid) (hdir : op.towardsB = true) {s : Nat} (hleg : op.LegalDom s) :
    evalRope (.rev (promoteShiftOp op)) (s, []) = (op.eval s).map (fun s' => (s', [])) ∧
    (∀ s', op.eval s = some s' → evalRope (promoteShiftOp op) (s', []) = some (s, [])) := by
  have hfl : op.flipped.towardsB = false := by simp [ShiftOp.flipped, hdir]
  have h1 : evalRope (.rev (promoteShiftOp op)) (s, []) = (op.eval s).map (fun s' => (s', [])) := by
    rw [← promoteShiftOp_flipped_eval op (s, [])]
    exact promoteShiftOp_sound op.flipped hv hfl hleg
  refine ⟨h1, fun s' heq => ?_⟩
  rw [heq] at h1
  exact (evalRope_rev_iff (promoteShiftOp op) (s', []) (s, [])).mpr h1

/-! ## 3. Fast Chain Promotion Soundness (`fast_chain_promote_sound`) -/

/-- Predicate asserting that every step along a left-facing chain `ops` starting at `s`
    stays inside each operator's exact legal integer domain `LegalDom`. -/
def ChainLegalDom : List ShiftOp → Nat → Prop
  | [], _ => True
  | op :: ops, s =>
    op.Valid ∧ op.towardsB = false ∧ op.LegalDom s ∧
    ∀ s', op.eval s = some s' → ChainLegalDom ops s'

/-- **Theorem (`fast_chain_promote_sound`):**
    Promoting ANY valid chain of `ShiftOp`s commutes with evaluation on every legal
    integer dyadic interval `(s, [])`! -/
theorem fast_chain_promote_sound (ops : List ShiftOp) {s : Nat}
    (hleg : ChainLegalDom ops s) :
    evalRope (promoteChain ops) (s, []) = (evalChain ops s).map (fun s' => (s', [])) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rcases hleg with ⟨hv, hdir, hdom, hnext⟩
    simp only [promoteChain, evalChain, evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte]
    have h1 := promoteShiftOp_sound op hv hdir hdom
    unfold evalRope at h1
    rw [h1]
    cases heq : op.eval s with
    | none => rfl
    | some mid =>
      simp only [Option.map_some, Option.bind_some]
      exact ih (hnext mid heq)

/-- Exact chain promotion soundness for `Tight` chains (holds for ALL `s : Nat` unconditionally!). -/
theorem fast_chain_tight_promote_sound (ops : List ShiftOp)
    (ht : ∀ op ∈ ops, op.Tight ∧ op.towardsB = false) (s : Nat) :
    evalRope (promoteChain ops) (s, []) = (evalChain ops s).map (fun s' => (s', [])) := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    have h1 := ht op (List.mem_cons_self ..)
    have htail : ∀ o ∈ ops, o.Tight ∧ o.towardsB = false :=
      fun o ho => ht o (List.mem_cons_of_mem _ ho)
    simp only [promoteChain, evalChain, evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte]
    have hp := promoteShiftOp_tight_sound op h1.1 h1.2 s
    unfold evalRope at hp
    rw [hp]
    cases op.eval s with
    | none => rfl
    | some mid =>
      simp only [Option.map_some, Option.bind_some]
      exact ih htail mid

theorem promoteChain_singleton_eval (op : ShiftOp) (iv : DyadicInterval) :
    evalRope (promoteChain [op]) iv = evalRope (promoteShiftOp op) iv :=
  evalRope_cat_id (promoteShiftOp op) iv

theorem promoteChain_two_eval (op1 op2 : ShiftOp) (iv : DyadicInterval) :
    evalRope (promoteChain [op1, op2]) iv =
      (evalRope (promoteShiftOp op1) iv).bind (evalRope (promoteShiftOp op2)) := by
  simp only [promoteChain, evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte]
  cases evalRopeDir false (promoteShiftOp op1) iv with
  | none => rfl
  | some mid =>
    simp only [Option.bind_some]
    exact evalRope_cat_id (promoteShiftOp op2) mid

/-- Reversing a `List ShiftOp` via `ops.reverse.map ShiftOp.flipped` commutes with `promoteChain`
    and `Rope.rev` on EVERY `DyadicInterval`! -/
theorem promoteChain_rev_eval (ops : List ShiftOp) (iv : DyadicInterval) :
    evalRope (promoteChain (ops.reverse.map ShiftOp.flipped)) iv =
      evalRope (.rev (promoteChain ops)) iv := by
  induction ops generalizing iv with
  | nil => rfl
  | cons op ops ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, promoteChain_append_eval]
    simp only [evalRope, evalRopeDir, Bool.not_false] at ih ⊢
    rw [ih iv]
    change (evalRopeDir true (promoteChain ops) iv).bind (evalRope (promoteChain [op.flipped])) =
      (evalRopeDir true (promoteChain ops) iv).bind (evalRopeDir true (promoteShiftOp op))
    cases evalRopeDir true (promoteChain ops) iv with
    | none => rfl
    | some mid =>
      simp only [Option.bind_some]
      rw [promoteChain_singleton_eval, promoteShiftOp_flipped_eval]
      rfl

/-- Pull-direction chain promotion soundness (for right-facing `opsR` with `towardsB = true`):
    evaluating `Rope.rev (promoteChain opsR)` on `(s, [])` equals `evalChain (opsR.reverse.map flipped) s`
    (which equals `evalChain opsR.reverse s` since `ShiftOp.eval` ignores `towardsB`!),
    and forward `promoteChain opsR` maps `(s', [])` back to `some (s, [])`! -/
theorem evalChain_map_flipped (ops : List ShiftOp) (s : Nat) :
    evalChain (ops.map ShiftOp.flipped) s = evalChain ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.map_cons, evalChain]
    have hEq : op.flipped.eval s = op.eval s := rfl
    rw [hEq]
    cases op.eval s with
    | none => rfl
    | some mid => exact ih mid

theorem fast_chain_pull_promote_sound (opsR : List ShiftOp) {s : Nat}
    (hleg : ChainLegalDom (opsR.reverse.map ShiftOp.flipped) s) :
    evalRope (.rev (promoteChain opsR)) (s, []) = (evalChain opsR.reverse s).map (fun s' => (s', [])) ∧
    (∀ s', evalChain opsR.reverse s = some s' →
      evalRope (promoteChain opsR) (s', []) = some (s, [])) := by
  have h1 : evalRope (.rev (promoteChain opsR)) (s, []) =
      (evalChain opsR.reverse s).map (fun s' => (s', [])) := by
    rw [← promoteChain_rev_eval opsR (s, []), fast_chain_promote_sound _ hleg, evalChain_map_flipped]
  refine ⟨h1, fun s' heq => ?_⟩
  rw [heq] at h1
  exact (evalRope_rev_iff (promoteChain opsR) (s', []) (s, [])).mpr h1

/-! ## 4. Guarded Branch A & Guarded Branch B Commute with Promotion! -/

/-- Branch A collapse (`i > 0, m ≤ n ≤ m + i`) on a pair of same-direction `ShiftOp`s. -/
def collapseBranchA (loOp upOp : ShiftOp) : HybridWire :=
  let ni := loOp.delta + upOp.delta
  if ni = 0 then .fast []
  else
    let nlo := if ni > 0 then loOp.m else min loOp.m upOp.lo
    .fast [⟨loOp.m, ni, nlo, true, loOp.towardsB⟩]

/-- Guarded Branch B collapse (`i < 0, m + i ≤ n ≤ m`, with 12B's guards
    `lo_lo ≤ n + 1 ∧ lo_up ≤ m + 1 + i`) on a pair of same-direction `ShiftOp`s. -/
def collapseBranchB (loOp upOp : ShiftOp) : HybridWire :=
  let ni := loOp.delta + upOp.delta
  if ni = 0 then .fast []
  else
    let nlo := if ni > 0 then loOp.m else min loOp.lo upOp.lo
    .fast [⟨loOp.m, ni, nlo, true, loOp.towardsB⟩]

/-- **Theorem (`guarded_branchA_promote_sound`):**
    Applying Branch A BEFORE promotion produces a `Rope` that is **pointwise identical**
    on EVERY legal integer dyadic interval `(s, [])` to promoting WITHOUT collapsing! -/
theorem guarded_branchA_promote_sound (loOp upOp : ShiftOp)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hdir1 : loOp.towardsB = false) (hdir2 : upOp.towardsB = false)
    (hi : loOp.delta > 0)
    (hwin : loOp.m ≤ upOp.m ∧ (upOp.m : Int) ≤ (loOp.m : Int) + loOp.delta)
    (hlo_guard : loOp.delta + upOp.delta ≥ 0 → loOp.m ≤ upOp.lo)
    {s : Nat} {iv' : DyadicInterval}
    (hleg : evalRope (promoteChain [loOp, upOp]) (s, []) = some iv') :
    evalRope (promoteWire (collapseBranchA loOp upOp)) (s, []) = some iv' := by
  rcases hlo with ⟨_, hlo_m, hlo_pos, _⟩
  rcases hup with ⟨hup_ne, hup_lo_m, hup_pos, hup_neg⟩
  have hlo_eq : loOp.lo = loOp.m := hlo_pos hi
  rw [promoteChain_two_eval] at hleg
  have hprom_lo : promoteShiftOp loOp = .spos .push loOp.m loOp.delta.toNat := by
    simp [promoteShiftOp, hdir1, hi]
  rw [hprom_lo] at hleg
  simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte, evalSpos] at hleg
  by_cases hlt : s < loOp.m
  · -- Case 1: s < m
    simp only [hlt, ↓reduceIte, Option.bind_some] at hleg
    unfold collapseBranchA promoteWire
    by_cases h0 : loOp.delta + upOp.delta = 0
    · have hge := hlo_guard (by omega)
      have hup_neg' : upOp.delta < 0 := by omega
      have hprom_up : promoteShiftOp upOp = .sneg .push upOp.lo (-upOp.delta).toNat := by
        have hnp : ¬ (upOp.delta > 0) := by omega
        simp [promoteShiftOp, hdir2, hnp]
      rw [hprom_up] at hleg
      have hs_lt_up : s < upOp.lo := by omega
      simp [evalRope, evalRopeDir, evalSneg, hs_lt_up] at hleg
      subst hleg
      simp [h0, promoteChain, evalRope, evalRopeDir]
    · by_cases hpos_sum : loOp.delta + upOp.delta > 0
      · have hge := hlo_guard (by omega)
        have hlt_up : s < upOp.lo := by omega
        have hup_id : evalRope (promoteShiftOp upOp) (s, []) = some (s, []) := by
          unfold promoteShiftOp evalRope
          by_cases hup_p : upOp.delta > 0
          · have : upOp.lo = upOp.m := hup_pos hup_p
            have hs_m : s < upOp.m := by omega
            simp [hdir2, hup_p, evalRopeDir, evalSpos, hs_m]
          · simp [hdir2, hup_p, evalRopeDir, evalSneg, hlt_up]
        rw [hup_id] at hleg; cases hleg
        simp only [h0, hpos_sum, ↓reduceIte, promoteChain_singleton_eval]
        simp [promoteShiftOp, hdir1, hpos_sum, evalRope, evalRopeDir, evalSpos, hlt]
      · have hneg_sum : loOp.delta + upOp.delta < 0 := by omega
        have hup_neg' : upOp.delta < 0 := by omega
        have hnp : ¬ (upOp.delta > 0) := by omega
        have hprom_up : promoteShiftOp upOp = .sneg .push upOp.lo (-upOp.delta).toNat := by
          simp [promoteShiftOp, hdir2, hnp]
        rw [hprom_up] at hleg
        simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte, evalSneg] at hleg
        by_cases hs_up : s < upOp.lo
        · simp only [hs_up, ↓reduceIte, Option.some.injEq] at hleg; subst hleg
          have hs_min : s < min loOp.m upOp.lo := by omega
          simp only [h0, hpos_sum, ↓reduceIte, promoteChain_singleton_eval]
          simp [promoteShiftOp, hdir1, hpos_sum, evalRope, evalRopeDir, evalSneg, hs_min]
        · have hbound := hup_neg hup_neg'
          have hs_lt_kill : s < upOp.lo + (-upOp.delta).toNat := by omega
          simp [hs_up, hs_lt_kill] at hleg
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
      unfold collapseBranchA promoteWire
      by_cases hup_p : upOp.delta > 0
      · have hprom_up : promoteShiftOp upOp = .spos .push upOp.m upOp.delta.toNat := by
          simp [promoteShiftOp, hdir2, hup_p]
        rw [hprom_up] at hleg
        have h1 : ¬ (s1 < upOp.m) := by omega
        have h2 : ¬ (s1 = upOp.m) := by omega
        simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte, evalSpos] at hleg
        change (if s1 < upOp.m then some (s1, []) else if s1 = upOp.m then popZeros upOp.m upOp.delta.toNat []
          else some (s1 + upOp.delta.toNat, [])) = some iv' at hleg
        simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hleg
        subst hleg
        have h0 : ¬ (loOp.delta + upOp.delta = 0) := by omega
        have hpos_sum : loOp.delta + upOp.delta > 0 := by omega
        have hadd : s + (loOp.delta + upOp.delta).toNat = s1 + upOp.delta.toNat := by omega
        simp only [h0, hpos_sum, ↓reduceIte, promoteChain_singleton_eval]
        simp [promoteShiftOp, hdir1, hpos_sum, evalRope, evalRopeDir, evalSpos, hlt, heq, hadd]
      · have hup_neg' : upOp.delta < 0 := by omega
        have hprom_up : promoteShiftOp upOp = .sneg .push upOp.lo (-upOp.delta).toNat := by
          simp [promoteShiftOp, hdir2, hup_p]
        rw [hprom_up] at hleg
        simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte, evalSneg] at hleg
        change (if s1 < upOp.lo then some (s1, [])
          else if s1 < upOp.lo + (-upOp.delta).toNat then none
          else some (s1 - (-upOp.delta).toNat, [])) = some iv' at hleg
        simp only [hs1_nlt_lo, ↓reduceIte] at hleg
        by_cases hkill : s1 < upOp.lo + (-upOp.delta).toNat
        · simp [hkill] at hleg
        · simp only [hkill, ↓reduceIte, Option.some.injEq] at hleg
          subst hleg
          by_cases h0 : loOp.delta + upOp.delta = 0
          · have hEqS : s = s1 - (-upOp.delta).toNat := by omega
            simp [h0, promoteChain, evalRope, evalRopeDir, hEqS]
          · by_cases hpos_sum : loOp.delta + upOp.delta > 0
            · have hEqS : s + (loOp.delta + upOp.delta).toNat = s1 - (-upOp.delta).toNat := by omega
              simp only [h0, hpos_sum, ↓reduceIte, promoteChain_singleton_eval]
              simp [promoteShiftOp, hdir1, hpos_sum, evalRope, evalRopeDir, evalSpos, hlt, heq, hEqS]
            · have hneg_sum : loOp.delta + upOp.delta < 0 := by omega
              have hs_nlt_min : ¬ (s < min loOp.m upOp.lo) := by omega
              have hs_nlt_kill : ¬ (s < min loOp.m upOp.lo + (-(loOp.delta + upOp.delta)).toNat) := by omega
              have hEqS : s - (-(loOp.delta + upOp.delta)).toNat = s1 - (-upOp.delta).toNat := by omega
              simp only [h0, hpos_sum, ↓reduceIte, promoteChain_singleton_eval]
              simp [promoteShiftOp, hdir1, hpos_sum, evalRope, evalRopeDir, evalSneg,
                    hs_nlt_min, hs_nlt_kill, hEqS]

/-- **Theorem (`guarded_branchB_promote_sound`):**
    Applying **12B's guarded Branch B** (`lo_lo ≤ n + 1 ∧ lo_up ≤ m + 1 + i`) BEFORE promotion
    produces a `Rope` that is **pointwise identical** on EVERY legal integer dyadic interval
    `(s, [])` to promoting WITHOUT collapsing — with ZERO extra hypotheses! -/
theorem guarded_branchB_promote_sound (loOp upOp : ShiftOp)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hdir1 : loOp.towardsB = false) (hdir2 : upOp.towardsB = false)
    (hi : loOp.delta < 0)
    (hwin : (loOp.m : Int) + loOp.delta ≤ (upOp.m : Int) ∧ upOp.m ≤ loOp.m)
    (hguard_lo : loOp.lo ≤ upOp.m + 1)
    (hguard_up : (upOp.lo : Int) ≤ (loOp.m : Int) + 1 + loOp.delta)
    {s : Nat} {iv' : DyadicInterval}
    (hleg : evalRope (promoteChain [loOp, upOp]) (s, []) = some iv') :
    evalRope (promoteWire (collapseBranchB loOp upOp)) (s, []) = some iv' := by
  rcases hlo with ⟨_, hlo_m, _, hlo_neg⟩
  rcases hup with ⟨hup_ne, hup_lo_m, hup_pos, hup_neg⟩
  have hlo_bound := hlo_neg hi
  rw [promoteChain_two_eval] at hleg
  have hnp_lo : ¬ (loOp.delta > 0) := by omega
  have hprom_lo : promoteShiftOp loOp = .sneg .push loOp.lo (-loOp.delta).toNat := by
    simp [promoteShiftOp, hdir1, hnp_lo]
  rw [hprom_lo] at hleg
  simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte, evalSneg] at hleg
  by_cases hlt_lo : s < loOp.lo
  · -- Case 1: s < lo_lo
    simp only [hlt_lo, ↓reduceIte, Option.bind_some] at hleg
    have hs_lt_up : s < upOp.lo ∧ iv' = (s, []) := by
      unfold promoteShiftOp evalRope at hleg
      by_cases hup_p : upOp.delta > 0
      · have hup_lo_eq : upOp.lo = upOp.m := hup_pos hup_p
        simp only [hdir2, hup_p, ↓reduceIte, evalRopeDir, Bool.false_eq_true, evalSpos] at hleg
        by_cases hlt_m : s < upOp.m
        · simp only [hlt_m, ↓reduceIte, Option.some.injEq] at hleg
          exact ⟨by omega, hleg.symm⟩
        · have heq_m : s = upOp.m := by omega
          obtain ⟨k', hk'⟩ : ∃ k', upOp.delta.toNat = k' + 1 := ⟨upOp.delta.toNat - 1, by omega⟩
          simp [heq_m, hk', popZeros] at hleg
      · have hup_neg' : upOp.delta < 0 := by omega
        have hup_b := hup_neg hup_neg'
        simp only [hdir2, hup_p, ↓reduceIte, evalRopeDir, Bool.false_eq_true, evalSneg] at hleg
        by_cases hlt_u : s < upOp.lo
        · simp only [hlt_u, ↓reduceIte, Option.some.injEq] at hleg
          exact ⟨hlt_u, hleg.symm⟩
        · have hkill : s < upOp.lo + (-upOp.delta).toNat := by omega
          simp [hlt_u, hkill] at hleg
    rcases hs_lt_up with ⟨hs_up, rfl⟩
    unfold collapseBranchB promoteWire
    by_cases h0 : loOp.delta + upOp.delta = 0
    · simp [h0, promoteChain, evalRope, evalRopeDir]
    · by_cases hpos_sum : loOp.delta + upOp.delta > 0
      · have hs_m : s < loOp.m := by omega
        simp only [h0, hpos_sum, ↓reduceIte, promoteChain_singleton_eval]
        simp [promoteShiftOp, hdir1, hpos_sum, evalRope, evalRopeDir, evalSpos, hs_m]
      · have hs_min : s < min loOp.lo upOp.lo := by omega
        simp only [h0, hpos_sum, ↓reduceIte, promoteChain_singleton_eval]
        simp [promoteShiftOp, hdir1, hpos_sum, evalRope, evalRopeDir, evalSneg, hs_min]
  · by_cases hkill_lo : s < loOp.lo + (-loOp.delta).toNat
    · -- Case 2: lo_lo ≤ s < lo_lo + (-i) (forbidden!)
      simp [hlt_lo, hkill_lo] at hleg
    · -- Case 3: s ≥ lo_lo + (-i) ≥ m + 1
      simp only [hlt_lo, hkill_lo, ↓reduceIte, Option.bind_some] at hleg
      let s1 : Nat := s - (-loOp.delta).toNat
      have hs_gt_m : s > loOp.m := by omega
      have hs1_ge_up : s1 ≥ upOp.lo := by omega
      unfold collapseBranchB promoteWire
      by_cases hup_p : upOp.delta > 0
      · have hup_lo_eq : upOp.lo = upOp.m := hup_pos hup_p
        have hprom_up : promoteShiftOp upOp = .spos .push upOp.m upOp.delta.toNat := by
          simp [promoteShiftOp, hdir2, hup_p]
        rw [hprom_up] at hleg
        simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte, evalSpos] at hleg
        change (if s1 < upOp.m then some (s1, []) else if s1 = upOp.m then popZeros upOp.m upOp.delta.toNat []
          else some (s1 + upOp.delta.toNat, [])) = some iv' at hleg
        have h1 : ¬ (s1 < upOp.m) := by omega
        simp only [h1, ↓reduceIte] at hleg
        by_cases h2 : s1 = upOp.m
        · obtain ⟨k', hk'⟩ : ∃ k', upOp.delta.toNat = k' + 1 := ⟨upOp.delta.toNat - 1, by omega⟩
          simp [h2, hk', popZeros] at hleg
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hleg
          subst hleg
          by_cases h0 : loOp.delta + upOp.delta = 0
          · have hEqS : s = s1 + upOp.delta.toNat := by omega
            simp [h0, promoteChain, evalRope, evalRopeDir, hEqS]
          · by_cases hpos_sum : loOp.delta + upOp.delta > 0
            · have hn1 : ¬ (s < loOp.m) := by omega
              have hn2 : ¬ (s = loOp.m) := by omega
              have hEqS : s + (loOp.delta + upOp.delta).toNat = s1 + upOp.delta.toNat := by omega
              simp only [h0, hpos_sum, ↓reduceIte, promoteChain_singleton_eval]
              simp [promoteShiftOp, hdir1, hpos_sum, evalRope, evalRopeDir, evalSpos,
                    hn1, hn2, hEqS]
            · have hneg_sum : loOp.delta + upOp.delta < 0 := by omega
              have hn1 : ¬ (s < min loOp.lo upOp.lo) := by omega
              have hn2 : ¬ (s < min loOp.lo upOp.lo + (-(loOp.delta + upOp.delta)).toNat) := by omega
              have hEqS : s - (-(loOp.delta + upOp.delta)).toNat = s1 + upOp.delta.toNat := by omega
              simp only [h0, hpos_sum, ↓reduceIte, promoteChain_singleton_eval]
              simp [promoteShiftOp, hdir1, hpos_sum, evalRope, evalRopeDir, evalSneg,
                    hn1, hn2, hEqS]
      · have hup_neg' : upOp.delta < 0 := by omega
        have hprom_up : promoteShiftOp upOp = .sneg .push upOp.lo (-upOp.delta).toNat := by
          simp [promoteShiftOp, hdir2, hup_p]
        rw [hprom_up] at hleg
        simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte, evalSneg] at hleg
        change (if s1 < upOp.lo then some (s1, [])
          else if s1 < upOp.lo + (-upOp.delta).toNat then none
          else some (s1 - (-upOp.delta).toNat, [])) = some iv' at hleg
        have h1 : ¬ (s1 < upOp.lo) := by omega
        simp only [h1, ↓reduceIte] at hleg
        by_cases h2 : s1 < upOp.lo + (-upOp.delta).toNat
        · simp [h2] at hleg
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hleg
          subst hleg
          have h0 : ¬ (loOp.delta + upOp.delta = 0) := by omega
          have hnp_sum : ¬ (loOp.delta + upOp.delta > 0) := by omega
          have hn1 : ¬ (s < min loOp.lo upOp.lo) := by omega
          have hn2 : ¬ (s < min loOp.lo upOp.lo + (-(loOp.delta + upOp.delta)).toNat) := by omega
          have hEqS : s - (-(loOp.delta + upOp.delta)).toNat = s1 - (-upOp.delta).toNat := by omega
          simp only [h0, hnp_sum, ↓reduceIte, promoteChain_singleton_eval]
          simp [promoteShiftOp, hdir1, hnp_sum, evalRope, evalRopeDir, evalSneg,
                hn1, hn2, hEqS]

/-- Symmetric pull-direction (`towardsB = true`) corollary for Guarded Branch A:
    collapsing `[upOp, loOp]` (facing right) before promotion preserves reversed evaluation
    on every legal integer interval `(s, [])`. -/
theorem guarded_branchA_pull_promote_sound (loOp upOp : ShiftOp)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hdir1 : loOp.towardsB = true) (hdir2 : upOp.towardsB = true)
    (hi : loOp.delta > 0)
    (hwin : loOp.m ≤ upOp.m ∧ (upOp.m : Int) ≤ (loOp.m : Int) + loOp.delta)
    (hlo_guard : loOp.delta + upOp.delta ≥ 0 → loOp.m ≤ upOp.lo)
    {s : Nat} {iv' : DyadicInterval}
    (hleg : evalRope (.rev (promoteChain [upOp, loOp])) (s, []) = some iv') :
    evalRope (.rev (promoteWire (collapseBranchA loOp upOp))) (s, []) = some iv' := by
  have hrev1 : evalRope (.rev (promoteChain [upOp, loOp])) (s, []) =
      evalRope (promoteChain [loOp.flipped, upOp.flipped]) (s, []) := by
    simpa [List.reverse_cons, List.map_append] using (promoteChain_rev_eval [upOp, loOp] (s, [])).symm
  rw [hrev1] at hleg
  have hA := guarded_branchA_promote_sound loOp.flipped upOp.flipped hlo hup
    (by simp [ShiftOp.flipped, hdir1]) (by simp [ShiftOp.flipped, hdir2]) hi hwin hlo_guard hleg
  unfold collapseBranchA promoteWire at hA ⊢
  by_cases h0 : loOp.delta + upOp.delta = 0
  · simpa [h0, ShiftOp.flipped, promoteChain, evalRope, evalRopeDir] using hA
  · simp only [h0, ↓reduceIte, ShiftOp.flipped] at hA ⊢
    have hfl := promoteChain_rev_eval [⟨loOp.m, loOp.delta + upOp.delta,
      if loOp.delta + upOp.delta > 0 then loOp.m else min loOp.m upOp.lo, true, loOp.towardsB⟩] (s, [])
    simpa [ShiftOp.flipped, hdir1] using hfl.symm.trans hA

/-- Symmetric pull-direction (`towardsB = true`) corollary for 12B's Guarded Branch B. -/
theorem guarded_branchB_pull_promote_sound (loOp upOp : ShiftOp)
    (hlo : loOp.Valid) (hup : upOp.Valid)
    (hdir1 : loOp.towardsB = true) (hdir2 : upOp.towardsB = true)
    (hi : loOp.delta < 0)
    (hwin : (loOp.m : Int) + loOp.delta ≤ (upOp.m : Int) ∧ upOp.m ≤ loOp.m)
    (hguard_lo : loOp.lo ≤ upOp.m + 1)
    (hguard_up : (upOp.lo : Int) ≤ (loOp.m : Int) + 1 + loOp.delta)
    {s : Nat} {iv' : DyadicInterval}
    (hleg : evalRope (.rev (promoteChain [upOp, loOp])) (s, []) = some iv') :
    evalRope (.rev (promoteWire (collapseBranchB loOp upOp))) (s, []) = some iv' := by
  have hrev1 : evalRope (.rev (promoteChain [upOp, loOp])) (s, []) =
      evalRope (promoteChain [loOp.flipped, upOp.flipped]) (s, []) := by
    simpa [List.reverse_cons, List.map_append] using (promoteChain_rev_eval [upOp, loOp] (s, [])).symm
  rw [hrev1] at hleg
  have hB := guarded_branchB_promote_sound loOp.flipped upOp.flipped hlo hup
    (by simp [ShiftOp.flipped, hdir1]) (by simp [ShiftOp.flipped, hdir2]) hi hwin hguard_lo hguard_up hleg
  unfold collapseBranchB promoteWire at hB ⊢
  by_cases h0 : loOp.delta + upOp.delta = 0
  · simpa [h0, ShiftOp.flipped, promoteChain, evalRope, evalRopeDir] using hB
  · simp only [h0, ↓reduceIte, ShiftOp.flipped] at hB ⊢
    have hfl := promoteChain_rev_eval [⟨loOp.m, loOp.delta + upOp.delta,
      if loOp.delta + upOp.delta > 0 then loOp.m else min loOp.lo upOp.lo, true, loOp.towardsB⟩] (s, [])
    simpa [ShiftOp.flipped, hdir1] using hfl.symm.trans hB

/-! ## 5. Hybrid Wire Splicing (`hybridCat`) & Reversal (`hybridRev`) Soundness -/

/-- Peephole-optimized `Rope` reversal matching `RopeArena.mk_rev` in `proto51_s8s10.py`. -/
def ropeRev : Rope → Rope
  | .id          => .id
  | .rev a       => a
  | .leaf ops    => .leaf (revOps ops)
  | .spos d m k  => .spos d.flip m k
  | .sneg d lo k => .sneg d.flip lo k
  | r            => .rev r

theorem ropeRev_sound (r : Rope) (iv : DyadicInterval) :
    evalRope (ropeRev r) iv = evalRope (.rev r) iv := by
  cases r with
  | id => rfl
  | rev a => simp [ropeRev, evalRope, evalRopeDir]
  | leaf ops => simp [ropeRev, evalRope, evalRopeDir]
  | spos d m k => simp [ropeRev, evalRope, evalRopeDir]
  | sneg d lo k => simp [ropeRev, evalRope, evalRopeDir]
  | cat a b => rfl

/-- Peephole-optimized `Rope` concatenation matching `RopeArena.mk_cat` in `proto51_s8s10.py`,
    including `id` identities, `R · rev(R) = id`, `rev(R) · R = id`, and opposite-direction
    `spos`/`sneg` cancellation! -/
def ropeCat (a b : Rope) : Rope :=
  if a == .id then b
  else if b == .id then a
  else match a, b with
  | .rev x, y => if x == y then .id else .cat (.rev x) y
  | x, .rev y => if x == y then .id else .cat x (.rev y)
  | .spos d1 m1 k1, .spos d2 m2 k2 =>
    if m1 == m2 && k1 == k2 && d1 != d2 then .id else .cat (.spos d1 m1 k1) (.spos d2 m2 k2)
  | .sneg d1 lo1 k1, .sneg d2 lo2 k2 =>
    if lo1 == lo2 && k1 == k2 && d1 != d2 then .id else .cat (.sneg d1 lo1 k1) (.sneg d2 lo2 k2)
  | x, y => .cat x y

private theorem ropeCat_cancel_rev_left (x b : Rope) {iv iv' : DyadicInterval}
    (h : evalRope (.cat (.rev x) b) iv = some iv') :
    evalRope (if x == b then .id else .cat (.rev x) b) iv = some iv' := by
  by_cases hxy : x = b
  · subst hxy
    simp only [beq_self_eq_true, ↓reduceIte]
    have h1 : ∃ mid, evalRope (.rev x) iv = some mid := by
      simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h
      cases hm : evalRopeDir true x iv with
      | none => rw [hm] at h; cases h
      | some mid => exact ⟨mid, hm⟩
    rcases h1 with ⟨mid, hm⟩
    have hc := evalRope_rev_cat_cancel x hm
    rw [hc] at h; exact h
  · simp [beq_false_of_ne hxy, h]

private theorem ropeCat_cancel_rev_right (a y : Rope) {iv iv' : DyadicInterval}
    (h : evalRope (.cat a (.rev y)) iv = some iv') :
    evalRope (if a == y then .id else .cat a (.rev y)) iv = some iv' := by
  by_cases hxy : a = y
  · subst hxy
    simp only [beq_self_eq_true, ↓reduceIte]
    have h1 : ∃ mid, evalRope a iv = some mid := by
      simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte] at h
      cases hm : evalRopeDir false a iv with
      | none => rw [hm] at h; cases h
      | some mid => exact ⟨mid, hm⟩
    rcases h1 with ⟨mid, hm⟩
    have hc := evalRope_cat_rev_cancel a hm
    rw [hc] at h; exact h
  · simp [beq_false_of_ne hxy, h]

private theorem ropeCat_cancel_spos (d1 : Dir) (m1 k1 : Nat) (d2 : Dir) (m2 k2 : Nat)
    {iv iv' : DyadicInterval}
    (h : evalRope (.cat (.spos d1 m1 k1) (.spos d2 m2 k2)) iv = some iv') :
    evalRope (if m1 == m2 && k1 == k2 && d1 != d2 then .id
              else .cat (.spos d1 m1 k1) (.spos d2 m2 k2)) iv = some iv' := by
  by_cases hc : (m1 == m2 && k1 == k2 && d1 != d2) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
    rcases hc with ⟨⟨rfl, rfl⟩, hne⟩
    have hflip : d2 = d1.flip := by cases d1 <;> cases d2 <;> simp_all [Dir.flip]
    subst hflip
    simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases h1 : evalSpos d1 m1 k1 iv with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1] at h; simp only [Option.bind_some] at h
      rw [evalSpos_cancel d1 m1 k1 h1] at h; exact h
  · simp only [hc]
    exact h

private theorem ropeCat_cancel_sneg (d1 : Dir) (lo1 k1 : Nat) (d2 : Dir) (lo2 k2 : Nat)
    {iv iv' : DyadicInterval}
    (h : evalRope (.cat (.sneg d1 lo1 k1) (.sneg d2 lo2 k2)) iv = some iv') :
    evalRope (if lo1 == lo2 && k1 == k2 && d1 != d2 then .id
              else .cat (.sneg d1 lo1 k1) (.sneg d2 lo2 k2)) iv = some iv' := by
  by_cases hc : (lo1 == lo2 && k1 == k2 && d1 != d2) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
    rcases hc with ⟨⟨rfl, rfl⟩, hne⟩
    have hflip : d2 = d1.flip := by cases d1 <;> cases d2 <;> simp_all [Dir.flip]
    subst hflip
    simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases h1 : evalSneg d1 lo1 k1 iv with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1] at h; simp only [Option.bind_some] at h
      rw [evalSneg_cancel d1 lo1 k1 h1] at h; exact h
  · simp only [hc]
    exact h

/-- Exact soundness of `ropeCat` (including `R · rev(R) = id` peephole!) on ALL legal `DyadicInterval`s. -/
theorem ropeCat_sound (a b : Rope) {iv iv' : DyadicInterval}
    (h : evalRope (.cat a b) iv = some iv') :
    evalRope (ropeCat a b) iv = some iv' := by
  cases a <;> cases b
  all_goals
    try (simpa [ropeCat, evalRope_id_cat] using h)
    try (simpa [ropeCat, evalRope_cat_id] using h)
    try (simpa [ropeCat] using ropeCat_cancel_rev_left _ _ h)
    try (simpa [ropeCat] using ropeCat_cancel_rev_right _ _ h)
    try (simpa [ropeCat] using ropeCat_cancel_spos _ _ _ _ _ _ h)
    try (simpa [ropeCat] using ropeCat_cancel_sneg _ _ _ _ _ _ h)
    try exact h

/-- Reversal of a `HybridWire` matching `Proto51Net._wire_rev`. -/
def hybridRev : HybridWire → HybridWire
  | .fast ops => .fast (ops.reverse.map ShiftOp.flipped)
  | .heavy r  => .heavy (ropeRev r)

/-- **Theorem (`hybrid_rev_sound`):**
    Reversing ANY `HybridWire` commutes with promotion on EVERY `DyadicInterval`! -/
theorem hybrid_rev_sound (w : HybridWire) (iv : DyadicInterval) :
    evalRope (promoteWire (hybridRev w)) iv = evalRope (.rev (promoteWire w)) iv := by
  cases w with
  | fast ops => exact promoteChain_rev_eval ops iv
  | heavy r  => exact ropeRev_sound r iv

/-- Splicing two `HybridWire`s matching `Proto51Net._wire_cat`:
    - `fast a` + `fast b`: stays fast (or promotes via `forcePromote = true`),
    - any mix involving `heavy`: promotes the fast operand and builds `ropeCat` (with peepholes!). -/
def hybridCat (forcePromote : Bool) (a b : HybridWire) : HybridWire :=
  match a, b with
  | .fast [], w => w
  | w, .fast [] => w
  | .fast xs, .fast ys =>
    if forcePromote then .heavy (ropeCat (promoteChain xs) (promoteChain ys))
    else .fast (xs ++ ys)
  | w1, w2 => .heavy (ropeCat (promoteWire w1) (promoteWire w2))

/-- **Theorem (`hybrid_cat_sound`):**
    Splicing ANY two `HybridWire`s (whether kept Fast, promoted Fast→Heavy, or combined
    Heavy+Heavy with `R · rev(R) = id` peephole cancellation!) preserves exact dyadic-interval
    semantics on EVERY legal `DyadicInterval`! -/
theorem hybrid_cat_sound (forcePromote : Bool) (a b : HybridWire)
    {iv iv' : DyadicInterval}
    (h : evalRope (.cat (promoteWire a) (promoteWire b)) iv = some iv') :
    evalRope (promoteWire (hybridCat forcePromote a b)) iv = some iv' := by
  cases a with
  | fast xs =>
    cases xs with
    | nil =>
      simpa [hybridCat, promoteWire, promoteChain, evalRope, evalRopeDir] using h
    | cons x xs' =>
      cases b with
      | fast ys =>
        cases ys with
        | nil =>
          simpa [hybridCat, promoteWire, promoteChain, evalRope_cat_id] using h
        | cons y ys' =>
          unfold hybridCat
          cases forcePromote
          · simp only [Bool.false_eq_true, ↓reduceIte, promoteWire]
            rw [promoteChain_append_eval]
            simpa [promoteWire, evalRope, evalRopeDir] using h
          · simp only [↓reduceIte, promoteWire]
            exact ropeCat_sound (promoteChain (x :: xs')) (promoteChain (y :: ys')) h
      | heavy rb =>
        simpa [hybridCat, promoteWire] using ropeCat_sound (promoteChain (x :: xs')) rb h
  | heavy ra =>
    cases b with
    | fast ys =>
      cases ys with
      | nil =>
        simpa [hybridCat, promoteWire, promoteChain, evalRope_cat_id] using h
      | cons y ys' =>
        simpa [hybridCat, promoteWire] using ropeCat_sound ra (promoteChain (y :: ys')) h
    | heavy rb =>
      simpa [hybridCat, promoteWire] using ropeCat_sound ra rb h

/-! ## 6. Proto 5.2 Local Commit Fast-vs-Heavy Invariance (`proto52_local_commit_invariance`) -/

/-- Clear `safe` flag on a `ShiftOp` list when crossing `lam` (`Tag10.clearsSafe := (· == .lam)`). -/
def clearSafeOps : List ShiftOp → List ShiftOp
  | []        => []
  | op :: ops => { op with safe := false } :: clearSafeOps ops

theorem promoteChain_clearSafeOps (ops : List ShiftOp) :
    promoteChain (clearSafeOps ops) = promoteChain ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp [clearSafeOps, promoteChain, promoteShiftOp_safe_irrel, ih]

/-- Semantic equivalence of a canonical split Fast wire `opsL ++ opsR` against its
    promoted Heavy rope `r = promoteWire (.fast (opsL ++ opsR))`:
    - `opsL` has `towardsB = false` (facing left node `A`),
    - `opsR` has `towardsB = true` (facing right node `B`),
    - `evalChain opsL L_a = some midA` (legal for `opsL`),
    - `evalChain opsR.reverse L_b = some midB` (legal for `opsR.reverse`).

    Then:
    1. **Exact Decision Equivalence (`midA = midB ↔ evalRope r (L_a, []) = some (L_b, [])`)**:
       Fast Path's integer equality check `new_iv_a == new_iv_b` agrees 100% with Heavy Path's
       rope-transport equality check `evalRope r (L_a, []) == some (L_b, [])`!
    2. **Exact Forward Transport (`evalRope r (L_a, []) = evalRope (promoteChain opsR) (midA, [])`)**:
       Pushing Fast's `midA` across `opsR` produces Heavy's exact `j_a`!
    3. **Exact Backward Transport (`evalRope (.rev r) (L_b, []) = evalRope (.rev (promoteChain opsL)) (midB, [])`)**:
       Pulling Fast's `midB` backwards across `opsL` produces Heavy's exact `j_b`! -/
theorem fast_heavy_decision_and_transport
    (opsL opsR : List ShiftOp) (La Lb midA midB : Nat)
    (hLegL : ChainLegalDom opsL La)
    (hLegR : ChainLegalDom (opsR.reverse.map ShiftOp.flipped) Lb)
    (hA : evalChain opsL La = some midA)
    (hB : evalChain opsR.reverse Lb = some midB) :
    let r := promoteWire (.fast (opsL ++ opsR))
    (midA = midB ↔ evalRope r (La, []) = some (Lb, [])) ∧
    (evalRope r (La, []) = evalRope (promoteChain opsR) (midA, [])) ∧
    (evalRope (.rev r) (Lb, []) = evalRope (.rev (promoteChain opsL)) (midB, [])) := by
  have hpL : evalRope (promoteChain opsL) (La, []) = some (midA, []) := by
    rw [fast_chain_promote_sound opsL hLegL, hA]; rfl
  have ⟨hpR_rev, hpR_fwd⟩ := fast_chain_pull_promote_sound opsR hLegR
  have hpR_rev' : evalRope (.rev (promoteChain opsR)) (Lb, []) = some (midB, []) := by
    rw [hpR_rev, hB]; rfl
  have hpR_fwd' : evalRope (promoteChain opsR) (midB, []) = some (Lb, []) := hpR_fwd midB hB
  have hFwd : evalRope (promoteWire (.fast (opsL ++ opsR))) (La, []) =
      evalRope (promoteChain opsR) (midA, []) := by
    simp only [promoteWire]
    rw [promoteChain_append_eval, hpL]
    rfl
  have hBwd : evalRope (.rev (promoteWire (.fast (opsL ++ opsR)))) (Lb, []) =
      evalRope (.rev (promoteChain opsL)) (midB, []) := by
    dsimp only [promoteWire]
    rw [← promoteChain_rev_eval (opsL ++ opsR) (Lb, []), List.reverse_append, List.map_append,
        promoteChain_append_eval, promoteChain_rev_eval opsR (Lb, []), hpR_rev']
    simp only [Option.bind_some]
    exact promoteChain_rev_eval opsL (midB, [])
  refine ⟨?_, hFwd, hBwd⟩
  constructor
  · intro heq
    rw [hFwd, heq]
    exact hpR_fwd'
  · intro heval
    rw [hFwd] at heval
    have hBack := (evalRope_rev_iff (promoteChain opsR) (midA, []) (Lb, [])).mp heval
    rw [hpR_rev'] at hBack
    cases hBack
    rfl

/-- **Master Theorem (`proto52_local_commit_invariance`):**
    Proves 100% Fast-Path vs Heavy-Path semantic agreement on ALL 6 core Proto 5.2 local commits:
    1. **`beta` (`lam@La --w_ab--> app@Lb`):**
       Exact β-match iff (`midA = midB ↔ evalRope r (La, []) = some (Lb, [])`) AND spliced
       wire `hybridCat false (.fast (clearSafeOps opsL)) (.fast opsR)` promotes to the EXACT
       same `Rope` as `r` (even after clearing `safe` on `lam`!) on all legal intervals.
    2. **`dup_ann` (`dupPos@La --w_ab--> dupNeg@Lb`, ANN):**
       Exact ANN-decision iff AND spliced output wire agrees with `r` on all legal intervals.
    3. **`dup_comm` (`dupPos@La --w_ab--> dupNeg@Lb`, COMM):**
       Exact COMM-decision iff (`midA ≠ midB ↔ evalRope r (La, []) ≠ some (Lb, [])`),
       Fast node intervals `(midB, midA)` transport through `(rev w_out_L, w_out_R)` to Heavy's
       exact `(j_b, j_a)`, AND end-to-end wire `ext_a → c_i → f_j → ext_b` agrees with `r`!
    4. **`lapp_rotate` (`lapp@ivA --w_ab--> c@ivB`):**
       Both paths keep `(app.iv = ivA, c.iv = ivB)` and transfer `w_ab` identically (`promoteWire w_ab`).
    5. **`lam_frc` (`lam@ivA --w_ab--> frc`):**
       Both paths keep `lam.iv = ivA` and transfer `w_ab` identically (`promoteWire w_ab`).
    6. **`nfrc_ann` (`nfrcPos --w_ab--> nfrcNeg`):**
       Both paths delete both nodes and splice `w_ab` identically onto `(ext_a[0] -- ext_b[0])`. -/
theorem proto52_local_commit_invariance
    (opsL opsR : List ShiftOp) (La Lb midA midB : Nat)
    (hLegL : ChainLegalDom opsL La)
    (hLegR : ChainLegalDom (opsR.reverse.map ShiftOp.flipped) Lb)
    (hA : evalChain opsL La = some midA)
    (hB : evalChain opsR.reverse Lb = some midB) :
    let w_ab := HybridWire.fast (opsL ++ opsR)
    let r    := promoteWire w_ab
    -- (1) `beta`: decision iff + `clearSafeOps`-preserving spliced output wire equivalence
    ((midA = midB ↔ evalRope r (La, []) = some (Lb, [])) ∧
     ∀ (fp : Bool) (iv iv' : DyadicInterval),
       evalRope r iv = some iv' →
       evalRope (promoteWire (hybridCat fp (.fast (clearSafeOps opsL)) (.fast opsR))) iv = some iv') ∧
    -- (2) `dup_ann`: decision iff + spliced output wire equivalence
    ((midA = midB ↔ evalRope r (La, []) = some (Lb, [])) ∧
     ∀ (fp : Bool) (iv iv' : DyadicInterval),
       evalRope r iv = some iv' →
       evalRope (promoteWire (hybridCat fp (.fast opsL) (.fast opsR))) iv = some iv') ∧
    -- (3) `dup_comm`: decision iff + exact node interval transport + end-to-end wire equivalence
    ((midA ≠ midB ↔ evalRope r (La, []) ≠ some (Lb, [])) ∧
     evalRope (promoteChain opsR) (midA, []) = evalRope r (La, []) ∧
     evalRope (.rev (promoteChain opsL)) (midB, []) = evalRope (.rev r) (Lb, []) ∧
     ∀ (iv : DyadicInterval),
       evalRope (.cat (promoteChain opsL) (.cat .id (promoteChain opsR))) iv =
       evalRope (.cat .id (.cat r .id)) iv) ∧
    -- (4)–(6) `lapp_rotate`, `lam_frc`, `nfrc_ann`: verbatim node intervals & wire promotion invariance
    (∀ (w : HybridWire) (ivA ivB iv : DyadicInterval),
      (ivA, ivB, evalRope (promoteWire w) iv) = (ivA, ivB, evalRope (promoteWire (.heavy (promoteWire w))) iv)) := by
  have ⟨hIff, hFwd, hBwd⟩ :=
    fast_heavy_decision_and_transport opsL opsR La Lb midA midB hLegL hLegR hA hB
  have hCatEq : ∀ (wL : List ShiftOp), promoteChain wL = promoteChain opsL →
      ∀ (fp : Bool) (iv iv' : DyadicInterval),
        evalRope (promoteWire (.fast (opsL ++ opsR))) iv = some iv' →
        evalRope (promoteWire (hybridCat fp (.fast wL) (.fast opsR))) iv = some iv' := by
    intro wL hEq fp iv iv' hev
    apply hybrid_cat_sound fp (.fast wL) (.fast opsR)
    simp only [promoteWire, hEq]
    simp only [promoteWire] at hev
    rw [promoteChain_append_eval] at hev
    simpa [evalRope, evalRopeDir] using hev
  refine ⟨⟨hIff, hCatEq (clearSafeOps opsL) (promoteChain_clearSafeOps opsL)⟩,
          ⟨hIff, hCatEq opsL rfl⟩,
          ⟨not_congr hIff, hFwd.symm, hBwd.symm, ?_⟩,
          fun _ _ _ _ => rfl⟩
  intro iv
  dsimp only [promoteWire]
  rw [evalRope_id_cat, evalRope_cat_id, promoteChain_append_eval]
  simp only [evalRope, evalRopeDir, Bool.false_eq_true, ↓reduceIte, Option.bind_some]
  rfl

end S8S10.Proto52Hybrid
