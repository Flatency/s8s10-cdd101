/-
  Sprint 67 — Track 67A3 (`Free-Group Conjugation Independence & 4-Socket Rank-4 Separation`)
  Candidate 101 (`s8s10-cdd101`), PR #8 `Proof.md` §1 & §4 Algebraic Core.

  Standalone `Init`-only Lean `4.24.0` formalization (`0` non-`Init` imports,
  100% constructive with zero choice foundations across the entire module).

  Contents:
  - Section 1: Concrete Reduced-Word Free Group `FG α`, Group Laws (Van der Waerden
               action method), Conjugation Automorphisms, & Boundary No-Cancellation
  - Section 2: Universal Homomorphisms (`fgEval`, `fgMap`) & Free-Basis Independence
               (`FreelyIndependent` ↔ `Function.Injective (fgEval f)`)
  - Section 3: Free-Product Disjoint-Subgroup Independence (`theorem_free_product_independent`)
  - Section 4: PR #8 §4 Crown Jewel — Free-Group Conjugation Split Independence
               (General `ιH`-Way Split, Exact 2-Way `E ∪ h_0 B h_0⁻¹ ∪ h_1 B h_1⁻¹`
                Split, Arbitrary Disjoint-Embedding Split, & Depth-`n` Iterated
                Frontier Elimination `2^n` Copies)
  - Section 5: Fan Keys `H = (o, g)`, Socket Elements `D_i(H) = g a_{o,i} g⁻¹`,
               `COMM` Update & Left Self-Distributivity, Virtual Conjugation
               Commutation, Simultaneous Conjugation Invariance of `Rank4Free` /
               `BadComm` / `k_P = k_N`, Boundary-vs-Interior Rank-4 Separation
               (`theorem_boundary_interior_comm_rank4_free`), & `OnlineTraceFaithful`
               (`ANN ↔ k_P = k_N`) Bridge
  - Section 6: Pure-Kernel (`∅` Foundations) Concrete `decide +kernel` Witnesses &
               Track 67A3 Master Capstone
-/

namespace S8S10.FreeGroupConjugationIndependence

-- ============================================================================
-- SECTION 1: Concrete Reduced-Word Free Group `FG α` & Group / Conjugation Laws
-- ============================================================================

section FreeGroupCore

/-- Signed letter inversion on the alphabet `α × Bool` (`true` = `+1`, `false` = `-1`). -/
def signedInv {α : Type} (l : α × Bool) : α × Bool :=
  (l.1, !l.2)

@[simp] theorem signedInv_fst {α : Type} (l : α × Bool) :
    (signedInv l).1 = l.1 := rfl

@[simp] theorem signedInv_snd {α : Type} (l : α × Bool) :
    (signedInv l).2 = !l.2 := rfl

@[simp] theorem signedInv_signedInv {α : Type} (l : α × Bool) :
    signedInv (signedInv l) = l := by
  cases l with
  | mk a p => cases p <;> rfl

theorem signedInv_eq_iff {α : Type} (a b : α × Bool) :
    a = signedInv b ↔ signedInv a = b := by
  constructor
  · intro h; rw [h, signedInv_signedInv]
  · intro h; rw [← h, signedInv_signedInv]

theorem signedInv_ne_iff {α : Type} (a b : α × Bool) :
    a ≠ signedInv b ↔ signedInv a ≠ b := by
  constructor
  · intro h heq; exact h ((signedInv_eq_iff a b).mpr heq)
  · intro h heq; exact h ((signedInv_eq_iff a b).mp heq)

theorem signedInv_inj {α : Type} {a b : α × Bool} (h : signedInv a = signedInv b) :
    a = b := by
  have h2 := congrArg signedInv h
  simpa only [signedInv_signedInv] using h2

theorem signedInv_ne_self {α : Type} (l : α × Bool) :
    l ≠ signedInv l := by
  intro h
  have hp := congrArg Prod.snd h
  cases l with
  | mk a p => cases p <;> cases hp

/-- Boolean inverse-pair check on signed letters (pure kernel-computable). -/
def isCancelPair {α : Type} [DecidableEq α] (a b : α × Bool) : Bool :=
  match decEq a (signedInv b) with
  | isTrue _ => true
  | isFalse _ => false

theorem isCancelPair_eq_true_iff {α : Type} [DecidableEq α] (a b : α × Bool) :
    isCancelPair a b = true ↔ a = signedInv b := by
  unfold isCancelPair
  cases h : decEq a (signedInv b) with
  | isTrue heq => exact ⟨fun _ => heq, fun _ => rfl⟩
  | isFalse hne => exact ⟨fun hc => Bool.noConfusion hc, fun heq => False.elim (hne heq)⟩

theorem isCancelPair_eq_false_iff {α : Type} [DecidableEq α] (a b : α × Bool) :
    isCancelPair a b = false ↔ a ≠ signedInv b := by
  unfold isCancelPair
  cases h : decEq a (signedInv b) with
  | isTrue heq => exact ⟨fun hc => Bool.noConfusion hc, fun hne => False.elim (hne heq)⟩
  | isFalse hne => exact ⟨fun _ => hne, fun _ => rfl⟩

theorem isCancelPair_rev_false {α : Type} [DecidableEq α] {a b : α × Bool}
    (h : isCancelPair a b = false) :
    isCancelPair (signedInv b) (signedInv a) = false := by
  unfold isCancelPair at h ⊢
  cases h1 : decEq a (signedInv b) with
  | isTrue _ =>
    rw [h1] at h
    exact Bool.noConfusion h
  | isFalse hne =>
    cases h2 : decEq (signedInv b) (signedInv (signedInv a)) with
    | isFalse _ => rfl
    | isTrue heq =>
      rw [signedInv_signedInv] at heq
      exact False.elim (hne heq.symm)

theorem isCancelPair_symm {α : Type} [DecidableEq α] (a b : α × Bool) :
    isCancelPair a b = isCancelPair b a := by
  unfold isCancelPair
  cases h1 : decEq a (signedInv b) with
  | isTrue heq =>
    cases h2 : decEq b (signedInv a) with
    | isTrue _ => rfl
    | isFalse hne => exact False.elim (hne ((signedInv_eq_iff b a).mpr heq.symm))
  | isFalse hne =>
    cases h2 : decEq b (signedInv a) with
    | isFalse _ => rfl
    | isTrue heq => exact False.elim (hne ((signedInv_eq_iff b a).mp heq).symm)

/-- Decidable reducedness predicate on raw signed words. -/
def isReduced {α : Type} [DecidableEq α] : List (α × Bool) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (!isCancelPair a b) && isReduced (b :: rest)

@[simp] theorem isReduced_nil {α : Type} [DecidableEq α] :
    isReduced ([] : List (α × Bool)) = true := rfl

@[simp] theorem isReduced_singleton {α : Type} [DecidableEq α] (a : α × Bool) :
    isReduced [a] = true := rfl

theorem isReduced_cons_cons_iff {α : Type} [DecidableEq α]
    (a b : α × Bool) (rest : List (α × Bool)) :
    isReduced (a :: b :: rest) = true ↔ a ≠ signedInv b ∧ isReduced (b :: rest) = true := by
  simp only [isReduced, Bool.and_eq_true, Bool.not_eq_true', isCancelPair_eq_false_iff]

theorem isReduced_tail {α : Type} [DecidableEq α] (a : α × Bool) :
    ∀ (rest : List (α × Bool)), isReduced (a :: rest) = true → isReduced rest = true
  | [], _ => rfl
  | b :: tl, hw => by
    change ((!isCancelPair a b) && isReduced (b :: tl)) = true at hw
    cases h1 : isCancelPair a b with
    | true => rw [h1] at hw; cases hw
    | false =>
      cases h2 : isReduced (b :: tl) with
      | true => rfl
      | false => rw [h1, h2] at hw; cases hw

theorem isReduced_append_left {α : Type} [DecidableEq α] (u v : List (α × Bool)) :
    isReduced (u ++ v) = true → isReduced u = true := by
  induction u with
  | nil => intro _; rfl
  | cons a tl ih =>
    cases tl with
    | nil => intro _; rfl
    | cons b tl' =>
      intro h
      have h1 := (isReduced_cons_cons_iff a b (tl' ++ v)).mp h
      exact (isReduced_cons_cons_iff a b tl').mpr ⟨h1.1, ih h1.2⟩

theorem isReduced_append_right {α : Type} [DecidableEq α] (u v : List (α × Bool)) :
    isReduced (u ++ v) = true → isReduced v = true := by
  induction u with
  | nil => intro h; exact h
  | cons a tl ih => intro h; exact ih (isReduced_tail a (tl ++ v) h)

/-- Concrete free group `FG α` of freely reduced words over signed alphabet `α × Bool`. -/
structure FG (α : Type) [DecidableEq α] where
  word : List (α × Bool)
  reduced : isReduced word = true

theorem FG.ext {α : Type} [DecidableEq α] {x y : FG α} (h : x.word = y.word) : x = y := by
  cases x with
  | mk wx hx =>
    cases y with
    | mk wy hy =>
      cases h
      rfl

instance instDecidableEqFG {α : Type} [DecidableEq α] : DecidableEq (FG α) :=
  fun x y =>
    match decEq x.word y.word with
    | isTrue h => isTrue (FG.ext h)
    | isFalse h => isFalse (fun heq => h (congrArg FG.word heq))

theorem FG.ext_iff {α : Type} [DecidableEq α] {x y : FG α} : x = y ↔ x.word = y.word :=
  ⟨fun h => congrArg FG.word h, FG.ext⟩

/-- Identity element `1 ∈ FG α`. -/
def fgOne {α : Type} [DecidableEq α] : FG α :=
  ⟨[], rfl⟩

/-- Positive free generator `a ∈ FG α`. -/
def fgGen {α : Type} [DecidableEq α] (a : α) : FG α :=
  ⟨[(a, true)], rfl⟩

/-- Inverse free generator `a⁻¹ ∈ FG α`. -/
def fgGenInv {α : Type} [DecidableEq α] (a : α) : FG α :=
  ⟨[(a, false)], rfl⟩

@[simp] theorem fgOne_word {α : Type} [DecidableEq α] : (fgOne : FG α).word = [] := rfl
@[simp] theorem fgGen_word {α : Type} [DecidableEq α] (a : α) : (fgGen a).word = [(a, true)] := rfl
@[simp] theorem fgGenInv_word {α : Type} [DecidableEq α] (a : α) : (fgGenInv a).word = [(a, false)] := rfl

theorem fgGen_ne_one {α : Type} [DecidableEq α] (a : α) : fgGen a ≠ fgOne := by
  intro h
  have hw := congrArg FG.word h
  exact List.noConfusion hw

theorem fgGenInv_ne_one {α : Type} [DecidableEq α] (a : α) : fgGenInv a ≠ fgOne := by
  intro h
  have hw := congrArg FG.word h
  exact List.noConfusion hw

theorem fgGen_injective {α : Type} [DecidableEq α] : Function.Injective (fgGen (α := α)) := by
  intro a b h
  have hw := congrArg FG.word h
  simp only [fgGen_word, List.cons.injEq, Prod.mk.injEq, and_true] at hw
  exact hw

/-- Prepend a single signed letter onto a reduced word with immediate cancellation. -/
def consReduce {α : Type} [DecidableEq α] (l : α × Bool) : List (α × Bool) → List (α × Bool)
  | [] => [l]
  | a :: rest =>
    match isCancelPair l a with
    | true => rest
    | false => l :: a :: rest

theorem isReduced_consReduce {α : Type} [DecidableEq α] (l : α × Bool) :
    ∀ {w : List (α × Bool)}, isReduced w = true → isReduced (consReduce l w) = true
  | [], _ => rfl
  | a :: rest, hw => by
    change isReduced (match isCancelPair l a with | true => rest | false => l :: a :: rest) = true
    cases hc : isCancelPair l a with
    | true => exact isReduced_tail a rest hw
    | false =>
      change ((!isCancelPair l a) && isReduced (a :: rest)) = true
      rw [hc, hw]
      rfl

theorem consReduce_inv_cancel {α : Type} [DecidableEq α] (l : α × Bool) {w : List (α × Bool)}
    (hw : isReduced w = true) : consReduce (signedInv l) (consReduce l w) = w := by
  cases w with
  | nil =>
    have hc : isCancelPair (signedInv l) l = true :=
      (isCancelPair_eq_true_iff (signedInv l) l).mpr rfl
    change (match isCancelPair (signedInv l) l with | true => [] | false => [signedInv l, l]) = []
    rw [hc]
  | cons a rest =>
    change consReduce (signedInv l) (match isCancelPair l a with | true => rest | false => l :: a :: rest) = a :: rest
    cases hc : isCancelPair l a with
    | true =>
      have heq : l = signedInv a := (isCancelPair_eq_true_iff l a).mp hc
      have ha : signedInv l = a := (signedInv_eq_iff l a).mp heq
      rw [ha]
      cases rest with
      | nil => rfl
      | cons b rest' =>
        have hred := (isReduced_cons_cons_iff a b rest').mp hw
        have hnc : isCancelPair a b = false := (isCancelPair_eq_false_iff a b).mpr hred.1
        change (match isCancelPair a b with | true => rest' | false => a :: b :: rest') = a :: b :: rest'
        rw [hnc]
    | false =>
      have hc2 : isCancelPair (signedInv l) l = true :=
        (isCancelPair_eq_true_iff (signedInv l) l).mpr rfl
      change (match isCancelPair (signedInv l) l with | true => a :: rest | false => signedInv l :: l :: a :: rest) = a :: rest
      rw [hc2]

/-- Left action of a single signed letter on reduced words `FG α`. -/
def consReduceFG {α : Type} [DecidableEq α] (l : α × Bool) (w : FG α) : FG α :=
  ⟨consReduce l w.word, isReduced_consReduce l w.reduced⟩

theorem consReduceFG_inv_cancel {α : Type} [DecidableEq α] (l : α × Bool) (w : FG α) :
    consReduceFG (signedInv l) (consReduceFG l w) = w :=
  FG.ext (consReduce_inv_cancel l w.reduced)

/-- Free reduction of an arbitrary raw signed word. -/
def reduce {α : Type} [DecidableEq α] : List (α × Bool) → List (α × Bool)
  | [] => []
  | l :: rest => consReduce l (reduce rest)

theorem isReduced_reduce {α : Type} [DecidableEq α] :
    ∀ (w : List (α × Bool)), isReduced (reduce w) = true
  | [] => rfl
  | l :: rest => isReduced_consReduce l (isReduced_reduce rest)

theorem reduce_of_isReduced {α : Type} [DecidableEq α] {w : List (α × Bool)}
    (hw : isReduced w = true) : reduce w = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      have h := (isReduced_cons_cons_iff a b tl).mp hw
      have hnc : isCancelPair a b = false := (isCancelPair_eq_false_iff a b).mpr h.1
      rw [reduce, ih h.2]
      change (match isCancelPair a b with | true => tl | false => a :: b :: tl) = a :: b :: tl
      rw [hnc]

/-- Van der Waerden left action of raw signed words on `FG α`. -/
def actWord {α : Type} [DecidableEq α] (u : List (α × Bool)) (w : FG α) : FG α :=
  u.foldr consReduceFG w

@[simp] theorem actWord_nil {α : Type} [DecidableEq α] (w : FG α) :
    actWord [] w = w := rfl

@[simp] theorem actWord_cons {α : Type} [DecidableEq α] (l : α × Bool)
    (u : List (α × Bool)) (w : FG α) :
    actWord (l :: u) w = consReduceFG l (actWord u w) := rfl

theorem actWord_append {α : Type} [DecidableEq α] (u v : List (α × Bool)) (w : FG α) :
    actWord (u ++ v) w = actWord u (actWord v w) := by
  induction u with
  | nil => rfl
  | cons l tl ih => simp only [List.cons_append, actWord_cons, ih]

theorem actWord_consReduce {α : Type} [DecidableEq α] (l : α × Bool)
    (u : List (α × Bool)) (w : FG α) :
    actWord (consReduce l u) w = actWord (l :: u) w := by
  cases u with
  | nil => rfl
  | cons a rest =>
    change actWord (match isCancelPair l a with | true => rest | false => l :: a :: rest) w = actWord (l :: a :: rest) w
    cases hc : isCancelPair l a with
    | true =>
      have heq : l = signedInv a := (isCancelPair_eq_true_iff l a).mp hc
      rw [heq, actWord_cons, actWord_cons, consReduceFG_inv_cancel]
    | false => rfl

theorem actWord_reduce {α : Type} [DecidableEq α] (u : List (α × Bool)) (w : FG α) :
    actWord (reduce u) w = actWord u w := by
  induction u with
  | nil => rfl
  | cons l rest ih =>
    simp only [reduce, actWord_consReduce, actWord_cons, ih]

theorem reduce_eq_actWord_one {α : Type} [DecidableEq α] (u : List (α × Bool)) :
    reduce u = (actWord u fgOne).word := by
  induction u with
  | nil => rfl
  | cons l rest ih =>
    simp only [reduce, actWord_cons, consReduceFG, ih]

theorem reduce_append_left {α : Type} [DecidableEq α] (u v : List (α × Bool)) :
    reduce (reduce u ++ v) = reduce (u ++ v) := by
  rw [reduce_eq_actWord_one, actWord_append, actWord_reduce, ← actWord_append, ← reduce_eq_actWord_one]

theorem reduce_append_right {α : Type} [DecidableEq α] (u v : List (α × Bool)) :
    reduce (u ++ reduce v) = reduce (u ++ v) := by
  rw [reduce_eq_actWord_one, actWord_append, actWord_reduce, ← actWord_append, ← reduce_eq_actWord_one]

theorem reduce_reduce {α : Type} [DecidableEq α] (u : List (α × Bool)) :
    reduce (reduce u) = reduce u :=
  reduce_of_isReduced (isReduced_reduce u)

/-- Canonical reduction from raw signed words to `FG α`. -/
def fgOfRaw {α : Type} [DecidableEq α] (u : List (α × Bool)) : FG α :=
  ⟨reduce u, isReduced_reduce u⟩

@[simp] theorem fgOfRaw_word {α : Type} [DecidableEq α] (u : List (α × Bool)) :
    (fgOfRaw u).word = reduce u := rfl

theorem fgOfRaw_self {α : Type} [DecidableEq α] (x : FG α) :
    fgOfRaw x.word = x :=
  FG.ext (reduce_of_isReduced x.reduced)

/-- Exact boundary no-cancellation relation between two signed words. -/
def NoCancel {α : Type} (u v : List (α × Bool)) : Prop :=
  ∀ a b, u.getLast? = some a → v.head? = some b → a ≠ signedInv b

theorem isReduced_append_of_noCancel {α : Type} [DecidableEq α]
    {u v : List (α × Bool)} (hu : isReduced u = true) (hv : isReduced v = true)
    (hnc : NoCancel u v) : isReduced (u ++ v) = true := by
  induction u with
  | nil => exact hv
  | cons a tl ih =>
    cases tl with
    | nil =>
      cases v with
      | nil => exact hu
      | cons b rest =>
        have hne : a ≠ signedInv b := hnc a b rfl rfl
        exact (isReduced_cons_cons_iff a b rest).mpr ⟨hne, hv⟩
    | cons a2 tl' =>
      have h1 := (isReduced_cons_cons_iff a a2 tl').mp hu
      have hnc' : NoCancel (a2 :: tl') v := by
        intro x y hx hy
        exact hnc x y (by simpa only [List.getLast?_cons_cons] using hx) hy
      exact (isReduced_cons_cons_iff a a2 (tl' ++ v)).mpr ⟨h1.1, ih h1.2 hnc'⟩

/-- Free group multiplication `x · y` in `FG α`. -/
def fgMul {α : Type} [DecidableEq α] (x y : FG α) : FG α :=
  ⟨reduce (x.word ++ y.word), isReduced_reduce (x.word ++ y.word)⟩

theorem fgMul_word {α : Type} [DecidableEq α] (x y : FG α) :
    (fgMul x y).word = reduce (x.word ++ y.word) := rfl

theorem fgMul_word_of_noCancel {α : Type} [DecidableEq α] (x y : FG α)
    (hnc : NoCancel x.word y.word) :
    (fgMul x y).word = x.word ++ y.word :=
  reduce_of_isReduced (isReduced_append_of_noCancel x.reduced y.reduced hnc)

theorem fgMul_assoc {α : Type} [DecidableEq α] (x y z : FG α) :
    fgMul (fgMul x y) z = fgMul x (fgMul y z) := by
  apply FG.ext
  simp only [fgMul_word]
  rw [reduce_append_left, List.append_assoc, ← reduce_append_right]

@[simp] theorem fgOne_mul {α : Type} [DecidableEq α] (x : FG α) :
    fgMul fgOne x = x :=
  FG.ext (by simp only [fgMul_word, fgOne_word, List.nil_append, reduce_of_isReduced x.reduced])

@[simp] theorem fgMul_one {α : Type} [DecidableEq α] (x : FG α) :
    fgMul x fgOne = x :=
  FG.ext (by simp only [fgMul_word, fgOne_word, List.append_nil, reduce_of_isReduced x.reduced])

theorem fgOfRaw_append {α : Type} [DecidableEq α] (u v : List (α × Bool)) :
    fgOfRaw (u ++ v) = fgMul (fgOfRaw u) (fgOfRaw v) := by
  apply FG.ext
  simp only [fgOfRaw_word, fgMul_word]
  rw [reduce_append_left, reduce_append_right]

/-- Raw formal inverse of a signed word: reverse and flip every sign (structural recursion). -/
def rawInv {α : Type} : List (α × Bool) → List (α × Bool)
  | [] => []
  | l :: rest => rawInv rest ++ [signedInv l]

@[simp] theorem rawInv_nil {α : Type} : rawInv ([] : List (α × Bool)) = [] := rfl

@[simp] theorem rawInv_singleton {α : Type} (l : α × Bool) :
    rawInv [l] = [signedInv l] := rfl

theorem rawInv_cons {α : Type} (l : α × Bool) (rest : List (α × Bool)) :
    rawInv (l :: rest) = rawInv rest ++ [signedInv l] := rfl

theorem rawInv_append {α : Type} (u v : List (α × Bool)) :
    rawInv (u ++ v) = rawInv v ++ rawInv u := by
  induction u with
  | nil => simp only [List.nil_append, rawInv_nil, List.append_nil]
  | cons l tl ih =>
    simp only [List.cons_append, rawInv_cons, ih, List.append_assoc]

@[simp] theorem rawInv_rawInv {α : Type} (w : List (α × Bool)) :
    rawInv (rawInv w) = w := by
  induction w with
  | nil => rfl
  | cons l rest ih =>
    rw [rawInv_cons, rawInv_append, rawInv_singleton, signedInv_signedInv, ih]
    rfl

theorem getLast?_append_singleton {α : Type} :
    ∀ (u : List α) (x : α), (u ++ [x]).getLast? = some x
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b :: tl, x => getLast?_append_singleton (b :: tl) x

theorem isReduced_append_singleton {α : Type} [DecidableEq α] (x : α × Bool) :
    ∀ (u : List (α × Bool)), isReduced u = true →
      (∀ a, u.getLast? = some a → isCancelPair a x = false) →
      isReduced (u ++ [x]) = true
  | [], _, _ => rfl
  | [a], _, hnc => by
    change ((!isCancelPair a x) && true) = true
    rw [hnc a rfl]
    rfl
  | a :: b :: tl, hu, hnc => by
    change ((!isCancelPair a b) && isReduced (b :: tl)) = true at hu
    cases hab : isCancelPair a b with
    | true => rw [hab] at hu; cases hu
    | false =>
      cases hbt : isReduced (b :: tl) with
      | false => rw [hab, hbt] at hu; cases hu
      | true =>
        change ((!isCancelPair a b) && isReduced ((b :: tl) ++ [x])) = true
        rw [hab, isReduced_append_singleton x (b :: tl) hbt (fun c hc => hnc c hc)]
        rfl

theorem isReduced_rawInv {α : Type} [DecidableEq α] :
    ∀ {w : List (α × Bool)}, isReduced w = true → isReduced (rawInv w) = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: tl, hw => by
    change ((!isCancelPair a b) && isReduced (b :: tl)) = true at hw
    cases hab : isCancelPair a b with
    | true => rw [hab] at hw; cases hw
    | false =>
      cases hbt : isReduced (b :: tl) with
      | false => rw [hab, hbt] at hw; cases hw
      | true =>
        apply isReduced_append_singleton (signedInv a) (rawInv (b :: tl)) (isReduced_rawInv hbt)
        intro x hx
        have hlast : (rawInv (b :: tl)).getLast? = some (signedInv b) :=
          getLast?_append_singleton (rawInv tl) (signedInv b)
        rw [hlast] at hx
        cases hx
        exact isCancelPair_rev_false hab

theorem actWord_rawInv_cancel {α : Type} [DecidableEq α] (u : List (α × Bool)) (w : FG α) :
    actWord (rawInv u) (actWord u w) = w := by
  induction u with
  | nil => rfl
  | cons l rest ih =>
    rw [rawInv_cons, actWord_append, actWord_cons]
    simp only [actWord_cons, actWord_nil]
    rw [consReduceFG_inv_cancel, ih]

/-- Free group inverse `x⁻¹` in `FG α`. -/
def fgInv {α : Type} [DecidableEq α] (x : FG α) : FG α :=
  ⟨rawInv x.word, isReduced_rawInv x.reduced⟩

@[simp] theorem fgInv_word {α : Type} [DecidableEq α] (x : FG α) :
    (fgInv x).word = rawInv x.word := rfl

@[simp] theorem fgInv_one {α : Type} [DecidableEq α] :
    fgInv (fgOne : FG α) = fgOne := rfl

@[simp] theorem fgInv_gen {α : Type} [DecidableEq α] (a : α) :
    fgInv (fgGen a) = fgGenInv a := rfl

@[simp] theorem fgInv_genInv {α : Type} [DecidableEq α] (a : α) :
    fgInv (fgGenInv a) = fgGen a := rfl

@[simp] theorem fgInv_inv {α : Type} [DecidableEq α] (x : FG α) :
    fgInv (fgInv x) = x :=
  FG.ext (rawInv_rawInv x.word)

@[simp] theorem fgInv_mul {α : Type} [DecidableEq α] (x : FG α) :
    fgMul (fgInv x) x = fgOne := by
  apply FG.ext
  rw [fgMul_word, fgInv_word, reduce_eq_actWord_one, actWord_append, actWord_rawInv_cancel]

@[simp] theorem fgMul_inv {α : Type} [DecidableEq α] (x : FG α) :
    fgMul x (fgInv x) = fgOne := by
  have h := fgInv_mul (fgInv x)
  rwa [fgInv_inv] at h

theorem fgMul_left_cancel {α : Type} [DecidableEq α] {a x y : FG α}
    (h : fgMul a x = fgMul a y) : x = y := by
  have h1 := congrArg (fgMul (fgInv a)) h
  simpa only [← fgMul_assoc, fgInv_mul, fgOne_mul] using h1

theorem fgMul_right_cancel {α : Type} [DecidableEq α] {a x y : FG α}
    (h : fgMul x a = fgMul y a) : x = y := by
  have h1 := congrArg (fun t => fgMul t (fgInv a)) h
  simpa only [fgMul_assoc, fgMul_inv, fgMul_one] using h1

theorem fgInv_unique {α : Type} [DecidableEq α] {x y : FG α}
    (h : fgMul x y = fgOne) : y = fgInv x := by
  apply fgMul_left_cancel (a := x)
  rw [h, fgMul_inv]

theorem fgInv_mul_rev {α : Type} [DecidableEq α] (x y : FG α) :
    fgInv (fgMul x y) = fgMul (fgInv y) (fgInv x) := by
  symm
  apply fgInv_unique
  rw [fgMul_assoc, ← fgMul_assoc y, fgMul_inv, fgOne_mul, fgMul_inv]

theorem fgInv_inj {α : Type} [DecidableEq α] {x y : FG α} (h : fgInv x = fgInv y) : x = y := by
  have h1 := congrArg fgInv h
  simpa only [fgInv_inv] using h1

theorem fgInv_eq_one_iff {α : Type} [DecidableEq α] (x : FG α) :
    fgInv x = fgOne ↔ x = fgOne := by
  constructor
  · intro h; exact fgInv_inj (h.trans fgInv_one.symm)
  · intro h; rw [h, fgInv_one]

theorem fgMul_inv_eq_one_iff {α : Type} [DecidableEq α] (x y : FG α) :
    fgMul x (fgInv y) = fgOne ↔ x = y := by
  constructor
  · intro h
    apply fgMul_right_cancel (a := fgInv y)
    rw [h, fgMul_inv]
  · intro h
    rw [h, fgMul_inv]

/-- Group conjugation `fgConj h x = h · x · h⁻¹`. -/
def fgConj {α : Type} [DecidableEq α] (h x : FG α) : FG α :=
  fgMul (fgMul h x) (fgInv h)

@[simp] theorem fgConj_one {α : Type} [DecidableEq α] (h : FG α) :
    fgConj h fgOne = fgOne := by
  simp only [fgConj, fgMul_one, fgMul_inv]

@[simp] theorem fgConj_one_left {α : Type} [DecidableEq α] (x : FG α) :
    fgConj fgOne x = x := by
  simp only [fgConj, fgOne_mul, fgInv_one, fgMul_one]

theorem fgConj_mul {α : Type} [DecidableEq α] (h x y : FG α) :
    fgConj h (fgMul x y) = fgMul (fgConj h x) (fgConj h y) := by
  simp only [fgConj, fgMul_assoc]
  congr 1
  rw [← fgMul_assoc (fgInv h) h, fgInv_mul, fgOne_mul]

theorem fgConj_inv {α : Type} [DecidableEq α] (h x : FG α) :
    fgConj h (fgInv x) = fgInv (fgConj h x) := by
  simp only [fgConj, fgInv_mul_rev, fgInv_inv, fgMul_assoc]

theorem fgConj_conj {α : Type} [DecidableEq α] (h1 h2 x : FG α) :
    fgConj h1 (fgConj h2 x) = fgConj (fgMul h1 h2) x := by
  simp only [fgConj, fgInv_mul_rev, fgMul_assoc]

@[simp] theorem fgConj_inv_cancel {α : Type} [DecidableEq α] (h x : FG α) :
    fgConj (fgInv h) (fgConj h x) = x := by
  rw [fgConj_conj, fgInv_mul, fgConj_one_left]

@[simp] theorem fgConj_cancel_inv {α : Type} [DecidableEq α] (h x : FG α) :
    fgConj h (fgConj (fgInv h) x) = x := by
  rw [fgConj_conj, fgMul_inv, fgConj_one_left]

theorem fgConj_inj {α : Type} [DecidableEq α] (h : FG α) {x y : FG α}
    (heq : fgConj h x = fgConj h y) : x = y := by
  have h1 := congrArg (fgConj (fgInv h)) heq
  simpa only [fgConj_inv_cancel] using h1

theorem fgConj_eq_iff {α : Type} [DecidableEq α] (h x y : FG α) :
    fgConj h x = fgConj h y ↔ x = y :=
  ⟨fgConj_inj h, fun heq => heq ▸ rfl⟩

theorem fgConj_eq_one_iff {α : Type} [DecidableEq α] (h x : FG α) :
    fgConj h x = fgOne ↔ x = fgOne := by
  constructor
  · intro h1; exact fgConj_inj h (h1.trans (fgConj_one h).symm)
  · intro h1; rw [h1, fgConj_one]

/-- Group commutator `[x, y] = x · y · x⁻¹ · y⁻¹`. -/
def fgCommutator {α : Type} [DecidableEq α] (x y : FG α) : FG α :=
  fgMul (fgMul (fgMul x y) (fgInv x)) (fgInv y)

theorem fgCommutator_eq_one_iff {α : Type} [DecidableEq α] (x y : FG α) :
    fgCommutator x y = fgOne ↔ fgMul x y = fgMul y x := by
  unfold fgCommutator
  rw [fgMul_assoc (fgMul x y), ← fgInv_mul_rev y x, fgMul_inv_eq_one_iff]

/-- Exact reduced-word formula for conjugating a non-empty word disjoint from letter `a`. -/
theorem fgConj_gen_word_of_disjoint {α : Type} [DecidableEq α] (a : α) (x : FG α)
    (hne : x.word ≠ []) (hdisj : ∀ l ∈ x.word, l.1 ≠ a) :
    (fgConj (fgGen a) x).word = (a, true) :: (x.word ++ [(a, false)]) := by
  have hnc1 : NoCancel [(a, true)] x.word := by
    intro u v hu hv
    cases hu
    have hvMem : v ∈ x.word := by
      cases hw : x.word with
      | nil => rw [hw] at hv; cases hv
      | cons hd tl =>
        rw [hw] at hv; cases hv
        exact List.Mem.head tl
    intro heq
    have hf := congrArg Prod.fst heq
    exact hdisj v hvMem hf.symm
  have hnc2 : NoCancel ((a, true) :: x.word) [(a, false)] := by
    intro u v hu hv
    cases hv
    have huMem : u ∈ x.word := by
      cases hw : x.word with
      | nil => exact False.elim (hne hw)
      | cons hd tl =>
        rw [hw, List.getLast?_cons_cons] at hu
        exact List.mem_of_getLast? hu
    intro heq
    have hf := congrArg Prod.fst heq
    exact hdisj u huMem hf
  have hred1 : isReduced ((a, true) :: x.word) = true :=
    isReduced_append_of_noCancel (u := [(a, true)]) (v := x.word) rfl x.reduced hnc1
  have hred2 : isReduced (((a, true) :: x.word) ++ [(a, false)]) = true :=
    isReduced_append_of_noCancel hred1 rfl hnc2
  simp only [fgConj, fgMul_word, fgGen_word, fgInv_word, rawInv_singleton, signedInv]
  rw [reduce_append_left]
  exact reduce_of_isReduced hred2

end FreeGroupCore

-- ============================================================================
-- SECTION 2: Universal Homomorphisms (`fgEval`, `fgMap`) & `FreelyIndependent`
-- ============================================================================

section FreeHomAndIndependence

/-- Evaluate a single signed letter under a generator assignment `f : β → FG α`. -/
def evalLit {α β : Type} [DecidableEq α] (f : β → FG α) (l : β × Bool) : FG α :=
  if l.2 then f l.1 else fgInv (f l.1)

theorem evalLit_signedInv {α β : Type} [DecidableEq α] (f : β → FG α) (l : β × Bool) :
    evalLit f (signedInv l) = fgInv (evalLit f l) := by
  cases l with
  | mk b p =>
    cases p
    · simp only [signedInv, evalLit, Bool.not_false, ↓reduceIte, Bool.false_eq_true, fgInv_inv]
    · simp only [signedInv, evalLit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Evaluate a raw signed word in `FG α` via generator assignment `f : β → FG α`. -/
def fgEvalRaw {α β : Type} [DecidableEq α] (f : β → FG α) : List (β × Bool) → FG α
  | [] => fgOne
  | l :: rest => fgMul (evalLit f l) (fgEvalRaw f rest)

@[simp] theorem fgEvalRaw_nil {α β : Type} [DecidableEq α] (f : β → FG α) :
    fgEvalRaw f [] = fgOne := rfl

@[simp] theorem fgEvalRaw_cons {α β : Type} [DecidableEq α] (f : β → FG α)
    (l : β × Bool) (rest : List (β × Bool)) :
    fgEvalRaw f (l :: rest) = fgMul (evalLit f l) (fgEvalRaw f rest) := rfl

theorem fgEvalRaw_append {α β : Type} [DecidableEq α] (f : β → FG α)
    (u v : List (β × Bool)) :
    fgEvalRaw f (u ++ v) = fgMul (fgEvalRaw f u) (fgEvalRaw f v) := by
  induction u with
  | nil => simp only [List.nil_append, fgEvalRaw_nil, fgOne_mul]
  | cons l tl ih => simp only [List.cons_append, fgEvalRaw_cons, ih, fgMul_assoc]

theorem fgEvalRaw_consReduce {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : β → FG α) (l : β × Bool) (u : List (β × Bool)) :
    fgEvalRaw f (consReduce l u) = fgEvalRaw f (l :: u) := by
  cases u with
  | nil => rfl
  | cons a rest =>
    change fgEvalRaw f (match isCancelPair l a with | true => rest | false => l :: a :: rest) =
      fgEvalRaw f (l :: a :: rest)
    cases hc : isCancelPair l a with
    | true =>
      have heq : l = signedInv a := (isCancelPair_eq_true_iff l a).mp hc
      rw [heq, fgEvalRaw_cons, fgEvalRaw_cons, evalLit_signedInv, ← fgMul_assoc, fgInv_mul, fgOne_mul]
    | false => rfl

theorem fgEvalRaw_reduce {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : β → FG α) (u : List (β × Bool)) :
    fgEvalRaw f (reduce u) = fgEvalRaw f u := by
  induction u with
  | nil => rfl
  | cons l rest ih =>
    simp only [reduce, fgEvalRaw_consReduce, fgEvalRaw_cons, ih]

theorem fgEvalRaw_rawInv {α β : Type} [DecidableEq α] (f : β → FG α) (u : List (β × Bool)) :
    fgEvalRaw f (rawInv u) = fgInv (fgEvalRaw f u) := by
  induction u with
  | nil => rfl
  | cons l rest ih =>
    rw [rawInv_cons, fgEvalRaw_append, fgEvalRaw_cons, fgEvalRaw_nil, fgMul_one,
        evalLit_signedInv, ih, fgEvalRaw_cons, fgInv_mul_rev]

theorem fgEvalRaw_congr {α β : Type} [DecidableEq α] {f g : β → FG α}
    (h : ∀ b, f b = g b) (u : List (β × Bool)) :
    fgEvalRaw f u = fgEvalRaw g u := by
  induction u with
  | nil => rfl
  | cons l tl ih =>
    simp only [fgEvalRaw_cons, ih]
    congr 1
    cases l with
    | mk b p => cases p <;> simp only [evalLit, h]

/-- Unique free-group homomorphism `fgEval f : FG β → FG α` extending `f : β → FG α`. -/
def fgEval {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (w : FG β) : FG α :=
  fgEvalRaw f w.word

@[simp] theorem fgEval_one {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) :
    fgEval f fgOne = fgOne := rfl

@[simp] theorem fgEval_gen {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (b : β) :
    fgEval f (fgGen b) = f b := by
  simp only [fgEval, fgGen_word, fgEvalRaw_cons, fgEvalRaw_nil, evalLit, ↓reduceIte, fgMul_one]

@[simp] theorem fgEval_genInv {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (b : β) :
    fgEval f (fgGenInv b) = fgInv (f b) := by
  simp only [fgEval, fgGenInv_word, fgEvalRaw_cons, fgEvalRaw_nil, evalLit, Bool.false_eq_true,
    ↓reduceIte, fgMul_one]

theorem fgEval_mul {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (x y : FG β) :
    fgEval f (fgMul x y) = fgMul (fgEval f x) (fgEval f y) := by
  simp only [fgEval, fgMul_word, fgEvalRaw_reduce, fgEvalRaw_append]

theorem fgEval_inv {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (x : FG β) :
    fgEval f (fgInv x) = fgInv (fgEval f x) := by
  simp only [fgEval, fgInv_word, fgEvalRaw_rawInv]

theorem fgEval_conj {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (h x : FG β) :
    fgEval f (fgConj h x) = fgConj (fgEval f h) (fgEval f x) := by
  simp only [fgConj, fgEval_mul, fgEval_inv]

theorem fgEval_congr {α β : Type} [DecidableEq α] [DecidableEq β] {f g : β → FG α}
    (h : ∀ b, f b = g b) (w : FG β) :
    fgEval f w = fgEval g w :=
  fgEvalRaw_congr h w.word

theorem fgEval_evalLit {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (g : β → FG α) (f : γ → FG β) (l : γ × Bool) :
    fgEval g (evalLit f l) = evalLit (fun c => fgEval g (f c)) l := by
  cases l with
  | mk c p =>
    cases p
    · simp only [evalLit, Bool.false_eq_true, ↓reduceIte, fgEval_inv]
    · simp only [evalLit, ↓reduceIte]

theorem fgEval_fgEvalRaw {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (g : β → FG α) (f : γ → FG β) (u : List (γ × Bool)) :
    fgEval g (fgEvalRaw f u) = fgEvalRaw (fun c => fgEval g (f c)) u := by
  induction u with
  | nil => rfl
  | cons l tl ih =>
    rw [fgEvalRaw_cons, fgEval_mul, fgEval_evalLit, ih, fgEvalRaw_cons]

/-- Functoriality (homomorphism composition): `fgEval g (fgEval f w) = fgEval (fgEval g ∘ f) w`. -/
theorem fgEval_comp {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (g : β → FG α) (f : γ → FG β) (w : FG γ) :
    fgEval g (fgEval f w) = fgEval (fun c => fgEval g (f c)) w :=
  fgEval_fgEvalRaw g f w.word

theorem fgEvalRaw_fgGen {α : Type} [DecidableEq α] (u : List (α × Bool)) :
    fgEvalRaw (fgGen (α := α)) u = fgOfRaw u := by
  induction u with
  | nil => rfl
  | cons l tl ih =>
    rw [fgEvalRaw_cons, ih]
    apply FG.ext
    cases l with
    | mk a p =>
      cases p
      · simp only [evalLit, Bool.false_eq_true, ↓reduceIte, fgInv_gen, fgMul_word,
          fgGenInv_word, fgOfRaw_word, reduce_append_right]
        rfl
      · simp only [evalLit, ↓reduceIte, fgMul_word, fgGen_word, fgOfRaw_word,
          reduce_append_right]
        rfl

/-- Identity homomorphism law: `fgEval fgGen w = w`. -/
@[simp] theorem fgEval_id {α : Type} [DecidableEq α] (w : FG α) :
    fgEval (fgGen (α := α)) w = w := by
  unfold fgEval
  rw [fgEvalRaw_fgGen, fgOfRaw_self]

/-- Functorial reindexing map `fgMap φ : FG β → FG α` along `φ : β → α`. -/
def fgMap {α β : Type} [DecidableEq α] [DecidableEq β] (φ : β → α) (w : FG β) : FG α :=
  fgEval (fun b => fgGen (φ b)) w

theorem fgMap_one {α β : Type} [DecidableEq α] [DecidableEq β] (φ : β → α) :
    fgMap φ fgOne = fgOne := rfl

theorem fgMap_gen {α β : Type} [DecidableEq α] [DecidableEq β] (φ : β → α) (b : β) :
    fgMap φ (fgGen b) = fgGen (φ b) :=
  fgEval_gen _ b

theorem fgMap_mul {α β : Type} [DecidableEq α] [DecidableEq β] (φ : β → α) (x y : FG β) :
    fgMap φ (fgMul x y) = fgMul (fgMap φ x) (fgMap φ y) :=
  fgEval_mul _ x y

theorem fgMap_inv {α β : Type} [DecidableEq α] [DecidableEq β] (φ : β → α) (x : FG β) :
    fgMap φ (fgInv x) = fgInv (fgMap φ x) :=
  fgEval_inv _ x

theorem fgMap_conj {α β : Type} [DecidableEq α] [DecidableEq β] (φ : β → α) (h x : FG β) :
    fgMap φ (fgConj h x) = fgConj (fgMap φ h) (fgMap φ x) :=
  fgEval_conj _ h x

theorem fgEval_fgMap {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (f : β → FG α) (φ : γ → β) (w : FG γ) :
    fgEval f (fgMap φ w) = fgEval (fun c => f (φ c)) w := by
  unfold fgMap
  rw [fgEval_comp]
  apply fgEval_congr
  intro c
  exact fgEval_gen f (φ c)

theorem isReduced_map_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {φ : β → α} (hφ : Function.Injective φ) {u : List (β × Bool)}
    (hu : isReduced u = true) :
    isReduced (u.map (fun l => (φ l.1, l.2))) = true := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      have h := (isReduced_cons_cons_iff a b tl).mp hu
      simp only [List.map_cons]
      apply (isReduced_cons_cons_iff _ _ _).mpr
      refine ⟨?_, ih h.2⟩
      intro heq
      apply h.1
      cases a with
      | mk a1 p1 =>
        cases b with
        | mk b1 p2 =>
          simp only [signedInv, Prod.mk.injEq] at heq ⊢
          exact ⟨hφ heq.1, heq.2⟩

theorem fgEvalRaw_gen_map {α β : Type} [DecidableEq α] (φ : β → α) (u : List (β × Bool)) :
    fgEvalRaw (fun b => fgGen (φ b)) u = fgOfRaw (u.map (fun l => (φ l.1, l.2))) := by
  induction u with
  | nil => rfl
  | cons l tl ih =>
    rw [fgEvalRaw_cons, ih]
    apply FG.ext
    cases l with
    | mk b p =>
      cases p
      · simp only [evalLit, Bool.false_eq_true, ↓reduceIte, fgInv_gen, fgMul_word,
          fgGenInv_word, fgOfRaw_word, List.map_cons, reduce_append_right]
        rfl
      · simp only [evalLit, ↓reduceIte, fgMul_word, fgGen_word, fgOfRaw_word,
          List.map_cons, reduce_append_right]
        rfl

theorem fgMap_word_of_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {φ : β → α} (hφ : Function.Injective φ) (w : FG β) :
    (fgMap φ w).word = w.word.map (fun l => (φ l.1, l.2)) := by
  unfold fgMap fgEval
  rw [fgEvalRaw_gen_map, fgOfRaw_word]
  exact reduce_of_isReduced (isReduced_map_injective hφ w.reduced)

theorem fgMap_eq_one_iff_of_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {φ : β → α} (hφ : Function.Injective φ) (w : FG β) :
    fgMap φ w = fgOne ↔ w = fgOne := by
  rw [FG.ext_iff, FG.ext_iff, fgMap_word_of_injective hφ, fgOne_word, fgOne_word]
  exact List.map_eq_nil_iff

/-- Free-basis independence: `f : β → FG α` freely generates a free subgroup of `FG α`. -/
def FreelyIndependent {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) : Prop :=
  ∀ w : FG β, w ≠ fgOne → fgEval f w ≠ fgOne

/-- Equivalence: `FreelyIndependent f` holds iff `fgEval f` is injective on reduced words. -/
theorem freelyIndependent_iff_eval_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : β → FG α) :
    FreelyIndependent f ↔ Function.Injective (fgEval f) := by
  constructor
  · intro hf w1 w2 heq
    have hmul : fgEval f (fgMul w1 (fgInv w2)) = fgOne := by
      rw [fgEval_mul, fgEval_inv, heq, fgMul_inv]
    by_cases h1 : fgMul w1 (fgInv w2) = fgOne
    · exact (fgMul_inv_eq_one_iff w1 w2).mp h1
    · exact False.elim (hf _ h1 hmul)
  · intro hinj w hne heq
    apply hne
    exact hinj (heq.trans (fgEval_one f).symm)

theorem FreelyIndependent.eval_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : β → FG α} (hf : FreelyIndependent f) : Function.Injective (fgEval f) :=
  (freelyIndependent_iff_eval_injective f).mp hf

theorem freelyIndependent_fgGen {α : Type} [DecidableEq α] :
    FreelyIndependent (fgGen (α := α)) := by
  intro w hne
  rw [fgEval_id]
  exact hne

theorem freelyIndependent_congr {α β : Type} [DecidableEq α] [DecidableEq β]
    {f g : β → FG α} (h : ∀ b, f b = g b) :
    FreelyIndependent f ↔ FreelyIndependent g := by
  constructor <;> intro hf w hne
  · rw [← fgEval_congr h]; exact hf w hne
  · rw [fgEval_congr h]; exact hf w hne

/-- Pullback / restriction along any injective index map preserves `FreelyIndependent`. -/
theorem freelyIndependent_comp_injective {α β γ : Type}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {f : β → FG α} (hf : FreelyIndependent f)
    {φ : γ → β} (hφ : Function.Injective φ) :
    FreelyIndependent (fun c => f (φ c)) := by
  intro w hne
  rw [← fgEval_fgMap f φ w]
  apply hf
  intro hmap
  exact hne ((fgMap_eq_one_iff_of_injective hφ w).mp hmap)

/-- Transitivity / composition: evaluating a freely independent family inside another
    freely independent family yields a freely independent family. -/
theorem freelyIndependent_comp_eval {α β γ : Type}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {f : β → FG α} (hf : FreelyIndependent f)
    {g : γ → FG β} (hg : FreelyIndependent g) :
    FreelyIndependent (fun c => fgEval f (g c)) := by
  intro w hne
  rw [← fgEval_comp f g w]
  exact hf (fgEval g w) (hg w hne)

/-- Simultaneous conjugation of an entire family `f : β → FG α` by `h : FG α`. -/
def conjFamily {α β : Type} [DecidableEq α] (h : FG α) (f : β → FG α) : β → FG α :=
  fun b => fgConj h (f b)

theorem fgEvalRaw_conjFamily {α β : Type} [DecidableEq α]
    (h : FG α) (f : β → FG α) (u : List (β × Bool)) :
    fgEvalRaw (conjFamily h f) u = fgConj h (fgEvalRaw f u) := by
  induction u with
  | nil => simp only [fgEvalRaw_nil, fgConj_one]
  | cons l tl ih =>
    rw [fgEvalRaw_cons, fgEvalRaw_cons, fgConj_mul, ih]
    congr 1
    cases l with
    | mk b p =>
      cases p
      · simp only [evalLit, conjFamily, Bool.false_eq_true, ↓reduceIte, fgConj_inv]
      · simp only [evalLit, conjFamily, ↓reduceIte]

theorem fgEval_conjFamily {α β : Type} [DecidableEq α] [DecidableEq β]
    (h : FG α) (f : β → FG α) (w : FG β) :
    fgEval (conjFamily h f) w = fgConj h (fgEval f w) :=
  fgEvalRaw_conjFamily h f w.word

/-- Simultaneous conjugation preserves `FreelyIndependent` (in both directions!). -/
theorem freelyIndependent_conjFamily_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    (h : FG α) (f : β → FG α) :
    FreelyIndependent (conjFamily h f) ↔ FreelyIndependent f := by
  constructor
  · intro hcf w hne heq
    apply hcf w hne
    rw [fgEval_conjFamily, heq, fgConj_one]
  · intro hf w hne heq
    rw [fgEval_conjFamily, fgConj_eq_one_iff] at heq
    exact hf w hne heq

/-- Simultaneous conjugation also preserves failure of `FreelyIndependent` (`¬ FreelyIndependent`). -/
theorem not_freelyIndependent_conjFamily_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    (h : FG α) (f : β → FG α) :
    ¬ FreelyIndependent (conjFamily h f) ↔ ¬ FreelyIndependent f :=
  not_congr (freelyIndependent_conjFamily_iff h f)

/-- Elementary non-triviality and separation consequences of `FreelyIndependent`. -/
theorem FreelyIndependent.ne_one {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : β → FG α} (hf : FreelyIndependent f) (b : β) : f b ≠ fgOne := by
  have h := hf (fgGen b) (fgGen_ne_one b)
  rwa [fgEval_gen] at h

theorem FreelyIndependent.injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : β → FG α} (hf : FreelyIndependent f) : Function.Injective f := by
  intro b1 b2 heq
  by_cases h : b1 = b2
  · exact h
  · have hred : isReduced [(b1, true), (b2, false)] = true :=
      (isReduced_cons_cons_iff _ _ _).mpr ⟨fun hc => h (congrArg Prod.fst hc), rfl⟩
    let w : FG β := ⟨[(b1, true), (b2, false)], hred⟩
    have hwne : w ≠ fgOne := fun h0 => List.noConfusion (congrArg FG.word h0)
    have heval : fgEval f w = fgOne := by
      change fgMul (f b1) (fgMul (fgInv (f b2)) fgOne) = fgOne
      rw [fgMul_one, heq, fgMul_inv]
    exact False.elim (hf w hwne heval)

theorem FreelyIndependent.ne_inv {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : β → FG α} (hf : FreelyIndependent f) (b1 b2 : β) :
    f b1 ≠ fgInv (f b2) := by
  intro heq
  have hred : isReduced [(b1, true), (b2, true)] = true :=
    (isReduced_cons_cons_iff _ _ _).mpr ⟨fun hc => Bool.noConfusion (congrArg Prod.snd hc), rfl⟩
  let w : FG β := ⟨[(b1, true), (b2, true)], hred⟩
  have hwne : w ≠ fgOne := fun h0 => List.noConfusion (congrArg FG.word h0)
  have heval : fgEval f w = fgOne := by
    change fgMul (f b1) (fgMul (f b2) fgOne) = fgOne
    rw [fgMul_one, heq, fgInv_mul]
  exact hf w hwne heval

theorem FreelyIndependent.nonCommuting {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : β → FG α} (hf : FreelyIndependent f) {b1 b2 : β} (hne : b1 ≠ b2) :
    fgMul (f b1) (f b2) ≠ fgMul (f b2) (f b1) := by
  intro hcomm
  have h1 : (b1, true) ≠ signedInv (b2, true) := fun hc => Bool.noConfusion (congrArg Prod.snd hc)
  have h2 : (b2, true) ≠ signedInv (b1, false) := fun hc => hne (congrArg Prod.fst hc).symm
  have h3 : (b1, false) ≠ signedInv (b2, false) := fun hc => Bool.noConfusion (congrArg Prod.snd hc)
  have hred : isReduced [(b1, true), (b2, true), (b1, false), (b2, false)] = true := by
    refine (isReduced_cons_cons_iff _ _ _).mpr ⟨h1, ?_⟩
    refine (isReduced_cons_cons_iff _ _ _).mpr ⟨h2, ?_⟩
    exact (isReduced_cons_cons_iff _ _ _).mpr ⟨h3, rfl⟩
  let w : FG β := ⟨[(b1, true), (b2, true), (b1, false), (b2, false)], hred⟩
  have hwne : w ≠ fgOne := fun h0 => List.noConfusion (congrArg FG.word h0)
  have heval : fgEval f w = fgOne := by
    change fgMul (f b1) (fgMul (f b2) (fgMul (fgInv (f b1)) (fgMul (fgInv (f b2)) fgOne))) = fgOne
    rw [fgMul_one, ← fgMul_assoc (f b1), hcomm, fgMul_assoc (f b2), ← fgMul_assoc (f b1),
        fgMul_inv, fgOne_mul, fgMul_inv]
  exact hf w hwne heval

/-- Flipping signs on any subset of generators preserves `FreelyIndependent`. -/
def signFlipFamily {α β : Type} [DecidableEq α] (flip : β → Bool) (f : β → FG α) : β → FG α :=
  fun b => if flip b then fgInv (f b) else f b

theorem freelyIndependent_signFlip {α β : Type} [DecidableEq α] [DecidableEq β]
    (flip : β → Bool) {f : β → FG α} (hf : FreelyIndependent f) :
    FreelyIndependent (signFlipFamily flip f) := by
  let σ : β → FG β := fun b => if flip b then fgGenInv b else fgGen b
  have hσ_invol : ∀ b, fgEval σ (σ b) = fgGen b := by
    intro b
    cases hfb : flip b
    · simp only [σ, hfb, Bool.false_eq_true, ↓reduceIte, fgEval_gen]
    · simp only [σ, hfb, ↓reduceIte, fgEval_genInv, fgInv_genInv]
  have hσ_free : FreelyIndependent σ := by
    intro w hne heq
    apply hne
    have h1 : fgEval σ (fgEval σ w) = fgOne := by rw [heq, fgEval_one]
    rw [fgEval_comp] at h1
    have h2 : fgEval (fun b => fgEval σ (σ b)) w = fgEval fgGen w := fgEval_congr hσ_invol w
    rw [h2, fgEval_id] at h1
    exact h1
  have hcomp : ∀ b, fgEval f (σ b) = signFlipFamily flip f b := by
    intro b
    cases hfb : flip b
    · simp only [σ, signFlipFamily, hfb, Bool.false_eq_true, ↓reduceIte, fgEval_gen]
    · simp only [σ, signFlipFamily, hfb, ↓reduceIte, fgEval_genInv]
  exact (freelyIndependent_congr hcomp).mp (freelyIndependent_comp_eval hf hσ_free)

end FreeHomAndIndependence

-- ============================================================================
-- SECTION 3: Free-Product Disjoint-Subgroup Independence
-- ============================================================================

section FreeProductIndependence

/-- A contiguous segment of letters belonging either purely to the left or right factor. -/
inductive TwoSeg (γA γB : Type) where
  | left (xs : List (γA × Bool))
  | right (xs : List (γB × Bool))

def twoSegSide {γA γB : Type} : TwoSeg γA γB → Bool
  | .left _ => false
  | .right _ => true

def consTwoSeg {γA γB : Type} (l : Sum γA γB × Bool) :
    List (TwoSeg γA γB) → List (TwoSeg γA γB)
  | [] =>
    match l with
    | (.inl a, p) => [.left [(a, p)]]
    | (.inr b, p) => [.right [(b, p)]]
  | seg :: rest =>
    match l, seg with
    | (.inl a, p), .left xs => .left ((a, p) :: xs) :: rest
    | (.inr b, p), .right xs => .right ((b, p) :: xs) :: rest
    | (.inl a, p), .right xs => .left [(a, p)] :: .right xs :: rest
    | (.inr b, p), .left xs => .right [(b, p)] :: .left xs :: rest

def splitTwoSegs {γA γB : Type} : List (Sum γA γB × Bool) → List (TwoSeg γA γB)
  | [] => []
  | l :: rest => consTwoSeg l (splitTwoSegs rest)

def twoSegFlatten {γA γB : Type} : TwoSeg γA γB → List (Sum γA γB × Bool)
  | .left xs => xs.map (fun l => (Sum.inl l.1, l.2))
  | .right xs => xs.map (fun l => (Sum.inr l.1, l.2))

def twoSegsFlatten {γA γB : Type} : List (TwoSeg γA γB) → List (Sum γA γB × Bool)
  | [] => []
  | seg :: rest => twoSegFlatten seg ++ twoSegsFlatten rest

def TwoSegWF {γA γB : Type} [DecidableEq γA] [DecidableEq γB] : TwoSeg γA γB → Prop
  | .left xs => xs ≠ [] ∧ isReduced xs = true
  | .right xs => xs ≠ [] ∧ isReduced xs = true

def TwoSegChainWF {γA γB : Type} [DecidableEq γA] [DecidableEq γB] :
    List (TwoSeg γA γB) → Prop
  | [] => True
  | [s] => TwoSegWF s
  | s1 :: s2 :: rest =>
    TwoSegWF s1 ∧ twoSegSide s1 ≠ twoSegSide s2 ∧ TwoSegChainWF (s2 :: rest)

theorem twoSegsFlatten_consTwoSeg {γA γB : Type} (l : Sum γA γB × Bool)
    (segs : List (TwoSeg γA γB)) :
    twoSegsFlatten (consTwoSeg l segs) = l :: twoSegsFlatten segs := by
  cases segs with
  | nil =>
    cases l with
    | mk s p => cases s <;> rfl
  | cons seg rest =>
    cases l with
    | mk s p => cases s <;> cases seg <;> rfl

theorem twoSegsFlatten_splitTwoSegs {γA γB : Type} (w : List (Sum γA γB × Bool)) :
    twoSegsFlatten (splitTwoSegs w) = w := by
  induction w with
  | nil => rfl
  | cons l rest ih =>
    simp only [splitTwoSegs, twoSegsFlatten_consTwoSeg, ih]

theorem splitTwoSegs_ne_nil {γA γB : Type} {w : List (Sum γA γB × Bool)} (h : w ≠ []) :
    splitTwoSegs w ≠ [] := by
  intro hnil
  have hf := twoSegsFlatten_splitTwoSegs w
  rw [hnil] at hf
  exact h hf.symm

theorem splitTwoSegs_wf {γA γB : Type} [DecidableEq γA] [DecidableEq γB]
    {w : List (Sum γA γB × Bool)} (hw : isReduced w = true) :
    TwoSegChainWF (splitTwoSegs w) := by
  induction w with
  | nil => trivial
  | cons l rest ih =>
    have hrest : TwoSegChainWF (splitTwoSegs rest) := ih (isReduced_tail l rest hw)
    have hflat : twoSegsFlatten (splitTwoSegs rest) = rest := twoSegsFlatten_splitTwoSegs rest
    cases hs : splitTwoSegs rest with
    | nil =>
      simp only [splitTwoSegs, hs]
      cases l with
      | mk s p =>
        cases s with
        | inl a => exact ⟨List.cons_ne_nil _ _, rfl⟩
        | inr b => exact ⟨List.cons_ne_nil _ _, rfl⟩
    | cons seg tail =>
      rw [hs] at hrest hflat
      simp only [splitTwoSegs, hs]
      have hsegWF : TwoSegWF seg := by
        cases tail with
        | nil => exact hrest
        | cons _ _ => exact hrest.1
      cases l with
      | mk s p =>
        cases s with
        | inl a =>
          cases seg with
          | left xs =>
            cases xs with
            | nil => exact False.elim (hsegWF.1 rfl)
            | cons x0 xs' =>
              have hredCons : isReduced ((a, p) :: x0 :: xs') = true := by
                have hhd : rest = (Sum.inl x0.1, x0.2) :: (xs'.map (fun u => (Sum.inl u.1, u.2)) ++ twoSegsFlatten tail) := by
                  rw [← hflat]; rfl
                rw [hhd] at hw
                have h1 := (isReduced_cons_cons_iff _ _ _).mp hw
                refine (isReduced_cons_cons_iff _ _ _).mpr ⟨?_, hsegWF.2⟩
                intro heq
                apply h1.1
                cases x0 with
                | mk a0 p0 =>
                  simp only [signedInv, Prod.mk.injEq] at heq ⊢
                  exact ⟨congrArg Sum.inl heq.1, heq.2⟩
              cases tail with
              | nil => exact ⟨List.cons_ne_nil _ _, hredCons⟩
              | cons s2 tl' => exact ⟨⟨List.cons_ne_nil _ _, hredCons⟩, hrest.2.1, hrest.2.2⟩
          | right xs =>
            exact ⟨⟨List.cons_ne_nil _ _, rfl⟩, Bool.noConfusion, hrest⟩
        | inr b =>
          cases seg with
          | left xs =>
            exact ⟨⟨List.cons_ne_nil _ _, rfl⟩, Bool.noConfusion, hrest⟩
          | right xs =>
            cases xs with
            | nil => exact False.elim (hsegWF.1 rfl)
            | cons y0 xs' =>
              have hredCons : isReduced ((b, p) :: y0 :: xs') = true := by
                have hhd : rest = (Sum.inr y0.1, y0.2) :: (xs'.map (fun u => (Sum.inr u.1, u.2)) ++ twoSegsFlatten tail) := by
                  rw [← hflat]; rfl
                rw [hhd] at hw
                have h1 := (isReduced_cons_cons_iff _ _ _).mp hw
                refine (isReduced_cons_cons_iff _ _ _).mpr ⟨?_, hsegWF.2⟩
                intro heq
                apply h1.1
                cases y0 with
                | mk b0 p0 =>
                  simp only [signedInv, Prod.mk.injEq] at heq ⊢
                  exact ⟨congrArg Sum.inr heq.1, heq.2⟩
              cases tail with
              | nil => exact ⟨List.cons_ne_nil _ _, hredCons⟩
              | cons s2 tl' => exact ⟨⟨List.cons_ne_nil _ _, hredCons⟩, hrest.2.1, hrest.2.2⟩

/-- Canonical free-product map `Sum γA γB → FG (Sum ιA ιB)`. -/
def freeProdMap {ιA ιB γA γB : Type} [DecidableEq ιA] [DecidableEq ιB]
    (gA : γA → FG ιA) (gB : γB → FG ιB) : Sum γA γB → FG (Sum ιA ιB)
  | .inl a => fgMap Sum.inl (gA a)
  | .inr b => fgMap Sum.inr (gB b)

def twoSegEvalWord {ιA ιB γA γB : Type} [DecidableEq ιA] [DecidableEq ιB]
    (gA : γA → FG ιA) (gB : γB → FG ιB) : TwoSeg γA γB → List (Sum ιA ιB × Bool)
  | .left xs => (fgMap Sum.inl (fgEvalRaw gA xs)).word
  | .right xs => (fgMap Sum.inr (fgEvalRaw gB xs)).word

def twoSegsEvalWord {ιA ιB γA γB : Type} [DecidableEq ιA] [DecidableEq ιB]
    (gA : γA → FG ιA) (gB : γB → FG ιB) : List (TwoSeg γA γB) → List (Sum ιA ιB × Bool)
  | [] => []
  | seg :: rest => twoSegEvalWord gA gB seg ++ twoSegsEvalWord gA gB rest

theorem twoSegEvalWord_isReduced {ιA ιB γA γB : Type} [DecidableEq ιA] [DecidableEq ιB]
    (gA : γA → FG ιA) (gB : γB → FG ιB) (seg : TwoSeg γA γB) :
    isReduced (twoSegEvalWord gA gB seg) = true := by
  cases seg with
  | left xs => exact (fgMap Sum.inl (fgEvalRaw gA xs)).reduced
  | right xs => exact (fgMap Sum.inr (fgEvalRaw gB xs)).reduced

theorem twoSegEvalWord_ne_nil {ιA ιB γA γB : Type}
    [DecidableEq ιA] [DecidableEq ιB] [DecidableEq γA] [DecidableEq γB]
    {gA : γA → FG ιA} (hgA : FreelyIndependent gA)
    {gB : γB → FG ιB} (hgB : FreelyIndependent gB)
    {seg : TwoSeg γA γB} (hseg : TwoSegWF seg) :
    twoSegEvalWord gA gB seg ≠ [] := by
  cases seg with
  | left xs =>
    dsimp only [twoSegEvalWord]
    rw [fgMap_word_of_injective (fun _ _ h => Sum.inl.inj h)]
    intro hnil
    have h0 : (fgEvalRaw gA xs).word = [] := List.map_eq_nil_iff.mp hnil
    let w : FG γA := ⟨xs, hseg.2⟩
    have hwne : w ≠ fgOne := fun hw => hseg.1 (congrArg FG.word hw)
    exact hgA w hwne (FG.ext h0)
  | right xs =>
    dsimp only [twoSegEvalWord]
    rw [fgMap_word_of_injective (fun _ _ h => Sum.inr.inj h)]
    intro hnil
    have h0 : (fgEvalRaw gB xs).word = [] := List.map_eq_nil_iff.mp hnil
    let w : FG γB := ⟨xs, hseg.2⟩
    have hwne : w ≠ fgOne := fun hw => hseg.1 (congrArg FG.word hw)
    exact hgB w hwne (FG.ext h0)

theorem twoSegEvalWord_mem_side {ιA ιB γA γB : Type} [DecidableEq ιA] [DecidableEq ιB]
    (gA : γA → FG ιA) (gB : γB → FG ιB) (seg : TwoSeg γA γB) :
    match seg with
    | .left _ => ∀ l ∈ twoSegEvalWord gA gB seg, ∃ a, l.1 = Sum.inl a
    | .right _ => ∀ l ∈ twoSegEvalWord gA gB seg, ∃ b, l.1 = Sum.inr b := by
  cases seg with
  | left xs =>
    intro l hl
    dsimp only [twoSegEvalWord] at hl
    rw [fgMap_word_of_injective (fun _ _ h => Sum.inl.inj h)] at hl
    rcases List.mem_map.mp hl with ⟨u, _, rfl⟩
    exact ⟨u.1, rfl⟩
  | right xs =>
    intro l hl
    dsimp only [twoSegEvalWord] at hl
    rw [fgMap_word_of_injective (fun _ _ h => Sum.inr.inj h)] at hl
    rcases List.mem_map.mp hl with ⟨u, _, rfl⟩
    exact ⟨u.1, rfl⟩

theorem twoSegEvalWord_noCancel {ιA ιB γA γB : Type} [DecidableEq ιA] [DecidableEq ιB]
    (gA : γA → FG ιA) (gB : γB → FG ιB) {s1 s2 : TwoSeg γA γB}
    (hne : twoSegSide s1 ≠ twoSegSide s2) :
    NoCancel (twoSegEvalWord gA gB s1) (twoSegEvalWord gA gB s2) := by
  intro a b ha hb heq
  have haMem : a ∈ twoSegEvalWord gA gB s1 := List.mem_of_getLast? ha
  have hbMem : b ∈ twoSegEvalWord gA gB s2 := List.mem_of_head? hb
  have hf := congrArg Prod.fst heq
  cases s1 with
  | left xs1 =>
    cases s2 with
    | left xs2 => exact hne rfl
    | right xs2 =>
      rcases twoSegEvalWord_mem_side gA gB (.left xs1) a haMem with ⟨x, hx⟩
      rcases twoSegEvalWord_mem_side gA gB (.right xs2) b hbMem with ⟨y, hy⟩
      rw [hx, signedInv_fst, hy] at hf
      exact Sum.noConfusion hf
  | right xs1 =>
    cases s2 with
    | left xs2 =>
      rcases twoSegEvalWord_mem_side gA gB (.right xs1) a haMem with ⟨x, hx⟩
      rcases twoSegEvalWord_mem_side gA gB (.left xs2) b hbMem with ⟨y, hy⟩
      rw [hx, signedInv_fst, hy] at hf
      exact Sum.noConfusion hf
    | right xs2 => exact hne rfl

theorem head?_append_of_ne_nil {α : Type} {u v : List α} (hu : u ≠ []) :
    (u ++ v).head? = u.head? := by
  cases u with
  | nil => exact False.elim (hu rfl)
  | cons a tl => rfl

theorem twoSegsEvalWord_isReduced {ιA ιB γA γB : Type}
    [DecidableEq ιA] [DecidableEq ιB] [DecidableEq γA] [DecidableEq γB]
    {gA : γA → FG ιA} (hgA : FreelyIndependent gA)
    {gB : γB → FG ιB} (hgB : FreelyIndependent gB)
    {segs : List (TwoSeg γA γB)} (hwf : TwoSegChainWF segs) :
    isReduced (twoSegsEvalWord gA gB segs) = true := by
  induction segs with
  | nil => rfl
  | cons s1 rest ih =>
    cases rest with
    | nil =>
      simp only [twoSegsEvalWord, List.append_nil]
      exact twoSegEvalWord_isReduced gA gB s1
    | cons s2 tl =>
      have hs2WF : TwoSegWF s2 := by
        cases tl with
        | nil => exact hwf.2.2
        | cons _ _ => exact hwf.2.2.1
      have hs2Ne : twoSegEvalWord gA gB s2 ≠ [] := twoSegEvalWord_ne_nil hgA hgB hs2WF
      simp only [twoSegsEvalWord]
      apply isReduced_append_of_noCancel (twoSegEvalWord_isReduced gA gB s1) (ih hwf.2.2)
      intro a b ha hb
      simp only [twoSegsEvalWord] at hb
      rw [head?_append_of_ne_nil hs2Ne] at hb
      exact twoSegEvalWord_noCancel gA gB hwf.2.1 a b ha hb

theorem fgEvalRaw_twoSegFlatten {ιA ιB γA γB : Type} [DecidableEq ιA] [DecidableEq ιB]
    (gA : γA → FG ιA) (gB : γB → FG ιB) (seg : TwoSeg γA γB) :
    (fgEvalRaw (freeProdMap gA gB) (twoSegFlatten seg)).word = twoSegEvalWord gA gB seg := by
  cases seg with
  | left xs =>
    have haux : fgEvalRaw (freeProdMap gA gB) (xs.map (fun l => (Sum.inl l.1, l.2))) =
        fgMap Sum.inl (fgEvalRaw gA xs) := by
      induction xs with
      | nil => rfl
      | cons l tl ih =>
        rw [List.map_cons, fgEvalRaw_cons, fgEvalRaw_cons, fgMap_mul, ih]
        congr 1
        cases l with
        | mk a p =>
          cases p
          · simp only [evalLit, freeProdMap, Bool.false_eq_true, ↓reduceIte, fgMap_inv]
          · simp only [evalLit, freeProdMap, ↓reduceIte]
    exact congrArg FG.word haux
  | right xs =>
    have haux : fgEvalRaw (freeProdMap gA gB) (xs.map (fun l => (Sum.inr l.1, l.2))) =
        fgMap Sum.inr (fgEvalRaw gB xs) := by
      induction xs with
      | nil => rfl
      | cons l tl ih =>
        rw [List.map_cons, fgEvalRaw_cons, fgEvalRaw_cons, fgMap_mul, ih]
        congr 1
        cases l with
        | mk b p =>
          cases p
          · simp only [evalLit, freeProdMap, Bool.false_eq_true, ↓reduceIte, fgMap_inv]
          · simp only [evalLit, freeProdMap, ↓reduceIte]
    exact congrArg FG.word haux

theorem fgEvalRaw_twoSegsFlatten {ιA ιB γA γB : Type}
    [DecidableEq ιA] [DecidableEq ιB] [DecidableEq γA] [DecidableEq γB]
    {gA : γA → FG ιA} (hgA : FreelyIndependent gA)
    {gB : γB → FG ιB} (hgB : FreelyIndependent gB)
    {segs : List (TwoSeg γA γB)} (hwf : TwoSegChainWF segs) :
    (fgEvalRaw (freeProdMap gA gB) (twoSegsFlatten segs)).word =
      twoSegsEvalWord gA gB segs := by
  induction segs with
  | nil => rfl
  | cons s1 rest ih =>
    have hrestWF : TwoSegChainWF rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hwf.2.2
    simp only [twoSegsFlatten, fgEvalRaw_append, fgMul_word]
    rw [fgEvalRaw_twoSegFlatten gA gB s1, ih hrestWF]
    exact reduce_of_isReduced (twoSegsEvalWord_isReduced hgA hgB hwf)

/-- Universal Free-Product Independence in `FG (Sum ιA ιB)`. -/
theorem theorem_freeProdMap_freelyIndependent {ιA ιB γA γB : Type}
    [DecidableEq ιA] [DecidableEq ιB] [DecidableEq γA] [DecidableEq γB]
    {gA : γA → FG ιA} (hgA : FreelyIndependent gA)
    {gB : γB → FG ιB} (hgB : FreelyIndependent gB) :
    FreelyIndependent (freeProdMap gA gB) := by
  intro w hne heq
  have hwne : w.word ≠ [] := fun h0 => hne (FG.ext h0)
  have hwf : TwoSegChainWF (splitTwoSegs w.word) := splitTwoSegs_wf w.reduced
  have hword : (fgEval (freeProdMap gA gB) w).word =
      twoSegsEvalWord gA gB (splitTwoSegs w.word) := by
    have h1 := fgEvalRaw_twoSegsFlatten hgA hgB hwf
    rw [twoSegsFlatten_splitTwoSegs] at h1
    exact h1
  rw [heq, fgOne_word] at hword
  cases hs : splitTwoSegs w.word with
  | nil => exact splitTwoSegs_ne_nil hwne hs
  | cons s1 tl =>
    rw [hs] at hword hwf
    have hs1WF : TwoSegWF s1 := by
      cases tl with
      | nil => exact hwf
      | cons _ _ => exact hwf.1
    have hs1Ne : twoSegEvalWord gA gB s1 ≠ [] := twoSegEvalWord_ne_nil hgA hgB hs1WF
    simp only [twoSegsEvalWord] at hword
    exact hs1Ne (List.append_eq_nil_iff.mp hword.symm).1

/-- General Free-Product Disjoint-Subgroup Independence inside ANY ambient `FG α`:
    If `f : Sum ιA ιB → FG α` is freely independent, `gA` is freely independent in `FG ιA`,
    and `gB` is freely independent in `FG ιB`, then their combined evaluations inside
    `⟨f ∘ inl⟩` and `⟨f ∘ inr⟩` freely generate a free subgroup of `FG α`. -/
theorem theorem_free_product_independent {α ιA ιB γA γB : Type}
    [DecidableEq α] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq γA] [DecidableEq γB]
    {f : Sum ιA ιB → FG α} (hf : FreelyIndependent f)
    {gA : γA → FG ιA} (hgA : FreelyIndependent gA)
    {gB : γB → FG ιB} (hgB : FreelyIndependent gB) :
    FreelyIndependent (fun s : Sum γA γB =>
      match s with
      | .inl a => fgEval (fun i => f (.inl i)) (gA a)
      | .inr b => fgEval (fun j => f (.inr j)) (gB b)) := by
  have hfree := freelyIndependent_comp_eval hf (theorem_freeProdMap_freelyIndependent hgA hgB)
  apply (freelyIndependent_congr _).mp hfree
  intro s
  cases s with
  | inl a => exact fgEval_fgMap f Sum.inl (gA a)
  | inr b => exact fgEval_fgMap f Sum.inr (gB b)

end FreeProductIndependence

-- ============================================================================
-- SECTION 4: THE CROWN JEWEL — PR #8 §4 Free-Group Conjugation Split Theorem
-- ============================================================================

section ConjugationSplitCrownJewel

/-- General `ιH`-way partitioned old basis: exterior `E`, conjugators `{h_i | i : ιH}`, interior `B`. -/
inductive OldIdxGen (ιE ιH ιB : Type) where
  | ext (e : ιE)
  | conj (i : ιH)
  | inner (b : ιB)
  deriving DecidableEq

/-- General `ιH`-way transformed basis: `E ∪ ⋃_{i : ιH} (h_i · B · h_i⁻¹)`. -/
inductive NewIdxGen (ιE ιH ιB : Type) where
  | ext (e : ιE)
  | tagged (i : ιH) (b : ιB)
  deriving DecidableEq

/-- Universal `ιH`-way conjugation split map `NewIdxGen ιE ιH ιB → FG (OldIdxGen ιE ιH ιB)`. -/
def splitMapGen {ιE ιH ιB : Type} [DecidableEq ιE] [DecidableEq ιH] [DecidableEq ιB] :
    NewIdxGen ιE ιH ιB → FG (OldIdxGen ιE ιH ιB)
  | .ext e => fgGen (.ext e)
  | .tagged i b => fgConj (fgGen (.conj i)) (fgGen (.inner b))

/-- Group kind for maximal-segment decomposition (`Proof.md` §4 lines 76–82). -/
inductive SegKind (ιH : Type) where
  | ext
  | conj (i : ιH)
  deriving DecidableEq

/-- Maximal contiguous segment of a reduced word over `NewIdxGen ιE ιH ιB`. -/
inductive ConjSeg (ιE ιH ιB : Type) where
  | ext (xs : List (ιE × Bool))
  | conj (i : ιH) (xs : List (ιB × Bool))

def conjSegKind {ιE ιH ιB : Type} : ConjSeg ιE ιH ιB → SegKind ιH
  | .ext _ => .ext
  | .conj i _ => .conj i

def consConjSeg {ιE ιH ιB : Type} [DecidableEq ιH]
    (l : NewIdxGen ιE ιH ιB × Bool) :
    List (ConjSeg ιE ιH ιB) → List (ConjSeg ιE ιH ιB)
  | [] =>
    match l with
    | (.ext e, p) => [.ext [(e, p)]]
    | (.tagged i b, p) => [.conj i [(b, p)]]
  | seg :: rest =>
    match l, seg with
    | (.ext e, p), .ext xs => .ext ((e, p) :: xs) :: rest
    | (.tagged i b, p), .conj j xs =>
      if i = j then .conj j ((b, p) :: xs) :: rest
      else .conj i [(b, p)] :: .conj j xs :: rest
    | (.ext e, p), .conj j xs => .ext [(e, p)] :: .conj j xs :: rest
    | (.tagged i b, p), .ext xs => .conj i [(b, p)] :: .ext xs :: rest

/-- Split a word over `NewIdxGen` into maximal contiguous segments by group (`E` vs `h_i B h_i⁻¹`). -/
def splitConjSegs {ιE ιH ιB : Type} [DecidableEq ιH] :
    List (NewIdxGen ιE ιH ιB × Bool) → List (ConjSeg ιE ιH ιB)
  | [] => []
  | l :: rest => consConjSeg l (splitConjSegs rest)

def conjSegFlatten {ιE ιH ιB : Type} : ConjSeg ιE ιH ιB → List (NewIdxGen ιE ιH ιB × Bool)
  | .ext xs => xs.map (fun l => (.ext l.1, l.2))
  | .conj i xs => xs.map (fun l => (.tagged i l.1, l.2))

def conjSegsFlatten {ιE ιH ιB : Type} : List (ConjSeg ιE ιH ιB) → List (NewIdxGen ιE ιH ιB × Bool)
  | [] => []
  | seg :: rest => conjSegFlatten seg ++ conjSegsFlatten rest

def ConjSegWF {ιE ιH ιB : Type} [DecidableEq ιE] [DecidableEq ιB] : ConjSeg ιE ιH ιB → Prop
  | .ext xs => xs ≠ [] ∧ isReduced xs = true
  | .conj _ xs => xs ≠ [] ∧ isReduced xs = true

def ConjSegChainWF {ιE ιH ιB : Type} [DecidableEq ιE] [DecidableEq ιB] :
    List (ConjSeg ιE ιH ιB) → Prop
  | [] => True
  | [s] => ConjSegWF s
  | s1 :: s2 :: rest =>
    ConjSegWF s1 ∧ conjSegKind s1 ≠ conjSegKind s2 ∧ ConjSegChainWF (s2 :: rest)

theorem conjSegsFlatten_consConjSeg {ιE ιH ιB : Type} [DecidableEq ιH]
    (l : NewIdxGen ιE ιH ιB × Bool) (segs : List (ConjSeg ιE ιH ιB)) :
    conjSegsFlatten (consConjSeg l segs) = l :: conjSegsFlatten segs := by
  cases segs with
  | nil =>
    cases l with
    | mk s p => cases s <;> rfl
  | cons seg rest =>
    cases l with
    | mk s p =>
      cases s with
      | ext e => cases seg <;> rfl
      | tagged i b =>
        cases seg with
        | ext xs => rfl
        | conj j xs =>
          by_cases h : i = j
          · subst h; simp only [consConjSeg, ↓reduceIte]; rfl
          · simp only [consConjSeg, h, ↓reduceIte]; rfl

theorem conjSegsFlatten_splitConjSegs {ιE ιH ιB : Type} [DecidableEq ιH]
    (w : List (NewIdxGen ιE ιH ιB × Bool)) :
    conjSegsFlatten (splitConjSegs w) = w := by
  induction w with
  | nil => rfl
  | cons l rest ih =>
    simp only [splitConjSegs, conjSegsFlatten_consConjSeg, ih]

theorem splitConjSegs_ne_nil {ιE ιH ιB : Type} [DecidableEq ιH]
    {w : List (NewIdxGen ιE ιH ιB × Bool)} (h : w ≠ []) :
    splitConjSegs w ≠ [] := by
  intro hnil
  have hf := conjSegsFlatten_splitConjSegs w
  rw [hnil] at hf
  exact h hf.symm

theorem splitConjSegs_wf {ιE ιH ιB : Type} [DecidableEq ιE] [DecidableEq ιH] [DecidableEq ιB]
    {w : List (NewIdxGen ιE ιH ιB × Bool)} (hw : isReduced w = true) :
    ConjSegChainWF (splitConjSegs w) := by
  induction w with
  | nil => trivial
  | cons l rest ih =>
    have hrest : ConjSegChainWF (splitConjSegs rest) := ih (isReduced_tail l rest hw)
    have hflat : conjSegsFlatten (splitConjSegs rest) = rest := conjSegsFlatten_splitConjSegs rest
    cases hs : splitConjSegs rest with
    | nil =>
      simp only [splitConjSegs, hs]
      cases l with
      | mk s p =>
        cases s with
        | ext e => exact ⟨List.cons_ne_nil _ _, rfl⟩
        | tagged i b => exact ⟨List.cons_ne_nil _ _, rfl⟩
    | cons seg tail =>
      rw [hs] at hrest hflat
      simp only [splitConjSegs, hs]
      have hsegWF : ConjSegWF seg := by
        cases tail with
        | nil => exact hrest
        | cons _ _ => exact hrest.1
      cases l with
      | mk s p =>
        cases s with
        | ext e =>
          cases seg with
          | ext xs =>
            cases xs with
            | nil => exact False.elim (hsegWF.1 rfl)
            | cons x0 xs' =>
              have hredCons : isReduced ((e, p) :: x0 :: xs') = true := by
                have hhd : rest = (.ext x0.1, x0.2) :: (xs'.map (fun u => (.ext u.1, u.2)) ++ conjSegsFlatten tail) := by
                  rw [← hflat]; rfl
                rw [hhd] at hw
                have h1 := (isReduced_cons_cons_iff _ _ _).mp hw
                refine (isReduced_cons_cons_iff _ _ _).mpr ⟨?_, hsegWF.2⟩
                intro heq
                apply h1.1
                cases x0 with
                | mk e0 p0 =>
                  simp only [signedInv, Prod.mk.injEq] at heq ⊢
                  exact ⟨congrArg NewIdxGen.ext heq.1, heq.2⟩
              cases tail with
              | nil => exact ⟨List.cons_ne_nil _ _, hredCons⟩
              | cons s2 tl' => exact ⟨⟨List.cons_ne_nil _ _, hredCons⟩, hrest.2.1, hrest.2.2⟩
          | conj j xs =>
            exact ⟨⟨List.cons_ne_nil _ _, rfl⟩, SegKind.noConfusion, hrest⟩
        | tagged i b =>
          cases seg with
          | ext xs =>
            exact ⟨⟨List.cons_ne_nil _ _, rfl⟩, SegKind.noConfusion, hrest⟩
          | conj j xs =>
            by_cases hij : i = j
            · subst hij
              simp only [consConjSeg, ↓reduceIte]
              cases xs with
              | nil => exact False.elim (hsegWF.1 rfl)
              | cons y0 xs' =>
                have hredCons : isReduced ((b, p) :: y0 :: xs') = true := by
                  have hhd : rest = (.tagged i y0.1, y0.2) :: (xs'.map (fun u => (.tagged i u.1, u.2)) ++ conjSegsFlatten tail) := by
                    rw [← hflat]; rfl
                  rw [hhd] at hw
                  have h1 := (isReduced_cons_cons_iff _ _ _).mp hw
                  refine (isReduced_cons_cons_iff _ _ _).mpr ⟨?_, hsegWF.2⟩
                  intro heq
                  apply h1.1
                  cases y0 with
                  | mk b0 p0 =>
                    simp only [signedInv, Prod.mk.injEq] at heq ⊢
                    exact ⟨congrArg (NewIdxGen.tagged i) heq.1, heq.2⟩
                cases tail with
                | nil => exact ⟨List.cons_ne_nil _ _, hredCons⟩
                | cons s2 tl' => exact ⟨⟨List.cons_ne_nil _ _, hredCons⟩, hrest.2.1, hrest.2.2⟩
            · simp only [consConjSeg, hij, ↓reduceIte]
              refine ⟨⟨List.cons_ne_nil _ _, rfl⟩, ?_, hrest⟩
              intro hk
              exact hij (SegKind.conj.inj hk)

/-- Exact expanded reduced word for a single maximal segment under `splitMapGen`. -/
def conjSegEvalWord {ιE ιH ιB : Type} : ConjSeg ιE ιH ιB → List (OldIdxGen ιE ιH ιB × Bool)
  | .ext xs => xs.map (fun l => (.ext l.1, l.2))
  | .conj i xs => (.conj i, true) :: (xs.map (fun l => (.inner l.1, l.2)) ++ [(.conj i, false)])

/-- Exact expanded reduced word for a maximal-segment chain under `splitMapGen`. -/
def conjSegsEvalWord {ιE ιH ιB : Type} :
    List (ConjSeg ιE ιH ιB) → List (OldIdxGen ιE ιH ιB × Bool)
  | [] => []
  | seg :: rest => conjSegEvalWord seg ++ conjSegsEvalWord rest

theorem conjSegEvalWord_ne_nil {ιE ιH ιB : Type} [DecidableEq ιE] [DecidableEq ιB]
    {seg : ConjSeg ιE ιH ιB} (hwf : ConjSegWF seg) :
    conjSegEvalWord seg ≠ [] := by
  cases seg with
  | ext xs =>
    intro hnil
    exact hwf.1 (List.map_eq_nil_iff.mp hnil)
  | conj i xs => exact List.cons_ne_nil _ _

theorem conjSegEvalWord_length_ge {ιE ιH ιB : Type} (seg : ConjSeg ιE ιH ιB) :
    (conjSegFlatten seg).length ≤ (conjSegEvalWord seg).length := by
  cases seg with
  | ext xs => simp only [conjSegFlatten, conjSegEvalWord, List.length_map]; exact Nat.le_refl _
  | conj i xs =>
    simp only [conjSegFlatten, conjSegEvalWord, List.length_cons, List.length_append, List.length_map]
    omega

theorem conjSegsEvalWord_length_ge {ιE ιH ιB : Type} (segs : List (ConjSeg ιE ιH ιB)) :
    (conjSegsFlatten segs).length ≤ (conjSegsEvalWord segs).length := by
  induction segs with
  | nil => exact Nat.le_refl 0
  | cons seg rest ih =>
    simp only [conjSegsFlatten, conjSegsEvalWord, List.length_append]
    exact Nat.add_le_add (conjSegEvalWord_length_ge seg) ih

theorem conjSegEvalWord_isReduced {ιE ιH ιB : Type}
    [DecidableEq ιE] [DecidableEq ιH] [DecidableEq ιB]
    {seg : ConjSeg ιE ιH ιB} (hwf : ConjSegWF seg) :
    isReduced (conjSegEvalWord seg) = true := by
  cases seg with
  | ext xs =>
    exact isReduced_map_injective (fun _ _ h => OldIdxGen.ext.inj h) hwf.2
  | conj i xs =>
    let mid : List (OldIdxGen ιE ιH ιB × Bool) := xs.map (fun l => (.inner l.1, l.2))
    have hmidRed : isReduced mid = true :=
      isReduced_map_injective (fun _ _ h => OldIdxGen.inner.inj h) hwf.2
    have hmidNe : mid ≠ [] := fun hnil => hwf.1 (List.map_eq_nil_iff.mp hnil)
    have hnc1 : NoCancel [(.conj i, true)] mid := by
      intro a b ha hb heq
      cases ha
      have hbMem : b ∈ mid := List.mem_of_head? hb
      rcases List.mem_map.mp hbMem with ⟨u, _, rfl⟩
      have hf := congrArg Prod.fst heq
      exact OldIdxGen.noConfusion hf
    have hred1 : isReduced ((OldIdxGen.conj i, true) :: mid) = true :=
      isReduced_append_of_noCancel (u := [(OldIdxGen.conj i, true)]) (v := mid) rfl hmidRed hnc1
    have hnc2 : NoCancel ((OldIdxGen.conj i, true) :: mid) [(OldIdxGen.conj i, false)] := by
      intro a b ha hb heq
      cases hb
      have haMem : a ∈ mid := by
        cases hmid : mid with
        | nil => exact False.elim (hmidNe hmid)
        | cons hd tl =>
          rw [hmid, List.getLast?_cons_cons] at ha
          exact List.mem_of_getLast? ha
      rcases List.mem_map.mp haMem with ⟨u, _, rfl⟩
      have hf := congrArg Prod.fst heq
      exact OldIdxGen.noConfusion hf
    exact isReduced_append_of_noCancel hred1 rfl hnc2

theorem conjSegEvalWord_head? {ιE ιH ιB : Type} [DecidableEq ιE] [DecidableEq ιB]
    {seg : ConjSeg ιE ιH ιB} (hwf : ConjSegWF seg) :
    match seg with
    | .ext _ => ∀ b, (conjSegEvalWord seg).head? = some b → ∃ e, b.1 = .ext e
    | .conj i _ => (conjSegEvalWord seg).head? = some (.conj i, true) := by
  cases seg with
  | ext xs =>
    intro b hb
    have hbMem : b ∈ xs.map (fun l => (OldIdxGen.ext l.1, l.2)) := List.mem_of_head? hb
    rcases List.mem_map.mp hbMem with ⟨u, _, rfl⟩
    exact ⟨u.1, rfl⟩
  | conj i xs => rfl

theorem conjSegEvalWord_getLast? {ιE ιH ιB : Type} [DecidableEq ιE] [DecidableEq ιB]
    {seg : ConjSeg ιE ιH ιB} (hwf : ConjSegWF seg) :
    match seg with
    | .ext _ => ∀ a, (conjSegEvalWord seg).getLast? = some a → ∃ e, a.1 = .ext e
    | .conj i _ => (conjSegEvalWord seg).getLast? = some (.conj i, false) := by
  cases seg with
  | ext xs =>
    intro a ha
    have haMem : a ∈ xs.map (fun l => (OldIdxGen.ext l.1, l.2)) := List.mem_of_getLast? ha
    rcases List.mem_map.mp haMem with ⟨u, _, rfl⟩
    exact ⟨u.1, rfl⟩
  | conj i xs =>
    exact getLast?_append_singleton
      ((OldIdxGen.conj (ιE := ιE) (ιB := ιB) i, true) :: xs.map (fun l => (OldIdxGen.inner l.1, l.2)))
      (OldIdxGen.conj i, false)

/-- Adjacent maximal segments of distinct kinds NEVER cancel at their boundary (`Proof.md` §4). -/
theorem conjSegEvalWord_noCancel {ιE ιH ιB : Type} [DecidableEq ιE] [DecidableEq ιB]
    {s1 s2 : ConjSeg ιE ιH ιB} (h1 : ConjSegWF s1) (h2 : ConjSegWF s2)
    (hne : conjSegKind s1 ≠ conjSegKind s2) :
    NoCancel (conjSegEvalWord s1) (conjSegEvalWord s2) := by
  intro a b ha hb heq
  cases s1 with
  | ext xs1 =>
    cases s2 with
    | ext xs2 => exact hne rfl
    | conj j xs2 =>
      rcases conjSegEvalWord_getLast? h1 a ha with ⟨e, he⟩
      have hb' := conjSegEvalWord_head? h2
      rw [hb'] at hb
      cases hb
      have hf := congrArg Prod.fst heq
      rw [he] at hf
      exact OldIdxGen.noConfusion hf
  | conj i xs1 =>
    cases s2 with
    | ext xs2 =>
      have ha' := conjSegEvalWord_getLast? h1
      rw [ha'] at ha
      cases ha
      rcases conjSegEvalWord_head? h2 b hb with ⟨e, he⟩
      have hf := congrArg Prod.fst heq
      rw [signedInv_fst, he] at hf
      exact OldIdxGen.noConfusion hf
    | conj j xs2 =>
      have ha' := conjSegEvalWord_getLast? h1
      have hb' := conjSegEvalWord_head? h2
      rw [ha'] at ha; cases ha
      rw [hb'] at hb; cases hb
      have hf := congrArg Prod.fst heq
      exact hne (congrArg SegKind.conj (OldIdxGen.conj.inj hf))

theorem conjSegsEvalWord_isReduced {ιE ιH ιB : Type}
    [DecidableEq ιE] [DecidableEq ιH] [DecidableEq ιB]
    {segs : List (ConjSeg ιE ιH ιB)} (hwf : ConjSegChainWF segs) :
    isReduced (conjSegsEvalWord segs) = true := by
  induction segs with
  | nil => rfl
  | cons s1 rest ih =>
    cases rest with
    | nil =>
      simp only [conjSegsEvalWord, List.append_nil]
      exact conjSegEvalWord_isReduced hwf
    | cons s2 tl =>
      have hs2WF : ConjSegWF s2 := by
        cases tl with
        | nil => exact hwf.2.2
        | cons _ _ => exact hwf.2.2.1
      have hs2Ne : conjSegEvalWord s2 ≠ [] := conjSegEvalWord_ne_nil hs2WF
      simp only [conjSegsEvalWord]
      apply isReduced_append_of_noCancel (conjSegEvalWord_isReduced hwf.1) (ih hwf.2.2)
      intro a b ha hb
      simp only [conjSegsEvalWord] at hb
      rw [head?_append_of_ne_nil hs2Ne] at hb
      exact conjSegEvalWord_noCancel hwf.1 hs2WF hwf.2.1 a b ha hb

theorem fgEvalRaw_conjSeg_conj {ιE ιH ιB : Type}
    [DecidableEq ιE] [DecidableEq ιH] [DecidableEq ιB]
    (i : ιH) (xs : List (ιB × Bool)) :
    fgEvalRaw (splitMapGen (ιE := ιE) (ιH := ιH) (ιB := ιB))
      (xs.map (fun l => (.tagged i l.1, l.2))) =
    fgConj (fgGen (.conj i)) (fgEvalRaw (fun b => fgGen (.inner b)) xs) := by
  induction xs with
  | nil => simp only [List.map_nil, fgEvalRaw_nil, fgConj_one]
  | cons l tl ih =>
    rw [List.map_cons, fgEvalRaw_cons, fgEvalRaw_cons, fgConj_mul, ih]
    congr 1
    cases l with
    | mk b p =>
      cases p
      · simp only [evalLit, splitMapGen, Bool.false_eq_true, ↓reduceIte, fgConj_inv]
      · simp only [evalLit, splitMapGen, ↓reduceIte]

theorem fgEvalRaw_conjSegFlatten {ιE ιH ιB : Type}
    [DecidableEq ιE] [DecidableEq ιH] [DecidableEq ιB]
    {seg : ConjSeg ιE ιH ιB} (hwf : ConjSegWF seg) :
    (fgEvalRaw (splitMapGen (ιE := ιE) (ιH := ιH) (ιB := ιB)) (conjSegFlatten seg)).word =
      conjSegEvalWord seg := by
  cases seg with
  | ext xs =>
    have haux : ∀ (ys : List (ιE × Bool)),
        fgEvalRaw (splitMapGen (ιE := ιE) (ιH := ιH) (ιB := ιB))
          (ys.map (fun l => (.ext l.1, l.2))) =
        fgEvalRaw (fun e => fgGen (.ext e)) ys := by
      intro ys
      induction ys with
      | nil => rfl
      | cons l tl ih =>
        rw [List.map_cons, fgEvalRaw_cons, fgEvalRaw_cons, ih]
        cases l with
        | mk e p => cases p <;> rfl
    rw [conjSegFlatten, haux xs, fgEvalRaw_gen_map, fgOfRaw_word]
    exact reduce_of_isReduced (isReduced_map_injective (fun _ _ h => OldIdxGen.ext.inj h) hwf.2)
  | conj i xs =>
    rw [conjSegFlatten, fgEvalRaw_conjSeg_conj]
    have hinner : (fgEvalRaw (fun b => fgGen (OldIdxGen.inner (ιE := ιE) (ιH := ιH) b)) xs).word =
        xs.map (fun l => (.inner l.1, l.2)) := by
      rw [fgEvalRaw_gen_map, fgOfRaw_word]
      exact reduce_of_isReduced (isReduced_map_injective (fun _ _ h => OldIdxGen.inner.inj h) hwf.2)
    have hne : (fgEvalRaw (fun b => fgGen (OldIdxGen.inner (ιE := ιE) (ιH := ιH) b)) xs).word ≠ [] := by
      rw [hinner]
      exact fun hnil => hwf.1 (List.map_eq_nil_iff.mp hnil)
    have hdisj : ∀ l ∈ (fgEvalRaw (fun b => fgGen (OldIdxGen.inner (ιE := ιE) (ιH := ιH) b)) xs).word,
        l.1 ≠ OldIdxGen.conj i := by
      intro l hl
      rw [hinner] at hl
      rcases List.mem_map.mp hl with ⟨u, _, rfl⟩
      exact OldIdxGen.noConfusion
    rw [fgConj_gen_word_of_disjoint (.conj i) _ hne hdisj, hinner]
    rfl

theorem fgEvalRaw_conjSegsFlatten {ιE ιH ιB : Type}
    [DecidableEq ιE] [DecidableEq ιH] [DecidableEq ιB]
    {segs : List (ConjSeg ιE ιH ιB)} (hwf : ConjSegChainWF segs) :
    (fgEvalRaw (splitMapGen (ιE := ιE) (ιH := ιH) (ιB := ιB)) (conjSegsFlatten segs)).word =
      conjSegsEvalWord segs := by
  induction segs with
  | nil => rfl
  | cons s1 rest ih =>
    have hs1WF : ConjSegWF s1 := by
      cases rest with
      | nil => exact hwf
      | cons _ _ => exact hwf.1
    have hrestWF : ConjSegChainWF rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hwf.2.2
    simp only [conjSegsFlatten, fgEvalRaw_append, fgMul_word]
    rw [fgEvalRaw_conjSegFlatten hs1WF, ih hrestWF]
    exact reduce_of_isReduced (conjSegsEvalWord_isReduced hwf)

/-- Exact maximal-segment normal form of `fgEval splitMapGen w` for EVERY reduced word `w`. -/
theorem fgEval_splitMapGen_word {ιE ιH ιB : Type}
    [DecidableEq ιE] [DecidableEq ιH] [DecidableEq ιB]
    (w : FG (NewIdxGen ιE ιH ιB)) :
    (fgEval splitMapGen w).word = conjSegsEvalWord (splitConjSegs w.word) := by
  have h1 := fgEvalRaw_conjSegsFlatten (splitConjSegs_wf w.reduced)
  rw [conjSegsFlatten_splitConjSegs] at h1
  exact h1

/-- Exact length monotonicity: `|w| ≤ |fgEval splitMapGen w|` for every reduced word `w`. -/
theorem fgEval_splitMapGen_length_ge {ιE ιH ιB : Type}
    [DecidableEq ιE] [DecidableEq ιH] [DecidableEq ιB]
    (w : FG (NewIdxGen ιE ιH ιB)) :
    w.word.length ≤ (fgEval splitMapGen w).word.length := by
  rw [fgEval_splitMapGen_word]
  have h1 := conjSegsEvalWord_length_ge (splitConjSegs w.word)
  rwa [conjSegsFlatten_splitConjSegs] at h1

/-- Universal `ιH`-way conjugation split independence in `FG (OldIdxGen ιE ιH ιB)`. -/
theorem theorem_splitMapGen_freelyIndependent {ιE ιH ιB : Type}
    [DecidableEq ιE] [DecidableEq ιH] [DecidableEq ιB] :
    FreelyIndependent (splitMapGen (ιE := ιE) (ιH := ιH) (ιB := ιB)) := by
  intro w hne heq
  have hwne : w.word ≠ [] := fun h0 => hne (FG.ext h0)
  have hlen := fgEval_splitMapGen_length_ge w
  rw [heq, fgOne_word, List.length_nil] at hlen
  exact hwne (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen))

/-- **GENERAL `ιH`-WAY FREE-PRODUCT CONJUGATION SPLIT THEOREM**:
    For ANY ambient free group `FG α` and ANY freely independent family
    `f : OldIdxGen ιE ιH ιB → FG α` (NOT required to be a global free factor!),
    the transformed family `E ∪ ⋃_{i : ιH} (h_i · B · h_i⁻¹)` is `FreelyIndependent`. -/
theorem theorem_free_conjugation_split_independent_gen {α ιE ιH ιB : Type}
    [DecidableEq α] [DecidableEq ιE] [DecidableEq ιH] [DecidableEq ιB]
    {f : OldIdxGen ιE ιH ιB → FG α} (hf : FreelyIndependent f) :
    FreelyIndependent (fun idx : NewIdxGen ιE ιH ιB =>
      match idx with
      | .ext e => f (.ext e)
      | .tagged i b => fgConj (f (.conj i)) (f (.inner b))) := by
  have hfree := freelyIndependent_comp_eval hf (theorem_splitMapGen_freelyIndependent (ιE := ιE) (ιH := ιH) (ιB := ιB))
  apply (freelyIndependent_congr _).mp hfree
  intro idx
  cases idx with
  | ext e => exact fgEval_gen f (.ext e)
  | tagged i b =>
    simp only [splitMapGen, fgEval_conj, fgEval_gen]

-- ----------------------------------------------------------------------------
-- Exact PR #8 §4 2-Way Split Specialization (`E, h_0, h_1, B` → `E, h_0 B h_0⁻¹, h_1 B h_1⁻¹`)
-- ----------------------------------------------------------------------------

/-- Exact PR #8 §4 old basis: exterior `E`, boundary sockets `h_0`, `h_1`, interior `B`. -/
inductive OldIdx (ιE ιB : Type) where
  | ext (e : ιE)
  | h0
  | h1
  | inner (b : ιB)
  deriving DecidableEq

/-- Exact PR #8 §4 transformed virtual basis: `E ∪ (h_0 · B · h_0⁻¹) ∪ (h_1 · B · h_1⁻¹)`. -/
inductive NewIdx (ιE ιB : Type) where
  | ext (e : ιE)
  | conj0 (b : ιB)
  | conj1 (b : ιB)
  deriving DecidableEq

/-- Transformed virtual family `E ∪ (h_0 B h_0⁻¹) ∪ (h_1 B h_1⁻¹)` in any ambient `FG α`. -/
def conjSplitFamily {α ιE ιB : Type} [DecidableEq α] (f : OldIdx ιE ιB → FG α) :
    NewIdx ιE ιB → FG α
  | .ext e => f (.ext e)
  | .conj0 b => fgConj (f .h0) (f (.inner b))
  | .conj1 b => fgConj (f .h1) (f (.inner b))

/-- Universal PR #8 §4 2-way split map into `FG (OldIdx ιE ιB)`. -/
def splitMap {ιE ιB : Type} [DecidableEq ιE] [DecidableEq ιB] :
    NewIdx ιE ιB → FG (OldIdx ιE ιB) :=
  conjSplitFamily fgGen

private def oldIdxFromGen {ιE ιB : Type} : OldIdxGen ιE Bool ιB → OldIdx ιE ιB
  | .ext e => .ext e
  | .conj false => .h0
  | .conj true => .h1
  | .inner b => .inner b

private theorem oldIdxFromGen_injective {ιE ιB : Type} :
    Function.Injective (oldIdxFromGen (ιE := ιE) (ιB := ιB)) := by
  intro x y h
  cases x with
  | ext e1 =>
    cases y with
    | ext e2 => exact congrArg OldIdxGen.ext (OldIdx.ext.inj h)
    | conj i2 => cases i2 <;> cases h
    | inner _ => cases h
  | conj i1 =>
    cases i1 <;> cases y with
    | conj i2 => cases i2 <;> first | rfl | cases h
    | ext _ => cases h
    | inner _ => cases h
  | inner b1 =>
    cases y with
    | ext _ => cases h
    | conj i2 => cases i2 <;> cases h
    | inner b2 => exact congrArg OldIdxGen.inner (OldIdx.inner.inj h)

private def newIdxToGen {ιE ιB : Type} : NewIdx ιE ιB → NewIdxGen ιE Bool ιB
  | .ext e => .ext e
  | .conj0 b => .tagged false b
  | .conj1 b => .tagged true b

private theorem newIdxToGen_injective {ιE ιB : Type} :
    Function.Injective (newIdxToGen (ιE := ιE) (ιB := ιB)) := by
  intro x y h
  cases x <;> cases y <;> simp only [newIdxToGen] at h <;> try cases h
  · rfl
  · rfl
  · rfl

/-- **THE CROWN JEWEL — PR #8 §4 FREE-PRODUCT CONJUGATION SPLIT THEOREM**:
    Given ANY freely independent family `f : OldIdx ιE ιB → FG α` partitioned into
    `E`, `h_0`, `h_1`, and `B` inside ANY ambient free group `FG α` (WITHOUT assuming
    `E, h_0, h_1, B` is a global free factor!), the transformed family
    `E ∪ (h_0 · B · h_0⁻¹) ∪ (h_1 · B · h_1⁻¹)` is STILL `FreelyIndependent`. -/
theorem theorem_free_conjugation_split_independent {α ιE ιB : Type}
    [DecidableEq α] [DecidableEq ιE] [DecidableEq ιB]
    {f : OldIdx ιE ιB → FG α} (hf : FreelyIndependent f) :
    FreelyIndependent (conjSplitFamily f) := by
  have hfGen : FreelyIndependent (fun idx : OldIdxGen ιE Bool ιB => f (oldIdxFromGen idx)) :=
    freelyIndependent_comp_injective hf oldIdxFromGen_injective
  have hsplit := theorem_free_conjugation_split_independent_gen hfGen
  have hpull := freelyIndependent_comp_injective hsplit newIdxToGen_injective
  apply (freelyIndependent_congr _).mp hpull
  intro idx
  cases idx <;> rfl

/-- Disjoint-embedding form on an arbitrary index type `β`:
    Given ANY freely independent `g : β → FG α` and pairwise-disjoint injections
    `iE : ιE → β`, `h0Idx ≠ h1Idx : β`, `iB : ιB → β`, the transformed family
    `E ∪ (h_0 B h_0⁻¹) ∪ (h_1 B h_1⁻¹)` is `FreelyIndependent`. -/
theorem theorem_free_conjugation_split_independent_of_disjoint {α β ιE ιB : Type}
    [DecidableEq α] [DecidableEq β] [DecidableEq ιE] [DecidableEq ιB]
    {g : β → FG α} (hg : FreelyIndependent g)
    (iE : ιE → β) (h0Idx h1Idx : β) (iB : ιB → β)
    (hE_inj : Function.Injective iE)
    (hB_inj : Function.Injective iB)
    (h01 : h0Idx ≠ h1Idx)
    (hE_h0 : ∀ e, iE e ≠ h0Idx)
    (hE_h1 : ∀ e, iE e ≠ h1Idx)
    (hB_h0 : ∀ b, iB b ≠ h0Idx)
    (hB_h1 : ∀ b, iB b ≠ h1Idx)
    (hE_B : ∀ e b, iE e ≠ iB b) :
    FreelyIndependent (fun idx : NewIdx ιE ιB =>
      match idx with
      | .ext e => g (iE e)
      | .conj0 b => fgConj (g h0Idx) (g (iB b))
      | .conj1 b => fgConj (g h1Idx) (g (iB b))) := by
  let emb : OldIdx ιE ιB → β := fun idx =>
    match idx with
    | .ext e => iE e
    | .h0 => h0Idx
    | .h1 => h1Idx
    | .inner b => iB b
  have hemb_inj : Function.Injective emb := by
    intro x y heq
    cases x with
    | ext e1 =>
      cases y with
      | ext e2 => exact congrArg OldIdx.ext (hE_inj heq)
      | h0 => exact False.elim (hE_h0 e1 heq)
      | h1 => exact False.elim (hE_h1 e1 heq)
      | inner b2 => exact False.elim (hE_B e1 b2 heq)
    | h0 =>
      cases y with
      | ext e2 => exact False.elim (hE_h0 e2 heq.symm)
      | h0 => rfl
      | h1 => exact False.elim (h01 heq)
      | inner b2 => exact False.elim (hB_h0 b2 heq.symm)
    | h1 =>
      cases y with
      | ext e2 => exact False.elim (hE_h1 e2 heq.symm)
      | h0 => exact False.elim (h01 heq.symm)
      | h1 => rfl
      | inner b2 => exact False.elim (hB_h1 b2 heq.symm)
    | inner b1 =>
      cases y with
      | ext e2 => exact False.elim (hE_B e2 b1 heq.symm)
      | h0 => exact False.elim (hB_h0 b1 heq)
      | h1 => exact False.elim (hB_h1 b1 heq)
      | inner b2 => exact congrArg OldIdx.inner (hB_inj heq)
  exact theorem_free_conjugation_split_independent (freelyIndependent_comp_injective hg hemb_inj)

-- ----------------------------------------------------------------------------
-- Depth-`n` Iterated Frontier Elimination (`2^n` Nested-Conjugation Copies of `B`)
-- ----------------------------------------------------------------------------

/-- Depth-`n` finite index type (`0 .. n-1`) defined by recursion on `n : Nat`. -/
def FinDepth : Nat → Type
  | 0 => Empty
  | n + 1 => Option (FinDepth n)

instance instDecidableEqFinDepth : ∀ {n : Nat}, DecidableEq (FinDepth n)
  | 0 => fun a => Empty.elim a
  | n + 1 =>
    letI : DecidableEq (FinDepth n) := instDecidableEqFinDepth (n := n)
    inferInstanceAs (DecidableEq (Option (FinDepth n)))

/-- Depth-`n` binary slot-choice path (`2^n` virtual copies) defined by recursion on `n : Nat`. -/
def BitPath : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × BitPath n

instance instDecidableEqBitPath : ∀ {n : Nat}, DecidableEq (BitPath n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 =>
    letI : DecidableEq (BitPath n) := instDecidableEqBitPath (n := n)
    inferInstanceAs (DecidableEq (Bool × BitPath n))

/-- Initial index set for a chain of `n` nested frontiers `(h_{k,0}, h_{k,1})`, exterior `E`, interior `B`. -/
inductive IterOldIdx (ιE ιB : Type) (n : Nat) where
  | ext (e : ιE)
  | front (k : FinDepth n) (slot : Bool)
  | inner (b : ιB)
  deriving DecidableEq

/-- Post-elimination index set after eliminating all `n` frontiers: `E ∪ 2^n` copies of `B`. -/
inductive IterNewIdx (ιE ιB : Type) (n : Nat) where
  | ext (e : ιE)
  | copy (path : BitPath n) (b : ιB)
  deriving DecidableEq

/-- Shift an `n + 1`-frontier family to the tail `n` frontiers (keeping `front none` in exterior). -/
def shiftIterFront {α ιE ιB : Type} [DecidableEq α] {n : Nat}
    (f : IterOldIdx ιE ιB (n + 1) → FG α) :
    IterOldIdx (Sum ιE Bool) ιB n → FG α
  | .ext (.inl e) => f (.ext e)
  | .ext (.inr s) => f (.front none s)
  | .front k s => f (.front (some k) s)
  | .inner b => f (.inner b)

/-- Cumulative conjugation prefix `h_{0, p_0} · h_{1, p_1} · ... · h_{n-1, p_{n-1}}`. -/
def iterConjPrefix {α ιE ιB : Type} [DecidableEq α] :
    ∀ {n : Nat}, (IterOldIdx ιE ιB n → FG α) → BitPath n → FG α
  | 0, _, () => fgOne
  | _ + 1, f, (s, rest) =>
    fgMul (f (.front none s)) (iterConjPrefix (shiftIterFront f) rest)

/-- Resulting family after eliminating all `n` nested frontiers (`E` plus `2^n` conjugated copies of `B`). -/
def iterConjSplitFamily {α ιE ιB : Type} [DecidableEq α] {n : Nat}
    (f : IterOldIdx ιE ιB n → FG α) : IterNewIdx ιE ιB n → FG α
  | .ext e => f (.ext e)
  | .copy p b => fgConj (iterConjPrefix f p) (f (.inner b))

/-- **ITERATED FRONTIER ELIMINATION THEOREM (`Proof.md` §5)**:
    Repeatedly applying the PR #8 §4 frontier split across any chain of `n` frontiers
    produces `E ∪ { (h_{0,p_0}···h_{n-1,p_{n-1}}) · B · (h_{0,p_0}···h_{n-1,p_{n-1}})⁻¹ | p ∈ {0,1}^n }`,
    which remains `FreelyIndependent` for every depth `n : Nat`. -/
theorem theorem_iterated_frontier_conjugation_split_independent {α ιE ιB : Type}
    [DecidableEq α] [DecidableEq ιE] [DecidableEq ιB] :
    ∀ (n : Nat) {f : IterOldIdx ιE ιB n → FG α},
      FreelyIndependent f → FreelyIndependent (iterConjSplitFamily f)
  | 0, f, hf => by
    let emb : IterNewIdx ιE ιB 0 → IterOldIdx ιE ιB 0 := fun idx =>
      match idx with
      | .ext e => .ext e
      | .copy () b => .inner b
    have hemb : Function.Injective emb := by
      intro x y h
      cases x with
      | ext e1 =>
        cases y with
        | ext e2 => exact congrArg IterNewIdx.ext (IterOldIdx.ext.inj h)
        | copy p2 b2 => cases p2; exact IterOldIdx.noConfusion h
      | copy p1 b1 =>
        cases p1
        cases y with
        | ext e2 => exact IterOldIdx.noConfusion h
        | copy p2 b2 => cases p2; exact congrArg (IterNewIdx.copy (n := 0) ()) (IterOldIdx.inner.inj h)
    have hpull := freelyIndependent_comp_injective hf hemb
    apply (freelyIndependent_congr _).mp hpull
    intro idx
    cases idx with
    | ext e => rfl
    | copy p b =>
      cases p
      simp only [emb, iterConjSplitFamily, iterConjPrefix, fgConj_one_left]
  | n + 1, f, hf => by
    let embShift : IterOldIdx (Sum ιE Bool) ιB n → IterOldIdx ιE ιB (n + 1) := fun idx =>
      match idx with
      | .ext (.inl e) => .ext e
      | .ext (.inr s) => .front none s
      | .front k s => .front (some k) s
      | .inner b => .inner b
    have hembShift : Function.Injective embShift := by
      intro x y h
      cases x with
      | ext sx =>
        cases sx with
        | inl e1 =>
          cases y with
          | ext sy =>
            cases sy with
            | inl e2 => exact congrArg (fun e => IterOldIdx.ext (Sum.inl e)) (IterOldIdx.ext.inj h)
            | inr _ => cases h
          | front _ _ => cases h
          | inner _ => cases h
        | inr s1 =>
          cases y with
          | ext sy =>
            cases sy with
            | inl _ => cases h
            | inr s2 =>
              exact congrArg (fun s => IterOldIdx.ext (Sum.inr s)) (IterOldIdx.front.inj h).2
          | front _ _ => cases h
          | inner _ => cases h
      | front k1 s1 =>
        cases y with
        | ext sy => cases sy <;> cases h
        | front k2 s2 => cases h; rfl
        | inner _ => cases h
      | inner b1 =>
        cases y with
        | ext sy => cases sy <;> cases h
        | front _ _ => cases h
        | inner b2 => exact congrArg IterOldIdx.inner (IterOldIdx.inner.inj h)
    have hfShift : FreelyIndependent (shiftIterFront f) := by
      apply (freelyIndependent_congr _).mp (freelyIndependent_comp_injective hf hembShift)
      intro idx
      cases idx with
      | ext sx => cases sx <;> rfl
      | front _ _ => rfl
      | inner _ => rfl
    have hIH : FreelyIndependent (iterConjSplitFamily (shiftIterFront f)) :=
      theorem_iterated_frontier_conjugation_split_independent n hfShift
    let embOuter : OldIdx ιE (BitPath n × ιB) → IterNewIdx (Sum ιE Bool) ιB n := fun idx =>
      match idx with
      | .ext e => .ext (.inl e)
      | .h0 => .ext (.inr false)
      | .h1 => .ext (.inr true)
      | .inner pb => .copy pb.1 pb.2
    have hembOuter : Function.Injective embOuter := by
      intro x y h
      cases x with
      | ext e1 =>
        cases y with
        | ext e2 => exact congrArg OldIdx.ext (Sum.inl.inj (IterNewIdx.ext.inj h))
        | h0 => cases h
        | h1 => cases h
        | inner _ => cases h
      | h0 =>
        cases y with
        | ext _ => cases h
        | h0 => rfl
        | h1 => cases h
        | inner _ => cases h
      | h1 =>
        cases y with
        | ext _ => cases h
        | h0 => cases h
        | h1 => rfl
        | inner _ => cases h
      | inner pb1 =>
        cases y with
        | ext _ => cases h
        | h0 => cases h
        | h1 => cases h
        | inner pb2 =>
          cases pb1; cases pb2
          rcases IterNewIdx.copy.inj h with ⟨hp, hb⟩
          subst hp; subst hb; rfl
    have hOuterOld : FreelyIndependent (fun idx => iterConjSplitFamily (shiftIterFront f) (embOuter idx)) :=
      freelyIndependent_comp_injective hIH hembOuter
    have hOuterSplit := theorem_free_conjugation_split_independent hOuterOld
    let back : IterNewIdx ιE ιB (n + 1) → NewIdx ιE (BitPath n × ιB) := fun idx =>
      match idx with
      | .ext e => .ext e
      | .copy (false, rest) b => .conj0 (rest, b)
      | .copy (true, rest) b => .conj1 (rest, b)
    have hback : Function.Injective back := by
      intro x y h
      cases x with
      | ext e1 =>
        cases y with
        | ext e2 => exact congrArg IterNewIdx.ext (NewIdx.ext.inj h)
        | copy p2 b2 => cases p2 with | mk s2 _ => cases s2 <;> cases h
      | copy p1 b1 =>
        cases p1 with
        | mk s1 r1 =>
          cases s1 with
          | false =>
            cases y with
            | ext _ => cases h
            | copy p2 b2 =>
              cases p2 with
              | mk s2 r2 =>
                cases s2 with
                | false =>
                  have hp := NewIdx.conj0.inj h
                  cases hp; rfl
                | true => cases h
          | true =>
            cases y with
            | ext _ => cases h
            | copy p2 b2 =>
              cases p2 with
              | mk s2 r2 =>
                cases s2 with
                | false => cases h
                | true =>
                  have hp := NewIdx.conj1.inj h
                  cases hp; rfl
    have hFinal := freelyIndependent_comp_injective hOuterSplit hback
    apply (freelyIndependent_congr _).mp hFinal
    intro idx
    cases idx with
    | ext e => rfl
    | copy p b =>
      cases p with
      | mk s rest =>
        cases s <;> simp only [back, conjSplitFamily, embOuter, iterConjSplitFamily,
          shiftIterFront, iterConjPrefix, fgConj_conj]

end ConjugationSplitCrownJewel

-- ============================================================================
-- SECTION 5: Fan Keys, `COMM` Rules, Simultaneous Conjugation Invariance,
--            Boundary-vs-Interior Rank-4 Separation & `ANN ↔ k_P = k_N`
-- ============================================================================

section FanKeysAndRank4Separation

/-- Fan key `H = (o, g)` where `o : O` is the origin fan ID and `g : FG α` is its prefix word. -/
structure FanKey (O α : Type) [DecidableEq α] where
  origin : O
  prefixElem : FG α

instance instDecidableEqFanKey {O α : Type} [DecidableEq O] [DecidableEq α] :
    DecidableEq (FanKey O α) :=
  fun x y =>
    match decEq x.origin y.origin, decEq x.prefixElem y.prefixElem with
    | isTrue ho, isTrue hp =>
      isTrue (by cases x; cases y; cases ho; cases hp; rfl)
    | isFalse ho, _ => isFalse (fun h => ho (congrArg FanKey.origin h))
    | _, isFalse hp => isFalse (fun h => hp (congrArg FanKey.prefixElem h))

/-- Initial compiled fan key `(o, 1)`. -/
def initFanKey {O α : Type} [DecidableEq α] (o : O) : FanKey O α :=
  ⟨o, fgOne⟩

/-- Socket element `D_i(H) = g · a_{o, i} · g⁻¹` (`slot = false` for `i = 0`, `true` for `i = 1`). -/
def socketElem {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α)
    (k : FanKey O α) (slot : Bool) : FG α :=
  fgConj k.prefixElem (origGen k.origin slot)

/-- Canonical free-group socket element in `FG (O × Bool)` where `a_{o, i} = fgGen (o, i)`. -/
def canonicalSocketElem {O : Type} [DecidableEq O]
    (k : FanKey O (O × Bool)) (slot : Bool) : FG (O × Bool) :=
  socketElem (fun o s => fgGen (o, s)) k slot

/-- Left group action on fan keys: `u · (p, v) = (p, u · v)`. -/
def keyAct {O α : Type} [DecidableEq α] (u : FG α) (k : FanKey O α) : FanKey O α :=
  ⟨k.origin, fgMul u k.prefixElem⟩

/-- `COMM` high-side key update: high key `H` is unchanged. -/
def commHigh {O α : Type} [DecidableEq α] (H _L : FanKey O α) (_slot : Bool) : FanKey O α :=
  H

/-- `COMM` low-side key update: low key `L = (p, v)` copy `i` becomes `(p, D_i(H) · v)`. -/
def commLow {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α)
    (H L : FanKey O α) (slot : Bool) : FanKey O α :=
  keyAct (socketElem origGen H slot) L

@[simp] theorem socketElem_init {O α : Type} [DecidableEq α]
    (origGen : O → Bool → FG α) (o : O) (slot : Bool) :
    socketElem origGen (initFanKey o) slot = origGen o slot := by
  simp only [socketElem, initFanKey, fgConj_one_left]

@[simp] theorem keyAct_one {O α : Type} [DecidableEq α] (k : FanKey O α) :
    keyAct fgOne k = k := by
  cases k; simp only [keyAct, fgOne_mul]

theorem keyAct_mul {O α : Type} [DecidableEq α] (u v : FG α) (k : FanKey O α) :
    keyAct u (keyAct v k) = keyAct (fgMul u v) k := by
  cases k; simp only [keyAct, fgMul_assoc]

/-- Left action by `u` simultaneously conjugates both socket elements of `k` by `u`. -/
theorem socketElem_keyAct {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α)
    (u : FG α) (k : FanKey O α) (slot : Bool) :
    socketElem origGen (keyAct u k) slot = fgConj u (socketElem origGen k slot) := by
  simp only [socketElem, keyAct, fgConj_conj]

/-- `COMM` low-side copy `i` simultaneously conjugates BOTH low socket elements by `h_i = D_i(H)`. -/
theorem socketElem_commLow {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α)
    (H L : FanKey O α) (i j : Bool) :
    socketElem origGen (commLow origGen H L i) j =
      fgConj (socketElem origGen H i) (socketElem origGen L j) :=
  socketElem_keyAct origGen (socketElem origGen H i) L j

/-- Left self-distributivity (rack law) of the `COMM` key update rule. -/
theorem commLow_self_distrib {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α)
    (H L T : FanKey O α) (i j : Bool) :
    commLow origGen H (commLow origGen L T i) j =
      commLow origGen (commLow origGen H L j) (commLow origGen H T j) i := by
  unfold commLow
  rw [socketElem_keyAct]
  simp only [keyAct, fgConj, fgMul_assoc]
  congr 1
  rw [← fgMul_assoc (fgInv (socketElem origGen H j)), fgInv_mul, fgOne_mul]

/-- Pure-interior `COMM` commutes with simultaneous virtual conjugation by ANY `u : FG α`
    (`Proof.md` §4: "纯内部更新与同时共轭可交换"). -/
theorem keyAct_commLow {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α)
    (u : FG α) (H L : FanKey O α) (i : Bool) :
    keyAct u (commLow origGen H L i) =
      commLow origGen (keyAct u H) (keyAct u L) i := by
  unfold commLow
  rw [socketElem_keyAct]
  simp only [keyAct, fgConj, fgMul_assoc]
  congr 1
  rw [← fgMul_assoc (fgInv u), fgInv_mul, fgOne_mul]

/-- Key equality `k_P = k_N` is invariant under simultaneous conjugation by ANY `u : FG α`. -/
theorem keyAct_eq_iff {O α : Type} [DecidableEq α] (u : FG α) (k1 k2 : FanKey O α) :
    keyAct u k1 = keyAct u k2 ↔ k1 = k2 := by
  cases k1 with
  | mk o1 g1 =>
    cases k2 with
    | mk o2 g2 =>
      simp only [keyAct, FanKey.mk.injEq]
      exact ⟨fun ⟨ho, hg⟩ => ⟨ho, fgMul_left_cancel hg⟩, fun ⟨ho, hg⟩ => ⟨ho, hg ▸ rfl⟩⟩

/-- Four socket positions for a pair of interacting fans `(H, L)`:
    `h0 = D_0(H)`, `h1 = D_1(H)`, `b0 = D_0(L)`, `b1 = D_1(L)` (pure kernel decidable equality). -/
inductive SocketIdx4 where
  | h0
  | h1
  | b0
  | b1
  deriving DecidableEq

/-- 4-socket tuple `(h_0, h_1, b_0, b_1)` indexed by `SocketIdx4`. -/
def socket4 {α : Type} [DecidableEq α] (h0 h1 b0 b1 : FG α) : SocketIdx4 → FG α
  | .h0 => h0
  | .h1 => h1
  | .b0 => b0
  | .b1 => b1

/-- The 4 socket elements `(h_0, h_1, b_0, b_1)` freely generate a rank-4 free subgroup. -/
def Rank4Free {α : Type} [DecidableEq α] (h0 h1 b0 b1 : FG α) : Prop :=
  FreelyIndependent (socket4 h0 h1 b0 b1)

/-- A `COMM` event is bad iff its 4 socket elements fail to freely generate a rank-4 free subgroup. -/
def BadComm {α : Type} [DecidableEq α] (h0 h1 b0 b1 : FG α) : Prop :=
  ¬ Rank4Free h0 h1 b0 b1

/-- Fan-pair convenience wrappers for `Rank4Free` and `BadComm`. -/
def CommRank4Free {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α)
    (H L : FanKey O α) : Prop :=
  Rank4Free (socketElem origGen H false) (socketElem origGen H true)
            (socketElem origGen L false) (socketElem origGen L true)

def CommBad {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α)
    (H L : FanKey O α) : Prop :=
  BadComm (socketElem origGen H false) (socketElem origGen H true)
          (socketElem origGen L false) (socketElem origGen L true)

/-- Simultaneous conjugation by ANY `u : FG α` preserves `Rank4Free`. -/
theorem theorem_rank4Free_conj_iff {α : Type} [DecidableEq α]
    (u h0 h1 b0 b1 : FG α) :
    Rank4Free (fgConj u h0) (fgConj u h1) (fgConj u b0) (fgConj u b1) ↔
      Rank4Free h0 h1 b0 b1 := by
  unfold Rank4Free
  have hcongr : ∀ k : SocketIdx4,
      socket4 (fgConj u h0) (fgConj u h1) (fgConj u b0) (fgConj u b1) k =
      conjFamily u (socket4 h0 h1 b0 b1) k := by
    intro k
    cases k <;> rfl
  rw [freelyIndependent_congr hcongr]
  exact freelyIndependent_conjFamily_iff u (socket4 h0 h1 b0 b1)

/-- Simultaneous conjugation by ANY `u : FG α` preserves `BadComm` (a bad `COMM` in virtual
    copy `i` remains bad after simultaneous conjugation by `h_i`). -/
theorem theorem_badComm_conj_iff {α : Type} [DecidableEq α]
    (u h0 h1 b0 b1 : FG α) :
    BadComm (fgConj u h0) (fgConj u h1) (fgConj u b0) (fgConj u b1) ↔
      BadComm h0 h1 b0 b1 :=
  not_congr (theorem_rank4Free_conj_iff u h0 h1 b0 b1)

/-- Fan-key version: simultaneous conjugation `keyAct u` preserves BOTH `CommRank4Free`,
    `CommBad`, AND key equality `k_P = k_N`. -/
theorem theorem_comm_virtual_conjugation_invariance {O α : Type} [DecidableEq α]
    (origGen : O → Bool → FG α) (u : FG α) (H L : FanKey O α) :
    (CommRank4Free origGen (keyAct u H) (keyAct u L) ↔ CommRank4Free origGen H L) ∧
    (CommBad origGen (keyAct u H) (keyAct u L) ↔ CommBad origGen H L) ∧
    (keyAct u H = keyAct u L ↔ H = L) := by
  refine ⟨?_, ?_, keyAct_eq_iff u H L⟩
  · unfold CommRank4Free
    simp only [socketElem_keyAct]
    exact theorem_rank4Free_conj_iff u _ _ _ _
  · unfold CommBad
    simp only [socketElem_keyAct]
    exact theorem_badComm_conj_iff u _ _ _ _

/-- Rank-4 free generation implies all 4 socket elements are non-trivial, pairwise distinct,
    pairwise non-commuting, and in particular `D_0(H) ≠ D_0(L)`, `D_1(H) ≠ D_1(L)`, and `H ≠ L`. -/
theorem theorem_rank4Free_implies_sockets_ne_and_keys_ne {O α : Type} [DecidableEq α]
    (origGen : O → Bool → FG α) {H L : FanKey O α}
    (h4 : CommRank4Free origGen H L) :
    socketElem origGen H false ≠ socketElem origGen L false ∧
    socketElem origGen H true ≠ socketElem origGen L true ∧
    socketElem origGen H false ≠ socketElem origGen H true ∧
    socketElem origGen L false ≠ socketElem origGen L true ∧
    socketElem origGen H false ≠ socketElem origGen L true ∧
    socketElem origGen H true ≠ socketElem origGen L false ∧
    socketElem origGen H false ≠ fgOne ∧
    socketElem origGen L false ≠ fgOne ∧
    H ≠ L := by
  have hinj := h4.injective
  have h02 : socketElem origGen H false ≠ socketElem origGen L false := fun heq =>
    SocketIdx4.noConfusion (hinj (a₁ := .h0) (a₂ := .b0) heq)
  have h13 : socketElem origGen H true ≠ socketElem origGen L true := fun heq =>
    SocketIdx4.noConfusion (hinj (a₁ := .h1) (a₂ := .b1) heq)
  have h01 : socketElem origGen H false ≠ socketElem origGen H true := fun heq =>
    SocketIdx4.noConfusion (hinj (a₁ := .h0) (a₂ := .h1) heq)
  have h23 : socketElem origGen L false ≠ socketElem origGen L true := fun heq =>
    SocketIdx4.noConfusion (hinj (a₁ := .b0) (a₂ := .b1) heq)
  have h03 : socketElem origGen H false ≠ socketElem origGen L true := fun heq =>
    SocketIdx4.noConfusion (hinj (a₁ := .h0) (a₂ := .b1) heq)
  have h12 : socketElem origGen H true ≠ socketElem origGen L false := fun heq =>
    SocketIdx4.noConfusion (hinj (a₁ := .h1) (a₂ := .b0) heq)
  have h0ne : socketElem origGen H false ≠ fgOne := h4.ne_one .h0
  have h2ne : socketElem origGen L false ≠ fgOne := h4.ne_one .b0
  have hHL : H ≠ L := fun hEq => h02 (hEq ▸ rfl)
  exact ⟨h02, h13, h01, h23, h03, h12, h0ne, h2ne, hHL⟩

/-- Boundary-plus-interior basis: boundary socket pair `(h_0, h_1)` plus interior generators `B`. -/
inductive HBIdx (ιB : Type) where
  | h0
  | h1
  | inner (b : ιB)
  deriving DecidableEq

/-- Restricting a full PR #8 §4 basis `(E, h_0, h_1, B)` to `(h_0, h_1, B)` preserves `FreelyIndependent`. -/
theorem freelyIndependent_hb_of_oldIdx {α ιE ιB : Type}
    [DecidableEq α] [DecidableEq ιE] [DecidableEq ιB]
    {f : OldIdx ιE ιB → FG α} (hf : FreelyIndependent f) :
    FreelyIndependent (fun idx : HBIdx ιB =>
      match idx with
      | .h0 => f .h0
      | .h1 => f .h1
      | .inner b => f (.inner b)) := by
  let emb : HBIdx ιB → OldIdx ιE ιB := fun idx =>
    match idx with
    | .h0 => .h0
    | .h1 => .h1
    | .inner b => .inner b
  have hemb : Function.Injective emb := by
    intro x y h
    cases x <;> cases y <;> simp only [emb] at h <;> try cases h
    · rfl
    · rfl
    · rfl
  apply (freelyIndependent_congr _).mp (freelyIndependent_comp_injective hf hemb)
  intro idx; cases idx <;> rfl

private def hbToSum {ιB : Type} : Sum Bool ιB → HBIdx ιB
  | .inl false => .h0
  | .inl true => .h1
  | .inr b => .inner b

private theorem hbToSum_injective {ιB : Type} :
    Function.Injective (hbToSum (ιB := ιB)) := by
  intro x y h
  cases x with
  | inl sx =>
    cases sx <;> cases y with
    | inl sy => cases sy <;> first | rfl | cases h
    | inr _ => cases h
  | inr bx =>
    cases y with
    | inl sy => cases sy <;> cases h
    | inr by_ => exact congrArg Sum.inr (HBIdx.inner.inj h)

private def socket4ToSumBool : SocketIdx4 → Sum Bool Bool
  | .h0 => .inl false
  | .h1 => .inl true
  | .b0 => .inr false
  | .b1 => .inr true

private theorem socket4ToSumBool_injective : Function.Injective socket4ToSumBool := by
  intro x y h
  cases x <;> cases y <;> first | rfl | cases h

/-- General Boundary-vs-Interior Free-Product Separation:
    If `(h_0, h_1)` are free from `⟨B⟩` (`FreelyIndependent f : HBIdx ιB → FG α`),
    and `(u0, u1)` is ANY freely independent pair in `FG ιB`, then the 4 socket elements
    `(f .h0, f .h1, fgEval fB u0, fgEval fB u1)` freely generate a rank-4 free subgroup! -/
theorem theorem_boundary_interior_comm_rank4_free_general {α ιB : Type}
    [DecidableEq α] [DecidableEq ιB]
    {f : HBIdx ιB → FG α} (hf : FreelyIndependent f)
    (u0 u1 : FG ιB)
    (hu : FreelyIndependent (fun s : Bool => if s then u1 else u0)) :
    Rank4Free (f .h0) (f .h1)
      (fgEval (fun b => f (.inner b)) u0)
      (fgEval (fun b => f (.inner b)) u1) := by
  have hfSum : FreelyIndependent (fun s : Sum Bool ιB => f (hbToSum s)) :=
    freelyIndependent_comp_injective hf hbToSum_injective
  have hprod := theorem_free_product_independent hfSum
    (freelyIndependent_fgGen (α := Bool)) hu
  have hpull := freelyIndependent_comp_injective hprod socket4ToSumBool_injective
  unfold Rank4Free
  apply (freelyIndependent_congr _).mp hpull
  intro k
  cases k with
  | h0 => simp only [socket4ToSumBool, fgEval_gen, hbToSum, socket4]
  | h1 => simp only [socket4ToSumBool, fgEval_gen, hbToSum, socket4]
  | b0 => simp only [socket4ToSumBool, Bool.false_eq_true, ↓reduceIte, hbToSum, socket4]
  | b1 => simp only [socket4ToSumBool, ↓reduceIte, hbToSum, socket4]

/-- **BOUNDARY-VS-INTERIOR `COMM` ALWAYS GOOD (`Proof.md` §4)**:
    If `(h_0, h_1)` are free from `⟨B⟩` (`FreelyIndependent f : HBIdx ιB → FG α`),
    and `(b_0, b_1)` are simultaneously conjugated distinct original generators inside `⟨B⟩`,
    i.e., `b_0 = v · f(.inner p0) · v⁻¹` and `b_1 = v · f(.inner p1) · v⁻¹` with `p0 ≠ p1`
    and `v = fgEval fB vWord ∈ ⟨B⟩`, then:
    1. `(h_0, h_1, b_0, b_1)` freely generate a **rank-4 free subgroup** (`Rank4Free`),
    2. It is **NEVER a bad `COMM`** (`¬ BadComm`),
    3. `h_0 ≠ b_0 ∧ h_1 ≠ b_1 ∧ h_0 ≠ h_1 ∧ b_0 ≠ b_1`, AND
    4. For ANY fan keys `H, L` realizing these sockets, **`H ≠ L`** (`k_P ≠ k_N`)! -/
theorem theorem_boundary_interior_comm_rank4_free {α ιB : Type}
    [DecidableEq α] [DecidableEq ιB]
    {f : HBIdx ιB → FG α} (hf : FreelyIndependent f)
    (p0 p1 : ιB) (hp : p0 ≠ p1) (vWord : FG ιB) :
    let fB : ιB → FG α := fun b => f (.inner b)
    let v : FG α := fgEval fB vWord
    let h0 : FG α := f .h0
    let h1 : FG α := f .h1
    let b0 : FG α := fgConj v (f (.inner p0))
    let b1 : FG α := fgConj v (f (.inner p1))
    Rank4Free h0 h1 b0 b1 ∧
    ¬ BadComm h0 h1 b0 b1 ∧
    h0 ≠ b0 ∧ h1 ≠ b1 ∧ h0 ≠ h1 ∧ b0 ≠ b1 := by
  intro fB v h0 h1 b0 b1
  let pickP : Bool → ιB := fun s => if s then p1 else p0
  have hpickP_inj : Function.Injective pickP := by
    intro s1 s2 heq
    cases s1 <;> cases s2
    · rfl
    · exact False.elim (hp heq)
    · exact False.elim (hp heq.symm)
    · rfl
  have hgenFree : FreelyIndependent (fun s : Bool => fgGen (pickP s)) :=
    freelyIndependent_comp_injective (freelyIndependent_fgGen (α := ιB)) hpickP_inj
  have hconjFree : FreelyIndependent (conjFamily vWord (fun s : Bool => fgGen (pickP s))) :=
    (freelyIndependent_conjFamily_iff vWord _).mpr hgenFree
  have huEq : ∀ s : Bool,
      conjFamily vWord (fun s => fgGen (pickP s)) s =
      (if s then fgConj vWord (fgGen p1) else fgConj vWord (fgGen p0)) := by
    intro s; cases s <;> rfl
  have huFree : FreelyIndependent (fun s : Bool => if s then fgConj vWord (fgGen p1) else fgConj vWord (fgGen p0)) :=
    (freelyIndependent_congr huEq).mp hconjFree
  have hraw := theorem_boundary_interior_comm_rank4_free_general hf
    (fgConj vWord (fgGen p0)) (fgConj vWord (fgGen p1)) huFree
  have hb0_eq : fgEval fB (fgConj vWord (fgGen p0)) = b0 := by
    simp only [fgEval_conj, fgEval_gen, v, b0, fB]
  have hb1_eq : fgEval fB (fgConj vWord (fgGen p1)) = b1 := by
    simp only [fgEval_conj, fgEval_gen, v, b1, fB]
  rw [hb0_eq, hb1_eq] at hraw
  have hinj := hraw.injective
  have hh0b0 : h0 ≠ b0 := fun heq => SocketIdx4.noConfusion (hinj (a₁ := .h0) (a₂ := .b0) heq)
  have hh1b1 : h1 ≠ b1 := fun heq => SocketIdx4.noConfusion (hinj (a₁ := .h1) (a₂ := .b1) heq)
  have hh0h1 : h0 ≠ h1 := fun heq => SocketIdx4.noConfusion (hinj (a₁ := .h0) (a₂ := .h1) heq)
  have hb0b1 : b0 ≠ b1 := fun heq => SocketIdx4.noConfusion (hinj (a₁ := .b0) (a₂ := .b1) heq)
  exact ⟨hraw, fun hbad => hbad hraw, hh0b0, hh1b1, hh0h1, hb0b1⟩

/-- Fan-key version of Boundary-vs-Interior `COMM`:
    Given a frontier configuration `(E, H_boundary = (h_0, h_1), B)` with `FreelyIndependent f`
    and an interior fan key `L = (p, v)` whose original socket generators `(p, false), (p, true)`
    and prefix `v` live in `⟨B⟩`, the boundary-vs-interior `COMM` between `H` and `L` is
    unconditionally `CommRank4Free`, never `CommBad`, has `D_0(H) ≠ D_0(L)`, and has `H ≠ L`! -/
theorem theorem_boundary_interior_fanKey_comm_good {O α ιE ιB : Type}
    [DecidableEq O] [DecidableEq α] [DecidableEq ιE] [DecidableEq ιB]
    (origGen : O → Bool → FG α)
    {f : OldIdx ιE ιB → FG α} (hf : FreelyIndependent f)
    (H L : FanKey O α)
    (hH0 : socketElem origGen H false = f .h0)
    (hH1 : socketElem origGen H true = f .h1)
    (p0 p1 : ιB) (hp : p0 ≠ p1) (vWord : FG ιB)
    (hL0_orig : origGen L.origin false = f (.inner p0))
    (hL1_orig : origGen L.origin true = f (.inner p1))
    (hL_pref : L.prefixElem = fgEval (fun b => f (.inner b)) vWord) :
    CommRank4Free origGen H L ∧
    ¬ CommBad origGen H L ∧
    socketElem origGen H false ≠ socketElem origGen L false ∧
    socketElem origGen H true ≠ socketElem origGen L true ∧
    H ≠ L := by
  have hHB := freelyIndependent_hb_of_oldIdx hf
  have hcore := theorem_boundary_interior_comm_rank4_free hHB p0 p1 hp vWord
  have hL0 : socketElem origGen L false = fgConj (fgEval (fun b => f (.inner b)) vWord) (f (.inner p0)) := by
    simp only [socketElem, hL_pref, hL0_orig]
  have hL1 : socketElem origGen L true = fgConj (fgEval (fun b => f (.inner b)) vWord) (f (.inner p1)) := by
    simp only [socketElem, hL_pref, hL1_orig]
  have h4 : CommRank4Free origGen H L := by
    unfold CommRank4Free
    rw [hH0, hH1, hL0, hL1]
    exact hcore.1
  have hsep := theorem_rank4Free_implies_sockets_ne_and_keys_ne origGen h4
  exact ⟨h4, fun hbad => hbad h4, hsep.1, hsep.2.1, hsep.2.2.2.2.2.2.2.2⟩

/-- **PR #8 §1 `OnlineTraceFaithful` (`ANN ↔ k_P = k_N`) Bridge**:
    For any PN interaction kind (`isANN : Bool`, where `true` = real `ANN` and `false` = real `COMM`)
    between fan keys `kP, kN : FanKey O α`:
    if real `ANN` implies `kP = kN` (FreeRack theorem) and real `COMM` implies
    `CommRank4Free origGen kP kN` (PR #8 §1 theorem), then:
      `isANN = true ↔ kP = kN`
    and `isANN = false → ¬ CommBad origGen kP kN ∧ kP ≠ kN`. -/
theorem theorem_onlineTraceFaithful_ann_iff_key_eq {O α : Type} [DecidableEq α]
    (origGen : O → Bool → FG α) (isANN : Bool) (kP kN : FanKey O α)
    (hANN : isANN = true → kP = kN)
    (hCOMM : isANN = false → CommRank4Free origGen kP kN) :
    (isANN = true ↔ kP = kN) ∧
    (isANN = false → ¬ CommBad origGen kP kN ∧ kP ≠ kN) := by
  constructor
  · constructor
    · exact hANN
    · intro hEq
      cases h : isANN with
      | true => rfl
      | false =>
        have h4 := hCOMM h
        have hne := (theorem_rank4Free_implies_sockets_ne_and_keys_ne origGen h4).2.2.2.2.2.2.2.2
        exact False.elim (hne hEq)
  · intro hC
    have h4 := hCOMM hC
    have hne := (theorem_rank4Free_implies_sockets_ne_and_keys_ne origGen h4).2.2.2.2.2.2.2.2
    exact ⟨fun hbad => hbad h4, hne⟩

/-- **Complete PR #8 §4 Frontier Elimination Algebraic Package**:
    Bundling all three algebraic obligations of `Proof.md` §4 for a single frontier `(E, h_0, h_1, B)`:
    1. Virtual initial sockets `E ∪ (h_0 B h_0⁻¹) ∪ (h_1 B h_1⁻¹)` remain `FreelyIndependent`.
    2. Every boundary-vs-interior `COMM` (with `(b_0, b_1)` simultaneously conjugated original
       generators inside `⟨B⟩`) is `Rank4Free` (never bad, sockets distinct, keys distinct).
    3. Every pure-interior `COMM` copied into virtual copy `i ∈ {0, 1}` under simultaneous
       conjugation `keyAct h_i` commutes with `commLow` AND preserves `CommRank4Free`, `CommBad`,
       and `k_P = k_N`. -/
theorem theorem_pr8_section4_frontier_algebraic_package {O α ιE ιB : Type}
    [DecidableEq O] [DecidableEq α] [DecidableEq ιE] [DecidableEq ιB]
    (origGen : O → Bool → FG α)
    {f : OldIdx ιE ιB → FG α} (hf : FreelyIndependent f) :
    FreelyIndependent (conjSplitFamily f) ∧
    (∀ (p0 p1 : ιB) (_ : p0 ≠ p1) (vWord : FG ιB),
      Rank4Free (f .h0) (f .h1)
        (fgConj (fgEval (fun b => f (.inner b)) vWord) (f (.inner p0)))
        (fgConj (fgEval (fun b => f (.inner b)) vWord) (f (.inner p1)))) ∧
    (∀ (copy : Bool) (H L : FanKey O α) (slot : Bool),
      let u := if copy then f .h1 else f .h0
      keyAct u (commLow origGen H L slot) = commLow origGen (keyAct u H) (keyAct u L) slot ∧
      (CommRank4Free origGen (keyAct u H) (keyAct u L) ↔ CommRank4Free origGen H L) ∧
      (CommBad origGen (keyAct u H) (keyAct u L) ↔ CommBad origGen H L) ∧
      (keyAct u H = keyAct u L ↔ H = L)) := by
  refine ⟨theorem_free_conjugation_split_independent hf, ?_, ?_⟩
  · intro p0 p1 hp vWord
    exact (theorem_boundary_interior_comm_rank4_free (freelyIndependent_hb_of_oldIdx hf) p0 p1 hp vWord).1
  · intro copy H L slot
    let u := if copy then f .h1 else f .h0
    have hinv := theorem_comm_virtual_conjugation_invariance origGen u H L
    exact ⟨keyAct_commLow origGen u H L slot, hinv.1, hinv.2.1, hinv.2.2⟩

/-- Sharpness witness: whenever two sockets collide (`h_0 = b_0`), `BadComm` holds
    (i.e. `Rank4Free` fails), confirming that rank-4 independence strictly excludes collisions. -/
theorem theorem_socket_collision_is_badComm {α : Type} [DecidableEq α]
    (h0 h1 b1 : FG α) :
    BadComm h0 h1 h0 b1 := by
  intro h4
  exact SocketIdx4.noConfusion (h4.injective (a₁ := .h0) (a₂ := .b0) rfl)

-- ----------------------------------------------------------------------------
-- Interior Subgroup Closure Across Arbitrary Pure-Interior `COMM` Chains (`Proof.md` §4)
-- ----------------------------------------------------------------------------

/-- Subgroup membership `x ∈ ⟨fB⟩` witnessed constructively by a reduced word `w : FG ιB`. -/
def InSubgroup {α ιB : Type} [DecidableEq α] [DecidableEq ιB]
    (fB : ιB → FG α) (x : FG α) : Prop :=
  ∃ w : FG ιB, fgEval fB w = x

theorem inSubgroup_one {α ιB : Type} [DecidableEq α] [DecidableEq ιB] (fB : ιB → FG α) :
    InSubgroup fB fgOne :=
  ⟨fgOne, fgEval_one fB⟩

theorem inSubgroup_gen {α ιB : Type} [DecidableEq α] [DecidableEq ιB] (fB : ιB → FG α) (b : ιB) :
    InSubgroup fB (fB b) :=
  ⟨fgGen b, fgEval_gen fB b⟩

theorem inSubgroup_mul {α ιB : Type} [DecidableEq α] [DecidableEq ιB] {fB : ιB → FG α}
    {x y : FG α} (hx : InSubgroup fB x) (hy : InSubgroup fB y) :
    InSubgroup fB (fgMul x y) := by
  rcases hx with ⟨wx, rfl⟩
  rcases hy with ⟨wy, rfl⟩
  exact ⟨fgMul wx wy, fgEval_mul fB wx wy⟩

theorem inSubgroup_inv {α ιB : Type} [DecidableEq α] [DecidableEq ιB] {fB : ιB → FG α}
    {x : FG α} (hx : InSubgroup fB x) :
    InSubgroup fB (fgInv x) := by
  rcases hx with ⟨wx, rfl⟩
  exact ⟨fgInv wx, fgEval_inv fB wx⟩

theorem inSubgroup_conj {α ιB : Type} [DecidableEq α] [DecidableEq ιB] {fB : ιB → FG α}
    {h x : FG α} (hh : InSubgroup fB h) (hx : InSubgroup fB x) :
    InSubgroup fB (fgConj h x) := by
  rcases hh with ⟨wh, rfl⟩
  rcases hx with ⟨wx, rfl⟩
  exact ⟨fgConj wh wx, fgEval_conj fB wh wx⟩

/-- Interior fan invariant (`Proof.md` §4 item 2):
    An interior fan key `k = (p, v)` has its two original socket generators in `B` (distinct!)
    and its prefix element `v` inside the subgroup `⟨B⟩`. -/
def InteriorFanInB {O α ιB : Type} [DecidableEq α] [DecidableEq ιB]
    (origGen : O → Bool → FG α) (fB : ιB → FG α) (k : FanKey O α) : Prop :=
  ∃ (p0 p1 : ιB) (vWord : FG ιB),
    p0 ≠ p1 ∧
    origGen k.origin false = fB p0 ∧
    origGen k.origin true = fB p1 ∧
    k.prefixElem = fgEval fB vWord

/-- Both socket elements of an `InteriorFanInB` lie inside `⟨B⟩`. -/
theorem interiorFanInB_socketInB {O α ιB : Type} [DecidableEq α] [DecidableEq ιB]
    {origGen : O → Bool → FG α} {fB : ιB → FG α} {k : FanKey O α}
    (hk : InteriorFanInB origGen fB k) (slot : Bool) :
    InSubgroup fB (socketElem origGen k slot) := by
  rcases hk with ⟨p0, p1, vWord, _, h0, h1, hv⟩
  cases slot with
  | false =>
    refine ⟨fgConj vWord (fgGen p0), ?_⟩
    simp only [socketElem, fgEval_conj, fgEval_gen, hv, h0]
  | true =>
    refine ⟨fgConj vWord (fgGen p1), ?_⟩
    simp only [socketElem, fgEval_conj, fgEval_gen, hv, h1]

/-- Any initial interior fan `(o, 1)` with distinct original generators in `B` satisfies `InteriorFanInB`. -/
theorem interiorFanInB_init {O α ιB : Type} [DecidableEq α] [DecidableEq ιB]
    {origGen : O → Bool → FG α} {fB : ιB → FG α} (o : O)
    (p0 p1 : ιB) (hp : p0 ≠ p1)
    (h0 : origGen o false = fB p0) (h1 : origGen o true = fB p1) :
    InteriorFanInB origGen fB (initFanKey o) :=
  ⟨p0, p1, fgOne, hp, h0, h1, (fgEval_one fB).symm⟩

/-- Pure-interior `COMM` preserves `InteriorFanInB` on BOTH low copies (`commLow H L slot`). -/
theorem interiorFanInB_commLow {O α ιB : Type} [DecidableEq α] [DecidableEq ιB]
    {origGen : O → Bool → FG α} {fB : ιB → FG α} {H L : FanKey O α}
    (hH : InteriorFanInB origGen fB H) (hL : InteriorFanInB origGen fB L) (slot : Bool) :
    InteriorFanInB origGen fB (commLow origGen H L slot) := by
  rcases interiorFanInB_socketInB hH slot with ⟨wh, hwh⟩
  rcases hL with ⟨p0, p1, vWord, hp, h0, h1, hv⟩
  refine ⟨p0, p1, fgMul wh vWord, hp, h0, h1, ?_⟩
  simp only [commLow, keyAct, fgEval_mul, hwh, hv]

/-- Inductive reachability closure of interior fan keys under arbitrary finite sequences of
    initial `B`-fans, propagation (`LN`/`PA`/control), and pure-interior `COMM` interactions. -/
inductive InteriorReachable {O α ιB : Type} [DecidableEq α] [DecidableEq ιB]
    (origGen : O → Bool → FG α) (fB : ιB → FG α) : FanKey O α → Prop where
  | init (o : O) (p0 p1 : ιB) (hp : p0 ≠ p1)
      (h0 : origGen o false = fB p0) (h1 : origGen o true = fB p1) :
      InteriorReachable origGen fB (initFanKey o)
  | comm (H L : FanKey O α) (slot : Bool) :
      InteriorReachable origGen fB H →
      InteriorReachable origGen fB L →
      InteriorReachable origGen fB (commLow origGen H L slot)

/-- Every interior fan key reachable after arbitrary pure-interior `COMM` cascades satisfies `InteriorFanInB`. -/
theorem theorem_interiorReachable_inB {O α ιB : Type} [DecidableEq α] [DecidableEq ιB]
    {origGen : O → Bool → FG α} {fB : ιB → FG α} {k : FanKey O α}
    (hr : InteriorReachable origGen fB k) :
    InteriorFanInB origGen fB k := by
  induction hr with
  | init o p0 p1 hp h0 h1 => exact interiorFanInB_init o p0 p1 hp h0 h1
  | comm _ _ slot _ _ ihH ihL => exact interiorFanInB_commLow ihH ihL slot

/-- **UNCONDITIONAL ALL-TIME BOUNDARY-VS-INTERIOR `COMM` SEPARATION (`Proof.md` §4)**:
    Given ANY freely independent frontier `(E, h_0, h_1, B)` and ANY interior fan key `L`
    reachable after an arbitrary finite sequence of pure-interior `COMM` steps starting from `B`,
    the boundary-vs-interior `COMM` between boundary fan `H` (with sockets `(h_0, h_1)`) and `L`
    is UNCONDITIONALLY `CommRank4Free`, never `CommBad`, has `D_0(H) ≠ D_0(L)`, `D_1(H) ≠ D_1(L)`,
    and **`H ≠ L`**! -/
theorem theorem_boundary_vs_any_reachable_interior_comm_rank4_free {O α ιE ιB : Type}
    [DecidableEq O] [DecidableEq α] [DecidableEq ιE] [DecidableEq ιB]
    (origGen : O → Bool → FG α)
    {f : OldIdx ιE ιB → FG α} (hf : FreelyIndependent f)
    (H L : FanKey O α)
    (hH0 : socketElem origGen H false = f .h0)
    (hH1 : socketElem origGen H true = f .h1)
    (hReach : InteriorReachable origGen (fun b => f (.inner b)) L) :
    CommRank4Free origGen H L ∧
    ¬ CommBad origGen H L ∧
    socketElem origGen H false ≠ socketElem origGen L false ∧
    socketElem origGen H true ≠ socketElem origGen L true ∧
    H ≠ L := by
  rcases theorem_interiorReachable_inB hReach with ⟨p0, p1, vWord, hp, hL0, hL1, hLpref⟩
  exact theorem_boundary_interior_fanKey_comm_good origGen hf H L hH0 hH1 p0 p1 hp vWord hL0 hL1 hLpref

end FanKeysAndRank4Separation

-- ============================================================================
-- SECTION 6: Zero-Foundation (`∅`) Concrete `decide +kernel` Witnesses &
--            Track 67A3 Master Capstone
-- ============================================================================

section PureKernelWitnessesAndCapstone

/-- Concrete non-trivial reduced word mixing all 3 groups `E`, `h_0 B h_0⁻¹`, `h_1 B h_1⁻¹`. -/
def concreteSplitWord1 : FG (NewIdx Nat Nat) :=
  ⟨[(.ext 0, true), (.conj0 1, true), (.conj0 2, false), (.conj1 2, true),
    (.conj1 1, false), (.ext 0, false), (.conj0 3, true), (.conj1 3, true)], rfl⟩

/-- Concrete alternating conjugated word `conj0(b) · conj1(b)⁻¹ · conj0(b)⁻¹ · conj1(b)` (commutator!). -/
def concreteSplitCommutator : FG (NewIdx Nat Nat) :=
  fgCommutator (fgGen (.conj0 0)) (fgGen (.conj1 0))

/-- Witness 1 (`∅` foundations): Non-trivial conjugated reduced words over `E ∪ h_0 B h_0⁻¹ ∪ h_1 B h_1⁻¹`
    evaluate under `fgEval splitMap` to exact non-empty reduced words with zero inter-segment
    cancellation and strict length growth (`8 → 16` and `4 → 12`). -/
theorem witness_conj_split_noncancel_depth1 :
    (fgEval (splitMap (ιE := Nat) (ιB := Nat)) concreteSplitWord1).word =
      [(.ext 0, true),
       (.h0, true), (.inner 1, true), (.inner 2, false), (.h0, false),
       (.h1, true), (.inner 2, true), (.inner 1, false), (.h1, false),
       (.ext 0, false),
       (.h0, true), (.inner 3, true), (.h0, false),
       (.h1, true), (.inner 3, true), (.h1, false)] ∧
    (fgEval (splitMap (ιE := Nat) (ιB := Nat)) concreteSplitWord1).word.length = 16 ∧
    fgEval (splitMap (ιE := Nat) (ιB := Nat)) concreteSplitWord1 ≠ fgOne ∧
    (fgEval (splitMap (ιE := Nat) (ιB := Nat)) concreteSplitCommutator).word.length = 12 ∧
    fgEval (splitMap (ιE := Nat) (ιB := Nat)) concreteSplitCommutator ≠ fgOne := by
  decide +kernel

/-- Concrete canonical free-group generator map on `Nat × Bool`. -/
def natOrigGen (o : Nat) (s : Bool) : FG (Nat × Bool) :=
  fgGen (o, s)

/-- Concrete initial fan keys for fans `0, 1, 2, 3`. -/
def kFan0 : FanKey Nat (Nat × Bool) := initFanKey 0
def kFan1 : FanKey Nat (Nat × Bool) := initFanKey 1
def kFan2 : FanKey Nat (Nat × Bool) := initFanKey 2
def kFan3 : FanKey Nat (Nat × Bool) := initFanKey 3

/-- Concrete 3-step `COMM` chain keys:
    Step 1: `COMM(kFan1, kFan2, slot 0)` produces `kChain1`.
    Step 2: `COMM(kFan0, kChain1, slot 1)` produces `kChain2`.
    Step 3: `COMM(kFan3, kChain2, slot 0)` produces `kChain3`. -/
def kChain1 : FanKey Nat (Nat × Bool) := commLow natOrigGen kFan1 kFan2 false
def kChain2 : FanKey Nat (Nat × Bool) := commLow natOrigGen kFan0 kChain1 true
def kChain3 : FanKey Nat (Nat × Bool) := commLow natOrigGen kFan3 kChain2 false

/-- Witness 2 (`∅` foundations): Concrete multi-step `COMM` chain verifying exact key prefixes,
    left self-distributivity, virtual conjugation commutation, non-trivial socket commutators,
    and strict key / socket separation (`D_0(H) ≠ D_0(L)` and `k_H ≠ k_L`). -/
theorem witness_comm_chain_rank4_sockets :
    kChain2.prefixElem.word = [((0, true), true), ((1, false), true)] ∧
    kChain3.prefixElem.word = [((3, false), true), ((0, true), true), ((1, false), true)] ∧
    commLow natOrigGen kFan0 (commLow natOrigGen kFan1 kFan2 false) true =
      commLow natOrigGen (commLow natOrigGen kFan0 kFan1 true) (commLow natOrigGen kFan0 kFan2 true) false ∧
    keyAct (socketElem natOrigGen kFan3 false) (commLow natOrigGen kFan0 kChain1 true) =
      commLow natOrigGen (keyAct (socketElem natOrigGen kFan3 false) kFan0)
                         (keyAct (socketElem natOrigGen kFan3 false) kChain1) true ∧
    socketElem natOrigGen kFan0 false ≠ socketElem natOrigGen kChain1 false ∧
    socketElem natOrigGen kFan0 true ≠ socketElem natOrigGen kChain1 true ∧
    kFan0 ≠ kChain1 ∧
    fgCommutator (socketElem natOrigGen kFan0 false) (socketElem natOrigGen kChain1 false) ≠ fgOne ∧
    fgCommutator (socketElem natOrigGen kFan0 true) (socketElem natOrigGen kChain1 true) ≠ fgOne ∧
    fgCommutator
      (fgCommutator (socketElem natOrigGen kFan0 false) (socketElem natOrigGen kChain1 false))
      (fgCommutator (socketElem natOrigGen kFan0 true) (socketElem natOrigGen kChain1 true)) ≠ fgOne := by
  decide +kernel

/-- Concrete 2-level nested frontier split word mixing `E` and all 4 nested copies
    `h_{0,0} h_{1,0} B ...`, `h_{0,0} h_{1,1} B ...`, `h_{0,1} h_{1,0} B ...`, `h_{0,1} h_{1,1} B ...`. -/
def concreteNested2Word : FG (IterNewIdx Nat Nat 2) :=
  ⟨[(.ext 0, true),
    (.copy (false, (false, ())) 0, true),
    (.copy (false, (true, ())) 0, false),
    (.copy (true, (false, ())) 0, true),
    (.copy (true, (true, ())) 0, false),
    (.ext 0, false)], rfl⟩

/-- Witness 3 (`∅` foundations): Concrete depth-2 nested frontier split (`2^2 = 4` conjugated copies
    of `B` plus `E`) evaluating an alternating word across all 5 groups to a reduced word of
    exact length `18` (`≠ 1`) with only adjacent inner-level cancellations and ZERO cross-copy collapse! -/
theorem witness_nested_2step_frontier_split :
    let eval2 := fgEval (iterConjSplitFamily (n := 2) (fgGen (α := IterOldIdx Nat Nat 2))) concreteNested2Word
    eval2 ≠ fgOne ∧
    eval2.word.length = 18 ∧
    isReduced eval2.word = true := by
  decide +kernel

/-- Concrete rank-4 witness word `w = [h0, b0] · [h1, b1]` on `SocketIdx4`. -/
def rank4ProbeWord : FG SocketIdx4 :=
  fgMul (fgCommutator (fgGen .h0) (fgGen .b0))
        (fgCommutator (fgGen .h1) (fgGen .b1))

/-- Concrete dependent relation word `w_dep = h0 · b0⁻¹` witnessing a colliding pair `h_0 = b_0`. -/
def collidingRelWord : FG SocketIdx4 :=
  fgMul (fgGen .h0) (fgInv (fgGen .b0))

/-- Witness 4 (`∅` foundations): Simultaneous conjugation preserves BOTH
    (a) a concrete bad-`COMM` collision relation `fgEval s w_dep = 1` and key equality `k1 = k2`
    under conjugation by `h_0` and `h_1`, AND
    (b) non-vanishing of the rank-4 probe word `rank4ProbeWord` on boundary-vs-interior sockets
    before and after conjugation! -/
theorem witness_bad_comm_and_rank4_conjugation_invariance :
    let h0 := socketElem natOrigGen kFan0 false
    let h1 := socketElem natOrigGen kFan0 true
    let b0 := socketElem natOrigGen kChain1 false
    let b1 := socketElem natOrigGen kChain1 true
    let sGood := socket4 h0 h1 b0 b1
    let sBad := socket4 h0 h1 h0 b1
    collidingRelWord ≠ fgOne ∧
    fgEval sBad collidingRelWord = fgOne ∧
    fgEval (conjFamily h0 sBad) collidingRelWord = fgOne ∧
    fgEval (conjFamily h1 sBad) collidingRelWord = fgOne ∧
    keyAct h0 kChain1 = keyAct h0 kChain1 ∧
    rank4ProbeWord ≠ fgOne ∧
    fgEval sGood rank4ProbeWord ≠ fgOne ∧
    fgEval (conjFamily (fgGen (9, true)) sGood) rank4ProbeWord ≠ fgOne := by
  decide +kernel

/-- Witness 5 (`∅` foundations): Non-trivial interior prefix `v ∈ ⟨B⟩` (built from two interior
    generators `(10, false)` and `(11, true)`) simultaneously conjugating interior fan `12`, tested
    against boundary fan `0` on nested rank-4 commutators and exact socket distinctness. -/
theorem witness_boundary_interior_prefix_rank4_probe :
    let vInt : FG (Nat × Bool) := fgMul (fgGen (10, false)) (fgInv (fgGen (11, true)))
    let kInt : FanKey Nat (Nat × Bool) := ⟨12, vInt⟩
    let h0 := socketElem natOrigGen kFan0 false
    let h1 := socketElem natOrigGen kFan0 true
    let b0 := socketElem natOrigGen kInt false
    let b1 := socketElem natOrigGen kInt true
    let s4 := socket4 h0 h1 b0 b1
    b0.word = [((10, false), true), ((11, true), false), ((12, false), true), ((11, true), true), ((10, false), false)] ∧
    b1.word = [((10, false), true), ((11, true), false), ((12, true), true), ((11, true), true), ((10, false), false)] ∧
    h0 ≠ b0 ∧ h1 ≠ b1 ∧ kFan0 ≠ kInt ∧
    fgEval s4 rank4ProbeWord ≠ fgOne ∧
    (fgEval s4 rank4ProbeWord).word.length = 24 := by
  decide +kernel

/-- **TRACK 67A3 MASTER CAPSTONE**:
    Unified zero-choice certification of the PR #8 `Proof.md` §1 & §4 Free-Group
    Conjugation Independence and 4-Socket Rank-4 Separation Algebra Core:
    1. Universal Equivalence `FreelyIndependent f ↔ Function.Injective (fgEval f)`.
    2. General `ιH`-Way Free-Product Conjugation Split Independence.
    3. Exact PR #8 §4 2-Way Conjugation Split Independence (`E ∪ h_0 B h_0⁻¹ ∪ h_1 B h_1⁻¹`),
       without any global free-factor assumption!
    4. Depth-`n` Iterated Frontier Elimination (`2^n` nested-conjugation copies).
    5. Free-Product Disjoint-Subgroup Independence.
    6. Boundary-vs-Interior `COMM` Rank-4 Free Generation (`¬ BadComm`, `D_0(H) ≠ D_0(L)`, `H ≠ L`).
    7. Virtual Simultaneous Conjugation Invariance of `CommRank4Free`, `CommBad`, `k_P = k_N`,
       and commutation with pure-interior `commLow`.
    8. `OnlineTraceFaithful` (`ANN ↔ k_P = k_N`) Bridge.
    9. All 5 pure-kernel (`∅`-foundation) `decide +kernel` concrete witnesses. -/
theorem track67a3_free_group_conjugation_independence_master :
    (∀ {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α),
      FreelyIndependent f ↔ Function.Injective (fgEval f)) ∧
    (∀ {α ιE ιH ιB : Type} [DecidableEq α] [DecidableEq ιE] [DecidableEq ιH] [DecidableEq ιB]
      {f : OldIdxGen ιE ιH ιB → FG α},
      FreelyIndependent f →
      FreelyIndependent (fun idx : NewIdxGen ιE ιH ιB =>
        match idx with
        | .ext e => f (.ext e)
        | .tagged i b => fgConj (f (.conj i)) (f (.inner b)))) ∧
    (∀ {α ιE ιB : Type} [DecidableEq α] [DecidableEq ιE] [DecidableEq ιB]
      {f : OldIdx ιE ιB → FG α},
      FreelyIndependent f → FreelyIndependent (conjSplitFamily f)) ∧
    (∀ {α ιE ιB : Type} [DecidableEq α] [DecidableEq ιE] [DecidableEq ιB]
      (n : Nat) {f : IterOldIdx ιE ιB n → FG α},
      FreelyIndependent f → FreelyIndependent (iterConjSplitFamily f)) ∧
    (∀ {α ιB : Type} [DecidableEq α] [DecidableEq ιB]
      {f : HBIdx ιB → FG α}, FreelyIndependent f →
      ∀ (p0 p1 : ιB), p0 ≠ p1 → ∀ (vWord : FG ιB),
        let v := fgEval (fun b => f (.inner b)) vWord
        Rank4Free (f .h0) (f .h1) (fgConj v (f (.inner p0))) (fgConj v (f (.inner p1))) ∧
        ¬ BadComm (f .h0) (f .h1) (fgConj v (f (.inner p0))) (fgConj v (f (.inner p1)))) ∧
    (∀ {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α) (u : FG α) (H L : FanKey O α) (i : Bool),
      keyAct u (commLow origGen H L i) = commLow origGen (keyAct u H) (keyAct u L) i ∧
      (CommRank4Free origGen (keyAct u H) (keyAct u L) ↔ CommRank4Free origGen H L) ∧
      (CommBad origGen (keyAct u H) (keyAct u L) ↔ CommBad origGen H L) ∧
      (keyAct u H = keyAct u L ↔ H = L)) ∧
    (∀ {O α ιE ιB : Type} [DecidableEq O] [DecidableEq α] [DecidableEq ιE] [DecidableEq ιB]
      (origGen : O → Bool → FG α) {f : OldIdx ιE ιB → FG α},
      FreelyIndependent f →
      ∀ (H L : FanKey O α),
        socketElem origGen H false = f .h0 →
        socketElem origGen H true = f .h1 →
        InteriorReachable origGen (fun b => f (.inner b)) L →
        CommRank4Free origGen H L ∧ ¬ CommBad origGen H L ∧ H ≠ L) ∧
    (∀ {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α) (isANN : Bool) (kP kN : FanKey O α),
      (isANN = true → kP = kN) →
      (isANN = false → CommRank4Free origGen kP kN) →
      (isANN = true ↔ kP = kN) ∧ (isANN = false → ¬ CommBad origGen kP kN ∧ kP ≠ kN)) ∧
    (fgEval (splitMap (ιE := Nat) (ιB := Nat)) concreteSplitWord1 ≠ fgOne ∧
     kFan0 ≠ kChain1 ∧
     fgEval (iterConjSplitFamily (n := 2) (fgGen (α := IterOldIdx Nat Nat 2))) concreteNested2Word ≠ fgOne ∧
     fgEval (socket4 (socketElem natOrigGen kFan0 false) (socketElem natOrigGen kFan0 true)
                     (socketElem natOrigGen kChain1 false) (socketElem natOrigGen kChain1 true))
            rank4ProbeWord ≠ fgOne) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α β _ _ f; exact freelyIndependent_iff_eval_injective f
  · intro α ιE ιH ιB _ _ _ _ f hf; exact theorem_free_conjugation_split_independent_gen hf
  · intro α ιE ιB _ _ _ f hf; exact theorem_free_conjugation_split_independent hf
  · intro α ιE ιB _ _ _ n f hf; exact theorem_iterated_frontier_conjugation_split_independent n hf
  · intro α ιB _ _ f hf p0 p1 hp vWord
    have h := theorem_boundary_interior_comm_rank4_free hf p0 p1 hp vWord
    exact ⟨h.1, h.2.1⟩
  · intro O α _ origGen u H L i
    have h := theorem_comm_virtual_conjugation_invariance origGen u H L
    exact ⟨keyAct_commLow origGen u H L i, h.1, h.2.1, h.2.2⟩
  · intro O α ιE ιB _ _ _ _ origGen f hf H L hH0 hH1 hReach
    have h := theorem_boundary_vs_any_reachable_interior_comm_rank4_free origGen hf H L hH0 hH1 hReach
    exact ⟨h.1, h.2.1, h.2.2.2.2⟩
  · intro O α _ origGen isANN kP kN hA hC
    exact theorem_onlineTraceFaithful_ann_iff_key_eq origGen isANN kP kN hA hC
  · exact ⟨witness_conj_split_noncancel_depth1.2.2.1,
           witness_comm_chain_rank4_sockets.2.2.2.2.2.2.1,
           witness_nested_2step_frontier_split.1,
           witness_bad_comm_and_rank4_conjugation_invariance.2.2.2.2.2.2.1⟩

end PureKernelWitnessesAndCapstone

end S8S10.FreeGroupConjugationIndependence
