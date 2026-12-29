/-!
# Sprint 68 — Track 68A1: `OpNet` Free-Group Key & Universal `ANN ⇒ k_P = k_N` + `OnlineTraceFaithful` Bridge
(`OpNetFreeGroupKeyRefBridge.lean`)

Standalone `Init`-only Lean `4.24.0` formalization (`0` non-`Init` imports, 100% constructive,
zero choice foundations across the entire module, zero placeholders) bridging:
  1. Concrete reduced-word free-group fan keys `FanKey` (`FG (Nat × Bool)`), socket elements
     `D_i(H) = g · a_{o,i} · g⁻¹`, `COMM` high/low socket-conjugation updates, and 4-socket
     rank-4 separation (`Rank4Free`, `CommRank4Free`, `checkDisjointOriginRank4`),
  2. Concrete 9-rule `RefStackNet`, Pure-`F+` Thompson-group `OpNet` (`BF` & `NB`), and
     `KeyedOpNet` with exact key erasure (`eraseKeys`) and universal 3-way lockstep bisimulation,
  3. Unconditional all-closed-UTLC, arbitrary-schedule, all-`9 / 9`-rule preservation of
     `HasConsistentKeyLineage` (PR #7 FreeRack pairing invariant directly on concrete `KeyedOpNet`),
     proving `theorem_all_closed_utlc_all_schedules_ann_implies_equal_f2_keys`,
  4. Exact reduction of `OnlineTraceFaithful` (`ANN ⇔ k_P = k_N` and 3-way oracle equality
     `pureFPlusOracle = refOracle = f2KeyOracle` plus key-driven online lockstep) to
     `AllCommRank4Free` (`theorem_rank4_comm_separation_implies_onlineTraceFaithful_on_opNet`),
  5. Pure-kernel (`∅`-foundation) `decide +kernel` multi-`COMM` & deep-prefix witnesses on
     `C2 C2`, `C2 C3`, `C2 C2 I`, `C2 C2 K`, `C2 C2 D`, and all-9-rule coverage, plus
     the Track 68A1 Master Capstone.
-/

namespace S8S10.OpNetFreeGroupKeyRefBridge

/-! ============================================================================
    SECTION 1 — Concrete Reduced-Word Free Group `FG α`, Fan Keys, `COMM` Laws,
                Free-Product Independence & Decidable Disjoint-Origin `Rank4Free`
    ============================================================================ -/

section FreeGroupAndKeys

def signedInv {α : Type} (l : α × Bool) : α × Bool := (l.1, !l.2)
@[simp] theorem signedInv_fst {α : Type} (l : α × Bool) : (signedInv l).1 = l.1 := rfl
@[simp] theorem signedInv_signedInv {α : Type} (l : α × Bool) : signedInv (signedInv l) = l := by
  cases l with | mk _ p => cases p <;> rfl
theorem signedInv_eq_iff {α : Type} (a b : α × Bool) : a = signedInv b ↔ signedInv a = b :=
  ⟨fun h => by rw [h, signedInv_signedInv], fun h => by rw [← h, signedInv_signedInv]⟩

def isCancelPair {α : Type} [DecidableEq α] (a b : α × Bool) : Bool :=
  match decEq a (signedInv b) with | isTrue _ => true | isFalse _ => false

theorem isCancelPair_eq_true_iff {α : Type} [DecidableEq α] (a b : α × Bool) :
    isCancelPair a b = true ↔ a = signedInv b := by
  unfold isCancelPair; cases decEq a (signedInv b) with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun c => Bool.noConfusion c, fun e => False.elim (h e)⟩

theorem isCancelPair_eq_false_iff {α : Type} [DecidableEq α] (a b : α × Bool) :
    isCancelPair a b = false ↔ a ≠ signedInv b := by
  unfold isCancelPair; cases decEq a (signedInv b) with
  | isTrue h => exact ⟨fun c => Bool.noConfusion c, fun n => False.elim (n h)⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

theorem isCancelPair_rev_false {α : Type} [DecidableEq α] {a b : α × Bool}
    (h : isCancelPair a b = false) : isCancelPair (signedInv b) (signedInv a) = false :=
  (isCancelPair_eq_false_iff _ _).mpr fun heq =>
    (isCancelPair_eq_false_iff a b).mp h (by rw [signedInv_signedInv] at heq; exact heq.symm)

def isReduced {α : Type} [DecidableEq α] : List (α × Bool) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (!isCancelPair a b) && isReduced (b :: rest)

theorem isReduced_cons_cons_iff {α : Type} [DecidableEq α] (a b : α × Bool) (rest : List (α × Bool)) :
    isReduced (a :: b :: rest) = true ↔ a ≠ signedInv b ∧ isReduced (b :: rest) = true := by
  simp only [isReduced, Bool.and_eq_true, Bool.not_eq_true', isCancelPair_eq_false_iff]

theorem isReduced_tail {α : Type} [DecidableEq α] (a : α × Bool) :
    ∀ (rest : List (α × Bool)), isReduced (a :: rest) = true → isReduced rest = true
  | [], _ => rfl
  | b :: tl, hw => ((isReduced_cons_cons_iff a b tl).mp hw).2

/-- Concrete free group `FG α` of freely reduced words over signed alphabet `α × Bool`. -/
structure FG (α : Type) [DecidableEq α] where
  word    : List (α × Bool)
  reduced : isReduced word = true

theorem FG.ext {α : Type} [DecidableEq α] {x y : FG α} (h : x.word = y.word) : x = y := by
  cases x; cases y; cases h; rfl

instance instDecidableEqFG {α : Type} [DecidableEq α] : DecidableEq (FG α) := fun x y =>
  match decEq x.word y.word with
  | isTrue h => isTrue (FG.ext h) | isFalse h => isFalse (fun e => h (congrArg FG.word e))

theorem FG.ext_iff {α : Type} [DecidableEq α] {x y : FG α} : x = y ↔ x.word = y.word :=
  ⟨congrArg FG.word, FG.ext⟩

def fgOne {α : Type} [DecidableEq α] : FG α := ⟨[], rfl⟩
def fgGen {α : Type} [DecidableEq α] (a : α) : FG α := ⟨[(a, true)], rfl⟩
def fgGenInv {α : Type} [DecidableEq α] (a : α) : FG α := ⟨[(a, false)], rfl⟩
@[simp] theorem fgOne_word {α : Type} [DecidableEq α] : (fgOne : FG α).word = [] := rfl
@[simp] theorem fgGen_word {α : Type} [DecidableEq α] (a : α) : (fgGen a).word = [(a, true)] := rfl
@[simp] theorem fgGenInv_word {α : Type} [DecidableEq α] (a : α) : (fgGenInv a).word = [(a, false)] := rfl
theorem fgGen_ne_one {α : Type} [DecidableEq α] (a : α) : fgGen a ≠ fgOne :=
  fun h => List.noConfusion (congrArg FG.word h)

def consReduce {α : Type} [DecidableEq α] (l : α × Bool) : List (α × Bool) → List (α × Bool)
  | [] => [l]
  | a :: rest => match isCancelPair l a with | true => rest | false => l :: a :: rest

theorem isReduced_consReduce {α : Type} [DecidableEq α] (l : α × Bool) :
    ∀ {w : List (α × Bool)}, isReduced w = true → isReduced (consReduce l w) = true
  | [], _ => rfl
  | a :: rest, hw => by
    dsimp only [consReduce]; cases hc : isCancelPair l a with
    | true => exact isReduced_tail a rest hw
    | false => exact (isReduced_cons_cons_iff l a rest).mpr ⟨(isCancelPair_eq_false_iff l a).mp hc, hw⟩

theorem consReduce_inv_cancel {α : Type} [DecidableEq α] (l : α × Bool) {w : List (α × Bool)}
    (hw : isReduced w = true) : consReduce (signedInv l) (consReduce l w) = w := by
  have hSelf : isCancelPair (signedInv l) l = true := (isCancelPair_eq_true_iff _ _).mpr rfl
  cases w with
  | nil => change (match isCancelPair (signedInv l) l with | true => [] | false => _) = []; rw [hSelf]
  | cons a rest =>
    dsimp only [consReduce]; cases hc : isCancelPair l a with
    | true =>
      have ha : signedInv l = a := (signedInv_eq_iff l a).mp ((isCancelPair_eq_true_iff l a).mp hc)
      rw [ha]; cases rest with
      | nil => rfl
      | cons b rest' =>
        have hnc := (isCancelPair_eq_false_iff a b).mpr ((isReduced_cons_cons_iff a b rest').mp hw).1
        dsimp only [consReduce]; rw [hnc]
    | false => dsimp only [consReduce]; rw [hSelf]

def consReduceFG {α : Type} [DecidableEq α] (l : α × Bool) (w : FG α) : FG α :=
  ⟨consReduce l w.word, isReduced_consReduce l w.reduced⟩

theorem consReduceFG_inv_cancel {α : Type} [DecidableEq α] (l : α × Bool) (w : FG α) :
    consReduceFG (signedInv l) (consReduceFG l w) = w := FG.ext (consReduce_inv_cancel l w.reduced)

def reduce {α : Type} [DecidableEq α] : List (α × Bool) → List (α × Bool)
  | [] => []
  | l :: rest => consReduce l (reduce rest)

theorem isReduced_reduce {α : Type} [DecidableEq α] :
    ∀ (w : List (α × Bool)), isReduced (reduce w) = true
  | [] => rfl | l :: rest => isReduced_consReduce l (isReduced_reduce rest)

theorem reduce_of_isReduced {α : Type} [DecidableEq α] {w : List (α × Bool)}
    (hw : isReduced w = true) : reduce w = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      have h := (isReduced_cons_cons_iff a b tl).mp hw
      rw [reduce, ih h.2]; dsimp only [consReduce]; rw [(isCancelPair_eq_false_iff a b).mpr h.1]

def actWord {α : Type} [DecidableEq α] (u : List (α × Bool)) (w : FG α) : FG α := u.foldr consReduceFG w
@[simp] theorem actWord_nil {α : Type} [DecidableEq α] (w : FG α) : actWord [] w = w := rfl
@[simp] theorem actWord_cons {α : Type} [DecidableEq α] (l : α × Bool) (u : List (α × Bool)) (w : FG α) :
    actWord (l :: u) w = consReduceFG l (actWord u w) := rfl

theorem actWord_append {α : Type} [DecidableEq α] (u v : List (α × Bool)) (w : FG α) :
    actWord (u ++ v) w = actWord u (actWord v w) := by
  induction u with | nil => rfl | cons l tl ih => simp only [List.cons_append, actWord_cons, ih]

theorem actWord_consReduce {α : Type} [DecidableEq α] (l : α × Bool) (u : List (α × Bool)) (w : FG α) :
    actWord (consReduce l u) w = actWord (l :: u) w := by
  cases u with
  | nil => rfl
  | cons a rest =>
    dsimp only [consReduce]; cases hc : isCancelPair l a with
    | true => rw [(isCancelPair_eq_true_iff l a).mp hc, actWord_cons, actWord_cons, consReduceFG_inv_cancel]
    | false => rfl

theorem actWord_reduce {α : Type} [DecidableEq α] (u : List (α × Bool)) (w : FG α) :
    actWord (reduce u) w = actWord u w := by
  induction u with | nil => rfl | cons l rest ih => simp only [reduce, actWord_consReduce, actWord_cons, ih]

theorem reduce_eq_actWord_one {α : Type} [DecidableEq α] (u : List (α × Bool)) :
    reduce u = (actWord u fgOne).word := by
  induction u with | nil => rfl | cons l rest ih => simp only [reduce, actWord_cons, consReduceFG, ih]

theorem reduce_append_left {α : Type} [DecidableEq α] (u v : List (α × Bool)) :
    reduce (reduce u ++ v) = reduce (u ++ v) := by
  rw [reduce_eq_actWord_one, actWord_append, actWord_reduce, ← actWord_append, ← reduce_eq_actWord_one]

theorem reduce_append_right {α : Type} [DecidableEq α] (u v : List (α × Bool)) :
    reduce (u ++ reduce v) = reduce (u ++ v) := by
  rw [reduce_eq_actWord_one, actWord_append, actWord_reduce, ← actWord_append, ← reduce_eq_actWord_one]

def fgOfRaw {α : Type} [DecidableEq α] (u : List (α × Bool)) : FG α := ⟨reduce u, isReduced_reduce u⟩
@[simp] theorem fgOfRaw_word {α : Type} [DecidableEq α] (u : List (α × Bool)) : (fgOfRaw u).word = reduce u := rfl
theorem fgOfRaw_self {α : Type} [DecidableEq α] (x : FG α) : fgOfRaw x.word = x := FG.ext (reduce_of_isReduced x.reduced)

def NoCancel {α : Type} (u v : List (α × Bool)) : Prop :=
  ∀ a b, u.getLast? = some a → v.head? = some b → a ≠ signedInv b

theorem isReduced_append_of_noCancel {α : Type} [DecidableEq α] {u v : List (α × Bool)}
    (hu : isReduced u = true) (hv : isReduced v = true) (hnc : NoCancel u v) : isReduced (u ++ v) = true := by
  induction u with
  | nil => exact hv
  | cons a tl ih =>
    cases tl with
    | nil => cases v with
      | nil => exact hu
      | cons b rest => exact (isReduced_cons_cons_iff a b rest).mpr ⟨hnc a b rfl rfl, hv⟩
    | cons a2 tl' =>
      have h1 := (isReduced_cons_cons_iff a a2 tl').mp hu
      exact (isReduced_cons_cons_iff a a2 (tl' ++ v)).mpr
        ⟨h1.1, ih h1.2 fun x y hx hy => hnc x y (by simpa only [List.getLast?_cons_cons] using hx) hy⟩

def fgMul {α : Type} [DecidableEq α] (x y : FG α) : FG α := ⟨reduce (x.word ++ y.word), isReduced_reduce _⟩
theorem fgMul_word {α : Type} [DecidableEq α] (x y : FG α) : (fgMul x y).word = reduce (x.word ++ y.word) := rfl
theorem fgMul_assoc {α : Type} [DecidableEq α] (x y z : FG α) : fgMul (fgMul x y) z = fgMul x (fgMul y z) :=
  FG.ext (by simp only [fgMul_word]; rw [reduce_append_left, List.append_assoc, ← reduce_append_right])
@[simp] theorem fgOne_mul {α : Type} [DecidableEq α] (x : FG α) : fgMul fgOne x = x :=
  FG.ext (by simp only [fgMul_word, fgOne_word, List.nil_append, reduce_of_isReduced x.reduced])
@[simp] theorem fgMul_one {α : Type} [DecidableEq α] (x : FG α) : fgMul x fgOne = x :=
  FG.ext (by simp only [fgMul_word, fgOne_word, List.append_nil, reduce_of_isReduced x.reduced])

def rawInv {α : Type} : List (α × Bool) → List (α × Bool)
  | [] => [] | l :: rest => rawInv rest ++ [signedInv l]
@[simp] theorem rawInv_nil {α : Type} : rawInv ([] : List (α × Bool)) = [] := rfl
@[simp] theorem rawInv_singleton {α : Type} (l : α × Bool) : rawInv [l] = [signedInv l] := rfl
theorem rawInv_cons {α : Type} (l : α × Bool) (rest : List (α × Bool)) : rawInv (l :: rest) = rawInv rest ++ [signedInv l] := rfl
theorem rawInv_append {α : Type} (u v : List (α × Bool)) : rawInv (u ++ v) = rawInv v ++ rawInv u := by
  induction u with | nil => simp only [List.nil_append, rawInv_nil, List.append_nil] | cons l tl ih => simp only [List.cons_append, rawInv_cons, ih, List.append_assoc]
@[simp] theorem rawInv_rawInv {α : Type} (w : List (α × Bool)) : rawInv (rawInv w) = w := by
  induction w with | nil => rfl | cons l rest ih => rw [rawInv_cons, rawInv_append, rawInv_singleton, signedInv_signedInv, ih]; rfl

theorem getLast?_append_singleton {α : Type} : ∀ (u : List α) (x : α), (u ++ [x]).getLast? = some x
  | [], _ => rfl | [_], _ => rfl | _ :: b :: tl, x => getLast?_append_singleton (b :: tl) x

theorem isReduced_rawInv {α : Type} [DecidableEq α] :
    ∀ {w : List (α × Bool)}, isReduced w = true → isReduced (rawInv w) = true
  | [], _ => rfl | [_], _ => rfl
  | a :: b :: tl, hw => by
    have h1 := (isReduced_cons_cons_iff a b tl).mp hw
    apply isReduced_append_of_noCancel (isReduced_rawInv h1.2) rfl
    intro x y hx hy; rw [rawInv_cons, getLast?_append_singleton] at hx; injection hx with hx; injection hy with hy
    subst hx; subst hy; exact (isCancelPair_eq_false_iff _ _).mp (isCancelPair_rev_false ((isCancelPair_eq_false_iff a b).mpr h1.1))

theorem actWord_rawInv_cancel {α : Type} [DecidableEq α] (u : List (α × Bool)) (w : FG α) :
    actWord (rawInv u) (actWord u w) = w := by
  induction u with | nil => rfl | cons l rest ih => rw [rawInv_cons, actWord_append, actWord_cons, actWord_cons, actWord_nil, consReduceFG_inv_cancel, ih]

def fgInv {α : Type} [DecidableEq α] (x : FG α) : FG α := ⟨rawInv x.word, isReduced_rawInv x.reduced⟩
@[simp] theorem fgInv_word {α : Type} [DecidableEq α] (x : FG α) : (fgInv x).word = rawInv x.word := rfl
@[simp] theorem fgInv_one {α : Type} [DecidableEq α] : fgInv (fgOne : FG α) = fgOne := rfl
@[simp] theorem fgInv_gen {α : Type} [DecidableEq α] (a : α) : fgInv (fgGen a) = fgGenInv a := rfl
@[simp] theorem fgInv_inv {α : Type} [DecidableEq α] (x : FG α) : fgInv (fgInv x) = x := FG.ext (rawInv_rawInv x.word)
@[simp] theorem fgInv_mul {α : Type} [DecidableEq α] (x : FG α) : fgMul (fgInv x) x = fgOne :=
  FG.ext (by rw [fgMul_word, fgInv_word, reduce_eq_actWord_one, actWord_append, actWord_rawInv_cancel])
@[simp] theorem fgMul_inv {α : Type} [DecidableEq α] (x : FG α) : fgMul x (fgInv x) = fgOne := by
  have h := fgInv_mul (fgInv x); rwa [fgInv_inv] at h
theorem fgMul_left_cancel {α : Type} [DecidableEq α] {a x y : FG α} (h : fgMul a x = fgMul a y) : x = y := by
  simpa only [← fgMul_assoc, fgInv_mul, fgOne_mul] using congrArg (fgMul (fgInv a)) h
theorem fgMul_right_cancel {α : Type} [DecidableEq α] {a x y : FG α} (h : fgMul x a = fgMul y a) : x = y := by
  simpa only [fgMul_assoc, fgMul_inv, fgMul_one] using congrArg (fun t => fgMul t (fgInv a)) h
theorem fgInv_unique {α : Type} [DecidableEq α] {x y : FG α} (h : fgMul x y = fgOne) : y = fgInv x :=
  fgMul_left_cancel (a := x) (by rw [h, fgMul_inv])
theorem fgInv_mul_rev {α : Type} [DecidableEq α] (x y : FG α) : fgInv (fgMul x y) = fgMul (fgInv y) (fgInv x) :=
  (fgInv_unique (by rw [fgMul_assoc, ← fgMul_assoc y, fgMul_inv, fgOne_mul, fgMul_inv])).symm

def fgConj {α : Type} [DecidableEq α] (h x : FG α) : FG α := fgMul (fgMul h x) (fgInv h)
@[simp] theorem fgConj_one {α : Type} [DecidableEq α] (h : FG α) : fgConj h fgOne = fgOne := by
  simp only [fgConj, fgMul_one, fgMul_inv]
@[simp] theorem fgConj_one_left {α : Type} [DecidableEq α] (x : FG α) : fgConj fgOne x = x := by
  simp only [fgConj, fgOne_mul, fgInv_one, fgMul_one]
theorem fgConj_mul {α : Type} [DecidableEq α] (h x y : FG α) : fgConj h (fgMul x y) = fgMul (fgConj h x) (fgConj h y) := by
  simp only [fgConj, fgMul_assoc]; congr 1; rw [← fgMul_assoc (fgInv h) h, fgInv_mul, fgOne_mul]
theorem fgConj_inv {α : Type} [DecidableEq α] (h x : FG α) : fgConj h (fgInv x) = fgInv (fgConj h x) := by
  simp only [fgConj, fgInv_mul_rev, fgInv_inv, fgMul_assoc]
theorem fgConj_conj {α : Type} [DecidableEq α] (h1 h2 x : FG α) : fgConj h1 (fgConj h2 x) = fgConj (fgMul h1 h2) x := by
  simp only [fgConj, fgInv_mul_rev, fgMul_assoc]
@[simp] theorem fgConj_inv_cancel {α : Type} [DecidableEq α] (h x : FG α) : fgConj (fgInv h) (fgConj h x) = x := by
  rw [fgConj_conj, fgInv_mul, fgConj_one_left]
theorem fgConj_inj {α : Type} [DecidableEq α] (h : FG α) {x y : FG α} (e : fgConj h x = fgConj h y) : x = y := by
  simpa only [fgConj_inv_cancel] using congrArg (fgConj (fgInv h)) e
theorem fgConj_eq_one_iff {α : Type} [DecidableEq α] (h x : FG α) : fgConj h x = fgOne ↔ x = fgOne :=
  ⟨fun h1 => fgConj_inj h (h1.trans (fgConj_one h).symm), fun h1 => by rw [h1, fgConj_one]⟩

/-! ### Free-Group Universal Homomorphisms & Free-Product Independence -/

def evalLit {α β : Type} [DecidableEq α] (f : β → FG α) (l : β × Bool) : FG α := if l.2 then f l.1 else fgInv (f l.1)
theorem evalLit_signedInv {α β : Type} [DecidableEq α] (f : β → FG α) (l : β × Bool) :
    evalLit f (signedInv l) = fgInv (evalLit f l) := by
  cases l with | mk b p => cases p <;> simp only [signedInv, evalLit, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fgInv_inv]

def fgEvalRaw {α β : Type} [DecidableEq α] (f : β → FG α) : List (β × Bool) → FG α
  | [] => fgOne | l :: rest => fgMul (evalLit f l) (fgEvalRaw f rest)
@[simp] theorem fgEvalRaw_nil {α β : Type} [DecidableEq α] (f : β → FG α) : fgEvalRaw f [] = fgOne := rfl
@[simp] theorem fgEvalRaw_cons {α β : Type} [DecidableEq α] (f : β → FG α) (l : β × Bool) (r : List (β × Bool)) :
    fgEvalRaw f (l :: r) = fgMul (evalLit f l) (fgEvalRaw f r) := rfl
theorem fgEvalRaw_append {α β : Type} [DecidableEq α] (f : β → FG α) (u v : List (β × Bool)) :
    fgEvalRaw f (u ++ v) = fgMul (fgEvalRaw f u) (fgEvalRaw f v) := by
  induction u with | nil => simp only [List.nil_append, fgEvalRaw_nil, fgOne_mul] | cons l tl ih => simp only [List.cons_append, fgEvalRaw_cons, ih, fgMul_assoc]
theorem fgEvalRaw_consReduce {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (l : β × Bool) (u : List (β × Bool)) :
    fgEvalRaw f (consReduce l u) = fgEvalRaw f (l :: u) := by
  cases u with
  | nil => rfl
  | cons a rest =>
    dsimp only [consReduce]; cases hc : isCancelPair l a with
    | true => rw [(isCancelPair_eq_true_iff l a).mp hc, fgEvalRaw_cons, fgEvalRaw_cons, evalLit_signedInv, ← fgMul_assoc, fgInv_mul, fgOne_mul]
    | false => rfl
theorem fgEvalRaw_reduce {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (u : List (β × Bool)) :
    fgEvalRaw f (reduce u) = fgEvalRaw f u := by
  induction u with | nil => rfl | cons l r ih => simp only [reduce, fgEvalRaw_consReduce, fgEvalRaw_cons, ih]
theorem fgEvalRaw_rawInv {α β : Type} [DecidableEq α] (f : β → FG α) (u : List (β × Bool)) :
    fgEvalRaw f (rawInv u) = fgInv (fgEvalRaw f u) := by
  induction u with
  | nil => rfl
  | cons l r ih => rw [rawInv_cons, fgEvalRaw_append, fgEvalRaw_cons, fgEvalRaw_nil, fgMul_one, evalLit_signedInv, ih, fgEvalRaw_cons, fgInv_mul_rev]
theorem fgEvalRaw_congr {α β : Type} [DecidableEq α] {f g : β → FG α} (h : ∀ b, f b = g b) (u : List (β × Bool)) :
    fgEvalRaw f u = fgEvalRaw g u := by
  induction u with | nil => rfl | cons l tl ih => simp only [fgEvalRaw_cons, ih]; congr 1; cases l with | mk b p => cases p <;> simp only [evalLit, h]

def fgEval {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (w : FG β) : FG α := fgEvalRaw f w.word
@[simp] theorem fgEval_gen {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (b : β) : fgEval f (fgGen b) = f b := by
  simp only [fgEval, fgGen_word, fgEvalRaw_cons, fgEvalRaw_nil, evalLit, ↓reduceIte, fgMul_one]
theorem fgEval_mul {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (x y : FG β) : fgEval f (fgMul x y) = fgMul (fgEval f x) (fgEval f y) := by
  simp only [fgEval, fgMul_word, fgEvalRaw_reduce, fgEvalRaw_append]
theorem fgEval_inv {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (x : FG β) : fgEval f (fgInv x) = fgInv (fgEval f x) := by
  simp only [fgEval, fgInv_word, fgEvalRaw_rawInv]
theorem fgEval_conj {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) (h x : FG β) : fgEval f (fgConj h x) = fgConj (fgEval f h) (fgEval f x) := by
  simp only [fgConj, fgEval_mul, fgEval_inv]
theorem fgEval_congr {α β : Type} [DecidableEq α] [DecidableEq β] {f g : β → FG α} (h : ∀ b, f b = g b) (w : FG β) : fgEval f w = fgEval g w :=
  fgEvalRaw_congr h w.word
theorem fgEval_comp {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (g : β → FG α) (f : γ → FG β) (w : FG γ) : fgEval g (fgEval f w) = fgEval (fun c => fgEval g (f c)) w := by
  have hgo : ∀ u : List (γ × Bool), fgEval g (fgEvalRaw f u) = fgEvalRaw (fun c => fgEval g (f c)) u := by
    intro u; induction u with
    | nil => rfl
    | cons l tl ih =>
      rw [fgEvalRaw_cons, fgEval_mul, ih, fgEvalRaw_cons]; congr 1
      cases l with | mk c p => cases p <;> simp only [evalLit, Bool.false_eq_true, ↓reduceIte, fgEval_inv]
  exact hgo w.word
theorem fgEvalRaw_fgGen {α : Type} [DecidableEq α] (u : List (α × Bool)) : fgEvalRaw (fgGen (α := α)) u = fgOfRaw u := by
  induction u with
  | nil => rfl
  | cons l tl ih =>
    rw [fgEvalRaw_cons, ih]; apply FG.ext
    cases l with | mk a p => cases p <;> (simp only [evalLit, Bool.false_eq_true, ↓reduceIte, fgInv_gen, fgMul_word, fgGenInv_word, fgGen_word, fgOfRaw_word, reduce_append_right]; rfl)
@[simp] theorem fgEval_id {α : Type} [DecidableEq α] (w : FG α) : fgEval (fgGen (α := α)) w = w := by
  unfold fgEval; rw [fgEvalRaw_fgGen, fgOfRaw_self]

def fgMap {α β : Type} [DecidableEq α] [DecidableEq β] (φ : β → α) (w : FG β) : FG α := fgEval (fun b => fgGen (φ b)) w
theorem fgMap_mul {α β : Type} [DecidableEq α] [DecidableEq β] (φ : β → α) (x y : FG β) : fgMap φ (fgMul x y) = fgMul (fgMap φ x) (fgMap φ y) := fgEval_mul _ x y
theorem fgMap_inv {α β : Type} [DecidableEq α] [DecidableEq β] (φ : β → α) (x : FG β) : fgMap φ (fgInv x) = fgInv (fgMap φ x) := fgEval_inv _ x
theorem fgEval_fgMap {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (f : β → FG α) (φ : γ → β) (w : FG γ) : fgEval f (fgMap φ w) = fgEval (fun c => f (φ c)) w := by
  unfold fgMap; rw [fgEval_comp]; exact fgEval_congr (fun c => fgEval_gen f (φ c)) w
theorem isReduced_map_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {φ : β → α} (hφ : Function.Injective φ) {u : List (β × Bool)} (hu : isReduced u = true) :
    isReduced (u.map (fun l => (φ l.1, l.2))) = true := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      have h := (isReduced_cons_cons_iff a b tl).mp hu
      simp only [List.map_cons]; refine (isReduced_cons_cons_iff _ _ _).mpr ⟨fun heq => h.1 ?_, ih h.2⟩
      cases a; cases b; simp only [signedInv, Prod.mk.injEq] at heq ⊢; exact ⟨hφ heq.1, heq.2⟩
theorem fgEvalRaw_gen_map {α β : Type} [DecidableEq α] (φ : β → α) (u : List (β × Bool)) :
    fgEvalRaw (fun b => fgGen (φ b)) u = fgOfRaw (u.map (fun l => (φ l.1, l.2))) := by
  induction u with
  | nil => rfl
  | cons l tl ih =>
    rw [fgEvalRaw_cons, ih]; apply FG.ext
    cases l with | mk b p => cases p <;> (simp only [evalLit, Bool.false_eq_true, ↓reduceIte, fgInv_gen, fgMul_word, fgGenInv_word, fgGen_word, fgOfRaw_word, List.map_cons, reduce_append_right]; rfl)
theorem fgMap_word_of_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {φ : β → α} (hφ : Function.Injective φ) (w : FG β) :
    (fgMap φ w).word = w.word.map (fun l => (φ l.1, l.2)) := by
  unfold fgMap fgEval; rw [fgEvalRaw_gen_map, fgOfRaw_word]; exact reduce_of_isReduced (isReduced_map_injective hφ w.reduced)
theorem fgMap_eq_one_iff_of_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {φ : β → α} (hφ : Function.Injective φ) (w : FG β) : fgMap φ w = fgOne ↔ w = fgOne := by
  rw [FG.ext_iff, FG.ext_iff, fgMap_word_of_injective hφ, fgOne_word, fgOne_word]; exact List.map_eq_nil_iff

def FreelyIndependent {α β : Type} [DecidableEq α] [DecidableEq β] (f : β → FG α) : Prop :=
  ∀ w : FG β, w ≠ fgOne → fgEval f w ≠ fgOne
theorem freelyIndependent_fgGen {α : Type} [DecidableEq α] : FreelyIndependent (fgGen (α := α)) := fun w h => by rwa [fgEval_id]
theorem freelyIndependent_congr {α β : Type} [DecidableEq α] [DecidableEq β] {f g : β → FG α} (h : ∀ b, f b = g b) :
    FreelyIndependent f ↔ FreelyIndependent g :=
  ⟨fun hf w hn => by rw [← fgEval_congr h]; exact hf w hn, fun hf w hn => by rw [fgEval_congr h]; exact hf w hn⟩
theorem freelyIndependent_comp_injective {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {f : β → FG α} (hf : FreelyIndependent f) {φ : γ → β} (hφ : Function.Injective φ) :
    FreelyIndependent (fun c => f (φ c)) := fun w hn => by
  rw [← fgEval_fgMap f φ w]; exact hf _ fun hm => hn ((fgMap_eq_one_iff_of_injective hφ w).mp hm)
theorem freelyIndependent_comp_eval {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {f : β → FG α} (hf : FreelyIndependent f) {g : γ → FG β} (hg : FreelyIndependent g) :
    FreelyIndependent (fun c => fgEval f (g c)) := fun w hn => by
  rw [← fgEval_comp f g w]; exact hf (fgEval g w) (hg w hn)
def conjFamily {α β : Type} [DecidableEq α] (h : FG α) (f : β → FG α) : β → FG α := fun b => fgConj h (f b)
theorem fgEval_conjFamily {α β : Type} [DecidableEq α] [DecidableEq β] (h : FG α) (f : β → FG α) (w : FG β) :
    fgEval (conjFamily h f) w = fgConj h (fgEval f w) := by
  have hgo : ∀ u : List (β × Bool), fgEvalRaw (conjFamily h f) u = fgConj h (fgEvalRaw f u) := by
    intro u; induction u with
    | nil => simp only [fgEvalRaw_nil, fgConj_one]
    | cons l tl ih =>
      rw [fgEvalRaw_cons, fgEvalRaw_cons, fgConj_mul, ih]; congr 1
      cases l with | mk b p => cases p <;> simp only [evalLit, conjFamily, Bool.false_eq_true, ↓reduceIte, fgConj_inv]
  exact hgo w.word
theorem freelyIndependent_conjFamily_iff {α β : Type} [DecidableEq α] [DecidableEq β] (h : FG α) (f : β → FG α) :
    FreelyIndependent (conjFamily h f) ↔ FreelyIndependent f :=
  ⟨fun hcf w hn heq => hcf w hn (by rw [fgEval_conjFamily, heq, fgConj_one]),
   fun hf w hn heq => hf w hn (by rwa [fgEval_conjFamily, fgConj_eq_one_iff] at heq)⟩
theorem FreelyIndependent.injective {α β : Type} [DecidableEq α] [DecidableEq β] {f : β → FG α} (hf : FreelyIndependent f) :
    Function.Injective f := by
  intro b1 b2 heq; by_cases h : b1 = b2
  · exact h
  · let w : FG β := ⟨[(b1, true), (b2, false)], (isReduced_cons_cons_iff _ _ _).mpr ⟨fun c => h (congrArg Prod.fst c), rfl⟩⟩
    exact False.elim (hf w (fun h0 => List.noConfusion (congrArg FG.word h0))
      (by change fgMul (f b1) (fgMul (fgInv (f b2)) fgOne) = fgOne; rw [fgMul_one, heq, fgMul_inv]))

/-! ### Two-Factor Free-Product Independence -/

inductive TwoSeg (γA γB : Type) where | left (xs : List (γA × Bool)) | right (xs : List (γB × Bool))
def twoSegSide {γA γB : Type} : TwoSeg γA γB → Bool | .left _ => false | .right _ => true
def consTwoSeg {γA γB : Type} (l : Sum γA γB × Bool) : List (TwoSeg γA γB) → List (TwoSeg γA γB)
  | [] => match l with | (.inl a, p) => [.left [(a, p)]] | (.inr b, p) => [.right [(b, p)]]
  | seg :: rest => match l, seg with
    | (.inl a, p), .left xs => .left ((a, p) :: xs) :: rest | (.inr b, p), .right xs => .right ((b, p) :: xs) :: rest
    | (.inl a, p), .right xs => .left [(a, p)] :: .right xs :: rest | (.inr b, p), .left xs => .right [(b, p)] :: .left xs :: rest
def splitTwoSegs {γA γB : Type} : List (Sum γA γB × Bool) → List (TwoSeg γA γB)
  | [] => [] | l :: rest => consTwoSeg l (splitTwoSegs rest)
def twoSegFlatten {γA γB : Type} : TwoSeg γA γB → List (Sum γA γB × Bool)
  | .left xs => xs.map fun l => (Sum.inl l.1, l.2) | .right xs => xs.map fun l => (Sum.inr l.1, l.2)
def twoSegsFlatten {γA γB : Type} : List (TwoSeg γA γB) → List (Sum γA γB × Bool)
  | [] => [] | seg :: rest => twoSegFlatten seg ++ twoSegsFlatten rest
def TwoSegWF {γA γB : Type} [DecidableEq γA] [DecidableEq γB] : TwoSeg γA γB → Prop
  | .left xs => xs ≠ [] ∧ isReduced xs = true | .right xs => xs ≠ [] ∧ isReduced xs = true
def TwoSegChainWF {γA γB : Type} [DecidableEq γA] [DecidableEq γB] : List (TwoSeg γA γB) → Prop
  | [] => True | [s] => TwoSegWF s | s1 :: s2 :: rest => TwoSegWF s1 ∧ twoSegSide s1 ≠ twoSegSide s2 ∧ TwoSegChainWF (s2 :: rest)

theorem twoSegsFlatten_splitTwoSegs {γA γB : Type} (w : List (Sum γA γB × Bool)) :
    twoSegsFlatten (splitTwoSegs w) = w := by
  have hcons : ∀ (l : Sum γA γB × Bool) segs, twoSegsFlatten (consTwoSeg l segs) = l :: twoSegsFlatten segs := by
    intro ⟨s, p⟩ segs; cases segs with | nil => cases s <;> rfl | cons seg _ => cases s <;> cases seg <;> rfl
  induction w with | nil => rfl | cons l rest ih => simp only [splitTwoSegs, hcons, ih]

theorem splitTwoSegs_wf {γA γB : Type} [DecidableEq γA] [DecidableEq γB]
    {w : List (Sum γA γB × Bool)} (hw : isReduced w = true) : TwoSegChainWF (splitTwoSegs w) := by
  induction w with
  | nil => trivial
  | cons l rest ih =>
    have hrest := ih (isReduced_tail l rest hw)
    have hflat := twoSegsFlatten_splitTwoSegs rest
    cases hs : splitTwoSegs rest with
    | nil => simp only [splitTwoSegs, hs]; cases l with | mk s _ => cases s <;> exact ⟨List.cons_ne_nil _ _, rfl⟩
    | cons seg tail =>
      rw [hs] at hrest hflat; simp only [splitTwoSegs, hs]
      have hsegWF : TwoSegWF seg := by cases tail with | nil => exact hrest | cons _ _ => exact hrest.1
      have hstep : ∀ {γ : Type} [DecidableEq γ] (inj : γ → Sum γA γB) (hinj : Function.Injective inj)
          (c : γ) (p : Bool) (x0 : γ × Bool) (xs' : List (γ × Bool)) (tlR : List (Sum γA γB × Bool)),
          isReduced ((inj c, p) :: (inj x0.1, x0.2) :: tlR) = true → isReduced (x0 :: xs') = true →
          isReduced ((c, p) :: x0 :: xs') = true := fun inj hinj c p x0 xs' tlR h0 h1 =>
        (isReduced_cons_cons_iff _ _ _).mpr ⟨fun heq => ((isReduced_cons_cons_iff _ _ _).mp h0).1 (by
          cases x0; simp only [signedInv, Prod.mk.injEq] at heq ⊢; exact ⟨congrArg inj heq.1, heq.2⟩), h1⟩
      rcases l with ⟨s, p⟩
      cases s with
      | inl a => cases seg with
        | right _ => exact ⟨⟨List.cons_ne_nil _ _, rfl⟩, Bool.noConfusion, hrest⟩
        | left xs => cases xs with
          | nil => exact False.elim (hsegWF.1 rfl)
          | cons x0 xs' =>
            have hr := hstep Sum.inl (fun _ _ h => Sum.inl.inj h) a p x0 xs' _ (by rw [← hflat] at hw; exact hw) hsegWF.2
            cases tail with | nil => exact ⟨List.cons_ne_nil _ _, hr⟩ | cons _ _ => exact ⟨⟨List.cons_ne_nil _ _, hr⟩, hrest.2.1, hrest.2.2⟩
      | inr b => cases seg with
        | left _ => exact ⟨⟨List.cons_ne_nil _ _, rfl⟩, Bool.noConfusion, hrest⟩
        | right xs => cases xs with
          | nil => exact False.elim (hsegWF.1 rfl)
          | cons y0 xs' =>
            have hr := hstep Sum.inr (fun _ _ h => Sum.inr.inj h) b p y0 xs' _ (by rw [← hflat] at hw; exact hw) hsegWF.2
            cases tail with | nil => exact ⟨List.cons_ne_nil _ _, hr⟩ | cons _ _ => exact ⟨⟨List.cons_ne_nil _ _, hr⟩, hrest.2.1, hrest.2.2⟩

def freeProdMap {ιA ιB γA γB : Type} [DecidableEq ιA] [DecidableEq ιB]
    (gA : γA → FG ιA) (gB : γB → FG ιB) : Sum γA γB → FG (Sum ιA ιB)
  | .inl a => fgMap Sum.inl (gA a) | .inr b => fgMap Sum.inr (gB b)

def twoSegEvalWord {ιA ιB γA γB : Type} [DecidableEq ιA] [DecidableEq ιB]
    (gA : γA → FG ιA) (gB : γB → FG ιB) : TwoSeg γA γB → List (Sum ιA ιB × Bool)
  | .left xs => (fgMap Sum.inl (fgEvalRaw gA xs)).word | .right xs => (fgMap Sum.inr (fgEvalRaw gB xs)).word

def twoSegsEvalWord {ιA ιB γA γB : Type} [DecidableEq ιA] [DecidableEq ιB]
    (gA : γA → FG ιA) (gB : γB → FG ιB) : List (TwoSeg γA γB) → List (Sum ιA ιB × Bool)
  | [] => [] | seg :: rest => twoSegEvalWord gA gB seg ++ twoSegsEvalWord gA gB rest

theorem theorem_freeProdMap_freelyIndependent {ιA ιB γA γB : Type}
    [DecidableEq ιA] [DecidableEq ιB] [DecidableEq γA] [DecidableEq γB]
    {gA : γA → FG ιA} (hgA : FreelyIndependent gA) {gB : γB → FG ιB} (hgB : FreelyIndependent gB) :
    FreelyIndependent (freeProdMap gA gB) := by
  have hRed : ∀ seg, isReduced (twoSegEvalWord gA gB seg) = true := fun seg => by
    cases seg with | left xs => exact (fgMap Sum.inl (fgEvalRaw gA xs)).reduced | right xs => exact (fgMap Sum.inr (fgEvalRaw gB xs)).reduced
  have hNe : ∀ {seg}, TwoSegWF seg → twoSegEvalWord gA gB seg ≠ [] := fun {seg} hs => by
    cases seg with
    | left xs =>
      dsimp only [twoSegEvalWord]; rw [fgMap_word_of_injective (fun _ _ h => Sum.inl.inj h)]
      exact fun hn => hgA ⟨xs, hs.2⟩ (fun h => hs.1 (congrArg FG.word h)) (FG.ext (List.map_eq_nil_iff.mp hn))
    | right xs =>
      dsimp only [twoSegEvalWord]; rw [fgMap_word_of_injective (fun _ _ h => Sum.inr.inj h)]
      exact fun hn => hgB ⟨xs, hs.2⟩ (fun h => hs.1 (congrArg FG.word h)) (FG.ext (List.map_eq_nil_iff.mp hn))
  have hNoC : ∀ {s1 s2}, twoSegSide s1 ≠ twoSegSide s2 → NoCancel (twoSegEvalWord gA gB s1) (twoSegEvalWord gA gB s2) := by
    intro s1 s2 hne a b ha hb heq
    have haM := List.mem_of_getLast? ha; have hbM := List.mem_of_head? hb; have hf := congrArg Prod.fst heq
    cases s1 with
    | left xs1 => cases s2 with
      | left _ => exact hne rfl
      | right xs2 =>
        dsimp only [twoSegEvalWord] at haM hbM
        rw [fgMap_word_of_injective (fun _ _ h => Sum.inl.inj h)] at haM
        rw [fgMap_word_of_injective (fun _ _ h => Sum.inr.inj h)] at hbM
        rcases List.mem_map.mp haM with ⟨_, _, rfl⟩; rcases List.mem_map.mp hbM with ⟨_, _, rfl⟩; exact Sum.noConfusion hf
    | right xs1 => cases s2 with
      | right _ => exact hne rfl
      | left xs2 =>
        dsimp only [twoSegEvalWord] at haM hbM
        rw [fgMap_word_of_injective (fun _ _ h => Sum.inr.inj h)] at haM
        rw [fgMap_word_of_injective (fun _ _ h => Sum.inl.inj h)] at hbM
        rcases List.mem_map.mp haM with ⟨_, _, rfl⟩; rcases List.mem_map.mp hbM with ⟨_, _, rfl⟩; exact Sum.noConfusion hf
  have hSegsRed : ∀ {segs}, TwoSegChainWF segs → isReduced (twoSegsEvalWord gA gB segs) = true := by
    intro segs; induction segs with
    | nil => intro _; rfl
    | cons s1 rest ih =>
      intro hwf; cases rest with
      | nil => simp only [twoSegsEvalWord, List.append_nil]; exact hRed s1
      | cons s2 tl =>
        have hs2WF : TwoSegWF s2 := by cases tl with | nil => exact hwf.2.2 | cons _ _ => exact hwf.2.2.1
        have hs2Ne := hNe hs2WF
        apply isReduced_append_of_noCancel (hRed s1) (ih hwf.2.2)
        intro a b ha hb; simp only [twoSegsEvalWord] at hb
        have hhd : (twoSegEvalWord gA gB s2 ++ twoSegsEvalWord gA gB tl).head? = (twoSegEvalWord gA gB s2).head? := by
          cases h : twoSegEvalWord gA gB s2 with | nil => exact False.elim (hs2Ne h) | cons _ _ => rfl
        rw [hhd] at hb; exact hNoC hwf.2.1 a b ha hb
  have hFlat1 : ∀ seg, (fgEvalRaw (freeProdMap gA gB) (twoSegFlatten seg)).word = twoSegEvalWord gA gB seg := fun seg => by
    cases seg with
    | left xs =>
      apply congrArg FG.word; induction xs with
      | nil => rfl
      | cons l tl ih =>
        rw [twoSegFlatten, List.map_cons, fgEvalRaw_cons, fgEvalRaw_cons, fgMap_mul, ← twoSegFlatten, ih]; congr 1
        cases l with | mk _ p => cases p <;> simp only [evalLit, freeProdMap, Bool.false_eq_true, ↓reduceIte, fgMap_inv]
    | right xs =>
      apply congrArg FG.word; induction xs with
      | nil => rfl
      | cons l tl ih =>
        rw [twoSegFlatten, List.map_cons, fgEvalRaw_cons, fgEvalRaw_cons, fgMap_mul, ← twoSegFlatten, ih]; congr 1
        cases l with | mk _ p => cases p <;> simp only [evalLit, freeProdMap, Bool.false_eq_true, ↓reduceIte, fgMap_inv]
  have hFlatAll : ∀ {segs}, TwoSegChainWF segs →
      (fgEvalRaw (freeProdMap gA gB) (twoSegsFlatten segs)).word = twoSegsEvalWord gA gB segs := by
    intro segs; induction segs with
    | nil => intro _; rfl
    | cons s1 rest ih =>
      intro hwf; have hr : TwoSegChainWF rest := by cases rest with | nil => trivial | cons _ _ => exact hwf.2.2
      simp only [twoSegsFlatten, fgEvalRaw_append, fgMul_word]
      rw [hFlat1 s1, ih hr]; exact reduce_of_isReduced (hSegsRed hwf)
  intro w hne heq
  have hwne : w.word ≠ [] := fun h0 => hne (FG.ext h0)
  have hwf := splitTwoSegs_wf w.reduced
  have hword : (fgEval (freeProdMap gA gB) w).word = twoSegsEvalWord gA gB (splitTwoSegs w.word) := by
    have h1 := hFlatAll hwf; rwa [twoSegsFlatten_splitTwoSegs] at h1
  rw [heq, fgOne_word] at hword
  cases hs : splitTwoSegs w.word with
  | nil => have hf := twoSegsFlatten_splitTwoSegs w.word; rw [hs] at hf; exact hwne hf.symm
  | cons s1 tl =>
    rw [hs] at hword hwf
    have hs1WF : TwoSegWF s1 := by cases tl with | nil => exact hwf | cons _ _ => exact hwf.1
    exact (hNe hs1WF) (List.append_eq_nil_iff.mp hword.symm).1

theorem theorem_free_product_independent {α ιA ιB γA γB : Type}
    [DecidableEq α] [DecidableEq ιA] [DecidableEq ιB] [DecidableEq γA] [DecidableEq γB]
    {f : Sum ιA ιB → FG α} (hf : FreelyIndependent f)
    {gA : γA → FG ιA} (hgA : FreelyIndependent gA) {gB : γB → FG ιB} (hgB : FreelyIndependent gB) :
    FreelyIndependent (fun s : Sum γA γB => match s with
      | .inl a => fgEval (fun i => f (.inl i)) (gA a)
      | .inr b => fgEval (fun j => f (.inr j)) (gB b)) := by
  have hfree := freelyIndependent_comp_eval hf (theorem_freeProdMap_freelyIndependent hgA hgB)
  exact (freelyIndependent_congr (fun s => by cases s <;> exact fgEval_fgMap f _ _)).mp hfree

/-! ### Fan Keys, Socket Elements, `COMM` Rules, `Rank4Free` & Disjoint-Origin Checker -/

structure FanKey (O α : Type) [DecidableEq α] where
  origin     : O
  prefixElem : FG α

instance instDecidableEqFanKey {O α : Type} [DecidableEq O] [DecidableEq α] : DecidableEq (FanKey O α) :=
  fun x y => match decEq x.origin y.origin, decEq x.prefixElem y.prefixElem with
    | isTrue ho, isTrue hp => isTrue (by cases x; cases y; cases ho; cases hp; rfl)
    | isFalse ho, _ => isFalse (fun h => ho (congrArg FanKey.origin h))
    | _, isFalse hp => isFalse (fun h => hp (congrArg FanKey.prefixElem h))

/-- Concrete free-group fan key on `OpNet`: `(origin : Nat, prefixElem : FG (Nat × Bool))`. -/
abbrev NatFanKey := FanKey Nat (Nat × Bool)
def initFanKey {O α : Type} [DecidableEq α] (o : O) : FanKey O α := ⟨o, fgOne⟩
def natOrigGen (o : Nat) (s : Bool) : FG (Nat × Bool) := fgGen (o, s)
def socketElem {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α) (k : FanKey O α) (slot : Bool) : FG α :=
  fgConj k.prefixElem (origGen k.origin slot)
def natSocketElem (k : NatFanKey) (slot : Bool) : FG (Nat × Bool) := socketElem natOrigGen k slot
def keyAct {O α : Type} [DecidableEq α] (u : FG α) (k : FanKey O α) : FanKey O α := ⟨k.origin, fgMul u k.prefixElem⟩
def commHigh {O α : Type} [DecidableEq α] (H _L : FanKey O α) (_slot : Bool) : FanKey O α := H
def commLow {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α) (H L : FanKey O α) (slot : Bool) : FanKey O α :=
  keyAct (socketElem origGen H slot) L
def f2KeyOracle (kP kN : NatFanKey) : Bool := decide (kP = kN)

@[simp] theorem f2KeyOracle_eq_true_iff (kP kN : NatFanKey) : f2KeyOracle kP kN = true ↔ kP = kN := decide_eq_true_iff
@[simp] theorem f2KeyOracle_eq_false_iff (kP kN : NatFanKey) : f2KeyOracle kP kN = false ↔ kP ≠ kN := decide_eq_false_iff_not
@[simp] theorem keyAct_one {O α : Type} [DecidableEq α] (k : FanKey O α) : keyAct fgOne k = k := by cases k; simp only [keyAct, fgOne_mul]
theorem keyAct_mul {O α : Type} [DecidableEq α] (u v : FG α) (k : FanKey O α) : keyAct u (keyAct v k) = keyAct (fgMul u v) k := by cases k; simp only [keyAct, fgMul_assoc]
theorem keyAct_eq_iff {O α : Type} [DecidableEq α] (u : FG α) (k1 k2 : FanKey O α) : keyAct u k1 = keyAct u k2 ↔ k1 = k2 := by
  cases k1; cases k2; simp only [keyAct, FanKey.mk.injEq]; exact ⟨fun ⟨ho, hg⟩ => ⟨ho, fgMul_left_cancel hg⟩, fun ⟨ho, hg⟩ => ⟨ho, hg ▸ rfl⟩⟩
theorem socketElem_keyAct {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α) (u : FG α) (k : FanKey O α) (slot : Bool) :
    socketElem origGen (keyAct u k) slot = fgConj u (socketElem origGen k slot) := by simp only [socketElem, keyAct, fgConj_conj]
theorem socketElem_commLow {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α) (H L : FanKey O α) (i j : Bool) :
    socketElem origGen (commLow origGen H L i) j = fgConj (socketElem origGen H i) (socketElem origGen L j) :=
  socketElem_keyAct origGen (socketElem origGen H i) L j
theorem commLow_self_distrib {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α) (H L T : FanKey O α) (i j : Bool) :
    commLow origGen H (commLow origGen L T i) j = commLow origGen (commLow origGen H L j) (commLow origGen H T j) i := by
  unfold commLow; rw [socketElem_keyAct]; simp only [keyAct, fgConj, fgMul_assoc]; congr 1; rw [← fgMul_assoc (fgInv (socketElem origGen H j)), fgInv_mul, fgOne_mul]
theorem keyAct_commLow {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α) (u : FG α) (H L : FanKey O α) (i : Bool) :
    keyAct u (commLow origGen H L i) = commLow origGen (keyAct u H) (keyAct u L) i := by
  unfold commLow; rw [socketElem_keyAct]; simp only [keyAct, fgConj, fgMul_assoc]; congr 1; rw [← fgMul_assoc (fgInv u), fgInv_mul, fgOne_mul]

inductive SocketIdx4 where | h0 | h1 | b0 | b1 deriving DecidableEq
def socket4 {α : Type} [DecidableEq α] (h0 h1 b0 b1 : FG α) : SocketIdx4 → FG α | .h0 => h0 | .h1 => h1 | .b0 => b0 | .b1 => b1
def Rank4Free {α : Type} [DecidableEq α] (h0 h1 b0 b1 : FG α) : Prop := FreelyIndependent (socket4 h0 h1 b0 b1)
def CommRank4Free {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α) (H L : FanKey O α) : Prop :=
  Rank4Free (socketElem origGen H false) (socketElem origGen H true) (socketElem origGen L false) (socketElem origGen L true)

theorem theorem_rank4Free_conj_iff {α : Type} [DecidableEq α] (u h0 h1 b0 b1 : FG α) :
    Rank4Free (fgConj u h0) (fgConj u h1) (fgConj u b0) (fgConj u b1) ↔ Rank4Free h0 h1 b0 b1 := by
  unfold Rank4Free
  exact (freelyIndependent_congr (fun k => by cases k <;> rfl)).trans (freelyIndependent_conjFamily_iff u (socket4 h0 h1 b0 b1))

theorem theorem_commRank4Free_symm {O α : Type} [DecidableEq α] (origGen : O → Bool → FG α) {H L : FanKey O α}
    (h : CommRank4Free origGen H L) : CommRank4Free origGen L H := by
  let sw : SocketIdx4 → SocketIdx4 := fun | .h0 => .b0 | .h1 => .b1 | .b0 => .h0 | .b1 => .h1
  have hsw : Function.Injective sw := fun x y hxy => by cases x <;> cases y <;> first | rfl | cases hxy
  exact (freelyIndependent_congr (fun k => by cases k <;> rfl)).mp (freelyIndependent_comp_injective h hsw)

theorem theorem_rank4Free_implies_sockets_ne_and_keys_ne {O α : Type} [DecidableEq α]
    (origGen : O → Bool → FG α) {H L : FanKey O α} (h4 : CommRank4Free origGen H L) :
    socketElem origGen H false ≠ socketElem origGen L false ∧
    socketElem origGen H true ≠ socketElem origGen L true ∧ H ≠ L := by
  have h0 : socketElem origGen H false ≠ socketElem origGen L false := fun e => SocketIdx4.noConfusion (h4.injective (a₁ := .h0) (a₂ := .b0) e)
  have h1 : socketElem origGen H true ≠ socketElem origGen L true := fun e => SocketIdx4.noConfusion (h4.injective (a₁ := .h1) (a₂ := .b1) e)
  exact ⟨h0, h1, fun e => h0 (e ▸ rfl)⟩

def wordAvoidsOrigin (o : Nat) : List ((Nat × Bool) × Bool) → Bool
  | [] => true | ((o', _), _) :: rest => !Nat.beq o' o && wordAvoidsOrigin o rest

private theorem natBeq_eq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b :=
  ⟨fun hf e => by subst e; exact Bool.noConfusion ((Nat.beq_refl a).symm.trans hf),
   fun hn => by cases h : Nat.beq a b with | false => rfl | true => exact False.elim (hn (Nat.eq_of_beq_eq_true h))⟩

theorem wordAvoidsOrigin_eq_true_iff (o : Nat) (w : List ((Nat × Bool) × Bool)) :
    wordAvoidsOrigin o w = true ↔ ∀ l ∈ w, l.1.1 ≠ o := by
  induction w with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨⟨o', s⟩, p⟩
    simp only [wordAvoidsOrigin, Bool.and_eq_true, Bool.not_eq_true', natBeq_eq_false_iff]
    exact ⟨fun ⟨hn, ht⟩ l hl => (by cases hl with | head => exact hn | tail _ hm => exact ih.mp ht l hm),
           fun ha => ⟨ha _ (List.Mem.head tl), ih.mpr fun l hm => ha l (List.Mem.tail _ hm)⟩⟩

def checkDisjointOriginRank4 (H L : NatFanKey) : Bool :=
  !Nat.beq H.origin L.origin &&
    (wordAvoidsOrigin H.origin (fgMul (fgInv H.prefixElem) L.prefixElem).word ||
     wordAvoidsOrigin L.origin (fgMul (fgInv L.prefixElem) H.prefixElem).word)

private def liftAvoidWord (oH : Nat) :
    (w : List ((Nat × Bool) × Bool)) → (∀ l ∈ w, l.1.1 ≠ oH) → List ({ a : Nat × Bool // a.1 ≠ oH } × Bool)
  | [], _ => []
  | l :: rest, h => (⟨l.1, h l (List.Mem.head rest)⟩, l.2) :: liftAvoidWord oH rest (fun x hx => h x (List.Mem.tail l hx))

private theorem commRank4Free_of_one_side_avoid {oH oL : Nat} (hne : oH ≠ oL)
    (u : FG (Nat × Bool)) (hav : ∀ l ∈ u.word, l.1.1 ≠ oH) :
    Rank4Free (fgGen (oH, false)) (fgGen (oH, true)) (fgConj u (fgGen (oL, false))) (fgConj u (fgGen (oL, true))) := by
  have hRed : ∀ {w : List ((Nat × Bool) × Bool)} (h : ∀ l ∈ w, l.1.1 ≠ oH),
      isReduced w = true → isReduced (liftAvoidWord oH w h) = true := by
    intro w; induction w with
    | nil => intros; rfl
    | cons a rest ih =>
      cases rest with
      | nil => intros; rfl
      | cons b tl =>
        intro h hr; have h1 := (isReduced_cons_cons_iff a b tl).mp hr
        refine (isReduced_cons_cons_iff _ _ _).mpr ⟨fun heq => h1.1 ?_, ih (fun x hx => h x (List.Mem.tail a hx)) h1.2⟩
        cases a; cases b; simp only [signedInv, Prod.mk.injEq, Subtype.mk.injEq] at heq ⊢; exact heq
  have hEv : ∀ (w : List ((Nat × Bool) × Bool)) (h : ∀ l ∈ w, l.1.1 ≠ oH),
      fgEvalRaw (fun x : { a : Nat × Bool // a.1 ≠ oH } => fgGen x.1) (liftAvoidWord oH w h) = fgEvalRaw (fgGen (α := Nat × Bool)) w := by
    intro w; induction w with
    | nil => intro _; rfl
    | cons l r ih => intro h; simp only [liftAvoidWord, fgEvalRaw_cons, ih]; cases l with | mk _ p => cases p <;> rfl
  let ιB := { a : Nat × Bool // a.1 ≠ oH }
  let emb : Sum Bool ιB → Nat × Bool := fun | .inl b => (oH, b) | .inr x => x.1
  have hemb : Function.Injective emb := fun x y hxy => by
    cases x with
    | inl _ => cases y with | inl _ => cases hxy; rfl | inr yy => exact False.elim (yy.2 (congrArg Prod.fst hxy).symm)
    | inr xx => cases y with | inl _ => exact False.elim (xx.2 (congrArg Prod.fst hxy)) | inr _ => exact congrArg Sum.inr (Subtype.ext hxy)
  let uB : FG ιB := ⟨liftAvoidWord oH u.word hav, hRed hav u.reduced⟩
  have huB : fgEval (fun x : ιB => fgGen x.1) uB = u := by unfold fgEval; dsimp only [uB]; rw [hEv, fgEvalRaw_fgGen, fgOfRaw_self]
  let pickP : Bool → ιB := fun s => if s then ⟨(oL, true), hne.symm⟩ else ⟨(oL, false), hne.symm⟩
  have hpick : Function.Injective pickP := fun s1 s2 h => by
    cases s1 <;> cases s2 <;> first | rfl | exact False.elim (Bool.noConfusion (congrArg (fun z => z.1.2) h))
  have hprod := theorem_free_product_independent (freelyIndependent_comp_injective freelyIndependent_fgGen hemb)
    (freelyIndependent_fgGen (α := Bool))
    ((freelyIndependent_conjFamily_iff uB (fun s => fgGen (pickP s))).mpr (freelyIndependent_comp_injective freelyIndependent_fgGen hpick))
  let s4 : SocketIdx4 → Sum Bool Bool := fun | .h0 => .inl false | .h1 => .inl true | .b0 => .inr false | .b1 => .inr true
  have hs4 : Function.Injective s4 := fun x y h => by cases x <;> cases y <;> first | rfl | cases h
  apply (freelyIndependent_congr _).mp (freelyIndependent_comp_injective hprod hs4)
  intro k; cases k with
  | h0 | h1 => simp only [s4, fgEval_gen, emb, socket4]
  | b0 | b1 => simp only [s4, conjFamily, fgEval_conj, fgEval_gen, emb, socket4]; change fgConj (fgEval (fun x : ιB => fgGen x.1) uB) _ = _; rw [huB]; rfl

theorem theorem_checkDisjointOriginRank4_sound {H L : NatFanKey} (h : checkDisjointOriginRank4 H L = true) :
    CommRank4Free natOrigGen H L := by
  unfold checkDisjointOriginRank4 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', natBeq_eq_false_iff, wordAvoidsOrigin_eq_true_iff] at h
  rcases h with ⟨hne, havH | havL⟩
  · have hc := (theorem_rank4Free_conj_iff H.prefixElem _ _ _ _).mpr (commRank4Free_of_one_side_avoid hne (fgMul (fgInv H.prefixElem) L.prefixElem) havH)
    unfold CommRank4Free socketElem natOrigGen; simpa only [fgConj_conj, ← fgMul_assoc, fgMul_inv, fgOne_mul] using hc
  · apply theorem_commRank4Free_symm
    have hc := (theorem_rank4Free_conj_iff L.prefixElem _ _ _ _).mpr (commRank4Free_of_one_side_avoid hne.symm (fgMul (fgInv L.prefixElem) H.prefixElem) havL)
    unfold CommRank4Free socketElem natOrigGen; simpa only [fgConj_conj, ← fgMul_assoc, fgMul_inv, fgOne_mul] using hc

end FreeGroupAndKeys


/-! ============================================================================
    SECTION 2 — Constructive `PosRat`, Canonical `FracStack`, Thompson-`F+`
                `PosHomeo`, `StackOp` Equivariance & `BF` / `NB` Bridges
    ============================================================================ -/

section PosRatAndThompsonF

structure QPos where
  num : Nat
  den : Nat
  hnum : 0 < num
  hden : 0 < den
def QPos.equiv (a b : QPos) : Prop := a.num * b.den = b.num * a.den

instance QPos.setoid : Setoid QPos where
  r := QPos.equiv
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun {a b c} h1 h2 => by
    unfold QPos.equiv at *; have hm := congrArg (· * c.den) h1; dsimp only at hm
    have h1' : (a.num * c.den) * b.den = (b.num * c.den) * a.den := by
      rw [Nat.mul_right_comm a.num c.den b.den, hm, Nat.mul_right_comm b.num a.den c.den]
    rw [h2, Nat.mul_right_comm c.num b.den a.den] at h1'; exact Nat.eq_of_mul_eq_mul_right b.hden h1'⟩

def PosRat : Type := Quotient QPos.setoid
def PosRat.mkQ (n d : Nat) (hn : 0 < n) (hd : 0 < d) : PosRat := Quotient.mk QPos.setoid ⟨n, d, hn, hd⟩
def PosRat.one : PosRat := PosRat.mkQ 1 1 (by decide) (by decide)
def PosRat.two : PosRat := PosRat.mkQ 2 1 (by decide) (by decide)
def PosRat.halfOne : PosRat := PosRat.mkQ 1 2 (by decide) (by decide)

def QPos.addNat (k : Nat) (a : QPos) : QPos := ⟨k * a.den + a.num, a.den, Nat.add_pos_right _ a.hnum, a.hden⟩
def PosRat.addNat (k : Nat) (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.addNat k a)) fun a b h => Quotient.sound (by
    change QPos.equiv a b at h; change QPos.equiv (QPos.addNat k a) (QPos.addNat k b)
    unfold QPos.equiv QPos.addNat at *; rw [Nat.add_mul, Nat.add_mul, h, Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc])

def QPos.subOne (a : QPos) : QPos := if h : a.den < a.num then ⟨a.num - a.den, a.den, by omega, a.hden⟩ else a
def PosRat.subOne (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.subOne a)) fun a b h => Quotient.sound (by
    change QPos.equiv a b at h; change QPos.equiv (QPos.subOne a) (QPos.subOne b)
    unfold QPos.equiv at h; unfold QPos.subOne
    have hltOf : ∀ {x y z : Nat}, x * z < y * z → x < y := fun {x y z} hl =>
      match Nat.lt_or_ge x y with | Or.inl h' => h' | Or.inr hg => False.elim (Nat.not_le_of_gt hl (Nat.mul_le_mul_right z hg))
    have hiff : a.den < a.num ↔ b.den < b.num :=
      ⟨fun ha => hltOf (by rw [Nat.mul_comm b.den a.den]; exact h ▸ Nat.mul_lt_mul_of_pos_right ha b.hden),
       fun hb => hltOf (by rw [Nat.mul_comm a.den b.den]; exact h.symm ▸ Nat.mul_lt_mul_of_pos_right hb a.hden)⟩
    by_cases ha : a.den < a.num
    · have hb := hiff.mp ha; simp only [ha, hb, ↓reduceDIte, QPos.equiv]
      have h1 : (a.num - a.den) * b.den + a.den * b.den = a.num * b.den := by rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt ha)]
      have h2 : (b.num - b.den) * a.den + b.den * a.den = b.num * a.den := by rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hb)]
      have hc : a.den * b.den = b.den * a.den := Nat.mul_comm _ _; omega
    · simp only [ha, show ¬ b.den < b.num from fun hb => ha (hiff.mpr hb), ↓reduceDIte]; exact h)

def QPos.double (a : QPos) : QPos := ⟨2 * a.num, a.den, by have := a.hnum; omega, a.hden⟩
def PosRat.double (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.double a)) fun a b h => Quotient.sound (by
    change QPos.equiv a b at h; change QPos.equiv (QPos.double a) (QPos.double b)
    unfold QPos.equiv QPos.double at *; rw [Nat.mul_assoc, h, ← Nat.mul_assoc])

def QPos.half (a : QPos) : QPos := ⟨a.num, 2 * a.den, a.hnum, by have := a.hden; omega⟩
def PosRat.half (r : PosRat) : PosRat :=
  Quotient.liftOn r (fun a => Quotient.mk QPos.setoid (QPos.half a)) fun a b h => Quotient.sound (by
    change QPos.equiv a b at h; change QPos.equiv (QPos.half a) (QPos.half b)
    unfold QPos.equiv QPos.half at *; rw [Nat.mul_left_comm a.num 2 b.den, h, ← Nat.mul_left_comm b.num 2 a.den])

def QPos.leBool (a b : QPos) : Bool := decide (a.num * b.den ≤ b.num * a.den)
def PosRat.leBool (x y : PosRat) : Bool :=
  Quotient.liftOn₂ x y QPos.leBool fun a1 b1 a2 b2 ha hb => by
    change QPos.equiv a1 a2 at ha; change QPos.equiv b1 b2 at hb
    unfold QPos.equiv at ha hb; unfold QPos.leBool
    have hL : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
      calc (a1.num * b1.den) * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by rw [Nat.mul_assoc, Nat.mul_left_comm b1.den a2.den, ← Nat.mul_assoc]
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
        _ = (a2.num * b2.den) * (a1.den * b1.den) := by rw [Nat.mul_assoc, Nat.mul_comm b1.den b2.den, Nat.mul_left_comm a1.den b2.den, ← Nat.mul_assoc]
    have hR : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
      calc (b1.num * a1.den) * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by rw [Nat.mul_assoc, Nat.mul_comm a2.den b2.den, Nat.mul_left_comm a1.den b2.den, ← Nat.mul_assoc]
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
        _ = (b2.num * a2.den) * (a1.den * b1.den) := by rw [Nat.mul_assoc, Nat.mul_comm a1.den a2.den, Nat.mul_left_comm b1.den a2.den, ← Nat.mul_assoc, Nat.mul_comm b1.den a1.den]
    have hiff : a1.num * b1.den ≤ b1.num * a1.den ↔ a2.num * b2.den ≤ b2.num * a2.den :=
      ⟨fun h1 => Nat.le_of_mul_le_mul_right (by rw [← hL, ← hR]; exact Nat.mul_le_mul_right _ h1) (Nat.mul_pos a1.hden b1.hden),
       fun h1 => Nat.le_of_mul_le_mul_right (by rw [hL, hR]; exact Nat.mul_le_mul_right _ h1) (Nat.mul_pos a2.hden b2.hden)⟩
    by_cases h1 : a1.num * b1.den ≤ b1.num * a1.den
    · simp [h1, hiff.mp h1]
    · simp [h1, show ¬ a2.num * b2.den ≤ b2.num * a2.den from fun c => h1 (hiff.mpr c)]

def PosRat.le (x y : PosRat) : Prop := PosRat.leBool x y = true
def PosRat.lt (x y : PosRat) : Prop := PosRat.leBool y x = false
instance : LE PosRat := ⟨PosRat.le⟩
instance : LT PosRat := ⟨PosRat.lt⟩
instance (x y : PosRat) : Decidable (x ≤ y) := inferInstanceAs (Decidable (PosRat.leBool x y = true))
instance (x y : PosRat) : Decidable (x < y) := inferInstanceAs (Decidable (PosRat.leBool y x = false))

theorem PosRat.le_refl (x : PosRat) : x ≤ x := Quotient.inductionOn x fun _ => decide_eq_true (Nat.le_refl _)
theorem PosRat.le_antisymm {x y : PosRat} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  Quotient.inductionOn₂ x y (fun a b h1 h2 => Quotient.sound (show a.num * b.den = b.num * a.den by
    have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega)) h1 h2
instance : DecidableEq PosRat := fun x y =>
  if h1 : x ≤ y then if h2 : y ≤ x then isTrue (PosRat.le_antisymm h1 h2) else isFalse (fun e => h2 (e ▸ PosRat.le_refl x))
  else isFalse (fun e => h1 (e ▸ PosRat.le_refl x))
theorem PosRat.le_trans {x y z : PosRat} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z :=
  Quotient.inductionOn₃ x y z (fun a b c h1 h2 => decide_eq_true (by
    have hm1 := Nat.mul_le_mul_right c.den (of_decide_eq_true h1)
    have hm2 := Nat.mul_le_mul_right a.den (of_decide_eq_true h2)
    rw [Nat.mul_right_comm a.num b.den c.den, Nat.mul_right_comm b.num a.den c.den] at hm1
    rw [Nat.mul_right_comm c.num b.den a.den] at hm2
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hm1 hm2) b.hden)) h1 h2
theorem PosRat.le_total (x y : PosRat) : x ≤ y ∨ y ≤ x :=
  Quotient.inductionOn₂ x y fun a b => if h : a.num * b.den ≤ b.num * a.den then Or.inl (decide_eq_true h) else Or.inr (decide_eq_true (by omega))
theorem PosRat.lt_iff_not_le {x y : PosRat} : x < y ↔ ¬ (y ≤ x) := by
  change PosRat.leBool y x = false ↔ ¬ (PosRat.leBool y x = true)
  cases PosRat.leBool y x <;> simp
theorem PosRat.le_of_lt {x y : PosRat} (h : x < y) : x ≤ y :=
  (PosRat.le_total x y).elim id fun hg => False.elim ((PosRat.lt_iff_not_le.mp h) hg)
theorem PosRat.lt_of_le_of_ne {x y : PosRat} (hle : x ≤ y) (hne : x ≠ y) : x < y :=
  PosRat.lt_iff_not_le.mpr fun hyx => hne (PosRat.le_antisymm hle hyx)
theorem PosRat.lt_irrefl (x : PosRat) : ¬ (x < x) := fun h => (PosRat.lt_iff_not_le.mp h) (PosRat.le_refl x)
theorem PosRat.lt_trans {x y z : PosRat} (h1 : x < y) (h2 : y < z) : x < z :=
  PosRat.lt_iff_not_le.mpr fun hzx => (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans (PosRat.le_of_lt h2) hzx)
theorem PosRat.lt_of_lt_of_le {x y z : PosRat} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  PosRat.lt_iff_not_le.mpr fun hzx => (PosRat.lt_iff_not_le.mp h1) (PosRat.le_trans h2 hzx)
theorem PosRat.lt_of_le_of_lt {x y z : PosRat} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  PosRat.lt_iff_not_le.mpr fun hzx => (PosRat.lt_iff_not_le.mp h2) (PosRat.le_trans hzx h1)
theorem PosRat.lt_trich (x y : PosRat) : x < y ∨ x = y ∨ y < x := by
  by_cases h1 : x ≤ y
  · by_cases h2 : y ≤ x
    · exact Or.inr (Or.inl (PosRat.le_antisymm h1 h2))
    · exact Or.inl (PosRat.lt_iff_not_le.mpr h2)
  · exact Or.inr (Or.inr (PosRat.lt_iff_not_le.mpr h1))

theorem PosRat.one_lt_two : PosRat.one < PosRat.two := by decide
theorem PosRat.halfOne_lt_one : PosRat.halfOne < PosRat.one := by decide
theorem PosRat.addNat_one_one : PosRat.addNat 1 PosRat.one = PosRat.two := Quotient.sound rfl
theorem PosRat.double_one : PosRat.double PosRat.one = PosRat.two := Quotient.sound rfl
theorem PosRat.half_one : PosRat.half PosRat.one = PosRat.halfOne := Quotient.sound rfl
theorem PosRat.half_two : PosRat.half PosRat.two = PosRat.one := Quotient.sound rfl
theorem PosRat.subOne_two : PosRat.subOne PosRat.two = PosRat.one := Quotient.sound rfl
theorem PosRat.addNat_zero (r : PosRat) : PosRat.addNat 0 r = r :=
  Quotient.inductionOn r fun a => Quotient.sound (by change (0 * a.den + a.num) * a.den = a.num * a.den; simp)
theorem PosRat.addNat_add (j k : Nat) (r : PosRat) : PosRat.addNat j (PosRat.addNat k r) = PosRat.addNat (j + k) r :=
  Quotient.inductionOn r fun a => Quotient.sound (by change (j * a.den + (k * a.den + a.num)) * a.den = ((j + k) * a.den + a.num) * a.den; rw [Nat.add_mul j k, Nat.add_assoc])
theorem PosRat.subOne_addNat_one (r : PosRat) : PosRat.subOne (PosRat.addNat 1 r) = r :=
  Quotient.inductionOn r fun a => Quotient.sound (by
    change QPos.equiv (QPos.addNat 1 a).subOne a
    have hlt : a.den < 1 * a.den + a.num := by have := a.hnum; omega
    unfold QPos.equiv QPos.subOne QPos.addNat; simp only [hlt, ↓reduceDIte]; rw [show 1 * a.den + a.num - a.den = a.num by omega])
theorem PosRat.addNat_one_subOne {x : PosRat} (h : PosRat.one < x) : PosRat.addNat 1 (PosRat.subOne x) = x :=
  Quotient.inductionOn x (fun a h => Quotient.sound (by
    change QPos.equiv (QPos.addNat 1 a.subOne) a
    have hlt : a.den < a.num := by have h' := of_decide_eq_false h; change ¬ (a.num * 1 ≤ 1 * a.den) at h'; omega
    unfold QPos.equiv QPos.addNat QPos.subOne; simp only [hlt, ↓reduceDIte]; rw [show 1 * a.den + (a.num - a.den) = a.num by omega])) h
theorem PosRat.one_lt_addNat_one (r : PosRat) : PosRat.one < PosRat.addNat 1 r :=
  Quotient.inductionOn r fun a => decide_eq_false (by change ¬ ((1 * a.den + a.num) * 1 ≤ 1 * a.den); have := a.hnum; omega)
theorem PosRat.one_lt_addNat_succ (k : Nat) (r : PosRat) : PosRat.one < PosRat.addNat (k + 1) r := by
  rw [Nat.add_comm k 1, ← PosRat.addNat_add]; exact PosRat.one_lt_addNat_one _
theorem PosRat.addNat_le_addNat (k : Nat) {x y : PosRat} : PosRat.addNat k x ≤ PosRat.addNat k y ↔ x ≤ y :=
  Quotient.inductionOn₂ x y fun a b => by
    have h1 : k * a.den * b.den = k * b.den * a.den := by rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
    exact ⟨fun h => decide_eq_true (by have h' := of_decide_eq_true h; dsimp only [QPos.addNat] at h'; rw [Nat.add_mul, Nat.add_mul, h1] at h'; omega),
           fun h => decide_eq_true (by have h' := of_decide_eq_true h; change (k * a.den + a.num) * b.den ≤ (k * b.den + b.num) * a.den; rw [Nat.add_mul, Nat.add_mul, h1]; omega)⟩
theorem PosRat.addNat_lt_addNat (k : Nat) {x y : PosRat} : PosRat.addNat k x < PosRat.addNat k y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.addNat_le_addNat]
theorem PosRat.addNat_inj (k : Nat) {x y : PosRat} (h : PosRat.addNat k x = PosRat.addNat k y) : x = y :=
  PosRat.le_antisymm ((PosRat.addNat_le_addNat k).mp (h ▸ PosRat.le_refl _)) ((PosRat.addNat_le_addNat k).mp (h.symm ▸ PosRat.le_refl _))
theorem PosRat.subOne_le_subOne {x y : PosRat} (hx : PosRat.one < x) (hy : PosRat.one < y) : PosRat.subOne x ≤ PosRat.subOne y ↔ x ≤ y := by
  rw [← PosRat.addNat_le_addNat 1, PosRat.addNat_one_subOne hx, PosRat.addNat_one_subOne hy]
theorem PosRat.double_half (r : PosRat) : PosRat.double (PosRat.half r) = r :=
  Quotient.inductionOn r fun a => Quotient.sound (by change (2 * a.num) * a.den = a.num * (2 * a.den); rw [Nat.mul_left_comm a.num 2 a.den, Nat.mul_assoc])
theorem PosRat.half_double (r : PosRat) : PosRat.half (PosRat.double r) = r :=
  Quotient.inductionOn r fun a => Quotient.sound (by change (2 * a.num) * a.den = a.num * (2 * a.den); rw [Nat.mul_left_comm a.num 2 a.den, Nat.mul_assoc])
theorem PosRat.double_le_double {x y : PosRat} : PosRat.double x ≤ PosRat.double y ↔ x ≤ y :=
  Quotient.inductionOn₂ x y fun a b =>
    ⟨fun h => decide_eq_true (by have h' := of_decide_eq_true h; dsimp only [QPos.double] at h'; rw [Nat.mul_assoc, Nat.mul_assoc] at h'; omega),
     fun h => decide_eq_true (by have h' := of_decide_eq_true h; change (2 * a.num) * b.den ≤ (2 * b.num) * a.den; rw [Nat.mul_assoc, Nat.mul_assoc]; omega)⟩
theorem PosRat.half_le_half {x y : PosRat} : PosRat.half x ≤ PosRat.half y ↔ x ≤ y := by
  rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_half]
theorem PosRat.half_lt_half {x y : PosRat} : PosRat.half x < PosRat.half y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, PosRat.half_le_half]
theorem PosRat.half_le_one_iff {x : PosRat} : PosRat.half x ≤ PosRat.one ↔ x ≤ PosRat.two := by
  rw [← PosRat.double_le_double, PosRat.double_half, PosRat.double_one]
theorem PosRat.double_le_two_iff {x : PosRat} : PosRat.double x ≤ PosRat.two ↔ x ≤ PosRat.one := by
  rw [← PosRat.double_one, PosRat.double_le_double]
theorem PosRat.two_lt_addNat_one_of_one_lt {x : PosRat} (h : PosRat.one < x) : PosRat.two < PosRat.addNat 1 x := by
  rw [← PosRat.addNat_one_one, PosRat.addNat_lt_addNat]; exact h
theorem PosRat.lt_addNat_one_of_le_one {x : PosRat} (hx : x ≤ PosRat.one) (y : PosRat) : x < PosRat.addNat 1 y :=
  PosRat.lt_of_le_of_lt hx (PosRat.one_lt_addNat_one y)

/-! ### Canonical Fraction Stacks (`FracStack`) -/

def stripOnes : List Bool → List Bool
  | [] => []
  | false :: rest => false :: stripOnes rest
  | true :: rest => match stripOnes rest with | [] => [] | s => true :: s

private theorem canon_of_cons_false {r : List Bool} (h : stripOnes (false :: r) = false :: r) : stripOnes r = r := by
  simp only [stripOnes] at h; injection h
private theorem canon_of_cons_true {r : List Bool} (h : stripOnes (true :: r) = true :: r) : r ≠ [] ∧ stripOnes r = r := by
  simp only [stripOnes] at h; cases hs : stripOnes r with
  | nil => rw [hs] at h; cases h
  | cons _ _ => rw [hs] at h; injection h with _ hr; exact ⟨fun hc => (by rw [hc] at hr; cases hr), hr⟩
private theorem canon_cons_false {r : List Bool} (h : stripOnes r = r) : stripOnes (false :: r) = false :: r := by simp only [stripOnes, h]
private theorem canon_cons_true_of_ne_nil {r : List Bool} (h : stripOnes r = r) (hn : r ≠ []) : stripOnes (true :: r) = true :: r := by
  cases r with | nil => exact False.elim (hn rfl) | cons _ _ => simp only [stripOnes, h]

structure FracStack where
  slot : Nat
  stk : List Bool
  canon : stripOnes stk = stk
  deriving DecidableEq, Repr
theorem FracStack.ext {a b : FracStack} (hs : a.slot = b.slot) (hstk : a.stk = b.stk) : a = b := by cases a; cases b; cases hs; cases hstk; rfl
def FracStack.origin : FracStack := ⟨0, [], rfl⟩
def FracStack.liftSlot1 (st : FracStack) : FracStack := ⟨st.slot + 1, st.stk, st.canon⟩
def fracPosVal : List Bool → PosRat
  | [] => PosRat.one | false :: r => PosRat.half (fracPosVal r) | true :: r => PosRat.half (PosRat.addNat 1 (fracPosVal r))
def evalStack (st : FracStack) : PosRat := PosRat.addNat st.slot (fracPosVal st.stk)

theorem fracPosVal_le_one (bs : List Bool) : fracPosVal bs ≤ PosRat.one := by
  induction bs with
  | nil => exact PosRat.le_refl _
  | cons b tl ih => cases b with
    | false => exact PosRat.le_trans (PosRat.half_le_half.mpr ih) (PosRat.le_of_lt (PosRat.half_one ▸ PosRat.halfOne_lt_one))
    | true => change PosRat.half (PosRat.addNat 1 (fracPosVal tl)) ≤ PosRat.one; rw [PosRat.half_le_one_iff, ← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr ih

theorem fracPosVal_eq_one_iff {bs : List Bool} (hcan : stripOnes bs = bs) : fracPosVal bs = PosRat.one ↔ bs = [] := by
  have hlt : ∀ {xs : List Bool}, stripOnes xs = xs → xs ≠ [] → fracPosVal xs < PosRat.one := by
    intro xs; induction xs with
    | nil => intro _ hn; exact False.elim (hn rfl)
    | cons b r ih => intro hc _; cases b with
      | false => exact PosRat.lt_of_le_of_lt (by rw [← PosRat.half_one]; exact PosRat.half_le_half.mpr (fracPosVal_le_one r)) PosRat.halfOne_lt_one
      | true =>
        have ⟨hnR, hcR⟩ := canon_of_cons_true hc
        change PosRat.half (PosRat.addNat 1 (fracPosVal r)) < PosRat.one
        rw [← PosRat.half_two, PosRat.half_lt_half, ← PosRat.addNat_one_one, PosRat.addNat_lt_addNat]; exact ih hcR hnR
  exact ⟨fun heq => (by cases bs with | nil => rfl | cons _ _ => exact False.elim (PosRat.lt_irrefl _ (heq ▸ hlt hcan (List.cons_ne_nil _ _)))),
         fun h => by rw [h]; rfl⟩

theorem evalStack_origin : evalStack FracStack.origin = PosRat.one := PosRat.addNat_zero _
theorem evalStack_liftSlot1 (st : FracStack) : evalStack (FracStack.liftSlot1 st) = PosRat.addNat 1 (evalStack st) := by
  unfold evalStack FracStack.liftSlot1; dsimp only; rw [PosRat.addNat_add, Nat.add_comm 1 st.slot]
theorem evalStack_le_one_iff (st : FracStack) : evalStack st ≤ PosRat.one ↔ st.slot = 0 := by
  unfold evalStack; cases hs : st.slot with
  | zero => rw [PosRat.addNat_zero]; exact ⟨fun _ => rfl, fun _ => fracPosVal_le_one st.stk⟩
  | succ k => exact ⟨fun h => False.elim ((PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_succ k _)) h), fun h => False.elim (Nat.noConfusion h)⟩
theorem evalStack_gt_one_iff (st : FracStack) : PosRat.one < evalStack st ↔ 0 < st.slot := by
  rw [PosRat.lt_iff_not_le, evalStack_le_one_iff]; constructor <;> omega

theorem evalStack_injective {a b : FracStack} (h : evalStack a = evalStack b) : a = b := by
  have hstk : ∀ {s1 s2 : List Bool}, stripOnes s1 = s1 → stripOnes s2 = s2 → fracPosVal s1 = fracPosVal s2 → s1 = s2 := by
    intro s1; induction s1 with
    | nil => intro s2 _ h2 e; exact ((fracPosVal_eq_one_iff h2).mp e.symm).symm
    | cons b1 r1 ih =>
      intro s2 h1 h2 e; cases s2 with
      | nil => exact False.elim (List.noConfusion ((fracPosVal_eq_one_iff h1).mp e))
      | cons b2 r2 =>
        cases b1 <;> cases b2
        · rw [ih (canon_of_cons_false h1) (canon_of_cons_false h2) (by simpa only [fracPosVal, PosRat.double_half] using congrArg PosRat.double e)]
        · have hl := PosRat.half_lt_half.mpr (PosRat.lt_addNat_one_of_le_one (fracPosVal_le_one r1) (fracPosVal r2))
          change fracPosVal (false :: r1) < fracPosVal (true :: r2) at hl; rw [e] at hl; exact False.elim (PosRat.lt_irrefl _ hl)
        · have hl := PosRat.half_lt_half.mpr (PosRat.lt_addNat_one_of_le_one (fracPosVal_le_one r2) (fracPosVal r1))
          change fracPosVal (false :: r2) < fracPosVal (true :: r1) at hl; rw [← e] at hl; exact False.elim (PosRat.lt_irrefl _ hl)
        · rw [ih (canon_of_cons_true h1).2 (canon_of_cons_true h2).2 (PosRat.addNat_inj 1 (by simpa only [fracPosVal, PosRat.double_half] using congrArg PosRat.double e))]
  have hslotLt : ∀ {i j : Nat}, i < j → ∀ x y, PosRat.addNat i (fracPosVal x) < PosRat.addNat j (fracPosVal y) := fun {i j} hi x y => by
    rw [show j = i + (j - i) by omega, ← PosRat.addNat_add, PosRat.addNat_lt_addNat, show j - i = (j - i - 1) + 1 by omega]
    exact PosRat.lt_of_le_of_lt (fracPosVal_le_one x) (PosRat.one_lt_addNat_succ _ _)
  have hslot : a.slot = b.slot := by
    by_cases h1 : a.slot < b.slot
    · have hlt : evalStack a < evalStack b := hslotLt h1 a.stk b.stk; rw [h] at hlt; exact False.elim (PosRat.lt_irrefl _ hlt)
    · by_cases h2 : b.slot < a.slot
      · have hlt : evalStack b < evalStack a := hslotLt h2 b.stk a.stk; rw [h] at hlt; exact False.elim (PosRat.lt_irrefl _ hlt)
      · omega
  unfold evalStack at h; rw [hslot] at h
  exact FracStack.ext hslot (hstk a.canon b.canon (PosRat.addNat_inj b.slot h))
theorem evalStack_eq_iff (a b : FracStack) : evalStack a = evalStack b ↔ a = b := ⟨evalStack_injective, congrArg evalStack⟩

/-! ### Thompson-`F+` `PosHomeo`, `StackOp` & `BF`/`NB` Bridges -/

structure PosHomeo where
  fwd     : PosRat → PosRat
  bwd     : PosRat → PosRat
  fwd_bwd : ∀ x, fwd (bwd x) = x
  bwd_fwd : ∀ x, bwd (fwd x) = x
  mono    : ∀ {x y}, x ≤ y → fwd x ≤ fwd y

theorem PosHomeo.fwd_inj (f : PosHomeo) {x y : PosRat} (h : f.fwd x = f.fwd y) : x = y := by
  have h1 := congrArg f.bwd h; rwa [f.bwd_fwd, f.bwd_fwd] at h1
theorem PosHomeo.bwd_mono (f : PosHomeo) {x y : PosRat} (h : x ≤ y) : f.bwd x ≤ f.bwd y :=
  (PosRat.le_total (f.bwd x) (f.bwd y)).elim id fun hg => by
    rw [PosRat.le_antisymm h (by simpa [f.fwd_bwd] using f.mono hg)]; exact PosRat.le_refl _
theorem PosHomeo.strictMono (f : PosHomeo) {x y : PosRat} (h : x < y) : f.fwd x < f.fwd y :=
  PosRat.lt_of_le_of_ne (f.mono (PosRat.le_of_lt h)) fun e => PosRat.lt_irrefl x ((f.fwd_inj e) ▸ h)
theorem PosHomeo.bwd_strictMono (f : PosHomeo) {x y : PosRat} (h : x < y) : f.bwd x < f.bwd y :=
  PosRat.lt_of_le_of_ne (f.bwd_mono (PosRat.le_of_lt h)) fun e => PosRat.lt_irrefl x (by
    have hc := congrArg f.fwd e; rw [f.fwd_bwd, f.fwd_bwd] at hc; exact hc ▸ h)
theorem PosHomeo.fwd_le_iff (f : PosHomeo) (x y : PosRat) : f.fwd x ≤ f.fwd y ↔ x ≤ y :=
  ⟨fun h => by simpa [f.bwd_fwd] using f.bwd_mono h, f.mono⟩
theorem PosHomeo.fwd_lt_iff (f : PosHomeo) (x y : PosRat) : f.fwd x < f.fwd y ↔ x < y := by
  rw [PosRat.lt_iff_not_le, PosRat.lt_iff_not_le, f.fwd_le_iff]

def HomeoEq (u v : PosHomeo) : Prop := ∀ t : PosRat, u.fwd t = v.fwd t
theorem HomeoEq.refl (u : PosHomeo) : HomeoEq u u := fun _ => rfl
theorem HomeoEq.symm {u v : PosHomeo} (h : HomeoEq u v) : HomeoEq v u := fun t => (h t).symm
theorem HomeoEq.trans {u v w : PosHomeo} (h1 : HomeoEq u v) (h2 : HomeoEq v w) : HomeoEq u w := fun t => (h1 t).trans (h2 t)
theorem HomeoEq.bwd_eq {u v : PosHomeo} (h : HomeoEq u v) (t : PosRat) : u.bwd t = v.bwd t :=
  u.fwd_inj (by rw [u.fwd_bwd, h (v.bwd t), v.fwd_bwd])

def PosHomeo.id : PosHomeo := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl, fun h => h⟩
def PosHomeo.inv (f : PosHomeo) : PosHomeo := ⟨f.bwd, f.fwd, f.bwd_fwd, f.fwd_bwd, fun h => f.bwd_mono h⟩
def PosHomeo.comp (u v : PosHomeo) : PosHomeo :=
  ⟨fun x => v.fwd (u.fwd x), fun x => u.bwd (v.bwd x), fun x => by dsimp only; rw [u.fwd_bwd, v.fwd_bwd],
   fun x => by dsimp only; rw [v.bwd_fwd, u.bwd_fwd], fun h => v.mono (u.mono h)⟩
theorem HomeoEq.inv {u v : PosHomeo} (h : HomeoEq u v) : HomeoEq u.inv v.inv := fun t => h.bwd_eq t
theorem HomeoEq.comp {u1 u2 v1 v2 : PosHomeo} (hu : HomeoEq u1 u2) (hv : HomeoEq v1 v2) :
    HomeoEq (PosHomeo.comp u1 v1) (PosHomeo.comp u2 v2) := fun t => by change v1.fwd (u1.fwd t) = v2.fwd (u2.fwd t); rw [hu t, hv (u2.fwd t)]

def iterateHomeo (w : PosHomeo) : Nat → PosHomeo | 0 => PosHomeo.id | k + 1 => PosHomeo.comp (iterateHomeo w k) w

def genx : PosHomeo where
  fwd t := if t ≤ PosRat.one then PosRat.double t else PosRat.addNat 1 t
  bwd t := if t ≤ PosRat.two then PosRat.half t else PosRat.subOne t
  fwd_bwd t := by
    by_cases ht : t ≤ PosRat.two
    · simp only [ht, ↓reduceIte, PosRat.half_le_one_iff.mpr ht, PosRat.double_half]
    · have h2t := PosRat.lt_iff_not_le.mpr ht; have h1t := PosRat.lt_trans PosRat.one_lt_two h2t
      have h1s : PosRat.one < PosRat.subOne t := by rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1t, PosRat.addNat_one_one]; exact h2t
      simp only [ht, ↓reduceIte, PosRat.lt_iff_not_le.mp h1s, PosRat.addNat_one_subOne h1t]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte, PosRat.double_le_two_iff.mpr ht, PosRat.half_double]
    · simp only [ht, ↓reduceIte, PosRat.lt_iff_not_le.mp (PosRat.two_lt_addNat_one_of_one_lt (PosRat.lt_iff_not_le.mpr ht)), PosRat.subOne_addNat_one]
  mono {a b} hab := by
    by_cases ha : a ≤ PosRat.one
    · by_cases hb : b ≤ PosRat.one
      · simp only [ha, hb, ↓reduceIte]; exact PosRat.double_le_double.mpr hab
      · simp only [ha, hb, ↓reduceIte]
        exact PosRat.le_trans (PosRat.double_le_two_iff.mpr ha) (PosRat.le_of_lt (PosRat.two_lt_addNat_one_of_one_lt (PosRat.lt_iff_not_le.mpr hb)))
    · simp only [ha, show ¬ b ≤ PosRat.one from fun h => ha (PosRat.le_trans hab h), ↓reduceIte]; exact (PosRat.addNat_le_addNat 1).mpr hab

def genX : PosHomeo := genx.inv

def liftHomeo (w : PosHomeo) : PosHomeo where
  fwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.fwd (PosRat.subOne t))
  bwd t := if t ≤ PosRat.one then t else PosRat.addNat 1 (w.bwd (PosRat.subOne t))
  fwd_bwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte, PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _), PosRat.subOne_addNat_one, w.fwd_bwd, PosRat.addNat_one_subOne (PosRat.lt_iff_not_le.mpr ht)]
  bwd_fwd t := by
    by_cases ht : t ≤ PosRat.one
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte, PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one _), PosRat.subOne_addNat_one, w.bwd_fwd, PosRat.addNat_one_subOne (PosRat.lt_iff_not_le.mpr ht)]
  mono {a b} hab := by
    by_cases ha : a ≤ PosRat.one
    · by_cases hb : b ≤ PosRat.one
      · simp only [ha, hb, ↓reduceIte]; exact hab
      · simp only [ha, hb, ↓reduceIte]; exact PosRat.le_trans ha (PosRat.le_of_lt (PosRat.one_lt_addNat_one _))
    · have hb : ¬ b ≤ PosRat.one := fun h => ha (PosRat.le_trans hab h); simp only [ha, hb, ↓reduceIte]
      exact (PosRat.addNat_le_addNat 1).mpr (w.mono ((PosRat.subOne_le_subOne (PosRat.lt_iff_not_le.mpr ha) (PosRat.lt_iff_not_le.mpr hb)).mpr hab))

theorem HomeoEq.liftHomeo {u v : PosHomeo} (h : HomeoEq u v) : HomeoEq (liftHomeo u) (liftHomeo v) := fun t => by
  change (if t ≤ PosRat.one then t else PosRat.addNat 1 (u.fwd (PosRat.subOne t))) =
         (if t ≤ PosRat.one then t else PosRat.addNat 1 (v.fwd (PosRat.subOne t)))
  by_cases ht : t ≤ PosRat.one
  · simp only [ht, ↓reduceIte]
  · simp only [ht, ↓reduceIte]; exact congrArg (PosRat.addNat 1) (h _)
def liftHomeoIter : Nat → PosHomeo → PosHomeo | 0, w => w | d + 1, w => liftHomeo (liftHomeoIter d w)
theorem HomeoEq.liftHomeoIter (d : Nat) {u v : PosHomeo} (h : HomeoEq u v) : HomeoEq (liftHomeoIter d u) (liftHomeoIter d v) := by
  induction d with | zero => exact h | succ _ ih => exact ih.liftHomeo
private theorem liftHomeoIter_inv (r : Nat) (w : PosHomeo) : HomeoEq (liftHomeoIter r w).inv (liftHomeoIter r w.inv) := by
  induction r with
  | zero => exact HomeoEq.refl _
  | succ q ih => intro t; unfold liftHomeoIter liftHomeo PosHomeo.inv; dsimp only; by_cases ht : t ≤ PosRat.one
                 · simp only [ht, ↓reduceIte]
                 · simp only [ht, ↓reduceIte]; exact congrArg (PosRat.addNat 1) (ih _)
def genxAt (m : Nat) : PosHomeo := liftHomeoIter m genx
def bshiftHomeo (m : Nat) (k : Int) : PosHomeo :=
  if 0 ≤ k then iterateHomeo (genxAt m) k.toNat else iterateHomeo (genxAt m).inv (-k).toNat

inductive BridgeMode where | bf | nb deriving DecidableEq, Repr
def betaFreeBridge (w : PosHomeo) : PosHomeo := PosHomeo.comp (liftHomeo w) genX
def nativeBetaBridge (w : PosHomeo) : PosHomeo :=
  if w.fwd PosRat.one ≤ PosRat.one then PosHomeo.comp genX w else betaFreeBridge w
def opBridge : BridgeMode → PosHomeo → PosHomeo | .bf, w => betaFreeBridge w | .nb, w => nativeBetaBridge w
def dupLamFan (wb w : PosHomeo) : PosHomeo := PosHomeo.comp genx (liftHomeo (PosHomeo.comp wb w.inv))

theorem genx_eval_le_one {t : PosRat} (ht : t ≤ PosRat.one) : genx.fwd t = PosRat.double t := if_pos ht
theorem genx_eval_ge_one {t : PosRat} (ht : PosRat.one ≤ t) : genx.fwd t = PosRat.addNat 1 t := by
  by_cases h1 : t ≤ PosRat.one
  · rw [PosRat.le_antisymm h1 ht, genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, PosRat.addNat_one_one]
  · exact if_neg h1
theorem genX_eval_le_two {t : PosRat} (ht : t ≤ PosRat.two) : genX.fwd t = PosRat.half t := if_pos ht
theorem genX_eval_ge_two {t : PosRat} (ht : PosRat.two ≤ t) : genX.fwd t = PosRat.subOne t := by
  by_cases h2 : t ≤ PosRat.two
  · rw [PosRat.le_antisymm h2 ht, genX_eval_le_two (PosRat.le_refl _), PosRat.half_two, PosRat.subOne_two]
  · exact if_neg h2
theorem liftHomeo_eval_le_one (w : PosHomeo) {t : PosRat} (ht : t ≤ PosRat.one) : (liftHomeo w).fwd t = t := if_pos ht
theorem liftHomeo_eval_gt_one (w : PosHomeo) {t : PosRat} (ht : PosRat.one < t) : (liftHomeo w).fwd t = PosRat.addNat 1 (w.fwd (PosRat.subOne t)) :=
  if_neg (PosRat.lt_iff_not_le.mp ht)
theorem liftHomeo_eval_addNat_one (w : PosHomeo) (u : PosRat) : (liftHomeo w).fwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.fwd u) := by
  rw [liftHomeo_eval_gt_one w (PosRat.one_lt_addNat_one u), PosRat.subOne_addNat_one]
theorem liftHomeo_bwd_addNat_one (w : PosHomeo) (u : PosRat) : (liftHomeo w).bwd (PosRat.addNat 1 u) = PosRat.addNat 1 (w.bwd u) := by
  change (if PosRat.addNat 1 u ≤ PosRat.one then _ else _) = _; rw [if_neg (PosRat.lt_iff_not_le.mp (PosRat.one_lt_addNat_one u)), PosRat.subOne_addNat_one]
theorem dupLamFan_at_one (wb w : PosHomeo) : (dupLamFan wb w).fwd PosRat.one = PosRat.addNat 1 (w.bwd (wb.fwd PosRat.one)) := by
  change (liftHomeo (PosHomeo.comp wb w.inv)).fwd (genx.fwd PosRat.one) = _
  rw [genx_eval_le_one (PosRat.le_refl _), PosRat.double_one, ← PosRat.addNat_one_one, liftHomeo_eval_addNat_one]; rfl
theorem theorem_opBridge_congr (mode : BridgeMode) {u v : PosHomeo} (h : HomeoEq u v) : HomeoEq (opBridge mode u) (opBridge mode v) := by
  cases mode with
  | bf => exact h.liftHomeo.comp (HomeoEq.refl genX)
  | nb => unfold opBridge nativeBetaBridge; dsimp only; rw [h PosRat.one]; by_cases h1 : v.fwd PosRat.one ≤ PosRat.one
          · rw [if_pos h1, if_pos h1]; exact (HomeoEq.refl genX).comp h
          · rw [if_neg h1, if_neg h1]; exact h.liftHomeo.comp (HomeoEq.refl genX)

/-- High-Ray exact backward shift law for BOTH `BF` and `NB` bridges (`∀ t ≥ 1, B⁻¹(t) = 1 + w⁻¹(t)`). -/
theorem opBridge_highRay_bwd (mode : BridgeMode) (w : PosHomeo) {t : PosRat} (ht : PosRat.one ≤ t) :
    (opBridge mode w).bwd t = PosRat.addNat 1 (w.bwd t) := by
  cases mode with
  | bf => change (liftHomeo w).bwd (genx.fwd t) = _; rw [genx_eval_ge_one ht, liftHomeo_bwd_addNat_one]
  | nb =>
    unfold opBridge nativeBetaBridge; dsimp only; by_cases hw : w.fwd PosRat.one ≤ PosRat.one
    · rw [if_pos hw]; change genx.fwd (w.bwd t) = _; exact genx_eval_ge_one (by simpa [w.bwd_fwd] using w.bwd_mono (PosRat.le_trans hw ht))
    · rw [if_neg hw]; change (liftHomeo w).bwd (genx.fwd t) = _; rw [genx_eval_ge_one ht, liftHomeo_bwd_addNat_one]

theorem opBridge_at_one_le_one (mode : BridgeMode) (w : PosHomeo) : (opBridge mode w).fwd PosRat.one ≤ PosRat.one := by
  have h1 : PosRat.one < (opBridge mode w).bwd PosRat.one := by
    rw [opBridge_highRay_bwd mode w (PosRat.le_refl _)]; exact PosRat.one_lt_addNat_one _
  have hm := (opBridge mode w).mono (PosRat.le_of_lt h1)
  rwa [(opBridge mode w).fwd_bwd] at hm

theorem opBridge_gt_one_iff (mode : BridgeMode) (w : PosHomeo) {s : PosRat} (hs : PosRat.one < s) :
    PosRat.one < (opBridge mode w).fwd s ↔ PosRat.one < w.fwd (PosRat.subOne s) := by
  let B := opBridge mode w
  have h1 : PosRat.one < B.fwd s ↔ B.bwd PosRat.one < s := ⟨fun h => by simpa [B.bwd_fwd] using B.bwd_strictMono h, fun h => by simpa [B.fwd_bwd] using B.strictMono h⟩
  have h2 : PosRat.one < w.fwd (PosRat.subOne s) ↔ w.bwd PosRat.one < PosRat.subOne s := ⟨fun h => by simpa [w.bwd_fwd] using w.bwd_strictMono h, fun h => by simpa [w.fwd_bwd] using w.strictMono h⟩
  rw [h1, h2, opBridge_highRay_bwd mode w (PosRat.le_refl _)]
  have h3 : PosRat.addNat 1 (w.bwd PosRat.one) < s ↔ PosRat.addNat 1 (w.bwd PosRat.one) < PosRat.addNat 1 (PosRat.subOne s) := by
    rw [PosRat.addNat_one_subOne hs]
  rw [h3, PosRat.addNat_lt_addNat]

theorem opBridge_fwd_eq_of_gt_one (mode : BridgeMode) (w : PosHomeo) {s : PosRat}
    (hs : PosRat.one < s) (hB : PosRat.one < (opBridge mode w).fwd s) :
    (opBridge mode w).fwd s = w.fwd (PosRat.subOne s) := by
  have hb := opBridge_highRay_bwd mode w (PosRat.le_of_lt ((opBridge_gt_one_iff mode w hs).mp hB))
  rw [w.bwd_fwd, PosRat.addNat_one_subOne hs] at hb
  simpa [(opBridge mode w).fwd_bwd] using (congrArg (opBridge mode w).fwd hb).symm

theorem iterGenx_bwd_le_one_of_le_one (m : Nat) {x : PosRat} (hx : x ≤ PosRat.one) :
    (iterateHomeo genx m).bwd x ≤ PosRat.one := by
  induction m generalizing x with
  | zero => exact hx
  | succ k ih =>
    have h2 := PosRat.le_trans hx (PosRat.le_of_lt PosRat.one_lt_two)
    exact ih (by change genX.fwd x ≤ PosRat.one; rw [genX_eval_le_two h2]; exact PosRat.half_le_one_iff.mpr h2)

theorem iterGenx_bwd_addNat_le_one {d k : Nat} (hdk : d ≤ k) {t : PosRat} (ht : t ≤ PosRat.one) :
    (iterateHomeo genx k).bwd (PosRat.addNat d t) ≤ PosRat.one := by
  have hAdd : ∀ a b, HomeoEq (iterateHomeo genx (a + b)) (PosHomeo.comp (iterateHomeo genx a) (iterateHomeo genx b)) := by
    intro a b; induction b with | zero => exact HomeoEq.refl _ | succ _ ih => exact fun x => congrArg genx.fwd (ih x)
  have hEqD : ∀ n, (iterateHomeo genx n).bwd (PosRat.addNat n t) ≤ PosRat.one := by
    intro n; induction n with
    | zero => simpa only [PosRat.addNat_zero] using ht
    | succ m ih => cases m with
      | zero =>
        have h2 : PosRat.addNat 1 t ≤ PosRat.two := by rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr ht
        change genX.fwd (PosRat.addNat 1 t) ≤ PosRat.one; rw [genX_eval_le_two h2]; exact PosRat.half_le_one_iff.mpr h2
      | succ j =>
        have ha : PosRat.addNat (j + 2) t = PosRat.addNat 1 (PosRat.addNat (j + 1) t) := by rw [PosRat.addNat_add, Nat.add_comm 1 (j + 1)]
        change (iterateHomeo genx (j + 1)).bwd (genX.fwd (PosRat.addNat (j + 2) t)) ≤ PosRat.one
        rw [genX_eval_ge_two (PosRat.le_of_lt (ha ▸ PosRat.two_lt_addNat_one_of_one_lt (PosRat.one_lt_addNat_succ j t))), ha, PosRat.subOne_addNat_one]; exact ih
  rw [show k = (k - d) + d by omega, (hAdd (k - d) d).bwd_eq]
  exact iterGenx_bwd_le_one_of_le_one (k - d) (hEqD d)

/-! ### Reference `StackOp` Algebra & `pureFPlusOracle = refOracle` -/

def evalStepFwd (m : Nat) : FracStack → FracStack
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then match stk, hcan with
      | [], _ => ⟨m + 1, [], rfl⟩
      | false :: rest, h => ⟨m, rest, canon_of_cons_false h⟩
      | true :: rest, h => ⟨m + 1, rest, (canon_of_cons_true h).2⟩
    else ⟨s + 1, stk, hcan⟩

def evalStepBwd (m : Nat) : FracStack → FracStack
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then ⟨m, false :: stk, canon_cons_false hcan⟩
    else if s = m + 1 then match stk, hcan with
      | [], _ => ⟨m, [], rfl⟩
      | b :: rest, h => ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil h (List.cons_ne_nil _ _)⟩
    else ⟨s - 1, stk, hcan⟩

theorem evalStepFwd_evalStepBwd (m : Nat) (x : FracStack) : evalStepFwd m (evalStepBwd m x) = x := by
  rcases x with ⟨s, stk, hcan⟩; unfold evalStepBwd; dsimp only
  by_cases h1 : s < m
  · rw [if_pos h1]; unfold evalStepFwd; dsimp only; rw [if_pos h1]
  · by_cases h2 : s = m
    · subst s; rw [if_neg h1, if_pos rfl]; unfold evalStepFwd; dsimp only; rw [if_neg (Nat.lt_irrefl _), if_pos rfl]
    · by_cases h3 : s = m + 1
      · subst s; rw [if_neg h1, if_neg h2, if_pos rfl]; cases stk <;> (unfold evalStepFwd; dsimp only; rw [if_neg (Nat.lt_irrefl _), if_pos rfl])
      · rw [if_neg h1, if_neg h2, if_neg h3]; unfold evalStepFwd; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; exact FracStack.ext (by dsimp only; omega) rfl

def iterN {α : Type} (f : α → α) : Nat → α → α | 0, x => x | k + 1, x => iterN f k (f x)
private theorem iterN_step_right {α : Type} (f : α → α) (k : Nat) (x : α) : iterN f (k + 1) x = f (iterN f k x) := by
  induction k generalizing x with | zero => rfl | succ _ ih => exact ih (f x)
def evalBShift (m : Nat) (k : Int) (x : FracStack) : FracStack :=
  if 0 ≤ k then iterN (evalStepFwd m) k.toNat x else iterN (evalStepBwd m) (-k).toNat x

inductive StackOp where
  | id | bshift (m : Nat) (k : Int) | cat (a b : StackOp) | rev (a : StackOp) | lift (a : StackOp) (d : Nat)
  deriving Repr, DecidableEq

def evalStackOp : StackOp → FracStack → FracStack
  | .id, x => x | .bshift m k, x => evalBShift m k x | .cat a b, x => evalStackOp b (evalStackOp a x) | .rev a, x => evalStackOpRev a x
  | .lift a d, x => if x.slot < d then x else let y := evalStackOp a ⟨x.slot - d, x.stk, x.canon⟩; ⟨y.slot + d, y.stk, y.canon⟩
where
  evalStackOpRev : StackOp → FracStack → FracStack
    | .id, x => x | .bshift m k, x => evalBShift m (-k) x | .cat a b, x => evalStackOpRev a (evalStackOpRev b x) | .rev a, x => evalStackOp a x
    | .lift a d, x => if x.slot < d then x else let y := evalStackOpRev a ⟨x.slot - d, x.stk, x.canon⟩; ⟨y.slot + d, y.stk, y.canon⟩

def mkStackCat : StackOp → StackOp → StackOp | .id, b => b | a, .id => a | a, b => .cat a b
def mkStackRev : StackOp → StackOp
  | .id => .id | .bshift m k => .bshift m (-k) | .rev a => a | .lift a d => .lift (mkStackRev a) d | .cat a b => mkStackCat (mkStackRev b) (mkStackRev a)
def mkStackLift (r : StackOp) : Nat → StackOp
  | 0 => r
  | d' + 1 => match r with | .id => .id | .bshift m k => .bshift (m + (d' + 1)) k | .lift a d0 => .lift a (d0 + (d' + 1)) | _ => .lift r (d' + 1)

def refBridge (mode : BridgeMode) (op : StackOp) : StackOp :=
  let del0Bwd : StackOp := .bshift 0 (-1)
  match mode with
  | .bf => mkStackCat (mkStackLift op 1) del0Bwd
  | .nb => if (evalStackOp op FracStack.origin).slot == 0 then mkStackCat del0Bwd op else mkStackCat (mkStackLift op 1) del0Bwd

def evalStackOpHomeo : StackOp → PosHomeo
  | .id => PosHomeo.id | .bshift m k => bshiftHomeo m k | .cat a b => PosHomeo.comp (evalStackOpHomeo a) (evalStackOpHomeo b)
  | .rev a => (evalStackOpHomeo a).inv | .lift a d => liftHomeoIter d (evalStackOpHomeo a)

private theorem liftHomeoIter_evalStack (d : Nat) (w : PosHomeo) (st : FracStack) :
    (liftHomeoIter d w).fwd (evalStack st) =
    if st.slot < d then evalStack st else PosRat.addNat d (w.fwd (evalStack ⟨st.slot - d, st.stk, st.canon⟩)) := by
  induction d generalizing st with
  | zero => rw [if_neg (by omega), PosRat.addNat_zero]; rfl
  | succ k ih =>
    change (liftHomeo (liftHomeoIter k w)).fwd (evalStack st) = _
    cases hs : st.slot with
    | zero => rw [liftHomeo_eval_le_one _ ((evalStack_le_one_iff st).mpr hs), if_pos (by omega)]
    | succ s' =>
      have hsub : PosRat.subOne (evalStack st) = evalStack ⟨s', st.stk, st.canon⟩ := by
        unfold evalStack; rw [hs, Nat.add_comm s' 1, ← PosRat.addNat_add, PosRat.subOne_addNat_one]
      rw [liftHomeo_eval_gt_one _ ((evalStack_gt_one_iff st).mpr (by omega)), hsub, ih]; dsimp only
      by_cases hlt : s' < k
      · rw [if_pos hlt, if_pos (by omega)]; unfold evalStack; rw [hs, PosRat.addNat_add, Nat.add_comm 1 s']
      · rw [if_neg hlt, if_neg (by omega), PosRat.addNat_add, Nat.add_comm 1 k,
            show (⟨s' - k, st.stk, st.canon⟩ : FracStack) = ⟨s' + 1 - (k + 1), st.stk, st.canon⟩ from FracStack.ext (by dsimp only; omega) rfl]

theorem theorem_evalStack_evalStepFwd (m : Nat) (st : FracStack) :
    evalStack (evalStepFwd m st) = (genxAt m).fwd (evalStack st) := by
  have h0 : ∀ x : FracStack, evalStack (evalStepFwd 0 x) = genx.fwd (evalStack x) := fun ⟨s, stk, hcan⟩ => by
    cases s with
    | zero =>
      rw [genx_eval_le_one ((evalStack_le_one_iff _).mpr rfl)]
      unfold evalStepFwd evalStack; simp only [show ¬ (0 < 0) by omega, ↓reduceIte, PosRat.addNat_zero]
      cases stk with
      | nil => exact PosRat.addNat_one_one.trans PosRat.double_one.symm
      | cons b r => cases b with
        | false => exact (PosRat.addNat_zero _).trans (PosRat.double_half _).symm
        | true => exact (PosRat.double_half _).symm
    | succ k =>
      rw [genx_eval_ge_one (PosRat.le_of_lt ((evalStack_gt_one_iff _).mpr (Nat.succ_pos k)))]
      unfold evalStepFwd evalStack; simp only [show ¬ (k + 1 < 0) by omega, show ¬ (k + 1 = 0) by omega, ↓reduceIte]; rw [PosRat.addNat_add, Nat.add_comm 1 (k + 1)]
  unfold genxAt; rw [liftHomeoIter_evalStack]; rcases st with ⟨s, stk, hcan⟩; dsimp only
  by_cases hlt : s < m
  · rw [if_pos hlt]; unfold evalStepFwd; dsimp only; rw [if_pos hlt]
  · rw [if_neg hlt, ← h0 ⟨s - m, stk, hcan⟩]
    by_cases heq : s = m
    · subst s; rw [show (⟨m - m, stk, hcan⟩ : FracStack) = ⟨0, stk, hcan⟩ from FracStack.ext (by dsimp only; omega) rfl]
      unfold evalStepFwd; dsimp only; rw [if_neg (Nat.lt_irrefl m), if_pos rfl, if_neg (Nat.lt_irrefl 0), if_pos rfl]
      cases stk with
      | nil => unfold evalStack; dsimp only; rw [PosRat.addNat_add]
      | cons b _ => cases b <;> (unfold evalStack; dsimp only; first | rw [PosRat.addNat_zero] | rw [PosRat.addNat_add])
    · unfold evalStepFwd; dsimp only; rw [if_neg hlt, if_neg heq, if_neg (by omega), if_neg (by omega)]
      unfold evalStack; dsimp only; rw [PosRat.addNat_add, show m + (s - m + 1) = s + 1 by omega]

theorem theorem_evalStack_evalStepBwd (m : Nat) (st : FracStack) :
    evalStack (evalStepBwd m st) = (genxAt m).bwd (evalStack st) :=
  (genxAt m).fwd_inj (by rw [(genxAt m).fwd_bwd, ← theorem_evalStack_evalStepFwd, evalStepFwd_evalStepBwd])

private theorem evalStack_evalBShift (m : Nat) (k : Int) (st : FracStack) :
    evalStack (evalBShift m k st) = (bshiftHomeo m k).fwd (evalStack st) := by
  unfold evalBShift bshiftHomeo; by_cases hk : 0 ≤ k
  · rw [if_pos hk, if_pos hk]; generalize k.toNat = n
    induction n generalizing st with | zero => rfl | succ _ ih => rw [iterN_step_right, theorem_evalStack_evalStepFwd, ih]; rfl
  · rw [if_neg hk, if_neg hk]; generalize (-k).toNat = n
    induction n generalizing st with | zero => rfl | succ _ ih => rw [iterN_step_right, theorem_evalStack_evalStepBwd, ih]; rfl

private theorem evalBShift_neg_homeo (m : Nat) (k : Int) : HomeoEq (bshiftHomeo m (-k)) (bshiftHomeo m k).inv := by
  have hIterInv : ∀ (w : PosHomeo) (n : Nat), HomeoEq (iterateHomeo w.inv n) (iterateHomeo w n).inv := fun w n => by
    induction n with
    | zero => exact HomeoEq.refl _
    | succ j ih =>
      have hcomm : ∀ (r : Nat) x, (iterateHomeo w.inv r).fwd (w.bwd x) = w.bwd ((iterateHomeo w.inv r).fwd x) := fun r => by
        induction r with | zero => intro _; rfl | succ _ ihq => intro x; exact congrArg w.bwd (ihq x)
      intro t; change w.bwd ((iterateHomeo w.inv j).fwd t) = (iterateHomeo w j).inv.fwd (w.bwd t); rw [← ih (w.bwd t), hcomm j t]
  intro t; unfold bshiftHomeo
  by_cases hz : k = 0
  · subst hz; rfl
  · by_cases hk : 0 ≤ k
    · rw [if_neg (by omega), if_pos hk, show -(-k) = k by omega]; exact hIterInv (genxAt m) k.toNat t
    · rw [if_pos (by omega), if_neg hk]; exact (hIterInv (genxAt m) (-k).toNat).inv.symm t

private theorem evalStack_evalStackOp_mutual (op : StackOp) :
    (∀ st, evalStack (evalStackOp op st) = (evalStackOpHomeo op).fwd (evalStack st)) ∧
    (∀ st, evalStack (evalStackOp.evalStackOpRev op st) = (evalStackOpHomeo op).bwd (evalStack st)) := by
  induction op with
  | id => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | bshift m k => exact ⟨evalStack_evalBShift m k, fun st => by change evalStack (evalBShift m (-k) st) = _; rw [evalStack_evalBShift, evalBShift_neg_homeo]; rfl⟩
  | cat _ _ iha ihb =>
    exact ⟨fun st => by unfold evalStackOp evalStackOpHomeo; dsimp only [PosHomeo.comp]; rw [ihb.1, iha.1],
           fun st => by unfold evalStackOp.evalStackOpRev evalStackOpHomeo; dsimp only [PosHomeo.comp]; rw [iha.2, ihb.2]⟩
  | rev _ iha => exact ⟨iha.2, iha.1⟩
  | lift a d iha =>
    refine ⟨fun st => ?_, fun st => ?_⟩
    · unfold evalStackOp evalStackOpHomeo; rw [liftHomeoIter_evalStack]
      by_cases hlt : st.slot < d
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt]; dsimp only; rw [← iha.1]; unfold evalStack; dsimp only; rw [PosRat.addNat_add, Nat.add_comm d _]
    · unfold evalStackOp.evalStackOpRev evalStackOpHomeo
      change _ = (liftHomeoIter d (evalStackOpHomeo a)).inv.fwd (evalStack st)
      rw [liftHomeoIter_inv, liftHomeoIter_evalStack]
      by_cases hlt : st.slot < d
      · rw [if_pos hlt, if_pos hlt]
      · rw [if_neg hlt, if_neg hlt]; dsimp only; change evalStack _ = PosRat.addNat d ((evalStackOpHomeo a).bwd _)
        rw [← iha.2]; unfold evalStack; dsimp only; rw [PosRat.addNat_add, Nat.add_comm d _]

theorem theorem_evalStack_evalStackOp (op : StackOp) (st : FracStack) :
    evalStack (evalStackOp op st) = (evalStackOpHomeo op).fwd (evalStack st) := (evalStack_evalStackOp_mutual op).1 st
theorem theorem_evalStack_evalStackOp_rev (op : StackOp) (st : FracStack) :
    evalStack (evalStackOp (.rev op) st) = (evalStackOpHomeo op).bwd (evalStack st) := (evalStack_evalStackOp_mutual op).2 st

theorem evalStackOpHomeo_mkStackCat (a b : StackOp) :
    HomeoEq (evalStackOpHomeo (mkStackCat a b)) (PosHomeo.comp (evalStackOpHomeo a) (evalStackOpHomeo b)) := by
  cases a <;> cases b <;> exact HomeoEq.refl _
theorem evalStackOpHomeo_mkStackRev (a : StackOp) : HomeoEq (evalStackOpHomeo (mkStackRev a)) (evalStackOpHomeo a).inv := by
  induction a with
  | id => exact HomeoEq.refl _ | bshift m k => exact evalBShift_neg_homeo m k | rev _ _ => exact HomeoEq.refl _
  | cat _ _ ihu ihv => exact (evalStackOpHomeo_mkStackCat _ _).trans (ihv.comp ihu)
  | lift u d ihu => exact (HomeoEq.liftHomeoIter d ihu).trans (liftHomeoIter_inv d (evalStackOpHomeo u)).symm

private theorem liftHomeoIter_add (d1 d2 : Nat) (w : PosHomeo) :
    HomeoEq (liftHomeoIter (d1 + d2) w) (liftHomeoIter d2 (liftHomeoIter d1 w)) := by
  induction d2 with | zero => exact HomeoEq.refl _ | succ k ih => rw [show d1 + (k + 1) = (d1 + k) + 1 by omega]; exact ih.liftHomeo
private theorem liftHomeoIter_id (d : Nat) : HomeoEq (liftHomeoIter d PosHomeo.id) PosHomeo.id := by
  induction d with
  | zero => exact HomeoEq.refl _
  | succ _ ih => intro t; unfold liftHomeoIter liftHomeo; dsimp only; by_cases ht : t ≤ PosRat.one
                 · rw [if_pos ht]; rfl
                 · rw [if_neg ht, ih]; exact PosRat.addNat_one_subOne (PosRat.lt_iff_not_le.mpr ht)

theorem evalStackOpHomeo_mkStackLift (r : StackOp) (d : Nat) :
    HomeoEq (evalStackOpHomeo (mkStackLift r d)) (liftHomeoIter d (evalStackOpHomeo r)) := by
  cases d with
  | zero => exact HomeoEq.refl _
  | succ d' => cases r with
    | id => exact (liftHomeoIter_id (d' + 1)).symm
    | lift a d0 => exact liftHomeoIter_add d0 (d' + 1) (evalStackOpHomeo a)
    | cat _ _ | rev _ => exact HomeoEq.refl _
    | bshift m k =>
      have hLC : ∀ (q : Nat) u v, HomeoEq (PosHomeo.comp (liftHomeoIter q u) (liftHomeoIter q v)) (liftHomeoIter q (PosHomeo.comp u v)) := by
        intro q u v; induction q with
        | zero => exact HomeoEq.refl _
        | succ j ih => intro t; by_cases ht : t ≤ PosRat.one
                       · change (liftHomeo _).fwd ((liftHomeo _).fwd t) = (liftHomeo _).fwd t; simp only [liftHomeo_eval_le_one _ ht]
                       · have hg := PosRat.lt_iff_not_le.mpr ht
                         change (liftHomeo _).fwd ((liftHomeo _).fwd t) = (liftHomeo _).fwd t
                         rw [liftHomeo_eval_gt_one _ hg, liftHomeo_eval_addNat_one, liftHomeo_eval_gt_one _ hg]; exact congrArg (PosRat.addNat 1) (ih _)
      have hLI : ∀ (q : Nat) w n, HomeoEq (iterateHomeo (liftHomeoIter q w) n) (liftHomeoIter q (iterateHomeo w n)) := fun q w n => by
        induction n with | zero => exact (liftHomeoIter_id q).symm | succ _ ih => exact (ih.comp (HomeoEq.refl _)).trans (hLC q _ w)
      have hIC : ∀ {u v : PosHomeo} n, HomeoEq u v → HomeoEq (iterateHomeo u n) (iterateHomeo v n) := fun n huv => by
        induction n with | zero => exact HomeoEq.refl _ | succ _ ih => exact ih.comp huv
      dsimp only [mkStackLift, evalStackOpHomeo, bshiftHomeo]; by_cases hk : 0 ≤ k
      · rw [if_pos hk, if_pos hk]; exact (hIC _ (liftHomeoIter_add m (d' + 1) genx)).trans (hLI (d' + 1) (genxAt m) _)
      · rw [if_neg hk, if_neg hk]
        exact (hIC _ ((liftHomeoIter_add m (d' + 1) genx).inv.trans (liftHomeoIter_inv (d' + 1) (genxAt m)))).trans (hLI (d' + 1) (genxAt m).inv _)

theorem theorem_refBridge_eq_opBridge (mode : BridgeMode) (op : StackOp) :
    HomeoEq (evalStackOpHomeo (refBridge mode op)) (opBridge mode (evalStackOpHomeo op)) := by
  have hDel0 : HomeoEq (evalStackOpHomeo (.bshift 0 (-1))) genX := HomeoEq.refl genX
  cases mode with
  | bf => exact (evalStackOpHomeo_mkStackCat _ _).trans ((evalStackOpHomeo_mkStackLift op 1).comp hDel0)
  | nb =>
    unfold refBridge opBridge nativeBetaBridge; dsimp only
    have hCond : ((evalStackOp op FracStack.origin).slot == 0) = true ↔ (evalStackOpHomeo op).fwd PosRat.one ≤ PosRat.one := by
      rw [beq_iff_eq, ← evalStack_le_one_iff, theorem_evalStack_evalStackOp, evalStack_origin]
    by_cases hle : (evalStackOpHomeo op).fwd PosRat.one ≤ PosRat.one
    · rw [if_pos (hCond.mpr hle), if_pos hle]; exact (evalStackOpHomeo_mkStackCat _ _).trans (hDel0.comp (HomeoEq.refl _))
    · rw [if_neg (fun h => hle (hCond.mp h)), if_neg hle]; exact (evalStackOpHomeo_mkStackCat _ _).trans ((evalStackOpHomeo_mkStackLift op 1).comp hDel0)

def refOracle (op : StackOp) (stP stN : FracStack) : Bool := decide (evalStackOp op stP = stN)
def pureFPlusOracle (w : PosHomeo) (ptP ptN : PosRat) : Bool := decide (w.fwd ptP = ptN)

theorem theorem_pureFPlusOracle_eq_refOracle
    {op : StackOp} {w : PosHomeo} {stP stN : FracStack} {ptP ptN : PosRat}
    (hw : HomeoEq (evalStackOpHomeo op) w) (hP : evalStack stP = ptP) (hN : evalStack stN = ptN) :
    pureFPlusOracle w ptP ptN = refOracle op stP stN := by
  unfold pureFPlusOracle refOracle
  have hiff : w.fwd ptP = ptN ↔ evalStackOp op stP = stN := by
    rw [← hP, ← hN, ← hw (evalStack stP), ← theorem_evalStack_evalStackOp, evalStack_eq_iff]
  by_cases h : evalStackOp op stP = stN
  · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
  · rw [decide_eq_false (fun c => h (hiff.mp c)), decide_eq_false h]

end PosRatAndThompsonF


/-! ============================================================================
    SECTION 3 — Concrete 9-Rule `RefStackNet`, `OpNet`, & `KeyedOpNet`,
                Exact `eraseKeys` Commutation Across All 9 Rules, &
                Universal 3-Way `RefStackNet <-> OpNet <-> KeyedOpNet` Lockstep
    ============================================================================ -/

section ConcreteKeyedOpNet

inductive UTLC where | var (idx : Nat) | lam (body : UTLC) | app (fn arg : UTLC) deriving DecidableEq, Repr
def UTLC.ClosedAt (k : Nat) : UTLC → Prop
  | .var i => i < k | .lam b => b.ClosedAt (k + 1) | .app f a => f.ClosedAt k ∧ a.ClosedAt k
structure ClosedTerm where
  term : UTLC
  closed : term.ClosedAt 0
inductive PosTag where | lam | lapp | nfrcPos | eraPos | dupPos deriving DecidableEq, Repr
inductive NegTag where | app | frc | nfrcNeg | eraNeg | dupNeg deriving DecidableEq, Repr
inductive NodeTag where | posTag (t : PosTag) | negTag (t : NegTag) deriving DecidableEq, Repr
inductive PortSlot where | p0 | p1 | p2 deriving DecidableEq, Repr
inductive PortEndpoint where | root | node (nid : Nat) (slot : PortSlot) | sock (sid : Nat) deriving DecidableEq, Repr
inductive PNKind where | ann | comm deriving DecidableEq, Repr
inductive Rule9 where
  | eraEra | eraApp | eraDupNeg | lamEra | dupPosEra | beta | dupApp | dupLam | dupAnn | dupComm
  deriving DecidableEq, Repr
def Rule9.toPNKind : Rule9 → Option PNKind | .dupAnn => some .ann | .dupComm => some .comm | _ => none

structure NetTopology where
  nodes : List (Nat × NodeTag × Nat)
  wires : List (PortEndpoint × PortEndpoint)
  nextId : Nat
  nextOrigin : Nat
  eventClock : Nat
  deriving DecidableEq, Repr

def detachAux4 (uid vid : Nat) (ep : PortEndpoint) : PortEndpoint :=
  if ep == .node uid .p1 then .sock 0 else if ep == .node uid .p2 then .sock 1
  else if ep == .node vid .p1 then .sock 2 else if ep == .node vid .p2 then .sock 3 else ep

inductive CompilePlug where | port (ep : PortEndpoint) | var (dbIdx : Nat) deriving DecidableEq, Repr

/-! ### 3A. Reference `RefStackNet` -/

structure RefStackNode where
  id : Nat
  tag : NodeTag
  origin : Nat
  stack : FracStack
  deriving DecidableEq, Repr
structure RefStackWire where
  src : PortEndpoint
  dst : PortEndpoint
  op : StackOp
  deriving DecidableEq, Repr
structure RefStackNet where
  nodes : List RefStackNode
  wires : List RefStackWire
  nextId : Nat
  nextOrigin : Nat
  eventClock : Nat
  deriving DecidableEq, Repr

def RefStackNet.topology (R : RefStackNet) : NetTopology :=
  ⟨R.nodes.map (fun nd => (nd.id, nd.tag, nd.origin)), R.wires.map (fun e => (e.src, e.dst)), R.nextId, R.nextOrigin, R.eventClock⟩
def findRefNode (nodes : List RefStackNode) (nid : Nat) : Option RefStackNode := nodes.find? (fun nd => nd.id == nid)

structure RefCompileState where
  nodes : List RefStackNode
  wires : List RefStackWire
  nextId : Nat
  nextOrigin : Nat
def RefCompileState.addNode (st : RefCompileState) (tag : NodeTag) (orig : Nat) : RefCompileState × Nat :=
  let nid := st.nextId
  (⟨⟨nid, tag, orig, FracStack.origin⟩ :: st.nodes, st.wires, nid + 1, if orig == 0 then st.nextOrigin else max st.nextOrigin (orig + 1)⟩, nid)
def RefCompileState.addWire (st : RefCompileState) (src dst : PortEndpoint) (op : StackOp) : RefCompileState :=
  { st with wires := ⟨src, dst, op⟩ :: st.wires }

def wireVarUsesRef (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : RefCompileState) : RefCompileState :=
  match uses with
  | [] => let (st1, eid) := st.addNode (.negTag .eraNeg) 0; st1.addWire srcEp (.node eid .p0) .id
  | [(ep, k)] => st.addWire srcEp ep (.bshift 0 (Int.ofNat k))
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin; let (st1, dupId) := st.addNode (.negTag .dupNeg) orig
    wireVarUsesRef (.node dupId .p2) rest ((st1.addWire srcEp (.node dupId .p0) .id).addWire (.node dupId .p1) ep1 (.bshift 0 (Int.ofNat k1)))

def compileRefRec (t : UTLC) (st : RefCompileState) : CompilePlug × List (Nat × PortEndpoint × Nat) × RefCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0
    let (bodyPlug, bodyEnv, st2) := compileRefRec body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep => (bodyEnv, st2.addWire ep (.node lid .p2) .id) | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    (.port (.node lid .p0),
     envWithBody.filterMap (fun e => if e.1 == 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1)),
     wireVarUsesRef (.node lid .p1) (envWithBody.filterMap (fun e => if e.1 == 0 then some (e.2.1, e.2.2) else none)) st3)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0
    let (fnPlug, fnEnv, st2) := compileRefRec fn st1
    let (argPlug, argEnv, st3) := compileRefRec arg st2
    let (env1, st4) := match fnPlug with | .port ep => (fnEnv, st3.addWire ep (.node aid .p0) .id) | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with | .port ep => (argEnv, st4.addWire ep (.node aid .p1) .id) | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2), env1 ++ env2, st5)

def translateRefStackUTLC (t : UTLC) : RefStackNet :=
  let res := compileRefRec t ⟨[], [], 0, 1⟩
  let stF := match res.1 with | .port ep => res.2.2.addWire ep .root .id | .var _ => res.2.2
  ⟨stF.nodes, stF.wires, stF.nextId, stF.nextOrigin, 0⟩
def translateRefStack (ct : ClosedTerm) : RefStackNet := translateRefStackUTLC ct.term

def removeRefNodes (uid vid : Nat) (ns : List RefStackNode) : List RefStackNode := ns.filter fun nd => nd.id != uid && nd.id != vid
def removeMainRefWire (uid vid : Nat) (ws : List RefStackWire) : List RefStackWire := ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)
def remapRefWires (f : PortEndpoint → PortEndpoint) (ws : List RefStackWire) : List RefStackWire := ws.map fun e => ⟨f e.src, f e.dst, e.op⟩

def contractOneSocketRef (sid : Nat) (ws : List RefStackWire) : List RefStackWire :=
  let s := PortEndpoint.sock sid
  let rest := ws.filter fun e => e.src != s && e.dst != s
  match ws.find? (fun e => e.dst == s), ws.find? (fun e => e.src == s) with
  | some e1, some e2 => if e1.src == s || e2.dst == s then rest else ⟨e1.src, e2.dst, mkStackCat e1.op e2.op⟩ :: rest
  | _, _ => rest

def contractSockets4Ref (ws : List RefStackWire) : List RefStackWire :=
  contractOneSocketRef 3 (contractOneSocketRef 2 (contractOneSocketRef 1 (contractOneSocketRef 0 ws)))

def stepRefStage1 (mode : BridgeMode) (net : RefStackNet) (uid vid : Nat) : RefStackNet × Option Rule9 :=
  match findRefNode net.nodes uid, findRefNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeRefNodes uid vid net.nodes
    let baseWires := remapRefWires (detachAux4 uid vid) (removeMainRefWire uid vid net.wires)
    let op := em.op; let n0 := net.nextId; let n1 := n0 + 1; let n2 := n0 + 2; let n3 := n0 + 3
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg => (⟨baseNodes, baseWires, n0, net.nextOrigin, net.eventClock + 1⟩, some .eraEra)
    | .posTag .eraPos, .negTag .app =>
      (⟨⟨n0, .negTag .eraNeg, 0, FracStack.origin⟩ :: ⟨n1, .posTag .eraPos, 0, FracStack.origin⟩ :: baseNodes,
        ⟨.sock 2, .node n0 .p0, .id⟩ :: ⟨.node n1 .p0, .sock 3, .id⟩ :: baseWires, n2, net.nextOrigin, net.eventClock + 1⟩, some .eraApp)
    | .posTag .eraPos, .negTag .dupNeg =>
      (⟨⟨n0, .posTag .eraPos, 0, FracStack.origin⟩ :: ⟨n1, .posTag .eraPos, 0, FracStack.origin⟩ :: baseNodes,
        ⟨.node n0 .p0, .sock 2, .id⟩ :: ⟨.node n1 .p0, .sock 3, .id⟩ :: baseWires, n2, net.nextOrigin, net.eventClock + 1⟩, some .eraDupNeg)
    | .posTag .lam, .negTag .eraNeg =>
      (⟨⟨n0, .posTag .eraPos, 0, FracStack.origin⟩ :: ⟨n1, .negTag .eraNeg, 0, FracStack.origin⟩ :: baseNodes,
        ⟨.node n0 .p0, .sock 0, .id⟩ :: ⟨.sock 1, .node n1 .p0, .id⟩ :: baseWires, n2, net.nextOrigin, net.eventClock + 1⟩, some .lamEra)
    | .posTag .dupPos, .negTag .eraNeg =>
      (⟨⟨n0, .negTag .eraNeg, 0, FracStack.origin⟩ :: ⟨n1, .negTag .eraNeg, 0, FracStack.origin⟩ :: baseNodes,
        ⟨.sock 0, .node n0 .p0, .id⟩ :: ⟨.sock 1, .node n1 .p0, .id⟩ :: baseWires, n2, net.nextOrigin, net.eventClock + 1⟩, some .dupPosEra)
    | .posTag .lam, .negTag .app =>
      let B := refBridge mode op
      (⟨baseNodes, ⟨.sock 2, .sock 0, mkStackRev B⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires, n0, net.nextOrigin, net.eventClock + 1⟩, some .beta)
    | .posTag .dupPos, .negTag .dupNeg =>
      if refOracle op u.stack v.stack then
        (⟨baseNodes, ⟨.sock 0, .sock 2, op⟩ :: ⟨.sock 1, .sock 3, op⟩ :: baseWires, n0, net.nextOrigin, net.eventClock + 1⟩, some .dupAnn)
      else
        let stN := evalStackOp (.rev op) v.stack; let stP := evalStackOp op u.stack
        (⟨⟨n0, .negTag .dupNeg, v.origin, stN⟩ :: ⟨n1, .negTag .dupNeg, v.origin, stN⟩ ::
          ⟨n2, .posTag .dupPos, u.origin, stP⟩ :: ⟨n3, .posTag .dupPos, u.origin, stP⟩ :: baseNodes,
          ⟨.sock 0, .node n0 .p0, .id⟩ :: ⟨.sock 1, .node n1 .p0, .id⟩ ::
          ⟨.node n2 .p0, .sock 2, .id⟩ :: ⟨.node n3 .p0, .sock 3, .id⟩ ::
          ⟨.node n0 .p1, .node n2 .p1, op⟩ :: ⟨.node n0 .p2, .node n3 .p1, op⟩ ::
          ⟨.node n1 .p1, .node n2 .p2, op⟩ :: ⟨.node n1 .p2, .node n3 .p2, op⟩ :: baseWires,
          n0 + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupComm)
    | .posTag .dupPos, .negTag .app =>
      let stNew := evalStackOp op u.stack
      (⟨⟨n0, .negTag .app, 0, FracStack.origin⟩ :: ⟨n1, .negTag .app, 0, FracStack.origin⟩ ::
        ⟨n2, .negTag .dupNeg, u.origin, stNew⟩ :: ⟨n3, .posTag .dupPos, u.origin, stNew⟩ :: baseNodes,
        ⟨.sock 0, .node n0 .p0, op⟩ :: ⟨.sock 1, .node n1 .p0, op⟩ ::
        ⟨.sock 2, .node n2 .p0, .id⟩ :: ⟨.node n3 .p0, .sock 3, .id⟩ ::
        ⟨.node n2 .p1, .node n0 .p1, .id⟩ :: ⟨.node n2 .p2, .node n1 .p1, .id⟩ ::
        ⟨.node n0 .p2, .node n3 .p1, .id⟩ :: ⟨.node n1 .p2, .node n3 .p2, .id⟩ :: baseWires,
        n0 + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupApp)
    | .posTag .lam, .negTag .dupNeg =>
      let stNew := FracStack.liftSlot1 (evalStackOp (.rev op) v.stack)
      (⟨⟨n0, .posTag .lam, 0, FracStack.origin⟩ :: ⟨n1, .posTag .lam, 0, FracStack.origin⟩ ::
        ⟨n2, .posTag .dupPos, v.origin, stNew⟩ :: ⟨n3, .negTag .dupNeg, v.origin, stNew⟩ :: baseNodes,
        ⟨.node n0 .p0, .sock 2, op⟩ :: ⟨.node n1 .p0, .sock 3, op⟩ ::
        ⟨.node n2 .p0, .sock 0, .id⟩ :: ⟨.sock 1, .node n3 .p0, .id⟩ ::
        ⟨.node n0 .p1, .node n2 .p1, .id⟩ :: ⟨.node n1 .p1, .node n2 .p2, .id⟩ ::
        ⟨.node n3 .p1, .node n0 .p2, .id⟩ :: ⟨.node n3 .p2, .node n1 .p2, .id⟩ :: baseWires,
        n0 + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupLam)
    | _, _ => (net, none)
  | _, _, _ => (net, none)

def stepRefStack (mode : BridgeMode) (net : RefStackNet) (uid vid : Nat) : RefStackNet × Option Rule9 :=
  let (st1, r) := stepRefStage1 mode net uid vid; ({ st1 with wires := contractSockets4Ref st1.wires }, r)

def runRefSched (mode : BridgeMode) : RefStackNet → List (Nat × Nat) → RefStackNet × List (Option Rule9)
  | net, [] => (net, [])
  | net, (uid, vid) :: rest =>
    let (net1, r) := stepRefStack mode net uid vid; let (netF, rs) := runRefSched mode net1 rest; (netF, r :: rs)

/-! ### 3B. Concrete Pure-`F+` `OpNet` -/

structure OpNode where
  id : Nat
  tag : NodeTag
  origin : Nat
  fanWire : PosHomeo
def OpNode.fanPt (nd : OpNode) : PosRat := nd.fanWire.fwd PosRat.one
structure OpWire where
  src : PortEndpoint
  dst : PortEndpoint
  weight : PosHomeo
structure OpNet where
  nodes : List OpNode
  wires : List OpWire
  nextId : Nat
  nextOrigin : Nat
  eventClock : Nat
def OpNet.topology (F : OpNet) : NetTopology :=
  ⟨F.nodes.map (fun nd => (nd.id, nd.tag, nd.origin)), F.wires.map (fun e => (e.src, e.dst)), F.nextId, F.nextOrigin, F.eventClock⟩
def findOpNode (nodes : List OpNode) (nid : Nat) : Option OpNode := nodes.find? (fun nd => nd.id == nid)

structure OpCompileState where
  nodes : List OpNode
  wires : List OpWire
  nextId : Nat
  nextOrigin : Nat
def OpCompileState.addNode (st : OpCompileState) (tag : NodeTag) (orig : Nat) : OpCompileState × Nat :=
  let nid := st.nextId
  (⟨⟨nid, tag, orig, PosHomeo.id⟩ :: st.nodes, st.wires, nid + 1, if orig == 0 then st.nextOrigin else max st.nextOrigin (orig + 1)⟩, nid)
def OpCompileState.addWire (st : OpCompileState) (src dst : PortEndpoint) (w : PosHomeo) : OpCompileState :=
  { st with wires := ⟨src, dst, w⟩ :: st.wires }

def wireVarUsesOp (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : OpCompileState) : OpCompileState :=
  match uses with
  | [] => let (st1, eid) := st.addNode (.negTag .eraNeg) 0; st1.addWire srcEp (.node eid .p0) PosHomeo.id
  | [(ep, k)] => st.addWire srcEp ep (iterateHomeo genx k)
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin; let (st1, dupId) := st.addNode (.negTag .dupNeg) orig
    wireVarUsesOp (.node dupId .p2) rest ((st1.addWire srcEp (.node dupId .p0) PosHomeo.id).addWire (.node dupId .p1) ep1 (iterateHomeo genx k1))

def compileOpRec (t : UTLC) (st : OpCompileState) : CompilePlug × List (Nat × PortEndpoint × Nat) × OpCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0
    let (bodyPlug, bodyEnv, st2) := compileOpRec body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep => (bodyEnv, st2.addWire ep (.node lid .p2) PosHomeo.id) | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    (.port (.node lid .p0),
     envWithBody.filterMap (fun e => if e.1 == 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1)),
     wireVarUsesOp (.node lid .p1) (envWithBody.filterMap (fun e => if e.1 == 0 then some (e.2.1, e.2.2) else none)) st3)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0
    let (fnPlug, fnEnv, st2) := compileOpRec fn st1
    let (argPlug, argEnv, st3) := compileOpRec arg st2
    let (env1, st4) := match fnPlug with | .port ep => (fnEnv, st3.addWire ep (.node aid .p0) PosHomeo.id) | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with | .port ep => (argEnv, st4.addWire ep (.node aid .p1) PosHomeo.id) | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2), env1 ++ env2, st5)

def translateOpNetUTLC (t : UTLC) : OpNet :=
  let res := compileOpRec t ⟨[], [], 0, 1⟩
  let stF := match res.1 with | .port ep => res.2.2.addWire ep .root PosHomeo.id | .var _ => res.2.2
  ⟨stF.nodes, stF.wires, stF.nextId, stF.nextOrigin, 0⟩
def translateOpNet (ct : ClosedTerm) : OpNet := translateOpNetUTLC ct.term

def removeOpNodes (uid vid : Nat) (ns : List OpNode) : List OpNode := ns.filter fun nd => nd.id != uid && nd.id != vid
def removeMainOpWire (uid vid : Nat) (ws : List OpWire) : List OpWire := ws.filter fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0)
def remapOpWires (f : PortEndpoint → PortEndpoint) (ws : List OpWire) : List OpWire := ws.map fun e => ⟨f e.src, f e.dst, e.weight⟩

def contractOneSocketOp (sid : Nat) (ws : List OpWire) : List OpWire :=
  let s := PortEndpoint.sock sid
  let rest := ws.filter fun e => e.src != s && e.dst != s
  match ws.find? (fun e => e.dst == s), ws.find? (fun e => e.src == s) with
  | some e1, some e2 => if e1.src == s || e2.dst == s then rest else ⟨e1.src, e2.dst, PosHomeo.comp e1.weight e2.weight⟩ :: rest
  | _, _ => rest

def contractSockets4Op (ws : List OpWire) : List OpWire :=
  contractOneSocketOp 3 (contractOneSocketOp 2 (contractOneSocketOp 1 (contractOneSocketOp 0 ws)))

def stepOpStage1 (mode : BridgeMode) (net : OpNet) (uid vid : Nat) : OpNet × Option Rule9 :=
  match findOpNode net.nodes uid, findOpNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeOpNodes uid vid net.nodes
    let baseWires := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    let w := em.weight; let n0 := net.nextId; let n1 := n0 + 1; let n2 := n0 + 2; let n3 := n0 + 3
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg => (⟨baseNodes, baseWires, n0, net.nextOrigin, net.eventClock + 1⟩, some .eraEra)
    | .posTag .eraPos, .negTag .app =>
      (⟨⟨n0, .negTag .eraNeg, 0, PosHomeo.id⟩ :: ⟨n1, .posTag .eraPos, 0, PosHomeo.id⟩ :: baseNodes,
        ⟨.sock 2, .node n0 .p0, PosHomeo.id⟩ :: ⟨.node n1 .p0, .sock 3, PosHomeo.id⟩ :: baseWires, n2, net.nextOrigin, net.eventClock + 1⟩, some .eraApp)
    | .posTag .eraPos, .negTag .dupNeg =>
      (⟨⟨n0, .posTag .eraPos, 0, PosHomeo.id⟩ :: ⟨n1, .posTag .eraPos, 0, PosHomeo.id⟩ :: baseNodes,
        ⟨.node n0 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node n1 .p0, .sock 3, PosHomeo.id⟩ :: baseWires, n2, net.nextOrigin, net.eventClock + 1⟩, some .eraDupNeg)
    | .posTag .lam, .negTag .eraNeg =>
      (⟨⟨n0, .posTag .eraPos, 0, PosHomeo.id⟩ :: ⟨n1, .negTag .eraNeg, 0, PosHomeo.id⟩ :: baseNodes,
        ⟨.node n0 .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node n1 .p0, PosHomeo.id⟩ :: baseWires, n2, net.nextOrigin, net.eventClock + 1⟩, some .lamEra)
    | .posTag .dupPos, .negTag .eraNeg =>
      (⟨⟨n0, .negTag .eraNeg, 0, PosHomeo.id⟩ :: ⟨n1, .negTag .eraNeg, 0, PosHomeo.id⟩ :: baseNodes,
        ⟨.sock 0, .node n0 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node n1 .p0, PosHomeo.id⟩ :: baseWires, n2, net.nextOrigin, net.eventClock + 1⟩, some .dupPosEra)
    | .posTag .lam, .negTag .app =>
      let B := opBridge mode w
      (⟨baseNodes, ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires, n0, net.nextOrigin, net.eventClock + 1⟩, some .beta)
    | .posTag .dupPos, .negTag .dupNeg =>
      if pureFPlusOracle w u.fanPt v.fanPt then
        (⟨baseNodes, ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires, n0, net.nextOrigin, net.eventClock + 1⟩, some .dupAnn)
      else
        let wN := PosHomeo.comp v.fanWire w.inv; let wP := PosHomeo.comp u.fanWire w
        (⟨⟨n0, .negTag .dupNeg, v.origin, wN⟩ :: ⟨n1, .negTag .dupNeg, v.origin, wN⟩ ::
          ⟨n2, .posTag .dupPos, u.origin, wP⟩ :: ⟨n3, .posTag .dupPos, u.origin, wP⟩ :: baseNodes,
          ⟨.sock 0, .node n0 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node n1 .p0, PosHomeo.id⟩ ::
          ⟨.node n2 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node n3 .p0, .sock 3, PosHomeo.id⟩ ::
          ⟨.node n0 .p1, .node n2 .p1, w⟩ :: ⟨.node n0 .p2, .node n3 .p1, w⟩ ::
          ⟨.node n1 .p1, .node n2 .p2, w⟩ :: ⟨.node n1 .p2, .node n3 .p2, w⟩ :: baseWires,
          n0 + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupComm)
    | .posTag .dupPos, .negTag .app =>
      let wNew := PosHomeo.comp u.fanWire w
      (⟨⟨n0, .negTag .app, 0, PosHomeo.id⟩ :: ⟨n1, .negTag .app, 0, PosHomeo.id⟩ ::
        ⟨n2, .negTag .dupNeg, u.origin, wNew⟩ :: ⟨n3, .posTag .dupPos, u.origin, wNew⟩ :: baseNodes,
        ⟨.sock 0, .node n0 .p0, w⟩ :: ⟨.sock 1, .node n1 .p0, w⟩ ::
        ⟨.sock 2, .node n2 .p0, PosHomeo.id⟩ :: ⟨.node n3 .p0, .sock 3, PosHomeo.id⟩ ::
        ⟨.node n2 .p1, .node n0 .p1, PosHomeo.id⟩ :: ⟨.node n2 .p2, .node n1 .p1, PosHomeo.id⟩ ::
        ⟨.node n0 .p2, .node n3 .p1, PosHomeo.id⟩ :: ⟨.node n1 .p2, .node n3 .p2, PosHomeo.id⟩ :: baseWires,
        n0 + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupApp)
    | .posTag .lam, .negTag .dupNeg =>
      let wNew := dupLamFan v.fanWire w
      (⟨⟨n0, .posTag .lam, 0, PosHomeo.id⟩ :: ⟨n1, .posTag .lam, 0, PosHomeo.id⟩ ::
        ⟨n2, .posTag .dupPos, v.origin, wNew⟩ :: ⟨n3, .negTag .dupNeg, v.origin, wNew⟩ :: baseNodes,
        ⟨.node n0 .p0, .sock 2, w⟩ :: ⟨.node n1 .p0, .sock 3, w⟩ ::
        ⟨.node n2 .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node n3 .p0, PosHomeo.id⟩ ::
        ⟨.node n0 .p1, .node n2 .p1, PosHomeo.id⟩ :: ⟨.node n1 .p1, .node n2 .p2, PosHomeo.id⟩ ::
        ⟨.node n3 .p1, .node n0 .p2, PosHomeo.id⟩ :: ⟨.node n3 .p2, .node n1 .p2, PosHomeo.id⟩ :: baseWires,
        n0 + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupLam)
    | _, _ => (net, none)
  | _, _, _ => (net, none)

def stepOpNet (mode : BridgeMode) (net : OpNet) (uid vid : Nat) : OpNet × Option Rule9 :=
  let (st1, r) := stepOpStage1 mode net uid vid; ({ st1 with wires := contractSockets4Op st1.wires }, r)

def runOpSched (mode : BridgeMode) : OpNet → List (Nat × Nat) → OpNet × List (Option Rule9)
  | net, [] => (net, [])
  | net, (uid, vid) :: rest =>
    let (net1, r) := stepOpNet mode net uid vid; let (netF, rs) := runOpSched mode net1 rest; (netF, r :: rs)

/-! ### 3C. Concrete Keyed 9-Rule `KeyedOpNet` (Attaching `FG (Nat × Bool)` `FanKey`s!) -/

structure KeyedOpNode where
  id : Nat
  tag : NodeTag
  origin : Nat
  fanWire : PosHomeo
  key : NatFanKey
def KeyedOpNode.fanPt (nd : KeyedOpNode) : PosRat := nd.fanWire.fwd PosRat.one
def KeyedOpNode.eraseKey (nd : KeyedOpNode) : OpNode := ⟨nd.id, nd.tag, nd.origin, nd.fanWire⟩
structure KeyedOpNet where
  nodes : List KeyedOpNode
  wires : List OpWire
  nextId : Nat
  nextOrigin : Nat
  eventClock : Nat
def KeyedOpNet.eraseKeys (K : KeyedOpNet) : OpNet := ⟨K.nodes.map KeyedOpNode.eraseKey, K.wires, K.nextId, K.nextOrigin, K.eventClock⟩
def KeyedOpNet.topology (K : KeyedOpNet) : NetTopology := K.eraseKeys.topology
def findKeyedNode (nodes : List KeyedOpNode) (nid : Nat) : Option KeyedOpNode := nodes.find? (fun nd => nd.id == nid)

structure KeyedCompileState where
  nodes : List KeyedOpNode
  wires : List OpWire
  nextId : Nat
  nextOrigin : Nat
def KeyedCompileState.addNode (st : KeyedCompileState) (tag : NodeTag) (orig : Nat) : KeyedCompileState × Nat :=
  let nid := st.nextId
  (⟨⟨nid, tag, orig, PosHomeo.id, initFanKey orig⟩ :: st.nodes, st.wires, nid + 1, if orig == 0 then st.nextOrigin else max st.nextOrigin (orig + 1)⟩, nid)
def KeyedCompileState.addWire (st : KeyedCompileState) (src dst : PortEndpoint) (w : PosHomeo) : KeyedCompileState :=
  { st with wires := ⟨src, dst, w⟩ :: st.wires }

def wireVarUsesKeyed (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : KeyedCompileState) : KeyedCompileState :=
  match uses with
  | [] => let (st1, eid) := st.addNode (.negTag .eraNeg) 0; st1.addWire srcEp (.node eid .p0) PosHomeo.id
  | [(ep, k)] => st.addWire srcEp ep (iterateHomeo genx k)
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin; let (st1, dupId) := st.addNode (.negTag .dupNeg) orig
    wireVarUsesKeyed (.node dupId .p2) rest ((st1.addWire srcEp (.node dupId .p0) PosHomeo.id).addWire (.node dupId .p1) ep1 (iterateHomeo genx k1))

def compileKeyedRec (t : UTLC) (st : KeyedCompileState) : CompilePlug × List (Nat × PortEndpoint × Nat) × KeyedCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0
    let (bodyPlug, bodyEnv, st2) := compileKeyedRec body st1
    let (envWithBody, st3) := match bodyPlug with
      | .port ep => (bodyEnv, st2.addWire ep (.node lid .p2) PosHomeo.id) | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    (.port (.node lid .p0),
     envWithBody.filterMap (fun e => if e.1 == 0 then none else some (e.1 - 1, e.2.1, e.2.2 + 1)),
     wireVarUsesKeyed (.node lid .p1) (envWithBody.filterMap (fun e => if e.1 == 0 then some (e.2.1, e.2.2) else none)) st3)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0
    let (fnPlug, fnEnv, st2) := compileKeyedRec fn st1
    let (argPlug, argEnv, st3) := compileKeyedRec arg st2
    let (env1, st4) := match fnPlug with | .port ep => (fnEnv, st3.addWire ep (.node aid .p0) PosHomeo.id) | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with | .port ep => (argEnv, st4.addWire ep (.node aid .p1) PosHomeo.id) | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2), env1 ++ env2, st5)

def translateKeyedOpNetUTLC (t : UTLC) : KeyedOpNet :=
  let res := compileKeyedRec t ⟨[], [], 0, 1⟩
  let stF := match res.1 with | .port ep => res.2.2.addWire ep .root PosHomeo.id | .var _ => res.2.2
  ⟨stF.nodes, stF.wires, stF.nextId, stF.nextOrigin, 0⟩
def translateKeyedOpNet (ct : ClosedTerm) : KeyedOpNet := translateKeyedOpNetUTLC ct.term
def removeKeyedNodes (uid vid : Nat) (ns : List KeyedOpNode) : List KeyedOpNode := ns.filter fun nd => nd.id != uid && nd.id != vid

def commChildKeys (uHigh : Bool) (kP kN : NatFanKey) : NatFanKey × NatFanKey × NatFanKey × NatFanKey :=
  if uHigh then (commLow natOrigGen kP kN false, commLow natOrigGen kP kN true, commHigh kP kN false, commHigh kP kN true)
  else (commHigh kN kP false, commHigh kN kP true, commLow natOrigGen kN kP false, commLow natOrigGen kN kP true)

def stepKeyedOpStage1 (mode : BridgeMode) (net : KeyedOpNet) (uid vid : Nat) : KeyedOpNet × Option Rule9 :=
  match findKeyedNode net.nodes uid, findKeyedNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeKeyedNodes uid vid net.nodes
    let baseWires := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    let w := em.weight; let n0 := net.nextId; let n1 := n0 + 1; let n2 := n0 + 2; let n3 := n0 + 3
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg => (⟨baseNodes, baseWires, n0, net.nextOrigin, net.eventClock + 1⟩, some .eraEra)
    | .posTag .eraPos, .negTag .app =>
      (⟨⟨n0, .negTag .eraNeg, 0, PosHomeo.id, initFanKey 0⟩ :: ⟨n1, .posTag .eraPos, 0, PosHomeo.id, initFanKey 0⟩ :: baseNodes,
        ⟨.sock 2, .node n0 .p0, PosHomeo.id⟩ :: ⟨.node n1 .p0, .sock 3, PosHomeo.id⟩ :: baseWires, n2, net.nextOrigin, net.eventClock + 1⟩, some .eraApp)
    | .posTag .eraPos, .negTag .dupNeg =>
      (⟨⟨n0, .posTag .eraPos, 0, PosHomeo.id, initFanKey 0⟩ :: ⟨n1, .posTag .eraPos, 0, PosHomeo.id, initFanKey 0⟩ :: baseNodes,
        ⟨.node n0 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node n1 .p0, .sock 3, PosHomeo.id⟩ :: baseWires, n2, net.nextOrigin, net.eventClock + 1⟩, some .eraDupNeg)
    | .posTag .lam, .negTag .eraNeg =>
      (⟨⟨n0, .posTag .eraPos, 0, PosHomeo.id, initFanKey 0⟩ :: ⟨n1, .negTag .eraNeg, 0, PosHomeo.id, initFanKey 0⟩ :: baseNodes,
        ⟨.node n0 .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node n1 .p0, PosHomeo.id⟩ :: baseWires, n2, net.nextOrigin, net.eventClock + 1⟩, some .lamEra)
    | .posTag .dupPos, .negTag .eraNeg =>
      (⟨⟨n0, .negTag .eraNeg, 0, PosHomeo.id, initFanKey 0⟩ :: ⟨n1, .negTag .eraNeg, 0, PosHomeo.id, initFanKey 0⟩ :: baseNodes,
        ⟨.sock 0, .node n0 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node n1 .p0, PosHomeo.id⟩ :: baseWires, n2, net.nextOrigin, net.eventClock + 1⟩, some .dupPosEra)
    | .posTag .lam, .negTag .app =>
      let B := opBridge mode w
      (⟨baseNodes, ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: baseWires, n0, net.nextOrigin, net.eventClock + 1⟩, some .beta)
    | .posTag .dupPos, .negTag .dupNeg =>
      if pureFPlusOracle w u.fanPt v.fanPt then
        (⟨baseNodes, ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires, n0, net.nextOrigin, net.eventClock + 1⟩, some .dupAnn)
      else
        let wN := PosHomeo.comp v.fanWire w.inv; let wP := PosHomeo.comp u.fanWire w
        let (kcn0, kcn1, kcp0, kcp1) := commChildKeys (decide (v.fanPt < w.fwd u.fanPt)) u.key v.key
        (⟨⟨n0, .negTag .dupNeg, v.origin, wN, kcn0⟩ :: ⟨n1, .negTag .dupNeg, v.origin, wN, kcn1⟩ ::
          ⟨n2, .posTag .dupPos, u.origin, wP, kcp0⟩ :: ⟨n3, .posTag .dupPos, u.origin, wP, kcp1⟩ :: baseNodes,
          ⟨.sock 0, .node n0 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node n1 .p0, PosHomeo.id⟩ ::
          ⟨.node n2 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node n3 .p0, .sock 3, PosHomeo.id⟩ ::
          ⟨.node n0 .p1, .node n2 .p1, w⟩ :: ⟨.node n0 .p2, .node n3 .p1, w⟩ ::
          ⟨.node n1 .p1, .node n2 .p2, w⟩ :: ⟨.node n1 .p2, .node n3 .p2, w⟩ :: baseWires,
          n0 + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupComm)
    | .posTag .dupPos, .negTag .app =>
      let wNew := PosHomeo.comp u.fanWire w
      (⟨⟨n0, .negTag .app, 0, PosHomeo.id, initFanKey 0⟩ :: ⟨n1, .negTag .app, 0, PosHomeo.id, initFanKey 0⟩ ::
        ⟨n2, .negTag .dupNeg, u.origin, wNew, u.key⟩ :: ⟨n3, .posTag .dupPos, u.origin, wNew, u.key⟩ :: baseNodes,
        ⟨.sock 0, .node n0 .p0, w⟩ :: ⟨.sock 1, .node n1 .p0, w⟩ ::
        ⟨.sock 2, .node n2 .p0, PosHomeo.id⟩ :: ⟨.node n3 .p0, .sock 3, PosHomeo.id⟩ ::
        ⟨.node n2 .p1, .node n0 .p1, PosHomeo.id⟩ :: ⟨.node n2 .p2, .node n1 .p1, PosHomeo.id⟩ ::
        ⟨.node n0 .p2, .node n3 .p1, PosHomeo.id⟩ :: ⟨.node n1 .p2, .node n3 .p2, PosHomeo.id⟩ :: baseWires,
        n0 + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupApp)
    | .posTag .lam, .negTag .dupNeg =>
      let wNew := dupLamFan v.fanWire w
      (⟨⟨n0, .posTag .lam, 0, PosHomeo.id, initFanKey 0⟩ :: ⟨n1, .posTag .lam, 0, PosHomeo.id, initFanKey 0⟩ ::
        ⟨n2, .posTag .dupPos, v.origin, wNew, v.key⟩ :: ⟨n3, .negTag .dupNeg, v.origin, wNew, v.key⟩ :: baseNodes,
        ⟨.node n0 .p0, .sock 2, w⟩ :: ⟨.node n1 .p0, .sock 3, w⟩ ::
        ⟨.node n2 .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node n3 .p0, PosHomeo.id⟩ ::
        ⟨.node n0 .p1, .node n2 .p1, PosHomeo.id⟩ :: ⟨.node n1 .p1, .node n2 .p2, PosHomeo.id⟩ ::
        ⟨.node n3 .p1, .node n0 .p2, PosHomeo.id⟩ :: ⟨.node n3 .p2, .node n1 .p2, PosHomeo.id⟩ :: baseWires,
        n0 + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupLam)
    | _, _ => (net, none)
  | _, _, _ => (net, none)

def stepKeyedOpNet (mode : BridgeMode) (net : KeyedOpNet) (uid vid : Nat) : KeyedOpNet × Option Rule9 :=
  let (st1, r) := stepKeyedOpStage1 mode net uid vid; ({ st1 with wires := contractSockets4Op st1.wires }, r)

def runKeyedOpSched (mode : BridgeMode) : KeyedOpNet → List (Nat × Nat) → KeyedOpNet × List (Option Rule9)
  | net, [] => (net, [])
  | net, (uid, vid) :: rest =>
    let (net1, r) := stepKeyedOpNet mode net uid vid; let (netF, rs) := runKeyedOpSched mode net1 rest; (netF, r :: rs)

/-! ### 3D. Exact Key-Erasure Commutation (`eraseKeys`) Across All `9 / 9` S8S10 Rules -/

def KeyedCompileState.eraseKeys (st : KeyedCompileState) : OpCompileState :=
  ⟨st.nodes.map KeyedOpNode.eraseKey, st.wires, st.nextId, st.nextOrigin⟩

private theorem eraseKeys_wireVarUses (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : KeyedCompileState) :
    (wireVarUsesKeyed srcEp uses st).eraseKeys = wireVarUsesOp srcEp uses st.eraseKeys := by
  induction uses generalizing srcEp st with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨_, _⟩; cases tl with | nil => rfl | cons _ _ => exact ih _ _

private theorem eraseKeys_addWire (st : KeyedCompileState) (src dst : PortEndpoint) (w : PosHomeo) :
    (st.addWire src dst w).eraseKeys = st.eraseKeys.addWire src dst w := rfl

private theorem eraseKeys_compileRec (t : UTLC) (st : KeyedCompileState) :
    (compileKeyedRec t st).1 = (compileOpRec t st.eraseKeys).1 ∧
    (compileKeyedRec t st).2.1 = (compileOpRec t st.eraseKeys).2.1 ∧
    (compileKeyedRec t st).2.2.eraseKeys = (compileOpRec t st.eraseKeys).2.2 := by
  induction t generalizing st with
  | var _ => exact ⟨rfl, rfl, rfl⟩
  | lam body ih =>
    unfold compileKeyedRec compileOpRec; dsimp only
    have ⟨h1, h2, h3⟩ := ih (st.addNode (.posTag .lam) 0).1
    change _ = (compileOpRec body (st.eraseKeys.addNode (.posTag .lam) 0).1).1 at h1
    change _ = (compileOpRec body (st.eraseKeys.addNode (.posTag .lam) 0).1).2.1 at h2
    change _ = (compileOpRec body (st.eraseKeys.addNode (.posTag .lam) 0).1).2.2 at h3
    rw [h1, h2]; cases (compileOpRec body (st.eraseKeys.addNode (.posTag .lam) 0).1).1 with
    | port ep => exact ⟨rfl, rfl, by dsimp only; rw [eraseKeys_wireVarUses, eraseKeys_addWire, h3]; rfl⟩
    | var _ => exact ⟨rfl, rfl, by dsimp only; rw [eraseKeys_wireVarUses, h3]; rfl⟩
  | app fn arg ihf iha =>
    unfold compileKeyedRec compileOpRec; dsimp only
    have ⟨hf1, hf2, hf3⟩ := ihf (st.addNode (.negTag .app) 0).1
    change _ = (compileOpRec fn (st.eraseKeys.addNode (.negTag .app) 0).1).1 at hf1
    change _ = (compileOpRec fn (st.eraseKeys.addNode (.negTag .app) 0).1).2.1 at hf2
    change _ = (compileOpRec fn (st.eraseKeys.addNode (.negTag .app) 0).1).2.2 at hf3
    have ⟨ha1, ha2, ha3⟩ := iha (compileKeyedRec fn (st.addNode (.negTag .app) 0).1).2.2
    rw [hf3] at ha1 ha2 ha3; rw [hf1, hf2, ha1, ha2]
    cases (compileOpRec fn (st.eraseKeys.addNode (.negTag .app) 0).1).1 <;>
    cases (compileOpRec arg (compileOpRec fn (st.eraseKeys.addNode (.negTag .app) 0).1).2.2).1 <;>
    exact ⟨rfl, rfl, by dsimp only; simp only [eraseKeys_addWire, ha3]; try rfl⟩

theorem theorem_eraseKeys_translateUTLC (t : UTLC) : (translateKeyedOpNetUTLC t).eraseKeys = translateOpNetUTLC t := by
  unfold translateKeyedOpNetUTLC translateOpNetUTLC
  have ⟨h1, _, h3⟩ := eraseKeys_compileRec t ⟨[], [], 0, 1⟩
  change _ = (compileOpRec t ⟨[], [], 0, 1⟩).1 at h1; change _ = (compileOpRec t ⟨[], [], 0, 1⟩).2.2 at h3
  dsimp only; rw [h1]; cases (compileOpRec t ⟨[], [], 0, 1⟩).1 <;>
  (unfold KeyedOpNet.eraseKeys KeyedCompileState.addWire OpCompileState.addWire; dsimp only
   unfold KeyedCompileState.eraseKeys at h3
   rw [← congrArg OpCompileState.nodes h3, ← congrArg OpCompileState.wires h3,
       ← congrArg OpCompileState.nextId h3, ← congrArg OpCompileState.nextOrigin h3])

theorem theorem_eraseKeys_translate (ct : ClosedTerm) : (translateKeyedOpNet ct).eraseKeys = translateOpNet ct :=
  theorem_eraseKeys_translateUTLC ct.term

private theorem findOpNode_map_eraseKey (nodes : List KeyedOpNode) (nid : Nat) :
    findOpNode (nodes.map KeyedOpNode.eraseKey) nid = (findKeyedNode nodes nid).map KeyedOpNode.eraseKey := by
  induction nodes with
  | nil => rfl
  | cons nd tl ih => unfold findOpNode findKeyedNode; simp only [List.map_cons, List.find?, KeyedOpNode.eraseKey]; cases (nd.id == nid) with | false => exact ih | true => rfl

private theorem removeOpNodes_map_eraseKey (uid vid : Nat) (nodes : List KeyedOpNode) :
    removeOpNodes uid vid (nodes.map KeyedOpNode.eraseKey) = (removeKeyedNodes uid vid nodes).map KeyedOpNode.eraseKey := by
  induction nodes with
  | nil => rfl
  | cons nd tl ih =>
    unfold removeOpNodes removeKeyedNodes; simp only [List.map_cons, List.filter_cons, KeyedOpNode.eraseKey]
    cases (nd.id != uid && nd.id != vid) with | false => exact ih | true => exact congrArg (List.cons _) ih

/-- **Headline Theorem 3.1 (`theorem_eraseKeys_stepKeyedOpNet`)**:
    EXACT KEY-ERASURE COMMUTATION ACROSS ALL `9 / 9` S8S10 RULES (BOTH `BF` & `NB`)! -/
theorem theorem_eraseKeys_stepKeyedOpNet (mode : BridgeMode) (net : KeyedOpNet) (uid vid : Nat) :
    (stepKeyedOpNet mode net uid vid).1.eraseKeys = (stepOpNet mode net.eraseKeys uid vid).1 ∧
    (stepKeyedOpNet mode net uid vid).2 = (stepOpNet mode net.eraseKeys uid vid).2 := by
  have hS1 : (stepKeyedOpStage1 mode net uid vid).1.eraseKeys = (stepOpStage1 mode net.eraseKeys uid vid).1 ∧
             (stepKeyedOpStage1 mode net uid vid).2 = (stepOpStage1 mode net.eraseKeys uid vid).2 := by
    unfold stepKeyedOpStage1 stepOpStage1 KeyedOpNet.eraseKeys; dsimp only
    rw [findOpNode_map_eraseKey, findOpNode_map_eraseKey]
    cases findKeyedNode net.nodes uid with | none => exact ⟨rfl, rfl⟩ | some u =>
    cases findKeyedNode net.nodes vid with | none => exact ⟨rfl, rfl⟩ | some v =>
    cases net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with | none => exact ⟨rfl, rfl⟩ | some em =>
    dsimp only [Option.map, KeyedOpNode.eraseKey]; rw [removeOpNodes_map_eraseKey]
    cases u.tag with
    | negTag _ => exact ⟨rfl, rfl⟩
    | posTag pt => cases v.tag with
      | posTag _ => cases pt <;> exact ⟨rfl, rfl⟩
      | negTag nt =>
        cases pt <;> cases nt <;>
        first | exact ⟨rfl, rfl⟩
              | (dsimp only [KeyedOpNode.fanPt, OpNode.fanPt]
                 cases pureFPlusOracle em.weight (u.fanWire.fwd PosRat.one) (v.fanWire.fwd PosRat.one) <;> exact ⟨rfl, rfl⟩)
  unfold stepKeyedOpNet stepOpNet KeyedOpNet.eraseKeys; dsimp only
  have h1 := hS1.1; unfold KeyedOpNet.eraseKeys at h1
  rw [← congrArg OpNet.nodes h1, ← congrArg OpNet.wires h1, ← congrArg OpNet.nextId h1,
      ← congrArg OpNet.nextOrigin h1, ← congrArg OpNet.eventClock h1, hS1.2]; exact ⟨rfl, rfl⟩

theorem theorem_eraseKeys_runKeyedOpSched (mode : BridgeMode) (net : KeyedOpNet) (s : List (Nat × Nat)) :
    (runKeyedOpSched mode net s).1.eraseKeys = (runOpSched mode net.eraseKeys s).1 ∧
    (runKeyedOpSched mode net s).2 = (runOpSched mode net.eraseKeys s).2 := by
  induction s generalizing net with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    unfold runKeyedOpSched runOpSched; dsimp only
    have ⟨h1, h2⟩ := theorem_eraseKeys_stepKeyedOpNet mode net p.1 p.2
    have ⟨h3, h4⟩ := ih (stepKeyedOpNet mode net p.1 p.2).1; rw [h1] at h3 h4; exact ⟨h3, by rw [h2, h4]⟩

/-! ### 3E. Universal `RefStackNet <-> OpNet <-> KeyedOpNet` 3-Way Bisimulation -/

inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] [] | cons {a b xs ys} : R a b → ListRel R xs ys → ListRel R (a :: xs) (b :: ys)
inductive OptRel {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop where
  | none : OptRel R none none | some {a b} : R a b → OptRel R (some a) (some b)

def NodeCoupled (rn : RefStackNode) (fn : OpNode) : Prop :=
  rn.id = fn.id ∧ rn.tag = fn.tag ∧ rn.origin = fn.origin ∧ evalStack rn.stack = fn.fanPt
def WireCoupled (re : RefStackWire) (fe : OpWire) : Prop :=
  re.src = fe.src ∧ re.dst = fe.dst ∧ HomeoEq (evalStackOpHomeo re.op) fe.weight
structure PureFPlusRefBisim (R : RefStackNet) (F : OpNet) : Prop where
  nodes_rel : ListRel NodeCoupled R.nodes F.nodes
  wires_rel : ListRel WireCoupled R.wires F.wires
  nextId_eq : R.nextId = F.nextId
  nextOrig_eq : R.nextOrigin = F.nextOrigin
  clock_eq : R.eventClock = F.eventClock

theorem listRel_map_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (hfg : ∀ a b, R a b → f a = g b) : xs.map f = ys.map g := by
  induction h with | nil => rfl | cons hab _ ih => simp only [List.map_cons, hfg _ _ hab, ih]

theorem PureFPlusRefBisim.topology_eq {R : RefStackNet} {F : OpNet} (h : PureFPlusRefBisim R F) : R.topology = F.topology := by
  unfold RefStackNet.topology OpNet.topology
  rw [listRel_map_eq h.nodes_rel (fun _ _ ⟨h1, h2, h3, _⟩ => by rw [h1, h2, h3]),
      listRel_map_eq h.wires_rel (fun _ _ ⟨h1, h2, _⟩ => by rw [h1, h2]), h.nextId_eq, h.nextOrig_eq, h.clock_eq]

theorem listRel_find? {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (hpq : ∀ a b, R a b → p a = q b) : OptRel R (xs.find? p) (ys.find? q) := by
  induction h with | nil => exact OptRel.none | cons hab _ ih => simp only [List.find?, hpq _ _ hab]; cases q _ with | true => exact OptRel.some hab | false => exact ih
theorem listRel_filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (hpq : ∀ a b, R a b → p a = q b) : ListRel R (xs.filter p) (ys.filter q) := by
  induction h with | nil => exact ListRel.nil | cons hab _ ih => simp only [List.filter, hpq _ _ hab]; cases q _ with | true => exact ListRel.cons hab ih | false => exact ih
theorem listRel_map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {f : α → γ} {g : β → δ} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (hfg : ∀ a b, R a b → S (f a) (g b)) : ListRel S (xs.map f) (ys.map g) := by
  induction h with | nil => exact ListRel.nil | cons hab _ ih => exact ListRel.cons (hfg _ _ hab) ih

private structure CompileStateCoupled (sr : RefCompileState) (so : OpCompileState) : Prop where
  nodes_rel : ListRel NodeCoupled sr.nodes so.nodes
  wires_rel : ListRel WireCoupled sr.wires so.wires
  nextId_eq : sr.nextId = so.nextId
  nextOrig_eq : sr.nextOrigin = so.nextOrigin

private theorem compileStateCoupled_addNode {sr : RefCompileState} {so : OpCompileState}
    (h : CompileStateCoupled sr so) (tag : NodeTag) (orig : Nat) :
    CompileStateCoupled (sr.addNode tag orig).1 (so.addNode tag orig).1 ∧ (sr.addNode tag orig).2 = (so.addNode tag orig).2 :=
  ⟨⟨ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩ h.nodes_rel, h.wires_rel, by dsimp [RefCompileState.addNode, OpCompileState.addNode]; rw [h.nextId_eq], by dsimp [RefCompileState.addNode, OpCompileState.addNode]; rw [h.nextOrig_eq]⟩, h.nextId_eq⟩

private theorem compileStateCoupled_addWire {sr : RefCompileState} {so : OpCompileState}
    (h : CompileStateCoupled sr so) (src dst : PortEndpoint) {op : StackOp} {w : PosHomeo} (hw : HomeoEq (evalStackOpHomeo op) w) :
    CompileStateCoupled (sr.addWire src dst op) (so.addWire src dst w) :=
  ⟨h.nodes_rel, ListRel.cons ⟨rfl, rfl, hw⟩ h.wires_rel, h.nextId_eq, h.nextOrig_eq⟩

private theorem wireVarUses_coupled (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat))
    {sr : RefCompileState} {so : OpCompileState} (h : CompileStateCoupled sr so) :
    CompileStateCoupled (wireVarUsesRef srcEp uses sr) (wireVarUsesOp srcEp uses so) := by
  have hb0 : ∀ k : Nat, HomeoEq (evalStackOpHomeo (.bshift 0 (Int.ofNat k))) (iterateHomeo genx k) := fun k => by
    unfold evalStackOpHomeo bshiftHomeo; simp only [Int.ofNat_eq_coe, Int.ofNat_zero_le, ↓reduceIte, Int.toNat_natCast]; exact HomeoEq.refl _
  induction uses generalizing srcEp sr so with
  | nil =>
    have ⟨hc1, hid⟩ := compileStateCoupled_addNode h (.negTag .eraNeg) 0; unfold wireVarUsesRef wireVarUsesOp; dsimp only; rw [hid]
    exact compileStateCoupled_addWire hc1 srcEp _ (HomeoEq.refl _)
  | cons hd tl ih =>
    rcases hd with ⟨ep1, k1⟩; cases tl with
    | nil => exact compileStateCoupled_addWire h srcEp ep1 (hb0 k1)
    | cons _ _ =>
      unfold wireVarUsesRef wireVarUsesOp; dsimp only; rw [h.nextOrig_eq]
      have ⟨hc1, hid⟩ := compileStateCoupled_addNode h (.negTag .dupNeg) so.nextOrigin; rw [hid]
      exact ih _ (compileStateCoupled_addWire (compileStateCoupled_addWire hc1 srcEp _ (HomeoEq.refl _)) _ ep1 (hb0 k1))

theorem theorem_translate_pureFPlusRefBisim (ct : ClosedTerm) :
    PureFPlusRefBisim (translateRefStack ct) (translateOpNet ct) := by
  have hrec : ∀ (t : UTLC) {sr : RefCompileState} {so : OpCompileState}, CompileStateCoupled sr so →
      (compileRefRec t sr).1 = (compileOpRec t so).1 ∧ (compileRefRec t sr).2.1 = (compileOpRec t so).2.1 ∧
      CompileStateCoupled (compileRefRec t sr).2.2 (compileOpRec t so).2.2 := by
    intro t; induction t with
    | var _ => intro _ _ h; exact ⟨rfl, rfl, h⟩
    | lam body ih =>
      intro sr so h; unfold compileRefRec compileOpRec; dsimp only
      have ⟨hc1, hlid⟩ := compileStateCoupled_addNode h (.posTag .lam) 0; have ⟨hp, he, hc2⟩ := ih hc1; rw [hlid, hp, he]
      cases (compileOpRec body (so.addNode (.posTag .lam) 0).1).1 with
      | port ep => exact ⟨rfl, rfl, wireVarUses_coupled _ _ (compileStateCoupled_addWire hc2 ep _ (HomeoEq.refl _))⟩
      | var _ => exact ⟨rfl, rfl, wireVarUses_coupled _ _ hc2⟩
    | app fn arg ihf iha =>
      intro sr so h; unfold compileRefRec compileOpRec; dsimp only
      have ⟨hc1, haid⟩ := compileStateCoupled_addNode h (.negTag .app) 0
      have ⟨hfp, hfe, hc2⟩ := ihf hc1; have ⟨hap, hae, hc3⟩ := iha hc2; rw [haid, hfp, hfe, hap, hae]
      cases (compileOpRec fn (so.addNode (.negTag .app) 0).1).1 with
      | port epf =>
        have hc4 := compileStateCoupled_addWire hc3 epf (.node (so.addNode (.negTag .app) 0).2 .p0) (op := .id) (w := PosHomeo.id) (HomeoEq.refl _)
        cases (compileOpRec arg (compileOpRec fn (so.addNode (.negTag .app) 0).1).2.2).1 with
        | port epa => exact ⟨rfl, rfl, compileStateCoupled_addWire hc4 epa _ (HomeoEq.refl _)⟩
        | var _ => exact ⟨rfl, rfl, hc4⟩
      | var _ =>
        cases (compileOpRec arg (compileOpRec fn (so.addNode (.negTag .app) 0).1).2.2).1 with
        | port epa => exact ⟨rfl, rfl, compileStateCoupled_addWire hc3 epa _ (HomeoEq.refl _)⟩
        | var _ => exact ⟨rfl, rfl, hc3⟩
  unfold translateRefStack translateOpNet translateRefStackUTLC translateOpNetUTLC
  have ⟨hp, _, hc⟩ := hrec ct.term (sr := ⟨[], [], 0, 1⟩) (so := ⟨[], [], 0, 1⟩) ⟨ListRel.nil, ListRel.nil, rfl, rfl⟩
  dsimp only; rw [hp]; cases (compileOpRec ct.term ⟨[], [], 0, 1⟩).1 with
  | port ep => have hcF := compileStateCoupled_addWire hc ep .root (op := .id) (w := PosHomeo.id) (HomeoEq.refl _); exact ⟨hcF.nodes_rel, hcF.wires_rel, hcF.nextId_eq, hcF.nextOrig_eq, rfl⟩
  | var _ => exact ⟨hc.nodes_rel, hc.wires_rel, hc.nextId_eq, hc.nextOrig_eq, rfl⟩

theorem theorem_pureFPlus_refStack_all9_step_bisim (mode : BridgeMode)
    {R : RefStackNet} {F : OpNet} (h : PureFPlusRefBisim R F) (uid vid : Nat) :
    PureFPlusRefBisim (stepRefStack mode R uid vid).1 (stepOpNet mode F uid vid).1 ∧
    (stepRefStack mode R uid vid).2 = (stepOpNet mode F uid vid).2 ∧
    (stepRefStack mode R uid vid).1.topology = (stepOpNet mode F uid vid).1.topology := by
  have hSock1 : ∀ sid {rw fw}, ListRel WireCoupled rw fw → ListRel WireCoupled (contractOneSocketRef sid rw) (contractOneSocketOp sid fw) := by
    intro sid rw fw hw; unfold contractOneSocketRef contractOneSocketOp; dsimp only
    have hI : OptRel WireCoupled (rw.find? (fun e => e.dst == .sock sid)) (fw.find? (fun e => e.dst == .sock sid)) :=
      listRel_find? hw (fun _ _ hab => by rw [hab.2.1])
    have hO : OptRel WireCoupled (rw.find? (fun e => e.src == .sock sid)) (fw.find? (fun e => e.src == .sock sid)) :=
      listRel_find? hw (fun _ _ hab => by rw [hab.1])
    have hR : ListRel WireCoupled (rw.filter (fun e => e.src != .sock sid && e.dst != .sock sid))
                                  (fw.filter (fun e => e.src != .sock sid && e.dst != .sock sid)) :=
      listRel_filter hw (fun _ _ hab => by rw [hab.1, hab.2.1])
    generalize rw.find? (fun e => e.dst == .sock sid) = iR at hI ⊢; generalize fw.find? (fun e => e.dst == .sock sid) = iF at hI ⊢
    generalize rw.find? (fun e => e.src == .sock sid) = oR at hO ⊢; generalize fw.find? (fun e => e.src == .sock sid) = oF at hO ⊢
    cases hI with
    | none => exact hR
    | @some e1r e1f h1 => cases hO with
      | none => exact hR
      | @some e2r e2f h2 =>
        dsimp only; rw [h1.1, h2.2.1]; by_cases hl : (e1f.src == PortEndpoint.sock sid || e2f.dst == PortEndpoint.sock sid) = true
        · rw [if_pos hl, if_pos hl]; exact hR
        · rw [if_neg hl, if_neg hl]; exact ListRel.cons ⟨rfl, rfl, (evalStackOpHomeo_mkStackCat _ _).trans (h1.2.2.comp h2.2.2)⟩ hR
  have hS1 : PureFPlusRefBisim (stepRefStage1 mode R uid vid).1 (stepOpStage1 mode F uid vid).1 ∧
             (stepRefStage1 mode R uid vid).2 = (stepOpStage1 mode F uid vid).2 := by
    unfold stepRefStage1 stepOpStage1
    have hu : OptRel NodeCoupled (findRefNode R.nodes uid) (findOpNode F.nodes uid) :=
      listRel_find? h.nodes_rel (fun _ _ hab => by rw [hab.1])
    have hv : OptRel NodeCoupled (findRefNode R.nodes vid) (findOpNode F.nodes vid) :=
      listRel_find? h.nodes_rel (fun _ _ hab => by rw [hab.1])
    have hem : OptRel WireCoupled (R.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0))
                                  (F.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0)) :=
      listRel_find? h.wires_rel (fun _ _ hab => by rw [hab.1, hab.2.1])
    generalize findRefNode R.nodes uid = uR at hu ⊢; generalize findOpNode F.nodes uid = uF at hu ⊢
    generalize findRefNode R.nodes vid = vR at hv ⊢; generalize findOpNode F.nodes vid = vF at hv ⊢
    generalize R.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = emR at hem ⊢
    generalize F.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = emF at hem ⊢
    cases hu with | none => exact ⟨h, rfl⟩ | @some ur uf huc =>
    cases hv with | none => exact ⟨h, rfl⟩ | @some vr vf hvc =>
    cases hem with | none => exact ⟨h, rfl⟩ | @some emr emf hemc =>
    dsimp only; rcases huc with ⟨_, hut, huo, hus⟩; rcases hvc with ⟨_, hvt, hvo, hvs⟩; rcases hemc with ⟨_, _, hw⟩
    have hBN : ListRel NodeCoupled (R.nodes.filter (fun nd => nd.id != uid && nd.id != vid))
                                   (F.nodes.filter (fun nd => nd.id != uid && nd.id != vid)) :=
      listRel_filter h.nodes_rel (fun _ _ hab => by rw [hab.1])
    have hBW : ListRel WireCoupled
        ((R.wires.filter (fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0))).map
          (fun e => { e with src := detachAux4 uid vid e.src, dst := detachAux4 uid vid e.dst }))
        ((F.wires.filter (fun e => !(e.src == .node uid .p0 && e.dst == .node vid .p0))).map
          (fun e => { e with src := detachAux4 uid vid e.src, dst := detachAux4 uid vid e.dst })) :=
      listRel_map (listRel_filter h.wires_rel (fun _ _ hab => by rw [hab.1, hab.2.1]))
        (fun _ _ hab => ⟨by rw [hab.1], by rw [hab.2.1], hab.2.2⟩)
    rw [hut, hvt]; cases uf.tag with
    | negTag _ => exact ⟨h, rfl⟩
    | posTag pt => cases vf.tag with
      | posTag _ => cases pt <;> exact ⟨h, rfl⟩
      | negTag nt =>
        cases pt with
        | lam => cases nt with
          | app =>
            have hBr := (theorem_refBridge_eq_opBridge mode emr.op).trans (theorem_opBridge_congr mode hw)
            exact ⟨⟨hBN, ListRel.cons ⟨rfl, rfl, (evalStackOpHomeo_mkStackRev _).trans hBr.inv⟩ (ListRel.cons ⟨rfl, rfl, hBr⟩ hBW), h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
          | eraNeg =>
            exact ⟨⟨ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩ (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, rfl, evalStack_origin⟩ hBN),
              ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩ (ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩ hBW),
              congrArg (· + 2) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
          | dupNeg =>
            have hPt : evalStack (FracStack.liftSlot1 (evalStackOp (.rev emr.op) vr.stack)) = (dupLamFan vf.fanWire emf.weight).fwd PosRat.one := by
              rw [evalStack_liftSlot1, theorem_evalStack_evalStackOp_rev, hw.bwd_eq, hvs, dupLamFan_at_one]; rfl
            exact ⟨⟨ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩ (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, rfl, evalStack_origin⟩
                (ListRel.cons ⟨congrArg (· + 2) h.nextId_eq, rfl, hvo, hPt⟩ (ListRel.cons ⟨congrArg (· + 3) h.nextId_eq, rfl, hvo, hPt⟩ hBN))),
              ListRel.cons ⟨by rw [h.nextId_eq], rfl, hw⟩ (ListRel.cons ⟨by rw [h.nextId_eq], rfl, hw⟩
                (ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩ (ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩
                  (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩ (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩
                    (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩ (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩ hBW))))))),
              congrArg (· + 4) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
          | _ => exact ⟨h, rfl⟩
        | eraPos => cases nt with
          | eraNeg => exact ⟨⟨hBN, hBW, h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
          | app =>
            exact ⟨⟨ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩ (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, rfl, evalStack_origin⟩ hBN),
              ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩ (ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩ hBW),
              congrArg (· + 2) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
          | dupNeg =>
            exact ⟨⟨ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩ (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, rfl, evalStack_origin⟩ hBN),
              ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩ (ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩ hBW),
              congrArg (· + 2) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
          | _ => exact ⟨h, rfl⟩
        | dupPos => cases nt with
          | eraNeg =>
            exact ⟨⟨ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩ (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, rfl, evalStack_origin⟩ hBN),
              ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩ (ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩ hBW),
              congrArg (· + 2) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
          | app =>
            have hPt : evalStack (evalStackOp emr.op ur.stack) = (PosHomeo.comp uf.fanWire emf.weight).fwd PosRat.one := by rw [theorem_evalStack_evalStackOp, hw, hus]; rfl
            exact ⟨⟨ListRel.cons ⟨h.nextId_eq, rfl, rfl, evalStack_origin⟩ (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, rfl, evalStack_origin⟩
                (ListRel.cons ⟨congrArg (· + 2) h.nextId_eq, rfl, huo, hPt⟩ (ListRel.cons ⟨congrArg (· + 3) h.nextId_eq, rfl, huo, hPt⟩ hBN))),
              ListRel.cons ⟨rfl, by rw [h.nextId_eq], hw⟩ (ListRel.cons ⟨rfl, by rw [h.nextId_eq], hw⟩
                (ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩ (ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩
                  (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩ (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩
                    (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩ (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], HomeoEq.refl _⟩ hBW))))))),
              congrArg (· + 4) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
          | dupNeg =>
            rw [theorem_pureFPlusOracle_eq_refOracle hw hus hvs]
            cases refOracle emr.op ur.stack vr.stack with
            | true =>
              rw [if_pos rfl, if_pos rfl]
              exact ⟨⟨hBN, ListRel.cons ⟨rfl, rfl, hw⟩ (ListRel.cons ⟨rfl, rfl, hw⟩ hBW), h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
            | false =>
              rw [if_neg (fun c => Bool.noConfusion c), if_neg (fun c => Bool.noConfusion c)]
              have hPN : evalStack (evalStackOp (.rev emr.op) vr.stack) = (PosHomeo.comp vf.fanWire emf.weight.inv).fwd PosRat.one := by rw [theorem_evalStack_evalStackOp_rev, hw.bwd_eq, hvs]; rfl
              have hPP : evalStack (evalStackOp emr.op ur.stack) = (PosHomeo.comp uf.fanWire emf.weight).fwd PosRat.one := by rw [theorem_evalStack_evalStackOp, hw, hus]; rfl
              exact ⟨⟨ListRel.cons ⟨h.nextId_eq, rfl, hvo, hPN⟩ (ListRel.cons ⟨congrArg (· + 1) h.nextId_eq, rfl, hvo, hPN⟩
                  (ListRel.cons ⟨congrArg (· + 2) h.nextId_eq, rfl, huo, hPP⟩ (ListRel.cons ⟨congrArg (· + 3) h.nextId_eq, rfl, huo, hPP⟩ hBN))),
                ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩ (ListRel.cons ⟨rfl, by rw [h.nextId_eq], HomeoEq.refl _⟩
                  (ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩ (ListRel.cons ⟨by rw [h.nextId_eq], rfl, HomeoEq.refl _⟩
                    (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], hw⟩ (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], hw⟩
                      (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], hw⟩ (ListRel.cons ⟨by rw [h.nextId_eq], by rw [h.nextId_eq], hw⟩ hBW))))))),
                congrArg (· + 4) h.nextId_eq, h.nextOrig_eq, congrArg (· + 1) h.clock_eq⟩, rfl⟩
          | _ => exact ⟨h, rfl⟩
        | _ => exact ⟨h, rfl⟩
  unfold stepRefStack stepOpNet; dsimp only
  have hF : PureFPlusRefBisim { (stepRefStage1 mode R uid vid).1 with wires := contractSockets4Ref (stepRefStage1 mode R uid vid).1.wires }
                              { (stepOpStage1 mode F uid vid).1 with wires := contractSockets4Op (stepOpStage1 mode F uid vid).1.wires } :=
    ⟨hS1.1.nodes_rel, hSock1 3 (hSock1 2 (hSock1 1 (hSock1 0 hS1.1.wires_rel))), hS1.1.nextId_eq, hS1.1.nextOrig_eq, hS1.1.clock_eq⟩
  exact ⟨hF, hS1.2, hF.topology_eq⟩

theorem runSched_bisim (mode : BridgeMode) (s : List (Nat × Nat)) :
    ∀ {R : RefStackNet} {F : OpNet}, PureFPlusRefBisim R F →
      PureFPlusRefBisim (runRefSched mode R s).1 (runOpSched mode F s).1 ∧
      (runRefSched mode R s).2 = (runOpSched mode F s).2 ∧ (runRefSched mode R s).1.topology = (runOpSched mode F s).1.topology := by
  induction s with
  | nil => intro _ _ h; exact ⟨h, rfl, h.topology_eq⟩
  | cons p rest ih =>
    intro R F h; have ⟨h1, hr1, _⟩ := theorem_pureFPlus_refStack_all9_step_bisim mode h p.1 p.2
    have ⟨hF, hrF, hT⟩ := ih h1; unfold runRefSched runOpSched; dsimp only; exact ⟨hF, by rw [hr1, hrF], hT⟩

/-- **Headline Theorem 3.2 (`theorem_all_closed_utlc_all_schedules_keyed_opNet_refStack_bisim`)**:
    For EVERY `mode ∈ {BF, NB}`, EVERY `ct : ClosedTerm`, and EVERY schedule `s`:
    `RefStackNet`, `OpNet`, and `KeyedOpNet` execute in 100% lockstep! -/
theorem theorem_all_closed_utlc_all_schedules_keyed_opNet_refStack_bisim
    (mode : BridgeMode) (ct : ClosedTerm) (s : List (Nat × Nat)) :
    let R_res := runRefSched mode (translateRefStack ct) s
    let F_res := runOpSched mode (translateOpNet ct) s
    let K_res := runKeyedOpSched mode (translateKeyedOpNet ct) s
    K_res.1.eraseKeys = F_res.1 ∧ PureFPlusRefBisim R_res.1 K_res.1.eraseKeys ∧
    K_res.2 = F_res.2 ∧ R_res.2 = K_res.2 ∧ R_res.1.topology = K_res.1.topology := by
  have ⟨hBis, hTr, hTop⟩ := runSched_bisim mode s (theorem_translate_pureFPlusRefBisim ct)
  have ⟨hE1, hE2⟩ := theorem_eraseKeys_runKeyedOpSched mode (translateKeyedOpNet ct) s
  rw [theorem_eraseKeys_translate ct] at hE1 hE2
  exact ⟨hE1, hE1.symm ▸ hBis, hE2, hTr.trans hE2.symm, by unfold KeyedOpNet.topology; rw [hE1]; exact hTop⟩

end ConcreteKeyedOpNet

/-! ============================================================================
    SECTION 4 — Zero-Choice Unfolded Graph, `State`, `FlatInv`,
                `LocalReplace` & Vertex-Level `Downward` (`β` Free-End Engine)
    ============================================================================ -/

section UnfoldedGraphAndFlatInv

structure State where
  t : PosRat
  S : PosRat → List Bool
  zero_below : ∀ x : PosRat, x < t → S x = []
theorem State.ext {a b : State} (ht : a.t = b.t) (hS : a.S = b.S) : a = b := by cases a; cases b; cases ht; cases hS; rfl
def State.empty (t : PosRat) : State := ⟨t, fun _ => [], fun _ _ => rfl⟩

def State.mapHomeo (w : PosHomeo) (st : State) : State :=
  ⟨w.fwd st.t, fun y => st.S (w.bwd y), fun y hy => st.zero_below _ (by simpa [w.bwd_fwd] using w.bwd_strictMono hy)⟩
@[simp] theorem State.mapHomeo_t (w : PosHomeo) (st : State) : (st.mapHomeo w).t = w.fwd st.t := rfl
@[simp] theorem State.mapHomeo_S (w : PosHomeo) (st : State) (y : PosRat) : (st.mapHomeo w).S y = st.S (w.bwd y) := rfl
@[simp] theorem State.mapHomeo_id (st : State) : st.mapHomeo PosHomeo.id = st := State.ext rfl rfl
theorem State.mapHomeo_comp (u v : PosHomeo) (st : State) : st.mapHomeo (PosHomeo.comp u v) = (st.mapHomeo u).mapHomeo v := rfl
@[simp] theorem State.mapHomeo_inv_cancel (w : PosHomeo) (st : State) : (st.mapHomeo w).mapHomeo w.inv = st :=
  State.ext (w.bwd_fwd st.t) (funext fun x => by change st.S (w.bwd (w.fwd x)) = st.S x; rw [w.bwd_fwd])
@[simp] theorem State.mapHomeo_cancel_inv (w : PosHomeo) (st : State) : (st.mapHomeo w.inv).mapHomeo w = st :=
  State.ext (w.fwd_bwd st.t) (funext fun x => by change st.S (w.fwd (w.bwd x)) = st.S x; rw [w.fwd_bwd])
theorem State.mapHomeo_empty (w : PosHomeo) (t : PosRat) : (State.empty t).mapHomeo w = State.empty (w.fwd t) := State.ext rfl rfl

theorem PosRat.le_of_not_lt {x y : PosRat} (h : ¬ x < y) : y ≤ x :=
  (PosRat.le_total y x).elim id fun hg => if e : x = y then e ▸ PosRat.le_refl _ else False.elim (h (PosRat.lt_of_le_of_ne hg e))

def State.shiftUp (st : State) : State :=
  ⟨PosRat.addNat 1 st.t, fun y => if PosRat.one < y then st.S (PosRat.subOne y) else [], fun y hy => by
    dsimp only; by_cases h1 : PosRat.one < y
    · rw [if_pos h1]; exact st.zero_below _ (by rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1]; exact hy)
    · rw [if_neg h1]⟩
@[simp] theorem State.shiftUp_t (st : State) : st.shiftUp.t = PosRat.addNat 1 st.t := rfl

def State.shiftDown (st : State) (ht : PosRat.one < st.t) : State :=
  ⟨PosRat.subOne st.t, fun x => st.S (PosRat.addNat 1 x), fun x hx =>
    st.zero_below _ (by rw [← PosRat.addNat_one_subOne ht]; exact (PosRat.addNat_lt_addNat 1).mpr hx)⟩
@[simp] theorem State.shiftDown_t (st : State) (ht : PosRat.one < st.t) : (st.shiftDown ht).t = PosRat.subOne st.t := rfl

theorem State.shiftDown_shiftUp (st : State) : st.shiftUp.shiftDown (PosRat.one_lt_addNat_one st.t) = st :=
  State.ext (PosRat.subOne_addNat_one st.t) (funext fun x => by
    change (if PosRat.one < PosRat.addNat 1 x then st.S (PosRat.subOne (PosRat.addNat 1 x)) else []) = st.S x
    rw [if_pos (PosRat.one_lt_addNat_one x), PosRat.subOne_addNat_one])

theorem State.shiftUp_shiftDown (st : State) (ht : PosRat.one < st.t) : (st.shiftDown ht).shiftUp = st :=
  State.ext (PosRat.addNat_one_subOne ht) (funext fun y => by
    change (if PosRat.one < y then st.S (PosRat.addNat 1 (PosRat.subOne y)) else []) = st.S y
    by_cases h1 : PosRat.one < y
    · rw [if_pos h1, PosRat.addNat_one_subOne h1]
    · rw [if_neg h1]; exact (st.zero_below y (PosRat.lt_of_le_of_lt (PosRat.le_of_not_lt h1) ht)).symm)

def State.shiftUpIter : Nat → State → State | 0, st => st | k + 1, st => (State.shiftUpIter k st).shiftUp
theorem State.shiftUpIter_t (k : Nat) (st : State) : (State.shiftUpIter k st).t = PosRat.addNat k st.t := by
  induction k with | zero => exact (PosRat.addNat_zero st.t).symm | succ j ih => change PosRat.addNat 1 _ = _; rw [ih, PosRat.addNat_add, Nat.add_comm 1 j]
theorem State.shiftUpIter_add (a b : Nat) (st : State) : State.shiftUpIter (a + b) st = State.shiftUpIter b (State.shiftUpIter a st) := by
  induction b with | zero => rfl | succ j ih => change (State.shiftUpIter (a + j) st).shiftUp = _; rw [ih]; rfl

theorem State.mapHomeo_iterGenx_of_ge_one (k : Nat) {st : State} (hst : PosRat.one ≤ st.t) :
    st.mapHomeo (iterateHomeo genx k) = State.shiftUpIter k st := by
  have hstep : ∀ {s : State}, PosRat.one ≤ s.t → s.mapHomeo genx = s.shiftUp := fun {s} hs =>
    State.ext (genx_eval_ge_one hs) (funext fun y => by
      change s.S (genX.fwd y) = if PosRat.one < y then s.S (PosRat.subOne y) else []
      by_cases h2 : PosRat.two ≤ y
      · rw [if_pos (PosRat.lt_of_lt_of_le PosRat.one_lt_two h2), genX_eval_ge_two h2]
      · have hgt : y < PosRat.addNat 1 s.t := PosRat.lt_of_lt_of_le (PosRat.lt_iff_not_le.mpr h2) (by rw [← PosRat.addNat_one_one]; exact (PosRat.addNat_le_addNat 1).mpr hs)
        rw [s.zero_below _ (by have hm := genx.bwd_strictMono hgt; rwa [← genx_eval_ge_one hs, genx.bwd_fwd] at hm)]
        by_cases h1 : PosRat.one < y
        · rw [if_pos h1]; exact (s.zero_below _ (by rw [← PosRat.addNat_lt_addNat 1, PosRat.addNat_one_subOne h1]; exact hgt)).symm
        · rw [if_neg h1])
  induction k with
  | zero => exact State.mapHomeo_id st
  | succ j ih =>
    rw [iterateHomeo, State.mapHomeo_comp, ih]
    exact hstep (by rw [State.shiftUpIter_t]; cases j with | zero => simpa only [PosRat.addNat_zero] using hst | succ m => exact PosRat.le_of_lt (PosRat.one_lt_addNat_succ m st.t))

theorem State.mapHomeo_opBridge_eq_shiftDown_mapHomeo (mode : BridgeMode) (w : PosHomeo)
    {st : State} (hst : PosRat.one < st.t) (hB : PosRat.one < (opBridge mode w).fwd st.t) :
    st.mapHomeo (opBridge mode w) = (st.shiftDown hst).mapHomeo w := by
  have htEq := opBridge_fwd_eq_of_gt_one mode w hst hB
  refine State.ext htEq (funext fun y => ?_)
  change st.S ((opBridge mode w).bwd y) = st.S (PosRat.addNat 1 (w.bwd y))
  by_cases hy : (opBridge mode w).fwd st.t ≤ y
  · rw [opBridge_highRay_bwd mode w (PosRat.le_of_lt (PosRat.lt_of_lt_of_le hB hy))]
  · have hylt := PosRat.lt_iff_not_le.mpr hy
    rw [st.zero_below _ (by simpa [(opBridge mode w).bwd_fwd] using (opBridge mode w).bwd_strictMono hylt),
        st.zero_below _ (by rw [htEq] at hylt; rw [← PosRat.addNat_one_subOne hst]; exact (PosRat.addNat_lt_addNat 1).mpr (by simpa [w.bwd_fwd] using w.bwd_strictMono hylt))]

def State.pushBit (p : PosRat) (st : State) (hp : st.t ≤ p) (b : Bool) : State :=
  ⟨st.t, fun x => if x = p then b :: st.S p else st.S x, fun x hx => by
    dsimp only; rw [if_neg (fun e : x = p => by subst e; exact PosRat.lt_irrefl _ (PosRat.lt_of_lt_of_le hx hp))]; exact st.zero_below x hx⟩

theorem State.pushBit_inj {p : PosRat} {b1 b2 : Bool} {st1 st2 : State} {hp1 : st1.t ≤ p} {hp2 : st2.t ≤ p}
    (h : State.pushBit p st1 hp1 b1 = State.pushBit p st2 hp2 b2) : b1 = b2 ∧ st1 = st2 := by
  have hS := fun x => congrFun (congrArg State.S h) x
  have ht := congrArg State.t h; change st1.t = st2.t at ht
  have hSp := hS p; simp only [State.pushBit, ↓reduceIte, List.cons.injEq] at hSp
  exact ⟨hSp.1, State.ext ht (funext fun x => if hx : x = p then hx ▸ hSp.2 else by have hSx := hS x; simp only [State.pushBit, hx, ↓reduceIte] at hSx; exact hSx)⟩

def State.liftState (p : PosRat) (i : Bool) (st : State) : State := if hp : st.t ≤ p then State.pushBit p st hp i else st
def liftFactor (k : NatFanKey) (p : PosRat) (i : Bool) (st : State) : FG (Nat × Bool) := if st.t < p then natSocketElem k i else fgOne
@[simp] theorem State.liftState_t (p : PosRat) (i : Bool) (st : State) : (State.liftState p i st).t = st.t := by unfold State.liftState; split <;> rfl
theorem State.liftState_of_le {p : PosRat} {i : Bool} {st : State} (hp : st.t ≤ p) : State.liftState p i st = State.pushBit p st hp i := dif_pos hp
theorem State.liftState_of_gt {p : PosRat} {i : Bool} {st : State} (hp : p < st.t) : State.liftState p i st = st := dif_neg (PosRat.lt_iff_not_le.mp hp)
theorem State.liftState_S_ne {p x : PosRat} (hxp : x ≠ p) (i : Bool) (st : State) : (State.liftState p i st).S x = st.S x := by
  unfold State.liftState; by_cases hp : st.t ≤ p
  · rw [dif_pos hp]; change (if x = p then _ else st.S x) = st.S x; rw [if_neg hxp]
  · rw [dif_neg hp]

theorem State.liftState_mapHomeo (w : PosHomeo) (p : PosRat) (i : Bool) (st : State) :
    (State.liftState p i st).mapHomeo w = State.liftState (w.fwd p) i (st.mapHomeo w) := by
  unfold State.liftState; dsimp only [State.mapHomeo_t]; by_cases hp : st.t ≤ p
  · rw [dif_pos hp, dif_pos (w.mono hp)]; refine State.ext rfl (funext fun y => ?_)
    change (if w.bwd y = p then i :: st.S p else st.S (w.bwd y)) = (if y = w.fwd p then i :: st.S (w.bwd (w.fwd p)) else st.S (w.bwd y))
    by_cases hy : y = w.fwd p
    · subst hy; rw [if_pos (w.bwd_fwd p), if_pos rfl, w.bwd_fwd]
    · rw [if_neg (fun e : w.bwd y = p => hy (e ▸ (w.fwd_bwd y).symm)), if_neg hy]
  · rw [dif_neg hp, dif_neg (fun h => hp ((w.fwd_le_iff _ _).mp h))]

theorem liftFactor_mapHomeo (k : NatFanKey) (w : PosHomeo) (p : PosRat) (i : Bool) (st : State) :
    liftFactor k (w.fwd p) i (st.mapHomeo w) = liftFactor k p i st := by
  unfold liftFactor; dsimp only [State.mapHomeo_t]
  by_cases h : st.t < p
  · rw [if_pos (w.strictMono h), if_pos h]
  · rw [if_neg (fun h' => h ((w.fwd_lt_iff _ _).mp h')), if_neg h]

theorem State.liftState_shiftUp (p : PosRat) (i : Bool) (st : State) :
    (State.liftState p i st).shiftUp = State.liftState (PosRat.addNat 1 p) i st.shiftUp := by
  unfold State.liftState; dsimp only [State.shiftUp_t]; by_cases hp : st.t ≤ p
  · rw [dif_pos hp, dif_pos ((PosRat.addNat_le_addNat 1).mpr hp)]; refine State.ext rfl (funext fun y => ?_)
    change (if PosRat.one < y then (if PosRat.subOne y = p then i :: st.S p else st.S (PosRat.subOne y)) else []) =
           (if y = PosRat.addNat 1 p then i :: (if PosRat.one < PosRat.addNat 1 p then st.S (PosRat.subOne (PosRat.addNat 1 p)) else [])
            else if PosRat.one < y then st.S (PosRat.subOne y) else [])
    by_cases hy : y = PosRat.addNat 1 p
    · subst hy; rw [if_pos (PosRat.one_lt_addNat_one p), if_pos (PosRat.subOne_addNat_one p), if_pos rfl, if_pos (PosRat.one_lt_addNat_one p), PosRat.subOne_addNat_one]
    · rw [if_neg hy]; by_cases h1 : PosRat.one < y
      · rw [if_pos h1, if_neg (fun e : PosRat.subOne y = p => hy (e ▸ (PosRat.addNat_one_subOne h1).symm)), if_pos h1]
      · rw [if_neg h1, if_neg h1]
  · rw [dif_neg hp, dif_neg (fun h => hp ((PosRat.addNat_le_addNat 1).mp h))]

theorem liftFactor_shiftUp (k : NatFanKey) (p : PosRat) (i : Bool) (st : State) :
    liftFactor k (PosRat.addNat 1 p) i st.shiftUp = liftFactor k p i st := by
  unfold liftFactor; dsimp only [State.shiftUp_t]
  by_cases h : st.t < p
  · rw [if_pos ((PosRat.addNat_lt_addNat 1).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((PosRat.addNat_lt_addNat 1).mp h')), if_neg h]

theorem State.liftState_comm {p q : PosRat} (hpq : p ≠ q) (i j : Bool) (st : State) :
    State.liftState p i (State.liftState q j st) = State.liftState q j (State.liftState p i st) := by
  refine State.ext (by simp only [State.liftState_t]) (funext fun x => ?_)
  by_cases hp : st.t ≤ p <;> by_cases hq : st.t ≤ q
  · rw [State.liftState_of_le hq, State.liftState_of_le (show (State.pushBit q st hq j).t ≤ p from hp),
        State.liftState_of_le hp, State.liftState_of_le (show (State.pushBit p st hp i).t ≤ q from hq)]
    change (if x = p then i :: (if p = q then j :: st.S q else st.S p) else if x = q then j :: st.S q else st.S x) =
           (if x = q then j :: (if q = p then i :: st.S p else st.S q) else if x = p then i :: st.S p else st.S x)
    rw [if_neg hpq, if_neg hpq.symm]
    by_cases hxp : x = p
    · subst hxp; rw [if_pos rfl, if_neg hpq, if_pos rfl]
    · by_cases hxq : x = q
      · subst hxq; rw [if_neg hxp, if_pos rfl, if_pos rfl]
      · rw [if_neg hxp, if_neg hxq, if_neg hxq, if_neg hxp]
  · have hqt := PosRat.lt_iff_not_le.mpr hq
    rw [State.liftState_of_gt hqt, State.liftState_of_le hp, State.liftState_of_gt (show q < (State.pushBit p st hp i).t from hqt)]
  · have hpt := PosRat.lt_iff_not_le.mpr hp
    rw [State.liftState_of_le hq, State.liftState_of_gt (show p < (State.pushBit q st hq j).t from hpt), State.liftState_of_gt hpt, State.liftState_of_le hq]
  · rw [State.liftState_of_gt (PosRat.lt_iff_not_le.mpr hq), State.liftState_of_gt (PosRat.lt_iff_not_le.mpr hp), State.liftState_of_gt (PosRat.lt_iff_not_le.mpr hq)]

/-! ### Abstract Group-Labeled Graph Engine (`Walk`, `FlatInv`, `LocalReplace`, `Downward`) -/

inductive Walk {V α : Type} [DecidableEq α] (E : V → V → FG α → Prop) (s : V) : V → FG α → Prop where
  | refl : Walk E s s fgOne
  | snoc {u v : V} {g h : FG α} : Walk E s u g → E u v h → Walk E s v (fgMul h g)

def EdgeSymm {V α : Type} [DecidableEq α] (E : V → V → FG α → Prop) : Prop := ∀ u v g, E u v g → E v u (fgInv g)
theorem Walk.single {V α : Type} [DecidableEq α] {E : V → V → FG α → Prop} {u v : V} {g : FG α} (he : E u v g) : Walk E u v g := by
  have h := Walk.snoc Walk.refl he; rwa [fgMul_one] at h
theorem Walk.trans {V α : Type} [DecidableEq α] {E : V → V → FG α → Prop} {a b c : V} {g h : FG α}
    (w1 : Walk E a b g) (w2 : Walk E b c h) : Walk E a c (fgMul h g) := by
  induction w2 with | refl => rw [fgOne_mul]; exact w1 | snoc _ he ih => rw [fgMul_assoc]; exact Walk.snoc ih he
theorem Walk.symm {V α : Type} [DecidableEq α] {E : V → V → FG α → Prop} (hsym : EdgeSymm E) {a b : V} {g : FG α}
    (w : Walk E a b g) : Walk E b a (fgInv g) := by
  induction w with | refl => rw [fgInv_one]; exact Walk.refl | snoc _ he ih => rw [fgInv_mul_rev]; exact Walk.trans (Walk.single (hsym _ _ _ he)) ih
theorem walk_of_closed_rel {V α : Type} [DecidableEq α] {E : V → V → FG α → Prop} {s : V} (P : V → FG α → Prop)
    (hs : P s fgOne) (hstep : ∀ u v g h, P u g → E u v h → P v (fgMul h g)) : ∀ {v g}, Walk E s v g → P v g := by
  intro v g hw; induction hw with | refl => exact hs | snoc _ he ih => exact hstep _ _ _ _ ih he

structure FlatInv {V O α : Type} [DecidableEq α] (E : V → V → FG α → Prop) (IsFree : V → Prop) (Marker : V → FanKey O α → Prop) : Prop where
  no_free_to_marker : ∀ u v g k, IsFree u → Marker v k → ¬ Walk E u v g
  unique_free       : ∀ u v g, IsFree u → IsFree v → Walk E u v g → u = v
  free_flat         : ∀ u g, IsFree u → Walk E u u g → g = fgOne
  marker_consistent : ∀ u v g ku kv, Marker u ku → Marker v kv → Walk E u v g → keyAct g ku = kv

theorem flatInv_of_local_replace {V O α : Type} [DecidableEq α]
    {E_old E_new : V → V → FG α → Prop} {Free_old Free_new : V → Prop} {Marker_old Marker_new : V → FanKey O α → Prop}
    (hsymOld : EdgeSymm E_old) (hOld : FlatInv E_old Free_old Marker_old) (f : V → V) (R : V → FG α)
    (hEdge : ∀ u v g, E_new u v g → Walk E_old (f u) (f v) (fgMul (fgInv (R v)) (fgMul g (R u))))
    (hFree : ∀ u, Free_new u → Free_old (f u)) (hFreeInj : ∀ u v, Free_new u → Free_new v → f u = f v → u = v)
    (hMarker : ∀ u k', Marker_new u k' → ∃ v0 k gm, Marker_old v0 k ∧ Walk E_old v0 (f u) gm ∧ k' = keyAct (fgMul (R u) gm) k) :
    FlatInv E_new Free_new Marker_new := by
  have hWalk : ∀ {s t g}, Walk E_new s t g → Walk E_old (f s) (f t) (fgMul (fgInv (R t)) (fgMul g (R s))) := by
    intro s t g hw; induction hw with
    | refl => rw [fgOne_mul, fgInv_mul]; exact Walk.refl
    | @snoc u v g h _ he ih =>
      have hw2 := Walk.trans ih (hEdge u v h he)
      rwa [show fgMul (fgMul (fgInv (R v)) (fgMul h (R u))) (fgMul (fgInv (R u)) (fgMul g (R s))) =
               fgMul (fgInv (R v)) (fgMul (fgMul h g) (R s)) by
            simp only [fgMul_assoc]; congr 1; congr 1; rw [← fgMul_assoc (R u) (fgInv (R u)), fgMul_inv, fgOne_mul]] at hw2
  refine ⟨fun u v g k' hfu hmv hw => by rcases hMarker v k' hmv with ⟨v0, k, _, hmo, hw0, _⟩; exact hOld.no_free_to_marker _ _ _ _ (hFree u hfu) hmo (Walk.trans (hWalk hw) (Walk.symm hsymOld hw0)),
          fun u v g hfu hfv hw => hFreeInj u v hfu hfv (hOld.unique_free _ _ _ (hFree u hfu) (hFree v hfv) (hWalk hw)),
          fun u g hfu hw => fgMul_right_cancel (a := R u) (by
            have hc := congrArg (fgMul (R u)) (hOld.free_flat _ _ (hFree u hfu) (hWalk hw))
            simpa only [← fgMul_assoc, fgMul_inv, fgOne_mul, fgMul_one] using hc),
          fun u v g ku' kv' hmu hmv hw => by
            rcases hMarker u ku' hmu with ⟨u0, ku, gu, hmou, hwu0, rfl⟩
            rcases hMarker v kv' hmv with ⟨v0, kv, gv, hmov, hwv0, rfl⟩
            have hact := congrArg (keyAct (fgMul (R v) gv)) (hOld.marker_consistent u0 v0 _ ku kv hmou hmov (Walk.trans (Walk.trans hwu0 (hWalk hw)) (Walk.symm hsymOld hwv0)))
            simp only [keyAct_mul] at hact
            have hs : fgMul (fgMul (R v) gv) (fgMul (fgInv gv) (fgMul (fgMul (fgInv (R v)) (fgMul g (R u))) gu)) = fgMul g (fgMul (R u) gu) := by
              simp only [fgMul_assoc]; rw [← fgMul_assoc gv (fgInv gv), fgMul_inv, fgOne_mul, ← fgMul_assoc (R v) (fgInv (R v)), fgMul_inv, fgOne_mul]
            rw [hs] at hact; simpa only [keyAct_mul] using hact⟩

inductive Downward {V α : Type} [DecidableEq α] (E_old Add : V → V → FG α → Prop) (s : V) : V → FG α → Prop where
  | base {u : V} {g : FG α} : Walk E_old s u g → Downward E_old Add s u g
  | step {x y u : V} {g1 gAdd g2 : FG α} : Downward E_old Add s y g1 → Add x y gAdd → Walk E_old x u g2 →
      Downward E_old Add s u (fgMul g2 (fgMul (fgInv gAdd) g1))

theorem flatInv_of_consume_free_ends {V O α : Type} [DecidableEq α]
    {E_old Add : V → V → FG α → Prop} {IsFree Consumed : V → Prop} {Marker : V → FanKey O α → Prop}
    (hsymOld : EdgeSymm E_old) (hOld : FlatInv E_old IsFree Marker)
    (hAddSrc : ∀ x y g, Add x y g → IsFree x ∧ Consumed x)
    (hAddFunc : ∀ x y1 g1 y2 g2, Add x y1 g1 → Add x y2 g2 → y1 = y2 ∧ g1 = g2) :
    let E_new := fun u v g => E_old u v g ∨ Add u v g ∨ Add v u (fgInv g)
    let Free_new := fun u => IsFree u ∧ ¬ Consumed u
    FlatInv E_new Free_new Marker := by
  intro E_new Free_new
  let Constrained := fun s => Free_new s ∨ ∃ k, Marker s k
  have hNoC : ∀ {s x g}, Constrained s → Walk E_old s x g → IsFree x → Consumed x → False := fun hcs hw hfx hcx =>
    hcs.elim (fun ⟨hfs, hnc⟩ => hnc ((hOld.unique_free _ _ _ hfs hfx hw) ▸ hcx))
             (fun ⟨k, hms⟩ => hOld.no_free_to_marker _ _ _ k hfx hms (Walk.symm hsymOld hw))
  have hCOld : ∀ {s t g}, Constrained s → Constrained t → Walk E_new s t g → Walk E_old s t g := by
    intro s t g hcs hct hw
    have hDAll : ∀ {t0 g0}, Walk E_new s t0 g0 → Downward E_old Add s t0 g0 := by
      intro t0 g0 hw0
      induction hw0 with
      | refl => exact Downward.base Walk.refl
      | @snoc u v g0 h0 _ he ih =>
        rcases he with hO | hAf | hAb
        · cases ih with
          | base hw1 => exact Downward.base (Walk.snoc hw1 hO)
          | step dY hA hw1 => rw [← fgMul_assoc]; exact Downward.step dY hA (Walk.snoc hw1 hO)
        · have ⟨hfu, hcu⟩ := hAddSrc u v h0 hAf
          cases ih with
          | base hw1 => exact False.elim (hNoC hcs hw1 hfu hcu)
          | @step x y _ g1 gA g2 dY hA' hw1 =>
            have hfx := (hAddSrc x y gA hA').1; have hxu := hOld.unique_free x u g2 hfx hfu hw1; subst hxu
            have hg2 := hOld.free_flat x g2 hfx hw1; have ⟨hyv, hge⟩ := hAddFunc x y gA v h0 hA' hAf
            subst hyv; subst hge; subst hg2; rwa [fgOne_mul, ← fgMul_assoc, fgMul_inv, fgOne_mul]
        · rw [show fgMul h0 g0 = fgMul fgOne (fgMul (fgInv (fgInv h0)) g0) by rw [fgInv_inv, fgOne_mul]]
          exact Downward.step ih hAb Walk.refl
    cases hDAll hw with
    | base hO => exact hO
    | step _ hA hO => have ⟨hfx, hcx⟩ := hAddSrc _ _ _ hA; exact False.elim (hNoC hct (Walk.symm hsymOld hO) hfx hcx)
  exact ⟨fun u v g k hfu hmv hw => hOld.no_free_to_marker u v g k hfu.1 hmv (hCOld (Or.inl hfu) (Or.inr ⟨k, hmv⟩) hw),
         fun u v g hfu hfv hw => hOld.unique_free u v g hfu.1 hfv.1 (hCOld (Or.inl hfu) (Or.inl hfv) hw),
         fun u g hfu hw => hOld.free_flat u g hfu.1 (hCOld (Or.inl hfu) (Or.inl hfu) hw),
         fun u v g ku kv hmu hmv hw => hOld.marker_consistent u v g ku kv hmu hmv (hCOld (Or.inr ⟨ku, hmu⟩) (Or.inr ⟨kv, hmv⟩) hw)⟩

/-! ### Concrete Unfolded Graph & `HasConsistentKeyLineage` on `KeyedOpNet` -/

abbrev UnfoldVert := PortEndpoint × State
def slotPort : Bool → PortSlot | false => .p1 | true => .p2
def isSockEp : PortEndpoint → Bool | .sock _ => true | _ => false
def epLt (bound : Nat) : PortEndpoint → Prop | .root => True | .node nid _ => nid < bound | .sock _ => True

structure KeyedNetWF (net : KeyedOpNet) : Prop where
  nodes_lt      : ∀ nd ∈ net.nodes, nd.id < net.nextId
  nodes_unique  : ∀ a ∈ net.nodes, ∀ b ∈ net.nodes, a.id = b.id → a = b
  wires_no_sock : ∀ e ∈ net.wires, isSockEp e.src = false ∧ isSockEp e.dst = false
  wires_lt      : ∀ e ∈ net.wires, epLt net.nextId e.src ∧ epLt net.nextId e.dst

inductive UnfoldEdge (net : KeyedOpNet) : UnfoldVert → UnfoldVert → FG (Nat × Bool) → Prop where
  | wireFwd {e : OpWire} (he : e ∈ net.wires) (st : State) : UnfoldEdge net (e.src, st) (e.dst, st.mapHomeo e.weight) fgOne
  | wireBwd {e : OpWire} (he : e ∈ net.wires) (st : State) : UnfoldEdge net (e.dst, st.mapHomeo e.weight) (e.src, st) fgOne
  | lamFwd {nd : KeyedOpNode} (hnd : nd ∈ net.nodes) (ht : nd.tag = .posTag .lam) (slot : Bool) (st : State) :
      UnfoldEdge net (.node nd.id .p0, st) (.node nd.id (slotPort slot), st.shiftUp) fgOne
  | lamBwd {nd : KeyedOpNode} (hnd : nd ∈ net.nodes) (ht : nd.tag = .posTag .lam) (slot : Bool) (st : State) :
      UnfoldEdge net (.node nd.id (slotPort slot), st.shiftUp) (.node nd.id .p0, st) fgOne
  | appFwd {nd : KeyedOpNode} (hnd : nd ∈ net.nodes) (ht : nd.tag = .negTag .app) (slot : Bool) (st : State) (hgt : PosRat.one < st.t) :
      UnfoldEdge net (.node nd.id .p0, st) (.node nd.id (slotPort slot), st) fgOne
  | appBwd {nd : KeyedOpNode} (hnd : nd ∈ net.nodes) (ht : nd.tag = .negTag .app) (slot : Bool) (st : State) (hgt : PosRat.one < st.t) :
      UnfoldEdge net (.node nd.id (slotPort slot), st) (.node nd.id .p0, st) fgOne
  | fanFwd {nd : KeyedOpNode} (hnd : nd ∈ net.nodes) (ht : nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg) (slot : Bool) (st : State) :
      UnfoldEdge net (.node nd.id .p0, State.liftState nd.fanPt slot st) (.node nd.id (slotPort slot), st) (liftFactor nd.key nd.fanPt slot st)
  | fanBwd {nd : KeyedOpNode} (hnd : nd ∈ net.nodes) (ht : nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg) (slot : Bool) (st : State) :
      UnfoldEdge net (.node nd.id (slotPort slot), st) (.node nd.id .p0, State.liftState nd.fanPt slot st) (fgInv (liftFactor nd.key nd.fanPt slot st))

theorem unfoldEdge_symm (net : KeyedOpNet) : EdgeSymm (UnfoldEdge net) := fun _ _ _ he => by
  cases he with
  | wireFwd h st => rw [fgInv_one]; exact UnfoldEdge.wireBwd h st
  | wireBwd h st => rw [fgInv_one]; exact UnfoldEdge.wireFwd h st
  | lamFwd h ht sl st => rw [fgInv_one]; exact UnfoldEdge.lamBwd h ht sl st
  | lamBwd h ht sl st => rw [fgInv_one]; exact UnfoldEdge.lamFwd h ht sl st
  | appFwd h ht sl st hg => rw [fgInv_one]; exact UnfoldEdge.appBwd h ht sl st hg
  | appBwd h ht sl st hg => rw [fgInv_one]; exact UnfoldEdge.appFwd h ht sl st hg
  | fanFwd h ht sl st => exact UnfoldEdge.fanBwd h ht sl st
  | fanBwd h ht sl st => rw [fgInv_inv]; exact UnfoldEdge.fanFwd h ht sl st

def UnfoldFree (net : KeyedOpNet) (v : UnfoldVert) : Prop :=
  v.2.t ≤ PosRat.one ∧ ∃ nd ∈ net.nodes,
    (nd.tag = .negTag .app ∧ (v.1 = .node nd.id .p0 ∨ v.1 = .node nd.id .p1)) ∨ (nd.tag = .posTag .lam ∧ v.1 = .node nd.id .p2)

def UnfoldMarker (net : KeyedOpNet) (v : UnfoldVert) (k : NatFanKey) : Prop :=
  ∃ nd ∈ net.nodes, (nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg) ∧
    v.1 = .node nd.id .p0 ∧ v.2.t = nd.fanPt ∧ v.2.S nd.fanPt = [] ∧ k = nd.key

def HasConsistentKeyLineage (net : KeyedOpNet) : Prop :=
  KeyedNetWF net ∧ FlatInv (UnfoldEdge net) (UnfoldFree net) (UnfoldMarker net)

theorem ann_implies_equal_keys_of_lineage {net : KeyedOpNet} (hLin : HasConsistentKeyLineage net)
    {u v : KeyedOpNode} {em : OpWire} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huTag : u.tag = .posTag .dupPos) (hvTag : v.tag = .negTag .dupNeg)
    (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0)
    (hANN : pureFPlusOracle em.weight u.fanPt v.fanPt = true) :
    u.key = v.key ∧ u.key.origin = v.key.origin ∧ u.key.prefixElem = v.key.prefixElem ∧ f2KeyOracle u.key v.key = true := by
  have he := UnfoldEdge.wireFwd hem (State.empty u.fanPt)
  rw [hsrc, hdst, State.mapHomeo_empty, of_decide_eq_true hANN] at he
  have hEq := hLin.2.marker_consistent _ _ fgOne u.key v.key
    ⟨u, hu, Or.inl huTag, rfl, rfl, rfl, rfl⟩ ⟨v, hv, Or.inr hvTag, rfl, rfl, rfl, rfl⟩ (Walk.single he)
  rw [keyAct_one] at hEq
  exact ⟨hEq, congrArg FanKey.origin hEq, congrArg FanKey.prefixElem hEq, (f2KeyOracle_eq_true_iff _ _).mpr hEq⟩

end UnfoldedGraphAndFlatInv


/-! ============================================================================
    SECTION 5 — Preservation of `HasConsistentKeyLineage` Under All `9 / 9`
                S8S10 Rules & Universal Closed-UTLC Base Case + Unconditional
                `ANN ⇒ k_P = k_N` on Concrete `KeyedOpNet`
    ============================================================================ -/

section All9RuleLineagePreservation

/-! ### 5A. Structural Helpers, Socket Contraction & Unified Stage-1 Local-Replace Engine -/

def isSockLt4 : PortEndpoint → Bool | .sock sid => decide (sid < 4) | _ => true
def sockBack (uid vid : Nat) : PortEndpoint → PortEndpoint
  | .sock 0 => .node uid .p1 | .sock 1 => .node uid .p2 | .sock 2 => .node vid .p1 | .sock 3 => .node vid .p2 | ep => ep

structure Stage1WF (net : KeyedOpNet) : Prop where
  nodes_lt : ∀ nd ∈ net.nodes, nd.id < net.nextId
  nodes_unique : ∀ a ∈ net.nodes, ∀ b ∈ net.nodes, a.id = b.id → a = b
  wires_sock4 : ∀ e ∈ net.wires, isSockLt4 e.src = true ∧ isSockLt4 e.dst = true
  wires_lt : ∀ e ∈ net.wires, epLt net.nextId e.src ∧ epLt net.nextId e.dst

theorem epLt_mono {m n : Nat} (hmn : m ≤ n) {ep : PortEndpoint} (h : epLt m ep) : epLt n ep := by
  cases ep with | root => trivial | sock _ => trivial | node _ _ => exact Nat.lt_of_lt_of_le h hmn
theorem findKeyedNode_mem {ns : List KeyedOpNode} {nid : Nat} {nd : KeyedOpNode} (h : findKeyedNode ns nid = some nd) : nd ∈ ns ∧ nd.id = nid := by
  unfold findKeyedNode at h; exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp (List.find?_some (p := fun nd : KeyedOpNode => nd.id == nid) h)⟩
theorem mem_removeKeyedNodes {uid vid : Nat} {ns : List KeyedOpNode} {nd : KeyedOpNode} :
    nd ∈ removeKeyedNodes uid vid ns ↔ nd ∈ ns ∧ nd.id ≠ uid ∧ nd.id ≠ vid := by
  unfold removeKeyedNodes; simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne]
theorem mem_removeMainOpWire {uid vid : Nat} {ws : List OpWire} {e : OpWire} :
    e ∈ removeMainOpWire uid vid ws ↔ e ∈ ws ∧ ¬ (e.src = .node uid .p0 ∧ e.dst = .node vid .p0) := by
  unfold removeMainOpWire; simp only [List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨fun ⟨hm, hne⟩ => ⟨hm, fun ⟨hs, hd⟩ => hne.elim (· hs) (· hd)⟩, fun ⟨hm, hn⟩ => ⟨hm, if hs : e.src = .node uid .p0 then Or.inr (fun hd => hn ⟨hs, hd⟩) else Or.inl hs⟩⟩

private theorem sockBack_detachAux4 {uid vid : Nat} {ep : PortEndpoint} (hns : isSockEp ep = false) :
    sockBack uid vid (detachAux4 uid vid ep) = ep := by
  unfold detachAux4
  by_cases h0 : (ep == .node uid .p1) = true; · rw [if_pos h0]; exact (beq_iff_eq.mp h0).symm
  rw [if_neg h0]; by_cases h1 : (ep == .node uid .p2) = true; · rw [if_pos h1]; exact (beq_iff_eq.mp h1).symm
  rw [if_neg h1]; by_cases h2 : (ep == .node vid .p1) = true; · rw [if_pos h2]; exact (beq_iff_eq.mp h2).symm
  rw [if_neg h2]; by_cases h3 : (ep == .node vid .p2) = true; · rw [if_pos h3]; exact (beq_iff_eq.mp h3).symm
  rw [if_neg h3]; cases ep with | root => rfl | node _ _ => rfl | sock _ => cases hns

private theorem detachAux4_isSockLt4 (uid vid : Nat) {ep : PortEndpoint} (hns : isSockEp ep = false) : isSockLt4 (detachAux4 uid vid ep) = true := by
  unfold detachAux4
  by_cases h0 : (ep == .node uid .p1) = true; · rw [if_pos h0]; rfl
  rw [if_neg h0]; by_cases h1 : (ep == .node uid .p2) = true; · rw [if_pos h1]; rfl
  rw [if_neg h1]; by_cases h2 : (ep == .node vid .p1) = true; · rw [if_pos h2]; rfl
  rw [if_neg h2]; by_cases h3 : (ep == .node vid .p2) = true; · rw [if_pos h3]; rfl
  rw [if_neg h3]; cases ep with | root => rfl | node _ _ => rfl | sock _ => cases hns

private theorem detachAux4_epLt (uid vid bound : Nat) {ep : PortEndpoint} (h : epLt bound ep) : epLt bound (detachAux4 uid vid ep) := by
  unfold detachAux4
  by_cases h0 : (ep == .node uid .p1) = true; · rw [if_pos h0]; trivial
  rw [if_neg h0]; by_cases h1 : (ep == .node uid .p2) = true; · rw [if_pos h1]; trivial
  rw [if_neg h1]; by_cases h2 : (ep == .node vid .p1) = true; · rw [if_pos h2]; trivial
  rw [if_neg h2]; by_cases h3 : (ep == .node vid .p2) = true; · rw [if_pos h3]; trivial
  rw [if_neg h3]; exact h

theorem contractOneSocketOp_preserves_flatInv (sid : Nat) (net : KeyedOpNet)
    (hOld : FlatInv (UnfoldEdge net) (UnfoldFree net) (UnfoldMarker net)) :
    let net' : KeyedOpNet := { net with wires := contractOneSocketOp sid net.wires }
    FlatInv (UnfoldEdge net') (UnfoldFree net') (UnfoldMarker net') := by
  intro net'
  have hWire : ∀ {e : OpWire}, e ∈ contractOneSocketOp sid net.wires →
      ∀ st, Walk (UnfoldEdge net) (e.src, st) (e.dst, st.mapHomeo e.weight) fgOne := by
    intro e hw st; unfold contractOneSocketOp at hw; dsimp only at hw
    cases hInc : net.wires.find? (fun x => x.dst == .sock sid) with
    | none => rw [hInc] at hw; exact Walk.single (UnfoldEdge.wireFwd (List.mem_filter.mp hw).1 st)
    | some e1 => cases hOut : net.wires.find? (fun x => x.src == .sock sid) with
      | none => rw [hInc, hOut] at hw; exact Walk.single (UnfoldEdge.wireFwd (List.mem_filter.mp hw).1 st)
      | some e2 =>
        rw [hInc, hOut] at hw; dsimp only at hw
        by_cases hloop : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true
        · rw [if_pos hloop] at hw; exact Walk.single (UnfoldEdge.wireFwd (List.mem_filter.mp hw).1 st)
        · rw [if_neg hloop] at hw; cases hw with
          | head =>
            have w1 := UnfoldEdge.wireFwd (List.mem_of_find?_eq_some hInc) st
            rw [beq_iff_eq.mp (List.find?_some (p := fun x : OpWire => x.dst == PortEndpoint.sock sid) hInc)] at w1
            have w2 := UnfoldEdge.wireFwd (List.mem_of_find?_eq_some hOut) (st.mapHomeo e1.weight)
            rw [beq_iff_eq.mp (List.find?_some (p := fun x : OpWire => x.src == PortEndpoint.sock sid) hOut)] at w2
            simpa only [fgOne_mul] using Walk.trans (Walk.single w1) (Walk.single w2)
          | tail _ hmr => exact Walk.single (UnfoldEdge.wireFwd (List.mem_filter.mp hmr).1 st)
  apply flatInv_of_local_replace (unfoldEdge_symm net) hOld id (fun _ => fgOne) _ (fun _ h => h) (fun _ _ _ _ h => h)
    (fun u k hm => ⟨u, k, fgOne, hm, Walk.refl, by rw [fgOne_mul, keyAct_one]⟩)
  intro u v g he; rw [fgInv_one, fgOne_mul, fgMul_one]
  cases he with
  | wireFwd hw st => exact hWire hw st
  | wireBwd hw st => simpa only [fgInv_one] using Walk.symm (unfoldEdge_symm net) (hWire hw st)
  | lamFwd h ht sl st => exact Walk.single (UnfoldEdge.lamFwd (net := net) h ht sl st)
  | lamBwd h ht sl st => exact Walk.single (UnfoldEdge.lamBwd (net := net) h ht sl st)
  | appFwd h ht sl st hg => exact Walk.single (UnfoldEdge.appFwd (net := net) h ht sl st hg)
  | appBwd h ht sl st hg => exact Walk.single (UnfoldEdge.appBwd (net := net) h ht sl st hg)
  | fanFwd h ht sl st => exact Walk.single (UnfoldEdge.fanFwd (net := net) h ht sl st)
  | fanBwd h ht sl st => exact Walk.single (UnfoldEdge.fanBwd (net := net) h ht sl st)

theorem contractSockets4Op_stage1WF {net : KeyedOpNet} (hwf : Stage1WF net) :
    KeyedNetWF { net with wires := contractSockets4Op net.wires } := by
  have h1 : ∀ sid bound (ws : List OpWire), (∀ e ∈ ws, epLt bound e.src ∧ epLt bound e.dst) →
      (∀ e ∈ contractOneSocketOp sid ws, epLt bound e.src ∧ epLt bound e.dst) ∧
      (∀ e ∈ contractOneSocketOp sid ws, e.src ≠ .sock sid ∧ e.dst ≠ .sock sid) ∧
      (∀ k, (∀ e ∈ ws, e.src ≠ .sock k ∧ e.dst ≠ .sock k) → ∀ e ∈ contractOneSocketOp sid ws, e.src ≠ .sock k ∧ e.dst ≠ .sock k) := by
    intro sid bound ws hlt
    have hm : ∀ e ∈ contractOneSocketOp sid ws, (e ∈ ws ∧ e.src ≠ .sock sid ∧ e.dst ≠ .sock sid) ∨
        (∃ e1 ∈ ws, ∃ e2 ∈ ws, e.src = e1.src ∧ e.dst = e2.dst ∧ e1.src ≠ .sock sid ∧ e2.dst ≠ .sock sid) := by
      intro e he; unfold contractOneSocketOp at he; dsimp only at he
      have hf : ∀ {x}, x ∈ ws.filter (fun y => y.src != .sock sid && y.dst != .sock sid) → x ∈ ws ∧ x.src ≠ .sock sid ∧ x.dst ≠ .sock sid := fun hx => by
        have h := List.mem_filter.mp hx; simp only [Bool.and_eq_true, bne_iff_ne] at h; exact ⟨h.1, h.2.1, h.2.2⟩
      cases hI : ws.find? (fun x => x.dst == .sock sid) with
      | none => rw [hI] at he; exact Or.inl (hf he)
      | some e1 => cases hO : ws.find? (fun x => x.src == .sock sid) with
        | none => rw [hI, hO] at he; exact Or.inl (hf he)
        | some e2 =>
          rw [hI, hO] at he; dsimp only at he
          by_cases hl : (e1.src == PortEndpoint.sock sid || e2.dst == PortEndpoint.sock sid) = true
          · rw [if_pos hl] at he; exact Or.inl (hf he)
          · rw [if_neg hl] at he; cases he with
            | head => simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hl; exact Or.inr ⟨e1, List.mem_of_find?_eq_some hI, e2, List.mem_of_find?_eq_some hO, rfl, rfl, hl.1, hl.2⟩
            | tail _ hr => exact Or.inl (hf hr)
    exact ⟨fun e he => (hm e he).elim (fun h => hlt e h.1) (fun ⟨e1, h1, e2, h2, hs, hd, _, _⟩ => hs ▸ hd ▸ ⟨(hlt e1 h1).1, (hlt e2 h2).2⟩),
           fun e he => (hm e he).elim (fun h => h.2) (fun ⟨_, _, _, _, hs, hd, hns, hnd⟩ => hs ▸ hd ▸ ⟨hns, hnd⟩),
           fun k hk e he => (hm e he).elim (fun h => hk e h.1) (fun ⟨e1, h1, e2, h2, hs, hd, _, _⟩ => hs ▸ hd ▸ ⟨(hk e1 h1).1, (hk e2 h2).2⟩)⟩
  have hge4 : ∀ k, 4 ≤ k → ∀ e ∈ net.wires, e.src ≠ .sock k ∧ e.dst ≠ .sock k := fun k hk e he => by
    have ⟨hs, hd⟩ := hwf.wires_sock4 e he
    exact ⟨fun eq => by rw [eq] at hs; have := of_decide_eq_true hs; omega, fun eq => by rw [eq] at hd; have := of_decide_eq_true hd; omega⟩
  have h0 := h1 0 net.nextId net.wires hwf.wires_lt; have h1' := h1 1 net.nextId _ h0.1
  have h2 := h1 2 net.nextId _ h1'.1; have h3 := h1 3 net.nextId _ h2.1
  refine ⟨hwf.nodes_lt, hwf.nodes_unique, fun e he => ?_, h3.1⟩
  have hno : ∀ k, e.src ≠ .sock k ∧ e.dst ≠ .sock k := fun
    | 0 => h3.2.2 0 (h2.2.2 0 (h1'.2.2 0 h0.2.1)) e he | 1 => h3.2.2 1 (h2.2.2 1 h1'.2.1) e he
    | 2 => h3.2.2 2 h2.2.1 e he | 3 => h3.2.1 e he
    | k' + 4 => h3.2.2 (k' + 4) (h2.2.2 (k' + 4) (h1'.2.2 (k' + 4) (h0.2.2 (k' + 4) (hge4 (k' + 4) (by omega))))) e he
  exact ⟨by cases hs : e.src with | root => rfl | node _ _ => rfl | sock sid => exact False.elim ((hno sid).1 hs),
         by cases hd : e.dst with | root => rfl | node _ _ => rfl | sock sid => exact False.elim ((hno sid).2 hd)⟩

theorem contractSockets4Op_preserves_flatInv (net : KeyedOpNet)
    (hOld : FlatInv (UnfoldEdge net) (UnfoldFree net) (UnfoldMarker net)) :
    let net' : KeyedOpNet := { net with wires := contractSockets4Op net.wires }
    FlatInv (UnfoldEdge net') (UnfoldFree net') (UnfoldMarker net') :=
  contractOneSocketOp_preserves_flatInv 3 _ (contractOneSocketOp_preserves_flatInv 2 _ (contractOneSocketOp_preserves_flatInv 1 _ (contractOneSocketOp_preserves_flatInv 0 net hOld)))

private theorem stage1_local_replace_helper
    {net : KeyedOpNet} (hwf : KeyedNetWF net)
    {E_old : UnfoldVert → UnfoldVert → FG (Nat × Bool) → Prop} {Free_old : UnfoldVert → Prop} {Marker_old : UnfoldVert → NatFanKey → Prop}
    (hsymOld : EdgeSymm E_old) (hOld : FlatInv E_old Free_old Marker_old) (hEmbed : ∀ u v g, UnfoldEdge net u v g → E_old u v g)
    {uid vid : Nat} (newNodes : List KeyedOpNode) (newWires : List OpWire) (nextId' nextOrig' clock' : Nat)
    (hBaseFree : ∀ nd ∈ removeKeyedNodes uid vid net.nodes, ∀ v, v.2.t ≤ PosRat.one →
      ((nd.tag = .negTag .app ∧ (v.1 = .node nd.id .p0 ∨ v.1 = .node nd.id .p1)) ∨ (nd.tag = .posTag .lam ∧ v.1 = .node nd.id .p2)) → Free_old v)
    (hBaseMarker : ∀ nd ∈ removeKeyedNodes uid vid net.nodes, ∀ v k,
      (nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg) → v.1 = .node nd.id .p0 → v.2.t = nd.fanPt → v.2.S nd.fanPt = [] → k = nd.key → Marker_old v k)
    (f : UnfoldVert → UnfoldVert) (R : UnfoldVert → FG (Nat × Bool))
    (hfBase : ∀ ep st, isSockEp ep = false → epLt net.nextId ep → f (ep, st) = (ep, st) ∧ R (ep, st) = fgOne)
    (hfSock : ∀ sid, sid < 4 → ∀ st, f (.sock sid, st) = (sockBack uid vid (.sock sid), st) ∧ R (.sock sid, st) = fgOne)
    (hNewWires : ∀ e ∈ newWires, ∀ st : State,
      Walk E_old (f (e.src, st)) (f (e.dst, st.mapHomeo e.weight)) (fgMul (fgInv (R (e.dst, st.mapHomeo e.weight))) (fgMul fgOne (R (e.src, st)))) ∧
      Walk E_old (f (e.dst, st.mapHomeo e.weight)) (f (e.src, st)) (fgMul (fgInv (R (e.src, st))) (fgMul fgOne (R (e.dst, st.mapHomeo e.weight)))))
    (hNewNodes : ∀ nd ∈ newNodes,
      (nd.tag = .posTag .lam → ∀ (slot : Bool) (st : State),
        Walk E_old (f (.node nd.id .p0, st)) (f (.node nd.id (slotPort slot), st.shiftUp)) (fgMul (fgInv (R (.node nd.id (slotPort slot), st.shiftUp))) (fgMul fgOne (R (.node nd.id .p0, st)))) ∧
        Walk E_old (f (.node nd.id (slotPort slot), st.shiftUp)) (f (.node nd.id .p0, st)) (fgMul (fgInv (R (.node nd.id .p0, st))) (fgMul fgOne (R (.node nd.id (slotPort slot), st.shiftUp))))) ∧
      (nd.tag = .negTag .app → ∀ (slot : Bool) (st : State), PosRat.one < st.t →
        Walk E_old (f (.node nd.id .p0, st)) (f (.node nd.id (slotPort slot), st)) (fgMul (fgInv (R (.node nd.id (slotPort slot), st))) (fgMul fgOne (R (.node nd.id .p0, st)))) ∧
        Walk E_old (f (.node nd.id (slotPort slot), st)) (f (.node nd.id .p0, st)) (fgMul (fgInv (R (.node nd.id .p0, st))) (fgMul fgOne (R (.node nd.id (slotPort slot), st))))) ∧
      ((nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg) → ∀ (slot : Bool) (st : State),
        Walk E_old (f (.node nd.id .p0, State.liftState nd.fanPt slot st)) (f (.node nd.id (slotPort slot), st))
          (fgMul (fgInv (R (.node nd.id (slotPort slot), st))) (fgMul (liftFactor nd.key nd.fanPt slot st) (R (.node nd.id .p0, State.liftState nd.fanPt slot st)))) ∧
        Walk E_old (f (.node nd.id (slotPort slot), st)) (f (.node nd.id .p0, State.liftState nd.fanPt slot st))
          (fgMul (fgInv (R (.node nd.id .p0, State.liftState nd.fanPt slot st))) (fgMul (fgInv (liftFactor nd.key nd.fanPt slot st)) (R (.node nd.id (slotPort slot), st))))))
    (hNewFree : ∀ nd ∈ newNodes, ∀ v, v.2.t ≤ PosRat.one →
      ((nd.tag = .negTag .app ∧ (v.1 = .node nd.id .p0 ∨ v.1 = .node nd.id .p1)) ∨ (nd.tag = .posTag .lam ∧ v.1 = .node nd.id .p2)) → Free_old (f v))
    (hFreeInj : ∀ u v,
      UnfoldFree ⟨newNodes ++ removeKeyedNodes uid vid net.nodes, newWires ++ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), nextId', nextOrig', clock'⟩ u →
      UnfoldFree ⟨newNodes ++ removeKeyedNodes uid vid net.nodes, newWires ++ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), nextId', nextOrig', clock'⟩ v →
      f u = f v → u = v)
    (hNewMarker : ∀ nd ∈ newNodes, ∀ v k, (nd.tag = .posTag .dupPos ∨ nd.tag = .negTag .dupNeg) →
      v.1 = .node nd.id .p0 → v.2.t = nd.fanPt → v.2.S nd.fanPt = [] → k = nd.key →
      ∃ v0 k0 gm, Marker_old v0 k0 ∧ Walk E_old v0 (f v) gm ∧ k = keyAct (fgMul (R v) gm) k0) :
    let net' : KeyedOpNet := ⟨newNodes ++ removeKeyedNodes uid vid net.nodes, newWires ++ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), nextId', nextOrig', clock'⟩
    FlatInv (UnfoldEdge net') (UnfoldFree net') (UnfoldMarker net') := by
  intro net'
  have hfDetach : ∀ ep st, isSockEp ep = false → epLt net.nextId ep → f (detachAux4 uid vid ep, st) = (ep, st) ∧ R (detachAux4 uid vid ep, st) = fgOne := by
    intro ep st hns hlt; have h4 := detachAux4_isSockLt4 uid vid hns; have hsb := sockBack_detachAux4 (uid := uid) (vid := vid) hns
    cases hd : detachAux4 uid vid ep with
    | sock sid => rw [hd] at h4 hsb; have ⟨h1, h2⟩ := hfSock sid (of_decide_eq_true h4) st; exact ⟨hsb ▸ h1, h2⟩
    | root | node _ _ => rw [hd] at hsb; dsimp [sockBack] at hsb; subst hsb; exact hfBase _ st hns hlt
  refine flatInv_of_local_replace hsymOld hOld f R ?_ ?_ hFreeInj ?_
  · intro u v g he; cases he with
    | @wireFwd e heW st =>
      rcases List.mem_append.mp heW with hn | hb
      · exact (hNewWires e hn st).1
      · rcases List.mem_map.mp hb with ⟨e0, he0, rfl⟩; have hm := (mem_removeMainOpWire.mp he0).1
        have ⟨hf1, hr1⟩ := hfDetach e0.src st (hwf.wires_no_sock e0 hm).1 (hwf.wires_lt e0 hm).1
        have ⟨hf2, hr2⟩ := hfDetach e0.dst (st.mapHomeo e0.weight) (hwf.wires_no_sock e0 hm).2 (hwf.wires_lt e0 hm).2
        dsimp only; rw [hf1, hf2, hr1, hr2, fgInv_one, fgOne_mul, fgMul_one]; exact Walk.single (hEmbed _ _ _ (UnfoldEdge.wireFwd hm st))
    | @wireBwd e heW st =>
      rcases List.mem_append.mp heW with hn | hb
      · exact (hNewWires e hn st).2
      · rcases List.mem_map.mp hb with ⟨e0, he0, rfl⟩; have hm := (mem_removeMainOpWire.mp he0).1
        have ⟨hf1, hr1⟩ := hfDetach e0.src st (hwf.wires_no_sock e0 hm).1 (hwf.wires_lt e0 hm).1
        have ⟨hf2, hr2⟩ := hfDetach e0.dst (st.mapHomeo e0.weight) (hwf.wires_no_sock e0 hm).2 (hwf.wires_lt e0 hm).2
        dsimp only; rw [hf1, hf2, hr1, hr2, fgInv_one, fgOne_mul, fgMul_one]; exact Walk.single (hEmbed _ _ _ (UnfoldEdge.wireBwd hm st))
    | @lamFwd nd hnd ht sl st =>
      rcases List.mem_append.mp hnd with hn | hb
      · exact ((hNewNodes nd hn).1 ht sl st).1
      · have hm := (mem_removeKeyedNodes.mp hb).1; have ⟨hf1, hr1⟩ := hfBase (.node nd.id .p0) st rfl (hwf.nodes_lt nd hm); have ⟨hf2, hr2⟩ := hfBase (.node nd.id (slotPort sl)) st.shiftUp rfl (hwf.nodes_lt nd hm)
        rw [hf1, hf2, hr1, hr2, fgInv_one, fgOne_mul, fgMul_one]; exact Walk.single (hEmbed _ _ _ (UnfoldEdge.lamFwd hm ht sl st))
    | @lamBwd nd hnd ht sl st =>
      rcases List.mem_append.mp hnd with hn | hb
      · exact ((hNewNodes nd hn).1 ht sl st).2
      · have hm := (mem_removeKeyedNodes.mp hb).1; have ⟨hf1, hr1⟩ := hfBase (.node nd.id .p0) st rfl (hwf.nodes_lt nd hm); have ⟨hf2, hr2⟩ := hfBase (.node nd.id (slotPort sl)) st.shiftUp rfl (hwf.nodes_lt nd hm)
        rw [hf1, hf2, hr1, hr2, fgInv_one, fgOne_mul, fgMul_one]; exact Walk.single (hEmbed _ _ _ (UnfoldEdge.lamBwd hm ht sl st))
    | @appFwd nd hnd ht sl st hg =>
      rcases List.mem_append.mp hnd with hn | hb
      · exact ((hNewNodes nd hn).2.1 ht sl st hg).1
      · have hm := (mem_removeKeyedNodes.mp hb).1; have ⟨hf1, hr1⟩ := hfBase (.node nd.id .p0) st rfl (hwf.nodes_lt nd hm); have ⟨hf2, hr2⟩ := hfBase (.node nd.id (slotPort sl)) st rfl (hwf.nodes_lt nd hm)
        rw [hf1, hf2, hr1, hr2, fgInv_one, fgOne_mul, fgMul_one]; exact Walk.single (hEmbed _ _ _ (UnfoldEdge.appFwd hm ht sl st hg))
    | @appBwd nd hnd ht sl st hg =>
      rcases List.mem_append.mp hnd with hn | hb
      · exact ((hNewNodes nd hn).2.1 ht sl st hg).2
      · have hm := (mem_removeKeyedNodes.mp hb).1; have ⟨hf1, hr1⟩ := hfBase (.node nd.id .p0) st rfl (hwf.nodes_lt nd hm); have ⟨hf2, hr2⟩ := hfBase (.node nd.id (slotPort sl)) st rfl (hwf.nodes_lt nd hm)
        rw [hf1, hf2, hr1, hr2, fgInv_one, fgOne_mul, fgMul_one]; exact Walk.single (hEmbed _ _ _ (UnfoldEdge.appBwd hm ht sl st hg))
    | @fanFwd nd hnd ht sl st =>
      rcases List.mem_append.mp hnd with hn | hb
      · exact ((hNewNodes nd hn).2.2 ht sl st).1
      · have hm := (mem_removeKeyedNodes.mp hb).1; have ⟨hf1, hr1⟩ := hfBase (.node nd.id .p0) (State.liftState nd.fanPt sl st) rfl (hwf.nodes_lt nd hm); have ⟨hf2, hr2⟩ := hfBase (.node nd.id (slotPort sl)) st rfl (hwf.nodes_lt nd hm)
        rw [hf1, hf2, hr1, hr2, fgInv_one, fgOne_mul, fgMul_one]; exact Walk.single (hEmbed _ _ _ (UnfoldEdge.fanFwd hm ht sl st))
    | @fanBwd nd hnd ht sl st =>
      rcases List.mem_append.mp hnd with hn | hb
      · exact ((hNewNodes nd hn).2.2 ht sl st).2
      · have hm := (mem_removeKeyedNodes.mp hb).1; have ⟨hf1, hr1⟩ := hfBase (.node nd.id .p0) (State.liftState nd.fanPt sl st) rfl (hwf.nodes_lt nd hm); have ⟨hf2, hr2⟩ := hfBase (.node nd.id (slotPort sl)) st rfl (hwf.nodes_lt nd hm)
        rw [hf1, hf2, hr1, hr2, fgInv_one, fgOne_mul, fgMul_one]; exact Walk.single (hEmbed _ _ _ (UnfoldEdge.fanBwd hm ht sl st))
  · intro ⟨ep, st⟩ ⟨hle, nd, hnd, hc⟩; rcases List.mem_append.mp hnd with hn | hb
    · exact hNewFree nd hn (ep, st) hle hc
    · have hlt := hwf.nodes_lt nd (mem_removeKeyedNodes.mp hb).1; dsimp only at hc
      have hfv : f (ep, st) = (ep, st) := by rcases hc with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> exact (hfBase (.node nd.id _) st rfl hlt).1
      rw [hfv]; exact hBaseFree nd hb (ep, st) hle hc
  · intro ⟨ep, st⟩ k ⟨nd, hnd, ht, hv1, hvt, hvS, hk⟩; rcases List.mem_append.mp hnd with hn | hb
    · exact hNewMarker nd hn (ep, st) k ht hv1 hvt hvS hk
    · have hlt := hwf.nodes_lt nd (mem_removeKeyedNodes.mp hb).1; dsimp only at hv1 hvt hvS; subst hv1
      have ⟨hfv, hrv⟩ := hfBase (.node nd.id .p0) st rfl hlt
      exact ⟨(.node nd.id .p0, st), k, fgOne, hBaseMarker nd hb _ k ht rfl hvt hvS hk, hfv.symm ▸ Walk.refl, by rw [hrv, fgOne_mul, keyAct_one]⟩

/-! ### 5B. Per-Rule Preservation Proofs Across ALL `9 / 9` S8S10 Rules (BOTH `BF` & `NB`!) -/

private theorem stage1WF_of_add {net : KeyedOpNet} (hwf : KeyedNetWF net) (uid vid : Nat)
    (newNodes : List KeyedOpNode) (newWires : List OpWire) (delta : Nat)
    (hNLt : ∀ nd ∈ newNodes, net.nextId ≤ nd.id ∧ nd.id < net.nextId + delta)
    (hNUniq : ∀ a ∈ newNodes, ∀ b ∈ newNodes, a.id = b.id → a = b)
    (hWS4 : ∀ e ∈ newWires, isSockLt4 e.src = true ∧ isSockLt4 e.dst = true)
    (hWLt : ∀ e ∈ newWires, epLt (net.nextId + delta) e.src ∧ epLt (net.nextId + delta) e.dst) :
    Stage1WF ⟨newNodes ++ removeKeyedNodes uid vid net.nodes, newWires ++ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires),
              net.nextId + delta, net.nextOrigin, net.eventClock + 1⟩ :=
  ⟨fun nd hnd => (List.mem_append.mp hnd).elim (fun h => (hNLt nd h).2) (fun h => Nat.lt_of_lt_of_le (hwf.nodes_lt nd (mem_removeKeyedNodes.mp h).1) (Nat.le_add_right _ _)),
   fun a ha b hb heq => by
     rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
     · exact hNUniq a ha1 b hb1 heq
     · have := (hNLt a ha1).1; have := hwf.nodes_lt b (mem_removeKeyedNodes.mp hb2).1; exact False.elim (by omega)
     · have := (hNLt b hb1).1; have := hwf.nodes_lt a (mem_removeKeyedNodes.mp ha2).1; exact False.elim (by omega)
     · exact hwf.nodes_unique a (mem_removeKeyedNodes.mp ha2).1 b (mem_removeKeyedNodes.mp hb2).1 heq,
   fun e he => (List.mem_append.mp he).elim (hWS4 e) (fun h => by rcases List.mem_map.mp h with ⟨e0, he0, rfl⟩; have ⟨hs, hd⟩ := hwf.wires_no_sock e0 (mem_removeMainOpWire.mp he0).1; exact ⟨detachAux4_isSockLt4 uid vid hs, detachAux4_isSockLt4 uid vid hd⟩),
   fun e he => (List.mem_append.mp he).elim (hWLt e) (fun h => by rcases List.mem_map.mp h with ⟨e0, he0, rfl⟩; have ⟨hs, hd⟩ := hwf.wires_lt e0 (mem_removeMainOpWire.mp he0).1; exact ⟨detachAux4_epLt uid vid _ (epLt_mono (Nat.le_add_right _ _) hs), detachAux4_epLt uid vid _ (epLt_mono (Nat.le_add_right _ _) hd)⟩)⟩

private theorem stage1WF_add2 {net : KeyedOpNet} (hwf : KeyedNetWF net) (uid vid : Nat) (n0 n1 : KeyedOpNode) (w0 w1 : OpWire)
    (h0 : n0.id = net.nextId) (h1 : n1.id = net.nextId + 1)
    (hs0 : isSockLt4 w0.src = true ∧ isSockLt4 w0.dst = true) (hs1 : isSockLt4 w1.src = true ∧ isSockLt4 w1.dst = true)
    (hl0 : epLt (net.nextId + 2) w0.src ∧ epLt (net.nextId + 2) w0.dst) (hl1 : epLt (net.nextId + 2) w1.src ∧ epLt (net.nextId + 2) w1.dst) :
    Stage1WF ⟨n0 :: n1 :: removeKeyedNodes uid vid net.nodes, w0 :: w1 :: remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires),
              net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩ :=
  stage1WF_of_add hwf uid vid [n0, n1] [w0, w1] 2
    (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact ⟨by omega, by omega⟩)
    (fun _ ha _ hb heq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | exact False.elim (by omega))
    (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> assumption)
    (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> assumption)

private theorem stage1WF_add4 {net : KeyedOpNet} (hwf : KeyedNetWF net) (uid vid : Nat) (n0 n1 n2 n3 : KeyedOpNode) (ws : List OpWire)
    (h0 : n0.id = net.nextId) (h1 : n1.id = net.nextId + 1) (h2 : n2.id = net.nextId + 2) (h3 : n3.id = net.nextId + 3)
    (hWS4 : ∀ e ∈ ws, isSockLt4 e.src = true ∧ isSockLt4 e.dst = true) (hWLt : ∀ e ∈ ws, epLt (net.nextId + 4) e.src ∧ epLt (net.nextId + 4) e.dst) :
    Stage1WF ⟨n0 :: n1 :: n2 :: n3 :: removeKeyedNodes uid vid net.nodes, ws ++ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires),
              net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩ :=
  stage1WF_of_add hwf uid vid [n0, n1, n2, n3] ws 4
    (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩)
    (fun _ ha _ hb heq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> first | rfl | exact False.elim (by omega))
    hWS4 hWLt

private theorem era_rule_preserves_flatInv {net : KeyedOpNet} (hwf : KeyedNetWF net)
    (hOld : FlatInv (UnfoldEdge net) (UnfoldFree net) (UnfoldMarker net)) {uid vid : Nat}
    (newNodes : List KeyedOpNode) (newWires : List OpWire) (nextId' nextOrig' clock' : Nat)
    (hOnlyEra : ∀ nd ∈ newNodes, nd.tag = .posTag .eraPos ∨ nd.tag = .negTag .eraNeg)
    (fEp : PortEndpoint → PortEndpoint) (hfBase : ∀ ep, isSockEp ep = false → epLt net.nextId ep → fEp ep = ep)
    (hfSock : ∀ sid, sid < 4 → fEp (.sock sid) = sockBack uid vid (.sock sid))
    (hNewW : ∀ e ∈ newWires, e.weight = PosHomeo.id ∧ fEp e.src = fEp e.dst) :
    let net' : KeyedOpNet := ⟨newNodes ++ removeKeyedNodes uid vid net.nodes, newWires ++ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), nextId', nextOrig', clock'⟩
    FlatInv (UnfoldEdge net') (UnfoldFree net') (UnfoldMarker net') := by
  have hNoF : ∀ nd ∈ newNodes, ∀ v : UnfoldVert, ¬ ((nd.tag = .negTag .app ∧ (v.1 = .node nd.id .p0 ∨ v.1 = .node nd.id .p1)) ∨ (nd.tag = .posTag .lam ∧ v.1 = .node nd.id .p2)) :=
    fun nd hn _ hc => by rcases hOnlyEra nd hn with h | h <;> (rcases hc with ⟨ht, _⟩ | ⟨ht, _⟩ <;> rw [h] at ht <;> cases ht)
  refine stage1_local_replace_helper hwf (unfoldEdge_symm net) hOld (fun _ _ _ h => h)
    newNodes newWires nextId' nextOrig' clock'
    (fun nd hn _ hle hc => ⟨hle, nd, (mem_removeKeyedNodes.mp hn).1, hc⟩)
    (fun nd hn _ _ ht h1 h2 h3 h4 => ⟨nd, (mem_removeKeyedNodes.mp hn).1, ht, h1, h2, h3, h4⟩)
    (fun v => (fEp v.1, v.2)) (fun _ => fgOne)
    (fun ep _ hns hlt => ⟨by dsimp only; rw [hfBase ep hns hlt], rfl⟩)
    (fun sid hs _ => ⟨by dsimp only; rw [hfSock sid hs], rfl⟩)
    (fun e he _ => by have ⟨hw, heq⟩ := hNewW e he; rw [hw, State.mapHomeo_id, fgInv_one, fgOne_mul, fgMul_one]; dsimp only; rw [heq]; exact ⟨Walk.refl, Walk.refl⟩)
    (fun nd hn => by rcases hOnlyEra nd hn with h | h <;> exact ⟨fun ht => (by rw [h] at ht; cases ht), fun ht => (by rw [h] at ht; cases ht), fun ht => (by rw [h] at ht; rcases ht with ht | ht <;> cases ht)⟩)
    (fun nd hn v _ hc => False.elim (hNoF nd hn v hc)) (fun u v hu hv hfeq => ?_)
    (fun nd hn _ _ ht _ _ _ _ => by rcases hOnlyEra nd hn with h | h <;> (rw [h] at ht; rcases ht with ht | ht <;> cases ht))
  have hB : ∀ x, UnfoldFree ⟨newNodes ++ removeKeyedNodes uid vid net.nodes, newWires ++ remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires), nextId', nextOrig', clock'⟩ x → (fEp x.1, x.2) = x := by
    intro ⟨ep, st⟩ ⟨_, nd, hn, hc⟩; rcases List.mem_append.mp hn with h1 | h2
    · exact False.elim (hNoF nd h1 (ep, st) hc)
    · have hlt := hwf.nodes_lt nd (mem_removeKeyedNodes.mp h2).1; dsimp only at hc ⊢
      rcases hc with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> rw [hfBase _ rfl (show epLt net.nextId (.node nd.id _) from hlt)]
  dsimp only at hfeq; rw [hB u hu, hB v hv] at hfeq; exact hfeq

private inductive BetaAdd (uid vid : Nat) (mode : BridgeMode) (w : PosHomeo) : UnfoldVert → UnfoldVert → FG (Nat × Bool) → Prop where
  | varArg (st : State) (hst : st.t ≤ PosRat.one) : BetaAdd uid vid mode w (.node vid .p1, st) (.node uid .p1, st.mapHomeo (opBridge mode w).inv) fgOne
  | bodyLow (st : State) (hst : st.t ≤ PosRat.one) : BetaAdd uid vid mode w (.node uid .p2, st) (.node vid .p2, st.mapHomeo (opBridge mode w)) fgOne
  | bodyHigh (st : State) (hst : st.t ≤ PosRat.one) : BetaAdd uid vid mode w (.node vid .p0, st) (.node vid .p2, ((st.mapHomeo w.inv).shiftUp).mapHomeo (opBridge mode w)) fgOne

private theorem beta_rule_preserves_flatInv (mode : BridgeMode) {net : KeyedOpNet}
    (hwf : KeyedNetWF net) (hOld : FlatInv (UnfoldEdge net) (UnfoldFree net) (UnfoldMarker net))
    {u v : KeyedOpNode} {em : OpWire} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huTag : u.tag = .posTag .lam) (hvTag : v.tag = .negTag .app) (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0) :
    let B := opBridge mode em.weight
    let net' : KeyedOpNet := ⟨removeKeyedNodes u.id v.id net.nodes, ⟨.sock 2, .sock 0, B.inv⟩ :: ⟨.sock 1, .sock 3, B⟩ :: remapOpWires (detachAux4 u.id v.id) (removeMainOpWire u.id v.id net.wires), net.nextId, net.nextOrigin, net.eventClock + 1⟩
    FlatInv (UnfoldEdge net') (UnfoldFree net') (UnfoldMarker net') := by
  intro B net'
  have huv : u.id ≠ v.id := fun e => by have := hwf.nodes_unique u hu v hv e; rw [this, hvTag] at huTag; cases huTag
  let Consumed : UnfoldVert → Prop := fun x => x.1 = .node u.id .p2 ∨ x.1 = .node v.id .p0 ∨ x.1 = .node v.id .p1
  have hFunc : ∀ x y1 g1 y2 g2, BetaAdd u.id v.id mode em.weight x y1 g1 → BetaAdd u.id v.id mode em.weight x y2 g2 → y1 = y2 ∧ g1 = g2 := by
    intro _ _ _ _ _ h1 h2; cases h1 with
    | varArg st _ =>
      generalize hx : (PortEndpoint.node v.id .p1, st) = x0 at h2
      cases h2 with
      | varArg _ _ => injection hx with _ hs; subst hs; exact ⟨rfl, rfl⟩
      | bodyLow _ _ => exact False.elim (huv (PortEndpoint.node.inj (congrArg Prod.fst hx)).1.symm)
      | bodyHigh _ _ => exact False.elim (PortSlot.noConfusion (PortEndpoint.node.inj (congrArg Prod.fst hx)).2)
    | bodyLow st _ =>
      generalize hx : (PortEndpoint.node u.id .p2, st) = x0 at h2
      cases h2 with
      | bodyLow _ _ => injection hx with _ hs; subst hs; exact ⟨rfl, rfl⟩
      | varArg _ _ => exact False.elim (huv (PortEndpoint.node.inj (congrArg Prod.fst hx)).1)
      | bodyHigh _ _ => exact False.elim (huv (PortEndpoint.node.inj (congrArg Prod.fst hx)).1)
    | bodyHigh st _ =>
      generalize hx : (PortEndpoint.node v.id .p0, st) = x0 at h2
      cases h2 with
      | bodyHigh _ _ => injection hx with _ hs; subst hs; exact ⟨rfl, rfl⟩
      | varArg _ _ => exact False.elim (PortSlot.noConfusion (PortEndpoint.node.inj (congrArg Prod.fst hx)).2)
      | bodyLow _ _ => exact False.elim (huv (PortEndpoint.node.inj (congrArg Prod.fst hx)).1.symm)
  have hAug := flatInv_of_consume_free_ends (unfoldEdge_symm net) hOld (Add := BetaAdd u.id v.id mode em.weight) (Consumed := Consumed)
    (fun _ _ _ ha => by cases ha with | varArg _ h => exact ⟨⟨h, v, hv, Or.inl ⟨hvTag, Or.inr rfl⟩⟩, Or.inr (Or.inr rfl)⟩ | bodyLow _ h => exact ⟨⟨h, u, hu, Or.inr ⟨huTag, rfl⟩⟩, Or.inl rfl⟩ | bodyHigh _ h => exact ⟨⟨h, v, hv, Or.inl ⟨hvTag, Or.inl rfl⟩⟩, Or.inr (Or.inl rfl)⟩) hFunc
  dsimp only at hAug
  let E_aug := fun a b g => UnfoldEdge net a b g ∨ BetaAdd u.id v.id mode em.weight a b g ∨ BetaAdd u.id v.id mode em.weight b a (fgInv g)
  have hSymAug : EdgeSymm E_aug := fun _ _ _ h => h.elim (fun h1 => Or.inl (unfoldEdge_symm net _ _ _ h1)) (fun h => h.elim (fun h2 => Or.inr (Or.inr (by rw [fgInv_inv]; exact h2))) (fun h3 => Or.inr (Or.inl h3)))
  have hBgt1 : ∀ {s}, PosRat.one < B.fwd s → PosRat.one < s := fun {s} hBs =>
    if hs : PosRat.one < s then hs else False.elim ((PosRat.lt_iff_not_le.mp hBs) (PosRat.le_trans (B.mono (PosRat.le_of_not_lt hs)) (opBridge_at_one_le_one mode em.weight)))
  have hVA : ∀ st, Walk E_aug (.node v.id .p1, st) (.node u.id .p1, st.mapHomeo B.inv) fgOne := fun st => by
    by_cases h1 : st.t ≤ PosRat.one
    · exact Walk.single (E := E_aug) (Or.inr (Or.inl (BetaAdd.varArg st h1)))
    · have hgt := PosRat.lt_iff_not_le.mpr h1; let stS := st.mapHomeo B.inv
      have hstEq : stS.mapHomeo B = st := State.mapHomeo_cancel_inv B st
      have hBgt : PosRat.one < B.fwd stS.t := by change PosRat.one < (stS.mapHomeo B).t; rw [hstEq]; exact hgt
      have hSgt := hBgt1 hBgt; have hBr : st = (stS.shiftDown hSgt).mapHomeo em.weight := by rw [← hstEq]; exact State.mapHomeo_opBridge_eq_shiftDown_mapHomeo mode em.weight hSgt hBgt
      have w2 := UnfoldEdge.wireBwd hem (stS.shiftDown hSgt); rw [hsrc, hdst, ← hBr] at w2
      have w3 := UnfoldEdge.lamFwd hu huTag false (stS.shiftDown hSgt); rw [State.shiftUp_shiftDown] at w3
      simpa only [fgOne_mul] using Walk.trans (Walk.trans (Walk.single (E := E_aug) (Or.inl (UnfoldEdge.appBwd hv hvTag false st hgt))) (Walk.single (E := E_aug) (Or.inl w2))) (Walk.single (E := E_aug) (Or.inl w3))
  have hBd : ∀ st, Walk E_aug (.node u.id .p2, st) (.node v.id .p2, st.mapHomeo B) fgOne := fun st => by
    by_cases hB : PosRat.one < B.fwd st.t
    · have hSgt := hBgt1 hB; have hBr := State.mapHomeo_opBridge_eq_shiftDown_mapHomeo mode em.weight hSgt hB
      have w1 := UnfoldEdge.lamBwd hu huTag true (st.shiftDown hSgt); rw [State.shiftUp_shiftDown] at w1
      have w2 := UnfoldEdge.wireFwd hem (st.shiftDown hSgt); rw [hsrc, hdst, ← hBr] at w2
      simpa only [fgOne_mul] using Walk.trans (Walk.trans (Walk.single (E := E_aug) (Or.inl w1)) (Walk.single (E := E_aug) (Or.inl w2))) (Walk.single (E := E_aug) (Or.inl (UnfoldEdge.appFwd hv hvTag true (st.mapHomeo B) hB)))
    · by_cases hs : st.t ≤ PosRat.one
      · exact Walk.single (E := E_aug) (Or.inr (Or.inl (BetaAdd.bodyLow st hs)))
      · have hSgt := PosRat.lt_iff_not_le.mpr hs; let st0 := st.shiftDown hSgt; let stA := st0.mapHomeo em.weight
        have hAle : stA.t ≤ PosRat.one := PosRat.le_of_not_lt fun hg => hB ((opBridge_gt_one_iff mode em.weight hSgt).mpr hg)
        have w1 := UnfoldEdge.lamBwd hu huTag true st0; rw [State.shiftUp_shiftDown] at w1
        have w2 := UnfoldEdge.wireFwd hem st0; rw [hsrc, hdst] at w2
        have w3 := BetaAdd.bodyHigh (uid := u.id) (vid := v.id) (mode := mode) (w := em.weight) stA hAle
        rw [show ((stA.mapHomeo em.weight.inv).shiftUp).mapHomeo B = st.mapHomeo B by dsimp only [stA, st0]; rw [State.mapHomeo_inv_cancel, State.shiftUp_shiftDown]] at w3
        simpa only [fgOne_mul] using Walk.trans (Walk.trans (Walk.single (E := E_aug) (Or.inl w1)) (Walk.single (E := E_aug) (Or.inl w2))) (Walk.single (E := E_aug) (Or.inr (Or.inl w3)))
  exact stage1_local_replace_helper hwf hSymAug hAug (fun _ _ _ h => Or.inl h) [] [⟨.sock 2, .sock 0, B.inv⟩, ⟨.sock 1, .sock 3, B⟩] net.nextId net.nextOrigin (net.eventClock + 1)
    (fun nd hnd ⟨ep, st⟩ hle hc => by
      have ⟨hm, hnu, hnv⟩ := mem_removeKeyedNodes.mp hnd; dsimp only at hc
      refine ⟨⟨hle, nd, hm, hc⟩, fun h => ?_⟩
      rcases h with h | h | h <;> rcases hc with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> first | exact PortSlot.noConfusion (PortEndpoint.node.inj h).2 | exact hnu (PortEndpoint.node.inj h).1 | exact hnv (PortEndpoint.node.inj h).1)
    (fun nd hnd _ _ ht h1 h2 h3 h4 => ⟨nd, (mem_removeKeyedNodes.mp hnd).1, ht, h1, h2, h3, h4⟩)
    (fun x => (sockBack u.id v.id x.1, x.2)) (fun _ => fgOne)
    (fun ep _ hns _ => ⟨(by cases ep with | root => rfl | node _ _ => rfl | sock _ => cases hns), rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun e he st => by rw [fgInv_one, fgOne_mul, fgMul_one]; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl
                       · exact ⟨hVA st, by simpa only [fgInv_one] using Walk.symm hSymAug (hVA st)⟩
                       · exact ⟨hBd st, by simpa only [fgInv_one] using Walk.symm hSymAug (hBd st)⟩)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun a b ha hb hfeq => by
      have hId : ∀ x, UnfoldFree net' x → (sockBack u.id v.id x.1, x.2) = x := fun ⟨ep, st⟩ ⟨_, _, _, hc⟩ => by dsimp only at hc ⊢; rcases hc with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> rfl
      dsimp only at hfeq; rw [hId a ha, hId b hb] at hfeq; exact hfeq) (fun _ h => nomatch h)

private theorem dupAnn_rule_preserves_flatInv {net : KeyedOpNet}
    (hwf : KeyedNetWF net) (hOld : FlatInv (UnfoldEdge net) (UnfoldFree net) (UnfoldMarker net))
    {u v : KeyedOpNode} {em : OpWire} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huTag : u.tag = .posTag .dupPos) (hvTag : v.tag = .negTag .dupNeg) (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0)
    (hANN : pureFPlusOracle em.weight u.fanPt v.fanPt = true) :
    let net' : KeyedOpNet := ⟨removeKeyedNodes u.id v.id net.nodes, ⟨.sock 0, .sock 2, em.weight⟩ :: ⟨.sock 1, .sock 3, em.weight⟩ :: remapOpWires (detachAux4 u.id v.id) (removeMainOpWire u.id v.id net.wires), net.nextId, net.nextOrigin, net.eventClock + 1⟩
    FlatInv (UnfoldEdge net') (UnfoldFree net') (UnfoldMarker net') := by
  intro net'
  have hAlign : em.weight.fwd u.fanPt = v.fanPt := of_decide_eq_true hANN
  have hKeyEq := (ann_implies_equal_keys_of_lineage ⟨hwf, hOld⟩ hu hv hem huTag hvTag hsrc hdst hANN).1
  have hSW : ∀ (slot : Bool) (st : State), Walk (UnfoldEdge net) (.node u.id (slotPort slot), st) (.node v.id (slotPort slot), st.mapHomeo em.weight) fgOne := fun slot st => by
    have w2 := UnfoldEdge.wireFwd hem (State.liftState u.fanPt slot st); rw [hsrc, hdst, State.liftState_mapHomeo] at w2
    have w3 := UnfoldEdge.fanFwd hv (Or.inr hvTag) slot (st.mapHomeo em.weight); rw [← hAlign, liftFactor_mapHomeo, ← hKeyEq] at w3
    have wt := Walk.trans (Walk.trans (Walk.single (UnfoldEdge.fanBwd hu (Or.inl huTag) slot st)) (Walk.single w2)) (Walk.single w3)
    rwa [fgOne_mul, fgMul_inv] at wt
  exact stage1_local_replace_helper hwf (unfoldEdge_symm net) hOld (fun _ _ _ h => h) [] [⟨.sock 0, .sock 2, em.weight⟩, ⟨.sock 1, .sock 3, em.weight⟩] net.nextId net.nextOrigin (net.eventClock + 1)
    (fun nd hn _ hle hc => ⟨hle, nd, (mem_removeKeyedNodes.mp hn).1, hc⟩)
    (fun nd hn _ _ ht h1 h2 h3 h4 => ⟨nd, (mem_removeKeyedNodes.mp hn).1, ht, h1, h2, h3, h4⟩)
    (fun x => (sockBack u.id v.id x.1, x.2)) (fun _ => fgOne)
    (fun ep _ hns _ => ⟨(by cases ep with | root => rfl | node _ _ => rfl | sock _ => cases hns), rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun e he st => by rw [fgInv_one, fgOne_mul, fgMul_one]; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl
                       · exact ⟨hSW false st, by simpa only [fgInv_one] using Walk.symm (unfoldEdge_symm net) (hSW false st)⟩
                       · exact ⟨hSW true st, by simpa only [fgInv_one] using Walk.symm (unfoldEdge_symm net) (hSW true st)⟩)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun a b ha hb hfeq => by
      have hId : ∀ x, UnfoldFree net' x → (sockBack u.id v.id x.1, x.2) = x := fun ⟨ep, st⟩ ⟨_, _, _, hc⟩ => by dsimp only at hc ⊢; rcases hc with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> rfl
      dsimp only at hfeq; rw [hId a ha, hId b hb] at hfeq; exact hfeq) (fun _ h => nomatch h)

private theorem dupApp_rule_preserves_flatInv {net : KeyedOpNet}
    (hwf : KeyedNetWF net) (hOld : FlatInv (UnfoldEdge net) (UnfoldFree net) (UnfoldMarker net))
    {u v : KeyedOpNode} {em : OpWire} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huTag : u.tag = .posTag .dupPos) (hvTag : v.tag = .negTag .app) (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0) :
    let w := em.weight; let wNew := PosHomeo.comp u.fanWire w
    let a0 := net.nextId; let a1 := net.nextId + 1; let fN := net.nextId + 2; let fP := net.nextId + 3
    let net' : KeyedOpNet :=
      ⟨⟨a0, .negTag .app, 0, PosHomeo.id, initFanKey 0⟩ :: ⟨a1, .negTag .app, 0, PosHomeo.id, initFanKey 0⟩ ::
       ⟨fN, .negTag .dupNeg, u.origin, wNew, u.key⟩ :: ⟨fP, .posTag .dupPos, u.origin, wNew, u.key⟩ :: removeKeyedNodes u.id v.id net.nodes,
       ⟨.sock 0, .node a0 .p0, w⟩ :: ⟨.sock 1, .node a1 .p0, w⟩ :: ⟨.sock 2, .node fN .p0, PosHomeo.id⟩ :: ⟨.node fP .p0, .sock 3, PosHomeo.id⟩ ::
       ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩ :: ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩ :: ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩ :: ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩ ::
         remapOpWires (detachAux4 u.id v.id) (removeMainOpWire u.id v.id net.wires), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩
    FlatInv (UnfoldEdge net') (UnfoldFree net') (UnfoldMarker net') := by
  intro w wNew a0 a1 fN fP net'
  let p : PosRat := w.fwd u.fanPt
  have hp_gt1 : PosRat.one < p := if hle : p ≤ PosRat.one then False.elim (by
      have he := UnfoldEdge.wireBwd hem (State.empty u.fanPt); rw [hsrc, hdst, State.mapHomeo_empty] at he
      exact hOld.no_free_to_marker _ _ _ u.key ⟨hle, v, hv, Or.inl ⟨hvTag, Or.inl rfl⟩⟩ ⟨u, hu, Or.inl huTag, rfl, rfl, rfl, rfl⟩ (Walk.single he))
    else PosRat.lt_iff_not_le.mpr hle
  let f : UnfoldVert → UnfoldVert := fun ⟨ep, st⟩ => match ep with
    | .node nid sl =>
      if nid = a0 then (.node v.id sl, State.liftState p false st)
      else if nid = a1 then (.node v.id sl, State.liftState p true st)
      else if nid = fN then match sl with | .p0 => (.node v.id .p1, st) | .p1 => (.node v.id .p1, State.liftState p false st) | .p2 => (.node v.id .p1, State.liftState p true st)
      else if nid = fP then match sl with | .p0 => (.node v.id .p2, st) | .p1 => (.node v.id .p2, State.liftState p false st) | .p2 => (.node v.id .p2, State.liftState p true st)
      else (.node nid sl, st)
    | _ => (sockBack u.id v.id ep, st)
  let R : UnfoldVert → FG (Nat × Bool) := fun ⟨ep, st⟩ => match ep with
    | .node nid sl =>
      if nid = a0 then liftFactor u.key p false st else if nid = a1 then liftFactor u.key p true st
      else if nid = fN then match sl with | .p0 => fgOne | .p1 => liftFactor u.key p false st | .p2 => liftFactor u.key p true st
      else if nid = fP then match sl with | .p0 => fgOne | .p1 => liftFactor u.key p false st | .p2 => liftFactor u.key p true st
      else fgOne
    | _ => fgOne
  have hRefl : ∀ x g, Walk (UnfoldEdge net) x x (fgMul (fgInv g) (fgMul fgOne g)) := fun _ _ => by rw [fgOne_mul, fgInv_mul]; exact Walk.refl
  have hSockA : ∀ (i : Bool) st, Walk (UnfoldEdge net) (.node u.id (slotPort i), st) (.node v.id .p0, State.liftState p i (st.mapHomeo w))
      (fgMul (fgInv (liftFactor u.key p i (st.mapHomeo w))) (fgMul fgOne fgOne)) := fun i st => by
    have w2 := UnfoldEdge.wireFwd hem (State.liftState u.fanPt i st); rw [hsrc, hdst, State.liftState_mapHomeo] at w2
    have wt := Walk.trans (Walk.single (UnfoldEdge.fanBwd hu (Or.inl huTag) i st)) (Walk.single w2)
    rw [fgOne_mul, ← liftFactor_mapHomeo u.key w u.fanPt i st] at wt; simpa only [fgOne_mul, fgMul_one] using wt
  have hMk : ∀ (sl : Bool) (st : State), st.t = p → st.S p = [] →
      ∃ v0 k0 gm, UnfoldMarker net v0 k0 ∧ Walk (UnfoldEdge net) v0 (.node v.id (slotPort sl), st) gm ∧ u.key = keyAct (fgMul fgOne gm) k0 := fun sl st hpt hvS => by
    have w1 := UnfoldEdge.wireFwd hem (st.mapHomeo w.inv); rw [hsrc, hdst, State.mapHomeo_cancel_inv] at w1
    exact ⟨(.node u.id .p0, st.mapHomeo w.inv), u.key, fgOne,
      ⟨u, hu, Or.inl huTag, rfl, by dsimp [State.mapHomeo_t]; rw [hpt]; exact w.bwd_fwd _, by dsimp [State.mapHomeo_S]; exact hvS, rfl⟩,
      by simpa only [fgOne_mul] using Walk.trans (Walk.single w1) (Walk.single (UnfoldEdge.appFwd hv hvTag sl st (hpt ▸ hp_gt1))), by rw [fgOne_mul, keyAct_one]⟩
  have ha01 : a1 ≠ a0 := by omega
  have hfn0 : fN ≠ a0 := by omega
  have hfn1 : fN ≠ a1 := by omega
  have hfp0 : fP ≠ a0 := by omega
  have hfp1 : fP ≠ a1 := by omega
  have hfpn : fP ≠ fN := by omega
  exact stage1_local_replace_helper hwf (unfoldEdge_symm net) hOld (fun _ _ _ h => h)
    [⟨a0, .negTag .app, 0, PosHomeo.id, initFanKey 0⟩, ⟨a1, .negTag .app, 0, PosHomeo.id, initFanKey 0⟩,
     ⟨fN, .negTag .dupNeg, u.origin, wNew, u.key⟩, ⟨fP, .posTag .dupPos, u.origin, wNew, u.key⟩]
    [⟨.sock 0, .node a0 .p0, w⟩, ⟨.sock 1, .node a1 .p0, w⟩, ⟨.sock 2, .node fN .p0, PosHomeo.id⟩, ⟨.node fP .p0, .sock 3, PosHomeo.id⟩,
     ⟨.node fN .p1, .node a0 .p1, PosHomeo.id⟩, ⟨.node fN .p2, .node a1 .p1, PosHomeo.id⟩, ⟨.node a0 .p2, .node fP .p1, PosHomeo.id⟩, ⟨.node a1 .p2, .node fP .p2, PosHomeo.id⟩]
    (net.nextId + 4) net.nextOrigin (net.eventClock + 1)
    (fun nd hn _ hle hc => ⟨hle, nd, (mem_removeKeyedNodes.mp hn).1, hc⟩)
    (fun nd hn _ _ ht h1 h2 h3 h4 => ⟨nd, (mem_removeKeyedNodes.mp hn).1, ht, h1, h2, h3, h4⟩) f R
    (fun ep _ hns hlt => by cases ep with | root => exact ⟨rfl, rfl⟩ | sock _ => cases hns | node nid _ =>
      dsimp only [epLt] at hlt; simp only [f, R, show nid ≠ a0 by omega, show nid ≠ a1 by omega, show nid ≠ fN by omega, show nid ≠ fP by omega, ↓reduceIte, and_self])
    (fun sid hs _ => by match sid, hs with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl⟩ | _ + 4, h => exact False.elim (by omega))
    (fun e he st => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [f, R, sockBack, ↓reduceIte]; have hf := hSockA false st; exact ⟨hf, by simpa only [fgOne_mul, fgMul_one, fgInv_one, fgInv_inv] using Walk.symm (unfoldEdge_symm net) hf⟩
      · simp only [f, R, sockBack, ha01, ↓reduceIte]; have hf := hSockA true st; exact ⟨hf, by simpa only [fgOne_mul, fgMul_one, fgInv_one, fgInv_inv] using Walk.symm (unfoldEdge_symm net) hf⟩
      · simp only [f, R, sockBack, hfn0, hfn1, State.mapHomeo_id, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, sockBack, hfp0, hfp1, hfpn, State.mapHomeo_id, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, hfn0, hfn1, State.mapHomeo_id, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, hfn0, hfn1, ha01, State.mapHomeo_id, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, hfp0, hfp1, hfpn, State.mapHomeo_id, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, hfp0, hfp1, hfpn, ha01, State.mapHomeo_id, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩)
    (fun nd hnd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl | rfl | rfl
      · exact ⟨fun h => (nomatch h), fun _ sl st hg => by simp only [f, R, ↓reduceIte, fgOne_mul, fgInv_mul]; exact ⟨Walk.single (UnfoldEdge.appFwd hv hvTag sl _ (by rw [State.liftState_t]; exact hg)), Walk.single (UnfoldEdge.appBwd hv hvTag sl _ (by rw [State.liftState_t]; exact hg))⟩, fun h => by rcases h with h | h <;> cases h⟩
      · exact ⟨fun h => (nomatch h), fun _ sl st hg => by simp only [f, R, ha01, ↓reduceIte, fgOne_mul, fgInv_mul]; exact ⟨Walk.single (UnfoldEdge.appFwd hv hvTag sl _ (by rw [State.liftState_t]; exact hg)), Walk.single (UnfoldEdge.appBwd hv hvTag sl _ (by rw [State.liftState_t]; exact hg))⟩, fun h => by rcases h with h | h <;> cases h⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ sl st => by
          have hwNewPt : wNew.fwd PosRat.one = p := rfl
          cases sl <;> (simp only [f, R, slotPort, hfn0, hfn1, ↓reduceIte, KeyedOpNode.fanPt, hwNewPt]; change Walk _ _ _ (fgMul (fgInv _) (fgMul _ fgOne)) ∧ Walk _ _ _ (fgMul (fgInv fgOne) (fgMul (fgInv _) _)); rw [fgMul_one, fgInv_mul, fgInv_one, fgOne_mul]; exact ⟨Walk.refl, Walk.refl⟩)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ sl st => by
          have hwNewPt : wNew.fwd PosRat.one = p := rfl
          cases sl <;> (simp only [f, R, slotPort, hfp0, hfp1, hfpn, ↓reduceIte, KeyedOpNode.fanPt, hwNewPt]; change Walk _ _ _ (fgMul (fgInv _) (fgMul _ fgOne)) ∧ Walk _ _ _ (fgMul (fgInv fgOne) (fgMul (fgInv _) _)); rw [fgMul_one, fgInv_mul, fgInv_one, fgOne_mul]; exact ⟨Walk.refl, Walk.refl⟩)⟩)
    (fun nd hnd ⟨ep, st⟩ hle hc => by
      dsimp only at hle hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl | rfl | rfl
      · rcases hc with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
        · exact ⟨by simp only [f, ↓reduceIte, State.liftState_t]; exact hle, v, hv, Or.inl ⟨hvTag, Or.inl (by simp [f])⟩⟩
        · exact ⟨by simp only [f, ↓reduceIte, State.liftState_t]; exact hle, v, hv, Or.inl ⟨hvTag, Or.inr (by simp [f])⟩⟩
        · cases h
      · rcases hc with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
        · exact ⟨by simp only [f, ha01, ↓reduceIte, State.liftState_t]; exact hle, v, hv, Or.inl ⟨hvTag, Or.inl (by simp [f, ha01])⟩⟩
        · exact ⟨by simp only [f, ha01, ↓reduceIte, State.liftState_t]; exact hle, v, hv, Or.inl ⟨hvTag, Or.inr (by simp [f, ha01])⟩⟩
        · cases h
      · rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h)
    (fun x1 x2 hx1 hx2 hfeq => by
      have hCl : ∀ x, UnfoldFree net' x → (∃ (i : Bool) (sl : PortSlot) (hp : x.2.t ≤ p), x.1 = .node (if i then a1 else a0) sl ∧ f x = (.node v.id sl, State.pushBit p x.2 hp i)) ∨
          (∃ nd ∈ removeKeyedNodes u.id v.id net.nodes, f x = x ∧ ∃ sl, x.1 = .node nd.id sl) := fun ⟨ep, st⟩ ⟨hle, nd, hnd, hc⟩ => by
        dsimp only [net'] at hle hnd hc; have hstp := PosRat.le_of_lt (PosRat.lt_of_le_of_lt hle hp_gt1)
        rcases List.mem_append.mp (show nd ∈ [_, _, _, _] ++ removeKeyedNodes u.id v.id net.nodes from hnd) with hn | hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; rcases hn with rfl | rfl | rfl | rfl
          · rcases hc with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
            · exact Or.inl ⟨false, .p0, hstp, rfl, by simp only [f, ↓reduceIte, State.liftState_of_le hstp]⟩
            · exact Or.inl ⟨false, .p1, hstp, rfl, by simp only [f, ↓reduceIte, State.liftState_of_le hstp]⟩
            · cases h
          · rcases hc with ⟨_, rfl | rfl⟩ | ⟨h, _⟩
            · exact Or.inl ⟨true, .p0, hstp, rfl, by simp only [f, ha01, ↓reduceIte, State.liftState_of_le hstp]⟩
            · exact Or.inl ⟨true, .p1, hstp, rfl, by simp only [f, ha01, ↓reduceIte, State.liftState_of_le hstp]⟩
            · cases h
          · rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          · rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · have hlt := hwf.nodes_lt nd (mem_removeKeyedNodes.mp hb).1
          rcases hc with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inr ⟨nd, hb, by simp only [f, show nd.id ≠ a0 by omega, show nd.id ≠ a1 by omega, show nd.id ≠ fN by omega, show nd.id ≠ fP by omega, ↓reduceIte], _, rfl⟩
      rcases hCl x1 hx1 with ⟨_, sl1, _, h1e, hf1⟩ | ⟨nd1, h1, hf1, _, h1e⟩ <;> rcases hCl x2 hx2 with ⟨_, sl2, _, h2e, hf2⟩ | ⟨nd2, h2, hf2, _, h2e⟩
      · rw [hf1, hf2] at hfeq; injection hfeq with hep hst; have ⟨hi, hs⟩ := State.pushBit_inj hst; rcases x1 with ⟨_, _⟩; rcases x2 with ⟨_, _⟩; dsimp only at h1e h2e hs; rw [h1e, h2e, hi, (PortEndpoint.node.inj hep).2, hs]
      · rw [hf1, hf2] at hfeq; have hep := congrArg Prod.fst hfeq; dsimp only at hep; rw [h2e] at hep; exact False.elim ((mem_removeKeyedNodes.mp h2).2.2 (PortEndpoint.node.inj hep).1.symm)
      · rw [hf1, hf2] at hfeq; have hep := congrArg Prod.fst hfeq; dsimp only at hep; rw [h1e] at hep; exact False.elim ((mem_removeKeyedNodes.mp h1).2.2 (PortEndpoint.node.inj hep).1)
      · rw [hf1, hf2] at hfeq; exact hfeq)
    (fun nd hnd ⟨ep, st⟩ k ht hv1 hvt hvS hk => by
      dsimp only at hv1 hvt hvS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl | rfl | rfl
      · rcases ht with h | h <;> cases h
      · rcases ht with h | h <;> cases h
      · subst hv1; subst hk; simpa only [f, R, hfn0, hfn1, ↓reduceIte] using hMk false st hvt hvS
      · subst hv1; subst hk; simpa only [f, R, hfp0, hfp1, hfpn, ↓reduceIte] using hMk true st hvt hvS)

private theorem dupLam_rule_preserves_flatInv {net : KeyedOpNet}
    (hwf : KeyedNetWF net) (hOld : FlatInv (UnfoldEdge net) (UnfoldFree net) (UnfoldMarker net))
    {u v : KeyedOpNode} {em : OpWire} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huTag : u.tag = .posTag .lam) (hvTag : v.tag = .negTag .dupNeg) (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0) :
    let w := em.weight; let wNew := dupLamFan v.fanWire w
    let l0 := net.nextId; let l1 := net.nextId + 1; let fP := net.nextId + 2; let fN := net.nextId + 3
    let net' : KeyedOpNet :=
      ⟨⟨l0, .posTag .lam, 0, PosHomeo.id, initFanKey 0⟩ :: ⟨l1, .posTag .lam, 0, PosHomeo.id, initFanKey 0⟩ ::
       ⟨fP, .posTag .dupPos, v.origin, wNew, v.key⟩ :: ⟨fN, .negTag .dupNeg, v.origin, wNew, v.key⟩ :: removeKeyedNodes u.id v.id net.nodes,
       ⟨.node l0 .p0, .sock 2, w⟩ :: ⟨.node l1 .p0, .sock 3, w⟩ :: ⟨.node fP .p0, .sock 0, PosHomeo.id⟩ :: ⟨.sock 1, .node fN .p0, PosHomeo.id⟩ ::
       ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩ :: ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩ :: ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩ :: ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩ ::
         remapOpWires (detachAux4 u.id v.id) (removeMainOpWire u.id v.id net.wires), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩
    FlatInv (UnfoldEdge net') (UnfoldFree net') (UnfoldMarker net') := by
  intro w wNew l0 l1 fP fN net'
  let q : PosRat := w.bwd v.fanPt; let p : PosRat := PosRat.addNat 1 q
  have hp_gt1 : PosRat.one < p := PosRat.one_lt_addNat_one q
  have hwNewPt : wNew.fwd PosRat.one = p := dupLamFan_at_one v.fanWire w
  let f : UnfoldVert → UnfoldVert := fun ⟨ep, st⟩ => match ep with
    | .node nid sl =>
      if nid = l0 then match sl with | .p0 => (.node u.id .p0, State.liftState q false st) | .p1 => (.node u.id .p1, State.liftState p false st) | .p2 => (.node u.id .p2, State.liftState p false st)
      else if nid = l1 then match sl with | .p0 => (.node u.id .p0, State.liftState q true st) | .p1 => (.node u.id .p1, State.liftState p true st) | .p2 => (.node u.id .p2, State.liftState p true st)
      else if nid = fP then match sl with | .p0 => (.node u.id .p1, st) | .p1 => (.node u.id .p1, State.liftState p false st) | .p2 => (.node u.id .p1, State.liftState p true st)
      else if nid = fN then match sl with | .p0 => (.node u.id .p2, st) | .p1 => (.node u.id .p2, State.liftState p false st) | .p2 => (.node u.id .p2, State.liftState p true st)
      else (.node nid sl, st)
    | _ => (sockBack u.id v.id ep, st)
  let R : UnfoldVert → FG (Nat × Bool) := fun ⟨ep, st⟩ => match ep with
    | .node nid sl =>
      if nid = l0 then match sl with | .p0 => liftFactor v.key q false st | _ => liftFactor v.key p false st
      else if nid = l1 then match sl with | .p0 => liftFactor v.key q true st | _ => liftFactor v.key p true st
      else if nid = fP then match sl with | .p0 => fgOne | .p1 => liftFactor v.key p false st | .p2 => liftFactor v.key p true st
      else if nid = fN then match sl with | .p0 => fgOne | .p1 => liftFactor v.key p false st | .p2 => liftFactor v.key p true st
      else fgOne
    | _ => fgOne
  have hRefl : ∀ x g, Walk (UnfoldEdge net) x x (fgMul (fgInv g) (fgMul fgOne g)) := fun _ _ => by rw [fgOne_mul, fgInv_mul]; exact Walk.refl
  have hLS : ∀ (i : Bool) st, Walk (UnfoldEdge net) (.node u.id .p0, State.liftState q i st) (.node v.id (slotPort i), st.mapHomeo w)
      (fgMul (fgInv fgOne) (fgMul fgOne (liftFactor v.key q i st))) := fun i st => by
    have w1 := UnfoldEdge.wireFwd hem (State.liftState q i st); rw [hsrc, hdst, State.liftState_mapHomeo, w.fwd_bwd] at w1
    have wt := Walk.trans (Walk.single w1) (Walk.single (UnfoldEdge.fanFwd hv (Or.inr hvTag) i (st.mapHomeo w)))
    rw [fgMul_one, show v.fanPt = w.fwd q from (w.fwd_bwd _).symm, liftFactor_mapHomeo] at wt; simpa only [fgInv_one, fgOne_mul] using wt
  have hMk : ∀ (sl : Bool) (st : State), st.t = wNew.fwd PosRat.one → st.S (wNew.fwd PosRat.one) = [] →
      ∃ v0 k0 gm, UnfoldMarker net v0 k0 ∧ Walk (UnfoldEdge net) v0 (.node u.id (slotPort sl), st) gm ∧ v.key = keyAct (fgMul fgOne gm) k0 := fun sl st hvt hvS => by
    have hpt : st.t = p := hvt.trans hwNewPt; let stD := st.shiftDown (hpt ▸ hp_gt1)
    have w1 := UnfoldEdge.wireBwd hem stD; rw [hsrc, hdst] at w1
    have w2 := UnfoldEdge.lamFwd hu huTag sl stD; rw [State.shiftUp_shiftDown] at w2
    exact ⟨(.node v.id .p0, stD.mapHomeo w), v.key, fgOne,
      ⟨v, hv, Or.inr hvTag, rfl, by dsimp [State.mapHomeo_t, stD, State.shiftDown_t]; rw [hpt, PosRat.subOne_addNat_one]; exact w.fwd_bwd _,
       by dsimp [State.mapHomeo_S, stD, State.shiftDown]; change st.S p = []; rw [← hwNewPt]; exact hvS, rfl⟩,
      by simpa only [fgOne_mul] using Walk.trans (Walk.single w1) (Walk.single w2), by rw [fgOne_mul, keyAct_one]⟩
  have hl10 : l1 ≠ l0 := by omega
  have hfp0 : fP ≠ l0 := by omega
  have hfp1 : fP ≠ l1 := by omega
  have hfn0 : fN ≠ l0 := by omega
  have hfn1 : fN ≠ l1 := by omega
  have hfnp : fN ≠ fP := by omega
  exact stage1_local_replace_helper hwf (unfoldEdge_symm net) hOld (fun _ _ _ h => h)
    [⟨l0, .posTag .lam, 0, PosHomeo.id, initFanKey 0⟩, ⟨l1, .posTag .lam, 0, PosHomeo.id, initFanKey 0⟩,
     ⟨fP, .posTag .dupPos, v.origin, wNew, v.key⟩, ⟨fN, .negTag .dupNeg, v.origin, wNew, v.key⟩]
    [⟨.node l0 .p0, .sock 2, w⟩, ⟨.node l1 .p0, .sock 3, w⟩, ⟨.node fP .p0, .sock 0, PosHomeo.id⟩, ⟨.sock 1, .node fN .p0, PosHomeo.id⟩,
     ⟨.node l0 .p1, .node fP .p1, PosHomeo.id⟩, ⟨.node l1 .p1, .node fP .p2, PosHomeo.id⟩, ⟨.node fN .p1, .node l0 .p2, PosHomeo.id⟩, ⟨.node fN .p2, .node l1 .p2, PosHomeo.id⟩]
    (net.nextId + 4) net.nextOrigin (net.eventClock + 1)
    (fun nd hn _ hle hc => ⟨hle, nd, (mem_removeKeyedNodes.mp hn).1, hc⟩)
    (fun nd hn _ _ ht h1 h2 h3 h4 => ⟨nd, (mem_removeKeyedNodes.mp hn).1, ht, h1, h2, h3, h4⟩) f R
    (fun ep _ hns hlt => by cases ep with | root => exact ⟨rfl, rfl⟩ | sock _ => cases hns | node nid _ =>
      dsimp only [epLt] at hlt; simp only [f, R, show nid ≠ l0 by omega, show nid ≠ l1 by omega, show nid ≠ fP by omega, show nid ≠ fN by omega, ↓reduceIte, and_self])
    (fun sid hs _ => by match sid, hs with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl⟩ | _ + 4, h => exact False.elim (by omega))
    (fun e he st => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [f, R, sockBack, ↓reduceIte]; have hf := hLS false st; exact ⟨hf, by simpa only [fgOne_mul, fgMul_one, fgInv_one] using Walk.symm (unfoldEdge_symm net) hf⟩
      · simp only [f, R, sockBack, hl10, ↓reduceIte]; have hf := hLS true st; exact ⟨hf, by simpa only [fgOne_mul, fgMul_one, fgInv_one] using Walk.symm (unfoldEdge_symm net) hf⟩
      · simp only [f, R, sockBack, hfp0, hfp1, State.mapHomeo_id, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, sockBack, hfn0, hfn1, hfnp, State.mapHomeo_id, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, hfp0, hfp1, State.mapHomeo_id, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, hl10, hfp0, hfp1, State.mapHomeo_id, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, hfn0, hfn1, hfnp, State.mapHomeo_id, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, hl10, hfn0, hfn1, hfnp, State.mapHomeo_id, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩)
    (fun nd hnd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl | rfl | rfl
      · exact ⟨fun _ sl st => by
          cases sl with
          | false => dsimp only [f, R, slotPort, p]; simp only [↓reduceIte, ← State.liftState_shiftUp, liftFactor_shiftUp, fgOne_mul, fgInv_mul]; exact ⟨Walk.single (UnfoldEdge.lamFwd hu huTag false _), Walk.single (UnfoldEdge.lamBwd hu huTag false _)⟩
          | true => dsimp only [f, R, slotPort, p]; simp only [↓reduceIte, ← State.liftState_shiftUp, liftFactor_shiftUp, fgOne_mul, fgInv_mul]; exact ⟨Walk.single (UnfoldEdge.lamFwd hu huTag true _), Walk.single (UnfoldEdge.lamBwd hu huTag true _)⟩,
          fun h => (nomatch h), fun h => by rcases h with h | h <;> cases h⟩
      · exact ⟨fun _ sl st => by
          cases sl with
          | false => dsimp only [f, R, slotPort, p]; simp only [hl10, ↓reduceIte, ← State.liftState_shiftUp, liftFactor_shiftUp, fgOne_mul, fgInv_mul]; exact ⟨Walk.single (UnfoldEdge.lamFwd hu huTag false _), Walk.single (UnfoldEdge.lamBwd hu huTag false _)⟩
          | true => dsimp only [f, R, slotPort, p]; simp only [hl10, ↓reduceIte, ← State.liftState_shiftUp, liftFactor_shiftUp, fgOne_mul, fgInv_mul]; exact ⟨Walk.single (UnfoldEdge.lamFwd hu huTag true _), Walk.single (UnfoldEdge.lamBwd hu huTag true _)⟩,
          fun h => (nomatch h), fun h => by rcases h with h | h <;> cases h⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ sl st => by cases sl <;> (simp only [f, R, slotPort, hfp0, hfp1, ↓reduceIte, KeyedOpNode.fanPt, hwNewPt, fgMul_one, fgInv_mul, fgInv_one]; exact ⟨Walk.refl, Walk.refl⟩)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ sl st => by cases sl <;> (simp only [f, R, slotPort, hfn0, hfn1, hfnp, ↓reduceIte, KeyedOpNode.fanPt, hwNewPt, fgMul_one, fgInv_mul, fgInv_one]; exact ⟨Walk.refl, Walk.refl⟩)⟩)
    (fun nd hnd ⟨ep, st⟩ hle hc => by
      dsimp only at hle hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl | rfl | rfl
      · rcases hc with ⟨h, _⟩ | ⟨_, rfl⟩
        · cases h
        · exact ⟨by simp only [f, ↓reduceIte, State.liftState_t]; exact hle, u, hu, Or.inr ⟨huTag, by simp [f]⟩⟩
      · rcases hc with ⟨h, _⟩ | ⟨_, rfl⟩
        · cases h
        · exact ⟨by simp only [f, hl10, ↓reduceIte, State.liftState_t]; exact hle, u, hu, Or.inr ⟨huTag, by simp [f, hl10]⟩⟩
      · rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      · rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h)
    (fun x1 x2 hx1 hx2 hfeq => by
      have hCl : ∀ x, UnfoldFree net' x → (∃ (i : Bool) (hp : x.2.t ≤ p), x.1 = .node (if i then l1 else l0) .p2 ∧ f x = (.node u.id .p2, State.pushBit p x.2 hp i)) ∨
          (∃ nd ∈ removeKeyedNodes u.id v.id net.nodes, f x = x ∧ ∃ sl, x.1 = .node nd.id sl) := fun ⟨ep, st⟩ ⟨hle, nd, hnd, hc⟩ => by
        dsimp only [net'] at hle hnd hc; have hstp := PosRat.le_of_lt (PosRat.lt_of_le_of_lt hle hp_gt1)
        rcases List.mem_append.mp (show nd ∈ [_, _, _, _] ++ removeKeyedNodes u.id v.id net.nodes from hnd) with hn | hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; rcases hn with rfl | rfl | rfl | rfl
          · rcases hc with ⟨h, _⟩ | ⟨_, rfl⟩
            · cases h
            · exact Or.inl ⟨false, hstp, rfl, by simp only [f, ↓reduceIte, State.liftState_of_le hstp]⟩
          · rcases hc with ⟨h, _⟩ | ⟨_, rfl⟩
            · cases h
            · exact Or.inl ⟨true, hstp, rfl, by simp only [f, hl10, ↓reduceIte, State.liftState_of_le hstp]⟩
          · rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          · rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · have hlt := hwf.nodes_lt nd (mem_removeKeyedNodes.mp hb).1
          rcases hc with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> exact Or.inr ⟨nd, hb, by simp only [f, show nd.id ≠ l0 by omega, show nd.id ≠ l1 by omega, show nd.id ≠ fP by omega, show nd.id ≠ fN by omega, ↓reduceIte], _, rfl⟩
      rcases hCl x1 hx1 with ⟨_, _, h1e, hf1⟩ | ⟨nd1, h1, hf1, _, h1e⟩ <;> rcases hCl x2 hx2 with ⟨_, _, h2e, hf2⟩ | ⟨nd2, h2, hf2, _, h2e⟩
      · rw [hf1, hf2] at hfeq; injection hfeq with _ hst; have ⟨hi, hs⟩ := State.pushBit_inj hst; rcases x1 with ⟨_, _⟩; rcases x2 with ⟨_, _⟩; dsimp only at h1e h2e hs; rw [h1e, h2e, hi, hs]
      · rw [hf1, hf2] at hfeq; have hep := congrArg Prod.fst hfeq; dsimp only at hep; rw [h2e] at hep; exact False.elim ((mem_removeKeyedNodes.mp h2).2.1 (PortEndpoint.node.inj hep).1.symm)
      · rw [hf1, hf2] at hfeq; have hep := congrArg Prod.fst hfeq; dsimp only at hep; rw [h1e] at hep; exact False.elim ((mem_removeKeyedNodes.mp h1).2.1 (PortEndpoint.node.inj hep).1)
      · rw [hf1, hf2] at hfeq; exact hfeq)
    (fun nd hnd ⟨ep, st⟩ k ht hv1 hvt hvS hk => by
      dsimp only at hv1 hvt hvS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl | rfl | rfl
      · rcases ht with h | h <;> cases h
      · rcases ht with h | h <;> cases h
      · subst hv1; subst hk; simpa only [f, R, hfp0, hfp1, ↓reduceIte] using hMk false st hvt hvS
      · subst hv1; subst hk; simpa only [f, R, hfn0, hfn1, hfnp, ↓reduceIte] using hMk true st hvt hvS)

private theorem dupComm_rule_preserves_flatInv {net : KeyedOpNet}
    (hwf : KeyedNetWF net) (hOld : FlatInv (UnfoldEdge net) (UnfoldFree net) (UnfoldMarker net))
    {u v : KeyedOpNode} {em : OpWire} (hu : u ∈ net.nodes) (hv : v ∈ net.nodes) (hem : em ∈ net.wires)
    (huTag : u.tag = .posTag .dupPos) (hvTag : v.tag = .negTag .dupNeg) (hsrc : em.src = .node u.id .p0) (hdst : em.dst = .node v.id .p0)
    (hCOMM : pureFPlusOracle em.weight u.fanPt v.fanPt = false) :
    let w := em.weight; let wN := PosHomeo.comp v.fanWire w.inv; let wP := PosHomeo.comp u.fanWire w
    let (kcn0, kcn1, kcp0, kcp1) := commChildKeys (decide (v.fanPt < w.fwd u.fanPt)) u.key v.key
    let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
    let net' : KeyedOpNet :=
      ⟨⟨cn0, .negTag .dupNeg, v.origin, wN, kcn0⟩ :: ⟨cn1, .negTag .dupNeg, v.origin, wN, kcn1⟩ ::
       ⟨cp0, .posTag .dupPos, u.origin, wP, kcp0⟩ :: ⟨cp1, .posTag .dupPos, u.origin, wP, kcp1⟩ :: removeKeyedNodes u.id v.id net.nodes,
       ⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩ :: ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩ ::
       ⟨.node cn0 .p1, .node cp0 .p1, w⟩ :: ⟨.node cn0 .p2, .node cp1 .p1, w⟩ :: ⟨.node cn1 .p1, .node cp0 .p2, w⟩ :: ⟨.node cn1 .p2, .node cp1 .p2, w⟩ ::
         remapOpWires (detachAux4 u.id v.id) (removeMainOpWire u.id v.id net.wires), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩
    FlatInv (UnfoldEdge net') (UnfoldFree net') (UnfoldMarker net') := by
  intro w wN wP
  let pU : PosRat := w.fwd u.fanPt; let pV : PosRat := v.fanPt
  have hne : pU ≠ pV := of_decide_eq_false hCOMM
  let uHigh : Bool := decide (pV < pU)
  let commR : FG (Nat × Bool) → FG (Nat × Bool) → FG (Nat × Bool) := fun c b => if uHigh then fgMul c b else fgMul b c
  let cn0 := net.nextId; let cn1 := net.nextId + 1; let cp0 := net.nextId + 2; let cp1 := net.nextId + 3
  let kCn (i : Bool) := if uHigh then commLow natOrigGen u.key v.key i else v.key
  let kCp (j : Bool) := if uHigh then u.key else commLow natOrigGen v.key u.key j
  let f : UnfoldVert → UnfoldVert := fun ⟨ep, st⟩ => match ep with
    | .node nid sl =>
      if nid = cn0 then match sl with | .p0 => (.node v.id .p0, State.liftState pU false (st.mapHomeo w)) | .p1 => (.node v.id .p0, State.liftState pU false (State.liftState pV false (st.mapHomeo w))) | .p2 => (.node v.id .p0, State.liftState pU false (State.liftState pV true (st.mapHomeo w)))
      else if nid = cn1 then match sl with | .p0 => (.node v.id .p0, State.liftState pU true (st.mapHomeo w)) | .p1 => (.node v.id .p0, State.liftState pU true (State.liftState pV false (st.mapHomeo w))) | .p2 => (.node v.id .p0, State.liftState pU true (State.liftState pV true (st.mapHomeo w)))
      else if nid = cp0 then match sl with | .p0 => (.node v.id .p0, State.liftState pV false st) | .p1 => (.node v.id .p0, State.liftState pU false (State.liftState pV false st)) | .p2 => (.node v.id .p0, State.liftState pU true (State.liftState pV false st))
      else if nid = cp1 then match sl with | .p0 => (.node v.id .p0, State.liftState pV true st) | .p1 => (.node v.id .p0, State.liftState pU false (State.liftState pV true st)) | .p2 => (.node v.id .p0, State.liftState pU true (State.liftState pV true st))
      else (.node nid sl, st)
    | _ => (sockBack u.id v.id ep, st)
  let R : UnfoldVert → FG (Nat × Bool) := fun ⟨ep, st⟩ => match ep with
    | .node nid sl =>
      if nid = cn0 then match sl with | .p0 => liftFactor u.key pU false (st.mapHomeo w) | .p1 => commR (liftFactor u.key pU false (st.mapHomeo w)) (liftFactor v.key pV false (st.mapHomeo w)) | .p2 => commR (liftFactor u.key pU false (st.mapHomeo w)) (liftFactor v.key pV true (st.mapHomeo w))
      else if nid = cn1 then match sl with | .p0 => liftFactor u.key pU true (st.mapHomeo w) | .p1 => commR (liftFactor u.key pU true (st.mapHomeo w)) (liftFactor v.key pV false (st.mapHomeo w)) | .p2 => commR (liftFactor u.key pU true (st.mapHomeo w)) (liftFactor v.key pV true (st.mapHomeo w))
      else if nid = cp0 then match sl with | .p0 => liftFactor v.key pV false st | .p1 => commR (liftFactor u.key pU false st) (liftFactor v.key pV false st) | .p2 => commR (liftFactor u.key pU true st) (liftFactor v.key pV false st)
      else if nid = cp1 then match sl with | .p0 => liftFactor v.key pV true st | .p1 => commR (liftFactor u.key pU false st) (liftFactor v.key pV true st) | .p2 => commR (liftFactor u.key pU true st) (liftFactor v.key pV true st)
      else fgOne
    | _ => fgOne
  have hRefl : ∀ x g, Walk (UnfoldEdge net) x x (fgMul (fgInv g) (fgMul fgOne g)) := fun _ _ => by rw [fgOne_mul, fgInv_mul]; exact Walk.refl
  have hSockCn : ∀ (i : Bool) st, Walk (UnfoldEdge net) (.node u.id (slotPort i), st) (.node v.id .p0, State.liftState pU i (st.mapHomeo w))
      (fgMul (fgInv (liftFactor u.key pU i (st.mapHomeo w))) (fgMul fgOne fgOne)) := fun i st => by
    have w2 := UnfoldEdge.wireFwd hem (State.liftState u.fanPt i st); rw [hsrc, hdst, State.liftState_mapHomeo] at w2
    have wt := Walk.trans (Walk.single (UnfoldEdge.fanBwd hu (Or.inl huTag) i st)) (Walk.single w2)
    rw [fgOne_mul, ← liftFactor_mapHomeo u.key w u.fanPt i st] at wt; simpa only [fgOne_mul, fgMul_one] using wt
  have hCpSock : ∀ (j : Bool) st, Walk (UnfoldEdge net) (.node v.id .p0, State.liftState pV j st) (.node v.id (slotPort j), st)
      (fgMul (fgInv fgOne) (fgMul fgOne (liftFactor v.key pV j st))) := fun j st => by rw [fgInv_one, fgOne_mul, fgOne_mul]; exact Walk.single (UnfoldEdge.fanFwd hv (Or.inr hvTag) j st)
  have hCnAlg : ∀ (i j : Bool) st, let c := liftFactor u.key pU i (st.mapHomeo w); let b := liftFactor v.key pV j (st.mapHomeo w); let g := liftFactor (kCn i) (w.bwd pV) j st
      fgMul (fgInv (commR c b)) (fgMul g c) = fgOne ∧ fgMul (fgInv c) (fgMul (fgInv g) (commR c b)) = fgOne := by
    intro i j st c b g
    have hMain : fgMul g c = commR c b := by
      rw [show g = liftFactor (kCn i) pV j (st.mapHomeo w) by dsimp only [g]; rw [← liftFactor_mapHomeo _ w (w.bwd pV) j st, w.fwd_bwd]]
      cases hU : uHigh with
      | false => dsimp only [commR, kCn]; rw [hU, if_neg (by decide), if_neg (by decide)]
      | true =>
        dsimp only [commR, kCn]; rw [hU, if_pos rfl, if_pos rfl]
        by_cases htV : (st.mapHomeo w).t < pV
        · dsimp only [c, b, liftFactor]; rw [if_pos htV, if_pos htV, if_pos (PosRat.lt_trans htV (of_decide_eq_true hU))]
          change fgMul (socketElem natOrigGen (commLow natOrigGen u.key v.key i) j) (socketElem natOrigGen u.key i) = fgMul (socketElem natOrigGen u.key i) (socketElem natOrigGen v.key j)
          rw [socketElem_commLow, fgConj, fgMul_assoc, fgInv_mul, fgMul_one]
        · dsimp only [b, liftFactor]; rw [if_neg htV, if_neg htV, fgOne_mul, fgMul_one]
    exact ⟨by rw [hMain, fgInv_mul], by rw [← hMain, ← fgMul_assoc (fgInv g), fgInv_mul, fgOne_mul, fgInv_mul]⟩
  have hCpAlg : ∀ (i j : Bool) st, let c := liftFactor u.key pU i st; let b := liftFactor v.key pV j st; let g := liftFactor (kCp j) pU i st
      fgMul (fgInv (commR c b)) (fgMul g b) = fgOne ∧ fgMul (fgInv b) (fgMul (fgInv g) (commR c b)) = fgOne := by
    intro i j st c b g
    have hMain : fgMul g b = commR c b := by
      cases hU : uHigh with
      | true => dsimp only [commR, kCp, g]; rw [hU, if_pos rfl, if_pos rfl]
      | false =>
        have hltUV : pU < pV := (PosRat.lt_trich pU pV).elim id (fun h => h.elim (False.elim ∘ hne) (fun h3 => False.elim (Bool.noConfusion ((decide_eq_true h3).symm.trans hU))))
        dsimp only [commR, kCp, g]; rw [hU, if_neg (by decide), if_neg (by decide)]
        by_cases htU : st.t < pU
        · dsimp only [c, b, liftFactor]; rw [if_pos htU, if_pos htU, if_pos (PosRat.lt_trans htU hltUV)]
          change fgMul (socketElem natOrigGen (commLow natOrigGen v.key u.key j) i) (socketElem natOrigGen v.key j) = fgMul (socketElem natOrigGen v.key j) (socketElem natOrigGen u.key i)
          rw [socketElem_commLow, fgConj, fgMul_assoc, fgInv_mul, fgMul_one]
        · dsimp only [c, liftFactor]; rw [if_neg htU, if_neg htU, fgOne_mul, fgMul_one]
    exact ⟨by rw [hMain, fgInv_mul], by rw [← hMain, ← fgMul_assoc (fgInv g), fgInv_mul, fgOne_mul, fgInv_mul]⟩
  have hMkCn : ∀ (i : Bool) (st : State), st.t = wN.fwd PosRat.one → st.S (wN.fwd PosRat.one) = [] →
      ∃ v0 k0 gm, UnfoldMarker net v0 k0 ∧ Walk (UnfoldEdge net) v0 (.node v.id .p0, State.liftState pU i (st.mapHomeo w)) gm ∧
        kCn i = keyAct (fgMul (liftFactor u.key pU i (st.mapHomeo w)) gm) k0 := fun i st hvt hvS => by
    have hstW : (st.mapHomeo w).t = pV := by dsimp [State.mapHomeo_t]; rw [hvt]; exact w.fwd_bwd pV
    refine ⟨_, v.key, fgOne, ⟨v, hv, Or.inr hvTag, rfl, by rw [State.liftState_t, hstW], by rw [State.liftState_S_ne hne.symm]; exact hvS, rfl⟩, Walk.refl, ?_⟩
    simp only [fgMul_one, liftFactor, hstW]; dsimp only [kCn, uHigh]
    by_cases hlt : pV < pU
    · rw [if_pos hlt, decide_eq_true hlt, if_pos rfl]; rfl
    · rw [if_neg hlt, decide_eq_false hlt, if_neg (by decide), keyAct_one]
  have hMkCp : ∀ (j : Bool) (st : State), st.t = wP.fwd PosRat.one → st.S (wP.fwd PosRat.one) = [] →
      ∃ v0 k0 gm, UnfoldMarker net v0 k0 ∧ Walk (UnfoldEdge net) v0 (.node v.id .p0, State.liftState pV j st) gm ∧
        kCp j = keyAct (fgMul (liftFactor v.key pV j st) gm) k0 := fun j st hvt hvS => by
    let stU := (State.liftState pV j st).mapHomeo w.inv
    have w1 := UnfoldEdge.wireFwd hem stU; rw [hsrc, hdst, State.mapHomeo_cancel_inv] at w1
    refine ⟨(.node u.id .p0, stU), u.key, fgOne,
      ⟨u, hu, Or.inl huTag, rfl, by dsimp [stU, State.mapHomeo_t]; rw [State.liftState_t, hvt]; exact w.bwd_fwd _,
       by dsimp [stU, State.mapHomeo_S]; change (State.liftState pV j st).S pU = []; rw [State.liftState_S_ne hne]; exact hvS, rfl⟩, Walk.single w1, ?_⟩
    simp only [fgMul_one, liftFactor, show st.t = pU from hvt]; dsimp only [kCp, uHigh]
    by_cases hlt : pV < pU
    · rw [if_neg (fun c => PosRat.lt_irrefl pU (PosRat.lt_trans c hlt)), decide_eq_true hlt, if_pos rfl, keyAct_one]
    · have hUV : pU < pV := (PosRat.lt_trich pU pV).elim id (fun h => h.elim (False.elim ∘ hne) (False.elim ∘ hlt))
      rw [if_pos hUV, decide_eq_false hlt, if_neg (by decide)]; rfl
  have hc10 : cn1 ≠ cn0 := by omega
  have hp00 : cp0 ≠ cn0 := by omega
  have hp01 : cp0 ≠ cn1 := by omega
  have hp10 : cp1 ≠ cn0 := by omega
  have hp11 : cp1 ≠ cn1 := by omega
  have hp1p : cp1 ≠ cp0 := by omega
  have hRes := stage1_local_replace_helper hwf (unfoldEdge_symm net) hOld (fun _ _ _ h => h)
    [⟨cn0, .negTag .dupNeg, v.origin, wN, kCn false⟩, ⟨cn1, .negTag .dupNeg, v.origin, wN, kCn true⟩,
     ⟨cp0, .posTag .dupPos, u.origin, wP, kCp false⟩, ⟨cp1, .posTag .dupPos, u.origin, wP, kCp true⟩]
    [⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩, ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩, ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩, ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩,
     ⟨.node cn0 .p1, .node cp0 .p1, w⟩, ⟨.node cn0 .p2, .node cp1 .p1, w⟩, ⟨.node cn1 .p1, .node cp0 .p2, w⟩, ⟨.node cn1 .p2, .node cp1 .p2, w⟩]
    (net.nextId + 4) net.nextOrigin (net.eventClock + 1)
    (fun nd hn _ hle hc => ⟨hle, nd, (mem_removeKeyedNodes.mp hn).1, hc⟩)
    (fun nd hn _ _ ht h1 h2 h3 h4 => ⟨nd, (mem_removeKeyedNodes.mp hn).1, ht, h1, h2, h3, h4⟩) f R
    (fun ep _ hns hlt => by cases ep with | root => exact ⟨rfl, rfl⟩ | sock _ => cases hns | node nid _ =>
      dsimp only [epLt] at hlt; simp only [f, R, show nid ≠ cn0 by omega, show nid ≠ cn1 by omega, show nid ≠ cp0 by omega, show nid ≠ cp1 by omega, ↓reduceIte, and_self])
    (fun sid hs _ => by match sid, hs with | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨rfl, rfl⟩ | _ + 4, h => exact False.elim (by omega))
    (fun e he st => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [f, R, sockBack, State.mapHomeo_id, ↓reduceIte]; have hf := hSockCn false st; exact ⟨hf, by simpa only [fgOne_mul, fgMul_one, fgInv_one, fgInv_inv] using Walk.symm (unfoldEdge_symm net) hf⟩
      · simp only [f, R, sockBack, hc10, State.mapHomeo_id, ↓reduceIte]; have hf := hSockCn true st; exact ⟨hf, by simpa only [fgOne_mul, fgMul_one, fgInv_one, fgInv_inv] using Walk.symm (unfoldEdge_symm net) hf⟩
      · simp only [f, R, sockBack, hp00, hp01, State.mapHomeo_id, ↓reduceIte]; have hf := hCpSock false st; exact ⟨hf, by simpa only [fgOne_mul, fgMul_one, fgInv_one] using Walk.symm (unfoldEdge_symm net) hf⟩
      · simp only [f, R, sockBack, hp10, hp11, hp1p, State.mapHomeo_id, ↓reduceIte]; have hf := hCpSock true st; exact ⟨hf, by simpa only [fgOne_mul, fgMul_one, fgInv_one] using Walk.symm (unfoldEdge_symm net) hf⟩
      · simp only [f, R, hp00, hp01, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, hp10, hp11, hp1p, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, hc10, hp00, hp01, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩
      · simp only [f, R, hc10, hp10, hp11, hp1p, ↓reduceIte]; exact ⟨hRefl _ _, hRefl _ _⟩)
    (fun nd hnd => by
      have hwNPt : wN.fwd PosRat.one = w.bwd pV := rfl
      have hwPPt : wP.fwd PosRat.one = pU := rfl
      have hLT : ∀ k q0 q1 i j st, liftFactor k q0 i (State.liftState q1 j st) = liftFactor k q0 i st := fun _ _ _ _ _ _ => by unfold liftFactor; simp only [State.liftState_t]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl | rfl | rfl
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ sl st => by have ⟨h1, h2⟩ := hCnAlg false sl st; cases sl <;> (simp only [f, R, slotPort, ↓reduceIte, KeyedOpNode.fanPt, hwNPt, State.liftState_mapHomeo, w.fwd_bwd, hLT]; rw [h1, h2]; exact ⟨Walk.refl, Walk.refl⟩)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ sl st => by have ⟨h1, h2⟩ := hCnAlg true sl st; cases sl <;> (simp only [f, R, slotPort, hc10, ↓reduceIte, KeyedOpNode.fanPt, hwNPt, State.liftState_mapHomeo, w.fwd_bwd, hLT]; rw [h1, h2]; exact ⟨Walk.refl, Walk.refl⟩)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ sl st => by have ⟨h1, h2⟩ := hCpAlg sl false st; cases sl <;> (simp only [f, R, slotPort, hp00, hp01, ↓reduceIte, KeyedOpNode.fanPt, hwPPt, ← State.liftState_comm hne, hLT]; rw [h1, h2]; exact ⟨Walk.refl, Walk.refl⟩)⟩
      · exact ⟨fun h => (nomatch h), fun h => (nomatch h), fun _ sl st => by have ⟨h1, h2⟩ := hCpAlg sl true st; cases sl <;> (simp only [f, R, slotPort, hp10, hp11, hp1p, ↓reduceIte, KeyedOpNode.fanPt, hwPPt, ← State.liftState_comm hne, hLT]; rw [h1, h2]; exact ⟨Walk.refl, Walk.refl⟩)⟩)
    (fun nd hnd _ _ hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl | rfl | rfl <;> (rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h))
    (fun x1 x2 hx1 hx2 hfeq => by
      have hId : ∀ x, UnfoldFree ⟨[⟨cn0, .negTag .dupNeg, v.origin, wN, kCn false⟩, ⟨cn1, .negTag .dupNeg, v.origin, wN, kCn true⟩,
          ⟨cp0, .posTag .dupPos, u.origin, wP, kCp false⟩, ⟨cp1, .posTag .dupPos, u.origin, wP, kCp true⟩] ++ removeKeyedNodes u.id v.id net.nodes,
          [⟨.sock 0, .node cn0 .p0, PosHomeo.id⟩, ⟨.sock 1, .node cn1 .p0, PosHomeo.id⟩, ⟨.node cp0 .p0, .sock 2, PosHomeo.id⟩, ⟨.node cp1 .p0, .sock 3, PosHomeo.id⟩,
           ⟨.node cn0 .p1, .node cp0 .p1, w⟩, ⟨.node cn0 .p2, .node cp1 .p1, w⟩, ⟨.node cn1 .p1, .node cp0 .p2, w⟩, ⟨.node cn1 .p2, .node cp1 .p2, w⟩] ++
          remapOpWires (detachAux4 u.id v.id) (removeMainOpWire u.id v.id net.wires), net.nextId + 4, net.nextOrigin, net.eventClock + 1⟩ x → f x = x := fun ⟨ep, st⟩ ⟨_, nd, hnd, hc⟩ => by
        rcases List.mem_append.mp hnd with hn | hb
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn; rcases hn with rfl | rfl | rfl | rfl <;> (rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h)
        · have hlt := hwf.nodes_lt nd (mem_removeKeyedNodes.mp hb).1; dsimp only at hc
          rcases hc with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩ <;> simp only [f, show nd.id ≠ cn0 by omega, show nd.id ≠ cn1 by omega, show nd.id ≠ cp0 by omega, show nd.id ≠ cp1 by omega, ↓reduceIte]
      rw [hId x1 hx1, hId x2 hx2] at hfeq; exact hfeq)
    (fun nd hnd ⟨ep, st⟩ k _ hv1 hvt hvS hk => by
      dsimp only at hv1 hvt hvS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl | rfl | rfl | rfl
      · subst hv1; subst hk; simpa only [f, R, ↓reduceIte] using hMkCn false st hvt hvS
      · subst hv1; subst hk; simpa only [f, R, hc10, ↓reduceIte] using hMkCn true st hvt hvS
      · subst hv1; subst hk; simpa only [f, R, hp00, hp01, ↓reduceIte] using hMkCp false st hvt hvS
      · subst hv1; subst hk; simpa only [f, R, hp10, hp11, hp1p, ↓reduceIte] using hMkCp true st hvt hvS)
  have hck : commChildKeys (decide (v.fanPt < w.fwd u.fanPt)) u.key v.key = (kCn false, kCn true, kCp false, kCp true) := by
    dsimp only [commChildKeys, commHigh, kCn, kCp, uHigh, pU, pV]; cases decide (v.fanPt < w.fwd u.fanPt) <;> rfl
  rw [hck]; exact hRes

/-- **HEADLINE THEOREM 5.1 (`theorem_stepKeyedOpNet_preserves_lineage`)**:
    ALL `9 / 9` S8S10 RULES (BOTH `BF` & `NB`) PRESERVE `HasConsistentKeyLineage`! -/
theorem theorem_stepKeyedOpNet_preserves_lineage (mode : BridgeMode)
    {net : KeyedOpNet} (hLin : HasConsistentKeyLineage net) (uid vid : Nat) :
    HasConsistentKeyLineage (stepKeyedOpNet mode net uid vid).1 := by
  rcases hLin with ⟨hwf, hFlat⟩
  have hS1 : Stage1WF (stepKeyedOpStage1 mode net uid vid).1 ∧
      FlatInv (UnfoldEdge (stepKeyedOpStage1 mode net uid vid).1) (UnfoldFree (stepKeyedOpStage1 mode net uid vid).1) (UnfoldMarker (stepKeyedOpStage1 mode net uid vid).1) := by
    have hWF1 : Stage1WF net := ⟨hwf.nodes_lt, hwf.nodes_unique, fun e he => by
      have ⟨h1, h2⟩ := hwf.wires_no_sock e he
      exact ⟨(by cases h : e.src with | root => rfl | node _ _ => rfl | sock _ => rw [h] at h1; cases h1),
             (by cases h : e.dst with | root => rfl | node _ _ => rfl | sock _ => rw [h] at h2; cases h2)⟩, hwf.wires_lt⟩
    unfold stepKeyedOpStage1
    cases hu : findKeyedNode net.nodes uid with | none => exact ⟨hWF1, hFlat⟩ | some u =>
    cases hv : findKeyedNode net.nodes vid with | none => exact ⟨hWF1, hFlat⟩ | some v =>
    cases hem : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with | none => exact ⟨hWF1, hFlat⟩ | some em =>
    dsimp only; have ⟨huM, huId⟩ := findKeyedNode_mem hu; have ⟨hvM, hvId⟩ := findKeyedNode_mem hv
    have hemM := List.mem_of_find?_eq_some hem; have hemE := List.find?_some hem
    simp only [Bool.and_eq_true, beq_iff_eq] at hemE; rcases hemE with ⟨hsrc, hdst⟩; subst huId; subst hvId
    cases htu : u.tag with | negTag _ => exact ⟨hWF1, hFlat⟩ | posTag pt =>
    cases htv : v.tag with | posTag _ => cases pt <;> exact ⟨hWF1, hFlat⟩ | negTag nt =>
    have hEraMap : ∀ (xid s0 s1 : Nat) (n0 n1 : KeyedOpNode) (w0 w1 : OpWire),
        (n0.tag = .posTag .eraPos ∨ n0.tag = .negTag .eraNeg) → (n1.tag = .posTag .eraPos ∨ n1.tag = .negTag .eraNeg) →
        sockBack u.id v.id (.sock s0) = .node xid .p1 → sockBack u.id v.id (.sock s1) = .node xid .p2 →
        w0.weight = PosHomeo.id → w1.weight = PosHomeo.id →
        ((w0.src = .node net.nextId .p0 ∧ w0.dst = .sock s0) ∨ (w0.src = .sock s0 ∧ w0.dst = .node net.nextId .p0)) →
        ((w1.src = .node (net.nextId + 1) .p0 ∧ w1.dst = .sock s1) ∨ (w1.src = .sock s1 ∧ w1.dst = .node (net.nextId + 1) .p0)) →
        FlatInv (UnfoldEdge ⟨n0 :: n1 :: removeKeyedNodes u.id v.id net.nodes, w0 :: w1 :: remapOpWires (detachAux4 u.id v.id) (removeMainOpWire u.id v.id net.wires), net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩)
                (UnfoldFree ⟨n0 :: n1 :: removeKeyedNodes u.id v.id net.nodes, w0 :: w1 :: remapOpWires (detachAux4 u.id v.id) (removeMainOpWire u.id v.id net.wires), net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩)
                (UnfoldMarker ⟨n0 :: n1 :: removeKeyedNodes u.id v.id net.nodes, w0 :: w1 :: remapOpWires (detachAux4 u.id v.id) (removeMainOpWire u.id v.id net.wires), net.nextId + 2, net.nextOrigin, net.eventClock + 1⟩) := by
      intro xid s0 s1 n0 n1 w0 w1 ht0 ht1 hs0 hs1 hw0 hw1 he0 he1
      apply era_rule_preserves_flatInv hwf hFlat [n0, n1] [w0, w1] (net.nextId + 2) net.nextOrigin (net.eventClock + 1)
        (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> assumption)
        (fun | .node nid .p0 => if nid = net.nextId then .node xid .p1 else if nid = net.nextId + 1 then .node xid .p2 else .node nid .p0 | ep => sockBack u.id v.id ep)
        (fun ep hns hlt => by cases ep with | root => rfl | sock _ => cases hns | node nid sl =>
          cases sl with | p1 => rfl | p2 => rfl | p0 => dsimp only [epLt] at hlt; simp only [Nat.ne_of_lt hlt, Nat.ne_of_lt (Nat.lt_succ_of_lt hlt), ↓reduceIte])
        (fun sid hs => by match sid, hs with | 0, _ | 1, _ | 2, _ | 3, _ => rfl | _ + 4, h => exact False.elim (by omega))
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨hw0, by rcases he0 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> (rw [hs, hd]; simp only [↓reduceIte, hs0])⟩
      · exact ⟨hw1, by have h10 : net.nextId + 1 ≠ net.nextId := Nat.succ_ne_self _; rcases he1 with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> (rw [hs, hd]; simp only [h10, ↓reduceIte, hs1])⟩
    have hlt2_0 : net.nextId < net.nextId + 2 := Nat.lt_add_of_pos_right (by decide)
    have hlt2_1 : net.nextId + 1 < net.nextId + 2 := Nat.lt_succ_self _
    have hlt4_0 : net.nextId < net.nextId + 4 := Nat.lt_add_of_pos_right (by decide)
    have hlt4_1 : net.nextId + 1 < net.nextId + 4 := Nat.add_lt_add_left (by decide) _
    have hlt4_2 : net.nextId + 2 < net.nextId + 4 := Nat.add_lt_add_left (by decide) _
    have hlt4_3 : net.nextId + 3 < net.nextId + 4 := Nat.lt_succ_self _
    cases pt with
    | lam => cases nt with
      | app =>
        exact ⟨stage1WF_of_add hwf u.id v.id [] [⟨.sock 2, .sock 0, (opBridge mode em.weight).inv⟩, ⟨.sock 1, .sock 3, opBridge mode em.weight⟩] 0
          (fun _ h => nomatch h) (fun _ h _ _ _ => nomatch h)
          (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩)
          (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact ⟨trivial, trivial⟩),
          beta_rule_preserves_flatInv mode hwf hFlat huM hvM hemM htu htv hsrc hdst⟩
      | eraNeg =>
        exact ⟨stage1WF_add2 hwf u.id v.id _ _ _ _ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨hlt2_0, trivial⟩ ⟨trivial, hlt2_1⟩,
          hEraMap u.id 0 1 _ _ _ _ (Or.inl rfl) (Or.inr rfl) rfl rfl rfl rfl (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)⟩
      | dupNeg =>
        exact ⟨stage1WF_add4 hwf u.id v.id _ _ _ _
          [⟨.node net.nextId .p0, .sock 2, em.weight⟩, ⟨.node (net.nextId + 1) .p0, .sock 3, em.weight⟩,
           ⟨.node (net.nextId + 2) .p0, .sock 0, PosHomeo.id⟩, ⟨.sock 1, .node (net.nextId + 3) .p0, PosHomeo.id⟩,
           ⟨.node net.nextId .p1, .node (net.nextId + 2) .p1, PosHomeo.id⟩, ⟨.node (net.nextId + 1) .p1, .node (net.nextId + 2) .p2, PosHomeo.id⟩,
           ⟨.node (net.nextId + 3) .p1, .node net.nextId .p2, PosHomeo.id⟩, ⟨.node (net.nextId + 3) .p2, .node (net.nextId + 1) .p2, PosHomeo.id⟩]
          rfl rfl rfl rfl
          (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
          (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨hlt4_0, trivial⟩ | exact ⟨hlt4_1, trivial⟩ | exact ⟨hlt4_2, trivial⟩ | exact ⟨trivial, hlt4_3⟩ | exact ⟨hlt4_0, hlt4_2⟩ | exact ⟨hlt4_1, hlt4_2⟩ | exact ⟨hlt4_3, hlt4_0⟩ | exact ⟨hlt4_3, hlt4_1⟩),
          dupLam_rule_preserves_flatInv hwf hFlat huM hvM hemM htu htv hsrc hdst⟩
      | _ => exact ⟨hWF1, hFlat⟩
    | eraPos => cases nt with
      | app => exact ⟨stage1WF_add2 hwf u.id v.id _ _ _ _ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨trivial, hlt2_0⟩ ⟨hlt2_1, trivial⟩,
          hEraMap v.id 2 3 _ _ _ _ (Or.inr rfl) (Or.inl rfl) rfl rfl rfl rfl (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)⟩
      | eraNeg => exact ⟨stage1WF_of_add hwf u.id v.id [] [] 0 (fun _ h => nomatch h) (fun _ h _ _ _ => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h),
          era_rule_preserves_flatInv hwf hFlat [] [] net.nextId net.nextOrigin (net.eventClock + 1) (fun _ h => nomatch h) (sockBack u.id v.id)
            (fun ep hns _ => by cases ep with | root => rfl | node _ _ => rfl | sock _ => cases hns) (fun _ _ => rfl) (fun _ h => nomatch h)⟩
      | dupNeg => exact ⟨stage1WF_add2 hwf u.id v.id _ _ _ _ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨hlt2_0, trivial⟩ ⟨hlt2_1, trivial⟩,
          hEraMap v.id 2 3 _ _ _ _ (Or.inl rfl) (Or.inl rfl) rfl rfl rfl rfl (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)⟩
      | _ => exact ⟨hWF1, hFlat⟩
    | dupPos => cases nt with
      | app =>
        exact ⟨stage1WF_add4 hwf u.id v.id _ _ _ _
          [⟨.sock 0, .node net.nextId .p0, em.weight⟩, ⟨.sock 1, .node (net.nextId + 1) .p0, em.weight⟩,
           ⟨.sock 2, .node (net.nextId + 2) .p0, PosHomeo.id⟩, ⟨.node (net.nextId + 3) .p0, .sock 3, PosHomeo.id⟩,
           ⟨.node (net.nextId + 2) .p1, .node net.nextId .p1, PosHomeo.id⟩, ⟨.node (net.nextId + 2) .p2, .node (net.nextId + 1) .p1, PosHomeo.id⟩,
           ⟨.node net.nextId .p2, .node (net.nextId + 3) .p1, PosHomeo.id⟩, ⟨.node (net.nextId + 1) .p2, .node (net.nextId + 3) .p2, PosHomeo.id⟩]
          rfl rfl rfl rfl
          (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
          (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨trivial, hlt4_0⟩ | exact ⟨trivial, hlt4_1⟩ | exact ⟨trivial, hlt4_2⟩ | exact ⟨hlt4_3, trivial⟩ | exact ⟨hlt4_2, hlt4_0⟩ | exact ⟨hlt4_2, hlt4_1⟩ | exact ⟨hlt4_0, hlt4_3⟩ | exact ⟨hlt4_1, hlt4_3⟩),
          dupApp_rule_preserves_flatInv hwf hFlat huM hvM hemM htu htv hsrc hdst⟩
      | eraNeg => exact ⟨stage1WF_add2 hwf u.id v.id _ _ _ _ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨trivial, hlt2_0⟩ ⟨trivial, hlt2_1⟩,
          hEraMap u.id 0 1 _ _ _ _ (Or.inr rfl) (Or.inr rfl) rfl rfl rfl rfl (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)⟩
      | dupNeg =>
        cases hOr : pureFPlusOracle em.weight u.fanPt v.fanPt with
        | true =>
          rw [if_pos rfl]
          exact ⟨stage1WF_of_add hwf u.id v.id [] [⟨.sock 0, .sock 2, em.weight⟩, ⟨.sock 1, .sock 3, em.weight⟩] 0
            (fun _ h => nomatch h) (fun _ h _ _ _ => nomatch h)
            (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩)
            (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> exact ⟨trivial, trivial⟩),
            dupAnn_rule_preserves_flatInv hwf hFlat huM hvM hemM htu htv hsrc hdst hOr⟩
        | false =>
          rw [if_neg (fun c => Bool.noConfusion c)]
          exact ⟨stage1WF_add4 hwf u.id v.id _ _ _ _
            [⟨.sock 0, .node net.nextId .p0, PosHomeo.id⟩, ⟨.sock 1, .node (net.nextId + 1) .p0, PosHomeo.id⟩,
             ⟨.node (net.nextId + 2) .p0, .sock 2, PosHomeo.id⟩, ⟨.node (net.nextId + 3) .p0, .sock 3, PosHomeo.id⟩,
             ⟨.node net.nextId .p1, .node (net.nextId + 2) .p1, em.weight⟩, ⟨.node net.nextId .p2, .node (net.nextId + 3) .p1, em.weight⟩,
             ⟨.node (net.nextId + 1) .p1, .node (net.nextId + 2) .p2, em.weight⟩, ⟨.node (net.nextId + 1) .p2, .node (net.nextId + 3) .p2, em.weight⟩]
            rfl rfl rfl rfl
            (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
            (fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨trivial, hlt4_0⟩ | exact ⟨trivial, hlt4_1⟩ | exact ⟨hlt4_2, trivial⟩ | exact ⟨hlt4_3, trivial⟩ | exact ⟨hlt4_0, hlt4_2⟩ | exact ⟨hlt4_0, hlt4_3⟩ | exact ⟨hlt4_1, hlt4_2⟩ | exact ⟨hlt4_1, hlt4_3⟩),
            dupComm_rule_preserves_flatInv hwf hFlat huM hvM hemM htu htv hsrc hdst hOr⟩
      | _ => exact ⟨hWF1, hFlat⟩
    | _ => exact ⟨hWF1, hFlat⟩
  unfold stepKeyedOpNet; dsimp only
  exact ⟨contractSockets4Op_stage1WF hS1.1, contractSockets4Op_preserves_flatInv _ hS1.2⟩

theorem theorem_runKeyedOpSched_preserves_lineage (mode : BridgeMode)
    {net : KeyedOpNet} (hLin : HasConsistentKeyLineage net) (s : List (Nat × Nat)) :
    HasConsistentKeyLineage (runKeyedOpSched mode net s).1 := by
  induction s generalizing net with
  | nil => exact hLin
  | cons p rest ih => unfold runKeyedOpSched; dsimp only; exact ih (theorem_stepKeyedOpNet_preserves_lineage mode hLin p.1 p.2)


/-! ### 5C. Universal Closed-UTLC Base Case (`translateKeyedOpNet ct`) & Unconditional `ANN ⇒ k_P = k_N` -/

def IsSrcPort (nodes : List KeyedOpNode) (ep : PortEndpoint) : Prop :=
  ∃ nd ∈ nodes, (nd.tag = .posTag .lam ∧ (ep = .node nd.id .p0 ∨ ep = .node nd.id .p1)) ∨
    (nd.tag = .negTag .app ∧ ep = .node nd.id .p2) ∨ (nd.tag = .negTag .dupNeg ∧ (ep = .node nd.id .p1 ∨ ep = .node nd.id .p2))

def IsDstPort (nodes : List KeyedOpNode) (ep : PortEndpoint) : Prop :=
  ep = .root ∨ ∃ nd ∈ nodes, (nd.tag = .posTag .lam ∧ ep = .node nd.id .p2) ∨
    (nd.tag = .negTag .app ∧ (ep = .node nd.id .p0 ∨ ep = .node nd.id .p1)) ∨
    (nd.tag = .negTag .dupNeg ∧ ep = .node nd.id .p0) ∨ (nd.tag = .negTag .eraNeg ∧ ep = .node nd.id .p0)

def IsVarSpinePort (nodes : List KeyedOpNode) (ep : PortEndpoint) : Prop :=
  ∃ nd ∈ nodes, (nd.tag = .posTag .lam ∧ ep = .node nd.id .p1) ∨ (nd.tag = .negTag .dupNeg ∧ (ep = .node nd.id .p1 ∨ ep = .node nd.id .p2))

def epInRange (lo hi : Nat) : PortEndpoint → Prop | .node nid _ => lo ≤ nid ∧ nid < hi | _ => False

private def instDecidableEpInRange (lo hi : Nat) : (ep : PortEndpoint) → Decidable (epInRange lo hi ep)
  | .root => isFalse id
  | .sock _ => isFalse id
  | .node nid _ => inferInstanceAs (Decidable (lo ≤ nid ∧ nid < hi))

attribute [local instance] instDecidableEpInRange

def epDepth (isLam : Nat → Bool) (nodeDepth : Nat → Nat) : PortEndpoint → Nat
  | .node nid .p1 => if isLam nid then nodeDepth nid + 1 else nodeDepth nid
  | .node nid .p2 => if isLam nid then nodeDepth nid + 1 else nodeDepth nid
  | .node nid .p0 => nodeDepth nid | _ => 0

private theorem epInRange_mono {a b c d : Nat} (h1 : c ≤ a) (h2 : b ≤ d) {ep : PortEndpoint} (h : epInRange a b ep) : epInRange c d ep := by
  cases ep with | root => cases h | sock _ => cases h | node _ _ => exact ⟨Nat.le_trans h1 h.1, Nat.lt_of_lt_of_le h.2 h2⟩
private theorem epInRange_lt {lo hi : Nat} {ep : PortEndpoint} (h : epInRange lo hi ep) : epLt hi ep := by
  cases ep with | root => cases h | sock _ => cases h | node _ _ => exact h.2
private theorem epInRange_noSock {lo hi : Nat} {ep : PortEndpoint} (h : epInRange lo hi ep) : isSockEp ep = false := by
  cases ep with | root => cases h | sock _ => cases h | node _ _ => rfl
private theorem epInRange_disj {a b c d : Nat} (hbc : b ≤ c) {ep1 ep2 : PortEndpoint}
    (h1 : epInRange a b ep1) (h2 : epInRange c d ep2) : ep1 ≠ ep2 := fun heq => by
  subst heq; cases ep1 with | root => cases h1 | sock _ => cases h1 | node _ _ => dsimp only [epInRange] at h1 h2; omega
private theorem epInRange_not_both {a b c d : Nat} (hbc : b ≤ c) {ep : PortEndpoint} (h1 : epInRange a b ep) (h2 : epInRange c d ep) : False :=
  epInRange_disj hbc h1 h2 rfl
private theorem epInRange_ne_node {lo hi nid : Nat} {sl : PortSlot} (h : nid < lo ∨ hi ≤ nid) {ep : PortEndpoint} (hR : epInRange lo hi ep) :
    ep ≠ .node nid sl := fun heq => by rw [heq] at hR; dsimp only [epInRange] at hR; omega

structure InitNetStruct (net : KeyedOpNet) (isLam : Nat → Bool) (nodeDepth lamEnd : Nat → Nat) : Prop where
  wf : KeyedNetWF net
  isLam_ok : ∀ nd ∈ net.nodes, isLam nd.id = true ↔ nd.tag = .posTag .lam
  node_shape : ∀ nd ∈ net.nodes, nd.fanWire = PosHomeo.id ∧ (nd.tag = .posTag .lam ∨ nd.tag = .negTag .app ∨ nd.tag = .negTag .dupNeg ∨ nd.tag = .negTag .eraNeg)
  wires_pol : ∀ e ∈ net.wires, IsSrcPort net.nodes e.src ∧ IsDstPort net.nodes e.dst
  wires_uniq_src : ∀ e1 ∈ net.wires, ∀ e2 ∈ net.wires, e1.src = e2.src → e1 = e2
  wires_uniq_dst : ∀ e1 ∈ net.wires, ∀ e2 ∈ net.wires, e1.dst = e2.dst → e1 = e2
  wire_genx : ∀ e ∈ net.wires, ∃ k : Nat, e.weight = iterateHomeo genx k ∧ epDepth isLam nodeDepth e.dst = epDepth isLam nodeDepth e.src + k
  dup_spine : ∀ d ∈ net.nodes, d.tag = .negTag .dupNeg → ∃ e ∈ net.wires, e.dst = .node d.id .p0 ∧ e.weight = PosHomeo.id ∧
    ((∃ l ∈ net.nodes, l.tag = .posTag .lam ∧ e.src = .node l.id .p1) ∨ (∃ p ∈ net.nodes, p.tag = .negTag .dupNeg ∧ e.src = .node p.id .p2))
  lam_end_bounds : ∀ l ∈ net.nodes, l.tag = .posTag .lam → l.id < lamEnd l.id ∧ lamEnd l.id ≤ net.nextId
  lam_sub_depth : ∀ l ∈ net.nodes, l.tag = .posTag .lam → ∀ nd ∈ net.nodes, l.id < nd.id → nd.id < lamEnd l.id → nodeDepth l.id + 1 ≤ nodeDepth nd.id
  lam_wire_exit : ∀ l ∈ net.nodes, l.tag = .posTag .lam → ∀ e ∈ net.wires, epInRange l.id (lamEnd l.id) e.src → ¬ epInRange l.id (lamEnd l.id) e.dst → e.src = .node l.id .p0 ∧ e.weight = PosHomeo.id
  lam_p0_outside : ∀ l ∈ net.nodes, l.tag = .posTag .lam → ∀ e ∈ net.wires, e.src = .node l.id .p0 → ¬ epInRange l.id (lamEnd l.id) e.dst ∧ e.weight = PosHomeo.id
  lam_wire_enter : ∀ l ∈ net.nodes, l.tag = .posTag .lam → ∀ e ∈ net.wires, ¬ epInRange l.id (lamEnd l.id) e.src → epInRange l.id (lamEnd l.id) e.dst → epDepth isLam nodeDepth e.src ≤ nodeDepth l.id ∧ IsVarSpinePort net.nodes e.src

private theorem isSrcPort_not_isDstPort {net : KeyedOpNet} (hwf : KeyedNetWF net) {ep : PortEndpoint}
    (hs : IsSrcPort net.nodes ep) (hd : IsDstPort net.nodes ep) : False := by
  rcases hs with ⟨n1, hn1, h1⟩; rcases hd with rfl | ⟨n2, hn2, h2⟩
  · rcases h1 with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩ <;> cases h
  · have hEq : ∀ {sl1 sl2}, ep = .node n1.id sl1 → ep = .node n2.id sl2 → n1 = n2 ∧ sl1 = sl2 := fun he1 he2 => by
      rw [he1] at he2; have ⟨hi, hsl⟩ := PortEndpoint.node.inj he2; exact ⟨hwf.nodes_unique n1 hn1 n2 hn2 hi, hsl⟩
    rcases h1 with ⟨t1, he1 | he1⟩ | ⟨t1, he1⟩ | ⟨t1, he1 | he1⟩ <;> rcases h2 with ⟨t2, he2⟩ | ⟨t2, he2 | he2⟩ | ⟨t2, he2⟩ | ⟨t2, he2⟩ <;>
    (have ⟨hn, hsl⟩ := hEq he1 he2; subst hn; first | exact PortSlot.noConfusion hsl | (rw [t1] at t2; cases t2))

private inductive MarkerSpine (net : KeyedOpNet) (d0 : KeyedOpNode) (st0 : State) : UnfoldVert → FG (Nat × Bool) → Prop where
  | base : MarkerSpine net d0 st0 (.node d0.id .p0, st0) fgOne
  | upLam {d l : KeyedOpNode} {e : OpWire} {st : State} : MarkerSpine net d0 st0 (.node d.id .p0, st) fgOne →
      l ∈ net.nodes → l.tag = .posTag .lam → e ∈ net.wires → e.src = .node l.id .p1 → e.dst = .node d.id .p0 → e.weight = PosHomeo.id →
      MarkerSpine net d0 st0 (.node l.id .p1, st) fgOne
  | upDupP2 {d p : KeyedOpNode} {e : OpWire} {st : State} : MarkerSpine net d0 st0 (.node d.id .p0, st) fgOne →
      p ∈ net.nodes → p.tag = .negTag .dupNeg → e ∈ net.wires → e.src = .node p.id .p2 → e.dst = .node d.id .p0 → e.weight = PosHomeo.id →
      MarkerSpine net d0 st0 (.node p.id .p2, st) fgOne
  | upDupP0 {p : KeyedOpNode} {st : State} (hp : st.t ≤ PosRat.one) : MarkerSpine net d0 st0 (.node p.id .p2, st) fgOne →
      p ∈ net.nodes → p.tag = .negTag .dupNeg → MarkerSpine net d0 st0 (.node p.id .p0, State.pushBit PosRat.one st hp true) fgOne

private inductive VarSpineReach (net : KeyedOpNet) (eExit : OpWire) (stExit : State) : UnfoldVert → FG (Nat × Bool) → Prop where
  | start : VarSpineReach net eExit stExit (eExit.src, stExit) fgOne
  | upDupP0 {d : KeyedOpNode} {sl : Bool} {st : State} (hp : st.t ≤ PosRat.one) {g : FG (Nat × Bool)} :
      VarSpineReach net eExit stExit (.node d.id (slotPort sl), st) g → d ∈ net.nodes → d.tag = .negTag .dupNeg →
      VarSpineReach net eExit stExit (.node d.id .p0, State.pushBit PosRat.one st hp sl) (fgMul (fgInv (liftFactor d.key PosRat.one sl st)) g)
  | upDupWire {d : KeyedOpNode} {e : OpWire} {st : State} {g : FG (Nat × Bool)} :
      VarSpineReach net eExit stExit (.node d.id .p0, st) g → d ∈ net.nodes → d.tag = .negTag .dupNeg →
      e ∈ net.wires → e.dst = .node d.id .p0 → e.weight = PosHomeo.id → IsVarSpinePort net.nodes e.src →
      VarSpineReach net eExit stExit (e.src, st) g

private theorem initNetStruct_implies_flatInv {net : KeyedOpNet} {isLam : Nat → Bool} {nodeDepth lamEnd : Nat → Nat}
    (hS : InitNetStruct net isLam nodeDepth lamEnd) : FlatInv (UnfoldEdge net) (UnfoldFree net) (UnfoldMarker net) := by
  have hFanPt1 : ∀ nd ∈ net.nodes, nd.fanPt = PosRat.one := fun nd h => by unfold KeyedOpNode.fanPt; rw [(hS.node_shape nd h).1]; rfl
  have hNoDP : ∀ nd ∈ net.nodes, nd.tag ≠ .posTag .dupPos := fun nd h ht => by rcases (hS.node_shape nd h).2 with h | h | h | h <;> (rw [ht] at h; cases h)
  have hNEq : ∀ {n1 n2 : KeyedOpNode}, n1 ∈ net.nodes → n2 ∈ net.nodes → n1.id = n2.id → n1 = n2 := fun h1 h2 => hS.wf.nodes_unique _ h1 _ h2
  have hMS_info : ∀ {d0 : KeyedOpNode} {st0 : State}, d0 ∈ net.nodes → d0.tag = .negTag .dupNeg → st0.t = PosRat.one →
      ∀ {v g}, MarkerSpine net d0 st0 v g → g = fgOne ∧ v.2.t = PosRat.one ∧
        (v = (.node d0.id .p0, st0) ∨ (∃ l ∈ net.nodes, l.tag = .posTag .lam ∧ v.1 = .node l.id .p1) ∨
         (∃ p ∈ net.nodes, p.tag = .negTag .dupNeg ∧ v.1 = .node p.id .p2) ∨ (∃ p ∈ net.nodes, p.tag = .negTag .dupNeg ∧ v.1 = .node p.id .p0 ∧ v.2.S PosRat.one ≠ [])) := by
    intro d0 st0 _ _ ht0 v g hm; induction hm with
    | base => exact ⟨rfl, ht0, Or.inl rfl⟩
    | upLam _ hl htl _ _ _ _ ih => exact ⟨rfl, ih.2.1, Or.inr (Or.inl ⟨_, hl, htl, rfl⟩)⟩
    | upDupP2 _ hp htp _ _ _ _ ih => exact ⟨rfl, ih.2.1, Or.inr (Or.inr (Or.inl ⟨_, hp, htp, rfl⟩))⟩
    | @upDupP0 p st hp _ hpm htp ih => exact ⟨rfl, ih.2.1, Or.inr (Or.inr (Or.inr ⟨p, hpm, htp, rfl, by change (if PosRat.one = PosRat.one then true :: st.S PosRat.one else st.S PosRat.one) ≠ []; rw [if_pos rfl]; exact List.cons_ne_nil _ _⟩))⟩
  have hMS_closed : ∀ {d0 : KeyedOpNode} {st0 : State}, d0 ∈ net.nodes → d0.tag = .negTag .dupNeg → st0.t = PosRat.one → st0.S PosRat.one = [] →
      ∀ {u v g h}, MarkerSpine net d0 st0 u g → UnfoldEdge net u v h → MarkerSpine net d0 st0 v (fgMul h g) := by
    intro d0 st0 hd0 htd0 ht0 hS0 u v g h hm he
    have hms_t := (hMS_info hd0 htd0 ht0 hm).2.1
    cases hm with
    | base =>
      generalize huEq : (PortEndpoint.node d0.id .p0, st0) = u0 at he; cases he with
      | wireFwd hw _ => injection huEq.symm with hEp _; exact False.elim (isSrcPort_not_isDstPort hS.wf (hS.wires_pol _ hw).1 (Or.inr ⟨d0, hd0, Or.inr (Or.inr (Or.inl ⟨htd0, hEp⟩))⟩))
      | @wireBwd e hw _ =>
        injection huEq.symm with hEp hSt; have ⟨e0, he0, he0d, he0w, hsrc0⟩ := hS.dup_spine d0 hd0 htd0
        have := hS.wires_uniq_dst e hw e0 he0 (hEp.trans he0d.symm); subst this; rw [he0w, State.mapHomeo_id] at hSt; subst hSt; rw [fgOne_mul]
        rcases hsrc0 with ⟨l, hl, htl, hls⟩ | ⟨p, hp, htp, hps⟩
        · rw [hls]; exact MarkerSpine.upLam MarkerSpine.base hl htl he0 hls he0d he0w
        · rw [hps]; exact MarkerSpine.upDupP2 MarkerSpine.base hp htp he0 hps he0d he0w
      | lamFwd hn ht _ _ | appFwd hn ht _ _ _ => injection huEq.symm with hEp _; have := hNEq hn hd0 (PortEndpoint.node.inj hEp).1; subst this; rw [htd0] at ht; cases ht
      | lamBwd _ _ sl _ | appBwd _ _ sl _ _ | fanBwd _ _ sl _ => injection huEq.symm with hEp _; cases sl <;> exact PortSlot.noConfusion (PortEndpoint.node.inj hEp).2
      | @fanFwd nd hn _ sl st' =>
        injection huEq.symm with hEp hSt; have := hNEq hn hd0 (PortEndpoint.node.inj hEp).1; subst this
        have hle : st'.t ≤ PosRat.one := by have := congrArg State.t hSt; rw [State.liftState_t] at this; rw [this, ht0]; exact PosRat.le_refl _
        have hS1 : (State.liftState nd.fanPt sl st').S PosRat.one = sl :: st'.S PosRat.one := by rw [hFanPt1 nd hd0, State.liftState_of_le hle]; change (if PosRat.one = PosRat.one then sl :: st'.S PosRat.one else st'.S PosRat.one) = sl :: st'.S PosRat.one; rw [if_pos rfl]
        rw [hSt, hS0] at hS1; cases hS1
    | @upLam d l e0 st hmP hl htl he0 hsrc0 hdst0 hw0 =>
      generalize huEq : (PortEndpoint.node l.id .p1, st) = u0 at he; cases he with
      | @wireFwd e hw _ => injection huEq.symm with hEp hSt; subst hSt; have := hS.wires_uniq_src e hw e0 he0 (hEp.trans hsrc0.symm); subst this; rw [hdst0, hw0, State.mapHomeo_id, fgOne_mul]; exact hmP
      | wireBwd hw _ => injection huEq.symm with hEp _; exact False.elim (isSrcPort_not_isDstPort hS.wf ⟨l, hl, Or.inl ⟨htl, Or.inr hEp⟩⟩ (hS.wires_pol _ hw).2)
      | lamFwd _ _ _ _ | appFwd _ _ _ _ _ | fanFwd _ _ _ _ => injection huEq.symm with hEp _; exact PortSlot.noConfusion (PortEndpoint.node.inj hEp).2
      | @lamBwd _ _ _ _ st' => injection huEq.symm with _ hSt; have hgt := PosRat.one_lt_addNat_one st'.t; change PosRat.one < st'.shiftUp.t at hgt; rw [hSt, hms_t] at hgt; exact False.elim (PosRat.lt_irrefl _ hgt)
      | appBwd hn ht _ _ _ => injection huEq.symm with hEp _; have := hNEq hn hl (PortEndpoint.node.inj hEp).1; subst this; rw [htl] at ht; cases ht
      | fanBwd hn ht _ _ => injection huEq.symm with hEp _; have := hNEq hn hl (PortEndpoint.node.inj hEp).1; subst this; rw [htl] at ht; rcases ht with h | h <;> cases h
    | @upDupP2 d p e0 st hmP hp htp he0 hsrc0 hdst0 hw0 =>
      generalize huEq : (PortEndpoint.node p.id .p2, st) = u0 at he; cases he with
      | @wireFwd e hw _ => injection huEq.symm with hEp hSt; subst hSt; have := hS.wires_uniq_src e hw e0 he0 (hEp.trans hsrc0.symm); subst this; rw [hdst0, hw0, State.mapHomeo_id, fgOne_mul]; exact hmP
      | wireBwd hw _ => injection huEq.symm with hEp _; exact False.elim (isSrcPort_not_isDstPort hS.wf ⟨p, hp, Or.inr (Or.inr ⟨htp, Or.inr hEp⟩)⟩ (hS.wires_pol _ hw).2)
      | lamFwd _ _ _ _ | appFwd _ _ _ _ _ | fanFwd _ _ _ _ => injection huEq.symm with hEp _; exact PortSlot.noConfusion (PortEndpoint.node.inj hEp).2
      | lamBwd hn ht _ _ | appBwd hn ht _ _ _ => injection huEq.symm with hEp _; have := hNEq hn hp (PortEndpoint.node.inj hEp).1; subst this; rw [htp] at ht; cases ht
      | @fanBwd nd hn _ sl st' =>
        injection huEq.symm with hEp hSt; subst hSt; have := hNEq hn hp (PortEndpoint.node.inj hEp).1; subst this
        cases sl with
        | false => exact PortSlot.noConfusion (PortEndpoint.node.inj hEp).2
        | true =>
          have hle : st'.t ≤ PosRat.one := hms_t ▸ PosRat.le_refl _
          have hlf : liftFactor nd.key nd.fanPt true st' = fgOne := by unfold liftFactor; rw [hFanPt1 nd hp, hms_t, if_neg (PosRat.lt_irrefl _)]
          rw [hlf, fgInv_one, fgOne_mul, hFanPt1 nd hp, State.liftState_of_le hle]
          exact MarkerSpine.upDupP0 hle (MarkerSpine.upDupP2 hmP hp htp he0 hsrc0 hdst0 hw0) hp htp
    | @upDupP0 p st hple hmP hp htp =>
      generalize huEq : (PortEndpoint.node p.id .p0, State.pushBit PosRat.one st hple true) = u0 at he; cases he with
      | wireFwd hw _ => injection huEq.symm with hEp _; exact False.elim (isSrcPort_not_isDstPort hS.wf (hS.wires_pol _ hw).1 (Or.inr ⟨p, hp, Or.inr (Or.inr (Or.inl ⟨htp, hEp⟩))⟩))
      | @wireBwd e hw _ =>
        injection huEq.symm with hEp hSt; have ⟨e0, he0, he0d, he0w, hsrc0⟩ := hS.dup_spine p hp htp
        have := hS.wires_uniq_dst e hw e0 he0 (hEp.trans he0d.symm); subst this; rw [he0w, State.mapHomeo_id] at hSt; rw [hSt, fgOne_mul]
        rcases hsrc0 with ⟨l, hl, htl, hls⟩ | ⟨gp, hgp, htgp, hgps⟩
        · rw [hls]; exact MarkerSpine.upLam (MarkerSpine.upDupP0 hple hmP hp htp) hl htl he0 hls he0d he0w
        · rw [hgps]; exact MarkerSpine.upDupP2 (MarkerSpine.upDupP0 hple hmP hp htp) hgp htgp he0 hgps he0d he0w
      | lamFwd hn ht _ _ | appFwd hn ht _ _ _ => injection huEq.symm with hEp _; have := hNEq hn hp (PortEndpoint.node.inj hEp).1; subst this; rw [htp] at ht; cases ht
      | lamBwd _ _ sl _ | appBwd _ _ sl _ _ | fanBwd _ _ sl _ => injection huEq.symm with hEp _; cases sl <;> exact PortSlot.noConfusion (PortEndpoint.node.inj hEp).2
      | @fanFwd nd hn _ sl st' =>
        injection huEq.symm with hEp hSt; have := hNEq hn hp (PortEndpoint.node.inj hEp).1; subst this
        have ht' : st'.t = PosRat.one := (by have := congrArg State.t hSt; rwa [State.liftState_t] at this : st'.t = _).trans hms_t
        have hle' : st'.t ≤ PosRat.one := ht' ▸ PosRat.le_refl _
        rw [hFanPt1 nd hp, State.liftState_of_le hle'] at hSt; have ⟨hsl, hst⟩ := State.pushBit_inj hSt; subst hsl; subst hst
        have hlf : liftFactor nd.key nd.fanPt true st' = fgOne := by unfold liftFactor; rw [hFanPt1 nd hp, ht', if_neg (PosRat.lt_irrefl _)]
        rw [hlf, fgOne_mul]; exact hmP
  have hVS_info : ∀ {eE : OpWire} {stE : State}, IsVarSpinePort net.nodes eE.src → stE.t ≤ PosRat.one →
      ∀ {v g}, VarSpineReach net eE stE v g → v.2.t ≤ PosRat.one ∧ (IsVarSpinePort net.nodes v.1 ∨ ∃ d ∈ net.nodes, d.tag = .negTag .dupNeg ∧ v.1 = .node d.id .p0) := by
    intro eE stE hP htE v g hv; induction hv with
    | start => exact ⟨htE, Or.inl hP⟩ | upDupP0 hp _ hd htd _ => exact ⟨hp, Or.inr ⟨_, hd, htd, rfl⟩⟩ | upDupWire _ _ _ _ _ _ hvp ih => exact ⟨ih.1, Or.inl hvp⟩
  have hVS_step : ∀ {eE : OpWire} {stE : State}, eE ∈ net.wires → IsVarSpinePort net.nodes eE.src → stE.t ≤ PosRat.one →
      ∀ {u v g h}, VarSpineReach net eE stE u g → UnfoldEdge net u v h →
        VarSpineReach net eE stE v (fgMul h g) ∨ (v = (eE.dst, stE.mapHomeo eE.weight) ∧ fgMul h g = fgOne) := by
    intro eE stE heE hPol htE u v g h hv he
    have hvt := (hVS_info hPol htE hv).1
    have hVP_notDst : ∀ {ep}, IsVarSpinePort net.nodes ep → ¬ IsDstPort net.nodes ep := fun ⟨nd, hnd, hc⟩ hd =>
      isSrcPort_not_isDstPort hS.wf ⟨nd, hnd, hc.elim (fun ⟨ht, heq⟩ => Or.inl ⟨ht, Or.inr heq⟩) (fun ⟨ht, h12⟩ => Or.inr (Or.inr ⟨ht, h12⟩))⟩ hd
    have hVP_notP0 : ∀ {ep nid}, IsVarSpinePort net.nodes ep → ep ≠ .node nid .p0 := fun ⟨_, _, hc⟩ heq => by
      rcases hc with ⟨_, h⟩ | ⟨_, h | h⟩ <;> exact PortSlot.noConfusion (PortEndpoint.node.inj (heq.symm.trans h)).2
    cases hv with
    | start =>
      generalize huEq : (eE.src, stE) = u0 at he; cases he with
      | @wireFwd e hw _ => injection huEq.symm with hEp hSt; subst hSt; have := hS.wires_uniq_src e hw eE heE hEp; subst this; exact Or.inr ⟨rfl, fgOne_mul fgOne⟩
      | wireBwd hw _ => injection huEq.symm with hEp _; exact False.elim (hVP_notDst (hEp ▸ hPol) (hS.wires_pol _ hw).2)
      | lamFwd _ _ _ _ | appFwd _ _ _ _ _ | fanFwd _ _ _ _ => injection huEq.symm with hEp _; exact False.elim (hVP_notP0 hPol hEp.symm)
      | @lamBwd _ _ _ _ st' => injection huEq.symm with _ hSt; exact False.elim ((PosRat.lt_iff_not_le.mp (show PosRat.one < st'.shiftUp.t from PosRat.one_lt_addNat_one st'.t)) (hSt ▸ htE))
      | appBwd _ _ _ _ hg => injection huEq.symm with _ hSt; exact False.elim ((PosRat.lt_iff_not_le.mp hg) (hSt ▸ htE))
      | @fanBwd nd hn ht sl st' =>
        injection huEq.symm with hEp hSt; subst hSt
        rw [hFanPt1 nd hn, State.liftState_of_le htE]
        exact Or.inl (VarSpineReach.upDupP0 htE (by rw [hEp]; exact VarSpineReach.start) hn (ht.resolve_left (hNoDP nd hn)))
    | @upDupP0 d sl st hple g0 hvP hd htd =>
      generalize huEq : (PortEndpoint.node d.id .p0, State.pushBit PosRat.one st hple sl) = u0 at he; cases he with
      | wireFwd hw _ => injection huEq.symm with hEp _; exact False.elim (isSrcPort_not_isDstPort hS.wf (hS.wires_pol _ hw).1 (Or.inr ⟨d, hd, Or.inr (Or.inr (Or.inl ⟨htd, hEp⟩))⟩))
      | @wireBwd e hw _ =>
        injection huEq.symm with hEp hSt; have ⟨e0, he0, he0d, he0w, hsrc0⟩ := hS.dup_spine d hd htd
        have heq := hS.wires_uniq_dst e hw e0 he0 (hEp.trans he0d.symm); rw [heq, he0w, State.mapHomeo_id] at hSt; rw [hSt, heq, fgOne_mul]
        have hvp : IsVarSpinePort net.nodes e0.src := hsrc0.elim (fun ⟨l, hl, htl, hls⟩ => ⟨l, hl, Or.inl ⟨htl, hls⟩⟩) (fun ⟨p, hp, htp, hps⟩ => ⟨p, hp, Or.inr ⟨htp, Or.inr hps⟩⟩)
        exact Or.inl (VarSpineReach.upDupWire (VarSpineReach.upDupP0 hple hvP hd htd) hd htd he0 he0d he0w hvp)
      | lamFwd hn ht _ _ | appFwd hn ht _ _ _ => injection huEq.symm with hEp _; have := hNEq hn hd (PortEndpoint.node.inj hEp).1; subst this; rw [htd] at ht; cases ht
      | lamBwd _ _ sl' _ | appBwd _ _ sl' _ _ | fanBwd _ _ sl' _ => injection huEq.symm with hEp _; cases sl' <;> exact PortSlot.noConfusion (PortEndpoint.node.inj hEp).2
      | @fanFwd nd hn _ sl' st' =>
        injection huEq.symm with hEp hSt; have := hNEq hn hd (PortEndpoint.node.inj hEp).1; subst this
        have hle' : st'.t ≤ PosRat.one := (by have := congrArg State.t hSt; rwa [State.liftState_t] at this : st'.t = st.t) ▸ hple
        rw [hFanPt1 nd hd, State.liftState_of_le hle'] at hSt; have ⟨hsl, hst⟩ := State.pushBit_inj hSt; subst hsl; subst hst
        rw [hFanPt1 nd hd, ← fgMul_assoc, fgMul_inv, fgOne_mul]; exact Or.inl hvP
    | @upDupWire d e0 st g0 hvP hd htd he0 he0d he0w hvp =>
      generalize huEq : (e0.src, st) = u0 at he; cases he with
      | @wireFwd e hw _ => injection huEq.symm with hEp hSt; subst hSt; have := hS.wires_uniq_src e hw e0 he0 hEp; subst this; rw [he0d, he0w, State.mapHomeo_id, fgOne_mul]; exact Or.inl hvP
      | wireBwd hw _ => injection huEq.symm with hEp _; exact False.elim (hVP_notDst (hEp ▸ hvp) (hS.wires_pol _ hw).2)
      | lamFwd _ _ _ _ | appFwd _ _ _ _ _ | fanFwd _ _ _ _ => injection huEq.symm with hEp _; exact False.elim (hVP_notP0 hvp hEp.symm)
      | @lamBwd _ _ _ _ st' => injection huEq.symm with _ hSt; exact False.elim ((PosRat.lt_iff_not_le.mp (show PosRat.one < st'.shiftUp.t from PosRat.one_lt_addNat_one st'.t)) (hSt ▸ hvt))
      | appBwd _ _ _ _ hg => injection huEq.symm with _ hSt; exact False.elim ((PosRat.lt_iff_not_le.mp hg) (hSt ▸ hvt))
      | @fanBwd nd hn ht sl st' =>
        injection huEq.symm with hEp hSt; subst hSt; rw [hFanPt1 nd hn, State.liftState_of_le hvt]
        exact Or.inl (VarSpineReach.upDupP0 hvt (by rw [hEp]; exact VarSpineReach.upDupWire hvP hd htd he0 he0d he0w hvp) hn (ht.resolve_left (hNoDP nd hn)))
  have hFreeNoNode : ∀ {ep st v h}, UnfoldFree net (ep, st) → UnfoldEdge net (ep, st) v h →
      ∃ e ∈ net.wires, e.dst = ep ∧ v = (e.src, st.mapHomeo e.weight.inv) ∧ h = fgOne := by
    intro ep st v h ⟨hle, nd, hnd, hc⟩ he
    have hDst : IsDstPort net.nodes ep := by rcases hc with ⟨ht, rfl | rfl⟩ | ⟨ht, rfl⟩; exact Or.inr ⟨nd, hnd, Or.inr (Or.inl ⟨ht, Or.inl rfl⟩)⟩; exact Or.inr ⟨nd, hnd, Or.inr (Or.inl ⟨ht, Or.inr rfl⟩)⟩; exact Or.inr ⟨nd, hnd, Or.inl ⟨ht, rfl⟩⟩
    generalize huEq : (ep, st) = u0 at he; cases he with
    | wireFwd hw _ => injection huEq.symm with hEp _; exact False.elim (isSrcPort_not_isDstPort hS.wf (hS.wires_pol _ hw).1 (hEp ▸ hDst))
    | @wireBwd e hw _ => injection huEq.symm with hEp hSt; subst hSt; exact ⟨e, hw, hEp, by rw [State.mapHomeo_inv_cancel], rfl⟩
    | @lamBwd _ _ _ _ st' =>
      injection huEq.symm with _ hSt; rw [← hSt] at hle
      exact False.elim ((PosRat.lt_iff_not_le.mp (show PosRat.one < st'.shiftUp.t from PosRat.one_lt_addNat_one st'.t)) hle)
    | appFwd _ _ _ _ hg | appBwd _ _ _ _ hg => injection huEq.symm with _ hSt; exact False.elim ((PosRat.lt_iff_not_le.mp hg) (hSt ▸ hle))
    | lamFwd hn ht _ _ =>
      injection huEq.symm with hEp _; rcases hc with ⟨ht', h | h⟩ | ⟨_, h⟩
      · have := hNEq hn hnd (PortEndpoint.node.inj (hEp.trans h)).1; subst this; rw [ht] at ht'; cases ht'
      · exact PortSlot.noConfusion (PortEndpoint.node.inj (hEp.trans h)).2
      · exact PortSlot.noConfusion (PortEndpoint.node.inj (hEp.trans h)).2
    | fanFwd hn ht _ _ =>
      injection huEq.symm with hEp _; rcases hc with ⟨ht', h | h⟩ | ⟨_, h⟩
      · have := hNEq hn hnd (PortEndpoint.node.inj (hEp.trans h)).1; subst this; rcases ht with h | h <;> (rw [h] at ht'; cases ht')
      · exact PortSlot.noConfusion (PortEndpoint.node.inj (hEp.trans h)).2
      · exact PortSlot.noConfusion (PortEndpoint.node.inj (hEp.trans h)).2
    | fanBwd hn ht sl _ =>
      injection huEq.symm with hEp _; rcases hc with ⟨ht', h | h⟩ | ⟨ht', h⟩
      · cases sl <;> exact PortSlot.noConfusion (PortEndpoint.node.inj (hEp.trans h)).2
      · have := hNEq hn hnd (PortEndpoint.node.inj (hEp.trans h)).1; subst this; rcases ht with h | h <;> (rw [h] at ht'; cases ht')
      · have := hNEq hn hnd (PortEndpoint.node.inj (hEp.trans h)).1; subst this; rcases ht with h | h <;> (rw [h] at ht'; cases ht')
  have hFreeUF : ∀ {u v : UnfoldVert} {g : FG (Nat × Bool)}, UnfoldFree net u → UnfoldFree net v → Walk (UnfoldEdge net) u v g → u = v ∧ g = fgOne := by
    intro ⟨ep0, st0⟩ v g hfu hfv hw
    have hNotFVS : ∀ {x}, (IsVarSpinePort net.nodes x.1 ∨ ∃ d ∈ net.nodes, d.tag = .negTag .dupNeg ∧ x.1 = .node d.id .p0) → ¬ UnfoldFree net x := fun hvp ⟨_, nd, hnd, hc⟩ => by
      rcases hvp with ⟨n1, hn1, ⟨t1, h1⟩ | ⟨t1, h1 | h1⟩⟩ | ⟨n1, hn1, t1, h1⟩ <;> rcases hc with ⟨t2, h2 | h2⟩ | ⟨t2, h2⟩ <;>
      (rw [h2] at h1; have ⟨hi, hsl⟩ := PortEndpoint.node.inj h1; first | exact PortSlot.noConfusion hsl | (have := hNEq hnd hn1 hi; subst this; rw [t1] at t2; cases t2))
    have hVSCase : ∀ {e0}, e0 ∈ net.wires → e0.dst = ep0 → IsVarSpinePort net.nodes e0.src → (ep0, st0) = v ∧ g = fgOne := fun {e0} he0 he0d hPol => by
      have ⟨k0, hk0w, _⟩ := hS.wire_genx e0 he0
      have hleE : (st0.mapHomeo e0.weight.inv).t ≤ PosRat.one := by change e0.weight.bwd st0.t ≤ PosRat.one; rw [hk0w]; exact iterGenx_bwd_le_one_of_le_one k0 hfu.1
      let P : UnfoldVert → FG (Nat × Bool) → Prop := fun x gx => (x = (ep0, st0) ∧ gx = fgOne) ∨ VarSpineReach net e0 (st0.mapHomeo e0.weight.inv) x gx
      have hP := walk_of_closed_rel P (Or.inl ⟨rfl, rfl⟩) (fun u1 v1 g1 h1 hp he => by
        rcases hp with ⟨rfl, rfl⟩ | hvs
        · have ⟨e', he', he'd, hv1, hh1⟩ := hFreeNoNode hfu he; have := hS.wires_uniq_dst e' he' e0 he0 (he'd.trans he0d.symm); subst this; subst hv1; subst hh1; rw [fgOne_mul]; exact Or.inr VarSpineReach.start
        · exact (hVS_step he0 hPol hleE hvs he).elim Or.inr (fun ⟨hv1, hg1⟩ => Or.inl ⟨by rwa [he0d, State.mapHomeo_cancel_inv] at hv1, hg1⟩)) hw
      exact hP.elim (fun ⟨heq, hg1⟩ => ⟨heq.symm, hg1⟩) (fun hvs => False.elim (hNotFVS (hVS_info hPol hleE hvs).2 hfv))
    cases hFind : net.wires.find? (fun e0 => decide (e0.dst = ep0)) with
    | some e0 =>
      have he0 : e0 ∈ net.wires := List.mem_of_find?_eq_some hFind
      have he0d : e0.dst = ep0 := of_decide_eq_true (List.find?_some (p := fun e0 : OpWire => decide (e0.dst = ep0)) hFind)
      rcases (hS.wires_pol e0 he0).1 with ⟨srcNd, hsrcNd, hsrcC⟩
      rcases hsrcC with ⟨htLam, hsrcP0 | hsrcP1⟩ | ⟨htApp, hsrcP2⟩ | ⟨htDup, hsrcP1 | hsrcP2⟩
      · -- Case D: e0.src = srcNd.p0 (`lam` node)
        let D0 := nodeDepth srcNd.id; let hi := lamEnd srcNd.id
        have ⟨hLoHi, _⟩ := hS.lam_end_bounds srcNd hsrcNd htLam
        have ⟨_, he0w⟩ := hS.lam_p0_outside srcNd hsrcNd htLam e0 he0 hsrcP0
        have hDepSub : ∀ {nd : KeyedOpNode} (_ : nd ∈ net.nodes) (sl : PortSlot), srcNd.id ≤ nd.id → nd.id < hi →
            D0 ≤ epDepth isLam nodeDepth (.node nd.id sl) ∧ (PortEndpoint.node nd.id sl ≠ .node srcNd.id .p0 → D0 + 1 ≤ epDepth isLam nodeDepth (.node nd.id sl)) := by
          intro nd hnd sl hlo hhi
          by_cases heq : nd.id = srcNd.id
          · have hndEq := hNEq hnd hsrcNd heq; subst nd
            cases sl with
            | p0 => dsimp only [epDepth, D0]; exact ⟨Nat.le_refl _, fun h => False.elim (h rfl)⟩
            | p1 | p2 => dsimp only [epDepth, D0]; simp only [(hS.isLam_ok srcNd hsrcNd).mpr htLam, ↓reduceIte]; exact ⟨by omega, fun _ => by omega⟩
          · have hsd := hS.lam_sub_depth srcNd hsrcNd htLam nd hnd (Nat.lt_of_le_of_ne hlo (Ne.symm heq)) hhi
            have hleEp : nodeDepth nd.id ≤ epDepth isLam nodeDepth (.node nd.id sl) := by
              cases sl with | p0 => exact Nat.le_refl _ | p1 | p2 => dsimp only [epDepth]; split <;> omega
            exact ⟨by omega, fun _ => by omega⟩
        have hNdS : ∀ {e}, e ∈ net.wires → ∀ {nid sl}, e.src = .node nid sl → ∃ nd ∈ net.nodes, nd.id = nid := fun {e} heW {nid sl} hs => by
          rcases (hS.wires_pol _ heW).1 with ⟨nd, hnd, ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h | h⟩⟩ <;> (rw [hs] at h; exact ⟨nd, hnd, (PortEndpoint.node.inj h).1.symm⟩)
        have hNdD : ∀ {e}, e ∈ net.wires → ∀ {nid sl}, e.dst = .node nid sl → ∃ nd ∈ net.nodes, nd.id = nid := fun {e} heW {nid sl} hd => by
          rcases (hS.wires_pol _ heW).2 with h | ⟨nd, hnd, ⟨_, h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩⟩
          · rw [hd] at h; cases h
          all_goals (rw [hd] at h; exact ⟨nd, hnd, (PortEndpoint.node.inj h).1.symm⟩)
        have hGe1 : ∀ {n : Nat}, 1 ≤ n → PosRat.one < (st0.shiftUpIter n).t := fun {n} hn => by
          rw [State.shiftUpIter_t]; cases n with | zero => omega | succ m => exact PosRat.one_lt_addNat_succ m st0.t
        let P : UnfoldVert → FG (Nat × Bool) → Prop := fun x gx =>
          (x = (ep0, st0) ∧ gx = fgOne) ∨
          (∃ nd ∈ net.nodes, ∃ sl, srcNd.id ≤ nd.id ∧ nd.id < hi ∧ x = (.node nd.id sl, st0.shiftUpIter (epDepth isLam nodeDepth (.node nd.id sl) - D0)) ∧ gx = fgOne) ∨
          (∃ e ∈ net.wires, ¬ epInRange srcNd.id hi e.src ∧ epInRange srcNd.id hi e.dst ∧ VarSpineReach net e ((st0.shiftUpIter (epDepth isLam nodeDepth e.dst - D0)).mapHomeo e.weight.inv) x gx)
        have hP := walk_of_closed_rel P (Or.inl ⟨rfl, rfl⟩) (fun u1 v1 g1 h1 hp he => by
          rcases hp with ⟨rfl, rfl⟩ | ⟨nd, hnd, sl, hlo, hhi, rfl, rfl⟩ | ⟨e, heW, hOutS, hInD, hvs⟩
          · have ⟨e', he', he'd, hv1, hh1⟩ := hFreeNoNode hfu he; have := hS.wires_uniq_dst e' he' e0 he0 (he'd.trans he0d.symm)
            subst this; subst hv1; subst hh1; rw [hsrcP0, he0w, show PosHomeo.id.inv = PosHomeo.id from rfl, State.mapHomeo_id, fgOne_mul]
            exact Or.inr (Or.inl ⟨srcNd, hsrcNd, .p0, Nat.le_refl _, hLoHi, by dsimp only [epDepth, D0]; rw [Nat.sub_self]; rfl, rfl⟩)
          · have hD_ge := (hDepSub hnd sl hlo hhi).1
            generalize huEq : (PortEndpoint.node nd.id sl, st0.shiftUpIter (epDepth isLam nodeDepth (.node nd.id sl) - D0)) = u0 at he; cases he with
            | @wireFwd e heW _ =>
              injection huEq.symm with hEp hSt; subst hSt; rw [fgOne_mul]
              by_cases hInD : epInRange srcNd.id hi e.dst
              · have h1d : 1 ≤ epDepth isLam nodeDepth (.node nd.id sl) - D0 := by have := (hDepSub hnd sl hlo hhi).2 (fun h => (hS.lam_p0_outside srcNd hsrcNd htLam e heW (hEp.trans h)).1 hInD); omega
                have ⟨k, hkw, hkdep⟩ := hS.wire_genx e heW
                have hmap : (st0.shiftUpIter (epDepth isLam nodeDepth (.node nd.id sl) - D0)).mapHomeo e.weight = st0.shiftUpIter (epDepth isLam nodeDepth e.dst - D0) := by
                  rw [hkw, State.mapHomeo_iterGenx_of_ge_one k (PosRat.le_of_lt (hGe1 h1d)), ← State.shiftUpIter_add]; congr 1; rw [hkdep, hEp]; omega
                cases hed : e.dst with | root => rw [hed] at hInD; cases hInD | sock _ => rw [hed] at hInD; cases hInD | node nid2 sl2 =>
                  rw [hed] at hInD; have ⟨nd2, hnd2, hid2⟩ := hNdD heW hed; subst hid2; exact Or.inr (Or.inl ⟨nd2, hnd2, sl2, hInD.1, hInD.2, by rw [hmap, hed], rfl⟩)
              · have ⟨hsp0, hwId⟩ := hS.lam_wire_exit srcNd hsrcNd htLam e heW (hEp.symm ▸ ⟨hlo, hhi⟩) hInD
                have := hS.wires_uniq_src e heW e0 he0 (hsp0.trans hsrcP0.symm); subst this
                have hndEq := hNEq hnd hsrcNd (PortEndpoint.node.inj (hEp.symm.trans hsp0)).1; have hsl0 := (PortEndpoint.node.inj (hEp.symm.trans hsp0)).2; subst hndEq; subst hsl0
                exact Or.inl ⟨by rw [he0d, hwId, State.mapHomeo_id]; dsimp only [epDepth, D0]; rw [Nat.sub_self]; rfl, rfl⟩
            | @wireBwd e heW st' =>
              injection huEq.symm with hEp hSt; rw [fgOne_mul]
              by_cases hInS : epInRange srcNd.id hi e.src
              · cases hes : e.src with | root => rw [hes] at hInS; cases hInS | sock _ => rw [hes] at hInS; cases hInS | node nid1 sl1 =>
                  rw [hes] at hInS; have ⟨nd1, hnd1, hid1⟩ := hNdS heW hes; subst hid1
                  have h1d : 1 ≤ epDepth isLam nodeDepth (.node nd1.id sl1) - D0 := by have := (hDepSub hnd1 sl1 hInS.1 hInS.2).2 (fun h => (hS.lam_p0_outside srcNd hsrcNd htLam e heW (hes.trans h)).1 (hEp.symm ▸ ⟨hlo, hhi⟩)); omega
                  have ⟨k, hkw, hkdep⟩ := hS.wire_genx e heW
                  have hmap : (st0.shiftUpIter (epDepth isLam nodeDepth (.node nd1.id sl1) - D0)).mapHomeo e.weight = st0.shiftUpIter (epDepth isLam nodeDepth (.node nd.id sl) - D0) := by
                    rw [hkw, State.mapHomeo_iterGenx_of_ge_one k (PosRat.le_of_lt (hGe1 h1d)), ← State.shiftUpIter_add]; congr 1; rw [← hEp, hkdep, hes]; omega
                  have hst'Eq : st' = st0.shiftUpIter (epDepth isLam nodeDepth (.node nd1.id sl1) - D0) := by
                    have hc := congrArg (fun s => s.mapHomeo e.weight.inv) (hSt.trans hmap.symm); dsimp only at hc; rw [State.mapHomeo_inv_cancel, State.mapHomeo_inv_cancel] at hc; exact hc
                  exact Or.inr (Or.inl ⟨nd1, hnd1, sl1, hInS.1, hInS.2, by rw [hst'Eq], rfl⟩)
              · have hst'Eq : st' = (st0.shiftUpIter (epDepth isLam nodeDepth e.dst - D0)).mapHomeo e.weight.inv := by
                  have hc := congrArg (fun s => s.mapHomeo e.weight.inv) (hEp.symm ▸ hSt); dsimp only at hc; rwa [State.mapHomeo_inv_cancel] at hc
                exact Or.inr (Or.inr ⟨e, heW, hInS, hEp.symm ▸ ⟨hlo, hhi⟩, by rw [hst'Eq]; exact VarSpineReach.start⟩)
            | @lamFwd nd' hnd' ht' b _ =>
              injection huEq.symm with hEp hSt; subst hSt; rw [fgOne_mul]
              have := hNEq hnd' hnd (PortEndpoint.node.inj hEp).1; have hsl0 := (PortEndpoint.node.inj hEp).2; subst nd'; subst hsl0
              have hdepEq : epDepth isLam nodeDepth (.node nd.id (slotPort b)) - D0 = (epDepth isLam nodeDepth (.node nd.id .p0) - D0) + 1 := by
                cases b <;> (dsimp only [slotPort, epDepth]; simp only [(hS.isLam_ok nd hnd).mpr ht', ↓reduceIte]; dsimp only [epDepth] at hD_ge; omega)
              exact Or.inr (Or.inl ⟨nd, hnd, slotPort b, hlo, hhi, by rw [hdepEq]; rfl, rfl⟩)
            | @lamBwd nd' hnd' ht' b st' =>
              injection huEq.symm with hEp hSt; rw [fgOne_mul]
              have := hNEq hnd' hnd (PortEndpoint.node.inj hEp).1; have hslb := (PortEndpoint.node.inj hEp).2; subst nd'; subst hslb
              have hD0p0 := (hDepSub hnd .p0 hlo hhi).1; dsimp only [epDepth] at hD0p0
              have hdepEq : epDepth isLam nodeDepth (.node nd.id (slotPort b)) - D0 = (nodeDepth nd.id - D0) + 1 := by
                cases b <;> (dsimp only [slotPort, epDepth]; simp only [(hS.isLam_ok nd hnd).mpr ht', ↓reduceIte]; omega)
              have hsu : st'.shiftUp = (st0.shiftUpIter (nodeDepth nd.id - D0)).shiftUp := by rw [hSt, hdepEq]; rfl
              have hst'Eq : st' = st0.shiftUpIter (nodeDepth nd.id - D0) :=
                calc st' = st'.shiftUp.shiftDown (PosRat.one_lt_addNat_one _) := (State.shiftDown_shiftUp st').symm
                  _ = (st0.shiftUpIter (nodeDepth nd.id - D0)).shiftUp.shiftDown (PosRat.one_lt_addNat_one _) := by congr 1
                  _ = st0.shiftUpIter (nodeDepth nd.id - D0) := State.shiftDown_shiftUp _
              exact Or.inr (Or.inl ⟨nd, hnd, .p0, hlo, hhi, by rw [hst'Eq]; rfl, rfl⟩)
            | @appFwd nd' hnd' ht' b _ _ =>
              injection huEq.symm with hEp hSt; subst hSt; rw [fgOne_mul]; have := hNEq hnd' hnd (PortEndpoint.node.inj hEp).1; have hsl0 := (PortEndpoint.node.inj hEp).2; subst nd'; subst hsl0
              have hnotL : isLam nd.id = false := by cases h : isLam nd.id; rfl; have := (hS.isLam_ok nd hnd).mp h; rw [ht'] at this; cases this
              have hdep : epDepth isLam nodeDepth (.node nd.id (slotPort b)) = epDepth isLam nodeDepth (.node nd.id .p0) := by cases b <;> (dsimp only [slotPort, epDepth]; simp only [hnotL, Bool.false_eq_true, ↓reduceIte])
              exact Or.inr (Or.inl ⟨nd, hnd, slotPort b, hlo, hhi, by rw [hdep], rfl⟩)
            | @appBwd nd' hnd' ht' b _ _ =>
              injection huEq.symm with hEp hSt; subst hSt; rw [fgOne_mul]; have := hNEq hnd' hnd (PortEndpoint.node.inj hEp).1; have hslb := (PortEndpoint.node.inj hEp).2; subst nd'; subst hslb
              have hnotL : isLam nd.id = false := by cases h : isLam nd.id; rfl; have := (hS.isLam_ok nd hnd).mp h; rw [ht'] at this; cases this
              have hdep : epDepth isLam nodeDepth (.node nd.id .p0) = epDepth isLam nodeDepth (.node nd.id (slotPort b)) := by cases b <;> (dsimp only [slotPort, epDepth]; simp only [hnotL, Bool.false_eq_true, ↓reduceIte])
              exact Or.inr (Or.inl ⟨nd, hnd, .p0, hlo, hhi, by rw [hdep], rfl⟩)
            | @fanFwd nd' hnd' ht' b st' =>
              injection huEq.symm with hEp hSt; have := hNEq hnd' hnd (PortEndpoint.node.inj hEp).1; have hsl0 := (PortEndpoint.node.inj hEp).2; subst nd'; subst hsl0
              have htd := ht'.resolve_left (hNoDP nd hnd)
              have hgt1 := hGe1 (show 1 ≤ epDepth isLam nodeDepth (.node nd.id .p0) - D0 by have := (hDepSub hnd .p0 hlo hhi).2 (fun heq => by have := hNEq hnd hsrcNd (PortEndpoint.node.inj heq).1; subst this; rw [htLam] at htd; cases htd); omega)
              have hgt' : PosRat.one < st'.t := by have := congrArg State.t hSt; rw [State.liftState_t] at this; exact this.symm ▸ hgt1
              rw [hFanPt1 nd hnd, State.liftState_of_gt hgt'] at hSt
              have hlf : liftFactor nd.key nd.fanPt b st' = fgOne := by unfold liftFactor; rw [hFanPt1 nd hnd, if_neg (fun hc => PosRat.lt_irrefl _ (PosRat.lt_trans hc hgt'))]
              have hnotL : isLam nd.id = false := by cases h : isLam nd.id; rfl; have := (hS.isLam_ok nd hnd).mp h; rw [htd] at this; cases this
              have hdep : epDepth isLam nodeDepth (.node nd.id (slotPort b)) = epDepth isLam nodeDepth (.node nd.id .p0) := by cases b <;> (dsimp only [slotPort, epDepth]; simp only [hnotL, Bool.false_eq_true, ↓reduceIte])
              rw [hlf, fgOne_mul]; exact Or.inr (Or.inl ⟨nd, hnd, slotPort b, hlo, hhi, by rw [hSt, hdep], rfl⟩)
            | @fanBwd nd' hnd' ht' b st' =>
              injection huEq.symm with hEp hSt; subst hSt; have := hNEq hnd' hnd (PortEndpoint.node.inj hEp).1; have hslb := (PortEndpoint.node.inj hEp).2; subst nd'; subst hslb
              have htd := ht'.resolve_left (hNoDP nd hnd)
              have hgt1 := hGe1 (show 1 ≤ epDepth isLam nodeDepth (.node nd.id (slotPort b)) - D0 by have := (hDepSub hnd (slotPort b) hlo hhi).2 (fun heq => by have := hNEq hnd hsrcNd (PortEndpoint.node.inj heq).1; subst this; rw [htLam] at htd; cases htd); omega)
              have hlf : liftFactor nd.key nd.fanPt b (st0.shiftUpIter (epDepth isLam nodeDepth (.node nd.id (slotPort b)) - D0)) = fgOne := by unfold liftFactor; rw [hFanPt1 nd hnd, if_neg (fun hc => PosRat.lt_irrefl _ (PosRat.lt_trans hc hgt1))]
              have hnotL : isLam nd.id = false := by cases h : isLam nd.id; rfl; have := (hS.isLam_ok nd hnd).mp h; rw [htd] at this; cases this
              have hdep : epDepth isLam nodeDepth (.node nd.id .p0) = epDepth isLam nodeDepth (.node nd.id (slotPort b)) := by cases b <;> (dsimp only [slotPort, epDepth]; simp only [hnotL, Bool.false_eq_true, ↓reduceIte])
              rw [hlf, fgInv_one, fgOne_mul, hFanPt1 nd hnd, State.liftState_of_gt hgt1]; exact Or.inr (Or.inl ⟨nd, hnd, .p0, hlo, hhi, by rw [hdep], rfl⟩)
          · have ⟨hDepSrc, hPolSrc⟩ := hS.lam_wire_enter srcNd hsrcNd htLam e heW hOutS hInD
            have ⟨k, hkw, hkdep⟩ := hS.wire_genx e heW
            have hleE : ((st0.shiftUpIter (epDepth isLam nodeDepth e.dst - D0)).mapHomeo e.weight.inv).t ≤ PosRat.one := by
              change e.weight.bwd (st0.shiftUpIter _).t ≤ PosRat.one; rw [hkw, State.shiftUpIter_t]; exact iterGenx_bwd_addNat_le_one (by omega) hfu.1
            rcases hVS_step heW hPolSrc hleE hvs he with hStay | ⟨hv1, hg1⟩
            · exact Or.inr (Or.inr ⟨e, heW, hOutS, hInD, hStay⟩)
            · rw [State.mapHomeo_cancel_inv] at hv1; cases hed : e.dst with | root => rw [hed] at hInD; cases hInD | sock _ => rw [hed] at hInD; cases hInD | node nid2 sl2 =>
                rw [hed] at hInD hv1; have ⟨nd2, hnd2, hid2⟩ := hNdD heW hed; subst hid2; exact Or.inr (Or.inl ⟨nd2, hnd2, sl2, hInD.1, hInD.2, hv1, hg1⟩)) hw
        rcases hP with ⟨hvEq, hg1⟩ | ⟨nd, hnd, sl, hlo, hhi, hvEq, _⟩ | ⟨e, heW, hOutS, hInD, hvs⟩
        · exact ⟨hvEq.symm, hg1⟩
        · by_cases hp0 : PortEndpoint.node nd.id sl = .node srcNd.id .p0
          · have ⟨hi, hsl⟩ := PortEndpoint.node.inj hp0; subst hsl; have := hNEq hnd hsrcNd hi; subst this
            rcases hfv with ⟨_, nd', hnd', hc⟩; rw [hvEq] at hc; dsimp only at hc
            rcases hc with ⟨ht', h | h⟩ | ⟨_, h⟩
            · have := hNEq hnd' hsrcNd (PortEndpoint.node.inj h).1.symm; subst this; rw [htLam] at ht'; cases ht'
            · exact PortSlot.noConfusion (PortEndpoint.node.inj h).2
            · exact PortSlot.noConfusion (PortEndpoint.node.inj h).2
          · have h1d : 1 ≤ epDepth isLam nodeDepth (.node nd.id sl) - D0 := by have := (hDepSub hnd sl hlo hhi).2 hp0; omega
            exact False.elim ((PosRat.lt_iff_not_le.mp (hvEq ▸ hGe1 h1d)) hfv.1)
        · have ⟨hDepSrc, hPolSrc⟩ := hS.lam_wire_enter srcNd hsrcNd htLam e heW hOutS hInD
          have ⟨k, hkw, hkdep⟩ := hS.wire_genx e heW
          have hleE : ((st0.shiftUpIter (epDepth isLam nodeDepth e.dst - D0)).mapHomeo e.weight.inv).t ≤ PosRat.one := by
            change e.weight.bwd (st0.shiftUpIter _).t ≤ PosRat.one; rw [hkw, State.shiftUpIter_t]; exact iterGenx_bwd_addNat_le_one (by omega) hfu.1
          exact False.elim (hNotFVS (hVS_info hPolSrc hleE hvs).2 hfv)
      · exact hVSCase he0 he0d ⟨srcNd, hsrcNd, Or.inl ⟨htLam, hsrcP1⟩⟩
      · -- Case B: e0.src = srcNd.p2 (`app.p2`, dead end in 1 step!)
        have ⟨k0, hk0w, _⟩ := hS.wire_genx e0 he0
        let stApp := st0.mapHomeo e0.weight.inv
        have hleApp : stApp.t ≤ PosRat.one := by change e0.weight.bwd st0.t ≤ PosRat.one; rw [hk0w]; exact iterGenx_bwd_le_one_of_le_one k0 hfu.1
        let P : UnfoldVert → FG (Nat × Bool) → Prop := fun x gx => (x = (ep0, st0) ∨ x = (.node srcNd.id .p2, stApp)) ∧ gx = fgOne
        have hP := walk_of_closed_rel P ⟨Or.inl rfl, rfl⟩ (fun u1 v1 g1 h1 ⟨hp, hg1⟩ he => by
          subst hg1; rcases hp with rfl | rfl
          · have ⟨e', he', he'd, hv1, hh1⟩ := hFreeNoNode hfu he; have := hS.wires_uniq_dst e' he' e0 he0 (he'd.trans he0d.symm); subst this; subst hv1; subst hh1; rw [hsrcP2, fgOne_mul]; exact ⟨Or.inr rfl, rfl⟩
          · generalize huEq : (PortEndpoint.node srcNd.id .p2, stApp) = u0 at he; cases he with
            | @wireFwd e heW _ => injection huEq.symm with hEp hSt; subst hSt; have := hS.wires_uniq_src e heW e0 he0 (hEp.trans hsrcP2.symm); subst this; rw [he0d, State.mapHomeo_cancel_inv, fgOne_mul]; exact ⟨Or.inl rfl, rfl⟩
            | wireBwd heW _ => injection huEq.symm with hEp _; exact False.elim (isSrcPort_not_isDstPort hS.wf ⟨srcNd, hsrcNd, Or.inr (Or.inl ⟨htApp, hEp⟩)⟩ (hS.wires_pol _ heW).2)
            | lamFwd _ _ _ _ | appFwd _ _ _ _ _ | fanFwd _ _ _ _ => injection huEq.symm with hEp _; exact PortSlot.noConfusion (PortEndpoint.node.inj hEp).2
            | lamBwd hn ht _ _ => injection huEq.symm with hEp _; have := hNEq hn hsrcNd (PortEndpoint.node.inj hEp).1; subst this; rw [htApp] at ht; cases ht
            | appBwd _ _ _ _ hg => injection huEq.symm with _ hSt; exact False.elim ((PosRat.lt_iff_not_le.mp hg) (hSt ▸ hleApp))
            | fanBwd hn ht _ _ => injection huEq.symm with hEp _; have := hNEq hn hsrcNd (PortEndpoint.node.inj hEp).1; subst this; rw [htApp] at ht; rcases ht with h | h <;> cases h) hw
        rcases hP with ⟨hvEq | hvEq, hg1⟩
        · exact ⟨hvEq.symm, hg1⟩
        · rcases hfv with ⟨_, nd', hnd', hc⟩; rw [hvEq] at hc; dsimp only at hc
          rcases hc with ⟨_, h | h⟩ | ⟨ht', h⟩ <;> first | exact PortSlot.noConfusion (PortEndpoint.node.inj h).2 | (have := hNEq hnd' hsrcNd (PortEndpoint.node.inj h).1.symm; subst this; rw [htApp] at ht'; cases ht')
      · exact hVSCase he0 he0d ⟨srcNd, hsrcNd, Or.inr ⟨htDup, Or.inl hsrcP1⟩⟩
      · exact hVSCase he0 he0d ⟨srcNd, hsrcNd, Or.inr ⟨htDup, Or.inr hsrcP2⟩⟩
    | none =>
      have hP := walk_of_closed_rel (fun x gx => x = (ep0, st0) ∧ gx = fgOne) ⟨rfl, rfl⟩
        (fun _ _ _ _ ⟨hu1, _⟩ he => by
          subst hu1; have ⟨e', he', he'd, _, _⟩ := hFreeNoNode hfu he
          have hF := List.find?_eq_none.mp hFind e' he'
          rw [decide_eq_true he'd] at hF; exact False.elim (hF rfl)) hw
      exact ⟨hP.1.symm, hP.2⟩
  refine ⟨fun u v g k hfu ⟨d0, hd0, htd0', hv1, hvt, hvS, _⟩ hw => ?_, fun _ _ _ h1 h2 hw => (hFreeUF h1 h2 hw).1, fun _ _ h1 hw => (hFreeUF h1 h1 hw).2,
          fun u v g ku kv ⟨d0, hd0, htd0', hu1, hut, huS, hku⟩ ⟨d1, hd1, htd1', hv1, hvt, hvS, hkv⟩ hw => ?_⟩
  · have htd0 := htd0'.resolve_left (hNoDP d0 hd0); have ht0 := hvt.trans (hFanPt1 d0 hd0); have hS0 : v.2.S PosRat.one = [] := (hFanPt1 d0 hd0) ▸ hvS
    have hw' := Walk.symm (unfoldEdge_symm net) hw; rw [show v = (.node d0.id .p0, v.2) from Prod.ext hv1 rfl] at hw'
    have hms := walk_of_closed_rel (MarkerSpine net d0 v.2) MarkerSpine.base (fun _ _ _ _ hm he => hMS_closed hd0 htd0 ht0 hS0 hm he) hw'
    rcases hfu with ⟨_, nd, hnd, hc⟩
    rcases (hMS_info hd0 htd0 ht0 hms).2.2 with hbase | ⟨l, hl, htl, h1⟩ | ⟨p, hp, htp, h1⟩ | ⟨p, hp, htp, h1, _⟩
    · have h1 := congrArg Prod.fst hbase; dsimp only at h1; rcases hc with ⟨ht, h | h⟩ | ⟨ht, h⟩ <;> (rw [h] at h1; have ⟨hi, hsl⟩ := PortEndpoint.node.inj h1; first | exact PortSlot.noConfusion hsl | (have := hNEq hnd hd0 hi; subst this; rw [ht] at htd0; cases htd0))
    · rcases hc with ⟨ht, h | h⟩ | ⟨ht, h⟩ <;> (rw [h] at h1; have ⟨hi, hsl⟩ := PortEndpoint.node.inj h1; first | exact PortSlot.noConfusion hsl | (have := hNEq hnd hl hi; subst this; rw [ht] at htl; cases htl))
    · rcases hc with ⟨ht, h | h⟩ | ⟨ht, h⟩ <;> (rw [h] at h1; have ⟨hi, hsl⟩ := PortEndpoint.node.inj h1; first | exact PortSlot.noConfusion hsl | (have := hNEq hnd hp hi; subst this; rw [ht] at htp; cases htp))
    · rcases hc with ⟨ht, h | h⟩ | ⟨ht, h⟩ <;> (rw [h] at h1; have ⟨hi, hsl⟩ := PortEndpoint.node.inj h1; first | exact PortSlot.noConfusion hsl | (have := hNEq hnd hp hi; subst this; rw [ht] at htp; cases htp))
  · have htd0 := htd0'.resolve_left (hNoDP d0 hd0); have ht0 := hut.trans (hFanPt1 d0 hd0)
    have hS0 : u.2.S PosRat.one = [] := (hFanPt1 d0 hd0) ▸ huS; have hS1 : v.2.S PosRat.one = [] := (hFanPt1 d1 hd1) ▸ hvS
    rw [show u = (.node d0.id .p0, u.2) from Prod.ext hu1 rfl] at hw
    have ⟨hg1, _, hcase⟩ := hMS_info hd0 htd0 ht0 (walk_of_closed_rel (MarkerSpine net d0 u.2) MarkerSpine.base (fun _ _ _ _ hm he => hMS_closed hd0 htd0 ht0 hS0 hm he) hw)
    rcases hcase with hbase | ⟨_, _, _, h1⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, _, hne⟩
    · have hp1 := congrArg Prod.fst hbase; dsimp only at hp1; rw [hv1] at hp1
      have := hNEq hd1 hd0 (PortEndpoint.node.inj hp1).1; subst this; rw [hg1, keyAct_one, hku, hkv]
    · rw [hv1] at h1; cases (PortEndpoint.node.inj h1).2
    · rw [hv1] at h1; cases (PortEndpoint.node.inj h1).2
    · exact False.elim (hne hS1)

private inductive NoDupDst : List PortEndpoint → Prop where | nil : NoDupDst [] | cons {x xs} : x ∉ xs → NoDupDst xs → NoDupDst (x :: xs)

private theorem noDupDst_append {xs ys : List PortEndpoint} (hx : NoDupDst xs) (hy : NoDupDst ys) (hdisj : ∀ a ∈ xs, a ∉ ys) : NoDupDst (xs ++ ys) := by
  induction hx with | nil => exact hy | cons hnx _ ih => exact NoDupDst.cons (fun hm => (List.mem_append.mp hm).elim hnx (hdisj _ (List.Mem.head _))) (ih fun a ha => hdisj a (List.Mem.tail _ ha))

private theorem noDupDst_filterMap {α β : Type} {f : α → Option β} {g : α → PortEndpoint} {h : β → PortEndpoint} {xs : List α}
    (hf : ∀ a b, f a = some b → g a = h b) (hnd : NoDupDst (xs.map g)) : NoDupDst ((xs.filterMap f).map h) := by
  induction xs with
  | nil => exact NoDupDst.nil
  | cons hd tl ih => cases hnd with | cons hnx htl =>
    simp only [List.filterMap_cons]; cases hfd : f hd with
    | none => exact ih htl
    | some b =>
      simp only [List.map_cons]; refine NoDupDst.cons (fun hm => ?_) (ih htl)
      rcases List.mem_map.mp hm with ⟨q, hq, hqe⟩; rcases List.mem_filterMap.mp hq with ⟨a, ha, hfa⟩
      exact hnx (List.mem_map.mpr ⟨a, ha, (hf a q hfa).trans (hqe.trans (hf hd b hfd).symm)⟩)

private theorem wireVarUsesKeyed_frame (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : KeyedCompileState) :
    let sub := wireVarUsesKeyed srcEp uses ⟨[], [], st.nextId, st.nextOrigin⟩
    wireVarUsesKeyed srcEp uses st = ⟨sub.nodes ++ st.nodes, sub.wires ++ st.wires, sub.nextId, sub.nextOrigin⟩ := by
  induction uses generalizing srcEp st with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨ep1, k1⟩; cases tl with
    | nil => rfl
    | cons _ _ =>
      unfold wireVarUsesKeyed; dsimp only [KeyedCompileState.addNode, KeyedCompileState.addWire]
      rw [ih _ ⟨⟨st.nextId, .negTag .dupNeg, st.nextOrigin, PosHomeo.id, initFanKey st.nextOrigin⟩ :: st.nodes,
                ⟨.node st.nextId .p1, ep1, iterateHomeo genx k1⟩ :: ⟨srcEp, .node st.nextId .p0, PosHomeo.id⟩ :: st.wires, _, _⟩,
          ih _ ⟨[⟨st.nextId, .negTag .dupNeg, st.nextOrigin, PosHomeo.id, initFanKey st.nextOrigin⟩],
                [⟨.node st.nextId .p1, ep1, iterateHomeo genx k1⟩, ⟨srcEp, .node st.nextId .p0, PosHomeo.id⟩], _, _⟩]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem compileKeyedRec_frame (t : UTLC) (st : KeyedCompileState) :
    let res := compileKeyedRec t ⟨[], [], st.nextId, st.nextOrigin⟩
    compileKeyedRec t st = (res.1, res.2.1, ⟨res.2.2.nodes ++ st.nodes, res.2.2.wires ++ st.wires, res.2.2.nextId, res.2.2.nextOrigin⟩) := by
  induction t generalizing st with
  | var _ => rfl
  | lam body ih =>
    unfold compileKeyedRec; simp only [KeyedCompileState.addNode, show ((0 : Nat) == 0) = true from rfl, ↓reduceIte]
    have hB1 := ih ⟨⟨st.nextId, .posTag .lam, 0, PosHomeo.id, initFanKey 0⟩ :: st.nodes, st.wires, st.nextId + 1, st.nextOrigin⟩
    have hB2 := ih ⟨[⟨st.nextId, .posTag .lam, 0, PosHomeo.id, initFanKey 0⟩], [], st.nextId + 1, st.nextOrigin⟩
    dsimp only at hB1 hB2; rw [hB1, hB2]; dsimp only
    cases (compileKeyedRec body ⟨[], [], st.nextId + 1, st.nextOrigin⟩).1 <;>
    (dsimp only [KeyedCompileState.addWire]
     rw [wireVarUsesKeyed_frame _ _ ⟨_ ++ _, _, _, _⟩, wireVarUsesKeyed_frame _ _ ⟨_ ++ _, _, _, _⟩]
     simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil])
  | app fn arg ihf iha =>
    unfold compileKeyedRec; simp only [KeyedCompileState.addNode, show ((0 : Nat) == 0) = true from rfl, ↓reduceIte]
    have hF1 := ihf ⟨⟨st.nextId, .negTag .app, 0, PosHomeo.id, initFanKey 0⟩ :: st.nodes, st.wires, st.nextId + 1, st.nextOrigin⟩
    have hF2 := ihf ⟨[⟨st.nextId, .negTag .app, 0, PosHomeo.id, initFanKey 0⟩], [], st.nextId + 1, st.nextOrigin⟩
    dsimp only at hF1 hF2; rw [hF1, hF2]; dsimp only
    have hA1 := iha ⟨(compileKeyedRec fn ⟨[], [], st.nextId + 1, st.nextOrigin⟩).2.2.nodes ++ (⟨st.nextId, .negTag .app, 0, PosHomeo.id, initFanKey 0⟩ :: st.nodes), (compileKeyedRec fn ⟨[], [], st.nextId + 1, st.nextOrigin⟩).2.2.wires ++ st.wires, (compileKeyedRec fn ⟨[], [], st.nextId + 1, st.nextOrigin⟩).2.2.nextId, (compileKeyedRec fn ⟨[], [], st.nextId + 1, st.nextOrigin⟩).2.2.nextOrigin⟩
    have hA2 := iha ⟨(compileKeyedRec fn ⟨[], [], st.nextId + 1, st.nextOrigin⟩).2.2.nodes ++ [⟨st.nextId, .negTag .app, 0, PosHomeo.id, initFanKey 0⟩], (compileKeyedRec fn ⟨[], [], st.nextId + 1, st.nextOrigin⟩).2.2.wires ++ [], (compileKeyedRec fn ⟨[], [], st.nextId + 1, st.nextOrigin⟩).2.2.nextId, (compileKeyedRec fn ⟨[], [], st.nextId + 1, st.nextOrigin⟩).2.2.nextOrigin⟩
    dsimp only at hA1 hA2; rw [hA1, hA2]; dsimp only
    cases (compileKeyedRec fn ⟨[], [], st.nextId + 1, st.nextOrigin⟩).1 <;>
    cases (compileKeyedRec arg ⟨[], [], (compileKeyedRec fn ⟨[], [], st.nextId + 1, st.nextOrigin⟩).2.2.nextId, (compileKeyedRec fn ⟨[], [], st.nextId + 1, st.nextOrigin⟩).2.2.nextOrigin⟩).1 <;>
    (dsimp only [KeyedCompileState.addWire]; simp only [List.append_assoc, List.cons_append, List.nil_append])

private theorem wireVarUsesKeyed_spec (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (id0 orig0 : Nat)
    (hSrcLt : epLt id0 srcEp) (hUsesLt : ∀ u ∈ uses, epLt id0 u.1) (hUsesNd : NoDupDst (uses.map Prod.fst)) :
    let sub := wireVarUsesKeyed srcEp uses ⟨[], [], id0, orig0⟩
    id0 ≤ sub.nextId ∧
    (∀ nd ∈ sub.nodes, id0 ≤ nd.id ∧ nd.id < sub.nextId ∧ nd.fanWire = PosHomeo.id ∧ (nd.tag = .negTag .dupNeg ∨ nd.tag = .negTag .eraNeg)) ∧
    (∀ a ∈ sub.nodes, ∀ b ∈ sub.nodes, a.id = b.id → a = b) ∧
    (∀ e ∈ sub.wires, (e.src = srcEp ∨ ∃ d ∈ sub.nodes, d.tag = .negTag .dupNeg ∧ (e.src = .node d.id .p1 ∨ e.src = .node d.id .p2)) ∧
      ((∃ k, (e.dst, k) ∈ uses ∧ e.weight = iterateHomeo genx k) ∨ (∃ nd ∈ sub.nodes, (nd.tag = .negTag .dupNeg ∨ nd.tag = .negTag .eraNeg) ∧ e.dst = .node nd.id .p0 ∧ e.weight = PosHomeo.id))) ∧
    (∀ e1 ∈ sub.wires, ∀ e2 ∈ sub.wires, e1.src = e2.src → e1 = e2) ∧
    (∀ e1 ∈ sub.wires, ∀ e2 ∈ sub.wires, e1.dst = e2.dst → e1 = e2) ∧
    (∀ d ∈ sub.nodes, d.tag = .negTag .dupNeg → ∃ e ∈ sub.wires, e.dst = .node d.id .p0 ∧ e.weight = PosHomeo.id ∧ (e.src = srcEp ∨ ∃ p ∈ sub.nodes, p.tag = .negTag .dupNeg ∧ e.src = .node p.id .p2)) := by
  induction uses generalizing srcEp id0 orig0 with
  | nil =>
    unfold wireVarUsesKeyed; dsimp only [KeyedCompileState.addNode, KeyedCompileState.addWire]
    refine ⟨Nat.le_succ _, fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact ⟨Nat.le_refl _, Nat.lt_succ_self _, rfl, Or.inr rfl⟩,
      fun _ ha _ hb _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; rw [ha, hb],
      fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact ⟨Or.inl rfl, Or.inr ⟨_, List.Mem.head _, Or.inr rfl, rfl, rfl⟩⟩,
      fun _ h1 _ h2 _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2; rw [h1, h2],
      fun _ h1 _ h2 _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2; rw [h1, h2],
      fun _ h ht => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; cases ht⟩
  | cons hd tl ih =>
    rcases hd with ⟨ep1, k1⟩; cases tl with
    | nil =>
      unfold wireVarUsesKeyed; dsimp only [KeyedCompileState.addWire]
      exact ⟨Nat.le_refl _, fun _ h => (nomatch h), fun _ h _ _ _ => (nomatch h),
        fun _ h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; exact ⟨Or.inl rfl, Or.inl ⟨k1, List.Mem.head _, rfl⟩⟩,
        fun _ h1 _ h2 _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2; rw [h1, h2],
        fun _ h1 _ h2 _ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2; rw [h1, h2], fun _ h _ => (nomatch h)⟩
    | cons hd2 tl2 =>
      unfold wireVarUsesKeyed; dsimp only [KeyedCompileState.addNode, KeyedCompileState.addWire]
      let orig1 := if orig0 == 0 then orig0 else max orig0 (orig0 + 1)
      rw [wireVarUsesKeyed_frame (.node id0 .p2) (hd2 :: tl2) ⟨[⟨id0, .negTag .dupNeg, orig0, PosHomeo.id, initFanKey orig0⟩], [⟨.node id0 .p1, ep1, iterateHomeo genx k1⟩, ⟨srcEp, .node id0 .p0, PosHomeo.id⟩], id0 + 1, orig1⟩]; dsimp only
      cases hUsesNd with | cons hEp1NotIn hTlNd =>
      rcases ih (.node id0 .p2) (id0 + 1) orig1 (Nat.lt_succ_self id0) (fun u hu => epLt_mono (Nat.le_succ _) (hUsesLt u (List.Mem.tail _ hu))) hTlNd with ⟨hIdLe, hNd, hUniq, hW, hUSrc, hUDst, hDup⟩
      let d0 : KeyedOpNode := ⟨id0, .negTag .dupNeg, orig0, PosHomeo.id, initFanKey orig0⟩
      have hSrcNeGe : ∀ {nid sl}, id0 ≤ nid → srcEp ≠ .node nid sl := fun hle heq => by rw [heq] at hSrcLt; dsimp only [epLt] at hSrcLt; omega
      have hUseNeGe : ∀ {u}, u ∈ (ep1, k1) :: hd2 :: tl2 → ∀ {nid sl}, id0 ≤ nid → u.1 ≠ .node nid sl := fun {u} hu {nid sl} hle heq => by have := hUsesLt _ hu; rw [heq] at this; dsimp only [epLt] at this; omega
      refine ⟨Nat.le_trans (Nat.le_succ _) hIdLe,
        fun nd hnd => (List.mem_append.mp hnd).elim (fun h1 => let ⟨lo, hi, fw, t⟩ := hNd nd h1; ⟨Nat.le_trans (Nat.le_succ _) lo, hi, fw, t⟩)
          (fun h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; subst h2; exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hIdLe, rfl, Or.inl rfl⟩),
        fun a ha b hb heq => (by
          rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
          · exact hUniq a ha1 b hb1 heq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb2; subst hb2; have := (hNd a ha1).1; dsimp only at heq; exact False.elim (by omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2; subst ha2; have := (hNd b hb1).1; dsimp only at heq; exact False.elim (by omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha2 hb2; rw [ha2, hb2]),
        fun e he => (List.mem_append.mp he).elim
          (fun h1 => let ⟨hs, hd⟩ := hW e h1; ⟨hs.elim (fun h0 => Or.inr ⟨d0, List.mem_append.mpr (Or.inr (List.Mem.head _)), rfl, Or.inr h0⟩) (fun ⟨d, hdM, htd, hsl⟩ => Or.inr ⟨d, List.mem_append.mpr (Or.inl hdM), htd, hsl⟩),
            hd.elim (fun ⟨k, hkM, hkw⟩ => Or.inl ⟨k, List.Mem.tail _ hkM, hkw⟩) (fun ⟨nd, hndM, htd, hdp, hdw⟩ => Or.inr ⟨nd, List.mem_append.mpr (Or.inl hndM), htd, hdp, hdw⟩)⟩)
          (fun h2 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with rfl | rfl
                        · exact ⟨Or.inr ⟨d0, List.mem_append.mpr (Or.inr (List.Mem.head _)), rfl, Or.inl rfl⟩, Or.inl ⟨k1, List.Mem.head _, rfl⟩⟩
                        · exact ⟨Or.inl rfl, Or.inr ⟨d0, List.mem_append.mpr (Or.inr (List.Mem.head _)), Or.inl rfl, rfl, rfl⟩⟩),
        fun e1 h1 e2 h2 heq => ?_, fun e1 h1 e2 h2 heq => ?_,
        fun d hd htd => (List.mem_append.mp hd).elim
          (fun hd1 => let ⟨e, heM, hed, hew, hsrc⟩ := hDup d hd1 htd; ⟨e, List.mem_append.mpr (Or.inl heM), hed, hew, Or.inr (hsrc.elim (fun hs0 => ⟨d0, List.mem_append.mpr (Or.inr (List.Mem.head _)), rfl, hs0⟩) (fun ⟨p, hpM, htp, hps⟩ => ⟨p, List.mem_append.mpr (Or.inl hpM), htp, hps⟩))⟩)
          (fun hd2 => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd2; subst hd2; exact ⟨⟨srcEp, .node id0 .p0, PosHomeo.id⟩, List.mem_append.mpr (Or.inr (List.Mem.tail _ (List.Mem.head _))), rfl, rfl, Or.inl rfl⟩)⟩
      · have hNe2 : ∀ e ∈ (wireVarUsesKeyed (.node id0 .p2) (hd2 :: tl2) ⟨[], [], id0 + 1, orig1⟩).wires, e.src ≠ .node id0 .p1 ∧ e.src ≠ srcEp := fun e hm => by
          rcases (hW e hm).1 with h | ⟨d, hdM, _, h | h⟩
          · exact ⟨fun c => PortSlot.noConfusion (PortEndpoint.node.inj (h.symm.trans c)).2, fun c => hSrcNeGe (Nat.le_refl id0) (c.symm.trans h)⟩
          · have := (hNd d hdM).1; exact ⟨fun c => by rw [h] at c; have := (PortEndpoint.node.inj c).1; omega, fun c => hSrcNeGe (Nat.le_of_succ_le this) (c.symm.trans h)⟩
          · have := (hNd d hdM).1; exact ⟨fun c => by rw [h] at c; have := (PortEndpoint.node.inj c).1; omega, fun c => hSrcNeGe (Nat.le_of_succ_le this) (c.symm.trans h)⟩
        rcases List.mem_append.mp h1 with h1a | h1b <;> rcases List.mem_append.mp h2 with h2a | h2b
        · exact hUSrc e1 h1a e2 h2a heq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2b; rcases h2b with rfl | rfl; exact False.elim ((hNe2 e1 h1a).1 heq); exact False.elim ((hNe2 e1 h1a).2 heq)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1b; rcases h1b with rfl | rfl; exact False.elim ((hNe2 e2 h2a).1 heq.symm); exact False.elim ((hNe2 e2 h2a).2 heq.symm)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1b h2b; rcases h1b with rfl | rfl <;> rcases h2b with rfl | rfl <;> first | rfl | exact False.elim (hSrcNeGe (Nat.le_refl id0) heq) | exact False.elim (hSrcNeGe (Nat.le_refl id0) heq.symm)
      · have hNeD : ∀ e ∈ (wireVarUsesKeyed (.node id0 .p2) (hd2 :: tl2) ⟨[], [], id0 + 1, orig1⟩).wires, e.dst ≠ ep1 ∧ e.dst ≠ .node id0 .p0 := fun e hm => by
          rcases (hW e hm).2 with ⟨k, hkM, _⟩ | ⟨nd, hndM, _, hdp, _⟩
          · exact ⟨fun c => hEp1NotIn (List.mem_map.mpr ⟨(e.dst, k), hkM, c⟩), fun c => hUseNeGe (List.Mem.tail _ hkM) (Nat.le_refl id0) c⟩
          · have := (hNd nd hndM).1; exact ⟨fun c => hUseNeGe (List.Mem.head _) (Nat.le_of_succ_le this) (c.symm.trans hdp), fun c => by rw [hdp] at c; have := (PortEndpoint.node.inj c).1; omega⟩
        rcases List.mem_append.mp h1 with h1a | h1b <;> rcases List.mem_append.mp h2 with h2a | h2b
        · exact hUDst e1 h1a e2 h2a heq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2b; rcases h2b with rfl | rfl; exact False.elim ((hNeD e1 h1a).1 heq); exact False.elim ((hNeD e1 h1a).2 heq)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1b; rcases h1b with rfl | rfl; exact False.elim ((hNeD e2 h2a).1 heq.symm); exact False.elim ((hNeD e2 h2a).2 heq.symm)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1b h2b; rcases h1b with rfl | rfl <;> rcases h2b with rfl | rfl <;> first | rfl | exact False.elim (hUseNeGe (List.Mem.head _) (Nat.le_refl id0) heq) | exact False.elim (hUseNeGe (List.Mem.head _) (Nat.le_refl id0) heq.symm)

private theorem compileKeyedRec_initStruct (t : UTLC) :
    ∀ (D id0 orig0 : Nat), t.ClosedAt D →
    let res := compileKeyedRec t ⟨[], [], id0, orig0⟩
    let net : KeyedOpNet := ⟨res.2.2.nodes, res.2.2.wires, res.2.2.nextId, res.2.2.nextOrigin, 0⟩
    ∃ (isLam : Nat → Bool) (nodeDepth lamEnd : Nat → Nat),
      id0 ≤ res.2.2.nextId ∧ (∀ nd ∈ net.nodes, id0 ≤ nd.id ∧ D ≤ nodeDepth nd.id) ∧
      (∀ e ∈ net.wires, epInRange id0 net.nextId e.src ∧ epInRange id0 net.nextId e.dst) ∧ InitNetStruct net isLam nodeDepth lamEnd ∧
      (match res.1 with
       | .var i => i < D
       | .port ep => epInRange id0 net.nextId ep ∧ IsSrcPort net.nodes ep ∧
           epDepth isLam nodeDepth ep = D ∧ (∀ e ∈ net.wires, e.src ≠ ep) ∧
           (∀ l ∈ net.nodes, l.tag = .posTag .lam → epInRange l.id (lamEnd l.id) ep → ep = .node l.id .p0)) ∧
      NoDupDst (res.2.1.map (fun x => x.2.1)) ∧
      (∀ x ∈ res.2.1, x.1 < D ∧ epInRange id0 net.nextId x.2.1 ∧ IsDstPort net.nodes x.2.1 ∧ epDepth isLam nodeDepth x.2.1 = D + x.2.2 ∧ (∀ e ∈ net.wires, e.dst ≠ x.2.1)) := by
  induction t with
  | var _ =>
    intro D id0 orig0 hcl
    exact ⟨fun _ => false, fun _ => D, fun _ => id0, Nat.le_refl _, fun _ h => (nomatch h), fun _ h => (nomatch h),
      ⟨⟨fun _ h => (nomatch h), fun _ h _ _ _ => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩, fun _ h => (nomatch h), fun _ h => (nomatch h),
       fun _ h => (nomatch h), fun _ h _ _ _ => (nomatch h), fun _ h _ _ _ => (nomatch h), fun _ h => (nomatch h), fun _ h _ => (nomatch h),
       fun _ h _ => (nomatch h), fun _ h _ _ _ _ _ => (nomatch h), fun _ h _ _ _ _ _ => (nomatch h), fun _ h _ _ _ _ => (nomatch h), fun _ h _ _ _ _ _ => (nomatch h)⟩,
      hcl, NoDupDst.nil, fun _ h => (nomatch h)⟩
  | lam body ih =>
    intro D id0 orig0 hcl
    unfold compileKeyedRec; simp only [KeyedCompileState.addNode, show ((0 : Nat) == 0) = true from rfl, ↓reduceIte]
    have hFrB := compileKeyedRec_frame body ⟨[⟨id0, .posTag .lam, 0, PosHomeo.id, initFanKey 0⟩], [], id0 + 1, orig0⟩
    dsimp only at hFrB; rw [hFrB]; dsimp only; rw [List.append_nil]
    rcases ih (D + 1) (id0 + 1) orig0 hcl with ⟨isLamB, depthB, lamEndB, hIdB, hNdB, hWRB, hSB, hPlugB, hEnvNdB, hEnvB⟩
    let resB := compileKeyedRec body ⟨[], [], id0 + 1, orig0⟩
    let id2 := resB.2.2.nextId; let orig2 := resB.2.2.nextOrigin
    let lidNd : KeyedOpNode := ⟨id0, .posTag .lam, 0, PosHomeo.id, initFanKey 0⟩
    have hDepB3 : ∀ {ep}, epInRange (id0 + 1) id2 ep →
        epDepth (fun n => if n = id0 then true else isLamB n) (fun n => if n = id0 then D else depthB n) ep = epDepth isLamB depthB ep := fun {ep} hR => by
      cases ep with | root => cases hR | sock _ => cases hR | node nid sl =>
        dsimp only [epInRange] at hR; have hne : nid ≠ id0 := by omega
        cases sl <;> (dsimp only [epDepth]; simp only [hne, ↓reduceIte])
    have hStep3 :
        let (envWithBody, st3) := match resB.1 with
          | .port ep => (resB.2.1, KeyedCompileState.addWire ⟨resB.2.2.nodes ++ [lidNd], resB.2.2.wires, id2, orig2⟩ ep (.node id0 .p2) PosHomeo.id)
          | .var k => ((k, .node id0 .p2, 0) :: resB.2.1, ⟨resB.2.2.nodes ++ [lidNd], resB.2.2.wires, id2, orig2⟩)
        st3.nextId = id2 ∧ st3.nodes = resB.2.2.nodes ++ [lidNd] ∧ NoDupDst (envWithBody.map (fun x => x.2.1)) ∧
        (∀ x ∈ envWithBody, x.1 < D + 1 ∧ epInRange id0 id2 x.2.1 ∧ IsDstPort st3.nodes x.2.1 ∧
          epDepth (fun n => if n = id0 then true else isLamB n) (fun n => if n = id0 then D else depthB n) x.2.1 = (D + 1) + x.2.2 ∧ (∀ e ∈ st3.wires, e.dst ≠ x.2.1)) ∧
        (∀ e ∈ st3.wires, e ∈ resB.2.2.wires ∨ (∃ ep, resB.1 = .port ep ∧ e = ⟨ep, .node id0 .p2, PosHomeo.id⟩)) := by
      cases hp : resB.1 with
      | port ep =>
        rw [hp] at hPlugB; dsimp only at hPlugB ⊢
        refine ⟨rfl, rfl, hEnvNdB, fun x hx => ?_, fun e he => by cases he with | head => exact Or.inr ⟨ep, rfl, rfl⟩ | tail _ hm => exact Or.inl hm⟩
        have ⟨h1, hR, hD, hDep, hNoW⟩ := hEnvB x hx
        exact ⟨h1, epInRange_mono (Nat.le_succ _) (Nat.le_refl _) hR, hD.elim Or.inl (fun ⟨nd, hn, hc⟩ => Or.inr ⟨nd, List.mem_append.mpr (Or.inl hn), hc⟩),
          (hDepB3 hR).trans hDep, fun e he => by cases he with | head => exact (epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) hR).symm | tail _ hm => exact hNoW e hm⟩
      | var k =>
        rw [hp] at hPlugB; dsimp only at hPlugB ⊢
        refine ⟨rfl, rfl, NoDupDst.cons (fun hm => by rcases List.mem_map.mp hm with ⟨y, hy, hyE⟩; exact epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hEnvB y hy).2.1 hyE) hEnvNdB, fun x hx => ?_, fun _ h => Or.inl h⟩
        cases hx with
        | head => exact ⟨hPlugB, ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hIdB⟩, Or.inr ⟨lidNd, List.mem_append.mpr (Or.inr (List.Mem.head _)), Or.inl ⟨rfl, rfl⟩⟩,
            by dsimp only [epDepth]; simp only [↓reduceIte, Nat.add_zero], fun e he => epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hWRB e he).2⟩
        | tail _ hxB =>
          have ⟨h1, hR, hD, hDep, hNoW⟩ := hEnvB x hxB
          exact ⟨h1, epInRange_mono (Nat.le_succ _) (Nat.le_refl _) hR, hD.elim Or.inl (fun ⟨nd, hn, hc⟩ => Or.inr ⟨nd, List.mem_append.mpr (Or.inl hn), hc⟩), (hDepB3 hR).trans hDep, hNoW⟩
    dsimp only at hStep3
    generalize hE3 : (match resB.1 with
      | .port ep => (resB.2.1, KeyedCompileState.addWire ⟨resB.2.2.nodes ++ [lidNd], resB.2.2.wires, id2, orig2⟩ ep (.node id0 .p2) PosHomeo.id)
      | .var k => ((k, .node id0 .p2, 0) :: resB.2.1, ⟨resB.2.2.nodes ++ [lidNd], resB.2.2.wires, id2, orig2⟩)) = pair3 at hStep3 ⊢
    rcases pair3 with ⟨envWithBody, st3⟩; rcases hStep3 with ⟨hSt3Id, hSt3N, hEnv3Nd, hEnv3, hSt3W⟩
    let boundUses := envWithBody.filterMap (fun e => if e.1 == 0 then some (e.2.1, e.2.2) else none)
    rw [wireVarUsesKeyed_frame (.node id0 .p1) boundUses st3]; dsimp only; rw [hSt3Id]
    have hId0Lt2 : id0 < id2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self id0) hIdB
    have hBUOk : ∀ u ∈ boundUses, epInRange id0 id2 u.1 ∧ epLt id2 u.1 ∧ IsDstPort st3.nodes u.1 ∧
        epDepth (fun n => if n = id0 then true else isLamB n) (fun n => if n = id0 then D else depthB n) u.1 = (D + 1) + u.2 ∧ (∀ e ∈ st3.wires, e.dst ≠ u.1) := by
      intro u hu; rcases List.mem_filterMap.mp hu with ⟨x, hx, hfx⟩
      cases hx0 : (x.1 == 0) with | false => rw [hx0, if_neg (by decide)] at hfx; cases hfx | true =>
        rw [hx0, if_pos rfl] at hfx; injection hfx with hux; subst hux; have ⟨_, hR, hD, hDep, hNoW⟩ := hEnv3 x hx; exact ⟨hR, epInRange_lt hR, hD, hDep, hNoW⟩
    have hBNd : NoDupDst (boundUses.map Prod.fst) := noDupDst_filterMap (fun x b hfx => by cases hx0 : (x.1 == 0) with | false => rw [hx0, if_neg (by decide)] at hfx; cases hfx | true => rw [hx0, if_pos rfl] at hfx; injection hfx with h; exact (Prod.mk.inj h).1) hEnv3Nd
    rcases wireVarUsesKeyed_spec (.node id0 .p1) boundUses id2 st3.nextOrigin hId0Lt2 (fun u hu => (hBUOk u hu).2.1) hBNd with ⟨hId3, hNdW, hUniqW, hWW, hUSrcW, hUDstW, hDupW⟩
    let subW := wireVarUsesKeyed (.node id0 .p1) boundUses ⟨[], [], id2, st3.nextOrigin⟩
    let isLam' : Nat → Bool := fun n => if n = id0 then true else if n < id2 then isLamB n else false
    let depth' : Nat → Nat := fun n => if n = id0 then D else if n < id2 then depthB n else D + 1
    let lamEnd' : Nat → Nat := fun n => if n = id0 then subW.nextId else lamEndB n
    have hDepAB : ∀ {ep}, epInRange (id0 + 1) id2 ep → epDepth isLam' depth' ep = epDepth isLamB depthB ep := fun {ep} hR => by
      cases ep with | root => cases hR | sock _ => cases hR | node nid sl => dsimp only [epInRange] at hR; cases sl <;> (dsimp only [epDepth, isLam', depth']; simp only [show nid ≠ id0 by omega, hR.2, ↓reduceIte])
    have hDepA3 : ∀ {ep}, epInRange id0 id2 ep → epDepth isLam' depth' ep = epDepth (fun n => if n = id0 then true else isLamB n) (fun n => if n = id0 then D else depthB n) ep := fun {ep} hR => by
      cases ep with | root => cases hR | sock _ => cases hR | node nid sl =>
        dsimp only [epInRange] at hR; by_cases heq : nid = id0
        · subst heq; cases sl <;> (dsimp only [epDepth, isLam', depth']; simp only [↓reduceIte])
        · cases sl <;> (dsimp only [epDepth, isLam', depth']; simp only [heq, hR.2, ↓reduceIte])
    have hDepW : ∀ {nid sl}, id2 ≤ nid → epDepth isLam' depth' (.node nid sl) = D + 1 := fun {nid sl} hge => by
      cases sl <;> (dsimp only [epDepth, isLam', depth']; simp only [show nid ≠ id0 by omega, show ¬ nid < id2 by omega, ↓reduceIte, Bool.false_eq_true])
    have hAllNd : ∀ nd ∈ subW.nodes ++ st3.nodes, (nd ∈ subW.nodes ∧ id2 ≤ nd.id ∧ nd.id < subW.nextId) ∨ (nd ∈ resB.2.2.nodes ∧ id0 + 1 ≤ nd.id ∧ nd.id < id2) ∨ nd = lidNd := fun nd hnd =>
      (List.mem_append.mp hnd).elim (fun h1 => Or.inl ⟨h1, (hNdW nd h1).1, (hNdW nd h1).2.1⟩) (fun h2 => by
        rw [hSt3N] at h2; rcases List.mem_append.mp h2 with h2a | h2b
        · exact Or.inr (Or.inl ⟨h2a, (hNdB nd h2a).1, hSB.wf.nodes_lt nd h2a⟩)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2b; exact Or.inr (Or.inr h2b))
    have hInRW : ∀ e ∈ subW.wires ++ st3.wires, epInRange id0 subW.nextId e.src ∧ epInRange id0 subW.nextId e.dst := fun e he =>
      (List.mem_append.mp he).elim (fun h1 => let ⟨hs, hd⟩ := hWW e h1; ⟨hs.elim (fun h => h ▸ ⟨Nat.le_refl _, Nat.lt_of_lt_of_le hId0Lt2 hId3⟩)
          (fun ⟨d, hdM, _, h⟩ => by rcases h with h | h <;> exact h ▸ ⟨Nat.le_trans (Nat.le_of_lt hId0Lt2) (hNdW d hdM).1, (hNdW d hdM).2.1⟩),
        hd.elim (fun ⟨k, hkM, _⟩ => epInRange_mono (Nat.le_refl _) hId3 (hBUOk (e.dst, k) hkM).1)
          (fun ⟨nd, hndM, _, hdp, _⟩ => hdp ▸ ⟨Nat.le_trans (Nat.le_of_lt hId0Lt2) (hNdW nd hndM).1, (hNdW nd hndM).2.1⟩)⟩)
        (fun h2 => (hSt3W e h2).elim (fun hB => ⟨epInRange_mono (Nat.le_succ _) hId3 (hWRB e hB).1, epInRange_mono (Nat.le_succ _) hId3 (hWRB e hB).2⟩)
          (fun ⟨ep, hp, heq⟩ => by subst heq; rw [hp] at hPlugB; exact ⟨epInRange_mono (Nat.le_succ _) hId3 hPlugB.1, ⟨Nat.le_refl _, Nat.lt_of_lt_of_le hId0Lt2 hId3⟩⟩))
    have hWF' : KeyedNetWF ⟨subW.nodes ++ st3.nodes, subW.wires ++ st3.wires, subW.nextId, subW.nextOrigin, 0⟩ :=
      ⟨fun nd hn => (hAllNd nd hn).elim (fun h => h.2.2) (fun h => h.elim (fun h => Nat.lt_of_lt_of_le h.2.2 hId3) (fun h => by rw [h]; exact Nat.lt_of_lt_of_le hId0Lt2 hId3)),
       fun a ha b hb heq => (by rcases hAllNd a ha with ⟨haW, ha1, ha2⟩ | ⟨haB, ha1, ha2⟩ | rfl <;> rcases hAllNd b hb with ⟨hbW, hb1, hb2⟩ | ⟨hbB, hb1, hb2⟩ | rfl <;> first | exact hUniqW a haW b hbW heq | exact hSB.wf.nodes_unique a haB b hbB heq | rfl | ((try dsimp only [lidNd] at heq); exact False.elim (by omega))),
       fun e he => ⟨epInRange_noSock (hInRW e he).1, epInRange_noSock (hInRW e he).2⟩, fun e he => ⟨epInRange_lt (hInRW e he).1, epInRange_lt (hInRW e he).2⟩⟩
    refine ⟨isLam', depth', lamEnd', Nat.le_trans (Nat.le_of_lt hId0Lt2) hId3,
      fun nd hnd => (by
        rcases hAllNd nd hnd with ⟨_, hlo, _⟩ | ⟨hB, hlo, hhi⟩ | rfl
        · exact ⟨Nat.le_trans (Nat.le_of_lt hId0Lt2) hlo, by dsimp only [depth']; simp only [show nd.id ≠ id0 by omega, show ¬ nd.id < id2 by omega, ↓reduceIte]; omega⟩
        · exact ⟨Nat.le_of_succ_le hlo, by dsimp only [depth']; simp only [show nd.id ≠ id0 by omega, hhi, ↓reduceIte]; have := (hNdB nd hB).2; omega⟩
        · exact ⟨Nat.le_refl _, by dsimp only [lidNd, depth']; simp only [↓reduceIte]; exact Nat.le_refl _⟩),
      hInRW, ⟨hWF', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      noDupDst_filterMap (fun x b hfx => by cases hx0 : (x.1 == 0) with | true => rw [hx0, if_pos rfl] at hfx; cases hfx | false => rw [hx0, if_neg (by decide)] at hfx; injection hfx with h; rw [← h]) hEnv3Nd, ?_⟩
    · intro nd hnd; rcases hAllNd nd hnd with ⟨hW, hlo, _⟩ | ⟨hB, hlo, hhi⟩ | rfl
      · dsimp only [isLam']; simp only [show nd.id ≠ id0 by omega, show ¬ nd.id < id2 by omega, ↓reduceIte]
        exact ⟨fun h => (nomatch h), fun ht => by rcases (hNdW nd hW).2.2.2 with h | h <;> (rw [h] at ht; cases ht)⟩
      · dsimp only [isLam']; simp only [show nd.id ≠ id0 by omega, hhi, ↓reduceIte]; exact hSB.isLam_ok nd hB
      · dsimp only [lidNd, isLam']; simp only [↓reduceIte]
    · intro nd hnd; rcases hAllNd nd hnd with ⟨hW, _, _⟩ | ⟨hB, _, _⟩ | rfl
      · exact ⟨(hNdW nd hW).2.2.1, (hNdW nd hW).2.2.2.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))⟩
      · exact hSB.node_shape nd hB
      · exact ⟨rfl, Or.inl rfl⟩
    · intro e he; rcases List.mem_append.mp he with h1 | h2
      · have ⟨hs, hd⟩ := hWW e h1
        exact ⟨hs.elim (fun h => ⟨lidNd, List.mem_append.mpr (Or.inr (hSt3N ▸ List.mem_append.mpr (Or.inr (List.Mem.head _)))), Or.inl ⟨rfl, Or.inr h⟩⟩) (fun ⟨d, hdM, htd, hsl⟩ => ⟨d, List.mem_append.mpr (Or.inl hdM), Or.inr (Or.inr ⟨htd, hsl⟩)⟩),
          hd.elim (fun ⟨k, hkM, _⟩ => (hBUOk (e.dst, k) hkM).2.2.1.elim Or.inl (fun ⟨nd, hn, hc⟩ => Or.inr ⟨nd, List.mem_append.mpr (Or.inr hn), hc⟩))
            (fun ⟨nd, hn, htd, hdp, _⟩ => Or.inr ⟨nd, List.mem_append.mpr (Or.inl hn), htd.elim (fun h => Or.inr (Or.inr (Or.inl ⟨h, hdp⟩))) (fun h => Or.inr (Or.inr (Or.inr ⟨h, hdp⟩)))⟩)⟩
      · rcases hSt3W e h2 with hB | ⟨ep, hp, rfl⟩
        · have ⟨hs, hd⟩ := hSB.wires_pol e hB
          exact ⟨by rcases hs with ⟨nd, hn, hc⟩; exact ⟨nd, List.mem_append.mpr (Or.inr (hSt3N ▸ List.mem_append.mpr (Or.inl hn))), hc⟩,
                 hd.elim Or.inl (fun ⟨nd, hn, hc⟩ => Or.inr ⟨nd, List.mem_append.mpr (Or.inr (hSt3N ▸ List.mem_append.mpr (Or.inl hn))), hc⟩)⟩
        · rw [hp] at hPlugB; rcases hPlugB.2.1 with ⟨nd, hn, hc⟩
          exact ⟨⟨nd, List.mem_append.mpr (Or.inr (hSt3N ▸ List.mem_append.mpr (Or.inl hn))), hc⟩, Or.inr ⟨lidNd, List.mem_append.mpr (Or.inr (hSt3N ▸ List.mem_append.mpr (Or.inr (List.Mem.head _)))), Or.inl ⟨rfl, rfl⟩⟩⟩
    · intro e1 h1 e2 h2 heq
      have hOut : ∀ e ∈ subW.wires, ¬ epInRange (id0 + 1) id2 e.src := fun e he hR => by
        rcases (hWW e he).1 with h | ⟨d, hdM, _, h | h⟩
        · exact epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) hR h
        · exact epInRange_ne_node (Or.inr (hNdW d hdM).1) hR h
        · exact epInRange_ne_node (Or.inr (hNdW d hdM).1) hR h
      have hIn : ∀ e ∈ st3.wires, epInRange (id0 + 1) id2 e.src := fun e he => (hSt3W e he).elim (fun hB => (hWRB e hB).1) (fun ⟨_, hp, heq⟩ => by subst heq; rw [hp] at hPlugB; exact hPlugB.1)
      rcases List.mem_append.mp h1 with h1a | h1b <;> rcases List.mem_append.mp h2 with h2a | h2b
      · exact hUSrcW e1 h1a e2 h2a heq
      · exact False.elim (hOut e1 h1a (heq ▸ hIn e2 h2b))
      · exact False.elim (hOut e2 h2a (heq.symm ▸ hIn e1 h1b))
      · rcases hSt3W e1 h1b with h1B | ⟨_, hp1, rfl⟩ <;> rcases hSt3W e2 h2b with h2B | ⟨_, hp2, rfl⟩
        · exact hSB.wires_uniq_src e1 h1B e2 h2B heq
        · rw [hp2] at hPlugB; exact False.elim (hPlugB.2.2.2.1 e1 h1B heq)
        · rw [hp1] at hPlugB; exact False.elim (hPlugB.2.2.2.1 e2 h2B heq.symm)
        · rw [hp1] at hp2; injection hp2 with h; subst h; rfl
    · intro e1 h1 e2 h2 heq
      have hNot3 : ∀ e ∈ subW.wires, ∀ e' ∈ st3.wires, e.dst ≠ e'.dst := fun e he e' he' hEq => by
        rcases (hWW e he).2 with ⟨k, hkM, _⟩ | ⟨nd, hndM, _, hdp, _⟩
        · exact (hBUOk (e.dst, k) hkM).2.2.2.2 e' he' hEq.symm
        · rcases hSt3W e' he' with hB | ⟨_, _, rfl⟩
          · exact epInRange_ne_node (Or.inr (hNdW nd hndM).1) (hWRB e' hB).2 (hEq.symm.trans hdp)
          · rw [hdp] at hEq; have := (PortEndpoint.node.inj hEq).1; have := (hNdW nd hndM).1; omega
      rcases List.mem_append.mp h1 with h1a | h1b <;> rcases List.mem_append.mp h2 with h2a | h2b
      · exact hUDstW e1 h1a e2 h2a heq
      · exact False.elim (hNot3 e1 h1a e2 h2b heq)
      · exact False.elim (hNot3 e2 h2a e1 h1b heq.symm)
      · rcases hSt3W e1 h1b with h1B | ⟨_, hp1, rfl⟩ <;> rcases hSt3W e2 h2b with h2B | ⟨_, hp2, rfl⟩
        · exact hSB.wires_uniq_dst e1 h1B e2 h2B heq
        · exact False.elim (epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hWRB e1 h1B).2 heq)
        · exact False.elim (epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hWRB e2 h2B).2 heq.symm)
        · rw [hp1] at hp2; injection hp2 with h; subst h; rfl
    · intro e he; rcases List.mem_append.mp he with h1 | h2
      · have ⟨hs, hd⟩ := hWW e h1
        have hSD : epDepth isLam' depth' e.src = D + 1 := by
          rcases hs with h | ⟨d, hdM, _, h | h⟩
          · rw [h]; dsimp only [epDepth, isLam', depth']; simp only [↓reduceIte]
          · rw [h]; exact hDepW (hNdW d hdM).1
          · rw [h]; exact hDepW (hNdW d hdM).1
        rcases hd with ⟨k, hkM, hkw⟩ | ⟨nd, hndM, _, hdp, hdw⟩
        · have ⟨hR, _, _, hDep, _⟩ := hBUOk (e.dst, k) hkM; exact ⟨k, hkw, by rw [hDepA3 hR, hDep, hSD]⟩
        · exact ⟨0, hdw, by rw [hdp, hDepW (hNdW nd hndM).1, hSD, Nat.add_zero]⟩
      · rcases hSt3W e h2 with hB | ⟨ep, hp, rfl⟩
        · have ⟨k, hkw, hkd⟩ := hSB.wire_genx e hB; exact ⟨k, hkw, by rw [hDepAB (hWRB e hB).1, hDepAB (hWRB e hB).2, hkd]⟩
        · rw [hp] at hPlugB; exact ⟨0, rfl, by rw [hDepAB hPlugB.1, hPlugB.2.2.1, Nat.add_zero]; dsimp only [epDepth, isLam', depth']; simp only [↓reduceIte]⟩
    · intro d hd htd; rcases hAllNd d hd with ⟨hW, _, _⟩ | ⟨hB, _, _⟩ | rfl
      · have ⟨e, heM, hed, hew, hsrc⟩ := hDupW d hW htd
        exact ⟨e, List.mem_append.mpr (Or.inl heM), hed, hew, hsrc.elim (fun h => Or.inl ⟨lidNd, List.mem_append.mpr (Or.inr (hSt3N ▸ List.mem_append.mpr (Or.inr (List.Mem.head _)))), rfl, h⟩) (fun ⟨p, hpM, htp, hps⟩ => Or.inr ⟨p, List.mem_append.mpr (Or.inl hpM), htp, hps⟩)⟩
      · have ⟨e, heM, hed, hew, hsrc⟩ := hSB.dup_spine d hB htd
        exact ⟨e, List.mem_append.mpr (Or.inr (by cases hE : resB.1 with | port _ => rw [hE] at hE3; injection hE3 with _ h3; rw [← h3]; exact List.Mem.tail _ heM | var _ => rw [hE] at hE3; injection hE3 with _ h3; rw [← h3]; exact heM)), hed, hew,
          hsrc.elim (fun ⟨l, hl, htl, hls⟩ => Or.inl ⟨l, List.mem_append.mpr (Or.inr (hSt3N ▸ List.mem_append.mpr (Or.inl hl))), htl, hls⟩) (fun ⟨p, hp, htp, hps⟩ => Or.inr ⟨p, List.mem_append.mpr (Or.inr (hSt3N ▸ List.mem_append.mpr (Or.inl hp))), htp, hps⟩)⟩
      · cases htd
    · intro l hl htl; rcases hAllNd l hl with ⟨hW, _, _⟩ | ⟨hB, hlo, _⟩ | rfl
      · rcases (hNdW l hW).2.2.2 with h | h <;> (rw [h] at htl; cases htl)
      · have ⟨h1, h2⟩ := hSB.lam_end_bounds l hB htl; dsimp only [lamEnd']; rw [if_neg (by omega)]; exact ⟨h1, Nat.le_trans h2 hId3⟩
      · dsimp only [lidNd, lamEnd']; rw [if_pos rfl]; exact ⟨Nat.lt_of_lt_of_le hId0Lt2 hId3, Nat.le_refl _⟩
    · intro l hl htl nd hnd hgt hlt; rcases hAllNd l hl with ⟨hW, _, _⟩ | ⟨hB, hloL, hhiL⟩ | rfl
      · rcases (hNdW l hW).2.2.2 with h | h <;> (rw [h] at htl; cases htl)
      · have hneL : l.id ≠ id0 := by omega
        dsimp only [lamEnd'] at hlt; rw [if_neg hneL] at hlt; have hE2 : lamEndB l.id ≤ id2 := (hSB.lam_end_bounds l hB htl).2
        rcases hAllNd nd hnd with ⟨_, hloN, _⟩ | ⟨hBN, hloN, hhiN⟩ | rfl
        · exact False.elim (by omega)
        · dsimp only [depth']; simp only [hneL, hhiL, show nd.id ≠ id0 by omega, hhiN, ↓reduceIte]; exact hSB.lam_sub_depth l hB htl nd hBN hgt hlt
        · dsimp only [lidNd] at hgt; exact False.elim (by omega)
      · rcases hAllNd nd hnd with ⟨_, hloN, _⟩ | ⟨hBN, hloN, hhiN⟩ | rfl
        · dsimp only [lidNd, depth']; simp only [show nd.id ≠ id0 by omega, show ¬ nd.id < id2 by omega, ↓reduceIte]; exact Nat.le_refl _
        · dsimp only [lidNd, depth']; simp only [show nd.id ≠ id0 by omega, hhiN, ↓reduceIte]; exact (hNdB nd hBN).2
        · exact False.elim (Nat.lt_irrefl _ hgt)
    · intro l hl htl e he hInS hOutD; rcases hAllNd l hl with ⟨hW, _, _⟩ | ⟨hB, hloL, _⟩ | rfl
      · rcases (hNdW l hW).2.2.2 with h | h <;> (rw [h] at htl; cases htl)
      · have hneL : l.id ≠ id0 := by omega
        have hE2 : lamEndB l.id ≤ id2 := (hSB.lam_end_bounds l hB htl).2
        dsimp only [lamEnd'] at hInS hOutD; rw [if_neg hneL] at hInS hOutD
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hWW e h1).1 with h | ⟨d, hdM, _, h | h⟩
          · exact False.elim (epInRange_ne_node (Or.inl (by omega)) hInS h)
          · exact False.elim (epInRange_ne_node (Or.inr (Nat.le_trans hE2 (hNdW d hdM).1)) hInS h)
          · exact False.elim (epInRange_ne_node (Or.inr (Nat.le_trans hE2 (hNdW d hdM).1)) hInS h)
        · rcases hSt3W e h2 with hBe | ⟨ep, hp, rfl⟩
          · exact hSB.lam_wire_exit l hB htl e hBe hInS hOutD
          · rw [hp] at hPlugB; exact ⟨hPlugB.2.2.2.2 l hB htl hInS, rfl⟩
      · dsimp only [lidNd, lamEnd'] at hOutD; rw [if_pos rfl] at hOutD; exact False.elim (hOutD (hInRW e he).2)
    · intro l hl htl e he hsrc; rcases hAllNd l hl with ⟨hW, _, _⟩ | ⟨hB, hloL, _⟩ | rfl
      · rcases (hNdW l hW).2.2.2 with h | h <;> (rw [h] at htl; cases htl)
      · have hneL : l.id ≠ id0 := by omega
        dsimp only [lamEnd']; rw [if_neg hneL]
        rcases List.mem_append.mp he with h1 | h2
        · rcases (hWW e h1).1 with h | ⟨_, _, _, h | h⟩ <;> (rw [h] at hsrc; cases (PortEndpoint.node.inj hsrc).2)
        · rcases hSt3W e h2 with hBe | ⟨_, _, rfl⟩
          · exact hSB.lam_p0_outside l hB htl e hBe hsrc
          · exact ⟨fun hIn => epInRange_ne_node (Or.inl (by omega)) hIn rfl, rfl⟩
      · rcases List.mem_append.mp he with h1 | h2
        · rcases (hWW e h1).1 with h | ⟨_, _, _, h | h⟩ <;> (rw [h] at hsrc; cases (PortEndpoint.node.inj hsrc).2)
        · rcases hSt3W e h2 with hBe | ⟨ep, hp, rfl⟩
          · exact False.elim (epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hWRB e hBe).1 hsrc)
          · rw [hp] at hPlugB; exact False.elim (epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) hPlugB.1 hsrc)
    · intro l hl htl e he hOutS hInD; rcases hAllNd l hl with ⟨hW, _, _⟩ | ⟨hB, hloL, hhiL⟩ | rfl
      · rcases (hNdW l hW).2.2.2 with h | h <;> (rw [h] at htl; cases htl)
      · have hneL : l.id ≠ id0 := by omega
        dsimp only [lamEnd'] at hOutS hInD; rw [if_neg hneL] at hOutS hInD
        have hDL : depth' l.id = depthB l.id := by dsimp only [depth']; simp only [hneL, hhiL, ↓reduceIte]
        rcases List.mem_append.mp he with h1 | h2
        · have ⟨hs, _⟩ := hWW e h1
          have hSD : epDepth isLam' depth' e.src = D + 1 := by
            rcases hs with h | ⟨d, hdM, _, h | h⟩
            · rw [h]; dsimp only [epDepth, isLam', depth']; simp only [↓reduceIte]
            · rw [h]; exact hDepW (hNdW d hdM).1
            · rw [h]; exact hDepW (hNdW d hdM).1
          exact ⟨by rw [hSD, hDL]; exact (hNdB l hB).2, hs.elim (fun h => ⟨lidNd, List.mem_append.mpr (Or.inr (hSt3N ▸ List.mem_append.mpr (Or.inr (List.Mem.head _)))), Or.inl ⟨rfl, h⟩⟩) (fun ⟨d, hdM, htd, hsl⟩ => ⟨d, List.mem_append.mpr (Or.inl hdM), Or.inr ⟨htd, hsl⟩⟩)⟩
        · rcases hSt3W e h2 with hBe | ⟨_, _, rfl⟩
          · have ⟨hd, hvp⟩ := hSB.lam_wire_enter l hB htl e hBe hOutS hInD
            exact ⟨by rw [hDepAB (hWRB e hBe).1, hDL]; exact hd, by rcases hvp with ⟨nd, hn, hc⟩; exact ⟨nd, List.mem_append.mpr (Or.inr (hSt3N ▸ List.mem_append.mpr (Or.inl hn))), hc⟩⟩
          · exact False.elim (epInRange_ne_node (Or.inl (by omega)) hInD rfl)
      · dsimp only [lidNd, lamEnd'] at hOutS; rw [if_pos rfl] at hOutS; exact False.elim (hOutS (hInRW e he).1)
    · refine ⟨⟨Nat.le_refl _, Nat.lt_of_lt_of_le hId0Lt2 hId3⟩, ⟨lidNd, List.mem_append.mpr (Or.inr (hSt3N ▸ List.mem_append.mpr (Or.inr (List.Mem.head _)))), Or.inl ⟨rfl, Or.inl rfl⟩⟩,
        by dsimp only [epDepth, isLam', depth']; simp only [↓reduceIte], fun e he hsrc => ?_, fun l hl htl hIn => ?_⟩
      · rcases List.mem_append.mp he with h1 | h2
        · rcases (hWW e h1).1 with h | ⟨_, _, _, h | h⟩ <;> (rw [h] at hsrc; cases (PortEndpoint.node.inj hsrc).2)
        · rcases hSt3W e h2 with hBe | ⟨ep, hp, rfl⟩
          · exact epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hWRB e hBe).1 hsrc
          · rw [hp] at hPlugB; exact epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) hPlugB.1 hsrc
      · rcases hAllNd l hl with ⟨hW, _, _⟩ | ⟨_, hloL, _⟩ | rfl
        · rcases (hNdW l hW).2.2.2 with h | h <;> (rw [h] at htl; cases htl)
        · exact False.elim (epInRange_ne_node (Or.inl (by omega)) hIn rfl)
        · rfl
    · intro x hx; rcases List.mem_filterMap.mp hx with ⟨y, hy, hfy⟩
      cases hy0 : (y.1 == 0) with | true => rw [hy0, if_pos rfl] at hfy; cases hfy | false =>
      rw [hy0, if_neg (by decide)] at hfy; injection hfy with hxy; subst hxy
      have ⟨hylt, hyR, hyD, hyDep, hyNoW⟩ := hEnv3 y hy; have hyNe0 : y.1 ≠ 0 := fun h => by rw [h] at hy0; cases hy0
      refine ⟨by omega, epInRange_mono (Nat.le_refl _) hId3 hyR, hyD.elim Or.inl (fun ⟨nd, hn, hc⟩ => Or.inr ⟨nd, List.mem_append.mpr (Or.inr hn), hc⟩),
        by dsimp only; rw [hDepA3 hyR, hyDep]; omega, fun e he hdst => ?_⟩
      rcases List.mem_append.mp he with h1 | h2
      · rcases (hWW e h1).2 with ⟨k, hkM, _⟩ | ⟨nd, hndM, _, hdp, _⟩
        · rcases List.mem_filterMap.mp hkM with ⟨z, hz, hfz⟩
          cases hz0 : (z.1 == 0) with | false => rw [hz0, if_neg (by decide)] at hfz; cases hfz | true =>
          rw [hz0, if_pos rfl] at hfz; injection hfz with hze
          have hAbs : ∀ (ls : List (Nat × PortEndpoint × Nat)), NoDupDst (ls.map (fun q => q.2.1)) → ∀ a ∈ ls, ∀ b ∈ ls, a.2.1 = b.2.1 → a = b := by
            intro ls hnd; induction ls with | nil => intro _ h; cases h | cons hd tl ihL => cases hnd with | cons hnx htl =>
              intro a ha b hb hab; cases ha with
              | head => cases hb with | head => rfl | tail _ hbt => exact False.elim (hnx (List.mem_map.mpr ⟨b, hbt, hab.symm⟩))
              | tail _ hat => cases hb with | head => exact False.elim (hnx (List.mem_map.mpr ⟨a, hat, hab⟩)) | tail _ hbt => exact ihL htl a hat b hbt hab
          have := hAbs envWithBody hEnv3Nd y hy z hz (hdst.symm.trans (Prod.mk.inj hze).1.symm); subst this; rw [hz0] at hy0; cases hy0
        · exact epInRange_ne_node (Or.inr (hNdW nd hndM).1) hyR (hdst.symm.trans hdp)
      · exact hyNoW e h2 hdst
  | app fn arg ihf iha =>
    intro D id0 orig0 hcl
    unfold compileKeyedRec; simp only [KeyedCompileState.addNode, show ((0 : Nat) == 0) = true from rfl, ↓reduceIte]
    let aidNd : KeyedOpNode := ⟨id0, .negTag .app, 0, PosHomeo.id, initFanKey 0⟩
    have hFrF := compileKeyedRec_frame fn ⟨[aidNd], [], id0 + 1, orig0⟩; dsimp only at hFrF; rw [hFrF]; dsimp only
    let resF := compileKeyedRec fn ⟨[], [], id0 + 1, orig0⟩; let id2 := resF.2.2.nextId; let orig2 := resF.2.2.nextOrigin
    have hFrA := compileKeyedRec_frame arg ⟨resF.2.2.nodes ++ [aidNd], resF.2.2.wires ++ [], id2, orig2⟩
    dsimp only at hFrA; rw [hFrA]; dsimp only; rw [List.append_nil]
    let resA := compileKeyedRec arg ⟨[], [], id2, orig2⟩; let id3 := resA.2.2.nextId; let orig3 := resA.2.2.nextOrigin
    rcases ihf D (id0 + 1) orig0 hcl.1 with ⟨isLamF, depthF, lamEndF, hIdF, hNdF, hWRF, hSF, hPlugF, hEnvNdF, hEnvF⟩
    rcases iha D id2 orig2 hcl.2 with ⟨isLamA, depthA, lamEndA, hIdA, hNdA, hWRA, hSA, hPlugA, hEnvNdA, hEnvA⟩
    let nodesAll := resA.2.2.nodes ++ (resF.2.2.nodes ++ [aidNd]); let baseWires := resA.2.2.wires ++ resF.2.2.wires
    let isLam' : Nat → Bool := fun n => if n = id0 then false else if n < id2 then isLamF n else isLamA n
    let depth' : Nat → Nat := fun n => if n = id0 then D else if n < id2 then depthF n else depthA n
    let lamEnd' : Nat → Nat := fun n => if n < id2 then lamEndF n else lamEndA n
    have hId0Lt2 : id0 < id2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self id0) hIdF
    have hId0Lt3 : id0 < id3 := Nat.lt_of_lt_of_le hId0Lt2 hIdA
    have hDepF : ∀ {ep}, epInRange (id0 + 1) id2 ep → epDepth isLam' depth' ep = epDepth isLamF depthF ep := fun {ep} hR => by
      cases ep with | root => cases hR | sock _ => cases hR | node nid sl => dsimp only [epInRange] at hR; cases sl <;> (dsimp only [epDepth, isLam', depth']; simp only [show nid ≠ id0 by omega, hR.2, ↓reduceIte])
    have hDepA : ∀ {ep}, epInRange id2 id3 ep → epDepth isLam' depth' ep = epDepth isLamA depthA ep := fun {ep} hR => by
      cases ep with | root => cases hR | sock _ => cases hR | node nid sl => dsimp only [epInRange] at hR; cases sl <;> (dsimp only [epDepth, isLam', depth']; simp only [show nid ≠ id0 by omega, show ¬ nid < id2 by omega, ↓reduceIte])
    have hDepAid : ∀ sl, epDepth isLam' depth' (.node id0 sl) = D := fun sl => by cases sl <;> (dsimp only [epDepth, isLam', depth']; simp only [↓reduceIte, Bool.false_eq_true])
    have hAllNd : ∀ nd ∈ nodesAll, (nd ∈ resA.2.2.nodes ∧ id2 ≤ nd.id ∧ nd.id < id3) ∨ (nd ∈ resF.2.2.nodes ∧ id0 + 1 ≤ nd.id ∧ nd.id < id2) ∨ nd = aidNd := fun nd hn =>
      (List.mem_append.mp hn).elim (fun hA => Or.inl ⟨hA, (hNdA nd hA).1, hSA.wf.nodes_lt nd hA⟩)
        (fun hR => (List.mem_append.mp hR).elim (fun hF => Or.inr (Or.inl ⟨hF, (hNdF nd hF).1, hSF.wf.nodes_lt nd hF⟩))
          (fun hAid => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hAid; exact Or.inr (Or.inr hAid)))
    have hBuild :
        let (env1, st4) := match resF.1 with | .port ep => (resF.2.1, KeyedCompileState.addWire ⟨nodesAll, baseWires, id3, orig3⟩ ep (.node id0 .p0) PosHomeo.id) | .var k => ((k, .node id0 .p0, 0) :: resF.2.1, ⟨nodesAll, baseWires, id3, orig3⟩)
        let (env2, st5) := match resA.1 with | .port ep => (resA.2.1, st4.addWire ep (.node id0 .p1) PosHomeo.id) | .var k => ((k, .node id0 .p1, 0) :: resA.2.1, st4)
        st5.nodes = nodesAll ∧ st5.nextId = id3 ∧
        (∀ e ∈ st5.wires, e ∈ resA.2.2.wires ∨ e ∈ resF.2.2.wires ∨ (∃ ep, resF.1 = .port ep ∧ e = ⟨ep, .node id0 .p0, PosHomeo.id⟩) ∨ (∃ ep, resA.1 = .port ep ∧ e = ⟨ep, .node id0 .p1, PosHomeo.id⟩)) ∧
        (∀ e ∈ baseWires, e ∈ st5.wires) ∧ NoDupDst ((env1 ++ env2).map (fun x => x.2.1)) ∧
        (∀ x ∈ env1 ++ env2, x.1 < D ∧ epInRange id0 id3 x.2.1 ∧ IsDstPort nodesAll x.2.1 ∧ epDepth isLam' depth' x.2.1 = D + x.2.2 ∧ (∀ e ∈ st5.wires, e.dst ≠ x.2.1)) := by
      have hFNotP0 : PortEndpoint.node id0 .p0 ∉ resF.2.1.map (fun x => x.2.1) := fun hm => by rcases List.mem_map.mp hm with ⟨y, hy, hyE⟩; exact epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hEnvF y hy).2.1 hyE
      have hANotP1 : PortEndpoint.node id0 .p1 ∉ resA.2.1.map (fun x => x.2.1) := fun hm => by rcases List.mem_map.mp hm with ⟨y, hy, hyE⟩; exact epInRange_ne_node (Or.inl hId0Lt2) (hEnvA y hy).2.1 hyE
      have hFSub : ∀ x ∈ resF.2.1, x.1 < D ∧ epInRange id0 id3 x.2.1 ∧ IsDstPort nodesAll x.2.1 ∧ epDepth isLam' depth' x.2.1 = D + x.2.2 ∧ (∀ e ∈ baseWires, e.dst ≠ x.2.1) ∧ x.2.1 ≠ .node id0 .p0 ∧ x.2.1 ≠ .node id0 .p1 := fun x hx => by
        have ⟨h1, hR, hD, hDep, hNoW⟩ := hEnvF x hx
        exact ⟨h1, epInRange_mono (Nat.le_succ _) hIdA hR, hD.elim Or.inl (fun ⟨nd, hn, hc⟩ => Or.inr ⟨nd, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hn))), hc⟩), (hDepF hR).trans hDep,
          fun e he => (List.mem_append.mp he).elim (fun hA => (epInRange_disj (Nat.le_refl id2) hR (hWRA e hA).2).symm) (hNoW e), epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) hR, epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) hR⟩
      have hASub : ∀ x ∈ resA.2.1, x.1 < D ∧ epInRange id0 id3 x.2.1 ∧ IsDstPort nodesAll x.2.1 ∧ epDepth isLam' depth' x.2.1 = D + x.2.2 ∧ (∀ e ∈ baseWires, e.dst ≠ x.2.1) ∧ x.2.1 ≠ .node id0 .p0 ∧ x.2.1 ≠ .node id0 .p1 := fun x hx => by
        have ⟨h1, hR, hD, hDep, hNoW⟩ := hEnvA x hx
        exact ⟨h1, epInRange_mono (Nat.le_of_lt hId0Lt2) (Nat.le_refl _) hR, hD.elim Or.inl (fun ⟨nd, hn, hc⟩ => Or.inr ⟨nd, List.mem_append.mpr (Or.inl hn), hc⟩), (hDepA hR).trans hDep,
          fun e he => (List.mem_append.mp he).elim (hNoW e) (fun hF => epInRange_disj (Nat.le_refl id2) (hWRF e hF).2 hR), epInRange_ne_node (Or.inl hId0Lt2) hR, epInRange_ne_node (Or.inl hId0Lt2) hR⟩
      have hDisjFA : ∀ ep ∈ resF.2.1.map (fun x => x.2.1), ep ∉ resA.2.1.map (fun x => x.2.1) := fun ep hF hA => by
        rcases List.mem_map.mp hF with ⟨x, hx, rfl⟩; rcases List.mem_map.mp hA with ⟨y, hy, hyE⟩
        exact epInRange_disj (Nat.le_refl id2) (hEnvF x hx).2.1 (hEnvA y hy).2.1 hyE.symm
      have hPNotB : ∀ sl, ∀ e ∈ baseWires, e.dst ≠ .node id0 sl := fun sl e he =>
        (List.mem_append.mp he).elim (fun hA => epInRange_ne_node (Or.inl hId0Lt2) (hWRA e hA).2) (fun hF => epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hWRF e hF).2)
      cases hfp : resF.1 <;> cases hap : resA.1
      · refine ⟨rfl, rfl, fun e he => by cases he with | head => exact Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl⟩)) | tail _ he1 => cases he1 with | head => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl⟩)) | tail _ he2 => exact (List.mem_append.mp he2).elim Or.inl (fun h => Or.inr (Or.inl h)),
          fun _ h => List.Mem.tail _ (List.Mem.tail _ h), by rw [List.map_append]; exact noDupDst_append hEnvNdF hEnvNdA hDisjFA, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hF | hA
        · have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hFSub x hF; exact ⟨h1, h2, h3, h4, fun e he => by cases he with | head => exact h7.symm | tail _ h => cases h with | head => exact h6.symm | tail _ hb => exact h5 e hb⟩
        · have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hASub x hA; exact ⟨h1, h2, h3, h4, fun e he => by cases he with | head => exact h7.symm | tail _ h => cases h with | head => exact h6.symm | tail _ hb => exact h5 e hb⟩
      · rw [hap] at hPlugA
        refine ⟨rfl, rfl, fun e he => by cases he with | head => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl⟩)) | tail _ he2 => exact (List.mem_append.mp he2).elim Or.inl (fun h => Or.inr (Or.inl h)),
          fun _ h => List.Mem.tail _ h, by rw [List.map_append]; exact noDupDst_append hEnvNdF (NoDupDst.cons hANotP1 hEnvNdA) (fun ep hF hm => by cases hm with | head => rcases List.mem_map.mp hF with ⟨x, hx, hxE⟩; exact (hFSub x hx).2.2.2.2.2.2 hxE | tail _ hA => exact hDisjFA ep hF hA), fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hF | hA
        · have ⟨h1, h2, h3, h4, h5, h6, _⟩ := hFSub x hF; exact ⟨h1, h2, h3, h4, fun e he => by cases he with | head => exact h6.symm | tail _ hb => exact h5 e hb⟩
        · cases hA with
          | head => exact ⟨hPlugA, ⟨Nat.le_refl _, hId0Lt3⟩, Or.inr ⟨aidNd, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.Mem.head _)))), Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩, by rw [hDepAid, Nat.add_zero], fun e he => by cases he with | head => intro h; cases (PortEndpoint.node.inj h).2 | tail _ hb => exact hPNotB .p1 e hb⟩
          | tail _ hAt => have ⟨h1, h2, h3, h4, h5, h6, _⟩ := hASub x hAt; exact ⟨h1, h2, h3, h4, fun e he => by cases he with | head => exact h6.symm | tail _ hb => exact h5 e hb⟩
      · rw [hfp] at hPlugF
        refine ⟨rfl, rfl, fun e he => by cases he with | head => exact Or.inr (Or.inr (Or.inr ⟨_, rfl, rfl⟩)) | tail _ he2 => exact (List.mem_append.mp he2).elim Or.inl (fun h => Or.inr (Or.inl h)),
          fun _ h => List.Mem.tail _ h, by rw [List.map_append]; exact noDupDst_append (NoDupDst.cons hFNotP0 hEnvNdF) hEnvNdA (fun ep hF hA => by cases hF with | head => rcases List.mem_map.mp hA with ⟨y, hy, hyE⟩; exact (hASub y hy).2.2.2.2.2.1 hyE | tail _ hFt => exact hDisjFA ep hFt hA), fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hF | hA
        · cases hF with
          | head => exact ⟨hPlugF, ⟨Nat.le_refl _, hId0Lt3⟩, Or.inr ⟨aidNd, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.Mem.head _)))), Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩, by rw [hDepAid, Nat.add_zero], fun e he => by cases he with | head => intro h; cases (PortEndpoint.node.inj h).2 | tail _ hb => exact hPNotB .p0 e hb⟩
          | tail _ hFt => have ⟨h1, h2, h3, h4, h5, _, h7⟩ := hFSub x hFt; exact ⟨h1, h2, h3, h4, fun e he => by cases he with | head => exact h7.symm | tail _ hb => exact h5 e hb⟩
        · have ⟨h1, h2, h3, h4, h5, _, h7⟩ := hASub x hA; exact ⟨h1, h2, h3, h4, fun e he => by cases he with | head => exact h7.symm | tail _ hb => exact h5 e hb⟩
      · rw [hfp] at hPlugF; rw [hap] at hPlugA
        refine ⟨rfl, rfl, fun _ h => (List.mem_append.mp h).elim Or.inl (fun h => Or.inr (Or.inl h)), fun _ h => h,
          by rw [List.map_append]; exact noDupDst_append (NoDupDst.cons hFNotP0 hEnvNdF) (NoDupDst.cons hANotP1 hEnvNdA) (fun ep hF hA => by
            cases hF with
            | head => cases hA with | tail _ hAt => rcases List.mem_map.mp hAt with ⟨y, hy, hyE⟩; exact (hASub y hy).2.2.2.2.2.1 hyE
            | tail _ hFt => cases hA with | head => rcases List.mem_map.mp hFt with ⟨x, hx, hxE⟩; exact (hFSub x hx).2.2.2.2.2.2 hxE | tail _ hAt => exact hDisjFA ep hFt hAt),
          fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hF | hA
        · cases hF with
          | head => exact ⟨hPlugF, ⟨Nat.le_refl _, hId0Lt3⟩, Or.inr ⟨aidNd, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.Mem.head _)))), Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩, by rw [hDepAid, Nat.add_zero], hPNotB .p0⟩
          | tail _ hFt => have ⟨h1, h2, h3, h4, h5, _, _⟩ := hFSub x hFt; exact ⟨h1, h2, h3, h4, h5⟩
        · cases hA with
          | head => exact ⟨hPlugA, ⟨Nat.le_refl _, hId0Lt3⟩, Or.inr ⟨aidNd, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.Mem.head _)))), Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩, by rw [hDepAid, Nat.add_zero], hPNotB .p1⟩
          | tail _ hAt => have ⟨h1, h2, h3, h4, h5, _, _⟩ := hASub x hAt; exact ⟨h1, h2, h3, h4, h5⟩
    dsimp only at hBuild
    generalize (match resF.1 with | .port ep => (resF.2.1, KeyedCompileState.addWire ⟨nodesAll, baseWires, id3, orig3⟩ ep (.node id0 .p0) PosHomeo.id) | .var k => ((k, .node id0 .p0, 0) :: resF.2.1, ⟨nodesAll, baseWires, id3, orig3⟩)) = p4 at hBuild ⊢
    rcases p4 with ⟨env1, st4⟩
    generalize (match resA.1 with | .port ep => (resA.2.1, st4.addWire ep (.node id0 .p1) PosHomeo.id) | .var k => ((k, .node id0 .p1, 0) :: resA.2.1, st4)) = p5 at hBuild ⊢
    rcases p5 with ⟨env2, st5⟩; rcases hBuild with ⟨hSt5N, hSt5Id, hSt5W, hBaseIn5, hEnvNd5, hEnv5⟩
    have hInR5 : ∀ e ∈ st5.wires, epInRange id0 id3 e.src ∧ epInRange id0 id3 e.dst := fun e he => by
      rcases hSt5W e he with hA | hF | ⟨ep, hp, rfl⟩ | ⟨ep, hp, rfl⟩
      · exact ⟨epInRange_mono (Nat.le_of_lt hId0Lt2) (Nat.le_refl _) (hWRA e hA).1, epInRange_mono (Nat.le_of_lt hId0Lt2) (Nat.le_refl _) (hWRA e hA).2⟩
      · exact ⟨epInRange_mono (Nat.le_succ _) hIdA (hWRF e hF).1, epInRange_mono (Nat.le_succ _) hIdA (hWRF e hF).2⟩
      · rw [hp] at hPlugF; exact ⟨epInRange_mono (Nat.le_succ _) hIdA hPlugF.1, ⟨Nat.le_refl _, hId0Lt3⟩⟩
      · rw [hp] at hPlugA; exact ⟨epInRange_mono (Nat.le_of_lt hId0Lt2) (Nat.le_refl _) hPlugA.1, ⟨Nat.le_refl _, hId0Lt3⟩⟩
    have hWF' : KeyedNetWF ⟨st5.nodes, st5.wires, st5.nextId, st5.nextOrigin, 0⟩ := by
      rw [hSt5N, hSt5Id]; refine ⟨fun nd hn => (hAllNd nd hn).elim (fun h => h.2.2) (fun h => h.elim (fun h => Nat.lt_of_lt_of_le h.2.2 hIdA) (fun h => by rw [h]; exact hId0Lt3)),
        fun a ha b hb heq => (by rcases hAllNd a ha with ⟨haA, ha1, ha2⟩ | ⟨haF, ha1, ha2⟩ | rfl <;> rcases hAllNd b hb with ⟨hbA, hb1, hb2⟩ | ⟨hbF, hb1, hb2⟩ | rfl <;> first | exact hSA.wf.nodes_unique a haA b hbA heq | exact hSF.wf.nodes_unique a haF b hbF heq | rfl | ((try dsimp only [aidNd] at heq); exact False.elim (by omega))),
        fun e he => ⟨epInRange_noSock (hInR5 e he).1, epInRange_noSock (hInR5 e he).2⟩, fun e he => ⟨epInRange_lt (hInR5 e he).1, epInRange_lt (hInR5 e he).2⟩⟩
    refine ⟨isLam', depth', lamEnd', Nat.le_of_lt (hSt5Id ▸ hId0Lt3), fun nd hn => by
        rw [hSt5N] at hn; rcases hAllNd nd hn with ⟨hA, hlo, _⟩ | ⟨hF, hlo, hhi⟩ | rfl
        · exact ⟨Nat.le_trans (Nat.le_of_lt hId0Lt2) hlo, by dsimp only [depth']; simp only [show nd.id ≠ id0 by omega, show ¬ nd.id < id2 by omega, ↓reduceIte]; exact (hNdA nd hA).2⟩
        · exact ⟨Nat.le_of_succ_le hlo, by dsimp only [depth']; simp only [show nd.id ≠ id0 by omega, hhi, ↓reduceIte]; exact (hNdF nd hF).2⟩
        · exact ⟨Nat.le_refl _, by dsimp only [aidNd, depth']; simp only [↓reduceIte]; exact Nat.le_refl _⟩,
      by rw [hSt5Id]; exact hInR5, ⟨hWF', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hEnvNd5, by rw [hSt5N, hSt5Id]; exact hEnv5⟩
    · intro nd hn; rw [hSt5N] at hn; rcases hAllNd nd hn with ⟨hA, _, _⟩ | ⟨hF, _, hhi⟩ | rfl
      · dsimp only [isLam']; simp only [show nd.id ≠ id0 by omega, show ¬ nd.id < id2 by omega, ↓reduceIte]; exact hSA.isLam_ok nd hA
      · dsimp only [isLam']; simp only [show nd.id ≠ id0 by omega, hhi, ↓reduceIte]; exact hSF.isLam_ok nd hF
      · dsimp only [aidNd, isLam']; simp only [↓reduceIte]; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · intro nd hn; rw [hSt5N] at hn; rcases hAllNd nd hn with ⟨hA, _, _⟩ | ⟨hF, _, _⟩ | rfl; exact hSA.node_shape nd hA; exact hSF.node_shape nd hF; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · intro e he; rw [hSt5N]; rcases hSt5W e he with hA | hF | ⟨ep, hp, rfl⟩ | ⟨ep, hp, rfl⟩
      · have ⟨hs, hd⟩ := hSA.wires_pol e hA; exact ⟨by rcases hs with ⟨nd, hn, hc⟩; exact ⟨nd, List.mem_append.mpr (Or.inl hn), hc⟩, hd.elim Or.inl (fun ⟨nd, hn, hc⟩ => Or.inr ⟨nd, List.mem_append.mpr (Or.inl hn), hc⟩)⟩
      · have ⟨hs, hd⟩ := hSF.wires_pol e hF; exact ⟨by rcases hs with ⟨nd, hn, hc⟩; exact ⟨nd, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hn))), hc⟩, hd.elim Or.inl (fun ⟨nd, hn, hc⟩ => Or.inr ⟨nd, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hn))), hc⟩)⟩
      · rw [hp] at hPlugF; rcases hPlugF.2.1 with ⟨nd, hn, hc⟩; exact ⟨⟨nd, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hn))), hc⟩, Or.inr ⟨aidNd, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.Mem.head _)))), Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩⟩
      · rw [hp] at hPlugA; rcases hPlugA.2.1 with ⟨nd, hn, hc⟩; exact ⟨⟨nd, List.mem_append.mpr (Or.inl hn), hc⟩, Or.inr ⟨aidNd, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.Mem.head _)))), Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)⟩⟩
    · intro e1 h1 e2 h2 heq
      rcases hSt5W e1 h1 with h1A | h1F | ⟨_, hp1, rfl⟩ | ⟨_, hp1, rfl⟩ <;> rcases hSt5W e2 h2 with h2A | h2F | ⟨_, hp2, rfl⟩ | ⟨_, hp2, rfl⟩
      · exact hSA.wires_uniq_src e1 h1A e2 h2A heq
      · exact False.elim (epInRange_disj (Nat.le_refl id2) (hWRF e2 h2F).1 (hWRA e1 h1A).1 heq.symm)
      · rw [hp2] at hPlugF; exact False.elim (epInRange_disj (Nat.le_refl id2) hPlugF.1 (hWRA e1 h1A).1 heq.symm)
      · rw [hp2] at hPlugA; exact False.elim (hPlugA.2.2.2.1 e1 h1A heq)
      · exact False.elim (epInRange_disj (Nat.le_refl id2) (hWRF e1 h1F).1 (hWRA e2 h2A).1 heq)
      · exact hSF.wires_uniq_src e1 h1F e2 h2F heq
      · rw [hp2] at hPlugF; exact False.elim (hPlugF.2.2.2.1 e1 h1F heq)
      · rw [hp2] at hPlugA; exact False.elim (epInRange_disj (Nat.le_refl id2) (hWRF e1 h1F).1 hPlugA.1 heq)
      · rw [hp1] at hPlugF; exact False.elim (epInRange_disj (Nat.le_refl id2) hPlugF.1 (hWRA e2 h2A).1 heq)
      · rw [hp1] at hPlugF; exact False.elim (hPlugF.2.2.2.1 e2 h2F heq.symm)
      · rw [hp1] at hp2; injection hp2 with h; subst h; rfl
      · rw [hp1] at hPlugF; rw [hp2] at hPlugA; exact False.elim (epInRange_disj (Nat.le_refl id2) hPlugF.1 hPlugA.1 heq)
      · rw [hp1] at hPlugA; exact False.elim (hPlugA.2.2.2.1 e2 h2A heq.symm)
      · rw [hp1] at hPlugA; exact False.elim (epInRange_disj (Nat.le_refl id2) (hWRF e2 h2F).1 hPlugA.1 heq.symm)
      · rw [hp1] at hPlugA; rw [hp2] at hPlugF; exact False.elim (epInRange_disj (Nat.le_refl id2) hPlugF.1 hPlugA.1 heq.symm)
      · rw [hp1] at hp2; injection hp2 with h; subst h; rfl
    · intro e1 h1 e2 h2 heq
      rcases hSt5W e1 h1 with h1A | h1F | ⟨_, hp1, rfl⟩ | ⟨_, hp1, rfl⟩ <;> rcases hSt5W e2 h2 with h2A | h2F | ⟨_, hp2, rfl⟩ | ⟨_, hp2, rfl⟩
      · exact hSA.wires_uniq_dst e1 h1A e2 h2A heq
      · exact False.elim (epInRange_disj (Nat.le_refl id2) (hWRF e2 h2F).2 (hWRA e1 h1A).2 heq.symm)
      · exact False.elim (epInRange_ne_node (Or.inl hId0Lt2) (hWRA e1 h1A).2 heq)
      · exact False.elim (epInRange_ne_node (Or.inl hId0Lt2) (hWRA e1 h1A).2 heq)
      · exact False.elim (epInRange_disj (Nat.le_refl id2) (hWRF e1 h1F).2 (hWRA e2 h2A).2 heq)
      · exact hSF.wires_uniq_dst e1 h1F e2 h2F heq
      · exact False.elim (epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hWRF e1 h1F).2 heq)
      · exact False.elim (epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hWRF e1 h1F).2 heq)
      · exact False.elim (epInRange_ne_node (Or.inl hId0Lt2) (hWRA e2 h2A).2 heq.symm)
      · exact False.elim (epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hWRF e2 h2F).2 heq.symm)
      · rw [hp1] at hp2; injection hp2 with h; subst h; rfl
      · cases (PortEndpoint.node.inj heq).2
      · exact False.elim (epInRange_ne_node (Or.inl hId0Lt2) (hWRA e2 h2A).2 heq.symm)
      · exact False.elim (epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hWRF e2 h2F).2 heq.symm)
      · cases (PortEndpoint.node.inj heq).2
      · rw [hp1] at hp2; injection hp2 with h; subst h; rfl
    · intro e he; rcases hSt5W e he with hA | hF | ⟨_, hp, rfl⟩ | ⟨_, hp, rfl⟩
      · have ⟨k, hkw, hkd⟩ := hSA.wire_genx e hA; exact ⟨k, hkw, by rw [hDepA (hWRA e hA).1, hDepA (hWRA e hA).2, hkd]⟩
      · have ⟨k, hkw, hkd⟩ := hSF.wire_genx e hF; exact ⟨k, hkw, by rw [hDepF (hWRF e hF).1, hDepF (hWRF e hF).2, hkd]⟩
      · rw [hp] at hPlugF; exact ⟨0, rfl, by rw [hDepAid, hDepF hPlugF.1, hPlugF.2.2.1, Nat.add_zero]⟩
      · rw [hp] at hPlugA; exact ⟨0, rfl, by rw [hDepAid, hDepA hPlugA.1, hPlugA.2.2.1, Nat.add_zero]⟩
    · intro d hd htd; rw [hSt5N] at hd ⊢; rcases hAllNd d hd with ⟨hA, _, _⟩ | ⟨hF, _, _⟩ | rfl
      · have ⟨e, heM, hed, hew, hsrc⟩ := hSA.dup_spine d hA htd
        exact ⟨e, hBaseIn5 e (List.mem_append.mpr (Or.inl heM)), hed, hew, hsrc.elim (fun ⟨l, hl, htl, hls⟩ => Or.inl ⟨l, List.mem_append.mpr (Or.inl hl), htl, hls⟩) (fun ⟨p, hp, htp, hps⟩ => Or.inr ⟨p, List.mem_append.mpr (Or.inl hp), htp, hps⟩)⟩
      · have ⟨e, heM, hed, hew, hsrc⟩ := hSF.dup_spine d hF htd
        exact ⟨e, hBaseIn5 e (List.mem_append.mpr (Or.inr heM)), hed, hew, hsrc.elim (fun ⟨l, hl, htl, hls⟩ => Or.inl ⟨l, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hl))), htl, hls⟩) (fun ⟨p, hp, htp, hps⟩ => Or.inr ⟨p, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hp))), htp, hps⟩)⟩
      · cases htd
    · intro l hl htl; rw [hSt5N] at hl; rw [hSt5Id]; rcases hAllNd l hl with ⟨hA, _, _⟩ | ⟨hF, _, hhi⟩ | rfl
      · dsimp only [lamEnd']; rw [if_neg (by omega)]; exact hSA.lam_end_bounds l hA htl
      · dsimp only [lamEnd']; rw [if_pos hhi]; have ⟨h1, h2⟩ := hSF.lam_end_bounds l hF htl; exact ⟨h1, Nat.le_trans h2 hIdA⟩
      · cases htl
    · intro l hl htl nd hnd hgt hlt; rw [hSt5N] at hl hnd; rcases hAllNd l hl with ⟨hA, _, _⟩ | ⟨hF, _, hhiL⟩ | rfl
      · dsimp only [lamEnd'] at hlt; rw [if_neg (by omega)] at hlt
        rcases hAllNd nd hnd with ⟨hAN, _, _⟩ | ⟨_, _, _⟩ | rfl
        · dsimp only [depth']; simp only [show l.id ≠ id0 by omega, show ¬ l.id < id2 by omega, show nd.id ≠ id0 by omega, show ¬ nd.id < id2 by omega, ↓reduceIte]; exact hSA.lam_sub_depth l hA htl nd hAN hgt hlt
        · exact False.elim (by omega)
        · dsimp only [aidNd] at hgt; exact False.elim (by omega)
      · dsimp only [lamEnd'] at hlt; rw [if_pos hhiL] at hlt; have hE2 : lamEndF l.id ≤ id2 := (hSF.lam_end_bounds l hF htl).2
        rcases hAllNd nd hnd with ⟨_, _, _⟩ | ⟨hFN, _, hhiN⟩ | rfl
        · exact False.elim (by omega)
        · dsimp only [depth']; simp only [show l.id ≠ id0 by omega, hhiL, show nd.id ≠ id0 by omega, hhiN, ↓reduceIte]; exact hSF.lam_sub_depth l hF htl nd hFN hgt hlt
        · dsimp only [aidNd] at hgt; exact False.elim (by omega)
      · cases htl
    · intro l hl htl e he hInS hOutD; rw [hSt5N] at hl; rcases hAllNd l hl with ⟨hA, hloL, _⟩ | ⟨hF, _, hhiL⟩ | rfl
      · dsimp only [lamEnd'] at hInS hOutD; rw [if_neg (by omega)] at hInS hOutD
        rcases hSt5W e he with hAe | hFe | ⟨_, hp, rfl⟩ | ⟨_, hp, rfl⟩
        · exact hSA.lam_wire_exit l hA htl e hAe hInS hOutD
        · exact False.elim (epInRange_not_both hloL (hWRF e hFe).1 hInS)
        · rw [hp] at hPlugF; exact False.elim (epInRange_not_both hloL hPlugF.1 hInS)
        · rw [hp] at hPlugA; exact ⟨hPlugA.2.2.2.2 l hA htl hInS, rfl⟩
      · dsimp only [lamEnd'] at hInS hOutD; rw [if_pos hhiL] at hInS hOutD; have hE2 : lamEndF l.id ≤ id2 := (hSF.lam_end_bounds l hF htl).2
        rcases hSt5W e he with hAe | hFe | ⟨_, hp, rfl⟩ | ⟨_, hp, rfl⟩
        · exact False.elim (epInRange_not_both hE2 hInS (hWRA e hAe).1)
        · exact hSF.lam_wire_exit l hF htl e hFe hInS hOutD
        · rw [hp] at hPlugF; exact ⟨hPlugF.2.2.2.2 l hF htl hInS, rfl⟩
        · rw [hp] at hPlugA; exact False.elim (epInRange_not_both hE2 hInS hPlugA.1)
      · cases htl
    · intro l hl htl e he hsrc; rw [hSt5N] at hl; rcases hAllNd l hl with ⟨hA, hloL, _⟩ | ⟨hF, hloL, hhiL⟩ | rfl
      · dsimp only [lamEnd']; rw [if_neg (by omega)]
        rcases hSt5W e he with hAe | hFe | ⟨_, hp, rfl⟩ | ⟨_, _, rfl⟩
        · exact hSA.lam_p0_outside l hA htl e hAe hsrc
        · exact False.elim (epInRange_ne_node (Or.inr hloL) (hWRF e hFe).1 hsrc)
        · rw [hp] at hPlugF; exact False.elim (epInRange_ne_node (Or.inr hloL) hPlugF.1 hsrc)
        · exact ⟨fun hIn => epInRange_ne_node (Or.inl (by omega)) hIn rfl, rfl⟩
      · dsimp only [lamEnd']; rw [if_pos hhiL]
        rcases hSt5W e he with hAe | hFe | ⟨_, _, rfl⟩ | ⟨_, hp, rfl⟩
        · exact False.elim (epInRange_ne_node (Or.inl hhiL) (hWRA e hAe).1 hsrc)
        · exact hSF.lam_p0_outside l hF htl e hFe hsrc
        · exact ⟨fun hIn => epInRange_ne_node (Or.inl (by omega)) hIn rfl, rfl⟩
        · rw [hp] at hPlugA; exact False.elim (epInRange_ne_node (Or.inl hhiL) hPlugA.1 hsrc)
      · cases htl
    · intro l hl htl e he hOutS hInD; rw [hSt5N] at hl ⊢; rcases hAllNd l hl with ⟨hA, hloL, _⟩ | ⟨hF, hloL, hhiL⟩ | rfl
      · dsimp only [lamEnd'] at hOutS hInD; rw [if_neg (by omega)] at hOutS hInD
        rcases hSt5W e he with hAe | hFe | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · have ⟨hd, hvp⟩ := hSA.lam_wire_enter l hA htl e hAe hOutS hInD
          exact ⟨by rw [hDepA (hWRA e hAe).1]; dsimp only [depth']; simp only [show l.id ≠ id0 by omega, show ¬ l.id < id2 by omega, ↓reduceIte]; exact hd,
            by rcases hvp with ⟨nd, hn, hc⟩; exact ⟨nd, List.mem_append.mpr (Or.inl hn), hc⟩⟩
        · exact False.elim (epInRange_not_both hloL (hWRF e hFe).2 hInD)
        · exact False.elim (epInRange_ne_node (Or.inl (by omega)) hInD rfl)
        · exact False.elim (epInRange_ne_node (Or.inl (by omega)) hInD rfl)
      · dsimp only [lamEnd'] at hOutS hInD; rw [if_pos hhiL] at hOutS hInD; have hE2 : lamEndF l.id ≤ id2 := (hSF.lam_end_bounds l hF htl).2
        rcases hSt5W e he with hAe | hFe | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · exact False.elim (epInRange_not_both hE2 hInD (hWRA e hAe).2)
        · have ⟨hd, hvp⟩ := hSF.lam_wire_enter l hF htl e hFe hOutS hInD
          exact ⟨by rw [hDepF (hWRF e hFe).1]; dsimp only [depth']; simp only [show l.id ≠ id0 by omega, hhiL, ↓reduceIte]; exact hd,
            by rcases hvp with ⟨nd, hn, hc⟩; exact ⟨nd, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hn))), hc⟩⟩
        · exact False.elim (epInRange_ne_node (Or.inl (by omega)) hInD rfl)
        · exact False.elim (epInRange_ne_node (Or.inl (by omega)) hInD rfl)
      · cases htl
    · rw [hSt5N, hSt5Id]
      refine ⟨⟨Nat.le_refl _, hId0Lt3⟩, ⟨aidNd, List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.Mem.head _)))), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, hDepAid .p2, fun e he hsrc => ?_, fun l hl htl hIn => ?_⟩
      · rcases hSt5W e he with hA | hF | ⟨_, hp, rfl⟩ | ⟨_, hp, rfl⟩
        · exact epInRange_ne_node (Or.inl hId0Lt2) (hWRA e hA).1 hsrc
        · exact epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) (hWRF e hF).1 hsrc
        · rw [hp] at hPlugF; exact epInRange_ne_node (Or.inl (Nat.lt_succ_self _)) hPlugF.1 hsrc
        · rw [hp] at hPlugA; exact epInRange_ne_node (Or.inl hId0Lt2) hPlugA.1 hsrc
      · rcases hAllNd l hl with ⟨_, _, _⟩ | ⟨_, _, _⟩ | rfl <;> first | exact False.elim (epInRange_ne_node (Or.inl (by omega)) hIn rfl) | cases htl

/-- **HEADLINE THEOREM 5.2 (`theorem_translate_hasConsistentKeyLineage`)**:
    FOR EVERY CLOSED UTLC TERM `ct : ClosedTerm`, `translateKeyedOpNet ct` SATISFIES `HasConsistentKeyLineage`! -/
theorem theorem_translate_hasConsistentKeyLineage (ct : ClosedTerm) : HasConsistentKeyLineage (translateKeyedOpNet ct) := by
  unfold translateKeyedOpNet translateKeyedOpNetUTLC
  rcases compileKeyedRec_initStruct ct.term 0 0 1 ct.closed with ⟨isLam, nodeDepth, lamEnd, _, _, hWR, hS, hPlug, _, _⟩
  generalize compileKeyedRec ct.term ⟨[], [], 0, 1⟩ = res at hWR hS hPlug ⊢; dsimp only
  cases hp : res.1 with
  | var _ => rw [hp] at hPlug; exact False.elim (by omega)
  | port ep =>
    rw [hp] at hPlug; rcases hPlug with ⟨hEpR, hEpSrc, hEpDep, hEpNoW, hEpLam⟩; dsimp only [KeyedCompileState.addWire]
    have hStruct : InitNetStruct ⟨res.2.2.nodes, ⟨ep, .root, PosHomeo.id⟩ :: res.2.2.wires, res.2.2.nextId, res.2.2.nextOrigin, 0⟩ isLam nodeDepth lamEnd :=
      ⟨⟨hS.wf.nodes_lt, hS.wf.nodes_unique, fun e he => by cases he with | head => exact ⟨epInRange_noSock hEpR, rfl⟩ | tail _ hm => exact hS.wf.wires_no_sock e hm,
        fun e he => by cases he with | head => exact ⟨epInRange_lt hEpR, trivial⟩ | tail _ hm => exact hS.wf.wires_lt e hm⟩,
       hS.isLam_ok, hS.node_shape, fun e he => by cases he with | head => exact ⟨hEpSrc, Or.inl rfl⟩ | tail _ hm => exact hS.wires_pol e hm,
       fun e1 h1 e2 h2 heq => (by
         cases h1 with
         | head => cases h2 with | head => rfl | tail _ hm => exact False.elim (hEpNoW e2 hm heq.symm)
         | tail _ hm1 => cases h2 with | head => exact False.elim (hEpNoW e1 hm1 heq) | tail _ hm2 => exact hS.wires_uniq_src e1 hm1 e2 hm2 heq),
       fun e1 h1 e2 h2 heq => (by
         cases h1 with
         | head => cases h2 with | head => rfl | tail _ hm => have hR := (hWR e2 hm).2; rw [← heq] at hR; cases hR
         | tail _ hm1 => cases h2 with | head => have hR := (hWR e1 hm1).2; rw [heq] at hR; cases hR | tail _ hm2 => exact hS.wires_uniq_dst e1 hm1 e2 hm2 heq),
       fun e he => by cases he with | head => exact ⟨0, rfl, by change 0 = epDepth isLam nodeDepth ep + 0; rw [hEpDep]⟩ | tail _ hm => exact hS.wire_genx e hm,
       fun d hd htd => let ⟨e, heM, hed, hew, hsrc⟩ := hS.dup_spine d hd htd; ⟨e, List.Mem.tail _ heM, hed, hew, hsrc⟩,
       hS.lam_end_bounds, hS.lam_sub_depth,
       fun l hl htl e he hInS hOutD => by cases he with | head => exact ⟨hEpLam l hl htl hInS, rfl⟩ | tail _ hm => exact hS.lam_wire_exit l hl htl e hm hInS hOutD,
       fun l hl htl e he hsrc => by cases he with | head => exact ⟨id, rfl⟩ | tail _ hm => exact hS.lam_p0_outside l hl htl e hm hsrc,
       fun l hl htl e he hOutS hInD => by cases he with | head => cases hInD | tail _ hm => exact hS.lam_wire_enter l hl htl e hm hOutS hInD⟩
    exact ⟨hStruct.wf, initNetStruct_implies_flatInv hStruct⟩

theorem listRel_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → ∀ {y}, y ∈ ys → ∃ x, x ∈ xs ∧ R x y
  | [], [], .nil, _, hy => nomatch hy
  | x :: _, _ :: _, .cons hxy hrest, _, hy => by
    cases hy with
    | head => exact ⟨x, List.Mem.head _, hxy⟩
    | tail _ hm => let ⟨x', hx', hr⟩ := listRel_mem_right hrest hm; exact ⟨x', List.Mem.tail _ hx', hr⟩

/-- **FLAGSHIP THEOREM 5.3 (`theorem_all_closed_utlc_all_schedules_ann_implies_equal_f2_keys`)**:
    UNCONDITIONAL PR #7 ON CONCRETE 9-RULE `KeyedOpNet` (100% ZERO CHOICE!):
    For EVERY `mode : BridgeMode` (`BF` & `NB`), EVERY `ct : ClosedTerm`, EVERY schedule `s`, and
    EVERY prefix `k`, at EVERY live `PN` active pair where `ANN` fires (`pureFPlusOracle = refOracle = true`),
    the two `FG (Nat × Bool)` fan keys are STRICTLY EQUAL (`u.key = v.key`, `f2KeyOracle = true`)! -/
theorem theorem_all_closed_utlc_all_schedules_ann_implies_equal_f2_keys
    (mode : BridgeMode) (ct : ClosedTerm) (s : List (Nat × Nat)) (k : Nat) :
    let netK := (runKeyedOpSched mode (translateKeyedOpNet ct) (s.take k)).1
    let refK := (runRefSched mode (translateRefStack ct) (s.take k)).1
    HasConsistentKeyLineage netK ∧ PureFPlusRefBisim refK netK.eraseKeys ∧
    (∀ u v em, u ∈ netK.nodes → v ∈ netK.nodes → em ∈ netK.wires →
      u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg → em.src = .node u.id .p0 → em.dst = .node v.id .p0 →
      pureFPlusOracle em.weight u.fanPt v.fanPt = true →
      u.key = v.key ∧ u.key.origin = v.key.origin ∧ u.key.prefixElem = v.key.prefixElem ∧ f2KeyOracle u.key v.key = true ∧
      ∃ ru rv rem, ru ∈ refK.nodes ∧ rv ∈ refK.nodes ∧ rem ∈ refK.wires ∧
        NodeCoupled ru u.eraseKey ∧ NodeCoupled rv v.eraseKey ∧ WireCoupled rem em ∧
        refOracle rem.op ru.stack rv.stack = true) := by
  have hLinK := theorem_runKeyedOpSched_preserves_lineage mode (theorem_translate_hasConsistentKeyLineage ct) (s.take k)
  have hBisK := (theorem_all_closed_utlc_all_schedules_keyed_opNet_refStack_bisim mode ct (s.take k)).2.1
  refine ⟨hLinK, hBisK, fun u v em hu hv hem hut hvt hsrc hdst hANN => ?_⟩
  have ⟨hk, ho, hp, hf⟩ := ann_implies_equal_keys_of_lineage hLinK hu hv hem hut hvt hsrc hdst hANN
  have ⟨ru, hruM, hCu⟩ := listRel_mem_right hBisK.nodes_rel (List.mem_map_of_mem hu)
  have ⟨rv, hrvM, hCv⟩ := listRel_mem_right hBisK.nodes_rel (List.mem_map_of_mem hv)
  have ⟨rem, hremM, hCe⟩ := listRel_mem_right hBisK.wires_rel hem
  exact ⟨hk, ho, hp, hf, ru, rv, rem, hruM, hrvM, hremM, hCu, hCv, hCe,
    (theorem_pureFPlusOracle_eq_refOracle hCe.2.2 hCu.2.2.2 hCv.2.2.2).symm.trans hANN⟩

end All9RuleLineagePreservation

/-! ============================================================================
    SECTION 6 — Exact Reduction of `OnlineTraceFaithful` (`ANN ⇔ k_P = k_N` &
                `pureFPlusOracle = refOracle = f2KeyOracle`) to Rank-4 `COMM`
                Separation (`AllCommRank4Free`) on Concrete `KeyedOpNet`
    ============================================================================ -/

section OnlineTraceFaithfulBridge

def LivePNAt (net : KeyedOpNet) (uid vid : Nat) (u v : KeyedOpNode) (em : OpWire) : Prop :=
  findKeyedNode net.nodes uid = some u ∧ findKeyedNode net.nodes vid = some v ∧
  net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some em ∧
  u.tag = .posTag .dupPos ∧ v.tag = .negTag .dupNeg

def AllCommRank4Free (mode : BridgeMode) : KeyedOpNet → List (Nat × Nat) → Prop
  | _, [] => True
  | net, (uid, vid) :: rest =>
    (∀ u v em, LivePNAt net uid vid u v em → pureFPlusOracle em.weight u.fanPt v.fanPt = false → CommRank4Free natOrigGen u.key v.key) ∧
    AllCommRank4Free mode (stepKeyedOpNet mode net uid vid).1 rest

def stepKeyedOpStage1ByKey (mode : BridgeMode) (net : KeyedOpNet) (uid vid : Nat) : KeyedOpNet × Option Rule9 :=
  match findKeyedNode net.nodes uid, findKeyedNode net.nodes vid,
        net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with
  | some u, some v, some em =>
    let baseNodes := removeKeyedNodes uid vid net.nodes
    let baseWires := remapOpWires (detachAux4 uid vid) (removeMainOpWire uid vid net.wires)
    let w := em.weight; let n0 := net.nextId; let n1 := n0 + 1; let n2 := n0 + 2; let n3 := n0 + 3
    match u.tag, v.tag with
    | .posTag .dupPos, .negTag .dupNeg =>
      if f2KeyOracle u.key v.key then
        (⟨baseNodes, ⟨.sock 0, .sock 2, w⟩ :: ⟨.sock 1, .sock 3, w⟩ :: baseWires, n0, net.nextOrigin, net.eventClock + 1⟩, some .dupAnn)
      else
        let wN := PosHomeo.comp v.fanWire w.inv; let wP := PosHomeo.comp u.fanWire w
        let (kcn0, kcn1, kcp0, kcp1) := commChildKeys (decide (v.fanPt < w.fwd u.fanPt)) u.key v.key
        (⟨⟨n0, .negTag .dupNeg, v.origin, wN, kcn0⟩ :: ⟨n1, .negTag .dupNeg, v.origin, wN, kcn1⟩ ::
          ⟨n2, .posTag .dupPos, u.origin, wP, kcp0⟩ :: ⟨n3, .posTag .dupPos, u.origin, wP, kcp1⟩ :: baseNodes,
          ⟨.sock 0, .node n0 .p0, PosHomeo.id⟩ :: ⟨.sock 1, .node n1 .p0, PosHomeo.id⟩ ::
          ⟨.node n2 .p0, .sock 2, PosHomeo.id⟩ :: ⟨.node n3 .p0, .sock 3, PosHomeo.id⟩ ::
          ⟨.node n0 .p1, .node n2 .p1, w⟩ :: ⟨.node n0 .p2, .node n3 .p1, w⟩ ::
          ⟨.node n1 .p1, .node n2 .p2, w⟩ :: ⟨.node n1 .p2, .node n3 .p2, w⟩ :: baseWires,
          n0 + 4, net.nextOrigin, net.eventClock + 1⟩, some .dupComm)
    | _, _ => stepKeyedOpStage1 mode net uid vid
  | _, _, _ => (net, none)

def stepKeyedOpNetByKey (mode : BridgeMode) (net : KeyedOpNet) (uid vid : Nat) : KeyedOpNet × Option Rule9 :=
  let (st1, r) := stepKeyedOpStage1ByKey mode net uid vid; ({ st1 with wires := contractSockets4Op st1.wires }, r)

def runKeyedOpSchedByKey (mode : BridgeMode) : KeyedOpNet → List (Nat × Nat) → KeyedOpNet × List (Option Rule9)
  | net, [] => (net, [])
  | net, (uid, vid) :: rest => let (net1, r) := stepKeyedOpNetByKey mode net uid vid; let (netF, rs) := runKeyedOpSchedByKey mode net1 rest; (netF, r :: rs)

theorem step_onlineTraceFaithful_of_lineage_and_rank4 (mode : BridgeMode)
    {R : RefStackNet} {net : KeyedOpNet} (hLin : HasConsistentKeyLineage net) (hBisim : PureFPlusRefBisim R net.eraseKeys)
    (uid vid : Nat) (hComm : ∀ u v em, LivePNAt net uid vid u v em → pureFPlusOracle em.weight u.fanPt v.fanPt = false → CommRank4Free natOrigGen u.key v.key) :
    (∀ u v em, LivePNAt net uid vid u v em →
      (pureFPlusOracle em.weight u.fanPt v.fanPt = true ↔ u.key = v.key) ∧
      pureFPlusOracle em.weight u.fanPt v.fanPt = f2KeyOracle u.key v.key ∧
      ∃ ru rv rem, findRefNode R.nodes uid = some ru ∧ findRefNode R.nodes vid = some rv ∧
        R.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = some rem ∧
        refOracle rem.op ru.stack rv.stack = f2KeyOracle u.key v.key) ∧
    stepKeyedOpNetByKey mode net uid vid = stepKeyedOpNet mode net uid vid := by
  have hOrEq : ∀ u v em, LivePNAt net uid vid u v em →
      (pureFPlusOracle em.weight u.fanPt v.fanPt = true ↔ u.key = v.key) ∧ pureFPlusOracle em.weight u.fanPt v.fanPt = f2KeyOracle u.key v.key := by
    intro u v em ⟨hu, hv, hem, hut, hvt⟩
    have ⟨huM, huId⟩ := findKeyedNode_mem hu; have ⟨hvM, hvId⟩ := findKeyedNode_mem hv
    have hemE := List.find?_some hem; simp only [Bool.and_eq_true, beq_iff_eq] at hemE
    have hIff : pureFPlusOracle em.weight u.fanPt v.fanPt = true ↔ u.key = v.key :=
      ⟨fun hT => (ann_implies_equal_keys_of_lineage hLin huM hvM (List.mem_of_find?_eq_some hem) hut hvt (huId ▸ hemE.1) (hvId ▸ hemE.2) hT).1,
       fun hEq => by cases hOr : pureFPlusOracle em.weight u.fanPt v.fanPt with | true => rfl | false =>
         exact False.elim ((theorem_rank4Free_implies_sockets_ne_and_keys_ne natOrigGen (hComm u v em ⟨hu, hv, hem, hut, hvt⟩ hOr)).2.2 hEq)⟩
    refine ⟨hIff, ?_⟩
    cases hOr : pureFPlusOracle em.weight u.fanPt v.fanPt with
    | true => exact ((f2KeyOracle_eq_true_iff _ _).mpr (hIff.mp hOr)).symm
    | false => exact ((f2KeyOracle_eq_false_iff _ _).mpr fun heq => by have := hIff.mpr heq; rw [hOr] at this; cases this).symm
  refine ⟨fun u v em hLive => ?_, ?_⟩
  · have ⟨hIff, hEqOr⟩ := hOrEq u v em hLive; rcases hLive with ⟨hu, hv, hem, _, _⟩
    have hRu := listRel_find? hBisim.nodes_rel (p := fun nd => nd.id == uid) (q := fun nd => nd.id == uid) (fun _ _ h => by dsimp only; rw [h.1])
    have hRv := listRel_find? hBisim.nodes_rel (p := fun nd => nd.id == vid) (q := fun nd => nd.id == vid) (fun _ _ h => by dsimp only; rw [h.1])
    have hRe := listRel_find? hBisim.wires_rel (p := fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) (q := fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) (fun _ _ h => by dsimp only; rw [h.1, h.2.1])
    change OptRel NodeCoupled (findRefNode R.nodes uid) (findOpNode net.eraseKeys.nodes uid) at hRu
    change OptRel NodeCoupled (findRefNode R.nodes vid) (findOpNode net.eraseKeys.nodes vid) at hRv
    rw [show findOpNode net.eraseKeys.nodes uid = some u.eraseKey by unfold KeyedOpNet.eraseKeys; rw [findOpNode_map_eraseKey, hu]; rfl] at hRu
    rw [show findOpNode net.eraseKeys.nodes vid = some v.eraseKey by unfold KeyedOpNet.eraseKeys; rw [findOpNode_map_eraseKey, hv]; rfl] at hRv
    rw [show net.eraseKeys.wires = net.wires from rfl, hem] at hRe
    generalize findRefNode R.nodes uid = optU at hRu; generalize findRefNode R.nodes vid = optV at hRv
    generalize R.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) = optE at hRe
    cases hRu with | some hCu => cases hRv with | some hCv => cases hRe with | some hCe =>
      exact ⟨hIff, hEqOr, _, _, _, rfl, rfl, rfl, (theorem_pureFPlusOracle_eq_refOracle hCe.2.2 hCu.2.2.2 hCv.2.2.2).symm.trans hEqOr⟩
  · unfold stepKeyedOpNetByKey stepKeyedOpNet
    suffices h : stepKeyedOpStage1ByKey mode net uid vid = stepKeyedOpStage1 mode net uid vid by rw [h]
    unfold stepKeyedOpStage1ByKey
    cases hu : findKeyedNode net.nodes uid with | none => unfold stepKeyedOpStage1; rw [hu] | some u =>
    cases hv : findKeyedNode net.nodes vid with | none => unfold stepKeyedOpStage1; rw [hu, hv] | some v =>
    cases hem : net.wires.find? (fun e => e.src == .node uid .p0 && e.dst == .node vid .p0) with | none => unfold stepKeyedOpStage1; rw [hu, hv, hem] | some em =>
    dsimp only; cases htu : u.tag with | negTag _ => rfl | posTag pt =>
    cases htv : v.tag with | posTag _ => cases pt <;> rfl | negTag nt =>
    cases pt with
    | dupPos =>
      cases nt with
      | dupNeg => unfold stepKeyedOpStage1; rw [hu, hv, hem]; dsimp only; rw [htu, htv]; dsimp only; rw [← (hOrEq u v em ⟨hu, hv, hem, htu, htv⟩).2]
      | _ => rfl
    | _ => rfl

def OnlineTraceFaithfulOnKeyedOpNet (mode : BridgeMode) (ct : ClosedTerm) (s : List (Nat × Nat)) : Prop :=
  (∀ (k : Nat) (hk : k < s.length),
    let netK := (runKeyedOpSched mode (translateKeyedOpNet ct) (s.take k)).1
    let refK := (runRefSched mode (translateRefStack ct) (s.take k)).1
    let p := s[k]
    ∀ u v em, LivePNAt netK p.1 p.2 u v em →
      (pureFPlusOracle em.weight u.fanPt v.fanPt = true ↔ u.key = v.key) ∧
      pureFPlusOracle em.weight u.fanPt v.fanPt = f2KeyOracle u.key v.key ∧
      ∃ ru rv rem, findRefNode refK.nodes p.1 = some ru ∧ findRefNode refK.nodes p.2 = some rv ∧
        refK.wires.find? (fun e => e.src == .node p.1 .p0 && e.dst == .node p.2 .p0) = some rem ∧
        refOracle rem.op ru.stack rv.stack = f2KeyOracle u.key v.key) ∧
  runKeyedOpSchedByKey mode (translateKeyedOpNet ct) s = runKeyedOpSched mode (translateKeyedOpNet ct) s ∧
  (runKeyedOpSchedByKey mode (translateKeyedOpNet ct) s).1.eraseKeys = (runOpSched mode (translateOpNet ct) s).1 ∧
  PureFPlusRefBisim (runRefSched mode (translateRefStack ct) s).1 (runKeyedOpSchedByKey mode (translateKeyedOpNet ct) s).1.eraseKeys ∧
  (runKeyedOpSchedByKey mode (translateKeyedOpNet ct) s).2 = (runRefSched mode (translateRefStack ct) s).2

/-- **FLAGSHIP THEOREM 6.1 (`theorem_rank4_comm_separation_implies_onlineTraceFaithful_on_opNet`)**:
    EXACT REDUCTION OF `OnlineTraceFaithful` Part 1 ON CONCRETE 9-RULE `OpNet` TO `AllCommRank4Free`! -/
theorem theorem_rank4_comm_separation_implies_onlineTraceFaithful_on_opNet
    (mode : BridgeMode) (ct : ClosedTerm) (s : List (Nat × Nat))
    (hR4 : AllCommRank4Free mode (translateKeyedOpNet ct) s) :
    OnlineTraceFaithfulOnKeyedOpNet mode ct s := by
  have hGo : ∀ (sched : List (Nat × Nat)) (R : RefStackNet) (net : KeyedOpNet),
      HasConsistentKeyLineage net → PureFPlusRefBisim R net.eraseKeys → AllCommRank4Free mode net sched →
      (∀ (k : Nat) (hk : k < sched.length),
        let netK := (runKeyedOpSched mode net (sched.take k)).1; let refK := (runRefSched mode R (sched.take k)).1; let p := sched[k]
        ∀ u v em, LivePNAt netK p.1 p.2 u v em →
          (pureFPlusOracle em.weight u.fanPt v.fanPt = true ↔ u.key = v.key) ∧
          pureFPlusOracle em.weight u.fanPt v.fanPt = f2KeyOracle u.key v.key ∧
          ∃ ru rv rem, findRefNode refK.nodes p.1 = some ru ∧ findRefNode refK.nodes p.2 = some rv ∧
            refK.wires.find? (fun e => e.src == .node p.1 .p0 && e.dst == .node p.2 .p0) = some rem ∧
            refOracle rem.op ru.stack rv.stack = f2KeyOracle u.key v.key) ∧
      runKeyedOpSchedByKey mode net sched = runKeyedOpSched mode net sched := by
    intro sched; induction sched with
    | nil => intro _ _ _ _ _; exact ⟨fun _ hk => (by cases hk), rfl⟩
    | cons p rest ih =>
      intro R net hLin hBis ⟨hCNow, hCRest⟩
      have ⟨hSOr, hSEq⟩ := step_onlineTraceFaithful_of_lineage_and_rank4 mode hLin hBis p.1 p.2 hCNow
      have hBis1 : PureFPlusRefBisim (stepRefStack mode R p.1 p.2).1 (stepKeyedOpNet mode net p.1 p.2).1.eraseKeys := by
        rw [(theorem_eraseKeys_stepKeyedOpNet mode net p.1 p.2).1]; exact (theorem_pureFPlus_refStack_all9_step_bisim mode hBis p.1 p.2).1
      have ⟨hROr, hREq⟩ := ih _ _ (theorem_stepKeyedOpNet_preserves_lineage mode hLin p.1 p.2) hBis1 hCRest
      exact ⟨fun k hk => (by cases k with | zero => exact hSOr | succ k' => exact hROr k' (Nat.lt_of_succ_lt_succ hk)),
             by unfold runKeyedOpSchedByKey runKeyedOpSched; dsimp only; rw [hSEq, hREq]⟩
  have hBis0 : PureFPlusRefBisim (translateRefStack ct) (translateKeyedOpNet ct).eraseKeys := by
    rw [theorem_eraseKeys_translate]; exact theorem_translate_pureFPlusRefBisim ct
  have ⟨hSteps, hSchedEq⟩ := hGo s _ _ (theorem_translate_hasConsistentKeyLineage ct) hBis0 hR4
  have hLock := theorem_all_closed_utlc_all_schedules_keyed_opNet_refStack_bisim mode ct s
  exact ⟨hSteps, hSchedEq, hSchedEq ▸ hLock.1, hSchedEq ▸ hLock.2.1, hSchedEq ▸ hLock.2.2.2.1.symm⟩

end OnlineTraceFaithfulBridge


/-! ============================================================================
    SECTION 7 — Zero-Foundation (`∅`) Pure-Kernel `ExecKeyedOpNet` Witnesses
                (`C2 C2`, `C2 C3`, `C2 C2 I`, `C2 C2 K`, `C2 C2 D`, All-9-Rules)
                & Track 68A1 Master Capstone
    ============================================================================ -/

section PureKernelWitnessesAndCapstone

/-- Computable dyadic rational `num / 2^exp` (zero quotient, pure kernel!). -/
structure Dyad where
  num : Nat
  exp : Nat
  deriving DecidableEq, Repr
def Dyad.beq (a b : Dyad) : Bool := Nat.beq a.num b.num && Nat.beq a.exp b.exp
def Dyad.norm : Nat → Nat → Dyad
  | 0, _ => ⟨0, 0⟩ | n, 0 => ⟨n, 0⟩
  | n, e + 1 => if Nat.beq (Nat.mod n 2) 0 then Dyad.norm (Nat.div n 2) e else ⟨n, Nat.add e 1⟩
def Dyad.zero : Dyad := ⟨0, 0⟩
def Dyad.one : Dyad := ⟨1, 0⟩
def Dyad.two : Dyad := ⟨2, 0⟩
def Dyad.isZero (d : Dyad) : Bool := Nat.beq d.num 0
def Dyad.le (a b : Dyad) : Bool :=
  if Nat.beq a.exp b.exp then Nat.ble a.num b.num
  else if Nat.ble a.exp b.exp then Nat.ble (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num
  else Nat.ble a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))
def Dyad.lt (a b : Dyad) : Bool :=
  if Nat.beq a.exp b.exp then Nat.blt a.num b.num
  else if Nat.ble a.exp b.exp then Nat.blt (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num
  else Nat.blt a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))
def Dyad.add (a b : Dyad) : Dyad :=
  if Nat.beq a.exp b.exp then Dyad.norm (Nat.add a.num b.num) a.exp
  else if Nat.ble a.exp b.exp then Dyad.norm (Nat.add (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num) b.exp
  else Dyad.norm (Nat.add a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))) a.exp
def Dyad.sub (a b : Dyad) : Dyad :=
  if Nat.beq a.exp b.exp then Dyad.norm (Nat.sub a.num b.num) a.exp
  else if Nat.ble a.exp b.exp then Dyad.norm (Nat.sub (Nat.mul a.num (Nat.pow 2 (Nat.sub b.exp a.exp))) b.num) b.exp
  else Dyad.norm (Nat.sub a.num (Nat.mul b.num (Nat.pow 2 (Nat.sub a.exp b.exp)))) a.exp
def Dyad.scalePow2 (d : Dyad) (s : Int) : Dyad :=
  if Nat.beq d.num 0 then Dyad.zero
  else match s with
    | Int.ofNat 0 => d
    | Int.ofNat k => if Nat.ble k d.exp then Dyad.norm d.num (Nat.sub d.exp k) else ⟨Nat.mul d.num (Nat.pow 2 (Nat.sub k d.exp)), 0⟩
    | Int.negSucc k => Dyad.norm d.num (Nat.add (Nat.add d.exp k) 1)

def intBeq : Int → Int → Bool | Int.ofNat a, Int.ofNat b => Nat.beq a b | Int.negSucc a, Int.negSucc b => Nat.beq a b | _, _ => false
def intNeg : Int → Int | Int.ofNat 0 => Int.ofNat 0 | Int.ofNat (k + 1) => Int.negSucc k | Int.negSucc k => Int.ofNat (Nat.add k 1)
def intAdd : Int → Int → Int
  | Int.ofNat 0, y => y | x, Int.ofNat 0 => x
  | Int.ofNat a, Int.ofNat b => Int.ofNat (Nat.add a b)
  | Int.negSucc a, Int.negSucc b => Int.negSucc (Nat.add (Nat.add a b) 1)
  | Int.ofNat a, Int.negSucc b => if Nat.ble (Nat.add b 1) a then Int.ofNat (Nat.sub a (Nat.add b 1)) else Int.negSucc (Nat.sub b a)
  | Int.negSucc a, Int.ofNat b => if Nat.ble (Nat.add a 1) b then Int.ofNat (Nat.sub b (Nat.add a 1)) else Int.negSucc (Nat.sub a b)

/-- Piecewise-affine dyadic Thompson-`F+` homeomorphism (zero quotient, pure kernel!). -/
abbrev PAHomeo := List (Option Dyad × Int)
def paPush (seg : Option Dyad × Int) (acc : PAHomeo) : PAHomeo :=
  match seg with
  | (some dx, s) =>
    if dx.isZero then acc
    else match acc with
      | (some dx0, s0) :: rest => if intBeq s0 s then (some (Dyad.add dx0 dx), s0) :: rest else (some dx, s) :: acc
      | _ => (some dx, s) :: acc
  | (none, s) => match acc with
    | (some _, s0) :: rest => if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc
    | (none, s0) :: rest => if intBeq s0 s then (none, s0) :: rest else (none, s) :: acc
    | [] => [(none, s)]

def paId : PAHomeo := [(none, 0)]
def paGenx : PAHomeo := [(some Dyad.one, 1), (none, 0)]
def paGenX : PAHomeo := [(some Dyad.two, -1), (none, 0)]
def paInvGo : PAHomeo → PAHomeo → PAHomeo
  | [], acc => acc.reverse
  | (none, s) :: rest, acc => paInvGo rest (paPush (none, intNeg s) acc)
  | (some dx, s) :: rest, acc => paInvGo rest (paPush (some (dx.scalePow2 s), intNeg s) acc)
def paInv : PAHomeo → PAHomeo | [(none, 0)] => [(none, 0)] | pa => paInvGo pa []
def paLift : PAHomeo → PAHomeo
  | [(none, 0)] => [(none, 0)] | (some dx, Int.ofNat 0) :: rest => (some (Dyad.add Dyad.one dx), 0) :: rest | pa => (some Dyad.one, 0) :: pa
def paCompGo : Nat → PAHomeo → Option Dyad → PAHomeo → Option Dyad → PAHomeo → PAHomeo
  | 0, _, _, _, _, acc | _ + 1, [], _, _, _, acc | _ + 1, _, _, [], _, acc => acc.reverse
  | fuel + 1, (_, su) :: urest, uRem, (_, sv) :: vrest, vRem, acc =>
    let s := intAdd su sv
    match uRem, vRem with
    | none, none => (paPush (none, s) acc).reverse
    | none, some vr =>
      let acc' := paPush (some (vr.scalePow2 (intNeg su)), s) acc
      match vrest with | [] => acc'.reverse | (vn, _) :: _ => paCompGo fuel ((none, su) :: urest) none vrest vn acc'
    | some ur, none =>
      let acc' := paPush (some ur, s) acc
      match urest with | [] => acc'.reverse | (un, _) :: _ => paCompGo fuel urest un ((none, sv) :: vrest) none acc'
    | some ur, some vr =>
      let udy := ur.scalePow2 su
      if Dyad.lt udy vr then
        let acc' := paPush (some ur, s) acc
        match urest with | [] => acc'.reverse | (un, _) :: _ => paCompGo fuel urest un ((some vr, sv) :: vrest) (some (Dyad.sub vr udy)) acc'
      else if Dyad.lt vr udy then
        let dx := vr.scalePow2 (intNeg su); let acc' := paPush (some dx, s) acc
        match vrest with | [] => acc'.reverse | (vn, _) :: _ => paCompGo fuel ((some ur, su) :: urest) (some (Dyad.sub ur dx)) vrest vn acc'
      else
        let acc' := paPush (some ur, s) acc
        match urest, vrest with | (un, _) :: _, (vn, _) :: _ => paCompGo fuel urest un vrest vn acc' | _, _ => acc'.reverse
def paComp (u v : PAHomeo) : PAHomeo :=
  match u, v with
  | [(none, 0)], _ => v | _, [(none, 0)] => u
  | (ur, _) :: _, (vr, _) :: _ => paCompGo (Nat.add (Nat.add u.length v.length) 2) u ur v vr [] | _, _ => paId
def paEvalGo (x0 y0 pt : Dyad) : PAHomeo → Dyad
  | [] => y0 | (none, s) :: _ => Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s)
  | (some dx, s) :: rest =>
    let x1 := Dyad.add x0 dx
    if Dyad.le pt x1 then Dyad.add y0 ((Dyad.sub pt x0).scalePow2 s) else paEvalGo x1 (Dyad.add y0 (dx.scalePow2 s)) pt rest
def paEval (pa : PAHomeo) (pt : Dyad) : Dyad := paEvalGo Dyad.zero Dyad.zero pt pa
def paIterGenx : Nat → PAHomeo | 0 => paId | k + 1 => paComp (paIterGenx k) paGenx
def paBridge (mode : BridgeMode) (w : PAHomeo) : PAHomeo :=
  match mode with
  | .bf => paComp (paLift w) paGenX
  | .nb => if Dyad.le (paEval w Dyad.one) Dyad.one then paComp paGenX w else paComp (paLift w) paGenX
def paDupLamFan (wb w : PAHomeo) : PAHomeo := paComp paGenx (paLift (paComp wb (paInv w)))

/-- Proof-erased free-group words & fan keys for sub-second pure-kernel `{}` evaluation. -/
abbrev RawWord := List ((Nat × Bool) × Bool)
abbrev RawFanKey := Nat × RawWord

def rawCancelPair (a b : (Nat × Bool) × Bool) : Bool :=
  Nat.beq a.1.1 b.1.1 && (a.1.2 == b.1.2) && (a.2 == !b.2)
def rawConsReduce (l : (Nat × Bool) × Bool) : RawWord → RawWord
  | [] => [l] | a :: rest => if rawCancelPair l a then rest else l :: a :: rest
def rawReduce : RawWord → RawWord | [] => [] | l :: rest => rawConsReduce l (rawReduce rest)
def rawFgMul (u v : RawWord) : RawWord := rawReduce (u ++ v)
def rawFgConj (h x : RawWord) : RawWord := rawFgMul (rawFgMul h x) (rawInv h)
def rawSocketElem (k : RawFanKey) (slot : Bool) : RawWord := rawFgConj k.2 [((k.1, slot), true)]
def rawCommLow (H L : RawFanKey) (slot : Bool) : RawFanKey := (L.1, rawFgMul (rawSocketElem H slot) L.2)
def rawCommChildKeys (uHigh : Bool) (kP kN : RawFanKey) : RawFanKey × RawFanKey × RawFanKey × RawFanKey :=
  if uHigh then (rawCommLow kP kN false, rawCommLow kP kN true, kP, kP)
  else (kN, kN, rawCommLow kN kP false, rawCommLow kN kP true)
def rawWordBeq : RawWord → RawWord → Bool
  | [], [] => true
  | ((o1, s1), p1) :: r1, ((o2, s2), p2) :: r2 => Nat.beq o1 o2 && (s1 == s2) && (p1 == p2) && rawWordBeq r1 r2
  | _, _ => false
def rawKeyBeq (a b : RawFanKey) : Bool := Nat.beq a.1 b.1 && rawWordBeq a.2 b.2
def rawCheckDisjointOriginRank4 (H L : RawFanKey) : Bool :=
  !Nat.beq H.1 L.1 &&
    (wordAvoidsOrigin H.1 (rawFgMul (rawInv H.2) L.2) || wordAvoidsOrigin L.1 (rawFgMul (rawInv L.2) H.2))

/-- Exact soundness bridge from the pure-kernel checker `rawCheckDisjointOriginRank4` to `CommRank4Free`! -/
theorem theorem_rawCheckDisjointOriginRank4_sound (H L : NatFanKey)
    (h : rawCheckDisjointOriginRank4 (H.origin, H.prefixElem.word) (L.origin, L.prefixElem.word) = true) :
    CommRank4Free natOrigGen H L := by
  have hCP : ∀ a b : (Nat × Bool) × Bool, rawCancelPair a b = isCancelPair a b := fun ⟨⟨o1, s1⟩, p1⟩ ⟨⟨o2, s2⟩, p2⟩ => by
    unfold rawCancelPair; cases h1 : isCancelPair ((o1, s1), p1) ((o2, s2), p2) with
    | true =>
      have heq := (isCancelPair_eq_true_iff _ _).mp h1
      simp only [signedInv, Prod.mk.injEq] at heq; rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      simp only [Nat.beq_refl, beq_self_eq_true, Bool.and_self]
    | false =>
      have hne := (isCancelPair_eq_false_iff _ _).mp h1
      by_cases ho : o1 = o2
      · subst ho; by_cases hs : s1 = s2
        · subst hs; by_cases hp : p1 = !p2
          · subst hp; exact False.elim (hne rfl)
          · cases p1 <;> cases p2 <;> first | exact False.elim (hp rfl) | (simp only [Nat.beq_refl]; cases s1 <;> decide)
        · cases s1 <;> cases s2 <;> first | exact False.elim (hs rfl) | (simp only [Nat.beq_refl]; cases p1 <;> cases p2 <;> decide)
      · rw [(natBeq_eq_false_iff o1 o2).mpr ho]; rfl
  have hRed : ∀ w : RawWord, rawReduce w = reduce w := fun w => by
    induction w with
    | nil => rfl
    | cons l r ih =>
      unfold rawReduce reduce; rw [ih]; cases reduce r with
      | nil => rfl
      | cons a tl => dsimp only [rawConsReduce, consReduce]; rw [hCP l a]; cases isCancelPair l a <;> rfl
  apply theorem_checkDisjointOriginRank4_sound
  unfold checkDisjointOriginRank4; unfold rawCheckDisjointOriginRank4 rawFgMul at h
  rwa [fgMul_word, fgInv_word, fgMul_word, fgInv_word, ← hRed, ← hRed]

def slotBeq : PortSlot → PortSlot → Bool | .p0, .p0 | .p1, .p1 | .p2, .p2 => true | _, _ => false
def epBeq : PortEndpoint → PortEndpoint → Bool
  | .root, .root => true | .node a sa, .node b sb => Nat.beq a b && slotBeq sa sb | .sock a, .sock b => Nat.beq a b | _, _ => false
def ruleBeq : Rule9 → Rule9 → Bool
  | .eraEra, .eraEra | .eraApp, .eraApp | .eraDupNeg, .eraDupNeg | .lamEra, .lamEra | .dupPosEra, .dupPosEra
  | .beta, .beta | .dupApp, .dupApp | .dupLam, .dupLam | .dupAnn, .dupAnn | .dupComm, .dupComm => true | _, _ => false
def optRuleBeq : Option Rule9 → Option Rule9 → Bool | none, none => true | some a, some b => ruleBeq a b | _, _ => false
def detachAux4Fast (uid vid : Nat) : PortEndpoint → PortEndpoint
  | .node nid sl =>
    if Nat.beq nid uid then match sl with | .p1 => .sock 0 | .p2 => .sock 1 | .p0 => .node nid sl
    else if Nat.beq nid vid then match sl with | .p1 => .sock 2 | .p2 => .sock 3 | .p0 => .node nid sl
    else .node nid sl
  | ep => ep

structure ExecKeyedNode where
  id : Nat
  tag : NodeTag
  origin : Nat
  fanWire : PAHomeo
  key : RawFanKey
structure ExecOpWire where
  src : PortEndpoint
  dst : PortEndpoint
  weight : PAHomeo
structure ExecKeyedOpNet where
  nodes : List ExecKeyedNode
  wires : List ExecOpWire
  nextId : Nat
  nextOrigin : Nat
  eventClock : Nat
structure ExecKeyedCompileState where
  nodes : List ExecKeyedNode
  wires : List ExecOpWire
  nextId : Nat
  nextOrigin : Nat

def ExecKeyedCompileState.addNode (st : ExecKeyedCompileState) (tag : NodeTag) (orig : Nat) : ExecKeyedCompileState × Nat :=
  let nid := st.nextId
  (⟨⟨nid, tag, orig, paId, (orig, [])⟩ :: st.nodes, st.wires, Nat.add nid 1,
    if Nat.beq orig 0 then st.nextOrigin else max st.nextOrigin (Nat.add orig 1)⟩, nid)
def ExecKeyedCompileState.addWire (st : ExecKeyedCompileState) (src dst : PortEndpoint) (w : PAHomeo) : ExecKeyedCompileState :=
  { st with wires := ⟨src, dst, w⟩ :: st.wires }

def wireVarUsesExecKeyed (srcEp : PortEndpoint) (uses : List (PortEndpoint × Nat)) (st : ExecKeyedCompileState) : ExecKeyedCompileState :=
  match uses with
  | [] => let (st1, eid) := st.addNode (.negTag .eraNeg) 0; st1.addWire srcEp (.node eid .p0) paId
  | [(ep, k)] => st.addWire srcEp ep (paIterGenx k)
  | (ep1, k1) :: rest =>
    let orig := st.nextOrigin; let (st1, dupId) := st.addNode (.negTag .dupNeg) orig
    wireVarUsesExecKeyed (.node dupId .p2) rest ((st1.addWire srcEp (.node dupId .p0) paId).addWire (.node dupId .p1) ep1 (paIterGenx k1))

def compileExecKeyedRec (t : UTLC) (st : ExecKeyedCompileState) : CompilePlug × List (Nat × PortEndpoint × Nat) × ExecKeyedCompileState :=
  match t with
  | .var k => (.var k, [], st)
  | .lam body =>
    let (st1, lid) := st.addNode (.posTag .lam) 0; let (bodyPlug, bodyEnv, st2) := compileExecKeyedRec body st1
    let (envWithBody, st3) := match bodyPlug with | .port ep => (bodyEnv, st2.addWire ep (.node lid .p2) paId) | .var k => ((k, .node lid .p2, 0) :: bodyEnv, st2)
    (.port (.node lid .p0),
     envWithBody.filterMap (fun e => if Nat.beq e.1 0 then none else some (Nat.sub e.1 1, e.2.1, Nat.add e.2.2 1)),
     wireVarUsesExecKeyed (.node lid .p1) (envWithBody.filterMap (fun e => if Nat.beq e.1 0 then some (e.2.1, e.2.2) else none)) st3)
  | .app fn arg =>
    let (st1, aid) := st.addNode (.negTag .app) 0; let (fnPlug, fnEnv, st2) := compileExecKeyedRec fn st1
    let (argPlug, argEnv, st3) := compileExecKeyedRec arg st2
    let (env1, st4) := match fnPlug with | .port ep => (fnEnv, st3.addWire ep (.node aid .p0) paId) | .var k => ((k, .node aid .p0, 0) :: fnEnv, st3)
    let (env2, st5) := match argPlug with | .port ep => (argEnv, st4.addWire ep (.node aid .p1) paId) | .var k => ((k, .node aid .p1, 0) :: argEnv, st4)
    (.port (.node aid .p2), env1 ++ env2, st5)

def translateExecKeyedOpNet (t : UTLC) : ExecKeyedOpNet :=
  let res := compileExecKeyedRec t ⟨[], [], 0, 1⟩
  let stF := match res.1 with | .port ep => res.2.2.addWire ep .root paId | .var _ => res.2.2
  ⟨stF.nodes, stF.wires, stF.nextId, stF.nextOrigin, 0⟩

def findExecKeyedNode : List ExecKeyedNode → Nat → Option ExecKeyedNode
  | [], _ => none | nd :: rest, i => if Nat.beq nd.id i then some nd else findExecKeyedNode rest i
def splitNodes2EKGo (uid vid : Nat) : List ExecKeyedNode → Option ExecKeyedNode → Option ExecKeyedNode → List ExecKeyedNode → Option ExecKeyedNode × Option ExecKeyedNode × List ExecKeyedNode
  | [], uo, vo, acc => (uo, vo, acc)
  | nd :: rest, uo, vo, acc =>
    if Nat.beq nd.id uid then splitNodes2EKGo uid vid rest (some nd) vo acc
    else if Nat.beq nd.id vid then splitNodes2EKGo uid vid rest uo (some nd) acc
    else splitNodes2EKGo uid vid rest uo vo (nd :: acc)
def splitMainWireEKGo (uid vid : Nat) (pu pv : PortEndpoint) : List ExecOpWire → Option ExecOpWire → List ExecOpWire → List ExecOpWire → Option ExecOpWire × List ExecOpWire × List ExecOpWire
  | [], emo, sAcc, fAcc => (emo, sAcc.reverse, fAcc.reverse)
  | e :: rest, emo, sAcc, fAcc =>
    if epBeq e.src pu && epBeq e.dst pv then
      splitMainWireEKGo uid vid pu pv rest (match emo with | some _ => emo | none => some e) sAcc fAcc
    else
      let s' := detachAux4Fast uid vid e.src; let d' := detachAux4Fast uid vid e.dst; let e' : ExecOpWire := ⟨s', d', e.weight⟩
      if isSockEp s' || isSockEp d' then splitMainWireEKGo uid vid pu pv rest emo (e' :: sAcc) fAcc else splitMainWireEKGo uid vid pu pv rest emo sAcc (e' :: fAcc)
def splitSocketEKGo (s : PortEndpoint) : List ExecOpWire → Option ExecOpWire → Option ExecOpWire → List ExecOpWire → Option ExecOpWire × Option ExecOpWire × List ExecOpWire
  | [], inc, out, acc => (inc, out, acc.reverse)
  | e :: rest, inc, out, acc =>
    let isS := epBeq e.src s; let isD := epBeq e.dst s
    if isS || isD then
      splitSocketEKGo s rest (match inc with | some _ => inc | none => if isD then some e else none)
        (match out with | some _ => out | none => if isS then some e else none) acc
    else splitSocketEKGo s rest inc out (e :: acc)
def contractOneSocketEK (sid : Nat) (ws : List ExecOpWire) : List ExecOpWire :=
  let s := PortEndpoint.sock sid
  match splitSocketEKGo s ws none none [] with
  | (some e1, some e2, rest) => if epBeq e1.src s || epBeq e2.dst s then rest else ⟨e1.src, e2.dst, paComp e1.weight e2.weight⟩ :: rest
  | (_, _, rest) => rest
def contractSockets4EK (ws : List ExecOpWire) : List ExecOpWire :=
  contractOneSocketEK 3 (contractOneSocketEK 2 (contractOneSocketEK 1 (contractOneSocketEK 0 ws)))

/-- Single-step pure-kernel `ExecKeyedOpNet` reducer returning `(net', rule, keyAgreeOk, rank4Ok, nonEmptyPrefixPN)`. -/
def stepExecKeyedOpNet (mode : BridgeMode) (net : ExecKeyedOpNet) (uid vid : Nat) :
    ExecKeyedOpNet × Option Rule9 × Bool × Bool × Bool :=
  let pu := PortEndpoint.node uid .p0; let pv := PortEndpoint.node vid .p0
  match splitNodes2EKGo uid vid net.nodes none none [], splitMainWireEKGo uid vid pu pv net.wires none [] [] with
  | (some u, some v, baseNodes), (some em, sockWires, freeWires) =>
    let w := em.weight; let n0 := net.nextId; let n1 := Nat.add n0 1; let n2 := Nat.add n0 2; let n3 := Nat.add n0 3
    let fin (ns : List ExecKeyedNode) (nw : List ExecOpWire) (nid' : Nat) (rl : Rule9) (kOk r4Ok neP : Bool) :=
      (⟨ns, contractSockets4EK (nw ++ sockWires) ++ freeWires, nid', net.nextOrigin, Nat.add net.eventClock 1⟩, some rl, kOk, r4Ok, neP)
    match u.tag, v.tag with
    | .posTag .eraPos, .negTag .eraNeg => fin baseNodes [] n0 .eraEra true true false
    | .posTag .eraPos, .negTag .app => fin (⟨n0, .negTag .eraNeg, 0, paId, (0, [])⟩ :: ⟨n1, .posTag .eraPos, 0, paId, (0, [])⟩ :: baseNodes) [⟨.sock 2, .node n0 .p0, paId⟩, ⟨.node n1 .p0, .sock 3, paId⟩] n2 .eraApp true true false
    | .posTag .eraPos, .negTag .dupNeg => fin (⟨n0, .posTag .eraPos, 0, paId, (0, [])⟩ :: ⟨n1, .posTag .eraPos, 0, paId, (0, [])⟩ :: baseNodes) [⟨.node n0 .p0, .sock 2, paId⟩, ⟨.node n1 .p0, .sock 3, paId⟩] n2 .eraDupNeg true true false
    | .posTag .lam, .negTag .eraNeg => fin (⟨n0, .posTag .eraPos, 0, paId, (0, [])⟩ :: ⟨n1, .negTag .eraNeg, 0, paId, (0, [])⟩ :: baseNodes) [⟨.node n0 .p0, .sock 0, paId⟩, ⟨.sock 1, .node n1 .p0, paId⟩] n2 .lamEra true true false
    | .posTag .dupPos, .negTag .eraNeg => fin (⟨n0, .negTag .eraNeg, 0, paId, (0, [])⟩ :: ⟨n1, .negTag .eraNeg, 0, paId, (0, [])⟩ :: baseNodes) [⟨.sock 0, .node n0 .p0, paId⟩, ⟨.sock 1, .node n1 .p0, paId⟩] n2 .dupPosEra true true false
    | .posTag .lam, .negTag .app =>
      let B := paBridge mode w; fin baseNodes [⟨.sock 2, .sock 0, paInv B⟩, ⟨.sock 1, .sock 3, B⟩] n0 .beta true true false
    | .posTag .dupPos, .negTag .dupNeg =>
      let uPt := paEval u.fanWire Dyad.one; let vPt := paEval v.fanWire Dyad.one
      let wUPt := paEval w uPt; let isAnn := Dyad.beq wUPt vPt
      let kOk := (isAnn == rawKeyBeq u.key v.key)
      let neP := !u.key.2.isEmpty || !v.key.2.isEmpty
      if isAnn then fin baseNodes [⟨.sock 0, .sock 2, w⟩, ⟨.sock 1, .sock 3, w⟩] n0 .dupAnn kOk true neP
      else
        let r4Ok := rawCheckDisjointOriginRank4 u.key v.key
        let wN := paComp v.fanWire (paInv w); let wP := paComp u.fanWire w
        let (kcn0, kcn1, kcp0, kcp1) := rawCommChildKeys (Dyad.lt vPt wUPt) u.key v.key
        fin (⟨n0, .negTag .dupNeg, v.origin, wN, kcn0⟩ :: ⟨n1, .negTag .dupNeg, v.origin, wN, kcn1⟩ ::
             ⟨n2, .posTag .dupPos, u.origin, wP, kcp0⟩ :: ⟨n3, .posTag .dupPos, u.origin, wP, kcp1⟩ :: baseNodes)
          [⟨.sock 0, .node n0 .p0, paId⟩, ⟨.sock 1, .node n1 .p0, paId⟩, ⟨.node n2 .p0, .sock 2, paId⟩, ⟨.node n3 .p0, .sock 3, paId⟩,
           ⟨.node n0 .p1, .node n2 .p1, w⟩, ⟨.node n0 .p2, .node n3 .p1, w⟩, ⟨.node n1 .p1, .node n2 .p2, w⟩, ⟨.node n1 .p2, .node n3 .p2, w⟩]
          (Nat.add n0 4) .dupComm kOk r4Ok neP
    | .posTag .dupPos, .negTag .app =>
      let wNew := paComp u.fanWire w
      fin (⟨n0, .negTag .app, 0, paId, (0, [])⟩ :: ⟨n1, .negTag .app, 0, paId, (0, [])⟩ ::
           ⟨n2, .negTag .dupNeg, u.origin, wNew, u.key⟩ :: ⟨n3, .posTag .dupPos, u.origin, wNew, u.key⟩ :: baseNodes)
        [⟨.sock 0, .node n0 .p0, w⟩, ⟨.sock 1, .node n1 .p0, w⟩, ⟨.sock 2, .node n2 .p0, paId⟩, ⟨.node n3 .p0, .sock 3, paId⟩,
         ⟨.node n2 .p1, .node n0 .p1, paId⟩, ⟨.node n2 .p2, .node n1 .p1, paId⟩, ⟨.node n0 .p2, .node n3 .p1, paId⟩, ⟨.node n1 .p2, .node n3 .p2, paId⟩]
        (Nat.add n0 4) .dupApp true true false
    | .posTag .lam, .negTag .dupNeg =>
      let wNew := paDupLamFan v.fanWire w
      fin (⟨n0, .posTag .lam, 0, paId, (0, [])⟩ :: ⟨n1, .posTag .lam, 0, paId, (0, [])⟩ ::
           ⟨n2, .posTag .dupPos, v.origin, wNew, v.key⟩ :: ⟨n3, .negTag .dupNeg, v.origin, wNew, v.key⟩ :: baseNodes)
        [⟨.node n0 .p0, .sock 2, w⟩, ⟨.node n1 .p0, .sock 3, w⟩, ⟨.node n2 .p0, .sock 0, paId⟩, ⟨.sock 1, .node n3 .p0, paId⟩,
         ⟨.node n0 .p1, .node n2 .p1, paId⟩, ⟨.node n1 .p1, .node n2 .p2, paId⟩, ⟨.node n3 .p1, .node n0 .p2, paId⟩, ⟨.node n3 .p2, .node n1 .p2, paId⟩]
        (Nat.add n0 4) .dupLam true true false
    | _, _ => (net, none, true, true, false)
  | _, _ => (net, none, true, true, false)

def isActivePairTags : NodeTag → NodeTag → Bool
  | .posTag .eraPos, .negTag .eraNeg | .posTag .eraPos, .negTag .app | .posTag .eraPos, .negTag .dupNeg
  | .posTag .lam, .negTag .eraNeg | .posTag .dupPos, .negTag .eraNeg | .posTag .lam, .negTag .app
  | .posTag .dupPos, .negTag .dupNeg | .posTag .dupPos, .negTag .app | .posTag .lam, .negTag .dupNeg => true | _, _ => false

def firstActivePairEK (nodes : List ExecKeyedNode) : List ExecOpWire → Option (Nat × Nat)
  | [] => none
  | e :: rest => match e.src, e.dst with
    | .node u .p0, .node v .p0 => match findExecKeyedNode nodes u, findExecKeyedNode nodes v with
      | some nu, some nv => if isActivePairTags nu.tag nv.tag then some (u, v) else firstActivePairEK nodes rest
      | _, _ => firstActivePairEK nodes rest
    | _, _ => firstActivePairEK nodes rest

def pickActivePairEK (lifo : Bool) (net : ExecKeyedOpNet) : Option (Nat × Nat) :=
  firstActivePairEK net.nodes (if lifo then net.wires.reverse else net.wires)

def anyFanPtDiff : List ExecKeyedNode → List ExecKeyedNode → Bool
  | [], [] => false
  | a :: as, b :: bs => !Dyad.beq (paEval a.fanWire Dyad.one) (paEval b.fanWire Dyad.one) || anyFanPtDiff as bs
  | _, _ => true

structure DualKeyRes where
  steps : Nat
  halted : Bool
  annCnt : Nat
  commCnt : Nat
  keyMismatches : Nat
  badRank4 : Nat
  bfNbRuleDiff : Nat
  bfNbDiv : Nat
  neAnnCnt : Nat
  neCommCnt : Nat
  ruleLog : List Rule9

structure DualKeySummary where
  steps : Nat
  halted : Bool
  annCnt : Nat
  commCnt : Nat
  keyMismatches : Nat
  badRank4 : Nat
  bfNbRuleDiff : Nat
  bfNbDiv : Nat
  neAnnCnt : Nat
  neCommCnt : Nat
  deriving DecidableEq

def dualKeyStats (r : DualKeyRes) : DualKeySummary :=
  ⟨r.steps, r.halted, r.annCnt, r.commCnt, r.keyMismatches, r.badRank4, r.bfNbRuleDiff, r.bfNbDiv, r.neAnnCnt, r.neCommCnt⟩

def runExecKeyedDualGo (lifo : Bool) :
    Nat → ExecKeyedOpNet → ExecKeyedOpNet →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Rule9 → DualKeyRes
  | 0, eNB, _, steps, ann, comm, kMis, bR4, rDiff, div, neA, neC, log =>
    ⟨steps, (pickActivePairEK false eNB).isNone, ann, comm, kMis, bR4, rDiff, div, neA, neC, log.reverse⟩
  | fuel + 1, eNB, eBF, steps, ann, comm, kMis, bR4, rDiff, div, neA, neC, log =>
    match pickActivePairEK lifo eNB with
    | none => ⟨steps, true, ann, comm, kMis, bR4, rDiff, div, neA, neC, log.reverse⟩
    | some (uid, vid) =>
      match stepExecKeyedOpNet .nb eNB uid vid, stepExecKeyedOpNet .bf eBF uid vid with
      | (eNB1, rNB, kNB, r4NB, neNB), (eBF1, rBF, kBF, r4BF, _) =>
        let kMis' := if kNB && kBF then kMis else Nat.add kMis 1
        let bR4' := if r4NB && r4BF then bR4 else Nat.add bR4 1
        let rDiff' := if optRuleBeq rNB rBF then rDiff else Nat.add rDiff 1
        let div' := if anyFanPtDiff eNB1.nodes eBF1.nodes then Nat.add div 1 else div
        match rNB with
        | some .dupAnn =>
          runExecKeyedDualGo lifo fuel eNB1 eBF1 (Nat.add steps 1) (Nat.add ann 1) comm kMis' bR4' rDiff' div'
            (if neNB then Nat.add neA 1 else neA) neC (.dupAnn :: log)
        | some .dupComm =>
          runExecKeyedDualGo lifo fuel eNB1 eBF1 (Nat.add steps 1) ann (Nat.add comm 1) kMis' bR4' rDiff' div'
            neA (if neNB then Nat.add neC 1 else neC) (.dupComm :: log)
        | some r => runExecKeyedDualGo lifo fuel eNB1 eBF1 (Nat.add steps 1) ann comm kMis' bR4' rDiff' div' neA neC (r :: log)
        | none => runExecKeyedDualGo lifo fuel eNB1 eBF1 (Nat.add steps 1) ann comm kMis' bR4' rDiff' div' neA neC log

def runExecKeyedDual (t : UTLC) (lifo : Bool) (fuel : Nat) : DualKeyRes :=
  let e0 := translateExecKeyedOpNet t; runExecKeyedDualGo lifo fuel e0 e0 0 0 0 0 0 0 0 0 0 []

/-- Closed UTLC multi-`COMM` & all-9-rule benchmark suite. -/
def utI : UTLC := .lam (.var 0)
def utK : UTLC := .lam (.lam (.var 1))
def utKI : UTLC := .lam (.lam (.var 0))
def utD : UTLC := .lam (.app (.var 0) (.var 0))
def utC2 : UTLC := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
def utC3 : UTLC := .lam (.lam (.app (.var 1) (.app (.var 1) (.app (.var 1) (.var 0)))))
def utKII : UTLC := .app (.app utK utI) utI
def utDeltaK : UTLC := .app utD utK
def utC2C2 : UTLC := .app utC2 utC2
def utC2C3 : UTLC := .app utC2 utC3
def utC2C2I : UTLC := .app (.app utC2 utC2) utI
def utC2C2K : UTLC := .app (.app utC2 utC2) utK
def utC2C2D : UTLC := .app (.app utC2 utC2) utD
def utEraMix : UTLC := .app (.lam (.app utKI (.var 0))) (.lam (.app (.var 0) (.var 0)))
def utEraApp : UTLC := .app (.app utK utI) (.app utI utI)

def collectKeyRuleLog (acc : Bool × List Rule9) (r : DualKeyRes) : Bool × List Rule9 :=
  (acc.1 && Nat.beq r.keyMismatches 0 && Nat.beq r.badRank4 0 && Nat.beq r.bfNbRuleDiff 0, r.ruleLog ++ acc.2)

def checkAll9RulesKeyRank4 : Bool :=
  let (ok, combined) :=
    collectKeyRuleLog (collectKeyRuleLog (collectKeyRuleLog (collectKeyRuleLog
      (collectKeyRuleLog (true, []) (runExecKeyedDual utKII false 10))
      (runExecKeyedDual utDeltaK false 10))
      (runExecKeyedDual utEraMix false 12))
      (runExecKeyedDual utEraApp false 12))
      (runExecKeyedDual utC2C2 false 20)
  let all10 : List Rule9 := [.eraEra, .eraApp, .eraDupNeg, .lamEra, .dupPosEra, .beta, .dupApp, .dupLam, .dupAnn, .dupComm]
  ok && all10.all (fun rl => combined.any (fun x => ruleBeq x rl))

/-- Pure-kernel (`∅`) witness: `C2 C2` FIFO dual `NB`+`BF` trace (14 steps, 3 ANN, 1 COMM, 0 key mismatches, 0 Rank4 failures). -/
theorem witness_C2C2_fifo_key_rank4 :
    dualKeyStats (runExecKeyedDual utC2C2 false 20) = ⟨14, true, 3, 1, 0, 0, 0, 0, 0, 0⟩ := by
  decide +kernel

/-- Pure-kernel (`∅`) witness: `C2 C2` LIFO dual `NB`+`BF` trace (14 steps, 3 ANN, 1 COMM, 0 key mismatches, 0 Rank4 failures). -/
theorem witness_C2C2_lifo_key_rank4 :
    dualKeyStats (runExecKeyedDual utC2C2 true 20) = ⟨14, true, 3, 1, 0, 0, 0, 0, 0, 0⟩ := by
  decide +kernel

/-- Pure-kernel (`∅`) witness: `C2 C3` FIFO multi-`COMM` dual `NB`+`BF` trace (19 steps, 4 ANN, 2 COMM, 0 key mismatches, 0 Rank4 failures). -/
theorem witness_C2C3_fifo_key_rank4 :
    dualKeyStats (runExecKeyedDual utC2C3 false 30) = ⟨19, true, 4, 2, 0, 0, 0, 0, 0, 0⟩ := by
  decide +kernel

/-- Pure-kernel (`∅`) witness: `C2 C2 I` FIFO trace (20 steps, 5 ANN / 2 non-empty word, 1 COMM, 3 `BF`≠`NB` point-divergences, 0 mismatches). -/
theorem witness_C2C2I_fifo_key_rank4 :
    dualKeyStats (runExecKeyedDual utC2C2I false 25) = ⟨20, true, 5, 1, 0, 0, 0, 3, 2, 0⟩ := by
  decide +kernel

/-- Pure-kernel (`∅`) witness: `C2 C2 I` LIFO trace (20 steps, 5 ANN / 2 non-empty word, 1 COMM, 5 `BF`≠`NB` point-divergences, 0 mismatches). -/
theorem witness_C2C2I_lifo_key_rank4 :
    dualKeyStats (runExecKeyedDual utC2C2I true 25) = ⟨20, true, 5, 1, 0, 0, 0, 5, 2, 0⟩ := by
  decide +kernel

/-- Pure-kernel (`∅`) witness: `C2 C2 K` FIFO trace (26 steps, 5 ANN / 2 non-empty word, 1 COMM, 9 `BF`≠`NB` point-divergences, 0 mismatches). -/
theorem witness_C2C2K_fifo_key_rank4 :
    dualKeyStats (runExecKeyedDual utC2C2K false 30) = ⟨26, true, 5, 1, 0, 0, 0, 9, 2, 0⟩ := by
  decide +kernel

/-- Pure-kernel (`∅`) witness: `C2 C2 D` FIFO deep multi-`COMM` trace (29 steps, 8 ANN / 5 non-empty word, 4 COMM / 3 non-empty word, 12 `BF`≠`NB` divergences, 0 mismatches). -/
theorem witness_C2C2D_fifo_key_rank4 :
    dualKeyStats (runExecKeyedDual utC2C2D false 40) = ⟨29, true, 8, 4, 0, 0, 0, 12, 5, 3⟩ := by
  decide +kernel

/-- Pure-kernel (`∅`) witness: ALL 10 `Rule9` constructors (all 9 S8S10 rules + `dupAnn` & `dupComm`) verified on `NB`+`BF` with 0 key mismatches & 0 Rank4 failures. -/
theorem witness_all_9_rules_key_rank4_coverage :
    checkAll9RulesKeyRank4 = true := by
  decide +kernel

/-- Combined pure-kernel (`∅`) multi-`COMM` & all-9-rules witness suite. -/
theorem witness_multiComm_BF_NB_key_rank4_suite :
    dualKeyStats (runExecKeyedDual utC2C2 false 20) = ⟨14, true, 3, 1, 0, 0, 0, 0, 0, 0⟩ ∧
    dualKeyStats (runExecKeyedDual utC2C2 true 20) = ⟨14, true, 3, 1, 0, 0, 0, 0, 0, 0⟩ ∧
    dualKeyStats (runExecKeyedDual utC2C3 false 30) = ⟨19, true, 4, 2, 0, 0, 0, 0, 0, 0⟩ ∧
    dualKeyStats (runExecKeyedDual utC2C2I false 25) = ⟨20, true, 5, 1, 0, 0, 0, 3, 2, 0⟩ ∧
    dualKeyStats (runExecKeyedDual utC2C2I true 25) = ⟨20, true, 5, 1, 0, 0, 0, 5, 2, 0⟩ ∧
    dualKeyStats (runExecKeyedDual utC2C2K false 30) = ⟨26, true, 5, 1, 0, 0, 0, 9, 2, 0⟩ ∧
    dualKeyStats (runExecKeyedDual utC2C2D false 40) = ⟨29, true, 8, 4, 0, 0, 0, 12, 5, 3⟩ ∧
    checkAll9RulesKeyRank4 = true :=
  ⟨witness_C2C2_fifo_key_rank4, witness_C2C2_lifo_key_rank4, witness_C2C3_fifo_key_rank4,
   witness_C2C2I_fifo_key_rank4, witness_C2C2I_lifo_key_rank4, witness_C2C2K_fifo_key_rank4,
   witness_C2C2D_fifo_key_rank4, witness_all_9_rules_key_rank4_coverage⟩

/-- **TRACK 68A1 MASTER CAPSTONE (`track68a1_opNet_free_group_key_ref_bridge_master`)**:
    End-to-end 100% constructive (`[propext, Quot.sound]` only) bridge assembling:
    1. Exact key-erasure commutation (`eraseKeys`) across translation and ALL 9/9 S8S10 rules (`BF` & `NB`),
    2. Universal 3-way `RefStackNet ↔ OpNet ↔ KeyedOpNet` lockstep for every closed UTLC term and schedule,
    3. Unconditional all-closed-UTLC, arbitrary-schedule, all-9/9-rule `HasConsistentKeyLineage` preservation
       and `ANN ⇒ k_P = k_N` (`pureFPlusOracle = refOracle = true ⇒ f2KeyOracle = true`),
    4. Exact reduction `AllCommRank4Free ⇒ OnlineTraceFaithfulOnKeyedOpNet` (`ANN ⇔ k_P = k_N`,
       `pureFPlusOracle = refOracle = f2KeyOracle`, key-driven `runKeyedOpSchedByKey` lockstep),
    5. Sound decidable disjoint-origin `Rank4Free` checkers (`checkDisjointOriginRank4` & `rawCheckDisjointOriginRank4`),
    6. Pure-kernel (`∅`) multi-`COMM` & all-9-rules witness suite (`C2 C2`, `C2 C3`, `C2 C2 I`, `C2 C2 K`, `C2 C2 D`). -/
theorem track68a1_opNet_free_group_key_ref_bridge_master :
    (∀ (ct : ClosedTerm), (translateKeyedOpNet ct).eraseKeys = translateOpNet ct) ∧
    (∀ (mode : BridgeMode) (net : KeyedOpNet) (uid vid : Nat),
      (stepKeyedOpNet mode net uid vid).1.eraseKeys = (stepOpNet mode net.eraseKeys uid vid).1 ∧
      (stepKeyedOpNet mode net uid vid).2 = (stepOpNet mode net.eraseKeys uid vid).2) ∧
    (∀ (mode : BridgeMode) (ct : ClosedTerm) (s : List (Nat × Nat)),
      let R_res := runRefSched mode (translateRefStack ct) s
      let F_res := runOpSched mode (translateOpNet ct) s
      let K_res := runKeyedOpSched mode (translateKeyedOpNet ct) s
      K_res.1.eraseKeys = F_res.1 ∧ PureFPlusRefBisim R_res.1 K_res.1.eraseKeys ∧
      K_res.2 = F_res.2 ∧ R_res.2 = K_res.2 ∧ R_res.1.topology = K_res.1.topology) ∧
    (∀ (ct : ClosedTerm), HasConsistentKeyLineage (translateKeyedOpNet ct)) ∧
    (∀ (mode : BridgeMode) (net : KeyedOpNet) (uid vid : Nat),
      HasConsistentKeyLineage net → HasConsistentKeyLineage (stepKeyedOpNet mode net uid vid).1) ∧
    (∀ (mode : BridgeMode) (ct : ClosedTerm) (s : List (Nat × Nat)) (k : Nat),
      let netK := (runKeyedOpSched mode (translateKeyedOpNet ct) (s.take k)).1
      let refK := (runRefSched mode (translateRefStack ct) (s.take k)).1
      HasConsistentKeyLineage netK ∧ PureFPlusRefBisim refK netK.eraseKeys ∧
      (∀ u v em, u ∈ netK.nodes → v ∈ netK.nodes → em ∈ netK.wires →
        u.tag = .posTag .dupPos → v.tag = .negTag .dupNeg → em.src = .node u.id .p0 → em.dst = .node v.id .p0 →
        pureFPlusOracle em.weight u.fanPt v.fanPt = true →
        u.key = v.key ∧ u.key.origin = v.key.origin ∧ u.key.prefixElem = v.key.prefixElem ∧ f2KeyOracle u.key v.key = true ∧
        ∃ ru rv rem, ru ∈ refK.nodes ∧ rv ∈ refK.nodes ∧ rem ∈ refK.wires ∧
          NodeCoupled ru u.eraseKey ∧ NodeCoupled rv v.eraseKey ∧ WireCoupled rem em ∧
          refOracle rem.op ru.stack rv.stack = true)) ∧
    (∀ (mode : BridgeMode) (ct : ClosedTerm) (s : List (Nat × Nat)),
      AllCommRank4Free mode (translateKeyedOpNet ct) s → OnlineTraceFaithfulOnKeyedOpNet mode ct s) ∧
    (∀ (H L : NatFanKey), checkDisjointOriginRank4 H L = true → CommRank4Free natOrigGen H L) ∧
    (∀ (H L : NatFanKey), rawCheckDisjointOriginRank4 (H.origin, H.prefixElem.word) (L.origin, L.prefixElem.word) = true →
      CommRank4Free natOrigGen H L) ∧
    (dualKeyStats (runExecKeyedDual utC2C2 false 20) = ⟨14, true, 3, 1, 0, 0, 0, 0, 0, 0⟩ ∧
     dualKeyStats (runExecKeyedDual utC2C2 true 20) = ⟨14, true, 3, 1, 0, 0, 0, 0, 0, 0⟩ ∧
     dualKeyStats (runExecKeyedDual utC2C3 false 30) = ⟨19, true, 4, 2, 0, 0, 0, 0, 0, 0⟩ ∧
     dualKeyStats (runExecKeyedDual utC2C2I false 25) = ⟨20, true, 5, 1, 0, 0, 0, 3, 2, 0⟩ ∧
     dualKeyStats (runExecKeyedDual utC2C2I true 25) = ⟨20, true, 5, 1, 0, 0, 0, 5, 2, 0⟩ ∧
     dualKeyStats (runExecKeyedDual utC2C2K false 30) = ⟨26, true, 5, 1, 0, 0, 0, 9, 2, 0⟩ ∧
     dualKeyStats (runExecKeyedDual utC2C2D false 40) = ⟨29, true, 8, 4, 0, 0, 0, 12, 5, 3⟩ ∧
     checkAll9RulesKeyRank4 = true) :=
  ⟨theorem_eraseKeys_translate,
   theorem_eraseKeys_stepKeyedOpNet,
   theorem_all_closed_utlc_all_schedules_keyed_opNet_refStack_bisim,
   theorem_translate_hasConsistentKeyLineage,
   fun mode _ uid vid hLin => theorem_stepKeyedOpNet_preserves_lineage mode hLin uid vid,
   theorem_all_closed_utlc_all_schedules_ann_implies_equal_f2_keys,
   theorem_rank4_comm_separation_implies_onlineTraceFaithful_on_opNet,
   fun _ _ h => theorem_checkDisjointOriginRank4_sound h,
   fun H L h => theorem_rawCheckDisjointOriginRank4_sound H L h,
   witness_multiComm_BF_NB_key_rank4_suite⟩

end PureKernelWitnessesAndCapstone

end S8S10.OpNetFreeGroupKeyRefBridge

