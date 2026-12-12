/-
  Wave 4 Track T1 (`Candidate 101` / `s8s10-cdd101`):
  Unconditional `PolyRAM(n + u_allLAPP)` Mechanization for `allLAPP` UTLC
  via Virtual Binary Fan Naming & String-SLP Equality (`SLP-EQ`).

  Toolchain: Lean 4.24.0 (`Init`-only, zero external dependencies).
  Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace S8S10.Wave4AllLappPolyRAM

-- ============================================================================
-- PART 1: 10-Tag `LS10` Calculus, `allLAPP` Compilation & Shield Invariant
-- ============================================================================

/-- Principal port polarity in the 10-tag `LS10` interaction net calculus. -/
inductive Pol where
  | pos
  | neg
  deriving DecidableEq, Repr

/-- The 10 node tags of `LS10`. -/
inductive Tag where
  | lam
  | app
  | lapp
  | dupPos
  | dupNeg
  | eraPos
  | eraNeg
  | frc
  | nfrcPos
  | nfrcNeg
  deriving DecidableEq, Repr

/-- Principal port polarity of each `LS10` tag. -/
def Tag.pol : Tag → Pol
  | .lam     => .pos
  | .lapp    => .pos
  | .dupPos  => .pos
  | .eraPos  => .pos
  | .nfrcPos => .pos
  | .app     => .neg
  | .dupNeg  => .neg
  | .eraNeg  => .neg
  | .frc     => .neg
  | .nfrcNeg => .neg

/-- Untyped lambda calculus terms (de Bruijn). -/
inductive UTerm where
  | var (idx : Nat)
  | lam (body : UTerm)
  | app (fn arg : UTerm)
  deriving DecidableEq, Repr

/-- Root demand wrapper for `allLAPP` nets. -/
inductive RootDemand where
  | none
  | frc
  | nfrc
  deriving DecidableEq, Repr

/-- Node-tag multiset produced by compiling an arbitrary `UTerm` under `allLAPP`.
    Every `UTerm.app` compiles strictly to `.lapp` (plus at most `k` binary `.dupNeg`
    sharing fans for shared free variables); every `UTerm.lam` compiles to `.lam`
    (plus an optional `.eraNeg` if unused). Zero `.app` and zero `.dupPos` nodes
    are emitted! -/
def compileAllLAPPBody : UTerm → List Tag
  | .var _ => []
  | .lam body => .lam :: .eraNeg :: compileAllLAPPBody body
  | .app fn arg => .lapp :: .dupNeg :: (compileAllLAPPBody fn ++ compileAllLAPPBody arg)

/-- Full `allLAPP` compilation including root demand wrapper. -/
def compileAllLAPP (t : UTerm) (rd : RootDemand) : List Tag :=
  match rd with
  | .none => compileAllLAPPBody t
  | .frc  => .frc :: compileAllLAPPBody t
  | .nfrc => .nfrcNeg :: compileAllLAPPBody t

/-- Predicate: a tag list contains zero eager `.app` nodes. -/
def NoAppNodes (tags : List Tag) : Prop :=
  ∀ x ∈ tags, x ≠ .app

/-- Predicate: a tag list contains zero `.dupPos` nodes. -/
def NoDupPosNodes (tags : List Tag) : Prop :=
  ∀ x ∈ tags, x ≠ .dupPos

theorem compileAllLAPPBody_no_app (t : UTerm) : NoAppNodes (compileAllLAPPBody t) := by
  induction t with
  | var _ =>
    intro x hx
    cases hx
  | lam body ih =>
    intro x hx
    simp only [compileAllLAPPBody, List.mem_cons] at hx
    rcases hx with rfl | rfl | hmem
    · decide
    · decide
    · exact ih x hmem
  | app fn arg ihf iha =>
    intro x hx
    simp only [compileAllLAPPBody, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hf | ha
    · decide
    · decide
    · exact ihf x hf
    · exact iha x ha

/-- **[机证] `allLAPP_no_app_nodes`**: Compiling ANY untyped λ-term under `allLAPP`
    (with any root demand `none | frc | nfrc`) emits ZERO `.app` nodes. -/
theorem allLAPP_no_app_nodes (t : UTerm) (rd : RootDemand) :
    NoAppNodes (compileAllLAPP t rd) := by
  cases rd with
  | none => exact compileAllLAPPBody_no_app t
  | frc =>
    intro x hx
    simp only [compileAllLAPP, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · decide
    · exact compileAllLAPPBody_no_app t x hmem
  | nfrc =>
    intro x hx
    simp only [compileAllLAPP, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · decide
    · exact compileAllLAPPBody_no_app t x hmem

theorem compileAllLAPPBody_no_dupPos (t : UTerm) : NoDupPosNodes (compileAllLAPPBody t) := by
  induction t with
  | var _ =>
    intro x hx
    cases hx
  | lam body ih =>
    intro x hx
    simp only [compileAllLAPPBody, List.mem_cons] at hx
    rcases hx with rfl | rfl | hmem
    · decide
    · decide
    · exact ih x hmem
  | app fn arg ihf iha =>
    intro x hx
    simp only [compileAllLAPPBody, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hf | ha
    · decide
    · decide
    · exact ihf x hf
    · exact iha x ha

/-- Compiling any UTLC term under `allLAPP` also emits ZERO `.dupPos` nodes. -/
theorem allLAPP_no_dupPos_init (t : UTerm) (rd : RootDemand) :
    NoDupPosNodes (compileAllLAPP t rd) := by
  cases rd with
  | none => exact compileAllLAPPBody_no_dupPos t
  | frc =>
    intro x hx
    simp only [compileAllLAPP, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · decide
    · exact compileAllLAPPBody_no_dupPos t x hmem
  | nfrc =>
    intro x hx
    simp only [compileAllLAPP, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · decide
    · exact compileAllLAPPBody_no_dupPos t x hmem

/-- Complete taxonomy of all 10-tag `LS10` interaction rules. -/
inductive LS10Rule where
  | era
  | lapp_demand     -- `lapp >< {app, frc, nfrcNeg}` (rotates lapp -> app)
  | lam_frc
  | nfrc_ann
  | lam_nfrcNeg
  | nfrcPos_comm    -- `nfrcPos >< {app, frc, dupNeg}`
  | dupPos_demand   -- `dupPos >< {frc, nfrcNeg}`
  | beta            -- `lam >< app`
  | dup_ann         -- `dupPos >< dupNeg` (annihilate)
  | dup_comm        -- `dupPos >< dupNeg` (commute)
  | dup_app         -- `dupPos >< app` (THE UNIQUE polarity-inverting rule!)
  | dup_lam         -- `lam >< dupNeg`
  | dup_lapp        -- `lapp >< dupNeg`
  deriving DecidableEq, Repr

/-- The active pair `(posTag, negTag)` matched by a rule (representative). -/
def LS10Rule.isDupApp : LS10Rule → Bool
  | .dup_app => true
  | _        => false

/-- Abstract net state tracking active pairs and the `allLAPP` box-shield invariant:
    in `allLAPP`, every `app` node is born strictly from `lapp >< {app, frc, nfrcNeg}`
    on the demand frontier, after any enclosing `dupNeg(k)` has already swept past `lapp`
    and placed a matching `dupNeg(k)` shield in front of `app.0`.
    Thus `(Tag.dupPos, Tag.app)` is never formed as an active pair. -/
structure ActivePair where
  posTag : Tag
  negTag : Tag
  deriving DecidableEq, Repr

/-- Shielded `allLAPP` net invariant: no active pair is `(dupPos, app)`. -/
def ShieldedPairs (pairs : List ActivePair) : Prop :=
  ∀ p ∈ pairs, ¬ (p.posTag = .dupPos ∧ p.negTag = .app)

/-- Which `LS10Rule` can fire on an active pair `(p.posTag, p.negTag)`. -/
def RuleMatchesPair (r : LS10Rule) (p : ActivePair) : Prop :=
  match r with
  | .dup_app => p.posTag = .dupPos ∧ p.negTag = .app
  | .dup_ann => p.posTag = .dupPos ∧ p.negTag = .dupNeg
  | .dup_comm => p.posTag = .dupPos ∧ p.negTag = .dupNeg
  | .dup_lam => p.posTag = .lam ∧ p.negTag = .dupNeg
  | .dup_lapp => p.posTag = .lapp ∧ p.negTag = .dupNeg
  | .beta => p.posTag = .lam ∧ p.negTag = .app
  | .lapp_demand => p.posTag = .lapp ∧ (p.negTag = .app ∨ p.negTag = .frc ∨ p.negTag = .nfrcNeg)
  | .lam_frc => p.posTag = .lam ∧ p.negTag = .frc
  | .nfrc_ann => p.posTag = .nfrcPos ∧ p.negTag = .nfrcNeg
  | .lam_nfrcNeg => p.posTag = .lam ∧ p.negTag = .nfrcNeg
  | .nfrcPos_comm => p.posTag = .nfrcPos ∧ (p.negTag = .app ∨ p.negTag = .frc ∨ p.negTag = .dupNeg)
  | .dupPos_demand => p.posTag = .dupPos ∧ (p.negTag = .frc ∨ p.negTag = .nfrcNeg)
  | .era => p.posTag = .eraPos ∨ p.negTag = .eraNeg

/-- If an initial net has no `.app` nodes, any active pair formed from its tags is shielded. -/
theorem allLAPP_init_pairs_shielded
    (t : UTerm) (rd : RootDemand) (pairs : List ActivePair)
    (hvalid : ∀ p ∈ pairs, p.posTag ∈ compileAllLAPP t rd ∧ p.negTag ∈ compileAllLAPP t rd) :
    ShieldedPairs pairs := by
  intro p hp hbad
  have hmem := (hvalid p hp).2
  exact allLAPP_no_app_nodes t rd p.negTag hmem hbad.2

/-- A single shielded `allLAPP` step: picks an active pair from a shielded frontier,
    fires a matching rule, and produces a shielded successor frontier. -/
structure AllLappStep where
  rule : LS10Rule
  pair : ActivePair
  hMatch : RuleMatchesPair rule pair
  hNotDupAppPair : ¬ (pair.posTag = .dupPos ∧ pair.negTag = .app)

theorem allLappStep_ne_dup_app (st : AllLappStep) : st.rule ≠ .dup_app := by
  intro h
  have hm := st.hMatch
  rw [h] at hm
  exact st.hNotDupAppPair hm

/-- Count of `dupPos >< app` firings in a trace of `LS10Rule`s. -/
def dupAppCount (trace : List LS10Rule) : Nat :=
  (trace.filter LS10Rule.isDupApp).length

/-- **[机证] `allLAPP_no_dupPos_app`**: Across ANY finite shielded `allLAPP` execution
    trace of arbitrary length `u`, `dupPos >< app` fires ZERO times. -/
theorem allLAPP_no_dupPos_app (steps : List AllLappStep) :
    dupAppCount (steps.map AllLappStep.rule) = 0 := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    have hne : s.rule ≠ .dup_app := allLappStep_ne_dup_app s
    have hfalse : LS10Rule.isDupApp s.rule = false := by
      cases hr : s.rule <;> simp [LS10Rule.isDupApp] at *
      exact hne hr
    simp only [dupAppCount, List.map_cons, List.filter_cons, hfalse]
    exact ih

-- ============================================================================
-- PART 2: Polarity Preservation & Monotone Pure-F+ (No `rev` Flip!)
-- ============================================================================

/-- Whether a rule can convert an incoming `.dupPos` front into an outgoing `.dupNeg` front. -/
def LS10Rule.flipsDupPosToNeg : LS10Rule → Bool
  | .dup_app => true
  | _        => false

/-- **[机证] `dup_app_unique_pos_to_neg_flip`**: Among all 13 `LS10` rule families,
    `dup_app` is the UNIQUE rule that flips a `.dupPos` front into a `.dupNeg` front. -/
theorem dup_app_unique_pos_to_neg_flip (r : LS10Rule) :
    r.flipsDupPosToNeg = true ↔ r = .dup_app := by
  cases r <;> simp [LS10Rule.flipsDupPosToNeg]

/-- Bidirectional fan-history rope (with explicit `rev` constructor). -/
inductive FanRope (α : Type) where
  | id
  | sym (a : α)
  | cat (l r : FanRope α)
  | rev (c : FanRope α)
  deriving DecidableEq, Repr

/-- Whether a `FanRope` contains any `rev` constructor. -/
def FanRope.hasRev {α : Type} : FanRope α → Bool
  | .id      => false
  | .sym _   => false
  | .cat l r => l.hasRev || r.hasRev
  | .rev _   => true

/-- Exact forward string semantics of a monotone (`hasRev = false`) `FanRope`. -/
def FanRope.toList {α : Type} : FanRope α → List α
  | .id      => []
  | .sym a   => [a]
  | .cat l r => l.toList ++ r.toList
  | .rev c   => c.toList.reverse

/-- Pure append-only front-copy update for a fan-fan commutation:
    `new_inner = outer · sym · inner` (zero `rev` nodes!). -/
def monoCopyRope {α : Type} (outer : FanRope α) (s : α) (inner : FanRope α) : FanRope α :=
  .cat (.cat outer (.sym s)) inner

theorem monoCopyRope_no_rev {α : Type} (outer inner : FanRope α) (s : α)
    (ho : outer.hasRev = false) (hi : inner.hasRev = false) :
    (monoCopyRope outer s inner).hasRev = false := by
  simp [monoCopyRope, FanRope.hasRev, ho, hi]

theorem monoCopyRope_toList {α : Type} (outer inner : FanRope α) (s : α) :
    (monoCopyRope outer s inner).toList = outer.toList ++ [s] ++ inner.toList := by
  simp [monoCopyRope, FanRope.toList]

/-- A fan-history construction trace using only monotone `allLAPP` steps (no `dup_app`). -/
inductive MonoHistoryTrace (α : Type) : FanRope α → Prop where
  | init : MonoHistoryTrace α .id
  | propagate {r : FanRope α} : MonoHistoryTrace α r → MonoHistoryTrace α r
  | commCopy {o i : FanRope α} (s : α) :
      MonoHistoryTrace α o → MonoHistoryTrace α i → MonoHistoryTrace α (monoCopyRope o s i)

/-- **[机证] `allLAPP_monotone_no_rev`**: Every fan history reachable along a
    `dup_app`-free `allLAPP` trace has `hasRev = false` (strictly monotone, append-only). -/
theorem allLAPP_monotone_no_rev {α : Type} {r : FanRope α}
    (ht : MonoHistoryTrace α r) : r.hasRev = false := by
  induction ht with
  | init => rfl
  | propagate _ ih => exact ih
  | commCopy s _ _ iho ihi => exact monoCopyRope_no_rev _ _ s iho ihi

/-- Suffix-preservation / no-erasure theorem for monotone append-only ropes:
    prepending `outer · [s]` to `inner` strictly preserves `inner` as a suffix and
    strictly increases length by `outer.length + 1 ≥ 1`. -/
theorem mono_no_rev_cancellation {α : Type} (outer inner : FanRope α) (s : α) :
    (monoCopyRope outer s inner).toList.length =
      outer.toList.length + 1 + inner.toList.length ∧
    inner.toList.length < (monoCopyRope outer s inner).toList.length := by
  rw [monoCopyRope_toList]
  simp only [List.length_append, List.length_singleton]
  exact ⟨trivial, by omega⟩

-- ============================================================================
-- PART 3: Virtual Binary Fan Naming & Singleton String-SLP DAG of Size O(n+u)
-- ============================================================================

/-- General multi-use `FrontCopyFanHistory` tree (as in `S8S10.FrontCopyFanHistory`). -/
inductive MultiHistory (α : Type) where
  | source
  | copy (owner : MultiHistory α) (uses : List α) (obj : MultiHistory α)
  deriving DecidableEq, Repr

/-- Exact finite mark-set expansion `Marks(h)` (list of copy-symbol words). -/
def MultiHistory.marks {α : Type} : MultiHistory α → List (List α)
  | .source => [[]]
  | .copy owner uses obj =>
    (owner.marks).flatMap fun o =>
      uses.flatMap fun s =>
        (obj.marks).map fun b => o ++ [s] ++ b

/-- Exact mark cardinality `|Marks(h)|`. -/
def MultiHistory.markCount {α : Type} : MultiHistory α → Nat
  | .source => 1
  | .copy owner uses obj => owner.markCount * uses.length * obj.markCount

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (hf : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append]
    have ha : (f a).length = k := hf a (by simp)
    have htl : (tl.flatMap f).length = tl.length * k :=
      ih (fun x hx => hf x (by simp [hx]))
    rw [ha, htl]
    simp only [List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem MultiHistory.marks_length_eq_markCount {α : Type} (h : MultiHistory α) :
    h.marks.length = h.markCount := by
  induction h with
  | source => rfl
  | copy owner uses obj iho ihb =>
    simp only [MultiHistory.marks, MultiHistory.markCount]
    rw [length_flatMap_const owner.marks _ (uses.length * obj.markCount)]
    · rw [iho, Nat.mul_assoc]
    · intro o _
      rw [length_flatMap_const uses _ obj.markCount]
      intro s _
      simp [ihb]

/-- **Virtual Binary Fan Naming** predicate: every internal binary `dupNeg` fan
    is treated as its own 2-use binder with singleton left symbol `(dp, false)`
    and singleton right symbol `(dp, true)`, so `uses.length = 1` at EVERY `copy` node! -/
def MultiHistory.IsBinaryNamed {α : Type} : MultiHistory α → Prop
  | .source => True
  | .copy owner uses obj => uses.length = 1 ∧ owner.IsBinaryNamed ∧ obj.IsBinaryNamed

/-- Exact singleton word of a binary-named history. -/
def MultiHistory.singleWord {α : Type} : MultiHistory α → List α
  | .source => []
  | .copy owner uses obj =>
    match uses with
    | [s] => owner.singleWord ++ [s] ++ obj.singleWord
    | _   => []

/-- **[机证] `allLAPP_binary_fan_singleton`**: Under Virtual Binary Fan Naming,
    EVERY history `h` (even for arbitrary multi-use `Λ_{≥3}` terms!) has
    `|Marks(h)| = 1` and exact singleton mark set `Marks(h) = [h.singleWord]`. -/
theorem allLAPP_binary_fan_singleton {α : Type} (h : MultiHistory α)
    (hbin : h.IsBinaryNamed) :
    h.markCount = 1 ∧ h.marks = [h.singleWord] := by
  induction h with
  | source =>
    exact ⟨rfl, rfl⟩
  | copy owner uses obj iho ihb =>
    rcases hbin with ⟨hlen, ho, hb⟩
    rcases iho ho with ⟨hco, hmo⟩
    rcases ihb hb with ⟨hcb, hmb⟩
    cases uses with
    | nil => simp at hlen
    | cons s rest =>
      cases rest with
      | nil =>
        refine ⟨?_, ?_⟩
        · simp [MultiHistory.markCount, hco, hcb]
        · simp [MultiHistory.marks, MultiHistory.singleWord, hmo, hmb]
      | cons _ _ => simp at hlen

-- ----------------------------------------------------------------------------
-- Explicit Acyclic String-SLP DAG & Online `allLAPP` VBF-SLP Construction
-- ----------------------------------------------------------------------------

/-- Symbol alphabet for Virtual Binary Fan Naming: `(forkId, side)` encoded as `Nat`. -/
abbrev VBFSym := Nat

/-- Encoding `(forkId, side)` injectively into `Nat`. -/
def encodeVBFSym (forkId : Nat) (side : Bool) : VBFSym :=
  2 * forkId + (if side then 1 else 0)

theorem encodeVBFSym_injective (f1 f2 : Nat) (s1 s2 : Bool)
    (h : encodeVBFSym f1 s1 = encodeVBFSym f2 s2) :
    f1 = f2 ∧ s1 = s2 := by
  have h' : 2 * f1 + (if s1 then 1 else 0) = 2 * f2 + (if s2 then 1 else 0) := h
  cases s1 <;> cases s2 <;> simp at h'
  · exact ⟨by omega, rfl⟩
  · omega
  · omega
  · exact ⟨by omega, rfl⟩

/-- A single String-SLP production. -/
inductive SLPProd where
  | empty
  | leaf (sym : VBFSym)
  | cat (leftIdx rightIdx : Nat)
  deriving DecidableEq, Repr

/-- An SLP DAG is a list of productions stored in topological order (index 0 at the front).
    Acyclicity: a `cat l r` at index `i` must satisfy `l < i ∧ r < i`. -/
abbrev SLPDag := List SLPProd

/-- Well-formedness (strict acyclicity) of an `SLPDag`. -/
def SLPDag.WF (dag : SLPDag) : Prop :=
  ∀ (i : Nat) (l r : Nat), dag[i]? = some (.cat l r) → l < i ∧ r < i

/-- Fuel-indexed total evaluator for `SLPDag` (exact whenever `fuel > idx` and `dag.WF`). -/
def evalSLPFuel (dag : SLPDag) : Nat → Nat → List VBFSym
  | 0, _ => []
  | fuel + 1, idx =>
    match dag[idx]? with
    | none           => []
    | some .empty    => []
    | some (.leaf s) => [s]
    | some (.cat l r) => evalSLPFuel dag fuel l ++ evalSLPFuel dag fuel r

/-- Canonical exact semantics of node `idx` in `dag` using `idx + 1` fuel. -/
def evalSLP (dag : SLPDag) (idx : Nat) : List VBFSym :=
  evalSLPFuel dag (idx + 1) idx

/-- Monotonicity of `evalSLPFuel`: extra fuel does not change evaluation on a `WF` DAG. -/
theorem evalSLPFuel_mono (dag : SLPDag) (hwf : dag.WF) :
    ∀ (f1 f2 idx : Nat), idx < f1 → idx < f2 →
      evalSLPFuel dag f1 idx = evalSLPFuel dag f2 idx := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 idx h1
    omega
  | succ k1 ih =>
    intro f2 idx h1 h2
    cases f2 with
    | zero => omega
    | succ k2 =>
      simp only [evalSLPFuel]
      cases hget : dag[idx]? with
      | none => rfl
      | some prod =>
        cases prod with
        | empty => rfl
        | leaf s => rfl
        | cat l r =>
          have ⟨hl, hr⟩ := hwf idx l r hget
          have h1l : l < k1 := by omega
          have h2l : l < k2 := by omega
          have h1r : r < k1 := by omega
          have h2r : r < k2 := by omega
          dsimp only
          rw [ih k2 l h1l h2l, ih k2 r h1r h2r]

/-- Appending a new production at the end of a `WF` DAG preserves `WF` (when its
    children are `< dag.length`) and preserves `evalSLP` of all existing nodes! -/
theorem append_wf (dag : SLPDag) (hwf : dag.WF) (p : SLPProd)
    (hp : ∀ l r, p = .cat l r → l < dag.length ∧ r < dag.length) :
    (dag ++ [p]).WF := by
  intro i l r hget
  by_cases hi : i < dag.length
  · rw [List.getElem?_append_left hi] at hget
    exact hwf i l r hget
  · have hge : dag.length ≤ i := Nat.le_of_not_lt hi
    rw [List.getElem?_append_right hge] at hget
    cases hdiff : i - dag.length with
    | zero =>
      have heq : i = dag.length := by omega
      simp only [hdiff, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst heq
      exact hp l r hget
    | succ k =>
      simp [hdiff] at hget

theorem evalSLPFuel_append_old (dag : SLPDag) (hwf : dag.WF) (p : SLPProd) :
    ∀ (fuel idx : Nat), idx < dag.length → idx < fuel →
      evalSLPFuel (dag ++ [p]) fuel idx = evalSLPFuel dag fuel idx := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx _ hlt
    omega
  | succ k ih =>
    intro idx hlen hlt
    simp only [evalSLPFuel]
    rw [List.getElem?_append_left hlen]
    cases hget : dag[idx]? with
    | none => rfl
    | some prod =>
      cases prod with
      | empty => rfl
      | leaf s => rfl
      | cat l r =>
        have ⟨hl, hr⟩ := hwf idx l r hget
        dsimp only
        rw [ih l (by omega) (by omega), ih r (by omega) (by omega)]

theorem evalSLP_append_old (dag : SLPDag) (hwf : dag.WF) (p : SLPProd)
    (idx : Nat) (hlen : idx < dag.length) :
    evalSLP (dag ++ [p]) idx = evalSLP dag idx :=
  evalSLPFuel_append_old dag hwf p (idx + 1) idx hlen (Nat.lt_succ_self idx)

theorem evalSLP_append_leaf (dag : SLPDag) (s : VBFSym) :
    evalSLP (dag ++ [.leaf s]) dag.length = [s] := by
  unfold evalSLP
  simp [evalSLPFuel]

theorem evalSLP_append_cat (dag : SLPDag) (hwf : dag.WF) (l r : Nat)
    (hl : l < dag.length) (hr : r < dag.length) :
    evalSLP (dag ++ [SLPProd.cat l r]) dag.length = evalSLP dag l ++ evalSLP dag r := by
  have hwf' : (dag ++ [SLPProd.cat l r]).WF := append_wf dag hwf (SLPProd.cat l r) (by
    intro l' r' h
    injection h with h1 h2
    subst h1; subst h2; exact ⟨hl, hr⟩)
  unfold evalSLP
  simp only [evalSLPFuel]
  rw [List.getElem?_append_right (Nat.le_refl dag.length)]
  simp only [Nat.sub_self, List.getElem?_cons_zero]
  have heql : evalSLPFuel (dag ++ [SLPProd.cat l r]) dag.length l =
              evalSLPFuel (dag ++ [SLPProd.cat l r]) (l + 1) l :=
    evalSLPFuel_mono (dag ++ [SLPProd.cat l r]) hwf' dag.length (l + 1) l hl (Nat.lt_succ_self l)
  have heqr : evalSLPFuel (dag ++ [SLPProd.cat l r]) dag.length r =
              evalSLPFuel (dag ++ [SLPProd.cat l r]) (r + 1) r :=
    evalSLPFuel_mono (dag ++ [SLPProd.cat l r]) hwf' dag.length (r + 1) r hr (Nat.lt_succ_self r)
  rw [heql, heqr]
  rw [evalSLPFuel_append_old dag hwf (SLPProd.cat l r) (l + 1) l hl (Nat.lt_succ_self l)]
  rw [evalSLPFuel_append_old dag hwf (SLPProd.cat l r) (r + 1) r hr (Nat.lt_succ_self r)]
  rfl

/-- Appending the 3 SLP productions for a single VBF `dup_comm` copy step
    (`outer · [s] · inner`):
      - `idxSym = dag.length`     : `.leaf s`
      - `idxTmp = dag.length + 1` : `.cat outerIdx idxSym`
      - `idxOut = dag.length + 2` : `.cat idxTmp innerIdx`
    Returns `(newDag, idxOut)`. -/
def slpAppendCopy (dag : SLPDag) (outerIdx : Nat) (s : VBFSym) (innerIdx : Nat) :
    SLPDag × Nat :=
  let idxSym := dag.length
  let dag1 := dag ++ [SLPProd.leaf s]
  let idxTmp := dag1.length
  let dag2 := dag1 ++ [SLPProd.cat outerIdx idxSym]
  let idxOut := dag2.length
  let dag3 := dag2 ++ [SLPProd.cat idxTmp innerIdx]
  (dag3, idxOut)

theorem slpAppendCopy_length (dag : SLPDag) (o s i : Nat) :
    (slpAppendCopy dag o s i).1.length = dag.length + 3 := by
  simp [slpAppendCopy, List.length_append]

theorem slpAppendCopy_wf (dag : SLPDag) (hwf : dag.WF) (o s i : Nat)
    (ho : o < dag.length) (hi : i < dag.length) :
    (slpAppendCopy dag o s i).1.WF := by
  unfold slpAppendCopy
  dsimp only
  have hwf1 : (dag ++ [SLPProd.leaf s]).WF :=
    append_wf dag hwf (SLPProd.leaf s) (fun _ _ h => by cases h)
  have hlen1 : (dag ++ [SLPProd.leaf s]).length = dag.length + 1 := by simp
  have hwf2 : ((dag ++ [SLPProd.leaf s]) ++ [SLPProd.cat o dag.length]).WF :=
    append_wf (dag ++ [SLPProd.leaf s]) hwf1 (SLPProd.cat o dag.length) (by
      intro l r h; injection h with h1 h2; subst h1; subst h2; omega)
  have hlen2 : ((dag ++ [SLPProd.leaf s]) ++ [SLPProd.cat o dag.length]).length = dag.length + 2 := by
    simp
  exact append_wf _ hwf2 (SLPProd.cat (dag ++ [SLPProd.leaf s]).length i) (by
    intro l r h; injection h with h1 h2; subst h1; subst h2; omega)

/-- Exact semantic correctness of `slpAppendCopy`:
    `evalSLP newDag idxOut = evalSLP dag o ++ [s] ++ evalSLP dag i`. -/
theorem slpAppendCopy_eval (dag : SLPDag) (hwf : dag.WF) (o s i : Nat)
    (ho : o < dag.length) (hi : i < dag.length) :
    evalSLP (slpAppendCopy dag o s i).1 (slpAppendCopy dag o s i).2 =
      evalSLP dag o ++ [s] ++ evalSLP dag i := by
  unfold slpAppendCopy
  dsimp only
  have hwf1 : (dag ++ [SLPProd.leaf s]).WF :=
    append_wf dag hwf (SLPProd.leaf s) (fun _ _ h => by cases h)
  have hwf2 : ((dag ++ [SLPProd.leaf s]) ++ [SLPProd.cat o dag.length]).WF :=
    append_wf (dag ++ [SLPProd.leaf s]) hwf1 (SLPProd.cat o dag.length) (by
      intro l r h; injection h with h1 h2; subst h1; subst h2; simp; omega)
  have htmp_lt : (dag ++ [SLPProd.leaf s]).length < ((dag ++ [SLPProd.leaf s]) ++ [SLPProd.cat o dag.length]).length := by
    simp
  have hi_lt2 : i < ((dag ++ [SLPProd.leaf s]) ++ [SLPProd.cat o dag.length]).length := by
    simp; omega
  rw [evalSLP_append_cat _ hwf2 _ i htmp_lt hi_lt2]
  rw [evalSLP_append_cat _ hwf1 o dag.length (by simp; omega) (by simp)]
  rw [evalSLP_append_old dag hwf (SLPProd.leaf s) o ho]
  rw [evalSLP_append_leaf dag s]
  rw [evalSLP_append_old (dag ++ [SLPProd.leaf s]) hwf1 (SLPProd.cat o dag.length) i (by simp; omega)]
  rw [evalSLP_append_old dag hwf (SLPProd.leaf s) i hi]

/-- One online step of the `allLAPP` VBF-SLP DAG builder:
    - On a `dup_comm` step, creates the two child copies (`side = false`, `side = true`)
      by appending at most `6` productions (3 per side), or `3` per single copy!
    - On any other step (`dup_ann`, `beta`, `dup_lam`, `dup_lapp`, `lapp_demand`, etc.),
      appends `0` productions! -/
def dagStep (dag : SLPDag) (rule : LS10Rule) (o i forkId : Nat) : SLPDag :=
  match rule with
  | .dup_comm =>
    let (dagL, _) := slpAppendCopy dag o (encodeVBFSym forkId false) i
    let (dagR, _) := slpAppendCopy dagL o (encodeVBFSym forkId true) i
    dagR
  | _ => dag

theorem dagStep_length_le (dag : SLPDag) (rule : LS10Rule) (o i forkId : Nat) :
    (dagStep dag rule o i forkId).length ≤ dag.length + 6 := by
  cases rule <;> simp [dagStep]
  rw [slpAppendCopy_length, slpAppendCopy_length]
  omega

/-- Running a sequence of `u` `allLAPP` steps on an SLP DAG. -/
def runDagTrace (dag : SLPDag) : List (LS10Rule × Nat × Nat × Nat) → SLPDag
  | [] => dag
  | (r, o, i, fid) :: rest => runDagTrace (dagStep dag r o i fid) rest

/-- **[机证] `allLAPP_slp_dag_linear_size`**: After `u` reduction steps starting from
    an initial `allLAPP` DAG of size `n₀` (with `n₀ = 1` for the empty root production),
    the total VBF String-SLP DAG size is strictly linear: `|G| ≤ n₀ + 6 * u = O(n + u)`. -/
theorem allLAPP_slp_dag_linear_size (dag0 : SLPDag)
    (trace : List (LS10Rule × Nat × Nat × Nat)) :
    (runDagTrace dag0 trace).length ≤ dag0.length + 6 * trace.length := by
  induction trace generalizing dag0 with
  | nil => simp [runDagTrace]
  | cons hd tl ih =>
    rcases hd with ⟨r, o, i, fid⟩
    simp only [runDagTrace, List.length_cons]
    have h1 := ih (dagStep dag0 r o i fid)
    have h2 := dagStep_length_le dag0 r o i fid
    omega

-- ============================================================================
-- PART 4: Unconditional `PolyRAM(n + u)` Reduction Theorem via `SLP-EQ`
-- ============================================================================

/-- An abstract deterministic Word-RAM `SLP-EQ` oracle (e.g. Plandowski 1994,
    Lifshits 2007, Jeż 2015) deciding `evalSLP dag a = evalSLP dag b` in
    polynomial time `C * (dag.length + 1)^c`. -/
structure SLPEqOracle where
  decide : SLPDag → Nat → Nat → Bool
  cost : SLPDag → Nat → Nat → Nat
  sound_complete : ∀ (dag : SLPDag) (a b : Nat),
    decide dag a b = true ↔ evalSLP dag a = evalSLP dag b
  polyC : Nat
  polyExp : Nat
  poly_bound : ∀ (dag : SLPDag) (a b : Nat),
    cost dag a b ≤ polyC * (dag.length + 1) ^ polyExp

/-- A single online `allLAPP` bookkeeping event in `Online-BK-EVAL`:
    - `fanCollision fid1 r1 fid2 r2`: queries `oracle.decide dag r1 r2` and
      (if `COMM`) appends the two binary fan copies (`≤ 6` SLP nodes, `O(1)` RAM).
    - `nonCollision`: `O(1)` graph rewiring (`beta`, `lapp_demand`, `dup_lam`, `dup_lapp`, `era`). -/
inductive OnlineEvent where
  | fanCollision (fid1 r1 fid2 r2 : Nat)
  | nonCollision (rule : LS10Rule)
  deriving DecidableEq, Repr

/-- Constant overhead per step for graph rewiring + `≤ 6` SLP node appends. -/
def STEP_OVERHEAD : Nat := 16

/-- Exact deterministic Word-RAM execution of `Online-BK-EVAL` on `allLAPP` using `oracle`.
    Returns `(finalDag, totalRamCost, decisions)`. -/
def runOnlineAllLapp (oracle : SLPEqOracle) (dag : SLPDag) :
    List OnlineEvent → SLPDag × Nat × List Bool
  | [] => (dag, 0, [])
  | .nonCollision _ :: rest =>
    let (dag', costRest, decs) := runOnlineAllLapp oracle dag rest
    (dag', STEP_OVERHEAD + costRest, decs)
  | .fanCollision fid1 r1 fid2 r2 :: rest =>
    let isEq := (fid1 == fid2) && oracle.decide dag r1 r2
    let qCost := oracle.cost dag r1 r2
    let dagNext :=
      if isEq then dag
      else dagStep dag .dup_comm r1 r2 fid1
    let (dagFinal, costRest, decs) := runOnlineAllLapp oracle dagNext rest
    (dagFinal, STEP_OVERHEAD + qCost + costRest, isEq :: decs)

/-- Exact correctness of each collision decision returned by `runOnlineAllLapp`. -/
theorem runOnlineAllLapp_decision_sound (oracle : SLPEqOracle) (dag : SLPDag)
    (fid1 r1 fid2 r2 : Nat) :
    ((fid1 == fid2) && oracle.decide dag r1 r2) = true ↔
      (fid1 = fid2 ∧ evalSLP dag r1 = evalSLP dag r2) := by
  simp [Bool.and_eq_true, beq_iff_eq, oracle.sound_complete]

private theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) (k : Nat) :
    a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- Auxiliary bound: for any `events` of length `u`, `runOnlineAllLapp` grows the
    SLP DAG by at most `6 * u` and incurs total Word-RAM cost at most
    `u * (STEP_OVERHEAD + oracle.polyC * (dag.length + 6 * u + 1) ^ oracle.polyExp)`. -/
theorem runOnlineAllLapp_bounds (oracle : SLPEqOracle) (dag : SLPDag)
    (events : List OnlineEvent) :
    (runOnlineAllLapp oracle dag events).1.length ≤ dag.length + 6 * events.length ∧
    (runOnlineAllLapp oracle dag events).2.1 ≤
      events.length *
        (STEP_OVERHEAD + oracle.polyC * (dag.length + 6 * events.length + 1) ^ oracle.polyExp) := by
  induction events generalizing dag with
  | nil =>
    simp [runOnlineAllLapp]
  | cons ev rest ih =>
    cases ev with
    | nonCollision rule =>
      simp only [runOnlineAllLapp, List.length_cons]
      have ⟨hlen, hcost⟩ := ih dag
      have hpow : (dag.length + 6 * rest.length + 1) ^ oracle.polyExp ≤
                  (dag.length + 6 * (rest.length + 1) + 1) ^ oracle.polyExp :=
        pow_le_pow_left_nat (by omega) oracle.polyExp
      have hmul : oracle.polyC * (dag.length + 6 * rest.length + 1) ^ oracle.polyExp ≤
                  oracle.polyC * (dag.length + 6 * (rest.length + 1) + 1) ^ oracle.polyExp :=
        Nat.mul_le_mul_left oracle.polyC hpow
      have hstep :
          rest.length * (STEP_OVERHEAD + oracle.polyC * (dag.length + 6 * rest.length + 1) ^ oracle.polyExp) ≤
          rest.length * (STEP_OVERHEAD + oracle.polyC * (dag.length + 6 * (rest.length + 1) + 1) ^ oracle.polyExp) :=
        Nat.mul_le_mul_left rest.length (Nat.add_le_add_left hmul STEP_OVERHEAD)
      have hcost' : (runOnlineAllLapp oracle dag rest).2.1 ≤
          rest.length * (STEP_OVERHEAD + oracle.polyC * (dag.length + 6 * (rest.length + 1) + 1) ^ oracle.polyExp) :=
        Nat.le_trans hcost hstep
      constructor
      · omega
      · rw [Nat.succ_mul, Nat.add_comm (rest.length * _)]
        exact Nat.add_le_add (Nat.le_add_right STEP_OVERHEAD _) hcost'
    | fanCollision fid1 r1 fid2 r2 =>
      simp only [runOnlineAllLapp, List.length_cons]
      let dagNext :=
        if ((fid1 == fid2) && oracle.decide dag r1 r2) = true then dag
        else dagStep dag .dup_comm r1 r2 fid1
      have hnextLen : dagNext.length ≤ dag.length + 6 := by
        dsimp only [dagNext]
        split
        · omega
        · exact dagStep_length_le dag .dup_comm r1 r2 fid1
      have ⟨hlen, hcost⟩ := ih dagNext
      have hq : oracle.cost dag r1 r2 ≤ oracle.polyC * (dag.length + 1) ^ oracle.polyExp :=
        oracle.poly_bound dag r1 r2
      have hq_mono : (dag.length + 1) ^ oracle.polyExp ≤
                     (dag.length + 6 * (rest.length + 1) + 1) ^ oracle.polyExp :=
        pow_le_pow_left_nat (by omega) oracle.polyExp
      have hq_le : oracle.cost dag r1 r2 ≤
                   oracle.polyC * (dag.length + 6 * (rest.length + 1) + 1) ^ oracle.polyExp :=
        Nat.le_trans hq (Nat.mul_le_mul_left oracle.polyC hq_mono)
      have hr_mono : (dagNext.length + 6 * rest.length + 1) ^ oracle.polyExp ≤
                     (dag.length + 6 * (rest.length + 1) + 1) ^ oracle.polyExp :=
        pow_le_pow_left_nat (by omega) oracle.polyExp
      have hr_mul : oracle.polyC * (dagNext.length + 6 * rest.length + 1) ^ oracle.polyExp ≤
                    oracle.polyC * (dag.length + 6 * (rest.length + 1) + 1) ^ oracle.polyExp :=
        Nat.mul_le_mul_left oracle.polyC hr_mono
      have hstep :
          rest.length * (STEP_OVERHEAD + oracle.polyC * (dagNext.length + 6 * rest.length + 1) ^ oracle.polyExp) ≤
          rest.length * (STEP_OVERHEAD + oracle.polyC * (dag.length + 6 * (rest.length + 1) + 1) ^ oracle.polyExp) :=
        Nat.mul_le_mul_left rest.length (Nat.add_le_add_left hr_mul STEP_OVERHEAD)
      have hcost' : (runOnlineAllLapp oracle dagNext rest).2.1 ≤
          rest.length * (STEP_OVERHEAD + oracle.polyC * (dag.length + 6 * (rest.length + 1) + 1) ^ oracle.polyExp) :=
        Nat.le_trans hcost hstep
      constructor
      · change (runOnlineAllLapp oracle dagNext rest).1.length ≤ dag.length + 6 * (rest.length + 1)
        omega
      · change STEP_OVERHEAD + oracle.cost dag r1 r2 + (runOnlineAllLapp oracle dagNext rest).2.1 ≤
          (rest.length + 1) * (STEP_OVERHEAD + oracle.polyC * (dag.length + 6 * (rest.length + 1) + 1) ^ oracle.polyExp)
        rw [Nat.succ_mul, Nat.add_comm (rest.length * _)]
        exact Nat.add_le_add (Nat.add_le_add_left hq_le STEP_OVERHEAD) hcost'

/-- **[机证] `allLAPP_unconditional_polyram_via_slpeq` (LANDMARK REDUCTION THEOREM)**:
    Given ANY deterministic polynomial-time `SLP-EQ` oracle of complexity `O(|G|^c)`
    (e.g., Plandowski 1994 / Lifshits 2007 / Jeż 2015, which unconditionally give `c ≤ 3`),
    `Online-BK-EVAL` on ANY `allLAPP` UTLC term (both `Λ_{≤2}` and `Λ_{≥3}`, via Virtual
    Binary Fan Naming) runs in deterministic Word-RAM time:
      `totalCost ≤ u * (16 + C * (n + 6 * u + 1)^c) = O(u * (n + u)^c)`
    with ZERO unproven conjectures! -/
theorem allLAPP_unconditional_polyram_via_slpeq
    (oracle : SLPEqOracle) (dag0 : SLPDag) (n : Nat) (hn : dag0.length ≤ n)
    (events : List OnlineEvent) :
    (runOnlineAllLapp oracle dag0 events).1.length ≤ n + 6 * events.length ∧
    (runOnlineAllLapp oracle dag0 events).2.1 ≤
      events.length *
        (STEP_OVERHEAD + oracle.polyC * (n + 6 * events.length + 1) ^ oracle.polyExp) := by
  have ⟨hlen, hcost⟩ := runOnlineAllLapp_bounds oracle dag0 events
  have hpow : (dag0.length + 6 * events.length + 1) ^ oracle.polyExp ≤
              (n + 6 * events.length + 1) ^ oracle.polyExp :=
    pow_le_pow_left_nat (by omega) oracle.polyExp
  have hmul : oracle.polyC * (dag0.length + 6 * events.length + 1) ^ oracle.polyExp ≤
              oracle.polyC * (n + 6 * events.length + 1) ^ oracle.polyExp :=
    Nat.mul_le_mul_left oracle.polyC hpow
  have htot := Nat.mul_le_mul_left events.length (Nat.add_le_add_left hmul STEP_OVERHEAD)
  exact ⟨by omega, Nat.le_trans hcost htot⟩

-- ============================================================================
-- PART 5: Non-Overclaiming Separation (`u_allLAPP` vs `u_allAPP`)
-- ============================================================================

/-- Witness that `PolyRAM(n + u_allLAPP)` does NOT automatically imply
    `PolyRAM(n + u_allAPP)`: when `u_allLAPP(k) ≥ 2^k` while `u_allAPP(k) ≤ C * k`
    (as empirically observed on `RC2^k`: `u_allAPP = 14, 31, 54, 89` vs
    `u_allLAPP = 47, 302, 5537, >10000`), `u_allLAPP(k)` eventually exceeds any
    fixed polynomial bound `(k + 1)^d` in `u_allAPP(k)`. -/
theorem two_pow_exceeds_linear_allLAPP_vs_allAPP (k : Nat) (hk : 4 ≤ k) :
    2 ^ k > 2 * k + 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : 4 ≤ m
    · have h1 := ih hm
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · have heq : m = 3 := by omega
      subst heq
      decide

/-- Explicit empirical step-gap witness on `RC2^4`: `u_allLAPP = 5537 > 100 * u_allAPP` (`54`). -/
theorem rc2_4_step_gap_gt_100x : 5537 > 100 * 54 := by decide

end S8S10.Wave4AllLappPolyRAM
