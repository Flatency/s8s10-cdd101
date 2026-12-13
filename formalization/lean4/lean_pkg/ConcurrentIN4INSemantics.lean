/-!
# Concurrent Actor-Memoized Two-Layer S8S10-IN4IN Semantics,
# Zero-Leak Atomic `ERA` Reclamation, Persistent `ZerosNode`/Deque Soundness,
# and Dead-Fan Lazy-Trajectory Asymptotic Work Advantage
# (`ConcurrentIN4INSemantics.lean` — Sprint 26 Track 26B, Candidate 101 / `s8s10-cdd101`)

100% standalone (`Init`-only, zero Mathlib), zero-`sorry`, zero-warning, zero-custom-axiom,
zero-`native_decide` Lean 4.24.0 formalization mechanizing four foundational pillars of
our Concurrent Multi-Core Actor-Memoized Two-Layer S8S10-IN4IN Machine (`in4in_fused_rs`):

1. **SECTION 0 — Exact Thompson-$F$ Dyadic Stream Semantics & Pure Ropes (`PureRope`)**:
   - Canonical trailing-`true`-stripped dyadic points `CanonPt` (`stripOnes stk = stk`),
     exact total generators `stepFwd m` ($x_m$) and `stepBwd m` ($x_m^{-1}$),
     exact two-sided inverse laws, and 6-kind `PureRope` (`id | bshift | cat | rev | lift | pow`)
     matching `in4in_fused_rs::layer1::RopeKind`.
2. **PART 1 — Concurrent Non-Confluent Memo-Store with Strict Observational Confluence**:
   - Full concurrent two-layer transition system `(L0Net, InFlightWaitPool, SharedMemoStore, OnceLockTable)`
     where L1 workers race to allocate/intern `MemoCell`s in arbitrary order, fill write-once
     `OnceLock` caches (`base_pt` and interior path-compression `shortcut`), and resolve
     `WaitPair`/`WaitBeta` queries while L0 interleaves rewrites on unrelated ports.
   - `theorem_physical_non_confluence`: Explicit constructive witness that physical `MemoStore`
     cell IDs and `OnceLock` fill states are **strictly non-confluent** under worker races.
   - `theorem_write_once_semantic_purity`: Every `MemoCell` allocation, intern hit, `OnceLock`
     fill, query dispatch, and L1 query resolution strictly preserves semantic denotation
     `denote s' = denote s` and `(u, dup_ann, dup_comm)` counts.
   - `theorem_pure_strong_diamond` & `theorem_pure_confluent`: Strong diamond and Church-Rosser
     confluence on the erased pure S8S10 layer.
   - `theorem_concurrent_observational_confluence` & `theorem_concurrent_linearizability`:
     Any two concurrent interleavings reaching terminal states yield **bit-for-bit identical
     pure S8S10 normal forms AND exact identical `(u, dup_ann, dup_comm)` counts**, regardless
     of thread interleaving, cell ID allocation order, or `OnceLock` race order.
3. **PART 2 — Atomic `ERA` Reference-Counting Zero-Leak Reclamation**:
   - Exact DAG RC invariant `RCInv` tracking `live_L0_refs + live_L1_refs + eraQueue + live_child_edges`
     including strong `OnceLock` shortcut edges, plus strict acyclicity (`c < i`).
   - `theorem_rc_inv_preserved`: Every legal L0/L1/Move/Share/Alloc/OnceLock/Drop/EraPop transition
     preserves `RCInv` (and zero use-after-free).
   - `theorem_era_pop_potential_strict_dec` & `theorem_drain_era_terminates`: Iterative `EraQueue`
     strictly decreases a single `Nat` potential on every step and terminates without stack recursion.
   - `theorem_zero_leak_reclamation` & `theorem_full_teardown_zero_leaks`: When all external
     root handles are erased and `EraQueue` drains, **100% of allocated `MemoCell`s are reclaimed**
     (`allocated == reclaimed`, `live == 0`).
   - `theorem_cyclic_oncelock_leaks`: Explicit witness showing acyclicity of `OnceLock` shortcuts
     is strictly necessary for zero-leak reclamation.
4. **PART 3 — Persistent `BitLen` / `ZerosNode` / Two-Ended `DequeCons`+`DequeSnoc` Soundness**:
   - Immutable persistent `BitDeque` with `zeros n` (`ZerosNode`), `lit`, `cat`, `dequeCons`,
     and `dequeSnoc` (reversed rear carry buffer for genuine `O(1)` back push/drop).
   - Exact bitstring equivalence for `mkZeros`, `sliceZeros`, `pushFront`, `pushBack`, `concat`,
     `dropFront`, and `dropBack`, exact cached `BitLen` & height preservation (`BitDequeWF`),
     `O(1)` zero-height `ZerosNode` concatenation/slicing, and `O(1)` carry-deque front/back drop.
5. **PART 4 — Dead-Fan Lazy-Trajectory Asymptotic Work Advantage (`[机证]`)**:
   - Explicit parameterized mixed-polarity non-trivial Thompson-$F$ family `DeadFan(k)` (`deadRope k`)
     with machine-checked exponential dyadic displacement `2^(k+1) - 1` and `unfoldedLen = 4*2^k - 3`.
   - Exact observational equivalence (`nfLazy = nfEager = .erased`) coupled with strict asymptotic
     work separation: Eager evaluation pays `≥ 2^k` (unfolded) and `≥ k*(k+1)/2` (stage-distinct DAG)
     wasted BK work, while Lazy IN4IN pays strictly `2*k + 1 = O(k)` total work and **strictly `0`
     Layer-1 evaluations**!
-/

namespace S8S10.ConcurrentIN4IN

/-! ============================================================================
    SECTION 0 — Exact Thompson-$F$ Dyadic Stream Semantics & 6-Kind `PureRope`
    ============================================================================ -/

/-- Strip trailing `true` bits (`stk · 1^∞` canonicalization). -/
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
structure CanonPt where
  slot : Nat
  stk : List Bool
  canon : stripOnes stk = stk
  deriving Repr

theorem CanonPt.ext {x y : CanonPt} (hs : x.slot = y.slot) (hk : x.stk = y.stk) :
    x = y := by
  cases x; cases y; simp only at hs hk; subst hs; subst hk; rfl

instance : DecidableEq CanonPt := fun x y =>
  if hs : x.slot = y.slot then
    if hk : x.stk = y.stk then isTrue (CanonPt.ext hs hk)
    else isFalse (fun h => hk (congrArg CanonPt.stk h))
  else isFalse (fun h => hs (congrArg CanonPt.slot h))

/-- Standard integer origin point `⟨s, [], rfl⟩` ($\Psi = s + 1$). -/
def CanonPt.ofSlot (s : Nat) : CanonPt := ⟨s, [], rfl⟩

/-- Canonical base evaluation point `originPt = ⟨0, [], rfl⟩` ($\Psi = 1$). -/
def originPt : CanonPt := CanonPt.ofSlot 0

/-- Exact total action of Thompson-$F$ forward generator $x_m$. -/
def stepFwd (m : Nat) : CanonPt → CanonPt
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      match stk, hcan with
      | [], _ => ⟨m + 1, [], rfl⟩
      | false :: rest, h => ⟨m, rest, canon_of_cons_false h⟩
      | true :: rest, h => ⟨m + 1, rest, (canon_of_cons_true h).2⟩
    else ⟨s + 1, stk, hcan⟩

/-- Exact total action of Thompson-$F$ inverse generator $x_m^{-1}$. -/
def stepBwd (m : Nat) : CanonPt → CanonPt
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then ⟨m, false :: stk, canon_cons_false hcan⟩
    else if s = m + 1 then
      match stk, hcan with
      | [], _ => ⟨m, [], rfl⟩
      | b :: rest, h =>
        ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil h (by intro hc; cases hc)⟩
    else ⟨s - 1, stk, hcan⟩

/-- Iterate a function `n` times. -/
def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterN f n (f x)

theorem iterN_succ_right {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterN f (n + 1) x = f (iterN f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

theorem iterN_inv {α : Type} {f g : α → α} (hfg : ∀ x, g (f x) = x) (n : Nat) (x : α) :
    iterN g n (iterN f n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterN_succ_right g n]
    change g (iterN g n (iterN f n (f x))) = x
    rw [ih (f x), hfg]

theorem stepFwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hcan : stripOnes stk = stk) :
    stepFwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by simp [stepFwd, h]

theorem stepFwd_eq_nil (m : Nat) : stepFwd m ⟨m, [], rfl⟩ = ⟨m + 1, [], rfl⟩ := by
  simp [stepFwd]

theorem stepFwd_eq_false (m : Nat) (rest : List Bool)
    (hcan : stripOnes (false :: rest) = false :: rest) :
    stepFwd m ⟨m, false :: rest, hcan⟩ = ⟨m, rest, canon_of_cons_false hcan⟩ := by
  simp [stepFwd]

theorem stepFwd_eq_true (m : Nat) (rest : List Bool)
    (hcan : stripOnes (true :: rest) = true :: rest) :
    stepFwd m ⟨m, true :: rest, hcan⟩ = ⟨m + 1, rest, (canon_of_cons_true hcan).2⟩ := by
  simp [stepFwd]

theorem stepFwd_gt {m s : Nat} (h : m < s) (stk : List Bool) (hcan : stripOnes stk = stk) :
    stepFwd m ⟨s, stk, hcan⟩ = ⟨s + 1, stk, hcan⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  simp [stepFwd, h1, h2]

theorem stepBwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hcan : stripOnes stk = stk) :
    stepBwd m ⟨s, stk, hcan⟩ = ⟨s, stk, hcan⟩ := by simp [stepBwd, h]

theorem stepBwd_eq (m : Nat) (stk : List Bool) (hcan : stripOnes stk = stk) :
    stepBwd m ⟨m, stk, hcan⟩ = ⟨m, false :: stk, canon_cons_false hcan⟩ := by
  simp [stepBwd]

theorem stepBwd_eq1_nil (m : Nat) : stepBwd m ⟨m + 1, [], rfl⟩ = ⟨m, [], rfl⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [stepBwd, h1]

theorem stepBwd_eq1_cons (m : Nat) (b : Bool) (rest : List Bool)
    (hcan : stripOnes (b :: rest) = b :: rest) :
    stepBwd m ⟨m + 1, b :: rest, hcan⟩ =
      ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil hcan (by intro hc; cases hc)⟩ := by
  have h1 : ¬ m + 1 < m := by omega
  simp [stepBwd, h1]

theorem stepBwd_gt1 {m s : Nat} (h : m + 1 < s) (stk : List Bool) (hcan : stripOnes stk = stk) :
    stepBwd m ⟨s, stk, hcan⟩ = ⟨s - 1, stk, hcan⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  have h3 : s ≠ m + 1 := by omega
  simp [stepBwd, h1, h2, h3]

theorem stepBwd_stepFwd (m : Nat) (p : CanonPt) : stepBwd m (stepFwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [stepFwd_lt hlt, stepBwd_lt hlt]
  · by_cases heq : s = m
    · subst s
      cases stk with
      | nil => rw [stepFwd_eq_nil, stepBwd_eq1_nil]
      | cons b rest =>
        cases b
        · rw [stepFwd_eq_false, stepBwd_eq]
        · have hne := (canon_of_cons_true hcan).1
          cases rest with
          | nil => exact absurd rfl hne
          | cons c cs => rw [stepFwd_eq_true, stepBwd_eq1_cons]
    · have hgt : m < s := by omega
      rw [stepFwd_gt hgt, stepBwd_gt1 (by omega : m + 1 < s + 1)]
      exact CanonPt.ext (by simp) rfl

theorem stepFwd_stepBwd (m : Nat) (p : CanonPt) : stepFwd m (stepBwd m p) = p := by
  rcases p with ⟨s, stk, hcan⟩
  by_cases hlt : s < m
  · rw [stepBwd_lt hlt, stepFwd_lt hlt]
  · by_cases heq : s = m
    · subst s
      rw [stepBwd_eq, stepFwd_eq_false]
    · by_cases heq1 : s = m + 1
      · subst s
        cases stk with
        | nil => rw [stepBwd_eq1_nil, stepFwd_eq_nil]
        | cons b rest => rw [stepBwd_eq1_cons, stepFwd_eq_true]
      · have hgt : m + 1 < s := by omega
        rw [stepBwd_gt1 hgt, stepFwd_gt (by omega : m < s - 1)]
        exact CanonPt.ext (by simp; omega) rfl

/-- Exact action of $x_m^k$ for $k \in \mathbb{Z}$. -/
def evalBShift (m : Nat) (k : Int) (p : CanonPt) : CanonPt :=
  match k with
  | Int.ofNat n => iterN (stepFwd m) n p
  | Int.negSucc n => iterN (stepBwd m) (n + 1) p

theorem evalBShift_inv (m : Nat) (k : Int) (p : CanonPt) :
    evalBShift m (-k) (evalBShift m k p) = p := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change iterN (stepBwd m) (n + 1) (iterN (stepFwd m) (n + 1) p) = p
      exact iterN_inv (stepBwd_stepFwd m) (n + 1) p
  | negSucc n =>
    change iterN (stepFwd m) (n + 1) (iterN (stepBwd m) (n + 1) p) = p
    exact iterN_inv (stepFwd_stepBwd m) (n + 1) p

/-- 6-kind Pure Layer-1 `PureRope` matching `in4in_fused_rs::layer1::RopeKind`
    (`id | bshift | cat | rev | lift | pow`). -/
inductive PureRope where
  | id
  | bshift (m : Nat) (k : Int)
  | cat (l r : PureRope)
  | rev (child : PureRope)
  | lift (child : PureRope) (d : Nat)
  | pow (child : PureRope) (e : Nat)
  deriving Repr, DecidableEq

/-- Directional total evaluation of `PureRope` (`isRev = false` forward, `isRev = true` inverse). -/
def evalPureRopeDir : PureRope → Bool → CanonPt → CanonPt
  | .id, _, x => x
  | .bshift m k, false, x => evalBShift m k x
  | .bshift m k, true, x => evalBShift m (-k) x
  | .cat l r, false, x => evalPureRopeDir r false (evalPureRopeDir l false x)
  | .cat l r, true, x => evalPureRopeDir l true (evalPureRopeDir r true x)
  | .rev child, isRev, x => evalPureRopeDir child (!isRev) x
  | .lift child d, isRev, x =>
    if x.slot < d then x
    else
      let y := evalPureRopeDir child isRev ⟨x.slot - d, x.stk, x.canon⟩
      ⟨y.slot + d, y.stk, y.canon⟩
  | .pow child e, isRev, x => iterN (evalPureRopeDir child isRev) e x

/-- Total forward evaluation of `PureRope`. -/
def evalPureRope (r : PureRope) (x : CanonPt) : CanonPt :=
  evalPureRopeDir r false x

/-- Canonical base point `base_pt(r) = evalPureRope r originPt` cached in `OnceLock`. -/
def pureBasePt (r : PureRope) : CanonPt :=
  evalPureRope r originPt

/-- Exact semantic `WaitPair` decision: do two trajectories reach the same base dyadic point? -/
def purePairEq (r1 r2 : PureRope) : Bool :=
  decide (pureBasePt r1 = pureBasePt r2)

/-- Exact semantic `WaitBeta` stabilizer decision: does loop rope `w` fix `originPt`? -/
def pureBetaStab (w : PureRope) : Bool :=
  decide (pureBasePt w = originPt)

/-! ============================================================================
    PART 1 — Concurrent Non-Confluent Memo-Store with Strict Observational
             Confluence & Linearizability
    ============================================================================ -/

/-- Physical cell identifier in the shared `MemoStore`. -/
abbrev CellId := Nat

/-- Unique identifier for an in-flight `WaitPair` / `WaitBeta` query. -/
abbrev WaitId := Nat

/-- Structural payload of an immutable Layer-1 `MemoCell` (referring to children by `CellId`). -/
inductive CellPayload where
  | id
  | bshift (m : Nat) (k : Int)
  | cat (l r : CellId)
  | rev (child : CellId)
  | lift (child : CellId) (d : Nat)
  | pow (child : CellId) (e : Nat)
  deriving Repr, DecidableEq

/-- Structural interning key (mirrors `RopeInternKey` in 64-shard `RopeDir`). -/
abbrev InternKey := CellPayload

/-- Shared physical `MemoStore`: append-only arena of immutable `MemoCell`s plus
    an optional weak/shard interning directory `intern`. -/
structure MemoStore where
  cells : List CellPayload
  intern : List (InternKey × CellId)
  deriving Repr, DecidableEq

/-- Lookup a cell payload by physical `CellId`. -/
def MemoStore.get? (st : MemoStore) (cid : CellId) : Option CellPayload :=
  st.cells[cid]?

/-- Acyclicity & validity of a `CellPayload` relative to an upper ID bound `bound`:
    every referenced child ID is strictly less than `bound`. -/
def CellPayload.childrenLt : CellPayload → Nat → Prop
  | .id, _ => True
  | .bshift _ _, _ => True
  | .cat l r, b => l < b ∧ r < b
  | .rev c, b => c < b
  | .lift c _, b => c < b
  | .pow c _, b => c < b

/-- Store well-formedness:
    1. Every cell `i` only references strictly smaller child IDs (`< i`), guaranteeing DAG acyclicity.
    2. Every intern-table entry `(k, cid)` points to an in-bounds cell with payload `k`. -/
structure StoreWF (st : MemoStore) : Prop where
  acyclic : ∀ (i : Nat) (p : CellPayload), st.cells[i]? = some p → p.childrenLt i
  internSound : ∀ (k : InternKey) (cid : CellId),
    (k, cid) ∈ st.intern → cid < st.cells.length ∧ st.cells[cid]? = some k

/-- Decode a physical `CellId` into its pure semantic `PureRope` using bounded recursion
    on `fuel` (when `fuel = cid + 1` and `StoreWF st`, decoding is exact and total). -/
def decodeCellFuel (st : MemoStore) : Nat → CellId → PureRope
  | 0, _ => .id
  | fuel + 1, cid =>
    match st.cells[cid]? with
    | none => .id
    | some .id => .id
    | some (.bshift m k) => .bshift m k
    | some (.cat l r) => .cat (decodeCellFuel st fuel l) (decodeCellFuel st fuel r)
    | some (.rev c) => .rev (decodeCellFuel st fuel c)
    | some (.lift c d) => .lift (decodeCellFuel st fuel c) d
    | some (.pow c e) => .pow (decodeCellFuel st fuel c) e

/-- Exact semantic denotation of a physical `CellId` in `st`. -/
def denoteCell (st : MemoStore) (cid : CellId) : PureRope :=
  decodeCellFuel st (cid + 1) cid

theorem decodeCellFuel_irrel {st : MemoStore} (hwf : StoreWF st) :
    ∀ (f1 f2 cid : Nat), cid < st.cells.length → cid < f1 → cid < f2 →
      decodeCellFuel st f1 cid = decodeCellFuel st f2 cid := by
  intro f1
  induction f1 with
  | zero => intro f2 cid _ h1 _; omega
  | succ f1 ih =>
    intro f2 cid hlt h1 h2
    cases f2 with
    | zero => omega
    | succ f2 =>
      simp only [decodeCellFuel]
      cases hget : st.cells[cid]? with
      | none =>
        have : cid < st.cells.length := hlt
        simp [List.getElem?_eq_getElem this] at hget
      | some p =>
        have hch := hwf.acyclic cid p hget
        cases p with
        | id => rfl
        | bshift m k => rfl
        | cat l r =>
          have hl : l < cid := hch.1
          have hr : r < cid := hch.2
          have hfl : decodeCellFuel st f1 l = decodeCellFuel st f2 l :=
            ih f2 l (Nat.lt_trans hl hlt) (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ h1))
              (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ h2))
          have hfr : decodeCellFuel st f1 r = decodeCellFuel st f2 r :=
            ih f2 r (Nat.lt_trans hr hlt) (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ h1))
              (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ h2))
          dsimp only; rw [hfl, hfr]
        | rev c =>
          have hc : c < cid := hch
          have hfc : decodeCellFuel st f1 c = decodeCellFuel st f2 c :=
            ih f2 c (Nat.lt_trans hc hlt) (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ h1))
              (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ h2))
          dsimp only; rw [hfc]
        | lift c d =>
          have hc : c < cid := hch
          have hfc : decodeCellFuel st f1 c = decodeCellFuel st f2 c :=
            ih f2 c (Nat.lt_trans hc hlt) (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ h1))
              (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ h2))
          dsimp only; rw [hfc]
        | pow c e =>
          have hc : c < cid := hch
          have hfc : decodeCellFuel st f1 c = decodeCellFuel st f2 c :=
            ih f2 c (Nat.lt_trans hc hlt) (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ h1))
              (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ h2))
          dsimp only; rw [hfc]

/-- Appending a new cell at the end of `st.cells` (with any updated `intern` table) strictly
    preserves `decodeCellFuel` for every previously allocated `CellId`. -/
theorem decodeCellFuel_append {st : MemoStore} (hwf : StoreWF st) (p : CellPayload)
    (newIntern : List (InternKey × CellId)) :
    ∀ (fuel cid : Nat), cid < st.cells.length → cid < fuel →
      decodeCellFuel { cells := st.cells ++ [p], intern := newIntern } fuel cid =
      decodeCellFuel st fuel cid := by
  intro fuel
  induction fuel with
  | zero => intro cid _ hf; omega
  | succ fuel ih =>
    intro cid hlt hf
    simp only [decodeCellFuel]
    have hgetEq : (st.cells ++ [p])[cid]? = st.cells[cid]? := by
      rw [List.getElem?_append_left hlt]
    rw [hgetEq]
    cases hget : st.cells[cid]? with
    | none => rfl
    | some pay =>
      have hch := hwf.acyclic cid pay hget
      cases pay with
      | id => rfl
      | bshift m k => rfl
      | cat l r =>
        have hl : l < cid := hch.1
        have hr : r < cid := hch.2
        have hfl := ih l (Nat.lt_trans hl hlt) (Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ hf))
        have hfr := ih r (Nat.lt_trans hr hlt) (Nat.lt_of_lt_of_le hr (Nat.le_of_lt_succ hf))
        dsimp only; rw [hfl, hfr]
      | rev c =>
        have hc : c < cid := hch
        have hfc := ih c (Nat.lt_trans hc hlt) (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ hf))
        dsimp only; rw [hfc]
      | lift c d =>
        have hc : c < cid := hch
        have hfc := ih c (Nat.lt_trans hc hlt) (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ hf))
        dsimp only; rw [hfc]
      | pow c e =>
        have hc : c < cid := hch
        have hfc := ih c (Nat.lt_trans hc hlt) (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ hf))
        dsimp only; rw [hfc]

theorem denoteCell_append {st : MemoStore} (hwf : StoreWF st) (p : CellPayload)
    (newIntern : List (InternKey × CellId))
    {cid : CellId} (hlt : cid < st.cells.length) :
    denoteCell { cells := st.cells ++ [p], intern := newIntern } cid = denoteCell st cid :=
  decodeCellFuel_append hwf p newIntern (cid + 1) cid hlt (Nat.lt_succ_self cid)

theorem StoreWF_append {st : MemoStore} (hwf : StoreWF st) (p : CellPayload)
    (hp : p.childrenLt st.cells.length) (doIntern : Bool) :
    let newId := st.cells.length
    let newIntern := if doIntern then (p, newId) :: st.intern else st.intern
    StoreWF { cells := st.cells ++ [p], intern := newIntern } := by
  constructor
  · intro i pay hget
    by_cases hlt : i < st.cells.length
    · rw [List.getElem?_append_left hlt] at hget
      exact hwf.acyclic i pay hget
    · by_cases heq : i = st.cells.length
      · subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hget
        simp at hget
        subst hget
        exact hp
      · have hgt : (st.cells ++ [p]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none hgt] at hget
        cases hget
  · intro k cid hmem
    have hstep : st.cells.length < (st.cells ++ [p]).length := by simp
    cases doIntern
    · simp only [Bool.false_eq_true, ↓reduceIte] at hmem
      have ⟨hc, hget⟩ := hwf.internSound k cid hmem
      refine ⟨Nat.lt_trans hc hstep, ?_⟩
      rw [List.getElem?_append_left hc]
      exact hget
    · simp only [↓reduceIte, List.mem_cons] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem'
      · refine ⟨hstep, ?_⟩
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp
      · have ⟨hc, hget⟩ := hwf.internSound k cid hmem'
        refine ⟨Nat.lt_trans hc hstep, ?_⟩
        rw [List.getElem?_append_left hc]
        exact hget

/-- Write-once `OnceLock` table storing per-cell `base_pt` caches and interior
    path-compression shortcuts (`shortcut < cid` with identical `base_pt`). -/
structure OnceLockTable where
  baseCache : CellId → Option CanonPt
  shortcutCache : CellId → Option CellId

/-- Well-formedness of the write-once `OnceLockTable` relative to `st`:
    every filled `base_pt` equals `pureBasePt (denoteCell st cid)` and every
    filled `shortcut` strictly decreases cell ID and preserves `pureBasePt`. -/
structure OnceLockWF (st : MemoStore) (locks : OnceLockTable) : Prop where
  baseSound : ∀ (cid : CellId) (pt : CanonPt),
    locks.baseCache cid = some pt →
      cid < st.cells.length ∧ pt = pureBasePt (denoteCell st cid)
  shortcutSound : ∀ (cid tgt : CellId),
    locks.shortcutCache cid = some tgt →
      cid < st.cells.length ∧ tgt < cid ∧
      pureBasePt (denoteCell st tgt) = pureBasePt (denoteCell st cid)

theorem OnceLockWF_append {st : MemoStore} {locks : OnceLockTable}
    (hswf : StoreWF st) (hlwf : OnceLockWF st locks) (p : CellPayload)
    (newIntern : List (InternKey × CellId)) :
    OnceLockWF { cells := st.cells ++ [p], intern := newIntern } locks := by
  have hstep : st.cells.length < (st.cells ++ [p]).length := by simp
  constructor
  · intro cid pt hget
    have ⟨hlt, hpt⟩ := hlwf.baseSound cid pt hget
    refine ⟨Nat.lt_trans hlt hstep, ?_⟩
    rw [denoteCell_append hswf p newIntern hlt]
    exact hpt
  · intro cid tgt hget
    have ⟨hlt, hlt2, hpt⟩ := hlwf.shortcutSound cid tgt hget
    refine ⟨Nat.lt_trans hlt hstep, hlt2, ?_⟩
    rw [denoteCell_append hswf p newIntern hlt, denoteCell_append hswf p newIntern (Nat.lt_trans hlt2 hlt)]
    exact hpt

/-- Observable S8S10 step and interaction counters `(u, dup_ann, dup_comm)`. -/
structure Counters where
  u : Nat
  dupAnn : Nat
  dupComm : Nat
  deriving Repr, DecidableEq

/-- Terminal normal-form atom produced at an orthogonal L0 port. -/
inductive NFAtom where
  | betaDone (stab : Bool) (pt : CanonPt)
  | annDone (pt : CanonPt)
  | commDone (pt1 pt2 : CanonPt)
  deriving Repr, DecidableEq

/-- Concrete L0 port/redex state (carries physical `CellId`s and optional in-flight `WaitId`). -/
inductive ConcSlot where
  | redexBeta (w : CellId) (steps : Nat)
  | waitBeta (wid : WaitId) (w : CellId) (steps : Nat)
  | postBeta (stab : Bool) (w : CellId) (steps : Nat)
  | redexPair (r1 r2 : CellId)
  | waitPair (wid : WaitId) (r1 r2 : CellId)
  | postAnn (r : CellId)
  | postComm (r1 r2 : CellId)
  | terminal (nf : NFAtom)
  deriving Repr, DecidableEq

/-- Query payload stored in the in-flight `WaitPool`. -/
inductive WaitPayload where
  | qBeta (w : CellId)
  | qPair (r1 r2 : CellId)
  deriving Repr, DecidableEq

/-- An entry in the non-blocking in-flight `WaitPool` (`result = none` while in flight,
    `result = some b` once any L1 worker resolves it). -/
structure WaitEntry where
  wid : WaitId
  payload : WaitPayload
  result : Option Bool
  deriving Repr, DecidableEq

/-- Full Concurrent Two-Layer S8S10-IN4IN Machine State `(L0Net, InFlightWaitPool, SharedMemoStore, OnceLockTable)`. -/
structure ConcState (n : Nat) where
  slots : Fin n → ConcSlot
  waitPool : List WaitEntry
  nextWid : WaitId
  store : MemoStore
  locks : OnceLockTable
  counts : Counters

/-- Pure semantic L0 slot state (physical `CellId`s, `WaitId`s, and `OnceLock` state erased). -/
inductive PureSlot where
  | pureBeta (pt : CanonPt) (steps : Nat)
  | purePostBeta (stab : Bool) (pt : CanonPt) (steps : Nat)
  | purePair (pt1 pt2 : CanonPt)
  | purePostAnn (pt : CanonPt)
  | purePostComm (pt1 pt2 : CanonPt)
  | pureTerminal (nf : NFAtom)
  deriving Repr, DecidableEq

/-- Erased pure S8S10 state (observational level). -/
structure PureS8S10State (n : Nat) where
  slots : Fin n → PureSlot
  counts : Counters

/-- Semantic denotation of a concrete L0 slot: erases physical `CellId`s and in-flight
    `WaitBeta`/`WaitPair` suspension wrappers into their exact dyadic-point semantics. -/
def denoteSlot (st : MemoStore) : ConcSlot → PureSlot
  | .redexBeta w k => .pureBeta (pureBasePt (denoteCell st w)) k
  | .waitBeta _ w k => .pureBeta (pureBasePt (denoteCell st w)) k
  | .postBeta stab w k => .purePostBeta stab (pureBasePt (denoteCell st w)) k
  | .redexPair r1 r2 => .purePair (pureBasePt (denoteCell st r1)) (pureBasePt (denoteCell st r2))
  | .waitPair _ r1 r2 => .purePair (pureBasePt (denoteCell st r1)) (pureBasePt (denoteCell st r2))
  | .postAnn r => .purePostAnn (pureBasePt (denoteCell st r))
  | .postComm r1 r2 => .purePostComm (pureBasePt (denoteCell st r1)) (pureBasePt (denoteCell st r2))
  | .terminal nf => .pureTerminal nf

/-- Semantic denotation `denote : ConcState n → PureS8S10State n` erasing physical cell IDs,
    intern tables, `OnceLock` fill state, and in-flight `WaitPool` suspension details. -/
def denote {n : Nat} (s : ConcState n) : PureS8S10State n :=
  { slots := fun i => denoteSlot s.store (s.slots i), counts := s.counts }

/-- All `CellId`s referenced by a `ConcSlot` are in-bounds in `st`. -/
def ConcSlot.validIds (st : MemoStore) : ConcSlot → Prop
  | .redexBeta w _ => w < st.cells.length
  | .waitBeta _ w _ => w < st.cells.length
  | .postBeta _ w _ => w < st.cells.length
  | .redexPair r1 r2 => r1 < st.cells.length ∧ r2 < st.cells.length
  | .waitPair _ r1 r2 => r1 < st.cells.length ∧ r2 < st.cells.length
  | .postAnn r => r < st.cells.length
  | .postComm r1 r2 => r1 < st.cells.length ∧ r2 < st.cells.length
  | .terminal _ => True

/-- Exact semantic answer of a `WaitPayload` in `st`. -/
def evalWaitPayload (st : MemoStore) : WaitPayload → Bool
  | .qBeta w => pureBetaStab (denoteCell st w)
  | .qPair r1 r2 => purePairEq (denoteCell st r1) (denoteCell st r2)

/-- Validity of `WaitPayload` cell references. -/
def WaitPayload.validIds (st : MemoStore) : WaitPayload → Prop
  | .qBeta w => w < st.cells.length
  | .qPair r1 r2 => r1 < st.cells.length ∧ r2 < st.cells.length

/-- Full well-formedness invariant on a concurrent machine state `ConcWF s`. -/
structure ConcWF {n : Nat} (s : ConcState n) : Prop where
  storeWF : StoreWF s.store
  locksWF : OnceLockWF s.store s.locks
  slotsValid : ∀ i : Fin n, (s.slots i).validIds s.store
  waitValid : ∀ e ∈ s.waitPool,
    e.payload.validIds s.store ∧
    (∀ b, e.result = some b → b = evalWaitPayload s.store e.payload)
  waitBetaMatch : ∀ (i : Fin n) (wid : WaitId) (w : CellId) (k : Nat),
    s.slots i = .waitBeta wid w k →
      ∀ e ∈ s.waitPool, e.wid = wid → e.payload = .qBeta w
  waitPairMatch : ∀ (i : Fin n) (wid : WaitId) (r1 r2 : CellId),
    s.slots i = .waitPair wid r1 r2 →
      ∀ e ∈ s.waitPool, e.wid = wid → e.payload = .qPair r1 r2
  widFresh : ∀ e ∈ s.waitPool, e.wid < s.nextWid
  slotWidFresh : ∀ (i : Fin n),
    (∀ wid w k, s.slots i = .waitBeta wid w k → wid < s.nextWid) ∧
    (∀ wid r1 r2, s.slots i = .waitPair wid r1 r2 → wid < s.nextWid)

/-- Update function at a single `Fin n` slot. -/
def updateSlot {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (v : α) : Fin n → α :=
  fun j => if j = i then v else f j

@[simp] theorem updateSlot_self {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (v : α) :
    updateSlot f i v i = v := by
  simp [updateSlot]

@[simp] theorem updateSlot_ne {α : Type} {n : Nat} (f : Fin n → α) {i j : Fin n} (h : j ≠ i) (v : α) :
    updateSlot f i v j = f j := by
  simp [updateSlot, h]

theorem updateSlot_comm {α : Type} {n : Nat} (f : Fin n → α) {i j : Fin n} (h : i ≠ j) (vi vj : α) :
    updateSlot (updateSlot f i vi) j vj = updateSlot (updateSlot f j vj) i vi := by
  funext k
  by_cases hki : k = i
  · subst hki
    have hkj : k ≠ j := h
    simp [updateSlot, hkj]
  · by_cases hkj : k = j
    · subst hkj; simp [updateSlot, hki]
    · simp [updateSlot, hki, hkj]

/-- Functional update of a `OnceLock` table (write-once guard is checked in `ConcStep`). -/
def setBaseLock (locks : OnceLockTable) (cid : CellId) (pt : CanonPt) : OnceLockTable :=
  { locks with baseCache := fun x => if x = cid then some pt else locks.baseCache x }

def setShortcutLock (locks : OnceLockTable) (cid tgt : CellId) : OnceLockTable :=
  { locks with shortcutCache := fun x => if x = cid then some tgt else locks.shortcutCache x }

/-- L1 worker base-point evaluation that consults the racing `OnceLock` `baseCache` and
    interior path-compression `shortcutCache` before falling back to direct DAG evaluation. -/
def evalCellWithLocks (st : MemoStore) (locks : OnceLockTable) (cid : CellId) : CanonPt :=
  match locks.baseCache cid with
  | some pt => pt
  | none =>
    match locks.shortcutCache cid with
    | some tgt =>
      match locks.baseCache tgt with
      | some pt => pt
      | none => pureBasePt (denoteCell st tgt)
    | none => pureBasePt (denoteCell st cid)

/-- **Write-Once Cache Lookup Soundness**: Regardless of which `OnceLock` caches or shortcuts
    were populated by racing workers, `evalCellWithLocks` returns the exact pure `base_pt`. -/
theorem evalCellWithLocks_eq {st : MemoStore} {locks : OnceLockTable}
    (hlwf : OnceLockWF st locks) (cid : CellId) :
    evalCellWithLocks st locks cid = pureBasePt (denoteCell st cid) := by
  unfold evalCellWithLocks
  cases hb : locks.baseCache cid with
  | some pt => exact (hlwf.baseSound cid pt hb).2
  | none =>
    cases hs : locks.shortcutCache cid with
    | none => rfl
    | some tgt =>
      have ⟨_, _, hpt⟩ := hlwf.shortcutSound cid tgt hs
      dsimp only
      cases hb2 : locks.baseCache tgt with
      | some pt =>
        have ⟨_, hpt2⟩ := hlwf.baseSound tgt pt hb2
        exact hpt2.trans hpt
      | none => exact hpt

/-- L1 worker query evaluation using the racing `OnceLockTable`. -/
def evalWaitPayloadWithLocks (st : MemoStore) (locks : OnceLockTable) : WaitPayload → Bool
  | .qBeta w => decide (evalCellWithLocks st locks w = originPt)
  | .qPair r1 r2 => decide (evalCellWithLocks st locks r1 = evalCellWithLocks st locks r2)

theorem evalWaitPayloadWithLocks_eq {st : MemoStore} {locks : OnceLockTable}
    (hlwf : OnceLockWF st locks) (p : WaitPayload) :
    evalWaitPayloadWithLocks st locks p = evalWaitPayload st p := by
  cases p with
  | qBeta w =>
    simp [evalWaitPayloadWithLocks, evalWaitPayload, pureBetaStab, evalCellWithLocks_eq hlwf]
  | qPair r1 r2 =>
    simp [evalWaitPayloadWithLocks, evalWaitPayload, purePairEq, evalCellWithLocks_eq hlwf]

/-- Mark a `WaitEntry` with `wid` as resolved using the racing `OnceLockTable`. -/
def resolveWaitInPool (st : MemoStore) (locks : OnceLockTable)
    (pool : List WaitEntry) (wid : WaitId) : List WaitEntry :=
  pool.map fun e =>
    if e.wid = wid then { e with result := some (evalWaitPayloadWithLocks st locks e.payload) }
    else e

/-- Remove all entries with `wid` from `waitPool`. -/
def removeWaitFromPool (pool : List WaitEntry) (wid : WaitId) : List WaitEntry :=
  pool.filter fun e => decide (e.wid ≠ wid)

/-- Concurrent Two-Layer Transition Relation `ConcStep s s'`:
    models arbitrary non-deterministic interleavings of L0 rewrites on unrelated ports,
    L1 `MemoCell` allocations/internings, write-once `OnceLock` fills (`base_pt` &
    interior path-compression `shortcut`), non-blocking `WaitBeta`/`WaitPair` dispatch,
    L1 worker resolution (using either `OnceLock` caches or direct evaluation), and L0 commits. -/
inductive ConcStep {n : Nat} : ConcState n → ConcState n → Prop where
  /-- L1 worker allocates (and optionally interns) a new immutable `MemoCell` in `store`. -/
  | allocCell (s : ConcState n) (p : CellPayload) (doIntern : Bool)
      (hp : p.childrenLt s.store.cells.length) :
      ConcStep s
        { s with
          store :=
            { cells := s.store.cells ++ [p],
              intern := if doIntern then (p, s.store.cells.length) :: s.store.intern else s.store.intern } }

  /-- L1 worker races to fill write-once `OnceLock` `base_pt` for `cid` (guard: currently `none`). -/
  | fillBaseLock (s : ConcState n) (cid : CellId)
      (hlt : cid < s.store.cells.length)
      (hempty : s.locks.baseCache cid = none) :
      ConcStep s
        { s with locks := setBaseLock s.locks cid (pureBasePt (denoteCell s.store cid)) }

  /-- L1 worker races to fill write-once `OnceLock` interior path-compression `shortcut`
      for `cid` pointing to a strictly smaller, semantically equivalent `tgt < cid`. -/
  | fillShortcutLock (s : ConcState n) (cid tgt : CellId)
      (hlt : cid < s.store.cells.length)
      (hdec : tgt < cid)
      (hempty : s.locks.shortcutCache cid = none)
      (heq : pureBasePt (denoteCell s.store tgt) = pureBasePt (denoteCell s.store cid)) :
      ConcStep s
        { s with locks := setShortcutLock s.locks cid tgt }

  /-- L0 dispatches a non-blocking `WaitBeta` query into `waitPool` while other ports stay live. -/
  | dispatchBeta (s : ConcState n) (i : Fin n) (w : CellId) (k : Nat)
      (hslot : s.slots i = .redexBeta w k) :
      ConcStep s
        { s with
          slots := updateSlot s.slots i (.waitBeta s.nextWid w k),
          waitPool := { wid := s.nextWid, payload := .qBeta w, result := none } :: s.waitPool,
          nextWid := s.nextWid + 1 }

  /-- L0 dispatches a non-blocking `WaitPair` query into `waitPool` while other ports stay live. -/
  | dispatchPair (s : ConcState n) (i : Fin n) (r1 r2 : CellId)
      (hslot : s.slots i = .redexPair r1 r2) :
      ConcStep s
        { s with
          slots := updateSlot s.slots i (.waitPair s.nextWid r1 r2),
          waitPool := { wid := s.nextWid, payload := .qPair r1 r2, result := none } :: s.waitPool,
          nextWid := s.nextWid + 1 }

  /-- Any L1 worker resolves an in-flight `WaitBeta` or `WaitPair` query (either via
      a filled `OnceLock` cache/shortcut hit or via direct Layer-1 evaluation). -/
  | l1Resolve (s : ConcState n) (e : WaitEntry)
      (hmem : e ∈ s.waitPool) (hnone : e.result = none) :
      ConcStep s
        { s with waitPool := resolveWaitInPool s.store s.locks s.waitPool e.wid }

  /-- L0 consumes a resolved `WaitBeta` result at port `i`, incrementing `u += 1`. -/
  | commitBeta (s : ConcState n) (i : Fin n) (wid : WaitId) (w : CellId) (k : Nat)
      (e : WaitEntry) (stab : Bool)
      (hslot : s.slots i = .waitBeta wid w k)
      (hmem : e ∈ s.waitPool) (hwid : e.wid = wid) (hres : e.result = some stab) :
      ConcStep s
        { s with
          slots := updateSlot s.slots i (.postBeta stab w k),
          waitPool := removeWaitFromPool s.waitPool wid,
          counts := { s.counts with u := s.counts.u + 1 } }

  /-- L0 runs a local beta administrative rewrite step at port `i` (can interleave freely
      while other ports have `WaitPair`/`WaitBeta` in flight). -/
  | l0BetaAdmin (s : ConcState n) (i : Fin n) (stab : Bool) (w : CellId) (k : Nat)
      (hslot : s.slots i = .postBeta stab w (k + 1)) :
      ConcStep s
        { s with
          slots := updateSlot s.slots i (.postBeta stab w k),
          counts := { s.counts with u := s.counts.u + 1 } }

  /-- L0 finalizes a completed beta port into its normal form. -/
  | l0BetaFinish (s : ConcState n) (i : Fin n) (stab : Bool) (w : CellId)
      (hslot : s.slots i = .postBeta stab w 0) :
      ConcStep s
        { s with
          slots := updateSlot s.slots i (.terminal (.betaDone stab (pureBasePt (denoteCell s.store w)))) }

  /-- L0 consumes a resolved `WaitPair` annihilation (`ans = true`), incrementing `u` and `dupAnn`. -/
  | commitPairAnn (s : ConcState n) (i : Fin n) (wid : WaitId) (r1 r2 : CellId)
      (e : WaitEntry)
      (hslot : s.slots i = .waitPair wid r1 r2)
      (hmem : e ∈ s.waitPool) (hwid : e.wid = wid) (hres : e.result = some true) :
      ConcStep s
        { s with
          slots := updateSlot s.slots i (.postAnn r1),
          waitPool := removeWaitFromPool s.waitPool wid,
          counts := { s.counts with u := s.counts.u + 1, dupAnn := s.counts.dupAnn + 1 } }

  /-- L0 consumes a resolved `WaitPair` commutation (`ans = false`), incrementing `u` and `dupComm`. -/
  | commitPairComm (s : ConcState n) (i : Fin n) (wid : WaitId) (r1 r2 : CellId)
      (e : WaitEntry)
      (hslot : s.slots i = .waitPair wid r1 r2)
      (hmem : e ∈ s.waitPool) (hwid : e.wid = wid) (hres : e.result = some false) :
      ConcStep s
        { s with
          slots := updateSlot s.slots i (.postComm r1 r2),
          waitPool := removeWaitFromPool s.waitPool wid,
          counts := { s.counts with u := s.counts.u + 1, dupComm := s.counts.dupComm + 1 } }

  /-- L0 executes local post-annihilation cleanup at port `i` concurrently with other queries. -/
  | l0LocalAnn (s : ConcState n) (i : Fin n) (r : CellId)
      (hslot : s.slots i = .postAnn r) :
      ConcStep s
        { s with
          slots := updateSlot s.slots i (.terminal (.annDone (pureBasePt (denoteCell s.store r)))) }

  /-- L0 executes local post-commutation rewiring at port `i` concurrently with other queries. -/
  | l0LocalComm (s : ConcState n) (i : Fin n) (r1 r2 : CellId)
      (hslot : s.slots i = .postComm r1 r2) :
      ConcStep s
        { s with
          slots := updateSlot s.slots i
            (.terminal (.commDone (pureBasePt (denoteCell s.store r1))
                                  (pureBasePt (denoteCell s.store r2)))),
          counts := { s.counts with u := s.counts.u + 1 } }

/-- Reflexive-transitive closure of `ConcStep`. -/
inductive ConcSteps {n : Nat} : ConcState n → ConcState n → Prop where
  | refl (s : ConcState n) : ConcSteps s s
  | tail {s1 s2 s3 : ConcState n} : ConcSteps s1 s2 → ConcStep s2 s3 → ConcSteps s1 s3

/-- Silent (memo/cache/dispatch/L1-resolve) concurrent transition relation:
    every silent step is a valid `ConcStep` and strictly preserves semantic denotation. -/
inductive SilentConcStep {n : Nat} : ConcState n → ConcState n → Prop where
  | allocCell (s : ConcState n) (p : CellPayload) (doIntern : Bool)
      (hp : p.childrenLt s.store.cells.length) :
      SilentConcStep s
        { s with
          store :=
            { cells := s.store.cells ++ [p],
              intern := if doIntern then (p, s.store.cells.length) :: s.store.intern else s.store.intern } }
  | fillBaseLock (s : ConcState n) (cid : CellId)
      (hlt : cid < s.store.cells.length) (hempty : s.locks.baseCache cid = none) :
      SilentConcStep s
        { s with locks := setBaseLock s.locks cid (pureBasePt (denoteCell s.store cid)) }
  | fillShortcutLock (s : ConcState n) (cid tgt : CellId)
      (hlt : cid < s.store.cells.length) (hdec : tgt < cid)
      (hempty : s.locks.shortcutCache cid = none)
      (heq : pureBasePt (denoteCell s.store tgt) = pureBasePt (denoteCell s.store cid)) :
      SilentConcStep s { s with locks := setShortcutLock s.locks cid tgt }
  | dispatchBeta (s : ConcState n) (i : Fin n) (w : CellId) (k : Nat)
      (hslot : s.slots i = .redexBeta w k) :
      SilentConcStep s
        { s with
          slots := updateSlot s.slots i (.waitBeta s.nextWid w k),
          waitPool := { wid := s.nextWid, payload := .qBeta w, result := none } :: s.waitPool,
          nextWid := s.nextWid + 1 }
  | dispatchPair (s : ConcState n) (i : Fin n) (r1 r2 : CellId)
      (hslot : s.slots i = .redexPair r1 r2) :
      SilentConcStep s
        { s with
          slots := updateSlot s.slots i (.waitPair s.nextWid r1 r2),
          waitPool := { wid := s.nextWid, payload := .qPair r1 r2, result := none } :: s.waitPool,
          nextWid := s.nextWid + 1 }
  | l1Resolve (s : ConcState n) (e : WaitEntry)
      (hmem : e ∈ s.waitPool) (hnone : e.result = none) :
      SilentConcStep s
        { s with waitPool := resolveWaitInPool s.store s.locks s.waitPool e.wid }

theorem SilentConcStep.toConcStep {n : Nat} {s s' : ConcState n} (h : SilentConcStep s s') :
    ConcStep s s' := by
  cases h with
  | allocCell p doIntern hp => exact ConcStep.allocCell s p doIntern hp
  | fillBaseLock cid hlt hempty => exact ConcStep.fillBaseLock s cid hlt hempty
  | fillShortcutLock cid tgt hlt hdec hempty heq =>
    exact ConcStep.fillShortcutLock s cid tgt hlt hdec hempty heq
  | dispatchBeta i w k hslot => exact ConcStep.dispatchBeta s i w k hslot
  | dispatchPair i r1 r2 hslot => exact ConcStep.dispatchPair s i r1 r2 hslot
  | l1Resolve e hmem hnone => exact ConcStep.l1Resolve s e hmem hnone

/-! ### 1.1 Explicit Physical Non-Confluence Witness (`[机证]`) -/

/-- Empty initial `OnceLockTable`. -/
def emptyLocks : OnceLockTable :=
  { baseCache := fun _ => none, shortcutCache := fun _ => none }

/-- Initial 1-slot concurrent state with an empty `MemoStore` and empty `OnceLockTable`. -/
def raceInitState : ConcState 1 :=
  { slots := fun _ => .terminal (.annDone originPt),
    waitPool := [],
    nextWid := 0,
    store := { cells := [], intern := [] },
    locks := emptyLocks,
    counts := { u := 0, dupAnn := 0, dupComm := 0 } }

/-- Two distinct atomic `CellPayload`s raced by Worker A and Worker B. -/
def payA : CellPayload := .bshift 0 1
def payB : CellPayload := .bshift 1 1

/-- Every `ConcStep` appends to `store.cells` monotonically (existing prefix never changes). -/
theorem concStep_cells_prefix {n : Nat} {s s' : ConcState n} (h : ConcStep s s')
    (i : Nat) (hlt : i < s.store.cells.length) :
    i < s'.store.cells.length ∧ s'.store.cells[i]? = s.store.cells[i]? := by
  cases h with
  | allocCell p doIntern hp =>
    exact ⟨by simp; omega, List.getElem?_append_left hlt⟩
  | _ => exact ⟨hlt, rfl⟩

theorem concSteps_cells_prefix {n : Nat} {s s' : ConcState n} (h : ConcSteps s s')
    (i : Nat) (hlt : i < s.store.cells.length) :
    i < s'.store.cells.length ∧ s'.store.cells[i]? = s.store.cells[i]? := by
  induction h with
  | refl => exact ⟨hlt, rfl⟩
  | tail _ hstep ih =>
    have ⟨h1, h2⟩ := ih
    have ⟨h3, h4⟩ := concStep_cells_prefix hstep i h1
    exact ⟨h3, h4.trans h2⟩

/-- **Theorem 1.1 (`[机证]` Physical Non-Confluence of the Shared `MemoStore`)**:
    Two valid concurrent worker allocation orders starting from `raceInitState`
    (Worker 1 allocates `payA` at ID 0 then `payB` at ID 1; Worker 2 allocates `payB` at ID 0
    then `payA` at ID 1) reach states `sAB` and `sBA` that have **NO common physical successor**
    (`∀ sC, ¬ (ConcSteps sAB sC ∧ ConcSteps sBA sC)`), proving strict physical non-confluence
    — even though their semantic denotations are identical (`denote sAB = denote sBA`)! -/
theorem theorem_physical_non_confluence :
    ∃ (sAB sBA : ConcState 1),
      ConcSteps raceInitState sAB ∧
      ConcSteps raceInitState sBA ∧
      sAB.store.cells[0]? = some payA ∧
      sBA.store.cells[0]? = some payB ∧
      denote sAB = denote sBA ∧
      (∀ sC : ConcState 1, ¬ (ConcSteps sAB sC ∧ ConcSteps sBA sC)) := by
  let sA : ConcState 1 :=
    { raceInitState with store := { cells := [payA], intern := [(payA, 0)] } }
  let sAB : ConcState 1 :=
    { raceInitState with store := { cells := [payA, payB], intern := [(payB, 1), (payA, 0)] } }
  let sB : ConcState 1 :=
    { raceInitState with store := { cells := [payB], intern := [(payB, 0)] } }
  let sBA : ConcState 1 :=
    { raceInitState with store := { cells := [payB, payA], intern := [(payA, 1), (payB, 0)] } }
  have h1 : ConcStep raceInitState sA :=
    ConcStep.allocCell raceInitState payA true trivial
  have h2 : ConcStep sA sAB :=
    ConcStep.allocCell sA payB true trivial
  have h3 : ConcStep raceInitState sB :=
    ConcStep.allocCell raceInitState payB true trivial
  have h4 : ConcStep sB sBA :=
    ConcStep.allocCell sB payA true trivial
  refine ⟨sAB, sBA,
    ConcSteps.tail (ConcSteps.tail (ConcSteps.refl _) h1) h2,
    ConcSteps.tail (ConcSteps.tail (ConcSteps.refl _) h3) h4,
    rfl, rfl, rfl, ?_⟩
  intro sC ⟨hAC, hBC⟩
  have ⟨_, hC1⟩ := concSteps_cells_prefix hAC 0 (by decide)
  have ⟨_, hC2⟩ := concSteps_cells_prefix hBC 0 (by decide)
  rw [hC1] at hC2
  simp [sAB, sBA, payA, payB] at hC2

/-- **Theorem 1.2 (`[机证]` `OnceLock` Fill-Order Race Non-Confluence)**:
    Two workers racing on a cell with ID 1 (a redundant `id` wrapper over ID 0):
    Worker 1 fills `baseCache 1` first, Worker 2 fills `shortcutCache 1 := some 0` first.
    They reach physically distinct `OnceLockTable` states (`s1.locks.baseCache 1 ≠ s2.locks.baseCache 1`)
    while preserving exact semantic denotation (`denote s1 = denote s2`). -/
theorem theorem_oncelock_race_distinct_but_semantically_equal :
    ∃ (s0 s1 s2 : ConcState 1),
      ConcWF s0 ∧
      ConcStep s0 s1 ∧
      ConcStep s0 s2 ∧
      s1.locks.baseCache 1 ≠ s2.locks.baseCache 1 ∧
      s1.locks.shortcutCache 1 ≠ s2.locks.shortcutCache 1 ∧
      denote s1 = denote s2 := by
  let st : MemoStore := { cells := [.id, .rev 0], intern := [] }
  let s0 : ConcState 1 :=
    { slots := fun _ => .redexBeta 1 0,
      waitPool := [],
      nextWid := 0,
      store := st,
      locks := emptyLocks,
      counts := { u := 0, dupAnn := 0, dupComm := 0 } }
  have hwf0 : ConcWF s0 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i p hg
      cases i with
      | zero =>
        change ([CellPayload.id, CellPayload.rev 0])[0]? = some p at hg
        simp at hg; subst hg; trivial
      | succ j =>
        cases j with
        | zero =>
          change ([CellPayload.id, CellPayload.rev 0])[1]? = some p at hg
          simp at hg; subst hg; exact Nat.zero_lt_one
        | succ k =>
          change ([CellPayload.id, CellPayload.rev 0])[k + 2]? = some p at hg
          simp at hg
    · intro k cid hm; cases hm
    · intro cid pt hg; change none = some pt at hg; cases hg
    · intro cid tgt hg; change none = some tgt at hg; cases hg
    · intro i; exact Nat.lt_succ_self 1
    · intro e hm; cases hm
    · intro i wid w k hs e hm; cases hm
    · intro i wid r1 r2 hs e hm; cases hm
    · intro e hm; cases hm
    · intro i; exact ⟨fun _ _ _ hs => (by cases hs), fun _ _ _ hs => (by cases hs)⟩
  let s1 : ConcState 1 :=
    { s0 with locks := setBaseLock s0.locks 1 (pureBasePt (denoteCell st 1)) }
  let s2 : ConcState 1 :=
    { s0 with locks := setShortcutLock s0.locks 1 0 }
  have hstep1 : ConcStep s0 s1 :=
    ConcStep.fillBaseLock s0 1 (by decide) rfl
  have hstep2 : ConcStep s0 s2 :=
    ConcStep.fillShortcutLock s0 1 0 (by decide) (by decide) rfl rfl
  refine ⟨s0, s1, s2, hwf0, hstep1, hstep2, ?_, ?_, rfl⟩
  · intro h
    change some (pureBasePt (denoteCell st 1)) = none at h
    cases h
  · intro h
    change none = some 0 at h
    cases h

/-! ### 1.2 Preservation of `ConcWF` & Write-Once Semantic Purity (`[机证]`) -/

theorem denoteSlot_append {st : MemoStore} (hwf : StoreWF st) (p : CellPayload)
    (newIntern : List (InternKey × CellId))
    {sl : ConcSlot} (hval : sl.validIds st) :
    denoteSlot { cells := st.cells ++ [p], intern := newIntern } sl = denoteSlot st sl := by
  cases sl with
  | redexBeta w k =>
    simp only [denoteSlot, denoteCell_append hwf p newIntern hval]
  | waitBeta wid w k =>
    simp only [denoteSlot, denoteCell_append hwf p newIntern hval]
  | postBeta stab w k =>
    simp only [denoteSlot, denoteCell_append hwf p newIntern hval]
  | redexPair r1 r2 =>
    simp only [denoteSlot, denoteCell_append hwf p newIntern hval.1,
               denoteCell_append hwf p newIntern hval.2]
  | waitPair wid r1 r2 =>
    simp only [denoteSlot, denoteCell_append hwf p newIntern hval.1,
               denoteCell_append hwf p newIntern hval.2]
  | postAnn r =>
    simp only [denoteSlot, denoteCell_append hwf p newIntern hval]
  | postComm r1 r2 =>
    simp only [denoteSlot, denoteCell_append hwf p newIntern hval.1,
               denoteCell_append hwf p newIntern hval.2]
  | terminal nf => rfl

/-- Every legal `ConcStep` preserves full concurrent machine well-formedness `ConcWF`. -/
theorem concStep_preserves_wf {n : Nat} {s s' : ConcState n}
    (hwf : ConcWF s) (hstep : ConcStep s s') : ConcWF s' := by
  cases hstep with
  | allocCell p doIntern hp =>
    let newIntern := if doIntern then (p, s.store.cells.length) :: s.store.intern else s.store.intern
    have hstep : s.store.cells.length < (s.store.cells ++ [p]).length := by simp
    refine ⟨StoreWF_append hwf.storeWF p hp doIntern,
            OnceLockWF_append hwf.storeWF hwf.locksWF p newIntern,
            ?_, ?_, hwf.waitBetaMatch, hwf.waitPairMatch, hwf.widFresh, hwf.slotWidFresh⟩
    · intro i
      have hv := hwf.slotsValid i
      cases hsi : s.slots i with
      | redexBeta w k => rw [hsi] at hv; exact Nat.lt_trans hv hstep
      | waitBeta wid w k => rw [hsi] at hv; exact Nat.lt_trans hv hstep
      | postBeta stab w k => rw [hsi] at hv; exact Nat.lt_trans hv hstep
      | redexPair r1 r2 => rw [hsi] at hv; exact ⟨Nat.lt_trans hv.1 hstep, Nat.lt_trans hv.2 hstep⟩
      | waitPair wid r1 r2 => rw [hsi] at hv; exact ⟨Nat.lt_trans hv.1 hstep, Nat.lt_trans hv.2 hstep⟩
      | postAnn r => rw [hsi] at hv; exact Nat.lt_trans hv hstep
      | postComm r1 r2 => rw [hsi] at hv; exact ⟨Nat.lt_trans hv.1 hstep, Nat.lt_trans hv.2 hstep⟩
      | terminal nf => trivial
    · intro e hm
      have ⟨hvp, hres⟩ := hwf.waitValid e hm
      refine ⟨?_, ?_⟩
      · cases hp0 : e.payload with
        | qBeta w => rw [hp0] at hvp; exact Nat.lt_trans hvp hstep
        | qPair r1 r2 => rw [hp0] at hvp; exact ⟨Nat.lt_trans hvp.1 hstep, Nat.lt_trans hvp.2 hstep⟩
      · intro b hb
        have heq := hres b hb
        rw [heq]
        cases hp0 : e.payload with
        | qBeta w =>
          rw [hp0] at hvp
          have hd := denoteCell_append hwf.storeWF p newIntern hvp
          simp only [evalWaitPayload]
          rw [hd]
        | qPair r1 r2 =>
          rw [hp0] at hvp
          have hd1 := denoteCell_append hwf.storeWF p newIntern hvp.1
          have hd2 := denoteCell_append hwf.storeWF p newIntern hvp.2
          simp only [evalWaitPayload]
          rw [hd1, hd2]
  | fillBaseLock cid hlt hempty =>
    refine ⟨hwf.storeWF, ?_, hwf.slotsValid, hwf.waitValid,
            hwf.waitBetaMatch, hwf.waitPairMatch, hwf.widFresh, hwf.slotWidFresh⟩
    constructor
    · intro x pt hg
      simp only [setBaseLock] at hg
      split at hg
      · rename_i hxc
        subst hxc
        injection hg with hpt
        exact ⟨hlt, hpt.symm⟩
      · exact hwf.locksWF.baseSound x pt hg
    · exact hwf.locksWF.shortcutSound
  | fillShortcutLock cid tgt hlt hdec hempty heq =>
    refine ⟨hwf.storeWF, ?_, hwf.slotsValid, hwf.waitValid,
            hwf.waitBetaMatch, hwf.waitPairMatch, hwf.widFresh, hwf.slotWidFresh⟩
    constructor
    · exact hwf.locksWF.baseSound
    · intro x y hg
      simp only [setShortcutLock] at hg
      split at hg
      · rename_i hxc
        subst hxc
        injection hg with hy
        subst hy
        exact ⟨hlt, hdec, heq⟩
      · exact hwf.locksWF.shortcutSound x y hg
  | dispatchBeta i w k hslot =>
    refine ⟨hwf.storeWF, hwf.locksWF, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simp [updateSlot]; have hv := hwf.slotsValid j; rw [hslot] at hv; exact hv
      · simp [updateSlot, hji]; exact hwf.slotsValid j
    · intro e hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · refine ⟨?_, fun b hb => by cases hb⟩
        have hv := hwf.slotsValid i; rw [hslot] at hv; exact hv
      · exact hwf.waitValid e hm'
    · intro j wid' w' k' hsj e hm hwid'
      simp only [List.mem_cons] at hm
      by_cases hji : j = i
      · subst hji
        simp [updateSlot] at hsj
        rcases hsj with ⟨rfl, rfl, rfl⟩
        rcases hm with rfl | hm'
        · rfl
        · have hlt := hwf.widFresh e hm'
          exact absurd hwid' (Nat.ne_of_lt hlt)
      · simp [updateSlot, hji] at hsj
        rcases hm with rfl | hm'
        · have hlt := (hwf.slotWidFresh j).1 wid' w' k' hsj
          exact absurd hwid'.symm (Nat.ne_of_lt hlt)
        · exact hwf.waitBetaMatch j wid' w' k' hsj e hm' hwid'
    · intro j wid' r1 r2 hsj e hm hwid'
      simp only [List.mem_cons] at hm
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj
        rcases hm with rfl | hm'
        · have hlt := (hwf.slotWidFresh j).2 wid' r1 r2 hsj
          exact absurd hwid'.symm (Nat.ne_of_lt hlt)
        · exact hwf.waitPairMatch j wid' r1 r2 hsj e hm' hwid'
    · intro e hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hwf.widFresh e hm') (Nat.lt_succ_self _)
    · intro j
      by_cases hji : j = i
      · subst hji
        constructor
        · intro wid' w' k' hsj; simp [updateSlot] at hsj; rcases hsj with ⟨rfl, _, _⟩; exact Nat.lt_succ_self _
        · intro wid' r1 r2 hsj; simp [updateSlot] at hsj
      · simp [updateSlot, hji]
        constructor
        · intro wid' w' k' hsj; exact Nat.lt_trans ((hwf.slotWidFresh j).1 wid' w' k' hsj) (Nat.lt_succ_self _)
        · intro wid' r1 r2 hsj; exact Nat.lt_trans ((hwf.slotWidFresh j).2 wid' r1 r2 hsj) (Nat.lt_succ_self _)
  | dispatchPair i r1 r2 hslot =>
    refine ⟨hwf.storeWF, hwf.locksWF, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simp [updateSlot]; have hv := hwf.slotsValid j; rw [hslot] at hv; exact hv
      · simp [updateSlot, hji]; exact hwf.slotsValid j
    · intro e hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · refine ⟨?_, fun b hb => by cases hb⟩
        have hv := hwf.slotsValid i; rw [hslot] at hv; exact hv
      · exact hwf.waitValid e hm'
    · intro j wid' w' k' hsj e hm hwid'
      simp only [List.mem_cons] at hm
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj
        rcases hm with rfl | hm'
        · have hlt := (hwf.slotWidFresh j).1 wid' w' k' hsj
          exact absurd hwid'.symm (Nat.ne_of_lt hlt)
        · exact hwf.waitBetaMatch j wid' w' k' hsj e hm' hwid'
    · intro j wid' a b hsj e hm hwid'
      simp only [List.mem_cons] at hm
      by_cases hji : j = i
      · subst hji
        simp [updateSlot] at hsj
        rcases hsj with ⟨rfl, rfl, rfl⟩
        rcases hm with rfl | hm'
        · rfl
        · have hlt := hwf.widFresh e hm'
          exact absurd hwid' (Nat.ne_of_lt hlt)
      · simp [updateSlot, hji] at hsj
        rcases hm with rfl | hm'
        · have hlt := (hwf.slotWidFresh j).2 wid' a b hsj
          exact absurd hwid'.symm (Nat.ne_of_lt hlt)
        · exact hwf.waitPairMatch j wid' a b hsj e hm' hwid'
    · intro e hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact Nat.lt_succ_self _
      · exact Nat.lt_trans (hwf.widFresh e hm') (Nat.lt_succ_self _)
    · intro j
      by_cases hji : j = i
      · subst hji
        constructor
        · intro wid' w' k' hsj; simp [updateSlot] at hsj
        · intro wid' a b hsj; simp [updateSlot] at hsj; rcases hsj with ⟨rfl, _, _⟩; exact Nat.lt_succ_self _
      · simp [updateSlot, hji]
        constructor
        · intro wid' w' k' hsj; exact Nat.lt_trans ((hwf.slotWidFresh j).1 wid' w' k' hsj) (Nat.lt_succ_self _)
        · intro wid' a b hsj; exact Nat.lt_trans ((hwf.slotWidFresh j).2 wid' a b hsj) (Nat.lt_succ_self _)
  | l1Resolve e hmem hnone =>
    refine ⟨hwf.storeWF, hwf.locksWF, hwf.slotsValid, ?_, ?_, ?_, ?_, hwf.slotWidFresh⟩
    · intro e' hm'
      simp only [resolveWaitInPool, List.mem_map] at hm'
      rcases hm' with ⟨x, hxm, rfl⟩
      split
      · refine ⟨(hwf.waitValid x hxm).1, fun b hb => ?_⟩
        injection hb with hb'
        subst hb'
        exact evalWaitPayloadWithLocks_eq hwf.locksWF x.payload
      · exact hwf.waitValid x hxm
    · intro j wid' w' k' hsj e' hm' hwid'
      simp only [resolveWaitInPool, List.mem_map] at hm'
      rcases hm' with ⟨x, hxm, rfl⟩
      by_cases hxw : x.wid = e.wid <;> simp [hxw] at hwid' ⊢
      · exact hwf.waitBetaMatch j wid' w' k' hsj x hxm (hxw.trans hwid')
      · exact hwf.waitBetaMatch j wid' w' k' hsj x hxm hwid'
    · intro j wid' r1 r2 hsj e' hm' hwid'
      simp only [resolveWaitInPool, List.mem_map] at hm'
      rcases hm' with ⟨x, hxm, rfl⟩
      by_cases hxw : x.wid = e.wid <;> simp [hxw] at hwid' ⊢
      · exact hwf.waitPairMatch j wid' r1 r2 hsj x hxm (hxw.trans hwid')
      · exact hwf.waitPairMatch j wid' r1 r2 hsj x hxm hwid'
    · intro e' hm'
      simp only [resolveWaitInPool, List.mem_map] at hm'
      rcases hm' with ⟨x, hxm, rfl⟩
      split <;> exact hwf.widFresh x hxm
  | commitBeta i wid w k e stab hslot hmem hwid hres =>
    refine ⟨hwf.storeWF, hwf.locksWF, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simp [updateSlot]; have hv := hwf.slotsValid j; rw [hslot] at hv; exact hv
      · simp [updateSlot, hji]; exact hwf.slotsValid j
    · intro x hm
      simp only [removeWaitFromPool, List.mem_filter] at hm
      exact hwf.waitValid x hm.1
    · intro j wid' w' k' hsj x hm hwid'
      simp only [removeWaitFromPool, List.mem_filter] at hm
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj
        exact hwf.waitBetaMatch j wid' w' k' hsj x hm.1 hwid'
    · intro j wid' r1 r2 hsj x hm hwid'
      simp only [removeWaitFromPool, List.mem_filter] at hm
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj
        exact hwf.waitPairMatch j wid' r1 r2 hsj x hm.1 hwid'
    · intro x hm
      simp only [removeWaitFromPool, List.mem_filter] at hm
      exact hwf.widFresh x hm.1
    · intro j
      by_cases hji : j = i
      · subst hji; exact ⟨fun _ _ _ hs => by simp [updateSlot] at hs, fun _ _ _ hs => by simp [updateSlot] at hs⟩
      · simp [updateSlot, hji]; exact hwf.slotWidFresh j
  | l0BetaAdmin i stab w k hslot =>
    refine ⟨hwf.storeWF, hwf.locksWF, ?_, hwf.waitValid, ?_, ?_, hwf.widFresh, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simp [updateSlot]; have hv := hwf.slotsValid j; rw [hslot] at hv; exact hv
      · simp [updateSlot, hji]; exact hwf.slotsValid j
    · intro j wid' w' k' hsj x hm hwid'
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj; exact hwf.waitBetaMatch j wid' w' k' hsj x hm hwid'
    · intro j wid' r1 r2 hsj x hm hwid'
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj; exact hwf.waitPairMatch j wid' r1 r2 hsj x hm hwid'
    · intro j
      by_cases hji : j = i
      · subst hji; exact ⟨fun _ _ _ hs => by simp [updateSlot] at hs, fun _ _ _ hs => by simp [updateSlot] at hs⟩
      · simp [updateSlot, hji]; exact hwf.slotWidFresh j
  | l0BetaFinish i stab w hslot =>
    refine ⟨hwf.storeWF, hwf.locksWF, ?_, hwf.waitValid, ?_, ?_, hwf.widFresh, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simp [updateSlot, ConcSlot.validIds]
      · simp [updateSlot, hji]; exact hwf.slotsValid j
    · intro j wid' w' k' hsj x hm hwid'
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj; exact hwf.waitBetaMatch j wid' w' k' hsj x hm hwid'
    · intro j wid' r1 r2 hsj x hm hwid'
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj; exact hwf.waitPairMatch j wid' r1 r2 hsj x hm hwid'
    · intro j
      by_cases hji : j = i
      · subst hji; exact ⟨fun _ _ _ hs => by simp [updateSlot] at hs, fun _ _ _ hs => by simp [updateSlot] at hs⟩
      · simp [updateSlot, hji]; exact hwf.slotWidFresh j
  | commitPairAnn i wid r1 r2 e hslot hmem hwid hres =>
    refine ⟨hwf.storeWF, hwf.locksWF, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simp [updateSlot]; have hv := hwf.slotsValid j; rw [hslot] at hv; exact hv.1
      · simp [updateSlot, hji]; exact hwf.slotsValid j
    · intro x hm
      simp only [removeWaitFromPool, List.mem_filter] at hm
      exact hwf.waitValid x hm.1
    · intro j wid' w' k' hsj x hm hwid'
      simp only [removeWaitFromPool, List.mem_filter] at hm
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj; exact hwf.waitBetaMatch j wid' w' k' hsj x hm.1 hwid'
    · intro j wid' a b hsj x hm hwid'
      simp only [removeWaitFromPool, List.mem_filter] at hm
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj; exact hwf.waitPairMatch j wid' a b hsj x hm.1 hwid'
    · intro x hm
      simp only [removeWaitFromPool, List.mem_filter] at hm
      exact hwf.widFresh x hm.1
    · intro j
      by_cases hji : j = i
      · subst hji; exact ⟨fun _ _ _ hs => by simp [updateSlot] at hs, fun _ _ _ hs => by simp [updateSlot] at hs⟩
      · simp [updateSlot, hji]; exact hwf.slotWidFresh j
  | commitPairComm i wid r1 r2 e hslot hmem hwid hres =>
    refine ⟨hwf.storeWF, hwf.locksWF, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simp [updateSlot]; have hv := hwf.slotsValid j; rw [hslot] at hv; exact hv
      · simp [updateSlot, hji]; exact hwf.slotsValid j
    · intro x hm
      simp only [removeWaitFromPool, List.mem_filter] at hm
      exact hwf.waitValid x hm.1
    · intro j wid' w' k' hsj x hm hwid'
      simp only [removeWaitFromPool, List.mem_filter] at hm
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj; exact hwf.waitBetaMatch j wid' w' k' hsj x hm.1 hwid'
    · intro j wid' a b hsj x hm hwid'
      simp only [removeWaitFromPool, List.mem_filter] at hm
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj; exact hwf.waitPairMatch j wid' a b hsj x hm.1 hwid'
    · intro x hm
      simp only [removeWaitFromPool, List.mem_filter] at hm
      exact hwf.widFresh x hm.1
    · intro j
      by_cases hji : j = i
      · subst hji; exact ⟨fun _ _ _ hs => by simp [updateSlot] at hs, fun _ _ _ hs => by simp [updateSlot] at hs⟩
      · simp [updateSlot, hji]; exact hwf.slotWidFresh j
  | l0LocalAnn i r hslot =>
    refine ⟨hwf.storeWF, hwf.locksWF, ?_, hwf.waitValid, ?_, ?_, hwf.widFresh, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simp [updateSlot, ConcSlot.validIds]
      · simp [updateSlot, hji]; exact hwf.slotsValid j
    · intro j wid' w' k' hsj x hm hwid'
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj; exact hwf.waitBetaMatch j wid' w' k' hsj x hm hwid'
    · intro j wid' a b hsj x hm hwid'
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj; exact hwf.waitPairMatch j wid' a b hsj x hm hwid'
    · intro j
      by_cases hji : j = i
      · subst hji; exact ⟨fun _ _ _ hs => by simp [updateSlot] at hs, fun _ _ _ hs => by simp [updateSlot] at hs⟩
      · simp [updateSlot, hji]; exact hwf.slotWidFresh j
  | l0LocalComm i r1 r2 hslot =>
    refine ⟨hwf.storeWF, hwf.locksWF, ?_, hwf.waitValid, ?_, ?_, hwf.widFresh, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji; simp [updateSlot, ConcSlot.validIds]
      · simp [updateSlot, hji]; exact hwf.slotsValid j
    · intro j wid' w' k' hsj x hm hwid'
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj; exact hwf.waitBetaMatch j wid' w' k' hsj x hm hwid'
    · intro j wid' a b hsj x hm hwid'
      by_cases hji : j = i
      · subst hji; simp [updateSlot] at hsj
      · simp [updateSlot, hji] at hsj; exact hwf.waitPairMatch j wid' a b hsj x hm hwid'
    · intro j
      by_cases hji : j = i
      · subst hji; exact ⟨fun _ _ _ hs => by simp [updateSlot] at hs, fun _ _ _ hs => by simp [updateSlot] at hs⟩
      · simp [updateSlot, hji]; exact hwf.slotWidFresh j

theorem concSteps_preserves_wf {n : Nat} {s s' : ConcState n}
    (hwf : ConcWF s) (hsteps : ConcSteps s s') : ConcWF s' := by
  induction hsteps with
  | refl => exact hwf
  | tail _ hstep ih => exact concStep_preserves_wf ih hstep

/-- **Theorem 1.3 (`[机证]` Write-Once Semantic Purity)**:
    Every silent concurrent transition — `MemoCell` allocation/interning (`allocCell`),
    `OnceLock` `base_pt` fill (`fillBaseLock`), `OnceLock` interior path-compression
    shortcut fill (`fillShortcutLock`), non-blocking `WaitBeta`/`WaitPair` dispatch, and
    L1 worker query resolution (`l1Resolve`) — strictly preserves BOTH semantic denotation
    `denote s' = denote s` AND all observable counters `s'.counts = s.counts`! -/
theorem theorem_write_once_semantic_purity {n : Nat} {s s' : ConcState n}
    (hwf : ConcWF s) (hstep : SilentConcStep s s') :
    denote s' = denote s ∧ s'.counts = s.counts := by
  cases hstep with
  | allocCell p doIntern hp =>
    refine ⟨?_, rfl⟩
    unfold denote
    congr 1
    funext i
    exact denoteSlot_append hwf.storeWF p _ (hwf.slotsValid i)
  | fillBaseLock _ _ _ => exact ⟨rfl, rfl⟩
  | fillShortcutLock _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | dispatchBeta i w k hslot =>
    refine ⟨?_, rfl⟩
    unfold denote
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji; simp [updateSlot, hslot, denoteSlot]
    · simp [updateSlot, hji]
  | dispatchPair i r1 r2 hslot =>
    refine ⟨?_, rfl⟩
    unfold denote
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji; simp [updateSlot, hslot, denoteSlot]
    · simp [updateSlot, hji]
  | l1Resolve _ _ _ => exact ⟨rfl, rfl⟩

/-! ### 1.3 Pure S8S10 Layer, Strong Diamond, Church-Rosser Confluence & Linearizability (`[机证]`) -/

/-- Exact pure S8S10 single-slot transition on `PureSlot` with its exact counter delta. -/
def pureSlotStep : PureSlot → Option (PureSlot × Counters)
  | .pureBeta pt k =>
    some (.purePostBeta (decide (pt = originPt)) pt k, { u := 1, dupAnn := 0, dupComm := 0 })
  | .purePostBeta stab pt (k + 1) =>
    some (.purePostBeta stab pt k, { u := 1, dupAnn := 0, dupComm := 0 })
  | .purePostBeta stab pt 0 =>
    some (.pureTerminal (.betaDone stab pt), { u := 0, dupAnn := 0, dupComm := 0 })
  | .purePair pt1 pt2 =>
    if pt1 = pt2 then
      some (.purePostAnn pt1, { u := 1, dupAnn := 1, dupComm := 0 })
    else
      some (.purePostComm pt1 pt2, { u := 1, dupAnn := 0, dupComm := 1 })
  | .purePostAnn pt =>
    some (.pureTerminal (.annDone pt), { u := 0, dupAnn := 0, dupComm := 0 })
  | .purePostComm pt1 pt2 =>
    some (.pureTerminal (.commDone pt1 pt2), { u := 1, dupAnn := 0, dupComm := 0 })
  | .pureTerminal _ => none

/-- Add two counter triples componentwise. -/
def Counters.add (a b : Counters) : Counters :=
  { u := a.u + b.u, dupAnn := a.dupAnn + b.dupAnn, dupComm := a.dupComm + b.dupComm }

theorem Counters.add_comm_right (a b c : Counters) :
    (a.add b).add c = (a.add c).add b := by
  cases a; cases b; cases c
  simp only [Counters.add]
  congr 1 <;> omega

/-- Pure S8S10 single-step transition firing any active orthogonal port `i : Fin n`. -/
inductive PureStep {n : Nat} : PureS8S10State n → PureS8S10State n → Prop where
  | fire (p : PureS8S10State n) (i : Fin n) (sl' : PureSlot) (dc : Counters)
      (h : pureSlotStep (p.slots i) = some (sl', dc)) :
      PureStep p { slots := updateSlot p.slots i sl', counts := p.counts.add dc }

/-- Reflexive-transitive closure of `PureStep`. -/
inductive PureSteps {n : Nat} : PureS8S10State n → PureS8S10State n → Prop where
  | refl (p : PureS8S10State n) : PureSteps p p
  | tail {p1 p2 p3 : PureS8S10State n} : PureSteps p1 p2 → PureStep p2 p3 → PureSteps p1 p3

theorem PureSteps.trans {n : Nat} {a b c : PureS8S10State n}
    (h1 : PureSteps a b) (h2 : PureSteps b c) : PureSteps a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact PureSteps.tail ih hstep

theorem PureSteps.single {n : Nat} {a b : PureS8S10State n} (h : PureStep a b) : PureSteps a b :=
  PureSteps.tail (PureSteps.refl a) h

/-- **Exact Projection Theorem**: Every legal `ConcStep` from a well-formed state either
    leaves `denote` unchanged (stuttering step) or projects to an exact `PureStep`! -/
theorem theorem_concStep_projects_to_pure {n : Nat} {s s' : ConcState n}
    (hwf : ConcWF s) (hstep : ConcStep s s') :
    denote s' = denote s ∨ PureStep (denote s) (denote s') := by
  cases hstep with
  | allocCell p doIntern hp =>
    left
    exact (theorem_write_once_semantic_purity hwf (SilentConcStep.allocCell s p doIntern hp)).1
  | fillBaseLock _ _ _ => left; rfl
  | fillShortcutLock _ _ _ _ _ _ => left; rfl
  | dispatchBeta i w k hslot =>
    left
    exact (theorem_write_once_semantic_purity hwf (SilentConcStep.dispatchBeta s i w k hslot)).1
  | dispatchPair i r1 r2 hslot =>
    left
    exact (theorem_write_once_semantic_purity hwf (SilentConcStep.dispatchPair s i r1 r2 hslot)).1
  | l1Resolve _ _ _ => left; rfl
  | commitBeta i wid w k e stab hslot hmem hwid hres =>
    right
    have hpay : e.payload = .qBeta w := hwf.waitBetaMatch i wid w k hslot e hmem hwid
    have hstab : stab = decide (pureBasePt (denoteCell s.store w) = originPt) := by
      have h1 := (hwf.waitValid e hmem).2 stab hres
      rw [hpay] at h1
      exact h1
    have hslotPure : (denote s).slots i = .pureBeta (pureBasePt (denoteCell s.store w)) k := by
      simp [denote, hslot, denoteSlot]
    have hfire : pureSlotStep ((denote s).slots i) =
        some (.purePostBeta stab (pureBasePt (denoteCell s.store w)) k,
              { u := 1, dupAnn := 0, dupComm := 0 }) := by
      rw [hslotPure, hstab]; rfl
    have heq : denote { s with
          slots := updateSlot s.slots i (.postBeta stab w k),
          waitPool := removeWaitFromPool s.waitPool wid,
          counts := { s.counts with u := s.counts.u + 1 } } =
        { slots := updateSlot (denote s).slots i (.purePostBeta stab (pureBasePt (denoteCell s.store w)) k),
          counts := (denote s).counts.add { u := 1, dupAnn := 0, dupComm := 0 } } := by
      cases hc : s.counts
      simp only [denote, Counters.add, hc]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [updateSlot, denoteSlot]
      · simp [updateSlot, hji]
    rw [heq]
    exact PureStep.fire (denote s) i _ _ hfire
  | l0BetaAdmin i stab w k hslot =>
    right
    have hslotPure : (denote s).slots i = .purePostBeta stab (pureBasePt (denoteCell s.store w)) (k + 1) := by
      simp [denote, hslot, denoteSlot]
    have hfire : pureSlotStep ((denote s).slots i) =
        some (.purePostBeta stab (pureBasePt (denoteCell s.store w)) k,
              { u := 1, dupAnn := 0, dupComm := 0 }) := by
      rw [hslotPure]; rfl
    have heq : denote { s with
          slots := updateSlot s.slots i (.postBeta stab w k),
          counts := { s.counts with u := s.counts.u + 1 } } =
        { slots := updateSlot (denote s).slots i (.purePostBeta stab (pureBasePt (denoteCell s.store w)) k),
          counts := (denote s).counts.add { u := 1, dupAnn := 0, dupComm := 0 } } := by
      cases hc : s.counts
      simp only [denote, Counters.add, hc]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [updateSlot, denoteSlot]
      · simp [updateSlot, hji]
    rw [heq]
    exact PureStep.fire (denote s) i _ _ hfire
  | l0BetaFinish i stab w hslot =>
    right
    have hslotPure : (denote s).slots i = .purePostBeta stab (pureBasePt (denoteCell s.store w)) 0 := by
      simp [denote, hslot, denoteSlot]
    have hfire : pureSlotStep ((denote s).slots i) =
        some (.pureTerminal (.betaDone stab (pureBasePt (denoteCell s.store w))),
              { u := 0, dupAnn := 0, dupComm := 0 }) := by
      rw [hslotPure]; rfl
    have heq : denote { s with
          slots := updateSlot s.slots i (.terminal (.betaDone stab (pureBasePt (denoteCell s.store w)))) } =
        { slots := updateSlot (denote s).slots i (.pureTerminal (.betaDone stab (pureBasePt (denoteCell s.store w)))),
          counts := (denote s).counts.add { u := 0, dupAnn := 0, dupComm := 0 } } := by
      cases hc : s.counts
      simp only [denote, Counters.add, hc]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [updateSlot, denoteSlot]
      · simp [updateSlot, hji]
    rw [heq]
    exact PureStep.fire (denote s) i _ _ hfire
  | commitPairAnn i wid r1 r2 e hslot hmem hwid hres =>
    right
    have hpay : e.payload = .qPair r1 r2 := hwf.waitPairMatch i wid r1 r2 hslot e hmem hwid
    have hEqPt : pureBasePt (denoteCell s.store r1) = pureBasePt (denoteCell s.store r2) := by
      have h1 := (hwf.waitValid e hmem).2 true hres
      rw [hpay] at h1
      simp [evalWaitPayload, purePairEq] at h1
      exact h1
    have hslotPure : (denote s).slots i =
        .purePair (pureBasePt (denoteCell s.store r1)) (pureBasePt (denoteCell s.store r2)) := by
      simp [denote, hslot, denoteSlot]
    have hfire : pureSlotStep ((denote s).slots i) =
        some (.purePostAnn (pureBasePt (denoteCell s.store r1)),
              { u := 1, dupAnn := 1, dupComm := 0 }) := by
      rw [hslotPure]; simp [pureSlotStep, hEqPt]
    have heq : denote { s with
          slots := updateSlot s.slots i (.postAnn r1),
          waitPool := removeWaitFromPool s.waitPool wid,
          counts := { s.counts with u := s.counts.u + 1, dupAnn := s.counts.dupAnn + 1 } } =
        { slots := updateSlot (denote s).slots i (.purePostAnn (pureBasePt (denoteCell s.store r1))),
          counts := (denote s).counts.add { u := 1, dupAnn := 1, dupComm := 0 } } := by
      cases hc : s.counts
      simp only [denote, Counters.add, hc]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [updateSlot, denoteSlot]
      · simp [updateSlot, hji]
    rw [heq]
    exact PureStep.fire (denote s) i _ _ hfire
  | commitPairComm i wid r1 r2 e hslot hmem hwid hres =>
    right
    have hpay : e.payload = .qPair r1 r2 := hwf.waitPairMatch i wid r1 r2 hslot e hmem hwid
    have hNePt : pureBasePt (denoteCell s.store r1) ≠ pureBasePt (denoteCell s.store r2) := by
      have h1 := (hwf.waitValid e hmem).2 false hres
      rw [hpay] at h1
      simp [evalWaitPayload, purePairEq] at h1
      exact h1
    have hslotPure : (denote s).slots i =
        .purePair (pureBasePt (denoteCell s.store r1)) (pureBasePt (denoteCell s.store r2)) := by
      simp [denote, hslot, denoteSlot]
    have hfire : pureSlotStep ((denote s).slots i) =
        some (.purePostComm (pureBasePt (denoteCell s.store r1)) (pureBasePt (denoteCell s.store r2)),
              { u := 1, dupAnn := 0, dupComm := 1 }) := by
      rw [hslotPure]; simp [pureSlotStep, hNePt]
    have heq : denote { s with
          slots := updateSlot s.slots i (.postComm r1 r2),
          waitPool := removeWaitFromPool s.waitPool wid,
          counts := { s.counts with u := s.counts.u + 1, dupComm := s.counts.dupComm + 1 } } =
        { slots := updateSlot (denote s).slots i
            (.purePostComm (pureBasePt (denoteCell s.store r1)) (pureBasePt (denoteCell s.store r2))),
          counts := (denote s).counts.add { u := 1, dupAnn := 0, dupComm := 1 } } := by
      cases hc : s.counts
      simp only [denote, Counters.add, hc]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [updateSlot, denoteSlot]
      · simp [updateSlot, hji]
    rw [heq]
    exact PureStep.fire (denote s) i _ _ hfire
  | l0LocalAnn i r hslot =>
    right
    have hslotPure : (denote s).slots i = .purePostAnn (pureBasePt (denoteCell s.store r)) := by
      simp [denote, hslot, denoteSlot]
    have hfire : pureSlotStep ((denote s).slots i) =
        some (.pureTerminal (.annDone (pureBasePt (denoteCell s.store r))),
              { u := 0, dupAnn := 0, dupComm := 0 }) := by
      rw [hslotPure]; rfl
    have heq : denote { s with
          slots := updateSlot s.slots i (.terminal (.annDone (pureBasePt (denoteCell s.store r)))) } =
        { slots := updateSlot (denote s).slots i (.pureTerminal (.annDone (pureBasePt (denoteCell s.store r)))),
          counts := (denote s).counts.add { u := 0, dupAnn := 0, dupComm := 0 } } := by
      cases hc : s.counts
      simp only [denote, Counters.add, hc]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [updateSlot, denoteSlot]
      · simp [updateSlot, hji]
    rw [heq]
    exact PureStep.fire (denote s) i _ _ hfire
  | l0LocalComm i r1 r2 hslot =>
    right
    have hslotPure : (denote s).slots i =
        .purePostComm (pureBasePt (denoteCell s.store r1)) (pureBasePt (denoteCell s.store r2)) := by
      simp [denote, hslot, denoteSlot]
    have hfire : pureSlotStep ((denote s).slots i) =
        some (.pureTerminal (.commDone (pureBasePt (denoteCell s.store r1))
                                       (pureBasePt (denoteCell s.store r2))),
              { u := 1, dupAnn := 0, dupComm := 0 }) := by
      rw [hslotPure]; rfl
    have heq : denote { s with
          slots := updateSlot s.slots i
            (.terminal (.commDone (pureBasePt (denoteCell s.store r1))
                                  (pureBasePt (denoteCell s.store r2)))),
          counts := { s.counts with u := s.counts.u + 1 } } =
        { slots := updateSlot (denote s).slots i
            (.pureTerminal (.commDone (pureBasePt (denoteCell s.store r1))
                                      (pureBasePt (denoteCell s.store r2)))),
          counts := (denote s).counts.add { u := 1, dupAnn := 0, dupComm := 0 } } := by
      cases hc : s.counts
      simp only [denote, Counters.add, hc]
      congr 1
      funext j
      by_cases hji : j = i
      · subst hji; simp [updateSlot, denoteSlot]
      · simp [updateSlot, hji]
    rw [heq]
    exact PureStep.fire (denote s) i _ _ hfire

/-- **Theorem 1.4 (`[机证]` Concurrent Linearizability)**:
    Every multi-step concurrent execution trace `ConcSteps s t` (with arbitrary interleaved
    L1 allocations, `OnceLock` races, in-flight queries, and out-of-order L0 commits)
    linearizes to a valid sequential pure S8S10 execution `PureSteps (denote s) (denote t)`. -/
theorem theorem_concurrent_linearizability {n : Nat} {s t : ConcState n}
    (hwf : ConcWF s) (hsteps : ConcSteps s t) :
    PureSteps (denote s) (denote t) := by
  induction hsteps with
  | refl => exact PureSteps.refl (denote s)
  | tail hprev hstep ih =>
    have hwf2 := concSteps_preserves_wf hwf hprev
    rcases theorem_concStep_projects_to_pure hwf2 hstep with heq | hpure
    · rw [heq]; exact ih
    · exact PureSteps.tail ih hpure

/-- **Theorem 1.5 (`[机证]` Strong Observational Diamond on Pure S8S10)**:
    If `p →₁ p₁` and `p →₁ p₂`, then either `p₁ = p₂` or there exists `p₃` such that
    `p₁ →₁ p₃` and `p₂ →₁ p₃` (with exact counter preservation!). -/
theorem theorem_pure_strong_diamond {n : Nat} {p p1 p2 : PureS8S10State n}
    (h1 : PureStep p p1) (h2 : PureStep p p2) :
    p1 = p2 ∨ ∃ p3, PureStep p1 p3 ∧ PureStep p2 p3 := by
  cases h1 with
  | fire i sl1 dc1 hf1 =>
    cases h2 with
    | fire j sl2 dc2 hf2 =>
      by_cases hij : i = j
      · subst hij
        rw [hf1] at hf2
        injection hf2 with hpair
        injection hpair with hsl hdc
        subst hsl; subst hdc
        left; rfl
      · right
        have hji : j ≠ i := fun h => hij h.symm
        let p3 : PureS8S10State n :=
          { slots := updateSlot (updateSlot p.slots i sl1) j sl2,
            counts := (p.counts.add dc1).add dc2 }
        refine ⟨p3, ?_, ?_⟩
        · have hf2' : pureSlotStep (updateSlot p.slots i sl1 j) = some (sl2, dc2) := by
            rw [updateSlot_ne p.slots hji sl1]; exact hf2
          exact PureStep.fire _ j sl2 dc2 hf2'
        · have hf1' : pureSlotStep (updateSlot p.slots j sl2 i) = some (sl1, dc1) := by
            rw [updateSlot_ne p.slots hij sl2]; exact hf1
          have hp3Eq :
              ({ slots := updateSlot (updateSlot p.slots j sl2) i sl1,
                 counts := (p.counts.add dc2).add dc1 } : PureS8S10State n) = p3 := by
            simp only [p3]
            rw [updateSlot_comm p.slots hij sl1 sl2, Counters.add_comm_right]
          rw [← hp3Eq]
          exact PureStep.fire _ i sl1 dc1 hf1'

/-- Strip lemma lifting Strong Diamond to one step vs many steps. -/
theorem pure_strip_lemma {n : Nat} {p p1 p2 : PureS8S10State n}
    (h1 : PureStep p p1) (h2 : PureSteps p p2) :
    ∃ p3, PureSteps p1 p3 ∧ (p2 = p3 ∨ PureStep p2 p3) := by
  induction h2 generalizing p1 with
  | refl => exact ⟨p1, PureSteps.refl p1, Or.inr h1⟩
  | tail hprev hstep ih =>
    rcases ih h1 with ⟨q, h1q, h2q | h2q⟩
    · subst h2q
      exact ⟨_, PureSteps.tail h1q hstep, Or.inl rfl⟩
    · rcases theorem_pure_strong_diamond h2q hstep with heq | ⟨r, hqr, h3r⟩
      · subst heq
        exact ⟨_, h1q, Or.inl rfl⟩
      · exact ⟨r, PureSteps.tail h1q hqr, Or.inr h3r⟩

/-- **Theorem 1.6 (`[机证]` Church-Rosser Confluence of Pure S8S10)**:
    For any `p →* p1` and `p →* p2`, there exists a common reduct `p3` with
    `p1 →* p3` and `p2 →* p3`. -/
theorem theorem_pure_confluent {n : Nat} {p p1 p2 : PureS8S10State n}
    (h1 : PureSteps p p1) (h2 : PureSteps p p2) :
    ∃ p3, PureSteps p1 p3 ∧ PureSteps p2 p3 := by
  induction h1 generalizing p2 with
  | refl => exact ⟨p2, h2, PureSteps.refl p2⟩
  | tail hprev hstep ih =>
    rcases ih h2 with ⟨q, hmidq, h2q⟩
    rcases pure_strip_lemma hstep hmidq with ⟨p3, h1r, hqr | hqr⟩
    · subst hqr; exact ⟨q, h1r, h2q⟩
    · exact ⟨p3, h1r, PureSteps.tail h2q hqr⟩

/-- Terminal predicate on a pure S8S10 state: every port is in normal form. -/
def IsPureTerminal {n : Nat} (p : PureS8S10State n) : Prop :=
  ∀ i : Fin n, ∃ nf, p.slots i = .pureTerminal nf

/-- Terminal predicate on a concurrent state: every L0 port is in normal form. -/
def IsConcTerminal {n : Nat} (s : ConcState n) : Prop :=
  ∀ i : Fin n, ∃ nf, s.slots i = .terminal nf

theorem isPureTerminal_of_isConcTerminal {n : Nat} {s : ConcState n}
    (ht : IsConcTerminal s) : IsPureTerminal (denote s) := by
  intro i
  rcases ht i with ⟨nf, hnf⟩
  exact ⟨nf, by simp [denote, hnf, denoteSlot]⟩

theorem pureTerminal_no_step {n : Nat} {p q : PureS8S10State n}
    (ht : IsPureTerminal p) (hstep : PureStep p q) : False := by
  cases hstep with
  | fire i _ _ hf =>
    rcases ht i with ⟨nf, hnf⟩
    rw [hnf] at hf
    cases hf

theorem pureTerminal_steps_eq {n : Nat} {p q : PureS8S10State n}
    (ht : IsPureTerminal p) (hsteps : PureSteps p q) : p = q := by
  induction hsteps with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact absurd hstep (pureTerminal_no_step ht)

/-- **Theorem 1.7 (`[机证]` Concurrent Observational Confluence & Exact Counter Invariance)**:
    Despite physical non-confluence of `MemoStore` cell IDs and `OnceLock` race orders
    (`theorem_physical_non_confluence`, `theorem_oncelock_race_distinct_but_semantically_equal`),
    ANY two concurrent interleavings `ConcSteps s t1` and `ConcSteps s t2` from a well-formed
    state `s` reaching terminal concurrent states `t1` and `t2` produce:
    1. **Bit-for-bit identical pure S8S10 normal forms at every port** (`denote t1 = denote t2`
       and `∀ i, t1.slots i = t2.slots i`), AND
    2. **Exact identical `(u, dup_ann, dup_comm)` counts** (`t1.counts = t2.counts`)! -/
theorem theorem_concurrent_observational_confluence {n : Nat} {s t1 t2 : ConcState n}
    (hwf : ConcWF s)
    (h1 : ConcSteps s t1) (h2 : ConcSteps s t2)
    (ht1 : IsConcTerminal t1) (ht2 : IsConcTerminal t2) :
    denote t1 = denote t2 ∧
    t1.counts = t2.counts ∧
    (∀ i : Fin n, t1.slots i = t2.slots i) := by
  have hp1 : PureSteps (denote s) (denote t1) := theorem_concurrent_linearizability hwf h1
  have hp2 : PureSteps (denote s) (denote t2) := theorem_concurrent_linearizability hwf h2
  rcases theorem_pure_confluent hp1 hp2 with ⟨p3, h13, h23⟩
  have heq1 : denote t1 = p3 := pureTerminal_steps_eq (isPureTerminal_of_isConcTerminal ht1) h13
  have heq2 : denote t2 = p3 := pureTerminal_steps_eq (isPureTerminal_of_isConcTerminal ht2) h23
  have hden : denote t1 = denote t2 := heq1.trans heq2.symm
  have hcnt : t1.counts = t2.counts := congrArg PureS8S10State.counts hden
  refine ⟨hden, hcnt, ?_⟩
  intro i
  rcases ht1 i with ⟨nf1, hnf1⟩
  rcases ht2 i with ⟨nf2, hnf2⟩
  have hsl := congrFun (congrArg PureS8S10State.slots hden) i
  simp only [denote, hnf1, hnf2, denoteSlot] at hsl
  injection hsl with hnfEq
  rw [hnf1, hnf2, hnfEq]

/-! ============================================================================
    PART 2 — Atomic `ERA` Reference-Counting Zero-Leak Reclamation
    ============================================================================ -/

/-- Multiplicity of `c` in a list of cell handles. -/
def listCount (c : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = c then 1 else 0) + listCount c xs

@[simp] theorem listCount_nil (c : Nat) : listCount c [] = 0 := rfl

@[simp] theorem listCount_cons (c x : Nat) (xs : List Nat) :
    listCount c (x :: xs) = (if x = c then 1 else 0) + listCount c xs := rfl

theorem listCount_append (c : Nat) (xs ys : List Nat) :
    listCount c (xs ++ ys) = listCount c xs + listCount c ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem listCount_eq_zero_of_not_mem {c : Nat} {xs : List Nat} (h : c ∉ xs) :
    listCount c xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne : x ≠ c := fun heq => h (heq ▸ List.mem_cons_self)
    have hnot : c ∉ xs := fun hm => h (List.mem_cons_of_mem x hm)
    simp [hne, ih hnot]

theorem listCount_pos_of_mem {c : Nat} {xs : List Nat} (h : c ∈ xs) :
    0 < listCount c xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hm
    · simp; omega
    · have := ih hm; simp; omega

/-- Remove one occurrence of `target` from a handle list. -/
def removeOne (target : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = target then xs else x :: removeOne target xs

theorem listCount_removeOne_self {c : Nat} {xs : List Nat} (hm : c ∈ xs) :
    listCount c (removeOne c xs) + 1 = listCount c xs := by
  induction xs with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.mem_cons] at hm
    by_cases hx : x = c
    · subst hx; simp [removeOne]; omega
    · rcases hm with rfl | hm'
      · exact absurd rfl hx
      · simp [removeOne, hx]
        have := ih hm'
        omega

theorem listCount_removeOne_ne {c k : Nat} (hne : k ≠ c) (xs : List Nat) :
    listCount k (removeOne c xs) = listCount k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = c
    · subst hx
      have hne' : x ≠ k := fun h => hne h.symm
      simp [removeOne, hne']
    · simp [removeOne, hx, ih]

theorem mem_of_mem_removeOne {y c : Nat} {xs : List Nat} (h : y ∈ removeOne c xs) : y ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    by_cases hx : x = c
    · simp [removeOne, hx] at h
      exact List.mem_cons_of_mem x h
    · simp [removeOne, hx] at h
      rcases h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih h')

/-- Remove a list of handles `ys` one-by-one from `xs` (for `Pass::Move` child ownership transfer). -/
def removeMany : List Nat → List Nat → List Nat
  | [], xs => xs
  | y :: ys, xs => removeMany ys (removeOne y xs)

/-- A `MemoCell` node in the RC heap: tracks `alive` flag, structural `children`,
    optional write-once `OnceLock` strong `shortcut` edge, and stored atomic `rc`. -/
structure HeapNode where
  alive : Bool
  children : List Nat
  shortcut : Option Nat
  rc : Nat
  deriving Repr, DecidableEq

/-- All strong outgoing references held by a live `HeapNode` (both structural children
    and any installed `OnceLock` shortcut edge). -/
def HeapNode.outEdges (nd : HeapNode) : List Nat :=
  nd.children ++ match nd.shortcut with | none => [] | some s => [s]

/-- Total strong incoming child+shortcut edges to cell `c` from all currently live cells. -/
def liveChildCount (c : Nat) : List HeapNode → Nat
  | [] => 0
  | nd :: rest => (if nd.alive then listCount c nd.outEdges else 0) + liveChildCount c rest

theorem liveChildCount_append (c : Nat) (xs ys : List HeapNode) :
    liveChildCount c (xs ++ ys) = liveChildCount c xs + liveChildCount c ys := by
  induction xs with
  | nil => simp [liveChildCount]
  | cons nd rest ih => simp [liveChildCount, ih, Nat.add_assoc]

theorem liveChildCount_set (c idx : Nat) (nodes : List HeapNode) (nd nd' : HeapNode)
    (hget : nodes[idx]? = some nd) :
    liveChildCount c (nodes.set idx nd') + (if nd.alive then listCount c nd.outEdges else 0) =
    liveChildCount c nodes + (if nd'.alive then listCount c nd'.outEdges else 0) := by
  induction nodes generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp at hget
      subst hget
      simp [liveChildCount]
      omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ, liveChildCount]
      have hsub := ih j hget
      omega

/-- Number of currently live `MemoCell`s in the heap. -/
def liveCount : List HeapNode → Nat
  | [] => 0
  | nd :: rest => (if nd.alive then 1 else 0) + liveCount rest

/-- Number of explicitly reclaimed (`alive = false`) `MemoCell`s in the heap. -/
def deadCount : List HeapNode → Nat
  | [] => 0
  | nd :: rest => (if nd.alive then 0 else 1) + deadCount rest

theorem liveCount_add_deadCount (nodes : List HeapNode) :
    liveCount nodes + deadCount nodes = nodes.length := by
  induction nodes with
  | nil => rfl
  | cons nd rest ih =>
    cases hal : nd.alive <;> simp [liveCount, deadCount, hal] <;> omega

theorem deadCount_append (xs ys : List HeapNode) :
    deadCount (xs ++ ys) = deadCount xs + deadCount ys := by
  induction xs with
  | nil => simp [deadCount]
  | cons nd rest ih => simp [deadCount, ih, Nat.add_assoc]

theorem deadCount_set (idx : Nat) (nodes : List HeapNode) (nd nd' : HeapNode)
    (hget : nodes[idx]? = some nd) :
    deadCount (nodes.set idx nd') + (if nd.alive then 0 else 1) =
    deadCount nodes + (if nd'.alive then 0 else 1) := by
  induction nodes generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp at hget; subst hget; simp [deadCount]; omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ, deadCount]
      have hsub := ih j hget
      omega

theorem liveCount_eq_zero_of_all_dead {nodes : List HeapNode}
    (hall : ∀ (i : Nat) (nd : HeapNode), nodes[i]? = some nd → nd.alive = false) :
    liveCount nodes = 0 := by
  induction nodes with
  | nil => rfl
  | cons hd tl ih =>
    have h0 : hd.alive = false := hall 0 hd rfl
    have htl : liveCount tl = 0 := ih fun i nd hg => hall (i + 1) nd hg
    simp [liveCount, h0, htl]

/-- Total live node+edge weight for well-founded iterative `EraQueue` termination. -/
def liveOutWeight : List HeapNode → Nat
  | [] => 0
  | nd :: rest => (if nd.alive then 1 + nd.outEdges.length else 0) + liveOutWeight rest

theorem liveOutWeight_set (idx : Nat) (nodes : List HeapNode) (nd nd' : HeapNode)
    (hget : nodes[idx]? = some nd) :
    liveOutWeight (nodes.set idx nd') + (if nd.alive then 1 + nd.outEdges.length else 0) =
    liveOutWeight nodes + (if nd'.alive then 1 + nd'.outEdges.length else 0) := by
  induction nodes generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp at hget; subst hget; simp [liveOutWeight]; omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ, liveOutWeight]
      have hsub := ih j hget
      omega

/-- Strict rank-decreasing acyclicity of all `MemoCell` structural children AND `OnceLock`
    shortcut edges: every outgoing edge `k` of cell `i` satisfies `k < i`. -/
def HeapAcyclic (nodes : List HeapNode) : Prop :=
  ∀ (i : Nat) (nd : HeapNode), nodes[i]? = some nd → ∀ k ∈ nd.outEdges, k < i

/-- Full Atomic `ERA` Reference-Counting State. -/
structure RCState where
  nodes : List HeapNode
  l0Roots : List Nat
  l1Roots : List Nat
  eraQueue : List Nat
  reclaimedCount : Nat
  deriving Repr, DecidableEq

/-- Single-`Nat` potential function strictly decreasing on every iterative `EraQueue` pop! -/
def eraPotential (st : RCState) : Nat :=
  st.eraQueue.length + liveOutWeight st.nodes

/-- **Exact Global DAG Reference-Counting Invariant (`RCInv`)**:
    1. Exact RC conservation: for every allocated cell `c`,
       `rc(c) = live_L0_refs(c) + live_L1_refs(c) + eraQueue_refs(c) + live_child_and_shortcut_edges(c)`.
    2. Live-iff-positive: `alive(c) = true ↔ rc(c) > 0` (zero zombie cells, zero use-after-free).
    3. Exact reclamation accounting: `reclaimedCount = deadCount nodes` (so `live + reclaimed = allocated`).
    4. Root & queue handle validity: all handles in `l0Roots`, `l1Roots`, `eraQueue` are `< allocated`.
    5. Acyclicity: all structural children and `OnceLock` shortcuts strictly decrease cell ID (`k < i`). -/
structure RCInv (st : RCState) : Prop where
  rcEq : ∀ (c : Nat) (nd : HeapNode), st.nodes[c]? = some nd →
    nd.rc = listCount c st.l0Roots + listCount c st.l1Roots +
            listCount c st.eraQueue + liveChildCount c st.nodes
  aliveIff : ∀ (c : Nat) (nd : HeapNode), st.nodes[c]? = some nd →
    (nd.alive = true ↔ 0 < nd.rc)
  reclaimedEq : st.reclaimedCount = deadCount st.nodes
  l0Valid : ∀ c ∈ st.l0Roots, c < st.nodes.length
  l1Valid : ∀ c ∈ st.l1Roots, c < st.nodes.length
  eraValid : ∀ c ∈ st.eraQueue, c < st.nodes.length
  acyclic : HeapAcyclic st.nodes

/-- Corollary: `live + reclaimed = allocated` holds at every invariant state. -/
theorem rcInv_live_add_reclaimed {st : RCState} (h : RCInv st) :
    liveCount st.nodes + st.reclaimedCount = st.nodes.length := by
  rw [h.reclaimedEq]
  exact liveCount_add_deadCount st.nodes

/-- Corollary (Zero Use-After-Free): Every handle in `l0Roots`, `l1Roots`, or `eraQueue`
    points to a currently live cell with `rc > 0`. -/
theorem rcInv_era_head_alive {st : RCState} (h : RCInv st) {c : Nat} {rest : List Nat}
    (hq : st.eraQueue = c :: rest) :
    ∃ nd, st.nodes[c]? = some nd ∧ nd.alive = true ∧ 0 < nd.rc := by
  have hlt : c < st.nodes.length := h.eraValid c (by rw [hq]; exact List.mem_cons_self)
  have hsome : ∃ nd, st.nodes[c]? = some nd := ⟨st.nodes[c], List.getElem?_eq_getElem hlt⟩
  rcases hsome with ⟨nd, hget⟩
  have hrc := h.rcEq c nd hget
  have hpos : 0 < nd.rc := by
    rw [hrc, hq]; simp; omega
  have halive : nd.alive = true := (h.aliveIff c nd hget).mpr hpos
  exact ⟨nd, hget, halive, hpos⟩

/-- Increment a single cell's `rc` by 1. -/
def incCellRC (nodes : List HeapNode) (c : Nat) : List HeapNode :=
  match nodes[c]? with
  | none => nodes
  | some nd => nodes.set c { nd with rc := nd.rc + 1 }

/-- Increment `rc` for every cell in a list of handles (for `Pass::Share` allocation). -/
def incCellsRC : List HeapNode → List Nat → List HeapNode
  | nodes, [] => nodes
  | nodes, c :: cs => incCellsRC (incCellRC nodes c) cs

/-- Legal Atomic `ERA` / L0 / L1 / Move / Share / OnceLock Transitions (`RCStep`). -/
inductive RCStep : RCState → RCState → Prop where
  /-- `Pass::Share`: clone an existing live L0 handle `c`, incrementing `rc(c) += 1`. -/
  | shareL0 (st : RCState) (c : Nat) (nd : HeapNode)
      (hmem : c ∈ st.l0Roots) (hget : st.nodes[c]? = some nd) :
      RCStep st
        { st with
          nodes := st.nodes.set c { nd with rc := nd.rc + 1 },
          l0Roots := c :: st.l0Roots }

  /-- `Pass::Share`: clone an existing live L0 handle `c` into an L1 worker, `rc(c) += 1`. -/
  | shareL0ToL1 (st : RCState) (c : Nat) (nd : HeapNode)
      (hmem : c ∈ st.l0Roots) (hget : st.nodes[c]? = some nd) :
      RCStep st
        { st with
          nodes := st.nodes.set c { nd with rc := nd.rc + 1 },
          l1Roots := c :: st.l1Roots }

  /-- `Pass::Move`: linearly move handle `c` from L0 to L1 with **ZERO atomic RC operations**. -/
  | moveL0ToL1 (st : RCState) (c : Nat) (hmem : c ∈ st.l0Roots) :
      RCStep st
        { st with
          l0Roots := removeOne c st.l0Roots,
          l1Roots := c :: st.l1Roots }

  /-- `Pass::Move`: linearly move handle `c` from L1 to L0 with **ZERO atomic RC operations**. -/
  | moveL1ToL0 (st : RCState) (c : Nat) (hmem : c ∈ st.l1Roots) :
      RCStep st
        { st with
          l0Roots := c :: st.l0Roots,
          l1Roots := removeOne c st.l1Roots }

  /-- Allocate a leaf `MemoCell` (`children = []`) owned by L0 (`rc = 1`). -/
  | allocLeaf (st : RCState) :
      RCStep st
        { st with
          nodes := st.nodes ++ [{ alive := true, children := [], shortcut := none, rc := 1 }],
          l0Roots := st.nodes.length :: st.l0Roots }

  /-- Allocate a unary `MemoCell` (`Rev`/`Lift`/`Pow`) via `Pass::Move` of an L0 child handle `c`
      — **ZERO atomic RC increment on `c`**! -/
  | allocUnaryMove (st : RCState) (c : Nat) (hmem : c ∈ st.l0Roots) :
      RCStep st
        { st with
          nodes := st.nodes ++ [{ alive := true, children := [c], shortcut := none, rc := 1 }],
          l0Roots := st.nodes.length :: removeOne c st.l0Roots }

  /-- Allocate a binary `MemoCell` (`Cat`) via `Pass::Share` of two live L0 handles `a, b`
      (incrementing `rc(a)` and `rc(b)`). -/
  | allocBinaryShare (st : RCState) (a b : Nat)
      (ha : a ∈ st.l0Roots) (hb : b ∈ st.l0Roots) :
      RCStep st
        { st with
          nodes := (incCellRC (incCellRC st.nodes a) b) ++
                   [{ alive := true, children := [a, b], shortcut := none, rc := 1 }],
          l0Roots := st.nodes.length :: st.l0Roots }

  /-- Install a write-once `OnceLock` strong shortcut edge `i → s` (with strict rank decrease
      `s < i` on an alive cell `i` with `shortcut = none`, sharing live cell `s` with `rc(s) += 1`). -/
  | fillOnceLockShortcut (st : RCState) (i s : Nat) (ndi nds : HeapNode)
      (hgi : st.nodes[i]? = some ndi) (halivei : ndi.alive = true) (hnone : ndi.shortcut = none)
      (hdec : s < i) (hgs : st.nodes[s]? = some nds) (halives : nds.alive = true) :
      RCStep st
        { st with
          nodes := (st.nodes.set i { ndi with shortcut := some s }).set s
                   { nds with rc := nds.rc + 1 } }

  /-- Drop an L0 root handle `c` into the iterative `EraQueue` (ownership transfer). -/
  | dropL0 (st : RCState) (c : Nat) (hmem : c ∈ st.l0Roots) :
      RCStep st
        { st with
          l0Roots := removeOne c st.l0Roots,
          eraQueue := c :: st.eraQueue }

  /-- Drop an L1 worker handle `c` into the iterative `EraQueue` (ownership transfer). -/
  | dropL1 (st : RCState) (c : Nat) (hmem : c ∈ st.l1Roots) :
      RCStep st
        { st with
          l1Roots := removeOne c st.l1Roots,
          eraQueue := c :: st.eraQueue }

  /-- Iterative `EraQueue` pop when `rc(c) > 1`: decrements `rc(c)` and keeps cell alive. -/
  | eraPopAlive (st : RCState) (c : Nat) (rest : List Nat) (nd : HeapNode)
      (hq : st.eraQueue = c :: rest)
      (hget : st.nodes[c]? = some nd)
      (hgt : 1 < nd.rc) :
      RCStep st
        { st with
          nodes := st.nodes.set c { nd with rc := nd.rc - 1 },
          eraQueue := rest }

  /-- Iterative `EraQueue` pop when `rc(c) = 1`: reclaims cell `c` (`alive := false`, `rc := 0`,
      `reclaimedCount += 1`) and pushes `nd.outEdges` (both structural children AND `OnceLock`
      shortcut!) onto `eraQueue` with **ZERO stack recursion**! -/
  | eraPopReclaim (st : RCState) (c : Nat) (rest : List Nat) (nd : HeapNode)
      (hq : st.eraQueue = c :: rest)
      (hget : st.nodes[c]? = some nd)
      (heq1 : nd.rc = 1) :
      RCStep st
        { st with
          nodes := st.nodes.set c { nd with alive := false, rc := 0 },
          eraQueue := nd.outEdges ++ rest,
          reclaimedCount := st.reclaimedCount + 1 }

/-- Helper: setting an element at `idx` in `nodes` leaves `getElem?` unchanged for `k ≠ idx`. -/
theorem getElem?_set_ne {α : Type} (xs : List α) (idx k : Nat) (v : α) (hne : k ≠ idx) :
    (xs.set idx v)[k]? = xs[k]? := by
  induction xs generalizing idx k with
  | nil => simp
  | cons hd tl ih =>
    cases idx with
    | zero =>
      cases k with
      | zero => exact absurd rfl hne
      | succ k' => simp
    | succ j =>
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.set_cons_succ, List.getElem?_cons_succ]
        exact ih j k' (fun h => hne (congrArg Nat.succ h))

theorem getElem?_set_eq {α : Type} (xs : List α) (idx : Nat) (v : α) (hlt : idx < xs.length) :
    (xs.set idx v)[idx]? = some v := by
  induction xs generalizing idx with
  | nil => simp at hlt
  | cons hd tl ih =>
    cases idx with
    | zero => simp
    | succ j =>
      simp only [List.set_cons_succ, List.getElem?_cons_succ]
      exact ih j (Nat.lt_of_succ_lt_succ hlt)

theorem getElem?_lt_length {α : Type} {xs : List α} {i : Nat} {v : α}
    (h : xs[i]? = some v) : i < xs.length := by
  match Nat.lt_or_ge i xs.length with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    rw [List.getElem?_eq_none hge] at h
    cases h

theorem liveChildCount_eq_zero_of_forall {c : Nat} :
    ∀ (nodes : List HeapNode),
      (∀ (i : Nat) (nd : HeapNode), nodes[i]? = some nd → nd.alive = false ∨ c ∉ nd.outEdges) →
      liveChildCount c nodes = 0
  | [], _ => rfl
  | nd :: rest, hall => by
    have h0 := hall 0 nd rfl
    have htl := liveChildCount_eq_zero_of_forall rest fun i x hg => hall (i + 1) x hg
    rcases h0 with hdead | hnot
    · simp [liveChildCount, hdead, htl]
    · simp [liveChildCount, listCount_eq_zero_of_not_mem hnot, htl]

theorem liveChildCount_zero_of_ge_len {nodes : List HeapNode} (hacyc : HeapAcyclic nodes)
    {c : Nat} (hge : nodes.length ≤ c) : liveChildCount c nodes = 0 := by
  apply liveChildCount_eq_zero_of_forall
  intro i nd hget
  right
  intro hm
  have hlt1 := hacyc i nd hget c hm
  have hlt2 := getElem?_lt_length hget
  omega

/-- Helper: `incCellRC` only bumps `rc` at `a` (preserving `alive`, `outEdges`, `deadCount`, `acyclic`). -/
theorem incCellRC_spec {nodes : List HeapNode} {a : Nat} {nda : HeapNode}
    (hga : nodes[a]? = some nda) :
    incCellRC nodes a = nodes.set a { nda with rc := nda.rc + 1 } := by
  simp [incCellRC, hga]

/-- **Theorem 2.1 (`[机证]` Exact RC Invariant Preservation)**:
    Every legal L0/L1/Move/Share/Alloc/OnceLock/Drop/EraPop transition preserves `RCInv`! -/
theorem theorem_rc_inv_preserved {st st' : RCState} (hinv : RCInv st) (hstep : RCStep st st') :
    RCInv st' := by
  cases hstep with
  | shareL0 c nd hmem hget =>
    have hlt : c < st.nodes.length := getElem?_lt_length hget
    have halive : nd.alive = true := by
      have hpos : 0 < nd.rc := by
        rw [hinv.rcEq c nd hget]; have := listCount_pos_of_mem hmem; omega
      exact (hinv.aliveIff c nd hget).mpr hpos
    have hlc : ∀ x, liveChildCount x (st.nodes.set c { nd with rc := nd.rc + 1 }) =
                    liveChildCount x st.nodes := by
      intro x
      have h := liveChildCount_set x c st.nodes nd { nd with rc := nd.rc + 1 } hget
      dsimp only [HeapNode.outEdges] at h
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k ndk hgk
      by_cases hkc : k = c
      · subst hkc
        rw [getElem?_set_eq st.nodes k _ hlt] at hgk
        injection hgk with hndEq; subst hndEq
        have hprev := hinv.rcEq k nd hget
        rw [hlc k]; simp [hprev]; omega
      · rw [getElem?_set_ne st.nodes c k _ hkc] at hgk
        have hprev := hinv.rcEq k ndk hgk
        have hne : c ≠ k := fun h => hkc h.symm
        rw [hlc k]; simp [hne, hprev]
    · intro k ndk hgk
      by_cases hkc : k = c
      · subst hkc
        rw [getElem?_set_eq st.nodes k _ hlt] at hgk
        injection hgk with hndEq; subst hndEq
        simp [halive]
      · rw [getElem?_set_ne st.nodes c k _ hkc] at hgk
        exact hinv.aliveIff k ndk hgk
    · have hdc := deadCount_set c st.nodes nd { nd with rc := nd.rc + 1 } hget
      dsimp only at hdc ⊢
      rw [hinv.reclaimedEq]; omega
    · intro x hm
      simp only [List.length_set]
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hlt
      · exact hinv.l0Valid x hm'
    · intro x hm; simp only [List.length_set]; exact hinv.l1Valid x hm
    · intro x hm; simp only [List.length_set]; exact hinv.eraValid x hm
    · intro i ndi hgi k hk
      by_cases hic : i = c
      · subst hic
        rw [getElem?_set_eq st.nodes i _ hlt] at hgi
        injection hgi with hndEq; subst hndEq
        exact hinv.acyclic i nd hget k hk
      · rw [getElem?_set_ne st.nodes c i _ hic] at hgi
        exact hinv.acyclic i ndi hgi k hk
  | shareL0ToL1 c nd hmem hget =>
    have hlt : c < st.nodes.length := getElem?_lt_length hget
    have halive : nd.alive = true := by
      have hpos : 0 < nd.rc := by
        rw [hinv.rcEq c nd hget]; have := listCount_pos_of_mem hmem; omega
      exact (hinv.aliveIff c nd hget).mpr hpos
    have hlc : ∀ x, liveChildCount x (st.nodes.set c { nd with rc := nd.rc + 1 }) =
                    liveChildCount x st.nodes := by
      intro x
      have h := liveChildCount_set x c st.nodes nd { nd with rc := nd.rc + 1 } hget
      dsimp only [HeapNode.outEdges] at h
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k ndk hgk
      by_cases hkc : k = c
      · subst hkc
        rw [getElem?_set_eq st.nodes k _ hlt] at hgk
        injection hgk with hndEq; subst hndEq
        have hprev := hinv.rcEq k nd hget
        rw [hlc k]; simp [hprev]; omega
      · rw [getElem?_set_ne st.nodes c k _ hkc] at hgk
        have hprev := hinv.rcEq k ndk hgk
        have hne : c ≠ k := fun h => hkc h.symm
        rw [hlc k]; simp [hne, hprev]
    · intro k ndk hgk
      by_cases hkc : k = c
      · subst hkc
        rw [getElem?_set_eq st.nodes k _ hlt] at hgk
        injection hgk with hndEq; subst hndEq
        simp [halive]
      · rw [getElem?_set_ne st.nodes c k _ hkc] at hgk
        exact hinv.aliveIff k ndk hgk
    · have hdc := deadCount_set c st.nodes nd { nd with rc := nd.rc + 1 } hget
      dsimp only at hdc ⊢
      rw [hinv.reclaimedEq]; omega
    · intro x hm; simp [List.length_set]; exact hinv.l0Valid x hm
    · intro x hm
      simp only [List.length_set]
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hlt
      · exact hinv.l1Valid x hm'
    · intro x hm; simp [List.length_set]; exact hinv.eraValid x hm
    · intro i ndi hgi k hk
      by_cases hic : i = c
      · subst hic
        rw [getElem?_set_eq st.nodes i _ hlt] at hgi
        injection hgi with hndEq; subst hndEq
        exact hinv.acyclic i nd hget k hk
      · rw [getElem?_set_ne st.nodes c i _ hic] at hgi
        exact hinv.acyclic i ndi hgi k hk
  | moveL0ToL1 c hmem =>
    refine ⟨?_, hinv.aliveIff, hinv.reclaimedEq, ?_, ?_, hinv.eraValid, hinv.acyclic⟩
    · intro k ndk hgk
      have hprev := hinv.rcEq k ndk hgk
      by_cases hkc : k = c
      · subst hkc
        have hrem := listCount_removeOne_self hmem
        simp; omega
      · have hne : c ≠ k := fun h => hkc h.symm
        rw [listCount_removeOne_ne hkc]
        simp [hne]; exact hprev
    · intro x hm; exact hinv.l0Valid x (mem_of_mem_removeOne hm)
    · intro x hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hinv.l0Valid x hmem
      · exact hinv.l1Valid x hm'
  | moveL1ToL0 c hmem =>
    refine ⟨?_, hinv.aliveIff, hinv.reclaimedEq, ?_, ?_, hinv.eraValid, hinv.acyclic⟩
    · intro k ndk hgk
      have hprev := hinv.rcEq k ndk hgk
      by_cases hkc : k = c
      · subst hkc
        have hrem := listCount_removeOne_self hmem
        simp; omega
      · have hne : c ≠ k := fun h => hkc h.symm
        rw [listCount_removeOne_ne hkc]
        simp [hne]; exact hprev
    · intro x hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hinv.l1Valid x hmem
      · exact hinv.l0Valid x hm'
    · intro x hm; exact hinv.l1Valid x (mem_of_mem_removeOne hm)
  | allocLeaf =>
    let fresh : HeapNode := { alive := true, children := [], shortcut := none, rc := 1 }
    have hstep : st.nodes.length < (st.nodes ++ [fresh]).length := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k ndk hgk
      rw [liveChildCount_append]
      have hfresh0 : liveChildCount k [fresh] = 0 := by simp [liveChildCount, fresh, HeapNode.outEdges]
      rw [hfresh0]
      by_cases hlt : k < st.nodes.length
      · rw [List.getElem?_append_left hlt] at hgk
        have hprev := hinv.rcEq k ndk hgk
        have hne : st.nodes.length ≠ k := by omega
        simp [hne, hprev]
      · by_cases heq : k = st.nodes.length
        · subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hgk
          simp at hgk; subst hgk
          have hl0 : listCount st.nodes.length st.l0Roots = 0 :=
            listCount_eq_zero_of_not_mem (fun hm => Nat.lt_irrefl _ (hinv.l0Valid _ hm))
          have hl1 : listCount st.nodes.length st.l1Roots = 0 :=
            listCount_eq_zero_of_not_mem (fun hm => Nat.lt_irrefl _ (hinv.l1Valid _ hm))
          have hera : listCount st.nodes.length st.eraQueue = 0 :=
            listCount_eq_zero_of_not_mem (fun hm => Nat.lt_irrefl _ (hinv.eraValid _ hm))
          have hlc := liveChildCount_zero_of_ge_len hinv.acyclic (Nat.le_refl _)
          simp [hl0, hl1, hera, hlc]
        · have hge : (st.nodes ++ [fresh]).length ≤ k := by simp; omega
          rw [List.getElem?_eq_none hge] at hgk; cases hgk
    · intro k ndk hgk
      by_cases hlt : k < st.nodes.length
      · rw [List.getElem?_append_left hlt] at hgk; exact hinv.aliveIff k ndk hgk
      · by_cases heq : k = st.nodes.length
        · subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hgk
          simp at hgk; subst hgk; simp
        · have hge : (st.nodes ++ [fresh]).length ≤ k := by simp; omega
          rw [List.getElem?_eq_none hge] at hgk; cases hgk
    · rw [deadCount_append, hinv.reclaimedEq]; simp [deadCount]
    · intro x hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hstep
      · exact Nat.lt_trans (hinv.l0Valid x hm') hstep
    · intro x hm; exact Nat.lt_trans (hinv.l1Valid x hm) hstep
    · intro x hm; exact Nat.lt_trans (hinv.eraValid x hm) hstep
    · intro i ndi hgi k hk
      by_cases hlt : i < st.nodes.length
      · rw [List.getElem?_append_left hlt] at hgi; exact hinv.acyclic i ndi hgi k hk
      · by_cases heq : i = st.nodes.length
        · subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hgi
          simp at hgi; subst hgi; cases hk
        · have hge : (st.nodes ++ [fresh]).length ≤ i := by simp; omega
          rw [List.getElem?_eq_none hge] at hgi; cases hgi
  | allocUnaryMove c hmem =>
    let fresh : HeapNode := { alive := true, children := [c], shortcut := none, rc := 1 }
    have hclt : c < st.nodes.length := hinv.l0Valid c hmem
    have hstep : st.nodes.length < (st.nodes ++ [fresh]).length := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k ndk hgk
      rw [liveChildCount_append]
      by_cases hlt : k < st.nodes.length
      · rw [List.getElem?_append_left hlt] at hgk
        have hprev := hinv.rcEq k ndk hgk
        have hne : st.nodes.length ≠ k := by omega
        by_cases hkc : k = c
        · subst hkc
          have hrem := listCount_removeOne_self hmem
          have hfr : liveChildCount k [fresh] = 1 := by simp [liveChildCount, fresh, HeapNode.outEdges]
          rw [hfr]; simp [hne]; omega
        · have hck : c ≠ k := fun h => hkc h.symm
          have hfr : liveChildCount k [fresh] = 0 := by simp [liveChildCount, fresh, HeapNode.outEdges, hck]
          rw [hfr]; simp only [listCount_cons, hne, ↓reduceIte, Nat.zero_add,
            listCount_removeOne_ne hkc, Nat.add_zero]; exact hprev
      · by_cases heq : k = st.nodes.length
        · subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hgk
          simp at hgk; subst hgk
          have hl0 : listCount st.nodes.length (removeOne c st.l0Roots) = 0 :=
            listCount_eq_zero_of_not_mem (fun hm => Nat.lt_irrefl _ (hinv.l0Valid _ (mem_of_mem_removeOne hm)))
          have hl1 : listCount st.nodes.length st.l1Roots = 0 :=
            listCount_eq_zero_of_not_mem (fun hm => Nat.lt_irrefl _ (hinv.l1Valid _ hm))
          have hera : listCount st.nodes.length st.eraQueue = 0 :=
            listCount_eq_zero_of_not_mem (fun hm => Nat.lt_irrefl _ (hinv.eraValid _ hm))
          have hlc := liveChildCount_zero_of_ge_len hinv.acyclic (Nat.le_refl _)
          have hck : c ≠ st.nodes.length := by omega
          have hfr : liveChildCount st.nodes.length [fresh] = 0 := by
            simp [liveChildCount, fresh, HeapNode.outEdges, hck]
          simp [fresh, hl0, hl1, hera, hlc, hfr]
        · have hge : (st.nodes ++ [fresh]).length ≤ k := by simp; omega
          rw [List.getElem?_eq_none hge] at hgk; cases hgk
    · intro k ndk hgk
      by_cases hlt : k < st.nodes.length
      · rw [List.getElem?_append_left hlt] at hgk; exact hinv.aliveIff k ndk hgk
      · by_cases heq : k = st.nodes.length
        · subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hgk
          simp at hgk; subst hgk; simp
        · have hge : (st.nodes ++ [fresh]).length ≤ k := by simp; omega
          rw [List.getElem?_eq_none hge] at hgk; cases hgk
    · rw [deadCount_append, hinv.reclaimedEq]; simp [deadCount]
    · intro x hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hstep
      · exact Nat.lt_trans (hinv.l0Valid x (mem_of_mem_removeOne hm')) hstep
    · intro x hm; exact Nat.lt_trans (hinv.l1Valid x hm) hstep
    · intro x hm; exact Nat.lt_trans (hinv.eraValid x hm) hstep
    · intro i ndi hgi k hk
      by_cases hlt : i < st.nodes.length
      · rw [List.getElem?_append_left hlt] at hgi; exact hinv.acyclic i ndi hgi k hk
      · by_cases heq : i = st.nodes.length
        · subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hgi
          simp at hgi; subst hgi
          simp [HeapNode.outEdges] at hk; subst hk; exact hclt
        · have hge : (st.nodes ++ [fresh]).length ≤ i := by simp; omega
          rw [List.getElem?_eq_none hge] at hgi; cases hgi
  | allocBinaryShare a b ha hb =>
    have halt : a < st.nodes.length := hinv.l0Valid a ha
    have hblt : b < st.nodes.length := hinv.l0Valid b hb
    let nda := st.nodes[a]
    have hga : st.nodes[a]? = some nda := List.getElem?_eq_getElem halt
    have hnodes1 : incCellRC st.nodes a = st.nodes.set a { nda with rc := nda.rc + 1 } :=
      incCellRC_spec hga
    let nodes1 := st.nodes.set a { nda with rc := nda.rc + 1 }
    have hlen1 : nodes1.length = st.nodes.length := List.length_set
    have hblt1 : b < nodes1.length := by rw [hlen1]; exact hblt
    let ndb := nodes1[b]
    have hgb : nodes1[b]? = some ndb := List.getElem?_eq_getElem hblt1
    have hnodes2 : incCellRC (incCellRC st.nodes a) b = nodes1.set b { ndb with rc := ndb.rc + 1 } := by
      rw [hnodes1]; exact incCellRC_spec hgb
    let nodes2 := nodes1.set b { ndb with rc := ndb.rc + 1 }
    have hlen2 : nodes2.length = st.nodes.length := by simp [nodes2, hlen1]
    let fresh : HeapNode := { alive := true, children := [a, b], shortcut := none, rc := 1 }
    have hstep : st.nodes.length < (nodes2 ++ [fresh]).length := by simp [hlen2]
    have haliveA : nda.alive = true := by
      have hpos : 0 < nda.rc := by rw [hinv.rcEq a nda hga]; have := listCount_pos_of_mem ha; omega
      exact (hinv.aliveIff a nda hga).mpr hpos
    have hlc1 : ∀ x, liveChildCount x nodes1 = liveChildCount x st.nodes := by
      intro x; have h := liveChildCount_set x a st.nodes nda { nda with rc := nda.rc + 1 } hga
      dsimp only [HeapNode.outEdges] at h; exact Nat.add_right_cancel h
    have hlc2 : ∀ x, liveChildCount x nodes2 = liveChildCount x st.nodes := by
      intro x; have h := liveChildCount_set x b nodes1 ndb { ndb with rc := ndb.rc + 1 } hgb
      dsimp only [HeapNode.outEdges] at h; rw [hlc1 x] at h; exact Nat.add_right_cancel h
    have hdc1 : deadCount nodes1 = deadCount st.nodes := by
      have h := deadCount_set a st.nodes nda { nda with rc := nda.rc + 1 } hga
      dsimp only at h; exact Nat.add_right_cancel h
    have hdc2 : deadCount nodes2 = deadCount st.nodes := by
      have h := deadCount_set b nodes1 ndb { ndb with rc := ndb.rc + 1 } hgb
      dsimp only at h; rw [hdc1] at h; exact Nat.add_right_cancel h
    have hacyc1 : HeapAcyclic nodes1 := by
      intro i ndi hgi k hk
      by_cases hia : i = a
      · subst hia; rw [getElem?_set_eq st.nodes i _ halt] at hgi
        injection hgi with heq; subst heq; exact hinv.acyclic i nda hga k hk
      · rw [getElem?_set_ne st.nodes a i _ hia] at hgi; exact hinv.acyclic i ndi hgi k hk
    have hacyc2 : HeapAcyclic nodes2 := by
      intro i ndi hgi k hk
      by_cases hib : i = b
      · subst hib; rw [getElem?_set_eq nodes1 i _ hblt1] at hgi
        injection hgi with heq; subst heq; exact hacyc1 i ndb hgb k hk
      · rw [getElem?_set_ne nodes1 b i _ hib] at hgi; exact hacyc1 i ndi hgi k hk
    have hget1_rc : ∀ k ndk, nodes1[k]? = some ndk →
        ∃ nd0, st.nodes[k]? = some nd0 ∧ ndk.alive = nd0.alive ∧
               ndk.rc = nd0.rc + (if a = k then 1 else 0) := by
      intro k ndk hgk
      by_cases hka : k = a
      · subst hka; rw [getElem?_set_eq st.nodes k _ halt] at hgk
        injection hgk with heq; subst heq; exact ⟨nda, hga, rfl, by simp⟩
      · rw [getElem?_set_ne st.nodes a k _ hka] at hgk
        have hne : a ≠ k := fun h => hka h.symm
        exact ⟨ndk, hgk, rfl, by simp [hne]⟩
    have hget2_rc : ∀ k ndk, nodes2[k]? = some ndk →
        ∃ nd0, st.nodes[k]? = some nd0 ∧ ndk.alive = nd0.alive ∧
               ndk.rc = nd0.rc + (if a = k then 1 else 0) + (if b = k then 1 else 0) := by
      intro k ndk hgk
      by_cases hkb : k = b
      · subst hkb; rw [getElem?_set_eq nodes1 k _ hblt1] at hgk
        injection hgk with heq; subst heq
        rcases hget1_rc k ndb hgb with ⟨nd0, hg0, hal0, hrc0⟩
        exact ⟨nd0, hg0, hal0, by simp [hrc0]⟩
      · rw [getElem?_set_ne nodes1 b k _ hkb] at hgk
        have hne : b ≠ k := fun h => hkb h.symm
        rcases hget1_rc k ndk hgk with ⟨nd0, hg0, hal0, hrc0⟩
        exact ⟨nd0, hg0, hal0, by simp [hne, hrc0]⟩
    rw [hnodes2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k ndk hgk
      rw [liveChildCount_append, hlc2 k]
      by_cases hlt : k < st.nodes.length
      · have hlt2 : k < nodes2.length := by rw [hlen2]; exact hlt
        rw [List.getElem?_append_left hlt2] at hgk
        rcases hget2_rc k ndk hgk with ⟨nd0, hg0, _, hrc0⟩
        have hprev := hinv.rcEq k nd0 hg0
        have hne : st.nodes.length ≠ k := by omega
        have hfr : liveChildCount k [fresh] = (if a = k then 1 else 0) + (if b = k then 1 else 0) := by
          simp [liveChildCount, fresh, HeapNode.outEdges]
        rw [hfr]; simp [hne, hrc0, hprev]; omega
      · by_cases heq : k = st.nodes.length
        · subst heq
          have hge2 : nodes2.length ≤ st.nodes.length := by rw [hlen2]; exact Nat.le_refl _
          rw [List.getElem?_append_right hge2] at hgk
          have hsub0 : st.nodes.length - nodes2.length = 0 := by omega
          rw [hsub0] at hgk; simp at hgk; subst hgk
          have hl0 : listCount st.nodes.length st.l0Roots = 0 :=
            listCount_eq_zero_of_not_mem (fun hm => Nat.lt_irrefl _ (hinv.l0Valid _ hm))
          have hl1 : listCount st.nodes.length st.l1Roots = 0 :=
            listCount_eq_zero_of_not_mem (fun hm => Nat.lt_irrefl _ (hinv.l1Valid _ hm))
          have hera : listCount st.nodes.length st.eraQueue = 0 :=
            listCount_eq_zero_of_not_mem (fun hm => Nat.lt_irrefl _ (hinv.eraValid _ hm))
          have hlc := liveChildCount_zero_of_ge_len hinv.acyclic (Nat.le_refl _)
          have hna : a ≠ st.nodes.length := by omega
          have hnb : b ≠ st.nodes.length := by omega
          have hfr : liveChildCount st.nodes.length [fresh] = 0 := by
            simp [liveChildCount, fresh, HeapNode.outEdges, hna, hnb]
          simp [fresh, hl0, hl1, hera, hlc, hfr]
        · have hge : (nodes2 ++ [fresh]).length ≤ k := by simp [hlen2]; omega
          rw [List.getElem?_eq_none hge] at hgk; cases hgk
    · intro k ndk hgk
      by_cases hlt : k < st.nodes.length
      · have hlt2 : k < nodes2.length := by rw [hlen2]; exact hlt
        rw [List.getElem?_append_left hlt2] at hgk
        rcases hget2_rc k ndk hgk with ⟨nd0, hg0, hal0, hrc0⟩
        rw [hal0, hrc0]
        constructor
        · intro hal
          have hpos := (hinv.aliveIff k nd0 hg0).mp hal
          omega
        · intro hpos
          by_cases hka : a = k
          · subst hka; rw [hg0] at hga; injection hga with heq; subst heq; exact haliveA
          · by_cases hkb : b = k
            · subst b
              have hpos0 : 0 < nd0.rc := by rw [hinv.rcEq k nd0 hg0]; have := listCount_pos_of_mem hb; omega
              exact (hinv.aliveIff k nd0 hg0).mpr hpos0
            · simp [hka, hkb] at hpos
              exact (hinv.aliveIff k nd0 hg0).mpr hpos
      · by_cases heq : k = st.nodes.length
        · subst heq
          have hge2 : nodes2.length ≤ st.nodes.length := by rw [hlen2]; exact Nat.le_refl _
          rw [List.getElem?_append_right hge2] at hgk
          have hsub0 : st.nodes.length - nodes2.length = 0 := by omega
          rw [hsub0] at hgk; simp at hgk; subst hgk; simp
        · have hge : (nodes2 ++ [fresh]).length ≤ k := by simp [hlen2]; omega
          rw [List.getElem?_eq_none hge] at hgk; cases hgk
    · rw [deadCount_append, hdc2, hinv.reclaimedEq]; simp [deadCount]
    · intro x hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hstep
      · exact Nat.lt_trans (hinv.l0Valid x hm') hstep
    · intro x hm; exact Nat.lt_trans (hinv.l1Valid x hm) hstep
    · intro x hm; exact Nat.lt_trans (hinv.eraValid x hm) hstep
    · intro i ndi hgi k hk
      by_cases hlt : i < st.nodes.length
      · have hlt2 : i < nodes2.length := by rw [hlen2]; exact hlt
        rw [List.getElem?_append_left hlt2] at hgi; exact hacyc2 i ndi hgi k hk
      · by_cases heq : i = st.nodes.length
        · subst heq
          have hge2 : nodes2.length ≤ st.nodes.length := by rw [hlen2]; exact Nat.le_refl _
          rw [List.getElem?_append_right hge2] at hgi
          have hsub0 : st.nodes.length - nodes2.length = 0 := by omega
          rw [hsub0] at hgi; simp at hgi; subst hgi
          simp [HeapNode.outEdges] at hk
          rcases hk with rfl | rfl <;> assumption
        · have hge : (nodes2 ++ [fresh]).length ≤ i := by simp [hlen2]; omega
          rw [List.getElem?_eq_none hge] at hgi; cases hgi
  | fillOnceLockShortcut i s ndi nds hgi halivei hnone hdec hgs halives =>
    have hilt : i < st.nodes.length := getElem?_lt_length hgi
    have hslt : s < st.nodes.length := getElem?_lt_length hgs
    have hne_si : s ≠ i := Nat.ne_of_lt hdec
    let nodes1 := st.nodes.set i { ndi with shortcut := some s }
    have hlen1 : nodes1.length = st.nodes.length := List.length_set
    have hslt1 : s < nodes1.length := by rw [hlen1]; exact hslt
    have hgs1 : nodes1[s]? = some nds := by
      rw [getElem?_set_ne st.nodes i s _ hne_si]; exact hgs
    let nodes2 := nodes1.set s { nds with rc := nds.rc + 1 }
    have hlc1 : ∀ x, liveChildCount x nodes1 =
                     liveChildCount x st.nodes + (if s = x then 1 else 0) := by
      intro x
      have h := liveChildCount_set x i st.nodes ndi { ndi with shortcut := some s } hgi
      have he1 : ndi.outEdges = ndi.children := by simp [HeapNode.outEdges, hnone]
      have he2 : ({ ndi with shortcut := some s } : HeapNode).outEdges = ndi.children ++ [s] := rfl
      rw [he1, he2] at h
      simp only [halivei, ↓reduceIte, listCount_append, listCount_cons, listCount_nil, Nat.add_zero] at h
      have hnd1 : nodes1 = st.nodes.set i { alive := true, children := ndi.children, shortcut := some s, rc := ndi.rc } := by
        simp [nodes1, halivei]
      rw [hnd1]
      omega
    have hlc2 : ∀ x, liveChildCount x nodes2 =
                     liveChildCount x st.nodes + (if s = x then 1 else 0) := by
      intro x
      have h := liveChildCount_set x s nodes1 nds { nds with rc := nds.rc + 1 } hgs1
      dsimp only [HeapNode.outEdges] at h
      rw [hlc1 x] at h; exact Nat.add_right_cancel h
    have hdc1 : deadCount nodes1 = deadCount st.nodes := by
      have h := deadCount_set i st.nodes ndi { ndi with shortcut := some s } hgi
      dsimp only at h; exact Nat.add_right_cancel h
    have hdc2 : deadCount nodes2 = deadCount st.nodes := by
      have h := deadCount_set s nodes1 nds { nds with rc := nds.rc + 1 } hgs1
      dsimp only at h; rw [hdc1] at h; exact Nat.add_right_cancel h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k ndk hgk
      rw [hlc2 k]
      by_cases hks : k = s
      · subst hks
        rw [getElem?_set_eq nodes1 k _ hslt1] at hgk
        injection hgk with heq; subst heq
        have hprev := hinv.rcEq k nds hgs
        simp [hprev]; omega
      · rw [getElem?_set_ne nodes1 s k _ hks] at hgk
        have hsk : s ≠ k := fun h => hks h.symm
        by_cases hki : k = i
        · subst hki
          rw [getElem?_set_eq st.nodes k _ hilt] at hgk
          injection hgk with heq; subst heq
          have hprev := hinv.rcEq k ndi hgi
          simp [hsk, hprev]
        · rw [getElem?_set_ne st.nodes i k _ hki] at hgk
          have hprev := hinv.rcEq k ndk hgk
          simp [hsk, hprev]
    · intro k ndk hgk
      by_cases hks : k = s
      · subst hks
        rw [getElem?_set_eq nodes1 k _ hslt1] at hgk
        injection hgk with heq; subst heq
        simp [halives]
      · rw [getElem?_set_ne nodes1 s k _ hks] at hgk
        by_cases hki : k = i
        · subst hki
          rw [getElem?_set_eq st.nodes k _ hilt] at hgk
          injection hgk with heq; subst heq
          exact hinv.aliveIff k ndi hgi
        · rw [getElem?_set_ne st.nodes i k _ hki] at hgk
          exact hinv.aliveIff k ndk hgk
    · rw [hdc2, hinv.reclaimedEq]
    · intro x hm; simp only [List.length_set]; exact hinv.l0Valid x hm
    · intro x hm; simp only [List.length_set]; exact hinv.l1Valid x hm
    · intro x hm; simp only [List.length_set]; exact hinv.eraValid x hm
    · intro j ndj hgj k hk
      by_cases hjs : j = s
      · subst hjs
        rw [getElem?_set_eq nodes1 j _ hslt1] at hgj
        injection hgj with heq; subst heq
        exact hinv.acyclic j nds hgs k hk
      · rw [getElem?_set_ne nodes1 s j _ hjs] at hgj
        by_cases hji : j = i
        · subst hji
          rw [getElem?_set_eq st.nodes j _ hilt] at hgj
          injection hgj with heq; subst heq
          simp only [HeapNode.outEdges, List.mem_append, List.mem_singleton] at hk
          rcases hk with hch | rfl
          · exact hinv.acyclic j ndi hgi k (by simp [HeapNode.outEdges, hch])
          · exact hdec
        · rw [getElem?_set_ne st.nodes i j _ hji] at hgj
          exact hinv.acyclic j ndj hgj k hk
  | dropL0 c hmem =>
    refine ⟨?_, hinv.aliveIff, hinv.reclaimedEq, ?_, hinv.l1Valid, ?_, hinv.acyclic⟩
    · intro k ndk hgk
      have hprev := hinv.rcEq k ndk hgk
      by_cases hkc : k = c
      · subst hkc
        have hrem := listCount_removeOne_self hmem
        simp; omega
      · have hne : c ≠ k := fun h => hkc h.symm
        rw [listCount_removeOne_ne hkc]
        simp [hne]; exact hprev
    · intro x hm; exact hinv.l0Valid x (mem_of_mem_removeOne hm)
    · intro x hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hinv.l0Valid x hmem
      · exact hinv.eraValid x hm'
  | dropL1 c hmem =>
    refine ⟨?_, hinv.aliveIff, hinv.reclaimedEq, hinv.l0Valid, ?_, ?_, hinv.acyclic⟩
    · intro k ndk hgk
      have hprev := hinv.rcEq k ndk hgk
      by_cases hkc : k = c
      · subst hkc
        have hrem := listCount_removeOne_self hmem
        simp; omega
      · have hne : c ≠ k := fun h => hkc h.symm
        rw [listCount_removeOne_ne hkc]
        simp [hne]; exact hprev
    · intro x hm; exact hinv.l1Valid x (mem_of_mem_removeOne hm)
    · intro x hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hinv.l1Valid x hmem
      · exact hinv.eraValid x hm'
  | eraPopAlive c rest nd hq hget hgt =>
    have hlt : c < st.nodes.length := getElem?_lt_length hget
    have halive : nd.alive = true := (hinv.aliveIff c nd hget).mpr (by omega)
    have hlc : ∀ x, liveChildCount x (st.nodes.set c { nd with rc := nd.rc - 1 }) =
                    liveChildCount x st.nodes := by
      intro x
      have h := liveChildCount_set x c st.nodes nd { nd with rc := nd.rc - 1 } hget
      dsimp only [HeapNode.outEdges] at h; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k ndk hgk
      rw [hlc k]
      by_cases hkc : k = c
      · subst hkc
        rw [getElem?_set_eq st.nodes k _ hlt] at hgk
        injection hgk with heq; subst heq
        have hprev := hinv.rcEq k nd hget
        rw [hq] at hprev; simp at hprev ⊢; omega
      · rw [getElem?_set_ne st.nodes c k _ hkc] at hgk
        have hprev := hinv.rcEq k ndk hgk
        have hne : c ≠ k := fun h => hkc h.symm
        rw [hq] at hprev; simp [hne] at hprev ⊢; exact hprev
    · intro k ndk hgk
      by_cases hkc : k = c
      · subst hkc
        rw [getElem?_set_eq st.nodes k _ hlt] at hgk
        injection hgk with heq; subst heq
        simp [halive]; omega
      · rw [getElem?_set_ne st.nodes c k _ hkc] at hgk
        exact hinv.aliveIff k ndk hgk
    · have hdc := deadCount_set c st.nodes nd { nd with rc := nd.rc - 1 } hget
      dsimp only at hdc ⊢
      rw [hinv.reclaimedEq]; omega
    · intro x hm; simp [List.length_set]; exact hinv.l0Valid x hm
    · intro x hm; simp [List.length_set]; exact hinv.l1Valid x hm
    · intro x hm; simp [List.length_set]; exact hinv.eraValid x (by rw [hq]; exact List.mem_cons_of_mem c hm)
    · intro i ndi hgi k hk
      by_cases hic : i = c
      · subst hic
        rw [getElem?_set_eq st.nodes i _ hlt] at hgi
        injection hgi with heq; subst heq
        exact hinv.acyclic i nd hget k hk
      · rw [getElem?_set_ne st.nodes c i _ hic] at hgi
        exact hinv.acyclic i ndi hgi k hk
  | eraPopReclaim c rest nd hq hget heq1 =>
    have hlt : c < st.nodes.length := getElem?_lt_length hget
    have halive : nd.alive = true := (hinv.aliveIff c nd hget).mpr (by omega)
    have hlc : ∀ x, liveChildCount x (st.nodes.set c { nd with alive := false, rc := 0 }) +
                    listCount x nd.outEdges = liveChildCount x st.nodes := by
      intro x
      have h := liveChildCount_set x c st.nodes nd { nd with alive := false, rc := 0 } hget
      dsimp only at h
      simp only [halive, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at h
      exact h
    have hcNotOut : c ∉ nd.outEdges := fun hm => Nat.lt_irrefl c (hinv.acyclic c nd hget c hm)
    have hcOut0 : listCount c nd.outEdges = 0 := listCount_eq_zero_of_not_mem hcNotOut
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k ndk hgk
      rw [listCount_append]
      have hsub := hlc k
      by_cases hkc : k = c
      · subst hkc
        rw [getElem?_set_eq st.nodes k _ hlt] at hgk
        injection hgk with heq; subst heq
        have hprev := hinv.rcEq k nd hget
        rw [heq1, hq] at hprev; simp at hprev
        rw [hcOut0] at hsub ⊢
        dsimp only; omega
      · rw [getElem?_set_ne st.nodes c k _ hkc] at hgk
        have hprev := hinv.rcEq k ndk hgk
        have hne : c ≠ k := fun h => hkc h.symm
        rw [hq] at hprev; simp [hne] at hprev
        dsimp only
        omega
    · intro k ndk hgk
      by_cases hkc : k = c
      · subst hkc
        rw [getElem?_set_eq st.nodes k _ hlt] at hgk
        injection hgk with heq; subst heq
        simp
      · rw [getElem?_set_ne st.nodes c k _ hkc] at hgk
        exact hinv.aliveIff k ndk hgk
    · have hdc := deadCount_set c st.nodes nd { nd with alive := false, rc := 0 } hget
      dsimp only at hdc ⊢
      simp only [halive, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hdc
      rw [hinv.reclaimedEq]; omega
    · intro x hm; simp [List.length_set]; exact hinv.l0Valid x hm
    · intro x hm; simp [List.length_set]; exact hinv.l1Valid x hm
    · intro x hm
      simp only [List.length_set, List.mem_append] at hm ⊢
      rcases hm with hch | hrest
      · exact Nat.lt_trans (hinv.acyclic c nd hget x hch) hlt
      · exact hinv.eraValid x (by rw [hq]; exact List.mem_cons_of_mem c hrest)
    · intro i ndi hgi k hk
      by_cases hic : i = c
      · subst hic
        rw [getElem?_set_eq st.nodes i _ hlt] at hgi
        injection hgi with heq; subst heq
        exact hinv.acyclic i nd hget k hk
      · rw [getElem?_set_ne st.nodes c i _ hic] at hgi
        exact hinv.acyclic i ndi hgi k hk

/-! ### 2.2 Strict Termination of Iterative `EraQueue` & 100% Zero-Leak Reclamation (`[机证]`) -/

/-- Single deterministic iterative `EraQueue` pop step (ZERO stack recursion!). -/
def eraStepOnce (st : RCState) : RCState :=
  match st.eraQueue with
  | [] => st
  | c :: rest =>
    match st.nodes[c]? with
    | none => { st with eraQueue := rest }
    | some nd =>
      if 1 < nd.rc then
        { st with
          nodes := st.nodes.set c { nd with rc := nd.rc - 1 },
          eraQueue := rest }
      else
        { st with
          nodes := st.nodes.set c { nd with alive := false, rc := 0 },
          eraQueue := nd.outEdges ++ rest,
          reclaimedCount := st.reclaimedCount + 1 }

/-- **Theorem 2.2 (`[机证]` Strict Potential Decrease on Every Iterative `EraQueue` Pop)**:
    Whenever `RCInv st` and `st.eraQueue ≠ []`:
    - `RCStep st (eraStepOnce st)` (hence `RCInv (eraStepOnce st)`), AND
    - `eraPotential (eraStepOnce st) < eraPotential st` (strictly decreases by `1` on `rc > 1`
      and strictly decreases by `2` on `rc = 1`, regardless of `outEdges.length`!). -/
theorem theorem_era_pop_potential_strict_dec {st : RCState} (hinv : RCInv st)
    (hne : st.eraQueue ≠ []) :
    RCStep st (eraStepOnce st) ∧ eraPotential (eraStepOnce st) < eraPotential st := by
  cases hq : st.eraQueue with
  | nil => exact absurd hq hne
  | cons c rest =>
    rcases rcInv_era_head_alive hinv hq with ⟨nd, hget, halive, hpos⟩
    have hstepEq : eraStepOnce st =
        if 1 < nd.rc then
          { st with nodes := st.nodes.set c { nd with rc := nd.rc - 1 }, eraQueue := rest }
        else
          { st with
            nodes := st.nodes.set c { nd with alive := false, rc := 0 },
            eraQueue := nd.outEdges ++ rest,
            reclaimedCount := st.reclaimedCount + 1 } := by
      simp [eraStepOnce, hq, hget]
    rw [hstepEq]
    split
    · rename_i hgt
      refine ⟨RCStep.eraPopAlive st c rest nd hq hget hgt, ?_⟩
      unfold eraPotential
      have hw := liveOutWeight_set c st.nodes nd { nd with rc := nd.rc - 1 } hget
      dsimp only [HeapNode.outEdges] at hw ⊢
      rw [hq]; simp; omega
    · rename_i hle
      have heq1 : nd.rc = 1 := by omega
      refine ⟨RCStep.eraPopReclaim st c rest nd hq hget heq1, ?_⟩
      unfold eraPotential
      have hw := liveOutWeight_set c st.nodes nd { nd with alive := false, rc := 0 } hget
      dsimp only at hw ⊢
      simp only [halive, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hw
      rw [hq]; simp [List.length_append]; omega

/-- Fuel-free iterative `EraQueue` drain (provably terminating on all invariant states
    in `≤ eraPotential st` iterations, zero recursion on the cell DAG!). -/
def drainEraLoop : Nat → RCState → RCState
  | 0, st => st
  | fuel + 1, st =>
    if st.eraQueue.isEmpty then st
    else drainEraLoop fuel (eraStepOnce st)

/-- Total iterative `EraQueue` drainer using exact `eraPotential st` iteration bound. -/
def drainEraQueue (st : RCState) : RCState :=
  drainEraLoop (eraPotential st) st

theorem eraStepOnce_preserves_roots_and_len (st : RCState) :
    (eraStepOnce st).l0Roots = st.l0Roots ∧
    (eraStepOnce st).l1Roots = st.l1Roots ∧
    (eraStepOnce st).nodes.length = st.nodes.length := by
  unfold eraStepOnce
  cases hq : st.eraQueue with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons c rest =>
    dsimp only
    cases hg : st.nodes[c]? with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some nd =>
      dsimp only
      split
      · exact ⟨rfl, rfl, List.length_set⟩
      · exact ⟨rfl, rfl, List.length_set⟩

theorem drainEraLoop_spec (fuel : Nat) (st : RCState)
    (hinv : RCInv st) (hbound : eraPotential st ≤ fuel) :
    RCInv (drainEraLoop fuel st) ∧
    (drainEraLoop fuel st).eraQueue = [] ∧
    (drainEraLoop fuel st).l0Roots = st.l0Roots ∧
    (drainEraLoop fuel st).l1Roots = st.l1Roots ∧
    (drainEraLoop fuel st).nodes.length = st.nodes.length := by
  induction fuel generalizing st with
  | zero =>
    have hq : st.eraQueue = [] := by
      cases h : st.eraQueue with
      | nil => rfl
      | cons _ _ => unfold eraPotential at hbound; rw [h] at hbound; simp at hbound
    exact ⟨hinv, hq, rfl, rfl, rfl⟩
  | succ f ih =>
    unfold drainEraLoop
    cases hq : st.eraQueue with
    | nil =>
      simp [hq, hinv]
    | cons c rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have ⟨hstep, hdec⟩ := theorem_era_pop_potential_strict_dec hinv (by rw [hq]; intro h; cases h)
      have hinv' := theorem_rc_inv_preserved hinv hstep
      have hsame := eraStepOnce_preserves_roots_and_len st
      rcases ih (eraStepOnce st) hinv' (by omega) with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3.trans hsame.1, h4.trans hsame.2.1, h5.trans hsame.2.2⟩

/-- **Theorem 2.3 (`[机证]` Termination of Iterative `EraQueue` Without Stack Recursion)**:
    For every `RCInv st`, `drainEraQueue st` finishes in `≤ eraPotential st` flat loop
    iterations, preserves `RCInv`, and completely empties `eraQueue`. -/
theorem theorem_drain_era_terminates {st : RCState} (hinv : RCInv st) :
    RCInv (drainEraQueue st) ∧ (drainEraQueue st).eraQueue = [] := by
  rcases drainEraLoop_spec (eraPotential st) st hinv (Nat.le_refl _) with ⟨h1, h2, _, _, _⟩
  exact ⟨h1, h2⟩

/-- Key Descending-Induction Acyclicity Lemma: if every cell with index `> c` is dead,
    then no live cell can hold an outgoing edge to `c`. -/
theorem liveChildCount_zero_of_above_dead {nodes : List HeapNode}
    (hacyc : HeapAcyclic nodes) (c : Nat)
    (habove : ∀ (i : Nat) (nd : HeapNode), c < i → nodes[i]? = some nd → nd.alive = false) :
    liveChildCount c nodes = 0 := by
  apply liveChildCount_eq_zero_of_forall
  intro i nd hget
  by_cases hlt : c < i
  · exact Or.inl (habove i nd hlt hget)
  · right
    intro hm
    have hk := hacyc i nd hget c hm
    omega

/-- Descending induction proving every cell `c` at distance `d = nodes.length - c` from the top
    is dead whenever all external roots and `eraQueue` are empty. -/
theorem all_cells_dead_of_no_roots {st : RCState} (hinv : RCInv st)
    (hl0 : st.l0Roots = []) (hl1 : st.l1Roots = []) (hera : st.eraQueue = []) :
    ∀ (d c : Nat) (nd : HeapNode), st.nodes.length - c ≤ d →
      st.nodes[c]? = some nd → nd.alive = false := by
  intro d
  induction d with
  | zero =>
    intro c nd hle hget
    have hlt := getElem?_lt_length hget
    omega
  | succ d ih =>
    intro c nd hle hget
    have habove : ∀ (i : Nat) (ndi : HeapNode), c < i → st.nodes[i]? = some ndi → ndi.alive = false := by
      intro i ndi hci hgi
      exact ih i ndi (by omega) hgi
    have hlc := liveChildCount_zero_of_above_dead hinv.acyclic c habove
    have hrc := hinv.rcEq c nd hget
    rw [hl0, hl1, hera, hlc] at hrc
    simp at hrc
    cases hal : nd.alive with
    | false => rfl
    | true =>
      have hpos := (hinv.aliveIff c nd hget).mp hal
      omega

/-- **Theorem 2.4 (`[机证]` 100% Zero-Leak Atomic `ERA` Reclamation)**:
    Whenever `RCInv st` holds and all external handles have been erased (`l0Roots = []`,
    `l1Roots = []`) and `eraQueue` is drained (`eraQueue = []`), **100% of allocated
    `MemoCell`s are reclaimed**: `liveCount st.nodes = 0` AND `st.reclaimedCount = st.nodes.length`! -/
theorem theorem_zero_leak_reclamation {st : RCState} (hinv : RCInv st)
    (hl0 : st.l0Roots = []) (hl1 : st.l1Roots = []) (hera : st.eraQueue = []) :
    liveCount st.nodes = 0 ∧ st.reclaimedCount = st.nodes.length := by
  have hall : ∀ (c : Nat) (nd : HeapNode), st.nodes[c]? = some nd → nd.alive = false :=
    fun c nd hget => all_cells_dead_of_no_roots hinv hl0 hl1 hera (st.nodes.length - c) c nd (Nat.le_refl _) hget
  have hlive : liveCount st.nodes = 0 := liveCount_eq_zero_of_all_dead hall
  have hsum := rcInv_live_add_reclaimed hinv
  omega

/-- Full teardown operation: move all remaining external L0/L1 roots into `eraQueue`
    and drain iteratively. -/
def fullTeardown (st : RCState) : RCState :=
  drainEraQueue { st with l0Roots := [], l1Roots := [], eraQueue := st.l0Roots ++ st.l1Roots ++ st.eraQueue }

/-- **Theorem 2.5 (`[机证]` Full Teardown Zero-Leak Guarantee)**:
    From ANY valid `RCInv st`, erasing all external root handles and draining `EraQueue`
    reclaims 100% of allocated `MemoCell`s (`live == 0`, `reclaimed == allocated`)! -/
theorem theorem_full_teardown_zero_leaks {st : RCState} (hinv : RCInv st) :
    let fin := fullTeardown st
    RCInv fin ∧ fin.eraQueue = [] ∧ liveCount fin.nodes = 0 ∧ fin.reclaimedCount = st.nodes.length := by
  let st0 : RCState :=
    { st with l0Roots := [], l1Roots := [], eraQueue := st.l0Roots ++ st.l1Roots ++ st.eraQueue }
  have hinv0 : RCInv st0 := by
    refine ⟨?_, hinv.aliveIff, hinv.reclaimedEq, (fun _ h => by cases h), (fun _ h => by cases h), ?_, hinv.acyclic⟩
    · intro c nd hget
      have hprev := hinv.rcEq c nd hget
      simp only [st0, listCount_nil, listCount_append, Nat.zero_add]
      omega
    · intro c hm
      simp only [st0, List.mem_append] at hm
      rcases hm with (h1 | h2) | h3
      · exact hinv.l0Valid c h1
      · exact hinv.l1Valid c h2
      · exact hinv.eraValid c h3
  rcases drainEraLoop_spec (eraPotential st0) st0 hinv0 (Nat.le_refl _) with ⟨hinvF, hqF, hl0F, hl1F, hlenF⟩
  have ⟨hlive, hrec⟩ := theorem_zero_leak_reclamation hinvF hl0F hl1F hqF
  exact ⟨hinvF, hqF, hlive, hrec.trans hlenF⟩

/-- **Theorem 2.6 (`[机证]` Necessity of Acyclic `OnceLock` Shortcuts — Cyclic Leak Witness)**:
    If a `OnceLock` shortcut violates strict rank decrease (`s < i`), creating a 2-cell cycle
    `0 → 1` and `1 → 0`, then even with `l0Roots = []`, `l1Roots = []`, `eraQueue = []`,
    all RC balance equations hold yet `liveCount = 2 > 0` and `reclaimedCount = 0` (permanent leak!). -/
theorem theorem_cyclic_oncelock_leaks :
    ∃ st : RCState,
      st.l0Roots = [] ∧ st.l1Roots = [] ∧ st.eraQueue = [] ∧
      (∀ (c : Nat) (nd : HeapNode), st.nodes[c]? = some nd →
        nd.rc = listCount c st.l0Roots + listCount c st.l1Roots +
                listCount c st.eraQueue + liveChildCount c st.nodes ∧
        (nd.alive = true ↔ 0 < nd.rc)) ∧
      st.reclaimedCount = deadCount st.nodes ∧
      liveCount st.nodes = 2 ∧
      st.reclaimedCount = 0 ∧
      ¬ HeapAcyclic st.nodes := by
  let n0 : HeapNode := { alive := true, children := [], shortcut := some 1, rc := 1 }
  let n1 : HeapNode := { alive := true, children := [], shortcut := some 0, rc := 1 }
  let st : RCState :=
    { nodes := [n0, n1], l0Roots := [], l1Roots := [], eraQueue := [], reclaimedCount := 0 }
  refine ⟨st, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · intro c nd hget
    cases c with
    | zero =>
      simp [st] at hget; subst hget
      exact ⟨rfl, by simp [n0]⟩
    | succ k =>
      cases k with
      | zero =>
        simp [st] at hget; subst hget
        exact ⟨rfl, by simp [n1]⟩
      | succ m => simp [st] at hget
  · intro hacyc
    have hlt := hacyc 0 n0 rfl 1 (by simp [n0, HeapNode.outEdges])
    omega

/-! ============================================================================
    PART 3 — Persistent `BitLen` / `ZerosNode` / Two-Ended `DequeCons`+`DequeSnoc`
             Soundness
    ============================================================================ -/

/-- Helper list lemmas for exact bitstring slicing, drops, takes, and reversed rear buffers. -/
theorem drop_replicate_exact {α : Type} (n k : Nat) (a : α) :
    (List.replicate n a).drop k = List.replicate (n - k) a := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [List.replicate_succ, ih]

theorem take_replicate_exact {α : Type} (n k : Nat) (a : α) :
    (List.replicate n a).take k = List.replicate (Nat.min k n) a := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.replicate_succ, List.take_succ_cons, ih]
      have hmin : Nat.min (k + 1) (n + 1) = Nat.min k n + 1 := by
        simp only [Nat.min_def]; split <;> split <;> omega
      rw [hmin, List.replicate_succ]

theorem replicate_add_exact {α : Type} (n m : Nat) (a : α) :
    List.replicate (n + m) a = List.replicate n a ++ List.replicate m a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

theorem reverse_drop_eq_take_reverse {α : Type} :
    ∀ (k : Nat) (xs : List α), (xs.drop k).reverse = xs.reverse.take (xs.length - k) := by
  intro k xs
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero =>
      simp [List.take_of_length_le]
    | succ k =>
      simp only [List.drop_succ_cons, List.length_cons, Nat.succ_sub_succ_eq_sub, List.reverse_cons]
      have hle : xs.length - k ≤ xs.reverse.length := by simp
      rw [List.take_append_of_le_length hle]
      exact ih k

theorem take_append_right_le {α : Type} (xs ys : List α) {k : Nat} (hk : k ≤ ys.length) :
    (xs ++ ys).take (xs.length + ys.length - k) = xs ++ ys.take (ys.length - k) := by
  have hsub : xs.length + ys.length - k = xs.length + (ys.length - k) := by omega
  rw [hsub, List.take_append]
  have h1 : xs.take (xs.length + (ys.length - k)) = xs :=
    List.take_of_length_le (by omega)
  have h2 : xs.length + (ys.length - k) - xs.length = ys.length - k := by omega
  rw [h1, h2]

theorem take_append_right_gt {α : Type} (xs ys : List α) {k : Nat} (hk : ys.length < k) :
    (xs ++ ys).take (xs.length + ys.length - k) = xs.take (xs.length - (k - ys.length)) := by
  have hle : xs.length + ys.length - k ≤ xs.length := by omega
  rw [List.take_append_of_le_length hle]
  congr 1
  omega

/-- Immutable persistent bit-cell AST supporting:
    - `zeros n` (`ZerosNode(n)`): `O(1)` zero-height representation of `false^n`,
    - `lit bs`: bounded literal chunk,
    - `cat len h l r`: cached `BitLen` + height concatenation,
    - `dequeCons len h front body`: `O(1)` front carry buffer,
    - `dequeSnoc len h body rearRev`: `O(1)` reversed rear carry buffer. -/
inductive BitDeque where
  | empty
  | zeros (n : Nat)
  | lit (bits : List Bool)
  | cat (len : Nat) (h : Nat) (l r : BitDeque)
  | dequeCons (len : Nat) (h : Nat) (front : List Bool) (body : BitDeque)
  | dequeSnoc (len : Nat) (h : Nat) (body : BitDeque) (rearRev : List Bool)
  deriving Repr, DecidableEq

/-- Exact raw-bitstring denotation of `BitDeque`. -/
def BitDeque.toBits : BitDeque → List Bool
  | .empty => []
  | .zeros n => List.replicate n false
  | .lit bs => bs
  | .cat _ _ l r => l.toBits ++ r.toBits
  | .dequeCons _ _ front body => front ++ body.toBits
  | .dequeSnoc _ _ body rearRev => body.toBits ++ rearRev.reverse

/-- `O(1)` cached bit length accessor (`BitLen`). -/
def BitDeque.bitLen : BitDeque → Nat
  | .empty => 0
  | .zeros n => n
  | .lit bs => bs.length
  | .cat len _ _ _ => len
  | .dequeCons len _ _ _ => len
  | .dequeSnoc len _ _ _ => len

/-- `O(1)` cached tree height accessor (`ZerosNode(n)` has height `0`!). -/
def BitDeque.height : BitDeque → Nat
  | .empty => 0
  | .zeros _ => 0
  | .lit _ => 0
  | .cat _ h _ _ => h
  | .dequeCons _ h _ _ => h
  | .dequeSnoc _ h _ _ => h

/-- Structural invariant verifying exact cached `BitLen` and `height` at every internal node. -/
def BitDequeWF : BitDeque → Prop
  | .empty => True
  | .zeros _ => True
  | .lit _ => True
  | .cat len h l r =>
    BitDequeWF l ∧ BitDequeWF r ∧ len = l.bitLen + r.bitLen ∧ h = Nat.max l.height r.height + 1
  | .dequeCons len h front body =>
    BitDequeWF body ∧ len = front.length + body.bitLen ∧ h = body.height + 1
  | .dequeSnoc len h body rearRev =>
    BitDequeWF body ∧ len = body.bitLen + rearRev.length ∧ h = body.height + 1

/-- **Theorem 3.1 (`[机证]` Exact Cached `BitLen` Soundness)**:
    For every well-formed `BitDeque`, the `O(1)` cached `bitLen` equals `(toBits d).length`. -/
theorem theorem_bitLen_eq_toBits_length {d : BitDeque} (hwf : BitDequeWF d) :
    d.bitLen = d.toBits.length := by
  induction d with
  | empty => rfl
  | zeros n => simp [BitDeque.bitLen, BitDeque.toBits]
  | lit bs => rfl
  | cat len h l r ihl ihr =>
    rcases hwf with ⟨hwfl, hwfr, hlen, _⟩
    change len = (l.toBits ++ r.toBits).length
    rw [hlen, ihl hwfl, ihr hwfr, List.length_append]
  | dequeCons len h front body ih =>
    rcases hwf with ⟨hwfb, hlen, _⟩
    change len = (front ++ body.toBits).length
    rw [hlen, ih hwfb, List.length_append]
  | dequeSnoc len h body rearRev ih =>
    rcases hwf with ⟨hwfb, hlen, _⟩
    change len = (body.toBits ++ rearRev.reverse).length
    rw [hlen, ih hwfb, List.length_append, List.length_reverse]

/-- `O(1)` zero-height `ZerosNode` smart constructor. -/
def BitDeque.mkZeros (n : Nat) : BitDeque :=
  if n = 0 then .empty else .zeros n

theorem theorem_mkZeros_spec (n : Nat) :
    (BitDeque.mkZeros n).toBits = List.replicate n false ∧
    (BitDeque.mkZeros n).height = 0 ∧
    BitDequeWF (BitDeque.mkZeros n) := by
  unfold BitDeque.mkZeros
  split
  · rename_i h0; subst h0; exact ⟨rfl, rfl, trivial⟩
  · exact ⟨rfl, rfl, trivial⟩

/-- `O(1)` zero-height `ZerosNode` slicing (`[start, start + len)`). -/
def BitDeque.sliceZeros (n start len : Nat) : BitDeque :=
  BitDeque.mkZeros (Nat.min len (n - start))

/-- **Theorem 3.2 (`[机证]` `O(1)` Zero-Height `ZerosNode` Slicing Soundness)**:
    `sliceZeros n start len` produces height `0`, preserves `BitDequeWF`, and denotes the
    exact raw-bitstring slice `((false^n).drop start).take len` in `O(1)`! -/
theorem theorem_sliceZeros_sound (n start len : Nat) :
    (BitDeque.sliceZeros n start len).toBits = ((List.replicate n false).drop start).take len ∧
    (BitDeque.sliceZeros n start len).height = 0 ∧
    BitDequeWF (BitDeque.sliceZeros n start len) := by
  have ⟨hbits, hh, hwf⟩ := theorem_mkZeros_spec (Nat.min len (n - start))
  refine ⟨?_, hh, hwf⟩
  unfold BitDeque.sliceZeros
  rw [hbits, drop_replicate_exact, take_replicate_exact]

/-- Persistent concatenation with `O(1)` zero-height `ZerosNode` fusion and empty absorption. -/
def BitDeque.concat (a b : BitDeque) : BitDeque :=
  match a, b with
  | .empty, b => b
  | a, .empty => a
  | .zeros n, .zeros m => .zeros (n + m)
  | a, b => .cat (a.bitLen + b.bitLen) (Nat.max a.height b.height + 1) a b

/-- **Theorem 3.3 (`[机证]` Concatenation & `O(1)` Zero-Height `ZerosNode` Fusion Soundness)**:
    1. `(concat a b).toBits = a.toBits ++ b.toBits` for all `a, b`,
    2. `BitDequeWF` is preserved,
    3. Concatenating two `ZerosNode`s fuses into a single `ZerosNode(n + m)` of **height `0`**! -/
theorem theorem_concat_sound (a b : BitDeque) :
    (BitDeque.concat a b).toBits = a.toBits ++ b.toBits := by
  cases a <;> cases b <;> simp [BitDeque.concat, BitDeque.toBits]

theorem theorem_wf_concat {a b : BitDeque} (ha : BitDequeWF a) (hb : BitDequeWF b) :
    BitDequeWF (BitDeque.concat a b) := by
  cases a <;> cases b
  all_goals first | exact ha | exact hb | exact trivial | exact ⟨ha, hb, rfl, rfl⟩

theorem theorem_zeros_concat_zero_height (n m : Nat) :
    BitDeque.concat (.zeros n) (.zeros m) = .zeros (n + m) ∧
    (BitDeque.concat (.zeros n) (.zeros m)).height = 0 ∧
    (BitDeque.concat (.zeros n) (.zeros m)).toBits = List.replicate (n + m) false :=
  ⟨rfl, rfl, rfl⟩

/-- `O(1)` front push using `DequeCons` carry buffer (and `ZerosNode` fusion on `false`). -/
def BitDeque.pushFront (b : Bool) : BitDeque → BitDeque
  | .empty => .lit [b]
  | .zeros n =>
    match b with
    | false => .zeros (n + 1)
    | true => .dequeCons (n + 1) 1 [true] (.zeros n)
  | .dequeCons len h front body => .dequeCons (len + 1) h (b :: front) body
  | d => .dequeCons (d.bitLen + 1) (d.height + 1) [b] d

/-- `O(1)` back push using `DequeSnoc` reversed rear carry buffer (and `ZerosNode` fusion on `false`). -/
def BitDeque.pushBack (d : BitDeque) (b : Bool) : BitDeque :=
  match d with
  | .empty => .lit [b]
  | .zeros n =>
    match b with
    | false => .zeros (n + 1)
    | true => .dequeSnoc (n + 1) 1 (.zeros n) [true]
  | .dequeSnoc len h body rearRev => .dequeSnoc (len + 1) h body (b :: rearRev)
  | d => .dequeSnoc (d.bitLen + 1) (d.height + 1) d [b]

/-- **Theorem 3.4 (`[机证]` Exact Two-Ended `pushFront` / `pushBack` Soundness & WF)**: -/
theorem theorem_pushFront_sound (b : Bool) (d : BitDeque) :
    (BitDeque.pushFront b d).toBits = b :: d.toBits := by
  cases d with
  | empty => rfl
  | zeros n =>
    cases b <;> simp [BitDeque.pushFront, BitDeque.toBits, List.replicate_succ]
  | lit bs => rfl
  | cat len h l r => rfl
  | dequeCons len h front body => rfl
  | dequeSnoc len h body rearRev => rfl

theorem theorem_wf_pushFront (b : Bool) {d : BitDeque} (hwf : BitDequeWF d) :
    BitDequeWF (BitDeque.pushFront b d) := by
  cases d with
  | empty => trivial
  | zeros n =>
    cases b
    · trivial
    · refine ⟨trivial, ?_, rfl⟩; simp [BitDeque.bitLen]; omega
  | lit bs => refine ⟨trivial, ?_, rfl⟩; simp [BitDeque.bitLen]; omega
  | cat len h l r => refine ⟨hwf, ?_, rfl⟩; simp [BitDeque.bitLen]; omega
  | dequeCons len h front body =>
    rcases hwf with ⟨hwfb, hlen, hh⟩
    refine ⟨hwfb, ?_, hh⟩; simp [hlen]; omega
  | dequeSnoc len h body rearRev =>
    refine ⟨hwf, ?_, rfl⟩; simp [BitDeque.bitLen]; omega

theorem theorem_pushBack_sound (d : BitDeque) (b : Bool) :
    (BitDeque.pushBack d b).toBits = d.toBits ++ [b] := by
  cases d with
  | empty => rfl
  | zeros n =>
    cases b
    · simp only [BitDeque.pushBack, BitDeque.toBits]
      rw [replicate_add_exact n 1 false]; rfl
    · rfl
  | lit bs => rfl
  | cat len h l r => rfl
  | dequeCons len h front body => rfl
  | dequeSnoc len h body rearRev =>
    simp [BitDeque.pushBack, BitDeque.toBits, List.reverse_cons, List.append_assoc]

theorem theorem_wf_pushBack {d : BitDeque} (b : Bool) (hwf : BitDequeWF d) :
    BitDequeWF (BitDeque.pushBack d b) := by
  cases d with
  | empty => trivial
  | zeros n =>
    cases b
    · trivial
    · exact ⟨trivial, rfl, rfl⟩
  | lit bs => exact ⟨trivial, rfl, rfl⟩
  | cat len h l r => exact ⟨hwf, rfl, rfl⟩
  | dequeCons len h front body => exact ⟨hwf, rfl, rfl⟩
  | dequeSnoc len h body rearRev =>
    rcases hwf with ⟨hwfb, hlen, hh⟩
    refine ⟨hwfb, ?_, hh⟩; simp [hlen]; omega

/-- Persistent front-drop supporting `O(1)` `ZerosNode` slicing and `O(1)` `DequeCons`
    carry-buffer drop without descending into `body`. -/
def BitDeque.dropFront (k : Nat) (d : BitDeque) : BitDeque :=
  if k = 0 then d
  else
    match d with
    | .empty => .empty
    | .zeros n => BitDeque.mkZeros (n - k)
    | .lit bs => .lit (bs.drop k)
    | .cat _ _ l r =>
      if k ≤ l.bitLen then BitDeque.concat (BitDeque.dropFront k l) r
      else BitDeque.dropFront (k - l.bitLen) r
    | .dequeCons len h front body =>
      if k ≤ front.length then .dequeCons (len - k) h (front.drop k) body
      else BitDeque.dropFront (k - front.length) body
    | .dequeSnoc _ _ body rearRev =>
      if k ≤ body.bitLen then BitDeque.concat (BitDeque.dropFront k body) (.lit rearRev.reverse)
      else .lit (rearRev.reverse.drop (k - body.bitLen))

/-- Persistent back-drop supporting `O(1)` `ZerosNode` slicing and `O(1)` `DequeSnoc`
    reversed rear carry-buffer drop without descending into `body`. -/
def BitDeque.dropBack (k : Nat) (d : BitDeque) : BitDeque :=
  if k = 0 then d
  else
    match d with
    | .empty => .empty
    | .zeros n => BitDeque.mkZeros (n - k)
    | .lit bs => .lit (bs.take (bs.length - k))
    | .cat _ _ l r =>
      if k ≤ r.bitLen then BitDeque.concat l (BitDeque.dropBack k r)
      else BitDeque.dropBack (k - r.bitLen) l
    | .dequeSnoc len h body rearRev =>
      if k ≤ rearRev.length then .dequeSnoc (len - k) h body (rearRev.drop k)
      else BitDeque.dropBack (k - rearRev.length) body
    | .dequeCons _ _ front body =>
      if k ≤ body.bitLen then BitDeque.concat (.lit front) (BitDeque.dropBack k body)
      else .lit (front.take (front.length - (k - body.bitLen)))

/-- Exact spine-descent count of `dropFront` (0 means pure `O(1)` local drop!). -/
def BitDeque.dropFrontDescents (k : Nat) (d : BitDeque) : Nat :=
  if k = 0 then 0
  else
    match d with
    | .empty => 0
    | .zeros _ => 0
    | .lit _ => 0
    | .cat _ _ l r =>
      if k ≤ l.bitLen then 1 + BitDeque.dropFrontDescents k l
      else 1 + BitDeque.dropFrontDescents (k - l.bitLen) r
    | .dequeCons _ _ front body =>
      if k ≤ front.length then 0
      else 1 + BitDeque.dropFrontDescents (k - front.length) body
    | .dequeSnoc _ _ body _ =>
      if k ≤ body.bitLen then 1 + BitDeque.dropFrontDescents k body
      else 0

/-- Exact spine-descent count of `dropBack` (0 means pure `O(1)` local drop!). -/
def BitDeque.dropBackDescents (k : Nat) (d : BitDeque) : Nat :=
  if k = 0 then 0
  else
    match d with
    | .empty => 0
    | .zeros _ => 0
    | .lit _ => 0
    | .cat _ _ l r =>
      if k ≤ r.bitLen then 1 + BitDeque.dropBackDescents k r
      else 1 + BitDeque.dropBackDescents (k - r.bitLen) l
    | .dequeSnoc _ _ body rearRev =>
      if k ≤ rearRev.length then 0
      else 1 + BitDeque.dropBackDescents (k - rearRev.length) body
    | .dequeCons _ _ _ body =>
      if k ≤ body.bitLen then 1 + BitDeque.dropBackDescents k body
      else 0

/-- **Theorem 3.5 (`[机证]` Exact Front-Drop Bitstring Equivalence & WF Preservation)**: -/
theorem theorem_dropFront_sound (k : Nat) {d : BitDeque} (hwf : BitDequeWF d) :
    (BitDeque.dropFront k d).toBits = d.toBits.drop k ∧ BitDequeWF (BitDeque.dropFront k d) := by
  induction d generalizing k with
  | empty =>
    unfold BitDeque.dropFront; split <;> simp [BitDeque.toBits, BitDequeWF]
  | zeros n =>
    unfold BitDeque.dropFront
    split
    · rename_i h0; subst h0; exact ⟨by simp, trivial⟩
    · have ⟨hb, _, hw⟩ := theorem_mkZeros_spec (n - k)
      exact ⟨by rw [hb]; exact (drop_replicate_exact n k false).symm, hw⟩
  | lit bs =>
    unfold BitDeque.dropFront
    split
    · rename_i h0; subst h0; exact ⟨by simp, trivial⟩
    · exact ⟨rfl, trivial⟩
  | cat len h l r ihl ihr =>
    rcases hwf with ⟨hwfl, hwfr, hlen, hh⟩
    have hlLen : l.bitLen = l.toBits.length := theorem_bitLen_eq_toBits_length hwfl
    unfold BitDeque.dropFront
    split
    · rename_i h0; subst h0; exact ⟨by simp, ⟨hwfl, hwfr, hlen, hh⟩⟩
    · dsimp only
      split
      · rename_i hle
        have ⟨hbL, hwL⟩ := ihl k hwfl
        refine ⟨?_, theorem_wf_concat hwL hwfr⟩
        rw [theorem_concat_sound, hbL]
        simp only [BitDeque.toBits, List.drop_append]
        have hsub : k - l.toBits.length = 0 := by omega
        rw [hsub]; simp
      · rename_i hgt
        have ⟨hbR, hwR⟩ := ihr (k - l.bitLen) hwfr
        refine ⟨?_, hwR⟩
        rw [hbR]
        simp only [BitDeque.toBits, List.drop_append]
        have hL0 : l.toBits.drop k = [] := List.drop_eq_nil_of_le (by omega)
        rw [hL0, hlLen]; simp
  | dequeCons len h front body ih =>
    rcases hwf with ⟨hwfb, hlen, hh⟩
    unfold BitDeque.dropFront
    split
    · rename_i h0; subst h0; exact ⟨by simp, ⟨hwfb, hlen, hh⟩⟩
    · dsimp only
      split
      · rename_i hle
        refine ⟨?_, ⟨hwfb, ?_, hh⟩⟩
        · simp only [BitDeque.toBits, List.drop_append]
          have hsub : k - front.length = 0 := by omega
          rw [hsub]; simp
        · simp [List.length_drop, hlen]; omega
      · rename_i hgt
        have ⟨hbB, hwB⟩ := ih (k - front.length) hwfb
        refine ⟨?_, hwB⟩
        rw [hbB]
        simp only [BitDeque.toBits, List.drop_append]
        have hF0 : front.drop k = [] := List.drop_eq_nil_of_le (by omega)
        rw [hF0]; simp
  | dequeSnoc len h body rearRev ih =>
    rcases hwf with ⟨hwfb, hlen, hh⟩
    have hbLen : body.bitLen = body.toBits.length := theorem_bitLen_eq_toBits_length hwfb
    unfold BitDeque.dropFront
    split
    · rename_i h0; subst h0; exact ⟨by simp, ⟨hwfb, hlen, hh⟩⟩
    · dsimp only
      split
      · rename_i hle
        have ⟨hbB, hwB⟩ := ih k hwfb
        refine ⟨?_, theorem_wf_concat hwB trivial⟩
        rw [theorem_concat_sound, hbB]
        simp only [BitDeque.toBits, List.drop_append]
        have hsub : k - body.toBits.length = 0 := by omega
        rw [hsub]; simp
      · rename_i hgt
        refine ⟨?_, trivial⟩
        simp only [BitDeque.toBits, List.drop_append]
        have hB0 : body.toBits.drop k = [] := List.drop_eq_nil_of_le (by omega)
        rw [hB0, hbLen]; simp

/-- **Theorem 3.6 (`[机证]` Exact Back-Drop Bitstring Equivalence & WF Preservation)**: -/
theorem theorem_dropBack_sound (k : Nat) {d : BitDeque} (hwf : BitDequeWF d) :
    (BitDeque.dropBack k d).toBits = d.toBits.take (d.toBits.length - k) ∧
    BitDequeWF (BitDeque.dropBack k d) := by
  induction d generalizing k with
  | empty =>
    unfold BitDeque.dropBack; split <;> simp [BitDeque.toBits, BitDequeWF]
  | zeros n =>
    unfold BitDeque.dropBack
    split
    · rename_i h0; subst h0
      exact ⟨by simp [BitDeque.toBits, List.take_of_length_le], trivial⟩
    · have ⟨hb, _, hw⟩ := theorem_mkZeros_spec (n - k)
      refine ⟨?_, hw⟩
      rw [hb]
      simp only [BitDeque.toBits, List.length_replicate, take_replicate_exact]
      have hmin : Nat.min (n - k) n = n - k := Nat.min_eq_left (Nat.sub_le n k)
      rw [hmin]
  | lit bs =>
    unfold BitDeque.dropBack
    split
    · rename_i h0; subst h0
      exact ⟨by simp [BitDeque.toBits, List.take_of_length_le], trivial⟩
    · exact ⟨rfl, trivial⟩
  | cat len h l r ihl ihr =>
    rcases hwf with ⟨hwfl, hwfr, hlen, hh⟩
    have hrLen : r.bitLen = r.toBits.length := theorem_bitLen_eq_toBits_length hwfr
    unfold BitDeque.dropBack
    split
    · rename_i h0; subst h0
      exact ⟨by simp [BitDeque.toBits, List.take_of_length_le], ⟨hwfl, hwfr, hlen, hh⟩⟩
    · dsimp only
      split
      · rename_i hle
        have ⟨hbR, hwR⟩ := ihr k hwfr
        refine ⟨?_, theorem_wf_concat hwfl hwR⟩
        rw [theorem_concat_sound, hbR]
        simp only [BitDeque.toBits, List.length_append]
        exact (take_append_right_le l.toBits r.toBits (by omega)).symm
      · rename_i hgt
        have ⟨hbL, hwL⟩ := ihl (k - r.bitLen) hwfl
        refine ⟨?_, hwL⟩
        rw [hbL, hrLen]
        simp only [BitDeque.toBits, List.length_append]
        exact (take_append_right_gt l.toBits r.toBits (by omega)).symm
  | dequeSnoc len h body rearRev ih =>
    rcases hwf with ⟨hwfb, hlen, hh⟩
    unfold BitDeque.dropBack
    split
    · rename_i h0; subst h0
      exact ⟨by simp [BitDeque.toBits, List.take_of_length_le], ⟨hwfb, hlen, hh⟩⟩
    · dsimp only
      split
      · rename_i hle
        refine ⟨?_, ⟨hwfb, ?_, hh⟩⟩
        · simp only [BitDeque.toBits, List.length_append, List.length_reverse]
          rw [reverse_drop_eq_take_reverse]
          have h1 := take_append_right_le body.toBits rearRev.reverse (by simp; omega)
          simp only [List.length_reverse] at h1
          exact h1.symm
        · simp [List.length_drop, hlen]; omega
      · rename_i hgt
        have ⟨hbB, hwB⟩ := ih (k - rearRev.length) hwfb
        refine ⟨?_, hwB⟩
        rw [hbB]
        simp only [BitDeque.toBits, List.length_append, List.length_reverse]
        have h1 := @take_append_right_gt Bool body.toBits rearRev.reverse k (by simp; omega)
        simp only [List.length_reverse] at h1
        exact h1.symm
  | dequeCons len h front body ih =>
    rcases hwf with ⟨hwfb, hlen, hh⟩
    have hbLen : body.bitLen = body.toBits.length := theorem_bitLen_eq_toBits_length hwfb
    unfold BitDeque.dropBack
    split
    · rename_i h0; subst h0
      exact ⟨by simp [BitDeque.toBits, List.take_of_length_le], ⟨hwfb, hlen, hh⟩⟩
    · dsimp only
      split
      · rename_i hle
        have ⟨hbB, hwB⟩ := ih k hwfb
        refine ⟨?_, theorem_wf_concat trivial hwB⟩
        rw [theorem_concat_sound, hbB]
        simp only [BitDeque.toBits, List.length_append]
        exact (take_append_right_le front body.toBits (by omega)).symm
      · rename_i hgt
        refine ⟨?_, trivial⟩
        simp only [BitDeque.toBits, List.length_append]
        rw [hbLen]
        exact (take_append_right_gt front body.toBits (by omega)).symm

/-- **Theorem 3.7 (`[机证]` `O(1)` Zero-Descent Fast-Path Bounds on `ZerosNode`, `DequeCons`, `DequeSnoc`)**: -/
theorem theorem_o1_fast_drops (k n len h : Nat) (front rearRev : List Bool) (body : BitDeque) :
    BitDeque.dropFrontDescents k (.zeros n) = 0 ∧
    BitDeque.dropBackDescents k (.zeros n) = 0 ∧
    (k ≤ front.length → BitDeque.dropFrontDescents k (.dequeCons len h front body) = 0) ∧
    (k ≤ rearRev.length → BitDeque.dropBackDescents k (.dequeSnoc len h body rearRev) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold BitDeque.dropFrontDescents; split <;> rfl
  · unfold BitDeque.dropBackDescents; split <;> rfl
  · intro hle; unfold BitDeque.dropFrontDescents; split
    · rfl
    · simp [hle]
  · intro hle; unfold BitDeque.dropBackDescents; split
    · rfl
    · simp [hle]

/-! ============================================================================
    PART 4 — Dead-Fan Lazy-Trajectory Asymptotic Work Advantage Theorem (`[机证]`)
    ============================================================================ -/

/-- Mixed-polarity non-cancelling Thompson-$F$ squaring family `deadRope k`:
    - `deadRope 0 = x_0`
    - `deadRope (k + 1) = deadRope k · x_0 · x_0 · x_1^{-1} · deadRope k`
    Notice: each stage has **both positive (`+1`) and negative (`-1`) polarity generators**,
    cannot be cancelled locally, has `O(k)` DAG size, yet has exponential unfolded length
    `4 * 2^k - 3` AND exponential Thompson-$F$ displacement `2^(k+1) - 1` on `originPt`! -/
def deadRope : Nat → PureRope
  | 0 => .bshift 0 1
  | k + 1 =>
    .cat (deadRope k)
      (.cat (.bshift 0 1)
        (.cat (.bshift 0 1)
          (.cat (.bshift 1 (-1)) (deadRope k))))

/-- Syntactic positive-polarity generator detector. -/
def hasPosGen : PureRope → Bool
  | .id => false
  | .bshift _ k => decide (0 < k)
  | .cat l r => hasPosGen l || hasPosGen r
  | .rev c => hasNegGen c
  | .lift c _ => hasPosGen c
  | .pow c e => decide (0 < e) && hasPosGen c
where
  /-- Syntactic negative-polarity generator detector. -/
  hasNegGen : PureRope → Bool
    | .id => false
    | .bshift _ k => decide (k < 0)
    | .cat l r => hasNegGen l || hasNegGen r
    | .rev c => hasPosGen c
    | .lift c _ => hasNegGen c
    | .pow c e => decide (0 < e) && hasNegGen c

/-- **Theorem 4.1 (`[机证]` Genuine Mixed-Polarity Certificate for `deadRope`)**:
    For every `k : Nat`, `deadRope (k + 1)` contains BOTH positive (`+1`) and negative (`-1`)
    Thompson-$F$ generators. -/
theorem theorem_deadRope_mixed_polarity (k : Nat) :
    hasPosGen (deadRope (k + 1)) = true ∧ hasPosGen.hasNegGen (deadRope (k + 1)) = true := by
  constructor
  · simp [deadRope, hasPosGen]
  · simp [deadRope, hasPosGen.hasNegGen]

/-- Exact action of `x_0` on any integer dyadic point `CanonPt.ofSlot s`. -/
theorem eval_x0_ofSlot (s : Nat) :
    evalPureRope (.bshift 0 1) (CanonPt.ofSlot s) = CanonPt.ofSlot (s + 1) := by
  change stepFwd 0 ⟨s, [], rfl⟩ = ⟨s + 1, [], rfl⟩
  cases s with
  | zero => exact stepFwd_eq_nil 0
  | succ n => exact stepFwd_gt (Nat.zero_lt_succ n) [] rfl

/-- Exact action of `x_1^{-1}` on `CanonPt.ofSlot (s + 2)` for all `s : Nat`. -/
theorem eval_x1inv_ofSlot_add2 (s : Nat) :
    evalPureRope (.bshift 1 (-1)) (CanonPt.ofSlot (s + 2)) = CanonPt.ofSlot (s + 1) := by
  change stepBwd 1 ⟨s + 2, [], rfl⟩ = ⟨s + 1, [], rfl⟩
  cases s with
  | zero => exact stepBwd_eq1_nil 1
  | succ n =>
    have hgt : 1 + 1 < n + 1 + 2 := by omega
    rw [stepBwd_gt1 hgt [] rfl]
    exact CanonPt.ext (by dsimp only; omega) rfl

/-- Exact action of the mixed-polarity bridge `x_0 · x_0 · x_1^{-1}` on `CanonPt.ofSlot s`:
    it strictly advances EVERY integer slot by `+1`! -/
theorem eval_mixed_bridge_ofSlot (s : Nat) :
    evalPureRope (.cat (.bshift 0 1) (.cat (.bshift 0 1) (.bshift 1 (-1)))) (CanonPt.ofSlot s) =
    CanonPt.ofSlot (s + 1) := by
  simp only [evalPureRope, evalPureRopeDir]
  have h1 : evalBShift 0 1 (CanonPt.ofSlot s) = CanonPt.ofSlot (s + 1) := eval_x0_ofSlot s
  have h2 : evalBShift 0 1 (CanonPt.ofSlot (s + 1)) = CanonPt.ofSlot (s + 2) := eval_x0_ofSlot (s + 1)
  have h3 : evalBShift 1 (-1) (CanonPt.ofSlot (s + 2)) = CanonPt.ofSlot (s + 1) :=
    eval_x1inv_ofSlot_add2 s
  rw [h1, h2, h3]

/-- **Theorem 4.2 (`[机证]` Exact Exponential Thompson-$F$ Displacement of `deadRope k`)**:
    For every `k, s : Nat`:
    `evalPureRope (deadRope k) (CanonPt.ofSlot s) = CanonPt.ofSlot (s + (2 ^ (k + 1) - 1))`.
    In particular, `deadRope k` is strictly non-identity in Thompson's group $F$
    with exponential displacement `2^(k + 1) - 1 ≥ 1` on `originPt`! -/
theorem theorem_deadRope_exp_displacement (k : Nat) :
    ∀ s : Nat, evalPureRope (deadRope k) (CanonPt.ofSlot s) =
               CanonPt.ofSlot (s + (2 ^ (k + 1) - 1)) := by
  induction k with
  | zero =>
    intro s
    simpa [deadRope] using eval_x0_ofSlot s
  | succ k ih =>
    intro s
    simp only [deadRope, evalPureRope, evalPureRopeDir]
    change evalPureRope (deadRope k)
             (evalPureRope (.bshift 1 (-1))
               (evalPureRope (.bshift 0 1)
                 (evalPureRope (.bshift 0 1)
                   (evalPureRope (deadRope k) (CanonPt.ofSlot s))))) =
           CanonPt.ofSlot (s + (2 ^ (k + 2) - 1))
    rw [ih s, eval_x0_ofSlot, eval_x0_ofSlot]
    have hadd2 : s + (2 ^ (k + 1) - 1) + 1 + 1 = (s + (2 ^ (k + 1) - 1)) + 2 := by omega
    rw [hadd2, eval_x1inv_ofSlot_add2, ih]
    congr 1
    have hpowPos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
    have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    omega

theorem theorem_deadRope_nontrivial_in_F (k : Nat) :
    pureBasePt (deadRope k) = CanonPt.ofSlot (2 ^ (k + 1) - 1) ∧
    pureBasePt (deadRope k) ≠ originPt := by
  have h := theorem_deadRope_exp_displacement k 0
  simp only [Nat.zero_add] at h
  refine ⟨h, ?_⟩
  intro heq
  unfold pureBasePt originPt at heq
  rw [h] at heq
  have hsl : 2 ^ (k + 1) - 1 = 0 := congrArg CanonPt.slot heq
  have hge2 : 2 ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  omega

/-- Exact unfolded generator word length of a `PureRope`. -/
def unfoldedLen : PureRope → Nat
  | .id => 0
  | .bshift _ k => k.natAbs
  | .cat l r => unfoldedLen l + unfoldedLen r
  | .rev c => unfoldedLen c
  | .lift c _ => unfoldedLen c
  | .pow c e => e * unfoldedLen c

/-- **Theorem 4.3 (`[机证]` Exact Exponential Unfolded Word Length of `deadRope k`)**:
    `unfoldedLen (deadRope k) + 3 = 4 * 2 ^ k`, hence `2 ^ k ≤ unfoldedLen (deadRope k)` for all `k`! -/
theorem theorem_deadRope_unfoldedLen (k : Nat) :
    unfoldedLen (deadRope k) + 3 = 4 * 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change unfoldedLen (deadRope k) + (1 + (1 + (1 + unfoldedLen (deadRope k)))) + 3 = 4 * 2 ^ (k + 1)
    rw [Nat.pow_succ]
    omega

theorem theorem_deadRope_unfoldedLen_ge_pow2 (k : Nat) :
    2 ^ k ≤ unfoldedLen (deadRope k) := by
  have h := theorem_deadRope_unfoldedLen k
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  omega

/-- Common S8S10 Interaction Net expression language comparing **Lazy IN4IN** against
    **Eager BK (`ls10` main line)** on identical inputs:
    - `wireBase`: leaf wire carrying `x_0`,
    - `crossDouble e`: mixed-polarity `lam`/`app` squaring stage composing shared handle `r` into
      `r · x_0 · x_0 · x_1^{-1} · r`,
    - `crossLift d e`: distinct-level `lam`/`app` crossing lifting `e` by `d` and appending `x_d`,
    - `era e`: `ERA` erasure node discarding `e` without any `dup >< dup` collision,
    - `dupCollide e1 e2`: genuine `dupPos >< dupNeg` active pair demanding Layer-1 comparison. -/
inductive INetTerm where
  | wireBase
  | crossDouble (body : INetTerm)
  | crossLift (d : Nat) (body : INetTerm)
  | era (body : INetTerm)
  | dupCollide (a b : INetTerm)
  deriving Repr, DecidableEq

/-- `k`-stage exponential mixed-polarity crossing chain. -/
def deadChain : Nat → INetTerm
  | 0 => .wireBase
  | k + 1 => .crossDouble (deadChain k)

/-- **Parameterized Family `DeadFan(k)`**: `k` mixed-polarity `lam`/`app` squaring stages
    erased by `era` without any `dup >< dup` collision. -/
def deadFan (k : Nat) : INetTerm := .era (deadChain k)

/-- `k`-stage distinct-level lifted chain (even DAG-memoized eager evaluation pays `Ω(k^2)`). -/
def distinctChain : Nat → INetTerm
  | 0 => .wireBase
  | k + 1 => .crossLift (k + 1) (distinctChain k)

/-- **Parameterized Family `DistinctDeadFan(k)`**: `k` distinct lifted stages erased by `era`. -/
def distinctDeadFan (k : Nat) : INetTerm := .era (distinctChain k)

/-- Observable normal form produced by evaluating an `INetTerm`. -/
inductive NetNF where
  | wire (pt : CanonPt)
  | erased
  | pairDecision (ann : Bool)
  deriving Repr, DecidableEq

/-- Exact pure semantic rope denoted by a wire-producing `INetTerm`. -/
def wireRope : INetTerm → PureRope
  | .wireBase => .bshift 0 1
  | .crossDouble body =>
    let r := wireRope body
    .cat r (.cat (.bshift 0 1) (.cat (.bshift 0 1) (.cat (.bshift 1 (-1)) r)))
  | .crossLift d body => .cat (.lift (wireRope body) d) (.bshift d 1)
  | .era _ => .id
  | .dupCollide _ _ => .id

theorem wireRope_deadChain (k : Nat) : wireRope (deadChain k) = deadRope k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [deadChain, wireRope, deadRope, ih]

/-- DAG handle cell count (shared immutable `MemoCell` nodes allocated along the chain). -/
def dagNodeCount : INetTerm → Nat
  | .wireBase => 1
  | .crossDouble body => dagNodeCount body + 1
  | .crossLift _ body => dagNodeCount body + 1
  | .era body => dagNodeCount body
  | .dupCollide a b => dagNodeCount a + dagNodeCount b

/-- DAG depth of the trajectory built by a wire expression. -/
def dagDepth : INetTerm → Nat
  | .wireBase => 1
  | .crossDouble body => dagDepth body + 1
  | .crossLift _ body => dagDepth body + 1
  | .era _ => 0
  | .dupCollide _ _ => 0

/-- Operational cost accounting returned by both Lazy IN4IN and Eager `ls10` evaluators. -/
structure EvalTrace where
  nf : NetNF
  l0Work : Nat          -- Layer-0 interaction / pointer-composition + ERA steps
  l1Evals : Nat         -- Number of Layer-1 BK evaluations invoked
  bkWordWork : Nat      -- Total unfolded BK generator steps evaluated eagerly in Layer-1
  dagDepthWork : Nat    -- Total DAG-depth-proportional L1 work (even with sub-DAG memoization!)
  deriving Repr, DecidableEq

/-- Total work of Lazy IN4IN: L0 pointer/ERA steps + any demanded L1 work. -/
def EvalTrace.lazyTotalWork (t : EvalTrace) : Nat :=
  t.l0Work + t.bkWordWork

/-- **Lazy IN4IN Operational Evaluator (`evalLazy`)**:
    - On `wireBase` / `crossDouble` / `crossLift`: allocates ONE immutable DAG handle in `O(1)`
      (`l0Work += 1`, **`l1Evals = 0`**, **`bkWordWork = 0`** — zero Layer-1 evaluation!).
    - On `era body`: performs iterative `ERA` reclamation of the `dagNodeCount body` handles
      (`l0Work = body.l0Work + dagNodeCount body`, **`l1Evals = body.l1Evals`**, **`bkWordWork = 0`**!).
    - On `dupCollide a b`: genuinely demands Layer-1 evaluation of both trajectories! -/
def evalLazy : INetTerm → EvalTrace
  | .wireBase =>
    { nf := .wire (pureBasePt (.bshift 0 1)),
      l0Work := 1, l1Evals := 0, bkWordWork := 0, dagDepthWork := 0 }
  | .crossDouble body =>
    let t := evalLazy body
    { nf := .wire (pureBasePt (wireRope (.crossDouble body))),
      l0Work := t.l0Work + 1,
      l1Evals := t.l1Evals,
      bkWordWork := t.bkWordWork,
      dagDepthWork := t.dagDepthWork }
  | .crossLift d body =>
    let t := evalLazy body
    { nf := .wire (pureBasePt (wireRope (.crossLift d body))),
      l0Work := t.l0Work + 1,
      l1Evals := t.l1Evals,
      bkWordWork := t.bkWordWork,
      dagDepthWork := t.dagDepthWork }
  | .era body =>
    let t := evalLazy body
    { nf := .erased,
      l0Work := t.l0Work + dagNodeCount body,
      l1Evals := t.l1Evals,
      bkWordWork := t.bkWordWork,
      dagDepthWork := t.dagDepthWork }
  | .dupCollide a b =>
    let ta := evalLazy a
    let tb := evalLazy b
    let ra := wireRope a
    let rb := wireRope b
    { nf := .pairDecision (purePairEq ra rb),
      l0Work := ta.l0Work + tb.l0Work + 1,
      l1Evals := ta.l1Evals + tb.l1Evals + 1,
      bkWordWork := ta.bkWordWork + tb.bkWordWork + unfoldedLen ra + unfoldedLen rb,
      dagDepthWork := ta.dagDepthWork + tb.dagDepthWork + dagDepth a + dagDepth b }

/-- **Eager BK (`ls10` main line) Operational Evaluator (`evalEager`)**:
    At every `lam`/`app` crossing (`wireBase`, `crossDouble`, `crossLift`), eagerly evaluates
    the BK trajectory in Layer-1 (`l1Evals += 1`, `bkWordWork += unfoldedLen r`,
    `dagDepthWork += dagDepth e`) BEFORE knowing whether the wire will be erased by `era`! -/
def evalEager : INetTerm → EvalTrace
  | .wireBase =>
    { nf := .wire (pureBasePt (.bshift 0 1)),
      l0Work := 1, l1Evals := 1, bkWordWork := 1, dagDepthWork := 1 }
  | .crossDouble body =>
    let t := evalEager body
    let r := wireRope (.crossDouble body)
    { nf := .wire (pureBasePt r),
      l0Work := t.l0Work + 1,
      l1Evals := t.l1Evals + 1,
      bkWordWork := t.bkWordWork + unfoldedLen r,
      dagDepthWork := t.dagDepthWork + dagDepth (.crossDouble body) }
  | .crossLift d body =>
    let t := evalEager body
    let r := wireRope (.crossLift d body)
    { nf := .wire (pureBasePt r),
      l0Work := t.l0Work + 1,
      l1Evals := t.l1Evals + 1,
      bkWordWork := t.bkWordWork + unfoldedLen r,
      dagDepthWork := t.dagDepthWork + dagDepth (.crossLift d body) }
  | .era body =>
    let t := evalEager body
    { nf := .erased,
      l0Work := t.l0Work + 1,
      l1Evals := t.l1Evals,
      bkWordWork := t.bkWordWork,
      dagDepthWork := t.dagDepthWork }
  | .dupCollide a b =>
    let ta := evalEager a
    let tb := evalEager b
    { nf := .pairDecision (purePairEq (wireRope a) (wireRope b)),
      l0Work := ta.l0Work + tb.l0Work + 1,
      l1Evals := ta.l1Evals + tb.l1Evals,
      bkWordWork := ta.bkWordWork + tb.bkWordWork,
      dagDepthWork := ta.dagDepthWork + tb.dagDepthWork }

/-- **Theorem 4.4 (`[机证]` Exact Observational Equivalence of Lazy IN4IN and Eager `ls10`)**:
    For EVERY `INetTerm` `e` (including `deadFan k`, `distinctDeadFan k`, and `dupCollide`),
    Lazy IN4IN and Eager `ls10` compute the **bit-for-bit identical observable normal form**! -/
theorem theorem_lazy_eager_observational_equiv (e : INetTerm) :
    (evalLazy e).nf = (evalEager e).nf := by
  cases e <;> rfl

theorem deadChain_lazy_metrics (k : Nat) :
    dagNodeCount (deadChain k) = k + 1 ∧
    (evalLazy (deadChain k)).l0Work = k + 1 ∧
    (evalLazy (deadChain k)).l1Evals = 0 ∧
    (evalLazy (deadChain k)).bkWordWork = 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [deadChain, dagNodeCount, h1]
    · simp [deadChain, evalLazy, h2]
    · simp [deadChain, evalLazy, h3]
    · simp [deadChain, evalLazy, h4]

/-- **Theorem 4.5 (`[机证]` Lazy IN4IN Pays Strictly `0` Layer-1 Evals & `O(k)` Total Work on `DeadFan(k)`)**: -/
theorem theorem_deadFan_lazy_zero_L1_and_linear_work (k : Nat) :
    (evalLazy (deadFan k)).nf = .erased ∧
    (evalLazy (deadFan k)).l1Evals = 0 ∧
    (evalLazy (deadFan k)).bkWordWork = 0 ∧
    (evalLazy (deadFan k)).lazyTotalWork = 2 * k + 2 := by
  rcases deadChain_lazy_metrics k with ⟨hn, hl0, hl1, hbk⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [deadFan, evalLazy, hl1]
  · simp [deadFan, evalLazy, hbk]
  · simp [deadFan, evalLazy, EvalTrace.lazyTotalWork, hn, hl0, hbk]; omega

/-- **Theorem 4.6 (`[机证]` Eager `ls10` Pays `Ω(2^k)` Wasted BK Work on `DeadFan(k)`)**: -/
theorem theorem_deadFan_eager_exp_wasted_work (k : Nat) :
    (evalEager (deadFan k)).nf = .erased ∧
    (evalEager (deadFan k)).l1Evals = k + 1 ∧
    2 ^ k ≤ (evalEager (deadFan k)).bkWordWork := by
  have hchain : (evalEager (deadChain k)).l1Evals = k + 1 ∧
                unfoldedLen (deadRope k) ≤ (evalEager (deadChain k)).bkWordWork := by
    induction k with
    | zero => exact ⟨rfl, Nat.le_refl _⟩
    | succ k ih =>
      rcases ih with ⟨hl1, hbk⟩
      refine ⟨by simp [deadChain, evalEager, hl1], ?_⟩
      simp only [deadChain, evalEager]
      have hwr : wireRope (.crossDouble (deadChain k)) = deadRope (k + 1) :=
        wireRope_deadChain (k + 1)
      rw [hwr]
      omega
  refine ⟨rfl, hchain.1, ?_⟩
  exact Nat.le_trans (theorem_deadRope_unfoldedLen_ge_pow2 k) hchain.2

/-- Elementary exponential-beats-linear lemma: `2 * n + 2 < 2 ^ n` for all `n ≥ 4`,
    and for any `m`, `n + 1 ≤ 2 ^ n`. -/
theorem pow2_gt_linear_add (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega

theorem pow2_ge_square_shift (k : Nat) : 2 * (k + 4) + 2 < 2 ^ (k + 4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : 2 ^ (k + 1 + 4) = 2 ^ (k + 4) * 2 := by
      have heq : k + 1 + 4 = (k + 4) + 1 := by omega
      rw [heq, Nat.pow_succ]
    omega

/-- **Theorem 4.7 (`[机证]` Strict Asymptotic Exponential Separation `Ω(2^k)` vs `O(k)` on `DeadFan(k)`)**:
    1. Concrete threshold: for all `k ≥ 4`, Lazy IN4IN total work (`2*k + 2`) is strictly less
       than Eager `ls10` wasted BK work (`≥ 2^k`) while producing identical normal form `.erased`
       and performing `0` Layer-1 evaluations.
    2. True asymptotic separation (`∀ C, ∃ k0, ∀ k ≥ k0`): for EVERY constant speedup factor `C : Nat`,
       there exists `k0` such that for all `k ≥ k0`,
       `C * (evalLazy (deadFan k)).lazyTotalWork < (evalEager (deadFan k)).bkWordWork`! -/
theorem theorem_deadFan_asymptotic_exp_separation :
    (∀ k : Nat, 4 ≤ k →
      (evalLazy (deadFan k)).lazyTotalWork < (evalEager (deadFan k)).bkWordWork) ∧
    (∀ C : Nat, ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      C * (evalLazy (deadFan k)).lazyTotalWork < (evalEager (deadFan k)).bkWordWork) := by
  constructor
  · intro k hk
    have ⟨_, _, _, hlazy⟩ := theorem_deadFan_lazy_zero_L1_and_linear_work k
    have ⟨_, _, heager⟩ := theorem_deadFan_eager_exp_wasted_work k
    rw [hlazy]
    have hsub : k = (k - 4) + 4 := by omega
    have hlt := pow2_ge_square_shift (k - 4)
    rw [← hsub] at hlt
    omega
  · intro C
    refine ⟨C + 4, ?_⟩
    intro k hk
    have ⟨_, _, _, hlazy⟩ := theorem_deadFan_lazy_zero_L1_and_linear_work k
    have ⟨_, _, heager⟩ := theorem_deadFan_eager_exp_wasted_work k
    rw [hlazy]
    have haux : ∀ (a b : Nat), 2 * a + 4 * b + 12 < 2 ^ (a + b + 4) := by
      intro a b
      induction b with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero]
        induction a with
        | zero => decide
        | succ a iha =>
          have hs : a + 1 + 4 = (a + 4) + 1 := by omega
          rw [hs, Nat.pow_succ]; omega
      | succ b ihb =>
        have hs : a + (b + 1) + 4 = (a + b + 4) + 1 := by omega
        rw [hs, Nat.pow_succ]; omega
    have hdom : ∀ (c m : Nat), c * (2 * (m + c + 4) + 2) < 2 ^ (m + c + 4) := by
      intro c
      induction c with
      | zero =>
        intro m
        have h1 : 1 ≤ 2 ^ (m + 0 + 4) := Nat.one_le_pow _ 2 (by decide)
        omega
      | succ c ih =>
        intro m
        have hprev := ih m
        have hpowS : 2 ^ (m + (c + 1) + 4) = 2 ^ (m + c + 4) + 2 ^ (m + c + 4) := by
          have heq3 : m + (c + 1) + 4 = (m + c + 4) + 1 := by omega
          rw [heq3, Nat.pow_succ]; omega
        have hstep2 := haux m c
        have hexp : (c + 1) * (2 * (m + (c + 1) + 4) + 2) =
                    c * (2 * (m + c + 4) + 2) + (2 * m + 4 * c + 12) := by
          have hinner : 2 * (m + (c + 1) + 4) + 2 = (2 * (m + c + 4) + 2) + 2 := by omega
          rw [Nat.add_mul, Nat.one_mul, hinner, Nat.mul_add]
          omega
        rw [hexp, hpowS]
        omega
    have hm : k = (k - (C + 4)) + C + 4 := by omega
    have hfinal := hdom C (k - (C + 4))
    rw [← hm] at hfinal
    omega

/-- **Theorem 4.8 (`[机证]` Stage-Distinct Quadratic `Ω(k^2)` vs Linear `O(k)` Separation)**:
    Even for a DAG-memoized eager machine that pays only `O(dagDepth)` per newly created
    distinct lifted stage on `distinctDeadFan k`:
    1. Lazy IN4IN pays `0` Layer-1 evals and `2*k + 2 = O(k)` total work,
    2. Eager DAG-depth evaluation pays `2 * dagDepthWork = (k + 1) * (k + 2)` (`Ω(k^2)`),
    3. For every constant factor `C`, there exists `k0` such that `∀ k ≥ k0`,
       `C * lazyWork < eagerDagDepthWork`! -/
theorem theorem_distinctDeadFan_quadratic_separation :
    (∀ k : Nat,
      (evalLazy (distinctDeadFan k)).nf = (evalEager (distinctDeadFan k)).nf ∧
      (evalLazy (distinctDeadFan k)).l1Evals = 0 ∧
      (evalLazy (distinctDeadFan k)).lazyTotalWork = 2 * k + 2 ∧
      2 * (evalEager (distinctDeadFan k)).dagDepthWork = (k + 1) * (k + 2)) ∧
    (∀ C : Nat, ∃ k0 : Nat, ∀ k : Nat, k0 ≤ k →
      C * (evalLazy (distinctDeadFan k)).lazyTotalWork <
      (evalEager (distinctDeadFan k)).dagDepthWork) := by
  have hchain : ∀ k : Nat,
      dagNodeCount (distinctChain k) = k + 1 ∧
      dagDepth (distinctChain k) = k + 1 ∧
      (evalLazy (distinctChain k)).l0Work = k + 1 ∧
      (evalLazy (distinctChain k)).l1Evals = 0 ∧
      (evalLazy (distinctChain k)).bkWordWork = 0 ∧
      2 * (evalEager (distinctChain k)).dagDepthWork = (k + 1) * (k + 2) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨by simp [distinctChain, dagNodeCount, h1],
              by simp [distinctChain, dagDepth, h2],
              by simp [distinctChain, evalLazy, h3],
              by simp [distinctChain, evalLazy, h4],
              by simp [distinctChain, evalLazy, h5], ?_⟩
      simp only [distinctChain, evalEager, dagDepth, h2]
      have hmul : (k + 1 + 1) * (k + 1 + 2) = (k + 1) * (k + 2) + 2 * (k + 2) := by
        simp [Nat.add_mul, Nat.mul_add]; omega
      omega
  have hmain : ∀ k : Nat,
      (evalLazy (distinctDeadFan k)).nf = (evalEager (distinctDeadFan k)).nf ∧
      (evalLazy (distinctDeadFan k)).l1Evals = 0 ∧
      (evalLazy (distinctDeadFan k)).lazyTotalWork = 2 * k + 2 ∧
      2 * (evalEager (distinctDeadFan k)).dagDepthWork = (k + 1) * (k + 2) := by
    intro k
    rcases hchain k with ⟨h1, _, h3, h4, h5, h6⟩
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [distinctDeadFan, evalLazy, h4]
    · simp [distinctDeadFan, evalLazy, EvalTrace.lazyTotalWork, h1, h3, h5]; omega
    · simpa [distinctDeadFan, evalEager] using h6
  refine ⟨hmain, ?_⟩
  intro C
  refine ⟨4 * C + 1, ?_⟩
  intro k hk
  rcases hmain k with ⟨_, _, hlazy, heager⟩
  rw [hlazy]
  -- Need `C * (2 * k + 2) < dagDepthWork`, i.e., `2 * C * (2 * k + 2) < (k + 1) * (k + 2)`.
  -- Since `2 * C * (2 * k + 2) = 4 * C * (k + 1)` and `4 * C < k + 2` (as `4 * C + 1 ≤ k`),
  -- `(4 * C) * (k + 1) < (k + 2) * (k + 1) = (k + 1) * (k + 2)`!
  have h1 : 2 * (C * (2 * k + 2)) = (4 * C) * (k + 1) := by
    have ha : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [ha, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hb : 2 * C * 2 = 4 * C := by omega
    rw [hb]
  have hlt : 4 * C < k + 2 := by omega
  have hpos : 0 < k + 1 := Nat.succ_pos k
  have hmulLt : (4 * C) * (k + 1) < (k + 2) * (k + 1) := Nat.mul_lt_mul_of_pos_right hlt hpos
  rw [Nat.mul_comm (k + 2) (k + 1)] at hmulLt
  omega

end S8S10.ConcurrentIN4IN
