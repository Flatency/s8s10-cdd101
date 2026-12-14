import S8S10.NativeNoRootLambdaCopyCoverage

/-!
# Sprint 33 Track 33G — Parallel Self-Nested Argument β-Development (`argAway = false`),
# Schedule-Independent & Triple-Schedule `C3 C2 → C8` `O3` Agreement, and Concrete
# Self-Nested-In-Argument Whole-Net Upstream Witness

This module compiles directly against the read-only upstream `s8s10-bookkeeping` + `lamping`
`.olean`s (`S8S10.NativeNoRootLambdaCopyCoverage` and transitive modules) in Lean 4.24.0 and
strictly extends Sprint 32 Track 32G (`UnbalancedStackBetaCoverage`), Sprint 31 Track 31H
(`StackIndexedBetaCoverage`), Sprint 29 Track 29H (`KeyedCommBetaCoverage`), Sprint 28 Track 28I
(`NonVacuousLambdaCopyCoverage`), Sprint 27 Track 27D (`VacuousLambdaCopyCoverage`), and upstream
`S8S10.PortOrigin.NativeNoRootLambdaCopyCoverage.contract_iff`.

## Core Results

1. **Parts 0–4A — Complete Track 32G Symbolic `(popped, pushed)` `StackDelta` Foundation**:
   - Preserves the full stack-indexed binder environment (`FanStack`, `rawStackRead`, `stackRead`),
     exact Lamping scope-width simulation (`stackRead_reachable`), `ReadsRoot ↔ stackRead` bridges,
     100% 26-rule classification (`all_26_native_rules_classified`), unconditional stack-indexed
     `LAM × DUP-` (`step_stack_lambdaCopy`), `StackDelta` algebra (`DeltaRel`, `deltaDisjointOff_sound`,
     `deltaComp_sound`), delta-balanced scope upgrade (`stackRead_upgrade_delta_balanced`), and
     Track 32G unbalanced pop-across-binder self-nested β (`step_stack_unbalanced_self_nested_beta`).

2. **Part 3.9 — Parallel Self-Nested Argument β-Development (`argAway = false`)**:
   - **`checkStackArgSelfNestedBeta`**: relaxes Track 32G's `argAway` to `argAwayOrRedex`, allowing
     the argument `arg` of an active `LAM × APP` redex `(p, n)` to traverse `(.port n 2)` under a
     distinct fan stack, while tracking `allExp = argExp ∪ bodyExp`, loop-modified keys `cycleMod`,
     and seam-propagating ambient reachability (`lamReachStepDeltaArg`, `checkGammaSepArg`).
   - **Two-Stage Proof Architecture**:
     - Stage 1 (`stack_same_graph_transfer_arg_self_nested`): transfers `argHit` in the pre-step
       graph `g` from `(Γ, stApp)` to `(locals ++ Γ, stSubst)` across arbitrarily nested occurrences
       of `(p, n)` inside `arg`, keeping all binder instances separated via `OffShiftLocalRel` and
       `StackDelta` disjointness outside `allExp ∪ cycleMod`.
     - Stage 2 (`stack_body_substitute_delta_parallel` + **`stack_parallel_self_nested_beta_develop`**):
       uses strong induction on `fuel` to simultaneously develop the contracting redex `(p, n)` across
       BOTH `body` AND arbitrarily nested occurrences inside `arg`!
   - **`step_stack_arg_self_nested_beta`**: step-level `RefFire` soundness theorem.

3. **Part 4B — Unified Trace Coverage (`coveredArgSelfNested`), Strict Inclusion Chain
   (`Upstream ⊂ 27D ⊂ 28I ⊂ 29H ⊂ 31H ⊂ 32G ⊂ 33G`), & Drop-In
   `contract_iff_arg_self_nested_sharpening`**:
   - Proves `stepArgSelfNestedStackMode_of_32G`, **`coveredArgSelfNested_of_coveredUnbalancedStack`**,
     `hasRemainingUnbalancedStack_of_hasRemainingArgSelfNested`, `finite_prefix_argSelfNested`,
     `halt_argSelfNested`, `reads_join_argSelfNested`, `halts_agree_argSelfNested`, and
     **`contract_iff_arg_self_nested_sharpening`** strictly sharpening both upstream `contract_iff`
     and Track 32G's `contract_iff_unbalanced_stack_sharpening`!

4. **Part 5 — Concrete Live Upstream Whole-Net Witnesses**:
   - **`c3_c2_head_first_to_c8_full_halt_o3`** + **`c3_c2_copy_first_to_c8_full_halt_o3`** +
     **`c3_c2_schedule_independent_agreement`**: BOTH distinct 40-step schedules (head-first AND
     copy-first) on `C3 C2 → C8` reach genuine `O3` halts uniquely denoting `churchNumeral 8`!
   - **`arg_self_nested_beta_full_halt`**: 40-step beta-first `O3` halt on `C3 C2 → C8` whose
     Step 23 active redex `(42, 56)` hits `(.port 56 2)` inside its OWN argument (`hasArgSelfNestedBeta = true`),
     **strictly outside Track 32G (`hasRemainingUnbalancedStack32G = true`)** and **unconditionally
     covered by Track 33G (`coveredArgSelfNested = true`)**, uniquely denoting `churchNumeral 8`!
   - **`c3_c2_triple_schedule_agreement`**: ALL THREE pairwise distinct 40-step `O3` schedules on
     `C3 C2 → C8` (head-first, copy-first, and `argAway = false` beta-first) uniquely denote
     `churchNumeral 8`!
-/

namespace S8S10.PortOrigin.ArgSelfNestedBetaCoverage

open S8S10
open S8S10.Schedule (Trace Steps Terminal)
open S8S10.FanNativeWires (Regular Grid route)
open S8S10.PortOrigin.NativeOrdinaryComponentRead (classify native_view)
open S8S10.DemandTransparentRead (readAt view)
open S8S10.PortOrigin.RootComponentProjection (RawSocket Visible)
open S8S10.PortOrigin.NativeCopyReadTrace (beta lambdaCopy)
open S8S10.PortOrigin.NativeBalancedFanRead (action rawMove rawRead positions decode)
open S8S10.PortOrigin.NativeRetainedFanNames (labelKey record key)
open S8S10.PortOrigin.LampingReadbackConstruction (ForkKey fork nativeFan)
open S8S10.PortOrigin.LampingPublicCriterion (retained)
open S8S10.PortOrigin.ScopedReferenceReading (reading projects)
open S8S10.PortOrigin.NativeReferenceCoverage (keyedRead remainingScopes frontier)
open S8S10.PortOrigin.CompleteKeySpecification (Halt Contract)
open S8S10.PortOrigin.CompleteKeyReference (Reports reader)

/-! ============================================================================
    PART 0 — Stack-Indexed Binder Environment (`FanStack`, `rawStackRead`,
             `stackRead`), Exact Lamping Scope-Width Simulation, Bridges,
             Dynamic Scope Upgrade/Downgrade, `labelKey` Evolution & Wire Engine
    ============================================================================ -/

section StackEnvironment

/-- Finite fan-stack map associating each active producer key `K` with its bit stack `List Bool`. -/
abbrev FanStack (K : Type) := List (K × List Bool)

def lGet [DecidableEq K] (ls : FanStack K) (k : K) : List Bool :=
  match ls.lookup k with
  | some bs => bs
  | none => []

def lSet [DecidableEq K] (ls : FanStack K) (k : K) (bs : List Bool) : FanStack K :=
  let rest := ls.filter (fun p => p.1 != k)
  if bs.isEmpty then rest else (k, bs) :: rest

def lPush [DecidableEq K] (k : K) (b : Bool) (ls : FanStack K) : FanStack K :=
  lSet ls k (b :: lGet ls k)

def lPop [DecidableEq K] (k : K) (ls : FanStack K) : Option (Bool × FanStack K) :=
  match lGet ls k with
  | [] => none
  | b :: tl => some (b, lSet ls k tl)

def applyLocal [DecidableEq K] (ls : FanStack K) (st : FanStack K) : FanStack K :=
  let keys := ls.map Prod.fst ++ st.map Prod.fst
  keys.filterMap fun k =>
    let bs := lGet ls k ++ lGet st k
    if bs.isEmpty then none else some (k, bs)

/-- Semantic pointwise equality on finite `FanStack K` maps (independent of association-list order
    or duplicate entries). -/
def stackEq [DecidableEq K] (s₁ s₂ : FanStack K) : Bool :=
  s₁.all (fun p => lGet s₁ p.1 == lGet s₂ p.1) &&
  s₂.all (fun p => lGet s₁ p.1 == lGet s₂ p.1)

private theorem lookup_filter_ne [DecidableEq K] (ls : FanStack K) {k l : K} (hne : l ≠ k) :
    (ls.filter (fun p => p.1 != k)).lookup l = ls.lookup l := by
  induction ls with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, bs⟩
    by_cases hak : a = k
    · subst hak
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.lookup, beq_eq_false_iff_ne.mpr hne, ih]
    · simp only [List.filter_cons, bne_iff_ne.mpr hak, ↓reduceIte, List.lookup]
      by_cases hla : l = a
      · subst hla; simp
      · simp [beq_eq_false_iff_ne.mpr hla, ih]

private theorem lookup_filter_eq [DecidableEq K] (ls : FanStack K) (k : K) :
    (ls.filter (fun p => p.1 != k)).lookup k = none := by
  induction ls with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, bs⟩
    by_cases hak : a = k
    · subst hak; simp [ih]
    · simp only [List.filter_cons, bne_iff_ne.mpr hak, ↓reduceIte, List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm hak), ih]

theorem lGet_nil [DecidableEq K] (k : K) : lGet ([] : FanStack K) k = [] := rfl

theorem lGet_lSet [DecidableEq K] (ls : FanStack K) (k l : K) (bs : List Bool) :
    lGet (lSet ls k bs) l = if l = k then bs else lGet ls l := by
  unfold lGet lSet
  cases bs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    by_cases hlk : l = k
    · subst hlk; simp [lookup_filter_eq]
    · rw [lookup_filter_ne ls hlk]; simp [hlk]
  | cons b tl =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.lookup]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp only [beq_eq_false_iff_ne.mpr hlk, hlk, ↓reduceIte, lookup_filter_ne ls hlk]

theorem lGet_lPush [DecidableEq K] (ls : FanStack K) (k l : K) (b : Bool) :
    lGet (lPush k b ls) l = if l = k then b :: lGet ls k else lGet ls l := by
  unfold lPush; exact lGet_lSet ls k l (b :: lGet ls k)

theorem lPop_eq_some_iff [DecidableEq K] {ls ls' : FanStack K} {k : K} {b : Bool} :
    lPop k ls = some (b, ls') ↔ ∃ tail, lGet ls k = b :: tail ∧ ls' = lSet ls k tail := by
  unfold lPop
  cases h : lGet ls k with
  | nil => simp
  | cons b0 tl =>
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨tl, rfl, rfl⟩
    · rintro ⟨_, hEq, rfl⟩; cases hEq; exact ⟨rfl, rfl⟩

theorem lPop_eq_none_iff [DecidableEq K] {ls : FanStack K} {k : K} :
    lPop k ls = none ↔ lGet ls k = [] := by
  unfold lPop
  cases lGet ls k <;> simp

private theorem mem_of_lookup_some [DecidableEq K] {ls : FanStack K} {k : K} {bs : List Bool}
    (h : ls.lookup k = some bs) : (k, bs) ∈ ls := by
  induction ls with
  | nil => cases h
  | cons p tl ih =>
    rcases p with ⟨a, v⟩
    simp only [List.lookup] at h
    by_cases hka : k = a
    · subst hka; simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · simp only [beq_eq_false_iff_ne.mpr hka] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem lookup_filterMap_fn [DecidableEq K] (ks : List K) (f : K → List Bool) (k : K) :
    (ks.filterMap fun x => if (f x).isEmpty then none else some (x, f x)).lookup k =
      if k ∈ ks ∧ ¬ (f k).isEmpty then some (f k) else none := by
  induction ks with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filterMap_cons]
    cases hem : (f a).isEmpty with
    | true =>
      simp only [↓reduceIte, ih]
      by_cases hka : k = a
      · subst hka; simp [hem]
      · simp [hka]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.lookup]
      by_cases hka : k = a
      · subst hka; simp [hem]
      · simp only [beq_eq_false_iff_ne.mpr hka, ih, List.mem_cons, hka, false_or]

theorem lGet_applyLocal [DecidableEq K] (ls st : FanStack K) (k : K) :
    lGet (applyLocal ls st) k = lGet ls k ++ lGet st k := by
  unfold applyLocal
  change (match ((ls.map Prod.fst ++ st.map Prod.fst).filterMap fun x =>
      if (lGet ls x ++ lGet st x).isEmpty then none else some (x, lGet ls x ++ lGet st x)).lookup k with
    | some bs => bs | none => []) = lGet ls k ++ lGet st k
  rw [lookup_filterMap_fn]
  cases hem : (lGet ls k ++ lGet st k).isEmpty with
  | true =>
    have hNil : lGet ls k ++ lGet st k = [] := List.isEmpty_iff.mp hem
    simp [hNil]
  | false =>
    have hNe : lGet ls k ++ lGet st k ≠ [] := fun eq => by rw [eq] at hem; cases hem
    have hMem : k ∈ ls.map Prod.fst ++ st.map Prod.fst := by
      rw [List.mem_append, List.mem_map, List.mem_map]
      by_cases hls : lGet ls k = []
      · right
        have hst : lGet st k ≠ [] := by intro h; exact hNe (by simp [hls, h])
        cases hl : st.lookup k with
        | none => exact (hst (by simp [lGet, hl])).elim
        | some v => exact ⟨(k, v), mem_of_lookup_some hl, rfl⟩
      · left
        cases hl : ls.lookup k with
        | none => exact (hls (by simp [lGet, hl])).elim
        | some v => exact ⟨(k, v), mem_of_lookup_some hl, rfl⟩
    simp [hMem]

/-- Exact semantic characterization of `stackEq` with zero well-formedness invariants required! -/
theorem stackEq_iff [DecidableEq K] (s₁ s₂ : FanStack K) :
    stackEq s₁ s₂ = true ↔ ∀ k, lGet s₁ k = lGet s₂ k := by
  unfold stackEq
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩ k
    cases hl1 : s₁.lookup k with
    | some v => exact h1 (k, v) (mem_of_lookup_some hl1)
    | none =>
      cases hl2 : s₂.lookup k with
      | some v => exact h2 (k, v) (mem_of_lookup_some hl2)
      | none => simp [lGet, hl1, hl2]
  · intro hall
    exact ⟨fun p _ => hall p.1, fun p _ => hall p.1⟩

theorem stackEq_refl [DecidableEq K] (s : FanStack K) : stackEq s s = true :=
  (stackEq_iff s s).mpr (fun _ => rfl)

theorem stackEq_symm [DecidableEq K] {s₁ s₂ : FanStack K} (h : stackEq s₁ s₂ = true) :
    stackEq s₂ s₁ = true :=
  (stackEq_iff s₂ s₁).mpr (fun k => ((stackEq_iff s₁ s₂).mp h k).symm)

theorem stackEq_trans [DecidableEq K] {s₁ s₂ s₃ : FanStack K}
    (h1 : stackEq s₁ s₂ = true) (h2 : stackEq s₂ s₃ = true) : stackEq s₁ s₃ = true :=
  (stackEq_iff s₁ s₃).mpr (fun k => ((stackEq_iff s₁ s₂).mp h1 k).trans ((stackEq_iff s₂ s₃).mp h2 k))

theorem ne_append_right {u v tail : List Bool} (h : u ≠ v) : u ++ tail ≠ v ++ tail :=
  fun eq => h (List.append_cancel_right eq)

/-- Stack-indexed binder lookup: when `useStack n = true`, matches BOTH physical lambda node `n`
    AND exact pointwise fan stack `stackEq xst st = true`; when `useStack n = false`, coincides
    with Track 29H's flat `positions (env.map Prod.fst) n`. -/
def stackPositions [DecidableEq K] (useStack : Nat → Bool) (env : List (Nat × FanStack K))
    (n : Nat) (st : FanStack K) : List Nat :=
  if useStack n then
    env.zipIdx.filterMap fun ((x, xst), i) =>
      if x == n && stackEq xst st then some i else none
  else
    positions (env.map Prod.fst) n

/-- Single scanner step on raw net `g` using finite `FanStack K`. -/
def stackMove [DecidableEq K] (g : Net Tag) (keyFn : Nat → Tag → K)
    (e : Endpoint) (st : FanStack K) : Readback.View × FanStack K :=
  match Readback.mate g e with
  | some (.port n s) =>
    match Readback.label g n with
    | some .dupNeg =>
      if s == 1 then (.follow (.port n 0), lPush (keyFn n .dupNeg) false st)
      else if s == 2 then (.follow (.port n 0), lPush (keyFn n .dupNeg) true st)
      else (.stuck, st)
    | some .dupPos =>
      if s == 0 then
        match lPop (keyFn n .dupPos) st with
        | none => (.stuck, st)
        | some (b, st') => (.follow (.port n (if b then 2 else 1)), st')
      else (.stuck, st)
    | lab => (classify lab n s, st)
  | _ => (.stuck, st)

/-- Stack-indexed raw readback on net `g` with binder environment `List (Nat × FanStack K)`. -/
def rawStackRead [DecidableEq K] (useStack : Nat → Bool) (g : Net Tag) (keyFn : Nat → Tag → K) :
    Nat → List (Nat × FanStack K) → FanStack K → Endpoint → Option Term
  | 0, _, _, _ => none
  | fuel + 1, env, st, e =>
    let (v, next) := stackMove g keyFn e st
    match v with
    | .stuck => none
    | .binder n => match stackPositions useStack env n next with | [i] => some (.var i) | _ => none
    | .abstraction n => (rawStackRead useStack g keyFn fuel ((n, next) :: env) next (.port n 2)).map .lam
    | .application f a =>
      (rawStackRead useStack g keyFn fuel env next f).bind fun fn =>
        (rawStackRead useStack g keyFn fuel env next a).map (.app fn)
    | .follow p => rawStackRead useStack g keyFn fuel env next p

/-- Stack-indexed readback of `RefState` with explicit per-lambda selector `useStack`. -/
def stackReadWith (useStack : Nat → Bool) (r : RefState) (v : Term) : Prop :=
  ∃ fuel, rawStackRead useStack r.net (labelKey r) fuel [] [] (.pin 0) = some v

/-- Stack-indexed readback of `RefState` (`∃ useStack, stackReadWith useStack r v`). -/
def stackRead (r : RefState) (v : Term) : Prop :=
  ∃ useStack : Nat → Bool, stackReadWith useStack r v

private theorem rawStackRead_succ [DecidableEq K] (useStack : Nat → Bool) (g : Net Tag)
    (keyFn : Nat → Tag → K) (k : Nat) (env : List (Nat × FanStack K)) (st : FanStack K) (e : Endpoint) :
    rawStackRead useStack g keyFn (k + 1) env st e =
      let (v, next) := stackMove g keyFn e st
      match v with
      | .stuck => none
      | .binder n => match stackPositions useStack env n next with | [i] => some (.var i) | _ => none
      | .abstraction n => (rawStackRead useStack g keyFn k ((n, next) :: env) next (.port n 2)).map .lam
      | .application f a => (rawStackRead useStack g keyFn k env next f).bind fun fn =>
          (rawStackRead useStack g keyFn k env next a).map (.app fn)
      | .follow p => rawStackRead useStack g keyFn k env next p := rfl

theorem rawStackRead_mono [DecidableEq K] {useStack : Nat → Bool} {g : Net Tag}
    {keyFn : Nat → Tag → K} {k m : Nat} {env : List (Nat × FanStack K)} {st : FanStack K}
    {e : Endpoint} {v : Term}
    (hit : rawStackRead useStack g keyFn k env st e = some v) (hle : k ≤ m) :
    rawStackRead useStack g keyFn m env st e = some v := by
  induction k generalizing m env st e v with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hsm : k ≤ m := Nat.le_of_succ_le_succ hle
    rw [rawStackRead_succ] at hit ⊢
    dsimp only at hit ⊢
    cases hm : stackMove g keyFn e st with
    | mk layer next =>
      rw [hm] at hit; dsimp only at hit ⊢
      cases layer with
      | stuck => cases hit
      | binder n => exact hit
      | abstraction n =>
        dsimp only at hit ⊢
        obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
        rw [ih hB hsm]; rfl
      | application f a =>
        dsimp only at hit ⊢
        obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
        rw [ih hF hsm, ih hA hsm]; rfl
      | follow p => exact ih hit hsm

/-- Semantic invariance of `rawStackRead` under pointwise stack equality (`stackEq`) on both `st`
    and every binder frame in `env`. -/
private def EnvStackEq [DecidableEq K] (env₁ env₂ : List (Nat × FanStack K)) : Prop :=
  env₁.length = env₂.length ∧
  ∀ j : Nat, match env₁[j]?, env₂[j]? with
    | some (n₁, s₁), some (n₂, s₂) => n₁ = n₂ ∧ stackEq s₁ s₂ = true
    | none, none => True
    | _, _ => False

private theorem envStackEq_refl [DecidableEq K] (env : List (Nat × FanStack K)) :
    EnvStackEq env env := by
  refine ⟨rfl, fun j => ?_⟩
  cases env[j]? with
  | none => trivial
  | some p => exact ⟨rfl, stackEq_refl p.2⟩

private theorem envStackEq_cons [DecidableEq K] {env₁ env₂ : List (Nat × FanStack K)}
    {n : Nat} {s₁ s₂ : FanStack K}
    (hE : EnvStackEq env₁ env₂) (hS : stackEq s₁ s₂ = true) :
    EnvStackEq ((n, s₁) :: env₁) ((n, s₂) :: env₂) := by
  refine ⟨by simp [hE.1], fun j => ?_⟩
  cases j with
  | zero => exact ⟨rfl, hS⟩
  | succ j' => exact hE.2 j'

private theorem envStackEq_map_fst [DecidableEq K] {env₁ env₂ : List (Nat × FanStack K)}
    (hE : EnvStackEq env₁ env₂) : env₁.map Prod.fst = env₂.map Prod.fst := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map]
  have hj := hE.2 j
  cases h1 : env₁[j]? <;> cases h2 : env₂[j]? <;> simp_all

theorem mem_stackPositions [DecidableEq K] {useStack : Nat → Bool} {env : List (Nat × FanStack K)}
    {n : Nat} {st : FanStack K} {j : Nat} :
    j ∈ stackPositions useStack env n st ↔
      ∃ xst, env[j]? = some (n, xst) ∧ (useStack n = true → stackEq xst st = true) := by
  unfold stackPositions
  cases hu : useStack n with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, NativeBalancedFanRead.mem_positions,
      List.getElem?_map, Option.map_eq_some_iff, false_implies, and_true]
    constructor
    · rintro ⟨⟨x, xst⟩, hAt, rfl⟩; exact ⟨xst, hAt⟩
    · rintro ⟨xst, hAt⟩; exact ⟨(n, xst), hAt, rfl⟩
  | true =>
    simp only [↓reduceIte, List.mem_filterMap, true_implies]
    constructor
    · rintro ⟨⟨⟨x, xst⟩, i⟩, hIn, hCh⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hCh
      split at hCh <;> try contradiction
      cases Option.some.inj hCh
      rename_i hCond
      rcases hCond with ⟨rfl, hEq⟩
      exact ⟨xst, List.mk_mem_zipIdx_iff_getElem?.mp hIn, hEq⟩
    · rintro ⟨xst, hAt, hEq⟩
      exact ⟨((n, xst), j), List.mk_mem_zipIdx_iff_getElem?.mpr hAt, by simp [hEq]⟩

theorem stackPositions_nodup [DecidableEq K] (useStack : Nat → Bool) (env : List (Nat × FanStack K))
    (n : Nat) (st : FanStack K) : (stackPositions useStack env n st).Nodup := by
  unfold stackPositions
  cases useStack n with
  | false =>
    have sub : (positions (env.map Prod.fst) n).Sublist ((env.map Prod.fst).zipIdx.map Prod.snd) := by
      unfold positions
      generalize (env.map Prod.fst).zipIdx = pairs
      induction pairs with
      | nil => exact .slnil
      | cons p ps ih =>
        obtain ⟨x, i⟩ := p
        by_cases eq : x = n
        · simpa only [List.filterMap_cons, eq, if_pos rfl, List.map_cons] using List.Sublist.cons₂ i ih
        · simpa only [List.filterMap_cons, if_neg eq, List.map_cons] using List.Sublist.cons i ih
    exact (by simp [List.zipIdx_map_snd, List.nodup_range'] : ((env.map Prod.fst).zipIdx.map Prod.snd).Nodup).sublist sub
  | true =>
    have sub : (env.zipIdx.filterMap fun ((x, xst), i) => if x == n && stackEq xst st then some i else none).Sublist
        (env.zipIdx.map Prod.snd) := by
      generalize env.zipIdx = pairs
      induction pairs with
      | nil => exact .slnil
      | cons p ps ih =>
        obtain ⟨⟨x, xst⟩, i⟩ := p
        by_cases h : (x == n && stackEq xst st) = true
        · simpa only [List.filterMap_cons, h, ↓reduceIte, List.map_cons] using List.Sublist.cons₂ i ih
        · simpa only [List.filterMap_cons, h, ↓reduceIte, List.map_cons] using List.Sublist.cons i ih
    exact (by simp [List.zipIdx_map_snd, List.nodup_range'] : (env.zipIdx.map Prod.snd).Nodup).sublist sub

private theorem stackPositions_congr [DecidableEq K] (useStack : Nat → Bool)
    {env₁ env₂ : List (Nat × FanStack K)} {n : Nat} {st₁ st₂ : FanStack K}
    (hE : EnvStackEq env₁ env₂) (hS : stackEq st₁ st₂ = true) :
    stackPositions useStack env₁ n st₁ = stackPositions useStack env₂ n st₂ := by
  unfold stackPositions
  cases useStack n with
  | false => simp [envStackEq_map_fst hE]
  | true =>
    simp only [↓reduceIte]
    have hLen := hE.1
    have hEq : ∀ (k : Nat) (xs ys : List (Nat × FanStack K)),
        xs.length = ys.length →
        (∀ j : Nat, match xs[j]?, ys[j]? with
          | some (n₁, s₁), some (n₂, s₂) => n₁ = n₂ ∧ stackEq s₁ s₂ = true
          | none, none => True
          | _, _ => False) →
        (xs.zipIdx k).filterMap (fun ((x, xst), i) => if x == n && stackEq xst st₁ then some i else none) =
        (ys.zipIdx k).filterMap (fun ((x, xst), i) => if x == n && stackEq xst st₂ then some i else none) := by
      intro k xs
      induction xs generalizing k with
      | nil =>
        intro ys hl _; cases ys with | nil => rfl | cons _ _ => cases hl
      | cons a xs ih =>
        intro ys hl hall
        cases ys with
        | nil => cases hl
        | cons b ys =>
          rcases a with ⟨n₁, s₁⟩; rcases b with ⟨n₂, s₂⟩
          obtain ⟨rfl, hs12⟩ := hall 0
          have hTail := ih (k + 1) ys (Nat.succ.inj hl) (fun j => hall (j + 1))
          have hB : stackEq s₁ st₁ = stackEq s₂ st₂ := by
            cases h1 : stackEq s₁ st₁ with
            | true => exact (stackEq_trans (stackEq_symm hs12) (stackEq_trans h1 hS)).symm
            | false =>
              cases h2 : stackEq s₂ st₂ with
              | false => rfl
              | true =>
                have := stackEq_trans hs12 (stackEq_trans h2 (stackEq_symm hS))
                rw [this] at h1; cases h1
          simp only [List.zipIdx_cons, List.filterMap_cons, hB, hTail]
    exact hEq 0 env₁ env₂ hLen hE.2

theorem rawStackRead_congr [DecidableEq K] {useStack : Nat → Bool} {g : Net Tag}
    {keyFn : Nat → Tag → K} {fuel : Nat} {env₁ env₂ : List (Nat × FanStack K)}
    {st₁ st₂ : FanStack K} {e : Endpoint}
    (hE : EnvStackEq env₁ env₂) (hS : stackEq st₁ st₂ = true) :
    rawStackRead useStack g keyFn fuel env₁ st₁ e = rawStackRead useStack g keyFn fuel env₂ st₂ e := by
  induction fuel generalizing env₁ env₂ st₁ st₂ e with
  | zero => rfl
  | succ k ih =>
    rw [rawStackRead_succ, rawStackRead_succ]
    unfold stackMove
    cases hm : Readback.mate g e with
    | none => rfl
    | some ep =>
      cases ep with
      | pin _ => rfl
      | port n s =>
        cases hlab : Readback.label g n with
        | none =>
          simp only [hlab]
          rcases s with _ | _ | _ | _ <;> rfl
        | some tag =>
          simp only [hlab]
          cases tag with
          | dupNeg =>
            by_cases hs1 : s = 1
            · subst hs1; simp only [beq_self_eq_true, ↓reduceIte]
              apply ih hE
              rw [stackEq_iff]; intro l; rw [lGet_lPush, lGet_lPush]
              split <;> simp [(stackEq_iff _ _).mp hS]
            · by_cases hs2 : s = 2
              · subst hs2; simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                apply ih hE
                rw [stackEq_iff]; intro l; rw [lGet_lPush, lGet_lPush]
                split <;> simp [(stackEq_iff _ _).mp hS]
              · simp [beq_eq_false_iff_ne.mpr hs1, beq_eq_false_iff_ne.mpr hs2]
          | dupPos =>
            by_cases hs0 : s = 0
            · subst hs0; simp only [beq_self_eq_true, ↓reduceIte]
              have hEqK : lGet st₁ (keyFn n .dupPos) = lGet st₂ (keyFn n .dupPos) :=
                (stackEq_iff _ _).mp hS _
              unfold lPop
              rw [hEqK]
              cases hTop : lGet st₂ (keyFn n .dupPos) with
              | nil => rfl
              | cons b tl =>
                dsimp only
                apply ih hE
                rw [stackEq_iff]; intro l; rw [lGet_lSet, lGet_lSet]
                split <;> simp [(stackEq_iff _ _).mp hS]
            · simp [beq_eq_false_iff_ne.mpr hs0]
          | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> rfl
          | frc | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · exact ih hE hS
            · rcases s1 with _ | _
              · exact ih hE hS
              · rfl
          | lam =>
            rcases s with _ | s1
            · simp only [classify]
              exact congrArg (Option.map Term.lam) (ih (envStackEq_cons hE hS) hS)
            · rcases s1 with _ | _
              · simp only [classify, stackPositions_congr useStack hE hS]
              · rfl
          | app =>
            rcases s with _ | s1
            · rfl
            · rcases s1 with _ | s2
              · rfl
              · rcases s2 with _ | _
                · simp only [classify, ih hE hS]
                · rfl
          | lapp =>
            rcases s with _ | _
            · simp only [classify, ih hE hS]
            · rfl

private theorem stackMove_of_wire [DecidableEq K] {g : Net Tag} (reg : Regular g)
    (keyFn : Nat → Tag → K) {s : Endpoint} {i slot : Nat} {t : Tag}
    (w : g.HasWire s (.port i slot)) (m : (i, t) ∈ g.nodes) (st : FanStack K) :
    stackMove g keyFn s st =
      match t with
      | .dupNeg =>
        if slot == 1 then (.follow (.port i 0), lPush (keyFn i .dupNeg) false st)
        else if slot == 2 then (.follow (.port i 0), lPush (keyFn i .dupNeg) true st)
        else (.stuck, st)
      | .dupPos =>
        if slot == 0 then
          match lPop (keyFn i .dupPos) st with
          | none => (.stuck, st)
          | some (b, st') => (.follow (.port i (if b then 2 else 1)), st')
        else (.stuck, st)
      | _ => (classify (some t) i slot, st) := by
  simp only [stackMove, ReadbackSockets.mate_of_wire reg w, ReadbackSockets.label_of_mem reg m]
  cases t <;> rfl

/-! ### 0.1 Conservative Strict Extension of Track 29H (`stackRead_of_keyedRead`) -/

theorem rawStackRead_of_rawRead [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    {fuel : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {e : Endpoint} {v : Term}
    (hit : rawRead g keyFn fuel (env.map Prod.fst) (lGet st) e = some v) :
    rawStackRead (fun _ => false) g keyFn fuel env st e = some v := by
  induction fuel generalizing env st e v with
  | zero => cases hit
  | succ k ih =>
    rw [rawStackRead_succ]
    change (let (v0, next) := rawMove g keyFn e (lGet st)
      match v0 with
      | .stuck => none
      | .binder n => match positions (env.map Prod.fst) n with | [i] => some (.var i) | _ => none
      | .abstraction n => (rawRead g keyFn k (n :: env.map Prod.fst) next (.port n 2)).map .lam
      | .application f a => (rawRead g keyFn k (env.map Prod.fst) next f).bind fun fn =>
          (rawRead g keyFn k (env.map Prod.fst) next a).map (.app fn)
      | .follow p => rawRead g keyFn k (env.map Prod.fst) next p) = some v at hit
    unfold rawMove at hit
    unfold stackMove
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port n s =>
        simp only [hm] at hit ⊢
        cases hlab : Readback.label g n with
        | none =>
          simp only [hlab, Option.map_none] at hit ⊢
          rcases s with _ | _ | _ | _ <;> simp [action, classify] at hit
        | some tag =>
          simp only [hlab, Option.map_some] at hit ⊢
          cases tag with
          | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> simp [action, classify] at hit
          | frc | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · simp only [action, classify] at hit ⊢; exact ih hit
            · rcases s1 with _ | _
              · simp only [action, classify] at hit ⊢; exact ih hit
              · simp [action, classify] at hit
          | lam =>
            rcases s with _ | s1
            · simp only [action, classify] at hit ⊢
              obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hit
              rw [ih (env := (n, st) :: env) hb]; rfl
            · rcases s1 with _ | _
              · simp only [action, classify, stackPositions] at hit ⊢; exact hit
              · simp [action, classify] at hit
          | app =>
            rcases s with _ | s1
            · simp [action, classify] at hit
            · rcases s1 with _ | s2
              · simp [action, classify] at hit
              · rcases s2 with _ | _
                · simp only [action, classify] at hit ⊢
                  obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                  rw [ih hF, ih hA]; rfl
                · simp [action, classify] at hit
          | lapp =>
            rcases s with _ | _
            · simp only [action, classify] at hit ⊢
              obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
              rw [ih hF, ih hA]; rfl
            · simp [action, classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp [action, classify] at hit
            · rcases s1 with _ | s2
              · simp only [action] at hit
                simp only [beq_self_eq_true, ↓reduceIte]
                have hPush : FanContext.push (keyFn n .dupNeg) false (lGet st) =
                    lGet (lPush (keyFn n .dupNeg) false st) := by
                  funext l; by_cases h : l = keyFn n .dupNeg <;> simp [FanContext.push, lGet_lPush, h]
                rw [hPush] at hit; exact ih hit
              · rcases s2 with _ | _
                · simp only [action] at hit
                  simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                  have hPush : FanContext.push (keyFn n .dupNeg) true (lGet st) =
                      lGet (lPush (keyFn n .dupNeg) true st) := by
                    funext l; by_cases h : l = keyFn n .dupNeg <;> simp [FanContext.push, lGet_lPush, h]
                  rw [hPush] at hit; exact ih hit
                · simp [action, classify] at hit
          | dupPos =>
            rcases s with _ | _
            · simp only [action] at hit
              simp only [beq_self_eq_true, ↓reduceIte, lPop]
              cases hTop : lGet st (keyFn n .dupPos) with
              | nil => simp [hTop] at hit
              | cons b tl =>
                simp only [hTop] at hit ⊢
                have hSet : (fun l => if l = keyFn n .dupPos then tl else lGet st l) =
                    lGet (lSet st (keyFn n .dupPos) tl) := by
                  funext l; simp [lGet_lSet]
                change rawRead g keyFn k (env.map Prod.fst)
                    (fun l => if l = keyFn n .dupPos then tl else lGet st l)
                    (.port n (if b then 2 else 1)) = some v at hit
                rw [hSet] at hit; exact ih hit
            · simp [action, classify] at hit

/-- **Conservative Strict Extension of Track 29H (`stackRead_of_keyedRead`)**:
    Every `keyedRead r v` implies `stackReadWith (fun _ => false) r v` and hence `stackRead r v`. -/
theorem stackRead_of_keyedRead {r : RefState} {v : Term} (hk : keyedRead r v) :
    stackReadWith (fun _ => false) r v := by
  obtain ⟨fuel, hit⟩ := hk
  exact ⟨fuel, rawStackRead_of_rawRead (env := []) (st := []) hit⟩

theorem stackRead_of_stackReadWith {useStack : Nat → Bool} {r : RefState} {v : Term}
    (h : stackReadWith useStack r v) : stackRead r v :=
  ⟨useStack, h⟩

/-! ### 0.2 Exact Lamping Scope-Width Simulation (`stackRead_reachable`) -/

section LampingScopeSimulation

open Lamping Lamping.AG Lamping.AG.Readback
open LampingReadbackConstruction (Component)
open NativeOrdinaryComponentRead (socket FrameData extend_frames)
open NativeTerminalSemanticCorrespondence (withScopes)
open NativeTerminalScopeBound (fanWidth)

private def compKeys (c : Component K) : List (Option K) :=
  c.rows.map (fun r => r.label.map Prod.snd)

private theorem compLevel_eq [DecidableEq K] (c : Component K) (k : K) :
    NativeBalancedFanRead.level c k = (compKeys c).idxOf (some k) := rfl

private theorem at_index_comp {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α} (mem : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y; simp
    · have tail := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      simpa [List.idxOf_cons, beq_eq_false_iff_ne.mpr eq] using ih tail

private theorem same_compLevel [DecidableEq K] {c : Component K} {k l : K}
    (left : some k ∈ compKeys c) (right : some l ∈ compKeys c)
    (eq : NativeBalancedFanRead.level c k = NativeBalancedFanRead.level c l) : k = l := by
  have one := at_index_comp left
  have two := at_index_comp right
  change (compKeys c)[NativeBalancedFanRead.level c k]? = _ at one
  change (compKeys c)[NativeBalancedFanRead.level c l]? = _ at two
  rw [eq] at one
  exact Option.some.inj (Option.some.inj (one.symm.trans two))

private theorem word_empty_inj {u v : List Bool}
    (h : NativeBalancedFanRead.word .empty u = NativeBalancedFanRead.word .empty v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b _ => cases b <;> cases h
  | cons b u ih =>
    cases v with
    | nil => cases b <;> cases h
    | cons c v =>
      cases b <;> cases c <;> simp only [NativeBalancedFanRead.word] at h
      · exact congrArg (false :: ·) (ih (Level.o.inj h))
      · cases h
      · cases h
      · exact congrArg (true :: ·) (ih (Level.star.inj h))

private def compFanKey [DecidableEq K] (c : Component K) (ok : c.checked = true) (k : K) : Prop :=
  ∃ n : c.Node, ((c.asNet ok).label n).sort = .op .fan ∧
    c.rows[n.val].label.map Prod.snd = some k

private theorem compFanKey_mem [DecidableEq K] {c : Component K} {ok : c.checked = true} {k : K}
    (h : compFanKey c ok k) : some k ∈ compKeys c := by
  obtain ⟨n, _, hLab⟩ := h
  exact List.mem_map.mpr ⟨c.rows[n.val], List.getElem_mem n.val.isLt, hLab⟩

private theorem fanWidth_gt_of_fan [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (n : c.Node) (hSort : ((c.asNet ok).label n).sort = .op .fan) :
    ((c.asNet ok).label n).index < fanWidth (c.asNet ok) := by
  have bound : ∀ (xs : List Nat) (i : Nat), i ∈ xs → i ≤ xs.foldr max 0 := by
    intro xs i hi
    induction xs with
    | nil => cases hi
    | cons x xs ih =>
      rcases List.mem_cons.mp hi with rfl | tl
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih tl) (Nat.le_max_right ..)
  have hLe : ((c.asNet ok).label n).index + 1 ≤ fanWidth (c.asNet ok) := by
    apply bound
    exact List.mem_map.mpr ⟨n, Lamping.Graph.FiniteNames.complete _, by simp [hSort]⟩
  omega

private theorem compFanKey_lt_fanWidth [DecidableEq K] {c : Component K} {ok : c.checked = true} {k : K}
    (h : compFanKey c ok k) : NativeBalancedFanRead.level c k < fanWidth (c.asNet ok) := by
  obtain ⟨n, hSort, hLab⟩ := h
  have hIdx : ((c.asNet ok).label n).index = NativeBalancedFanRead.level c k := by
    have hSort' : Component.kind (Component.tag c.rows[n.val.val]) = .op .fan := hSort
    have hLab' : c.rows[n.val.val].label.map Prod.snd = some k := hLab
    change (if Component.kind (Component.tag c.rows[n.val.val]) = .op .fan then
      (compKeys c).idxOf (c.rows[n.val.val].label.map Prod.snd) else 0) = _
    simp only [hSort', ↓reduceIte, hLab', compLevel_eq]
  rw [← hIdx]
  exact fanWidth_gt_of_fan c ok n hSort

private def StrongCoherent [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (st : FanStack K) (data : ContextData) : Prop :=
  (∀ k, compFanKey c ok k → data.get (NativeBalancedFanRead.level c k) = NativeBalancedFanRead.word .empty (lGet st k)) ∧
  (∀ k, ¬ compFanKey c ok k → lGet st k = []) ∧
  (∀ j, (∀ k, compFanKey c ok k → NativeBalancedFanRead.level c k ≠ j) → data.get j = .empty)

private theorem put_at_data (a : ContextData) (i j : Nat) (x : Level) :
    (a.put i x).get j = if j = i then x else a.get j := by
  rw [← ContextData.denote_get, ContextData.denote_put]
  by_cases low : j < i
  · simp [Context.replace_low _ _ low, Nat.ne_of_lt low]
  · by_cases eq : j = i
    · subst j; simp [Context.replace]
    · have diff : j - i = (j - i - 1) + 1 := by omega
      rw [Context.replace_high _ _ (by omega), diff, Context.cons_succ]
      simp only [Context.tail, if_neg eq, show i + 1 + (j - i - 1) = j by omega, ContextData.denote_get]

private theorem strongCoherent_nil [DecidableEq K] (c : Component K) (ok : c.checked = true) :
    StrongCoherent c ok [] [] :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem strongCoherent_set [DecidableEq K] {c : Component K} {ok : c.checked = true}
    {st : FanStack K} {data : ContextData} {k : K}
    (h : StrongCoherent c ok st data) (hk : compFanKey c ok k) (bs : List Bool) :
    StrongCoherent c ok (lSet st k bs)
      (data.put (NativeBalancedFanRead.level c k) (NativeBalancedFanRead.word .empty bs)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    rw [put_at_data, lGet_lSet]
    by_cases eq : l = k
    · subst l; simp
    · have diff : NativeBalancedFanRead.level c l ≠ NativeBalancedFanRead.level c k :=
        fun same => eq (same_compLevel (compFanKey_mem hl) (compFanKey_mem hk) same)
      rw [if_neg diff, if_neg eq, h.1 l hl]
  · intro l hnl
    rw [lGet_lSet]
    have ne : l ≠ k := fun eq => hnl (eq ▸ hk)
    rw [if_neg ne]; exact h.2.1 l hnl
  · intro j hj
    rw [put_at_data, if_neg (Ne.symm (hj k hk))]
    exact h.2.2 j hj

private theorem shellEqual_iff_stackEq [DecidableEq K] {c : Component K} {ok : c.checked = true}
    {s₁ s₂ : FanStack K} {d₁ d₂ : ContextData}
    (h1 : StrongCoherent c ok s₁ d₁) (h2 : StrongCoherent c ok s₂ d₂) :
    shellEqual (fanWidth (c.asNet ok)) d₁ d₂ = true ↔ stackEq s₁ s₂ = true := by
  unfold shellEqual
  rw [List.all_eq_true, stackEq_iff]
  constructor
  · intro hAll k
    by_cases hk : compFanKey c ok k
    · have hLt := compFanKey_lt_fanWidth hk
      have hEq := decide_eq_true_eq.mp (hAll (NativeBalancedFanRead.level c k) (List.mem_range.mpr hLt))
      rw [h1.1 k hk, h2.1 k hk] at hEq
      exact word_empty_inj hEq
    · rw [h1.2.1 k hk, h2.2.1 k hk]
  · intro hEq j hj
    rw [decide_eq_true_eq]
    by_cases hex : ∃ k, compFanKey c ok k ∧ NativeBalancedFanRead.level c k = j
    · obtain ⟨k, hk, rfl⟩ := hex
      rw [h1.1 k hk, h2.1 k hk, hEq k]
    · rw [h1.2.2 j (fun k hk eq => hex ⟨k, hk, eq⟩), h2.2.2 j (fun k hk eq => hex ⟨k, hk, eq⟩)]

private theorem executeControl_lam_none (i : Nat) (port : Port (.op .lam)) (a : ContextData) :
    executeControl i (.op .lam) port a = none := by
  rcases port with ⟨⟩ | b
  · rfl
  · cases b <;> rfl

private theorem executeControl_eq_of_lam (i j : Nat) {k : Kind} (port : Port k) (a : ContextData)
    (h : k = .op .lam) : executeControl i k port a = executeControl j k port a := by
  subst h; rw [executeControl_lam_none, executeControl_lam_none]

private theorem scanOne_withScopes_next {N B W : Type} [Lamping.Graph.FiniteNames N]
    [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {g0 : Lamping.Graph.Net AG.signature N B W} {w : N → Nat} {e next : AG.Endpoint g0} {a out : ContextData}
    (h : scanOne g0 e a = .next next out) :
    scanOne (withScopes g0 w) e a = .next next out := by
  unfold scanOne at h ⊢
  have hW : (withScopes g0 w).wire e = g0.wire e := rfl
  rw [hW]
  cases hw : g0.wire e with
  | inr target =>
    rw [hw] at h
    cases target with
    | inl _ => cases h
    | inr vd => cases h; rfl
  | inl p =>
    rcases p with ⟨n, port⟩
    rw [hw] at h
    dsimp only at h ⊢
    cases hpk : portKind (g0.label n).sort port with
    | some _ => rw [hpk] at h; cases h
    | none =>
      rw [hpk] at h
      have hpkW : portKind ((withScopes g0 w).label n).sort port = none := hpk
      rw [hpkW]
      dsimp only at h ⊢
      have hExecEq : executeControl ((withScopes g0 w).label n).index (g0.label n).sort port a =
          executeControl (g0.label n).index (g0.label n).sort port a := by
        by_cases hLam : (g0.label n).sort = .op .lam
        · exact executeControl_eq_of_lam _ _ port a hLam
        · have hIdx : ((withScopes g0 w).label n).index = (g0.label n).index := by
            simp [withScopes, hLam]
          rw [hIdx]
      have hExecEq' : executeControl ((withScopes g0 w).label n).index ((withScopes g0 w).label n).sort port a =
          executeControl (g0.label n).index (g0.label n).sort port a := hExecEq
      rw [hExecEq']
      cases hEx : executeControl (g0.label n).index (g0.label n).sort port a with
      | none => rw [hEx] at h; cases h
      | some pr => rw [hEx] at h; cases h; rfl

private theorem scanOne_withScopes_terminal {N B W : Type} [Lamping.Graph.FiniteNames N]
    [Lamping.Graph.FiniteNames B] [Lamping.Graph.FiniteNames W]
    {g0 : Lamping.Graph.Net AG.signature N B W} {w : N → Nat} {e : AG.Endpoint g0}
    {arr : Σ n : N, Port (g0.label n).sort} {role : AccessKind} {a out : ContextData}
    (h : scanOne g0 e a = .terminal arr role out) :
    scanOne (withScopes g0 w) e a = .terminal arr role out := by
  unfold scanOne at h ⊢
  have hW : (withScopes g0 w).wire e = g0.wire e := rfl
  rw [hW]
  cases hw : g0.wire e with
  | inr target => rw [hw] at h; cases target <;> cases h
  | inl p =>
    rcases p with ⟨n, port⟩
    rw [hw] at h
    dsimp only at h ⊢
    cases hpk : portKind (g0.label n).sort port with
    | some r =>
      rw [hpk] at h
      have hpkW : portKind ((withScopes g0 w).label n).sort port = some r := hpk
      rw [hpkW]
      cases h; rfl
    | none =>
      rw [hpk] at h
      cases hExec : executeControl (g0.label n).index (g0.label n).sort port a with
      | none => rw [hExec] at h; cases h
      | some pair => rw [hExec] at h; cases h

private def compStackMove [DecidableEq K] (c : Component K) (e : S8S10.Endpoint) (st : FanStack K) :
    S8S10.Readback.View × FanStack K :=
  match c.neighbor e with
  | some (.port n s) =>
    match c.rows[n]?.bind (·.label) with
    | some (.dupNeg, k) =>
      if s == 1 then (.follow (.port n 0), lPush k false st)
      else if s == 2 then (.follow (.port n 0), lPush k true st)
      else (.stuck, st)
    | some (.dupPos, k) =>
      if s == 0 then
        match lPop k st with
        | none => (.stuck, st)
        | some (b, st') => (.follow (.port n (if b then 2 else 1)), st')
      else (.stuck, st)
    | lab => (classify (lab.map Prod.fst) n s, st)
  | _ => (.stuck, st)

private def compStackRead [DecidableEq K] (useStack : Nat → Bool) (c : Component K) :
    Nat → List (Nat × FanStack K) → FanStack K → S8S10.Endpoint → Option Term
  | 0, _, _, _ => none
  | fuel + 1, env, st, e =>
    let (v, next) := compStackMove c e st
    match v with
    | .stuck => none
    | .binder n => match stackPositions useStack env n next with | [i] => some (.var i) | _ => none
    | .abstraction n => (compStackRead useStack c fuel ((n, next) :: env) next (.port n 2)).map .lam
    | .application f a =>
      (compStackRead useStack c fuel env next f).bind fun fn =>
        (compStackRead useStack c fuel env next a).map (.app fn)
    | .follow p => compStackRead useStack c fuel env next p

private theorem rawStackRead_eq_compStackRead [DecidableEq K] {g : Net Tag} {pol : Polarity}
    (wf : g.WellFormed nativeSignature [pol]) (useStack : Nat → Bool)
    (keyFn : Nat → Tag → K) (fuel : Nat) (env : List (Nat × FanStack K))
    (st : FanStack K) {e : S8S10.Endpoint} (vis : Visible g e) :
    compStackRead (fun m => ((RootComponentProjection.names g)[m]?.map useStack).getD false)
      (RootComponentProjection.part g keyFn) fuel
      (env.map fun (x, xst) => (RootComponentProjection.index (RootComponentProjection.names g) x, xst))
      st (renameEndpoint (RootComponentProjection.index (RootComponentProjection.names g)) e) =
      rawStackRead useStack g keyFn fuel env st e := by
  let idx := RootComponentProjection.index (RootComponentProjection.names g)
  let u' : Nat → Bool := fun m => ((RootComponentProjection.names g)[m]?.map useStack).getD false
  induction fuel generalizing env st e with
  | zero => rfl
  | succ k ih =>
    rw [rawStackRead_succ]
    unfold compStackRead compStackMove stackMove
    rw [RootComponentProjection.neighbor wf keyFn vis]
    cases hm : Readback.mate g e with
    | none => simp only [Option.map_none]
    | some ep =>
      cases ep with
      | pin _ => simp only [Option.map_some, renameEndpoint]
      | port n s =>
        obtain ⟨hIn, hLe⟩ := RootComponentProjection.target_visible wf vis hm
        simp only [Option.map_some, renameEndpoint,
          RootComponentProjection.row_at keyFn hIn, Option.bind_some,
          RootComponentProjection.row, RootComponentProjection.label_mark]
        cases hlab : Readback.label g n with
        | none =>
          simp only [Option.map_none]
          rcases s with _ | _ | _ | _ <;> rfl
        | some tag =>
          simp only [Option.map_some]
          cases tag with
          | dupNeg =>
            by_cases hs1 : s = 1
            · subst hs1; simp only [beq_self_eq_true, ↓reduceIte]
              exact ih env _ (e := .port n 0) ⟨hIn, by decide⟩
            · by_cases hs2 : s = 2
              · subst hs2; simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                exact ih env _ (e := .port n 0) ⟨hIn, by decide⟩
              · simp [beq_eq_false_iff_ne.mpr hs1, beq_eq_false_iff_ne.mpr hs2]
          | dupPos =>
            by_cases hs0 : s = 0
            · subst hs0; simp only [beq_self_eq_true, ↓reduceIte]
              cases lPop (keyFn n .dupPos) st with
              | none => rfl
              | some pair =>
                rcases pair with ⟨b, st'⟩
                dsimp only
                exact ih env st' (e := .port n (if b then 2 else 1)) ⟨hIn, by cases b <;> decide⟩
            · simp [beq_eq_false_iff_ne.mpr hs0]
          | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> rfl
          | frc | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · exact ih env st (e := .port n 1) ⟨hIn, by decide⟩
            · rcases s1 with _ | _
              · exact ih env st (e := .port n 0) ⟨hIn, by decide⟩
              · rfl
          | lam =>
            rcases s with _ | s1
            · simp only [classify]
              exact congrArg (Option.map Term.lam) (ih ((n, st) :: env) st (e := .port n 2) ⟨hIn, by decide⟩)
            · rcases s1 with _ | _
              · simp only [Option.map_some, classify]
                have hU : ∀ x, x ∈ RootComponentProjection.names g → u' (idx x) = useStack x := by
                  intro x hx
                  have hAt : (RootComponentProjection.names g)[idx x]? = some x :=
                    RootComponentProjection.row_name hx
                  simp [u', hAt]
                have hPosEq : stackPositions u'
                    (env.map fun (x, xst) => (idx x, xst)) (idx n) st =
                    stackPositions useStack env n st := by
                  unfold stackPositions
                  rw [hU n hIn]
                  have hinj := RootComponentProjection.index_injective (RootComponentProjection.names g)
                  cases useStack n with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, positions, List.map_map,
                      Function.comp_def, List.zipIdx_map, List.filterMap_map]
                    apply congrArg (fun f => env.zipIdx.filterMap f)
                    funext ⟨⟨x, xst⟩, i⟩
                    change (if idx x = idx n then some i else none) = (if x = n then some i else none)
                    by_cases h : x = n
                    · subst h; simp
                    · have h2 : idx x ≠ idx n := fun eq => h (hinj eq)
                      simp [h, h2]
                  | true =>
                    simp only [↓reduceIte, List.zipIdx_map, List.filterMap_map]
                    apply congrArg (fun f => env.zipIdx.filterMap f)
                    funext ⟨⟨x, xst⟩, i⟩
                    change (if (idx x == idx n && stackEq xst st) = true then some i else none) =
                      (if (x == n && stackEq xst st) = true then some i else none)
                    have hEq : (idx x == idx n) = (x == n) := by
                      by_cases h : x = n
                      · subst h; simp
                      · have h2 : idx x ≠ idx n := fun eq => h (hinj eq)
                        simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]
                    rw [hEq]
                change (match stackPositions u' (env.map fun (x, xst) => (idx x, xst)) (idx n) st with
                  | [i] => some (Term.var i) | _ => none) = _
                rw [hPosEq]
              · rfl
          | app =>
            rcases s with _ | s1
            · rfl
            · rcases s1 with _ | s2
              · rfl
              · rcases s2 with _ | _
                · simp only [Option.map_some, classify]
                  have h0 := ih env st (e := .port n 0) ⟨hIn, by decide⟩
                  have h1 := ih env st (e := .port n 1) ⟨hIn, by decide⟩
                  dsimp only [renameEndpoint] at h0 h1
                  rw [h0, h1]
                · rfl
          | lapp =>
            rcases s with _ | _
            · simp only [Option.map_some, classify]
              have h2 := ih env st (e := .port n 2) ⟨hIn, by decide⟩
              have h1 := ih env st (e := .port n 1) ⟨hIn, by decide⟩
              dsimp only [renameEndpoint] at h2 h1
              rw [h2, h1]
            · rfl

private inductive ScopedEffect [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (e : c.End) (a : ContextData) (st : FanStack K) : S8S10.Readback.View × FanStack K → Prop where
  | stuck : ScopedEffect c ok e a st (.stuck, st)
  | syntaxCell {v} (old : NativeOrdinaryComponentRead.Instruction c ok e a v)
      (syntaxOnly : ∀ p, v ≠ .follow p) :
      ScopedEffect c ok e a st (v, st)
  | hop (next : c.End) (out : ContextData) (state : FanStack K)
      (run : scanOne (c.asNet ok) e a = .next next out) (valid : StrongCoherent c ok state out) :
      ScopedEffect c ok e a st (.follow (c.physical next), state)

private theorem label_at_comp [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (i : Fin c.rows.length) :
    ∃ key, c.rows[i].label = some (Component.tag c.rows[i], key) := by
  obtain ⟨⟨tag, key⟩, lab⟩ := Option.isSome_iff_exists.mp
    ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1) _ (List.getElem_mem i.isLt))
  change c.rows[i].label = some (tag, key) at lab
  exact ⟨key, by simp only [Component.tag, lab, Option.map_some, Option.getD_some]⟩

private theorem scoped_effect [DecidableEq K] (c : Component K) (ok : c.checked = true)
    (e : c.End) (a : ContextData) (st : FanStack K) (valid : StrongCoherent c ok st a) :
    ScopedEffect c ok e a st (compStackMove c (c.physical e) st) := by
  unfold compStackMove
  rw [c.physical_wire ok e]
  cases arrived : (c.asNet ok).wire e with
  | inr target =>
    cases target with
    | inl b => cases b; exact .stuck
    | inr z =>
      obtain ⟨v, b⟩ := z
      obtain ⟨key, lab⟩ := label_at_comp c ok v.val
      change ScopedEffect c ok e a st (match c.rows[v.val.val]?.bind (·.label) with
        | some (.dupNeg, k) => _
        | some (.dupPos, k) => _
        | lab => (classify (lab.map Prod.fst) v.val.val (if b then 1 else 0), st))
      rw [List.getElem?_eq_getElem v.val.isLt, Option.bind_some]
      have lab' : c.rows[v.val.val].label = some (Component.tag c.rows[v.val], key) := lab
      rw [lab']
      have hDem : Component.demand (Component.tag c.rows[v.val]) = true := v.property
      cases ht : Component.tag c.rows[v.val] <;> rw [ht] at hDem <;> try cases hDem
      all_goals
        cases b
        · exact ScopedEffect.hop (c := c) (ok := ok) (e := e) (a := a) (st := st)
            (.inr (.inr (v, true))) a st (by simp only [scanOne, arrived]; rfl) valid
        · exact ScopedEffect.hop (c := c) (ok := ok) (e := e) (a := a) (st := st)
            (.inr (.inr (v, false))) a st (by simp only [scanOne, arrived]; rfl) valid
  | inl endpoint =>
    obtain ⟨n, p⟩ := endpoint
    obtain ⟨key, lab⟩ := label_at_comp c ok n.val
    change ScopedEffect c ok e a st (match c.rows[n.val.val]?.bind (·.label) with
      | some (.dupNeg, k) => _
      | some (.dupPos, k) => _
      | lab => (classify (lab.map Prod.fst) n.val.val (Component.slot (Component.tag c.rows[n.val]) p), st))
    rw [List.getElem?_eq_getElem n.val.isLt, Option.bind_some]
    have lab' : c.rows[n.val.val].label = some (Component.tag c.rows[n.val], key) := lab
    rw [lab']
    have regular : Component.demand (Component.tag c.rows[n.val]) = false := n.property
    have zeroLam : Component.tag c.rows[n.val] = .lam → ((c.asNet ok).label n).index = 0 := fun lam => by
      change (if Component.kind (Component.tag c.rows[n.val]) = .op .fan then _ else 0) = 0
      rw [lam]; rfl
    have hNodeEff : ∀ (tag : Tag) (hSort : ((c.asNet ok).label n).sort = Component.kind tag)
        (hReg : Component.demand tag = false) (hZero : tag = .lam → ((c.asNet ok).label n).index = 0)
        (hCoords : ∀ q : Port (Component.kind tag), c.physical (socket c ok n hSort q) = .port n.val.val (Component.slot tag q))
        (hFanIdx : (tag = .dupNeg ∨ tag = .dupPos) →
          compFanKey c ok key ∧ ((c.asNet ok).label n).index = NativeBalancedFanRead.level c key)
        (q : Port (Component.kind tag)) (hWire : (c.asNet ok).wire e = socket c ok n hSort q),
        ScopedEffect c ok e a st (match some (tag, key) with
          | some (.dupNeg, k) =>
            if Component.slot tag q == 1 then (.follow (.port n.val.val 0), lPush k false st)
            else if Component.slot tag q == 2 then (.follow (.port n.val.val 0), lPush k true st)
            else (.stuck, st)
          | some (.dupPos, k) =>
            if Component.slot tag q == 0 then
              match lPop k st with
              | none => (.stuck, st)
              | some (b, st') => (.follow (.port n.val.val (if b then 2 else 1)), st')
            else (.stuck, st)
          | lab => (classify (lab.map Prod.fst) n.val.val (Component.slot tag q), st)) := by
      intro tag hSort hReg hZero hCoords hFanIdx q hWire
      have nat := NativeOrdinaryComponentRead.node_instruction c ok e a n tag hSort hReg hZero hCoords q hWire
      have crs := NativeOrdinaryComponentRead.scan_node c ok e a n _ hSort q hWire
      cases tag with
      | frc | nfrcPos | nfrcNeg => cases hReg
      | eraPos | eraNeg => exact .stuck
      | lam | app | lapp =>
        apply ScopedEffect.syntaxCell nat
        rcases q with ⟨⟩ | b
        · intro _ no; cases no
        · cases b <;> intro _ no <;> cases no
      | dupNeg =>
        obtain ⟨hFK, hIdx⟩ := hFanIdx (.inl rfl)
        rw [hIdx] at crs
        rcases q with ⟨⟩ | b
        · exact .stuck
        · have step : scanOne (c.asNet ok) e a =
              .next (socket c ok n hSort (.inl ()))
                (a.put (NativeBalancedFanRead.level c key) (NativeBalancedFanRead.word .empty (b :: lGet st key))) := by
            rw [crs]
            cases b <;> simp only [Component.kind, portKind, executeControl, valid.1 key hFK, NativeBalancedFanRead.word]
          have hop := ScopedEffect.hop (c := c) (ok := ok) (e := e) (a := a) (st := st)
            (socket c ok n hSort (.inl ())) _ (lPush key b st) step
            (strongCoherent_set valid hFK (b :: lGet st key))
          rw [hCoords (.inl ())] at hop
          cases b <;> exact hop
      | dupPos =>
        obtain ⟨hFK, hIdx⟩ := hFanIdx (.inr rfl)
        rw [hIdx] at crs
        rcases q with ⟨⟩ | b
        · cases hTop : lGet st key with
          | nil =>
            simpa [Component.slot, Component.kind, portNumber, lPop, hTop] using
              (ScopedEffect.stuck (c := c) (ok := ok) (e := e) (a := a) (st := st))
          | cons b tail =>
            have step : scanOne (c.asNet ok) e a =
                .next (socket c ok n hSort (.inr b))
                  (a.put (NativeBalancedFanRead.level c key) (NativeBalancedFanRead.word .empty tail)) := by
              rw [crs]
              cases b <;> simp only [Component.kind, portKind, executeControl, valid.1 key hFK, hTop,
                NativeBalancedFanRead.word, fanO, fanStar]
            have hop := ScopedEffect.hop (c := c) (ok := ok) (e := e) (a := a) (st := st)
              (socket c ok n hSort (.inr b)) _ (lSet st key tail) step
              (strongCoherent_set valid hFK tail)
            rw [hCoords (.inr b)] at hop
            cases b <;> simpa only [Component.slot, Component.kind, portNumber, lPop, hTop] using hop
        · cases b <;> exact .stuck
    exact hNodeEff (Component.tag c.rows[n.val]) rfl regular zeroLam (fun _ => rfl) (fun hF => by
      have hFanSort : ((c.asNet ok).label n).sort = .op .fan := by
        change Component.kind (Component.tag c.rows[n.val]) = .op .fan
        rcases hF with h | h <;> rw [h] <;> rfl
      have hLab' : c.rows[n.val.val].label.map Prod.snd = some key := by
        change Option.map Prod.snd c.rows[n.val].label = some key
        rw [lab]; rfl
      refine ⟨⟨n, hFanSort, hLab'⟩, ?_⟩
      change (if Component.kind (Component.tag c.rows[n.val.val]) = .op .fan then
        (compKeys c).idxOf (c.rows[n.val.val].label.map Prod.snd) else 0) = _
      have hSort' : Component.kind (Component.tag c.rows[n.val.val]) = .op .fan := hFanSort
      simp only [hSort', ↓reduceIte, hLab', compLevel_eq]) p arrived

private def ScopedFrames [DecidableEq K] (useStack : Nat → Bool) (c : Component K)
    (ok : c.checked = true) (frames : List (BinderFrame (withScopes (c.asNet ok) (fun m => if useStack m.val.val then fanWidth (c.asNet ok) else 0))))
    (env : List (Nat × FanStack K)) (path : List c.End) : Prop :=
  frames.length = env.length ∧
  ∀ j : Nat, match frames[j]?, env[j]? with
    | some f, some (x, xst) =>
      f.node.val.val = x ∧
      f.index = (if useStack x then fanWidth (c.asNet ok) else 0) ∧
      StrongCoherent c ok xst f.seam ∧
      ∃ xs, path = f.stem ++ f.bodyDeparture :: xs
    | none, none => True
    | _, _ => False

private theorem scopedFrames_extend [DecidableEq K] {useStack : Nat → Bool} {c : Component K}
    {ok : c.checked = true}
    {frames : List (BinderFrame (withScopes (c.asNet ok) (fun m => if useStack m.val.val then fanWidth (c.asNet ok) else 0)))}
    {env : List (Nat × FanStack K)} {path : List c.End}
    (h : ScopedFrames useStack c ok frames env path) (e : c.End) :
    ScopedFrames useStack c ok frames env (path ++ [e]) := by
  refine ⟨h.1, fun j => ?_⟩
  have hj := h.2 j
  cases h1 : frames[j]? with
  | none =>
    cases h2 : env[j]? with
    | none => trivial
    | some _ => rw [h1, h2] at hj; exact hj
  | some f =>
    cases h2 : env[j]? with
    | none => rw [h1, h2] at hj; exact hj
    | some p =>
      rw [h1, h2] at hj
      rcases hj with ⟨hNode, hIdx, hCoh, xs, hPath⟩
      exact ⟨hNode, hIdx, hCoh,
        @List.append (AG.Endpoint (withScopes (c.asNet ok) fun m => if useStack m.val.val then fanWidth (c.asNet ok) else 0)) xs [e],
        by simp only [hPath, List.append_eq, List.append_assoc, List.cons_append]⟩

private theorem scoped_candidates_at [DecidableEq K] {useStack : Nat → Bool} {c : Component K}
    {ok : c.checked = true}
    {frames : List (BinderFrame (withScopes (c.asNet ok) (fun m => if useStack m.val.val then fanWidth (c.asNet ok) else 0)))}
    {env : List (Nat × FanStack K)} {path : List c.End}
    {n : c.Node} {idx : Nat} {st : FanStack K} {out : ContextData}
    (hF : ScopedFrames useStack c ok frames env path)
    (hOut : StrongCoherent c ok st out)
    (hPos : stackPositions useStack env n.val.val st = [idx]) :
    binderCandidates (withScopes (c.asNet ok) (fun m => if useStack m.val.val then fanWidth (c.asNet ok) else 0))
      frames n path out = [idx] := by
  let w : c.Node → Nat := fun m => if useStack m.val.val then fanWidth (c.asNet ok) else 0
  let g := withScopes (c.asNet ok) w
  have runs (j : Nat) : j ∈ binderCandidates g frames n path out ↔ j ∈ stackPositions useStack env n.val.val st := by
    rw [mem_binderCandidates, mem_stackPositions]
    constructor
    · rintro ⟨f, hIn, hEqN, hShell, _⟩
      have hAtF : frames[j]? = some f := List.mk_mem_zipIdx_iff_getElem?.mp hIn
      have hj := hF.2 j
      rw [hAtF] at hj
      cases hAtE : env[j]? with
      | none => rw [hAtE] at hj; exact hj.elim
      | some p =>
        rcases p with ⟨x, xst⟩
        rw [hAtE] at hj
        rcases hj with ⟨hNode, hIdx, hCoh, _⟩
        have hEqX : x = n.val.val := hNode.symm.trans (congrArg (fun m : c.Node => m.val.val) hEqN)
        subst hEqX
        refine ⟨xst, rfl, fun hu => ?_⟩
        simp only [hIdx, hu, ↓reduceIte] at hShell
        have hShB : shellEqual (fanWidth (c.asNet ok)) f.seam out = true := by
          unfold shellEqual; rw [List.all_eq_true]
          intro k hk
          have hSk := hShell k (List.mem_range.mp hk)
          rw [ContextData.denote_get, ContextData.denote_get] at hSk
          exact decide_eq_true hSk
        exact (shellEqual_iff_stackEq hCoh hOut).mp hShB
    · rintro ⟨xst, hAtE, hMatch⟩
      have hj := hF.2 j
      rw [hAtE] at hj
      cases hAtF : frames[j]? with
      | none => rw [hAtF] at hj; exact hj.elim
      | some f =>
        rw [hAtF] at hj
        rcases hj with ⟨hNode, hIdx, hCoh, hPath⟩
        refine ⟨f, List.mk_mem_zipIdx_iff_getElem?.mpr hAtF, Subtype.ext (Fin.ext hNode), ?_, hPath⟩
        intro k hk
        rw [hIdx] at hk
        cases hu : useStack n.val.val with
        | false => rw [hu] at hk; exact (Nat.not_lt_zero k hk).elim
        | true =>
          simp only [hu, ↓reduceIte] at hk
          have hShB := (shellEqual_iff_stackEq hCoh hOut).mpr (hMatch hu)
          unfold shellEqual at hShB
          rw [ContextData.denote_get, ContextData.denote_get]
          exact decide_eq_true_eq.mp (List.all_eq_true.mp hShB k (List.mem_range.mpr hk))
  have existsAt : idx ∈ binderCandidates g frames n path out := (runs idx).mpr (by simp [hPos])
  have only (j : Nat) (hIn : j ∈ binderCandidates g frames n path out) : j = idx := by
    have hMem := (runs j).mp hIn
    simpa [hPos] using hMem
  exact UniqueSourceUse.only_one (FramedPath.binderCandidates_nodup g frames n path out) existsAt only

private theorem scoped_simulation [DecidableEq K] (useStack : Nat → Bool) (c : Component K)
    (ok : c.checked = true) (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K)
    (e : c.End) (t : Term)
    (read : compStackRead useStack c fuel env st (c.physical e) = some t)
    (context : ContextData) (valid : StrongCoherent c ok st context)
    (stem : List c.End)
    (frames : List (BinderFrame (withScopes (c.asNet ok) (fun m => if useStack m.val.val then fanWidth (c.asNet ok) else 0))))
    (known : ScopedFrames useStack c ok frames env (stem ++ [e]))
    (rest : List (ReadbackTask (withScopes (c.asNet ok) (fun m => if useStack m.val.val then fanWidth (c.asNet ok) else 0))))
    (values : List Lambda.Term) :
    ∃ k, MachineSteps (withScopes (c.asNet ok) (fun m => if useStack m.val.val then fanWidth (c.asNet ok) else 0)) k
      ⟨.read e context stem frames :: rest, values⟩
      ⟨rest, LampingProjection.encode t :: values⟩ := by
  let w : c.Node → Nat := fun m => if useStack m.val.val then fanWidth (c.asNet ok) else 0
  let g := withScopes (c.asNet ok) w
  induction fuel generalizing env st e t context stem frames rest values with
  | zero => contradiction
  | succ fuel ih =>
    let path := stem ++ [e]
    simp only [compStackRead] at read
    generalize layer : compStackMove c (c.physical e) st = description at read
    have actual := scoped_effect c ok e context st valid
    rw [layer] at actual
    cases actual with
    | stuck => contradiction
    | hop next out nextSt run after =>
      have runW : scanOne g e context = .next next out := scanOne_withScopes_next run
      obtain ⟨_, tail⟩ := ih env nextSt next _ read out after path frames (scopedFrames_extend known _) rest values
      exact ⟨_, .cons (by simp only [machineStep]; change (match scanOne g e context with | _ => _) = _; rw [runW]) tail⟩
    | syntaxCell native noHop =>
      cases native with
      | stuck => contradiction
      | follow => exact (noHop _ rfl).elim
      | binder n p reached =>
        have reachedW : scanOne g e context = .terminal ⟨n, p⟩ .var context :=
          scanOne_withScopes_terminal reached
        change (match stackPositions useStack env n.val.val st with | [i] => some (.var i) | _ => none) = some t at read
        split at read <;> try contradiction
        rename_i i taken
        cases Option.some.inj read
        have only := scoped_candidates_at known valid taken
        exact ⟨1, .cons (by simp only [machineStep]; change (match scanOne g e context with | _ => _) = _; rw [reachedW]; simp only [only]; rfl) (.refl _)⟩
      | lam n p h reached _ bodyEq =>
        have reachedW : scanOne g e context = .terminal ⟨n, p⟩ .lam context :=
          scanOne_withScopes_terminal reached
        obtain ⟨body, inside, rfl⟩ := Option.map_eq_some_iff.mp read
        let dep : c.End := socket c ok n h lamBody
        let frame : BinderFrame g := ⟨n, (g.label n).index, path, dep, context⟩
        have hFrameIdx : frame.index = (if useStack n.val.val then fanWidth (c.asNet ok) else 0) := by
          simp [frame, g, withScopes, h, w]
        have nextFrames : ScopedFrames useStack c ok (frame :: frames) ((n.val.val, st) :: env) (path ++ [dep]) := by
          refine ⟨by simp [known.1], fun j => ?_⟩
          cases j with
          | zero => exact ⟨rfl, hFrameIdx, valid, [], rfl⟩
          | succ j' => exact (scopedFrames_extend known dep).2 j'
        obtain ⟨_, child⟩ := ih _ st dep body (by simpa only [dep, bodyEq] using inside)
          context valid path (frame :: frames) nextFrames (.buildLam :: rest) values
        have hSortW : ((withScopes (c.asNet ok) fun m => if useStack m.val.val then fanWidth (c.asNet ok) else 0).label n).sort = .op .lam := h
        exact ⟨_, .cons (by simp only [machineStep]; change (match scanOne g e context with | _ => _) = _; rw [reachedW]; simp only [dif_pos hSortW]; rfl)
          (child.append (.cons rfl (.refl _)))⟩
      | app n p h reached =>
        have reachedW : scanOne g e context = .terminal ⟨n, p⟩ .app context :=
          scanOne_withScopes_terminal reached
        obtain ⟨fn, found, part⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨arg, seen, rfl⟩ := Option.map_eq_some_iff.mp part
        let left : AG.Endpoint g := socket c ok n h (.inl ())
        let right : AG.Endpoint g := socket c ok n h appArg
        obtain ⟨_, fnRun⟩ := ih _ st left _ found context valid path frames (scopedFrames_extend known _)
          (.read right context path frames :: .buildApp :: rest) values
        obtain ⟨_, argRun⟩ := ih _ st right _ seen context valid path frames (scopedFrames_extend known _)
          (.buildApp :: rest) (LampingProjection.encode fn :: values)
        have hSortW : ((withScopes (c.asNet ok) fun m => if useStack m.val.val then fanWidth (c.asNet ok) else 0).label n).sort = .op .app := h
        exact ⟨_, .cons (by simp only [machineStep]; change (match scanOne g e context with | _ => _) = _; rw [reachedW]; simp only [dif_pos hSortW]; rfl)
          (fnRun.append (argRun.append (.cons rfl (.refl _))))⟩

/-- **Exact Upstream Simulation Bridge (`stackRead_reachable`)**:
    Every `stackRead r v` on any reachable `RefState` directly simulates Lamping's actual Flatency
    machine at per-lambda widths `w m = if useStack m then fanWidth g0 else 0`, yielding
    `ScopedReferenceReading.reading.denotes (retained r) v` with zero axioms! -/
theorem stackRead_reachable {A : Placement} {t v : Term} {o : Oracle} {steps : Nat} {r : RefState}
    (ct : t.Closed) (pre : Steps (RefStep o) steps (refInit A t) r)
    (hs : stackRead r v) : ScopedReferenceReading.reading.denotes (retained r) v := by
  obtain ⟨useStack, fuel, hit⟩ := hs
  let u' : Nat → Bool := fun m => ((RootComponentProjection.names r.net)[m]?.map useStack).getD false
  have hWf := reference_compiled_wellFormed ct pre
  have hComp : compStackRead u' (RootComponentProjection.part r.net (labelKey r)) fuel [] [] (.pin 0) = some v := by
    have hEq := rawStackRead_eq_compStackRead hWf useStack (labelKey r) fuel [] [] (e := .pin 0) rfl
    simpa [u', renameEndpoint] using hEq.trans hit
  have hAcc := NativePrefixPublicRead.accepts ct pre
  obtain ⟨net, hTr⟩ := Option.isSome_iff_exists.mp hAcc
  have hTr' := hTr
  unfold LampingReadbackConstruction.translate at hTr'
  dsimp only at hTr'
  split at hTr' <;> try contradiction
  unfold LampingReadbackConstruction.Component.translate at hTr'
  split at hTr' <;> try contradiction
  obtain rfl := Option.some.inj hTr'
  have ok : (LampingReadbackConstruction.componentOf (retained r)).checked = true := by assumption
  have hComp' : compStackRead u' (LampingReadbackConstruction.componentOf (retained r)) fuel [] [] (.pin 0) = some v := by
    simpa only [NativePrefixPublicRead.component_eq] using hComp
  let c := LampingReadbackConstruction.componentOf (retained r)
  let w : c.Node → Nat := fun m => if u' m.val.val then fanWidth (c.asNet ok) else 0
  obtain ⟨n, prog⟩ := scoped_simulation u' c ok fuel [] [] (.inr (.inl ())) v hComp'
    [] (strongCoherent_nil c ok) [] [] ⟨rfl, fun j => by cases j <;> trivial⟩ [] []
  have hRun : readbackFuel (withScopes (c.asNet ok) w) () (n + 1) = .done (LampingProjection.encode v) :=
    (prog.fuel_more 1).trans rfl
  have hSem := (NativeTerminalSemanticCorrespondence.scoped_component c ok w (LampingProjection.encode v)).mp
    ⟨n + 1, hRun⟩
  exact (NativeTerminalScopeBound.read_iff (retained r)).mpr
    ((NativeTerminalScopeSearch.retained_result_iff (retained r)).mpr
      ⟨ExecutableNet.ofNet (c.asNet ok), hTr, w, hSem⟩)

end LampingScopeSimulation

/-! ### 0.3 `ReadsRoot ↔ stackRead` Bridge & Terminal Normality -/

section StackReadBridge

private def termSize : Term → Nat
  | .var _ => 1
  | .lam b => termSize b + 1
  | .app f a => termSize f + termSize a + 1

private theorem readAt_equal_size {g : Net Tag} {k j : Nat} {env other : List Nat}
    {e : Endpoint} {t s : Term}
    (left : readAt g k env e = some t) (right : readAt g j other e = some s) :
    termSize t = termSize s := by
  induction k generalizing j env other e t s with
  | zero => contradiction
  | succ k ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      cases layer : view g e <;> simp only [readAt, layer] at left right
      case stuck => contradiction
      case binder =>
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp right
        rfl
      case abstraction =>
        obtain ⟨_, first, rfl⟩ := Option.map_eq_some_iff.mp left
        obtain ⟨_, last, rfl⟩ := Option.map_eq_some_iff.mp right
        exact congrArg (· + 1) (ih first last)
      case application =>
        obtain ⟨_, f, part⟩ := Option.bind_eq_some_iff.mp left
        obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.mp part
        obtain ⟨_, otherF, part'⟩ := Option.bind_eq_some_iff.mp right
        obtain ⟨_, otherA, rfl⟩ := Option.map_eq_some_iff.mp part'
        simp only [termSize, ih f otherF, ih a otherA]
      case follow => exact ih left right

private def OlderRead (g : Net Tag) (env : List Nat) (t : Term) : Prop :=
  ∀ n ∈ env, ∃ fuel parents body, readAt g fuel parents (.port n 2) = some body ∧
    termSize t ≤ termSize body

private theorem olderRead_mono {g : Net Tag} {env : List Nat} {s t : Term}
    (old : OlderRead g env t) (hle : termSize s ≤ termSize t) : OlderRead g env s := by
  intro n hn
  obtain ⟨k, parents, body, hit, le⟩ := old n hn
  exact ⟨k, parents, body, hit, Nat.le_trans hle le⟩

private theorem positions_nodup (env : List Nat) (n : Nat) : (positions env n).Nodup := by
  have sub : (positions env n).Sublist (env.zipIdx.map Prod.snd) := by
    unfold positions
    generalize env.zipIdx = pairs
    induction pairs with
    | nil => exact .slnil
    | cons p ps ih =>
      obtain ⟨x, i⟩ := p
      by_cases eq : x = n
      · simpa only [List.filterMap_cons, eq, if_pos rfl, List.map_cons] using List.Sublist.cons₂ i ih
      · simpa only [List.filterMap_cons, if_neg eq, List.map_cons] using List.Sublist.cons i ih
  exact (by simp [List.zipIdx_map_snd, List.nodup_range'] : (env.zipIdx.map Prod.snd).Nodup).sublist sub

private theorem positions_eq_singleton_of_finIdxOf {env : List Nat} {n : Nat} {idx : Fin env.length}
    (hnd : env.Nodup) (hfound : env.finIdxOf? n = some idx) :
    positions env n = [idx.val] := by
  have hAt : env[idx.val]? = some n :=
    (List.getElem?_eq_getElem idx.isLt).trans (congrArg some (List.finIdxOf?_eq_some_iff.mp hfound).1)
  have hMem : idx.val ∈ positions env n := NativeBalancedFanRead.mem_positions.mpr hAt
  refine UniqueSourceUse.only_one (positions_nodup env n) hMem ?_
  intro j hj
  have hAtJ : env[j]? = some n := NativeBalancedFanRead.mem_positions.mp hj
  exact (List.getElem?_inj idx.isLt hnd (hAt.trans hAtJ.symm)).symm

private theorem readAt_to_rawRead [DecidableEq K] {g : Net Tag} (keyFn : Nat → Tag → K)
    {fuel : Nat} {env : List Nat} {e : Endpoint} {v : Term}
    (hit : readAt g fuel env e = some v) (hnd : env.Nodup) (hold : OlderRead g env v)
    (st : FanContext.Context K) :
    rawRead g keyFn fuel env st e = some v := by
  induction fuel generalizing env e v st with
  | zero => contradiction
  | succ k ih =>
    change (let (v0, next) := rawMove g keyFn e st
      match v0 with
      | .stuck => none
      | .binder n => match positions env n with | [i] => some (.var i) | _ => none
      | .abstraction n => (rawRead g keyFn k (n :: env) next (.port n 2)).map .lam
      | .application f a => (rawRead g keyFn k env next f).bind fun fn =>
          (rawRead g keyFn k env next a).map (.app fn)
      | .follow p => rawRead g keyFn k env next p) = some v
    unfold rawMove
    rw [readAt, native_view] at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port n s =>
        simp only [hm] at hit ⊢
        cases hlab : Readback.label g n with
        | none =>
          simp only [hlab] at hit ⊢
          rcases s with _ | _ | _ | s <;> simp [classify] at hit
        | some tag =>
          simp only [hlab, Option.map_some] at hit ⊢
          cases tag with
          | dupPos | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> simp [classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp only [classify] at hit; simp only [action]; exact ih hit hnd hold _
              · rcases s2 with _ | _
                · simp only [classify] at hit; simp only [action]; exact ih hit hnd hold _
                · simp [classify] at hit
          | frc | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · simp only [classify] at hit; simp only [action, classify]; exact ih hit hnd hold st
            · rcases s1 with _ | _
              · simp only [classify] at hit; simp only [action, classify]; exact ih hit hnd hold st
              · simp [classify] at hit
          | lam =>
            rcases s with _ | s1
            · simp only [classify] at hit
              simp only [action, classify, Option.map_some]
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hFresh : n ∉ env := by
                intro hmem
                obtain ⟨j, other, old, prev, hle⟩ := hold n hmem
                have hEqSz := readAt_equal_size hBody prev
                change termSize body + 1 ≤ termSize old at hle
                omega
              have hOld' : OlderRead g (n :: env) body := by
                intro m hm
                rcases List.mem_cons.mp hm with hmn | htl
                · subst hmn; exact ⟨k, m :: env, body, hBody, Nat.le_refl _⟩
                · exact olderRead_mono hold (by change termSize body ≤ termSize body + 1; omega) m htl
              rw [ih hBody (List.nodup_cons.mpr ⟨hFresh, hnd⟩) hOld' st]; rfl
            · rcases s1 with _ | _
              · simp only [classify] at hit
                simp only [action, classify, Option.map_some]
                obtain ⟨idx, hfound, rfl⟩ := Option.map_eq_some_iff.mp hit
                rw [positions_eq_singleton_of_finIdxOf hnd hfound]
              · simp [classify] at hit
          | app =>
            rcases s with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit
                  simp only [action, classify, Option.map_some]
                  obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  rw [ih hFn hnd (olderRead_mono hold (by simp [termSize]; omega)) st,
                      ih hArg hnd (olderRead_mono hold (by simp [termSize]; omega)) st]; rfl
                · simp [classify] at hit
          | lapp =>
            rcases s with _ | _
            · simp only [classify] at hit
              simp only [action, classify, Option.map_some]
              obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
              rw [ih hFn hnd (olderRead_mono hold (by simp [termSize]; omega)) st,
                  ih hArg hnd (olderRead_mono hold (by simp [termSize]; omega)) st]; rfl
            · simp [classify] at hit

theorem readsRoot_implies_keyedRead {r : RefState} {v : Term}
    (h : DemandTransparentRead.ReadsRoot r.net v) : keyedRead r v := by
  obtain ⟨fuel, hit⟩ := h
  exact ⟨fuel, readAt_to_rawRead (labelKey r) hit List.nodup_nil (fun _ hm => nomatch hm) (fun _ => [])⟩

theorem readsRoot_implies_stackRead {r : RefState} {v : Term}
    (h : DemandTransparentRead.ReadsRoot r.net v) : stackReadWith (fun _ => false) r v :=
  stackRead_of_keyedRead (readsRoot_implies_keyedRead h)

/-- Executable check: the root component of `g` contains NO `.dupPos` node. -/
def noRootDupPos (g : Net Tag) : Bool :=
  (RootComponentProjection.names g).all fun i => Readback.label g i != some .dupPos

private theorem rawStackRead_equal_size_of_noDupPos [DecidableEq K] {useStack : Nat → Bool}
    {g : Net Tag} {pol : Polarity} (wf : g.WellFormed nativeSignature [pol])
    (keyFn : Nat → Tag → K) (hNoPos : noRootDupPos g = true)
    {k j : Nat} {env₁ env₂ : List (Nat × FanStack K)} {st₁ st₂ : FanStack K}
    {e : Endpoint} {t s : Term} (vis : Visible g e)
    (left : rawStackRead useStack g keyFn k env₁ st₁ e = some t)
    (right : rawStackRead useStack g keyFn j env₂ st₂ e = some s) :
    termSize t = termSize s := by
  induction k generalizing j env₁ env₂ st₁ st₂ e t s with
  | zero => contradiction
  | succ k ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      rw [rawStackRead_succ] at left right
      unfold stackMove at left right
      cases hm : Readback.mate g e with
      | none => simp [hm] at left
      | some ep =>
        cases ep with
        | pin _ => simp [hm] at left
        | port n slot =>
          simp only [hm] at left right
          obtain ⟨hInRoot, _⟩ := RootComponentProjection.target_visible wf vis hm
          have hNotPos : Readback.label g n ≠ some .dupPos := by
            simpa using List.all_eq_true.mp hNoPos n hInRoot
          cases hlab : Readback.label g n with
          | none =>
            simp only [hlab] at left; rcases slot with _ | _ | _ | _ <;> simp [classify] at left
          | some tag =>
            have hTagNe : tag ≠ .dupPos := fun eq => hNotPos (by rw [hlab, eq])
            simp only [hlab] at left right
            cases tag with
            | dupPos => exact (hTagNe rfl).elim
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at left
            | dupNeg =>
              rcases slot with _ | s1
              · simp at left
              · rcases s1 with _ | s2
                · simp only [beq_self_eq_true, ↓reduceIte] at left right
                  exact ih (e := .port n 0) ⟨hInRoot, by decide⟩ left right
                · rcases s2 with _ | _
                  · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at left right
                    exact ih (e := .port n 0) ⟨hInRoot, by decide⟩ left right
                  · simp at left
            | frc | nfrcPos | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [classify] at left right; exact ih (e := .port n 1) ⟨hInRoot, by decide⟩ left right
              · rcases s1 with _ | _
                · simp only [classify] at left right; exact ih (e := .port n 0) ⟨hInRoot, by decide⟩ left right
                · simp [classify] at left
            | lam =>
              rcases slot with _ | s1
              · simp only [classify] at left right
                obtain ⟨b1, hB1, rfl⟩ := Option.map_eq_some_iff.mp left
                obtain ⟨b2, hB2, rfl⟩ := Option.map_eq_some_iff.mp right
                exact congrArg (· + 1) (ih (e := .port n 2) ⟨hInRoot, by decide⟩ hB1 hB2)
              · rcases s1 with _ | _
                · simp only [classify] at left right
                  split at left <;> try contradiction
                  split at right <;> try contradiction
                  cases Option.some.inj left; cases Option.some.inj right; rfl
                · simp [classify] at left
            | app =>
              rcases slot with _ | s1
              · simp [classify] at left
              · rcases s1 with _ | s2
                · simp [classify] at left
                · rcases s2 with _ | _
                  · simp only [classify] at left right
                    obtain ⟨f1, hF1, hR1⟩ := Option.bind_eq_some_iff.mp left
                    obtain ⟨a1, hA1, rfl⟩ := Option.map_eq_some_iff.mp hR1
                    obtain ⟨f2, hF2, hR2⟩ := Option.bind_eq_some_iff.mp right
                    obtain ⟨a2, hA2, rfl⟩ := Option.map_eq_some_iff.mp hR2
                    simp only [termSize, ih (e := .port n 0) ⟨hInRoot, by decide⟩ hF1 hF2,
                      ih (e := .port n 1) ⟨hInRoot, by decide⟩ hA1 hA2]
                  · simp [classify] at left
            | lapp =>
              rcases slot with _ | _
              · simp only [classify] at left right
                obtain ⟨f1, hF1, hR1⟩ := Option.bind_eq_some_iff.mp left
                obtain ⟨a1, hA1, rfl⟩ := Option.map_eq_some_iff.mp hR1
                obtain ⟨f2, hF2, hR2⟩ := Option.bind_eq_some_iff.mp right
                obtain ⟨a2, hA2, rfl⟩ := Option.map_eq_some_iff.mp hR2
                simp only [termSize, ih (e := .port n 2) ⟨hInRoot, by decide⟩ hF1 hF2,
                  ih (e := .port n 1) ⟨hInRoot, by decide⟩ hA1 hA2]
              · simp [classify] at left

private def OlderStackRead [DecidableEq K] (useStack : Nat → Bool) (g : Net Tag)
    (keyFn : Nat → Tag → K) (env : List (Nat × FanStack K)) (t : Term) : Prop :=
  ∀ n ∈ env.map Prod.fst, ∃ fuel parents st body,
    Visible g (.port n 2) ∧
    rawStackRead useStack g keyFn fuel parents st (.port n 2) = some body ∧
    termSize t ≤ termSize body

private theorem olderStackRead_mono [DecidableEq K] {useStack : Nat → Bool} {g : Net Tag}
    {keyFn : Nat → Tag → K} {env : List (Nat × FanStack K)} {s t : Term}
    (old : OlderStackRead useStack g keyFn env t) (hle : termSize s ≤ termSize t) :
    OlderStackRead useStack g keyFn env s := by
  intro n hn
  obtain ⟨k, parents, st, body, vis, hit, le⟩ := old n hn
  exact ⟨k, parents, st, body, vis, hit, Nat.le_trans hle le⟩

theorem rawStackRead_to_readAt_of_noDupPos [DecidableEq K] {useStack : Nat → Bool}
    {g : Net Tag} {pol : Polarity} (wf : g.WellFormed nativeSignature [pol])
    (keyFn : Nat → Tag → K) (hNoPos : noRootDupPos g = true)
    {fuel : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {e : Endpoint} {v : Term}
    (vis : Visible g e)
    (hnd : (env.map Prod.fst).Nodup)
    (hold : OlderStackRead useStack g keyFn env v)
    (hit : rawStackRead useStack g keyFn fuel env st e = some v) :
    readAt g fuel (env.map Prod.fst) e = some v := by
  induction fuel generalizing env st e v with
  | zero => contradiction
  | succ k ih =>
    rw [rawStackRead_succ] at hit
    unfold stackMove at hit
    rw [readAt, native_view]
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port n s =>
        simp only [hm] at hit ⊢
        obtain ⟨hInRoot, _⟩ := RootComponentProjection.target_visible wf vis hm
        have hNotPos : Readback.label g n ≠ some .dupPos := by
          simpa using List.all_eq_true.mp hNoPos n hInRoot
        cases hlab : Readback.label g n with
        | none =>
          simp only [hlab] at hit ⊢; rcases s with _ | _ | _ | _ <;> simp [classify] at hit
        | some tag =>
          have hTagNe : tag ≠ .dupPos := fun eq => hNotPos (by rw [hlab, eq])
          simp only [hlab] at hit ⊢
          cases tag with
          | dupPos => exact (hTagNe rfl).elim
          | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> simp [classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp at hit
            · rcases s1 with _ | s2
              · simp only [beq_self_eq_true, ↓reduceIte] at hit
                simp only [classify]; exact ih ⟨hInRoot, by decide⟩ hnd hold hit
              · rcases s2 with _ | _
                · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                  simp only [classify]; exact ih ⟨hInRoot, by decide⟩ hnd hold hit
                · simp at hit
          | frc | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · simp only [classify] at hit ⊢; exact ih ⟨hInRoot, by decide⟩ hnd hold hit
            · rcases s1 with _ | _
              · simp only [classify] at hit ⊢; exact ih ⟨hInRoot, by decide⟩ hnd hold hit
              · simp [classify] at hit
          | lam =>
            rcases s with _ | s1
            · simp only [classify] at hit ⊢
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hFresh : n ∉ env.map Prod.fst := by
                intro hmem
                obtain ⟨j, other, st0, old, _, prev, hle⟩ := hold n hmem
                have hEqSz := rawStackRead_equal_size_of_noDupPos wf keyFn hNoPos (e := .port n 2) ⟨hInRoot, by decide⟩ hBody prev
                change termSize body + 1 ≤ termSize old at hle
                omega
              have hOld' : OlderStackRead useStack g keyFn ((n, st) :: env) body := by
                intro m hm
                rcases List.mem_cons.mp hm with rfl | htl
                · exact ⟨k, (m, st) :: env, st, body, ⟨hInRoot, by decide⟩, hBody, Nat.le_refl _⟩
                · exact olderStackRead_mono hold (by change termSize body ≤ termSize body + 1; omega) m htl
              have hRec := ih (e := .port n 2) (env := (n, st) :: env) ⟨hInRoot, by decide⟩
                (List.nodup_cons.mpr ⟨hFresh, hnd⟩) hOld' hBody
              simp only [List.map_cons] at hRec
              rw [hRec]; rfl
            · rcases s1 with _ | _
              · simp only [classify] at hit ⊢
                cases hp : stackPositions useStack env n st with
                | nil => simp [hp] at hit
                | cons i tl =>
                  cases tl with
                  | cons _ _ => simp [hp] at hit
                  | nil =>
                    rw [hp] at hit; dsimp only at hit; cases hit
                    obtain ⟨xst, hAtE, _⟩ := mem_stackPositions.mp (by rw [hp]; exact List.mem_cons_self)
                    have hAtM : (env.map Prod.fst)[i]? = some n := by
                      rw [List.getElem?_map, hAtE]; rfl
                    obtain ⟨hlt, hEq⟩ := List.getElem?_eq_some_iff.mp hAtM
                    have hFin : (env.map Prod.fst).finIdxOf? n = some ⟨i, hlt⟩ := by
                      refine List.finIdxOf?_eq_some_iff.mpr ⟨hEq, fun j hj hEqJ => ?_⟩
                      have hAtJ : (env.map Prod.fst)[j.val]? = some n :=
                        (List.getElem?_eq_getElem j.isLt).trans (congrArg some hEqJ)
                      have hJI := List.getElem?_inj hlt hnd (hAtM.trans hAtJ.symm)
                      have hjlt : j.val < i := hj
                      omega
                    rw [hFin]; rfl
              · simp [classify] at hit
          | app =>
            rcases s with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit ⊢
                  obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  rw [ih (e := .port n 0) ⟨hInRoot, by decide⟩ hnd (olderStackRead_mono hold (by simp [termSize]; omega)) hFn,
                      ih (e := .port n 1) ⟨hInRoot, by decide⟩ hnd (olderStackRead_mono hold (by simp [termSize]; omega)) hArg]; rfl
                · simp [classify] at hit
          | lapp =>
            rcases s with _ | _
            · simp only [classify] at hit ⊢
              obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
              rw [ih (e := .port n 2) ⟨hInRoot, by decide⟩ hnd (olderStackRead_mono hold (by simp [termSize]; omega)) hFn,
                  ih (e := .port n 1) ⟨hInRoot, by decide⟩ hnd (olderStackRead_mono hold (by simp [termSize]; omega)) hArg]; rfl
            · simp [classify] at hit

/-- Whenever the root component has no `.dupPos`, ANY `stackRead r v` (for arbitrary `useStack`!)
    returns cleanly to ordinary `DemandTransparentRead.ReadsRoot r.net v`. -/
theorem stackRead_to_readsRoot_of_noDupPos {r : RefState} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (hNoPos : noRootDupPos r.net = true)
    (hs : stackRead r v) : DemandTransparentRead.ReadsRoot r.net v := by
  obtain ⟨useStack, fuel, hit⟩ := hs
  exact ⟨fuel, rawStackRead_to_readAt_of_noDupPos wf (labelKey r) hNoPos (env := []) (e := .pin 0) rfl
    List.nodup_nil (fun _ hm => by cases hm) hit⟩

private theorem color_along {g : Net Tag} (c : DemandPhase.Coloring g) {u v : Endpoint}
    (w : g.HasWire u v) : c.color u = c.color v :=
  w.elim (c.wires _ _) (fun h => (c.wires _ _ h).symm)

private theorem stack_cold_impossible [DecidableEq K] {useStack : Nat → Bool} {g : Net Tag}
    (keyFn : Nat → Tag → K) (c : DemandPhase.Coloring g)
    (passive : ∀ i j, ¬ g.HasWire (.port i 0) (.port j 0))
    (noFrc : ∀ n, (n, .frc) ∉ g.nodes)
    {fuel i : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {v : Term}
    (cold : c.color (.port i 0) = false)
    (envHot : DemandTransparentTerminal.HotEnv c (env.map Prod.fst))
    (hit : rawStackRead useStack g keyFn fuel env st (.port i 0) = some v) : False := by
  induction fuel generalizing i env st v with
  | zero => contradiction
  | succ k ih =>
    rw [rawStackRead_succ] at hit
    unfold stackMove at hit
    cases hm : Readback.mate g (.port i 0) with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port n s =>
        simp only [hm] at hit
        have hWire : g.HasWire (.port i 0) (.port n s) := PassiveReadNormal.mate_wire hm
        have hColS : c.color (.port n s) = false := (color_along c hWire).symm.trans cold
        cases hlab : Readback.label g n with
        | none => simp only [hlab] at hit; rcases s with _ | _ | _ | _ <;> simp [classify] at hit
        | some tag =>
          have hLive : (n, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
          simp only [hlab] at hit
          rcases s with _ | s1
          · exact passive i n hWire
          · cases tag with
            | eraPos | eraNeg | lapp => rcases s1 with _ | _ | _ <;> simp [classify] at hit
            | dupPos => simp at hit
            | frc => exact noFrc n hLive
            | nfrcPos | nfrcNeg =>
              rcases s1 with _ | _
              · exact Bool.false_ne_true (hColS.symm.trans (c.ports n _ hLive 1))
              · simp [classify] at hit
            | lam =>
              rcases s1 with _ | _
              · simp only [classify] at hit
                cases hp : stackPositions useStack env n st with
                | nil => simp [hp] at hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => simp [hp] at hit
                  | nil =>
                    obtain ⟨xst, hAtE, _⟩ := mem_stackPositions.mp (by rw [hp]; exact List.mem_cons_self)
                    have hMem : n ∈ env.map Prod.fst :=
                      List.mem_map.mpr ⟨(n, xst), List.mem_of_getElem? hAtE, rfl⟩
                    exact Bool.false_ne_true (hColS.symm.trans (envHot n hMem))
              · simp [classify] at hit
            | app =>
              rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit
                  obtain ⟨fn, hFn, _⟩ := Option.bind_eq_some_iff.mp hit
                  exact ih ((c.ports n .app hLive 0).trans ((c.ports n .app hLive 2).symm.trans hColS)) envHot hFn
                · simp [classify] at hit
            | dupNeg =>
              rcases s1 with _ | s2
              · simp only [beq_self_eq_true, ↓reduceIte] at hit
                exact ih ((c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 1).symm.trans hColS)) envHot hit
              · rcases s2 with _ | _
                · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                  exact ih ((c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 2).symm.trans hColS)) envHot hit
                · simp at hit

private theorem stack_neutral_of_principal [DecidableEq K] {useStack : Nat → Bool} {g : Net Tag}
    (keyFn : Nat → Tag → K) (c : DemandPhase.Coloring g)
    (passive : ∀ i j, ¬ g.HasWire (.port i 0) (.port j 0))
    (noFrc : ∀ n, (n, .frc) ∉ g.nodes)
    {fuel i : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {v : Term}
    (envHot : DemandTransparentTerminal.HotEnv c (env.map Prod.fst))
    (hit : rawStackRead useStack g keyFn fuel env st (.port i 0) = some v) : v.isLam = false := by
  induction fuel generalizing i env st v with
  | zero => contradiction
  | succ k ih =>
    rw [rawStackRead_succ] at hit
    unfold stackMove at hit
    cases hm : Readback.mate g (.port i 0) with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port n s =>
        simp only [hm] at hit
        have hWire : g.HasWire (.port i 0) (.port n s) := PassiveReadNormal.mate_wire hm
        cases hlab : Readback.label g n with
        | none => simp only [hlab] at hit; rcases s with _ | _ | _ | _ <;> simp [classify] at hit
        | some tag =>
          have hLive : (n, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
          simp only [hlab] at hit
          rcases s with _ | s1
          · exact (passive i n hWire).elim
          · cases tag with
            | eraPos | eraNeg | lapp => rcases s1 with _ | _ | _ <;> simp [classify] at hit
            | dupPos => simp at hit
            | frc => exact (noFrc n hLive).elim
            | nfrcPos | nfrcNeg =>
              rcases s1 with _ | _
              · simp only [classify] at hit
                exact (stack_cold_impossible keyFn c passive noFrc (c.ports n _ hLive 0) envHot hit).elim
              · simp [classify] at hit
            | lam =>
              rcases s1 with _ | _
              · simp only [classify] at hit
                cases hp : stackPositions useStack env n st with
                | nil => simp [hp] at hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => simp [hp] at hit
                  | nil => simp [hp] at hit; subst hit; rfl
              · simp [classify] at hit
            | app =>
              rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit
                  obtain ⟨_, _, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  rfl
                · simp [classify] at hit
            | dupNeg =>
              rcases s1 with _ | s2
              · simp only [beq_self_eq_true, ↓reduceIte] at hit; exact ih envHot hit
              · rcases s2 with _ | _
                · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                  exact ih envHot hit
                · simp at hit

private theorem stack_normal_of_hot [DecidableEq K] {useStack : Nat → Bool} {g : Net Tag}
    (keyFn : Nat → Tag → K) (c : DemandPhase.Coloring g)
    (passive : ∀ i j, ¬ g.HasWire (.port i 0) (.port j 0))
    (noFrc : ∀ n, (n, .frc) ∉ g.nodes)
    {fuel : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {e : Endpoint} {v : Term}
    (hot : c.color e = true) (envHot : DemandTransparentTerminal.HotEnv c (env.map Prod.fst))
    (hit : rawStackRead useStack g keyFn fuel env st e = some v) : v.normal = true := by
  induction fuel generalizing env st e v with
  | zero => contradiction
  | succ k ih =>
    rw [rawStackRead_succ] at hit
    unfold stackMove at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port n s =>
        simp only [hm] at hit
        have hWire : g.HasWire e (.port n s) := PassiveReadNormal.mate_wire hm
        have hHotS : c.color (.port n s) = true := (color_along c hWire).symm.trans hot
        cases hlab : Readback.label g n with
        | none => simp only [hlab] at hit; rcases s with _ | _ | _ | _ <;> simp [classify] at hit
        | some tag =>
          have hLive : (n, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
          simp only [hlab] at hit
          cases tag with
          | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> simp [classify] at hit
          | frc => exact (noFrc n hLive).elim
          | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · exact (Bool.false_ne_true ((c.ports n _ hLive 0).symm.trans hHotS)).elim
            · rcases s1 with _ | _
              · simp only [classify] at hit
                exact (stack_cold_impossible keyFn c passive noFrc (c.ports n _ hLive 0) envHot hit).elim
              · simp [classify] at hit
          | lapp =>
            rcases s with _ | _
            · exact (Bool.false_ne_true (((c.ports n .lapp hLive 0).trans (c.allowed n .lapp hLive rfl)).symm.trans hHotS)).elim
            · simp [classify] at hit
          | lam =>
            rcases s with _ | s1
            · simp only [classify] at hit
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hNode : c.nodePhase n = true := (c.ports n .lam hLive 0).symm.trans hHotS
              have hEnv' : DemandTransparentTerminal.HotEnv c (((n, st) :: env).map Prod.fst) := by
                intro m hm
                rcases List.mem_cons.mp hm with rfl | htl
                · exact (c.ports m .lam hLive 1).trans hNode
                · exact envHot m htl
              simpa [Term.normal] using ih ((c.ports n .lam hLive 2).trans hNode) hEnv' hBody
            · rcases s1 with _ | _
              · simp only [classify] at hit
                cases hp : stackPositions useStack env n st with
                | nil => simp [hp] at hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => simp [hp] at hit
                  | nil => simp [hp] at hit; subst hit; rfl
              · simp [classify] at hit
          | app =>
            rcases s with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit
                  obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  have hNode : c.nodePhase n = true := (c.ports n .app hLive 2).symm.trans hHotS
                  have hNotLam := stack_neutral_of_principal keyFn c passive noFrc envHot hFn
                  simp [Term.normal, hNotLam, ih ((c.ports n .app hLive 0).trans hNode) envHot hFn,
                    ih ((c.ports n .app hLive 1).trans hNode) envHot hArg]
                · simp [classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp at hit
            · rcases s1 with _ | s2
              · simp only [beq_self_eq_true, ↓reduceIte] at hit
                exact ih ((c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 1).symm.trans hHotS)) envHot hit
              · rcases s2 with _ | _
                · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                  exact ih ((c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 2).symm.trans hHotS)) envHot hit
                · simp at hit
          | dupPos =>
            rcases s with _ | _
            · simp only [beq_self_eq_true, ↓reduceIte] at hit
              cases hPop : lPop (keyFn n .dupPos) st with
              | none => simp [hPop] at hit
              | some pair =>
                rcases pair with ⟨b, st'⟩
                simp only [hPop] at hit
                have hNode : c.nodePhase n = true := (c.ports n .dupPos hLive 0).symm.trans hHotS
                cases b with
                | false => exact ih ((c.ports n .dupPos hLive 1).trans hNode) envHot hit
                | true => exact ih ((c.ports n .dupPos hLive 2).trans hNode) envHot hit
            · simp at hit

/-- At ANY reachable whole-net halt `r` (including `.dupPos`-carrying `O3` halts!),
    `stackRead r v` unconditionally certifies `v.normal = true`. -/
theorem stackRead_terminal_normal {A : Placement} {t v : Term} {o : Oracle} {k : Nat} {r : RefState}
    (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (stop : Terminal (RefStep o) r) (hs : stackRead r v) : v.normal = true := by
  obtain ⟨useStack, fuel, hit⟩ := hs
  obtain ⟨phase⟩ := DemandPhase.reachable ct pre
  have hPassive := DemandTransparentTerminal.passive_of_terminal
    (reference_compiled_wellFormed ct pre) ((ref_terminal_iff o r).mp stop)
  exact stack_normal_of_hot (labelKey r) phase hPassive
    (DemandTransparentTerminal.reachable_no_frc pre) phase.pin
    (by simp [DemandTransparentTerminal.HotEnv]) hit

end StackReadBridge

/-! ### 0.4 Dynamic Per-Lambda Scope Upgrade & Downgrade (`stackRead_upgrade_balanced` /
         `stackRead_downgrade_nonSelfNested`) -/

section ScopeUpgradeDowngrade

def readStepEndpoints (g : Net Tag) (p n : Nat) (e : Endpoint) : List Endpoint :=
  match Readback.mate g e with
  | some (.port i s) =>
    if i == p || i == n then []
    else match Readback.label g i with
    | some .lam => if s == 0 then [.port i 2] else []
    | some .app => if s == 2 then [.port i 0, .port i 1] else []
    | some .lapp => if s == 0 then [.port i 2, .port i 1] else []
    | some .frc | some .nfrcPos | some .nfrcNeg =>
      if s == 0 then [.port i 1] else if s == 1 then [.port i 0] else []
    | some .dupNeg => if s == 1 || s == 2 then [.port i 0] else []
    | some .dupPos => if s == 0 then [.port i 1, .port i 2] else []
    | _ => []
  | _ => []

def expandOut (g : Net Tag) (p n : Nat) : Nat → List Endpoint → List Endpoint
  | 0, acc => acc
  | k + 1, acc =>
    let next := (acc.flatMap (readStepEndpoints g p n)).filter (fun e => !acc.contains e)
    if next.isEmpty then acc else expandOut g p n k (acc ++ next.eraseDups)

/-- Executable check: physical lambda `lamId` cannot reach its own entry `(.port lamId 0)` from
    its body `(.port lamId 2)`, so it can never be self-nested! -/
def isNonSelfNestedLam (g : Net Tag) (lamId : Nat) : Bool :=
  let fuel := 3 * g.nodes.length + 2
  let reach := expandOut g lamId lamId fuel [.port lamId 2]
  reach.contains (.port lamId 2) &&
  reach.all (fun e => (readStepEndpoints g lamId lamId e).all (reach.contains ·)) &&
  reach.all (fun e => Readback.mate g e != some (.port lamId 0))

def lamBodyStep (r : RefState) (lamId : Nat) (st : Endpoint × FanStack (Option ForkKey) × Bool) :
    List (Endpoint × FanStack (Option ForkKey) × Bool) :=
  let (e, ls, noPop) := st
  match Readback.mate r.net e with
  | some (.port i s) =>
    if i == lamId then []
    else match Readback.label r.net i with
    | some .lam => if s == 0 then [(.port i 2, ls, noPop)] else []
    | some .app => if s == 2 then [(.port i 0, ls, noPop), (.port i 1, ls, noPop)] else []
    | some .lapp => if s == 0 then [(.port i 2, ls, noPop), (.port i 1, ls, noPop)] else []
    | some .frc | some .nfrcPos | some .nfrcNeg =>
      if s == 0 then [(.port i 1, ls, noPop)] else if s == 1 then [(.port i 0, ls, noPop)] else []
    | some .dupNeg =>
      if s == 1 then [(.port i 0, lPush (labelKey r i .dupNeg) false ls, noPop)]
      else if s == 2 then [(.port i 0, lPush (labelKey r i .dupNeg) true ls, noPop)]
      else []
    | some .dupPos =>
      if s == 0 then
        let k := labelKey r i .dupPos
        match lPop k ls with
        | some (b, ls') => [(.port i (if b then 2 else 1), ls', noPop)]
        | none => [(.port i 1, ls, false), (.port i 2, ls, false)]
      else []
    | _ => []
  | _ => []

def expandLamBody (r : RefState) (lamId : Nat) :
    Nat → List (Endpoint × FanStack (Option ForkKey) × Bool) →
    List (Endpoint × FanStack (Option ForkKey) × Bool)
  | 0, acc => acc
  | k + 1, acc =>
    let nextS := (acc.flatMap (lamBodyStep r lamId)).filter (fun x => !acc.contains x)
    if nextS.isEmpty then acc else expandLamBody r lamId k (acc ++ nextS.eraseDups)

/-- Executable check: physical lambda `lamId` is non-self-nested, stack-balanced at every arrival
    to its binder `(.port lamId 1)` (`ls = [] ∧ noPop = true`), and optionally cannot reach
    `(.port n 2)` for an active application `n`. -/
def isStackBalancedLamAway (r : RefState) (lamId : Nat) (avoid? : Option Nat) : Bool :=
  let fuel := 4 * r.net.nodes.length + 4
  let stS := expandLamBody r lamId fuel [(.port lamId 2, [], true)]
  let closed := stS.contains (.port lamId 2, [], true) &&
    stS.all fun s => (lamBodyStep r lamId s).all (stS.contains ·)
  let ok := stS.all fun (e, ls, noPop) =>
    match Readback.mate r.net e with
    | some (.port i s) =>
      if i == lamId then (s == 1 && ls.isEmpty && noPop)
      else match avoid? with | some n => !(i == n && s == 2) | none => true
    | _ => true
  closed && ok

private theorem applyLocal_lPush_eq [DecidableEq K] (ls st : FanStack K) (k : K) (b : Bool) :
    stackEq (lPush k b (applyLocal ls st)) (applyLocal (lPush k b ls) st) = true := by
  rw [stackEq_iff]; intro l
  rw [lGet_lPush, lGet_applyLocal, lGet_applyLocal, lGet_applyLocal, lGet_lPush]
  by_cases h : l = k <;> simp [h]

private theorem applyLocal_lPop_some_eq [DecidableEq K] {ls ls' : FanStack K} {k : K} {b : Bool}
    (hpop : lPop k ls = some (b, ls')) (st : FanStack K) :
    ∃ st', lPop k (applyLocal ls st) = some (b, st') ∧ stackEq st' (applyLocal ls' st) = true := by
  obtain ⟨tl, hGet, rfl⟩ := lPop_eq_some_iff.mp hpop
  refine ⟨lSet (applyLocal ls st) k (tl ++ lGet st k), ?_, ?_⟩
  · rw [lPop_eq_some_iff]
    exact ⟨tl ++ lGet st k, by rw [lGet_applyLocal, hGet]; rfl, rfl⟩
  · rw [stackEq_iff]; intro l
    rw [lGet_lSet, lGet_applyLocal, lGet_applyLocal, lGet_lSet]
    by_cases h : l = k <;> simp [h]

private theorem applyLocal_lPop_none_eq [DecidableEq K] {ls : FanStack K} {k : K}
    (hpop : lPop k ls = none) (st : FanStack K) :
    lGet (applyLocal ls st) k = lGet st k ∧
    ∀ tail, stackEq (lSet (applyLocal ls st) k tail) (applyLocal ls (lSet st k tail)) = true := by
  have hNil := lPop_eq_none_iff.mp hpop
  refine ⟨by rw [lGet_applyLocal, hNil]; rfl, fun tail => ?_⟩
  rw [stackEq_iff]; intro l
  rw [lGet_lSet, lGet_applyLocal, lGet_applyLocal, lGet_lSet]
  by_cases h : l = k
  · subst h; simp [hNil]
  · simp [h]

private theorem applyLocal_nil_eq [DecidableEq K] (st : FanStack K) :
    stackEq (applyLocal [] st) st = true := by
  rw [stackEq_iff]; intro k; rw [lGet_applyLocal]; rfl

private theorem stackRead_upgrade_balanced_aux [DecidableEq K]
    {g : Net Tag} {keyFn : Nat → Tag → K} {useStack : Nat → Bool} {lamId : Nat}
    (Reach : Endpoint → FanStack K → Bool → Prop)
    (hSeed : Reach (.port lamId 2) [] true)
    (hStep : ∀ e ls noPop i slot tag, Reach e ls noPop → Readback.mate g e = some (.port i slot) →
      Readback.label g i = some tag → i ≠ lamId →
      (tag = .lam → slot = 0 → Reach (.port i 2) ls noPop) ∧
      (tag = .app → slot = 2 → Reach (.port i 0) ls noPop ∧ Reach (.port i 1) ls noPop) ∧
      (tag = .lapp → slot = 0 → Reach (.port i 2) ls noPop ∧ Reach (.port i 1) ls noPop) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → Reach (.port i 1) ls noPop) ∧ (slot = 1 → Reach (.port i 0) ls noPop)) ∧
      (tag = .dupNeg → (slot = 1 → Reach (.port i 0) (lPush (keyFn i .dupNeg) false ls) noPop) ∧
                       (slot = 2 → Reach (.port i 0) (lPush (keyFn i .dupNeg) true ls) noPop)) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn i .dupPos) ls = some (b, ls') → Reach (.port i (if b then 2 else 1)) ls' noPop) ∧
        (lPop (keyFn i .dupPos) ls = none → Reach (.port i 1) ls false ∧ Reach (.port i 2) ls false)))
    (hAtLam : ∀ e ls noPop slot, Reach e ls noPop → Readback.mate g e = some (.port lamId slot) →
      slot = 1 ∧ ls = [] ∧ noPop = true)
    (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K) (e : Endpoint) (v : Term)
    (hInv : (∀ xst, (lamId, xst) ∉ env) ∨
      ∃ xst ls noPop stBase, Readback.label g lamId = some .lam ∧ (lamId, xst) ∈ env ∧
        (∀ (j : Nat) xst', env[j]? = some (lamId, xst') → stackEq xst' xst = true) ∧
        Reach e ls noPop ∧
        stackEq st (applyLocal ls stBase) = true ∧
        (noPop = true → stackEq stBase xst = true))
    (hit : rawStackRead useStack g keyFn fuel env st e = some v) :
    rawStackRead (fun m => if m = lamId then true else useStack m) g keyFn fuel env st e = some v := by
  let u2 := fun m => if m = lamId then true else useStack m
  induction fuel generalizing env st e v with
  | zero => cases hit
  | succ k ih =>
    rw [rawStackRead_succ] at hit ⊢
    unfold stackMove at hit ⊢
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port i slot =>
        simp only [hm] at hit ⊢
        cases hlab : Readback.label g i with
        | none => simp only [hlab] at hit; rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
        | some tag =>
          simp only [hlab] at hit ⊢
          by_cases hil : i = lamId
          · subst i
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
            | frc | nfrcPos | nfrcNeg =>
              rcases hInv with hOut | ⟨_, _, _, _, hIsLam, _⟩
              · rcases slot with _ | s1
                · simp only [classify] at hit ⊢; exact ih env st _ v (.inl hOut) hit
                · rcases s1 with _ | _
                  · simp only [classify] at hit ⊢; exact ih env st _ v (.inl hOut) hit
                  · simp [classify] at hit
              · rw [hlab] at hIsLam; cases hIsLam
            | app =>
              rcases hInv with hOut | ⟨_, _, _, _, hIsLam, _⟩
              · rcases slot with _ | s1
                · simp [classify] at hit
                · rcases s1 with _ | s2
                  · simp [classify] at hit
                  · rcases s2 with _ | _
                    · simp only [classify] at hit ⊢
                      obtain ⟨fn, hF, hR'⟩ := Option.bind_eq_some_iff.mp hit
                      obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR'
                      rw [ih env st _ fn (.inl hOut) hF, ih env st _ arg (.inl hOut) hA]; rfl
                    · simp [classify] at hit
              · rw [hlab] at hIsLam; cases hIsLam
            | lapp =>
              rcases hInv with hOut | ⟨_, _, _, _, hIsLam, _⟩
              · rcases slot with _ | _
                · simp only [classify] at hit ⊢
                  obtain ⟨fn, hF, hR'⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR'
                  rw [ih env st _ fn (.inl hOut) hF, ih env st _ arg (.inl hOut) hA]; rfl
                · simp [classify] at hit
              · rw [hlab] at hIsLam; cases hIsLam
            | dupNeg =>
              rcases hInv with hOut | ⟨_, _, _, _, hIsLam, _⟩
              · rcases slot with _ | s1
                · simp at hit
                · rcases s1 with _ | s2
                  · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢; exact ih env _ _ v (.inl hOut) hit
                  · rcases s2 with _ | _
                    · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit ⊢
                      exact ih env _ _ v (.inl hOut) hit
                    · simp at hit
              · rw [hlab] at hIsLam; cases hIsLam
            | dupPos =>
              rcases hInv with hOut | ⟨_, _, _, _, hIsLam, _⟩
              · rcases slot with _ | _
                · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                  cases hP : lPop (keyFn lamId .dupPos) st with
                  | none => simp [hP] at hit
                  | some pr => simp only [hP] at hit ⊢; exact ih env pr.2 _ v (.inl hOut) hit
                · simp at hit
              · rw [hlab] at hIsLam; cases hIsLam
            | lam =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                rcases hInv with hOut | ⟨xst, ls, noPop, stBase, _, _, _, hR, _, _⟩
                · have hInv' : ∃ xst ls noPop stBase, Readback.label g lamId = some .lam ∧
                      (lamId, xst) ∈ (lamId, st) :: env ∧
                      (∀ (j : Nat) xst', ((lamId, st) :: env)[j]? = some (lamId, xst') → stackEq xst' xst = true) ∧
                      Reach (.port lamId 2) ls noPop ∧
                      stackEq st (applyLocal ls stBase) = true ∧
                      (noPop = true → stackEq stBase xst = true) := by
                    refine ⟨st, [], true, st, hlab, List.mem_cons_self, ?_, hSeed, stackEq_symm (applyLocal_nil_eq st), fun _ => stackEq_refl st⟩
                    intro j xst' hAt
                    cases j with
                    | zero => cases Option.some.inj hAt; exact stackEq_refl st
                    | succ j' => exact (hOut xst' (List.mem_of_getElem? hAt)).elim
                  rw [ih ((lamId, st) :: env) st (.port lamId 2) body (.inr hInv') hB]; rfl
                · obtain ⟨hEq1, _, _⟩ := hAtLam e ls noPop 0 hR hm
                  cases hEq1
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  cases hp : stackPositions useStack env lamId st with
                  | nil => simp [hp] at hit
                  | cons idx tl =>
                    cases tl with
                    | cons _ _ => simp [hp] at hit
                    | nil =>
                      rw [hp] at hit; dsimp only at hit; cases hit
                      obtain ⟨xst0, hAt0, _⟩ := mem_stackPositions.mp (by rw [hp]; exact List.mem_cons_self)
                      rcases hInv with hOut | ⟨xst, ls, noPop, stBase, _, _, hUniq, hR, hStEq, hNoPop⟩
                      · exact (hOut xst0 (List.mem_of_getElem? hAt0)).elim
                      · obtain ⟨_, rfl, rfl⟩ := hAtLam e ls noPop 1 hR hm
                        have hStX : stackEq st xst = true :=
                          stackEq_trans hStEq (stackEq_trans (applyLocal_nil_eq stBase) (hNoPop rfl))
                        have hPos2 : stackPositions u2 env lamId st = [idx] := by
                          have hMem2 : idx ∈ stackPositions u2 env lamId st :=
                            mem_stackPositions.mpr ⟨xst0, hAt0, fun _ =>
                              stackEq_trans (hUniq idx xst0 hAt0) (stackEq_symm hStX)⟩
                          refine UniqueSourceUse.only_one (stackPositions_nodup u2 env lamId st) hMem2 ?_
                          intro j hj
                          obtain ⟨xstJ, hAtJ, hEqJ⟩ := mem_stackPositions.mp hj
                          have hMem1 : j ∈ stackPositions useStack env lamId st :=
                            mem_stackPositions.mpr ⟨xstJ, hAtJ, fun _ => hEqJ (by simp [u2])⟩
                          rw [hp, List.mem_singleton] at hMem1
                          exact hMem1
                        rw [hPos2]
                · simp [classify] at hit
          · -- `i ≠ lamId`
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
            | frc =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                refine ih env st (.port i 1) v ?_ hit
                rcases hInv with hOut | ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩
                · exact .inl hOut
                · exact .inr ⟨xst, ls, noPop, stBase, hIsLam, hM, hU,
                    ((hStep e ls noPop i 0 .frc hR hm hlab hil).2.2.2.1 (.inl rfl)).1 rfl, hSt, hNP⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  refine ih env st (.port i 0) v ?_ hit
                  rcases hInv with hOut | ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩
                  · exact .inl hOut
                  · exact .inr ⟨xst, ls, noPop, stBase, hIsLam, hM, hU,
                      ((hStep e ls noPop i 1 .frc hR hm hlab hil).2.2.2.1 (.inl rfl)).2 rfl, hSt, hNP⟩
                · simp [classify] at hit
            | nfrcPos =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                refine ih env st (.port i 1) v ?_ hit
                rcases hInv with hOut | ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩
                · exact .inl hOut
                · exact .inr ⟨xst, ls, noPop, stBase, hIsLam, hM, hU,
                    ((hStep e ls noPop i 0 .nfrcPos hR hm hlab hil).2.2.2.1 (.inr (.inl rfl))).1 rfl, hSt, hNP⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  refine ih env st (.port i 0) v ?_ hit
                  rcases hInv with hOut | ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩
                  · exact .inl hOut
                  · exact .inr ⟨xst, ls, noPop, stBase, hIsLam, hM, hU,
                      ((hStep e ls noPop i 1 .nfrcPos hR hm hlab hil).2.2.2.1 (.inr (.inl rfl))).2 rfl, hSt, hNP⟩
                · simp [classify] at hit
            | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                refine ih env st (.port i 1) v ?_ hit
                rcases hInv with hOut | ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩
                · exact .inl hOut
                · exact .inr ⟨xst, ls, noPop, stBase, hIsLam, hM, hU,
                    ((hStep e ls noPop i 0 .nfrcNeg hR hm hlab hil).2.2.2.1 (.inr (.inr rfl))).1 rfl, hSt, hNP⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  refine ih env st (.port i 0) v ?_ hit
                  rcases hInv with hOut | ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩
                  · exact .inl hOut
                  · exact .inr ⟨xst, ls, noPop, stBase, hIsLam, hM, hU,
                      ((hStep e ls noPop i 1 .nfrcNeg hR hm hlab hil).2.2.2.1 (.inr (.inr rfl))).2 rfl, hSt, hNP⟩
                · simp [classify] at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hInv' : (∀ xst, (lamId, xst) ∉ (i, st) :: env) ∨
                    ∃ xst ls noPop stBase, Readback.label g lamId = some .lam ∧
                      (lamId, xst) ∈ (i, st) :: env ∧
                      (∀ (j : Nat) xst', ((i, st) :: env)[j]? = some (lamId, xst') → stackEq xst' xst = true) ∧
                      Reach (.port i 2) ls noPop ∧
                      stackEq st (applyLocal ls stBase) = true ∧
                      (noPop = true → stackEq stBase xst = true) := by
                  rcases hInv with hOut | ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩
                  · left; intro xst hm'; rcases List.mem_cons.mp hm' with hEq | htl
                    · exact hil (Prod.mk.inj hEq).1.symm
                    · exact hOut xst htl
                  · right
                    refine ⟨xst, ls, noPop, stBase, hIsLam, List.mem_cons_of_mem _ hM, ?_,
                      (hStep e ls noPop i 0 .lam hR hm hlab hil).1 rfl rfl, hSt, hNP⟩
                    intro j xst' hAt
                    cases j with
                    | zero => exact (hil (Prod.mk.inj (Option.some.inj hAt)).1).elim
                    | succ j' => exact hU j' xst' hAt
                rw [ih ((i, st) :: env) st (.port i 2) body hInv' hB]; rfl
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  have hEqU : stackPositions u2 env i st = stackPositions useStack env i st := by
                    simp [stackPositions, u2, hil]
                  rw [hEqU]; exact hit
                · simp [classify] at hit
            | app =>
              rcases slot with _ | s1
              · simp [classify] at hit
              · rcases s1 with _ | s2
                · simp [classify] at hit
                · rcases s2 with _ | _
                  · simp only [classify] at hit ⊢
                    obtain ⟨fn, hF, hR'⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR'
                    have hF' := ih env st (.port i 0) fn
                      (hInv.elim Or.inl fun ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩ =>
                        Or.inr ⟨xst, ls, noPop, stBase, hIsLam, hM, hU,
                          ((hStep e ls noPop i 2 .app hR hm hlab hil).2.1 rfl rfl).1, hSt, hNP⟩) hF
                    have hA' := ih env st (.port i 1) arg
                      (hInv.elim Or.inl fun ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩ =>
                        Or.inr ⟨xst, ls, noPop, stBase, hIsLam, hM, hU,
                          ((hStep e ls noPop i 2 .app hR hm hlab hil).2.1 rfl rfl).2, hSt, hNP⟩) hA
                    rw [hF', hA']; rfl
                  · simp [classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [classify] at hit ⊢
                obtain ⟨fn, hF, hR'⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR'
                have hF' := ih env st (.port i 2) fn
                  (hInv.elim Or.inl fun ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩ =>
                    Or.inr ⟨xst, ls, noPop, stBase, hIsLam, hM, hU,
                      ((hStep e ls noPop i 0 .lapp hR hm hlab hil).2.2.1 rfl rfl).1, hSt, hNP⟩) hF
                have hA' := ih env st (.port i 1) arg
                  (hInv.elim Or.inl fun ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩ =>
                    Or.inr ⟨xst, ls, noPop, stBase, hIsLam, hM, hU,
                      ((hStep e ls noPop i 0 .lapp hR hm hlab hil).2.2.1 rfl rfl).2, hSt, hNP⟩) hA
                rw [hF', hA']; rfl
              · simp [classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · simp at hit
              · rcases s1 with _ | s2
                · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                  refine ih env _ (.port i 0) v ?_ hit
                  rcases hInv with hOut | ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩
                  · exact .inl hOut
                  · have hSt' : stackEq (lPush (keyFn i .dupNeg) false st)
                        (applyLocal (lPush (keyFn i .dupNeg) false ls) stBase) = true := by
                      have h1 : stackEq (lPush (keyFn i .dupNeg) false st)
                          (lPush (keyFn i .dupNeg) false (applyLocal ls stBase)) = true := by
                        rw [stackEq_iff]; intro l; rw [lGet_lPush, lGet_lPush]
                        split <;> simp [(stackEq_iff _ _).mp hSt]
                      exact stackEq_trans h1 (applyLocal_lPush_eq ls stBase _ false)
                    exact .inr ⟨xst, _, noPop, stBase, hIsLam, hM, hU,
                      ((hStep e ls noPop i 1 .dupNeg hR hm hlab hil).2.2.2.2.1 rfl).1 rfl, hSt', hNP⟩
                · rcases s2 with _ | _
                  · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit ⊢
                    refine ih env _ (.port i 0) v ?_ hit
                    rcases hInv with hOut | ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩
                    · exact .inl hOut
                    · have hSt' : stackEq (lPush (keyFn i .dupNeg) true st)
                          (applyLocal (lPush (keyFn i .dupNeg) true ls) stBase) = true := by
                        have h1 : stackEq (lPush (keyFn i .dupNeg) true st)
                            (lPush (keyFn i .dupNeg) true (applyLocal ls stBase)) = true := by
                          rw [stackEq_iff]; intro l; rw [lGet_lPush, lGet_lPush]
                          split <;> simp [(stackEq_iff _ _).mp hSt]
                        exact stackEq_trans h1 (applyLocal_lPush_eq ls stBase _ true)
                      exact .inr ⟨xst, _, noPop, stBase, hIsLam, hM, hU,
                        ((hStep e ls noPop i 2 .dupNeg hR hm hlab hil).2.2.2.2.1 rfl).2 rfl, hSt', hNP⟩
                  · simp at hit
            | dupPos =>
              rcases slot with _ | _
              · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                cases hP : lPop (keyFn i .dupPos) st with
                | none => simp [hP] at hit
                | some pair =>
                  rcases pair with ⟨b, st'⟩
                  simp only [hP] at hit ⊢
                  refine ih env st' (.port i (if b then 2 else 1)) v ?_ hit
                  rcases hInv with hOut | ⟨xst, ls, noPop, stBase, hIsLam, hM, hU, hR, hSt, hNP⟩
                  · exact .inl hOut
                  · obtain ⟨tl, hGetSt, rfl⟩ := lPop_eq_some_iff.mp hP
                    cases hPL : lPop (keyFn i .dupPos) ls with
                    | some prL =>
                      rcases prL with ⟨bL, ls'⟩
                      obtain ⟨stA, hPopA, hEqA⟩ := applyLocal_lPop_some_eq hPL stBase
                      obtain ⟨tlA, hGetA, rfl⟩ := lPop_eq_some_iff.mp hPopA
                      have hEqTop : b :: tl = bL :: tlA := by
                        rw [← hGetSt, ← hGetA]; exact (stackEq_iff _ _).mp hSt _
                      obtain ⟨rfl, rfl⟩ := List.cons.inj hEqTop
                      have hSt' : stackEq (lSet st (keyFn i .dupPos) tl) (applyLocal ls' stBase) = true := by
                        have h1 : stackEq (lSet st (keyFn i .dupPos) tl)
                            (lSet (applyLocal ls stBase) (keyFn i .dupPos) tl) = true := by
                          rw [stackEq_iff]; intro l; rw [lGet_lSet, lGet_lSet]
                          split <;> simp [(stackEq_iff _ _).mp hSt]
                        exact stackEq_trans h1 hEqA
                      exact .inr ⟨xst, ls', noPop, stBase, hIsLam, hM, hU,
                        ((hStep e ls noPop i 0 .dupPos hR hm hlab hil).2.2.2.2.2 rfl rfl).1 b ls' hPL, hSt', hNP⟩
                    | none =>
                      obtain ⟨hAtB, hSetB⟩ := applyLocal_lPop_none_eq hPL stBase
                      have hSt' : stackEq (lSet st (keyFn i .dupPos) tl)
                          (applyLocal ls (lSet stBase (keyFn i .dupPos) tl)) = true := by
                        have h1 : stackEq (lSet st (keyFn i .dupPos) tl)
                            (lSet (applyLocal ls stBase) (keyFn i .dupPos) tl) = true := by
                          rw [stackEq_iff]; intro l; rw [lGet_lSet, lGet_lSet]
                          split <;> simp [(stackEq_iff _ _).mp hSt]
                        exact stackEq_trans h1 (hSetB tl)
                      have hBr := ((hStep e ls noPop i 0 .dupPos hR hm hlab hil).2.2.2.2.2 rfl rfl).2 hPL
                      exact .inr ⟨xst, ls, false, lSet stBase (keyFn i .dupPos) tl, hIsLam, hM, hU,
                        by cases b with | false => exact hBr.1 | true => exact hBr.2, hSt', fun h => by cases h⟩
              · simp at hit

/-- Dynamic scope upgrade: any stack-balanced physical lambda `lamId` can have `useStack lamId`
    upgraded to `true` at the exact same fuel! -/
theorem stackRead_upgrade_balanced {useStack : Nat → Bool} {r : RefState} {v : Term}
    {lamId : Nat} {avoid? : Option Nat}
    (hBal : isStackBalancedLamAway r lamId avoid? = true)
    (hs : stackReadWith useStack r v) :
    stackReadWith (fun m => if m = lamId then true else useStack m) r v := by
  unfold isStackBalancedLamAway at hBal
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hBal
  rcases hBal with ⟨⟨hSeed, hCl⟩, hOk⟩
  let stS := expandLamBody r lamId (4 * r.net.nodes.length + 4) [(.port lamId 2, [], true)]
  let Reach : Endpoint → FanStack (Option ForkKey) → Bool → Prop := fun e ls np => (e, ls, np) ∈ stS
  have hStep : ∀ e ls noPop i slot tag, Reach e ls noPop → Readback.mate r.net e = some (.port i slot) →
      Readback.label r.net i = some tag → i ≠ lamId →
      (tag = .lam → slot = 0 → Reach (.port i 2) ls noPop) ∧
      (tag = .app → slot = 2 → Reach (.port i 0) ls noPop ∧ Reach (.port i 1) ls noPop) ∧
      (tag = .lapp → slot = 0 → Reach (.port i 2) ls noPop ∧ Reach (.port i 1) ls noPop) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → Reach (.port i 1) ls noPop) ∧ (slot = 1 → Reach (.port i 0) ls noPop)) ∧
      (tag = .dupNeg → (slot = 1 → Reach (.port i 0) (lPush (labelKey r i .dupNeg) false ls) noPop) ∧
                       (slot = 2 → Reach (.port i 0) (lPush (labelKey r i .dupNeg) true ls) noPop)) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (labelKey r i .dupPos) ls = some (b, ls') → Reach (.port i (if b then 2 else 1)) ls' noPop) ∧
        (lPop (labelKey r i .dupPos) ls = none → Reach (.port i 1) ls false ∧ Reach (.port i 2) ls false)) := by
    intro e ls noPop i slot tag hIn hm hlab hne
    have hAll := hCl (e, ls, noPop) hIn
    have hNeB : (i == lamId) = false := beq_eq_false_iff_ne.mpr hne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl rfl; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab])
    · rintro rfl rfl
      exact ⟨hAll _ (by simp [lamBodyStep, hm, hNeB, hlab]), hAll _ (by simp [lamBodyStep, hm, hNeB, hlab])⟩
    · rintro rfl rfl
      exact ⟨hAll _ (by simp [lamBodyStep, hm, hNeB, hlab]), hAll _ (by simp [lamBodyStep, hm, hNeB, hlab])⟩
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun hs => by subst hs; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab]),
               fun hs => by subst hs; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab])⟩
      · exact ⟨fun hs => by subst hs; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab]),
               fun hs => by subst hs; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab])⟩
      · exact ⟨fun hs => by subst hs; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab]),
               fun hs => by subst hs; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab])⟩
    · rintro rfl
      exact ⟨fun hs => by subst hs; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab]),
             fun hs => by subst hs; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab])⟩
    · rintro rfl rfl
      exact ⟨fun b ls' hP => hAll _ (by simp [lamBodyStep, hm, hNeB, hlab, hP]),
             fun hN => ⟨hAll _ (by simp [lamBodyStep, hm, hNeB, hlab, hN]),
                        hAll _ (by simp [lamBodyStep, hm, hNeB, hlab, hN])⟩⟩
  have hAtLam : ∀ e ls noPop slot, Reach e ls noPop → Readback.mate r.net e = some (.port lamId slot) →
      slot = 1 ∧ ls = [] ∧ noPop = true := by
    intro e ls noPop slot hIn hm
    have h := hOk (e, ls, noPop) hIn
    rw [hm] at h
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨fuel, hit⟩ := hs
  exact ⟨fuel, stackRead_upgrade_balanced_aux Reach hSeed hStep hAtLam fuel [] [] (.pin 0) v
    (.inl fun _ hm => nomatch hm) hit⟩

private theorem stackRead_downgrade_aux [DecidableEq K]
    {g : Net Tag} {keyFn : Nat → Tag → K} {useStack : Nat → Bool} {lamId : Nat}
    (Reach : Endpoint → Prop)
    (hSeed : Reach (.port lamId 2))
    (hStep : ∀ e i slot tag, Reach e → Readback.mate g e = some (.port i slot) →
      Readback.label g i = some tag → i ≠ lamId →
      (tag = .lam → slot = 0 → Reach (.port i 2)) ∧
      (tag = .app → slot = 2 → Reach (.port i 0) ∧ Reach (.port i 1)) ∧
      (tag = .lapp → slot = 0 → Reach (.port i 2) ∧ Reach (.port i 1)) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → Reach (.port i 1)) ∧ (slot = 1 → Reach (.port i 0))) ∧
      (tag = .dupNeg → (slot = 1 → Reach (.port i 0)) ∧ (slot = 2 → Reach (.port i 0))) ∧
      (tag = .dupPos → slot = 0 → Reach (.port i 1) ∧ Reach (.port i 2)))
    (hNoEntry : ∀ e, Reach e → Readback.mate g e ≠ some (.port lamId 0))
    (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K) (e : Endpoint) (v : Term)
    (hInv : (∀ xst, (lamId, xst) ∉ env) ∨
      (Readback.label g lamId = some .lam ∧ Reach e ∧ ∃ idx, positions (env.map Prod.fst) lamId = [idx]))
    (hit : rawStackRead useStack g keyFn fuel env st e = some v) :
    rawStackRead (fun m => if m = lamId then false else useStack m) g keyFn fuel env st e = some v := by
  let u2 := fun m => if m = lamId then false else useStack m
  induction fuel generalizing env st e v with
  | zero => cases hit
  | succ k ih =>
    rw [rawStackRead_succ] at hit ⊢
    unfold stackMove at hit ⊢
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port i slot =>
        simp only [hm] at hit ⊢
        cases hlab : Readback.label g i with
        | none => simp only [hlab] at hit; rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
        | some tag =>
          simp only [hlab] at hit ⊢
          by_cases hil : i = lamId
          · subst i
            cases tag with
            | lam =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                rcases hInv with hOut | ⟨_, hR, _⟩
                · have hPos : positions (((lamId, st) :: env).map Prod.fst) lamId = [0] := by
                    have hNil : positions (env.map Prod.fst) lamId = [] := by
                      cases hp : positions (env.map Prod.fst) lamId with
                      | nil => rfl
                      | cons j _ =>
                        have hAt : (env.map Prod.fst)[j]? = some lamId :=
                          NativeBalancedFanRead.mem_positions.mp (by rw [hp]; exact List.mem_cons_self)
                        rw [List.getElem?_map, Option.map_eq_some_iff] at hAt
                        obtain ⟨⟨x, xst⟩, hAtE, rfl⟩ := hAt
                        exact (hOut xst (List.mem_of_getElem? hAtE)).elim
                    have hMem : 0 ∈ positions (((lamId, st) :: env).map Prod.fst) lamId :=
                      NativeBalancedFanRead.mem_positions.mpr rfl
                    refine UniqueSourceUse.only_one (positions_nodup _ lamId) hMem ?_
                    intro j hj
                    cases j with
                    | zero => rfl
                    | succ j' =>
                      have hAt := NativeBalancedFanRead.mem_positions.mp hj
                      have hIn : j' ∈ positions (env.map Prod.fst) lamId := NativeBalancedFanRead.mem_positions.mpr hAt
                      rw [hNil] at hIn; cases hIn
                  rw [ih ((lamId, st) :: env) st (.port lamId 2) body (.inr ⟨hlab, hSeed, 0, hPos⟩) hB]; rfl
                · exact (hNoEntry e hR hm).elim
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  cases hp : stackPositions useStack env lamId st with
                  | nil => simp [hp] at hit
                  | cons idx tl =>
                    cases tl with
                    | cons _ _ => simp [hp] at hit
                    | nil =>
                      rw [hp] at hit; dsimp only at hit; cases hit
                      obtain ⟨xst0, hAt0, _⟩ := mem_stackPositions.mp (by rw [hp]; exact List.mem_cons_self)
                      rcases hInv with hOut | ⟨_, _, idx', hPos⟩
                      · exact (hOut xst0 (List.mem_of_getElem? hAt0)).elim
                      · have hMem : idx ∈ positions (env.map Prod.fst) lamId :=
                          NativeBalancedFanRead.mem_positions.mpr (by rw [List.getElem?_map, hAt0]; rfl)
                        rw [hPos, List.mem_singleton] at hMem
                        subst hMem
                        simp [stackPositions, hPos]
                · simp [classify] at hit
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
            | frc | nfrcPos | nfrcNeg =>
              rcases hInv with hOut | ⟨hIsLam, _⟩
              · rcases slot with _ | s1
                · simp only [classify] at hit ⊢; exact ih env st _ v (.inl hOut) hit
                · rcases s1 with _ | _
                  · simp only [classify] at hit ⊢; exact ih env st _ v (.inl hOut) hit
                  · simp [classify] at hit
              · rw [hlab] at hIsLam; cases hIsLam
            | app =>
              rcases hInv with hOut | ⟨hIsLam, _⟩
              · rcases slot with _ | s1
                · simp [classify] at hit
                · rcases s1 with _ | s2
                  · simp [classify] at hit
                  · rcases s2 with _ | _
                    · simp only [classify] at hit ⊢
                      obtain ⟨fn, hF, hR'⟩ := Option.bind_eq_some_iff.mp hit
                      obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR'
                      rw [ih env st _ fn (.inl hOut) hF, ih env st _ arg (.inl hOut) hA]; rfl
                    · simp [classify] at hit
              · rw [hlab] at hIsLam; cases hIsLam
            | lapp =>
              rcases hInv with hOut | ⟨hIsLam, _⟩
              · rcases slot with _ | _
                · simp only [classify] at hit ⊢
                  obtain ⟨fn, hF, hR'⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR'
                  rw [ih env st _ fn (.inl hOut) hF, ih env st _ arg (.inl hOut) hA]; rfl
                · simp [classify] at hit
              · rw [hlab] at hIsLam; cases hIsLam
            | dupNeg =>
              rcases hInv with hOut | ⟨hIsLam, _⟩
              · rcases slot with _ | s1
                · simp at hit
                · rcases s1 with _ | s2
                  · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢; exact ih env _ _ v (.inl hOut) hit
                  · rcases s2 with _ | _
                    · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit ⊢
                      exact ih env _ _ v (.inl hOut) hit
                    · simp at hit
              · rw [hlab] at hIsLam; cases hIsLam
            | dupPos =>
              rcases hInv with hOut | ⟨hIsLam, _⟩
              · rcases slot with _ | _
                · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                  cases hP : lPop (keyFn lamId .dupPos) st with
                  | none => simp [hP] at hit
                  | some pr => simp only [hP] at hit ⊢; exact ih env pr.2 _ v (.inl hOut) hit
                · simp at hit
              · rw [hlab] at hIsLam; cases hIsLam
          · -- `i ≠ lamId`
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
            | frc =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                refine ih env st (.port i 1) v ?_ hit
                rcases hInv with hOut | ⟨hL, hR, hP⟩
                · exact .inl hOut
                · exact .inr ⟨hL, ((hStep e i 0 .frc hR hm hlab hil).2.2.2.1 (.inl rfl)).1 rfl, hP⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  refine ih env st (.port i 0) v ?_ hit
                  rcases hInv with hOut | ⟨hL, hR, hP⟩
                  · exact .inl hOut
                  · exact .inr ⟨hL, ((hStep e i 1 .frc hR hm hlab hil).2.2.2.1 (.inl rfl)).2 rfl, hP⟩
                · simp [classify] at hit
            | nfrcPos =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                refine ih env st (.port i 1) v ?_ hit
                rcases hInv with hOut | ⟨hL, hR, hP⟩
                · exact .inl hOut
                · exact .inr ⟨hL, ((hStep e i 0 .nfrcPos hR hm hlab hil).2.2.2.1 (.inr (.inl rfl))).1 rfl, hP⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  refine ih env st (.port i 0) v ?_ hit
                  rcases hInv with hOut | ⟨hL, hR, hP⟩
                  · exact .inl hOut
                  · exact .inr ⟨hL, ((hStep e i 1 .nfrcPos hR hm hlab hil).2.2.2.1 (.inr (.inl rfl))).2 rfl, hP⟩
                · simp [classify] at hit
            | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                refine ih env st (.port i 1) v ?_ hit
                rcases hInv with hOut | ⟨hL, hR, hP⟩
                · exact .inl hOut
                · exact .inr ⟨hL, ((hStep e i 0 .nfrcNeg hR hm hlab hil).2.2.2.1 (.inr (.inr rfl))).1 rfl, hP⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  refine ih env st (.port i 0) v ?_ hit
                  rcases hInv with hOut | ⟨hL, hR, hP⟩
                  · exact .inl hOut
                  · exact .inr ⟨hL, ((hStep e i 1 .nfrcNeg hR hm hlab hil).2.2.2.1 (.inr (.inr rfl))).2 rfl, hP⟩
                · simp [classify] at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hInv' : (∀ xst, (lamId, xst) ∉ (i, st) :: env) ∨
                    (Readback.label g lamId = some .lam ∧ Reach (.port i 2) ∧ ∃ idx, positions (((i, st) :: env).map Prod.fst) lamId = [idx]) := by
                  rcases hInv with hOut | ⟨hL, hR, idx, hP⟩
                  · left; intro xst hm'; rcases List.mem_cons.mp hm' with hEq | htl
                    · exact hil (Prod.mk.inj hEq).1.symm
                    · exact hOut xst htl
                  · right
                    refine ⟨hL, (hStep e i 0 .lam hR hm hlab hil).1 rfl rfl, idx + 1, ?_⟩
                    have hAtIdx : (env.map Prod.fst)[idx]? = some lamId :=
                      NativeBalancedFanRead.mem_positions.mp (by rw [hP]; exact List.mem_cons_self)
                    have hMem : idx + 1 ∈ positions (((i, st) :: env).map Prod.fst) lamId :=
                      NativeBalancedFanRead.mem_positions.mpr hAtIdx
                    refine UniqueSourceUse.only_one (positions_nodup _ lamId) hMem ?_
                    intro j hj
                    cases j with
                    | zero =>
                      have hAt := NativeBalancedFanRead.mem_positions.mp hj
                      exact (hil (Option.some.inj hAt)).elim
                    | succ j' =>
                      have hAtJ : (((i, st) :: env).map Prod.fst)[j' + 1]? = some lamId :=
                        NativeBalancedFanRead.mem_positions.mp hj
                      have hIn : j' ∈ positions (env.map Prod.fst) lamId :=
                        NativeBalancedFanRead.mem_positions.mpr hAtJ
                      rw [hP, List.mem_singleton] at hIn
                      exact congrArg (· + 1) hIn
                rw [ih ((i, st) :: env) st (.port i 2) body hInv' hB]; rfl
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  have hEqU : stackPositions u2 env i st = stackPositions useStack env i st := by
                    simp [stackPositions, u2, hil]
                  rw [hEqU]; exact hit
                · simp [classify] at hit
            | app =>
              rcases slot with _ | s1
              · simp [classify] at hit
              · rcases s1 with _ | s2
                · simp [classify] at hit
                · rcases s2 with _ | _
                  · simp only [classify] at hit ⊢
                    obtain ⟨fn, hF, hR'⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR'
                    have hInv0 : (∀ xst, (lamId, xst) ∉ env) ∨
                        (Readback.label g lamId = some .lam ∧ Reach (.port i 0) ∧ ∃ idx, positions (env.map Prod.fst) lamId = [idx]) :=
                      hInv.elim Or.inl (fun ⟨hL, hR, hP⟩ => Or.inr ⟨hL, ((hStep e i 2 .app hR hm hlab hil).2.1 rfl rfl).1, hP⟩)
                    have hInv1 : (∀ xst, (lamId, xst) ∉ env) ∨
                        (Readback.label g lamId = some .lam ∧ Reach (.port i 1) ∧ ∃ idx, positions (env.map Prod.fst) lamId = [idx]) :=
                      hInv.elim Or.inl (fun ⟨hL, hR, hP⟩ => Or.inr ⟨hL, ((hStep e i 2 .app hR hm hlab hil).2.1 rfl rfl).2, hP⟩)
                    rw [ih env st (.port i 0) fn hInv0 hF, ih env st (.port i 1) arg hInv1 hA]; rfl
                  · simp [classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [classify] at hit ⊢
                obtain ⟨fn, hF, hR'⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR'
                have hInv2 : (∀ xst, (lamId, xst) ∉ env) ∨
                    (Readback.label g lamId = some .lam ∧ Reach (.port i 2) ∧ ∃ idx, positions (env.map Prod.fst) lamId = [idx]) :=
                  hInv.elim Or.inl (fun ⟨hL, hR, hP⟩ => Or.inr ⟨hL, ((hStep e i 0 .lapp hR hm hlab hil).2.2.1 rfl rfl).1, hP⟩)
                have hInv1 : (∀ xst, (lamId, xst) ∉ env) ∨
                    (Readback.label g lamId = some .lam ∧ Reach (.port i 1) ∧ ∃ idx, positions (env.map Prod.fst) lamId = [idx]) :=
                  hInv.elim Or.inl (fun ⟨hL, hR, hP⟩ => Or.inr ⟨hL, ((hStep e i 0 .lapp hR hm hlab hil).2.2.1 rfl rfl).2, hP⟩)
                rw [ih env st (.port i 2) fn hInv2 hF, ih env st (.port i 1) arg hInv1 hA]; rfl
              · simp [classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · simp at hit
              · rcases s1 with _ | s2
                · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                  exact ih env _ (.port i 0) v
                    (hInv.elim .inl (fun ⟨hL, hR, hP⟩ => .inr ⟨hL, ((hStep e i 1 .dupNeg hR hm hlab hil).2.2.2.2.1 rfl).1 rfl, hP⟩)) hit
                · rcases s2 with _ | _
                  · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit ⊢
                    exact ih env _ (.port i 0) v
                      (hInv.elim .inl (fun ⟨hL, hR, hP⟩ => .inr ⟨hL, ((hStep e i 2 .dupNeg hR hm hlab hil).2.2.2.2.1 rfl).2 rfl, hP⟩)) hit
                  · simp at hit
            | dupPos =>
              rcases slot with _ | _
              · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                cases hP : lPop (keyFn i .dupPos) st with
                | none => simp [hP] at hit
                | some pair =>
                  rcases pair with ⟨b, st'⟩
                  simp only [hP] at hit ⊢
                  refine ih env st' (.port i (if b then 2 else 1)) v ?_ hit
                  rcases hInv with hOut | ⟨hL, hR, hPos⟩
                  · exact .inl hOut
                  · have hBr := (hStep e i 0 .dupPos hR hm hlab hil).2.2.2.2.2 rfl rfl
                    exact .inr ⟨hL, by cases b with | false => exact hBr.1 | true => exact hBr.2, hPos⟩
              · simp at hit

/-- Dynamic scope downgrade: any non-self-nested physical lambda `lamId` can have `useStack lamId`
    downgraded back to `false` at the exact same fuel! -/
theorem stackRead_downgrade_nonSelfNested {useStack : Nat → Bool} {r : RefState} {v : Term}
    {lamId : Nat} (hNon : isNonSelfNestedLam r.net lamId = true)
    (hs : stackReadWith useStack r v) :
    stackReadWith (fun m => if m = lamId then false else useStack m) r v := by
  unfold isNonSelfNestedLam at hNon
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, bne_iff_ne] at hNon
  rcases hNon with ⟨⟨hSeed, hCl⟩, hNo0⟩
  let reach := expandOut r.net lamId lamId (3 * r.net.nodes.length + 2) [.port lamId 2]
  let Reach : Endpoint → Prop := fun e => e ∈ reach
  have hStep : ∀ e i slot tag, Reach e → Readback.mate r.net e = some (.port i slot) →
      Readback.label r.net i = some tag → i ≠ lamId →
      (tag = .lam → slot = 0 → Reach (.port i 2)) ∧
      (tag = .app → slot = 2 → Reach (.port i 0) ∧ Reach (.port i 1)) ∧
      (tag = .lapp → slot = 0 → Reach (.port i 2) ∧ Reach (.port i 1)) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → Reach (.port i 1)) ∧ (slot = 1 → Reach (.port i 0))) ∧
      (tag = .dupNeg → (slot = 1 → Reach (.port i 0)) ∧ (slot = 2 → Reach (.port i 0))) ∧
      (tag = .dupPos → slot = 0 → Reach (.port i 1) ∧ Reach (.port i 2)) := by
    intro e i slot tag hIn hm hlab hne
    have hAll := hCl e hIn
    have hNeB : (i == lamId) = false := beq_eq_false_iff_ne.mpr hne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl rfl; exact hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab])
    · rintro rfl rfl
      exact ⟨hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab]), hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab])⟩
    · rintro rfl rfl
      exact ⟨hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab]), hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab])⟩
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun hs => by subst hs; exact hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab]),
               fun hs => by subst hs; exact hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab])⟩
      · exact ⟨fun hs => by subst hs; exact hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab]),
               fun hs => by subst hs; exact hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab])⟩
      · exact ⟨fun hs => by subst hs; exact hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab]),
               fun hs => by subst hs; exact hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab])⟩
    · rintro rfl
      exact ⟨fun hs => by subst hs; exact hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab]),
             fun hs => by subst hs; exact hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab])⟩
    · rintro rfl rfl
      exact ⟨hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab]), hAll _ (by simp [readStepEndpoints, hm, hNeB, hlab])⟩
  obtain ⟨fuel, hit⟩ := hs
  exact ⟨fuel, stackRead_downgrade_aux Reach hSeed hStep hNo0 fuel [] [] (.pin 0) v
    (.inl fun _ hm => nomatch hm) hit⟩

end ScopeUpgradeDowngrade

/-! ### 0.5 Shared Net Helpers, `labelKey` Evolution & Generic Pendant-Plug Wire Engine -/

section KeyAndWireInfra

private theorem other_unique {g : Net Tag} (reg : Regular g) {x y z : Endpoint}
    (w : g.HasWire x y) (v : g.HasWire x z) : y = z :=
  Option.some.inj ((ReadbackSockets.mate_of_wire reg w).symm.trans (ReadbackSockets.mate_of_wire reg v))

private theorem aux_of {g : Net Tag} (reg : Regular g) {i k : Nat} {t : Tag} {s : Endpoint}
    (node : (i, t) ∈ g.nodes) (w : g.HasWire s (.port i k)) (nz : k ≠ 0) :
    ∃ b : Bool, k = b.toNat + 1 := by
  have le := FanNativeWires.slot_of_wire reg node w.symm
  have width : t.aux.length ≤ 2 := by cases t <;> decide
  by_cases one : k = 1
  · exact ⟨false, one⟩
  · exact ⟨true, by change k = 2; omega⟩

private theorem aux_unary {g : Net Tag} (reg : Regular g) {i k : Nat} {t : Tag} {s : Endpoint}
    (node : (i, t) ∈ g.nodes) (w : g.HasWire s (.port i k))
    (hlen : t.aux.length = 1) (nz : k ≠ 0) : k = 1 := by
  have le := FanNativeWires.slot_of_wire reg node w.symm
  omega

private theorem refFire_source_eq {o : Oracle} {r s : RefState} {f : Frame}
    (fire : RefFire o r f s) : s.source? = r.source? := by
  unfold RefState.source?; rw [fire.initialNet_eq]

private theorem refFire_placement_eq {o : Oracle} {r s : RefState} {f : Frame}
    (fire : RefFire o r f s) :
    SourcePlacementRecovery.placement s = SourcePlacementRecovery.placement r := by
  unfold SourcePlacementRecovery.placement; rw [fire.initialNet_eq]

private theorem extract_surviving {α : Type} (base : TotalProducerHistory.Seed α) (g : Net Tag)
    (f : Frame) (fs : List Frame) (i : Nat) (tag : Tag)
    (hlt : i < f.before.nextId) (hp : i ≠ f.positiveId) (hn : i ≠ f.negativeId) :
    TotalProducerHistory.extract base g (f :: fs) i tag =
      TotalProducerHistory.extract base g fs i tag := by
  have hne : (i != f.positiveId && i != f.negativeId) = true := by simp [hp, hn]
  rw [TotalProducerHistory.extract, if_pos hlt]
  change (if (i != f.positiveId && i != f.negativeId) = true then some () else none) >>=
    (fun _ => TotalProducerHistory.extract base g fs i tag) = _
  rw [if_pos hne]; rfl

private theorem extract_born {α : Type} (base : TotalProducerHistory.Seed α) (g : Net Tag)
    (f : Frame) (fs : List Frame) (slot : Nat) (tag : Tag) (rhs : Net Tag)
    (trP trN : TotalProducerHistory.Tree α)
    (hRhs : TotalProducerHistory.rhs f.action = some rhs)
    (hLook : rhs.nodes.lookup slot = some tag)
    (hTrP : TotalProducerHistory.extract base g fs f.positiveId f.action.positive = some trP)
    (hTrN : TotalProducerHistory.extract base g fs f.negativeId f.action.negative = some trN) :
    TotalProducerHistory.extract base g (f :: fs) (f.before.nextId + slot) tag =
      some (.output f.action slot trP trN) := by
  have hNotLt : ¬ f.before.nextId + slot < f.before.nextId := by omega
  have hSub : f.before.nextId + slot - f.before.nextId = slot := by omega
  rw [TotalProducerHistory.extract, if_neg hNotLt]
  change (TotalProducerHistory.rhs f.action >>= fun patch =>
    (if (patch.nodes.lookup (f.before.nextId + slot - f.before.nextId) == some tag) = true
      then some () else none) >>= fun _ =>
      TotalProducerHistory.extract base g fs f.positiveId f.action.positive >>= fun x =>
        TotalProducerHistory.extract base g fs f.negativeId f.action.negative >>= fun y =>
          some (TotalProducerHistory.Tree.output f.action (f.before.nextId + slot - f.before.nextId) x y)) = _
  rw [hSub, hRhs]
  change (if (rhs.nodes.lookup slot == some tag) = true then some () else none) >>= (fun _ =>
    TotalProducerHistory.extract base g fs f.positiveId f.action.positive >>= fun x =>
      TotalProducerHistory.extract base g fs f.negativeId f.action.negative >>= fun y =>
        some (TotalProducerHistory.Tree.output f.action slot x y)) = _
  rw [hLook, beq_self_eq_true, if_pos rfl]
  change (TotalProducerHistory.extract base g fs f.positiveId f.action.positive >>= fun x =>
    TotalProducerHistory.extract base g fs f.negativeId f.action.negative >>= fun y =>
      some (TotalProducerHistory.Tree.output f.action slot x y)) = _
  rw [hTrP, hTrN]; rfl

theorem labelKey_surviving {o : Oracle} {r s : RefState} {f : Frame}
    (fire : RefFire o r f s) {i : Nat} {tag : Tag}
    (hlt : i < r.net.nextId) (hp : i ≠ f.positiveId) (hn : i ≠ f.negativeId) :
    labelKey s i tag = labelKey r i tag := by
  have hBefore : f.before = r.net := by cases fire; rfl
  have hPast : s.past = f :: r.past := by cases fire; rfl
  have hRec : record s i tag = record r i tag := by
    unfold record
    rw [refFire_source_eq fire]
    congr 1; funext src
    unfold CompleteMeetingKeys.vertex
    rw [refFire_placement_eq fire, fire.initialNet_eq, hPast]
    exact extract_surviving _ _ _ _ _ _ (hBefore ▸ hlt) hp hn
  unfold labelKey key; rw [hRec]

private theorem born_vertex {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r : RefState} {p n slot : Nat} {a b tag : Tag} {rhs : Net Tag}
    (pre : Steps (RefStep o) k (refInit A t) r)
    (cut : ActiveAt nativeSignature r.net p n a b)
    (rule : nativeRhs (o r p n) a b = some rhs)
    (hLook : rhs.nodes.lookup slot = some tag) :
    ∃ trP trN,
      CompleteMeetingKeys.vertex t r p a = some trP ∧
      CompleteMeetingKeys.vertex t r n b = some trN ∧
      CompleteMeetingKeys.vertex t
        ⟨contract nativeSignature r.net p n a b rhs, frameOf o r p n a b :: r.past⟩
        (r.net.nextId + slot) tag =
        some (.output (frameOf o r p n a b).action slot trP trN) := by
  have hPl := refFire_placement_eq (RefFire.fire cut rule)
  have hInit := (RefFire.fire cut rule).initialNet_eq
  obtain ⟨trP, hTrP⟩ := (CompleteMeetingKeys.resident ct pre).mp cut.2.1
  obtain ⟨trN, hTrN⟩ := (CompleteMeetingKeys.resident ct pre).mp cut.2.2.1
  have hRhs : TotalProducerHistory.rhs (frameOf o r p n a b).action = some rhs := by
    unfold TotalProducerHistory.rhs frameOf actionOf
    by_cases hFan : a = .dupPos ∧ b = .dupNeg
    · rcases hFan with ⟨rfl, rfl⟩; simpa using rule
    · have hNe : (a == .dupPos && b == .dupNeg) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases ha : a = .dupPos
        · exact .inr (fun hb => hFan ⟨ha, hb⟩)
        · exact .inl ha
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
      cases hBit : o r p n
      · simpa [hBit] using rule
      · rw [oracle_irrelevant_off_fans a b hFan]; simpa [hBit] using rule
  refine ⟨trP, trN, hTrP, hTrN, ?_⟩
  unfold CompleteMeetingKeys.vertex at hTrP hTrN ⊢
  rw [hPl, hInit]
  exact extract_born _ _ (frameOf o r p n a b) r.past slot tag rhs trP trN hRhs hLook hTrP hTrN

theorem labelKey_negFan_born {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r s : RefState} {f : Frame}
    (pre : Steps (RefStep o) k (refInit A t) r) (fire : RefFire o r f s)
    {a tag : Tag} {slot : Nat} {rhs : Net Tag}
    (hPos : f.action.positive = a) (hNotDupPos : a ≠ .dupPos)
    (hNeg : f.action.negative = .dupNeg) (hFan : nativeFan tag = true)
    (hRule : nativeRhs false a .dupNeg = some rhs) (hLook : rhs.nodes.lookup slot = some tag) :
    labelKey s (r.net.nextId + slot) tag = labelKey r f.negativeId .dupNeg := by
  have hSrcR : r.source? = some t := RefState.source_of_steps ct pre
  have hSrcS : s.source? = some t := (refFire_source_eq fire).trans hSrcR
  cases fire with
  | @fire p n a' b' rhs' cut rule =>
    have ha : a' = a := hPos; have hb : b' = .dupNeg := hNeg; subst a'; subst b'
    have hRhsEq : rhs' = rhs := by
      have r0 : nativeRhs false a .dupNeg = some rhs' := by
        cases hBit : o r p n
        · simpa [hBit] using rule
        · rw [oracle_irrelevant_off_fans a .dupNeg (fun h => hNotDupPos h.1)]; simpa [hBit] using rule
      exact Option.some.inj (r0.symm.trans hRule)
    subst rhs'
    obtain ⟨trP, trN, _, hTrN, hVtx⟩ := born_vertex ct pre cut rule hLook
    have hPair : (frameOf o r p n a .dupNeg).action.pairing = none := by simp [frameOf, actionOf, hNotDupPos]
    have hActPos : (frameOf o r p n a .dupNeg).action.positive = a := rfl
    have hActNeg : (frameOf o r p n a .dupNeg).action.negative = .dupNeg := rfl
    unfold labelKey key record
    rw [hSrcS, hSrcR, hFan]
    simp only [nativeFan, beq_self_eq_true, Bool.or_true, ↓reduceIte, Option.bind_some]
    rw [hVtx]
    change Option.map Prod.fst (fork (.output (frameOf o r p n a .dupNeg).action slot trP trN)) =
      Option.map Prod.fst ((CompleteMeetingKeys.vertex t r n .dupNeg).bind fork)
    rw [hTrN]
    simp only [Option.bind_some, fork, hPair, hActPos, hActNeg, hNotDupPos, ↓reduceIte]
    cases fork trN <;> simp

theorem labelKey_posFan_born {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r s : RefState} {f : Frame}
    (pre : Steps (RefStep o) k (refInit A t) r) (fire : RefFire o r f s)
    {b tag : Tag} {slot : Nat} {rhs : Net Tag}
    (hPos : f.action.positive = .dupPos) (hNeg : f.action.negative = b) (hNotDupNeg : b ≠ .dupNeg)
    (hFan : nativeFan tag = true) (hRule : nativeRhs false .dupPos b = some rhs)
    (hLook : rhs.nodes.lookup slot = some tag) :
    labelKey s (r.net.nextId + slot) tag = labelKey r f.positiveId .dupPos := by
  have hSrcR : r.source? = some t := RefState.source_of_steps ct pre
  have hSrcS : s.source? = some t := (refFire_source_eq fire).trans hSrcR
  cases fire with
  | @fire p n a' b' rhs' cut rule =>
    have ha : a' = .dupPos := hPos; have hb : b' = b := hNeg; subst a'; subst b'
    have hRhsEq : rhs' = rhs := by
      have r0 : nativeRhs false .dupPos b = some rhs' := by
        cases hBit : o r p n
        · simpa [hBit] using rule
        · rw [oracle_irrelevant_off_fans .dupPos b (fun h => hNotDupNeg h.2)]; simpa [hBit] using rule
      exact Option.some.inj (r0.symm.trans hRule)
    subst rhs'
    obtain ⟨trP, trN, hTrP, _, hVtx⟩ := born_vertex ct pre cut rule hLook
    have hPair : (frameOf o r p n .dupPos b).action.pairing = none := by simp [frameOf, actionOf, hNotDupNeg]
    have hActPos : (frameOf o r p n .dupPos b).action.positive = .dupPos := rfl
    unfold labelKey key record
    rw [hSrcS, hSrcR, hFan]
    simp only [nativeFan, beq_self_eq_true, Bool.true_or, ↓reduceIte, Option.bind_some]
    rw [hVtx]
    change Option.map Prod.fst (fork (.output (frameOf o r p n .dupPos b).action slot trP trN)) =
      Option.map Prod.fst ((CompleteMeetingKeys.vertex t r p .dupPos).bind fork)
    rw [hTrP]
    simp only [Option.bind_some, fork, hPair, hActPos, ↓reduceIte]
    cases fork trP <;> simp

theorem labelKey_comm_front {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r s : RefState} {f : Frame}
    (pre : Steps (RefStep o) k (refInit A t) r) (fire : RefFire o r f s)
    (hAct : f.action = ⟨.dupPos, .dupNeg, some false⟩)
    (hNegSome : (labelKey r f.negativeId .dupNeg).isSome = true) (j : Bool) :
    labelKey s (r.net.nextId + (2 + j.toNat)) .dupPos = labelKey r f.positiveId .dupPos := by
  have hSrcR : r.source? = some t := RefState.source_of_steps ct pre
  have hSrcS : s.source? = some t := (refFire_source_eq fire).trans hSrcR
  cases fire with
  | @fire p n a' b' rhs' cut rule =>
    have ha : a' = .dupPos := congrArg Action.positive hAct
    have hb : b' = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    have hBit : o r p n = false := by
      have hp := congrArg Action.pairing hAct; simpa [frameOf, actionOf] using hp
    have hRhs : nativeRhs false .dupPos .dupNeg = some rhs' := by simpa [hBit] using rule
    have hLook : rhs'.nodes.lookup (2 + j.toNat) = some .dupPos := by
      have hPatch : rhs' = (nativeRhs false .dupPos .dupNeg).getD ⟨[], []⟩ := by rw [hRhs]; rfl
      rw [hPatch]; cases j <;> decide
    obtain ⟨trP, trN, hTrP, hTrN, hVtx⟩ := born_vertex ct pre cut rule hLook
    unfold labelKey key record at hNegSome ⊢
    rw [hSrcR] at hNegSome; rw [hSrcS, hSrcR]
    simp only [nativeFan, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte,
      Option.bind_some] at hNegSome ⊢
    change (Option.map Prod.fst ((CompleteMeetingKeys.vertex t r n .dupNeg).bind fork)).isSome = true at hNegSome
    rw [hTrN] at hNegSome; simp only [Option.bind_some] at hNegSome
    cases hFN : fork trN with
    | none => simp [hFN] at hNegSome
    | some fnPair =>
      rw [hVtx]
      change Option.map Prod.fst (fork (.output (frameOf o r p n .dupPos .dupNeg).action (2 + j.toNat) trP trN)) =
        Option.map Prod.fst ((CompleteMeetingKeys.vertex t r p .dupPos).bind fork)
      rw [hTrP]
      have hPair : (frameOf o r p n .dupPos .dupNeg).action.pairing = some false := by
        simp [frameOf, actionOf, hBit]
      simp only [Option.bind_some, fork, hPair, hFN]
      cases hFP : fork trP with
      | none => simp
      | some fpPair => cases j <;> simp

open ContractWire

private def pOuterWire (w : Wire) : Link := (.outer w.1, .outer w.2)

private theorem pOuter_leave (ws : List Wire) : (ws.map pOuterWire).filterMap leave = ws := by
  induction ws with
  | nil => rfl
  | cons a ws ih => simp [pOuterWire, leave, ih, -List.filterMap_map]

private theorem deg_pOuter (k : Nat) (ws : List Wire) :
    FanNativeWires.deg (.socket k) (ws.map pOuterWire) = 0 := by
  induction ws with
  | nil => rfl
  | cons a ws ih => simp [FanNativeWires.deg, pOuterWire, ih]

private theorem map_relink_plugAll_pOuter (ps : List FanNativeWires.Plug) (ws : List Wire) :
    (ws.map pOuterWire).map (FanNativeWires.relink (FanNativeWires.plugAll ps)) = ws.map pOuterWire := by
  have hPlug : ∀ (e : Endpoint), FanNativeWires.plugAll ps (.outer e) = .outer e := by
    intro e; unfold FanNativeWires.plugAll; generalize ps = qs
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.foldl_cons, FanNativeWires.plugSub, FanNativeWires.replace, reduceCtorEq, ↓reduceIte]
      exact ih
  simp only [List.map_map]
  apply List.map_congr_left
  intro ⟨u, v⟩ _; simp [pOuterWire, FanNativeWires.relink, hPlug]

private theorem frame_deg_le_one {g : Net Tag} {p n : Nat} {a b : Tag}
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n a b) (k : Nat) :
    FanNativeWires.deg (.socket k) (g.wires.filterMap (both (oldEnd p n a.aux.length))) ≤ 1 := by
  let wA := a.aux.length
  let src := if k < wA then Endpoint.port p (k + 1) else .port n (k - wA + 1)
  have once (l : List Endpoint) (nd : l.Nodup) : l.count src ≤ 1 := by
    induction l with
    | nil => simp
    | cons e es ih =>
      obtain ⟨skip, tail⟩ := List.nodup_cons.mp nd
      by_cases eq : e = src
      · subst e; simp [List.count_eq_zero.mpr skip]
      · simpa [List.count_cons, eq] using ih tail
  apply Nat.le_trans (FanNativeWires.deg_both _ _ src _ ?_) (once _ reg.unique)
  intro e mem eq
  cases e with
  | pin => simp [oldEnd] at eq
  | port i s =>
    by_cases ip : i = p
    · subst i
      have hW : ∃ d, g.HasWire (.port p s) d := by
        obtain ⟨⟨u, v⟩, mw, hmem⟩ := List.mem_flatMap.mp mem
        rcases List.mem_cons.mp hmem with rfl | h2
        · exact ⟨v, .inl mw⟩
        · obtain rfl := List.mem_singleton.mp h2; exact ⟨u, .inr mw⟩
      obtain ⟨d, edge⟩ := hW
      have hle : s ≤ wA := FanNativeWires.slot_of_wire reg cut.2.1 edge
      simp only [oldEnd, beq_self_eq_true, ↓reduceIte] at eq
      by_cases hs : s = 0
      · simp [hs] at eq
      · simp only [beq_eq_false_iff_ne.mpr hs, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Joint.socket.injEq] at eq
        have hk : k < wA := by omega
        simp [src, hk]; omega
    · by_cases ineg : i = n
      · subst i
        simp only [oldEnd, beq_eq_false_iff_ne.mpr ip, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true] at eq
        by_cases hs : s = 0
        · simp [hs] at eq
        · simp only [beq_eq_false_iff_ne.mpr hs, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Joint.socket.injEq] at eq
          have hk : ¬ k < wA := by omega
          simp [src, hk]; omega
      · simp [oldEnd, ip, ineg] at eq

theorem pendant_wire_iff {g : Net Tag} {p n : Nat} {a b : Tag} {rhs : Net Tag}
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n a b)
    (ps : List FanNativeWires.Plug) (intern : List Wire)
    (hIds : ps.map Prod.fst = List.range (a.aux.length + b.aux.length))
    (hCong : FanNativeWires.Cong
      (rhs.wires.map (fun w => (newEnd g.nextId w.1, newEnd g.nextId w.2)))
      (ps.map FanNativeWires.linkPlug ++ intern.map pOuterWire))
    (rt : Endpoint → Option Endpoint)
    (hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (oldEnd p n a.aux.length e).map (FanNativeWires.plugAll ps) = (rt e).map Joint.outer)
    (u v : Endpoint) :
    (contract nativeSignature g p n a b rhs).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ rt e = some u ∧ rt d = some v) ∨
      ((u, v) ∈ intern ∨ (v, u) ∈ intern) := by
  let frame := g.wires.filterMap (both (oldEnd p n a.aux.length))
  let holes := List.range (a.aux.length + b.aux.length)
  have hUniq : (ps.map Prod.fst).Nodup := by rw [hIds]; exact List.nodup_range
  have hOrder : FanNativeWires.Cong
      (frame ++ rhs.wires.map (fun w => (newEnd g.nextId w.1, newEnd g.nextId w.2)))
      ((frame ++ intern.map pOuterWire) ++ ps.map FanNativeWires.linkPlug) := by
    have p1 : FanNativeWires.Cong
        (rhs.wires.map (fun w => (newEnd g.nextId w.1, newEnd g.nextId w.2)))
        (intern.map pOuterWire ++ ps.map FanNativeWires.linkPlug) :=
      hCong.trans (List.perm_append_comm.map FanNativeWires.pack)
    simpa only [FanNativeWires.Cong, List.map_append, List.append_assoc] using p1.append_left (frame.map FanNativeWires.pack)
  have hDeg : ∀ k, FanNativeWires.deg (.socket k) (frame ++ intern.map pOuterWire) ≤ 1 := by
    intro k
    have hAdd : ∀ (us vs : List Link),
        FanNativeWires.deg (.socket k) (us ++ vs) =
          FanNativeWires.deg (.socket k) us + FanNativeWires.deg (.socket k) vs := by
      intro us vs; induction us with
      | nil => simp [FanNativeWires.deg]
      | cons x xs ih => simp only [List.cons_append, FanNativeWires.deg, ih]; omega
    rw [hAdd, deg_pOuter, Nat.add_zero]; exact frame_deg_le_one reg cut k
  have hSF := FanNativeWires.simple_fold ps hUniq (frame ++ intern.map pOuterWire) hDeg
  rw [hIds] at hSF
  have hFold := (FanNativeWires.fold_cong hOrder holes).trans hSF
  have hFrameMap : frame.map (FanNativeWires.relink (FanNativeWires.plugAll ps)) =
      (g.wires.filterMap (FanNativeWires.routedEdge rt)).map pOuterWire := by
    simp only [frame, List.map_filterMap]
    have hCon : ∀ {f h : Wire → Option Link} {ws : List Wire},
        (∀ w ∈ ws, f w = h w) → ws.filterMap f = ws.filterMap h := by
      intro f h ws eq; induction ws with
      | nil => rfl
      | cons w ws ih =>
        simp only [List.filterMap_cons, eq w List.mem_cons_self,
          ih (fun x hx => eq x (List.mem_cons_of_mem _ hx))]
    apply hCon; intro ⟨e, d⟩ hw
    have he := hRt e (FanNativeWires.end_of_wire (.inl hw))
    have hd := hRt d (FanNativeWires.end_of_wire (.inr hw))
    cases oe : oldEnd p n a.aux.length e <;> cases od : oldEnd p n a.aux.length d <;>
      cases re : rt e <;> cases rd : rt d <;>
      simp_all [both, FanNativeWires.routedEdge, FanNativeWires.relink, pOuterWire]
  rw [List.map_append, map_relink_plugAll_pOuter, hFrameMap, ← List.map_append] at hFold
  let mdl := g.wires.filterMap (FanNativeWires.routedEdge rt) ++ intern
  have hHas : (contract nativeSignature g p n a b rhs).HasWire u v ↔ ((u, v) ∈ mdl ∨ (v, u) ∈ mdl) := by
    unfold Net.HasWire contract; dsimp only
    rw [← FanNativeWires.remote_mem, ← pOuter_leave mdl, ← FanNativeWires.remote_mem]
    exact (FanNativeWires.remote_cong hFold _).mem_iff
  rw [hHas]
  simp only [mdl, List.mem_append, List.mem_filterMap, FanNativeWires.routedEdge]
  constructor
  · rintro ((⟨⟨e, d⟩, hw, hEq⟩ | hIn) | (⟨⟨e, d⟩, hw, hEq⟩ | hIn))
    · cases he : rt e <;> cases hd : rt d <;> simp [he, hd] at hEq
      rcases hEq with ⟨rfl, rfl⟩; exact .inl ⟨e, d, .inl hw, he, hd⟩
    · exact .inr (.inl hIn)
    · cases he : rt e <;> cases hd : rt d <;> simp [he, hd] at hEq
      rcases hEq with ⟨rfl, rfl⟩; exact .inl ⟨d, e, .inr hw, hd, he⟩
    · exact .inr (.inr hIn)
  · rintro (⟨e, d, hw, he, hd⟩ | hIn)
    · rcases hw with m | m
      · exact .inl (.inl ⟨(e, d), m, by simp [he, hd]⟩)
      · exact .inr (.inl ⟨(d, e), m, by simp [he, hd]⟩)
    · rcases hIn with m | m
      · exact .inl (.inr m)
      · exact .inr (.inr m)

end KeyAndWireInfra

end StackEnvironment

/-! ============================================================================
    PART 1 — Stack-Indexed Preservation for ALL 22 Non-β / Non-`LAM × DUP-`
             Native Rules (Including Mixed-Placement `LAPP` & `NFRC+ × FRC`)
    ============================================================================ -/

section Part1NativeRules

/-! ### 1.0 Reusable Surviving-Node Dispatch & Pointwise Stack Lemmas -/

private theorem slot_of_end_mem {g : Net Tag} (reg : Regular g) {i s : Nat} {t : Tag}
    (m : (i, t) ∈ g.nodes) (he : Endpoint.port i s ∈ FanNativeWires.ends g.wires) :
    s ≤ t.aux.length := by
  obtain ⟨⟨x, y⟩, mw, hm⟩ := List.mem_flatMap.mp he
  rcases List.mem_cons.mp hm with h1 | h2
  · cases h1; exact FanNativeWires.slot_of_wire reg m (.inl mw)
  · obtain h2 := List.mem_singleton.mp h2; cases h2; exact FanNativeWires.slot_of_wire reg m (.inr mw)

private theorem stack_surviving_dispatch [DecidableEq K]
    {useStack₁ useStack₂ : Nat → Bool}
    {g₁ g₂ : Net Tag} (reg₁ : Regular g₁) (reg₂ : Regular g₂)
    {kf₁ kf₂ : Nat → Tag → K}
    {k k' : Nat} {env₁ env₂ : List (Nat × FanStack K)} {st₁ st₂ : FanStack K}
    {e z : Endpoint} {i slot : Nat} {tag : Tag} {v : Term}
    (w₁ : g₁.HasWire e (.port i slot)) (w₂ : g₂.HasWire z (.port i slot))
    (m₁ : (i, tag) ∈ g₁.nodes) (m₂ : (i, tag) ∈ g₂.nodes)
    (hKey : kf₂ i tag = kf₁ i tag)
    (hit : rawStackRead useStack₁ g₁ kf₁ (k + 1) env₁ st₁ e = some v)
    (hFollow : ∀ (sNext : Nat),
      (tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
      ((slot = 0 ∧ sNext = 1) ∨ (slot = 1 ∧ sNext = 0)) →
      rawStackRead useStack₁ g₁ kf₁ k env₁ st₁ (.port i sNext) = some v →
      rawStackRead useStack₂ g₂ kf₂ k' env₂ st₂ (.port i sNext) = some v)
    (hLam : tag = .lam → slot = 0 → ∀ body,
      rawStackRead useStack₁ g₁ kf₁ k ((i, st₁) :: env₁) st₁ (.port i 2) = some body →
      rawStackRead useStack₂ g₂ kf₂ k' ((i, st₂) :: env₂) st₂ (.port i 2) = some body)
    (hVar : tag = .lam → slot = 1 →
      stackPositions useStack₁ env₁ i st₁ = stackPositions useStack₂ env₂ i st₂)
    (hApp : tag = .app → slot = 2 → ∀ fn arg,
      rawStackRead useStack₁ g₁ kf₁ k env₁ st₁ (.port i 0) = some fn →
      rawStackRead useStack₁ g₁ kf₁ k env₁ st₁ (.port i 1) = some arg →
      rawStackRead useStack₂ g₂ kf₂ k' env₂ st₂ (.port i 0) = some fn ∧
      rawStackRead useStack₂ g₂ kf₂ k' env₂ st₂ (.port i 1) = some arg)
    (hLapp : tag = .lapp → slot = 0 → ∀ fn arg,
      rawStackRead useStack₁ g₁ kf₁ k env₁ st₁ (.port i 2) = some fn →
      rawStackRead useStack₁ g₁ kf₁ k env₁ st₁ (.port i 1) = some arg →
      rawStackRead useStack₂ g₂ kf₂ k' env₂ st₂ (.port i 2) = some fn ∧
      rawStackRead useStack₂ g₂ kf₂ k' env₂ st₂ (.port i 1) = some arg)
    (hDupNeg : tag = .dupNeg → ∀ b : Bool, slot = b.toNat + 1 →
      rawStackRead useStack₁ g₁ kf₁ k env₁ (lPush (kf₁ i .dupNeg) b st₁) (.port i 0) = some v →
      rawStackRead useStack₂ g₂ kf₂ k' env₂ (lPush (kf₁ i .dupNeg) b st₂) (.port i 0) = some v)
    (hDupPos : tag = .dupPos → slot = 0 → ∀ b tl,
      lGet st₁ (kf₁ i .dupPos) = b :: tl →
      rawStackRead useStack₁ g₁ kf₁ k env₁ (lSet st₁ (kf₁ i .dupPos) tl) (.port i (if b then 2 else 1)) = some v →
      ∃ tl₂, lGet st₂ (kf₁ i .dupPos) = b :: tl₂ ∧
        rawStackRead useStack₂ g₂ kf₂ k' env₂ (lSet st₂ (kf₁ i .dupPos) tl₂) (.port i (if b then 2 else 1)) = some v) :
    rawStackRead useStack₂ g₂ kf₂ (k' + 1) env₂ st₂ z = some v := by
  rw [rawStackRead_succ, stackMove_of_wire reg₁ kf₁ w₁ m₁ st₁] at hit
  rw [rawStackRead_succ, stackMove_of_wire reg₂ kf₂ w₂ m₂ st₂]
  cases tag with
  | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
  | frc =>
    rcases slot with _ | s1
    · exact hFollow 1 (.inl rfl) (.inl ⟨rfl, rfl⟩) hit
    · rcases s1 with _ | _
      · exact hFollow 0 (.inl rfl) (.inr ⟨rfl, rfl⟩) hit
      · simp [classify] at hit
  | nfrcPos =>
    rcases slot with _ | s1
    · exact hFollow 1 (.inr (.inl rfl)) (.inl ⟨rfl, rfl⟩) hit
    · rcases s1 with _ | _
      · exact hFollow 0 (.inr (.inl rfl)) (.inr ⟨rfl, rfl⟩) hit
      · simp [classify] at hit
  | nfrcNeg =>
    rcases slot with _ | s1
    · exact hFollow 1 (.inr (.inr rfl)) (.inl ⟨rfl, rfl⟩) hit
    · rcases s1 with _ | _
      · exact hFollow 0 (.inr (.inr rfl)) (.inr ⟨rfl, rfl⟩) hit
      · simp [classify] at hit
  | lam =>
    rcases slot with _ | s1
    · simp only [classify] at hit ⊢
      obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
      rw [hLam rfl rfl body hBody]; rfl
    · rcases s1 with _ | _
      · simp only [classify] at hit ⊢
        rw [← hVar rfl rfl]; exact hit
      · simp [classify] at hit
  | app =>
    rcases slot with _ | s1
    · simp [classify] at hit
    · rcases s1 with _ | s2
      · simp [classify] at hit
      · rcases s2 with _ | _
        · simp only [classify] at hit ⊢
          obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
          obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
          obtain ⟨hFn', hArg'⟩ := hApp rfl rfl fn arg hFn hArg
          rw [hFn', hArg']; rfl
        · simp [classify] at hit
  | lapp =>
    rcases slot with _ | _
    · simp only [classify] at hit ⊢
      obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
      obtain ⟨hFn', hArg'⟩ := hLapp rfl rfl fn arg hFn hArg
      rw [hFn', hArg']; rfl
    · simp [classify] at hit
  | dupNeg =>
    rcases slot with _ | s1
    · simp at hit
    · rcases s1 with _ | s2
      · simp only [beq_self_eq_true, ↓reduceIte, hKey] at hit ⊢
        exact hDupNeg rfl false rfl hit
      · rcases s2 with _ | _
        · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, hKey] at hit ⊢
          exact hDupNeg rfl true rfl hit
        · simp at hit
  | dupPos =>
    rcases slot with _ | _
    · simp only [beq_self_eq_true, ↓reduceIte, hKey] at hit ⊢
      unfold lPop at hit ⊢
      cases hTop : lGet st₁ (kf₁ i .dupPos) with
      | nil => simp [hTop] at hit
      | cons b tl =>
        simp only [hTop] at hit
        obtain ⟨tl₂, hTop₂, hRec⟩ := hDupPos rfl rfl b tl hTop hit
        simp only [hTop₂]; exact hRec
    · simp at hit

private theorem stack_surviving_same [DecidableEq K]
    {useStack : Nat → Bool}
    {g₁ g₂ : Net Tag} (reg₁ : Regular g₁) (reg₂ : Regular g₂)
    {kf₁ kf₂ : Nat → Tag → K}
    {k k' : Nat} {env : List (Nat × FanStack K)} {st : FanStack K}
    {e z : Endpoint} {i slot : Nat} {tag : Tag} {v : Term}
    (w₁ : g₁.HasWire e (.port i slot)) (w₂ : g₂.HasWire z (.port i slot))
    (m₁ : (i, tag) ∈ g₁.nodes) (m₂ : (i, tag) ∈ g₂.nodes)
    (hKey : kf₂ i tag = kf₁ i tag)
    (hit : rawStackRead useStack g₁ kf₁ (k + 1) env st e = some v)
    (hRec : ∀ (sNext : Nat) (env' : List (Nat × FanStack K)) (st' : FanStack K) (u : Term),
      sNext ≤ tag.aux.length →
      rawStackRead useStack g₁ kf₁ k env' st' (.port i sNext) = some u →
      rawStackRead useStack g₂ kf₂ k' env' st' (.port i sNext) = some u) :
    rawStackRead useStack g₂ kf₂ (k' + 1) env st z = some v := by
  refine stack_surviving_dispatch reg₁ reg₂ w₁ w₂ m₁ m₂ hKey hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro sNext hTag hCase h
    have hle : sNext ≤ tag.aux.length := by
      rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    exact hRec sNext env st v hle h
  · intro hTag _ body hBody; subst hTag; exact hRec 2 _ _ _ (by decide) hBody
  · intro _ _; rfl
  · intro hTag _ fn arg hFn hArg; subst hTag
    exact ⟨hRec 0 _ _ _ (by decide) hFn, hRec 1 _ _ _ (by decide) hArg⟩
  · intro hTag _ fn arg hFn hArg; subst hTag
    exact ⟨hRec 2 _ _ _ (by decide) hFn, hRec 1 _ _ _ (by decide) hArg⟩
  · intro hTag b _ h; subst hTag; exact hRec 0 _ _ _ (by decide) h
  · intro hTag _ b tl hTop h; subst hTag
    refine ⟨tl, hTop, hRec (if b then 2 else 1) _ _ _ (by cases b <;> decide) h⟩

/-! ### 1.1 Stack-Indexed `DUP+ × DUP-` Commutation (`same = false`, Arbitrary `useStack`) -/

private def commPatch : Net Tag := (nativeRhs false .dupPos .dupNeg).getD ⟨[], []⟩
private theorem comm_native_patch : nativeRhs false .dupPos .dupNeg = some commPatch := rfl
private abbrev commOutput (g : Net Tag) (p n : Nat) :=
  contract nativeSignature g p n .dupPos .dupNeg commPatch
private abbrev commRouted (g : Net Tag) (p n : Nat) := route .dupPos p n g.nextId

private theorem comm_wires {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg) (u v : Endpoint) :
    (commOutput g p n).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ commRouted g p n e = some u ∧ commRouted g p n d = some v) ∨
        Grid g.nextId u v :=
  FanNativeWires.wire_iff reg cut (.inl rfl) comm_native_patch u v

private theorem comm_move {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg)
    {e d u v : Endpoint} (w : g.HasWire e d)
    (h1 : commRouted g p n e = some u) (h2 : commRouted g p n d = some v) :
    (commOutput g p n).HasWire u v :=
  (comm_wires reg cut _ _).mpr (.inl ⟨e, d, w, h1, h2⟩)

private theorem comm_born {g : Net Tag} {i : Nat} {t : Tag} (m : (i, t) ∈ commPatch.nodes) :
    (g.nextId + i, t) ∈ (commOutput g p n).nodes :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (g.nextId + j, t)) m)

private theorem comm_copy_node (g : Net Tag) (p n : Nat) (b : Bool) :
    (g.nextId + b.toNat, Tag.dupNeg) ∈ (commOutput g p n).nodes := by
  apply comm_born; cases b <;> decide

private theorem comm_front_node (g : Net Tag) (p n : Nat) (c : Bool) :
    (g.nextId + (2 + c.toNat), Tag.dupPos) ∈ (commOutput g p n).nodes := by
  apply comm_born; cases c <;> decide

private theorem comm_grid_wire {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg) (b c : Bool) :
    (commOutput g p n).HasWire (.port (g.nextId + b.toNat) (c.toNat + 1))
      (.port (g.nextId + (2 + c.toNat)) (b.toNat + 1)) :=
  (comm_wires reg cut _ _).mpr (.inr ⟨b.toNat, c.toNat, by cases b <;> decide, by cases c <;> decide, .inl ⟨rfl, rfl⟩⟩)

private theorem comm_unchanged {g : Net Tag} {p n i : Nat} (hp : i ≠ p) (hn : i ≠ n) (s : Nat) :
    commRouted g p n (.port i s) = some (.port i s) := by
  simp [commRouted, route, hp, hn]

private theorem comm_pos_route {g : Net Tag} {p n : Nat} (b : Bool) :
    commRouted g p n (.port p (b.toNat + 1)) = some (.port (g.nextId + b.toNat) 0) := by
  cases b <;> simp [commRouted, route]

private theorem comm_neg_route {g : Net Tag} {p n : Nat} (ne : p ≠ n) (c : Bool) :
    commRouted g p n (.port n (c.toNat + 1)) = some (.port (g.nextId + (2 + c.toNat)) 0) := by
  cases c <;> simp [commRouted, route, Ne.symm ne]

/-- Length-monotone relation between binder frames and current stacks across `DUP+ × DUP-`
    commutation (`same = false`), supporting **arbitrary `useStack : Nat → Bool`** under both
    `front = true` and `front = false` (`copy` key allocation). -/
private def NonSpecialEq [DecidableEq K] (Special : K → Prop) (s₁ s₂ : FanStack K) : Prop :=
  ∀ k, ¬ Special k → lGet s₁ k = lGet s₂ k

private def FrameCommRel [DecidableEq K] (Special : K → Prop)
    (mst₁ mst₂ st₁ st₂ : FanStack K) : Prop :=
  NonSpecialEq Special mst₁ mst₂ ∧
  ((∀ k, Special k → ∃ u, lGet st₁ k = u ++ lGet mst₁ k ∧ lGet st₂ k = u ++ lGet mst₂ k) ∨
   ((∃ k, Special k ∧ (lGet mst₁ k).length < (lGet st₁ k).length) ∧
    (∃ k, Special k ∧ (lGet mst₂ k).length < (lGet st₂ k).length)))

private def EnvCommRel [DecidableEq K] (Special : K → Prop)
    (env₁ env₂ : List (Nat × FanStack K)) (st₁ st₂ : FanStack K) : Prop :=
  env₁.length = env₂.length ∧
  ∀ (j : Nat) (h1 : j < env₁.length) (h2 : j < env₂.length),
    (env₁[j]'h1).1 = (env₂[j]'h2).1 ∧
    FrameCommRel Special (env₁[j]'h1).2 (env₂[j]'h2).2 st₁ st₂

private theorem envCommRel_nil [DecidableEq K] {Special : K → Prop} {st₁ st₂ : FanStack K} :
    EnvCommRel Special [] [] st₁ st₂ :=
  ⟨rfl, fun _ h _ => nomatch h⟩

private theorem envCommRel_cons [DecidableEq K] {Special : K → Prop}
    {m : Nat} {m₁ m₂ st₁ st₂ : FanStack K} {env₁ env₂ : List (Nat × FanStack K)}
    (hHead : FrameCommRel Special m₁ m₂ st₁ st₂)
    (hTail : EnvCommRel Special env₁ env₂ st₁ st₂) :
    EnvCommRel Special ((m, m₁) :: env₁) ((m, m₂) :: env₂) st₁ st₂ := by
  refine ⟨by simp [hTail.1], fun j h1 h2 => ?_⟩
  cases j with
  | zero => exact ⟨rfl, hHead⟩
  | succ j' => exact hTail.2 j' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem envCommRel_imp [DecidableEq K] {Special : K → Prop}
    {env₁ env₂ : List (Nat × FanStack K)} {st₁ st₂ st₁' st₂' : FanStack K}
    (hStep : ∀ m₁ m₂, FrameCommRel Special m₁ m₂ st₁ st₂ → FrameCommRel Special m₁ m₂ st₁' st₂')
    (hE : EnvCommRel Special env₁ env₂ st₁ st₂) :
    EnvCommRel Special env₁ env₂ st₁' st₂' :=
  ⟨hE.1, fun j h1 h2 => ⟨(hE.2 j h1 h2).1, hStep _ _ (hE.2 j h1 h2).2⟩⟩

private theorem nonSpecialEq_push_same [DecidableEq K] {Special : K → Prop}
    {s₁ s₂ : FanStack K} (h : NonSpecialEq Special s₁ s₂) (k : K) (b : Bool) :
    NonSpecialEq Special (lPush k b s₁) (lPush k b s₂) := by
  intro j hj
  rw [lGet_lPush, lGet_lPush]
  by_cases hjk : j = k
  · subst hjk; simp [h j hj]
  · simp [hjk, h j hj]

private theorem nonSpecialEq_push_special [DecidableEq K] {Special : K → Prop}
    {s₁ s₂ : FanStack K} (h : NonSpecialEq Special s₁ s₂) {k₁ k₂ : K}
    (hk₁ : Special k₁) (hk₂ : Special k₂) (b₁ b₂ : Bool) :
    NonSpecialEq Special (lPush k₁ b₁ s₁) (lPush k₂ b₂ s₂) := by
  intro j hj
  have h1 : j ≠ k₁ := fun e => hj (e ▸ hk₁)
  have h2 : j ≠ k₂ := fun e => hj (e ▸ hk₂)
  rw [lGet_lPush, lGet_lPush, if_neg h1, if_neg h2]
  exact h j hj

private theorem nonSpecialEq_pop_nonSpecial [DecidableEq K] {Special : K → Prop}
    {s₁ s₂ : FanStack K} (h : NonSpecialEq Special s₁ s₂) (k : K)
    (tl : List Bool) :
    NonSpecialEq Special (lSet s₁ k tl) (lSet s₂ k tl) := by
  intro j hj
  rw [lGet_lSet, lGet_lSet]
  by_cases hjk : j = k
  · simp [hjk]
  · simp [hjk, h j hj]

private theorem frameCommRel_refl [DecidableEq K] {Special : K → Prop}
    {s₁ s₂ : FanStack K} (h : NonSpecialEq Special s₁ s₂) :
    FrameCommRel Special s₁ s₂ s₁ s₂ :=
  ⟨h, .inl fun _ _ => ⟨[], rfl, rfl⟩⟩

private theorem frameCommRel_push_same [DecidableEq K] {Special : K → Prop}
    {m₁ m₂ s₁ s₂ : FanStack K} (h : FrameCommRel Special m₁ m₂ s₁ s₂) (k : K) (b : Bool) :
    FrameCommRel Special m₁ m₂ (lPush k b s₁) (lPush k b s₂) := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hSame | ⟨⟨k₁, hk₁, hlt₁⟩, ⟨k₂, hk₂, hlt₂⟩⟩
  · left; intro j hj
    obtain ⟨u, h1, h2⟩ := hSame j hj
    rw [lGet_lPush, lGet_lPush]
    by_cases hjk : j = k
    · subst hjk; exact ⟨b :: u, by simp [h1], by simp [h2]⟩
    · exact ⟨u, by simp [hjk, h1], by simp [hjk, h2]⟩
  · right; constructor
    · refine ⟨k₁, hk₁, ?_⟩; rw [lGet_lPush]; split <;> simp_all <;> omega
    · refine ⟨k₂, hk₂, ?_⟩; rw [lGet_lPush]; split <;> simp_all <;> omega

private theorem frameCommRel_push_special [DecidableEq K] {Special : K → Prop}
    {m₁ m₂ s₁ s₂ : FanStack K} (h : FrameCommRel Special m₁ m₂ s₁ s₂)
    {k₁ k₂ : K} (hk₁ : Special k₁) (hk₂ : Special k₂) (b₁ b₂ : Bool) :
    FrameCommRel Special m₁ m₂ (lPush k₁ b₁ s₁) (lPush k₂ b₂ s₂) := by
  refine ⟨h.1, .inr ⟨?_, ?_⟩⟩
  · rcases h.2 with hSame | ⟨⟨j, hj, hlt⟩, _⟩
    · obtain ⟨u, h1, _⟩ := hSame k₁ hk₁
      refine ⟨k₁, hk₁, ?_⟩
      rw [lGet_lPush, if_pos rfl, h1]; simp; omega
    · refine ⟨j, hj, ?_⟩; rw [lGet_lPush]; split <;> simp_all <;> omega
  · rcases h.2 with hSame | ⟨_, ⟨j, hj, hlt⟩⟩
    · obtain ⟨u, _, h2⟩ := hSame k₂ hk₂
      refine ⟨k₂, hk₂, ?_⟩
      rw [lGet_lPush, if_pos rfl, h2]; simp; omega
    · refine ⟨j, hj, ?_⟩; rw [lGet_lPush]; split <;> simp_all <;> omega

private theorem frameCommRel_pop_nonSpecial [DecidableEq K] {Special : K → Prop}
    {m₁ m₂ s₁ s₂ : FanStack K} (h : FrameCommRel Special m₁ m₂ s₁ s₂)
    {k : K} (hk : ¬ Special k) (tl₁ tl₂ : List Bool) :
    FrameCommRel Special m₁ m₂ (lSet s₁ k tl₁) (lSet s₂ k tl₂) := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hSame | ⟨⟨k₁, hk₁, hlt₁⟩, ⟨k₂, hk₂, hlt₂⟩⟩
  · left; intro j hj
    have hjk : j ≠ k := fun e => hk (e ▸ hj)
    rw [lGet_lSet, lGet_lSet, if_neg hjk, if_neg hjk]
    exact hSame j hj
  · right; constructor
    · have h1 : k₁ ≠ k := fun e => hk (e ▸ hk₁)
      exact ⟨k₁, hk₁, by rw [lGet_lSet, if_neg h1]; exact hlt₁⟩
    · have h2 : k₂ ≠ k := fun e => hk (e ▸ hk₂)
      exact ⟨k₂, hk₂, by rw [lGet_lSet, if_neg h2]; exact hlt₂⟩

private theorem stackEq_eq_of_frameCommRel [DecidableEq K] {Special : K → Prop}
    {m₁ m₂ s₁ s₂ : FanStack K}
    (hNS : NonSpecialEq Special s₁ s₂) (hF : FrameCommRel Special m₁ m₂ s₁ s₂) :
    stackEq m₁ s₁ = stackEq m₂ s₂ := by
  apply Bool.eq_iff_iff.mpr
  rw [stackEq_iff, stackEq_iff]
  rcases hF.2 with hSame | ⟨⟨k₁, _, hlt₁⟩, ⟨k₂, _, hlt₂⟩⟩
  · constructor
    · intro hEq k
      by_cases hk : Special k
      · obtain ⟨u, h1, h2⟩ := hSame k hk
        have hEqK := hEq k
        have hLen := congrArg List.length (hEqK.trans h1)
        rw [List.length_append] at hLen
        have hU : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [h2, hU, List.nil_append]
      · rw [← hF.1 k hk, hEq k, hNS k hk]
    · intro hEq k
      by_cases hk : Special k
      · obtain ⟨u, h1, h2⟩ := hSame k hk
        have hEqK := hEq k
        have hLen := congrArg List.length (hEqK.trans h2)
        rw [List.length_append] at hLen
        have hU : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [h1, hU, List.nil_append]
      · rw [hF.1 k hk, hEq k, ← hNS k hk]
  · constructor
    · intro hEq; have := congrArg List.length (hEq k₁); omega
    · intro hEq; have := congrArg List.length (hEq k₂); omega

private theorem stackPositions_eq_of_envCommRel [DecidableEq K] {Special : K → Prop}
    (useStack : Nat → Bool) {env₁ env₂ : List (Nat × FanStack K)} {s₁ s₂ : FanStack K}
    (hNS : NonSpecialEq Special s₁ s₂) (hE : EnvCommRel Special env₁ env₂ s₁ s₂) (target : Nat) :
    stackPositions useStack env₁ target s₁ = stackPositions useStack env₂ target s₂ := by
  unfold stackPositions
  cases hU : useStack target with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hMap : env₁.map Prod.fst = env₂.map Prod.fst := by
      apply List.ext_getElem
      · simp [hE.1]
      · intro j h1 h2
        simp only [List.getElem_map]
        exact (hE.2 j (by simpa using h1) (by simpa using h2)).1
    rw [hMap]
  | true =>
    simp only [↓reduceIte]
    suffices ∀ (idx : Nat) (l₁ l₂ : List (Nat × FanStack K)),
        EnvCommRel Special l₁ l₂ s₁ s₂ →
        (l₁.zipIdx idx).filterMap (fun ((x, xst), i) =>
          if x == target && stackEq xst s₁ then some i else none) =
        (l₂.zipIdx idx).filterMap (fun ((x, xst), i) =>
          if x == target && stackEq xst s₂ then some i else none) from
      this 0 env₁ env₂ hE
    intro idx l₁ l₂ h
    induction l₁ generalizing idx l₂ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons _ _ => exact absurd h.1 (by simp)
    | cons a l₁ ih =>
      cases l₂ with
      | nil => exact absurd h.1 (by simp)
      | cons b l₂ =>
        have hHead := h.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        dsimp only [List.getElem_cons_zero] at hHead
        have hTail : EnvCommRel Special l₁ l₂ s₁ s₂ :=
          ⟨Nat.succ.inj h.1, fun j h1 h2 => h.2 (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
        simp only [List.zipIdx_cons, List.filterMap_cons]
        have hEq := stackEq_eq_of_frameCommRel hNS hHead.2
        rw [hHead.1, hEq, ih (idx + 1) l₂ hTail]

/-- **Core Stack-Indexed Commutation Theorem (`comm_rawStackRead`)**:
    `DUP+ × DUP-` commutation (`same = false`) preserves `rawStackRead useStack` at the **exact
    same fuel** for **arbitrary `useStack : Nat → Bool`**, under BOTH `front = true` and
    `front = false` (`copy` key allocation)! -/
theorem comm_rawStackRead [DecidableEq K] {useStack : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (hKeyNe : keyFn₁ p .dupPos ≠ keyFn₁ n .dupNeg)
    (hKeyFront : ∀ c : Bool, keyFn₂ (g.nextId + (2 + c.toNat)) .dupPos = keyFn₁ p .dupPos)
    (hCopyCompat : ∀ b : Bool,
      keyFn₂ (g.nextId + b.toNat) .dupNeg = keyFn₁ n .dupNeg ∨
      (∀ i, (i, .dupPos) ∈ g.nodes →
        keyFn₁ i .dupPos ≠ keyFn₁ n .dupNeg ∧
        keyFn₁ i .dupPos ≠ keyFn₂ (g.nextId + b.toNat) .dupNeg))
    (fuel : Nat) (env₁ env₂ : List (Nat × FanStack K)) (st₁ st₂ : FanStack K)
    (e z : Endpoint) (v : Term)
    (hNS : NonSpecialEq (fun k =>
      (∀ i, (i, .dupPos) ∈ g.nodes → keyFn₁ i .dupPos ≠ k) ∧
      (k = keyFn₁ n .dupNeg ∨ k = keyFn₂ (g.nextId + 0) .dupNeg ∨ k = keyFn₂ (g.nextId + 1) .dupNeg))
      st₁ st₂)
    (hEnv : EnvCommRel (fun k =>
      (∀ i, (i, .dupPos) ∈ g.nodes → keyFn₁ i .dupPos ≠ k) ∧
      (k = keyFn₁ n .dupNeg ∨ k = keyFn₂ (g.nextId + 0) .dupNeg ∨ k = keyFn₂ (g.nextId + 1) .dupNeg))
      env₁ env₂ st₁ st₂)
    (valid : RawSocket g e) (transport : commRouted g p n e = some z)
    (hit : rawStackRead useStack g keyFn₁ fuel env₁ st₁ e = some v) :
    rawStackRead useStack (commOutput g p n) keyFn₂ fuel env₂ st₂ z = some v := by
  let Special : K → Prop := fun k =>
    (∀ i, (i, .dupPos) ∈ g.nodes → keyFn₁ i .dupPos ≠ k) ∧
    (k = keyFn₁ n .dupNeg ∨ k = keyFn₂ (g.nextId + 0) .dupNeg ∨ k = keyFn₂ (g.nextId + 1) .dupNeg)
  have hNotSpecPos : ∀ i, (i, .dupPos) ∈ g.nodes → ¬ Special (keyFn₁ i .dupPos) :=
    fun i hi hSp => hSp.1 i hi rfl
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed
    (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ comm_native_patch))
  induction fuel using Nat.strongRecOn generalizing env₁ env₂ st₁ st₂ e z v with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin _ =>
        rw [rawStackRead_succ] at hit
        simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases hp : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, commRouted, route, Ne.symm cut.1] at transport
          rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.1 st₁] at hit
          simp [beq_eq_false_iff_ne.mpr nz] at hit
        · by_cases hn : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, commRouted, route] at transport
            obtain ⟨c, rfl⟩ := aux_of reg cut.2.2.1 w nz
            have hOld1 : stackMove g keyFn₁ e st₁ =
                (.follow (.port n 0), lPush (keyFn₁ n .dupNeg) c st₁) := by
              rw [stackMove_of_wire reg keyFn₁ w cut.2.2.1 st₁]; cases c <;> rfl
            rw [rawStackRead_succ, hOld1] at hit
            dsimp only at hit
            cases k with
            | zero => cases hit
            | succ k1 =>
              have hOld2 := stackMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1
                (lPush (keyFn₁ n .dupNeg) c st₁)
              rw [rawStackRead_succ, hOld2] at hit
              simp only [beq_self_eq_true, ↓reduceIte] at hit
              unfold lPop at hit
              rw [lGet_lPush, if_neg hKeyNe] at hit
              cases hStP : lGet st₁ (keyFn₁ p .dupPos) with
              | nil => simp [hStP] at hit
              | cons b tl =>
                simp only [hStP] at hit
                have hNotSpP : ¬ Special (keyFn₁ p .dupPos) := hNotSpecPos p cut.2.1
                have hStP₂ : lGet st₂ (keyFn₁ p .dupPos) = b :: tl := by
                  rw [← hNS _ hNotSpP, hStP]
                have wNew1 : (commOutput g p n).HasWire z (.port (g.nextId + (2 + c.toNat)) 0) :=
                  comm_move reg cut w transport (comm_neg_route cut.1 c)
                have hNew1 : stackMove (commOutput g p n) keyFn₂ z st₂ =
                    (.follow (.port (g.nextId + (2 + c.toNat)) (if b then 2 else 1)),
                     lSet st₂ (keyFn₁ p .dupPos) tl) := by
                  rw [stackMove_of_wire after keyFn₂ wNew1 (comm_front_node g p n c) st₂]
                  simp only [beq_self_eq_true, ↓reduceIte, hKeyFront c, lPop, hStP₂]
                rw [rawStackRead_succ, hNew1]
                dsimp only
                have hPortEq : (if b then 2 else 1) = b.toNat + 1 := by cases b <;> rfl
                rw [hPortEq]
                have wNew2 := (comm_grid_wire reg cut b c).symm
                have hNew2 : stackMove (commOutput g p n) keyFn₂
                    (.port (g.nextId + (2 + c.toNat)) (b.toNat + 1))
                    (lSet st₂ (keyFn₁ p .dupPos) tl) =
                    (.follow (.port (g.nextId + b.toNat) 0),
                     lPush (keyFn₂ (g.nextId + b.toNat) .dupNeg) c (lSet st₂ (keyFn₁ p .dupPos) tl)) := by
                  rw [stackMove_of_wire after keyFn₂ wNew2 (comm_copy_node g p n b)]
                  cases c <;> rfl
                rw [rawStackRead_succ, hNew2]
                dsimp only
                have hPortEq1 : (if b then 2 else 1) = b.toNat + 1 := by cases b <;> rfl
                rw [hPortEq1] at hit
                -- Reorder lSet/lPush on st₁ via stackEq (since kP ≠ kN)
                let st₁_a := lSet (lPush (keyFn₁ n .dupNeg) c st₁) (keyFn₁ p .dupPos) tl
                let st₁_b := lPush (keyFn₁ n .dupNeg) c (lSet st₁ (keyFn₁ p .dupPos) tl)
                have hPtEq : stackEq st₁_a st₁_b = true := by
                  rw [stackEq_iff]; intro j
                  simp only [st₁_a, st₁_b, lGet_lSet, lGet_lPush]
                  by_cases hjp : j = keyFn₁ p .dupPos
                  · subst hjp; simp [hKeyNe]
                  · by_cases hjn : j = keyFn₁ n .dupNeg
                    · subst hjn; simp [hjp]
                    · simp [hjp, hjn]
                have hit' : rawStackRead useStack g keyFn₁ k1 env₁ st₁_b (.port p (b.toNat + 1)) = some v := by
                  rw [← rawStackRead_congr (envStackEq_refl env₁) hPtEq]; exact hit
                have hValP : RawSocket g (.port p (b.toNat + 1)) :=
                  ⟨.dupPos, cut.2.1, by cases b <;> decide⟩
                have hNS_pop := nonSpecialEq_pop_nonSpecial hNS (keyFn₁ p .dupPos) tl
                have hEnv_pop : EnvCommRel Special env₁ env₂ (lSet st₁ (keyFn₁ p .dupPos) tl)
                    (lSet st₂ (keyFn₁ p .dupPos) tl) :=
                  envCommRel_imp (fun _ _ h => frameCommRel_pop_nonSpecial h hNotSpP tl tl) hEnv
                rcases hCopyCompat b with hEqK | hNoPos
                · rw [hEqK]
                  exact ih k1 (by omega) env₁ env₂ _ _ (.port p (b.toNat + 1))
                    (.port (g.nextId + b.toNat) 0) v
                    (nonSpecialEq_push_same hNS_pop _ c)
                    (envCommRel_imp (fun _ _ h => frameCommRel_push_same h _ c) hEnv_pop)
                    hValP (comm_pos_route b) hit'
                · have hSpN : Special (keyFn₁ n .dupNeg) :=
                    ⟨fun j hj => (hNoPos j hj).1, .inl rfl⟩
                  have hSpB : Special (keyFn₂ (g.nextId + b.toNat) .dupNeg) := by
                    refine ⟨fun j hj => (hNoPos j hj).2, ?_⟩
                    cases b
                    · exact .inr (.inl rfl)
                    · exact .inr (.inr rfl)
                  exact ih k1 (by omega) env₁ env₂ _ _ (.port p (b.toNat + 1))
                    (.port (g.nextId + b.toNat) 0) v
                    (nonSpecialEq_push_special hNS_pop hSpN hSpB c c)
                    (envCommRel_imp (fun _ _ h => frameCommRel_push_special h hSpN hSpB c c) hEnv_pop)
                    hValP (comm_pos_route b) hit'
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hiLt : i < g.nextId := g.lt_nextId_of_mem live
            have m₂ : (i, tag) ∈ (commOutput g p n).nodes := contract_retains_node live hp hn
            have w₂ : (commOutput g p n).HasWire z (.port i slot) :=
              comm_move reg cut w transport (comm_unchanged hp hn slot)
            have hKey : keyFn₂ i tag = keyFn₁ i tag := hKeySurv i tag hiLt hp hn
            refine stack_surviving_dispatch reg after w w₂ live m₂ hKey hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro sNext hTag hCase h
              have hle : sNext ≤ tag.aux.length := by
                rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
              exact ih k (Nat.lt_succ_self k) env₁ env₂ st₁ st₂ (.port i sNext) (.port i sNext) v hNS hEnv
                ⟨tag, live, hle⟩ (comm_unchanged hp hn sNext) h
            · intro hTag _ body hBody; subst hTag
              exact ih k (Nat.lt_succ_self k) ((i, st₁) :: env₁) ((i, st₂) :: env₂) st₁ st₂
                (.port i 2) (.port i 2) body
                hNS (envCommRel_cons (frameCommRel_refl hNS) hEnv)
                ⟨.lam, live, by decide⟩ (comm_unchanged hp hn 2) hBody
            · intro _ _; exact stackPositions_eq_of_envCommRel useStack hNS hEnv i
            · intro hTag _ fn arg hFn hArg; subst hTag
              exact ⟨ih k (Nat.lt_succ_self k) env₁ env₂ st₁ st₂ (.port i 0) (.port i 0) fn hNS hEnv
                       ⟨.app, live, by decide⟩ (comm_unchanged hp hn 0) hFn,
                     ih k (Nat.lt_succ_self k) env₁ env₂ st₁ st₂ (.port i 1) (.port i 1) arg hNS hEnv
                       ⟨.app, live, by decide⟩ (comm_unchanged hp hn 1) hArg⟩
            · intro hTag _ fn arg hFn hArg; subst hTag
              exact ⟨ih k (Nat.lt_succ_self k) env₁ env₂ st₁ st₂ (.port i 2) (.port i 2) fn hNS hEnv
                       ⟨.lapp, live, by decide⟩ (comm_unchanged hp hn 2) hFn,
                     ih k (Nat.lt_succ_self k) env₁ env₂ st₁ st₂ (.port i 1) (.port i 1) arg hNS hEnv
                       ⟨.lapp, live, by decide⟩ (comm_unchanged hp hn 1) hArg⟩
            · intro hTag b _ h; subst hTag
              exact ih k (Nat.lt_succ_self k) env₁ env₂ _ _ (.port i 0) (.port i 0) v
                (nonSpecialEq_push_same hNS _ b)
                (envCommRel_imp (fun _ _ h => frameCommRel_push_same h _ b) hEnv)
                ⟨.dupNeg, live, by decide⟩ (comm_unchanged hp hn 0) h
            · intro hTag _ b tl hTop h; subst hTag
              have hNotSp : ¬ Special (keyFn₁ i .dupPos) := hNotSpecPos i live
              have hTop₂ : lGet st₂ (keyFn₁ i .dupPos) = b :: tl := by
                rw [← hNS _ hNotSp, hTop]
              refine ⟨tl, hTop₂, ih k (Nat.lt_succ_self k) env₁ env₂ _ _
                (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) v
                (nonSpecialEq_pop_nonSpecial hNS _ tl)
                (envCommRel_imp (fun _ _ h => frameCommRel_pop_nonSpecial h hNotSp tl tl) hEnv)
                ⟨.dupPos, live, by cases b <;> decide⟩ (comm_unchanged hp hn _) h⟩

/-- Executable check for `DUP+ × DUP-` commutation (`same = false`) without `.dupPos` key collision. -/
def isValidFanComm (r : RefState) (f : Frame) : Bool :=
  if f.action == ⟨.dupPos, .dupNeg, some false⟩ then
    let kP := labelKey r f.positiveId .dupPos
    let kN := labelKey r f.negativeId .dupNeg
    let s : RefState := ⟨commOutput r.net f.positiveId f.negativeId, f :: r.past⟩
    let k0 := labelKey s (r.net.nextId + 0) .dupNeg
    let k1 := labelKey s (r.net.nextId + 1) .dupNeg
    let noPos (k : Option ForkKey) : Bool :=
      r.net.nodes.all fun (i, t) => t != .dupPos || labelKey r i .dupPos != k
    kP.isSome && kN.isSome && kP != kN &&
      (k0 == kN || (noPos kN && noPos k0)) &&
      (k1 == kN || (noPos kN && noPos k1))
  else false

theorem step_comm_stackRead {useStack : Nat → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (commB : isValidFanComm r f = true)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  unfold isValidFanComm at commB
  split at commB
  · next hActB =>
    have hAct : f.action = ⟨.dupPos, .dupNeg, some false⟩ := beq_iff_eq.mp hActB
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true] at commB
    rcases commB with ⟨⟨⟨⟨_, hNSome⟩, hKeyNe⟩, hC0⟩, hC1⟩
    have hWf := reference_compiled_wellFormed ct pre
    have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
        labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
    have hFront : ∀ c : Bool, labelKey s (r.net.nextId + (2 + c.toNat)) .dupPos =
        labelKey r f.positiveId .dupPos := fun c => labelKey_comm_front ct pre fire hAct hNSome c
    cases fire with
    | @fire p n a b rhs cut rule =>
      have ha : a = .dupPos := congrArg Action.positive hAct
      have hb : b = .dupNeg := congrArg Action.negative hAct
      subst ha; subst hb
      have hBit : o r p n = false := by
        have hp := congrArg Action.pairing hAct; simpa [frameOf, actionOf] using hp
      rw [hBit, comm_native_patch] at rule; cases rule
      have hCompat : ∀ br : Bool,
          labelKey ⟨commOutput r.net p n, frameOf o r p n .dupPos .dupNeg :: r.past⟩
            (r.net.nextId + br.toNat) .dupNeg = labelKey r n .dupNeg ∨
          (∀ i, (i, .dupPos) ∈ r.net.nodes →
            labelKey r i .dupPos ≠ labelKey r n .dupNeg ∧
            labelKey r i .dupPos ≠
              labelKey ⟨commOutput r.net p n, frameOf o r p n .dupPos .dupNeg :: r.past⟩
                (r.net.nextId + br.toNat) .dupNeg) := by
        intro br
        cases br with
        | false =>
          rcases hC0 with hEq | ⟨hNoN, hNo0⟩
          · exact .inl hEq
          · exact .inr fun i hi =>
              ⟨by simpa using hNoN (i, .dupPos) hi, by simpa using hNo0 (i, .dupPos) hi⟩
        | true =>
          rcases hC1 with hEq | ⟨hNoN, hNo1⟩
          · exact .inl hEq
          · exact .inr fun i hi =>
              ⟨by simpa using hNoN (i, .dupPos) hi, by simpa using hNo1 (i, .dupPos) hi⟩
      obtain ⟨fuel, hit⟩ := input
      exact ⟨fuel, comm_rawStackRead hWf cut (labelKey r) _ hSurv hKeyNe hFront hCompat
        fuel [] [] [] [] (.pin 0) (.pin 0) v (fun _ _ => rfl) envCommRel_nil rfl rfl hit⟩
  · cases commB

/-! ### 1.2 Stack-Indexed `DUP+ × APP` Preservation (Zero Side Conditions, Arbitrary `useStack`) -/

private def dupAppPatch : Net Tag := (nativeRhs false .dupPos .app).getD ⟨[], []⟩
private theorem dupApp_native_patch (choice : Bool) :
    nativeRhs choice .dupPos .app = some dupAppPatch := by cases choice <;> rfl
private abbrev dupAppOutput (g : Net Tag) (p n : Nat) :=
  contract nativeSignature g p n .dupPos .app dupAppPatch
private abbrev dupAppRouted (g : Net Tag) (p n : Nat) := route .dupPos p n g.nextId

private theorem dupApp_wires {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .dupPos .app) (u v : Endpoint) :
    (dupAppOutput g p n).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ dupAppRouted g p n e = some u ∧ dupAppRouted g p n d = some v) ∨
        Grid g.nextId u v := by
  let mark : Tag → Tag := fun t => if t = .app then .dupNeg else t
  have next : (g.mapLabels mark).nextId = g.nextId := by
    clear reg cut
    obtain ⟨ns, ws⟩ := g
    induction ns with
    | nil => rfl
    | cons a ns ih => exact congrArg (max (a.1 + 1)) ih
  have node {i t} (h : (i, t) ∈ g.nodes) : (i, mark t) ∈ (g.mapLabels mark).nodes :=
    List.mem_map_of_mem (f := fun (j, k) => (j, mark k)) h
  have marked : Regular (g.mapLabels mark) := by
    refine ⟨by simpa only [Net.mapLabels, List.map_map, Function.comp_def] using reg.nodes, reg.unique, ?_⟩
    intro i k hit
    obtain ⟨t, m, le⟩ := reg.declared hit
    exact ⟨mark t, node m, by cases t <;> exact le⟩
  have cut' : ActiveAt nativeSignature (g.mapLabels mark) p n .dupPos .dupNeg :=
    ⟨cut.1, node cut.2.1, node cut.2.2.1, rfl, rfl, cut.2.2.2.2.2⟩
  have old := FanNativeWires.wire_iff marked cut' (.inl rfl) comm_native_patch u v
  have eq : (contract nativeSignature (g.mapLabels mark) p n .dupPos .dupNeg commPatch).wires =
      (dupAppOutput g p n).wires := by
    simp only [dupAppOutput, contract, next]; rfl
  change (_ ∈ _ ∨ _ ∈ _) ↔ _ at old
  rw [eq, next] at old
  exact old

private theorem dupApp_move {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .dupPos .app)
    {e d u v : Endpoint} (w : g.HasWire e d)
    (h1 : dupAppRouted g p n e = some u) (h2 : dupAppRouted g p n d = some v) :
    (dupAppOutput g p n).HasWire u v :=
  (dupApp_wires reg cut _ _).mpr (.inl ⟨e, d, w, h1, h2⟩)

private theorem dupApp_born {g : Net Tag} {i : Nat} {t : Tag} (m : (i, t) ∈ dupAppPatch.nodes) :
    (g.nextId + i, t) ∈ (dupAppOutput g p n).nodes :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (g.nextId + j, t)) m)

private theorem dupApp_grid_wire {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .dupPos .app) (b c : Bool) :
    (dupAppOutput g p n).HasWire (.port (g.nextId + b.toNat) (c.toNat + 1))
      (.port (g.nextId + (2 + c.toNat)) (b.toNat + 1)) :=
  (dupApp_wires reg cut _ _).mpr (.inr ⟨b.toNat, c.toNat, by cases b <;> decide, by cases c <;> decide, .inl ⟨rfl, rfl⟩⟩)

theorem dupPos_app_rawStackRead [DecidableEq K] {useStack : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .dupPos .app)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (hKey2 : keyFn₂ (g.nextId + 2) .dupNeg = keyFn₁ p .dupPos)
    (hKey3 : keyFn₂ (g.nextId + 3) .dupPos = keyFn₁ p .dupPos)
    (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K)
    (e z : Endpoint) (v : Term)
    (valid : RawSocket g e) (transport : dupAppRouted g p n e = some z)
    (hit : rawStackRead useStack g keyFn₁ fuel env st e = some v) :
    rawStackRead useStack (dupAppOutput g p n) keyFn₂ (3 * fuel) env st z = some v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed
    (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (dupApp_native_patch false)))
  induction fuel using Nat.strongRecOn generalizing env st e z v with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin _ =>
        rw [rawStackRead_succ] at hit
        simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases hp : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, dupAppRouted, route, Ne.symm cut.1] at transport
          rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
          simp [beq_eq_false_iff_ne.mpr nz] at hit
        · by_cases hn : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, dupAppRouted, route] at transport
            obtain ⟨c, rfl⟩ := aux_of reg cut.2.2.1 w nz
            cases c with
            | false =>
              rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.2.1 st] at hit
              simp [classify] at hit
            | true =>
              rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.2.1 st] at hit
              simp only [classify] at hit
              obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
              cases k with
              | zero => cases hFn
              | succ k1 =>
                have hFnMove := stackMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1 st
                rw [rawStackRead_succ, hFnMove] at hFn
                simp only [beq_self_eq_true, ↓reduceIte, lPop] at hFn
                cases hStP : lGet st (keyFn₁ p .dupPos) with
                | nil => simp [hStP] at hFn
                | cons b tl =>
                  simp only [hStP] at hFn
                  have wNew1 : (dupAppOutput g p n).HasWire z (.port (g.nextId + 3) 0) :=
                    dupApp_move reg cut w transport (by simp [dupAppRouted, route, Ne.symm cut.1])
                  have m3 : (g.nextId + 3, Tag.dupPos) ∈ (dupAppOutput g p n).nodes :=
                    dupApp_born (by decide)
                  have mApp : (g.nextId + b.toNat, Tag.app) ∈ (dupAppOutput g p n).nodes :=
                    dupApp_born (by cases b <;> decide)
                  have m2 : (g.nextId + 2, Tag.dupNeg) ∈ (dupAppOutput g p n).nodes :=
                    dupApp_born (by decide)
                  have hMove1 : stackMove (dupAppOutput g p n) keyFn₂ z st =
                      (.follow (.port (g.nextId + 3) (b.toNat + 1)), lSet st (keyFn₁ p .dupPos) tl) := by
                    rw [stackMove_of_wire after keyFn₂ wNew1 m3 st]
                    simp only [beq_self_eq_true, ↓reduceIte, hKey3, lPop, hStP]
                    cases b <;> rfl
                  have hMove2 : stackMove (dupAppOutput g p n) keyFn₂
                      (.port (g.nextId + 3) (b.toNat + 1)) (lSet st (keyFn₁ p .dupPos) tl) =
                      (.application (.port (g.nextId + b.toNat) 0) (.port (g.nextId + b.toNat) 1),
                       lSet st (keyFn₁ p .dupPos) tl) := by
                    have wG : (dupAppOutput g p n).HasWire (.port (g.nextId + 3) (b.toNat + 1))
                        (.port (g.nextId + b.toNat) 2) := by
                      simpa using (dupApp_grid_wire reg cut b true).symm
                    rw [stackMove_of_wire after keyFn₂ wG mApp]; rfl
                  have hMove3 : stackMove (dupAppOutput g p n) keyFn₂
                      (.port (g.nextId + b.toNat) 1) (lSet st (keyFn₁ p .dupPos) tl) =
                      (.follow (.port (g.nextId + 2) 0),
                       lPush (keyFn₁ p .dupPos) b (lSet st (keyFn₁ p .dupPos) tl)) := by
                    have wG : (dupAppOutput g p n).HasWire (.port (g.nextId + b.toNat) 1)
                        (.port (g.nextId + 2) (b.toNat + 1)) := by
                      simpa using dupApp_grid_wire reg cut b false
                    rw [stackMove_of_wire after keyFn₂ wG m2]
                    cases b <;> simp [hKey2]
                  have hFuelEq : 3 * (k1 + 1 + 1) = (3 * k1 + 4) + 1 + 1 := by omega
                  rw [hFuelEq, rawStackRead_succ, hMove1]
                  dsimp only
                  rw [rawStackRead_succ, hMove2]
                  dsimp only
                  have hFnRec : rawStackRead useStack (dupAppOutput g p n) keyFn₂ (3 * k1) env
                      (lSet st (keyFn₁ p .dupPos) tl) (.port (g.nextId + b.toNat) 0) = some fn := by
                    have hPortEq : (if b then 2 else 1) = b.toNat + 1 := by cases b <;> rfl
                    rw [hPortEq] at hFn
                    exact ih k1 (by omega) env (lSet st (keyFn₁ p .dupPos) tl)
                      (.port p (b.toNat + 1)) (.port (g.nextId + b.toNat) 0) fn
                      ⟨.dupPos, cut.2.1, by cases b <;> decide⟩
                      (by cases b <;> simp [dupAppRouted, route]) hFn
                  have hFnRec' := rawStackRead_mono hFnRec (by omega : 3 * k1 ≤ 3 * k1 + 4)
                  have hArgRec : rawStackRead useStack (dupAppOutput g p n) keyFn₂ (3 * (k1 + 1)) env st
                      (.port (g.nextId + 2) 0) = some arg :=
                    ih (k1 + 1) (by omega) env st (.port n 1) (.port (g.nextId + 2) 0) arg
                      ⟨.app, cut.2.2.1, by decide⟩
                      (by simp [dupAppRouted, route, Ne.symm cut.1]) hArg
                  have hStBack : stackEq (lPush (keyFn₁ p .dupPos) b (lSet st (keyFn₁ p .dupPos) tl)) st = true := by
                    rw [stackEq_iff]; intro j
                    rw [lGet_lPush, lGet_lSet]
                    by_cases hjk : j = keyFn₁ p .dupPos
                    · subst hjk; simp [hStP]
                    · simp only [if_neg hjk]; rw [lGet_lSet, if_neg hjk]
                  have hArgStep : rawStackRead useStack (dupAppOutput g p n) keyFn₂ (3 * k1 + 4) env
                      (lSet st (keyFn₁ p .dupPos) tl) (.port (g.nextId + b.toNat) 1) = some arg := by
                    have hEq3 : 3 * k1 + 4 = (3 * (k1 + 1)) + 1 := by omega
                    rw [hEq3, rawStackRead_succ, hMove3]
                    dsimp only
                    rw [rawStackRead_congr (envStackEq_refl env) hStBack]
                    exact hArgRec
                  rw [hFnRec', hArgStep]; rfl
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hiLt : i < g.nextId := g.lt_nextId_of_mem live
            have m₂ : (i, tag) ∈ (dupAppOutput g p n).nodes := contract_retains_node live hp hn
            have w₂ : (dupAppOutput g p n).HasWire z (.port i slot) :=
              dupApp_move reg cut w transport (by simp [dupAppRouted, route, hp, hn])
            have hKey : keyFn₂ i tag = keyFn₁ i tag := hKeySurv i tag hiLt hp hn
            have hFuelEq : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
            rw [hFuelEq]
            refine stack_surviving_same reg after w w₂ live m₂ hKey hit ?_
            intro sNext env' st' u hle h
            exact rawStackRead_mono
              (ih k (Nat.lt_succ_self k) env' st' (.port i sNext) (.port i sNext) u
                ⟨tag, live, hle⟩ (by simp [dupAppRouted, route, hp, hn]) h)
              (by omega : 3 * k ≤ 3 * k + 2)

theorem step_dupPos_app_stackRead {useStack : Nat → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.dupPos, .app, none⟩)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  have hWf := reference_compiled_wellFormed ct pre
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupNeg = labelKey r f.positiveId .dupPos :=
    labelKey_posFan_born ct pre fire (congrArg Action.positive hAct) (congrArg Action.negative hAct)
      (by decide) rfl (dupApp_native_patch false) (by decide)
  have hK3 : labelKey s (r.net.nextId + 3) .dupPos = labelKey r f.positiveId .dupPos :=
    labelKey_posFan_born ct pre fire (congrArg Action.positive hAct) (congrArg Action.negative hAct)
      (by decide) rfl (dupApp_native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .dupPos := congrArg Action.positive hAct
    have hb : b = .app := congrArg Action.negative hAct
    subst ha; subst hb
    rw [dupApp_native_patch] at rule; cases rule
    obtain ⟨fuel, hit⟩ := input
    exact ⟨3 * fuel, dupPos_app_rawStackRead hWf cut (labelKey r) _ hSurv hK2 hK3
      fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit⟩

/-! ### 1.3 Stack-Indexed `LAPP × DUP-` Preservation (Zero Side Conditions, Arbitrary `useStack`) -/

theorem lapp_dupNeg_rawStackRead [DecidableEq K] {useStack : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (hKey2 : keyFn₂ (g.nextId + 2) .dupNeg = keyFn₁ n .dupNeg)
    (hKey3 : keyFn₂ (g.nextId + 3) .dupNeg = keyFn₁ n .dupNeg)
    (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K)
    (e z : Endpoint) (v : Term)
    (valid : RawSocket g e) (transport : FrozenCopyRead.routed g p n e = some z)
    (hit : rawStackRead useStack g keyFn₁ fuel env st e = some v) :
    rawStackRead useStack (FrozenCopyRead.output g p n) keyFn₂ fuel env st z = some v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed
    (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (FrozenCopyRead.native_patch false)))
  have hMove : ∀ {e d u v}, g.HasWire e d → FrozenCopyRead.routed g p n e = some u →
      FrozenCopyRead.routed g p n d = some v → (FrozenCopyRead.output g p n).HasWire u v :=
    fun hw h1 h2 => (FrozenCopyRead.wires reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
  have hBorn : ∀ {j t}, (j, t) ∈ FrozenCopyRead.patch.nodes →
      (g.nextId + j, t) ∈ (FrozenCopyRead.output g p n).nodes := fun m =>
    List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (g.nextId + j, t)) m)
  have hGrid : ∀ b j : Bool, (FrozenCopyRead.output g p n).HasWire
      (.port (g.nextId + b.toNat) (j.toNat + 1))
      (.port (g.nextId + (2 + j.toNat)) (b.toNat + 1)) := fun b j =>
    (FrozenCopyRead.wires reg cut _ _).mpr
      (.inr ⟨b.toNat, j.toNat, by cases b <;> decide, by cases j <;> decide, .inl ⟨rfl, rfl⟩⟩)
  induction fuel using Nat.strongRecOn generalizing env st e z v with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin _ =>
        rw [rawStackRead_succ] at hit
        simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases hp : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, FrozenCopyRead.routed, route, Ne.symm cut.1] at transport
          rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
          rcases slot with _ | _
          · exact (nz rfl).elim
          · simp [classify] at hit
        · by_cases hn : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, FrozenCopyRead.routed, route] at transport
            obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
            have hOld1 : stackMove g keyFn₁ e st =
                (.follow (.port n 0), lPush (keyFn₁ n .dupNeg) b st) := by
              rw [stackMove_of_wire reg keyFn₁ w cut.2.2.1 st]; cases b <;> rfl
            rw [rawStackRead_succ, hOld1] at hit
            dsimp only at hit
            cases k with
            | zero => cases hit
            | succ k1 =>
              have hOld2 := stackMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1
                (lPush (keyFn₁ n .dupNeg) b st)
              rw [rawStackRead_succ, hOld2] at hit
              simp only [classify] at hit
              obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
              have wNew1 : (FrozenCopyRead.output g p n).HasWire z (.port (g.nextId + b.toNat) 0) :=
                hMove w transport (by cases b <;> simp [FrozenCopyRead.routed, route, Ne.symm cut.1])
              have mLapp : (g.nextId + b.toNat, Tag.lapp) ∈ (FrozenCopyRead.output g p n).nodes :=
                hBorn (by cases b <;> decide)
              have m2 : (g.nextId + 2, Tag.dupNeg) ∈ (FrozenCopyRead.output g p n).nodes :=
                hBorn (by decide)
              have m3 : (g.nextId + 3, Tag.dupNeg) ∈ (FrozenCopyRead.output g p n).nodes :=
                hBorn (by decide)
              have hMove1 : stackMove (FrozenCopyRead.output g p n) keyFn₂ z st =
                  (.application (.port (g.nextId + b.toNat) 2) (.port (g.nextId + b.toNat) 1), st) := by
                rw [stackMove_of_wire after keyFn₂ wNew1 mLapp st]; rfl
              have hMoveFn : stackMove (FrozenCopyRead.output g p n) keyFn₂
                  (.port (g.nextId + b.toNat) 2) st =
                  (.follow (.port (g.nextId + 3) 0), lPush (keyFn₁ n .dupNeg) b st) := by
                have wG : (FrozenCopyRead.output g p n).HasWire (.port (g.nextId + b.toNat) 2)
                    (.port (g.nextId + 3) (b.toNat + 1)) := by simpa using hGrid b true
                rw [stackMove_of_wire after keyFn₂ wG m3 st]
                cases b <;> simp [hKey3]
              have hMoveArg : stackMove (FrozenCopyRead.output g p n) keyFn₂
                  (.port (g.nextId + b.toNat) 1) st =
                  (.follow (.port (g.nextId + 2) 0), lPush (keyFn₁ n .dupNeg) b st) := by
                have wG : (FrozenCopyRead.output g p n).HasWire (.port (g.nextId + b.toNat) 1)
                    (.port (g.nextId + 2) (b.toNat + 1)) := by simpa using hGrid b false
                rw [stackMove_of_wire after keyFn₂ wG m2 st]
                cases b <;> simp [hKey2]
              rw [rawStackRead_succ, hMove1]
              dsimp only
              have hFn' : rawStackRead useStack (FrozenCopyRead.output g p n) keyFn₂ (k1 + 1) env st
                  (.port (g.nextId + b.toNat) 2) = some fn := by
                rw [rawStackRead_succ, hMoveFn]; dsimp only
                exact ih k1 (by omega) env (lPush (keyFn₁ n .dupNeg) b st)
                  (.port p 2) (.port (g.nextId + 3) 0) fn
                  ⟨.lapp, cut.2.1, by decide⟩ (by simp [FrozenCopyRead.routed, route]) hFn
              have hArg' : rawStackRead useStack (FrozenCopyRead.output g p n) keyFn₂ (k1 + 1) env st
                  (.port (g.nextId + b.toNat) 1) = some arg := by
                rw [rawStackRead_succ, hMoveArg]; dsimp only
                exact ih k1 (by omega) env (lPush (keyFn₁ n .dupNeg) b st)
                  (.port p 1) (.port (g.nextId + 2) 0) arg
                  ⟨.lapp, cut.2.1, by decide⟩ (by simp [FrozenCopyRead.routed, route]) hArg
              rw [hFn', hArg']; rfl
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hiLt : i < g.nextId := g.lt_nextId_of_mem live
            have m₂ : (i, tag) ∈ (FrozenCopyRead.output g p n).nodes := contract_retains_node live hp hn
            have w₂ : (FrozenCopyRead.output g p n).HasWire z (.port i slot) :=
              hMove w transport (by simp [FrozenCopyRead.routed, route, hp, hn])
            have hKey : keyFn₂ i tag = keyFn₁ i tag := hKeySurv i tag hiLt hp hn
            refine stack_surviving_same reg after w w₂ live m₂ hKey hit ?_
            intro sNext env' st' u hle h
            exact ih k (Nat.lt_succ_self k) env' st' (.port i sNext) (.port i sNext) u
              ⟨tag, live, hle⟩ (by simp [FrozenCopyRead.routed, route, hp, hn]) h

theorem step_lapp_dupNeg_stackRead {useStack : Nat → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.lapp, .dupNeg, none⟩)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  have hWf := reference_compiled_wellFormed ct pre
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (FrozenCopyRead.native_patch false) (by decide)
  have hK3 : labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (FrozenCopyRead.native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lapp := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [FrozenCopyRead.native_patch] at rule; cases rule
    obtain ⟨fuel, hit⟩ := input
    exact ⟨fuel, lapp_dupNeg_rawStackRead hWf cut (labelKey r) _ hSurv hK2 hK3
      fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit⟩

/-! ### 1.4 NEW — Stack-Indexed Mixed-Placement `LAPP × {APP, FRC, NFRC-}` Rotation
    (Closing Track 29H Open Frontier #3) & Polarity Impossibility of `LAPP × LAM`, `DUP+ × LAPP` -/

/-- Polarity impossibility: `.lapp` and `.lam` are both positive, so `LAPP × LAM` never fires. -/
theorem nativeRhs_lapp_lam_none (same : Bool) : nativeRhs same .lapp .lam = none := by
  cases same <;> rfl

/-- Polarity impossibility: `.dupPos` and `.lapp` are both positive, so `DUP+ × LAPP` never fires. -/
theorem nativeRhs_dupPos_lapp_none (same : Bool) : nativeRhs same .dupPos .lapp = none := by
  cases same <;> rfl

private def lappRotPatch (c : Tag) : Net Tag := (nativeRhs false .lapp c).getD ⟨[], []⟩

private theorem lappRot_native_patch (choice : Bool) {c : Tag}
    (hc : c = .app ∨ c = .frc ∨ c = .nfrcNeg) :
    nativeRhs choice .lapp c = some (lappRotPatch c) := by
  rcases hc with rfl | rfl | rfl <;> cases choice <;> rfl

private def lappRotRt (p n bound : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i == p then
      if s == 1 then some (.port bound 1)
      else if s == 2 then some (.port bound 0)
      else none
    else if i == n then
      if s == 0 then none else some (.port (bound + 1) s)
    else some (.port i s)

private theorem lappRot_wires {g : Net Tag} {p n : Nat} {c : Tag}
    (hc : c = .app ∨ c = .frc ∨ c = .nfrcNeg)
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n .lapp c) (u v : Endpoint) :
    (contract nativeSignature g p n .lapp c (lappRotPatch c)).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ lappRotRt p n g.nextId e = some u ∧ lappRotRt p n g.nextId d = some v) ∨
      ((u, v) = (.port (g.nextId + 1) 0, .port g.nextId 2) ∨
       (v, u) = (.port (g.nextId + 1) 0, .port g.nextId 2)) := by
  let b := g.nextId
  rcases hc with rfl | rfl | rfl
  · -- c = .app
    let ps : List FanNativeWires.Plug :=
      [(0, .port b 1), (1, .port b 0), (2, .port (b + 1) 1), (3, .port (b + 1) 2)]
    have hCong : FanNativeWires.Cong
        ((lappRotPatch .app).wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
        (ps.map FanNativeWires.linkPlug ++ [(.port (b + 1) 0, .port b 2)].map pOuterWire) := by
      change List.Perm
        [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 1)),
         FanNativeWires.pack (.socket 1, .outer (.port (b + 0) 0)),
         FanNativeWires.pack (.outer (.port (b + 1) 0), .outer (.port (b + 0) 2)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 1)),
         FanNativeWires.pack (.socket 3, .outer (.port (b + 1) 2))]
        [FanNativeWires.pack (.socket 0, .outer (.port b 1)),
         FanNativeWires.pack (.socket 1, .outer (.port b 0)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 1)),
         FanNativeWires.pack (.socket 3, .outer (.port (b + 1) 2)),
         FanNativeWires.pack (.outer (.port (b + 1) 0), .outer (.port b 2))]
      simp only [Nat.add_zero]
      exact List.Perm.cons _ (List.Perm.cons _
        (List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _))))
    have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
        (ContractWire.oldEnd p n Tag.lapp.aux.length e).map (FanNativeWires.plugAll ps) =
        (lappRotRt p n b e).map ContractWire.Joint.outer := by
      intro e he
      cases e with
      | pin k => rfl
      | port i s =>
        by_cases hp : i = p
        · subst i
          have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
          rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, lappRotRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · by_cases hn : i = n
          · subst i
            have hle : s ≤ 2 := slot_of_end_mem reg cut.2.2.1 he
            rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, lappRotRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
          · simp [ContractWire.oldEnd, lappRotRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
    simpa only [List.mem_singleton] using pendant_wire_iff reg cut ps [(.port (b + 1) 0, .port b 2)] rfl hCong (lappRotRt p n b) hRt u v
  · -- c = .frc
    let ps : List FanNativeWires.Plug :=
      [(0, .port b 1), (1, .port b 0), (2, .port (b + 1) 1)]
    have hCong : FanNativeWires.Cong
        ((lappRotPatch .frc).wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
        (ps.map FanNativeWires.linkPlug ++ [(.port (b + 1) 0, .port b 2)].map pOuterWire) := by
      change List.Perm
        [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 1)),
         FanNativeWires.pack (.socket 1, .outer (.port (b + 0) 0)),
         FanNativeWires.pack (.outer (.port (b + 1) 0), .outer (.port (b + 0) 2)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 1))]
        [FanNativeWires.pack (.socket 0, .outer (.port b 1)),
         FanNativeWires.pack (.socket 1, .outer (.port b 0)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 1)),
         FanNativeWires.pack (.outer (.port (b + 1) 0), .outer (.port b 2))]
      simp only [Nat.add_zero]
      exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
    have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
        (ContractWire.oldEnd p n Tag.lapp.aux.length e).map (FanNativeWires.plugAll ps) =
        (lappRotRt p n b e).map ContractWire.Joint.outer := by
      intro e he
      cases e with
      | pin k => rfl
      | port i s =>
        by_cases hp : i = p
        · subst i
          have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
          rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, lappRotRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · by_cases hn : i = n
          · subst i
            have hle : s ≤ 1 := slot_of_end_mem reg cut.2.2.1 he
            rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, lappRotRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
          · simp [ContractWire.oldEnd, lappRotRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
    simpa only [List.mem_singleton] using pendant_wire_iff reg cut ps [(.port (b + 1) 0, .port b 2)] rfl hCong (lappRotRt p n b) hRt u v
  · -- c = .nfrcNeg
    let ps : List FanNativeWires.Plug :=
      [(0, .port b 1), (1, .port b 0), (2, .port (b + 1) 1)]
    have hCong : FanNativeWires.Cong
        ((lappRotPatch .nfrcNeg).wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
        (ps.map FanNativeWires.linkPlug ++ [(.port (b + 1) 0, .port b 2)].map pOuterWire) := by
      change List.Perm
        [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 1)),
         FanNativeWires.pack (.socket 1, .outer (.port (b + 0) 0)),
         FanNativeWires.pack (.outer (.port (b + 1) 0), .outer (.port (b + 0) 2)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 1))]
        [FanNativeWires.pack (.socket 0, .outer (.port b 1)),
         FanNativeWires.pack (.socket 1, .outer (.port b 0)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 1)),
         FanNativeWires.pack (.outer (.port (b + 1) 0), .outer (.port b 2))]
      simp only [Nat.add_zero]
      exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
    have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
        (ContractWire.oldEnd p n Tag.lapp.aux.length e).map (FanNativeWires.plugAll ps) =
        (lappRotRt p n b e).map ContractWire.Joint.outer := by
      intro e he
      cases e with
      | pin k => rfl
      | port i s =>
        by_cases hp : i = p
        · subst i
          have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
          rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, lappRotRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · by_cases hn : i = n
          · subst i
            have hle : s ≤ 1 := slot_of_end_mem reg cut.2.2.1 he
            rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, lappRotRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
          · simp [ContractWire.oldEnd, lappRotRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
    simpa only [List.mem_singleton] using pendant_wire_iff reg cut ps [(.port (b + 1) 0, .port b 2)] rfl hCong (lappRotRt p n b) hRt u v

/-- **Unified `LAPP × {APP, FRC, NFRC-}` Rotation Theorem (`lapp_rotate_rawStackRead`)**:
    Preserves `rawStackRead useStack` at the **exact same fuel** with **zero side conditions**
    for **arbitrary `useStack : Nat → Bool`**. -/
theorem lapp_rotate_rawStackRead [DecidableEq K] {useStack : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat} {c : Tag}
    (hc : c = .app ∨ c = .frc ∨ c = .nfrcNeg)
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .lapp c)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K)
    (e z : Endpoint) (v : Term)
    (valid : RawSocket g e) (transport : lappRotRt p n g.nextId e = some z)
    (hit : rawStackRead useStack g keyFn₁ fuel env st e = some v) :
    rawStackRead useStack (contract nativeSignature g p n .lapp c (lappRotPatch c))
      keyFn₂ fuel env st z = some v := by
  let outG := contract nativeSignature g p n .lapp c (lappRotPatch c)
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed
    (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (lappRot_native_patch false hc)))
  have hMove : ∀ {e d u v}, g.HasWire e d → lappRotRt p n g.nextId e = some u →
      lappRotRt p n g.nextId d = some v → outG.HasWire u v :=
    fun hw h1 h2 => (lappRot_wires hc reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
  have hBornApp : (g.nextId, Tag.app) ∈ outG.nodes := by
    have m : (0, Tag.app) ∈ (lappRotPatch c).nodes := by rcases hc with rfl | rfl | rfl <;> decide
    have m' : (g.nextId + 0, Tag.app) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (g.nextId + j, t)) m)
    simpa using m'
  have hBornC : (g.nextId + 1, c) ∈ outG.nodes := by
    apply List.mem_append_right
    have m : (1, c) ∈ (lappRotPatch c).nodes := by rcases hc with rfl | rfl | rfl <;> decide
    exact List.mem_map_of_mem (f := fun (j, t) => (g.nextId + j, t)) m
  have hIntern : outG.HasWire (.port (g.nextId + 1) 0) (.port g.nextId 2) :=
    (lappRot_wires hc reg cut _ _).mpr (.inr (.inl rfl))
  induction fuel using Nat.strongRecOn generalizing env st e z v with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin _ =>
        rw [rawStackRead_succ] at hit
        simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases hp : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, lappRotRt, Ne.symm cut.1] at transport
          rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
          rcases slot with _ | _
          · exact (nz rfl).elim
          · simp [classify] at hit
        · by_cases hn : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, lappRotRt] at transport
            rcases hc with rfl | rfl | rfl
            · -- c = .app
              obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
              cases b with
              | false =>
                rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.2.1 st] at hit
                simp [classify] at hit
              | true =>
                rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.2.1 st] at hit
                simp only [classify] at hit
                obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                cases k with
                | zero => cases hFn
                | succ k1 =>
                  rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1 st] at hFn
                  simp only [classify] at hFn
                  obtain ⟨fn1, hFn1, hRest1⟩ := Option.bind_eq_some_iff.mp hFn
                  obtain ⟨arg1, hArg1, rfl⟩ := Option.map_eq_some_iff.mp hRest1
                  have wNew1 : outG.HasWire z (.port (g.nextId + 1) 2) :=
                    hMove w transport (by simp [lappRotRt, Ne.symm cut.1])
                  rw [rawStackRead_succ, stackMove_of_wire after keyFn₂ wNew1 hBornC st]
                  simp only [classify]
                  have hLeft : rawStackRead useStack outG keyFn₂ (k1 + 1) env st (.port (g.nextId + 1) 0) =
                      some (.app fn1 arg1) := by
                    rw [rawStackRead_succ, stackMove_of_wire after keyFn₂ hIntern hBornApp st]
                    simp only [classify]
                    have r1 := ih k1 (by omega) env st (.port p 2) (.port g.nextId 0) fn1
                      ⟨.lapp, cut.2.1, by decide⟩ (by simp [lappRotRt]) hFn1
                    have r2 := ih k1 (by omega) env st (.port p 1) (.port g.nextId 1) arg1
                      ⟨.lapp, cut.2.1, by decide⟩ (by simp [lappRotRt]) hArg1
                    rw [r1, r2]; rfl
                  have hRight := ih (k1 + 1) (by omega) env st (.port n 1) (.port (g.nextId + 1) 1) arg
                    ⟨.app, cut.2.2.1, by decide⟩ (by simp [lappRotRt, Ne.symm cut.1]) hArg
                  rw [hLeft, hRight]; rfl
            · -- c = .frc
              have rflSlot : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz
              subst rflSlot
              rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.2.1 st] at hit
              simp only [classify] at hit
              cases k with
              | zero => cases hit
              | succ k1 =>
                rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1 st] at hit
                simp only [classify] at hit
                obtain ⟨fn1, hFn1, hRest1⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg1, hArg1, rfl⟩ := Option.map_eq_some_iff.mp hRest1
                have wNew1 : outG.HasWire z (.port (g.nextId + 1) 1) :=
                  hMove w transport (by simp [lappRotRt, Ne.symm cut.1])
                rw [rawStackRead_succ, stackMove_of_wire after keyFn₂ wNew1 hBornC st]
                simp only [classify]
                rw [rawStackRead_succ, stackMove_of_wire after keyFn₂ hIntern hBornApp st]
                simp only [classify]
                have r1 := ih k1 (by omega) env st (.port p 2) (.port g.nextId 0) fn1
                  ⟨.lapp, cut.2.1, by decide⟩ (by simp [lappRotRt]) hFn1
                have r2 := ih k1 (by omega) env st (.port p 1) (.port g.nextId 1) arg1
                  ⟨.lapp, cut.2.1, by decide⟩ (by simp [lappRotRt]) hArg1
                rw [r1, r2]; rfl
            · -- c = .nfrcNeg
              have rflSlot : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz
              subst rflSlot
              rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.2.1 st] at hit
              simp only [classify] at hit
              cases k with
              | zero => cases hit
              | succ k1 =>
                rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1 st] at hit
                simp only [classify] at hit
                obtain ⟨fn1, hFn1, hRest1⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg1, hArg1, rfl⟩ := Option.map_eq_some_iff.mp hRest1
                have wNew1 : outG.HasWire z (.port (g.nextId + 1) 1) :=
                  hMove w transport (by simp [lappRotRt, Ne.symm cut.1])
                rw [rawStackRead_succ, stackMove_of_wire after keyFn₂ wNew1 hBornC st]
                simp only [classify]
                rw [rawStackRead_succ, stackMove_of_wire after keyFn₂ hIntern hBornApp st]
                simp only [classify]
                have r1 := ih k1 (by omega) env st (.port p 2) (.port g.nextId 0) fn1
                  ⟨.lapp, cut.2.1, by decide⟩ (by simp [lappRotRt]) hFn1
                have r2 := ih k1 (by omega) env st (.port p 1) (.port g.nextId 1) arg1
                  ⟨.lapp, cut.2.1, by decide⟩ (by simp [lappRotRt]) hArg1
                rw [r1, r2]; rfl
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hiLt : i < g.nextId := g.lt_nextId_of_mem live
            have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
            have w₂ : outG.HasWire z (.port i slot) :=
              hMove w transport (by simp [lappRotRt, hp, hn])
            have hKey : keyFn₂ i tag = keyFn₁ i tag := hKeySurv i tag hiLt hp hn
            refine stack_surviving_same reg after w w₂ live m₂ hKey hit ?_
            intro sNext env' st' u hle h
            exact ih k (Nat.lt_succ_self k) env' st' (.port i sNext) (.port i sNext) u
              ⟨tag, live, hle⟩ (by simp [lappRotRt, hp, hn]) h

theorem step_lapp_rotate_stackRead {useStack : Nat → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term} {c : Tag}
    (hc : c = .app ∨ c = .frc ∨ c = .nfrcNeg)
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.lapp, c, none⟩)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lapp := congrArg Action.positive hAct
    have hb : b = c := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lappRot_native_patch _ hc] at rule; cases rule
    obtain ⟨fuel, hit⟩ := input
    exact ⟨fuel, lapp_rotate_rawStackRead hc wf cut (labelKey r) _ hSurv
      fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit⟩

/-! ### 1.5 NEW — Stack-Indexed `NFRC+ × FRC` Preservation (Zero Side Conditions, Arbitrary `useStack`) -/

private def nfrcFrcPatch : Net Tag := (nativeRhs false .nfrcPos .frc).getD ⟨[], []⟩
private theorem nfrcFrc_native_patch (choice : Bool) :
    nativeRhs choice .nfrcPos .frc = some nfrcFrcPatch := by cases choice <;> rfl

private def nfrcFrcRt (p n bound : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i == p then if s == 1 then some (.port bound 0) else none
    else if i == n then if s == 1 then some (.port (bound + 1) 0) else none
    else some (.port i s)

private theorem nfrcFrc_wires {g : Net Tag} {p n : Nat}
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n .nfrcPos .frc) (u v : Endpoint) :
    (contract nativeSignature g p n .nfrcPos .frc nfrcFrcPatch).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ nfrcFrcRt p n g.nextId e = some u ∧ nfrcFrcRt p n g.nextId d = some v) ∨
      ((u, v) = (.port g.nextId 1, .port (g.nextId + 1) 1) ∨
       (v, u) = (.port g.nextId 1, .port (g.nextId + 1) 1)) := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug := [(0, .port b 0), (1, .port (b + 1) 0)]
  have hCong : FanNativeWires.Cong
      (nfrcFrcPatch.wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ [(.port b 1, .port (b + 1) 1)].map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .outer (.port (b + 1) 1))]
      [FanNativeWires.pack (.socket 0, .outer (.port b 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.outer (.port b 1), .outer (.port (b + 1) 1))]
    simp only [Nat.add_zero]
    exact List.Perm.refl _
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.nfrcPos.aux.length e).map (FanNativeWires.plugAll ps) =
      (nfrcFrcRt p n b e).map ContractWire.Joint.outer := by
    intro e he
    cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i
        have hle : s ≤ 1 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, nfrcFrcRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i
          have hle : s ≤ 1 := slot_of_end_mem reg cut.2.2.1 he
          rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, nfrcFrcRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, nfrcFrcRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  simpa only [List.mem_singleton] using pendant_wire_iff reg cut ps [(.port b 1, .port (b + 1) 1)] rfl hCong (nfrcFrcRt p n b) hRt u v

theorem step_nfrc_frc_stackRead {useStack : Nat → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.nfrcPos, .frc, none⟩)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .nfrcPos := congrArg Action.positive hAct
    have hb : b = .frc := congrArg Action.negative hAct
    subst ha; subst hb
    rw [nfrcFrc_native_patch] at rule; cases rule
    let outG := contract nativeSignature r.net p n .nfrcPos .frc nfrcFrcPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .nfrcPos .frc :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → nfrcFrcRt p n r.net.nextId e = some u →
        nfrcFrcRt p n r.net.nextId d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (nfrcFrc_wires reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBorn0 : (r.net.nextId, Tag.frc) ∈ outG.nodes := by
      have m : (r.net.nextId + 0, Tag.frc) ∈ outG.nodes :=
        List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (r.net.nextId + j, t))
          (by decide : (0, Tag.frc) ∈ nfrcFrcPatch.nodes))
      simpa using m
    have hBorn1 : (r.net.nextId + 1, Tag.nfrcPos) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (r.net.nextId + j, t))
        (by decide : (1, Tag.nfrcPos) ∈ nfrcFrcPatch.nodes))
    have hIntern : outG.HasWire (.port r.net.nextId 1) (.port (r.net.nextId + 1) 1) :=
      (nfrcFrc_wires reg cut _ _).mpr (.inr (.inl rfl))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        RawSocket r.net e → nfrcFrcRt p n r.net.nextId e = some z →
        rawStackRead useStack r.net kf1 k env st e = some u →
        rawStackRead useStack outG kf2 k env st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid transport hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, nfrcFrcRt, Ne.symm cut.1] at transport
            have rflS : slot = 1 := aux_unary reg cut.2.1 w rfl nz
            subst rflS
            rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            simp only [classify] at hit
            cases k0 with
            | zero => cases hit
            | succ k1 =>
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2 cut.2.2.1 st] at hit
              simp only [classify] at hit
              have wNew : outG.HasWire z (.port r.net.nextId 0) :=
                hMove w transport (by simp [nfrcFrcRt])
              rw [rawStackRead_succ, stackMove_of_wire after kf2 wNew hBorn0 st]
              simp only [classify]
              rw [rawStackRead_succ, stackMove_of_wire after kf2 hIntern hBorn1 st]
              simp only [classify]
              exact ih k1 (by omega) env st (.port n 1) (.port (r.net.nextId + 1) 0) u
                ⟨.frc, cut.2.2.1, by decide⟩ (by simp [nfrcFrcRt, Ne.symm cut.1]) hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl
                have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, nfrcFrcRt] at transport
              have rflS : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz
              subst rflS
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit
              simp only [classify] at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hit
                simp only [classify] at hit
                have wNew : outG.HasWire z (.port (r.net.nextId + 1) 0) :=
                  hMove w transport (by simp [nfrcFrcRt, Ne.symm cut.1])
                rw [rawStackRead_succ, stackMove_of_wire after kf2 wNew hBorn1 st]
                simp only [classify]
                rw [rawStackRead_succ, stackMove_of_wire after kf2 hIntern.symm hBorn0 st]
                simp only [classify]
                exact ih k1 (by omega) env st (.port p 1) (.port r.net.nextId 0) u
                  ⟨.nfrcPos, cut.2.1, by decide⟩ (by simp [nfrcFrcRt]) hit
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < r.net.nextId := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) :=
                hMove w transport (by simp [nfrcFrcRt, hp, hn])
              refine stack_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
              intro sNext env' st' u' hle h
              exact ih k0 (Nat.lt_succ_self k0) env' st' (.port i sNext) (.port i sNext) u'
                ⟨tag, live, hle⟩ (by simp [nfrcFrcRt, hp, hn]) h

/-! ### 1.6 Stack-Indexed `NFRC+ × NFRC-` Annihilation (Arbitrary `useStack`) -/

private def nfrcAnnPatch : Net Tag := ⟨[], [(.pin 0, .pin 1)]⟩
private theorem nfrcAnn_native_patch (choice : Bool) :
    nativeRhs choice .nfrcPos .nfrcNeg = some nfrcAnnPatch := by cases choice <;> rfl
private theorem nfrcAnn_typed : ValidRHS nativeSignature .nfrcPos .nfrcNeg nfrcAnnPatch :=
  nativeRhs_valid .nfrcPos .nfrcNeg false nfrcAnnPatch (nfrcAnn_native_patch false)

private theorem no_self_loop {g : Net Tag} (reg : Regular g) {e : Endpoint}
    (w : g.HasWire e e) : False := by
  have hmem : (e, e) ∈ g.wires := w.elim id id
  have hnd : (g.wires.flatMap fun (u, v) => [u, v]).Nodup := reg.unique
  generalize g.wires = ws at hmem hnd
  induction ws with
  | nil => cases hmem
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact hnd.1 List.mem_cons_self
    · exact ih htl hnd.2.2

private theorem nfrcAnn_splice {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .nfrcPos .nfrcNeg)
    {u v : Endpoint} (hu : u.away p n) (hv : v.away p n)
    (w1 : g.HasWire u (.port p 1)) (w2 : g.HasWire (.port n 1) v) :
    (contract nativeSignature g p n .nfrcPos .nfrcNeg nfrcAnnPatch).HasWire u v := by
  have reg := Regular.of_wellFormed wf
  have hne : u ≠ v := by
    rintro rfl
    exact cut.1 (Endpoint.port.inj (other_unique reg w1 w2.symm)).1
  have hnp : n ≠ p := cut.1.symm
  have oldOut : ∀ {e : Endpoint}, e.away p n → ContractWire.oldEnd p n 1 e = some (.outer e) := by
    intro e he; cases e with | pin => rfl | port m k => simp [ContractWire.oldEnd, he.1, he.2]
  have fWalk : ∀ {x y : Endpoint} {a b : ContractWire.Joint},
      g.HasWire x y → ContractWire.oldEnd p n 1 x = some a → ContractWire.oldEnd p n 1 y = some b →
      ContractWire.Connectivity.Walk
        (ContractWirePath.staged nativeSignature g p n .nfrcPos nfrcAnnPatch) a b := by
    intro x y a b hw hx hy
    have ins {s t z z'} (mem : (s, t) ∈ g.wires)
        (hs : ContractWire.oldEnd p n 1 s = some z) (ht : ContractWire.oldEnd p n 1 t = some z') :
        ContractWire.Connectivity.Walk
          (ContractWirePath.staged nativeSignature g p n .nfrcPos nfrcAnnPatch) z z' :=
      .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(s, t), mem, by
        change ContractWire.both (ContractWire.oldEnd p n 1) (s, t) = some (z, z')
        simp [ContractWire.both, hs, ht]⟩))
    exact hw.elim (fun m => ins m hx hy) (fun m => (ins m hy hx).symm)
  have wL := fWalk w1 (oldOut hu) (b := .socket 0) (by simp [ContractWire.oldEnd])
  have wR := fWalk w2 (a := .socket 1) (by simp [ContractWire.oldEnd, hnp]) (oldOut hv)
  have wP : ContractWire.Connectivity.Walk
      (ContractWirePath.staged nativeSignature g p n .nfrcPos nfrcAnnPatch) (.socket 0) (.socket 1) :=
    .edge (List.mem_append_right _ (.head _))
  exact (ContractWirePath.hasWire_iff wf cut nfrcAnn_typed u v).mpr ⟨hne, wL.trans (wP.trans wR)⟩

theorem step_nfrc_ann_stackRead {useStack : Nat → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.nfrcPos, .nfrcNeg, none⟩)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .nfrcPos := congrArg Action.positive hAct
    have hb : b = .nfrcNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [nfrcAnn_native_patch] at rule; cases rule
    let outG := contract nativeSignature r.net p n .nfrcPos .nfrcNeg nfrcAnnPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .nfrcPos .nfrcNeg :: r.past⟩
    have hRetain : ∀ {u w : Endpoint}, r.net.HasWire u w → u.away p n → w.away p n → outG.HasWire u w :=
      fun hw hu hw' => hw.elim (fun m => .inl (contract_retains_wire m hu hw'))
        (fun m => .inr (contract_retains_wire m hw' hu))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e : Endpoint) (u : Term),
        RawSocket r.net e → e.away p n →
        rawStackRead useStack r.net kf1 k env st e = some u →
        rawStackRead useStack outG kf2 k env st e = some u from
      hGen fuel [] [] (.pin 0) v rfl trivial hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e u valid he hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        have followTarget : ∀ {k' : Nat} {eOld target : Endpoint} {u' : Term},
            k' < k0 + 1 → r.net.HasWire eOld target → target.away p n → outG.HasWire e target →
            rawStackRead useStack r.net kf1 (k' + 1) env st eOld = some u' →
            rawStackRead useStack outG kf2 (k' + 1) env st e = some u' := by
          intro k' eOld target u' hltF wOld htAway wNew hitOld
          cases target with
          | pin _ =>
            rw [rawStackRead_succ] at hitOld
            simp [stackMove, ReadbackSockets.mate_of_wire reg wOld] at hitOld
          | port i slot =>
            obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire wOld.symm)
            have hiLt : i < r.net.nextId := r.net.lt_nextId_of_mem live
            have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live htAway.1 htAway.2
            refine stack_surviving_same reg after wOld wNew live m₂ (hSurv i tag hiLt htAway.1 htAway.2) hitOld ?_
            intro sNext env' st' u'' hle h
            exact ih k' hltF env' st' (.port i sNext) u'' ⟨tag, live, hle⟩ htAway h
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ =>
          rw [rawStackRead_succ] at hit
          simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              rw [eq] at he; exact he.2 rfl
            have rflS : slot = 1 := aux_unary reg cut.2.1 w rfl nz
            subst rflS
            rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            simp only [classify] at hit
            cases k0 with
            | zero => cases hit
            | succ k1 =>
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2 cut.2.2.1 st] at hit
              simp only [classify] at hit
              cases k1 with
              | zero => cases hit
              | succ k2 =>
                obtain ⟨target2, w2⟩ := RootComponentProjection.connected wf
                  (show RawSocket r.net (.port n 1) from ⟨.nfrcNeg, cut.2.2.1, by decide⟩)
                have hAway2 : target2.away p n := by
                  cases target2 with
                  | pin _ => trivial
                  | port j s2 =>
                    refine ⟨?_, ?_⟩
                    · rintro rfl
                      have nz2 : s2 ≠ 0 := by
                        rintro rfl; exact Nat.zero_ne_one (Endpoint.port.inj (other_unique reg w2.symm cut.2.2.2.2.2)).2.symm
                      have rflS2 : s2 = 1 := aux_unary reg cut.2.1 w2 rfl nz2
                      subst rflS2
                      have eq := other_unique reg w.symm w2.symm
                      rw [eq] at he; exact he.2 rfl
                    · rintro rfl
                      have nz2 : s2 ≠ 0 := by
                        rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w2.symm cut.2.2.2.2.2.symm)).1.symm
                      have rflS2 : s2 = 1 := aux_unary reg cut.2.2.1 w2 rfl nz2
                      subst rflS2; exact no_self_loop reg w2
                have wSplice := nfrcAnn_splice wf cut he hAway2 w w2
                exact rawStackRead_mono (followTarget (by omega) w2 hAway2 wSplice hit) (by omega)
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                rw [eq] at he; exact he.1 rfl
              have rflS : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz
              subst rflS
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit
              simp only [classify] at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hit
                simp only [classify] at hit
                cases k1 with
                | zero => cases hit
                | succ k2 =>
                  obtain ⟨target2, w2⟩ := RootComponentProjection.connected wf
                    (show RawSocket r.net (.port p 1) from ⟨.nfrcPos, cut.2.1, by decide⟩)
                  have hAway2 : target2.away p n := by
                    cases target2 with
                    | pin _ => trivial
                    | port j s2 =>
                      refine ⟨?_, ?_⟩
                      · rintro rfl
                        have nz2 : s2 ≠ 0 := by
                          rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w2.symm cut.2.2.2.2.2)).1
                        have rflS2 : s2 = 1 := aux_unary reg cut.2.1 w2 rfl nz2
                        subst rflS2; exact no_self_loop reg w2
                      · rintro rfl
                        have nz2 : s2 ≠ 0 := by
                          rintro rfl; exact Nat.zero_ne_one (Endpoint.port.inj (other_unique reg w2.symm cut.2.2.2.2.2.symm)).2.symm
                        have rflS2 : s2 = 1 := aux_unary reg cut.2.2.1 w2 rfl nz2
                        subst rflS2
                        have eq := other_unique reg w.symm w2.symm
                        rw [eq] at he; exact he.1 rfl
                  have wSplice := (nfrcAnn_splice wf cut hAway2 he w2.symm w.symm).symm
                  exact rawStackRead_mono (followTarget (by omega) w2 hAway2 wSplice hit) (by omega)
            · exact followTarget (Nat.lt_succ_self k0) w ⟨hp, hn⟩ (hRetain w he ⟨hp, hn⟩) hit

/-! ### 1.7 Stack-Indexed `LAM × NFRC-` Preservation (Remapping `p ↦ bound` in `env` & `useStack`) -/

/-- Remap physical lambda id `p` to its fresh copy `bound` in `useStack`. -/
def remapUseStack (useStack : Nat → Bool) (p bound : Nat) : Nat → Bool :=
  fun m => if m = bound then useStack p else useStack m

private def remapLamEnv (p bound : Nat) (env : List (Nat × FanStack K)) : List (Nat × FanStack K) :=
  env.map fun (m, mst) => (if m = p then bound else m, mst)

private theorem stackPositions_remap [DecidableEq K] (useStack : Nat → Bool)
    (p bound : Nat) (env : List (Nat × FanStack K)) (st : FanStack K)
    (hLt : ∀ x ∈ env, x.1 < bound) {j : Nat} (hj : j < bound) :
    stackPositions (remapUseStack useStack p bound) (remapLamEnv p bound env)
      (if j = p then bound else j) st = stackPositions useStack env j st := by
  have hUse : remapUseStack useStack p bound (if j = p then bound else j) = useStack j := by
    by_cases hjp : j = p
    · subst hjp; simp [remapUseStack]
    · simp [remapUseStack, hjp, Nat.ne_of_lt hj]
  have hBeq : ∀ (m : Nat), m < bound →
      ((if m = p then bound else m) == (if j = p then bound else j)) = (m == j) := by
    intro m hm
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    by_cases hmp : m = p <;> by_cases hjp : j = p
    · subst hmp; subst hjp; simp
    · simp only [if_pos hmp, if_neg hjp]
      exact ⟨fun h => absurd h (Nat.ne_of_gt hj), fun h => absurd (hmp.symm.trans h) (Ne.symm hjp)⟩
    · simp only [if_neg hmp, if_pos hjp]
      exact ⟨fun h => absurd h (Nat.ne_of_lt hm), fun h => absurd (h.trans hjp) hmp⟩
    · simp only [if_neg hmp, if_neg hjp]
  unfold stackPositions
  rw [hUse]
  cases useStack j with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, positions]
    suffices ∀ (idx : Nat) (l : List (Nat × FanStack K)),
        (∀ x ∈ l, x.1 < bound) →
        (((remapLamEnv p bound l).map Prod.fst).zipIdx idx).filterMap
          (fun (x, i) => if x = (if j = p then bound else j) then some i else none) =
        ((l.map Prod.fst).zipIdx idx).filterMap
          (fun (x, i) => if x = j then some i else none) from
      this 0 env hLt
    intro idx l hl
    induction l generalizing idx with
    | nil => rfl
    | cons a l ih =>
      have hCons : remapLamEnv p bound (a :: l) = (if a.1 = p then bound else a.1, a.2) :: remapLamEnv p bound l := rfl
      rw [hCons]
      simp only [List.map_cons, List.zipIdx_cons, List.filterMap_cons]
      have hB := hBeq a.1 (hl a List.mem_cons_self)
      have hEqProp : ((if a.1 = p then bound else a.1) = (if j = p then bound else j)) ↔ (a.1 = j) := by
        simpa only [beq_iff_eq] using Bool.eq_iff_iff.mp hB
      simp only [hEqProp]
      rw [ih (idx + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
  | true =>
    simp only [↓reduceIte]
    suffices ∀ (idx : Nat) (l : List (Nat × FanStack K)),
        (∀ x ∈ l, x.1 < bound) →
        ((remapLamEnv p bound l).zipIdx idx).filterMap
          (fun ((x, xst), i) => if x == (if j = p then bound else j) && stackEq xst st then some i else none) =
        (l.zipIdx idx).filterMap
          (fun ((x, xst), i) => if x == j && stackEq xst st then some i else none) from
      this 0 env hLt
    intro idx l hl
    induction l generalizing idx with
    | nil => rfl
    | cons a l ih =>
      have hCons : remapLamEnv p bound (a :: l) = (if a.1 = p then bound else a.1, a.2) :: remapLamEnv p bound l := rfl
      rw [hCons]
      simp only [List.zipIdx_cons, List.filterMap_cons]
      have hB := hBeq a.1 (hl a List.mem_cons_self)
      rw [hB, ih (idx + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx))]

private def lamNfrcPatch : Net Tag := (nativeRhs false .lam .nfrcNeg).getD ⟨[], []⟩
private theorem lamNfrc_native_patch (choice : Bool) :
    nativeRhs choice .lam .nfrcNeg = some lamNfrcPatch := by cases choice <;> rfl

private def lamNfrcRt (p n bound : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i == p then
      if s == 1 then some (.port (bound + 1) 0)
      else if s == 2 then some (.port (bound + 2) 0)
      else none
    else if i == n then
      if s == 1 then some (.port bound 0) else none
    else some (.port i s)

private theorem lamNfrc_wires {g : Net Tag} {p n : Nat}
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n .lam .nfrcNeg) (u v : Endpoint) :
    (contract nativeSignature g p n .lam .nfrcNeg lamNfrcPatch).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ lamNfrcRt p n g.nextId e = some u ∧ lamNfrcRt p n g.nextId d = some v) ∨
      (((u, v) ∈ [(.port g.nextId 1, .port (g.nextId + 1) 1), (.port g.nextId 2, .port (g.nextId + 2) 1)]) ∨
       ((v, u) ∈ [(.port g.nextId 1, .port (g.nextId + 1) 1), (.port g.nextId 2, .port (g.nextId + 2) 1)])) := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug :=
    [(0, .port (b + 1) 0), (1, .port (b + 2) 0), (2, .port b 0)]
  let intern : List Wire := [(.port b 1, .port (b + 1) 1), (.port b 2, .port (b + 2) 1)]
  have hCong : FanNativeWires.Cong
      (lamNfrcPatch.wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ intern.map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.socket 2, .outer (.port (b + 0) 0)),
       FanNativeWires.pack (.socket 0, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .outer (.port (b + 1) 1)),
       FanNativeWires.pack (.outer (.port (b + 0) 2), .outer (.port (b + 2) 1))]
      [FanNativeWires.pack (.socket 0, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port b 0)),
       FanNativeWires.pack (.outer (.port b 1), .outer (.port (b + 1) 1)),
       FanNativeWires.pack (.outer (.port b 2), .outer (.port (b + 2) 1))]
    simp only [Nat.add_zero]
    exact List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _))
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.lam.aux.length e).map (FanNativeWires.plugAll ps) =
      (lamNfrcRt p n b e).map ContractWire.Joint.outer := by
    intro e he
    cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i
        have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, lamNfrcRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i
          have hle : s ≤ 1 := slot_of_end_mem reg cut.2.2.1 he
          rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, lamNfrcRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, lamNfrcRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  exact pendant_wire_iff reg cut ps intern rfl hCong (lamNfrcRt p n b) hRt u v

theorem step_lam_nfrc_stackRead {useStack : Nat → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.lam, .nfrcNeg, none⟩)
    (input : stackReadWith useStack r v) :
    stackReadWith (remapUseStack useStack f.positiveId r.net.nextId) s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .nfrcNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lamNfrc_native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .lam .nfrcNeg lamNfrcPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .lam .nfrcNeg :: r.past⟩
    let u2 := remapUseStack useStack p bd
    have hMove : ∀ {e d u v}, r.net.HasWire e d → lamNfrcRt p n bd e = some u →
        lamNfrcRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (lamNfrc_wires reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBorn0 : (bd, Tag.lam) ∈ outG.nodes := by
      have m : (bd + 0, Tag.lam) ∈ outG.nodes :=
        List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t))
          (by decide : (0, Tag.lam) ∈ lamNfrcPatch.nodes))
      simpa using m
    have hBorn1 : (bd + 1, Tag.nfrcPos) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t))
        (by decide : (1, Tag.nfrcPos) ∈ lamNfrcPatch.nodes))
    have hBorn2 : (bd + 2, Tag.nfrcNeg) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t))
        (by decide : (2, Tag.nfrcNeg) ∈ lamNfrcPatch.nodes))
    have hW1 : outG.HasWire (.port bd 1) (.port (bd + 1) 1) :=
      (lamNfrc_wires reg cut _ _).mpr (.inr (.inl List.mem_cons_self))
    have hW2 : outG.HasWire (.port bd 2) (.port (bd + 2) 1) :=
      (lamNfrc_wires reg cut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨2 * fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        (∀ x ∈ env, x.1 < bd) → RawSocket r.net e → lamNfrcRt p n bd e = some z →
        rawStackRead useStack r.net kf1 k env st e = some u →
        rawStackRead u2 outG kf2 (2 * k) (remapLamEnv p bd env) st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v (fun _ h => nomatch h) rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u hLt valid transport hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, lamNfrcRt, Ne.symm cut.1] at transport
            obtain ⟨c, rfl⟩ := aux_of reg cut.2.1 w nz
            cases c with
            | true =>
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
              simp [classify] at hit
            | false =>
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
              simp only [classify] at hit
              have wNew : outG.HasWire z (.port (bd + 1) 0) :=
                hMove w transport (by simp [lamNfrcRt])
              have hFuelEq : 2 * (k0 + 1) = (2 * k0) + 1 + 1 := by omega
              rw [hFuelEq, rawStackRead_succ, stackMove_of_wire after kf2 wNew hBorn1 st]
              simp only [classify]
              rw [rawStackRead_succ, stackMove_of_wire after kf2 hW1.symm hBorn0 st]
              simp only [classify]
              have hpLt : p < bd := r.net.lt_nextId_of_mem cut.2.1
              have hPos := stackPositions_remap useStack p bd env st hLt hpLt
              simp only [↓reduceIte] at hPos
              rw [hPos]; exact hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, lamNfrcRt] at transport
              have rflS : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz
              subst rflS
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit
              simp only [classify] at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hit
                simp only [classify] at hit
                obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                have wNew : outG.HasWire z (.port bd 0) :=
                  hMove w transport (by simp [lamNfrcRt, Ne.symm cut.1])
                have hFuelEq : 2 * (k1 + 1 + 1) = (2 * k1 + 2) + 1 + 1 := by omega
                rw [hFuelEq, rawStackRead_succ, stackMove_of_wire after kf2 wNew hBorn0 st]
                simp only [classify]
                have hBody' : rawStackRead u2 outG kf2 (2 * k1 + 1 + 1) ((bd, st) :: remapLamEnv p bd env) st (.port bd 2) = some body := by
                  rw [rawStackRead_succ, stackMove_of_wire after kf2 hW2 hBorn2 st]
                  simp only [classify]
                  have hLt' : ∀ x ∈ (p, st) :: env, x.1 < bd := by
                    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
                    · exact r.net.lt_nextId_of_mem cut.2.1
                    · exact hLt x hx'
                  have hEnvEq : (bd, st) :: remapLamEnv p bd env = remapLamEnv p bd ((p, st) :: env) := by
                    simp [remapLamEnv]
                  rw [hEnvEq]
                  exact rawStackRead_mono
                    (ih k1 (by omega) ((p, st) :: env) st (.port p 2) (.port (bd + 2) 0) body hLt'
                      ⟨.lam, cut.2.1, by decide⟩ (by simp [lamNfrcRt]) hBody)
                    (by omega)
                have hFuel2 : 2 * k1 + 2 + 1 = (2 * k1 + 1 + 1) + 1 := by omega
                rw [show 2 * k1 + 2 + 1 = (2 * k1 + 1 + 1) + 1 by omega]
                rw [rawStackRead_mono hBody' (by omega)]; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) :=
                hMove w transport (by simp [lamNfrcRt, hp, hn])
              have hFuelEq : 2 * (k0 + 1) = (2 * k0 + 1) + 1 := by omega
              rw [hFuelEq]
              refine stack_surviving_dispatch reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro sNext hTag hCase h
                have hle : sNext ≤ tag.aux.length := by
                  rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
                exact rawStackRead_mono
                  (ih k0 (Nat.lt_succ_self k0) env st (.port i sNext) (.port i sNext) u hLt
                    ⟨tag, live, hle⟩ (by simp [lamNfrcRt, hp, hn]) h) (by omega)
              · intro hTag _ body hBody; subst hTag
                have hLt' : ∀ x ∈ (i, st) :: env, x.1 < bd := fun x hx =>
                  (List.mem_cons.mp hx).elim (fun h => h ▸ hiLt) (hLt x)
                have hEnvEq : (i, st) :: remapLamEnv p bd env = remapLamEnv p bd ((i, st) :: env) := by
                  simp [remapLamEnv, hp]
                rw [hEnvEq]
                exact rawStackRead_mono
                  (ih k0 (Nat.lt_succ_self k0) ((i, st) :: env) st (.port i 2) (.port i 2) body hLt'
                    ⟨.lam, live, by decide⟩ (by simp [lamNfrcRt, hp, hn]) hBody) (by omega)
              · intro _ _
                have hPos := stackPositions_remap useStack p bd env st hLt hiLt
                simp only [if_neg hp] at hPos
                exact hPos.symm
              · intro hTag _ fn arg hFn hArg; subst hTag
                exact ⟨rawStackRead_mono (ih k0 (Nat.lt_succ_self k0) env st (.port i 0) (.port i 0) fn hLt
                         ⟨.app, live, by decide⟩ (by simp [lamNfrcRt, hp, hn]) hFn) (by omega),
                       rawStackRead_mono (ih k0 (Nat.lt_succ_self k0) env st (.port i 1) (.port i 1) arg hLt
                         ⟨.app, live, by decide⟩ (by simp [lamNfrcRt, hp, hn]) hArg) (by omega)⟩
              · intro hTag _ fn arg hFn hArg; subst hTag
                exact ⟨rawStackRead_mono (ih k0 (Nat.lt_succ_self k0) env st (.port i 2) (.port i 2) fn hLt
                         ⟨.lapp, live, by decide⟩ (by simp [lamNfrcRt, hp, hn]) hFn) (by omega),
                       rawStackRead_mono (ih k0 (Nat.lt_succ_self k0) env st (.port i 1) (.port i 1) arg hLt
                         ⟨.lapp, live, by decide⟩ (by simp [lamNfrcRt, hp, hn]) hArg) (by omega)⟩
              · intro hTag b _ h; subst hTag
                exact rawStackRead_mono (ih k0 (Nat.lt_succ_self k0) env _ (.port i 0) (.port i 0) u hLt
                  ⟨.dupNeg, live, by decide⟩ (by simp [lamNfrcRt, hp, hn]) h) (by omega)
              · intro hTag _ b tl hTop h; subst hTag
                exact ⟨tl, hTop, rawStackRead_mono (ih k0 (Nat.lt_succ_self k0) env _
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) u hLt
                  ⟨.dupPos, live, by cases b <;> decide⟩ (by simp [lamNfrcRt, hp, hn]) h) (by omega)⟩

/-! ### 1.8 Stack-Indexed `NFRC+ × APP` Preservation (Arbitrary `useStack`) -/

private def nfrcAppPatch : Net Tag := (nativeRhs false .nfrcPos .app).getD ⟨[], []⟩
private theorem nfrcApp_native_patch (choice : Bool) :
    nativeRhs choice .nfrcPos .app = some nfrcAppPatch := by cases choice <;> rfl

private def nfrcAppRt (p n bound : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i == p then if s == 1 then some (.port bound 0) else none
    else if i == n then
      if s == 1 then some (.port (bound + 1) 0)
      else if s == 2 then some (.port (bound + 2) 0)
      else none
    else some (.port i s)

private theorem nfrcApp_wires {g : Net Tag} {p n : Nat}
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n .nfrcPos .app) (u v : Endpoint) :
    (contract nativeSignature g p n .nfrcPos .app nfrcAppPatch).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ nfrcAppRt p n g.nextId e = some u ∧ nfrcAppRt p n g.nextId d = some v) ∨
      (((u, v) ∈ [(.port g.nextId 1, .port (g.nextId + 1) 1), (.port g.nextId 2, .port (g.nextId + 2) 1)]) ∨
       ((v, u) ∈ [(.port g.nextId 1, .port (g.nextId + 1) 1), (.port g.nextId 2, .port (g.nextId + 2) 1)])) := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug :=
    [(0, .port b 0), (1, .port (b + 1) 0), (2, .port (b + 2) 0)]
  let intern : List Wire := [(.port b 1, .port (b + 1) 1), (.port b 2, .port (b + 2) 1)]
  have hCong : FanNativeWires.Cong
      (nfrcAppPatch.wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ intern.map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .outer (.port (b + 1) 1)),
       FanNativeWires.pack (.outer (.port (b + 0) 2), .outer (.port (b + 2) 1))]
      [FanNativeWires.pack (.socket 0, .outer (.port b 0)),
       FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.outer (.port b 1), .outer (.port (b + 1) 1)),
       FanNativeWires.pack (.outer (.port b 2), .outer (.port (b + 2) 1))]
    simp only [Nat.add_zero]
    exact List.Perm.refl _
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.nfrcPos.aux.length e).map (FanNativeWires.plugAll ps) =
      (nfrcAppRt p n b e).map ContractWire.Joint.outer := by
    intro e he
    cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i
        have hle : s ≤ 1 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, nfrcAppRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i
          have hle : s ≤ 2 := slot_of_end_mem reg cut.2.2.1 he
          rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, nfrcAppRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, nfrcAppRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  exact pendant_wire_iff reg cut ps intern rfl hCong (nfrcAppRt p n b) hRt u v

theorem step_nfrc_app_stackRead {useStack : Nat → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.nfrcPos, .app, none⟩)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .nfrcPos := congrArg Action.positive hAct
    have hb : b = .app := congrArg Action.negative hAct
    subst ha; subst hb
    rw [nfrcApp_native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .nfrcPos .app nfrcAppPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .nfrcPos .app :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → nfrcAppRt p n bd e = some u →
        nfrcAppRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (nfrcApp_wires reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBorn0 : (bd, Tag.app) ∈ outG.nodes := by
      have m : (bd + 0, Tag.app) ∈ outG.nodes :=
        List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t))
          (by decide : (0, Tag.app) ∈ nfrcAppPatch.nodes))
      simpa using m
    have hBorn1 : (bd + 1, Tag.nfrcNeg) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t))
        (by decide : (1, Tag.nfrcNeg) ∈ nfrcAppPatch.nodes))
    have hBorn2 : (bd + 2, Tag.nfrcPos) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t))
        (by decide : (2, Tag.nfrcPos) ∈ nfrcAppPatch.nodes))
    have hW1 : outG.HasWire (.port bd 1) (.port (bd + 1) 1) :=
      (nfrcApp_wires reg cut _ _).mpr (.inr (.inl List.mem_cons_self))
    have hW2 : outG.HasWire (.port bd 2) (.port (bd + 2) 1) :=
      (nfrcApp_wires reg cut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨3 * fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        RawSocket r.net e → nfrcAppRt p n bd e = some z →
        rawStackRead useStack r.net kf1 k env st e = some u →
        rawStackRead useStack outG kf2 (3 * k) env st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid transport hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, nfrcAppRt, Ne.symm cut.1] at transport
            have rflS : slot = 1 := aux_unary reg cut.2.1 w rfl nz
            subst rflS
            rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            simp only [classify] at hit
            cases k0 with
            | zero => cases hit
            | succ k1 =>
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2 cut.2.2.1 st] at hit
              simp [classify] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, nfrcAppRt] at transport
              obtain ⟨c, rfl⟩ := aux_of reg cut.2.2.1 w nz
              cases c with
              | false =>
                rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit
                simp [classify] at hit
              | true =>
                rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit
                simp only [classify] at hit
                obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                cases k0 with
                | zero => cases hFn
                | succ k1 =>
                  rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hFn
                  simp only [classify] at hFn
                  have wNew : outG.HasWire z (.port (bd + 2) 0) :=
                    hMove w transport (by simp [nfrcAppRt, Ne.symm cut.1])
                  have hFuelEq : 3 * (k1 + 1 + 1) = (3 * k1 + 4) + 1 + 1 := by omega
                  rw [hFuelEq, rawStackRead_succ, stackMove_of_wire after kf2 wNew hBorn2 st]
                  simp only [classify]
                  rw [rawStackRead_succ, stackMove_of_wire after kf2 hW2.symm hBorn0 st]
                  simp only [classify]
                  have hFn' := rawStackRead_mono
                    (ih k1 (by omega) env st (.port p 1) (.port bd 0) fn
                      ⟨.nfrcPos, cut.2.1, by decide⟩ (by simp [nfrcAppRt]) hFn)
                    (by omega : 3 * k1 ≤ 3 * k1 + 4)
                  have hArg' : rawStackRead useStack outG kf2 (3 * k1 + 4) env st (.port bd 1) = some arg := by
                    have hEq3 : 3 * k1 + 4 = (3 * (k1 + 1)) + 1 := by omega
                    rw [hEq3, rawStackRead_succ, stackMove_of_wire after kf2 hW1 hBorn1 st]
                    simp only [classify]
                    exact ih (k1 + 1) (by omega) env st (.port n 1) (.port (bd + 1) 0) arg
                      ⟨.app, cut.2.2.1, by decide⟩ (by simp [nfrcAppRt, Ne.symm cut.1]) hArg
                  rw [hFn', hArg']; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) :=
                hMove w transport (by simp [nfrcAppRt, hp, hn])
              have hFuelEq : 3 * (k0 + 1) = (3 * k0 + 2) + 1 := by omega
              rw [hFuelEq]
              refine stack_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
              intro sNext env' st' u' hle h
              exact rawStackRead_mono
                (ih k0 (Nat.lt_succ_self k0) env' st' (.port i sNext) (.port i sNext) u'
                  ⟨tag, live, hle⟩ (by simp [nfrcAppRt, hp, hn]) h) (by omega)

/-! ### 1.9 Stack-Indexed `NFRC+ × DUP-` Preservation (Arbitrary `useStack`) -/

private def nfrcDupPatch : Net Tag := (nativeRhs false .nfrcPos .dupNeg).getD ⟨[], []⟩
private theorem nfrcDup_native_patch (choice : Bool) :
    nativeRhs choice .nfrcPos .dupNeg = some nfrcDupPatch := by cases choice <;> rfl

private def nfrcDupRt (p n bound : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i == p then if s == 1 then some (.port (bound + 2) 0) else none
    else if i == n then
      if s == 1 then some (.port bound 0)
      else if s == 2 then some (.port (bound + 1) 0)
      else none
    else some (.port i s)

private theorem nfrcDup_wires {g : Net Tag} {p n : Nat}
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n .nfrcPos .dupNeg) (u v : Endpoint) :
    (contract nativeSignature g p n .nfrcPos .dupNeg nfrcDupPatch).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ nfrcDupRt p n g.nextId e = some u ∧ nfrcDupRt p n g.nextId d = some v) ∨
      (((u, v) ∈ [(.port g.nextId 1, .port (g.nextId + 2) 1), (.port (g.nextId + 1) 1, .port (g.nextId + 2) 2)]) ∨
       ((v, u) ∈ [(.port g.nextId 1, .port (g.nextId + 2) 1), (.port (g.nextId + 1) 1, .port (g.nextId + 2) 2)])) := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug :=
    [(0, .port (b + 2) 0), (1, .port b 0), (2, .port (b + 1) 0)]
  let intern : List Wire := [(.port b 1, .port (b + 2) 1), (.port (b + 1) 1, .port (b + 2) 2)]
  have hCong : FanNativeWires.Cong
      (nfrcDupPatch.wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ intern.map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.socket 1, .outer (.port (b + 0) 0)),
       FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.socket 0, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .outer (.port (b + 2) 1)),
       FanNativeWires.pack (.outer (.port (b + 1) 1), .outer (.port (b + 2) 2))]
      [FanNativeWires.pack (.socket 0, .outer (.port (b + 2) 0)),
       FanNativeWires.pack (.socket 1, .outer (.port b 0)),
       FanNativeWires.pack (.socket 2, .outer (.port (b + 1) 0)),
       FanNativeWires.pack (.outer (.port b 1), .outer (.port (b + 2) 1)),
       FanNativeWires.pack (.outer (.port (b + 1) 1), .outer (.port (b + 2) 2))]
    simp only [Nat.add_zero]
    exact List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) (List.Perm.swap _ _ _)
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.nfrcPos.aux.length e).map (FanNativeWires.plugAll ps) =
      (nfrcDupRt p n b e).map ContractWire.Joint.outer := by
    intro e he
    cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i
        have hle : s ≤ 1 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, nfrcDupRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i
          have hle : s ≤ 2 := slot_of_end_mem reg cut.2.2.1 he
          rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, nfrcDupRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, nfrcDupRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  exact pendant_wire_iff reg cut ps intern rfl hCong (nfrcDupRt p n b) hRt u v

theorem step_nfrc_dupNeg_stackRead {useStack : Nat → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.nfrcPos, .dupNeg, none⟩)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  have wf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (nfrcDup_native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .nfrcPos := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [nfrcDup_native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .nfrcPos .dupNeg nfrcDupPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .nfrcPos .dupNeg :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → nfrcDupRt p n bd e = some u →
        nfrcDupRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (nfrcDup_wires reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBornB : ∀ br : Bool, (bd + br.toNat, Tag.nfrcPos) ∈ outG.nodes := by
      intro br
      have m : (br.toNat, Tag.nfrcPos) ∈ nfrcDupPatch.nodes := by cases br <;> decide
      exact List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t)) m)
    have hBorn2 : (bd + 2, Tag.dupNeg) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t))
        (by decide : (2, Tag.dupNeg) ∈ nfrcDupPatch.nodes))
    have hW : ∀ br : Bool, outG.HasWire (.port (bd + br.toNat) 1) (.port (bd + 2) (br.toNat + 1)) := by
      intro br; cases br
      · exact (nfrcDup_wires reg cut _ _).mpr (.inr (.inl List.mem_cons_self))
      · exact (nfrcDup_wires reg cut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        RawSocket r.net e → nfrcDupRt p n bd e = some z →
        rawStackRead useStack r.net kf1 k env st e = some u →
        rawStackRead useStack outG kf2 k env st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid transport hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, nfrcDupRt, Ne.symm cut.1] at transport
            have rflS : slot = 1 := aux_unary reg cut.2.1 w rfl nz
            subst rflS
            rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            simp only [classify] at hit
            cases k0 with
            | zero => cases hit
            | succ k1 =>
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2 cut.2.2.1 st] at hit
              simp at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, nfrcDupRt] at transport
              obtain ⟨br, rfl⟩ := aux_of reg cut.2.2.1 w nz
              have hOld1 : stackMove r.net kf1 e st =
                  (.follow (.port n 0), lPush (kf1 n .dupNeg) br st) := by
                rw [stackMove_of_wire reg kf1 w cut.2.2.1 st]; cases br <;> rfl
              rw [rawStackRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 _] at hit
                simp only [classify] at hit
                have wNew : outG.HasWire z (.port (bd + br.toNat) 0) :=
                  hMove w transport (by cases br <;> simp [nfrcDupRt, Ne.symm cut.1])
                rw [rawStackRead_succ, stackMove_of_wire after kf2 wNew (hBornB br) st]
                simp only [classify]
                have hStep2 : stackMove outG kf2 (.port (bd + br.toNat) 1) st =
                    (.follow (.port (bd + 2) 0), lPush (kf1 n .dupNeg) br st) := by
                  rw [stackMove_of_wire after kf2 (hW br) hBorn2 st]
                  have hK2' : kf2 (bd + 2) .dupNeg = kf1 n .dupNeg := hK2
                  cases br <;> simp [hK2']
                rw [rawStackRead_succ, hStep2]; dsimp only
                exact ih k1 (by omega) env (lPush (kf1 n .dupNeg) br st) (.port p 1) (.port (bd + 2) 0) u
                  ⟨.nfrcPos, cut.2.1, by decide⟩ (by simp [nfrcDupRt]) hit
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) :=
                hMove w transport (by simp [nfrcDupRt, hp, hn])
              refine stack_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
              intro sNext env' st' u' hle h
              exact ih k0 (Nat.lt_succ_self k0) env' st' (.port i sNext) (.port i sNext) u'
                ⟨tag, live, hle⟩ (by simp [nfrcDupRt, hp, hn]) h

/-! ### 1.10 Stack-Indexed `DUP+ × {FRC, NFRC-}` Preservation (Arbitrary `useStack`) -/

private def dupUnaryPatch (u : Tag) : Net Tag := (nativeRhs false .dupPos u).getD ⟨[], []⟩
private theorem dupUnary_native_patch (choice : Bool) {u : Tag} (hu : u = .frc ∨ u = .nfrcNeg) :
    nativeRhs choice .dupPos u = some (dupUnaryPatch u) := by
  rcases hu with rfl | rfl <;> cases choice <;> rfl

private def dupUnaryRt (p n bound : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i == p then
      if s == 1 then some (.port bound 0)
      else if s == 2 then some (.port (bound + 1) 0)
      else none
    else if i == n then
      if s == 1 then some (.port (bound + 2) 0) else none
    else some (.port i s)

private theorem dupUnary_wires {g : Net Tag} {p n : Nat} {uTag : Tag}
    (hu : uTag = .frc ∨ uTag = .nfrcNeg)
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n .dupPos uTag) (u v : Endpoint) :
    (contract nativeSignature g p n .dupPos uTag (dupUnaryPatch uTag)).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ dupUnaryRt p n g.nextId e = some u ∧ dupUnaryRt p n g.nextId d = some v) ∨
      (((u, v) ∈ [(.port g.nextId 1, .port (g.nextId + 2) 1), (.port (g.nextId + 1) 1, .port (g.nextId + 2) 2)]) ∨
       ((v, u) ∈ [(.port g.nextId 1, .port (g.nextId + 2) 1), (.port (g.nextId + 1) 1, .port (g.nextId + 2) 2)])) := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug :=
    [(0, .port b 0), (1, .port (b + 1) 0), (2, .port (b + 2) 0)]
  let intern : List Wire := [(.port b 1, .port (b + 2) 1), (.port (b + 1) 1, .port (b + 2) 2)]
  have hCong : FanNativeWires.Cong
      ((dupUnaryPatch uTag).wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ intern.map pOuterWire) := by
    rcases hu with rfl | rfl <;> (
      change List.Perm
        [FanNativeWires.pack (.socket 0, .outer (.port (b + 0) 0)),
         FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 2) 0)),
         FanNativeWires.pack (.outer (.port (b + 0) 1), .outer (.port (b + 2) 1)),
         FanNativeWires.pack (.outer (.port (b + 1) 1), .outer (.port (b + 2) 2))]
        [FanNativeWires.pack (.socket 0, .outer (.port b 0)),
         FanNativeWires.pack (.socket 1, .outer (.port (b + 1) 0)),
         FanNativeWires.pack (.socket 2, .outer (.port (b + 2) 0)),
         FanNativeWires.pack (.outer (.port b 1), .outer (.port (b + 2) 1)),
         FanNativeWires.pack (.outer (.port (b + 1) 1), .outer (.port (b + 2) 2))]
      simp only [Nat.add_zero]
      exact List.Perm.refl _)
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.dupPos.aux.length e).map (FanNativeWires.plugAll ps) =
      (dupUnaryRt p n b e).map ContractWire.Joint.outer := by
    intro e he
    cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i
        have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, dupUnaryRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i
          have hle : s ≤ 1 := by
            have := slot_of_end_mem reg cut.2.2.1 he
            rcases hu with rfl | rfl <;> exact this
          rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, dupUnaryRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, dupUnaryRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  have hIds : ps.map Prod.fst = List.range (Tag.dupPos.aux.length + uTag.aux.length) := by
    rcases hu with rfl | rfl <;> rfl
  exact pendant_wire_iff reg cut ps intern hIds hCong (dupUnaryRt p n b) hRt u v

theorem step_dupPos_unary_stackRead {useStack : Nat → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} {uTag : Tag} (ct : t.Closed)
    (hu : uTag = .frc ∨ uTag = .nfrcNeg)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.dupPos, uTag, none⟩)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  have wf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hNotDup : uTag ≠ .dupNeg := by rcases hu with rfl | rfl <;> decide
  have hK2 : labelKey s (r.net.nextId + 2) .dupPos = labelKey r f.positiveId .dupPos :=
    labelKey_posFan_born ct pre fire (congrArg Action.positive hAct) (congrArg Action.negative hAct)
      hNotDup rfl (dupUnary_native_patch false hu) (by rcases hu with rfl | rfl <;> decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .dupPos := congrArg Action.positive hAct
    have hb : b = uTag := congrArg Action.negative hAct
    subst ha; subst b
    rw [dupUnary_native_patch _ hu] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .dupPos uTag (dupUnaryPatch uTag)
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .dupPos uTag :: r.past⟩
    have hMove : ∀ {e d u v}, r.net.HasWire e d → dupUnaryRt p n bd e = some u →
        dupUnaryRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (dupUnary_wires hu reg cut _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBornB : ∀ br : Bool, (bd + br.toNat, uTag) ∈ outG.nodes := by
      intro br
      have m : (br.toNat, uTag) ∈ (dupUnaryPatch uTag).nodes := by
        rcases hu with rfl | rfl <;> cases br <;> decide
      exact List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t)) m)
    have hBorn2 : (bd + 2, Tag.dupPos) ∈ outG.nodes := by
      have m : (2, Tag.dupPos) ∈ (dupUnaryPatch uTag).nodes := by rcases hu with rfl | rfl <;> decide
      exact List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t)) m)
    have hW : ∀ br : Bool, outG.HasWire (.port (bd + br.toNat) 1) (.port (bd + 2) (br.toNat + 1)) := by
      intro br; cases br
      · exact (dupUnary_wires hu reg cut _ _).mpr (.inr (.inl List.mem_cons_self))
      · exact (dupUnary_wires hu reg cut _ _).mpr (.inr (.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        RawSocket r.net e → dupUnaryRt p n bd e = some z →
        rawStackRead useStack r.net kf1 k env st e = some u →
        rawStackRead useStack outG kf2 k env st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid transport hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, dupUnaryRt, Ne.symm cut.1] at transport
            rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            simp [beq_eq_false_iff_ne.mpr nz] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, dupUnaryRt] at transport
              have hLen1 : uTag.aux.length = 1 := by rcases hu with rfl | rfl <;> rfl
              have rflS : slot = 1 := aux_unary reg cut.2.2.1 w hLen1 nz
              subst rflS
              have hOld1 : stackMove r.net kf1 e st = (.follow (.port n 0), st) := by
                rw [stackMove_of_wire reg kf1 w cut.2.2.1 st]
                rcases hu with rfl | rfl <;> rfl
              rw [rawStackRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hit
                simp only [beq_self_eq_true, ↓reduceIte, lPop] at hit
                cases hTop : lGet st (kf1 p .dupPos) with
                | nil => simp [hTop] at hit
                | cons br tl =>
                  simp only [hTop] at hit
                  have wNew : outG.HasWire z (.port (bd + 2) 0) :=
                    hMove w transport (by simp [dupUnaryRt, Ne.symm cut.1])
                  have hMove1 : stackMove outG kf2 z st =
                      (.follow (.port (bd + 2) (br.toNat + 1)), lSet st (kf1 p .dupPos) tl) := by
                    rw [stackMove_of_wire after kf2 wNew hBorn2 st]
                    have hK2' : kf2 (bd + 2) .dupPos = kf1 p .dupPos := hK2
                    simp only [beq_self_eq_true, ↓reduceIte, hK2', lPop, hTop]
                    cases br <;> rfl
                  have hMove2 : stackMove outG kf2 (.port (bd + 2) (br.toNat + 1)) (lSet st (kf1 p .dupPos) tl) =
                      (.follow (.port (bd + br.toNat) 0), lSet st (kf1 p .dupPos) tl) := by
                    rw [stackMove_of_wire after kf2 (hW br).symm (hBornB br)]
                    rcases hu with rfl | rfl <;> rfl
                  rw [rawStackRead_succ, hMove1]; dsimp only
                  rw [rawStackRead_succ, hMove2]; dsimp only
                  have hPortEq : (if br then 2 else 1) = br.toNat + 1 := by cases br <;> rfl
                  rw [hPortEq] at hit
                  exact ih k1 (by omega) env (lSet st (kf1 p .dupPos) tl)
                    (.port p (br.toNat + 1)) (.port (bd + br.toNat) 0) u
                    ⟨.dupPos, cut.2.1, by cases br <;> decide⟩
                    (by cases br <;> simp [dupUnaryRt]) hit
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) :=
                hMove w transport (by simp [dupUnaryRt, hp, hn])
              refine stack_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
              intro sNext env' st' u' hle h
              exact ih k0 (Nat.lt_succ_self k0) env' st' (.port i sNext) (.port i sNext) u'
                ⟨tag, live, hle⟩ (by simp [dupUnaryRt, hp, hn]) h

/-! ### 1.11 Stack-Indexed `LAM × FRC` Preservation (Remapping `p ↦ bound` in `env` & `useStack`) -/

private def lamFrcPatch : Net Tag := (nativeRhs false .lam .frc).getD ⟨[], []⟩
private theorem lamFrc_native_patch (choice : Bool) :
    nativeRhs choice .lam .frc = some lamFrcPatch := by cases choice <;> rfl

private def lamFrcRt (p n bound : Nat) : Endpoint → Option Endpoint
  | .pin k => some (.pin k)
  | .port i s =>
    if i == p then
      if s == 1 then some (.port bound 1)
      else if s == 2 then some (.port bound 2)
      else none
    else if i == n then
      if s == 1 then some (.port bound 0) else none
    else some (.port i s)

private theorem lamFrc_wires {g : Net Tag} {p n : Nat}
    (reg : Regular g) (cut : ActiveAt nativeSignature g p n .lam .frc) (u v : Endpoint) :
    (contract nativeSignature g p n .lam .frc lamFrcPatch).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ lamFrcRt p n g.nextId e = some u ∧ lamFrcRt p n g.nextId d = some v) := by
  let b := g.nextId
  let ps : List FanNativeWires.Plug :=
    [(0, .port b 1), (1, .port b 2), (2, .port b 0)]
  have hCong : FanNativeWires.Cong
      (lamFrcPatch.wires.map (fun w => (ContractWire.newEnd b w.1, ContractWire.newEnd b w.2)))
      (ps.map FanNativeWires.linkPlug ++ ([] : List Wire).map pOuterWire) := by
    change List.Perm
      [FanNativeWires.pack (.outer (.port (b + 0) 0), .socket 2),
       FanNativeWires.pack (.outer (.port (b + 0) 1), .socket 0),
       FanNativeWires.pack (.outer (.port (b + 0) 2), .socket 1)]
      [FanNativeWires.pack (.socket 0, .outer (.port b 1)),
       FanNativeWires.pack (.socket 1, .outer (.port b 2)),
       FanNativeWires.pack (.socket 2, .outer (.port b 0))]
    simp only [Nat.add_zero]
    have hPack : ∀ (x y : ContractWire.Joint), FanNativeWires.pack (x, y) = FanNativeWires.pack (y, x) :=
      fun x y => FanNativeWires.flip x y
    rw [hPack (.outer (.port b 0)) (.socket 2), hPack (.outer (.port b 1)) (.socket 0),
        hPack (.outer (.port b 2)) (.socket 1)]
    exact List.Perm.trans (List.Perm.swap _ _ _) (List.Perm.cons _ (List.Perm.swap _ _ _))
  have hRt : ∀ e ∈ FanNativeWires.ends g.wires,
      (ContractWire.oldEnd p n Tag.lam.aux.length e).map (FanNativeWires.plugAll ps) =
      (lamFrcRt p n b e).map ContractWire.Joint.outer := by
    intro e he
    cases e with
    | pin k => rfl
    | port i s =>
      by_cases hp : i = p
      · subst i
        have hle : s ≤ 2 := slot_of_end_mem reg cut.2.1 he
        rcases s with _ | _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, lamFrcRt, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
      · by_cases hn : i = n
        · subst i
          have hle : s ≤ 1 := slot_of_end_mem reg cut.2.2.1 he
          rcases s with _ | _ | _ <;> first | omega | simp [ContractWire.oldEnd, Tag.aux, lamFrcRt, hp, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
        · simp [ContractWire.oldEnd, lamFrcRt, hp, hn, ps, FanNativeWires.plugAll, FanNativeWires.plugSub, FanNativeWires.replace]
  simpa using pendant_wire_iff reg cut ps [] rfl hCong (lamFrcRt p n b) hRt u v

theorem step_lam_frc_stackRead {useStack : Nat → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.lam, .frc, none⟩)
    (input : stackReadWith useStack r v) :
    stackReadWith (remapUseStack useStack f.positiveId r.net.nextId) s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .frc := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lamFrc_native_patch] at rule; cases rule
    let bd := r.net.nextId
    let outG := contract nativeSignature r.net p n .lam .frc lamFrcPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .lam .frc :: r.past⟩
    let u2 := remapUseStack useStack p bd
    have hMove : ∀ {e d u v}, r.net.HasWire e d → lamFrcRt p n bd e = some u →
        lamFrcRt p n bd d = some v → outG.HasWire u v :=
      fun hw h1 h2 => (lamFrc_wires reg cut _ _).mpr ⟨_, _, hw, h1, h2⟩
    have hBorn0 : (bd, Tag.lam) ∈ outG.nodes := by
      have m : (bd + 0, Tag.lam) ∈ outG.nodes :=
        List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (bd + j, t))
          (by decide : (0, Tag.lam) ∈ lamFrcPatch.nodes))
      simpa using m
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        (∀ x ∈ env, x.1 < bd) → RawSocket r.net e → lamFrcRt p n bd e = some z →
        rawStackRead useStack r.net kf1 k env st e = some u →
        rawStackRead u2 outG kf2 k (remapLamEnv p bd env) st z = some u from
      hGen fuel [] [] (.pin 0) (.pin 0) v (fun _ h => nomatch h) rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u hLt valid transport hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, lamFrcRt, Ne.symm cut.1] at transport
            obtain ⟨c, rfl⟩ := aux_of reg cut.2.1 w nz
            cases c with
            | true =>
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
              simp [classify] at hit
            | false =>
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
              simp only [classify] at hit
              have wNew : outG.HasWire z (.port bd 1) :=
                hMove w transport (by simp [lamFrcRt])
              rw [rawStackRead_succ, stackMove_of_wire after kf2 wNew hBorn0 st]
              simp only [classify]
              have hpLt : p < bd := r.net.lt_nextId_of_mem cut.2.1
              have hPos := stackPositions_remap useStack p bd env st hLt hpLt
              simp only [↓reduceIte] at hPos
              rw [hPos]; exact hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, lamFrcRt] at transport
              have rflS : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz
              subst rflS
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit
              simp only [classify] at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st] at hit
                simp only [classify] at hit
                obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                have wNew : outG.HasWire z (.port bd 0) :=
                  hMove w transport (by simp [lamFrcRt, Ne.symm cut.1])
                rw [rawStackRead_succ, stackMove_of_wire after kf2 wNew hBorn0 st]
                simp only [classify]
                have hLt' : ∀ x ∈ (p, st) :: env, x.1 < bd := fun x hx =>
                  (List.mem_cons.mp hx).elim (fun h => h ▸ r.net.lt_nextId_of_mem cut.2.1) (hLt x)
                have hEnvEq : (bd, st) :: remapLamEnv p bd env = remapLamEnv p bd ((p, st) :: env) := by
                  simp [remapLamEnv]
                rw [hEnvEq]
                have hBody' := rawStackRead_mono
                  (ih k1 (by omega) ((p, st) :: env) st (.port p 2) (.port bd 2) body hLt'
                    ⟨.lam, cut.2.1, by decide⟩ (by simp [lamFrcRt]) hBody) (by omega : k1 ≤ k1 + 1)
                rw [hBody']; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
              have w₂ : outG.HasWire z (.port i slot) :=
                hMove w transport (by simp [lamFrcRt, hp, hn])
              refine stack_surviving_dispatch reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro sNext hTag hCase h
                have hle : sNext ≤ tag.aux.length := by
                  rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
                exact ih k0 (Nat.lt_succ_self k0) env st (.port i sNext) (.port i sNext) u hLt
                  ⟨tag, live, hle⟩ (by simp [lamFrcRt, hp, hn]) h
              · intro hTag _ body hBody; subst hTag
                have hLt' : ∀ x ∈ (i, st) :: env, x.1 < bd := fun x hx =>
                  (List.mem_cons.mp hx).elim (fun h => h ▸ hiLt) (hLt x)
                have hEnvEq : (i, st) :: remapLamEnv p bd env = remapLamEnv p bd ((i, st) :: env) := by
                  simp [remapLamEnv, hp]
                rw [hEnvEq]
                exact ih k0 (Nat.lt_succ_self k0) ((i, st) :: env) st (.port i 2) (.port i 2) body hLt'
                  ⟨.lam, live, by decide⟩ (by simp [lamFrcRt, hp, hn]) hBody
              · intro _ _
                have hPos := stackPositions_remap useStack p bd env st hLt hiLt
                simp only [if_neg hp] at hPos
                exact hPos.symm
              · intro hTag _ fn arg hFn hArg; subst hTag
                exact ⟨ih k0 (Nat.lt_succ_self k0) env st (.port i 0) (.port i 0) fn hLt
                         ⟨.app, live, by decide⟩ (by simp [lamFrcRt, hp, hn]) hFn,
                       ih k0 (Nat.lt_succ_self k0) env st (.port i 1) (.port i 1) arg hLt
                         ⟨.app, live, by decide⟩ (by simp [lamFrcRt, hp, hn]) hArg⟩
              · intro hTag _ fn arg hFn hArg; subst hTag
                exact ⟨ih k0 (Nat.lt_succ_self k0) env st (.port i 2) (.port i 2) fn hLt
                         ⟨.lapp, live, by decide⟩ (by simp [lamFrcRt, hp, hn]) hFn,
                       ih k0 (Nat.lt_succ_self k0) env st (.port i 1) (.port i 1) arg hLt
                         ⟨.lapp, live, by decide⟩ (by simp [lamFrcRt, hp, hn]) hArg⟩
              · intro hTag b _ h; subst hTag
                exact ih k0 (Nat.lt_succ_self k0) env _ (.port i 0) (.port i 0) u hLt
                  ⟨.dupNeg, live, by decide⟩ (by simp [lamFrcRt, hp, hn]) h
              · intro hTag _ b tl hTop h; subst hTag
                exact ⟨tl, hTop, ih k0 (Nat.lt_succ_self k0) env _
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) u hLt
                  ⟨.dupPos, live, by cases b <;> decide⟩ (by simp [lamFrcRt, hp, hn]) h⟩

/-! ### 1.12 Stack-Indexed Matching Fan Annihilation (`DUP+ × DUP-`, `same = true`, Arbitrary `useStack`) -/

/-- Executable check for matching fan annihilation (`DUP+ × DUP-`, `same = true`, identical keys). -/
def isMatchingFanAnnihilation (r : RefState) (f : Frame) : Bool :=
  (f.action == ⟨.dupPos, .dupNeg, some true⟩) &&
    (labelKey r f.positiveId .dupPos == labelKey r f.negativeId .dupNeg)

private def annPatch : Net Tag := (nativeRhs true .dupPos .dupNeg).getD ⟨[], []⟩
private theorem ann_native_patch : nativeRhs true .dupPos .dupNeg = some annPatch := rfl
private theorem ann_typed : ValidRHS nativeSignature .dupPos .dupNeg annPatch :=
  nativeRhs_valid .dupPos .dupNeg true annPatch ann_native_patch
private abbrev annOutput (g : Net Tag) (p n : Nat) :=
  contract nativeSignature g p n .dupPos .dupNeg annPatch

private theorem ann_old_outer {p n : Nat} {e : Endpoint} (he : e.away p n) :
    ContractWire.oldEnd p n 2 e = some (.outer e) := by
  cases e with | pin => rfl | port m k => simp [ContractWire.oldEnd, he.1, he.2]

private theorem ann_frameWalk {g : Net Tag} {p n : Nat} {x y : Endpoint} {u v : ContractWire.Joint}
    (hw : g.HasWire x y)
    (hx : ContractWire.oldEnd p n 2 x = some u) (hy : ContractWire.oldEnd p n 2 y = some v) :
    ContractWire.Connectivity.Walk
      (ContractWirePath.staged nativeSignature g p n .dupPos annPatch) u v := by
  have ins {s t z z'} (mem : (s, t) ∈ g.wires)
      (hs : ContractWire.oldEnd p n 2 s = some z) (ht : ContractWire.oldEnd p n 2 t = some z') :
      ContractWire.Connectivity.Walk
        (ContractWirePath.staged nativeSignature g p n .dupPos annPatch) z z' :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(s, t), mem, by
      change ContractWire.both (ContractWire.oldEnd p n 2) (s, t) = some (z, z')
      simp [ContractWire.both, hs, ht]⟩))
  exact hw.elim (fun m => ins m hx hy) (fun m => (ins m hy hx).symm)

private theorem ann_patch_edge (g : Net Tag) (p n : Nat) (b : Bool) :
    ContractWire.Connectivity.Walk
      (ContractWirePath.staged nativeSignature g p n .dupPos annPatch)
      (.socket b.toNat) (.socket (2 + b.toNat)) := by
  cases b
  · exact .edge (List.mem_append_right _ (.head _))
  · exact .edge (List.mem_append_right _ (.tail _ (.head _)))

private theorem ann_splice_one {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg)
    {e target : Endpoint} (he : e.away p n) (ht : target.away p n) (b : Bool)
    (w1 : g.HasWire e (.port n (b.toNat + 1)))
    (w2 : g.HasWire (.port p (b.toNat + 1)) target) :
    (annOutput g p n).HasWire e target := by
  have reg := Regular.of_wellFormed wf
  have hne : e ≠ target := by
    rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w1 w2.symm)).1.symm
  have hnp : n ≠ p := cut.1.symm
  have wL := ann_frameWalk (g := g) (p := p) (n := n) w1 (ann_old_outer he)
    (v := .socket (2 + b.toNat)) (by cases b <;> simp [ContractWire.oldEnd, hnp])
  have wR := ann_frameWalk (g := g) (p := p) (n := n) w2
    (u := .socket b.toNat) (by cases b <;> simp [ContractWire.oldEnd]) (ann_old_outer ht)
  exact (ContractWirePath.hasWire_iff wf cut ann_typed e target).mpr
    ⟨hne, wL.trans ((ann_patch_edge g p n b).symm.trans wR)⟩

private theorem ann_splice_two {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg)
    {e target₂ : Endpoint} (he : e.away p n) (ht₂ : target₂.away p n) (b : Bool)
    (w1 : g.HasWire e (.port n (b.toNat + 1)))
    (wMid : g.HasWire (.port p (b.toNat + 1)) (.port n ((!b).toNat + 1)))
    (w2 : g.HasWire (.port p ((!b).toNat + 1)) target₂) :
    (annOutput g p n).HasWire e target₂ := by
  have reg := Regular.of_wellFormed wf
  have hne : e ≠ target₂ := by
    rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w1 w2.symm)).1.symm
  have hnp : n ≠ p := cut.1.symm
  have wL := ann_frameWalk (g := g) (p := p) (n := n) w1 (ann_old_outer he)
    (v := .socket (2 + b.toNat)) (by cases b <;> simp [ContractWire.oldEnd, hnp])
  have wM := ann_frameWalk (g := g) (p := p) (n := n) wMid
    (u := .socket b.toNat) (by cases b <;> simp [ContractWire.oldEnd])
    (v := .socket (2 + (!b).toNat)) (by cases b <;> simp [ContractWire.oldEnd, hnp])
  have wR := ann_frameWalk (g := g) (p := p) (n := n) w2
    (u := .socket (!b).toNat) (by cases b <;> simp [ContractWire.oldEnd]) (ann_old_outer ht₂)
  exact (ContractWirePath.hasWire_iff wf cut ann_typed e target₂).mpr
    ⟨hne, wL.trans ((ann_patch_edge g p n b).symm.trans (wM.trans ((ann_patch_edge g p n (!b)).symm.trans wR)))⟩

theorem step_matching_annihilation_stackRead {useStack : Nat → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (annB : isMatchingFanAnnihilation r f = true)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  unfold isMatchingFanAnnihilation at annB
  simp only [Bool.and_eq_true, beq_iff_eq] at annB
  rcases annB with ⟨hAct, hSameK⟩
  have hWf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed hWf
  have after := Regular.of_wellFormed (fire.wellFormed hWf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .dupPos := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    have hBit : o r p n = true := by
      have hp := congrArg Action.pairing hAct; simpa [frameOf, actionOf] using hp
    rw [hBit, ann_native_patch] at rule; cases rule
    let kf1 := labelKey r
    let kf2 := labelKey ⟨annOutput r.net p n, frameOf o r p n .dupPos .dupNeg :: r.past⟩
    have hRetain : ∀ {u w : Endpoint}, r.net.HasWire u w → u.away p n → w.away p n → (annOutput r.net p n).HasWire u w :=
      fun hw hu hw' => hw.elim (fun m => .inl (contract_retains_wire m hu hw'))
        (fun m => .inr (contract_retains_wire m hw' hu))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e : Endpoint) (u : Term),
        RawSocket r.net e → e.away p n →
        rawStackRead useStack r.net kf1 k env st e = some u →
        rawStackRead useStack (annOutput r.net p n) kf2 k env st e = some u from
      hGen fuel [] [] (.pin 0) v rfl trivial hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e u valid he hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        have followTarget : ∀ {k' : Nat} {eOld target : Endpoint} {u' : Term},
            k' < k0 + 1 → r.net.HasWire eOld target → target.away p n → (annOutput r.net p n).HasWire e target →
            rawStackRead useStack r.net kf1 (k' + 1) env st eOld = some u' →
            rawStackRead useStack (annOutput r.net p n) kf2 (k' + 1) env st e = some u' := by
          intro k' eOld target u' hltF wOld htAway wNew hitOld
          cases target with
          | pin _ => rw [rawStackRead_succ] at hitOld; simp [stackMove, ReadbackSockets.mate_of_wire reg wOld] at hitOld
          | port i slot =>
            obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire wOld.symm)
            have hiLt : i < r.net.nextId := r.net.lt_nextId_of_mem live
            have m₂ : (i, tag) ∈ (annOutput r.net p n).nodes := contract_retains_node live htAway.1 htAway.2
            refine stack_surviving_same reg after wOld wNew live m₂ (hSurv i tag hiLt htAway.1 htAway.2) hitOld ?_
            intro sNext env' st' u'' hle h
            exact ih k' hltF env' st' (.port i sNext) u'' ⟨tag, live, hle⟩ htAway h
        have hPopCancel : ∀ (br : Bool) (st0 : FanStack (Option ForkKey)),
            stackEq (lSet (lPush (kf1 n .dupNeg) br st0) (kf1 n .dupNeg) (lGet st0 (kf1 n .dupNeg))) st0 = true := by
          intro br st0; rw [stackEq_iff]; intro j
          rw [lGet_lSet, lGet_lPush]
          by_cases hjn : j = kf1 n .dupNeg
          · simp [hjn]
          · simp [hjn]
        obtain ⟨target, w⟩ := RootComponentProjection.connected hWf valid
        cases target with
        | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              rw [eq] at he; exact he.2 rfl
            rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            simp [beq_eq_false_iff_ne.mpr nz] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                rw [eq] at he; exact he.1 rfl
              obtain ⟨br, rfl⟩ := aux_of reg cut.2.2.1 w nz
              have hOld1 : stackMove r.net kf1 e st = (.follow (.port n 0), lPush (kf1 n .dupNeg) br st) := by
                rw [stackMove_of_wire reg kf1 w cut.2.2.1 st]; cases br <;> rfl
              rw [rawStackRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                have hOld2 : stackMove r.net kf1 (.port n 0) (lPush (kf1 n .dupNeg) br st) =
                    (.follow (.port p (br.toNat + 1)),
                     lSet (lPush (kf1 n .dupNeg) br st) (kf1 n .dupNeg) (lGet st (kf1 n .dupNeg))) := by
                  rw [stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 _]
                  have hKeq : kf1 p .dupPos = kf1 n .dupNeg := hSameK
                  simp only [beq_self_eq_true, ↓reduceIte, hKeq, lPop, lGet_lPush, ↓reduceIte]
                  cases br <;> rfl
                rw [rawStackRead_succ, hOld2] at hit; dsimp only at hit
                rw [rawStackRead_congr (envStackEq_refl env) (hPopCancel br st)] at hit
                cases k1 with
                | zero => cases hit
                | succ k2 =>
                  obtain ⟨target1, w1⟩ := RootComponentProjection.connected hWf
                    (show RawSocket r.net (.port p (br.toNat + 1)) from ⟨.dupPos, cut.2.1, by cases br <;> decide⟩)
                  by_cases hAway1 : target1.away p n
                  · exact rawStackRead_mono
                      (followTarget (by omega) w1 hAway1 (ann_splice_one hWf cut he hAway1 br w w1) hit) (by omega)
                  · cases target1 with
                    | pin _ => exact (hAway1 trivial).elim
                    | port j1 s1 =>
                      by_cases hj1p : j1 = p
                      · subst j1
                        have nz1 : s1 ≠ 0 := by
                          rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w1.symm cut.2.2.2.2.2)).1
                        rw [rawStackRead_succ, stackMove_of_wire reg kf1 w1 cut.2.1 st] at hit
                        simp [beq_eq_false_iff_ne.mpr nz1] at hit
                      · have hj1n : j1 = n := if h : j1 = n then h else absurd ⟨hj1p, h⟩ hAway1
                        subst j1
                        have nz1 : s1 ≠ 0 := by
                          rintro rfl
                          have hS := (Endpoint.port.inj (other_unique reg w1.symm cut.2.2.2.2.2.symm)).2
                          cases br <;> cases hS
                        obtain ⟨b1, rfl⟩ := aux_of reg cut.2.2.1 w1 nz1
                        by_cases hb1 : b1 = br
                        · subst hb1; have eq := other_unique reg w.symm w1.symm
                          rw [eq] at he; exact (he.1 rfl).elim
                        · have hb1eq : b1 = !br := by cases br <;> cases b1 <;> simp_all
                          subst hb1eq
                          have hOld3 : stackMove r.net kf1 (.port p (br.toNat + 1)) st =
                              (.follow (.port n 0), lPush (kf1 n .dupNeg) (!br) st) := by
                            rw [stackMove_of_wire reg kf1 w1 cut.2.2.1 st]; cases br <;> rfl
                          rw [rawStackRead_succ, hOld3] at hit; dsimp only at hit
                          cases k2 with
                          | zero => cases hit
                          | succ k3 =>
                            have hOld4 : stackMove r.net kf1 (.port n 0) (lPush (kf1 n .dupNeg) (!br) st) =
                                (.follow (.port p ((!br).toNat + 1)),
                                 lSet (lPush (kf1 n .dupNeg) (!br) st) (kf1 n .dupNeg) (lGet st (kf1 n .dupNeg))) := by
                              rw [stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 _]
                              have hKeq : kf1 p .dupPos = kf1 n .dupNeg := hSameK
                              simp only [beq_self_eq_true, ↓reduceIte, hKeq, lPop, lGet_lPush, ↓reduceIte]
                              cases br <;> rfl
                            rw [rawStackRead_succ, hOld4] at hit; dsimp only at hit
                            rw [rawStackRead_congr (envStackEq_refl env) (hPopCancel (!br) st)] at hit
                            cases k3 with
                            | zero => cases hit
                            | succ k4 =>
                              obtain ⟨target2, w2⟩ := RootComponentProjection.connected hWf
                                (show RawSocket r.net (.port p ((!br).toNat + 1)) from ⟨.dupPos, cut.2.1, by cases br <;> decide⟩)
                              by_cases hAway2 : target2.away p n
                              · exact rawStackRead_mono
                                  (followTarget (by omega) w2 hAway2 (ann_splice_two hWf cut he hAway2 br w w1 w2) hit) (by omega)
                              · cases target2 with
                                | pin _ => exact (hAway2 trivial).elim
                                | port j2 s2 =>
                                  by_cases hj2p : j2 = p
                                  · subst j2
                                    have nz2 : s2 ≠ 0 := by
                                      rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w2.symm cut.2.2.2.2.2)).1
                                    rw [rawStackRead_succ, stackMove_of_wire reg kf1 w2 cut.2.1 st] at hit
                                    simp [beq_eq_false_iff_ne.mpr nz2] at hit
                                  · have hj2n : j2 = n := if h : j2 = n then h else absurd ⟨hj2p, h⟩ hAway2
                                    subst j2
                                    have nz2 : s2 ≠ 0 := by
                                      rintro rfl
                                      have hS := (Endpoint.port.inj (other_unique reg w2.symm cut.2.2.2.2.2.symm)).2
                                      cases br <;> cases hS
                                    obtain ⟨b2, rfl⟩ := aux_of reg cut.2.2.1 w2 nz2
                                    by_cases hb2 : b2 = br
                                    · subst hb2; have eq := other_unique reg w.symm w2.symm
                                      rw [eq] at he; exact (he.1 rfl).elim
                                    · have hb2eq : b2 = !br := by cases br <;> cases b2 <;> simp_all
                                      subst hb2eq
                                      have eq := other_unique reg w2.symm w1.symm
                                      cases br <;> cases eq
            · exact followTarget (Nat.lt_succ_self k0) w ⟨hp, hn⟩ (hRetain w he ⟨hp, hn⟩) hit

/-! ### 1.13 Off-Root-Component Steps, All 9 Eraser Rules & Full 26-Rule Classification -/

/-- Any step off the root component preserves `stackReadWith useStack` at the **exact same fuel**. -/
theorem step_outside_stackRead {useStack : Nat → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (off : f.positiveId ∉ RootComponentProjection.names r.net)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    change p ∉ RootComponentProjection.names r.net at off
    have offN : n ∉ RootComponentProjection.names r.net := by
      intro hInN
      have hm : Readback.mate r.net (.port n 0) = some (.port p 0) :=
        ReadbackSockets.mate_of_wire reg cut.2.2.2.2.2.symm
      exact off (RootComponentProjection.target_visible wf (e := .port n 0) ⟨hInN, Nat.zero_le _⟩ hm).1
    let outG := contract nativeSignature r.net p n a b rhs
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n a b :: r.past⟩
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e : Endpoint) (u : Term),
        Visible r.net e →
        rawStackRead useStack r.net kf1 k env st e = some u →
        rawStackRead useStack outG kf2 k env st e = some u from
      hGen fuel [] [] (.pin 0) v rfl hit
    intro k
    induction k with
    | zero => intro _ _ _ _ _ h; cases h
    | succ k ih =>
      intro env st e u vis hit
      have heAway : e.away p n := by
        cases e with
        | pin _ => trivial
        | port j _ => exact ⟨fun h => off (h ▸ vis.1), fun h => offN (h ▸ vis.1)⟩
      cases hm : Readback.mate r.net e with
      | none =>
        rw [rawStackRead_succ] at hit; simp [stackMove, hm] at hit
      | some target =>
        have w : r.net.HasWire e target := by
          unfold Readback.mate at hm
          have hInF : target ∈ r.net.wires.filterMap
              (fun (x, y) => if x = e then some y else if y = e then some x else none) := by
            generalize hL : r.net.wires.filterMap
              (fun (x, y) => if x = e then some y else if y = e then some x else none) = L at hm ⊢
            cases L with
            | nil => cases hm
            | cons a tl =>
              cases tl with
              | nil => cases hm; exact List.mem_cons_self
              | cons _ _ => cases hm
          obtain ⟨⟨x, y⟩, hMem, hRes⟩ := List.mem_filterMap.mp hInF
          by_cases h1 : x = e
          · subst h1; simp only [↓reduceIte, Option.some.injEq] at hRes
            subst hRes; exact .inl hMem
          · simp only [if_neg h1] at hRes
            by_cases h2 : y = e
            · subst h2; simp only [↓reduceIte, Option.some.injEq] at hRes
              subst hRes; exact .inr hMem
            · simp [if_neg h2] at hRes
        cases target with
        | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, hm] at hit
        | port i slot =>
          obtain ⟨hInI, _⟩ := RootComponentProjection.target_visible wf vis hm
          have hp : i ≠ p := fun h => off (h ▸ hInI)
          have hn : i ≠ n := fun h => offN (h ▸ hInI)
          obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
          have hiLt : i < r.net.nextId := r.net.lt_nextId_of_mem live
          have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
          have w₂ : outG.HasWire e (.port i slot) :=
            w.elim (fun m => .inl (contract_retains_wire m heAway ⟨hp, hn⟩))
              (fun m => .inr (contract_retains_wire m ⟨hp, hn⟩ heAway))
          refine stack_surviving_same reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_
          intro sNext env' st' u' hle h
          exact ih env' st' (.port i sNext) u' ⟨hInI, by
            have hCard : sNext ≤ 2 := by
              have hAux : tag.aux.length ≤ 2 := by cases tag <;> decide
              omega
            exact hCard⟩ h

/-- All 9 eraser rules (`ERA+ × b`, `a × ERA-`) preserve `stackReadWith useStack` at exact fuel. -/
theorem step_eraser_stackRead {useStack : Nat → Bool}
    {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (erase : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    change a = .eraPos ∨ b = .eraNeg at erase
    let outG := contract nativeSignature r.net p n a b rhs
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n a b :: r.past⟩
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e : Endpoint) (u : Term),
        (∀ x ∈ env, x.1 ≠ p ∧ x.1 ≠ n) → RawSocket r.net e → e.away p n →
        rawStackRead useStack r.net kf1 k env st e = some u →
        rawStackRead useStack outG kf2 k env st e = some u from
      hGen fuel [] [] (.pin 0) v (fun _ hm => nomatch hm) rfl trivial hit
    have deadPrincipal : ∀ (m eId : Nat) (eTag : Tag),
        r.net.HasWire (.port m 0) (.port eId 0) → (eId, eTag) ∈ r.net.nodes →
        (eTag = .eraPos ∨ eTag = .eraNeg) →
        ∀ k env st, rawStackRead useStack r.net kf1 k env st (.port m 0) = none := by
      intro m eId eTag hw hmem hEra k env st
      cases k with
      | zero => rfl
      | succ k' =>
        rw [rawStackRead_succ, stackMove_of_wire reg kf1 hw hmem st]
        rcases hEra with rfl | rfl <;> rfl
    have deadPartner : ∀ (m eId : Nat) (mTag eTag : Tag) (slot : Nat) (e : Endpoint),
        r.net.HasWire e (.port m slot) → (m, mTag) ∈ r.net.nodes →
        r.net.HasWire (.port m 0) (.port eId 0) → (eId, eTag) ∈ r.net.nodes →
        (eTag = .eraPos ∨ eTag = .eraNeg) →
        ∀ k env st u, (∀ x ∈ env, x.1 ≠ m) → slot ≠ 0 →
        rawStackRead useStack r.net kf1 (k + 1) env st e = some u → False := by
      intro m eId mTag eTag slot e hw hM hPrinc hE hEra k env st u hEnv hnz hHit
      rw [rawStackRead_succ, stackMove_of_wire reg kf1 hw hM st] at hHit
      cases mTag with
      | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hHit
      | dupPos => simp [beq_eq_false_iff_ne.mpr hnz] at hHit
      | dupNeg =>
        rcases slot with _ | s1
        · exact (hnz rfl).elim
        · rcases s1 with _ | s2
          · simp only [beq_self_eq_true, ↓reduceIte] at hHit
            rw [deadPrincipal m eId eTag hPrinc hE hEra] at hHit; cases hHit
          · rcases s2 with _ | _
            · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hHit
              rw [deadPrincipal m eId eTag hPrinc hE hEra] at hHit; cases hHit
            · simp at hHit
      | frc | nfrcPos | nfrcNeg =>
        rcases slot with _ | s1
        · exact (hnz rfl).elim
        · rcases s1 with _ | _
          · simp only [classify] at hHit
            rw [deadPrincipal m eId eTag hPrinc hE hEra] at hHit; cases hHit
          · simp [classify] at hHit
      | lapp =>
        rcases slot with _ | _
        · exact (hnz rfl).elim
        · simp [classify] at hHit
      | app =>
        rcases slot with _ | s1
        · exact (hnz rfl).elim
        · rcases s1 with _ | s2
          · simp [classify] at hHit
          · rcases s2 with _ | _
            · simp only [classify] at hHit
              rw [deadPrincipal m eId eTag hPrinc hE hEra] at hHit; cases hHit
            · simp [classify] at hHit
      | lam =>
        rcases slot with _ | s1
        · exact (hnz rfl).elim
        · rcases s1 with _ | _
          · simp only [classify] at hHit
            cases hP : stackPositions useStack env m st with
            | nil => simp [hP] at hHit
            | cons idx rest =>
              have hMem := (mem_stackPositions (useStack := useStack) (env := env) (n := m) (st := st) (j := idx)).mp (hP ▸ List.mem_cons_self)
              obtain ⟨mst, hAt, _⟩ := hMem
              exact hEnv (m, mst) (List.mem_of_getElem? hAt) rfl
          · simp [classify] at hHit
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _ h; cases h
    | succ k ih =>
      intro env st e u hEnv valid he hit
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases hp : i = p
        · subst i
          have hnz : slot ≠ 0 := by
            rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
            rw [eq] at he; exact he.2 rfl
          rcases erase with rfl | rfl
          · rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
            rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
          · exact (deadPartner p n a .eraNeg slot e w cut.2.1 cut.2.2.2.2.2 cut.2.2.1 (.inr rfl)
              k env st u (fun x hx => (hEnv x hx).1) hnz hit).elim
        · by_cases hn : i = n
          · subst i
            have hnz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              rw [eq] at he; exact he.1 rfl
            rcases erase with rfl | rfl
            · exact (deadPartner n p b .eraPos slot e w cut.2.2.1 cut.2.2.2.2.2.symm cut.2.1 (.inl rfl)
                k env st u (fun x hx => (hEnv x hx).2) hnz hit).elim
            · rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.2.1 st] at hit
              rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hiLt : i < r.net.nextId := r.net.lt_nextId_of_mem live
            have m₂ : (i, tag) ∈ outG.nodes := contract_retains_node live hp hn
            have w₂ : outG.HasWire e (.port i slot) :=
              w.elim (fun m => .inl (contract_retains_wire m he ⟨hp, hn⟩))
                (fun m => .inr (contract_retains_wire m ⟨hp, hn⟩ he))
            refine stack_surviving_dispatch reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro sNext hTag hCase h
              have hle : sNext ≤ tag.aux.length := by
                rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
              exact ih env st (.port i sNext) u hEnv ⟨tag, live, hle⟩ ⟨hp, hn⟩ h
            · intro hTag _ body hBody; subst hTag
              have hEnv' : ∀ x ∈ (i, st) :: env, x.1 ≠ p ∧ x.1 ≠ n := fun x hx =>
                (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨hp, hn⟩) (hEnv x)
              exact ih ((i, st) :: env) st (.port i 2) body hEnv' ⟨.lam, live, by decide⟩ ⟨hp, hn⟩ hBody
            · intro _ _; rfl
            · intro hTag _ fn arg hFn hArg; subst hTag
              exact ⟨ih env st (.port i 0) fn hEnv ⟨.app, live, by decide⟩ ⟨hp, hn⟩ hFn,
                     ih env st (.port i 1) arg hEnv ⟨.app, live, by decide⟩ ⟨hp, hn⟩ hArg⟩
            · intro hTag _ fn arg hFn hArg; subst hTag
              exact ⟨ih env st (.port i 2) fn hEnv ⟨.lapp, live, by decide⟩ ⟨hp, hn⟩ hFn,
                     ih env st (.port i 1) arg hEnv ⟨.lapp, live, by decide⟩ ⟨hp, hn⟩ hArg⟩
            · intro hTag b _ h; subst hTag
              exact ih env _ (.port i 0) u hEnv ⟨.dupNeg, live, by decide⟩ ⟨hp, hn⟩ h
            · intro hTag _ b tl hTop h; subst hTag
              exact ⟨tl, hTop, ih env _ (.port i (if b then 2 else 1)) u hEnv
                ⟨.dupPos, live, by cases b <;> decide⟩ ⟨hp, hn⟩ h⟩

/-- **Complete 26-Rule Classification Theorem (`all_26_native_rules_classified`)**:
    Every active pair `(same, a, b)` with `a.principal = .pos` and `b.principal = .neg`
    (all 26 cells of `S8S10.nativeRhs`) falls into one of our proved Part 1–3 preservation
    theorems: erasers (9), fan commutation/annihilation (2), `DUP+ × {APP, FRC, NFRC-}` (3),
    `LAPP × {DUP-, APP, FRC, NFRC-}` (4), `NFRC+ × {NFRC-, APP, FRC, DUP-}` (4),
    `LAM × {FRC, NFRC-}` (2), `LAM × DUP-` (Part 2), or `LAM × APP` (Part 3). -/
theorem all_26_native_rules_classified (same : Bool) (a b : Tag)
    (ha : a.principal = .pos) (hb : b.principal = .neg) :
    (a = .eraPos ∨ b = .eraNeg) ∨
    (a = .dupPos ∧ b = .dupNeg ∧ same = true) ∨
    (a = .dupPos ∧ b = .dupNeg ∧ same = false) ∨
    (a = .dupPos ∧ b = .app) ∨
    (a = .dupPos ∧ (b = .frc ∨ b = .nfrcNeg)) ∨
    (a = .lapp ∧ b = .dupNeg) ∨
    (a = .lapp ∧ (b = .app ∨ b = .frc ∨ b = .nfrcNeg)) ∨
    (a = .nfrcPos ∧ b = .nfrcNeg) ∨
    (a = .nfrcPos ∧ b = .app) ∨
    (a = .nfrcPos ∧ b = .frc) ∨
    (a = .nfrcPos ∧ b = .dupNeg) ∨
    (a = .lam ∧ b = .frc) ∨
    (a = .lam ∧ b = .nfrcNeg) ∨
    (a = .lam ∧ b = .dupNeg) ∨
    (a = .lam ∧ b = .app) := by
  cases same <;> cases a <;> cases b <;> simp [Tag.principal] at ha hb ⊢

end Part1NativeRules

/-! ============================================================================
    PART 2 — Stack-Indexed Self-Nested & Shared-Key `LAM × DUP-`
    ============================================================================ -/

section Part2LambdaCopy

/-! ### 2.0 `LAM × DUP-` Patch Infrastructure & `stackPositions` Cons Lemmas -/

private def lamPatch : Net Tag := (nativeRhs false .lam .dupNeg).getD ⟨[], []⟩

private theorem lam_native_patch (choice : Bool) : nativeRhs choice .lam .dupNeg = some lamPatch := by
  cases choice <;> rfl

private abbrev lamOutput (g : Net Tag) (p n : Nat) :=
  contract nativeSignature g p n .lam .dupNeg lamPatch

private abbrev lamRouted (g : Net Tag) (p n : Nat) := route .dupNeg p n g.nextId

private theorem lam_wires {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg) (u v : Endpoint) :
    (lamOutput g p n).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ lamRouted g p n e = some u ∧ lamRouted g p n d = some v) ∨
        Grid g.nextId u v :=
  FanNativeWires.wire_iff reg cut (.inr rfl) (lam_native_patch false) u v

private theorem lam_move {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg)
    {e d u v : Endpoint} (w : g.HasWire e d)
    (h1 : lamRouted g p n e = some u) (h2 : lamRouted g p n d = some v) :
    (lamOutput g p n).HasWire u v :=
  (lam_wires reg cut _ _).mpr (.inl ⟨e, d, w, h1, h2⟩)

private theorem lam_born {g : Net Tag} {i : Nat} {t : Tag} (m : (i, t) ∈ lamPatch.nodes) :
    (g.nextId + i, t) ∈ (lamOutput g p n).nodes :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (g.nextId + j, t)) m)

private theorem lam_copy_node (g : Net Tag) (p n : Nat) (b : Bool) :
    (g.nextId + b.toNat, Tag.lam) ∈ (lamOutput g p n).nodes := by
  apply lam_born; cases b <;> decide

private theorem lam_binder_front_node (g : Net Tag) (p n : Nat) :
    (g.nextId + 2, Tag.dupPos) ∈ (lamOutput g p n).nodes := lam_born (by decide)

private theorem lam_body_front_node (g : Net Tag) (p n : Nat) :
    (g.nextId + 3, Tag.dupNeg) ∈ (lamOutput g p n).nodes := lam_born (by decide)

private theorem lam_binder_grid_wire {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg) (b : Bool) :
    (lamOutput g p n).HasWire (.port (g.nextId + b.toNat) 1) (.port (g.nextId + 2) (b.toNat + 1)) :=
  (lam_wires reg cut _ _).mpr (.inr ⟨b.toNat, 0, by cases b <;> decide, by decide, .inl ⟨rfl, rfl⟩⟩)

private theorem lam_body_grid_wire {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg) (b : Bool) :
    (lamOutput g p n).HasWire (.port (g.nextId + b.toNat) 2) (.port (g.nextId + 3) (b.toNat + 1)) :=
  (lam_wires reg cut _ _).mpr (.inr ⟨b.toNat, 1, by cases b <;> decide, by decide, .inl ⟨rfl, rfl⟩⟩)

private theorem lam_unchanged {g : Net Tag} {p n i : Nat} (hp : i ≠ p) (hn : i ≠ n) (s : Nat) :
    lamRouted g p n (.port i s) = some (.port i s) := by
  simp [lamRouted, route, hp, hn]

private theorem lam_binder_route {g : Net Tag} {p n : Nat} :
    lamRouted g p n (.port p 1) = some (.port (g.nextId + 2) 0) := by
  simp [lamRouted, route]

private theorem lam_body_route {g : Net Tag} {p n : Nat} :
    lamRouted g p n (.port p 2) = some (.port (g.nextId + 3) 0) := by
  simp [lamRouted, route]

private theorem lam_arm_route {g : Net Tag} {p n : Nat} (ne : p ≠ n) (b : Bool) :
    lamRouted g p n (.port n (b.toNat + 1)) = some (.port (g.nextId + b.toNat) 0) := by
  cases b <;> simp [lamRouted, route, Ne.symm ne]

private theorem tag_eq_of_mem {g : Net Tag} (reg : Regular g) {i : Nat} {t₁ t₂ : Tag}
    (h₁ : (i, t₁) ∈ g.nodes) (h₂ : (i, t₂) ∈ g.nodes) : t₁ = t₂ :=
  Option.some.inj ((ReadbackSockets.label_of_mem reg h₁).symm.trans (ReadbackSockets.label_of_mem reg h₂))

private theorem positions_zipIdx_shift (l : List Nat) (m k : Nat) :
    (l.zipIdx (k + 1)).filterMap (fun (x, i) => if x = m then some i else none) =
    ((l.zipIdx k).filterMap (fun (x, i) => if x = m then some i else none)).map (· + 1) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons]
    by_cases h : a = m
    · simp [h, ih (k + 1)]
    · simp [h, ih (k + 1)]

private theorem stack_zipIdx_shift [DecidableEq K] (l : List (Nat × FanStack K)) (m : Nat) (st : FanStack K) (k : Nat) :
    (l.zipIdx (k + 1)).filterMap (fun ((x, xst), i) => if x == m && stackEq xst st then some i else none) =
    ((l.zipIdx k).filterMap (fun ((x, xst), i) => if x == m && stackEq xst st then some i else none)).map (· + 1) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.filterMap_cons]
    cases (a.1 == m && stackEq a.2 st)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (k + 1)
    · simp only [↓reduceIte, List.map_cons]; exact congrArg ((k + 1) :: ·) (ih (k + 1))

private theorem stackPositions_cons_ne [DecidableEq K] (useStack : Nat → Bool)
    {x m : Nat} (hne : x ≠ m) (xst st : FanStack K) (env : List (Nat × FanStack K)) :
    stackPositions useStack ((x, xst) :: env) m st =
    (stackPositions useStack env m st).map (· + 1) := by
  unfold stackPositions
  cases useStack m with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, positions, List.map_cons, List.zipIdx_cons,
      List.filterMap_cons, if_neg hne]
    exact positions_zipIdx_shift (env.map Prod.fst) m 0
  | true =>
    simp only [↓reduceIte, List.zipIdx_cons, List.filterMap_cons, beq_eq_false_iff_ne.mpr hne,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact stack_zipIdx_shift env m st 0

private theorem stackPositions_cons_eq_same [DecidableEq K] (useStack : Nat → Bool)
    (m : Nat) (st : FanStack K) (env : List (Nat × FanStack K)) :
    stackPositions useStack ((m, st) :: env) m st =
    0 :: (stackPositions useStack env m st).map (· + 1) := by
  unfold stackPositions
  cases useStack m with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, positions, List.map_cons, List.zipIdx_cons,
      List.filterMap_cons, ↓reduceIte]
    exact congrArg (0 :: ·) (positions_zipIdx_shift (env.map Prod.fst) m 0)
  | true =>
    simp only [↓reduceIte, List.zipIdx_cons, List.filterMap_cons, beq_self_eq_true,
      stackEq_refl, Bool.and_self]
    exact congrArg (0 :: ·) (stack_zipIdx_shift env m st 0)

private theorem stackPositions_cons_eq_false [DecidableEq K] (useStack : Nat → Bool)
    {m : Nat} (hU : useStack m = false) (xst st : FanStack K) (env : List (Nat × FanStack K)) :
    stackPositions useStack ((m, xst) :: env) m st =
    0 :: (stackPositions useStack env m st).map (· + 1) := by
  unfold stackPositions
  simp only [hU, Bool.false_eq_true, ↓reduceIte, positions, List.map_cons, List.zipIdx_cons,
    List.filterMap_cons]
  exact congrArg (0 :: ·) (positions_zipIdx_shift (env.map Prod.fst) m 0)

private theorem stackPositions_cons_congr [DecidableEq K] (useStack : Nat → Bool)
    (j : Nat) (st s0 : FanStack K) {env₁ env₂ : List (Nat × FanStack K)}
    (hEq : stackPositions useStack env₂ j s0 = stackPositions useStack env₁ j s0) :
    stackPositions useStack ((j, st) :: env₂) j s0 =
    stackPositions useStack ((j, st) :: env₁) j s0 := by
  unfold stackPositions at hEq ⊢
  cases hU : useStack j with
  | false =>
    simp only [hU, Bool.false_eq_true, ↓reduceIte, positions, List.map_cons, List.zipIdx_cons,
      List.filterMap_cons] at hEq ⊢
    rw [positions_zipIdx_shift, positions_zipIdx_shift, hEq]
  | true =>
    simp only [hU, ↓reduceIte, List.zipIdx_cons, List.filterMap_cons, beq_self_eq_true, Bool.true_and] at hEq ⊢
    rw [stack_zipIdx_shift, stack_zipIdx_shift, hEq]

private theorem stackPositions_nil_of_forall_ne [DecidableEq K] (useStack : Nat → Bool)
    {env : List (Nat × FanStack K)} {m : Nat} {st : FanStack K}
    (hNe : ∀ x ∈ env, x.1 ≠ m) : stackPositions useStack env m st = [] := by
  cases hP : stackPositions useStack env m st with
  | nil => rfl
  | cons j _ =>
    obtain ⟨mst, hAt, _⟩ := (mem_stackPositions (useStack := useStack) (env := env) (n := m) (st := st) (j := j)).mp
      (hP ▸ List.mem_cons_self)
    exact (hNe (m, mst) (List.mem_of_getElem? hAt) rfl).elim

/-! ### 2.1 NEW — Unconditional Stack-Indexed `LAM × DUP-` (`stack_lambdaCopy_rawStackRead`) -/

/-- Update `useStack` when stack-indexed lambda `p` splits into copies `bound` and `bound + 1`. -/
def splitUseStack (useStack : Nat → Bool) (bound : Nat) : Nat → Bool :=
  fun m => if m = bound || m = bound + 1 then true else useStack m

private def EnvSplit [DecidableEq K] (bound p : Nat) (kN : K)
    (env₁ env₂ : List (Nat × FanStack K)) : Prop :=
  env₁.length = env₂.length ∧
  ∀ (j : Nat) (h1 : j < env₁.length) (h2 : j < env₂.length),
    (env₁[j]'h1).1 < bound ∧
    ((env₁[j]'h1).1 ≠ p →
      (env₂[j]'h2).1 = (env₁[j]'h1).1 ∧ stackEq (env₁[j]'h1).2 (env₂[j]'h2).2 = true) ∧
    ((env₁[j]'h1).1 = p →
      ∃ (b : Bool) (tl : List Bool),
        lGet (env₁[j]'h1).2 kN = b :: tl ∧
        (env₂[j]'h2).1 = bound + b.toNat ∧
        stackEq (lSet (env₁[j]'h1).2 kN tl) (env₂[j]'h2).2 = true)

private theorem envSplit_nil [DecidableEq K] {bound p : Nat} {kN : K} :
    EnvSplit bound p kN [] [] :=
  ⟨rfl, fun _ h _ => nomatch h⟩

private theorem envSplit_cons_other [DecidableEq K] {bound p m : Nat} {kN : K}
    {st : FanStack K} {env₁ env₂ : List (Nat × FanStack K)}
    (hmLt : m < bound) (hmp : m ≠ p) (hTail : EnvSplit bound p kN env₁ env₂) :
    EnvSplit bound p kN ((m, st) :: env₁) ((m, st) :: env₂) := by
  refine ⟨by simp [hTail.1], fun j h1 h2 => ?_⟩
  cases j with
  | zero => exact ⟨hmLt, fun _ => ⟨rfl, stackEq_refl st⟩, fun h => (hmp h).elim⟩
  | succ j' => exact hTail.2 j' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem envSplit_cons_copy [DecidableEq K] {bound p : Nat} {kN : K}
    (hpLt : p < bound) (b : Bool) (st : FanStack K)
    {env₁ env₂ : List (Nat × FanStack K)} (hTail : EnvSplit bound p kN env₁ env₂) :
    EnvSplit bound p kN ((p, lPush kN b st) :: env₁) ((bound + b.toNat, st) :: env₂) := by
  refine ⟨by simp [hTail.1], fun j h1 h2 => ?_⟩
  cases j with
  | zero =>
    dsimp only [List.getElem_cons_zero]
    refine ⟨hpLt, fun h => (h rfl).elim, fun _ => ⟨b, lGet st kN, ?_, rfl, ?_⟩⟩
    · rw [lGet_lPush, if_pos rfl]
    · rw [stackEq_iff]; intro l
      rw [lGet_lSet]
      by_cases hlk : l = kN
      · simp [hlk]
      · rw [if_neg hlk, lGet_lPush, if_neg hlk]
  | succ j' => exact hTail.2 j' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem stackPositions_envSplit_other [DecidableEq K] (useStack : Nat → Bool)
    {bound p m : Nat} {kN : K} {env₁ env₂ : List (Nat × FanStack K)} {st : FanStack K}
    (hmp : m ≠ p) (hmLt : m < bound) (hSplit : EnvSplit bound p kN env₁ env₂) :
    stackPositions (splitUseStack useStack bound) env₂ m st = stackPositions useStack env₁ m st := by
  have hUse : splitUseStack useStack bound m = useStack m := by
    unfold splitUseStack
    have h1 : m ≠ bound := Nat.ne_of_lt hmLt
    have h2 : m ≠ bound + 1 := by omega
    simp [h1, h2]
  unfold stackPositions
  rw [hUse]
  cases useStack m with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, positions]
    suffices ∀ (idx : Nat) (l₁ l₂ : List (Nat × FanStack K)),
        EnvSplit bound p kN l₁ l₂ →
        ((l₂.map Prod.fst).zipIdx idx).filterMap (fun (x, i) => if x = m then some i else none) =
        ((l₁.map Prod.fst).zipIdx idx).filterMap (fun (x, i) => if x = m then some i else none) from
      this 0 env₁ env₂ hSplit
    intro idx l₁ l₂ h
    induction l₁ generalizing idx l₂ with
    | nil =>
      cases l₂ with | nil => rfl | cons _ _ => exact absurd h.1 (by simp)
    | cons a l₁ ih =>
      cases l₂ with
      | nil => exact absurd h.1 (by simp)
      | cons b l₂ =>
        have hHead := h.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        dsimp only [List.getElem_cons_zero] at hHead
        have hTail : EnvSplit bound p kN l₁ l₂ :=
          ⟨Nat.succ.inj h.1, fun j h1 h2 => h.2 (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
        simp only [List.map_cons, List.zipIdx_cons, List.filterMap_cons]
        have hIff : (b.1 = m) ↔ (a.1 = m) := by
          by_cases hap : a.1 = p
          · obtain ⟨br, _, _, hbEq, _⟩ := hHead.2.2 hap
            exact ⟨fun hb => by omega, fun ha => (hmp (ha.symm.trans hap)).elim⟩
          · rw [(hHead.2.1 hap).1]
        simp only [hIff, ih (idx + 1) l₂ hTail]
  | true =>
    simp only [↓reduceIte]
    suffices ∀ (idx : Nat) (l₁ l₂ : List (Nat × FanStack K)),
        EnvSplit bound p kN l₁ l₂ →
        (l₂.zipIdx idx).filterMap (fun ((x, xst), i) => if x == m && stackEq xst st then some i else none) =
        (l₁.zipIdx idx).filterMap (fun ((x, xst), i) => if x == m && stackEq xst st then some i else none) from
      this 0 env₁ env₂ hSplit
    intro idx l₁ l₂ h
    induction l₁ generalizing idx l₂ with
    | nil =>
      cases l₂ with | nil => rfl | cons _ _ => exact absurd h.1 (by simp)
    | cons a l₁ ih =>
      cases l₂ with
      | nil => exact absurd h.1 (by simp)
      | cons b l₂ =>
        have hHead := h.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        dsimp only [List.getElem_cons_zero] at hHead
        have hTail : EnvSplit bound p kN l₁ l₂ :=
          ⟨Nat.succ.inj h.1, fun j h1 h2 => h.2 (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
        simp only [List.zipIdx_cons, List.filterMap_cons]
        have hEqB : (b.1 == m && stackEq b.2 st) = (a.1 == m && stackEq a.2 st) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, beq_iff_eq]
          by_cases hap : a.1 = p
          · obtain ⟨br, _, _, hbEq, _⟩ := hHead.2.2 hap
            exact ⟨fun ⟨hb, _⟩ => by omega, fun ⟨ha, _⟩ => (hmp (ha.symm.trans hap)).elim⟩
          · obtain ⟨hbEq, hStEq⟩ := hHead.2.1 hap
            rw [hbEq]
            exact ⟨fun ⟨hm, hs⟩ => ⟨hm, stackEq_trans hStEq hs⟩,
                   fun ⟨hm, hs⟩ => ⟨hm, stackEq_trans (stackEq_symm hStEq) hs⟩⟩
        rw [hEqB, ih (idx + 1) l₂ hTail]

private theorem stackPositions_envSplit_copy [DecidableEq K] (useStack : Nat → Bool)
    {bound p : Nat} {kN : K} {env₁ env₂ : List (Nat × FanStack K)} {st : FanStack K}
    {b : Bool} {tl : List Bool}
    (hUseP : useStack p = true) (hStK : lGet st kN = b :: tl)
    (hSplit : EnvSplit bound p kN env₁ env₂) :
    stackPositions (splitUseStack useStack bound) env₂ (bound + b.toNat) (lSet st kN tl) =
      stackPositions useStack env₁ p st := by
  have hUseB : splitUseStack useStack bound (bound + b.toNat) = true := by
    unfold splitUseStack; cases b <;> simp
  unfold stackPositions
  rw [hUseB, hUseP]
  simp only [↓reduceIte]
  suffices ∀ (idx : Nat) (l₁ l₂ : List (Nat × FanStack K)),
      EnvSplit bound p kN l₁ l₂ →
      (l₂.zipIdx idx).filterMap (fun ((x, xst), i) =>
        if x == bound + b.toNat && stackEq xst (lSet st kN tl) then some i else none) =
      (l₁.zipIdx idx).filterMap (fun ((x, xst), i) =>
        if x == p && stackEq xst st then some i else none) from
    this 0 env₁ env₂ hSplit
  intro idx l₁ l₂ h
  induction l₁ generalizing idx l₂ with
  | nil =>
    cases l₂ with | nil => rfl | cons _ _ => exact absurd h.1 (by simp)
  | cons a l₁ ih =>
    cases l₂ with
    | nil => exact absurd h.1 (by simp)
    | cons c l₂ =>
      have hHead := h.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      dsimp only [List.getElem_cons_zero] at hHead
      have hTail : EnvSplit bound p kN l₁ l₂ :=
        ⟨Nat.succ.inj h.1, fun j h1 h2 => h.2 (j + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)⟩
      simp only [List.zipIdx_cons, List.filterMap_cons]
      have hEqB : (c.1 == bound + b.toNat && stackEq c.2 (lSet st kN tl)) =
          (a.1 == p && stackEq a.2 st) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, beq_iff_eq]
        by_cases hap : a.1 = p
        · obtain ⟨bj, tlj, hAK, hC1, hC2⟩ := hHead.2.2 hap
          rw [hC1, hap]
          constructor
          · rintro ⟨hBrEq, hStEq⟩
            have hBj : bj = b := by cases bj <;> cases b <;> simp_all
            subst hBj
            refine ⟨rfl, (stackEq_iff _ _).mpr fun l => ?_⟩
            by_cases hlk : l = kN
            · subst hlk
              have hTl1 : lGet c.2 l = tlj := by
                have := (stackEq_iff _ _).mp hC2 l
                rw [lGet_lSet, if_pos rfl] at this; exact this.symm
              have hTl2 : lGet c.2 l = tl := by
                have := (stackEq_iff _ _).mp hStEq l
                rw [lGet_lSet, if_pos rfl] at this; exact this
              rw [hAK, hStK, ← hTl1, hTl2]
            · have h1 := (stackEq_iff _ _).mp hC2 l
              rw [lGet_lSet, if_neg hlk] at h1
              have h2 := (stackEq_iff _ _).mp hStEq l
              rw [lGet_lSet, if_neg hlk] at h2
              exact h1.trans h2
          · rintro ⟨_, hStEq⟩
            have hKeq : lGet a.2 kN = lGet st kN := (stackEq_iff _ _).mp hStEq kN
            rw [hAK, hStK] at hKeq
            cases hKeq
            refine ⟨rfl, (stackEq_iff _ _).mpr fun l => ?_⟩
            have h1 := (stackEq_iff _ _).mp hC2 l
            rw [← h1, lGet_lSet, lGet_lSet]
            by_cases hlk : l = kN
            · simp [hlk]
            · simp [hlk, (stackEq_iff _ _).mp hStEq l]
        · obtain ⟨hC1, _⟩ := hHead.2.1 hap
          have hALt := hHead.1
          exact ⟨fun ⟨hEq, _⟩ => by omega, fun ⟨hEq, _⟩ => (hap hEq).elim⟩
      rw [hEqB, ih (idx + 1) l₂ hTail]

/-- **Core Unconditional Stack-Indexed `LAM × DUP-` Theorem (`stack_lambdaCopy_rawStackRead`)**:
    Whenever `useStack p = true`, copying physical lambda `p` (`LAM × DUP-`) preserves
    `rawStackRead` at fuel `2 * fuel` with **ZERO escaped-endpoint `Out` barrier** and
    **ZERO non-self-nesting side condition**, cleanly splitting self-nested `(p, pst)` instances
    into `(bound, ...)` and `(bound + 1, ...)`! -/
theorem stack_lambdaCopy_rawStackRead [DecidableEq K] {useStack : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hUseP : useStack p = true)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (hKey2 : keyFn₂ (g.nextId + 2) .dupPos = keyFn₁ n .dupNeg)
    (hKey3 : keyFn₂ (g.nextId + 3) .dupNeg = keyFn₁ n .dupNeg)
    (fuel : Nat) (env₁ env₂ : List (Nat × FanStack K)) (st : FanStack K)
    (e z : Endpoint) (v : Term)
    (hSplit : EnvSplit g.nextId p (keyFn₁ n .dupNeg) env₁ env₂)
    (valid : RawSocket g e) (transport : lamRouted g p n e = some z)
    (hit : rawStackRead useStack g keyFn₁ fuel env₁ st e = some v) :
    rawStackRead (splitUseStack useStack g.nextId) (lamOutput g p n) keyFn₂ (2 * fuel) env₂ st z = some v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed
    (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (lam_native_patch false)))
  let bd := g.nextId
  let u2 := splitUseStack useStack bd
  induction fuel using Nat.strongRecOn generalizing env₁ env₂ st e z v with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases hp : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, lamRouted, route, Ne.symm cut.1] at transport
          obtain ⟨c, rfl⟩ := aux_of reg cut.2.1 w nz
          cases c with
          | true =>
            rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
            simp [classify] at hit
          | false =>
            rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
            simp only [classify, Bool.toNat_false, Nat.zero_add] at hit
            cases hPos : stackPositions useStack env₁ p st with
            | nil => simp [hPos] at hit
            | cons idx rest =>
              cases rest with
              | cons _ _ => simp [hPos] at hit
              | nil =>
                rw [hPos] at hit; dsimp only at hit; cases hit
                obtain ⟨pst, hAt, hUseCond⟩ :=
                  (mem_stackPositions (useStack := useStack) (env := env₁) (n := p) (st := st) (j := idx)).mp
                    (hPos ▸ List.mem_cons_self)
                have hStEq : stackEq pst st = true := by simp [hUseP] at hUseCond; exact hUseCond
                have hIdxLt1 : idx < env₁.length := (List.getElem?_eq_some_iff.mp hAt).1
                have hIdxLt2 : idx < env₂.length := hSplit.1 ▸ hIdxLt1
                have hAtEq : env₁[idx]'hIdxLt1 = (p, pst) := (List.getElem?_eq_some_iff.mp hAt).2
                have hCell := hSplit.2 idx hIdxLt1 hIdxLt2
                obtain ⟨b, tl, hPstK, _, _⟩ := hCell.2.2 (by rw [hAtEq])
                rw [hAtEq] at hPstK
                have hStK : lGet st (keyFn₁ n .dupNeg) = b :: tl := by
                  rw [← (stackEq_iff _ _).mp hStEq (keyFn₁ n .dupNeg), hPstK]
                have wNew1 : (lamOutput g p n).HasWire z (.port (bd + 2) 0) :=
                  lam_move reg cut w transport lam_binder_route
                have hMove1 : stackMove (lamOutput g p n) keyFn₂ z st =
                    (.follow (.port (bd + 2) (b.toNat + 1)), lSet st (keyFn₁ n .dupNeg) tl) := by
                  rw [stackMove_of_wire after keyFn₂ wNew1 (lam_binder_front_node g p n) st]
                  simp only [beq_self_eq_true, ↓reduceIte, bd, hKey2, lPop, hStK]
                  cases b <;> rfl
                have hMove2 : stackMove (lamOutput g p n) keyFn₂
                    (.port (bd + 2) (b.toNat + 1)) (lSet st (keyFn₁ n .dupNeg) tl) =
                    (.binder (bd + b.toNat), lSet st (keyFn₁ n .dupNeg) tl) := by
                  rw [stackMove_of_wire after keyFn₂ (lam_binder_grid_wire reg cut b).symm (lam_copy_node g p n b)]
                  rfl
                have hFuelEq : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
                rw [hFuelEq, rawStackRead_succ, hMove1]; dsimp only
                rw [rawStackRead_succ, hMove2]; dsimp only
                rw [stackPositions_envSplit_copy useStack hUseP hStK hSplit, hPos]
        · by_cases hn : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, lamRouted, route] at transport
            obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
            have hOld1 : stackMove g keyFn₁ e st = (.follow (.port n 0), lPush (keyFn₁ n .dupNeg) b st) := by
              rw [stackMove_of_wire reg keyFn₁ w cut.2.2.1 st]; cases b <;> rfl
            rw [rawStackRead_succ, hOld1] at hit; dsimp only at hit
            cases k with
            | zero => cases hit
            | succ k1 =>
              rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1 _] at hit
              simp only [classify] at hit
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have wNew1 : (lamOutput g p n).HasWire z (.port (bd + b.toNat) 0) :=
                lam_move reg cut w transport (lam_arm_route cut.1 b)
              have hMove1 : stackMove (lamOutput g p n) keyFn₂ z st =
                  (.abstraction (bd + b.toNat), st) := by
                rw [stackMove_of_wire after keyFn₂ wNew1 (lam_copy_node g p n b) st]; rfl
              have hMove2 : stackMove (lamOutput g p n) keyFn₂ (.port (bd + b.toNat) 2) st =
                  (.follow (.port (bd + 3) 0), lPush (keyFn₁ n .dupNeg) b st) := by
                rw [stackMove_of_wire after keyFn₂ (lam_body_grid_wire reg cut b) (lam_body_front_node g p n) st]
                cases b <;> simp [bd, hKey3]
              have hFuelEq : 2 * (k1 + 1 + 1) = (2 * k1 + 2) + 1 + 1 := by omega
              rw [hFuelEq, rawStackRead_succ, hMove1]; dsimp only
              have hBody' : rawStackRead u2 (lamOutput g p n) keyFn₂ (2 * k1 + 2 + 1)
                  ((bd + b.toNat, st) :: env₂) st (.port (bd + b.toNat) 2) = some body := by
                rw [rawStackRead_succ, hMove2]; dsimp only
                have hpLt : p < bd := g.lt_nextId_of_mem cut.2.1
                exact rawStackRead_mono
                  (ih k1 (by omega) ((p, lPush (keyFn₁ n .dupNeg) b st) :: env₁)
                    ((bd + b.toNat, st) :: env₂) (lPush (keyFn₁ n .dupNeg) b st)
                    (.port p 2) (.port (bd + 3) 0) body
                    (envSplit_cons_copy hpLt b st hSplit)
                    ⟨.lam, cut.2.1, by decide⟩ lam_body_route hBody)
                  (by omega : 2 * k1 ≤ 2 * k1 + 2)
              rw [hBody']; rfl
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hiLt : i < bd := g.lt_nextId_of_mem live
            have m₂ : (i, tag) ∈ (lamOutput g p n).nodes := contract_retains_node live hp hn
            have w₂ : (lamOutput g p n).HasWire z (.port i slot) :=
              lam_move reg cut w transport (lam_unchanged hp hn slot)
            have hFuelEq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
            rw [hFuelEq]
            refine stack_surviving_dispatch reg after w w₂ live m₂ (hKeySurv i tag hiLt hp hn) hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro sNext hTag hCase h
              have hle : sNext ≤ tag.aux.length := by
                rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
              exact rawStackRead_mono
                (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i sNext) (.port i sNext) v
                  hSplit ⟨tag, live, hle⟩ (lam_unchanged hp hn sNext) h) (by omega)
            · intro hTag _ body hBody; subst hTag
              exact rawStackRead_mono
                (ih k (Nat.lt_succ_self k) ((i, st) :: env₁) ((i, st) :: env₂) st
                  (.port i 2) (.port i 2) body (envSplit_cons_other hiLt hp hSplit)
                  ⟨.lam, live, by decide⟩ (lam_unchanged hp hn 2) hBody) (by omega)
            · intro _ _; exact (stackPositions_envSplit_other useStack hp hiLt hSplit).symm
            · intro hTag _ fn arg hFn hArg; subst hTag
              exact ⟨rawStackRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i 0) (.port i 0) fn
                       hSplit ⟨.app, live, by decide⟩ (lam_unchanged hp hn 0) hFn) (by omega),
                     rawStackRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i 1) (.port i 1) arg
                       hSplit ⟨.app, live, by decide⟩ (lam_unchanged hp hn 1) hArg) (by omega)⟩
            · intro hTag _ fn arg hFn hArg; subst hTag
              exact ⟨rawStackRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i 2) (.port i 2) fn
                       hSplit ⟨.lapp, live, by decide⟩ (lam_unchanged hp hn 2) hFn) (by omega),
                     rawStackRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i 1) (.port i 1) arg
                       hSplit ⟨.lapp, live, by decide⟩ (lam_unchanged hp hn 1) hArg) (by omega)⟩
            · intro hTag b _ h; subst hTag
              exact rawStackRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _ (.port i 0) (.port i 0) v
                hSplit ⟨.dupNeg, live, by decide⟩ (lam_unchanged hp hn 0) h) (by omega)
            · intro hTag _ b tl hTop h; subst hTag
              exact ⟨tl, hTop, rawStackRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _
                (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) v
                hSplit ⟨.dupPos, live, by cases b <;> decide⟩ (lam_unchanged hp hn _) h) (by omega)⟩

/-- **Step-Level Unconditional Stack-Indexed `LAM × DUP-` (`step_stack_lambdaCopy`)**:
    Whenever `useStack f.positiveId = true`, ANY `LAM × DUP-` step (including self-nested and
    shared-key copies!) preserves `stackReadWith`, updating `useStack` via `splitUseStack`. -/
theorem step_stack_lambdaCopy {useStack : Nat → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hAct : f.action = lambdaCopy)
    (hUseP : useStack f.positiveId = true)
    (input : stackReadWith useStack r v) :
    stackReadWith (splitUseStack useStack r.net.nextId) s v := by
  have hWf := reference_compiled_wellFormed ct pre
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupPos = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (lam_native_patch false) (by decide)
  have hK3 : labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (lam_native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lam_native_patch] at rule; cases rule
    obtain ⟨fuel, hit⟩ := input
    exact ⟨2 * fuel, stack_lambdaCopy_rawStackRead hWf cut (labelKey r) _ hUseP hSurv hK2 hK3
      fuel [] [] [] (.pin 0) (.pin 0) v envSplit_nil rfl rfl hit⟩

/-! ### 2.2 Scoped-Corridor (Shared-Key) `LAM × DUP-` Generalized to Arbitrary Ambient `useStack` -/

/-- Track 27D/28I vacuous `LAM × DUP-` check (binder directly wired to `.eraNeg`). -/
def isVacuousLambdaCopy (f : Frame) : Bool :=
  f.action == lambdaCopy &&
  match Readback.mate f.before (.port f.positiveId 1) with
  | some (.port e 0) => Readback.label f.before e == some .eraNeg
  | _ => false

/-- Track 28I identity `LAM × DUP-` check (`λx. x`). -/
def isIdentityLambdaCopy (f : Frame) : Bool :=
  f.action == lambdaCopy &&
  (f.before.wires.contains (.port f.positiveId 1, .port f.positiveId 2) ||
   f.before.wires.contains (.port f.positiveId 2, .port f.positiveId 1))

/-- Track 28I unique-key `LAM × DUP-` check. -/
def isUniqueKeyLambdaCopy (r : RefState) (f : Frame) : Bool :=
  f.action == lambdaCopy &&
  let k := labelKey r f.negativeId .dupNeg
  r.net.nodes.all fun (i, tag) =>
    i == f.negativeId || !nativeFan tag || labelKey r i tag != k

/-- Seed escaped endpoints for all OTHER resident fans carrying `n`'s exact `ForkKey`. -/
def escapedSeeds (r : RefState) (n : Nat) : List Endpoint :=
  let k := labelKey r n .dupNeg
  r.net.nodes.flatMap fun (i, tag) =>
    if i == n then []
    else if tag == .dupNeg && labelKey r i .dupNeg == k then [.port i 0]
    else if tag == .dupPos && labelKey r i .dupPos == k then [.port i 1, .port i 2]
    else []

/-- Track 29H executable scoped-corridor (shared-key) `LAM × DUP-` checker. -/
def isScopedKeyLambdaCopy (r : RefState) (f : Frame) : Bool :=
  if f.action == lambdaCopy then
    let p := f.positiveId
    let n := f.negativeId
    let seeds := escapedSeeds r n
    let esc := expandOut r.net p n (3 * r.net.nodes.length + 2) seeds
    seeds.all (esc.contains ·) &&
    esc.all (fun e => (readStepEndpoints r.net p n e).all (esc.contains ·)) &&
    esc.all (fun e => Readback.mate r.net e != some (.port p 1))
  else false

theorem isScopedKeyLambdaCopy_of_unique {r : RefState} {f : Frame}
    (h : isUniqueKeyLambdaCopy r f = true) : isScopedKeyLambdaCopy r f = true := by
  unfold isUniqueKeyLambdaCopy at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨hAct, hAll⟩
  have hSeedsEmpty : escapedSeeds r f.negativeId = [] := by
    unfold escapedSeeds
    refine List.flatMap_eq_nil_iff.mpr fun ⟨i, tag⟩ hmem => ?_
    have h0 := hAll (i, tag) hmem
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at h0
    by_cases hin : i = f.negativeId
    · simp [hin]
    · rcases h0 with (hin' | hNotFan) | hKeyNe
      · exact (hin hin').elim
      · have hNe1 : tag ≠ .dupNeg := fun eq => by subst eq; simp [nativeFan] at hNotFan
        have hNe2 : tag ≠ .dupPos := fun eq => by subst eq; simp [nativeFan] at hNotFan
        simp [hin, hNe1, hNe2]
      · simp [hin]; cases tag <;> simp_all
  have hExpEmpty : ∀ m, expandOut r.net f.positiveId f.negativeId m [] = [] := by
    intro m; cases m <;> rfl
  unfold isScopedKeyLambdaCopy
  simp [hAct, hSeedsEmpty, hExpEmpty]

private def ScopedStackCopyInv [DecidableEq K] (useStack : Nat → Bool) (bound p : Nat) (kN : K)
    (Out : Endpoint → Prop) (e : Endpoint)
    (env₁ env₂ : List (Nat × FanStack K)) (st : FanStack K) : Prop :=
  (∀ m, m ≠ p → m < bound → ∀ s0, stackPositions useStack env₂ m s0 = stackPositions useStack env₁ m s0) ∧
  (∀ s0, stackPositions useStack env₁ p s0 = [] →
    stackPositions useStack env₂ bound s0 = [] ∧ stackPositions useStack env₂ (bound + 1) s0 = []) ∧
  (¬ Out e → ∀ idx, stackPositions useStack env₁ p st = [idx] →
    ∃ b : Bool, stackPositions useStack env₂ (bound + b.toNat) st = [idx] ∧ ∃ tail, lGet st kN = b :: tail)

private theorem scopedStackCopyInv_weaken [DecidableEq K] {useStack : Nat → Bool}
    {bound p : Nat} {kN : K} {Out : Endpoint → Prop}
    {e c : Endpoint} {env₁ env₂ : List (Nat × FanStack K)} {st st' : FanStack K}
    (hUp : useStack p = false) (hUb0 : useStack bound = false) (hUb1 : useStack (bound + 1) = false)
    (hInv : ScopedStackCopyInv useStack bound p kN Out e env₁ env₂ st)
    (hSt : lGet st' kN = lGet st kN) (hClosed : Out e → Out c) :
    ScopedStackCopyInv useStack bound p kN Out c env₁ env₂ st' := by
  have hPosConst : ∀ m (l : List (Nat × FanStack K)) s1 s2, useStack m = false →
      stackPositions useStack l m s1 = stackPositions useStack l m s2 := fun m l _ _ h => by
    simp [stackPositions, h]
  rcases hInv with ⟨hO, hN, hS⟩
  refine ⟨hO, hN, fun hNotOut idx hIdx => ?_⟩
  rw [hPosConst p env₁ st' st hUp] at hIdx
  obtain ⟨b, hb, tail, hst⟩ := hS (fun he => hNotOut (hClosed he)) idx hIdx
  have hUb : useStack (bound + b.toNat) = false := by cases b <;> simpa using ‹_›
  refine ⟨b, ?_, tail, hSt.trans hst⟩
  rw [hPosConst _ env₂ st' st hUb]; exact hb

private theorem scopedStackCopyInv_escape [DecidableEq K] {useStack : Nat → Bool}
    {bound p : Nat} {kN : K} {Out : Endpoint → Prop}
    {e c : Endpoint} {env₁ env₂ : List (Nat × FanStack K)} {st st' : FanStack K}
    (hInv : ScopedStackCopyInv useStack bound p kN Out e env₁ env₂ st) (hOut : Out c) :
    ScopedStackCopyInv useStack bound p kN Out c env₁ env₂ st' :=
  ⟨hInv.1, hInv.2.1, fun hNot => (hNot hOut).elim⟩

private theorem scopedStackCopyInv_push_other [DecidableEq K] {useStack : Nat → Bool}
    {bound p j : Nat} {kN : K} {Out : Endpoint → Prop}
    {e c : Endpoint} {env₁ env₂ : List (Nat × FanStack K)} {st : FanStack K}
    (hInv : ScopedStackCopyInv useStack bound p kN Out e env₁ env₂ st)
    (hjp : j ≠ p) (hjlt : j < bound) (hClosed : Out e → Out c) :
    ScopedStackCopyInv useStack bound p kN Out c ((j, st) :: env₁) ((j, st) :: env₂) st := by
  rcases hInv with ⟨hOther, hNil, hOne⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m hmp hmlt s0
    by_cases hjm : j = m
    · subst hjm; exact stackPositions_cons_congr useStack j st s0 (hOther j hjp hjlt s0)
    · rw [stackPositions_cons_ne useStack hjm, stackPositions_cons_ne useStack hjm, hOther m hmp hmlt s0]
  · intro s0 hEmpty
    rw [stackPositions_cons_ne useStack hjp] at hEmpty
    have hE1 : stackPositions useStack env₁ p s0 = [] := by
      cases hp : stackPositions useStack env₁ p s0 with | nil => rfl | cons _ _ => simp [hp] at hEmpty
    have ⟨h0, h1⟩ := hNil s0 hE1
    have hne0 : j ≠ bound := by omega
    have hne1 : j ≠ bound + 1 := by omega
    rw [stackPositions_cons_ne useStack hne0, stackPositions_cons_ne useStack hne1, h0, h1]; exact ⟨rfl, rfl⟩
  · intro hNotOut idx hSingle
    rw [stackPositions_cons_ne useStack hjp] at hSingle
    cases hp : stackPositions useStack env₁ p st with
    | nil => simp [hp] at hSingle
    | cons idx0 tl =>
      cases tl with
      | cons _ _ => simp [hp] at hSingle
      | nil =>
        simp only [hp, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hSingle
        obtain ⟨b, hPosB, tail, hSt⟩ := hOne (fun he => hNotOut (hClosed he)) idx0 hp
        have hneb : j ≠ bound + b.toNat := by omega
        refine ⟨b, ?_, tail, hSt⟩
        rw [stackPositions_cons_ne useStack hneb, hPosB]; simp [hSingle]

private theorem scopedStackCopyInv_push_copy [DecidableEq K] {useStack : Nat → Bool}
    {bound p : Nat} {kN : K} {Out : Endpoint → Prop}
    {e c : Endpoint} (b : Bool)
    {env₁ env₂ : List (Nat × FanStack K)} {st : FanStack K}
    (hUp : useStack p = false) (hUb0 : useStack bound = false) (hUb1 : useStack (bound + 1) = false)
    (hInv : ScopedStackCopyInv useStack bound p kN Out e env₁ env₂ st) :
    ScopedStackCopyInv useStack bound p kN Out c
      ((p, lPush kN b st) :: env₁) ((bound + b.toNat, st) :: env₂) (lPush kN b st) := by
  have hPosConst : ∀ m (l : List (Nat × FanStack K)) s1 s2, useStack m = false →
      stackPositions useStack l m s1 = stackPositions useStack l m s2 := fun m l _ _ h => by
    simp [stackPositions, h]
  rcases hInv with ⟨hOther, hNil, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m hmp hmlt s0
    have hne1 : p ≠ m := hmp.symm
    have hne2 : bound + b.toNat ≠ m := by omega
    rw [stackPositions_cons_ne useStack hne2, stackPositions_cons_ne useStack hne1, hOther m hmp hmlt s0]
  · intro s0 hEmpty
    rw [stackPositions_cons_eq_false useStack hUp] at hEmpty; cases hEmpty
  · intro _ idx hSingle
    rw [stackPositions_cons_eq_false useStack hUp] at hSingle
    cases hp : stackPositions useStack env₁ p (lPush kN b st) with
    | cons _ _ => simp [hp] at hSingle
    | nil =>
      simp only [hp, List.map_nil, List.cons.injEq, and_true] at hSingle
      have ⟨h0, h1⟩ := hNil (lPush kN b st) hp
      have hUb : useStack (bound + b.toNat) = false := by cases b <;> simpa using ‹_›
      refine ⟨b, ?_, lGet st kN, by rw [lGet_lPush, if_pos rfl]⟩
      rw [stackPositions_cons_eq_false useStack hUb]
      cases b
      · simp only [Bool.toNat_false, Nat.add_zero]; rw [h0, ← hSingle]; rfl
      · simp only [Bool.toNat_true]; rw [h1, ← hSingle]; rfl

theorem scopedKey_lambdaCopy_rawStackRead [DecidableEq K] {useStack : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hUp : useStack p = false)
    (hUb0 : useStack g.nextId = false) (hUb1 : useStack (g.nextId + 1) = false)
    (Out : Endpoint → Prop)
    (hOutDupNeg : ∀ i, i ≠ n → (i, .dupNeg) ∈ g.nodes → keyFn₁ i .dupNeg = keyFn₁ n .dupNeg →
      Out (.port i 0))
    (hOutDupPos : ∀ i, (i, .dupPos) ∈ g.nodes → keyFn₁ i .dupPos = keyFn₁ n .dupNeg →
      Out (.port i 1) ∧ Out (.port i 2))
    (hOutClosed : ∀ e c i slot tag, g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n → Out e →
      ((tag = .lam ∧ slot = 0 ∧ c = .port i 2) ∨
       (tag = .app ∧ slot = 2 ∧ (c = .port i 0 ∨ c = .port i 1)) ∨
       (tag = .lapp ∧ slot = 0 ∧ (c = .port i 2 ∨ c = .port i 1)) ∨
       ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) ∧ ((slot = 0 ∧ c = .port i 1) ∨ (slot = 1 ∧ c = .port i 0))) ∨
       (tag = .dupNeg ∧ (slot = 1 ∨ slot = 2) ∧ c = .port i 0) ∨
       (tag = .dupPos ∧ slot = 0 ∧ (c = .port i 1 ∨ c = .port i 2))) →
      Out c)
    (hOutNoBinder : ∀ e, Out e → ¬ g.HasWire e (.port p 1))
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (hKey2 : keyFn₂ (g.nextId + 2) .dupPos = keyFn₁ n .dupNeg)
    (hKey3 : keyFn₂ (g.nextId + 3) .dupNeg = keyFn₁ n .dupNeg)
    (fuel : Nat) (env₁ env₂ : List (Nat × FanStack K)) (st : FanStack K)
    (e z : Endpoint) (v : Term)
    (hInv : ScopedStackCopyInv useStack g.nextId p (keyFn₁ n .dupNeg) Out e env₁ env₂ st)
    (valid : RawSocket g e) (transport : lamRouted g p n e = some z)
    (hit : rawStackRead useStack g keyFn₁ fuel env₁ st e = some v) :
    rawStackRead useStack (lamOutput g p n) keyFn₂ (2 * fuel) env₂ st z = some v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed
    (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (lam_native_patch false)))
  let bd := g.nextId
  induction fuel using Nat.strongRecOn generalizing env₁ env₂ st e z v with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases hp : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, lamRouted, route, Ne.symm cut.1] at transport
          obtain ⟨c, rfl⟩ := aux_of reg cut.2.1 w nz
          cases c with
          | true =>
            rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
            simp [classify] at hit
          | false =>
            rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
            simp only [classify, Bool.toNat_false, Nat.zero_add] at hit
            cases hPos : stackPositions useStack env₁ p st with
            | nil => simp [hPos] at hit
            | cons idx rest =>
              cases rest with
              | cons _ _ => simp [hPos] at hit
              | nil =>
                rw [hPos] at hit; dsimp only at hit; cases hit
                have hNotOut : ¬ Out e := fun ho => hOutNoBinder e ho w
                obtain ⟨b, hPosB, tail, hStK⟩ := hInv.2.2 hNotOut idx hPos
                have wNew1 : (lamOutput g p n).HasWire z (.port (bd + 2) 0) :=
                  lam_move reg cut w transport lam_binder_route
                have hMove1 : stackMove (lamOutput g p n) keyFn₂ z st =
                    (.follow (.port (bd + 2) (b.toNat + 1)), lSet st (keyFn₁ n .dupNeg) tail) := by
                  rw [stackMove_of_wire after keyFn₂ wNew1 (lam_binder_front_node g p n) st]
                  simp only [beq_self_eq_true, ↓reduceIte, bd, hKey2, lPop, hStK]
                  cases b <;> rfl
                have hMove2 : stackMove (lamOutput g p n) keyFn₂
                    (.port (bd + 2) (b.toNat + 1)) (lSet st (keyFn₁ n .dupNeg) tail) =
                    (.binder (bd + b.toNat), lSet st (keyFn₁ n .dupNeg) tail) := by
                  rw [stackMove_of_wire after keyFn₂ (lam_binder_grid_wire reg cut b).symm (lam_copy_node g p n b)]
                  rfl
                have hFuelEq : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
                rw [hFuelEq, rawStackRead_succ, hMove1]; dsimp only
                rw [rawStackRead_succ, hMove2]; dsimp only
                have hUb : useStack (bd + b.toNat) = false := by cases b <;> simpa [bd] using ‹_›
                have hPosEq : stackPositions useStack env₂ (bd + b.toNat) (lSet st (keyFn₁ n .dupNeg) tail) =
                    stackPositions useStack env₂ (bd + b.toNat) st := by
                  simp [stackPositions, hUb]
                rw [hPosEq, hPosB]
        · by_cases hn : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, lamRouted, route] at transport
            obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
            have hOld1 : stackMove g keyFn₁ e st = (.follow (.port n 0), lPush (keyFn₁ n .dupNeg) b st) := by
              rw [stackMove_of_wire reg keyFn₁ w cut.2.2.1 st]; cases b <;> rfl
            rw [rawStackRead_succ, hOld1] at hit; dsimp only at hit
            cases k with
            | zero => cases hit
            | succ k1 =>
              rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1 _] at hit
              simp only [classify] at hit
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have wNew1 : (lamOutput g p n).HasWire z (.port (bd + b.toNat) 0) :=
                lam_move reg cut w transport (lam_arm_route cut.1 b)
              have hMove1 : stackMove (lamOutput g p n) keyFn₂ z st = (.abstraction (bd + b.toNat), st) := by
                rw [stackMove_of_wire after keyFn₂ wNew1 (lam_copy_node g p n b) st]; rfl
              have hMove2 : stackMove (lamOutput g p n) keyFn₂ (.port (bd + b.toNat) 2) st =
                  (.follow (.port (bd + 3) 0), lPush (keyFn₁ n .dupNeg) b st) := by
                rw [stackMove_of_wire after keyFn₂ (lam_body_grid_wire reg cut b) (lam_body_front_node g p n) st]
                cases b <;> simp [bd, hKey3]
              have hFuelEq : 2 * (k1 + 1 + 1) = (2 * k1 + 2) + 1 + 1 := by omega
              rw [hFuelEq, rawStackRead_succ, hMove1]; dsimp only
              have hBody' : rawStackRead useStack (lamOutput g p n) keyFn₂ (2 * k1 + 2 + 1)
                  ((bd + b.toNat, st) :: env₂) st (.port (bd + b.toNat) 2) = some body := by
                rw [rawStackRead_succ, hMove2]; dsimp only
                exact rawStackRead_mono
                  (ih k1 (by omega) ((p, lPush (keyFn₁ n .dupNeg) b st) :: env₁)
                    ((bd + b.toNat, st) :: env₂) (lPush (keyFn₁ n .dupNeg) b st)
                    (.port p 2) (.port (bd + 3) 0) body
                    (scopedStackCopyInv_push_copy b hUp hUb0 hUb1 hInv)
                    ⟨.lam, cut.2.1, by decide⟩ lam_body_route hBody)
                  (by omega : 2 * k1 ≤ 2 * k1 + 2)
              rw [hBody']; rfl
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hiLt : i < bd := g.lt_nextId_of_mem live
            have m₂ : (i, tag) ∈ (lamOutput g p n).nodes := contract_retains_node live hp hn
            have w₂ : (lamOutput g p n).HasWire z (.port i slot) :=
              lam_move reg cut w transport (lam_unchanged hp hn slot)
            have hFuelEq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
            rw [hFuelEq]
            refine stack_surviving_dispatch reg after w w₂ live m₂ (hKeySurv i tag hiLt hp hn) hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · intro sNext hTag hCase h
              have hle : sNext ≤ tag.aux.length := by
                rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
              have hCl : Out e → Out (.port i sNext) := fun ho =>
                hOutClosed e (.port i sNext) i slot tag w live hp hn ho (.inr (.inr (.inr (.inl ⟨hTag, hCase.elim (fun ⟨h1, h2⟩ => .inl ⟨h1, h2 ▸ rfl⟩) (fun ⟨h1, h2⟩ => .inr ⟨h1, h2 ▸ rfl⟩)⟩))))
              exact rawStackRead_mono
                (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i sNext) (.port i sNext) v
                  (scopedStackCopyInv_weaken hUp hUb0 hUb1 hInv rfl hCl)
                  ⟨tag, live, hle⟩ (lam_unchanged hp hn sNext) h) (by omega)
            · intro hTag hSlot body hBody; subst hTag
              have hCl : Out e → Out (.port i 2) := fun ho =>
                hOutClosed e (.port i 2) i slot .lam w live hp hn ho (.inl ⟨rfl, hSlot, rfl⟩)
              exact rawStackRead_mono
                (ih k (Nat.lt_succ_self k) ((i, st) :: env₁) ((i, st) :: env₂) st
                  (.port i 2) (.port i 2) body
                  (scopedStackCopyInv_push_other hInv hp hiLt hCl)
                  ⟨.lam, live, by decide⟩ (lam_unchanged hp hn 2) hBody) (by omega)
            · intro _ _; exact (hInv.1 i hp hiLt st).symm
            · intro hTag hSlot fn arg hFn hArg; subst hTag
              have hCl0 : Out e → Out (.port i 0) := fun ho =>
                hOutClosed e (.port i 0) i slot .app w live hp hn ho (.inr (.inl ⟨rfl, hSlot, .inl rfl⟩))
              have hCl1 : Out e → Out (.port i 1) := fun ho =>
                hOutClosed e (.port i 1) i slot .app w live hp hn ho (.inr (.inl ⟨rfl, hSlot, .inr rfl⟩))
              exact ⟨rawStackRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i 0) (.port i 0) fn
                       (scopedStackCopyInv_weaken hUp hUb0 hUb1 hInv rfl hCl0)
                       ⟨.app, live, by decide⟩ (lam_unchanged hp hn 0) hFn) (by omega),
                     rawStackRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i 1) (.port i 1) arg
                       (scopedStackCopyInv_weaken hUp hUb0 hUb1 hInv rfl hCl1)
                       ⟨.app, live, by decide⟩ (lam_unchanged hp hn 1) hArg) (by omega)⟩
            · intro hTag hSlot fn arg hFn hArg; subst hTag
              have hCl2 : Out e → Out (.port i 2) := fun ho =>
                hOutClosed e (.port i 2) i slot .lapp w live hp hn ho (.inr (.inr (.inl ⟨rfl, hSlot, .inl rfl⟩)))
              have hCl1 : Out e → Out (.port i 1) := fun ho =>
                hOutClosed e (.port i 1) i slot .lapp w live hp hn ho (.inr (.inr (.inl ⟨rfl, hSlot, .inr rfl⟩)))
              exact ⟨rawStackRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i 2) (.port i 2) fn
                       (scopedStackCopyInv_weaken hUp hUb0 hUb1 hInv rfl hCl2)
                       ⟨.lapp, live, by decide⟩ (lam_unchanged hp hn 2) hFn) (by omega),
                     rawStackRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i 1) (.port i 1) arg
                       (scopedStackCopyInv_weaken hUp hUb0 hUb1 hInv rfl hCl1)
                       ⟨.lapp, live, by decide⟩ (lam_unchanged hp hn 1) hArg) (by omega)⟩
            · intro hTag b hSlot h; subst hTag
              have hInv' : ScopedStackCopyInv useStack bd p (keyFn₁ n .dupNeg) Out (.port i 0) env₁ env₂
                  (lPush (keyFn₁ i .dupNeg) b st) := by
                by_cases hKeq : keyFn₁ i .dupNeg = keyFn₁ n .dupNeg
                · exact scopedStackCopyInv_escape hInv (hOutDupNeg i hn live hKeq)
                · have hCl : Out e → Out (.port i 0) := fun ho =>
                    hOutClosed e (.port i 0) i slot .dupNeg w live hp hn ho
                      (.inr (.inr (.inr (.inr (.inl ⟨rfl, by cases b <;> simp [hSlot], rfl⟩)))))
                  exact scopedStackCopyInv_weaken hUp hUb0 hUb1 hInv (by rw [lGet_lPush, if_neg (Ne.symm hKeq)]) hCl
              exact rawStackRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _ (.port i 0) (.port i 0) v
                hInv' ⟨.dupNeg, live, by decide⟩ (lam_unchanged hp hn 0) h) (by omega)
            · intro hTag hSlot b tl hTop h; subst hTag
              have hInv' : ScopedStackCopyInv useStack bd p (keyFn₁ n .dupNeg) Out
                  (.port i (if b then 2 else 1)) env₁ env₂ (lSet st (keyFn₁ i .dupPos) tl) := by
                by_cases hKeq : keyFn₁ i .dupPos = keyFn₁ n .dupNeg
                · have hOuts := hOutDupPos i live hKeq
                  cases b
                  · exact scopedStackCopyInv_escape hInv hOuts.1
                  · exact scopedStackCopyInv_escape hInv hOuts.2
                · have hCl : Out e → Out (.port i (if b then 2 else 1)) := fun ho =>
                    hOutClosed e (.port i (if b then 2 else 1)) i slot .dupPos w live hp hn ho
                      (.inr (.inr (.inr (.inr (.inr ⟨rfl, hSlot, by cases b <;> simp⟩)))))
                  exact scopedStackCopyInv_weaken hUp hUb0 hUb1 hInv (by rw [lGet_lSet, if_neg (Ne.symm hKeq)]) hCl
              exact ⟨tl, hTop, rawStackRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _
                (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) v
                hInv' ⟨.dupPos, live, by cases b <;> decide⟩ (lam_unchanged hp hn _) h) (by omega)⟩

theorem step_scopedKey_lambdaCopy_stackRead {useStack : Nat → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (scB : isScopedKeyLambdaCopy r f = true)
    (hUp : useStack f.positiveId = false)
    (hUb0 : useStack r.net.nextId = false) (hUb1 : useStack (r.net.nextId + 1) = false)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  unfold isScopedKeyLambdaCopy at scB
  split at scB
  · next hActB =>
    have hAct : f.action = lambdaCopy := beq_iff_eq.mp hActB
    simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at scB
    rcases scB with ⟨⟨hSeeds, hClosed⟩, hNoBind⟩
    have hWf := reference_compiled_wellFormed ct pre
    have reg := Regular.of_wellFormed hWf
    have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
        labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
    have hK2 : labelKey s (r.net.nextId + 2) .dupPos = labelKey r f.negativeId .dupNeg :=
      labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
        (congrArg Action.negative hAct) rfl (lam_native_patch false) (by decide)
    have hK3 : labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg :=
      labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
        (congrArg Action.negative hAct) rfl (lam_native_patch false) (by decide)
    cases fire with
    | @fire p n a b rhs cut rule =>
      have ha : a = .lam := congrArg Action.positive hAct
      have hb : b = .dupNeg := congrArg Action.negative hAct
      subst ha; subst hb
      rw [lam_native_patch] at rule; cases rule
      dsimp only [frameOf] at hSeeds hClosed hNoBind hUp
      let esc := expandOut r.net p n (3 * r.net.nodes.length + 2) (escapedSeeds r n)
      let Out : Endpoint → Prop := fun e => esc.contains e = true
      have hOutDN : ∀ i, i ≠ n → (i, .dupNeg) ∈ r.net.nodes →
          labelKey r i .dupNeg = labelKey r n .dupNeg → Out (.port i 0) := by
        intro i hin hmem hKeq
        apply hSeeds (.port i 0)
        unfold escapedSeeds
        refine List.mem_flatMap.mpr ⟨(i, .dupNeg), hmem, ?_⟩
        simp [beq_eq_false_iff_ne.mpr hin, hKeq]
      have hOutDP : ∀ i, (i, .dupPos) ∈ r.net.nodes →
          labelKey r i .dupPos = labelKey r n .dupNeg → Out (.port i 1) ∧ Out (.port i 2) := by
        intro i hmem hKeq
        have hin : i ≠ n := fun eq => by
          subst eq; have := tag_eq_of_mem reg hmem cut.2.2.1; cases this
        constructor
        · apply hSeeds (.port i 1)
          unfold escapedSeeds
          refine List.mem_flatMap.mpr ⟨(i, .dupPos), hmem, ?_⟩
          simp [beq_eq_false_iff_ne.mpr hin, hKeq]
        · apply hSeeds (.port i 2)
          unfold escapedSeeds
          refine List.mem_flatMap.mpr ⟨(i, .dupPos), hmem, ?_⟩
          simp [beq_eq_false_iff_ne.mpr hin, hKeq]
      have hOutCl : ∀ e c i slot tag, r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes →
          i ≠ p → i ≠ n → Out e →
          ((tag = .lam ∧ slot = 0 ∧ c = .port i 2) ∨
           (tag = .app ∧ slot = 2 ∧ (c = .port i 0 ∨ c = .port i 1)) ∨
           (tag = .lapp ∧ slot = 0 ∧ (c = .port i 2 ∨ c = .port i 1)) ∨
           ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) ∧
             ((slot = 0 ∧ c = .port i 1) ∨ (slot = 1 ∧ c = .port i 0))) ∨
           (tag = .dupNeg ∧ (slot = 1 ∨ slot = 2) ∧ c = .port i 0) ∨
           (tag = .dupPos ∧ slot = 0 ∧ (c = .port i 1 ∨ c = .port i 2))) → Out c := by
        intro e c i slot tag hw hlive hneP hneN hOutE hStep
        have hMemEsc : e ∈ esc := List.contains_iff_mem.mp hOutE
        apply hClosed e hMemEsc c
        unfold readStepEndpoints
        rw [ReadbackSockets.mate_of_wire reg hw]
        dsimp only
        rw [ReadbackSockets.label_of_mem reg hlive]
        simp only [beq_eq_false_iff_ne.mpr hneP, beq_eq_false_iff_ne.mpr hneN, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        rcases hStep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ |
          ⟨rfl | rfl | rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ <;>
          simp
      have hOutNB : ∀ e, Out e → ¬ r.net.HasWire e (.port p 1) := by
        intro e hOutE hw
        have hMemEsc : e ∈ esc := List.contains_iff_mem.mp hOutE
        exact hNoBind e hMemEsc (ReadbackSockets.mate_of_wire reg hw)
      obtain ⟨fuel, hit⟩ := input
      exact ⟨2 * fuel, scopedKey_lambdaCopy_rawStackRead hWf cut (labelKey r) _
        hUp hUb0 hUb1 Out hOutDN hOutDP hOutCl hOutNB hSurv hK2 hK3
        fuel [] [] [] (.pin 0) (.pin 0) v
        ⟨fun _ _ _ _ => rfl,
         fun _ _ => ⟨stackPositions_nil_of_forall_ne useStack (fun _ h => nomatch h),
                     stackPositions_nil_of_forall_ne useStack (fun _ h => nomatch h)⟩,
         fun _ _ h => by simp [stackPositions, hUp, positions] at h⟩
        rfl rfl hit⟩
  · cases scB

/-! ### 2.3 Identity & Vacuous `LAM × DUP-` (Stack-Indexed + `ReadsRoot`) -/

/-- Identity `LAM × DUP-` (`λx. x`) preserves `stackReadWith useStack` at fuel `2 * fuel`
    for **arbitrary `useStack : Nat → Bool`** (keeping `useStack` unchanged!). -/
theorem step_identity_lambdaCopy_stackRead {useStack : Nat → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (idB : isIdentityLambdaCopy f = true)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  have hWf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed hWf
  have after := Regular.of_wellFormed (fire.wellFormed hWf)
  unfold isIdentityLambdaCopy at idB
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at idB
  rcases idB with ⟨hAct, hWire⟩
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupPos = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (lam_native_patch false) (by decide)
  have hK3 : labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (lam_native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lam_native_patch] at rule; cases rule
    have hIdW : r.net.HasWire (.port p 1) (.port p 2) :=
      hWire.elim (fun m => .inl m) (fun m => .inr m)
    let bd := r.net.nextId
    let kf1 := labelKey r
    let kf2 := labelKey ⟨lamOutput r.net p n, frameOf o r p n .lam .dupNeg :: r.past⟩
    obtain ⟨fuel, hit⟩ := input
    refine ⟨2 * fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env₁ env₂ : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        (∀ m, m ≠ p → m < bd → ∀ s0, stackPositions useStack env₂ m s0 = stackPositions useStack env₁ m s0) →
        (∀ x ∈ env₂, x.1 < bd) →
        RawSocket r.net e → e ≠ .port p 2 → lamRouted r.net p n e = some z →
        rawStackRead useStack r.net kf1 k env₁ st e = some u →
        rawStackRead useStack (lamOutput r.net p n) kf2 (2 * k) env₂ st z = some u from
      hGen fuel [] [] [] (.pin 0) (.pin 0) v (fun _ _ _ _ => rfl) (fun _ h => nomatch h) rfl (by intro eq; cases eq) rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env₁ env₂ st e z u hEnv hBnd valid hNotBody transport hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected hWf valid
        cases target with
        | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, lamRouted, route, Ne.symm cut.1] at transport
            obtain ⟨c, rfl⟩ := aux_of reg cut.2.1 w nz
            cases c with
            | false =>
              exact (hNotBody (other_unique reg w.symm hIdW)).elim
            | true =>
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
              simp [classify] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, lamRouted, route] at transport
              obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
              have hOld1 : stackMove r.net kf1 e st = (.follow (.port n 0), lPush (kf1 n .dupNeg) b st) := by
                rw [stackMove_of_wire reg kf1 w cut.2.2.1 st]; cases b <;> rfl
              rw [rawStackRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 _] at hit
                simp only [classify] at hit
                obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                cases k1 with
                | zero => cases hBody
                | succ k2 =>
                  rw [rawStackRead_succ, stackMove_of_wire reg kf1 hIdW.symm cut.2.1 _] at hBody
                  simp only [classify, stackPositions_cons_eq_same] at hBody
                  cases hPos : stackPositions useStack env₁ p (lPush (kf1 n .dupNeg) b st) with
                  | cons _ _ => simp [hPos] at hBody
                  | nil =>
                    simp only [hPos, List.map_nil, Option.some.injEq] at hBody
                    subst hBody
                    have wNew1 : (lamOutput r.net p n).HasWire z (.port (bd + b.toNat) 0) :=
                      lam_move reg cut w transport (lam_arm_route cut.1 b)
                    have wNewId : (lamOutput r.net p n).HasWire (.port (bd + 3) 0) (.port (bd + 2) 0) :=
                      lam_move reg cut hIdW.symm lam_body_route lam_binder_route
                    have hN1 : stackMove (lamOutput r.net p n) kf2 z st = (.abstraction (bd + b.toNat), st) := by
                      rw [stackMove_of_wire after kf2 wNew1 (lam_copy_node r.net p n b) st]; rfl
                    have hN2 : stackMove (lamOutput r.net p n) kf2 (.port (bd + b.toNat) 2) st =
                        (.follow (.port (bd + 3) 0), lPush (kf1 n .dupNeg) b st) := by
                      rw [stackMove_of_wire after kf2 (lam_body_grid_wire reg cut b) (lam_body_front_node r.net p n) st]
                      have hK3' : kf2 (bd + 3) .dupNeg = kf1 n .dupNeg := hK3
                      cases b <;> simp [bd, hK3']
                    let st' := lSet (lPush (kf1 n .dupNeg) b st) (kf1 n .dupNeg) (lGet st (kf1 n .dupNeg))
                    have hN3 : stackMove (lamOutput r.net p n) kf2 (.port (bd + 3) 0) (lPush (kf1 n .dupNeg) b st) =
                        (.follow (.port (bd + 2) (b.toNat + 1)), st') := by
                      rw [stackMove_of_wire after kf2 wNewId (lam_binder_front_node r.net p n)]
                      have hK2' : kf2 (bd + 2) .dupPos = kf1 n .dupNeg := hK2
                      simp only [beq_self_eq_true, ↓reduceIte, hK2', lPop, lGet_lPush, ↓reduceIte, st']
                      cases b <;> rfl
                    have hN4 : stackMove (lamOutput r.net p n) kf2 (.port (bd + 2) (b.toNat + 1)) st' =
                        (.binder (bd + b.toNat), st') := by
                      rw [stackMove_of_wire after kf2 (lam_binder_grid_wire reg cut b).symm (lam_copy_node r.net p n b) st']
                      rfl
                    have hStEq : stackEq st' st = true := by
                      rw [stackEq_iff]; intro l; simp only [st', lGet_lSet, lGet_lPush]
                      by_cases hlk : l = kf1 n .dupNeg <;> simp [hlk]
                    have hNil : stackPositions useStack env₂ (bd + b.toNat) st' = [] :=
                      stackPositions_nil_of_forall_ne useStack (fun x hx => by have := hBnd x hx; omega)
                    have hFuelEq : 2 * (k2 + 1 + 1 + 1) = (2 * k2 + 2) + 1 + 1 + 1 + 1 := by omega
                    rw [hFuelEq, rawStackRead_succ, hN1]; dsimp only
                    rw [rawStackRead_succ, hN2]; dsimp only
                    rw [rawStackRead_succ, hN3]; dsimp only
                    rw [rawStackRead_succ, hN4]; dsimp only
                    have hPosEq : stackPositions useStack ((bd + b.toNat, st) :: env₂) (bd + b.toNat) st' = [0] := by
                      rw [stackPositions_congr useStack (envStackEq_refl _) hStEq,
                        stackPositions_cons_eq_same,
                        stackPositions_nil_of_forall_ne useStack (fun x hx => by have := hBnd x hx; omega)]
                      rfl
                    rw [hPosEq]; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ (lamOutput r.net p n).nodes := contract_retains_node live hp hn
              have w₂ : (lamOutput r.net p n).HasWire z (.port i slot) :=
                lam_move reg cut w transport (lam_unchanged hp hn slot)
              have hNotB : ∀ s', Endpoint.port i s' ≠ .port p 2 := fun _ eq => hp (Endpoint.port.inj eq).1
              have hFuelEq : 2 * (k0 + 1) = (2 * k0 + 1) + 1 := by omega
              rw [hFuelEq]
              refine stack_surviving_dispatch reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro sNext hTag hCase h
                have hle : sNext ≤ tag.aux.length := by
                  rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
                exact rawStackRead_mono
                  (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i sNext) (.port i sNext) u
                    hEnv hBnd ⟨tag, live, hle⟩ (hNotB sNext) (lam_unchanged hp hn sNext) h) (by omega)
              · intro hTag _ body hBody; subst hTag
                have hEnv' : ∀ m, m ≠ p → m < bd → ∀ s0,
                    stackPositions useStack ((i, st) :: env₂) m s0 =
                    stackPositions useStack ((i, st) :: env₁) m s0 := by
                  intro m hmp hm s0
                  by_cases him : i = m
                  · subst him; exact stackPositions_cons_congr useStack i st s0 (hEnv i hp hiLt s0)
                  · rw [stackPositions_cons_ne useStack him, stackPositions_cons_ne useStack him, hEnv m hmp hm s0]
                have hBnd' : ∀ x ∈ (i, st) :: env₂, x.1 < bd := fun x hx =>
                  (List.mem_cons.mp hx).elim (fun h => h ▸ hiLt) (hBnd x)
                exact rawStackRead_mono
                  (ih k0 (Nat.lt_succ_self k0) ((i, st) :: env₁) ((i, st) :: env₂) st
                    (.port i 2) (.port i 2) body hEnv' hBnd' ⟨.lam, live, by decide⟩ (hNotB 2)
                    (lam_unchanged hp hn 2) hBody) (by omega)
              · intro _ _; exact (hEnv i hp hiLt st).symm
              · intro hTag _ fn arg hFn hArg; subst hTag
                exact ⟨rawStackRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 0) (.port i 0) fn
                         hEnv hBnd ⟨.app, live, by decide⟩ (hNotB 0) (lam_unchanged hp hn 0) hFn) (by omega),
                       rawStackRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 1) (.port i 1) arg
                         hEnv hBnd ⟨.app, live, by decide⟩ (hNotB 1) (lam_unchanged hp hn 1) hArg) (by omega)⟩
              · intro hTag _ fn arg hFn hArg; subst hTag
                exact ⟨rawStackRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 2) (.port i 2) fn
                         hEnv hBnd ⟨.lapp, live, by decide⟩ (hNotB 2) (lam_unchanged hp hn 2) hFn) (by omega),
                       rawStackRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 1) (.port i 1) arg
                         hEnv hBnd ⟨.lapp, live, by decide⟩ (hNotB 1) (lam_unchanged hp hn 1) hArg) (by omega)⟩
              · intro hTag b _ h; subst hTag
                exact rawStackRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ _ (.port i 0) (.port i 0) u
                  hEnv hBnd ⟨.dupNeg, live, by decide⟩ (hNotB 0) (lam_unchanged hp hn 0) h) (by omega)
              · intro hTag _ b tl hTop h; subst hTag
                exact ⟨tl, hTop, rawStackRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ _
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) u
                  hEnv hBnd ⟨.dupPos, live, by cases b <;> decide⟩ (hNotB _) (lam_unchanged hp hn _) h) (by omega)⟩

/-- Vacuous `LAM × DUP-` (binder directly wired to `.eraNeg`) preserves `stackReadWith useStack`
    at the **exact same fuel** for **arbitrary `useStack : Nat → Bool`** (keeping `useStack` unchanged!). -/
theorem step_vacuous_lambdaCopy_stackRead {useStack : Nat → Bool}
    {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (vacB : isVacuousLambdaCopy f = true)
    (input : stackReadWith useStack r v) : stackReadWith useStack s v := by
  have hWf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed hWf
  have after := Regular.of_wellFormed (fire.wellFormed hWf)
  unfold isVacuousLambdaCopy at vacB
  simp only [Bool.and_eq_true, beq_iff_eq] at vacB
  rcases vacB with ⟨hAct, hMate⟩
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK3 : labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (lam_native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lam_native_patch] at rule; cases rule
    have hEra : ∃ eId, r.net.HasWire (.port p 1) (.port eId 0) ∧ (eId, .eraNeg) ∈ r.net.nodes := by
      change (match Readback.mate r.net (.port p 1) with
        | some (.port e 0) => Readback.label r.net e == some .eraNeg
        | _ => false) = true at hMate
      cases hm : Readback.mate r.net (.port p 1) with
      | none => simp [hm] at hMate
      | some ep =>
        cases ep with
        | pin _ => simp [hm] at hMate
        | port eId sl =>
          cases sl with
          | succ _ => simp [hm] at hMate
          | zero =>
            simp only [hm, beq_iff_eq] at hMate
            have hInF : Endpoint.port eId 0 ∈ r.net.wires.filterMap
                (fun (x, y) => if x = .port p 1 then some y else if y = .port p 1 then some x else none) := by
              unfold Readback.mate at hm
              generalize hL : r.net.wires.filterMap _ = L at hm ⊢
              cases L with
              | nil => cases hm
              | cons a tl =>
                cases tl with
                | nil => cases hm; exact List.mem_cons_self
                | cons _ _ => cases hm
            obtain ⟨⟨x, y⟩, hMem, hRes⟩ := List.mem_filterMap.mp hInF
            have hW : r.net.HasWire (.port p 1) (.port eId 0) := by
              by_cases h1 : x = .port p 1
              · subst h1; simp only [↓reduceIte, Option.some.injEq] at hRes; subst hRes; exact .inl hMem
              · simp only [if_neg h1] at hRes
                by_cases h2 : y = .port p 1
                · subst h2; simp only [↓reduceIte, Option.some.injEq] at hRes; subst hRes; exact .inr hMem
                · simp [if_neg h2] at hRes
            obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire hW.symm)
            rw [ReadbackSockets.label_of_mem reg live] at hMate
            cases hMate
            exact ⟨eId, hW, live⟩
    obtain ⟨eId, hEraW, hEraMem⟩ := hEra
    let bd := r.net.nextId
    let kf1 := labelKey r
    let kf2 := labelKey ⟨lamOutput r.net p n, frameOf o r p n .lam .dupNeg :: r.past⟩
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env₁ env₂ : List (Nat × FanStack (Option ForkKey)))
        (st : FanStack (Option ForkKey)) (e z : Endpoint) (u : Term),
        (∀ m, m ≠ p → m < bd → ∀ s0, stackPositions useStack env₂ m s0 = stackPositions useStack env₁ m s0) →
        RawSocket r.net e → e ≠ .port eId 0 → lamRouted r.net p n e = some z →
        rawStackRead useStack r.net kf1 k env₁ st e = some u →
        rawStackRead useStack (lamOutput r.net p n) kf2 k env₂ st z = some u from
      hGen fuel [] [] [] (.pin 0) (.pin 0) v (fun _ _ _ _ => rfl) rfl (by intro eq; cases eq) rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env₁ env₂ st e z u hEnv valid hNotEra transport hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected hWf valid
        cases target with
        | pin _ => rw [rawStackRead_succ] at hit; simp [stackMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, lamRouted, route, Ne.symm cut.1] at transport
            obtain ⟨c, rfl⟩ := aux_of reg cut.2.1 w nz
            cases c with
            | false => exact (hNotEra (other_unique reg w.symm hEraW)).elim
            | true =>
              rw [rawStackRead_succ, stackMove_of_wire reg kf1 w cut.2.1 st] at hit
              simp [classify] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, lamRouted, route] at transport
              obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
              have hOld1 : stackMove r.net kf1 e st = (.follow (.port n 0), lPush (kf1 n .dupNeg) b st) := by
                rw [stackMove_of_wire reg kf1 w cut.2.2.1 st]; cases b <;> rfl
              rw [rawStackRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawStackRead_succ, stackMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 _] at hit
                simp only [classify] at hit
                obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                have wNew1 : (lamOutput r.net p n).HasWire z (.port (bd + b.toNat) 0) :=
                  lam_move reg cut w transport (lam_arm_route cut.1 b)
                have hN1 : stackMove (lamOutput r.net p n) kf2 z st = (.abstraction (bd + b.toNat), st) := by
                  rw [stackMove_of_wire after kf2 wNew1 (lam_copy_node r.net p n b) st]; rfl
                have hN2 : stackMove (lamOutput r.net p n) kf2 (.port (bd + b.toNat) 2) st =
                    (.follow (.port (bd + 3) 0), lPush (kf1 n .dupNeg) b st) := by
                  rw [stackMove_of_wire after kf2 (lam_body_grid_wire reg cut b) (lam_body_front_node r.net p n) st]
                  have hK3' : kf2 (bd + 3) .dupNeg = kf1 n .dupNeg := hK3
                  cases b <;> simp [bd, hK3']
                rw [rawStackRead_succ, hN1]; dsimp only
                have hBody' : rawStackRead useStack (lamOutput r.net p n) kf2 (k1 + 1)
                    ((bd + b.toNat, st) :: env₂) st (.port (bd + b.toNat) 2) = some body := by
                  rw [rawStackRead_succ, hN2]; dsimp only
                  have hEnv' : ∀ m, m ≠ p → m < bd → ∀ s0,
                      stackPositions useStack ((bd + b.toNat, st) :: env₂) m s0 =
                      stackPositions useStack ((p, lPush (kf1 n .dupNeg) b st) :: env₁) m s0 := by
                    intro m hmp hm s0
                    have hne1 : p ≠ m := hmp.symm
                    have hne2 : bd + b.toNat ≠ m := by omega
                    rw [stackPositions_cons_ne useStack hne2, stackPositions_cons_ne useStack hne1, hEnv m hmp hm s0]
                  have hNotE : Endpoint.port p 2 ≠ .port eId 0 := by intro eq; cases eq
                  exact ih k1 (by omega) ((p, lPush (kf1 n .dupNeg) b st) :: env₁)
                    ((bd + b.toNat, st) :: env₂) (lPush (kf1 n .dupNeg) b st)
                    (.port p 2) (.port (bd + 3) 0) body hEnv'
                    ⟨.lam, cut.2.1, by decide⟩ hNotE lam_body_route hBody
                rw [hBody']; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hiLt : i < bd := r.net.lt_nextId_of_mem live
              have m₂ : (i, tag) ∈ (lamOutput r.net p n).nodes := contract_retains_node live hp hn
              have w₂ : (lamOutput r.net p n).HasWire z (.port i slot) :=
                lam_move reg cut w transport (lam_unchanged hp hn slot)
              have hNotE : ∀ s', tag ≠ .eraNeg → Endpoint.port i s' ≠ .port eId 0 := by
                intro s' hne eq
                have hiE := (Endpoint.port.inj eq).1; subst hiE
                exact hne (tag_eq_of_mem reg live hEraMem)
              refine stack_surviving_dispatch reg after w w₂ live m₂ (hSurv i tag hiLt hp hn) hit ?_ ?_ ?_ ?_ ?_ ?_ ?_
              · intro sNext hTag hCase h
                have hle : sNext ≤ tag.aux.length := by
                  rcases hTag with rfl | rfl | rfl <;> rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
                have hNe : tag ≠ .eraNeg := by rcases hTag with rfl | rfl | rfl <;> decide
                exact ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i sNext) (.port i sNext) u
                  hEnv ⟨tag, live, hle⟩ (hNotE sNext hNe) (lam_unchanged hp hn sNext) h
              · intro hTag _ body hBody; subst hTag
                have hEnv' : ∀ m, m ≠ p → m < bd → ∀ s0,
                    stackPositions useStack ((i, st) :: env₂) m s0 =
                    stackPositions useStack ((i, st) :: env₁) m s0 := by
                  intro m hmp hm s0
                  by_cases him : i = m
                  · subst him; exact stackPositions_cons_congr useStack i st s0 (hEnv i hp hiLt s0)
                  · rw [stackPositions_cons_ne useStack him, stackPositions_cons_ne useStack him, hEnv m hmp hm s0]
                exact ih k0 (Nat.lt_succ_self k0) ((i, st) :: env₁) ((i, st) :: env₂) st
                  (.port i 2) (.port i 2) body hEnv' ⟨.lam, live, by decide⟩
                  (hNotE 2 (by decide)) (lam_unchanged hp hn 2) hBody
              · intro _ _; exact (hEnv i hp hiLt st).symm
              · intro hTag _ fn arg hFn hArg; subst hTag
                exact ⟨ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 0) (.port i 0) fn
                         hEnv ⟨.app, live, by decide⟩ (hNotE 0 (by decide)) (lam_unchanged hp hn 0) hFn,
                       ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 1) (.port i 1) arg
                         hEnv ⟨.app, live, by decide⟩ (hNotE 1 (by decide)) (lam_unchanged hp hn 1) hArg⟩
              · intro hTag _ fn arg hFn hArg; subst hTag
                exact ⟨ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 2) (.port i 2) fn
                         hEnv ⟨.lapp, live, by decide⟩ (hNotE 2 (by decide)) (lam_unchanged hp hn 2) hFn,
                       ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 1) (.port i 1) arg
                         hEnv ⟨.lapp, live, by decide⟩ (hNotE 1 (by decide)) (lam_unchanged hp hn 1) hArg⟩
              · intro hTag b _ h; subst hTag
                exact ih k0 (Nat.lt_succ_self k0) env₁ env₂ _ (.port i 0) (.port i 0) u
                  hEnv ⟨.dupNeg, live, by decide⟩ (hNotE 0 (by decide)) (lam_unchanged hp hn 0) h
              · intro hTag _ b tl hTop h; subst hTag
                exact ⟨tl, hTop, ih k0 (Nat.lt_succ_self k0) env₁ env₂ _
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) u
                  hEnv ⟨.dupPos, live, by cases b <;> decide⟩ (hNotE _ (by decide)) (lam_unchanged hp hn _) h⟩

/-- Vacuous `LAM × DUP-` preserves ordinary `ReadsRoot` (pre-keyed / `O2` mode!). -/
theorem step_vacuous_lambdaCopy_readsRoot {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (vacB : isVacuousLambdaCopy f = true)
    (input : DemandTransparentRead.ReadsRoot r.net v) : DemandTransparentRead.ReadsRoot s.net v := by
  have hWf := reference_compiled_wellFormed ct pre
  have hReg := Regular.of_wellFormed hWf
  have hAfter := Regular.of_wellFormed (fire.wellFormed hWf)
  unfold isVacuousLambdaCopy at vacB
  simp only [Bool.and_eq_true, beq_iff_eq] at vacB
  rcases vacB with ⟨hAct, hMate⟩
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lam_native_patch] at rule; cases rule
    simp only [frameOf] at hMate
    cases hm : Readback.mate r.net (.port p 1) with
    | none => simp [hm] at hMate
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hMate
      | port eraId slot =>
        cases slot with
        | succ _ => simp [hm] at hMate
        | zero =>
          simp only [hm, beq_iff_eq] at hMate
          have hWire : r.net.HasWire (.port p 1) (.port eraId 0) := by
            have hInF : Endpoint.port eraId 0 ∈ r.net.wires.filterMap
                (fun (x, y) => if x = .port p 1 then some y else if y = .port p 1 then some x else none) := by
              unfold Readback.mate at hm
              generalize hL : r.net.wires.filterMap _ = L at hm ⊢
              cases L with
              | nil => cases hm
              | cons a tl => cases tl with | nil => cases hm; exact List.mem_cons_self | cons _ _ => cases hm
            obtain ⟨⟨x, y⟩, hMem, hRes⟩ := List.mem_filterMap.mp hInF
            by_cases h1 : x = .port p 1
            · subst h1; simp only [↓reduceIte, Option.some.injEq] at hRes; subst hRes; exact .inl hMem
            · simp only [if_neg h1] at hRes
              by_cases h2 : y = .port p 1
              · subst h2; simp only [↓reduceIte, Option.some.injEq] at hRes; subst hRes; exact .inr hMem
              · simp [if_neg h2] at hRes
          have hEraMem : (eraId, .eraNeg) ∈ r.net.nodes := by
            obtain ⟨tag, live, _⟩ := hReg.declared (FanNativeWires.end_of_wire hWire.symm)
            rw [ReadbackSockets.label_of_mem hReg live] at hMate; cases hMate; exact live
          obtain ⟨fuel, hit⟩ := input
          refine ⟨fuel, ?_⟩
          suffices hGen : ∀ (k : Nat) (env₁ env₂ : List Nat) (e z : Endpoint) (u : Term),
              (∀ m, m ≠ p → m < r.net.nextId → (env₁.finIdxOf? m).map Fin.val = (env₂.finIdxOf? m).map Fin.val) →
              RawSocket r.net e → e ≠ .port eraId 0 → lamRouted r.net p n e = some z →
              readAt r.net k env₁ e = some u → readAt (lamOutput r.net p n) k env₂ z = some u from
            hGen fuel [] [] (.pin 0) (.pin 0) v (fun _ _ _ => rfl) rfl (by intro eq; cases eq) rfl hit
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
            intro env₁ env₂ e z u hEnv valid notEra transport hit
            have hFinCons : ∀ (x m : Nat) (l : List Nat),
                ((x :: l).finIdxOf? m).map Fin.val =
                  if x = m then some 0 else ((l.finIdxOf? m).map Fin.val).map (· + 1) := by
              intro x m l
              simp only [List.finIdxOf?, List.findFinIdx?_cons]
              by_cases hxm : x = m
              · subst hxm; simp
              · simp only [beq_eq_false_iff_ne.mpr hxm, Bool.false_eq_true, ↓reduceIte, if_neg hxm, Option.map_map]
                cases List.findFinIdx? (fun a => a == m) l <;> rfl
            cases k with
            | zero => cases hit
            | succ k' =>
              obtain ⟨target, w⟩ := RootComponentProjection.connected hWf valid
              cases target with
              | pin _ => simp [readAt, native_view, ReadbackSockets.mate_of_wire hReg w] at hit
              | port i slot =>
                by_cases obj : i = p
                · subst i
                  have nz : slot ≠ 0 := by
                    rintro rfl; have eq := other_unique hReg w.symm cut.2.2.2.2.2
                    simp [eq, lamRouted, route, Ne.symm cut.1] at transport
                  obtain ⟨b, rfl⟩ := aux_of hReg cut.2.1 w nz
                  cases b with
                  | false => exact (notEra (other_unique hReg w.symm hWire)).elim
                  | true => simp [readAt, native_view, ReadbackSockets.mate_of_wire hReg w, ReadbackSockets.label_of_mem hReg cut.2.1, classify] at hit
                · by_cases fan : i = n
                  · subst i
                    have nz : slot ≠ 0 := by
                      rintro rfl; have eq := other_unique hReg w.symm cut.2.2.2.2.2.symm
                      simp [eq, lamRouted, route] at transport
                    obtain ⟨b, rfl⟩ := aux_of hReg cut.2.2.1 w nz
                    have oldArm : view r.net e = .follow (.port n 0) := by
                      simp only [native_view, ReadbackSockets.mate_of_wire hReg w, ReadbackSockets.label_of_mem hReg cut.2.2.1]
                      cases b <;> rfl
                    have oldLam : view r.net (.port n 0) = .abstraction p := by
                      simp only [native_view, ReadbackSockets.mate_of_wire hReg cut.2.2.2.2.2.symm, ReadbackSockets.label_of_mem hReg cut.2.1]; rfl
                    have newLam : view (lamOutput r.net p n) z = .abstraction (r.net.nextId + b.toNat) := by
                      simp only [native_view, ReadbackSockets.mate_of_wire hAfter (lam_move hReg cut w transport (lam_arm_route cut.1 b)),
                        ReadbackSockets.label_of_mem hAfter (lam_copy_node r.net p n b)]; rfl
                    have newBodyFollow : view (lamOutput r.net p n) (.port (r.net.nextId + b.toNat) 2) =
                        .follow (.port (r.net.nextId + 3) 0) := by
                      simp only [native_view, ReadbackSockets.mate_of_wire hAfter (lam_body_grid_wire hReg cut b),
                        ReadbackSockets.label_of_mem hAfter (lam_body_front_node r.net p n)]
                      cases b <;> rfl
                    simp only [readAt, oldArm] at hit
                    cases k' with
                    | zero => cases hit
                    | succ k'' =>
                      simp only [readAt, oldLam] at hit
                      obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                      simp only [readAt, newLam, newBodyFollow]
                      have hEnv' : ∀ m, m ≠ p → m < r.net.nextId →
                          ((p :: env₁).finIdxOf? m).map Fin.val =
                          (((r.net.nextId + b.toNat) :: env₂).finIdxOf? m).map Fin.val := by
                        intro m hmp hm
                        rw [hFinCons, hFinCons, if_neg hmp.symm, if_neg (by omega), hEnv m hmp hm]
                      rw [ih k'' (by omega) (p :: env₁) ((r.net.nextId + b.toNat) :: env₂)
                        (.port p 2) (.port (r.net.nextId + 3) 0) body hEnv'
                        ⟨.lam, cut.2.1, by decide⟩ (by intro eq; cases eq) lam_body_route hBody]; rfl
                  · obtain ⟨tag, live, _⟩ := hReg.declared (FanNativeWires.end_of_wire w.symm)
                    have hlt : i < r.net.nextId := r.net.lt_nextId_of_mem live
                    have hNewW := lam_move hReg cut w transport (lam_unchanged obj fan slot)
                    have hOldV : view r.net e = classify (some tag) i slot := by
                      simp [native_view, ReadbackSockets.mate_of_wire hReg w, ReadbackSockets.label_of_mem hReg live]
                    have hNewV : view (lamOutput r.net p n) z = classify (some tag) i slot := by
                      simp [native_view, ReadbackSockets.mate_of_wire hAfter hNewW,
                        ReadbackSockets.label_of_mem hAfter (contract_retains_node live obj fan)]
                    have hNotE : ∀ s', tag ≠ .eraNeg → Endpoint.port i s' ≠ .port eraId 0 := by
                      intro s' hne eq; have hiE := (Endpoint.port.inj eq).1; subst hiE
                      exact hne (tag_eq_of_mem hReg live hEraMem)
                    simp only [readAt, hOldV] at hit
                    simp only [readAt, hNewV]
                    cases tag with
                    | eraPos | eraNeg | dupPos => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
                    | frc | nfrcPos | nfrcNeg =>
                      rcases slot with _ | s1
                      · exact ih k' (Nat.lt_succ_self k') env₁ env₂ (.port i 1) (.port i 1) u
                          hEnv ⟨_, live, by decide⟩ (hNotE 1 (by decide)) (lam_unchanged obj fan 1) hit
                      · rcases s1 with _ | _
                        · exact ih k' (Nat.lt_succ_self k') env₁ env₂ (.port i 0) (.port i 0) u
                            hEnv ⟨_, live, by decide⟩ (hNotE 0 (by decide)) (lam_unchanged obj fan 0) hit
                        · simp [classify] at hit
                    | dupNeg =>
                      rcases slot with _ | s1
                      · simp [classify] at hit
                      · rcases s1 with _ | s2
                        · exact ih k' (Nat.lt_succ_self k') env₁ env₂ (.port i 0) (.port i 0) u
                            hEnv ⟨.dupNeg, live, by decide⟩ (hNotE 0 (by decide)) (lam_unchanged obj fan 0) hit
                        · rcases s2 with _ | _
                          · exact ih k' (Nat.lt_succ_self k') env₁ env₂ (.port i 0) (.port i 0) u
                              hEnv ⟨.dupNeg, live, by decide⟩ (hNotE 0 (by decide)) (lam_unchanged obj fan 0) hit
                          · simp [classify] at hit
                    | lam =>
                      rcases slot with _ | s1
                      · simp only [classify] at hit ⊢
                        obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                        have hEnv' : ∀ m, m ≠ p → m < r.net.nextId →
                            ((i :: env₁).finIdxOf? m).map Fin.val = ((i :: env₂).finIdxOf? m).map Fin.val := by
                          intro m hmp hm
                          rw [hFinCons, hFinCons]
                          by_cases him : i = m
                          · simp [him]
                          · simp [him, hEnv m hmp hm]
                        rw [ih k' (Nat.lt_succ_self k') (i :: env₁) (i :: env₂) (.port i 2) (.port i 2) body
                          hEnv' ⟨.lam, live, by decide⟩ (hNotE 2 (by decide)) (lam_unchanged obj fan 2) hB]; rfl
                      · rcases s1 with _ | _
                        · simp only [classify] at hit ⊢
                          have hVarEq : (env₂.finIdxOf? i).map (fun j => Term.var j.val) =
                              (env₁.finIdxOf? i).map (fun j => Term.var j.val) := by
                            have h1 : (env₁.finIdxOf? i).map (fun j => Term.var j.val) =
                                ((env₁.finIdxOf? i).map Fin.val).map Term.var := by
                              cases env₁.finIdxOf? i <;> rfl
                            have h2 : (env₂.finIdxOf? i).map (fun j => Term.var j.val) =
                                ((env₂.finIdxOf? i).map Fin.val).map Term.var := by
                              cases env₂.finIdxOf? i <;> rfl
                            rw [h1, h2, hEnv i obj hlt]
                          rw [hVarEq]; exact hit
                        · simp [classify] at hit
                    | app =>
                      rcases slot with _ | s1
                      · simp [classify] at hit
                      · rcases s1 with _ | s2
                        · simp [classify] at hit
                        · rcases s2 with _ | _
                          · simp only [classify] at hit ⊢
                            obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                            obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                            rw [ih k' (Nat.lt_succ_self k') env₁ env₂ (.port i 0) (.port i 0) fn
                                  hEnv ⟨.app, live, by decide⟩ (hNotE 0 (by decide)) (lam_unchanged obj fan 0) hF,
                                ih k' (Nat.lt_succ_self k') env₁ env₂ (.port i 1) (.port i 1) arg
                                  hEnv ⟨.app, live, by decide⟩ (hNotE 1 (by decide)) (lam_unchanged obj fan 1) hA]; rfl
                          · simp [classify] at hit
                    | lapp =>
                      rcases slot with _ | _
                      · simp only [classify] at hit ⊢
                        obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                        obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                        rw [ih k' (Nat.lt_succ_self k') env₁ env₂ (.port i 2) (.port i 2) fn
                              hEnv ⟨.lapp, live, by decide⟩ (hNotE 2 (by decide)) (lam_unchanged obj fan 2) hF,
                            ih k' (Nat.lt_succ_self k') env₁ env₂ (.port i 1) (.port i 1) arg
                              hEnv ⟨.lapp, live, by decide⟩ (hNotE 1 (by decide)) (lam_unchanged obj fan 1) hA]; rfl
                      · simp [classify] at hit

end Part2LambdaCopy

/-! ============================================================================
    PART 3 — Stack-Indexed Self-Nested Physical-Lambda `LAM × APP` β-Development
             (Direct Identity β, General Self-Nested β, and 29H Subsumption!)
    ============================================================================ -/

section Part3StackBeta

/-! ### 3.1 Unconditional Stack-Indexed Direct Identity β (`step_stack_identity_beta`) -/

/-- Executable check: frame `f` is a direct identity β-step (`λx. x` applied to argument). -/
def isIdentityBeta (f : Frame) : Bool :=
  f.action == beta &&
  (f.before.wires.contains (.port f.positiveId 1, .port f.positiveId 2) ||
   f.before.wires.contains (.port f.positiveId 2, .port f.positiveId 1))

private inductive BetaCursor (g : Net Tag) (i j : Nat) : Endpoint → Endpoint → Prop where
  | keep (away : e.away i j) : BetaCursor g i j e e
  | argument (result : g.HasWire (.port j 2) out) (away : out.away i j) : BetaCursor g i j (.port j 1) out

private theorem beta_context (C : Term → Term) (lift : ∀ {a b}, a.Beta b → (C a).Beta (C b))
    (h : Steps Term.Beta n a b) : Steps Term.Beta n (C a) (C b) := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons (lift first) ih

private theorem beta_outside_lam {g : Net Tag} (reg : Regular g)
    (live : ActiveAt nativeSignature g i j .lam .app)
    (body : g.HasWire (.port i 1) (.port i 2))
    (cur : BetaCursor g i j e e') (wire : g.HasWire e (.port m k)) : m ≠ i := by
  rintro rfl
  have width := FanNativeWires.slot_of_wire reg live.2.1 wire.symm
  change k ≤ 2 at width
  have outside (r : Nat) (x : r = m ∨ r = j) (slot : Nat) (ne : Endpoint.port r slot ≠ .port j 1) :
      e ≠ .port r slot := by
    intro eq
    cases cur with
    | keep away => subst e; exact x.elim away.1 away.2
    | argument => exact ne eq.symm
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact outside j (.inr rfl) 0 (by simp) (other_unique reg wire.symm live.2.2.2.2.2)
  · exact outside m (.inl rfl) 2 (by simp) (other_unique reg wire.symm body)
  · exact outside m (.inl rfl) 1 (by simp [live.1]) (other_unique reg wire.symm body.symm)

private theorem beta_move_wire {g : Net Tag} {pol : Polarity}
    (wf : g.WellFormed nativeSignature [pol]) (live : ActiveAt nativeSignature g i j .lam .app)
    (body : g.HasWire (.port i 1) (.port i 2)) (cur : BetaCursor g i j e e')
    (wire : g.HasWire e (.port m k)) (hi : m ≠ i) (hj : m ≠ j) :
    (IdentityBetaContext.after g i j).HasWire e' (.port m k) := by
  cases cur with
  | keep ok =>
    exact wire.elim (fun w => .inl (contract_retains_wire w ok ⟨hi, hj⟩))
      (fun w => .inr (contract_retains_wire w ⟨hi, hj⟩ ok))
  | argument res ok => exact (IdentityBetaContext.splice wf live body wire res ⟨hi, hj⟩ ok).symm

private theorem beta_entering {g : Net Tag} (reg : Regular g)
    (cur : BetaCursor g i j e e') (wire : g.HasWire e (.port j 2)) :
    BetaCursor g i j (.port j 1) e' := by
  cases cur with
  | keep away => exact .argument wire.symm away
  | argument previous away =>
    have eq := other_unique reg previous wire.symm
    rw [eq] at away; exact (away.2 rfl).elim

/-- Unconditional direct identity `LAM × APP` β-development for **arbitrary `useStack : Nat → Bool`**
    (preserving `rawStackRead` at the **exact same fuel**!). -/
theorem stack_identity_beta_rawStackRead [DecidableEq K] {useStack : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {i j : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g i j .lam .app)
    (body : g.HasWire (.port i 1) (.port i 2))
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ m tag, m < g.nextId → m ≠ i → m ≠ j → keyFn₂ m tag = keyFn₁ m tag)
    (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K)
    (e e' : Endpoint) (v : Term)
    (cur : BetaCursor g i j e e')
    (hit : rawStackRead useStack g keyFn₁ fuel env st e = some v) :
    ∃ w count, Steps Term.Beta count v w ∧
      rawStackRead useStack (IdentityBetaContext.after g i j) keyFn₂ fuel env st e' = some w := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  induction fuel generalizing e e' env st v with
  | zero => cases hit
  | succ k ih =>
    have hHit := hit
    rw [rawStackRead_succ] at hit
    unfold stackMove at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port m slot =>
        have hW : g.HasWire e (.port m slot) := PassiveReadNormal.mate_wire hm
        have hmi : m ≠ i := beta_outside_lam reg live body cur hW
        cases hLab : Readback.label g m with
        | none =>
          simp only [hm, hLab] at hit
          rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
        | some tag =>
          have hMem : (m, tag) ∈ g.nodes := PassiveReadNormal.label_live hLab
          by_cases hmj : m = j
          · subst m
            have hTag : tag = .app := tag_eq_of_mem reg hMem live.2.2.1
            subst hTag
            have hOld : stackMove g keyFn₁ e st = (classify (some .app) j slot, st) := by
              rw [stackMove_of_wire reg keyFn₁ hW live.2.2.1 st]
            rw [rawStackRead_succ, hOld] at hHit
            rcases slot with _ | s1
            · simp [classify] at hHit
            · rcases s1 with _ | s2
              · simp [classify] at hHit
              · rcases s2 with _ | _
                · simp only [classify] at hHit
                  obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hHit
                  obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  have hFnEq : fn = .lam (.var 0) := by
                    cases k with
                    | zero => cases hFn
                    | succ k1 =>
                      rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ live.2.2.2.2.2.symm live.2.1 st] at hFn
                      simp only [classify] at hFn
                      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hFn
                      cases k1 with
                      | zero => cases hb
                      | succ k2 =>
                        rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ body.symm live.2.1 st] at hb
                        simp only [classify] at hb
                        rw [stackPositions_cons_eq_same useStack i st env] at hb
                        cases hPos : stackPositions useStack env i st with
                        | nil =>
                          simp only [hPos, List.map_nil, Option.some.injEq] at hb
                          exact congrArg Term.lam hb.symm
                        | cons _ _ =>
                          rw [hPos] at hb; simp at hb
                  subst hFnEq
                  obtain ⟨w, count, hSteps, hAfter⟩ := ih env st (.port j 1) e' arg (beta_entering reg cur hW) hArg
                  have hBeta : Term.Beta (.app (.lam (.var 0)) arg) arg := by
                    simpa [Term.instantiate, Term.substitute] using Term.Beta.contract (.var 0) arg
                  exact ⟨w, count + 1, .cons hBeta hSteps, rawStackRead_mono hAfter (Nat.le_succ k)⟩
                · simp [classify] at hHit
          · have hW' : (IdentityBetaContext.after g i j).HasWire e' (.port m slot) :=
              beta_move_wire wf live body cur hW hmi hmj
            have hMem' : (m, tag) ∈ (IdentityBetaContext.after g i j).nodes :=
              contract_retains_node hMem hmi hmj
            rw [rawStackRead_succ, stackMove_of_wire reg keyFn₁ hW hMem st] at hHit
            rw [rawStackRead_succ, stackMove_of_wire after keyFn₂ hW' hMem' st,
              hKeySurv m .dupNeg (g.lt_nextId_of_mem hMem) hmi hmj,
              hKeySurv m .dupPos (g.lt_nextId_of_mem hMem) hmi hmj]
            have hKeep : ∀ s, BetaCursor g i j (.port m s) (.port m s) :=
              fun s => .keep ⟨hmi, hmj⟩
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hHit
            | frc | nfrcPos | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [classify] at hHit ⊢
                exact ih env st (.port m 1) (.port m 1) v (hKeep 1) hHit
              · rcases s1 with _ | _
                · simp only [classify] at hHit ⊢
                  exact ih env st (.port m 0) (.port m 0) v (hKeep 0) hHit
                · simp [classify] at hHit
            | lam =>
              rcases slot with _ | s1
              · simp only [classify] at hHit ⊢
                obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hHit
                obtain ⟨b', c, hSt, hA⟩ := ih ((m, st) :: env) st (.port m 2) (.port m 2) b (hKeep 2) hb
                exact ⟨.lam b', c, beta_context Term.lam Term.Beta.body hSt,
                  by simp only [Option.map_some, hA]⟩
              · rcases s1 with _ | _
                · simp only [classify] at hHit ⊢
                  exact ⟨v, 0, .nil, hHit⟩
                · simp [classify] at hHit
            | app =>
              rcases slot with _ | s1
              · simp [classify] at hHit
              · rcases s1 with _ | s2
                · simp [classify] at hHit
                · rcases s2 with _ | _
                  · simp only [classify] at hHit ⊢
                    obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hHit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                    obtain ⟨fn', cf, hSf, hAf⟩ := ih env st (.port m 0) (.port m 0) fn (hKeep 0) hF
                    obtain ⟨arg', ca, hSa, hAa⟩ := ih env st (.port m 1) (.port m 1) arg (hKeep 1) hA
                    exact ⟨.app fn' arg', cf + ca,
                      NativeResidualBeta.append_steps
                        (beta_context (fun x => .app x arg) Term.Beta.fn hSf)
                        (beta_context (fun x => .app fn' x) Term.Beta.arg hSa),
                      by simp only [Option.bind_some, Option.map_some, hAf, hAa]⟩
                  · simp [classify] at hHit
            | lapp =>
              rcases slot with _ | _
              · simp only [classify] at hHit ⊢
                obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hHit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                obtain ⟨fn', cf, hSf, hAf⟩ := ih env st (.port m 2) (.port m 2) fn (hKeep 2) hF
                obtain ⟨arg', ca, hSa, hAa⟩ := ih env st (.port m 1) (.port m 1) arg (hKeep 1) hA
                exact ⟨.app fn' arg', cf + ca,
                  NativeResidualBeta.append_steps
                    (beta_context (fun x => .app x arg) Term.Beta.fn hSf)
                    (beta_context (fun x => .app fn' x) Term.Beta.arg hSa),
                  by simp only [Option.bind_some, Option.map_some, hAf, hAa]⟩
              · simp [classify] at hHit
            | dupNeg =>
              rcases slot with _ | s1
              · simp at hHit
              · rcases s1 with _ | s2
                · simp only [beq_self_eq_true, ↓reduceIte] at hHit ⊢
                  exact ih env _ (.port m 0) (.port m 0) v (hKeep 0) hHit
                · rcases s2 with _ | _
                  · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hHit ⊢
                    exact ih env _ (.port m 0) (.port m 0) v (hKeep 0) hHit
                  · simp at hHit
            | dupPos =>
              rcases slot with _ | _
              · simp only [beq_self_eq_true, ↓reduceIte] at hHit ⊢
                cases hPop : lPop (keyFn₁ m .dupPos) st with
                | none => simp [hPop] at hHit
                | some pair =>
                  rcases pair with ⟨b, st'⟩
                  simp only [hPop] at hHit ⊢
                  cases b with
                  | false => exact ih env st' (.port m 1) (.port m 1) v (hKeep 1) hHit
                  | true => exact ih env st' (.port m 2) (.port m 2) v (hKeep 2) hHit
              · simp at hHit

/-- Reference-step wrapper for unconditional stack-indexed direct identity β-development. -/
theorem step_stack_identity_beta {useStack : Nat → Bool} {A : Placement} {t v : Term}
    {o : Oracle} {steps : Nat} {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (hIdent : isIdentityBeta f = true)
    (input : stackReadWith useStack r v) :
    ∃ count w, Steps Term.Beta count v w ∧ stackReadWith useStack s w := by
  have hWf := reference_compiled_wellFormed ct pre
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag :=
    fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  simp only [isIdentityBeta, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    List.contains_iff_mem] at hIdent
  rcases hIdent with ⟨hAct, hBodyMem⟩
  have hBody : r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2) := by
    have hBefore : f.before = r.net := by cases fire; rfl
    rw [hBefore] at hBodyMem; exact hBodyMem
  cases fire with
  | @fire i j a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .app := congrArg Action.negative hAct
    subst ha; subst hb
    rw [IdentityBetaContext.native_patch] at rule; cases rule
    obtain ⟨fuel, hit⟩ := input
    obtain ⟨w, count, hSteps, hAfter⟩ :=
      stack_identity_beta_rawStackRead hWf cut hBody (labelKey r) _ hSurv
        fuel [] [] (.pin 0) (.pin 0) v (.keep trivial) hit
    exact ⟨count, w, hSteps, fuel, hAfter⟩

/-! ### 3.2 `stackPositions` Deletion, Substitution & Self-Nested Weakening Algebra -/

private def shiftAbove (cut d k : Nat) : Nat :=
  if k < cut then k else d + k

private theorem shiftAbove_zero (d : Nat) : shiftAbove 0 d = fun k => d + k := by
  funext k; simp [shiftAbove]

private theorem liftRename_shiftAbove (cut d : Nat) :
    Term.liftRename (shiftAbove cut d) = shiftAbove (cut + 1) d := by
  funext k
  cases k with
  | zero => simp [Term.liftRename, shiftAbove]
  | succ k' =>
    simp only [Term.liftRename, shiftAbove]
    by_cases h : k' < cut
    · have h' : k' + 1 < cut + 1 := by omega
      simp [h, h']
    · have h' : ¬ (k' + 1 < cut + 1) := by omega
      simp [h, h']; omega

private theorem liftRename_lower (d : Nat) :
    Term.liftRename (NativeBetaBinderDelete.lower d) = NativeBetaBinderDelete.lower (d + 1) := by
  funext k; cases k <;> rfl

private theorem lower_of_lt {cut idx : Nat} (h : idx < cut) :
    NativeBetaBinderDelete.lower cut idx = idx := by
  induction cut generalizing idx with
  | zero => omega
  | succ c ih =>
    cases idx with
    | zero => rfl
    | succ j => exact congrArg (· + 1) (ih (by omega))

private theorem lower_of_gt {cut idx : Nat} (h : cut < idx) :
    NativeBetaBinderDelete.lower cut idx = idx - 1 := by
  induction cut generalizing idx with
  | zero =>
    cases idx with
    | zero => omega
    | succ j => rfl
  | succ c ih =>
    cases idx with
    | zero => omega
    | succ j =>
      have hsub := ih (idx := j) (by omega)
      change NativeBetaBinderDelete.lower c j + 1 = j
      omega

private theorem stackPositions_cut_eq [DecidableEq K] (useStack : Nat → Bool)
    {locals Γ : List (Nat × FanStack K)} {p idx : Nat} {stP st : FanStack K}
    (hNoLoc : ∀ xst, (p, xst) ∉ locals) (hNoGam : ∀ xst, (p, xst) ∉ Γ)
    (hpos : stackPositions useStack (locals ++ (p, stP) :: Γ) p st = [idx]) :
    idx = locals.length := by
  obtain ⟨xst, hAt, _⟩ := mem_stackPositions.mp (by rw [hpos]; exact List.mem_cons_self)
  by_cases hlt : idx < locals.length
  · rw [List.getElem?_append_left hlt] at hAt
    exact (hNoLoc xst (List.mem_of_getElem? hAt)).elim
  · by_cases heq : idx = locals.length
    · exact heq
    · have hgt : locals.length < idx := by omega
      rw [List.getElem?_append_right (by omega)] at hAt
      have hSub : idx - locals.length = (idx - locals.length - 1) + 1 := by omega
      rw [hSub] at hAt
      exact (hNoGam xst (List.mem_of_getElem? hAt)).elim

private theorem stackPositions_delete [DecidableEq K] (useStack₁ useStack₂ : Nat → Bool)
    {locals Γ : List (Nat × FanStack K)} {p m idx : Nat} {stP st : FanStack K}
    (hne : m ≠ p) (hUseEq : useStack₂ m = useStack₁ m)
    (hpos : stackPositions useStack₁ (locals ++ (p, stP) :: Γ) m st = [idx]) :
    idx ≠ locals.length ∧
    stackPositions useStack₂ (locals ++ Γ) m st = [NativeBetaBinderDelete.lower locals.length idx] := by
  obtain ⟨xst, hAtIdx, hStIdx⟩ := mem_stackPositions.mp (by rw [hpos]; exact List.mem_cons_self)
  have hIdxNe : idx ≠ locals.length := by
    intro eq; subst eq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hAtIdx
    exact hne (Prod.mk.inj (Option.some.inj hAtIdx)).1.symm
  refine ⟨hIdxNe, ?_⟩
  have hAtNew : (locals ++ Γ)[NativeBetaBinderDelete.lower locals.length idx]? = some (m, xst) := by
    by_cases hlt : idx < locals.length
    · rw [lower_of_lt hlt, List.getElem?_append_left hlt]
      rwa [List.getElem?_append_left hlt] at hAtIdx
    · have hgt : locals.length < idx := by omega
      rw [lower_of_gt hgt, List.getElem?_append_right (by omega)]
      rw [List.getElem?_append_right (by omega)] at hAtIdx
      have hSub : idx - locals.length = (idx - 1 - locals.length) + 1 := by omega
      rw [hSub] at hAtIdx; exact hAtIdx
  have hMemNew : NativeBetaBinderDelete.lower locals.length idx ∈ stackPositions useStack₂ (locals ++ Γ) m st :=
    mem_stackPositions.mpr ⟨xst, hAtNew, fun hu => hStIdx (hUseEq ▸ hu)⟩
  refine UniqueSourceUse.only_one (stackPositions_nodup useStack₂ (locals ++ Γ) m st) hMemNew ?_
  intro j hj
  obtain ⟨xstJ, hAtJ, hStJ⟩ := mem_stackPositions.mp hj
  by_cases hjlt : j < locals.length
  · have hAtOld : (locals ++ (p, stP) :: Γ)[j]? = some (m, xstJ) := by
      rw [List.getElem?_append_left hjlt]; rwa [List.getElem?_append_left hjlt] at hAtJ
    have hMemOld : j ∈ stackPositions useStack₁ (locals ++ (p, stP) :: Γ) m st :=
      mem_stackPositions.mpr ⟨xstJ, hAtOld, fun hu => hStJ (hUseEq.symm ▸ hu)⟩
    rw [hpos, List.mem_singleton] at hMemOld
    subst hMemOld; exact (lower_of_lt hjlt).symm
  · have hAtOld : (locals ++ (p, stP) :: Γ)[j + 1]? = some (m, xstJ) := by
      rw [List.getElem?_append_right (by omega)]
      have hSub : j + 1 - locals.length = (j - locals.length) + 1 := by omega
      rw [hSub]; rwa [List.getElem?_append_right (by omega)] at hAtJ
    have hMemOld : j + 1 ∈ stackPositions useStack₁ (locals ++ (p, stP) :: Γ) m st :=
      mem_stackPositions.mpr ⟨xstJ, hAtOld, fun hu => hStJ (hUseEq.symm ▸ hu)⟩
    rw [hpos, List.mem_singleton] at hMemOld
    have hgt : locals.length < idx := by omega
    rw [lower_of_gt hgt]; omega

/-- Pointwise relation between the local binder frames entered inside `arg` before β (`l₁`,
    under tail `stApp`) and after β (`l₂`, under tail `stSubst`). -/
private structure ArgLocalRel [DecidableEq K] (ArgExp : K → Prop)
    (stApp stSubst : FanStack K) (l₁ l₂ : List (Nat × FanStack K)) : Prop where
  len_eq : l₁.length = l₂.length
  entry_rel : ∀ (q : Nat) (hq1 : q < l₁.length) (hq2 : q < l₂.length),
    let p₁ := l₁[q]'hq1
    let p₂ := l₂[q]'hq2
    p₁.1 = p₂.1 ∧
    (∀ k, ArgExp k → lGet p₁.2 k = lGet p₂.2 k) ∧
    (∀ k, ¬ ArgExp k → ∃ pref, lGet p₁.2 k = pref ++ lGet stApp k ∧ lGet p₂.2 k = pref ++ lGet stSubst k)

private theorem argLocalRel_nil [DecidableEq K] (ArgExp : K → Prop) (stApp stSubst : FanStack K) :
    ArgLocalRel ArgExp stApp stSubst [] [] :=
  ⟨rfl, fun _ h => nomatch h⟩

private theorem argLocalRel_cons [DecidableEq K] {ArgExp : K → Prop}
    {stApp stSubst ls stBase₁ stBase₂ : FanStack K} {l₁ l₂ : List (Nat × FanStack K)} {i : Nat}
    (hRel : ArgLocalRel ArgExp stApp stSubst l₁ l₂)
    (hExpAgree : ∀ k, ArgExp k → lGet stBase₂ k = lGet stBase₁ k)
    (hOff₁ : ∀ k, ¬ ArgExp k → lGet stBase₁ k = lGet stApp k)
    (hOff₂ : ∀ k, ¬ ArgExp k → lGet stBase₂ k = lGet stSubst k) :
    ArgLocalRel ArgExp stApp stSubst
      ((i, applyLocal ls stBase₁) :: l₁) ((i, applyLocal ls stBase₂) :: l₂) := by
  refine ⟨by simp [hRel.len_eq], fun q hq1 hq2 => ?_⟩
  cases q with
  | zero =>
    refine ⟨rfl, fun k hk => ?_, fun k hk => ?_⟩
    · simp only [List.getElem_cons_zero, lGet_applyLocal, hExpAgree k hk]
    · exact ⟨lGet ls k, by simp only [List.getElem_cons_zero, lGet_applyLocal, hOff₁ k hk],
                        by simp only [List.getElem_cons_zero, lGet_applyLocal, hOff₂ k hk]⟩
  | succ q' =>
    exact hRel.entry_rel q' (Nat.lt_of_succ_lt_succ hq1) (Nat.lt_of_succ_lt_succ hq2)

private theorem stackEq_argLocal_iff [DecidableEq K] {ArgExp : K → Prop}
    {stApp stSubst ls stBase₁ stBase₂ xst₁ xst₂ : FanStack K}
    (hOn : ∀ k, ArgExp k → lGet xst₁ k = lGet xst₂ k)
    (hOff : ∀ k, ¬ ArgExp k → ∃ pref, lGet xst₁ k = pref ++ lGet stApp k ∧ lGet xst₂ k = pref ++ lGet stSubst k)
    (hExpAgree : ∀ k, ArgExp k → lGet stBase₂ k = lGet stBase₁ k)
    (hOff₁ : ∀ k, ¬ ArgExp k → lGet stBase₁ k = lGet stApp k)
    (hOff₂ : ∀ k, ¬ ArgExp k → lGet stBase₂ k = lGet stSubst k) :
    stackEq xst₁ (applyLocal ls stBase₁) = true ↔ stackEq xst₂ (applyLocal ls stBase₂) = true := by
  rw [stackEq_iff, stackEq_iff]
  constructor <;> intro hall k
  · have hk := hall k
    rw [lGet_applyLocal] at hk ⊢
    by_cases hE : ArgExp k
    · rw [← hOn k hE, hExpAgree k hE]; exact hk
    · obtain ⟨pref, h1, h2⟩ := hOff k hE
      rw [h1, hOff₁ k hE] at hk
      have hPref : pref = lGet ls k := List.append_cancel_right hk
      rw [h2, hOff₂ k hE, hPref]
  · have hk := hall k
    rw [lGet_applyLocal] at hk ⊢
    by_cases hE : ArgExp k
    · rw [hOn k hE, ← hExpAgree k hE]; exact hk
    · obtain ⟨pref, h1, h2⟩ := hOff k hE
      rw [h2, hOff₂ k hE] at hk
      have hPref : pref = lGet ls k := List.append_cancel_right hk
      rw [h1, hOff₁ k hE, hPref]

/-- **Core Self-Nested Weakening Lemma (`stackPositions_weaken_selfNested`)**:
    When transferring an argument leaf `(.port i 1)` from `locals'₁ ++ Γ` (at `st₁`) to
    `locals'₂ ++ locals ++ Γ` (at `st₂`), physical lambdas `i` that ALSO appear in `locals`
    are cleanly disambiguated via `useStack₁ i = true` and a differing off-`ArgExp` key! -/
private theorem stackPositions_weaken_selfNested [DecidableEq K]
    (useStack₁ useStack₂ : Nat → Bool) {ArgExp : K → Prop}
    {stApp stSubst ls stBase₁ stBase₂ : FanStack K}
    {locals'₁ locals'₂ locals Γ : List (Nat × FanStack K)} {i idx : Nat}
    (hUseEq : useStack₂ i = useStack₁ i)
    (hRel : ArgLocalRel ArgExp stApp stSubst locals'₁ locals'₂)
    (hExpAgree : ∀ k, ArgExp k → lGet stBase₂ k = lGet stBase₁ k)
    (hOff₁ : ∀ k, ¬ ArgExp k → lGet stBase₁ k = lGet stApp k)
    (hOff₂ : ∀ k, ¬ ArgExp k → lGet stBase₂ k = lGet stSubst k)
    (hLocalsAvoid : ∀ xst, (i, xst) ∈ locals →
      useStack₁ i = true ∧ ∃ k, ¬ ArgExp k ∧ lGet xst k ≠ lGet ls k ++ lGet stSubst k)
    (hGammaOk : useStack₁ i = true → (∀ xst, (i, xst) ∉ Γ) ∨ stackEq stSubst stApp = true)
    (hpos : stackPositions useStack₁ (locals'₁ ++ Γ) i (applyLocal ls stBase₁) = [idx]) :
    stackPositions useStack₂ (locals'₂ ++ locals ++ Γ) i (applyLocal ls stBase₂) =
      [shiftAbove locals'₁.length locals.length idx] := by
  let st₁ := applyLocal ls stBase₁
  let st₂ := applyLocal ls stBase₂
  have hGammaStEq : useStack₁ i = true → stackEq stSubst stApp = true → stackEq st₂ st₁ = true := by
    intro _ hSA
    rw [stackEq_iff]; intro k
    simp only [st₁, st₂, lGet_applyLocal]
    by_cases hE : ArgExp k
    · rw [hExpAgree k hE]
    · rw [hOff₁ k hE, hOff₂ k hE, (stackEq_iff _ _).mp hSA k]
  obtain ⟨xst0, hAt0, hSt0⟩ := mem_stackPositions.mp (by rw [hpos]; exact List.mem_cons_self)
  have hMemNew : shiftAbove locals'₁.length locals.length idx ∈ stackPositions useStack₂ (locals'₂ ++ locals ++ Γ) i st₂ := by
    unfold shiftAbove
    by_cases hlt : idx < locals'₁.length
    · have hlt2 : idx < locals'₂.length := hRel.len_eq ▸ hlt
      simp only [hlt, ↓reduceIte]
      rw [List.getElem?_append_left hlt] at hAt0
      have hEntry := hRel.entry_rel idx hlt hlt2
      have hAt1 : locals'₁[idx]'hlt = (i, xst0) := (List.getElem?_eq_some_iff.mp hAt0).2
      have hFst2 : (locals'₂[idx]'hlt2).1 = i := by rw [← hEntry.1, hAt1]
      have hAt2 : (locals'₂ ++ locals ++ Γ)[idx]? = some (i, (locals'₂[idx]'hlt2).2) := by
        rw [List.append_assoc, List.getElem?_append_left hlt2, List.getElem?_eq_getElem hlt2]
        congr 1; exact Prod.ext hFst2 rfl
      refine mem_stackPositions.mpr ⟨(locals'₂[idx]'hlt2).2, hAt2, fun hu2 => ?_⟩
      have hu1 : useStack₁ i = true := hUseEq ▸ hu2
      have hOn : ∀ k, ArgExp k → lGet xst0 k = lGet (locals'₂[idx]'hlt2).2 k := by
        intro k hk; have := hEntry.2.1 k hk; rwa [hAt1] at this
      have hOff : ∀ k, ¬ ArgExp k → ∃ pref, lGet xst0 k = pref ++ lGet stApp k ∧
          lGet (locals'₂[idx]'hlt2).2 k = pref ++ lGet stSubst k := by
        intro k hk; have := hEntry.2.2 k hk; rwa [hAt1] at this
      exact (stackEq_argLocal_iff hOn hOff hExpAgree hOff₁ hOff₂).mp (hSt0 hu1)
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_append_right (by omega)] at hAt0
      have hAt2 : (locals'₂ ++ locals ++ Γ)[locals.length + idx]? = some (i, xst0) := by
        have hLen := hRel.len_eq
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        rw [List.getElem?_append_right (by omega)]
        have hSub : locals.length + idx - locals'₂.length - locals.length = idx - locals'₁.length := by omega
        rw [hSub]; exact hAt0
      refine mem_stackPositions.mpr ⟨xst0, hAt2, fun hu2 => ?_⟩
      have hu1 : useStack₁ i = true := hUseEq ▸ hu2
      rcases hGammaOk hu1 with hNoG | hSA
      · exact (hNoG xst0 (List.mem_of_getElem? hAt0)).elim
      · exact stackEq_trans (hSt0 hu1) (stackEq_symm (hGammaStEq hu1 hSA))
  refine UniqueSourceUse.only_one (stackPositions_nodup useStack₂ (locals'₂ ++ locals ++ Γ) i st₂) hMemNew ?_
  intro j hj
  obtain ⟨xstJ, hAtJ, hStJ⟩ := mem_stackPositions.mp hj
  rw [List.append_assoc] at hAtJ
  by_cases hj1 : j < locals'₂.length
  · have hj1' : j < locals'₁.length := hRel.len_eq.symm ▸ hj1
    rw [List.getElem?_append_left hj1] at hAtJ
    have hEntry := hRel.entry_rel j hj1' hj1
    have hAt2 : locals'₂[j]'hj1 = (i, xstJ) := (List.getElem?_eq_some_iff.mp hAtJ).2
    have hFst1 : (locals'₁[j]'hj1').1 = i := by rw [hEntry.1, hAt2]
    have hAtOld : (locals'₁ ++ Γ)[j]? = some (i, (locals'₁[j]'hj1').2) := by
      rw [List.getElem?_append_left hj1', List.getElem?_eq_getElem hj1']
      congr 1; exact Prod.ext hFst1 rfl
    have hMemOld : j ∈ stackPositions useStack₁ (locals'₁ ++ Γ) i st₁ := by
      refine mem_stackPositions.mpr ⟨(locals'₁[j]'hj1').2, hAtOld, fun hu1 => ?_⟩
      have hu2 : useStack₂ i = true := hUseEq.symm ▸ hu1
      have hOn : ∀ k, ArgExp k → lGet (locals'₁[j]'hj1').2 k = lGet xstJ k := by
        intro k hk; have := hEntry.2.1 k hk; rwa [hAt2] at this
      have hOff : ∀ k, ¬ ArgExp k → ∃ pref, lGet (locals'₁[j]'hj1').2 k = pref ++ lGet stApp k ∧
          lGet xstJ k = pref ++ lGet stSubst k := by
        intro k hk; have := hEntry.2.2 k hk; rwa [hAt2] at this
      exact (stackEq_argLocal_iff hOn hOff hExpAgree hOff₁ hOff₂).mpr (hStJ hu2)
    rw [hpos, List.mem_singleton] at hMemOld
    subst hMemOld; simp [shiftAbove, hj1']
  · rw [List.getElem?_append_right (by omega)] at hAtJ
    by_cases hj2 : j - locals'₂.length < locals.length
    · rw [List.getElem?_append_left hj2] at hAtJ
      obtain ⟨hu1, k, hNotE, hNe⟩ := hLocalsAvoid xstJ (List.mem_of_getElem? hAtJ)
      have hEqSt := (stackEq_iff _ _).mp (hStJ (hUseEq.symm ▸ hu1)) k
      simp only [lGet_applyLocal, hOff₂ k hNotE] at hEqSt
      exact (hNe hEqSt).elim
    · rw [List.getElem?_append_right (by omega)] at hAtJ
      have hAtOld : (locals'₁ ++ Γ)[j - locals.length]? = some (i, xstJ) := by
        rw [List.getElem?_append_right (by have := hRel.len_eq; omega)]
        have hSub : j - locals.length - locals'₁.length = j - locals'₂.length - locals.length := by
          have := hRel.len_eq; omega
        rw [hSub]; exact hAtJ
      have hMemOld : j - locals.length ∈ stackPositions useStack₁ (locals'₁ ++ Γ) i st₁ := by
        refine mem_stackPositions.mpr ⟨xstJ, hAtOld, fun hu1 => ?_⟩
        have hu2 : useStack₂ i = true := hUseEq.symm ▸ hu1
        rcases hGammaOk hu1 with hNoG | hSA
        · exact (hNoG xstJ (List.mem_of_getElem? hAtJ)).elim
        · exact stackEq_trans (hStJ hu2) (hGammaStEq hu1 hSA)
      rw [hpos, List.mem_singleton] at hMemOld
      have hNlt : ¬ (idx < locals'₁.length) := by have := hRel.len_eq; omega
      simp only [shiftAbove, hNlt, ↓reduceIte]; omega

/-! ### 3.3 Executable Self-Nested β Checkers (`isStackSafeBeta29H` & `checkStackSelfNestedBeta`) -/

/-- Executable stack-aware exploration step for argument of active β `(p, n)`. -/
def betaArgStep (r : RefState) (p n : Nat) (st : Endpoint × FanStack (Option ForkKey)) :
    List (Endpoint × FanStack (Option ForkKey)) × List (Option ForkKey) :=
  let (e, ls) := st
  match Readback.mate r.net e with
  | some (.port i s) =>
    if i == p || i == n then ([], [])
    else match Readback.label r.net i with
    | some .lam => if s == 0 then ([(.port i 2, ls)], []) else ([], [])
    | some .app => if s == 2 then ([(.port i 0, ls), (.port i 1, ls)], []) else ([], [])
    | some .lapp => if s == 0 then ([(.port i 2, ls), (.port i 1, ls)], []) else ([], [])
    | some .frc | some .nfrcPos | some .nfrcNeg =>
      if s == 0 then ([(.port i 1, ls)], []) else if s == 1 then ([(.port i 0, ls)], []) else ([], [])
    | some .dupNeg =>
      if s == 1 then ([(.port i 0, lPush (labelKey r i .dupNeg) false ls)], [])
      else if s == 2 then ([(.port i 0, lPush (labelKey r i .dupNeg) true ls)], [])
      else ([], [])
    | some .dupPos =>
      if s == 0 then
        let k := labelKey r i .dupPos
        match lPop k ls with
        | some (b, ls') => ([(.port i (if b then 2 else 1), ls')], [])
        | none => ([(.port i 1, ls), (.port i 2, ls)], [k])
      else ([], [])
    | _ => ([], [])
  | _ => ([], [])

private def expandBetaArg (r : RefState) (p n : Nat) :
    Nat → List (Endpoint × FanStack (Option ForkKey)) → List (Option ForkKey) →
    List (Endpoint × FanStack (Option ForkKey)) × List (Option ForkKey)
  | 0, acc, exp => (acc, exp)
  | k + 1, acc, exp =>
    let res := acc.map (betaArgStep r p n)
    let nextS := (res.flatMap Prod.fst).filter (fun x => !acc.contains x)
    let nextK := (res.flatMap Prod.snd).filter (fun x => !exp.contains x)
    if nextS.isEmpty && nextK.isEmpty then (acc, exp)
    else expandBetaArg r p n k (acc ++ nextS.eraseDups) (exp ++ nextK.eraseDups)

/-- Executable stack-aware body exploration step tracking `(e, ls, clean, noPop)` so self-nested
    lambdas in the body can be separated from argument binders by stack prefix disjointness! -/
def betaBodyStep (r : RefState) (p n : Nat) (argExp : List (Option ForkKey))
    (st : Endpoint × FanStack (Option ForkKey) × Bool × Bool) :
    List (Endpoint × FanStack (Option ForkKey) × Bool × Bool) :=
  let (e, ls, clean, noPop) := st
  match Readback.mate r.net e with
  | some (.port i s) =>
    if i == p || i == n then []
    else match Readback.label r.net i with
    | some .lam => if s == 0 then [(.port i 2, ls, clean, noPop)] else []
    | some .app => if s == 2 then [(.port i 0, ls, clean, noPop), (.port i 1, ls, clean, noPop)] else []
    | some .lapp => if s == 0 then [(.port i 2, ls, clean, noPop), (.port i 1, ls, clean, noPop)] else []
    | some .frc | some .nfrcPos | some .nfrcNeg =>
      if s == 0 then [(.port i 1, ls, clean, noPop)] else if s == 1 then [(.port i 0, ls, clean, noPop)] else []
    | some .dupNeg =>
      if s == 1 then [(.port i 0, lPush (labelKey r i .dupNeg) false ls, clean, noPop)]
      else if s == 2 then [(.port i 0, lPush (labelKey r i .dupNeg) true ls, clean, noPop)]
      else []
    | some .dupPos =>
      if s == 0 then
        let k := labelKey r i .dupPos
        match lPop k ls with
        | some (b, ls') => [(.port i (if b then 2 else 1), ls', clean, noPop)]
        | none =>
          let clean' := clean && !argExp.contains k
          [(.port i 1, ls, clean', false), (.port i 2, ls, clean', false)]
      else []
    | _ => []
  | _ => []

private def expandBetaBody (r : RefState) (p n : Nat) (argExp : List (Option ForkKey)) :
    Nat → List (Endpoint × FanStack (Option ForkKey) × Bool × Bool) →
    List (Endpoint × FanStack (Option ForkKey) × Bool × Bool)
  | 0, acc => acc
  | k + 1, acc =>
    let nextS := (acc.flatMap (betaBodyStep r p n argExp)).filter (fun x => !acc.contains x)
    if nextS.isEmpty then acc else expandBetaBody r p n argExp k (acc ++ nextS.eraseDups)

/-- Executable witness that there exists a key `k ∉ argExp` where `lGet lsB k ≠ lGet lsA k ++ lGet lsS k`,
    certifying stack-indexed non-capture (`ne_append_right`) for self-nested physical lambdas! -/
def stackDisjointOff (argExp : List (Option ForkKey))
    (lsB lsS lsA : FanStack (Option ForkKey)) : Bool :=
  let ks := (lsB.map Prod.fst ++ lsS.map Prod.fst ++ lsA.map Prod.fst).eraseDups
  ks.any fun k => !argExp.contains k && (lGet lsB k != lGet lsA k ++ lGet lsS k)

/-- Track 29H's exact flat-environment `isStackSafeBeta` checker (reproduced verbatim for clean
    strict-subsumption proofs in Part 4). -/
def betaBodyStep29H (r : RefState) (p n : Nat) (argExp : List (Option ForkKey))
    (st : Endpoint × FanStack (Option ForkKey) × Bool) :
    List (Endpoint × FanStack (Option ForkKey) × Bool) :=
  let (e, ls, clean) := st
  match Readback.mate r.net e with
  | some (.port i s) =>
    if i == p || i == n then []
    else match Readback.label r.net i with
    | some .lam => if s == 0 then [(.port i 2, ls, clean)] else []
    | some .app => if s == 2 then [(.port i 0, ls, clean), (.port i 1, ls, clean)] else []
    | some .lapp => if s == 0 then [(.port i 2, ls, clean), (.port i 1, ls, clean)] else []
    | some .frc | some .nfrcPos | some .nfrcNeg =>
      if s == 0 then [(.port i 1, ls, clean)] else if s == 1 then [(.port i 0, ls, clean)] else []
    | some .dupNeg =>
      if s == 1 then [(.port i 0, lPush (labelKey r i .dupNeg) false ls, clean)]
      else if s == 2 then [(.port i 0, lPush (labelKey r i .dupNeg) true ls, clean)]
      else []
    | some .dupPos =>
      if s == 0 then
        let k := labelKey r i .dupPos
        match lPop k ls with
        | some (b, ls') => [(.port i (if b then 2 else 1), ls', clean)]
        | none =>
          let clean' := clean && !argExp.contains k
          [(.port i 1, ls, clean'), (.port i 2, ls, clean')]
      else []
    | _ => []
  | _ => []

private def expandBetaBody29H (r : RefState) (p n : Nat) (argExp : List (Option ForkKey)) :
    Nat → List (Endpoint × FanStack (Option ForkKey) × Bool) →
    List (Endpoint × FanStack (Option ForkKey) × Bool)
  | 0, acc => acc
  | k + 1, acc =>
    let nextS := (acc.flatMap (betaBodyStep29H r p n argExp)).filter (fun x => !acc.contains x)
    if nextS.isEmpty then acc else expandBetaBody29H r p n argExp k (acc ++ nextS.eraseDups)

def isStackSafeBeta29H (r : RefState) (f : Frame) : Bool :=
  if f.action == beta && !isIdentityBeta f then
    let g := r.net
    let p := f.positiveId
    let n := f.negativeId
    let fuel := 4 * g.nodes.length + 4
    let (argS, argExp) := expandBetaArg r p n fuel [(.port n 1, [])] []
    let bodyS := expandBetaBody29H r p n argExp fuel [(.port p 2, [], true)]
    let argClosed := argS.contains (.port n 1, []) && argS.all fun s =>
      let (kids, ks) := betaArgStep r p n s
      kids.all (argS.contains ·) && ks.all (argExp.contains ·)
    let bodyClosed := bodyS.contains (.port p 2, [], true) && bodyS.all fun s =>
      (betaBodyStep29H r p n argExp s).all (bodyS.contains ·)
    let argAway := argS.all fun (e, _) =>
      match Readback.mate g e with | some (.port i _) => i != p && i != n | _ => true
    let bodyAway := bodyS.all fun (e, ls, clean) =>
      match Readback.mate g e with
      | some (.port i s) =>
        if i == p && s == 1 then clean && argExp.all (fun k => (lGet ls k).isEmpty)
        else i != p && i != n
      | _ => true
    let argBinders := argS.filterMap fun (e, _) =>
      match Readback.mate g e with
      | some (.port i 1) => if Readback.label g i == some Tag.lam then some i else none
      | _ => none
    let lamDisjoint := bodyS.all fun (e, _, _) =>
      match Readback.mate g e with
      | some (.port i 0) => if Readback.label g i == some Tag.lam then !argBinders.contains i else true
      | _ => true
    argClosed && bodyClosed && argAway && bodyAway && lamDisjoint
  else false

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.contains x then dedupNat xs else x :: dedupNat xs

private theorem mem_dedupNat {a : Nat} {l : List Nat} : a ∈ dedupNat l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupNat]
  | cons x xs ih =>
    unfold dedupNat
    cases hc : xs.contains x with
    | true =>
      have hmx : x ∈ xs := List.contains_iff_mem.mp hc
      simp only [↓reduceIte, ih, List.mem_cons]
      exact ⟨.inr, fun h => h.elim (fun eq => eq ▸ hmx) id⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

/-- **Executable Self-Nested Physical-Lambda β Checker (`checkStackSelfNestedBeta`)**:
    Accepts general non-identity `LAM × APP` β-steps EVEN WHEN the SAME physical lambda node `i`
    is entered inside `body` AND referenced inside `arg` (e.g., head-first `C2 C2` Step 5 `8 :: 8 :: Γ`!),
    upgrading overlap lambdas to stack-indexed mode and returning the updated active stack-indexed
    lambda list `some (scoped'.filter (· != p))`! -/
def checkStackSelfNestedBeta (r : RefState) (scopedLams : List Nat) (f : Frame) : Option (List Nat) :=
  if f.action == beta && !isIdentityBeta f then
    let g := r.net
    let p := f.positiveId
    let n := f.negativeId
    let fuel := 4 * g.nodes.length + 4
    let pairA := expandBetaArg r p n fuel [(.port n 1, [])] []
    let argS := pairA.1
    let argExp := pairA.2
    let bodyS := expandBetaBody r p n argExp fuel [(.port p 2, [], true, true)]
    let argClosed := argS.contains (.port n 1, []) && argS.all fun s =>
      let (kids, ks) := betaArgStep r p n s
      kids.all (argS.contains ·) && ks.all (argExp.contains ·)
    let bodyClosed := bodyS.contains (.port p 2, [], true, true) && bodyS.all fun s =>
      (betaBodyStep r p n argExp s).all (bodyS.contains ·)
    let argAway := argS.all fun (e, _) =>
      match Readback.mate g e with | some (.port i _) => i != p && i != n | _ => true
    let bodyAway := bodyS.all fun (e, ls, clean, _) =>
      match Readback.mate g e with
      | some (.port i s) =>
        if i == p && s == 1 then clean && argExp.all (fun k => (lGet ls k).isEmpty)
        else i != p && i != n
      | _ => true
    let substSites := bodyS.filterMap fun (e, ls, _, noPop) =>
      match Readback.mate g e with | some (.port i 1) => if i == p then some (ls, noPop) else none | _ => none
    let argBinders := argS.filterMap fun (e, lsA) =>
      match Readback.mate g e with
      | some (.port i 1) => if Readback.label g i == some .lam then some (i, lsA) else none
      | _ => none
    let bodyLams := bodyS.filterMap fun (e, lsB, _, noPop) =>
      match Readback.mate g e with
      | some (.port i 0) => if Readback.label g i == some .lam then some (i, lsB, noPop) else none
      | _ => none
    let overlap := dedupNat (bodyLams.filterMap fun (i, _, _) =>
      if argBinders.any (fun (j, _) => j == i) then some i else none)
    let scoped' := dedupNat (scopedLams ++ overlap)
    let overlapOk := overlap.all fun i =>
      (scopedLams.contains i || isStackBalancedLamAway r i (some n)) &&
      (bodyLams.all fun (j, lsB, noPopB) =>
        if j == i then
          noPopB &&
          (substSites.all fun (lsS, noPopS) =>
            noPopS &&
            (argBinders.all fun (k, lsA) =>
              if k == i then stackDisjointOff argExp lsB lsS lsA else true))
        else true)
    let scopedArgOk := argBinders.all fun (i, _) =>
      if scoped'.contains i then
        isStackBalancedLamAway r i (some n) ||
        substSites.all (fun (lsS, noPopS) => lsS.isEmpty && noPopS)
      else true
    if argClosed && bodyClosed && argAway && bodyAway && overlapOk && scopedArgOk then
      some (scoped'.filter (· != p))
    else none
  else none

/-! ### 3.4 Stack-Indexed Argument Transfer, Body Substitution & Self-Nested β-Development -/

private theorem stack_arg_transfer [DecidableEq K]
    {useStack₁ useStack₂ : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g p n .lam .app)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hUseEq : ∀ m, m ≠ p → useStack₂ m = useStack₁ m)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (ArgS : Endpoint → FanStack K → Prop) (ArgExp : K → Prop)
    (hArgAway : ∀ e ls i slot, ArgS e ls → g.HasWire e (.port i slot) → i ≠ p ∧ i ≠ n)
    (hArgStep : ∀ e ls i slot tag, ArgS e ls → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
      (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
      (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
      (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls)) ∧
                       (slot = 2 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
        (lPop (keyFn₁ i .dupPos) ls = none →
          ArgExp (keyFn₁ i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)))
    (locals Γ : List (Nat × FanStack K)) (stApp stSubst : FanStack K)
    (hLocalsAvoid : ∀ e ls i xst, ArgS e ls → g.HasWire e (.port i 1) → (i, .lam) ∈ g.nodes →
      (i, xst) ∈ locals →
      useStack₁ i = true ∧ ∃ k, ¬ ArgExp k ∧ lGet xst k ≠ lGet ls k ++ lGet stSubst k)
    (hGammaOk : ∀ e ls i, ArgS e ls → g.HasWire e (.port i 1) → (i, .lam) ∈ g.nodes →
      useStack₁ i = true → (∀ xst, (i, xst) ∉ Γ) ∨ stackEq stSubst stApp = true)
    (fuel : Nat) (locals'₁ locals'₂ : List (Nat × FanStack K))
    (ls stBase₁ stBase₂ : FanStack K) (e e' : Endpoint) (a : Term)
    (hRel : ArgLocalRel ArgExp stApp stSubst locals'₁ locals'₂)
    (hIn : ArgS e ls)
    (hExpAgree : ∀ k, ArgExp k → lGet stBase₂ k = lGet stBase₁ k)
    (hOff₁ : ∀ k, ¬ ArgExp k → lGet stBase₁ k = lGet stApp k)
    (hOff₂ : ∀ k, ¬ ArgExp k → lGet stBase₂ k = lGet stSubst k)
    (hHead : ∀ i s, g.HasWire e (.port i s) → (IdentityBetaContext.after g p n).HasWire e' (.port i s))
    (hit : rawStackRead useStack₁ g keyFn₁ fuel (locals'₁ ++ Γ) (applyLocal ls stBase₁) e = some a) :
    rawStackRead useStack₂ (IdentityBetaContext.after g p n) keyFn₂ fuel
      (locals'₂ ++ locals ++ Γ) (applyLocal ls stBase₂) e' =
      some (a.rename (shiftAbove locals'₁.length locals.length)) := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have hRetain : ∀ {u w : Endpoint}, g.HasWire u w → u.away p n → w.away p n →
      (IdentityBetaContext.after g p n).HasWire u w := fun hw hu hwa =>
    hw.elim (fun m => .inl (contract_retains_wire m hu hwa)) (fun m => .inr (contract_retains_wire m hwa hu))
  induction fuel generalizing locals'₁ locals'₂ ls stBase₁ stBase₂ e e' a with
  | zero => cases hit
  | succ k ih =>
    rw [rawStackRead_succ] at hit
    unfold stackMove at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some target =>
      cases target with
      | pin _ => simp [hm] at hit
      | port i slot =>
        have w : g.HasWire e (.port i slot) := PassiveReadNormal.mate_wire hm
        obtain ⟨hp, hn⟩ := hArgAway e ls i slot hIn w
        simp only [hm] at hit
        cases hlab : Readback.label g i with
        | none =>
          simp only [hlab] at hit
          rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
        | some tag =>
          have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
          have hlt : i < g.nextId := g.lt_nextId_of_mem liveI
          have hNewW := hHead i slot w
          have hNewM := stackMove_of_wire after keyFn₂ hNewW (contract_retains_node liveI hp hn) (applyLocal ls stBase₂)
          rw [hKeySurv i .dupNeg hlt hp hn, hKeySurv i .dupPos hlt hp hn] at hNewM
          have hStep := hArgStep e ls i slot tag hIn w liveI hp hn
          have hNextHead : ∀ (s' : Nat) (ls' : FanStack K), ArgS (.port i s') ls' →
              ∀ m s'', g.HasWire (.port i s') (.port m s'') →
                (IdentityBetaContext.after g p n).HasWire (.port i s') (.port m s'') :=
            fun s' ls' hS' m s'' hw' => hRetain hw' ⟨hp, hn⟩ (hArgAway _ _ m s'' hS' hw')
          simp only [hlab] at hit
          rw [rawStackRead_succ, hNewM]
          cases tag with
          | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
          | frc =>
            rcases slot with _ | s1
            · simp only [classify] at hit ⊢
              have hS1 := (hStep.2.2.2.1 (.inl rfl)).1 rfl
              exact ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 1) (.port i 1) a
                hRel hS1 hExpAgree hOff₁ hOff₂ (hNextHead 1 ls hS1) hit
            · rcases s1 with _ | _
              · simp only [classify] at hit ⊢
                have hS0 := (hStep.2.2.2.1 (.inl rfl)).2 rfl
                exact ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 0) (.port i 0) a
                  hRel hS0 hExpAgree hOff₁ hOff₂ (hNextHead 0 ls hS0) hit
              · simp [classify] at hit
          | nfrcPos =>
            rcases slot with _ | s1
            · simp only [classify] at hit ⊢
              have hS1 := (hStep.2.2.2.1 (.inr (.inl rfl))).1 rfl
              exact ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 1) (.port i 1) a
                hRel hS1 hExpAgree hOff₁ hOff₂ (hNextHead 1 ls hS1) hit
            · rcases s1 with _ | _
              · simp only [classify] at hit ⊢
                have hS0 := (hStep.2.2.2.1 (.inr (.inl rfl))).2 rfl
                exact ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 0) (.port i 0) a
                  hRel hS0 hExpAgree hOff₁ hOff₂ (hNextHead 0 ls hS0) hit
              · simp [classify] at hit
          | nfrcNeg =>
            rcases slot with _ | s1
            · simp only [classify] at hit ⊢
              have hS1 := (hStep.2.2.2.1 (.inr (.inr rfl))).1 rfl
              exact ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 1) (.port i 1) a
                hRel hS1 hExpAgree hOff₁ hOff₂ (hNextHead 1 ls hS1) hit
            · rcases s1 with _ | _
              · simp only [classify] at hit ⊢
                have hS0 := (hStep.2.2.2.1 (.inr (.inr rfl))).2 rfl
                exact ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 0) (.port i 0) a
                  hRel hS0 hExpAgree hOff₁ hOff₂ (hNextHead 0 ls hS0) hit
              · simp [classify] at hit
          | lam =>
            rcases slot with _ | s1
            · simp only [classify] at hit ⊢
              obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hS2 := hStep.1 rfl rfl
              have hRec := ih ((i, applyLocal ls stBase₁) :: locals'₁) ((i, applyLocal ls stBase₂) :: locals'₂)
                ls stBase₁ stBase₂ (.port i 2) (.port i 2) body
                (argLocalRel_cons hRel hExpAgree hOff₁ hOff₂) hS2 hExpAgree hOff₁ hOff₂ (hNextHead 2 ls hS2) hB
              simp only [List.cons_append, List.length_cons, ← liftRename_shiftAbove] at hRec
              rw [hRec]; rfl
            · rcases s1 with _ | _
              · simp only [classify] at hit ⊢
                cases hpos : stackPositions useStack₁ (locals'₁ ++ Γ) i (applyLocal ls stBase₁) with
                | nil => simp [hpos] at hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => simp [hpos] at hit
                  | nil =>
                    rw [hpos] at hit; dsimp only at hit; cases hit
                    rw [stackPositions_weaken_selfNested useStack₁ useStack₂ (hUseEq i hp) hRel hExpAgree hOff₁ hOff₂
                      (fun xst hx => hLocalsAvoid e ls i xst hIn w liveI hx)
                      (fun hu => hGammaOk e ls i hIn w liveI hu) hpos]; rfl
              · simp [classify] at hit
          | app =>
            rcases slot with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit ⊢
                  obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                  obtain ⟨hS0, hS1⟩ := hStep.2.1 rfl rfl
                  rw [ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 0) (.port i 0) fn
                        hRel hS0 hExpAgree hOff₁ hOff₂ (hNextHead 0 ls hS0) hF,
                      ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 1) (.port i 1) arg
                        hRel hS1 hExpAgree hOff₁ hOff₂ (hNextHead 1 ls hS1) hA]; rfl
                · simp [classify] at hit
          | lapp =>
            rcases slot with _ | _
            · simp only [classify] at hit ⊢
              obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
              obtain ⟨hS2, hS1⟩ := hStep.2.2.1 rfl rfl
              rw [ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 2) (.port i 2) fn
                    hRel hS2 hExpAgree hOff₁ hOff₂ (hNextHead 2 ls hS2) hF,
                  ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 1) (.port i 1) arg
                    hRel hS1 hExpAgree hOff₁ hOff₂ (hNextHead 1 ls hS1) hA]; rfl
            · simp [classify] at hit
          | dupNeg =>
            rcases slot with _ | s1
            · simp at hit
            · rcases s1 with _ | s2
              · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                rw [rawStackRead_congr (envStackEq_refl _) (applyLocal_lPush_eq ls stBase₁ _ false)] at hit
                rw [rawStackRead_congr (envStackEq_refl _) (applyLocal_lPush_eq ls stBase₂ _ false)]
                have hS0 := (hStep.2.2.2.2.1 rfl).1 rfl
                exact ih locals'₁ locals'₂ _ stBase₁ stBase₂ (.port i 0) (.port i 0) a
                  hRel hS0 hExpAgree hOff₁ hOff₂ (hNextHead 0 _ hS0) hit
              · rcases s2 with _ | _
                · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit ⊢
                  rw [rawStackRead_congr (envStackEq_refl _) (applyLocal_lPush_eq ls stBase₁ _ true)] at hit
                  rw [rawStackRead_congr (envStackEq_refl _) (applyLocal_lPush_eq ls stBase₂ _ true)]
                  have hS0 := (hStep.2.2.2.2.1 rfl).2 rfl
                  exact ih locals'₁ locals'₂ _ stBase₁ stBase₂ (.port i 0) (.port i 0) a
                    hRel hS0 hExpAgree hOff₁ hOff₂ (hNextHead 0 _ hS0) hit
                · simp at hit
          | dupPos =>
            rcases slot with _ | _
            · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
              cases hPop : lPop (keyFn₁ i .dupPos) ls with
              | some res =>
                rcases res with ⟨b, ls'⟩
                obtain ⟨stA1, hPop1, hEq1⟩ := applyLocal_lPop_some_eq hPop stBase₁
                obtain ⟨stA2, hPop2, hEq2⟩ := applyLocal_lPop_some_eq hPop stBase₂
                rw [hPop1] at hit; rw [hPop2]; dsimp only at hit ⊢
                rw [rawStackRead_congr (envStackEq_refl _) hEq1] at hit
                rw [rawStackRead_congr (envStackEq_refl _) hEq2]
                have hS := (hStep.2.2.2.2.2 rfl rfl).1 b ls' hPop
                exact ih locals'₁ locals'₂ ls' stBase₁ stBase₂
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) a
                  hRel hS hExpAgree hOff₁ hOff₂ (hNextHead _ ls' hS) hit
              | none =>
                obtain ⟨hExp, hS1, hS2⟩ := (hStep.2.2.2.2.2 rfl rfl).2 hPop
                obtain ⟨hAt1, hSet1⟩ := applyLocal_lPop_none_eq hPop stBase₁
                obtain ⟨hAt2, hSet2⟩ := applyLocal_lPop_none_eq hPop stBase₂
                have hGet12 : lGet (applyLocal ls stBase₂) (keyFn₁ i .dupPos) =
                    lGet (applyLocal ls stBase₁) (keyFn₁ i .dupPos) := by
                  rw [hAt2, hAt1, hExpAgree _ hExp]
                unfold lPop at hit ⊢
                rw [hGet12]
                cases hTop : lGet (applyLocal ls stBase₁) (keyFn₁ i .dupPos) with
                | nil => simp [hTop] at hit
                | cons b tail =>
                  simp only [hTop] at hit ⊢
                  rw [rawStackRead_congr (envStackEq_refl _) (hSet1 tail)] at hit
                  rw [rawStackRead_congr (envStackEq_refl _) (hSet2 tail)]
                  have hAgree' : ∀ k', ArgExp k' →
                      lGet (lSet stBase₂ (keyFn₁ i .dupPos) tail) k' =
                      lGet (lSet stBase₁ (keyFn₁ i .dupPos) tail) k' := by
                    intro k' hk'; rw [lGet_lSet, lGet_lSet]
                    split <;> simp [hExpAgree k' hk']
                  have hOff1' : ∀ k', ¬ ArgExp k' → lGet (lSet stBase₁ (keyFn₁ i .dupPos) tail) k' = lGet stApp k' := by
                    intro k' hk'; rw [lGet_lSet, if_neg (fun (eq : k' = _) => hk' (eq ▸ hExp))]; exact hOff₁ k' hk'
                  have hOff2' : ∀ k', ¬ ArgExp k' → lGet (lSet stBase₂ (keyFn₁ i .dupPos) tail) k' = lGet stSubst k' := by
                    intro k' hk'; rw [lGet_lSet, if_neg (fun (eq : k' = _) => hk' (eq ▸ hExp))]; exact hOff₂ k' hk'
                  cases b with
                  | false =>
                    exact ih locals'₁ locals'₂ ls _ _ (.port i 1) (.port i 1) a
                      hRel hS1 hAgree' hOff1' hOff2' (hNextHead 1 ls hS1) hit
                  | true =>
                    exact ih locals'₁ locals'₂ ls _ _ (.port i 2) (.port i 2) a
                      hRel hS2 hAgree' hOff1' hOff2' (hNextHead 2 ls hS2) hit
            · simp at hit

private theorem stack_body_substitute [DecidableEq K]
    {useStack₁ useStack₂ : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g p n .lam .app)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hUseEq : ∀ m, m ≠ p → useStack₂ m = useStack₁ m)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (ArgS : Endpoint → FanStack K → Prop) (ArgExp : K → Prop)
    (BodyS : Endpoint → FanStack K → Bool → Bool → Prop)
    (hArgSeed : ArgS (.port n 1) [])
    (hArgAway : ∀ e ls i slot, ArgS e ls → g.HasWire e (.port i slot) → i ≠ p ∧ i ≠ n)
    (hArgStep : ∀ e ls i slot tag, ArgS e ls → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
      (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
      (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
      (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls)) ∧
                       (slot = 2 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
        (lPop (keyFn₁ i .dupPos) ls = none →
          ArgExp (keyFn₁ i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)))
    (hBodyAway : ∀ e ls clean noPop i slot, BodyS e ls clean noPop → g.HasWire e (.port i slot) →
      (i = p ∧ slot = 1 ∧ clean = true ∧ ∀ k, ArgExp k → lGet ls k = []) ∨ (i ≠ p ∧ i ≠ n))
    (hBodyStep : ∀ e ls clean noPop i slot tag, BodyS e ls clean noPop → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → BodyS (.port i 2) ls clean noPop) ∧
      (tag = .app → slot = 2 → BodyS (.port i 0) ls clean noPop ∧ BodyS (.port i 1) ls clean noPop) ∧
      (tag = .lapp → slot = 0 → BodyS (.port i 2) ls clean noPop ∧ BodyS (.port i 1) ls clean noPop) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → BodyS (.port i 1) ls clean noPop) ∧ (slot = 1 → BodyS (.port i 0) ls clean noPop)) ∧
      (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls) clean noPop) ∧
                       (slot = 2 → BodyS (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls) clean noPop)) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → BodyS (.port i (if b then 2 else 1)) ls' clean noPop) ∧
        (lPop (keyFn₁ i .dupPos) ls = none →
          ∃ clean', (clean' = true → clean = true ∧ ¬ ArgExp (keyFn₁ i .dupPos)) ∧
            BodyS (.port i 1) ls clean' false ∧ BodyS (.port i 2) ls clean' false)))
    (hOverlap : ∀ eb lsB clB npB i, BodyS eb lsB clB npB → g.HasWire eb (.port i 0) → (i, .lam) ∈ g.nodes →
      ∀ ea lsA, ArgS ea lsA → g.HasWire ea (.port i 1) →
      ∀ es lsS clS npS, BodyS es lsS clS npS → g.HasWire es (.port p 1) →
      useStack₁ i = true ∧ npB = true ∧ npS = true ∧
      ∃ k, ¬ ArgExp k ∧ lGet lsB k ≠ lGet lsA k ++ lGet lsS k)
    {argFuel : Nat} {Γ : List (Nat × FanStack K)} {stApp : FanStack K} {a : Term}
    (hFreshΓ : ∀ xst, (p, xst) ∉ Γ)
    (hGammaOk : ∀ ea lsA i, ArgS ea lsA → g.HasWire ea (.port i 1) → (i, .lam) ∈ g.nodes →
      useStack₁ i = true →
      (∀ xst, (i, xst) ∉ Γ) ∨
      (∀ es lsS clS npS, BodyS es lsS clS npS → g.HasWire es (.port p 1) → lsS = [] ∧ npS = true))
    (argHit : rawStackRead useStack₁ g keyFn₁ argFuel Γ stApp (.port n 1) = some a)
    (fuel : Nat) (locals : List (Nat × FanStack K)) (ls : FanStack K) (clean noPop : Bool)
    (stBase : FanStack K) (e e' : Endpoint) (t : Term)
    (hIn : BodyS e ls clean noPop)
    (hClean : clean = true → ∀ k, ArgExp k → lGet stBase k = lGet stApp k)
    (hNoPop : noPop = true → stackEq stBase stApp = true)
    (hFreshLoc : ∀ xst, (p, xst) ∉ locals)
    (hLocalsBody : ∀ x xst, (x, xst) ∈ locals →
      ∃ eb lsB clB npB, BodyS eb lsB clB npB ∧ g.HasWire eb (.port x 0) ∧ (x, .lam) ∈ g.nodes ∧
        (npB = true → stackEq xst (applyLocal lsB stApp) = true))
    (hLink : (g.HasWire e (.port p 1) → e' = e ∧ e.away p n) ∧
             (∀ i s, g.HasWire e (.port i s) → i ≠ p → i ≠ n → (IdentityBetaContext.after g p n).HasWire e' (.port i s)))
    (hit : rawStackRead useStack₁ g keyFn₁ fuel (locals ++ (p, stApp) :: Γ) (applyLocal ls stBase) e = some t) :
    ∃ fuel', rawStackRead useStack₂ (IdentityBetaContext.after g p n) keyFn₂ fuel'
      (locals ++ Γ) (applyLocal ls stBase) e' =
      some (t.substitute (NativeBetaBodySubstitution.replacement a locals.length)) := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have hRetain : ∀ {u w : Endpoint}, g.HasWire u w → u.away p n → w.away p n →
      (IdentityBetaContext.after g p n).HasWire u w := fun hw hu hwa =>
    hw.elim (fun m => .inl (contract_retains_wire m hu hwa)) (fun m => .inr (contract_retains_wire m hwa hu))
  have mkChildLink : ∀ (c : Endpoint), c.away p n →
      (g.HasWire c (.port p 1) → c = c ∧ c.away p n) ∧
      (∀ m s, g.HasWire c (.port m s) → m ≠ p → m ≠ n → (IdentityBetaContext.after g p n).HasWire c (.port m s)) :=
    fun c hc => ⟨fun _ => ⟨rfl, hc⟩, fun m s hw hmp hmn => hRetain hw hc ⟨hmp, hmn⟩⟩
  induction fuel generalizing locals ls clean noPop stBase e e' t with
  | zero => cases hit
  | succ k ih =>
    rw [rawStackRead_succ] at hit
    unfold stackMove at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some target =>
      cases target with
      | pin _ => simp [hm] at hit
      | port i slot =>
        have w : g.HasWire e (.port i slot) := PassiveReadNormal.mate_wire hm
        simp only [hm] at hit
        rcases hBodyAway e ls clean noPop i slot hIn w with ⟨rfl, rfl, hClTrue, hLsEmpty⟩ | ⟨hp, hn⟩
        · -- Binder leaf `(.port p 1)`: substitute `arg` across seam 1!
          rw [ReadbackSockets.label_of_mem reg live.2.1] at hit
          simp only [classify] at hit
          cases hpos : stackPositions useStack₁ (locals ++ (i, stApp) :: Γ) i (applyLocal ls stBase) with
          | nil => simp [hpos] at hit
          | cons idx tl =>
            cases tl with
            | cons _ _ => simp [hpos] at hit
            | nil =>
              rw [hpos] at hit; dsimp only at hit; cases hit
              have hIdxEq : idx = locals.length := stackPositions_cut_eq useStack₁ hFreshLoc hFreshΓ hpos
              subst hIdxEq
              obtain ⟨rfl, heAway⟩ := hLink.1 w
              let stSubst := applyLocal ls stBase
              have hExpMatch : ∀ k, ArgExp k → lGet stSubst k = lGet stApp k := by
                intro k hk
                simp only [stSubst, lGet_applyLocal, hLsEmpty k hk, List.nil_append, hClean hClTrue k hk]
              have hArgHead : ∀ m s, g.HasWire (.port n 1) (.port m s) →
                  (IdentityBetaContext.after g i n).HasWire e' (.port m s) := fun m s hwm =>
                NativeResidualBetaNonDirect.seam wf live 1 (.inl rfl) w.symm hwm heAway (hArgAway _ _ m s hArgSeed hwm)
              have hLocAv : ∀ ea lsA m xst, ArgS ea lsA → g.HasWire ea (.port m 1) → (m, .lam) ∈ g.nodes →
                  (m, xst) ∈ locals →
                  useStack₁ m = true ∧ ∃ k, ¬ ArgExp k ∧ lGet xst k ≠ lGet lsA k ++ lGet stSubst k := by
                intro ea lsA m xst hSa hwa hMLive hInLoc
                obtain ⟨eb, lsB, clB, npB, hSb, hwb, _, hStB⟩ := hLocalsBody m xst hInLoc
                obtain ⟨hUm, rfl, rfl, k, hNotE, hNe⟩ := hOverlap eb lsB clB npB m hSb hwb hMLive ea lsA hSa hwa e' ls clean noPop hIn w
                refine ⟨hUm, k, hNotE, ?_⟩
                have hX : lGet xst k = lGet lsB k ++ lGet stApp k := by
                  rw [(stackEq_iff _ _).mp (hStB rfl) k, lGet_applyLocal]
                have hS : lGet stSubst k = lGet ls k ++ lGet stApp k := by
                  simp only [stSubst, lGet_applyLocal, (stackEq_iff _ _).mp (hNoPop rfl) k]
                rw [hX, hS, ← List.append_assoc]
                exact ne_append_right hNe
              have hGamOk : ∀ ea lsA m, ArgS ea lsA → g.HasWire ea (.port m 1) → (m, .lam) ∈ g.nodes →
                  useStack₁ m = true → (∀ xst, (m, xst) ∉ Γ) ∨ stackEq stSubst stApp = true := by
                intro ea lsA m hSa hwa hMLive hUm
                rcases hGammaOk ea lsA m hSa hwa hMLive hUm with hNoG | hEmptyS
                · exact .inl hNoG
                · right
                  obtain ⟨rfl, rfl⟩ := hEmptyS e' ls clean noPop hIn w
                  exact stackEq_trans (applyLocal_nil_eq stBase) (hNoPop rfl)
              have hArgHit' : rawStackRead useStack₁ g keyFn₁ argFuel ([] ++ Γ) (applyLocal [] stApp) (.port n 1) = some a := by
                rw [List.nil_append, rawStackRead_congr (envStackEq_refl _) (applyLocal_nil_eq stApp)]
                exact argHit
              have hTr := stack_arg_transfer wf live keyFn₁ keyFn₂ hUseEq hKeySurv ArgS ArgExp hArgAway hArgStep
                locals Γ stApp stSubst hLocAv hGamOk argFuel [] [] [] stApp stSubst (.port n 1) e' a
                (argLocalRel_nil ArgExp stApp stSubst) hArgSeed hExpMatch (fun _ _ => rfl) (fun _ _ => rfl) hArgHead hArgHit'
              rw [List.nil_append, List.length_nil, shiftAbove_zero,
                rawStackRead_congr (envStackEq_refl _) (applyLocal_nil_eq stSubst)] at hTr
              refine ⟨argFuel, ?_⟩
              simpa only [Term.substitute, NativeBetaBodySubstitution.replacement_cut] using hTr
        · -- Surviving node `i ∉ {p, n}`
          cases hlab : Readback.label g i with
          | none =>
            simp only [hlab] at hit
            rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
          | some tag =>
            have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
            have hlt : i < g.nextId := g.lt_nextId_of_mem liveI
            have hNewW := hLink.2 i slot w hp hn
            have hNewM := stackMove_of_wire after keyFn₂ hNewW (contract_retains_node liveI hp hn) (applyLocal ls stBase)
            rw [hKeySurv i .dupNeg hlt hp hn, hKeySurv i .dupPos hlt hp hn] at hNewM
            have hStep := hBodyStep e ls clean noPop i slot tag hIn w liveI hp hn
            simp only [hlab] at hit
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
            | frc =>
              rcases slot with _ | s1
              · simp only [classify] at hit
                obtain ⟨f', hRec⟩ := ih locals ls clean noPop stBase (.port i 1) (.port i 1) t
                  ((hStep.2.2.2.1 (.inl rfl)).1 rfl) hClean hNoPop hFreshLoc hLocalsBody (mkChildLink (.port i 1) ⟨hp, hn⟩) hit
                exact ⟨f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit
                  obtain ⟨f', hRec⟩ := ih locals ls clean noPop stBase (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.1 (.inl rfl)).2 rfl) hClean hNoPop hFreshLoc hLocalsBody (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
                · simp [classify] at hit
            | nfrcPos =>
              rcases slot with _ | s1
              · simp only [classify] at hit
                obtain ⟨f', hRec⟩ := ih locals ls clean noPop stBase (.port i 1) (.port i 1) t
                  ((hStep.2.2.2.1 (.inr (.inl rfl))).1 rfl) hClean hNoPop hFreshLoc hLocalsBody (mkChildLink (.port i 1) ⟨hp, hn⟩) hit
                exact ⟨f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit
                  obtain ⟨f', hRec⟩ := ih locals ls clean noPop stBase (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.1 (.inr (.inl rfl))).2 rfl) hClean hNoPop hFreshLoc hLocalsBody (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
                · simp [classify] at hit
            | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [classify] at hit
                obtain ⟨f', hRec⟩ := ih locals ls clean noPop stBase (.port i 1) (.port i 1) t
                  ((hStep.2.2.2.1 (.inr (.inr rfl))).1 rfl) hClean hNoPop hFreshLoc hLocalsBody (mkChildLink (.port i 1) ⟨hp, hn⟩) hit
                exact ⟨f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit
                  obtain ⟨f', hRec⟩ := ih locals ls clean noPop stBase (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.1 (.inr (.inr rfl))).2 rfl) hClean hNoPop hFreshLoc hLocalsBody (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
                · simp [classify] at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [classify] at hit
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hFreshLoc' : ∀ xst, (p, xst) ∉ (i, applyLocal ls stBase) :: locals := by
                  intro xst hm'
                  rcases List.mem_cons.mp hm' with hEq | htl
                  · exact hp (Prod.mk.inj hEq).1.symm
                  · exact hFreshLoc xst htl
                have hLocBody' : ∀ x xst, (x, xst) ∈ (i, applyLocal ls stBase) :: locals →
                    ∃ eb lsB clB npB, BodyS eb lsB clB npB ∧ g.HasWire eb (.port x 0) ∧ (x, .lam) ∈ g.nodes ∧
                      (npB = true → stackEq xst (applyLocal lsB stApp) = true) := by
                  intro x xst hm'
                  rcases List.mem_cons.mp hm' with hEq | htl
                  · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                    refine ⟨e, ls, clean, noPop, hIn, w, liveI, fun hNP => ?_⟩
                    rw [stackEq_iff]; intro l
                    rw [lGet_applyLocal, lGet_applyLocal, (stackEq_iff _ _).mp (hNoPop hNP) l]
                  · exact hLocalsBody x xst htl
                obtain ⟨f', hRec⟩ := ih ((i, applyLocal ls stBase) :: locals) ls clean noPop stBase
                  (.port i 2) (.port i 2) body (hStep.1 rfl rfl) hClean hNoPop hFreshLoc' hLocBody'
                  (mkChildLink (.port i 2) ⟨hp, hn⟩) hB
                refine ⟨f' + 1, ?_⟩
                rw [rawStackRead_succ, hNewM]
                simp only [classify, List.cons_append, List.length_cons] at hRec ⊢
                rw [hRec]; rfl
              · rcases s1 with _ | _
                · simp only [classify] at hit
                  cases hpos : stackPositions useStack₁ (locals ++ (p, stApp) :: Γ) i (applyLocal ls stBase) with
                  | nil => simp [hpos] at hit
                  | cons idx tl =>
                    cases tl with
                    | cons _ _ => simp [hpos] at hit
                    | nil =>
                      rw [hpos] at hit; dsimp only at hit; cases hit
                      obtain ⟨hNeLen, hDel⟩ := stackPositions_delete useStack₁ useStack₂ hp (hUseEq i hp) hpos
                      refine ⟨1, ?_⟩
                      rw [rawStackRead_succ, hNewM]
                      simp only [classify, hDel, Term.substitute,
                        NativeBetaBodySubstitution.replacement_other a hNeLen]
                · simp [classify] at hit
            | app =>
              rcases slot with _ | s1
              · simp [classify] at hit
              · rcases s1 with _ | s2
                · simp [classify] at hit
                · rcases s2 with _ | _
                  · simp only [classify] at hit
                    obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                    obtain ⟨hS0, hS1⟩ := hStep.2.1 rfl rfl
                    obtain ⟨f1, rF⟩ := ih locals ls clean noPop stBase (.port i 0) (.port i 0) fn
                      hS0 hClean hNoPop hFreshLoc hLocalsBody (mkChildLink (.port i 0) ⟨hp, hn⟩) hF
                    obtain ⟨f2, rA⟩ := ih locals ls clean noPop stBase (.port i 1) (.port i 1) arg
                      hS1 hClean hNoPop hFreshLoc hLocalsBody (mkChildLink (.port i 1) ⟨hp, hn⟩) hA
                    refine ⟨max f1 f2 + 1, ?_⟩
                    rw [rawStackRead_succ, hNewM]
                    simp only [classify, Term.substitute,
                      rawStackRead_mono rF (Nat.le_max_left f1 f2),
                      rawStackRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some, Option.map_some]
                  · simp [classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [classify] at hit
                obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                obtain ⟨hS2, hS1⟩ := hStep.2.2.1 rfl rfl
                obtain ⟨f1, rF⟩ := ih locals ls clean noPop stBase (.port i 2) (.port i 2) fn
                  hS2 hClean hNoPop hFreshLoc hLocalsBody (mkChildLink (.port i 2) ⟨hp, hn⟩) hF
                obtain ⟨f2, rA⟩ := ih locals ls clean noPop stBase (.port i 1) (.port i 1) arg
                  hS1 hClean hNoPop hFreshLoc hLocalsBody (mkChildLink (.port i 1) ⟨hp, hn⟩) hA
                refine ⟨max f1 f2 + 1, ?_⟩
                rw [rawStackRead_succ, hNewM]
                simp only [classify, Term.substitute,
                  rawStackRead_mono rF (Nat.le_max_left f1 f2),
                  rawStackRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some, Option.map_some]
              · simp [classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · simp at hit
              · rcases s1 with _ | s2
                · simp only [beq_self_eq_true, ↓reduceIte] at hit
                  rw [rawStackRead_congr (envStackEq_refl _) (applyLocal_lPush_eq ls stBase _ false)] at hit
                  obtain ⟨f', hRec⟩ := ih locals _ clean noPop stBase (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.2.1 rfl).1 rfl) hClean hNoPop hFreshLoc hLocalsBody (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  refine ⟨f' + 1, ?_⟩
                  rw [rawStackRead_succ, hNewM]
                  simp only [beq_self_eq_true, ↓reduceIte]
                  rw [rawStackRead_congr (envStackEq_refl _) (applyLocal_lPush_eq ls stBase _ false)]
                  exact hRec
                · rcases s2 with _ | _
                  · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                    rw [rawStackRead_congr (envStackEq_refl _) (applyLocal_lPush_eq ls stBase _ true)] at hit
                    obtain ⟨f', hRec⟩ := ih locals _ clean noPop stBase (.port i 0) (.port i 0) t
                      ((hStep.2.2.2.2.1 rfl).2 rfl) hClean hNoPop hFreshLoc hLocalsBody (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                    refine ⟨f' + 1, ?_⟩
                    rw [rawStackRead_succ, hNewM]
                    simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                    rw [rawStackRead_congr (envStackEq_refl _) (applyLocal_lPush_eq ls stBase _ true)]
                    exact hRec
                  · simp at hit
            | dupPos =>
              rcases slot with _ | _
              · simp only [beq_self_eq_true, ↓reduceIte] at hit
                cases hPop : lPop (keyFn₁ i .dupPos) ls with
                | some res =>
                  rcases res with ⟨b, ls'⟩
                  obtain ⟨stA, hPopA, hEqA⟩ := applyLocal_lPop_some_eq hPop stBase
                  rw [hPopA] at hit; dsimp only at hit
                  rw [rawStackRead_congr (envStackEq_refl _) hEqA] at hit
                  obtain ⟨f', hRec⟩ := ih locals ls' clean noPop stBase
                    (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) t
                    ((hStep.2.2.2.2.2 rfl rfl).1 b ls' hPop) hClean hNoPop hFreshLoc hLocalsBody
                    (mkChildLink (.port i (if b then 2 else 1)) ⟨hp, hn⟩) hit
                  refine ⟨f' + 1, ?_⟩
                  rw [rawStackRead_succ, hNewM]
                  simp only [beq_self_eq_true, ↓reduceIte, hPopA]
                  rw [rawStackRead_congr (envStackEq_refl _) hEqA]; exact hRec
                | none =>
                  obtain ⟨clean', hCl', hS1, hS2⟩ := (hStep.2.2.2.2.2 rfl rfl).2 hPop
                  obtain ⟨hAtB, hSetB⟩ := applyLocal_lPop_none_eq hPop stBase
                  unfold lPop at hit
                  cases hTop : lGet (applyLocal ls stBase) (keyFn₁ i .dupPos) with
                  | nil => simp [hTop] at hit
                  | cons b tail =>
                    simp only [hTop] at hit
                    rw [rawStackRead_congr (envStackEq_refl _) (hSetB tail)] at hit
                    have hClean' : clean' = true → ∀ k', ArgExp k' →
                        lGet (lSet stBase (keyFn₁ i .dupPos) tail) k' = lGet stApp k' := by
                      intro hct k' hk'
                      obtain ⟨hcl, hneK⟩ := hCl' hct
                      rw [lGet_lSet, if_neg (fun (eq : k' = keyFn₁ i .dupPos) => hneK (eq ▸ hk'))]
                      exact hClean hcl k' hk'
                    have hSb : BodyS (.port i (if b then 2 else 1)) ls clean' false := by
                      cases b with | false => exact hS1 | true => exact hS2
                    obtain ⟨f', hRec⟩ := ih locals ls clean' false (lSet stBase (keyFn₁ i .dupPos) tail)
                      (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) t
                      hSb hClean' (fun h => by cases h) hFreshLoc hLocalsBody
                      (mkChildLink (.port i (if b then 2 else 1)) ⟨hp, hn⟩) hit
                    refine ⟨f' + 1, ?_⟩
                    rw [rawStackRead_succ, hNewM]
                    simp only [beq_self_eq_true, ↓reduceIte]
                    unfold lPop
                    simp only [hTop]
                    rw [rawStackRead_congr (envStackEq_refl _) (hSetB tail)]; exact hRec
              · simp at hit

/-- Avoidance invariant for lambdas certified away from `(.port n 2)` by `isStackBalancedLamAway r j (some n)`. -/
private def AvoidInv [DecidableEq K] (g : Net Tag) (AvoidN : Nat → Prop)
    (AvoidReach : Nat → Endpoint → FanStack K → Bool → Prop)
    (env : List (Nat × FanStack K)) (st : FanStack K) (e : Endpoint) : Prop :=
  ∀ j, AvoidN j →
    (∀ xst, (j, xst) ∉ env) ∨
    ((j, .lam) ∈ g.nodes ∧ ∃ ls np stB, AvoidReach j e ls np ∧ stackEq st (applyLocal ls stB) = true)

/-- **Core Self-Nested Physical-Lambda β-Development Theorem (`stack_beta_develop`)**:
    Develops ALL visible occurrences of `(p, n)` along `Steps Term.Beta` under stack-indexed binder
    environments `rawStackRead`, handling self-nested physical lambdas (`8 :: 8 :: Γ`!), live root
    `.dupPos` fans, AND `useStack` dropping of the contracted lambda `p`! -/
theorem stack_beta_develop [DecidableEq K]
    {useStack₁ useStack₂ : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g p n .lam .app)
    (nonIdent : ¬ g.HasWire (.port p 1) (.port p 2))
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hUseEq : ∀ m, m ≠ p → useStack₂ m = useStack₁ m)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (ArgS : Endpoint → FanStack K → Prop) (ArgExp : K → Prop)
    (BodyS : Endpoint → FanStack K → Bool → Bool → Prop)
    (AvoidN : Nat → Prop) (AvoidReach : Nat → Endpoint → FanStack K → Bool → Prop)
    (hArgSeed : ArgS (.port n 1) [])
    (hBodySeed : BodyS (.port p 2) [] true true)
    (hArgAway : ∀ e ls i slot, ArgS e ls → g.HasWire e (.port i slot) → i ≠ p ∧ i ≠ n)
    (hArgStep : ∀ e ls i slot tag, ArgS e ls → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
      (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
      (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
      (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls)) ∧
                       (slot = 2 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
        (lPop (keyFn₁ i .dupPos) ls = none →
          ArgExp (keyFn₁ i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)))
    (hBodyAway : ∀ e ls clean noPop i slot, BodyS e ls clean noPop → g.HasWire e (.port i slot) →
      (i = p ∧ slot = 1 ∧ clean = true ∧ ∀ k, ArgExp k → lGet ls k = []) ∨ (i ≠ p ∧ i ≠ n))
    (hBodyStep : ∀ e ls clean noPop i slot tag, BodyS e ls clean noPop → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → BodyS (.port i 2) ls clean noPop) ∧
      (tag = .app → slot = 2 → BodyS (.port i 0) ls clean noPop ∧ BodyS (.port i 1) ls clean noPop) ∧
      (tag = .lapp → slot = 0 → BodyS (.port i 2) ls clean noPop ∧ BodyS (.port i 1) ls clean noPop) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → BodyS (.port i 1) ls clean noPop) ∧ (slot = 1 → BodyS (.port i 0) ls clean noPop)) ∧
      (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls) clean noPop) ∧
                       (slot = 2 → BodyS (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls) clean noPop)) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → BodyS (.port i (if b then 2 else 1)) ls' clean noPop) ∧
        (lPop (keyFn₁ i .dupPos) ls = none →
          ∃ clean', (clean' = true → clean = true ∧ ¬ ArgExp (keyFn₁ i .dupPos)) ∧
            BodyS (.port i 1) ls clean' false ∧ BodyS (.port i 2) ls clean' false)))
    (hOverlap : ∀ eb lsB clB npB i, BodyS eb lsB clB npB → g.HasWire eb (.port i 0) → (i, .lam) ∈ g.nodes →
      ∀ ea lsA, ArgS ea lsA → g.HasWire ea (.port i 1) →
      ∀ es lsS clS npS, BodyS es lsS clS npS → g.HasWire es (.port p 1) →
      useStack₁ i = true ∧ npB = true ∧ npS = true ∧
      ∃ k, ¬ ArgExp k ∧ lGet lsB k ≠ lGet lsA k ++ lGet lsS k)
    (hAvoidSeed : ∀ j, AvoidN j → AvoidReach j (.port j 2) [] true)
    (hAvoidStep : ∀ j, AvoidN j → ∀ e ls np i slot tag, AvoidReach j e ls np →
      g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes → i ≠ j →
      (tag = .lam → slot = 0 → AvoidReach j (.port i 2) ls np) ∧
      (tag = .app → slot = 2 → AvoidReach j (.port i 0) ls np ∧ AvoidReach j (.port i 1) ls np) ∧
      (tag = .lapp → slot = 0 → AvoidReach j (.port i 2) ls np ∧ AvoidReach j (.port i 1) ls np) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → AvoidReach j (.port i 1) ls np) ∧ (slot = 1 → AvoidReach j (.port i 0) ls np)) ∧
      (tag = .dupNeg → (slot = 1 → AvoidReach j (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls) np) ∧
                       (slot = 2 → AvoidReach j (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls) np)) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → AvoidReach j (.port i (if b then 2 else 1)) ls' np) ∧
        (lPop (keyFn₁ i .dupPos) ls = none → AvoidReach j (.port i 1) ls false ∧ AvoidReach j (.port i 2) ls false)))
    (hAvoidNoN : ∀ j, AvoidN j → ∀ e ls np, AvoidReach j e ls np → ¬ g.HasWire e (.port n 2))
    (hScopedArg : ∀ ea lsA i, ArgS ea lsA → g.HasWire ea (.port i 1) → (i, .lam) ∈ g.nodes →
      useStack₁ i = true →
      AvoidN i ∨ (∀ es lsS clS npS, BodyS es lsS clS npS → g.HasWire es (.port p 1) → lsS = [] ∧ npS = true))
    (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K) (e : Endpoint) (v : Term)
    (hFresh : ∀ xst, (p, xst) ∉ env) (hAway : e.away p n)
    (hAvInv : AvoidInv g AvoidN AvoidReach env st e)
    (hit : rawStackRead useStack₁ g keyFn₁ fuel env st e = some v) :
    ∃ count w, Steps Term.Beta count v w ∧
      ∃ fuel', rawStackRead useStack₂ (IdentityBetaContext.after g p n) keyFn₂ fuel' env st e = some w := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have hRetain : ∀ {u w : Endpoint}, g.HasWire u w → u.away p n → w.away p n →
      (IdentityBetaContext.after g p n).HasWire u w := fun hw hu hwa =>
    hw.elim (fun m => .inl (contract_retains_wire m hu hwa)) (fun m => .inr (contract_retains_wire m hwa hu))
  induction fuel generalizing env st e v with
  | zero => cases hit
  | succ k ih =>
    rw [rawStackRead_succ] at hit
    unfold stackMove at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some target =>
      cases target with
      | pin _ => simp [hm] at hit
      | port i slot =>
        have w : g.HasWire e (.port i slot) := PassiveReadNormal.mate_wire hm
        simp only [hm] at hit
        by_cases hp : i = p
        · subst i
          rw [ReadbackSockets.label_of_mem reg live.2.1] at hit
          rcases slot with _ | s1
          · have eq := other_unique reg w.symm live.2.2.2.2.2
            rw [eq] at hAway; exact (hAway.2 rfl).elim
          · rcases s1 with _ | _
            · simp only [classify] at hit
              have hNil : stackPositions useStack₁ env p st = [] :=
                stackPositions_nil_of_forall_ne useStack₁ (fun x hx eq => hFresh x.2 (by rcases x with ⟨a, b⟩; cases eq; exact hx))
              simp [hNil] at hit
            · simp [classify] at hit
        · by_cases hn : i = n
          · subst i
            rw [ReadbackSockets.label_of_mem reg live.2.2.1] at hit
            rcases slot with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit
                  obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                  cases k with
                  | zero => cases hF
                  | succ k1 =>
                    have hFnM : stackMove g keyFn₁ (.port n 0) st = (.abstraction p, st) := by
                      rw [stackMove_of_wire reg keyFn₁ live.2.2.2.2.2.symm live.2.1 st]; rfl
                    rw [rawStackRead_succ, hFnM] at hF; dsimp only at hF
                    obtain ⟨b, hBody, rfl⟩ := Option.map_eq_some_iff.mp hF
                    have hGammaOk : ∀ ea lsA m, ArgS ea lsA → g.HasWire ea (.port m 1) → (m, .lam) ∈ g.nodes →
                        useStack₁ m = true →
                        (∀ xst, (m, xst) ∉ env) ∨
                        (∀ es lsS clS npS, BodyS es lsS clS npS → g.HasWire es (.port p 1) → lsS = [] ∧ npS = true) := by
                      intro ea lsA m hSa hwa hMLive hUm
                      rcases hScopedArg ea lsA m hSa hwa hMLive hUm with hAv | hEmp
                      · left
                        rcases hAvInv m hAv with hNotIn | ⟨_, ls, np, stB, hR, _⟩
                        · exact hNotIn
                        · exact (hAvoidNoN m hAv e ls np hR w).elim
                      · exact .inr hEmp
                    have hBodyLink : (g.HasWire (.port p 2) (.port p 1) → e = .port p 2 ∧ (Endpoint.port p 2).away p n) ∧
                        (∀ m s, g.HasWire (.port p 2) (.port m s) → m ≠ p → m ≠ n →
                          (IdentityBetaContext.after g p n).HasWire e (.port m s)) :=
                      ⟨fun hw => (nonIdent hw.symm).elim,
                       fun m s hw hmp hmn =>
                         (NativeResidualBetaNonDirect.seam wf live 2 (.inr rfl) hw w.symm ⟨hmp, hmn⟩ hAway).symm⟩
                    have hBody' : rawStackRead useStack₁ g keyFn₁ k1 ([] ++ (p, st) :: env) (applyLocal [] st) (.port p 2) = some b := by
                      rw [List.nil_append, rawStackRead_congr (envStackEq_refl _) (applyLocal_nil_eq st)]
                      exact hBody
                    obtain ⟨f', hPost⟩ := stack_body_substitute wf live keyFn₁ keyFn₂ hUseEq hKeySurv
                      ArgS ArgExp BodyS hArgSeed hArgAway hArgStep hBodyAway hBodyStep hOverlap
                      hFresh hGammaOk hA k1 [] [] true true st (.port p 2) e b hBodySeed
                      (fun _ _ _ => rfl) (fun _ => stackEq_refl st)
                      (fun _ hm => nomatch hm) (fun _ _ hm => nomatch hm) hBodyLink hBody'
                    rw [List.nil_append, rawStackRead_congr (envStackEq_refl _) (applyLocal_nil_eq st)] at hPost
                    exact ⟨1, b.instantiate arg, .cons (.contract b arg) .nil, f', hPost⟩
                · simp [classify] at hit
          · -- Surviving node `i ∉ {p, n}`
            cases hlab : Readback.label g i with
            | none =>
              simp only [hlab] at hit
              rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
            | some tag =>
              have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
              have hlt : i < g.nextId := g.lt_nextId_of_mem liveI
              have hNewW := hRetain w hAway ⟨hp, hn⟩
              have hNewM := stackMove_of_wire after keyFn₂ hNewW (contract_retains_node liveI hp hn) st
              rw [hKeySurv i .dupNeg hlt hp hn, hKeySurv i .dupPos hlt hp hn] at hNewM
              simp only [hlab] at hit
              have avNonLam : tag ≠ .lam → ∀ c,
                  (∀ j, AvoidN j → ∀ ls np, AvoidReach j e ls np → i ≠ j → AvoidReach j c ls np) →
                  AvoidInv g AvoidN AvoidReach env st c := by
                intro hNotLam c hStepC j hj
                rcases hAvInv j hj with hNotIn | ⟨hLamJ, ls, np, stB, hR, hSt⟩
                · exact .inl hNotIn
                · by_cases hij : i = j
                  · subst hij; exact (hNotLam (tag_eq_of_mem reg liveI hLamJ)).elim
                  · exact .inr ⟨hLamJ, ls, np, stB, hStepC j hj ls np hR hij, hSt⟩
              cases tag with
              | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
              | frc =>
                rcases slot with _ | s1
                · simp only [classify] at hit
                  have hAv' := avNonLam (by decide) (.port i 1)
                    (fun j hj ls np hR hij => ((hAvoidStep j hj e ls np i 0 .frc hR w liveI hij).2.2.2.1 (.inl rfl)).1 rfl)
                  obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 1) v hFresh ⟨hp, hn⟩ hAv' hit
                  exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                · rcases s1 with _ | _
                  · simp only [classify] at hit
                    have hAv' := avNonLam (by decide) (.port i 0)
                      (fun j hj ls np hR hij => ((hAvoidStep j hj e ls np i 1 .frc hR w liveI hij).2.2.2.1 (.inl rfl)).2 rfl)
                    obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 0) v hFresh ⟨hp, hn⟩ hAv' hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                  · simp [classify] at hit
              | nfrcPos =>
                rcases slot with _ | s1
                · simp only [classify] at hit
                  have hAv' := avNonLam (by decide) (.port i 1)
                    (fun j hj ls np hR hij => ((hAvoidStep j hj e ls np i 0 .nfrcPos hR w liveI hij).2.2.2.1 (.inr (.inl rfl))).1 rfl)
                  obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 1) v hFresh ⟨hp, hn⟩ hAv' hit
                  exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                · rcases s1 with _ | _
                  · simp only [classify] at hit
                    have hAv' := avNonLam (by decide) (.port i 0)
                      (fun j hj ls np hR hij => ((hAvoidStep j hj e ls np i 1 .nfrcPos hR w liveI hij).2.2.2.1 (.inr (.inl rfl))).2 rfl)
                    obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 0) v hFresh ⟨hp, hn⟩ hAv' hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                  · simp [classify] at hit
              | nfrcNeg =>
                rcases slot with _ | s1
                · simp only [classify] at hit
                  have hAv' := avNonLam (by decide) (.port i 1)
                    (fun j hj ls np hR hij => ((hAvoidStep j hj e ls np i 0 .nfrcNeg hR w liveI hij).2.2.2.1 (.inr (.inr rfl))).1 rfl)
                  obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 1) v hFresh ⟨hp, hn⟩ hAv' hit
                  exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                · rcases s1 with _ | _
                  · simp only [classify] at hit
                    have hAv' := avNonLam (by decide) (.port i 0)
                      (fun j hj ls np hR hij => ((hAvoidStep j hj e ls np i 1 .nfrcNeg hR w liveI hij).2.2.2.1 (.inr (.inr rfl))).2 rfl)
                    obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 0) v hFresh ⟨hp, hn⟩ hAv' hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                  · simp [classify] at hit
              | lam =>
                rcases slot with _ | s1
                · simp only [classify] at hit
                  obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                  have hFresh' : ∀ xst, (p, xst) ∉ (i, st) :: env := by
                    intro xst hm'
                    rcases List.mem_cons.mp hm' with hEq | htl
                    · exact hp (Prod.mk.inj hEq).1.symm
                    · exact hFresh xst htl
                  have hAv' : AvoidInv g AvoidN AvoidReach ((i, st) :: env) st (.port i 2) := by
                    intro j hj
                    by_cases hij : i = j
                    · subst hij
                      exact .inr ⟨liveI, [], true, st, hAvoidSeed i hj, stackEq_symm (applyLocal_nil_eq st)⟩
                    · rcases hAvInv j hj with hNotIn | ⟨hLamJ, ls, np, stB, hR, hSt⟩
                      · left; intro xst hm'
                        rcases List.mem_cons.mp hm' with hEq | htl
                        · exact hij (Prod.mk.inj hEq).1.symm
                        · exact hNotIn xst htl
                      · exact .inr ⟨hLamJ, ls, np, stB, (hAvoidStep j hj e ls np i 0 .lam hR w liveI hij).1 rfl rfl, hSt⟩
                  obtain ⟨c, b', hBeta, f', hR⟩ := ih ((i, st) :: env) st (.port i 2) body hFresh' ⟨hp, hn⟩ hAv' hB
                  exact ⟨c, .lam b', beta_context Term.lam Term.Beta.body hBeta, f' + 1,
                    by rw [rawStackRead_succ, hNewM]; simp only [classify, hR, Option.map_some]⟩
                · rcases s1 with _ | _
                  · simp only [classify] at hit
                    have hEqPos : stackPositions useStack₂ env i st = stackPositions useStack₁ env i st := by
                      simp [stackPositions, hUseEq i hp]
                    exact ⟨0, v, .nil, 1, by rw [rawStackRead_succ, hNewM]; simpa [classify, hEqPos] using hit⟩
                  · simp [classify] at hit
              | app =>
                rcases slot with _ | s1
                · simp [classify] at hit
                · rcases s1 with _ | s2
                  · simp [classify] at hit
                  · rcases s2 with _ | _
                    · simp only [classify] at hit
                      obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                      obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                      have hAv0 := avNonLam (by decide) (.port i 0)
                        (fun j hj ls np hR hij => ((hAvoidStep j hj e ls np i 2 .app hR w liveI hij).2.1 rfl rfl).1)
                      have hAv1 := avNonLam (by decide) (.port i 1)
                        (fun j hj ls np hR hij => ((hAvoidStep j hj e ls np i 2 .app hR w liveI hij).2.1 rfl rfl).2)
                      obtain ⟨c1, fn', hBF, f1, rF⟩ := ih env st (.port i 0) fn hFresh ⟨hp, hn⟩ hAv0 hF
                      obtain ⟨c2, arg', hBA, f2, rA⟩ := ih env st (.port i 1) arg hFresh ⟨hp, hn⟩ hAv1 hA
                      exact ⟨c1 + c2, .app fn' arg',
                        NativeResidualBeta.append_steps
                          (beta_context (.app · arg) Term.Beta.fn hBF)
                          (beta_context (.app fn') Term.Beta.arg hBA),
                        max f1 f2 + 1,
                        by rw [rawStackRead_succ, hNewM]
                           simp only [classify,
                             rawStackRead_mono rF (Nat.le_max_left f1 f2),
                             rawStackRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some, Option.map_some]⟩
                    · simp [classify] at hit
              | lapp =>
                rcases slot with _ | _
                · simp only [classify] at hit
                  obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                  have hAv2 := avNonLam (by decide) (.port i 2)
                    (fun j hj ls np hR hij => ((hAvoidStep j hj e ls np i 0 .lapp hR w liveI hij).2.2.1 rfl rfl).1)
                  have hAv1 := avNonLam (by decide) (.port i 1)
                    (fun j hj ls np hR hij => ((hAvoidStep j hj e ls np i 0 .lapp hR w liveI hij).2.2.1 rfl rfl).2)
                  obtain ⟨c1, fn', hBF, f1, rF⟩ := ih env st (.port i 2) fn hFresh ⟨hp, hn⟩ hAv2 hF
                  obtain ⟨c2, arg', hBA, f2, rA⟩ := ih env st (.port i 1) arg hFresh ⟨hp, hn⟩ hAv1 hA
                  exact ⟨c1 + c2, .app fn' arg',
                    NativeResidualBeta.append_steps
                      (beta_context (.app · arg) Term.Beta.fn hBF)
                      (beta_context (.app fn') Term.Beta.arg hBA),
                    max f1 f2 + 1,
                    by rw [rawStackRead_succ, hNewM]
                       simp only [classify,
                         rawStackRead_mono rF (Nat.le_max_left f1 f2),
                         rawStackRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some, Option.map_some]⟩
                · simp [classify] at hit
              | dupNeg =>
                rcases slot with _ | s1
                · simp at hit
                · rcases s1 with _ | s2
                  · simp only [beq_self_eq_true, ↓reduceIte] at hit
                    have hAv' : AvoidInv g AvoidN AvoidReach env (lPush (keyFn₁ i .dupNeg) false st) (.port i 0) := by
                      intro j hj
                      rcases hAvInv j hj with hNotIn | ⟨hLamJ, ls, np, stB, hR, hSt⟩
                      · exact .inl hNotIn
                      · by_cases hij : i = j
                        · subst hij; exact (by cases tag_eq_of_mem reg liveI hLamJ)
                        · have hSt' : stackEq (lPush (keyFn₁ i .dupNeg) false st)
                              (applyLocal (lPush (keyFn₁ i .dupNeg) false ls) stB) = true := by
                            have h1 : stackEq (lPush (keyFn₁ i .dupNeg) false st)
                                (lPush (keyFn₁ i .dupNeg) false (applyLocal ls stB)) = true := by
                              rw [stackEq_iff]; intro l; rw [lGet_lPush, lGet_lPush]
                              split <;> simp [(stackEq_iff _ _).mp hSt]
                            exact stackEq_trans h1 (applyLocal_lPush_eq ls stB _ false)
                          exact .inr ⟨hLamJ, _, np, stB, ((hAvoidStep j hj e ls np i 1 .dupNeg hR w liveI hij).2.2.2.2.1 rfl).1 rfl, hSt'⟩
                    obtain ⟨c, w', hB, f', hR⟩ := ih env _ (.port i 0) v hFresh ⟨hp, hn⟩ hAv' hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa only [beq_self_eq_true, ↓reduceIte] using hR⟩
                  · rcases s2 with _ | _
                    · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                      have hAv' : AvoidInv g AvoidN AvoidReach env (lPush (keyFn₁ i .dupNeg) true st) (.port i 0) := by
                        intro j hj
                        rcases hAvInv j hj with hNotIn | ⟨hLamJ, ls, np, stB, hR, hSt⟩
                        · exact .inl hNotIn
                        · by_cases hij : i = j
                          · subst hij; exact (by cases tag_eq_of_mem reg liveI hLamJ)
                          · have hSt' : stackEq (lPush (keyFn₁ i .dupNeg) true st)
                                (applyLocal (lPush (keyFn₁ i .dupNeg) true ls) stB) = true := by
                              have h1 : stackEq (lPush (keyFn₁ i .dupNeg) true st)
                                  (lPush (keyFn₁ i .dupNeg) true (applyLocal ls stB)) = true := by
                                rw [stackEq_iff]; intro l; rw [lGet_lPush, lGet_lPush]
                                split <;> simp [(stackEq_iff _ _).mp hSt]
                              exact stackEq_trans h1 (applyLocal_lPush_eq ls stB _ true)
                            exact .inr ⟨hLamJ, _, np, stB, ((hAvoidStep j hj e ls np i 2 .dupNeg hR w liveI hij).2.2.2.2.1 rfl).2 rfl, hSt'⟩
                      obtain ⟨c, w', hB, f', hR⟩ := ih env _ (.port i 0) v hFresh ⟨hp, hn⟩ hAv' hit
                      exact ⟨c, w', hB, f' + 1,
                        by rw [rawStackRead_succ, hNewM]
                           simpa only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] using hR⟩
                    · simp at hit
              | dupPos =>
                rcases slot with _ | _
                · simp only [beq_self_eq_true, ↓reduceIte] at hit
                  cases hPop : lPop (keyFn₁ i .dupPos) st with
                  | none => simp [hPop] at hit
                  | some pair =>
                    rcases pair with ⟨b, st'⟩
                    simp only [hPop] at hit
                    have hAv' : AvoidInv g AvoidN AvoidReach env st' (.port i (if b then 2 else 1)) := by
                      intro j hj
                      rcases hAvInv j hj with hNotIn | ⟨hLamJ, ls, np, stB, hR, hSt⟩
                      · exact .inl hNotIn
                      · by_cases hij : i = j
                        · subst hij; exact (by cases tag_eq_of_mem reg liveI hLamJ)
                        · obtain ⟨tl, hGetSt, rfl⟩ := lPop_eq_some_iff.mp hPop
                          cases hPL : lPop (keyFn₁ i .dupPos) ls with
                          | some prL =>
                            rcases prL with ⟨bL, ls'⟩
                            obtain ⟨stA, hPopA, hEqA⟩ := applyLocal_lPop_some_eq hPL stB
                            obtain ⟨tlA, hGetA, rfl⟩ := lPop_eq_some_iff.mp hPopA
                            have hEqTop : b :: tl = bL :: tlA := by
                              rw [← hGetSt, ← hGetA]; exact (stackEq_iff _ _).mp hSt _
                            obtain ⟨rfl, rfl⟩ := List.cons.inj hEqTop
                            have hSt' : stackEq (lSet st (keyFn₁ i .dupPos) tl) (applyLocal ls' stB) = true := by
                              have h1 : stackEq (lSet st (keyFn₁ i .dupPos) tl)
                                  (lSet (applyLocal ls stB) (keyFn₁ i .dupPos) tl) = true := by
                                rw [stackEq_iff]; intro l; rw [lGet_lSet, lGet_lSet]
                                split <;> simp [(stackEq_iff _ _).mp hSt]
                              exact stackEq_trans h1 hEqA
                            exact .inr ⟨hLamJ, ls', np, stB,
                              ((hAvoidStep j hj e ls np i 0 .dupPos hR w liveI hij).2.2.2.2.2 rfl rfl).1 b ls' hPL, hSt'⟩
                          | none =>
                            obtain ⟨_, hSetB⟩ := applyLocal_lPop_none_eq hPL stB
                            have hSt' : stackEq (lSet st (keyFn₁ i .dupPos) tl)
                                (applyLocal ls (lSet stB (keyFn₁ i .dupPos) tl)) = true := by
                              have h1 : stackEq (lSet st (keyFn₁ i .dupPos) tl)
                                  (lSet (applyLocal ls stB) (keyFn₁ i .dupPos) tl) = true := by
                                rw [stackEq_iff]; intro l; rw [lGet_lSet, lGet_lSet]
                                split <;> simp [(stackEq_iff _ _).mp hSt]
                              exact stackEq_trans h1 (hSetB tl)
                            have hBr := ((hAvoidStep j hj e ls np i 0 .dupPos hR w liveI hij).2.2.2.2.2 rfl rfl).2 hPL
                            exact .inr ⟨hLamJ, ls, false, lSet stB (keyFn₁ i .dupPos) tl,
                              by cases b with | false => exact hBr.1 | true => exact hBr.2, hSt'⟩
                    obtain ⟨c, w', hB, f', hR⟩ := ih env st' (.port i (if b then 2 else 1)) v hFresh ⟨hp, hn⟩ hAv' hit
                    exact ⟨c, w', hB, f' + 1,
                      by rw [rawStackRead_succ, hNewM]; simpa only [beq_self_eq_true, ↓reduceIte, hPop] using hR⟩
                · simp at hit

/-! ### 3.5 Step-Level Self-Nested β Wrapper (`step_stack_self_nested_beta`) & 29H Wrapper -/

private theorem upgrade_list_balanced {r : RefState} {v : Term} {avoid? : Option Nat}
    (base : Nat → Bool) (xs : List Nat)
    (hBal : ∀ x ∈ xs, base x = true ∨ isStackBalancedLamAway r x avoid? = true)
    (hs : stackReadWith base r v) :
    stackReadWith (fun m => xs.contains m || base m) r v := by
  induction xs generalizing base with
  | nil => simpa using hs
  | cons a tl ih =>
    have hA : base a = true ∨ isStackBalancedLamAway r a avoid? = true := hBal a List.mem_cons_self
    have hs1 : stackReadWith (fun m => if m = a then true else base m) r v := by
      rcases hA with hBase | hBalA
      · obtain ⟨fuel, hit⟩ := hs
        refine ⟨fuel, ?_⟩
        have hEqU : (fun m => if m = a then true else base m) = base := by
          funext m; by_cases hma : m = a <;> simp [hma, hBase]
        rw [hEqU]; exact hit
      · exact stackRead_upgrade_balanced hBalA hs
    have hTl : ∀ x ∈ tl, (if x = a then true else base x) = true ∨ isStackBalancedLamAway r x avoid? = true := by
      intro x hx
      rcases hBal x (List.mem_cons_of_mem _ hx) with hB | hBA
      · left; by_cases hxa : x = a <;> simp [hxa, hB]
      · exact .inr hBA
    have hs2 := ih (fun m => if m = a then true else base m) hTl hs1
    obtain ⟨fuel, hit⟩ := hs2
    refine ⟨fuel, ?_⟩
    have hFunEq : (fun m => tl.contains m || if m = a then true else base m) =
        (fun m => (a :: tl).contains m || base m) := by
      funext m
      by_cases hma : m = a
      · subst hma; simp
      · simp [hma]
    rw [hFunEq] at hit; exact hit

private theorem useStack_ext {useStack₁ useStack₂ : Nat → Bool} {r : RefState} {v : Term}
    (hEq : ∀ m, useStack₁ m = useStack₂ m) (hs : stackReadWith useStack₁ r v) :
    stackReadWith useStack₂ r v := by
  have : useStack₁ = useStack₂ := funext hEq
  rw [← this]; exact hs

/-- **Step-Level Self-Nested Physical-Lambda β-Development (`step_stack_self_nested_beta`)**:
    Directly closes Sprint 29 Track 29H's #1 explicit open gap (`8 :: 8 :: Γ` at head-first
    `C2 C2` Step 5!): upgrades every self-nested overlap lambda to stack-indexed mode, develops all
    visible occurrences of `(p, n)` along `Steps Term.Beta`, and updates `sc → sc'`! -/
theorem step_stack_self_nested_beta {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} {sc sc' : List Nat} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hCheck : checkStackSelfNestedBeta r sc f = some sc')
    (input : stackReadWith (fun m => sc.contains m) r v) :
    ∃ count w, Steps Term.Beta count v w ∧ stackReadWith (fun m => sc'.contains m) s w := by
  have hWf := reference_compiled_wellFormed ct pre
  have hReg := Regular.of_wellFormed hWf
  have hBefore : f.before = r.net := by cases fire; rfl
  unfold checkStackSelfNestedBeta at hCheck
  split at hCheck
  · next hCond =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCond
    rcases hCond with ⟨hAct, hNotIdB⟩
    have hNonIdent : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2) := by
      unfold isIdentityBeta at hNotIdB
      simp only [hAct, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff] at hNotIdB
      rw [hBefore] at hNotIdB
      exact fun hw => hw.elim
        (fun m => Bool.noConfusion ((List.contains_iff_mem.mpr m).symm.trans hNotIdB.1))
        (fun m => Bool.noConfusion ((List.contains_iff_mem.mpr m).symm.trans hNotIdB.2))
    dsimp only at hCheck
    split at hCheck
    · next hAll =>
      cases Option.some.inj hCheck
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hAll
      rcases hAll with ⟨⟨⟨⟨⟨⟨hArgSeed, hArgCl⟩, ⟨hBodySeed, hBodyCl⟩⟩, hArgAw⟩, hBodyAw⟩, hOverlapB⟩, hScopedArgB⟩
      have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
          labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
      let p := f.positiveId
      let n := f.negativeId
      let fuelB := 4 * r.net.nodes.length + 4
      let pairA := expandBetaArg r p n fuelB [(.port n 1, [])] []
      let argS := pairA.1
      let argExp := pairA.2
      let bodyS := expandBetaBody r p n argExp fuelB [(.port p 2, [], true, true)]
      let substSites := bodyS.filterMap fun (e, ls, _, noPop) =>
        match Readback.mate r.net e with | some (.port i 1) => if i == p then some (ls, noPop) else none | _ => none
      let argBinders := argS.filterMap fun (e, lsA) =>
        match Readback.mate r.net e with
        | some (.port i 1) => if Readback.label r.net i == some .lam then some (i, lsA) else none
        | _ => none
      let bodyLams := bodyS.filterMap fun (e, lsB, _, noPop) =>
        match Readback.mate r.net e with
        | some (.port i 0) => if Readback.label r.net i == some .lam then some (i, lsB, noPop) else none
        | _ => none
      let overlap := dedupNat (bodyLams.filterMap fun (i, _, _) =>
        if argBinders.any (fun (j, _) => j == i) then some i else none)
      let scoped' := dedupNat (sc ++ overlap)
      have hUp : stackReadWith (fun m => scoped'.contains m) r v := by
        have hBal : ∀ x ∈ overlap, sc.contains x = true ∨ isStackBalancedLamAway r x (some n) = true := by
          intro x hx
          have hxOk := (hOverlapB x hx).1
          rcases Bool.or_eq_true_iff.mp hxOk with hIn | hB
          · exact .inl (List.contains_iff_mem.mpr (List.contains_iff_mem.mp hIn))
          · exact .inr hB
        have hUp1 := upgrade_list_balanced (fun m => sc.contains m) overlap hBal input
        refine useStack_ext ?_ hUp1
        intro m
        apply Bool.eq_iff_iff.mpr
        simp only [scoped', Bool.or_eq_true, List.contains_iff_mem, mem_dedupNat, List.mem_append]
        exact Or.comm
      let ArgS : Endpoint → FanStack (Option ForkKey) → Prop := fun e ls => (e, ls) ∈ argS
      let ArgExp : Option ForkKey → Prop := fun k => k ∈ argExp
      let BodyS : Endpoint → FanStack (Option ForkKey) → Bool → Bool → Prop := fun e ls cl np => (e, ls, cl, np) ∈ bodyS
      let AvoidN : Nat → Prop := fun j => isStackBalancedLamAway r j (some n) = true
      let AvoidReach : Nat → Endpoint → FanStack (Option ForkKey) → Bool → Prop := fun j e ls np =>
        (e, ls, np) ∈ expandLamBody r j (4 * r.net.nodes.length + 4) [(.port j 2, [], true)]
      have hAA : ∀ e ls i slot, ArgS e ls → r.net.HasWire e (.port i slot) → i ≠ p ∧ i ≠ n := by
        intro e ls i slot hIn hw
        have h := hArgAw (e, ls) hIn; rw [ReadbackSockets.mate_of_wire hReg hw] at h; simpa using h
      have hAS : ∀ e ls i slot tag, ArgS e ls → r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes →
          i ≠ p → i ≠ n →
          (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
          (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
          (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
          ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
            (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
          (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (labelKey r i .dupNeg) false ls)) ∧
                           (slot = 2 → ArgS (.port i 0) (lPush (labelKey r i .dupNeg) true ls))) ∧
          (tag = .dupPos → slot = 0 →
            (∀ b ls', lPop (labelKey r i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
            (lPop (labelKey r i .dupPos) ls = none →
              ArgExp (labelKey r i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)) := by
        intro e ls i slot tag hIn hw liveI hp hn
        have hC := hArgCl (e, ls) hIn
        have hne : (i == f.positiveId || i == f.negativeId) = false := by simp [p, n, hp, hn]
        simp only [betaArgStep, ReadbackSockets.mate_of_wire hReg hw, hne, Bool.false_eq_true,
          ↓reduceIte, ReadbackSockets.label_of_mem hReg liveI] at hC
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl rfl; exact hC.1 _ (by simp)
        · rintro rfl rfl; exact ⟨hC.1 _ (by simp), hC.1 _ (by simp)⟩
        · rintro rfl rfl; exact ⟨hC.1 _ (by simp), hC.1 _ (by simp)⟩
        · intro hT; rcases hT with rfl | rfl | rfl <;>
            exact ⟨fun hs => by subst hs; exact hC.1 _ (by simp), fun hs => by subst hs; exact hC.1 _ (by simp)⟩
        · rintro rfl; exact ⟨fun hs => by subst hs; exact hC.1 _ (by simp), fun hs => by subst hs; exact hC.1 _ (by simp)⟩
        · rintro rfl rfl
          refine ⟨fun b ls' hpop => ?_, fun hpop => ?_⟩
          · simp only [hpop] at hC; exact hC.1 _ (by simp)
          · simp only [hpop] at hC; exact ⟨hC.2 _ (by simp), hC.1 _ (by simp), hC.1 _ (by simp)⟩
      have hBA : ∀ e ls clean noPop i slot, BodyS e ls clean noPop → r.net.HasWire e (.port i slot) →
          (i = p ∧ slot = 1 ∧ clean = true ∧ ∀ k, ArgExp k → lGet ls k = []) ∨ (i ≠ p ∧ i ≠ n) := by
        intro e ls clean noPop i slot hIn hw
        have h := hBodyAw (e, ls, clean, noPop) hIn; dsimp only at h
        rw [ReadbackSockets.mate_of_wire hReg hw] at h; dsimp only at h
        by_cases hLeaf : i = p ∧ slot = 1
        · rcases hLeaf with ⟨rfl, rfl⟩
          simp only [p, beq_self_eq_true, and_self, ↓reduceIte, Bool.and_eq_true,
            List.all_eq_true, List.isEmpty_iff] at h
          exact .inl ⟨rfl, rfl, h.1, h.2⟩
        · have hLeafF : ¬ ((i == f.positiveId) = true ∧ (slot == 1) = true) := by
            simp only [beq_iff_eq]; exact hLeaf
          simp only [hLeafF, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h
          exact .inr h
      have hBS : ∀ e ls clean noPop i slot tag, BodyS e ls clean noPop → r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes →
          i ≠ p → i ≠ n →
          (tag = .lam → slot = 0 → BodyS (.port i 2) ls clean noPop) ∧
          (tag = .app → slot = 2 → BodyS (.port i 0) ls clean noPop ∧ BodyS (.port i 1) ls clean noPop) ∧
          (tag = .lapp → slot = 0 → BodyS (.port i 2) ls clean noPop ∧ BodyS (.port i 1) ls clean noPop) ∧
          ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
            (slot = 0 → BodyS (.port i 1) ls clean noPop) ∧ (slot = 1 → BodyS (.port i 0) ls clean noPop)) ∧
          (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (lPush (labelKey r i .dupNeg) false ls) clean noPop) ∧
                           (slot = 2 → BodyS (.port i 0) (lPush (labelKey r i .dupNeg) true ls) clean noPop)) ∧
          (tag = .dupPos → slot = 0 →
            (∀ b ls', lPop (labelKey r i .dupPos) ls = some (b, ls') → BodyS (.port i (if b then 2 else 1)) ls' clean noPop) ∧
            (lPop (labelKey r i .dupPos) ls = none →
              ∃ clean', (clean' = true → clean = true ∧ ¬ ArgExp (labelKey r i .dupPos)) ∧
                BodyS (.port i 1) ls clean' false ∧ BodyS (.port i 2) ls clean' false)) := by
        intro e ls clean noPop i slot tag hIn hw liveI hp hn
        have hC := hBodyCl (e, ls, clean, noPop) hIn
        have hne : (i == f.positiveId || i == f.negativeId) = false := by simp [p, n, hp, hn]
        simp only [betaBodyStep, ReadbackSockets.mate_of_wire hReg hw, hne, Bool.false_eq_true,
          ↓reduceIte, ReadbackSockets.label_of_mem hReg liveI] at hC
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl rfl; exact hC _ (by simp)
        · rintro rfl rfl; exact ⟨hC _ (by simp), hC _ (by simp)⟩
        · rintro rfl rfl; exact ⟨hC _ (by simp), hC _ (by simp)⟩
        · intro hT; rcases hT with rfl | rfl | rfl <;>
            exact ⟨fun hs => by subst hs; exact hC _ (by simp), fun hs => by subst hs; exact hC _ (by simp)⟩
        · rintro rfl; exact ⟨fun hs => by subst hs; exact hC _ (by simp), fun hs => by subst hs; exact hC _ (by simp)⟩
        · rintro rfl rfl
          refine ⟨fun b ls' hpop => ?_, fun hpop => ?_⟩
          · simp only [hpop] at hC; exact hC _ (by simp)
          · simp only [hpop] at hC
            refine ⟨clean && !argExp.contains (labelKey r i .dupPos), ?_,
              hC _ (by simp [argExp, pairA, p, n, fuelB]),
              hC _ (by simp [argExp, pairA, p, n, fuelB])⟩
            intro hct
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hct
            exact ⟨hct.1, fun m => Bool.noConfusion ((List.contains_iff_mem.mpr m).symm.trans hct.2)⟩
      have hOverlapP : ∀ eb lsB clB npB i, BodyS eb lsB clB npB → r.net.HasWire eb (.port i 0) → (i, .lam) ∈ r.net.nodes →
          ∀ ea lsA, ArgS ea lsA → r.net.HasWire ea (.port i 1) →
          ∀ es lsS clS npS, BodyS es lsS clS npS → r.net.HasWire es (.port p 1) →
          scoped'.contains i = true ∧ npB = true ∧ npS = true ∧
          ∃ k, ¬ ArgExp k ∧ lGet lsB k ≠ lGet lsA k ++ lGet lsS k := by
        intro eb lsB clB npB i hSb hwb hILive ea lsA hSa hwa es lsS clS npS hSs hws
        have hMemBL : (i, lsB, npB) ∈ bodyLams :=
          List.mem_filterMap.mpr ⟨(eb, lsB, clB, npB), hSb, by
            simp [ReadbackSockets.mate_of_wire hReg hwb, ReadbackSockets.label_of_mem hReg hILive]⟩
        have hMemAB : (i, lsA) ∈ argBinders :=
          List.mem_filterMap.mpr ⟨(ea, lsA), hSa, by
            simp [ReadbackSockets.mate_of_wire hReg hwa, ReadbackSockets.label_of_mem hReg hILive]⟩
        have hMemSS : (lsS, npS) ∈ substSites :=
          List.mem_filterMap.mpr ⟨(es, lsS, clS, npS), hSs, by
            simp [ReadbackSockets.mate_of_wire hReg hws]⟩
        have hMemOv : i ∈ overlap := by
          rw [mem_dedupNat, List.mem_filterMap]
          refine ⟨(i, lsB, npB), hMemBL, ?_⟩
          have hAny : argBinders.any (fun (j, _) => j == i) = true :=
            List.any_eq_true.mpr ⟨(i, lsA), hMemAB, by simp⟩
          simp [hAny]
        have hInSc' : scoped'.contains i = true := by
          rw [List.contains_iff_mem, mem_dedupNat, List.mem_append]; exact .inr hMemOv
        have hOvI := (hOverlapB i hMemOv).2 (i, lsB, npB) hMemBL
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hOvI
        have hOvS := hOvI.2 (lsS, npS) hMemSS
        have hDisj := hOvS.2 (i, lsA) hMemAB
        simp only [beq_self_eq_true, ↓reduceIte] at hDisj
        unfold stackDisjointOff at hDisj
        obtain ⟨k, _, hKCond⟩ := List.any_eq_true.mp hDisj
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hKCond
        refine ⟨hInSc', hOvI.1, hOvS.1, k,
          fun hm => Bool.noConfusion ((List.contains_iff_mem.mpr hm).symm.trans hKCond.1), hKCond.2⟩
      have hAvSeed : ∀ j, AvoidN j → AvoidReach j (.port j 2) [] true := by
        intro j hj
        unfold AvoidN isStackBalancedLamAway at hj
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hj
        exact hj.1.1
      have hAvStep : ∀ j, AvoidN j → ∀ e ls np i slot tag, AvoidReach j e ls np →
          r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes → i ≠ j →
          (tag = .lam → slot = 0 → AvoidReach j (.port i 2) ls np) ∧
          (tag = .app → slot = 2 → AvoidReach j (.port i 0) ls np ∧ AvoidReach j (.port i 1) ls np) ∧
          (tag = .lapp → slot = 0 → AvoidReach j (.port i 2) ls np ∧ AvoidReach j (.port i 1) ls np) ∧
          ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
            (slot = 0 → AvoidReach j (.port i 1) ls np) ∧ (slot = 1 → AvoidReach j (.port i 0) ls np)) ∧
          (tag = .dupNeg → (slot = 1 → AvoidReach j (.port i 0) (lPush (labelKey r i .dupNeg) false ls) np) ∧
                           (slot = 2 → AvoidReach j (.port i 0) (lPush (labelKey r i .dupNeg) true ls) np)) ∧
          (tag = .dupPos → slot = 0 →
            (∀ b ls', lPop (labelKey r i .dupPos) ls = some (b, ls') → AvoidReach j (.port i (if b then 2 else 1)) ls' np) ∧
            (lPop (labelKey r i .dupPos) ls = none → AvoidReach j (.port i 1) ls false ∧ AvoidReach j (.port i 2) ls false)) := by
        intro j hj e ls np i slot tag hIn hw liveI hne
        unfold AvoidN isStackBalancedLamAway at hj
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hj
        have hAll := hj.1.2 (e, ls, np) hIn
        have hNeB : (i == j) = false := beq_eq_false_iff_ne.mpr hne
        have hm := ReadbackSockets.mate_of_wire hReg hw
        have hlab := ReadbackSockets.label_of_mem hReg liveI
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl rfl; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab])
        · rintro rfl rfl; exact ⟨hAll _ (by simp [lamBodyStep, hm, hNeB, hlab]), hAll _ (by simp [lamBodyStep, hm, hNeB, hlab])⟩
        · rintro rfl rfl; exact ⟨hAll _ (by simp [lamBodyStep, hm, hNeB, hlab]), hAll _ (by simp [lamBodyStep, hm, hNeB, hlab])⟩
        · rintro (rfl | rfl | rfl) <;>
            exact ⟨fun hs => by subst hs; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab]),
                   fun hs => by subst hs; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab])⟩
        · rintro rfl
          exact ⟨fun hs => by subst hs; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab]),
                 fun hs => by subst hs; exact hAll _ (by simp [lamBodyStep, hm, hNeB, hlab])⟩
        · rintro rfl rfl
          exact ⟨fun b ls' hP => hAll _ (by simp [lamBodyStep, hm, hNeB, hlab, hP]),
                 fun hN => ⟨hAll _ (by simp [lamBodyStep, hm, hNeB, hlab, hN]),
                            hAll _ (by simp [lamBodyStep, hm, hNeB, hlab, hN])⟩⟩
      have hAvNoN : ∀ j, AvoidN j → ∀ e ls np, AvoidReach j e ls np → ¬ r.net.HasWire e (.port n 2) := by
        intro j hj e ls np hIn hw
        unfold AvoidN isStackBalancedLamAway at hj
        simp only [Bool.and_eq_true, List.all_eq_true] at hj
        have h := hj.2 (e, ls, np) hIn
        rw [ReadbackSockets.mate_of_wire hReg hw] at h
        by_cases hnj : n = j
        · subst hnj
          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
          cases h.1.1
        · simp only [beq_eq_false_iff_ne.mpr hnj, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, Bool.and_self, Bool.not_true] at h
      have hScArg : ∀ ea lsA i, ArgS ea lsA → r.net.HasWire ea (.port i 1) → (i, .lam) ∈ r.net.nodes →
          scoped'.contains i = true →
          AvoidN i ∨ (∀ es lsS clS npS, BodyS es lsS clS npS → r.net.HasWire es (.port p 1) → lsS = [] ∧ npS = true) := by
        intro ea lsA i hSa hwa hILive hInSc
        have hMemAB : (i, lsA) ∈ argBinders :=
          List.mem_filterMap.mpr ⟨(ea, lsA), hSa, by
            simp [ReadbackSockets.mate_of_wire hReg hwa, ReadbackSockets.label_of_mem hReg hILive]⟩
        have h := hScopedArgB (i, lsA) hMemAB
        have hInMem : i ∈ scoped' := List.contains_iff_mem.mp hInSc
        dsimp only at h
        rw [if_pos hInMem] at h
        simp only [Bool.or_eq_true, List.all_eq_true] at h
        rcases h with hAv | hEmp
        · exact .inl hAv
        · right
          intro es lsS clS npS hSs hws
          have hMemSS : (lsS, npS) ∈ substSites :=
            List.mem_filterMap.mpr ⟨(es, lsS, clS, npS), hSs, by
              simp [ReadbackSockets.mate_of_wire hReg hws]⟩
          have hS := hEmp (lsS, npS) hMemSS
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hS
          exact hS
      have hUseDrop : ∀ m, m ≠ p → (scoped'.filter (· != p)).contains m = scoped'.contains m := by
        intro m hm
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem, List.mem_filter, bne_iff_ne]
        exact ⟨fun h => h.1, fun h => ⟨h, hm⟩⟩
      cases fire with
      | @fire i j a b rhs cut rule =>
        have ha : a = .lam := congrArg Action.positive hAct
        have hb : b = .app := congrArg Action.negative hAct
        subst ha; subst hb
        rw [IdentityBetaContext.native_patch] at rule; cases rule
        obtain ⟨fuel, hit⟩ := hUp
        exact stack_beta_develop hWf cut hNonIdent (labelKey r) _ hUseDrop hSurv
          ArgS ArgExp BodyS AvoidN AvoidReach hArgSeed hBodySeed hAA hAS hBA hBS hOverlapP
          hAvSeed hAvStep hAvNoN hScArg
          fuel [] [] (.pin 0) v (fun _ hm => nomatch hm) trivial (fun _ _ => .inl fun _ hm => nomatch hm) hit
    · cases hCheck
  · cases hCheck

/-- **Step-Level Track 29H Flat β Wrapper (`step_stack_beta_29H`)**:
    Cleanly subsumes Sprint 29 Track 29H's `step_keyed_beta` directly as the `useStack = fun _ => false`
    special case of `stack_beta_develop`! -/
theorem step_stack_beta_29H {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (betaB : isStackSafeBeta29H r f = true)
    (input : stackReadWith (fun _ => false) r v) :
    ∃ count w, Steps Term.Beta count v w ∧ stackReadWith (fun _ => false) s w := by
  have hWf := reference_compiled_wellFormed ct pre
  have hReg := Regular.of_wellFormed hWf
  have hBefore : f.before = r.net := by cases fire; rfl
  unfold isStackSafeBeta29H at betaB
  split at betaB
  · next hCond =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCond
    rcases hCond with ⟨hAct, hNotIdB⟩
    have hNonIdent : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2) := by
      unfold isIdentityBeta at hNotIdB
      simp only [hAct, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff] at hNotIdB
      rw [hBefore] at hNotIdB
      exact fun hw => hw.elim
        (fun m => Bool.noConfusion ((List.contains_iff_mem.mpr m).symm.trans hNotIdB.1))
        (fun m => Bool.noConfusion ((List.contains_iff_mem.mpr m).symm.trans hNotIdB.2))
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at betaB
    rcases betaB with ⟨⟨⟨⟨⟨hArgSeed, hArgCl⟩, ⟨hBodySeed, hBodyCl⟩⟩, hArgAw⟩, hBodyAw⟩, hLamDisjB⟩
    have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
        labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
    let p := f.positiveId
    let n := f.negativeId
    let fuelB := 4 * r.net.nodes.length + 4
    let pairA := expandBetaArg r p n fuelB [(.port n 1, [])] []
    let argS := pairA.1
    let argExp := pairA.2
    let bodyS := expandBetaBody29H r p n argExp fuelB [(.port p 2, [], true)]
    let ArgS : Endpoint → FanStack (Option ForkKey) → Prop := fun e ls => (e, ls) ∈ argS
    let ArgExp : Option ForkKey → Prop := fun k => k ∈ argExp
    let BodyS : Endpoint → FanStack (Option ForkKey) → Bool → Bool → Prop := fun e ls cl _ => (e, ls, cl) ∈ bodyS
    have hAA : ∀ e ls i slot, ArgS e ls → r.net.HasWire e (.port i slot) → i ≠ p ∧ i ≠ n := by
      intro e ls i slot hIn hw
      have h := hArgAw (e, ls) hIn; rw [ReadbackSockets.mate_of_wire hReg hw] at h; simpa using h
    have hAS : ∀ e ls i slot tag, ArgS e ls → r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes →
        i ≠ p → i ≠ n →
        (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
        (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
        (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
        ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
          (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
        (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (labelKey r i .dupNeg) false ls)) ∧
                         (slot = 2 → ArgS (.port i 0) (lPush (labelKey r i .dupNeg) true ls))) ∧
        (tag = .dupPos → slot = 0 →
          (∀ b ls', lPop (labelKey r i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
          (lPop (labelKey r i .dupPos) ls = none →
            ArgExp (labelKey r i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)) := by
      intro e ls i slot tag hIn hw liveI hp hn
      have hC := hArgCl (e, ls) hIn
      have hne : (i == f.positiveId || i == f.negativeId) = false := by simp [p, n, hp, hn]
      simp only [betaArgStep, ReadbackSockets.mate_of_wire hReg hw, hne, Bool.false_eq_true,
        ↓reduceIte, ReadbackSockets.label_of_mem hReg liveI] at hC
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro rfl rfl; exact hC.1 _ (by simp)
      · rintro rfl rfl; exact ⟨hC.1 _ (by simp), hC.1 _ (by simp)⟩
      · rintro rfl rfl; exact ⟨hC.1 _ (by simp), hC.1 _ (by simp)⟩
      · intro hT; rcases hT with rfl | rfl | rfl <;>
          exact ⟨fun hs => by subst hs; exact hC.1 _ (by simp), fun hs => by subst hs; exact hC.1 _ (by simp)⟩
      · rintro rfl; exact ⟨fun hs => by subst hs; exact hC.1 _ (by simp), fun hs => by subst hs; exact hC.1 _ (by simp)⟩
      · rintro rfl rfl
        refine ⟨fun b ls' hpop => ?_, fun hpop => ?_⟩
        · simp only [hpop] at hC; exact hC.1 _ (by simp)
        · simp only [hpop] at hC; exact ⟨hC.2 _ (by simp), hC.1 _ (by simp), hC.1 _ (by simp)⟩
    have hBA : ∀ e ls clean noPop i slot, BodyS e ls clean noPop → r.net.HasWire e (.port i slot) →
        (i = p ∧ slot = 1 ∧ clean = true ∧ ∀ k, ArgExp k → lGet ls k = []) ∨ (i ≠ p ∧ i ≠ n) := by
      intro e ls clean _ i slot hIn hw
      have h := hBodyAw (e, ls, clean) hIn; dsimp only at h
      rw [ReadbackSockets.mate_of_wire hReg hw] at h; dsimp only at h
      by_cases hLeaf : i = p ∧ slot = 1
      · rcases hLeaf with ⟨rfl, rfl⟩
        simp only [p, beq_self_eq_true, and_self, ↓reduceIte, Bool.and_eq_true,
          List.all_eq_true, List.isEmpty_iff] at h
        exact .inl ⟨rfl, rfl, h.1, h.2⟩
      · have hLeafF : ¬ ((i == f.positiveId) = true ∧ (slot == 1) = true) := by
          simp only [beq_iff_eq]; exact hLeaf
        simp only [hLeafF, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h
        exact .inr h
    have hBS : ∀ e ls clean noPop i slot tag, BodyS e ls clean noPop → r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes →
        i ≠ p → i ≠ n →
        (tag = .lam → slot = 0 → BodyS (.port i 2) ls clean noPop) ∧
        (tag = .app → slot = 2 → BodyS (.port i 0) ls clean noPop ∧ BodyS (.port i 1) ls clean noPop) ∧
        (tag = .lapp → slot = 0 → BodyS (.port i 2) ls clean noPop ∧ BodyS (.port i 1) ls clean noPop) ∧
        ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
          (slot = 0 → BodyS (.port i 1) ls clean noPop) ∧ (slot = 1 → BodyS (.port i 0) ls clean noPop)) ∧
        (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (lPush (labelKey r i .dupNeg) false ls) clean noPop) ∧
                         (slot = 2 → BodyS (.port i 0) (lPush (labelKey r i .dupNeg) true ls) clean noPop)) ∧
        (tag = .dupPos → slot = 0 →
          (∀ b ls', lPop (labelKey r i .dupPos) ls = some (b, ls') → BodyS (.port i (if b then 2 else 1)) ls' clean noPop) ∧
          (lPop (labelKey r i .dupPos) ls = none →
            ∃ clean', (clean' = true → clean = true ∧ ¬ ArgExp (labelKey r i .dupPos)) ∧
              BodyS (.port i 1) ls clean' false ∧ BodyS (.port i 2) ls clean' false)) := by
      intro e ls clean _ i slot tag hIn hw liveI hp hn
      have hC := hBodyCl (e, ls, clean) hIn
      have hne : (i == f.positiveId || i == f.negativeId) = false := by simp [p, n, hp, hn]
      simp only [betaBodyStep29H, ReadbackSockets.mate_of_wire hReg hw, hne, Bool.false_eq_true,
        ↓reduceIte, ReadbackSockets.label_of_mem hReg liveI] at hC
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro rfl rfl; exact hC _ (by simp)
      · rintro rfl rfl; exact ⟨hC _ (by simp), hC _ (by simp)⟩
      · rintro rfl rfl; exact ⟨hC _ (by simp), hC _ (by simp)⟩
      · intro hT; rcases hT with rfl | rfl | rfl <;>
          exact ⟨fun hs => by subst hs; exact hC _ (by simp), fun hs => by subst hs; exact hC _ (by simp)⟩
      · rintro rfl; exact ⟨fun hs => by subst hs; exact hC _ (by simp), fun hs => by subst hs; exact hC _ (by simp)⟩
      · rintro rfl rfl
        refine ⟨fun b ls' hpop => ?_, fun hpop => ?_⟩
        · simp only [hpop] at hC; exact hC _ (by simp)
        · simp only [hpop] at hC
          refine ⟨clean && !argExp.contains (labelKey r i .dupPos), ?_,
            hC _ (by simp [argExp, pairA, p, n, fuelB]),
            hC _ (by simp [argExp, pairA, p, n, fuelB])⟩
          intro hct
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hct
          exact ⟨hct.1, fun m => Bool.noConfusion ((List.contains_iff_mem.mpr m).symm.trans hct.2)⟩
    have hOverlapF : ∀ eb lsB clB npB i, BodyS eb lsB clB npB → r.net.HasWire eb (.port i 0) → (i, .lam) ∈ r.net.nodes →
        ∀ ea lsA, ArgS ea lsA → r.net.HasWire ea (.port i 1) →
        ∀ es lsS clS npS, BodyS es lsS clS npS → r.net.HasWire es (.port p 1) →
        (fun _ => false) i = true ∧ npB = true ∧ npS = true ∧
        ∃ k, ¬ ArgExp k ∧ lGet lsB k ≠ lGet lsA k ++ lGet lsS k := by
      intro eb lsB clB _ i hSb hwb hILive ea lsA hSa hwa _ _ _ _ _ _
      have h := hLamDisjB (eb, lsB, clB) hSb; dsimp only at h
      simp only [ReadbackSockets.mate_of_wire hReg hwb, ReadbackSockets.label_of_mem hReg hILive,
        beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at h
      have hMem : i ∈ argS.filterMap fun (e, _) =>
          match Readback.mate r.net e with
          | some (.port j 1) => if Readback.label r.net j == some Tag.lam then some j else none
          | _ => none :=
        List.mem_filterMap.mpr ⟨(ea, lsA), hSa, by
          simp [ReadbackSockets.mate_of_wire hReg hwa, ReadbackSockets.label_of_mem hReg hILive]⟩
      exact (Bool.noConfusion ((List.contains_iff_mem.mpr hMem).symm.trans h))
    cases fire with
    | @fire i j a b rhs cut rule =>
      have ha : a = .lam := congrArg Action.positive hAct
      have hb : b = .app := congrArg Action.negative hAct
      subst ha; subst hb
      rw [IdentityBetaContext.native_patch] at rule; cases rule
      obtain ⟨fuel, hit⟩ := input
      exact stack_beta_develop hWf cut hNonIdent (labelKey r) _ (fun _ _ => rfl) hSurv
        ArgS ArgExp BodyS (fun _ => False) (fun _ _ _ _ => False) hArgSeed hBodySeed
        hAA hAS hBA hBS hOverlapF
        (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
        (fun _ _ _ _ _ _ h => by cases h)
        fuel [] [] (.pin 0) v (fun _ hm => nomatch hm) trivial (fun _ h => h.elim) hit
  · cases betaB

end Part3StackBeta

/-! ============================================================================
    PART 3.6 — Symbolic `(popped, pushed)` Delta Stack Environments (`StackDelta`)
    ============================================================================ -/

section Part36StackDelta

/-- Finite symbolic stack-delta map associating each active producer key `K` with the exact
    bit-prefix `(popped, pushed)` popped from the ambient entry stack and pushed on top of the
    surviving remainder. -/
abbrev StackDelta (K : Type) := List (K × (List Bool × List Bool))

def dGet [DecidableEq K] (d : StackDelta K) (k : K) : List Bool × List Bool :=
  match d.lookup k with
  | some p => p
  | none => ([], [])

def dSet [DecidableEq K] (d : StackDelta K) (k : K) (pop push : List Bool) : StackDelta K :=
  let rest := d.filter (fun p => p.1 != k)
  if pop.isEmpty && push.isEmpty then rest else (k, (pop, push)) :: rest

def dPush [DecidableEq K] (k : K) (b : Bool) (d : StackDelta K) : StackDelta K :=
  let (pop, push) := dGet d k
  dSet d k pop (b :: push)

def dPopLocal [DecidableEq K] (k : K) (d : StackDelta K) : Option (Bool × StackDelta K) :=
  let (pop, push) := dGet d k
  match push with
  | [] => none
  | b :: tl => some (b, dSet d k pop tl)

def dPopAmb [DecidableEq K] (k : K) (b : Bool) (d : StackDelta K) : StackDelta K :=
  let (pop, push) := dGet d k
  dSet d k (pop ++ [b]) push

private theorem dLookup_filter_ne [DecidableEq K] (d : StackDelta K) {k l : K} (hne : l ≠ k) :
    (d.filter (fun p => p.1 != k)).lookup l = d.lookup l := by
  induction d with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, v⟩
    by_cases hak : a = k
    · subst hak
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.lookup, beq_eq_false_iff_ne.mpr hne, ih]
    · simp only [List.filter_cons, bne_iff_ne.mpr hak, ↓reduceIte, List.lookup]
      by_cases hla : l = a
      · subst hla; simp
      · simp [beq_eq_false_iff_ne.mpr hla, ih]

private theorem dLookup_filter_eq [DecidableEq K] (d : StackDelta K) (k : K) :
    (d.filter (fun p => p.1 != k)).lookup k = none := by
  induction d with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, v⟩
    by_cases hak : a = k
    · subst hak; simp [ih]
    · simp only [List.filter_cons, bne_iff_ne.mpr hak, ↓reduceIte, List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm hak), ih]

private theorem dMem_of_lookup_some [DecidableEq K] {d : StackDelta K} {k : K} {v : List Bool × List Bool}
    (h : d.lookup k = some v) : (k, v) ∈ d := by
  induction d with
  | nil => cases h
  | cons p tl ih =>
    rcases p with ⟨a, w⟩
    simp only [List.lookup] at h
    by_cases hka : k = a
    · subst hka; simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · simp only [beq_eq_false_iff_ne.mpr hka] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem dGet_nil [DecidableEq K] (k : K) : dGet ([] : StackDelta K) k = ([], []) := rfl

theorem dGet_dSet [DecidableEq K] (d : StackDelta K) (k l : K) (pop push : List Bool) :
    dGet (dSet d k pop push) l = if l = k then (pop, push) else dGet d l := by
  unfold dGet dSet
  cases hEmp : (pop.isEmpty && push.isEmpty) with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨hPop, hPush⟩ := Bool.and_eq_true_iff.mp hEmp
    have hp1 : pop = [] := List.isEmpty_iff.mp hPop
    have hp2 : push = [] := List.isEmpty_iff.mp hPush
    subst hp1; subst hp2
    by_cases hlk : l = k
    · subst hlk; simp [dLookup_filter_eq]
    · rw [dLookup_filter_ne d hlk]; simp [hlk]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.lookup]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp only [beq_eq_false_iff_ne.mpr hlk, hlk, ↓reduceIte, dLookup_filter_ne d hlk]

/-- Exact pointwise semantic relation of a symbolic `StackDelta`:
    for every key `k`, `lGet st₀ k = popped ++ rem` and `lGet st₁ k = pushed ++ rem`. -/
def DeltaRel [DecidableEq K] (d : StackDelta K) (st₀ st₁ : FanStack K) : Prop :=
  ∀ k : K, ∃ rem : List Bool,
    lGet st₀ k = (dGet d k).1 ++ rem ∧
    lGet st₁ k = (dGet d k).2 ++ rem

theorem deltaRel_nil [DecidableEq K] (st : FanStack K) : DeltaRel ([] : StackDelta K) st st :=
  fun k => ⟨lGet st k, rfl, rfl⟩

theorem deltaRel_congr [DecidableEq K] {d : StackDelta K} {st₀ st₀' st₁ st₁' : FanStack K}
    (h : DeltaRel d st₀ st₁) (h0 : stackEq st₀ st₀' = true) (h1 : stackEq st₁ st₁' = true) :
    DeltaRel d st₀' st₁' := by
  intro k
  obtain ⟨rem, hr0, hr1⟩ := h k
  exact ⟨rem, ((stackEq_iff st₀ st₀').mp h0 k).symm.trans hr0,
              ((stackEq_iff st₁ st₁').mp h1 k).symm.trans hr1⟩

theorem deltaRel_push [DecidableEq K] {d : StackDelta K} {st₀ st₁ : FanStack K}
    (h : DeltaRel d st₀ st₁) (k : K) (b : Bool) :
    DeltaRel (dPush k b d) st₀ (lPush k b st₁) := by
  intro l
  obtain ⟨rem, hr0, hr1⟩ := h l
  unfold dPush
  rw [dGet_dSet, lGet_lPush]
  by_cases hlk : l = k
  · subst hlk
    exact ⟨rem, by simpa using hr0, by simpa [List.cons_append] using congrArg (b :: ·) hr1⟩
  · simp only [hlk, ↓reduceIte]; exact ⟨rem, hr0, hr1⟩

theorem deltaRel_popLocal [DecidableEq K] {d d' : StackDelta K} {st₀ st₁ : FanStack K} {k : K} {b : Bool}
    (h : DeltaRel d st₀ st₁) (hPop : dPopLocal k d = some (b, d')) :
    ∃ st₁', lPop k st₁ = some (b, st₁') ∧ DeltaRel d' st₀ st₁' := by
  unfold dPopLocal at hPop
  cases hPush : (dGet d k).2 with
  | nil => simp [hPush] at hPop
  | cons b0 tl =>
    simp only [hPush, Option.some.injEq, Prod.mk.injEq] at hPop
    rcases hPop with ⟨rfl, rfl⟩
    obtain ⟨remK, hr0K, hr1K⟩ := h k
    rw [hPush, List.cons_append] at hr1K
    refine ⟨lSet st₁ k (tl ++ remK), lPop_eq_some_iff.mpr ⟨tl ++ remK, hr1K, rfl⟩, fun l => ?_⟩
    rw [dGet_dSet, lGet_lSet]
    by_cases hlk : l = k
    · subst hlk; simp only [↓reduceIte]; exact ⟨remK, hr0K, rfl⟩
    · simp only [hlk, ↓reduceIte]; exact h l

theorem deltaRel_popAmb [DecidableEq K] {d : StackDelta K} {st₀ st₁ st₁' : FanStack K} {k : K} {b : Bool}
    (h : DeltaRel d st₀ st₁) (hNone : dPopLocal k d = none) (hPop : lPop k st₁ = some (b, st₁')) :
    DeltaRel (dPopAmb k b d) st₀ st₁' := by
  have hPushNil : (dGet d k).2 = [] := by
    unfold dPopLocal at hNone
    cases hP : (dGet d k).2 with
    | nil => rfl
    | cons _ _ => simp [hP] at hNone
  obtain ⟨tail, hGet1, rfl⟩ := lPop_eq_some_iff.mp hPop
  intro l
  unfold dPopAmb
  rw [dGet_dSet, lGet_lSet]
  by_cases hlk : l = k
  · subst hlk
    obtain ⟨remK, hr0K, hr1K⟩ := h l
    rw [hPushNil, List.nil_append] at hr1K
    have hRemEq : remK = b :: tail := hr1K.symm.trans hGet1
    refine ⟨tail, ?_, by simp [hPushNil]⟩
    simpa [hRemEq, List.append_assoc] using hr0K
  · simp only [hlk, ↓reduceIte]; exact h l

/-- Executable check that a symbolic `StackDelta` acts as the identity (`pop == push` on every key). -/
def deltaIsIdentity [DecidableEq K] (d : StackDelta K) : Bool :=
  d.all fun (_, (pop, push)) => pop == push

theorem deltaIsIdentity_get [DecidableEq K] {d : StackDelta K} (h : deltaIsIdentity d = true) (k : K) :
    (dGet d k).1 = (dGet d k).2 := by
  unfold dGet
  cases hl : d.lookup k with
  | none => rfl
  | some p =>
    have hMem := dMem_of_lookup_some hl
    unfold deltaIsIdentity at h
    have hp := List.all_eq_true.mp h (k, p) hMem
    exact beq_iff_eq.mp hp

theorem deltaRel_identity_stackEq [DecidableEq K] {d : StackDelta K} {st₀ st₁ : FanStack K}
    (h : DeltaRel d st₀ st₁) (hId : deltaIsIdentity d = true) :
    stackEq st₁ st₀ = true := by
  rw [stackEq_iff]
  intro k
  obtain ⟨rem, hr0, hr1⟩ := h k
  rw [hr1, hr0, deltaIsIdentity_get hId k]

/-- Exact prefix stripping on bit lists (`stripPrefix? xs ys = some diff ↔ ys = xs ++ diff`). -/
def stripPrefix? : List Bool → List Bool → Option (List Bool)
  | [], ys => some ys
  | _ :: _, [] => none
  | x :: xs, y :: ys => if x == y then stripPrefix? xs ys else none

theorem stripPrefix?_some_iff {xs ys diff : List Bool} :
    stripPrefix? xs ys = some diff ↔ ys = xs ++ diff := by
  induction xs generalizing ys with
  | nil => simp only [stripPrefix?, Option.some.injEq, List.nil_append]
  | cons x xs ih =>
    cases ys with
    | nil => simp [stripPrefix?]
    | cons y ys =>
      simp only [stripPrefix?, List.cons_append]
      by_cases hxy : x = y
      · subst hxy
        simp only [beq_self_eq_true, ↓reduceIte, ih, List.cons.injEq, true_and]
      · simp [beq_eq_false_iff_ne.mpr hxy, Ne.symm hxy]

theorem stripPrefix?_none_impossible {xs ys : List Bool}
    (h1 : stripPrefix? xs ys = none) (h2 : stripPrefix? ys xs = none) :
    ∀ r1 r2 : List Bool, xs ++ r1 ≠ ys ++ r2 := by
  induction xs generalizing ys with
  | nil => simp [stripPrefix?] at h1
  | cons x xs ih =>
    cases ys with
    | nil => simp [stripPrefix?] at h2
    | cons y ys =>
      intro r1 r2 hEq
      have hCons := List.cons.inj hEq
      have hxy : x = y := hCons.1
      subst hxy
      simp only [stripPrefix?, beq_self_eq_true, ↓reduceIte] at h1 h2
      exact ih h1 h2 r1 r2 hCons.2

/-- Exact symbolic single-key disjointness check between body-lambda delta `(popB, pushB)`,
    substitution-site delta `(popS, pushS)`, and argument local push `pushA`. -/
def deltaDisjointOnKey (popB pushB popS pushS pushA : List Bool) : Bool :=
  match stripPrefix? popB popS with
  | some diff => (pushB ++ diff) != (pushA ++ pushS)
  | none =>
    match stripPrefix? popS popB with
    | some diff => pushB != (pushA ++ pushS ++ diff)
    | none => true

theorem deltaDisjointOnKey_sound {popB pushB popS pushS pushA stApp xst stSubst remB remS : List Bool}
    (hAppB : stApp = popB ++ remB) (hXst : xst = pushB ++ remB)
    (hAppS : stApp = popS ++ remS) (hSub : stSubst = pushS ++ remS)
    (hDisj : deltaDisjointOnKey popB pushB popS pushS pushA = true) :
    xst ≠ pushA ++ stSubst := by
  unfold deltaDisjointOnKey at hDisj
  cases h1 : stripPrefix? popB popS with
  | some diff =>
    rw [h1] at hDisj
    have hNe : pushB ++ diff ≠ pushA ++ pushS := bne_iff_ne.mp hDisj
    have hPopS : popS = popB ++ diff := stripPrefix?_some_iff.mp h1
    have hEqApp : popB ++ remB = popB ++ (diff ++ remS) := by
      rw [← List.append_assoc, ← hPopS, ← hAppS, hAppB]
    have hRemB : remB = diff ++ remS := List.append_cancel_left hEqApp
    rw [hXst, hRemB, ← List.append_assoc, hSub, ← List.append_assoc]
    exact ne_append_right hNe
  | none =>
    rw [h1] at hDisj
    cases h2 : stripPrefix? popS popB with
    | some diff =>
      rw [h2] at hDisj
      have hNe : pushB ≠ pushA ++ pushS ++ diff := bne_iff_ne.mp hDisj
      have hPopB : popB = popS ++ diff := stripPrefix?_some_iff.mp h2
      have hEqApp : popS ++ (diff ++ remB) = popS ++ remS := by
        rw [← List.append_assoc, ← hPopB, ← hAppB, hAppS]
      have hRemS : remS = diff ++ remB := (List.append_cancel_left hEqApp).symm
      rw [hXst, hSub, hRemS, ← List.append_assoc, ← List.append_assoc]
      exact ne_append_right hNe
    | none =>
      exact (stripPrefix?_none_impossible h1 h2 remB remS (hAppB.symm.trans hAppS)).elim

/-- Executable multi-key symbolic disjointness witness across all keys outside `argExp`. -/
def deltaDisjointOff (argExp : List (Option ForkKey))
    (dB dS : StackDelta (Option ForkKey)) (lsA : FanStack (Option ForkKey)) : Bool :=
  let ks := (dB.map Prod.fst ++ dS.map Prod.fst ++ lsA.map Prod.fst).eraseDups
  ks.any fun k =>
    !argExp.contains k &&
    let (popB, pushB) := dGet dB k
    let (popS, pushS) := dGet dS k
    deltaDisjointOnKey popB pushB popS pushS (lGet lsA k)

theorem deltaDisjointOff_sound {argExp : List (Option ForkKey)}
    {dB dS : StackDelta (Option ForkKey)} {lsA stApp xst stSubst : FanStack (Option ForkKey)}
    (hB : DeltaRel dB stApp xst) (hS : DeltaRel dS stApp stSubst)
    (hDisj : deltaDisjointOff argExp dB dS lsA = true) :
    ∃ k, k ∉ argExp ∧ lGet xst k ≠ lGet lsA k ++ lGet stSubst k := by
  unfold deltaDisjointOff at hDisj
  obtain ⟨k, _, hCond⟩ := List.any_eq_true.mp hDisj
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
  have hNotMem : k ∉ argExp := fun hm =>
    Bool.noConfusion ((List.contains_iff_mem.mpr hm).symm.trans hCond.1)
  obtain ⟨remB, hAppB, hXst⟩ := hB k
  obtain ⟨remS, hAppS, hSub⟩ := hS k
  exact ⟨k, hNotMem, deltaDisjointOnKey_sound hAppB hXst hAppS hSub hCond.2⟩

/-- Exact symbolic single-key composition of sequential `StackDelta`s `d1` (`s0 → s1`) and `d2` (`s1 → s2`). -/
def deltaCompKey (pop1 push1 pop2 push2 : List Bool) : Option (List Bool × List Bool) :=
  match stripPrefix? pop2 push1 with
  | some tail => some (pop1, push2 ++ tail)
  | none =>
    match stripPrefix? push1 pop2 with
    | some tail => some (pop1 ++ tail, push2)
    | none => none

theorem deltaCompKey_sound {pop1 push1 pop2 push2 s0 s1 s2 rem1 rem2 : List Bool}
    (h0 : s0 = pop1 ++ rem1) (h1a : s1 = push1 ++ rem1)
    (h1b : s1 = pop2 ++ rem2) (h2 : s2 = push2 ++ rem2) :
    ∃ pop push rem, deltaCompKey pop1 push1 pop2 push2 = some (pop, push) ∧
      s0 = pop ++ rem ∧ s2 = push ++ rem := by
  unfold deltaCompKey
  cases hA : stripPrefix? pop2 push1 with
  | some tail =>
    have hPush1 : push1 = pop2 ++ tail := stripPrefix?_some_iff.mp hA
    have hEq1 : pop2 ++ (tail ++ rem1) = pop2 ++ rem2 := by
      rw [← List.append_assoc, ← hPush1, ← h1a, h1b]
    have hRem2 : rem2 = tail ++ rem1 := (List.append_cancel_left hEq1).symm
    exact ⟨pop1, push2 ++ tail, rem1, rfl, h0, by rw [h2, hRem2, List.append_assoc]⟩
  | none =>
    cases hB : stripPrefix? push1 pop2 with
    | some tail =>
      have hPop2 : pop2 = push1 ++ tail := stripPrefix?_some_iff.mp hB
      have hEq1 : push1 ++ rem1 = push1 ++ (tail ++ rem2) := by
        rw [← List.append_assoc, ← hPop2, ← h1b, h1a]
      have hRem1 : rem1 = tail ++ rem2 := List.append_cancel_left hEq1
      exact ⟨pop1 ++ tail, push2, rem2, rfl, by rw [h0, hRem1, List.append_assoc], h2⟩
    | none =>
      exact (stripPrefix?_none_impossible hA hB rem2 rem1 (h1b.symm.trans h1a)).elim

private def deltaCompGo [DecidableEq K] (d1 d2 : StackDelta K) :
    List K → StackDelta K → Option (StackDelta K)
  | [], acc => some acc
  | k :: rest, acc =>
    let (pop1, push1) := dGet d1 k
    let (pop2, push2) := dGet d2 k
    match deltaCompKey pop1 push1 pop2 push2 with
    | none => none
    | some (pop, push) => deltaCompGo d1 d2 rest (dSet acc k pop push)

/-- Exact symbolic multi-key composition `deltaComp d1 d2`. Returns `none` iff the two deltas
    contradict on some key (mutually unreachable on any common intermediate stack `s1`). -/
def deltaComp [DecidableEq K] (d1 d2 : StackDelta K) : Option (StackDelta K) :=
  let ks := d1.map Prod.fst ++ d2.map Prod.fst
  deltaCompGo d1 d2 ks []

private theorem dGet_eq_nil_of_not_mem_map_fst [DecidableEq K] {d : StackDelta K} {k : K}
    (hNot : k ∉ d.map Prod.fst) : dGet d k = ([], []) := by
  unfold dGet
  cases hl : d.lookup k with
  | none => rfl
  | some p =>
    exact (hNot (List.mem_map.mpr ⟨(k, p), dMem_of_lookup_some hl, rfl⟩)).elim

private theorem deltaCompGo_sound [DecidableEq K] {d1 d2 : StackDelta K} {s0 s1 s2 : FanStack K}
    (h1 : DeltaRel d1 s0 s1) (h2 : DeltaRel d2 s1 s2)
    (ks : List K) (acc : StackDelta K)
    (hAcc : ∀ l, l ∉ ks → ∃ rem, lGet s0 l = (dGet acc l).1 ++ rem ∧ lGet s2 l = (dGet acc l).2 ++ rem) :
    ∃ d12, deltaCompGo d1 d2 ks acc = some d12 ∧ DeltaRel d12 s0 s2 := by
  induction ks generalizing acc with
  | nil =>
    exact ⟨acc, rfl, fun l => hAcc l (by simp)⟩
  | cons k rest ih =>
    obtain ⟨rem1, h0, h1a⟩ := h1 k
    obtain ⟨rem2, h1b, h2k⟩ := h2 k
    obtain ⟨pop, push, rem, hCK, h0', h2'⟩ := deltaCompKey_sound h0 h1a h1b h2k
    have hAcc' : ∀ l, l ∉ rest →
        ∃ r, lGet s0 l = (dGet (dSet acc k pop push) l).1 ++ r ∧
             lGet s2 l = (dGet (dSet acc k pop push) l).2 ++ r := by
      intro l hNotR
      rw [dGet_dSet]
      by_cases hlk : l = k
      · subst hlk; simp only [↓reduceIte]; exact ⟨rem, h0', h2'⟩
      · simp only [hlk, ↓reduceIte]
        exact hAcc l (fun hm => (List.mem_cons.mp hm).elim hlk hNotR)
    obtain ⟨d12, hGo, hRel⟩ := ih (dSet acc k pop push) hAcc'
    exact ⟨d12, by simp only [deltaCompGo, hCK, hGo], hRel⟩

theorem deltaComp_sound [DecidableEq K] {d1 d2 : StackDelta K} {s0 s1 s2 : FanStack K}
    (h1 : DeltaRel d1 s0 s1) (h2 : DeltaRel d2 s1 s2) :
    ∃ d12, deltaComp d1 d2 = some d12 ∧ DeltaRel d12 s0 s2 := by
  unfold deltaComp
  apply deltaCompGo_sound h1 h2
  intro l hNotApp
  have hN1 : l ∉ d1.map Prod.fst := fun hm => hNotApp (List.mem_append_left _ hm)
  have hN2 : l ∉ d2.map Prod.fst := fun hm => hNotApp (List.mem_append_right _ hm)
  have hd1 := dGet_eq_nil_of_not_mem_map_fst hN1
  have hd2 := dGet_eq_nil_of_not_mem_map_fst hN2
  obtain ⟨r1, hr0, hr1a⟩ := h1 l
  obtain ⟨r2, hr1b, hr2⟩ := h2 l
  rw [hd1] at hr0 hr1a
  rw [hd2] at hr1b hr2
  simp only [List.nil_append] at hr0 hr1a hr1b hr2
  exact ⟨lGet s0 l, rfl, by rw [hr2, ← hr1b, hr1a, ← hr0]; rfl⟩

/-- Lifting a balanced Track 31H `FanStack K` into a zero-pop `StackDelta K`. -/
def liftDelta [DecidableEq K] (ls : FanStack K) : StackDelta K :=
  ls.map fun (k, bs) => (k, ([], bs))

theorem dGet_liftDelta [DecidableEq K] (ls : FanStack K) (k : K) :
    dGet (liftDelta ls) k = ([], lGet ls k) := by
  unfold dGet liftDelta lGet
  induction ls with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, bs⟩
    simp only [List.map_cons, List.lookup]
    by_cases hka : k = a
    · subst hka; simp
    · simp only [beq_eq_false_iff_ne.mpr hka, ih]

theorem deltaRel_of_applyLocal [DecidableEq K] (ls stApp : FanStack K) :
    DeltaRel (liftDelta ls) stApp (applyLocal ls stApp) := by
  intro k
  rw [dGet_liftDelta, lGet_applyLocal]
  exact ⟨lGet stApp k, rfl, rfl⟩

/-- Algebraic subsumption of Track 31H's `stackDisjointOff` by `deltaDisjointOff`! -/
theorem deltaDisjointOff_of_stackDisjointOff
    {argExp : List (Option ForkKey)} {lsB lsS lsA : FanStack (Option ForkKey)}
    (h : stackDisjointOff argExp lsB lsS lsA = true) :
    deltaDisjointOff argExp (liftDelta lsB) (liftDelta lsS) lsA = true := by
  unfold stackDisjointOff at h
  unfold deltaDisjointOff
  obtain ⟨k, hMem, hCond⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨k, ?_, ?_⟩
  · have hEqMap : (liftDelta lsB).map Prod.fst = lsB.map Prod.fst := by
      simp [liftDelta, List.map_map, Function.comp_def]
    have hEqMap2 : (liftDelta lsS).map Prod.fst = lsS.map Prod.fst := by
      simp [liftDelta, List.map_map, Function.comp_def]
    rwa [hEqMap, hEqMap2]
  · simp only [dGet_liftDelta, deltaDisjointOnKey, stripPrefix?, List.append_nil]
    exact hCond

end Part36StackDelta

/-! ============================================================================
    PART 3.7 — Fast Worklist Expansion & Delta-Balanced Dynamic Scope Upgrade
               (`isDeltaBalancedLam`, `stackRead_upgrade_delta_balanced`)
    ============================================================================ -/

section Part37DeltaBalancedUpgrade

/-- Bounded worklist fixpoint explorer (used by executable checkers; soundness depends ONLY on
    explicit post-hoc closure `closed = true`, never on fuel or cap). -/
def expandWorklist [BEq α] (step : α → List α) (cap : Nat) : Nat → List α → List α → List α
  | 0, acc, _ => acc
  | _, acc, [] => acc
  | k + 1, acc, front =>
    if acc.length > cap then acc
    else
      let next := (front.flatMap step).filter (fun x => !acc.contains x)
      let nextD := next.eraseDups
      if nextD.isEmpty then acc
      else expandWorklist step cap k (acc ++ nextD) nextD

/-- Symbolic `StackDelta` exploration step inside a physical lambda `lamId`'s body. -/
def lamBodyStepDelta (r : RefState) (lamId : Nat)
    (st : Endpoint × StackDelta (Option ForkKey)) :
    List (Endpoint × StackDelta (Option ForkKey)) :=
  let (e, d) := st
  match Readback.mate r.net e with
  | some (.port i s) =>
    if i == lamId then []
    else match Readback.label r.net i with
    | some .lam => if s == 0 then [(.port i 2, d)] else []
    | some .app => if s == 2 then [(.port i 0, d), (.port i 1, d)] else []
    | some .lapp => if s == 0 then [(.port i 2, d), (.port i 1, d)] else []
    | some .frc | some .nfrcPos | some .nfrcNeg =>
      if s == 0 then [(.port i 1, d)] else if s == 1 then [(.port i 0, d)] else []
    | some .dupNeg =>
      if s == 1 then [(.port i 0, dPush (labelKey r i .dupNeg) false d)]
      else if s == 2 then [(.port i 0, dPush (labelKey r i .dupNeg) true d)]
      else []
    | some .dupPos =>
      if s == 0 then
        let k := labelKey r i .dupPos
        match dPopLocal k d with
        | some (b, d') => [(.port i (if b then 2 else 1), d')]
        | none => [(.port i 1, dPopAmb k false d), (.port i 2, dPopAmb k true d)]
      else []
    | _ => []
  | _ => []

/-- Executable `StackDelta` balance check for physical lambda `lamId`:
    strictly generalizes Track 31H's `isStackBalancedLamAway` by allowing ambient pops followed
    by matching re-pushes (`pop == push`, i.e., `deltaIsIdentity d = true`) before arriving at
    `(.port lamId 1)`! -/
def isDeltaBalancedLam (r : RefState) (lamId : Nat) : Bool :=
  let stS := expandWorklist (lamBodyStepDelta r lamId) 128 64 [(.port lamId 2, [])] [(.port lamId 2, [])]
  let closed := stS.contains (.port lamId 2, []) &&
    stS.all fun s => (lamBodyStepDelta r lamId s).all (stS.contains ·)
  let ok := stS.all fun (e, d) =>
    match Readback.mate r.net e with
    | some (.port i s) => if i == lamId then (s == 1 && deltaIsIdentity d) else true
    | _ => true
  closed && ok

private theorem stackRead_upgrade_delta_balanced_aux [DecidableEq K]
    {g : Net Tag} {keyFn : Nat → Tag → K} {useStack : Nat → Bool} {lamId : Nat}
    (Reach : Endpoint → StackDelta K → Prop)
    (hSeed : Reach (.port lamId 2) [])
    (hStep : ∀ e d i slot tag, Reach e d → Readback.mate g e = some (.port i slot) →
      Readback.label g i = some tag → i ≠ lamId →
      (tag = .lam → slot = 0 → Reach (.port i 2) d) ∧
      (tag = .app → slot = 2 → Reach (.port i 0) d ∧ Reach (.port i 1) d) ∧
      (tag = .lapp → slot = 0 → Reach (.port i 2) d ∧ Reach (.port i 1) d) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → Reach (.port i 1) d) ∧ (slot = 1 → Reach (.port i 0) d)) ∧
      (tag = .dupNeg → (slot = 1 → Reach (.port i 0) (dPush (keyFn i .dupNeg) false d)) ∧
                       (slot = 2 → Reach (.port i 0) (dPush (keyFn i .dupNeg) true d))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b d', dPopLocal (keyFn i .dupPos) d = some (b, d') → Reach (.port i (if b then 2 else 1)) d') ∧
        (dPopLocal (keyFn i .dupPos) d = none →
          Reach (.port i 1) (dPopAmb (keyFn i .dupPos) false d) ∧
          Reach (.port i 2) (dPopAmb (keyFn i .dupPos) true d))))
    (hAtLam : ∀ e d slot, Reach e d → Readback.mate g e = some (.port lamId slot) →
      slot = 1 ∧ deltaIsIdentity d = true)
    (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K) (e : Endpoint) (v : Term)
    (hInv : (∀ xst, (lamId, xst) ∉ env) ∨
      ∃ xst d, Readback.label g lamId = some .lam ∧ (lamId, xst) ∈ env ∧
        (∀ (j : Nat) xst', env[j]? = some (lamId, xst') → stackEq xst' xst = true) ∧
        Reach e d ∧ DeltaRel d xst st)
    (hit : rawStackRead useStack g keyFn fuel env st e = some v) :
    rawStackRead (fun m => if m = lamId then true else useStack m) g keyFn fuel env st e = some v := by
  let u2 := fun m => if m = lamId then true else useStack m
  induction fuel generalizing env st e v with
  | zero => cases hit
  | succ k ih =>
    rw [rawStackRead_succ] at hit ⊢
    unfold stackMove at hit ⊢
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port i slot =>
        simp only [hm] at hit ⊢
        cases hlab : Readback.label g i with
        | none =>
          simp only [hlab] at hit ⊢
          rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
        | some tag =>
          simp only [hlab] at hit ⊢
          by_cases hil : i = lamId
          · subst hil
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
            | frc | nfrcPos | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                rcases hInv with hOut | ⟨_, _, hIsLam, _, _, _, _⟩
                · exact ih env st (.port i 1) v (.inl hOut) hit
                · rw [hlab] at hIsLam; cases hIsLam
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  rcases hInv with hOut | ⟨_, _, hIsLam, _, _, _, _⟩
                  · exact ih env st (.port i 0) v (.inl hOut) hit
                  · rw [hlab] at hIsLam; cases hIsLam
                · simp [classify] at hit
            | app =>
              rcases slot with _ | s1
              · simp [classify] at hit
              · rcases s1 with _ | s2
                · simp [classify] at hit
                · rcases s2 with _ | _
                  · simp only [classify] at hit ⊢
                    obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                    rcases hInv with hOut | ⟨_, _, hIsLam, _, _, _, _⟩
                    · rw [ih env st (.port i 0) fn (.inl hOut) hF,
                          ih env st (.port i 1) arg (.inl hOut) hA]; rfl
                    · rw [hlab] at hIsLam; cases hIsLam
                  · simp [classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [classify] at hit ⊢
                obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                rcases hInv with hOut | ⟨_, _, hIsLam, _, _, _, _⟩
                · rw [ih env st (.port i 2) fn (.inl hOut) hF,
                      ih env st (.port i 1) arg (.inl hOut) hA]; rfl
                · rw [hlab] at hIsLam; cases hIsLam
              · simp [classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · simp at hit
              · rcases s1 with _ | s2
                · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                  rcases hInv with hOut | ⟨_, _, hIsLam, _, _, _, _⟩
                  · exact ih env _ (.port i 0) v (.inl hOut) hit
                  · rw [hlab] at hIsLam; cases hIsLam
                · rcases s2 with _ | _
                  · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit ⊢
                    rcases hInv with hOut | ⟨_, _, hIsLam, _, _, _, _⟩
                    · exact ih env _ (.port i 0) v (.inl hOut) hit
                    · rw [hlab] at hIsLam; cases hIsLam
                  · simp at hit
            | dupPos =>
              rcases slot with _ | _
              · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                cases hP : lPop (keyFn i .dupPos) st with
                | none => simp [hP] at hit
                | some pr =>
                  simp only [hP] at hit ⊢
                  rcases hInv with hOut | ⟨_, _, hIsLam, _, _, _, _⟩
                  · exact ih env pr.2 (.port i (if pr.1 then 2 else 1)) v (.inl hOut) hit
                  · rw [hlab] at hIsLam; cases hIsLam
              · simp at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                rcases hInv with hOut | ⟨_, d, _, _, _, hR, _⟩
                · have hInv' : ∃ xst d, Readback.label g i = some .lam ∧
                      (i, xst) ∈ (i, st) :: env ∧
                      (∀ (j : Nat) xst', ((i, st) :: env)[j]? = some (i, xst') → stackEq xst' xst = true) ∧
                      Reach (.port i 2) d ∧ DeltaRel d xst st := by
                    refine ⟨st, [], hlab, List.mem_cons_self, ?_, hSeed, deltaRel_nil st⟩
                    intro j xst' hAt
                    cases j with
                    | zero => cases Option.some.inj hAt; exact stackEq_refl st
                    | succ j' => exact (hOut xst' (List.mem_of_getElem? hAt)).elim
                  rw [ih ((i, st) :: env) st (.port i 2) body (.inr hInv') hB]; rfl
                · obtain ⟨hEq1, _⟩ := hAtLam e d 0 hR hm
                  cases hEq1
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  cases hp : stackPositions useStack env i st with
                  | nil => simp [hp] at hit
                  | cons idx tl =>
                    cases tl with
                    | cons _ _ => simp [hp] at hit
                    | nil =>
                      rw [hp] at hit; dsimp only at hit; cases hit
                      obtain ⟨xst0, hAt0, _⟩ := mem_stackPositions.mp (by rw [hp]; exact List.mem_cons_self)
                      rcases hInv with hOut | ⟨xst, d, _, _, hUniq, hR, hRel⟩
                      · exact (hOut xst0 (List.mem_of_getElem? hAt0)).elim
                      · obtain ⟨_, hId⟩ := hAtLam e d 1 hR hm
                        have hStX : stackEq st xst = true := deltaRel_identity_stackEq hRel hId
                        have hPos2 : stackPositions u2 env i st = [idx] := by
                          have hMem2 : idx ∈ stackPositions u2 env i st :=
                            mem_stackPositions.mpr ⟨xst0, hAt0, fun _ =>
                              stackEq_trans (hUniq idx xst0 hAt0) (stackEq_symm hStX)⟩
                          refine UniqueSourceUse.only_one (stackPositions_nodup u2 env i st) hMem2 ?_
                          intro j hj
                          obtain ⟨xstJ, hAtJ, hEqJ⟩ := mem_stackPositions.mp hj
                          have hMem1 : j ∈ stackPositions useStack env i st :=
                            mem_stackPositions.mpr ⟨xstJ, hAtJ, fun _ => hEqJ (by simp [u2])⟩
                          rw [hp, List.mem_singleton] at hMem1
                          exact hMem1
                        rw [hPos2]
                · simp [classify] at hit
          · -- `i ≠ lamId`
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
            | frc =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                refine ih env st (.port i 1) v ?_ hit
                rcases hInv with hOut | ⟨xst, d, hIsLam, hM, hU, hR, hRel⟩
                · exact .inl hOut
                · exact .inr ⟨xst, d, hIsLam, hM, hU,
                    ((hStep e d i 0 .frc hR hm hlab hil).2.2.2.1 (.inl rfl)).1 rfl, hRel⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  refine ih env st (.port i 0) v ?_ hit
                  rcases hInv with hOut | ⟨xst, d, hIsLam, hM, hU, hR, hRel⟩
                  · exact .inl hOut
                  · exact .inr ⟨xst, d, hIsLam, hM, hU,
                      ((hStep e d i 1 .frc hR hm hlab hil).2.2.2.1 (.inl rfl)).2 rfl, hRel⟩
                · simp [classify] at hit
            | nfrcPos =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                refine ih env st (.port i 1) v ?_ hit
                rcases hInv with hOut | ⟨xst, d, hIsLam, hM, hU, hR, hRel⟩
                · exact .inl hOut
                · exact .inr ⟨xst, d, hIsLam, hM, hU,
                    ((hStep e d i 0 .nfrcPos hR hm hlab hil).2.2.2.1 (.inr (.inl rfl))).1 rfl, hRel⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  refine ih env st (.port i 0) v ?_ hit
                  rcases hInv with hOut | ⟨xst, d, hIsLam, hM, hU, hR, hRel⟩
                  · exact .inl hOut
                  · exact .inr ⟨xst, d, hIsLam, hM, hU,
                      ((hStep e d i 1 .nfrcPos hR hm hlab hil).2.2.2.1 (.inr (.inl rfl))).2 rfl, hRel⟩
                · simp [classify] at hit
            | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                refine ih env st (.port i 1) v ?_ hit
                rcases hInv with hOut | ⟨xst, d, hIsLam, hM, hU, hR, hRel⟩
                · exact .inl hOut
                · exact .inr ⟨xst, d, hIsLam, hM, hU,
                    ((hStep e d i 0 .nfrcNeg hR hm hlab hil).2.2.2.1 (.inr (.inr rfl))).1 rfl, hRel⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  refine ih env st (.port i 0) v ?_ hit
                  rcases hInv with hOut | ⟨xst, d, hIsLam, hM, hU, hR, hRel⟩
                  · exact .inl hOut
                  · exact .inr ⟨xst, d, hIsLam, hM, hU,
                      ((hStep e d i 1 .nfrcNeg hR hm hlab hil).2.2.2.1 (.inr (.inr rfl))).2 rfl, hRel⟩
                · simp [classify] at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [classify] at hit ⊢
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hInv' : (∀ xst, (lamId, xst) ∉ (i, st) :: env) ∨
                    ∃ xst d, Readback.label g lamId = some .lam ∧
                      (lamId, xst) ∈ (i, st) :: env ∧
                      (∀ (j : Nat) xst', ((i, st) :: env)[j]? = some (lamId, xst') → stackEq xst' xst = true) ∧
                      Reach (.port i 2) d ∧ DeltaRel d xst st := by
                  rcases hInv with hOut | ⟨xst, d, hIsLam, hM, hU, hR, hRel⟩
                  · left; intro xst hm'; rcases List.mem_cons.mp hm' with hEq | htl
                    · exact hil (Prod.mk.inj hEq).1.symm
                    · exact hOut xst htl
                  · right
                    refine ⟨xst, d, hIsLam, List.mem_cons_of_mem _ hM, ?_,
                      (hStep e d i 0 .lam hR hm hlab hil).1 rfl rfl, hRel⟩
                    intro j xst' hAt
                    cases j with
                    | zero => exact (hil (Prod.mk.inj (Option.some.inj hAt)).1).elim
                    | succ j' => exact hU j' xst' hAt
                rw [ih ((i, st) :: env) st (.port i 2) body hInv' hB]; rfl
              · rcases s1 with _ | _
                · simp only [classify] at hit ⊢
                  have hEqU : stackPositions u2 env i st = stackPositions useStack env i st := by
                    simp [stackPositions, u2, hil]
                  rw [hEqU]; exact hit
                · simp [classify] at hit
            | app =>
              rcases slot with _ | s1
              · simp [classify] at hit
              · rcases s1 with _ | s2
                · simp [classify] at hit
                · rcases s2 with _ | _
                  · simp only [classify] at hit ⊢
                    obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                    rcases hInv with hOut | ⟨xst, d, hIsLam, hM, hU, hR0, hRel⟩
                    · rw [ih env st (.port i 0) fn (.inl hOut) hF,
                          ih env st (.port i 1) arg (.inl hOut) hA]; rfl
                    · obtain ⟨hR1, hR2⟩ := (hStep e d i 2 .app hR0 hm hlab hil).2.1 rfl rfl
                      rw [ih env st (.port i 0) fn (.inr ⟨xst, d, hIsLam, hM, hU, hR1, hRel⟩) hF,
                          ih env st (.port i 1) arg (.inr ⟨xst, d, hIsLam, hM, hU, hR2, hRel⟩) hA]; rfl
                  · simp [classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [classify] at hit ⊢
                obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                rcases hInv with hOut | ⟨xst, d, hIsLam, hM, hU, hR0, hRel⟩
                · rw [ih env st (.port i 2) fn (.inl hOut) hF,
                      ih env st (.port i 1) arg (.inl hOut) hA]; rfl
                · obtain ⟨hR1, hR2⟩ := (hStep e d i 0 .lapp hR0 hm hlab hil).2.2.1 rfl rfl
                  rw [ih env st (.port i 2) fn (.inr ⟨xst, d, hIsLam, hM, hU, hR1, hRel⟩) hF,
                      ih env st (.port i 1) arg (.inr ⟨xst, d, hIsLam, hM, hU, hR2, hRel⟩) hA]; rfl
              · simp [classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · simp at hit
              · rcases s1 with _ | s2
                · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                  refine ih env _ (.port i 0) v ?_ hit
                  rcases hInv with hOut | ⟨xst, d, hIsLam, hM, hU, hR0, hRel⟩
                  · exact .inl hOut
                  · exact .inr ⟨xst, dPush (keyFn i .dupNeg) false d, hIsLam, hM, hU,
                      ((hStep e d i 1 .dupNeg hR0 hm hlab hil).2.2.2.2.1 rfl).1 rfl,
                      deltaRel_push hRel (keyFn i .dupNeg) false⟩
                · rcases s2 with _ | _
                  · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit ⊢
                    refine ih env _ (.port i 0) v ?_ hit
                    rcases hInv with hOut | ⟨xst, d, hIsLam, hM, hU, hR0, hRel⟩
                    · exact .inl hOut
                    · exact .inr ⟨xst, dPush (keyFn i .dupNeg) true d, hIsLam, hM, hU,
                        ((hStep e d i 2 .dupNeg hR0 hm hlab hil).2.2.2.2.1 rfl).2 rfl,
                        deltaRel_push hRel (keyFn i .dupNeg) true⟩
                  · simp at hit
            | dupPos =>
              rcases slot with _ | _
              · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                cases hP : lPop (keyFn i .dupPos) st with
                | none => simp [hP] at hit
                | some pr =>
                  rcases pr with ⟨b, st'⟩
                  simp only [hP] at hit ⊢
                  refine ih env st' (.port i (if b then 2 else 1)) v ?_ hit
                  rcases hInv with hOut | ⟨xst, d, hIsLam, hM, hU, hR0, hRel⟩
                  · exact .inl hOut
                  · cases hDL : dPopLocal (keyFn i .dupPos) d with
                    | some res =>
                      rcases res with ⟨b0, d'⟩
                      obtain ⟨st1', hP1, hRel'⟩ := deltaRel_popLocal hRel hDL
                      rw [hP] at hP1
                      rcases Prod.mk.inj (Option.some.inj hP1) with ⟨rfl, rfl⟩
                      exact .inr ⟨xst, d', hIsLam, hM, hU,
                        (hStep e d i 0 .dupPos hR0 hm hlab hil).2.2.2.2.2 rfl rfl |>.1 b d' hDL,
                        hRel'⟩
                    | none =>
                      obtain ⟨hS1, hS2⟩ := (hStep e d i 0 .dupPos hR0 hm hlab hil).2.2.2.2.2 rfl rfl |>.2 hDL
                      have hRel' := deltaRel_popAmb hRel hDL hP
                      cases b with
                      | false => exact .inr ⟨xst, _, hIsLam, hM, hU, hS1, hRel'⟩
                      | true => exact .inr ⟨xst, _, hIsLam, hM, hU, hS2, hRel'⟩
              · simp at hit

/-- **Delta-Balanced Dynamic Scope Upgrade (`stackRead_upgrade_delta_balanced`)**:
    Upgrades any delta-balanced physical lambda (`isDeltaBalancedLam r lamId = true`, allowing
    ambient pops followed by matching re-pushes `([false], [false])` / `([true], [true])`!) to
    stack-indexed mode `useStack lamId = true` at the exact same fuel! -/
theorem stackRead_upgrade_delta_balanced {useStack : Nat → Bool} {r : RefState} {v : Term}
    {lamId : Nat}
    (hBal : isDeltaBalancedLam r lamId = true)
    (hs : stackReadWith useStack r v) :
    stackReadWith (fun m => if m = lamId then true else useStack m) r v := by
  unfold isDeltaBalancedLam at hBal
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hBal
  rcases hBal with ⟨⟨hSeed, hAll⟩, hOk⟩
  let stS := expandWorklist (lamBodyStepDelta r lamId) 128 64 [(.port lamId 2, [])] [(.port lamId 2, [])]
  let Reach : Endpoint → StackDelta (Option ForkKey) → Prop := fun e d => (e, d) ∈ stS
  have hStep : ∀ e d i slot tag, Reach e d → Readback.mate r.net e = some (.port i slot) →
      Readback.label r.net i = some tag → i ≠ lamId →
      (tag = .lam → slot = 0 → Reach (.port i 2) d) ∧
      (tag = .app → slot = 2 → Reach (.port i 0) d ∧ Reach (.port i 1) d) ∧
      (tag = .lapp → slot = 0 → Reach (.port i 2) d ∧ Reach (.port i 1) d) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → Reach (.port i 1) d) ∧ (slot = 1 → Reach (.port i 0) d)) ∧
      (tag = .dupNeg → (slot = 1 → Reach (.port i 0) (dPush (labelKey r i .dupNeg) false d)) ∧
                       (slot = 2 → Reach (.port i 0) (dPush (labelKey r i .dupNeg) true d))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b d', dPopLocal (labelKey r i .dupPos) d = some (b, d') → Reach (.port i (if b then 2 else 1)) d') ∧
        (dPopLocal (labelKey r i .dupPos) d = none →
          Reach (.port i 1) (dPopAmb (labelKey r i .dupPos) false d) ∧
          Reach (.port i 2) (dPopAmb (labelKey r i .dupPos) true d))) := by
    intro e d i slot tag hIn hm hlab hne
    have hC := hAll (e, d) hIn
    have hNeB : (i == lamId) = false := beq_eq_false_iff_ne.mpr hne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl rfl; exact hC _ (by simp [lamBodyStepDelta, hm, hNeB, hlab])
    · rintro rfl rfl; exact ⟨hC _ (by simp [lamBodyStepDelta, hm, hNeB, hlab]), hC _ (by simp [lamBodyStepDelta, hm, hNeB, hlab])⟩
    · rintro rfl rfl; exact ⟨hC _ (by simp [lamBodyStepDelta, hm, hNeB, hlab]), hC _ (by simp [lamBodyStepDelta, hm, hNeB, hlab])⟩
    · rintro (rfl | rfl | rfl) <;>
        exact ⟨fun hs => by subst hs; exact hC _ (by simp [lamBodyStepDelta, hm, hNeB, hlab]),
               fun hs => by subst hs; exact hC _ (by simp [lamBodyStepDelta, hm, hNeB, hlab])⟩
    · rintro rfl
      exact ⟨fun hs => by subst hs; exact hC _ (by simp [lamBodyStepDelta, hm, hNeB, hlab]),
             fun hs => by subst hs; exact hC _ (by simp [lamBodyStepDelta, hm, hNeB, hlab])⟩
    · rintro rfl rfl
      exact ⟨fun b d' hP => hC _ (by simp [lamBodyStepDelta, hm, hNeB, hlab, hP]),
             fun hN => ⟨hC _ (by simp [lamBodyStepDelta, hm, hNeB, hlab, hN]),
                        hC _ (by simp [lamBodyStepDelta, hm, hNeB, hlab, hN])⟩⟩
  have hAtLam : ∀ e d slot, Reach e d → Readback.mate r.net e = some (.port lamId slot) →
      slot = 1 ∧ deltaIsIdentity d = true := by
    intro e d slot hIn hm
    have h := hOk (e, d) hIn
    rw [hm] at h
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    exact h
  obtain ⟨fuel, hit⟩ := hs
  exact ⟨fuel, stackRead_upgrade_delta_balanced_aux Reach hSeed hStep hAtLam fuel [] [] (.pin 0) v
    (.inl fun _ hm => nomatch hm) hit⟩

end Part37DeltaBalancedUpgrade

/-! ============================================================================
    PART 3.8 — Unbalanced Pop-Across-Binder Self-Nested Physical-Lambda
               `LAM × APP` β-Development (`checkStackUnbalancedBeta`,
               `stack_unbalanced_beta_develop`, `step_stack_unbalanced_self_nested_beta`)
    ============================================================================ -/

section Part38UnbalancedStackBeta

/-- Bounded worklist argument explorer for active β `(p, n)`. -/
def expandBetaArgFast (r : RefState) (p n : Nat) (cap : Nat) :
    Nat → List (Endpoint × FanStack (Option ForkKey)) →
    List (Endpoint × FanStack (Option ForkKey)) → List (Option ForkKey) →
    List (Endpoint × FanStack (Option ForkKey)) × List (Option ForkKey)
  | 0, acc, _, exp => (acc, exp)
  | _, acc, [], exp => (acc, exp)
  | k + 1, acc, front, exp =>
    if acc.length > cap then (acc, exp)
    else
      let res := front.map (betaArgStep r p n)
      let nextS := ((res.flatMap Prod.fst).filter (fun x => !acc.contains x)).eraseDups
      let nextK := ((res.flatMap Prod.snd).filter (fun x => !exp.contains x)).eraseDups
      if nextS.isEmpty && nextK.isEmpty then (acc, exp)
      else expandBetaArgFast r p n cap k (acc ++ nextS) nextS (exp ++ nextK)

/-- Symbolic `StackDelta` body explorer for active β `(p, n)`:
    tracks exact `(popped, pushed)` deltas across arbitrary unbalanced `DUP+` ambient pops! -/
def betaBodyStepDelta (r : RefState) (p n : Nat)
    (st : Endpoint × StackDelta (Option ForkKey)) :
    List (Endpoint × StackDelta (Option ForkKey)) :=
  let (e, d) := st
  match Readback.mate r.net e with
  | some (.port i s) =>
    if i == p || i == n then []
    else match Readback.label r.net i with
    | some .lam => if s == 0 then [(.port i 2, d)] else []
    | some .app => if s == 2 then [(.port i 0, d), (.port i 1, d)] else []
    | some .lapp => if s == 0 then [(.port i 2, d), (.port i 1, d)] else []
    | some .frc | some .nfrcPos | some .nfrcNeg =>
      if s == 0 then [(.port i 1, d)] else if s == 1 then [(.port i 0, d)] else []
    | some .dupNeg =>
      if s == 1 then [(.port i 0, dPush (labelKey r i .dupNeg) false d)]
      else if s == 2 then [(.port i 0, dPush (labelKey r i .dupNeg) true d)]
      else []
    | some .dupPos =>
      if s == 0 then
        let k := labelKey r i .dupPos
        match dPopLocal k d with
        | some (b, d') => [(.port i (if b then 2 else 1), d')]
        | none => [(.port i 1, dPopAmb k false d), (.port i 2, dPopAmb k true d)]
      else []
    | _ => []
  | _ => []

/-- Symbolic `StackDelta` ambient-lambda reachability step stopping ONLY at `(p, n)`,
    supporting already-self-nested ambient lambdas `lamId ∈ Γ`! -/
def lamReachStepDelta (r : RefState) (p n : Nat)
    (st : Endpoint × StackDelta (Option ForkKey)) :
    List (Endpoint × StackDelta (Option ForkKey)) :=
  let (e, d) := st
  match Readback.mate r.net e with
  | some (.port i s) =>
    if i == p || i == n then []
    else match Readback.label r.net i with
    | some .lam => if s == 0 then [(.port i 2, d)] else []
    | some .app => if s == 2 then [(.port i 0, d), (.port i 1, d)] else []
    | some .lapp => if s == 0 then [(.port i 2, d), (.port i 1, d)] else []
    | some .frc | some .nfrcPos | some .nfrcNeg =>
      if s == 0 then [(.port i 1, d)] else if s == 1 then [(.port i 0, d)] else []
    | some .dupNeg =>
      if s == 1 then [(.port i 0, dPush (labelKey r i .dupNeg) false d)]
      else if s == 2 then [(.port i 0, dPush (labelKey r i .dupNeg) true d)]
      else []
    | some .dupPos =>
      if s == 0 then
        let k := labelKey r i .dupPos
        match dPopLocal k d with
        | some (b, d') => [(.port i (if b then 2 else 1), d')]
        | none => [(.port i 1, dPopAmb k false d), (.port i 2, dPopAmb k true d)]
      else []
    | _ => []
  | _ => []

/-- Executable `StackDelta` ambient-`Γ` separation check for an already-stack-indexed lambda `lamId`
    referenced in `arg` at local stack `lsA`: proves that every path `dG` from `(.port lamId 2)` to
    `(.port n 2)` separates `(lamId, xst) ∈ Γ` from BOTH the pre-β stack (`dG` + `lsA`) AND every
    post-β substituted stack (`deltaComp dG dS` + `lsA`)! -/
def checkGammaSep (r : RefState) (lamId p n : Nat) (argExp : List (Option ForkKey))
    (substSites : List (StackDelta (Option ForkKey))) (lsA : FanStack (Option ForkKey)) : Bool :=
  let stS := expandWorklist (lamReachStepDelta r p n) 128 64 [(.port lamId 2, [])] [(.port lamId 2, [])]
  let closed := stS.contains (.port lamId 2, []) &&
    stS.all fun s => (lamReachStepDelta r p n s).all (stS.contains ·)
  let hitsN := stS.filterMap fun (e, d) =>
    match Readback.mate r.net e with
    | some (.port i 2) => if i == n then some d else none
    | _ => none
  closed && hitsN.all fun dG =>
    deltaDisjointOff argExp [] dG lsA &&
    substSites.all fun dS =>
      match deltaComp dG dS with
      | none => true
      | some dGS => deltaDisjointOff argExp [] dGS lsA

/-- **Executable Unbalanced Pop-Across-Binder Self-Nested β Checker (`checkStackUnbalancedBeta`)**:
    Strictly generalizes Track 31H's `checkStackSelfNestedBeta` by:
    1. Tracking exact `(popped, pushed)` `StackDelta`s across arbitrary unbalanced ambient pops
       (`noPopB = false` or `noPopS = false`),
    2. Upgrading overlap lambdas via `isDeltaBalancedLam`,
    3. Separating ALREADY-self-nested ambient binders `(i, xst) ∈ Γ` via `checkGammaSep` + `deltaComp`! -/
def checkStackUnbalancedBeta (r : RefState) (scopedLams : List Nat) (f : Frame) : Option (List Nat) :=
  if f.action == beta && !isIdentityBeta f then
    let g := r.net
    let p := f.positiveId
    let n := f.negativeId
    let pairA := expandBetaArgFast r p n 128 64 [(.port n 1, [])] [(.port n 1, [])] []
    let argS := pairA.1
    let argExp := pairA.2
    let bodyS := expandWorklist (betaBodyStepDelta r p n) 128 64 [(.port p 2, [])] [(.port p 2, [])]
    let argClosed := argS.contains (.port n 1, []) && argS.all fun s =>
      let (kids, ks) := betaArgStep r p n s
      kids.all (argS.contains ·) && ks.all (argExp.contains ·)
    let bodyClosed := bodyS.contains (.port p 2, []) && bodyS.all fun s =>
      (betaBodyStepDelta r p n s).all (bodyS.contains ·)
    let argAway := argS.all fun (e, _) =>
      match Readback.mate g e with | some (.port i _) => i != p && i != n | _ => true
    let bodyAway := bodyS.all fun (e, d) =>
      match Readback.mate g e with
      | some (.port i s) =>
        if i == p && s == 1 then argExp.all (fun k => (dGet d k).1 == (dGet d k).2)
        else i != p && i != n
      | _ => true
    let substSites := bodyS.filterMap fun (e, d) =>
      match Readback.mate g e with | some (.port i 1) => if i == p then some d else none | _ => none
    let argBinders := argS.filterMap fun (e, lsA) =>
      match Readback.mate g e with
      | some (.port i 1) => if Readback.label g i == some .lam then some (i, lsA) else none
      | _ => none
    let bodyLams := bodyS.filterMap fun (e, dB) =>
      match Readback.mate g e with
      | some (.port i 0) => if Readback.label g i == some .lam then some (i, dB) else none
      | _ => none
    let overlap := dedupNat (bodyLams.filterMap fun (i, _) =>
      if argBinders.any (fun (j, _) => j == i) then some i else none)
    let scoped' := dedupNat (scopedLams ++ overlap)
    let overlapOk := overlap.all fun i =>
      (scopedLams.contains i || isDeltaBalancedLam r i) &&
      (bodyLams.all fun (j, dB) =>
        if j == i then
          substSites.all fun dS =>
            argBinders.all fun (k, lsA) =>
              if k == i then deltaDisjointOff argExp dB dS lsA else true
        else true)
    let scopedArgOk := argBinders.all fun (i, lsA) =>
      if scoped'.contains i then
        substSites.all deltaIsIdentity || checkGammaSep r i p n argExp substSites lsA
      else true
    if argClosed && bodyClosed && argAway && bodyAway && overlapOk && scopedArgOk then
      some (scoped'.filter (· != p))
    else none
  else none

/-- **Generalized Unbalanced Weakening Lemma (`stackPositions_weaken_unbalanced`)**:
    Strictly generalizes `stackPositions_weaken_selfNested` to allow ALREADY-self-nested ambient
    binders `(i, xst) ∈ Γ` whenever `xst` is separated from BOTH the pre-β stack (`stApp`) AND
    the post-β stack (`stSubst`) on some off-`ArgExp` key! -/
private theorem stackPositions_weaken_unbalanced [DecidableEq K]
    (useStack₁ useStack₂ : Nat → Bool) {ArgExp : K → Prop}
    {stApp stSubst ls stBase₁ stBase₂ : FanStack K}
    {locals'₁ locals'₂ locals Γ : List (Nat × FanStack K)} {i idx : Nat}
    (hUseEq : useStack₂ i = useStack₁ i)
    (hRel : ArgLocalRel ArgExp stApp stSubst locals'₁ locals'₂)
    (hExpAgree : ∀ k, ArgExp k → lGet stBase₂ k = lGet stBase₁ k)
    (hOff₁ : ∀ k, ¬ ArgExp k → lGet stBase₁ k = lGet stApp k)
    (hOff₂ : ∀ k, ¬ ArgExp k → lGet stBase₂ k = lGet stSubst k)
    (hLocalsAvoid : ∀ xst, (i, xst) ∈ locals →
      useStack₁ i = true ∧ ∃ k, ¬ ArgExp k ∧ lGet xst k ≠ lGet ls k ++ lGet stSubst k)
    (hGammaOk : useStack₁ i = true →
      stackEq stSubst stApp = true ∨
      ∀ xst, (i, xst) ∈ Γ →
        (∃ k, ¬ ArgExp k ∧ lGet xst k ≠ lGet ls k ++ lGet stApp k) ∧
        (∃ k, ¬ ArgExp k ∧ lGet xst k ≠ lGet ls k ++ lGet stSubst k))
    (hpos : stackPositions useStack₁ (locals'₁ ++ Γ) i (applyLocal ls stBase₁) = [idx]) :
    stackPositions useStack₂ (locals'₂ ++ locals ++ Γ) i (applyLocal ls stBase₂) =
      [shiftAbove locals'₁.length locals.length idx] := by
  let st₁ := applyLocal ls stBase₁
  let st₂ := applyLocal ls stBase₂
  have hGammaStEq : useStack₁ i = true → stackEq stSubst stApp = true → stackEq st₂ st₁ = true := by
    intro _ hSA
    rw [stackEq_iff]; intro k
    simp only [st₁, st₂, lGet_applyLocal]
    by_cases hE : ArgExp k
    · rw [hExpAgree k hE]
    · rw [hOff₁ k hE, hOff₂ k hE, (stackEq_iff _ _).mp hSA k]
  obtain ⟨xst0, hAt0, hSt0⟩ := mem_stackPositions.mp (by rw [hpos]; exact List.mem_cons_self)
  have hMemNew : shiftAbove locals'₁.length locals.length idx ∈ stackPositions useStack₂ (locals'₂ ++ locals ++ Γ) i st₂ := by
    unfold shiftAbove
    by_cases hlt : idx < locals'₁.length
    · have hlt2 : idx < locals'₂.length := hRel.len_eq ▸ hlt
      simp only [hlt, ↓reduceIte]
      rw [List.getElem?_append_left hlt] at hAt0
      have hEntry := hRel.entry_rel idx hlt hlt2
      have hAt1 : locals'₁[idx]'hlt = (i, xst0) := (List.getElem?_eq_some_iff.mp hAt0).2
      have hFst2 : (locals'₂[idx]'hlt2).1 = i := by rw [← hEntry.1, hAt1]
      have hAt2 : (locals'₂ ++ locals ++ Γ)[idx]? = some (i, (locals'₂[idx]'hlt2).2) := by
        rw [List.append_assoc, List.getElem?_append_left hlt2, List.getElem?_eq_getElem hlt2]
        congr 1; exact Prod.ext hFst2 rfl
      refine mem_stackPositions.mpr ⟨(locals'₂[idx]'hlt2).2, hAt2, fun hu2 => ?_⟩
      have hu1 : useStack₁ i = true := hUseEq ▸ hu2
      have hOn : ∀ k, ArgExp k → lGet xst0 k = lGet (locals'₂[idx]'hlt2).2 k := by
        intro k hk; have := hEntry.2.1 k hk; rwa [hAt1] at this
      have hOff : ∀ k, ¬ ArgExp k → ∃ pref, lGet xst0 k = pref ++ lGet stApp k ∧
          lGet (locals'₂[idx]'hlt2).2 k = pref ++ lGet stSubst k := by
        intro k hk; have := hEntry.2.2 k hk; rwa [hAt1] at this
      exact (stackEq_argLocal_iff hOn hOff hExpAgree hOff₁ hOff₂).mp (hSt0 hu1)
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_append_right (by omega)] at hAt0
      have hAt2 : (locals'₂ ++ locals ++ Γ)[locals.length + idx]? = some (i, xst0) := by
        have hLen := hRel.len_eq
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        rw [List.getElem?_append_right (by omega)]
        have hSub : locals.length + idx - locals'₂.length - locals.length = idx - locals'₁.length := by omega
        rw [hSub]; exact hAt0
      refine mem_stackPositions.mpr ⟨xst0, hAt2, fun hu2 => ?_⟩
      have hu1 : useStack₁ i = true := hUseEq ▸ hu2
      rcases hGammaOk hu1 with hSA | hSep
      · exact stackEq_trans (hSt0 hu1) (stackEq_symm (hGammaStEq hu1 hSA))
      · obtain ⟨⟨k, hNotE, hNe⟩, _⟩ := hSep xst0 (List.mem_of_getElem? hAt0)
        have hEqK := (stackEq_iff _ _).mp (hSt0 hu1) k
        simp only [lGet_applyLocal, hOff₁ k hNotE] at hEqK
        exact (hNe hEqK).elim
  refine UniqueSourceUse.only_one (stackPositions_nodup useStack₂ (locals'₂ ++ locals ++ Γ) i st₂) hMemNew ?_
  intro j hj
  obtain ⟨xstJ, hAtJ, hStJ⟩ := mem_stackPositions.mp hj
  rw [List.append_assoc] at hAtJ
  by_cases hj1 : j < locals'₂.length
  · have hj1' : j < locals'₁.length := hRel.len_eq.symm ▸ hj1
    rw [List.getElem?_append_left hj1] at hAtJ
    have hEntry := hRel.entry_rel j hj1' hj1
    have hAt2 : locals'₂[j]'hj1 = (i, xstJ) := (List.getElem?_eq_some_iff.mp hAtJ).2
    have hFst1 : (locals'₁[j]'hj1').1 = i := by rw [hEntry.1, hAt2]
    have hAtOld : (locals'₁ ++ Γ)[j]? = some (i, (locals'₁[j]'hj1').2) := by
      rw [List.getElem?_append_left hj1', List.getElem?_eq_getElem hj1']
      congr 1; exact Prod.ext hFst1 rfl
    have hMemOld : j ∈ stackPositions useStack₁ (locals'₁ ++ Γ) i st₁ := by
      refine mem_stackPositions.mpr ⟨(locals'₁[j]'hj1').2, hAtOld, fun hu1 => ?_⟩
      have hu2 : useStack₂ i = true := hUseEq.symm ▸ hu1
      have hOn : ∀ k, ArgExp k → lGet (locals'₁[j]'hj1').2 k = lGet xstJ k := by
        intro k hk; have := hEntry.2.1 k hk; rwa [hAt2] at this
      have hOff : ∀ k, ¬ ArgExp k → ∃ pref, lGet (locals'₁[j]'hj1').2 k = pref ++ lGet stApp k ∧
          lGet xstJ k = pref ++ lGet stSubst k := by
        intro k hk; have := hEntry.2.2 k hk; rwa [hAt2] at this
      exact (stackEq_argLocal_iff hOn hOff hExpAgree hOff₁ hOff₂).mpr (hStJ hu2)
    rw [hpos, List.mem_singleton] at hMemOld
    subst hMemOld; simp [shiftAbove, hj1']
  · rw [List.getElem?_append_right (by omega)] at hAtJ
    by_cases hj2 : j - locals'₂.length < locals.length
    · rw [List.getElem?_append_left hj2] at hAtJ
      obtain ⟨hu1, k, hNotE, hNe⟩ := hLocalsAvoid xstJ (List.mem_of_getElem? hAtJ)
      have hEqSt := (stackEq_iff _ _).mp (hStJ (hUseEq.symm ▸ hu1)) k
      simp only [lGet_applyLocal, hOff₂ k hNotE] at hEqSt
      exact (hNe hEqSt).elim
    · rw [List.getElem?_append_right (by omega)] at hAtJ
      have hAtOld : (locals'₁ ++ Γ)[j - locals.length]? = some (i, xstJ) := by
        rw [List.getElem?_append_right (by have := hRel.len_eq; omega)]
        have hSub : j - locals.length - locals'₁.length = j - locals'₂.length - locals.length := by
          have := hRel.len_eq; omega
        rw [hSub]; exact hAtJ
      have hMemOld : j - locals.length ∈ stackPositions useStack₁ (locals'₁ ++ Γ) i st₁ := by
        refine mem_stackPositions.mpr ⟨xstJ, hAtOld, fun hu1 => ?_⟩
        have hu2 : useStack₂ i = true := hUseEq.symm ▸ hu1
        rcases hGammaOk hu1 with hSA | hSep
        · exact stackEq_trans (hStJ hu2) (hGammaStEq hu1 hSA)
        · obtain ⟨_, ⟨k, hNotE, hNe⟩⟩ := hSep xstJ (List.mem_of_getElem? hAtJ)
          have hEqSt := (stackEq_iff _ _).mp (hStJ hu2) k
          simp only [lGet_applyLocal, hOff₂ k hNotE] at hEqSt
          exact (hNe hEqSt).elim
      rw [hpos, List.mem_singleton] at hMemOld
      have hNlt : ¬ (idx < locals'₁.length) := by have := hRel.len_eq; omega
      simp only [shiftAbove, hNlt, ↓reduceIte]; omega

private theorem stack_arg_transfer_unbalanced [DecidableEq K]
    {useStack₁ useStack₂ : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g p n .lam .app)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hUseEq : ∀ m, m ≠ p → useStack₂ m = useStack₁ m)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (ArgS : Endpoint → FanStack K → Prop) (ArgExp : K → Prop)
    (hArgAway : ∀ e ls i slot, ArgS e ls → g.HasWire e (.port i slot) → i ≠ p ∧ i ≠ n)
    (hArgStep : ∀ e ls i slot tag, ArgS e ls → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
      (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
      (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
      (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls)) ∧
                       (slot = 2 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
        (lPop (keyFn₁ i .dupPos) ls = none →
          ArgExp (keyFn₁ i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)))
    (locals Γ : List (Nat × FanStack K)) (stApp stSubst : FanStack K)
    (hLocalsAvoid : ∀ e ls i xst, ArgS e ls → g.HasWire e (.port i 1) → (i, .lam) ∈ g.nodes →
      (i, xst) ∈ locals →
      useStack₁ i = true ∧ ∃ k, ¬ ArgExp k ∧ lGet xst k ≠ lGet ls k ++ lGet stSubst k)
    (hGammaOk : ∀ e ls i, ArgS e ls → g.HasWire e (.port i 1) → (i, .lam) ∈ g.nodes →
      useStack₁ i = true →
      stackEq stSubst stApp = true ∨
      ∀ xst, (i, xst) ∈ Γ →
        (∃ k, ¬ ArgExp k ∧ lGet xst k ≠ lGet ls k ++ lGet stApp k) ∧
        (∃ k, ¬ ArgExp k ∧ lGet xst k ≠ lGet ls k ++ lGet stSubst k))
    (fuel : Nat) (locals'₁ locals'₂ : List (Nat × FanStack K))
    (ls stBase₁ stBase₂ : FanStack K) (e e' : Endpoint) (a : Term)
    (hRel : ArgLocalRel ArgExp stApp stSubst locals'₁ locals'₂)
    (hIn : ArgS e ls)
    (hExpAgree : ∀ k, ArgExp k → lGet stBase₂ k = lGet stBase₁ k)
    (hOff₁ : ∀ k, ¬ ArgExp k → lGet stBase₁ k = lGet stApp k)
    (hOff₂ : ∀ k, ¬ ArgExp k → lGet stBase₂ k = lGet stSubst k)
    (hHead : ∀ i s, g.HasWire e (.port i s) → (IdentityBetaContext.after g p n).HasWire e' (.port i s))
    (hit : rawStackRead useStack₁ g keyFn₁ fuel (locals'₁ ++ Γ) (applyLocal ls stBase₁) e = some a) :
    rawStackRead useStack₂ (IdentityBetaContext.after g p n) keyFn₂ fuel
      (locals'₂ ++ locals ++ Γ) (applyLocal ls stBase₂) e' =
      some (a.rename (shiftAbove locals'₁.length locals.length)) := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have hRetain : ∀ {u w : Endpoint}, g.HasWire u w → u.away p n → w.away p n →
      (IdentityBetaContext.after g p n).HasWire u w := fun hw hu hwa =>
    hw.elim (fun m => .inl (contract_retains_wire m hu hwa)) (fun m => .inr (contract_retains_wire m hwa hu))
  induction fuel generalizing locals'₁ locals'₂ ls stBase₁ stBase₂ e e' a with
  | zero => cases hit
  | succ k ih =>
    rw [rawStackRead_succ] at hit
    unfold stackMove at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some target =>
      cases target with
      | pin _ => simp [hm] at hit
      | port i slot =>
        have w : g.HasWire e (.port i slot) := PassiveReadNormal.mate_wire hm
        obtain ⟨hp, hn⟩ := hArgAway e ls i slot hIn w
        simp only [hm] at hit
        cases hlab : Readback.label g i with
        | none =>
          simp only [hlab] at hit
          rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
        | some tag =>
          have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
          have hlt : i < g.nextId := g.lt_nextId_of_mem liveI
          have hNewW := hHead i slot w
          have hNewM := stackMove_of_wire after keyFn₂ hNewW (contract_retains_node liveI hp hn) (applyLocal ls stBase₂)
          rw [hKeySurv i .dupNeg hlt hp hn, hKeySurv i .dupPos hlt hp hn] at hNewM
          have hStep := hArgStep e ls i slot tag hIn w liveI hp hn
          have hNextHead : ∀ (s' : Nat) (ls' : FanStack K), ArgS (.port i s') ls' →
              ∀ m s'', g.HasWire (.port i s') (.port m s'') →
                (IdentityBetaContext.after g p n).HasWire (.port i s') (.port m s'') :=
            fun s' ls' hS' m s'' hw' => hRetain hw' ⟨hp, hn⟩ (hArgAway _ _ m s'' hS' hw')
          simp only [hlab] at hit
          rw [rawStackRead_succ, hNewM]
          cases tag with
          | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
          | frc =>
            rcases slot with _ | s1
            · simp only [classify] at hit ⊢
              have hS1 := (hStep.2.2.2.1 (.inl rfl)).1 rfl
              exact ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 1) (.port i 1) a
                hRel hS1 hExpAgree hOff₁ hOff₂ (hNextHead 1 ls hS1) hit
            · rcases s1 with _ | _
              · simp only [classify] at hit ⊢
                have hS0 := (hStep.2.2.2.1 (.inl rfl)).2 rfl
                exact ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 0) (.port i 0) a
                  hRel hS0 hExpAgree hOff₁ hOff₂ (hNextHead 0 ls hS0) hit
              · simp [classify] at hit
          | nfrcPos =>
            rcases slot with _ | s1
            · simp only [classify] at hit ⊢
              have hS1 := (hStep.2.2.2.1 (.inr (.inl rfl))).1 rfl
              exact ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 1) (.port i 1) a
                hRel hS1 hExpAgree hOff₁ hOff₂ (hNextHead 1 ls hS1) hit
            · rcases s1 with _ | _
              · simp only [classify] at hit ⊢
                have hS0 := (hStep.2.2.2.1 (.inr (.inl rfl))).2 rfl
                exact ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 0) (.port i 0) a
                  hRel hS0 hExpAgree hOff₁ hOff₂ (hNextHead 0 ls hS0) hit
              · simp [classify] at hit
          | nfrcNeg =>
            rcases slot with _ | s1
            · simp only [classify] at hit ⊢
              have hS1 := (hStep.2.2.2.1 (.inr (.inr rfl))).1 rfl
              exact ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 1) (.port i 1) a
                hRel hS1 hExpAgree hOff₁ hOff₂ (hNextHead 1 ls hS1) hit
            · rcases s1 with _ | _
              · simp only [classify] at hit ⊢
                have hS0 := (hStep.2.2.2.1 (.inr (.inr rfl))).2 rfl
                exact ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 0) (.port i 0) a
                  hRel hS0 hExpAgree hOff₁ hOff₂ (hNextHead 0 ls hS0) hit
              · simp [classify] at hit
          | lam =>
            rcases slot with _ | s1
            · simp only [classify] at hit ⊢
              obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hS2 := hStep.1 rfl rfl
              have hRec := ih ((i, applyLocal ls stBase₁) :: locals'₁) ((i, applyLocal ls stBase₂) :: locals'₂)
                ls stBase₁ stBase₂ (.port i 2) (.port i 2) body
                (argLocalRel_cons hRel hExpAgree hOff₁ hOff₂) hS2 hExpAgree hOff₁ hOff₂ (hNextHead 2 ls hS2) hB
              simp only [List.cons_append, List.length_cons, ← liftRename_shiftAbove] at hRec
              rw [hRec]; rfl
            · rcases s1 with _ | _
              · simp only [classify] at hit ⊢
                cases hpos : stackPositions useStack₁ (locals'₁ ++ Γ) i (applyLocal ls stBase₁) with
                | nil => simp [hpos] at hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => simp [hpos] at hit
                  | nil =>
                    rw [hpos] at hit; dsimp only at hit; cases hit
                    rw [stackPositions_weaken_unbalanced useStack₁ useStack₂ (hUseEq i hp) hRel hExpAgree hOff₁ hOff₂
                      (fun xst hx => hLocalsAvoid e ls i xst hIn w liveI hx)
                      (fun hu => hGammaOk e ls i hIn w liveI hu) hpos]; rfl
              · simp [classify] at hit
          | app =>
            rcases slot with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit ⊢
                  obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                  obtain ⟨hS0, hS1⟩ := hStep.2.1 rfl rfl
                  rw [ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 0) (.port i 0) fn
                        hRel hS0 hExpAgree hOff₁ hOff₂ (hNextHead 0 ls hS0) hF,
                      ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 1) (.port i 1) arg
                        hRel hS1 hExpAgree hOff₁ hOff₂ (hNextHead 1 ls hS1) hA]; rfl
                · simp [classify] at hit
          | lapp =>
            rcases slot with _ | _
            · simp only [classify] at hit ⊢
              obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
              obtain ⟨hS2, hS1⟩ := hStep.2.2.1 rfl rfl
              rw [ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 2) (.port i 2) fn
                    hRel hS2 hExpAgree hOff₁ hOff₂ (hNextHead 2 ls hS2) hF,
                  ih locals'₁ locals'₂ ls stBase₁ stBase₂ (.port i 1) (.port i 1) arg
                    hRel hS1 hExpAgree hOff₁ hOff₂ (hNextHead 1 ls hS1) hA]; rfl
            · simp [classify] at hit
          | dupNeg =>
            rcases slot with _ | s1
            · simp at hit
            · rcases s1 with _ | s2
              · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                rw [rawStackRead_congr (envStackEq_refl _) (applyLocal_lPush_eq ls stBase₁ _ false)] at hit
                rw [rawStackRead_congr (envStackEq_refl _) (applyLocal_lPush_eq ls stBase₂ _ false)]
                have hS0 := (hStep.2.2.2.2.1 rfl).1 rfl
                exact ih locals'₁ locals'₂ _ stBase₁ stBase₂ (.port i 0) (.port i 0) a
                  hRel hS0 hExpAgree hOff₁ hOff₂ (hNextHead 0 _ hS0) hit
              · rcases s2 with _ | _
                · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit ⊢
                  rw [rawStackRead_congr (envStackEq_refl _) (applyLocal_lPush_eq ls stBase₁ _ true)] at hit
                  rw [rawStackRead_congr (envStackEq_refl _) (applyLocal_lPush_eq ls stBase₂ _ true)]
                  have hS0 := (hStep.2.2.2.2.1 rfl).2 rfl
                  exact ih locals'₁ locals'₂ _ stBase₁ stBase₂ (.port i 0) (.port i 0) a
                    hRel hS0 hExpAgree hOff₁ hOff₂ (hNextHead 0 _ hS0) hit
                · simp at hit
          | dupPos =>
            rcases slot with _ | _
            · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
              cases hPop : lPop (keyFn₁ i .dupPos) ls with
              | some res =>
                rcases res with ⟨b, ls'⟩
                obtain ⟨stA1, hPop1, hEq1⟩ := applyLocal_lPop_some_eq hPop stBase₁
                obtain ⟨stA2, hPop2, hEq2⟩ := applyLocal_lPop_some_eq hPop stBase₂
                rw [hPop1] at hit; rw [hPop2]; dsimp only at hit ⊢
                rw [rawStackRead_congr (envStackEq_refl _) hEq1] at hit
                rw [rawStackRead_congr (envStackEq_refl _) hEq2]
                have hS := (hStep.2.2.2.2.2 rfl rfl).1 b ls' hPop
                exact ih locals'₁ locals'₂ ls' stBase₁ stBase₂
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) a
                  hRel hS hExpAgree hOff₁ hOff₂ (hNextHead _ ls' hS) hit
              | none =>
                obtain ⟨hExp, hS1, hS2⟩ := (hStep.2.2.2.2.2 rfl rfl).2 hPop
                obtain ⟨hAt1, hSet1⟩ := applyLocal_lPop_none_eq hPop stBase₁
                obtain ⟨hAt2, hSet2⟩ := applyLocal_lPop_none_eq hPop stBase₂
                have hGet12 : lGet (applyLocal ls stBase₂) (keyFn₁ i .dupPos) =
                    lGet (applyLocal ls stBase₁) (keyFn₁ i .dupPos) := by
                  rw [hAt2, hAt1, hExpAgree _ hExp]
                unfold lPop at hit ⊢
                rw [hGet12]
                cases hTop : lGet (applyLocal ls stBase₁) (keyFn₁ i .dupPos) with
                | nil => simp [hTop] at hit
                | cons b tail =>
                  simp only [hTop] at hit ⊢
                  rw [rawStackRead_congr (envStackEq_refl _) (hSet1 tail)] at hit
                  rw [rawStackRead_congr (envStackEq_refl _) (hSet2 tail)]
                  have hAgree' : ∀ k', ArgExp k' →
                      lGet (lSet stBase₂ (keyFn₁ i .dupPos) tail) k' =
                      lGet (lSet stBase₁ (keyFn₁ i .dupPos) tail) k' := by
                    intro k' hk'; rw [lGet_lSet, lGet_lSet]
                    split <;> simp [hExpAgree k' hk']
                  have hOff1' : ∀ k', ¬ ArgExp k' → lGet (lSet stBase₁ (keyFn₁ i .dupPos) tail) k' = lGet stApp k' := by
                    intro k' hk'; rw [lGet_lSet, if_neg (fun (eq : k' = _) => hk' (eq ▸ hExp))]; exact hOff₁ k' hk'
                  have hOff2' : ∀ k', ¬ ArgExp k' → lGet (lSet stBase₂ (keyFn₁ i .dupPos) tail) k' = lGet stSubst k' := by
                    intro k' hk'; rw [lGet_lSet, if_neg (fun (eq : k' = _) => hk' (eq ▸ hExp))]; exact hOff₂ k' hk'
                  cases b with
                  | false =>
                    exact ih locals'₁ locals'₂ ls (lSet stBase₁ _ tail) (lSet stBase₂ _ tail)
                      (.port i 1) (.port i 1) a hRel hS1 hAgree' hOff1' hOff2' (hNextHead 1 ls hS1) hit
                  | true =>
                    exact ih locals'₁ locals'₂ ls (lSet stBase₁ _ tail) (lSet stBase₂ _ tail)
                      (.port i 2) (.port i 2) a hRel hS2 hAgree' hOff1' hOff2' (hNextHead 2 ls hS2) hit
            · simp at hit

/-- Symbolic `StackDelta` body substitution lemma handling UNBALANCED pop-across-binder self-nested
    physical lambdas (`noPopB = false` or `noPopS = false`) AND already-self-nested ambient `Γ` binders! -/
private theorem stack_body_substitute_delta [DecidableEq K]
    {useStack₁ useStack₂ : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g p n .lam .app)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hUseEq : ∀ m, m ≠ p → useStack₂ m = useStack₁ m)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (ArgS : Endpoint → FanStack K → Prop) (ArgExp : K → Prop)
    (BodyS : Endpoint → StackDelta K → Prop)
    (hArgSeed : ArgS (.port n 1) [])
    (hArgAway : ∀ e ls i slot, ArgS e ls → g.HasWire e (.port i slot) → i ≠ p ∧ i ≠ n)
    (hArgStep : ∀ e ls i slot tag, ArgS e ls → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
      (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
      (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
      (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls)) ∧
                       (slot = 2 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
        (lPop (keyFn₁ i .dupPos) ls = none →
          ArgExp (keyFn₁ i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)))
    (hBodyAway : ∀ e d i slot, BodyS e d → g.HasWire e (.port i slot) →
      (i = p ∧ slot = 1 ∧ ∀ k, ArgExp k → (dGet d k).1 = (dGet d k).2) ∨ (i ≠ p ∧ i ≠ n))
    (hBodyStep : ∀ e d i slot tag, BodyS e d → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → BodyS (.port i 2) d) ∧
      (tag = .app → slot = 2 → BodyS (.port i 0) d ∧ BodyS (.port i 1) d) ∧
      (tag = .lapp → slot = 0 → BodyS (.port i 2) d ∧ BodyS (.port i 1) d) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → BodyS (.port i 1) d) ∧ (slot = 1 → BodyS (.port i 0) d)) ∧
      (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (dPush (keyFn₁ i .dupNeg) false d)) ∧
                       (slot = 2 → BodyS (.port i 0) (dPush (keyFn₁ i .dupNeg) true d))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b d', dPopLocal (keyFn₁ i .dupPos) d = some (b, d') → BodyS (.port i (if b then 2 else 1)) d') ∧
        (dPopLocal (keyFn₁ i .dupPos) d = none →
          BodyS (.port i 1) (dPopAmb (keyFn₁ i .dupPos) false d) ∧
          BodyS (.port i 2) (dPopAmb (keyFn₁ i .dupPos) true d))))
    (hOverlap : ∀ eb dB i, BodyS eb dB → g.HasWire eb (.port i 0) → (i, .lam) ∈ g.nodes →
      ∀ ea lsA, ArgS ea lsA → g.HasWire ea (.port i 1) →
      ∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
      useStack₁ i = true ∧
      ∃ k, ¬ ArgExp k ∧
        deltaDisjointOnKey (dGet dB k).1 (dGet dB k).2 (dGet dS k).1 (dGet dS k).2 (lGet lsA k) = true)
    {Γ : List (Nat × FanStack K)} {stApp : FanStack K} {argFuel : Nat} {a : Term}
    (hFreshΓ : ∀ xst, (p, xst) ∉ Γ)
    (hGammaOk : ∀ ea lsA i, ArgS ea lsA → g.HasWire ea (.port i 1) → (i, .lam) ∈ g.nodes →
      useStack₁ i = true →
      (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
      ∀ xst, (i, xst) ∈ Γ →
        ∃ dG, DeltaRel dG xst stApp ∧
          (∃ k1, ¬ ArgExp k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 (lGet lsA k1) = true) ∧
          (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
            ∀ dGS, deltaComp dG dS = some dGS →
              ∃ k2, ¬ ArgExp k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 (lGet lsA k2) = true))
    (argHit : rawStackRead useStack₁ g keyFn₁ argFuel Γ stApp (.port n 1) = some a)
    (fuel : Nat) (locals : List (Nat × FanStack K)) (d : StackDelta K) (st : FanStack K)
    (e e' : Endpoint) (t : Term)
    (hIn : BodyS e d)
    (hDelta : DeltaRel d stApp st)
    (hFreshLoc : ∀ xst, (p, xst) ∉ locals)
    (hLocalsBody : ∀ x xst, (x, xst) ∈ locals →
      ∃ eb dB, BodyS eb dB ∧ g.HasWire eb (.port x 0) ∧ (x, .lam) ∈ g.nodes ∧ DeltaRel dB stApp xst)
    (hLink : (g.HasWire e (.port p 1) → e' = e ∧ e.away p n) ∧
             (∀ i s, g.HasWire e (.port i s) → i ≠ p → i ≠ n → (IdentityBetaContext.after g p n).HasWire e' (.port i s)))
    (hit : rawStackRead useStack₁ g keyFn₁ fuel (locals ++ (p, stApp) :: Γ) st e = some t) :
    ∃ fuel', rawStackRead useStack₂ (IdentityBetaContext.after g p n) keyFn₂ fuel'
      (locals ++ Γ) st e' =
      some (t.substitute (NativeBetaBodySubstitution.replacement a locals.length)) := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have hRetain : ∀ {u w : Endpoint}, g.HasWire u w → u.away p n → w.away p n →
      (IdentityBetaContext.after g p n).HasWire u w := fun hw hu hwa =>
    hw.elim (fun m => .inl (contract_retains_wire m hu hwa)) (fun m => .inr (contract_retains_wire m hwa hu))
  have mkChildLink : ∀ (c : Endpoint), c.away p n →
      (g.HasWire c (.port p 1) → c = c ∧ c.away p n) ∧
      (∀ m s, g.HasWire c (.port m s) → m ≠ p → m ≠ n → (IdentityBetaContext.after g p n).HasWire c (.port m s)) :=
    fun c hc => ⟨fun _ => ⟨rfl, hc⟩, fun m s hw hmp hmn => hRetain hw hc ⟨hmp, hmn⟩⟩
  induction fuel generalizing locals d st e e' t with
  | zero => cases hit
  | succ k ih =>
    rw [rawStackRead_succ] at hit
    unfold stackMove at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some target =>
      cases target with
      | pin _ => simp [hm] at hit
      | port i slot =>
        have w : g.HasWire e (.port i slot) := PassiveReadNormal.mate_wire hm
        simp only [hm] at hit
        rcases hBodyAway e d i slot hIn w with ⟨rfl, rfl, hArgExpId⟩ | ⟨hp, hn⟩
        · -- Binder leaf `(.port p 1)`: substitute `arg` across seam 1!
          rw [ReadbackSockets.label_of_mem reg live.2.1] at hit
          simp only [classify] at hit
          cases hpos : stackPositions useStack₁ (locals ++ (i, stApp) :: Γ) i st with
          | nil => simp [hpos] at hit
          | cons idx tl =>
            cases tl with
            | cons _ _ => simp [hpos] at hit
            | nil =>
              rw [hpos] at hit; dsimp only at hit; cases hit
              have hIdxEq : idx = locals.length := stackPositions_cut_eq useStack₁ hFreshLoc hFreshΓ hpos
              subst hIdxEq
              obtain ⟨rfl, heAway⟩ := hLink.1 w
              have hExpMatch : ∀ k, ArgExp k → lGet st k = lGet stApp k := by
                intro k hk
                obtain ⟨rem, hr0, hr1⟩ := hDelta k
                rw [hr1, hr0, hArgExpId k hk]
              have hArgHead : ∀ m s, g.HasWire (.port n 1) (.port m s) →
                  (IdentityBetaContext.after g i n).HasWire e' (.port m s) := fun m s hwm =>
                NativeResidualBetaNonDirect.seam wf live 1 (.inl rfl) w.symm hwm heAway (hArgAway _ _ m s hArgSeed hwm)
              have hLocAv : ∀ ea lsA m xst, ArgS ea lsA → g.HasWire ea (.port m 1) → (m, .lam) ∈ g.nodes →
                  (m, xst) ∈ locals →
                  useStack₁ m = true ∧ ∃ k, ¬ ArgExp k ∧ lGet xst k ≠ lGet lsA k ++ lGet st k := by
                intro ea lsA m xst hSa hwa hMLive hInLoc
                obtain ⟨eb, dB, hSb, hwb, _, hRelB⟩ := hLocalsBody m xst hInLoc
                obtain ⟨hUm, k, hNotE, hKeyDisj⟩ := hOverlap eb dB m hSb hwb hMLive ea lsA hSa hwa e' d hIn w
                obtain ⟨remB, hAppB, hXstB⟩ := hRelB k
                obtain ⟨remS, hAppS, hSubS⟩ := hDelta k
                exact ⟨hUm, k, hNotE, deltaDisjointOnKey_sound hAppB hXstB hAppS hSubS hKeyDisj⟩
              have hGamOk : ∀ ea lsA m, ArgS ea lsA → g.HasWire ea (.port m 1) → (m, .lam) ∈ g.nodes →
                  useStack₁ m = true →
                  stackEq st stApp = true ∨
                  ∀ xst, (m, xst) ∈ Γ →
                    (∃ k, ¬ ArgExp k ∧ lGet xst k ≠ lGet lsA k ++ lGet stApp k) ∧
                    (∃ k, ¬ ArgExp k ∧ lGet xst k ≠ lGet lsA k ++ lGet st k) := by
                intro ea lsA m hSa hwa hMLive hUm
                rcases hGammaOk ea lsA m hSa hwa hMLive hUm with hIdAll | hSepAll
                · exact .inl (deltaRel_identity_stackEq hDelta (hIdAll e' d hIn w))
                · right
                  intro xst hMemG
                  obtain ⟨dG, hRelG, ⟨k1, hNE1, hD1⟩, hPostAll⟩ := hSepAll xst hMemG
                  obtain ⟨remG1, hX1, hA1⟩ := hRelG k1
                  have hPre : lGet xst k1 ≠ lGet lsA k1 ++ lGet stApp k1 :=
                    deltaDisjointOnKey_sound (remB := lGet xst k1) rfl rfl hX1 hA1 hD1
                  obtain ⟨dGS, hCompEq, hRelGS⟩ := deltaComp_sound hRelG hDelta
                  obtain ⟨k2, hNE2, hD2⟩ := hPostAll e' d hIn w dGS hCompEq
                  obtain ⟨remGS, hX2, hS2⟩ := hRelGS k2
                  have hPost : lGet xst k2 ≠ lGet lsA k2 ++ lGet st k2 :=
                    deltaDisjointOnKey_sound (remB := lGet xst k2) rfl rfl hX2 hS2 hD2
                  exact ⟨⟨k1, hNE1, hPre⟩, ⟨k2, hNE2, hPost⟩⟩
              have hArgHit' : rawStackRead useStack₁ g keyFn₁ argFuel ([] ++ Γ) (applyLocal [] stApp) (.port n 1) = some a := by
                rw [List.nil_append, rawStackRead_congr (envStackEq_refl _) (applyLocal_nil_eq stApp)]
                exact argHit
              have hTr := stack_arg_transfer_unbalanced wf live keyFn₁ keyFn₂ hUseEq hKeySurv ArgS ArgExp hArgAway hArgStep
                locals Γ stApp st hLocAv hGamOk argFuel [] [] [] stApp st (.port n 1) e' a
                (argLocalRel_nil ArgExp stApp st) hArgSeed hExpMatch (fun _ _ => rfl) (fun _ _ => rfl) hArgHead hArgHit'
              rw [List.nil_append, List.length_nil, shiftAbove_zero,
                rawStackRead_congr (envStackEq_refl _) (applyLocal_nil_eq st)] at hTr
              refine ⟨argFuel, ?_⟩
              simpa only [Term.substitute, NativeBetaBodySubstitution.replacement_cut] using hTr
        · -- Surviving node `i ∉ {p, n}`
          cases hlab : Readback.label g i with
          | none =>
            simp only [hlab] at hit
            rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
          | some tag =>
            have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
            have hlt : i < g.nextId := g.lt_nextId_of_mem liveI
            have hNewW := hLink.2 i slot w hp hn
            have hNewM := stackMove_of_wire after keyFn₂ hNewW (contract_retains_node liveI hp hn) st
            rw [hKeySurv i .dupNeg hlt hp hn, hKeySurv i .dupPos hlt hp hn] at hNewM
            have hStep := hBodyStep e d i slot tag hIn w liveI hp hn
            simp only [hlab] at hit
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
            | frc =>
              rcases slot with _ | s1
              · simp only [classify] at hit
                obtain ⟨f', hRec⟩ := ih locals d st (.port i 1) (.port i 1) t
                  ((hStep.2.2.2.1 (.inl rfl)).1 rfl) hDelta hFreshLoc hLocalsBody (mkChildLink (.port i 1) ⟨hp, hn⟩) hit
                exact ⟨f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit
                  obtain ⟨f', hRec⟩ := ih locals d st (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.1 (.inl rfl)).2 rfl) hDelta hFreshLoc hLocalsBody (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
                · simp [classify] at hit
            | nfrcPos =>
              rcases slot with _ | s1
              · simp only [classify] at hit
                obtain ⟨f', hRec⟩ := ih locals d st (.port i 1) (.port i 1) t
                  ((hStep.2.2.2.1 (.inr (.inl rfl))).1 rfl) hDelta hFreshLoc hLocalsBody (mkChildLink (.port i 1) ⟨hp, hn⟩) hit
                exact ⟨f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit
                  obtain ⟨f', hRec⟩ := ih locals d st (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.1 (.inr (.inl rfl))).2 rfl) hDelta hFreshLoc hLocalsBody (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
                · simp [classify] at hit
            | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [classify] at hit
                obtain ⟨f', hRec⟩ := ih locals d st (.port i 1) (.port i 1) t
                  ((hStep.2.2.2.1 (.inr (.inr rfl))).1 rfl) hDelta hFreshLoc hLocalsBody (mkChildLink (.port i 1) ⟨hp, hn⟩) hit
                exact ⟨f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit
                  obtain ⟨f', hRec⟩ := ih locals d st (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.1 (.inr (.inr rfl))).2 rfl) hDelta hFreshLoc hLocalsBody (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
                · simp [classify] at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [classify] at hit
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hFreshLoc' : ∀ xst, (p, xst) ∉ (i, st) :: locals := by
                  intro xst hm'
                  rcases List.mem_cons.mp hm' with hEq | htl
                  · exact hp (Prod.mk.inj hEq).1.symm
                  · exact hFreshLoc xst htl
                have hLocBody' : ∀ x xst, (x, xst) ∈ (i, st) :: locals →
                    ∃ eb dB, BodyS eb dB ∧ g.HasWire eb (.port x 0) ∧ (x, .lam) ∈ g.nodes ∧ DeltaRel dB stApp xst := by
                  intro x xst hm'
                  rcases List.mem_cons.mp hm' with hEq | htl
                  · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                    exact ⟨e, d, hIn, w, liveI, hDelta⟩
                  · exact hLocalsBody x xst htl
                obtain ⟨f', hRec⟩ := ih ((i, st) :: locals) d st (.port i 2) (.port i 2) body
                  (hStep.1 rfl rfl) hDelta hFreshLoc' hLocBody' (mkChildLink (.port i 2) ⟨hp, hn⟩) hB
                refine ⟨f' + 1, ?_⟩
                rw [rawStackRead_succ, hNewM]
                simp only [classify, List.cons_append, List.length_cons] at hRec ⊢
                rw [hRec]; rfl
              · rcases s1 with _ | _
                · simp only [classify] at hit
                  cases hpos : stackPositions useStack₁ (locals ++ (p, stApp) :: Γ) i st with
                  | nil => simp [hpos] at hit
                  | cons idx tl =>
                    cases tl with
                    | cons _ _ => simp [hpos] at hit
                    | nil =>
                      rw [hpos] at hit; dsimp only at hit; cases hit
                      obtain ⟨hNeLen, hDel⟩ := stackPositions_delete useStack₁ useStack₂ hp (hUseEq i hp) hpos
                      refine ⟨1, ?_⟩
                      rw [rawStackRead_succ, hNewM]
                      simp only [classify, hDel, Term.substitute,
                        NativeBetaBodySubstitution.replacement_other a hNeLen]
                · simp [classify] at hit
            | app =>
              rcases slot with _ | s1
              · simp [classify] at hit
              · rcases s1 with _ | s2
                · simp [classify] at hit
                · rcases s2 with _ | _
                  · simp only [classify] at hit
                    obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                    obtain ⟨hS0, hS1⟩ := hStep.2.1 rfl rfl
                    obtain ⟨f1, rF⟩ := ih locals d st (.port i 0) (.port i 0) fn
                      hS0 hDelta hFreshLoc hLocalsBody (mkChildLink (.port i 0) ⟨hp, hn⟩) hF
                    obtain ⟨f2, rA⟩ := ih locals d st (.port i 1) (.port i 1) arg
                      hS1 hDelta hFreshLoc hLocalsBody (mkChildLink (.port i 1) ⟨hp, hn⟩) hA
                    refine ⟨max f1 f2 + 1, ?_⟩
                    rw [rawStackRead_succ, hNewM]
                    simp only [classify, Term.substitute,
                      rawStackRead_mono rF (Nat.le_max_left f1 f2),
                      rawStackRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some, Option.map_some]
                  · simp [classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [classify] at hit
                obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                obtain ⟨hS2, hS1⟩ := hStep.2.2.1 rfl rfl
                obtain ⟨f1, rF⟩ := ih locals d st (.port i 2) (.port i 2) fn
                  hS2 hDelta hFreshLoc hLocalsBody (mkChildLink (.port i 2) ⟨hp, hn⟩) hF
                obtain ⟨f2, rA⟩ := ih locals d st (.port i 1) (.port i 1) arg
                  hS1 hDelta hFreshLoc hLocalsBody (mkChildLink (.port i 1) ⟨hp, hn⟩) hA
                refine ⟨max f1 f2 + 1, ?_⟩
                rw [rawStackRead_succ, hNewM]
                simp only [classify, Term.substitute,
                  rawStackRead_mono rF (Nat.le_max_left f1 f2),
                  rawStackRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some, Option.map_some]
              · simp [classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · simp at hit
              · rcases s1 with _ | s2
                · simp only [beq_self_eq_true, ↓reduceIte] at hit
                  obtain ⟨f', hRec⟩ := ih locals (dPush (keyFn₁ i .dupNeg) false d)
                    (lPush (keyFn₁ i .dupNeg) false st) (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.2.1 rfl).1 rfl) (deltaRel_push hDelta _ false)
                    hFreshLoc hLocalsBody (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  refine ⟨f' + 1, ?_⟩
                  rw [rawStackRead_succ, hNewM]
                  simpa only [beq_self_eq_true, ↓reduceIte] using hRec
                · rcases s2 with _ | _
                  · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                    obtain ⟨f', hRec⟩ := ih locals (dPush (keyFn₁ i .dupNeg) true d)
                      (lPush (keyFn₁ i .dupNeg) true st) (.port i 0) (.port i 0) t
                      ((hStep.2.2.2.2.1 rfl).2 rfl) (deltaRel_push hDelta _ true)
                      hFreshLoc hLocalsBody (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                    refine ⟨f' + 1, ?_⟩
                    rw [rawStackRead_succ, hNewM]
                    simpa only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] using hRec
                  · simp at hit
            | dupPos =>
              rcases slot with _ | _
              · simp only [beq_self_eq_true, ↓reduceIte] at hit
                cases hPop : lPop (keyFn₁ i .dupPos) st with
                | none => simp [hPop] at hit
                | some res =>
                  rcases res with ⟨b, st'⟩
                  simp only [hPop] at hit
                  cases hDL : dPopLocal (keyFn₁ i .dupPos) d with
                  | some pr =>
                    rcases pr with ⟨b0, d'⟩
                    obtain ⟨st1', hPop1, hDelta'⟩ := deltaRel_popLocal hDelta hDL
                    rw [hPop] at hPop1
                    rcases Prod.mk.inj (Option.some.inj hPop1) with ⟨rfl, rfl⟩
                    obtain ⟨f', hRec⟩ := ih locals d' st' (.port i (if b then 2 else 1))
                      (.port i (if b then 2 else 1)) t
                      ((hStep.2.2.2.2.2 rfl rfl).1 b d' hDL) hDelta' hFreshLoc hLocalsBody
                      (mkChildLink (.port i (if b then 2 else 1)) ⟨hp, hn⟩) hit
                    refine ⟨f' + 1, ?_⟩
                    rw [rawStackRead_succ, hNewM]
                    simpa only [beq_self_eq_true, ↓reduceIte, hPop] using hRec
                  | none =>
                    obtain ⟨hS1, hS2⟩ := (hStep.2.2.2.2.2 rfl rfl).2 hDL
                    have hDelta' := deltaRel_popAmb hDelta hDL hPop
                    have hSb : BodyS (.port i (if b then 2 else 1)) (dPopAmb (keyFn₁ i .dupPos) b d) := by
                      cases b with | false => exact hS1 | true => exact hS2
                    obtain ⟨f', hRec⟩ := ih locals (dPopAmb (keyFn₁ i .dupPos) b d) st'
                      (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) t
                      hSb hDelta' hFreshLoc hLocalsBody
                      (mkChildLink (.port i (if b then 2 else 1)) ⟨hp, hn⟩) hit
                    refine ⟨f' + 1, ?_⟩
                    rw [rawStackRead_succ, hNewM]
                    simpa only [beq_self_eq_true, ↓reduceIte, hPop] using hRec
              · simp at hit

/-- Symbolic `StackDelta` ambient-`Γ` invariant tracking EVERY ambient frame `(j, xst) ∈ env`
    (even ALREADY-self-nested lambdas!) via `DeltaRel d xst st`. -/
private def DeltaGammaInv [DecidableEq K] (GammaN : Nat → Prop)
    (GammaReach : Nat → Endpoint → StackDelta K → Prop)
    (env : List (Nat × FanStack K)) (st : FanStack K) (e : Endpoint) : Prop :=
  ∀ j, GammaN j → ∀ xst, (j, xst) ∈ env →
    ∃ d, GammaReach j e d ∧ DeltaRel d xst st

/-- **Core Unbalanced Pop-Across-Binder Self-Nested β-Development Theorem
    (`stack_unbalanced_beta_develop`)**:
    Strictly generalizes `stack_beta_develop` to handle arbitrary unbalanced ambient pops in BOTH
    `body` (`noPopB = false` or `noPopS = false`) AND ambient `Γ` (`DeltaGammaInv` + `deltaComp`)! -/
theorem stack_unbalanced_beta_develop [DecidableEq K]
    {useStack₁ useStack₂ : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g p n .lam .app)
    (nonIdent : ¬ g.HasWire (.port p 1) (.port p 2))
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hUseEq : ∀ m, m ≠ p → useStack₂ m = useStack₁ m)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (ArgS : Endpoint → FanStack K → Prop) (ArgExp : K → Prop)
    (BodyS : Endpoint → StackDelta K → Prop)
    (GammaN : Nat → Prop) (GammaReach : Nat → Endpoint → StackDelta K → Prop)
    (hArgSeed : ArgS (.port n 1) [])
    (hBodySeed : BodyS (.port p 2) [])
    (hArgAway : ∀ e ls i slot, ArgS e ls → g.HasWire e (.port i slot) → i ≠ p ∧ i ≠ n)
    (hArgStep : ∀ e ls i slot tag, ArgS e ls → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
      (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
      (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
      (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls)) ∧
                       (slot = 2 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
        (lPop (keyFn₁ i .dupPos) ls = none →
          ArgExp (keyFn₁ i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)))
    (hBodyAway : ∀ e d i slot, BodyS e d → g.HasWire e (.port i slot) →
      (i = p ∧ slot = 1 ∧ ∀ k, ArgExp k → (dGet d k).1 = (dGet d k).2) ∨ (i ≠ p ∧ i ≠ n))
    (hBodyStep : ∀ e d i slot tag, BodyS e d → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → BodyS (.port i 2) d) ∧
      (tag = .app → slot = 2 → BodyS (.port i 0) d ∧ BodyS (.port i 1) d) ∧
      (tag = .lapp → slot = 0 → BodyS (.port i 2) d ∧ BodyS (.port i 1) d) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → BodyS (.port i 1) d) ∧ (slot = 1 → BodyS (.port i 0) d)) ∧
      (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (dPush (keyFn₁ i .dupNeg) false d)) ∧
                       (slot = 2 → BodyS (.port i 0) (dPush (keyFn₁ i .dupNeg) true d))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b d', dPopLocal (keyFn₁ i .dupPos) d = some (b, d') → BodyS (.port i (if b then 2 else 1)) d') ∧
        (dPopLocal (keyFn₁ i .dupPos) d = none →
          BodyS (.port i 1) (dPopAmb (keyFn₁ i .dupPos) false d) ∧
          BodyS (.port i 2) (dPopAmb (keyFn₁ i .dupPos) true d))))
    (hOverlap : ∀ eb dB i, BodyS eb dB → g.HasWire eb (.port i 0) → (i, .lam) ∈ g.nodes →
      ∀ ea lsA, ArgS ea lsA → g.HasWire ea (.port i 1) →
      ∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
      useStack₁ i = true ∧
      ∃ k, ¬ ArgExp k ∧
        deltaDisjointOnKey (dGet dB k).1 (dGet dB k).2 (dGet dS k).1 (dGet dS k).2 (lGet lsA k) = true)
    (hGammaSeed : ∀ j, GammaN j → GammaReach j (.port j 2) [])
    (hGammaStep : ∀ j, GammaN j → ∀ e d i slot tag, GammaReach j e d →
      g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes → i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → GammaReach j (.port i 2) d) ∧
      (tag = .app → slot = 2 → GammaReach j (.port i 0) d ∧ GammaReach j (.port i 1) d) ∧
      (tag = .lapp → slot = 0 → GammaReach j (.port i 2) d ∧ GammaReach j (.port i 1) d) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → GammaReach j (.port i 1) d) ∧ (slot = 1 → GammaReach j (.port i 0) d)) ∧
      (tag = .dupNeg → (slot = 1 → GammaReach j (.port i 0) (dPush (keyFn₁ i .dupNeg) false d)) ∧
                       (slot = 2 → GammaReach j (.port i 0) (dPush (keyFn₁ i .dupNeg) true d))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b d', dPopLocal (keyFn₁ i .dupPos) d = some (b, d') → GammaReach j (.port i (if b then 2 else 1)) d') ∧
        (dPopLocal (keyFn₁ i .dupPos) d = none →
          GammaReach j (.port i 1) (dPopAmb (keyFn₁ i .dupPos) false d) ∧
          GammaReach j (.port i 2) (dPopAmb (keyFn₁ i .dupPos) true d))))
    (hScopedArg : ∀ ea lsA i, ArgS ea lsA → g.HasWire ea (.port i 1) → (i, .lam) ∈ g.nodes →
      useStack₁ i = true →
      (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
      (GammaN i ∧ ∀ eg dG, GammaReach i eg dG → g.HasWire eg (.port n 2) →
        (∃ k1, ¬ ArgExp k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 (lGet lsA k1) = true) ∧
        (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
          ∀ dGS, deltaComp dG dS = some dGS →
            ∃ k2, ¬ ArgExp k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 (lGet lsA k2) = true)))
    (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K) (e : Endpoint) (v : Term)
    (hFresh : ∀ xst, (p, xst) ∉ env) (hAway : e.away p n)
    (hGInv : DeltaGammaInv GammaN GammaReach env st e)
    (hit : rawStackRead useStack₁ g keyFn₁ fuel env st e = some v) :
    ∃ count w, Steps Term.Beta count v w ∧
      ∃ fuel', rawStackRead useStack₂ (IdentityBetaContext.after g p n) keyFn₂ fuel' env st e = some w := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have hRetain : ∀ {u w : Endpoint}, g.HasWire u w → u.away p n → w.away p n →
      (IdentityBetaContext.after g p n).HasWire u w := fun hw hu hwa =>
    hw.elim (fun m => .inl (contract_retains_wire m hu hwa)) (fun m => .inr (contract_retains_wire m hwa hu))
  induction fuel generalizing env st e v with
  | zero => cases hit
  | succ k ih =>
    rw [rawStackRead_succ] at hit
    unfold stackMove at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some target =>
      cases target with
      | pin _ => simp [hm] at hit
      | port i slot =>
        have w : g.HasWire e (.port i slot) := PassiveReadNormal.mate_wire hm
        simp only [hm] at hit
        by_cases hp : i = p
        · subst i
          rw [ReadbackSockets.label_of_mem reg live.2.1] at hit
          rcases slot with _ | s1
          · have eq := other_unique reg w.symm live.2.2.2.2.2
            rw [eq] at hAway; exact (hAway.2 rfl).elim
          · rcases s1 with _ | _
            · simp only [classify] at hit
              have hNil : stackPositions useStack₁ env p st = [] :=
                stackPositions_nil_of_forall_ne useStack₁ (fun x hx eq => hFresh x.2 (by rcases x with ⟨a, b⟩; cases eq; exact hx))
              simp [hNil] at hit
            · simp [classify] at hit
        · by_cases hn : i = n
          · subst i
            rw [ReadbackSockets.label_of_mem reg live.2.2.1] at hit
            rcases slot with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp [classify] at hit
              · rcases s2 with _ | _
                · simp only [classify] at hit
                  obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                  cases k with
                  | zero => cases hF
                  | succ k1 =>
                    have hFnM : stackMove g keyFn₁ (.port n 0) st = (.abstraction p, st) := by
                      rw [stackMove_of_wire reg keyFn₁ live.2.2.2.2.2.symm live.2.1 st]; rfl
                    rw [rawStackRead_succ, hFnM] at hF; dsimp only at hF
                    obtain ⟨b, hBody, rfl⟩ := Option.map_eq_some_iff.mp hF
                    have hGammaOk : ∀ ea lsA m, ArgS ea lsA → g.HasWire ea (.port m 1) → (m, .lam) ∈ g.nodes →
                        useStack₁ m = true →
                        (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
                        ∀ xst, (m, xst) ∈ env →
                          ∃ dG, DeltaRel dG xst st ∧
                            (∃ k1, ¬ ArgExp k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 (lGet lsA k1) = true) ∧
                            (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
                              ∀ dGS, deltaComp dG dS = some dGS →
                                ∃ k2, ¬ ArgExp k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 (lGet lsA k2) = true) := by
                      intro ea lsA m hSa hwa hMLive hUm
                      rcases hScopedArg ea lsA m hSa hwa hMLive hUm with hIdAll | ⟨hGN, hSepAll⟩
                      · exact .inl hIdAll
                      · right
                        intro xst hInEnv
                        obtain ⟨dG, hRG, hRelG⟩ := hGInv m hGN xst hInEnv
                        obtain ⟨hPre, hPost⟩ := hSepAll e dG hRG w
                        exact ⟨dG, hRelG, hPre, hPost⟩
                    have hBodyLink : (g.HasWire (.port p 2) (.port p 1) → e = .port p 2 ∧ (Endpoint.port p 2).away p n) ∧
                        (∀ m s, g.HasWire (.port p 2) (.port m s) → m ≠ p → m ≠ n →
                          (IdentityBetaContext.after g p n).HasWire e (.port m s)) :=
                      ⟨fun hw => (nonIdent hw.symm).elim,
                       fun m s hw hmp hmn =>
                         (NativeResidualBetaNonDirect.seam wf live 2 (.inr rfl) hw w.symm ⟨hmp, hmn⟩ hAway).symm⟩
                    obtain ⟨f', hPost⟩ := stack_body_substitute_delta wf live keyFn₁ keyFn₂ hUseEq hKeySurv
                      ArgS ArgExp BodyS hArgSeed hArgAway hArgStep hBodyAway hBodyStep hOverlap
                      hFresh hGammaOk hA k1 [] [] st (.port p 2) e b hBodySeed (deltaRel_nil st)
                      (fun _ hm => nomatch hm) (fun _ _ hm => nomatch hm) hBodyLink hBody
                    rw [List.nil_append] at hPost
                    exact ⟨1, b.instantiate arg, .cons (.contract b arg) .nil, f', hPost⟩
                · simp [classify] at hit
          · -- Surviving node `i ∉ {p, n}`
            cases hlab : Readback.label g i with
            | none =>
              simp only [hlab] at hit
              rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
            | some tag =>
              have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
              have hlt : i < g.nextId := g.lt_nextId_of_mem liveI
              have hNewW := hRetain w hAway ⟨hp, hn⟩
              have hNewM := stackMove_of_wire after keyFn₂ hNewW (contract_retains_node liveI hp hn) st
              rw [hKeySurv i .dupNeg hlt hp hn, hKeySurv i .dupPos hlt hp hn] at hNewM
              simp only [hlab] at hit
              have gStepSame : ∀ c,
                  (∀ j, GammaN j → ∀ d, GammaReach j e d → GammaReach j c d) →
                  DeltaGammaInv GammaN GammaReach env st c := by
                intro c hStepC j hj xst hx
                obtain ⟨d, hR, hRel⟩ := hGInv j hj xst hx
                exact ⟨d, hStepC j hj d hR, hRel⟩
              cases tag with
              | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
              | frc =>
                rcases slot with _ | s1
                · simp only [classify] at hit
                  have hG' := gStepSame (.port i 1) (fun j hj d hR => ((hGammaStep j hj e d i 0 .frc hR w liveI hp hn).2.2.2.1 (.inl rfl)).1 rfl)
                  obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 1) v hFresh ⟨hp, hn⟩ hG' hit
                  exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                · rcases s1 with _ | _
                  · simp only [classify] at hit
                    have hG' := gStepSame (.port i 0) (fun j hj d hR => ((hGammaStep j hj e d i 1 .frc hR w liveI hp hn).2.2.2.1 (.inl rfl)).2 rfl)
                    obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 0) v hFresh ⟨hp, hn⟩ hG' hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                  · simp [classify] at hit
              | nfrcPos =>
                rcases slot with _ | s1
                · simp only [classify] at hit
                  have hG' := gStepSame (.port i 1) (fun j hj d hR => ((hGammaStep j hj e d i 0 .nfrcPos hR w liveI hp hn).2.2.2.1 (.inr (.inl rfl))).1 rfl)
                  obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 1) v hFresh ⟨hp, hn⟩ hG' hit
                  exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                · rcases s1 with _ | _
                  · simp only [classify] at hit
                    have hG' := gStepSame (.port i 0) (fun j hj d hR => ((hGammaStep j hj e d i 1 .nfrcPos hR w liveI hp hn).2.2.2.1 (.inr (.inl rfl))).2 rfl)
                    obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 0) v hFresh ⟨hp, hn⟩ hG' hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                  · simp [classify] at hit
              | nfrcNeg =>
                rcases slot with _ | s1
                · simp only [classify] at hit
                  have hG' := gStepSame (.port i 1) (fun j hj d hR => ((hGammaStep j hj e d i 0 .nfrcNeg hR w liveI hp hn).2.2.2.1 (.inr (.inr rfl))).1 rfl)
                  obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 1) v hFresh ⟨hp, hn⟩ hG' hit
                  exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                · rcases s1 with _ | _
                  · simp only [classify] at hit
                    have hG' := gStepSame (.port i 0) (fun j hj d hR => ((hGammaStep j hj e d i 1 .nfrcNeg hR w liveI hp hn).2.2.2.1 (.inr (.inr rfl))).2 rfl)
                    obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 0) v hFresh ⟨hp, hn⟩ hG' hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                  · simp [classify] at hit
              | lam =>
                rcases slot with _ | s1
                · simp only [classify] at hit
                  obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                  have hFresh' : ∀ xst, (p, xst) ∉ (i, st) :: env := by
                    intro xst hm'
                    rcases List.mem_cons.mp hm' with hEq | htl
                    · exact hp (Prod.mk.inj hEq).1.symm
                    · exact hFresh xst htl
                  have hG' : DeltaGammaInv GammaN GammaReach ((i, st) :: env) st (.port i 2) := by
                    intro j hj xst hx
                    rcases List.mem_cons.mp hx with hEq | htl
                    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                      exact ⟨[], hGammaSeed j hj, deltaRel_nil xst⟩
                    · obtain ⟨d, hR, hRel⟩ := hGInv j hj xst htl
                      exact ⟨d, (hGammaStep j hj e d i 0 .lam hR w liveI hp hn).1 rfl rfl, hRel⟩
                  obtain ⟨c, b', hBeta, f', hR⟩ := ih ((i, st) :: env) st (.port i 2) body hFresh' ⟨hp, hn⟩ hG' hB
                  exact ⟨c, .lam b', beta_context Term.lam Term.Beta.body hBeta, f' + 1,
                    by rw [rawStackRead_succ, hNewM]; simp only [classify, hR, Option.map_some]⟩
                · rcases s1 with _ | _
                  · simp only [classify] at hit
                    have hEqPos : stackPositions useStack₂ env i st = stackPositions useStack₁ env i st := by
                      simp [stackPositions, hUseEq i hp]
                    exact ⟨0, v, .nil, 1, by rw [rawStackRead_succ, hNewM]; simpa [classify, hEqPos] using hit⟩
                  · simp [classify] at hit
              | app =>
                rcases slot with _ | s1
                · simp [classify] at hit
                · rcases s1 with _ | s2
                  · simp [classify] at hit
                  · rcases s2 with _ | _
                    · simp only [classify] at hit
                      obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                      obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                      have hG0 := gStepSame (.port i 0) (fun j hj d hR => ((hGammaStep j hj e d i 2 .app hR w liveI hp hn).2.1 rfl rfl).1)
                      have hG1 := gStepSame (.port i 1) (fun j hj d hR => ((hGammaStep j hj e d i 2 .app hR w liveI hp hn).2.1 rfl rfl).2)
                      obtain ⟨c1, fn', hBF, f1, rF⟩ := ih env st (.port i 0) fn hFresh ⟨hp, hn⟩ hG0 hF
                      obtain ⟨c2, arg', hBA, f2, rA⟩ := ih env st (.port i 1) arg hFresh ⟨hp, hn⟩ hG1 hA
                      exact ⟨c1 + c2, .app fn' arg',
                        NativeResidualBeta.append_steps
                          (beta_context (.app · arg) Term.Beta.fn hBF)
                          (beta_context (.app fn') Term.Beta.arg hBA),
                        max f1 f2 + 1,
                        by rw [rawStackRead_succ, hNewM]
                           simp only [classify,
                             rawStackRead_mono rF (Nat.le_max_left f1 f2),
                             rawStackRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some, Option.map_some]⟩
                    · simp [classify] at hit
              | lapp =>
                rcases slot with _ | _
                · simp only [classify] at hit
                  obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                  have hG2 := gStepSame (.port i 2) (fun j hj d hR => ((hGammaStep j hj e d i 0 .lapp hR w liveI hp hn).2.2.1 rfl rfl).1)
                  have hG1 := gStepSame (.port i 1) (fun j hj d hR => ((hGammaStep j hj e d i 0 .lapp hR w liveI hp hn).2.2.1 rfl rfl).2)
                  obtain ⟨c1, fn', hBF, f1, rF⟩ := ih env st (.port i 2) fn hFresh ⟨hp, hn⟩ hG2 hF
                  obtain ⟨c2, arg', hBA, f2, rA⟩ := ih env st (.port i 1) arg hFresh ⟨hp, hn⟩ hG1 hA
                  exact ⟨c1 + c2, .app fn' arg',
                    NativeResidualBeta.append_steps
                      (beta_context (.app · arg) Term.Beta.fn hBF)
                      (beta_context (.app fn') Term.Beta.arg hBA),
                    max f1 f2 + 1,
                    by rw [rawStackRead_succ, hNewM]
                       simp only [classify,
                         rawStackRead_mono rF (Nat.le_max_left f1 f2),
                         rawStackRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some, Option.map_some]⟩
                · simp [classify] at hit
              | dupNeg =>
                rcases slot with _ | s1
                · simp at hit
                · rcases s1 with _ | s2
                  · simp only [beq_self_eq_true, ↓reduceIte] at hit
                    have hG' : DeltaGammaInv GammaN GammaReach env (lPush (keyFn₁ i .dupNeg) false st) (.port i 0) := by
                      intro j hj xst hx
                      obtain ⟨d, hR, hRel⟩ := hGInv j hj xst hx
                      exact ⟨dPush (keyFn₁ i .dupNeg) false d,
                        ((hGammaStep j hj e d i 1 .dupNeg hR w liveI hp hn).2.2.2.2.1 rfl).1 rfl,
                        deltaRel_push hRel _ false⟩
                    obtain ⟨c, w', hB, f', hR⟩ := ih env _ (.port i 0) v hFresh ⟨hp, hn⟩ hG' hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa only [beq_self_eq_true, ↓reduceIte] using hR⟩
                  · rcases s2 with _ | _
                    · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                      have hG' : DeltaGammaInv GammaN GammaReach env (lPush (keyFn₁ i .dupNeg) true st) (.port i 0) := by
                        intro j hj xst hx
                        obtain ⟨d, hR, hRel⟩ := hGInv j hj xst hx
                        exact ⟨dPush (keyFn₁ i .dupNeg) true d,
                          ((hGammaStep j hj e d i 2 .dupNeg hR w liveI hp hn).2.2.2.2.1 rfl).2 rfl,
                          deltaRel_push hRel _ true⟩
                      obtain ⟨c, w', hB, f', hR⟩ := ih env _ (.port i 0) v hFresh ⟨hp, hn⟩ hG' hit
                      exact ⟨c, w', hB, f' + 1,
                        by rw [rawStackRead_succ, hNewM]; simpa only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] using hR⟩
                    · simp at hit
              | dupPos =>
                rcases slot with _ | _
                · simp only [beq_self_eq_true, ↓reduceIte] at hit
                  cases hPop : lPop (keyFn₁ i .dupPos) st with
                  | none => simp [hPop] at hit
                  | some pr =>
                    rcases pr with ⟨b, st'⟩
                    simp only [hPop] at hit
                    have hG' : DeltaGammaInv GammaN GammaReach env st' (.port i (if b then 2 else 1)) := by
                      intro j hj xst hx
                      obtain ⟨d, hR, hRel⟩ := hGInv j hj xst hx
                      cases hDL : dPopLocal (keyFn₁ i .dupPos) d with
                      | some res =>
                        rcases res with ⟨b0, d'⟩
                        obtain ⟨st1', hP1, hRel'⟩ := deltaRel_popLocal hRel hDL
                        rw [hPop] at hP1
                        rcases Prod.mk.inj (Option.some.inj hP1) with ⟨rfl, rfl⟩
                        exact ⟨d', ((hGammaStep j hj e d i 0 .dupPos hR w liveI hp hn).2.2.2.2.2 rfl rfl).1 b d' hDL, hRel'⟩
                      | none =>
                        obtain ⟨hS1, hS2⟩ := ((hGammaStep j hj e d i 0 .dupPos hR w liveI hp hn).2.2.2.2.2 rfl rfl).2 hDL
                        have hRel' := deltaRel_popAmb hRel hDL hPop
                        cases b with
                        | false => exact ⟨_, hS1, hRel'⟩
                        | true => exact ⟨_, hS2, hRel'⟩
                    obtain ⟨c, w', hB, f', hR⟩ := ih env st' (.port i (if b then 2 else 1)) v hFresh ⟨hp, hn⟩ hG' hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa only [beq_self_eq_true, ↓reduceIte, hPop] using hR⟩
                · simp at hit

private theorem upgrade_list_delta_balanced {r : RefState} {v : Term}
    (base : Nat → Bool) (xs : List Nat)
    (hBal : ∀ x ∈ xs, base x = true ∨ isDeltaBalancedLam r x = true)
    (hs : stackReadWith base r v) :
    stackReadWith (fun m => xs.contains m || base m) r v := by
  induction xs generalizing base with
  | nil => simpa using hs
  | cons a tl ih =>
    have hA : base a = true ∨ isDeltaBalancedLam r a = true := hBal a List.mem_cons_self
    have hs1 : stackReadWith (fun m => if m = a then true else base m) r v := by
      rcases hA with hBase | hBalA
      · obtain ⟨fuel, hit⟩ := hs
        refine ⟨fuel, ?_⟩
        have hEqU : (fun m => if m = a then true else base m) = base := by
          funext m; by_cases hma : m = a <;> simp [hma, hBase]
        rw [hEqU]; exact hit
      · exact stackRead_upgrade_delta_balanced hBalA hs
    have hTl : ∀ x ∈ tl, (if x = a then true else base x) = true ∨ isDeltaBalancedLam r x = true := by
      intro x hx
      rcases hBal x (List.mem_cons_of_mem _ hx) with hB | hBA
      · left; by_cases hxa : x = a <;> simp [hxa, hB]
      · exact .inr hBA
    have hs2 := ih (fun m => if m = a then true else base m) hTl hs1
    obtain ⟨fuel, hit⟩ := hs2
    refine ⟨fuel, ?_⟩
    have hFunEq : (fun m => tl.contains m || if m = a then true else base m) =
        (fun m => (a :: tl).contains m || base m) := by
      funext m
      by_cases hma : m = a
      · subst hma; simp
      · simp [hma]
    rw [hFunEq] at hit; exact hit

/-- **Step-Level Unbalanced Pop-Across-Binder Self-Nested Physical-Lambda β-Development
    (`step_stack_unbalanced_self_nested_beta`)**:
    Closes Sprint 31 Track 31H's #1 explicit open frontier (`noPopB = false` or `noPopS = false`)
    AND separates already-self-nested ambient `Γ` binders via symbolic `(popped, pushed)` `StackDelta`s! -/
theorem step_stack_unbalanced_self_nested_beta {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} {sc sc' : List Nat} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hCheck : checkStackUnbalancedBeta r sc f = some sc')
    (input : stackReadWith (fun m => sc.contains m) r v) :
    ∃ count w, Steps Term.Beta count v w ∧ stackReadWith (fun m => sc'.contains m) s w := by
  have hWf := reference_compiled_wellFormed ct pre
  have hReg := Regular.of_wellFormed hWf
  have hBefore : f.before = r.net := by cases fire; rfl
  unfold checkStackUnbalancedBeta at hCheck
  split at hCheck
  · next hCond =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCond
    rcases hCond with ⟨hAct, hNotIdB⟩
    have hNonIdent : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2) := by
      unfold isIdentityBeta at hNotIdB
      simp only [hAct, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff] at hNotIdB
      rw [hBefore] at hNotIdB
      exact fun hw => hw.elim
        (fun m => Bool.noConfusion ((List.contains_iff_mem.mpr m).symm.trans hNotIdB.1))
        (fun m => Bool.noConfusion ((List.contains_iff_mem.mpr m).symm.trans hNotIdB.2))
    dsimp only at hCheck
    split at hCheck
    · next hAll =>
      cases Option.some.inj hCheck
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hAll
      rcases hAll with ⟨⟨⟨⟨⟨⟨hArgSeed, hArgCl⟩, ⟨hBodySeed, hBodyCl⟩⟩, hArgAw⟩, hBodyAw⟩, hOverlapB⟩, hScopedArgB⟩
      have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
          labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
      let p := f.positiveId
      let n := f.negativeId
      let pairA := expandBetaArgFast r p n 128 64 [(.port n 1, [])] [(.port n 1, [])] []
      let argS := pairA.1
      let argExp := pairA.2
      let bodyS := expandWorklist (betaBodyStepDelta r p n) 128 64 [(.port p 2, [])] [(.port p 2, [])]
      let substSites := bodyS.filterMap fun (e, d) =>
        match Readback.mate r.net e with | some (.port i 1) => if i == p then some d else none | _ => none
      let argBinders := argS.filterMap fun (e, lsA) =>
        match Readback.mate r.net e with
        | some (.port i 1) => if Readback.label r.net i == some .lam then some (i, lsA) else none
        | _ => none
      let bodyLams := bodyS.filterMap fun (e, dB) =>
        match Readback.mate r.net e with
        | some (.port i 0) => if Readback.label r.net i == some .lam then some (i, dB) else none
        | _ => none
      let overlap := dedupNat (bodyLams.filterMap fun (i, _) =>
        if argBinders.any (fun (j, _) => j == i) then some i else none)
      let scoped' := dedupNat (sc ++ overlap)
      have hUp : stackReadWith (fun m => scoped'.contains m) r v := by
        have hBal : ∀ x ∈ overlap, sc.contains x = true ∨ isDeltaBalancedLam r x = true := by
          intro x hx
          have hxOk := (hOverlapB x hx).1
          rcases Bool.or_eq_true_iff.mp hxOk with hIn | hB
          · exact .inl (List.contains_iff_mem.mpr (List.contains_iff_mem.mp hIn))
          · exact .inr hB
        have hUp1 := upgrade_list_delta_balanced (fun m => sc.contains m) overlap hBal input
        refine useStack_ext ?_ hUp1
        intro m
        apply Bool.eq_iff_iff.mpr
        simp only [scoped', Bool.or_eq_true, List.contains_iff_mem, mem_dedupNat, List.mem_append]
        exact Or.comm
      let ArgS : Endpoint → FanStack (Option ForkKey) → Prop := fun e ls => (e, ls) ∈ argS
      let ArgExp : Option ForkKey → Prop := fun k => k ∈ argExp
      let BodyS : Endpoint → StackDelta (Option ForkKey) → Prop := fun e d => (e, d) ∈ bodyS
      let GammaReach : Nat → Endpoint → StackDelta (Option ForkKey) → Prop := fun j e d =>
        (e, d) ∈ expandWorklist (lamReachStepDelta r p n) 128 64 [(.port j 2, [])] [(.port j 2, [])]
      let GammaN : Nat → Prop := fun j =>
        let stS := expandWorklist (lamReachStepDelta r p n) 128 64 [(.port j 2, [])] [(.port j 2, [])]
        (stS.contains (.port j 2, []) && stS.all fun st => (lamReachStepDelta r p n st).all (stS.contains ·)) = true
      have hAA : ∀ e ls i slot, ArgS e ls → r.net.HasWire e (.port i slot) → i ≠ p ∧ i ≠ n := by
        intro e ls i slot hIn hw
        have h := hArgAw (e, ls) hIn; rw [ReadbackSockets.mate_of_wire hReg hw] at h; simpa using h
      have hAS : ∀ e ls i slot tag, ArgS e ls → r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes →
          i ≠ p → i ≠ n →
          (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
          (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
          (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
          ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
            (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
          (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (labelKey r i .dupNeg) false ls)) ∧
                           (slot = 2 → ArgS (.port i 0) (lPush (labelKey r i .dupNeg) true ls))) ∧
          (tag = .dupPos → slot = 0 →
            (∀ b ls', lPop (labelKey r i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
            (lPop (labelKey r i .dupPos) ls = none →
              ArgExp (labelKey r i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)) := by
        intro e ls i slot tag hIn hw liveI hp hn
        have hC := hArgCl (e, ls) hIn
        have hne : (i == f.positiveId || i == f.negativeId) = false := by simp [p, n, hp, hn]
        simp only [betaArgStep, ReadbackSockets.mate_of_wire hReg hw, hne, Bool.false_eq_true,
          ↓reduceIte, ReadbackSockets.label_of_mem hReg liveI] at hC
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl rfl; exact hC.1 _ (by simp)
        · rintro rfl rfl; exact ⟨hC.1 _ (by simp), hC.1 _ (by simp)⟩
        · rintro rfl rfl; exact ⟨hC.1 _ (by simp), hC.1 _ (by simp)⟩
        · intro hT; rcases hT with rfl | rfl | rfl <;>
            exact ⟨fun hs => by subst hs; exact hC.1 _ (by simp), fun hs => by subst hs; exact hC.1 _ (by simp)⟩
        · rintro rfl; exact ⟨fun hs => by subst hs; exact hC.1 _ (by simp), fun hs => by subst hs; exact hC.1 _ (by simp)⟩
        · rintro rfl rfl
          refine ⟨fun b ls' hpop => ?_, fun hpop => ?_⟩
          · simp only [hpop] at hC; exact hC.1 _ (by simp)
          · simp only [hpop] at hC; exact ⟨hC.2 _ (by simp), hC.1 _ (by simp), hC.1 _ (by simp)⟩
      have hBA : ∀ e d i slot, BodyS e d → r.net.HasWire e (.port i slot) →
          (i = p ∧ slot = 1 ∧ ∀ k, ArgExp k → (dGet d k).1 = (dGet d k).2) ∨ (i ≠ p ∧ i ≠ n) := by
        intro e d i slot hIn hw
        have h := hBodyAw (e, d) hIn; dsimp only at h
        rw [ReadbackSockets.mate_of_wire hReg hw] at h; dsimp only at h
        by_cases hLeaf : i = p ∧ slot = 1
        · rcases hLeaf with ⟨rfl, rfl⟩
          simp only [p, beq_self_eq_true, and_self, ↓reduceIte, List.all_eq_true, beq_iff_eq] at h
          exact .inl ⟨rfl, rfl, h⟩
        · have hLeafF : ¬ ((i == f.positiveId) = true ∧ (slot == 1) = true) := by
            simp only [beq_iff_eq]; exact hLeaf
          simp only [hLeafF, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h
          exact .inr h
      have hBS : ∀ e d i slot tag, BodyS e d → r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes →
          i ≠ p → i ≠ n →
          (tag = .lam → slot = 0 → BodyS (.port i 2) d) ∧
          (tag = .app → slot = 2 → BodyS (.port i 0) d ∧ BodyS (.port i 1) d) ∧
          (tag = .lapp → slot = 0 → BodyS (.port i 2) d ∧ BodyS (.port i 1) d) ∧
          ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
            (slot = 0 → BodyS (.port i 1) d) ∧ (slot = 1 → BodyS (.port i 0) d)) ∧
          (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (dPush (labelKey r i .dupNeg) false d)) ∧
                           (slot = 2 → BodyS (.port i 0) (dPush (labelKey r i .dupNeg) true d))) ∧
          (tag = .dupPos → slot = 0 →
            (∀ b d', dPopLocal (labelKey r i .dupPos) d = some (b, d') → BodyS (.port i (if b then 2 else 1)) d') ∧
            (dPopLocal (labelKey r i .dupPos) d = none →
              BodyS (.port i 1) (dPopAmb (labelKey r i .dupPos) false d) ∧
              BodyS (.port i 2) (dPopAmb (labelKey r i .dupPos) true d))) := by
        intro e d i slot tag hIn hw liveI hp hn
        have hC := hBodyCl (e, d) hIn
        have hne : (i == f.positiveId || i == f.negativeId) = false := by simp [p, n, hp, hn]
        simp only [betaBodyStepDelta, ReadbackSockets.mate_of_wire hReg hw, hne, Bool.false_eq_true,
          ↓reduceIte, ReadbackSockets.label_of_mem hReg liveI] at hC
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl rfl; exact hC _ (by simp)
        · rintro rfl rfl; exact ⟨hC _ (by simp), hC _ (by simp)⟩
        · rintro rfl rfl; exact ⟨hC _ (by simp), hC _ (by simp)⟩
        · intro hT; rcases hT with rfl | rfl | rfl <;>
            exact ⟨fun hs => by subst hs; exact hC _ (by simp), fun hs => by subst hs; exact hC _ (by simp)⟩
        · rintro rfl; exact ⟨fun hs => by subst hs; exact hC _ (by simp), fun hs => by subst hs; exact hC _ (by simp)⟩
        · rintro rfl rfl
          refine ⟨fun b d' hpop => ?_, fun hpop => ?_⟩
          · simp only [hpop] at hC; exact hC _ (by simp)
          · simp only [hpop] at hC; exact ⟨hC _ (by simp), hC _ (by simp)⟩
      have hOverlapP : ∀ eb dB i, BodyS eb dB → r.net.HasWire eb (.port i 0) → (i, .lam) ∈ r.net.nodes →
          ∀ ea lsA, ArgS ea lsA → r.net.HasWire ea (.port i 1) →
          ∀ es dS, BodyS es dS → r.net.HasWire es (.port p 1) →
          scoped'.contains i = true ∧
          ∃ k, ¬ ArgExp k ∧
            deltaDisjointOnKey (dGet dB k).1 (dGet dB k).2 (dGet dS k).1 (dGet dS k).2 (lGet lsA k) = true := by
        intro eb dB i hSb hwb hILive ea lsA hSa hwa es dS hSs hws
        have hMemBL : (i, dB) ∈ bodyLams :=
          List.mem_filterMap.mpr ⟨(eb, dB), hSb, by
            simp [ReadbackSockets.mate_of_wire hReg hwb, ReadbackSockets.label_of_mem hReg hILive]⟩
        have hMemAB : (i, lsA) ∈ argBinders :=
          List.mem_filterMap.mpr ⟨(ea, lsA), hSa, by
            simp [ReadbackSockets.mate_of_wire hReg hwa, ReadbackSockets.label_of_mem hReg hILive]⟩
        have hMemSS : dS ∈ substSites :=
          List.mem_filterMap.mpr ⟨(es, dS), hSs, by
            simp [ReadbackSockets.mate_of_wire hReg hws]⟩
        have hMemOv : i ∈ overlap := by
          rw [mem_dedupNat, List.mem_filterMap]
          refine ⟨(i, dB), hMemBL, ?_⟩
          have hAny : argBinders.any (fun (j, _) => j == i) = true :=
            List.any_eq_true.mpr ⟨(i, lsA), hMemAB, by simp⟩
          simp [hAny]
        have hInSc' : scoped'.contains i = true := by
          rw [List.contains_iff_mem, mem_dedupNat, List.mem_append]; exact .inr hMemOv
        have hOvI := (hOverlapB i hMemOv).2 (i, dB) hMemBL
        simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true] at hOvI
        have hOvS := hOvI dS hMemSS
        have hDisj := hOvS (i, lsA) hMemAB
        simp only [beq_self_eq_true, ↓reduceIte] at hDisj
        unfold deltaDisjointOff at hDisj
        obtain ⟨k, _, hKCond⟩ := List.any_eq_true.mp hDisj
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hKCond
        refine ⟨hInSc', k,
          fun hm => Bool.noConfusion ((List.contains_iff_mem.mpr hm).symm.trans hKCond.1), hKCond.2⟩
      have hGSeed : ∀ j, GammaN j → GammaReach j (.port j 2) [] := by
        intro j hj
        simp only [GammaN, Bool.and_eq_true, List.contains_iff_mem] at hj
        exact hj.1
      have hGStep : ∀ j, GammaN j → ∀ e d i slot tag, GammaReach j e d →
          r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes → i ≠ p → i ≠ n →
          (tag = .lam → slot = 0 → GammaReach j (.port i 2) d) ∧
          (tag = .app → slot = 2 → GammaReach j (.port i 0) d ∧ GammaReach j (.port i 1) d) ∧
          (tag = .lapp → slot = 0 → GammaReach j (.port i 2) d ∧ GammaReach j (.port i 1) d) ∧
          ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
            (slot = 0 → GammaReach j (.port i 1) d) ∧ (slot = 1 → GammaReach j (.port i 0) d)) ∧
          (tag = .dupNeg → (slot = 1 → GammaReach j (.port i 0) (dPush (labelKey r i .dupNeg) false d)) ∧
                           (slot = 2 → GammaReach j (.port i 0) (dPush (labelKey r i .dupNeg) true d))) ∧
          (tag = .dupPos → slot = 0 →
            (∀ b d', dPopLocal (labelKey r i .dupPos) d = some (b, d') → GammaReach j (.port i (if b then 2 else 1)) d') ∧
            (dPopLocal (labelKey r i .dupPos) d = none →
              GammaReach j (.port i 1) (dPopAmb (labelKey r i .dupPos) false d) ∧
              GammaReach j (.port i 2) (dPopAmb (labelKey r i .dupPos) true d))) := by
        intro j hj e d i slot tag hIn hw liveI hp hn
        simp only [GammaN, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hj
        have hC := hj.2 (e, d) hIn
        have hne : (i == p || i == n) = false := by simp [hp, hn]
        simp only [lamReachStepDelta, ReadbackSockets.mate_of_wire hReg hw, hne, Bool.false_eq_true,
          ↓reduceIte, ReadbackSockets.label_of_mem hReg liveI] at hC
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl rfl; exact hC _ (by simp)
        · rintro rfl rfl; exact ⟨hC _ (by simp), hC _ (by simp)⟩
        · rintro rfl rfl; exact ⟨hC _ (by simp), hC _ (by simp)⟩
        · intro hT; rcases hT with rfl | rfl | rfl <;>
            exact ⟨fun hs => by subst hs; exact hC _ (by simp), fun hs => by subst hs; exact hC _ (by simp)⟩
        · rintro rfl; exact ⟨fun hs => by subst hs; exact hC _ (by simp), fun hs => by subst hs; exact hC _ (by simp)⟩
        · rintro rfl rfl
          refine ⟨fun b d' hpop => ?_, fun hpop => ?_⟩
          · simp only [hpop] at hC; exact hC _ (by simp)
          · simp only [hpop] at hC; exact ⟨hC _ (by simp), hC _ (by simp)⟩
      have hScArg : ∀ ea lsA i, ArgS ea lsA → r.net.HasWire ea (.port i 1) → (i, .lam) ∈ r.net.nodes →
          scoped'.contains i = true →
          (∀ es dS, BodyS es dS → r.net.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
          (GammaN i ∧ ∀ eg dG, GammaReach i eg dG → r.net.HasWire eg (.port n 2) →
            (∃ k1, ¬ ArgExp k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 (lGet lsA k1) = true) ∧
            (∀ es dS, BodyS es dS → r.net.HasWire es (.port p 1) →
              ∀ dGS, deltaComp dG dS = some dGS →
                ∃ k2, ¬ ArgExp k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 (lGet lsA k2) = true)) := by
        intro ea lsA i hSa hwa hILive hInSc
        have hMemAB : (i, lsA) ∈ argBinders :=
          List.mem_filterMap.mpr ⟨(ea, lsA), hSa, by
            simp [ReadbackSockets.mate_of_wire hReg hwa, ReadbackSockets.label_of_mem hReg hILive]⟩
        have h := hScopedArgB (i, lsA) hMemAB
        have hInMem : i ∈ scoped' := List.contains_iff_mem.mp hInSc
        dsimp only at h
        rw [if_pos hInMem] at h
        rcases Bool.or_eq_true_iff.mp h with hIdAll | hSep
        · left
          intro es dS hSs hws
          have hMemSS : dS ∈ substSites :=
            List.mem_filterMap.mpr ⟨(es, dS), hSs, by simp [ReadbackSockets.mate_of_wire hReg hws]⟩
          exact List.all_eq_true.mp hIdAll dS hMemSS
        · right
          unfold checkGammaSep at hSep
          simp only [Bool.and_eq_true] at hSep
          refine ⟨by simpa [GammaN, Bool.and_eq_true] using hSep.1, ?_⟩
          intro eg dG hRG hwg
          have hMemHN : dG ∈ (expandWorklist (lamReachStepDelta r p n) 128 64 [(.port i 2, [])] [(.port i 2, [])]).filterMap fun (e, d) =>
              match Readback.mate r.net e with | some (.port j 2) => if j == n then some d else none | _ => none :=
            List.mem_filterMap.mpr ⟨(eg, dG), hRG, by simp [ReadbackSockets.mate_of_wire hReg hwg]⟩
          have hHitOk := List.all_eq_true.mp hSep.2 dG hMemHN
          obtain ⟨hD1B, hPostB⟩ := Bool.and_eq_true_iff.mp hHitOk
          constructor
          · unfold deltaDisjointOff at hD1B
            obtain ⟨k1, _, hK1⟩ := List.any_eq_true.mp hD1B
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hK1
            exact ⟨k1, fun hm => Bool.noConfusion ((List.contains_iff_mem.mpr hm).symm.trans hK1.1), hK1.2⟩
          · intro es dS hSs hws dGS hCompEq
            have hMemSS : dS ∈ substSites :=
              List.mem_filterMap.mpr ⟨(es, dS), hSs, by simp [ReadbackSockets.mate_of_wire hReg hws]⟩
            have hPostS := List.all_eq_true.mp hPostB dS hMemSS
            rw [hCompEq] at hPostS
            unfold deltaDisjointOff at hPostS
            obtain ⟨k2, _, hK2⟩ := List.any_eq_true.mp hPostS
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hK2
            exact ⟨k2, fun hm => Bool.noConfusion ((List.contains_iff_mem.mpr hm).symm.trans hK2.1), hK2.2⟩
      have hUseDrop : ∀ m, m ≠ p → (scoped'.filter (· != p)).contains m = scoped'.contains m := by
        intro m hm
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem, List.mem_filter, bne_iff_ne]
        exact ⟨fun h => h.1, fun h => ⟨h, hm⟩⟩
      cases fire with
      | @fire i j a b rhs cut rule =>
        have ha : a = .lam := congrArg Action.positive hAct
        have hb : b = .app := congrArg Action.negative hAct
        subst ha; subst hb
        rw [IdentityBetaContext.native_patch] at rule; cases rule
        obtain ⟨fuel, hit⟩ := hUp
        exact stack_unbalanced_beta_develop hWf cut hNonIdent (labelKey r) _ hUseDrop hSurv
          ArgS ArgExp BodyS GammaN GammaReach hArgSeed hBodySeed hAA hAS hBA hBS hOverlapP
          hGSeed hGStep hScArg
          fuel [] [] (.pin 0) v (fun _ hm => nomatch hm) trivial (fun _ _ _ hm => nomatch hm) hit
    · cases hCheck
  · cases hCheck

end Part38UnbalancedStackBeta

/-! ============================================================================
    PART 4 — Unified Unbalanced Stack-Indexed Trace Coverage (`coveredUnbalancedStack`),
             Strict Conservative Extension (`Upstream ⊂ 27D ⊂ 28I ⊂ 29H ⊂ 31H ⊂ 32G`),
             and Drop-In `contract_iff_unbalanced_stack_sharpening`
    ============================================================================ -/

section Part4UnbalancedCoverage

/-! ### 4.1 Reference Predicates from Tracks 27D, 28I, 29H, and 31H (for Strict Inclusion Proofs) -/

def acceptsFrameVacuous (f : Frame) : Bool :=
  NativeNoRootLambdaCopyCoverage.acceptsFrame f || isVacuousLambdaCopy f

def noNonVacuousRootLambdaCopy (fs : List Frame) : Bool :=
  fs.all acceptsFrameVacuous

def hasNonVacuousRootLambdaCopy (fs : List Frame) : Bool :=
  !noNonVacuousRootLambdaCopy fs

def isOutsideRoot (f : Frame) : Bool :=
  !((RootComponentProjection.names f.before).contains f.positiveId)

def isEraserAction (a : Action) : Bool :=
  a.positive == .eraPos || a.negative == .eraNeg

def acceptsInKeyedMode28I (r : RefState) (f : Frame) : Bool :=
  isOutsideRoot f ||
  isVacuousLambdaCopy f ||
  isIdentityLambdaCopy f ||
  isUniqueKeyLambdaCopy r f ||
  isMatchingFanAnnihilation r f ||
  isEraserAction f.action

def coveredLinearAux (inKeyed : Bool) (past : List Frame) : List Frame → Bool
  | [] => true
  | f :: fs =>
    let r : RefState := ⟨f.before, past⟩
    let keyedNow := inKeyed && !noRootDupPos f.before
    if !keyedNow then
      if acceptsFrameVacuous f then
        coveredLinearAux false (f :: past) fs
      else if isIdentityLambdaCopy f || isUniqueKeyLambdaCopy r f then
        coveredLinearAux true (f :: past) fs
      else
        false
    else
      if acceptsInKeyedMode28I r f then
        coveredLinearAux true (f :: past) fs
      else
        false

def coveredLinear (fs : List Frame) : Bool :=
  coveredLinearAux false [] fs

def hasRemainingRootLambdaCopy (fs : List Frame) : Bool :=
  !coveredLinear fs

def acceptsInKeyedMode29H (r : RefState) (f : Frame) : Bool :=
  isOutsideRoot f ||
  isVacuousLambdaCopy f ||
  isIdentityLambdaCopy f ||
  isScopedKeyLambdaCopy r f ||
  isMatchingFanAnnihilation r f ||
  isValidFanComm r f ||
  isIdentityBeta f ||
  isStackSafeBeta29H r f ||
  isEraserAction f.action ||
  f.action == ⟨.dupPos, .app, none⟩ ||
  f.action == ⟨.lapp, .dupNeg, none⟩ ||
  f.action == ⟨.nfrcPos, .nfrcNeg, none⟩ ||
  f.action == ⟨.lam, .nfrcNeg, none⟩ ||
  f.action == ⟨.nfrcPos, .app, none⟩ ||
  f.action == ⟨.nfrcPos, .dupNeg, none⟩ ||
  f.action == ⟨.dupPos, .nfrcNeg, none⟩ ||
  f.action == ⟨.dupPos, .frc, none⟩ ||
  f.action == ⟨.lam, .frc, none⟩

def coveredKeyedCommBetaAux29H (inKeyed : Bool) (past : List Frame) : List Frame → Bool
  | [] => true
  | f :: fs =>
    let r : RefState := ⟨f.before, past⟩
    let keyedNow := inKeyed && !noRootDupPos f.before
    if !keyedNow then
      if acceptsFrameVacuous f then
        coveredKeyedCommBetaAux29H false (f :: past) fs
      else if isIdentityLambdaCopy f || isScopedKeyLambdaCopy r f then
        coveredKeyedCommBetaAux29H true (f :: past) fs
      else
        false
    else
      if acceptsInKeyedMode29H r f then
        coveredKeyedCommBetaAux29H true (f :: past) fs
      else
        false

def coveredKeyedCommBeta29H (fs : List Frame) : Bool :=
  coveredKeyedCommBetaAux29H false [] fs

def hasRemainingKeyedCommBeta29H (fs : List Frame) : Bool :=
  !coveredKeyedCommBeta29H fs

/-- Exact Sprint 31 Track 31H step checker (reproduced verbatim for strict conservative extension). -/
def stepStackMode31H (sc0 : List Nat) (r : RefState) (f : Frame) : Option (List Nat) :=
  let sc := sc0.filter (fun x => Readback.label r.net x == some .lam && !isNonSelfNestedLam r.net x)
  if isOutsideRoot f || isVacuousLambdaCopy f || isIdentityLambdaCopy f ||
     isMatchingFanAnnihilation r f || isValidFanComm r f || isIdentityBeta f ||
     isEraserAction f.action ||
     f.action == ⟨.dupPos, .app, none⟩ || f.action == ⟨.lapp, .dupNeg, none⟩ ||
     f.action == ⟨.lapp, .app, none⟩ || f.action == ⟨.lapp, .frc, none⟩ ||
     f.action == ⟨.lapp, .nfrcNeg, none⟩ || f.action == ⟨.nfrcPos, .nfrcNeg, none⟩ ||
     f.action == ⟨.nfrcPos, .app, none⟩ || f.action == ⟨.nfrcPos, .frc, none⟩ ||
     f.action == ⟨.nfrcPos, .dupNeg, none⟩ || f.action == ⟨.dupPos, .nfrcNeg, none⟩ ||
     f.action == ⟨.dupPos, .frc, none⟩ then
    some sc
  else if f.action == ⟨.lam, .nfrcNeg, none⟩ || f.action == ⟨.lam, .frc, none⟩ then
    some (if sc.contains f.positiveId then r.net.nextId :: sc else sc)
  else if f.action == lambdaCopy then
    if sc.contains f.positiveId then
      let b := r.net.nextId
      some (b :: (b + 1) :: sc)
    else if isScopedKeyLambdaCopy r f then
      some sc
    else if isStackBalancedLamAway r f.positiveId none then
      let b := r.net.nextId
      some (b :: (b + 1) :: f.positiveId :: sc)
    else none
  else if sc.isEmpty && isStackSafeBeta29H r f then
    some []
  else
    checkStackSelfNestedBeta r sc f

def stepCoveredState31H (inStack : Bool) (sc : List Nat) (past : List Frame) (f : Frame) :
    Option (Bool × List Nat) :=
  let r : RefState := ⟨f.before, past⟩
  let stackNow := inStack && !noRootDupPos f.before
  if !stackNow then
    if acceptsFrameVacuous f then
      some (false, [])
    else if isIdentityLambdaCopy f || isScopedKeyLambdaCopy r f then
      some (true, [])
    else if f.action == lambdaCopy && isStackBalancedLamAway r f.positiveId none then
      let b := r.net.nextId
      some (true, [b, b + 1, f.positiveId])
    else
      none
  else
    match stepStackMode31H sc r f with
    | some sc' => some (true, sc')
    | none => none

def coveredStackIndexedAux31H (inStack : Bool) (sc : List Nat) (past : List Frame) : List Frame → Bool
  | [] => true
  | f :: fs =>
    match stepCoveredState31H inStack sc past f with
    | some (inStack', sc') => coveredStackIndexedAux31H inStack' sc' (f :: past) fs
    | none => false

def coveredStackIndexed31H (fs : List Frame) : Bool :=
  coveredStackIndexedAux31H false [] [] fs

def hasRemainingStackIndexed31H (fs : List Frame) : Bool :=
  !coveredStackIndexed31H fs

/-! ### 4.2 Track 32G Unbalanced-Delta Stack-Indexed Step Transition & Two-Mode Trace Checker -/

/-- **Track 32G Unbalanced Stack-Indexed Step Checker (`stepUnbalancedStackMode`)**:
    Strictly extends Track 31H's `stepStackMode31H` with:
    1. Delta-balanced dynamic scope upgrade (`isDeltaBalancedLam`), unlocking ambient pop +
       matching re-push `LAM × DUP-` (e.g. copy-first `C2 C3 → C9` Step 9!),
    2. Symbolic `(popped, pushed)` `StackDelta` unbalanced self-nested β-development
       (`checkStackUnbalancedBeta`), unlocking both `noPopB = false` / `noPopS = false` AND
       already-self-nested ambient `Γ` separation via `checkGammaSep` + `deltaComp` (e.g.
       head-first `C3 C2 → C8` Step 6 and `unbalancedPopTerm` Step 10!). -/
def stepUnbalancedStackMode (sc0 : List Nat) (r : RefState) (f : Frame) : Option (List Nat) :=
  let sc := sc0.filter (fun x => Readback.label r.net x == some .lam && !isNonSelfNestedLam r.net x)
  if isOutsideRoot f || isVacuousLambdaCopy f || isIdentityLambdaCopy f ||
     isMatchingFanAnnihilation r f || isValidFanComm r f || isIdentityBeta f ||
     isEraserAction f.action ||
     f.action == ⟨.dupPos, .app, none⟩ || f.action == ⟨.lapp, .dupNeg, none⟩ ||
     f.action == ⟨.lapp, .app, none⟩ || f.action == ⟨.lapp, .frc, none⟩ ||
     f.action == ⟨.lapp, .nfrcNeg, none⟩ || f.action == ⟨.nfrcPos, .nfrcNeg, none⟩ ||
     f.action == ⟨.nfrcPos, .app, none⟩ || f.action == ⟨.nfrcPos, .frc, none⟩ ||
     f.action == ⟨.nfrcPos, .dupNeg, none⟩ || f.action == ⟨.dupPos, .nfrcNeg, none⟩ ||
     f.action == ⟨.dupPos, .frc, none⟩ then
    some sc
  else if f.action == ⟨.lam, .nfrcNeg, none⟩ || f.action == ⟨.lam, .frc, none⟩ then
    some (if sc.contains f.positiveId then r.net.nextId :: sc else sc)
  else if f.action == lambdaCopy then
    if sc.contains f.positiveId then
      let b := r.net.nextId
      some (b :: (b + 1) :: sc)
    else if isScopedKeyLambdaCopy r f then
      some sc
    else if isStackBalancedLamAway r f.positiveId none || isDeltaBalancedLam r f.positiveId then
      let b := r.net.nextId
      some (b :: (b + 1) :: f.positiveId :: sc)
    else none
  else if sc.isEmpty && isStackSafeBeta29H r f then
    some []
  else
    match checkStackSelfNestedBeta r sc f with
    | some sc' => some sc'
    | none => checkStackUnbalancedBeta r sc f

def stepUnbalancedCoveredState (inStack : Bool) (sc : List Nat) (past : List Frame) (f : Frame) :
    Option (Bool × List Nat) :=
  let r : RefState := ⟨f.before, past⟩
  let stackNow := inStack && !noRootDupPos f.before
  if !stackNow then
    if acceptsFrameVacuous f then
      some (false, [])
    else if isIdentityLambdaCopy f || isScopedKeyLambdaCopy r f then
      some (true, [])
    else if f.action == lambdaCopy &&
        (isStackBalancedLamAway r f.positiveId none || isDeltaBalancedLam r f.positiveId) then
      let b := r.net.nextId
      some (true, [b, b + 1, f.positiveId])
    else
      none
  else
    match stepUnbalancedStackMode sc r f with
    | some sc' => some (true, sc')
    | none => none

def coveredUnbalancedStackAux (inStack : Bool) (sc : List Nat) (past : List Frame) : List Frame → Bool
  | [] => true
  | f :: fs =>
    match stepUnbalancedCoveredState inStack sc past f with
    | some (inStack', sc') => coveredUnbalancedStackAux inStack' sc' (f :: past) fs
    | none => false

/-- Executable Track 32G trace coverage predicate strictly subsuming Track 31H's
    `coveredStackIndexed31H`, Track 29H's `coveredKeyedCommBeta29H`, Track 28I's `coveredLinear`,
    Track 27D's `noNonVacuousRootLambdaCopy`, and upstream `noRootLambdaCopy`! -/
def coveredUnbalancedStack (fs : List Frame) : Bool :=
  coveredUnbalancedStackAux false [] [] fs

/-- Residual Track 32G uncovered trace predicate (strictly smaller than Track 31H's
    `hasRemainingStackIndexed31H`!). -/
def hasRemainingUnbalancedStack (fs : List Frame) : Bool :=
  !coveredUnbalancedStack fs

/-! ### 4.3 Strict Inclusion Chain (`Upstream ⊂ 27D ⊂ 28I ⊂ 29H ⊂ 31H ⊂ 32G`) -/

theorem acceptsInKeyedMode29H_of_28I {r : RefState} {f : Frame}
    (h : acceptsInKeyedMode28I r f = true) : acceptsInKeyedMode29H r f = true := by
  unfold acceptsInKeyedMode28I at h
  unfold acceptsInKeyedMode29H
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with ((((hOut | hVac) | hId) | hUniq) | hAnn) | hEra
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl hOut))))))))))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hVac))))))))))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hId)))))))))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (isScopedKeyLambdaCopy_of_unique hUniq)))))))))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hAnn)))))))))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr hEra)))))))))

private theorem isScopedKeyLambdaCopy_action {r : RefState} {f : Frame}
    (h : isScopedKeyLambdaCopy r f = true) : f.action = lambdaCopy := by
  unfold isScopedKeyLambdaCopy at h
  split at h
  · next hEq => exact beq_iff_eq.mp hEq
  · cases h

theorem stepStackMode31H_of_29H {r : RefState} {f : Frame}
    (h : acceptsInKeyedMode29H r f = true) : stepStackMode31H [] r f = some [] := by
  unfold acceptsInKeyedMode29H at h
  simp only [Bool.or_eq_true] at h
  unfold stepStackMode31H
  simp only [List.filter_nil, List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
    Bool.true_and]
  rcases h with (((((((((((((((((hO | hV) | hId) | hS) | hAn) | hCm) | hIB) | hSB) | hEr) | hDA) | hLD) | hNN) | hLN) | hNA) | hND) | hDN) | hDF) | hLF)
  · simp [hO]
  · simp [hV]
  · simp [hId]
  · split
    · rfl
    · split
      · rfl
      · rw [if_pos (beq_iff_eq.mpr (isScopedKeyLambdaCopy_action hS))]
  · simp [hAn]
  · simp [hCm]
  · simp [hIB]
  · split
    · rfl
    · split
      · rfl
      · split
        · next hLC =>
          exfalso
          unfold isStackSafeBeta29H at hSB; split at hSB
          · next hB =>
            have h1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hB).1
            have h2 := beq_iff_eq.mp hLC
            rw [h1] at h2; cases h2
          · cases hSB
        · rfl
  · simp [hEr]
  · simp [hDA]
  · simp [hLD]
  · simp [hNN]
  · split
    · rfl
    · simp [hLN]
  · simp [hNA]
  · simp [hND]
  · simp [hDN]
  · simp [hDF]
  · split
    · rfl
    · simp [hLF]

/-- Step-level conservative extension: every Track 31H step acceptance produces the exact same
    stack-indexed lambda list `sc'` under Track 32G's `stepUnbalancedStackMode`! -/
theorem stepUnbalancedStackMode_of_31H {sc0 sc' : List Nat} {r : RefState} {f : Frame}
    (h : stepStackMode31H sc0 r f = some sc') : stepUnbalancedStackMode sc0 r f = some sc' := by
  unfold stepStackMode31H at h
  unfold stepUnbalancedStackMode
  dsimp only at h ⊢
  split at h
  · next hc => rw [if_pos hc]; exact h
  · next hc =>
    rw [if_neg hc]
    split at h
    · next hc2 => rw [if_pos hc2]; exact h
    · next hc2 =>
      rw [if_neg hc2]
      split at h
      · next hc3 =>
        rw [if_pos hc3]
        split at h
        · next hc4 => rw [if_pos hc4]; exact h
        · next hc4 =>
          rw [if_neg hc4]
          split at h
          · next hc5 => rw [if_pos hc5]; exact h
          · next hc5 =>
            rw [if_neg hc5]
            split at h
            · next hc6 => rw [if_pos (by simp [hc6])]; exact h
            · cases h
      · next hc3 =>
        rw [if_neg hc3]
        split at h
        · next hc4 => rw [if_pos hc4]; exact h
        · next hc4 =>
          rw [if_neg hc4]
          simp [h]

private theorem stepUnbalancedCoveredState_of_31H {inStack : Bool} {sc : List Nat}
    {past : List Frame} {f : Frame} {res : Bool × List Nat}
    (h : stepCoveredState31H inStack sc past f = some res) :
    stepUnbalancedCoveredState inStack sc past f = some res := by
  unfold stepCoveredState31H at h
  unfold stepUnbalancedCoveredState
  dsimp only at h ⊢
  split at h
  · next hc =>
    rw [if_pos hc]
    split at h
    · next h1 => rw [if_pos h1]; exact h
    · next h1 =>
      rw [if_neg h1]
      split at h
      · next h2 => rw [if_pos h2]; exact h
      · next h2 =>
        rw [if_neg h2]
        split at h
        · next h3 =>
          obtain ⟨hAct, hBal⟩ := Bool.and_eq_true_iff.mp h3
          rw [if_pos (by simp [hAct, hBal])]; exact h
        · cases h
  · next hc =>
    rw [if_neg hc]
    cases hSM : stepStackMode31H sc ⟨f.before, past⟩ f with
    | none => simp [hSM] at h
    | some sc' =>
      rw [hSM] at h
      rw [stepUnbalancedStackMode_of_31H hSM]
      exact h

private theorem coveredUnbalancedStackAux_of_31H (inStack : Bool) (sc : List Nat) (past : List Frame)
    (fs : List Frame) (h : coveredStackIndexedAux31H inStack sc past fs = true) :
    coveredUnbalancedStackAux inStack sc past fs = true := by
  induction fs generalizing inStack sc past with
  | nil => rfl
  | cons f fs ih =>
    unfold coveredStackIndexedAux31H at h
    unfold coveredUnbalancedStackAux
    cases hStep : stepCoveredState31H inStack sc past f with
    | none => simp [hStep] at h
    | some pr =>
      rcases pr with ⟨inS', sc'⟩
      simp only [hStep] at h
      rw [stepUnbalancedCoveredState_of_31H hStep]
      exact ih inS' sc' (f :: past) h

/-- **Strict Conservative Extension over Sprint 31 Track 31H
    (`coveredUnbalancedStack_of_coveredStackIndexed31H`)**:
    EVERY Track 31H covered trace is unconditionally covered by Track 32G! -/
theorem coveredUnbalancedStack_of_coveredStackIndexed31H {fs : List Frame}
    (h : coveredStackIndexed31H fs = true) : coveredUnbalancedStack fs = true :=
  coveredUnbalancedStackAux_of_31H false [] [] fs h

private theorem coveredStackIndexedAux31H_of_29H (inKeyed : Bool) (past : List Frame) (fs : List Frame)
    (h : coveredKeyedCommBetaAux29H inKeyed past fs = true) :
    coveredStackIndexedAux31H inKeyed [] past fs = true := by
  induction fs generalizing inKeyed past with
  | nil => rfl
  | cons f fs ih =>
    unfold coveredKeyedCommBetaAux29H at h
    dsimp only at h
    change (match stepCoveredState31H inKeyed [] past f with
      | some (inStack', sc') => coveredStackIndexedAux31H inStack' sc' (f :: past) fs
      | none => false) = true
    unfold stepCoveredState31H
    dsimp only
    cases hKN : (inKeyed && !noRootDupPos f.before) with
    | false =>
      simp only [hKN, Bool.not_false, ↓reduceIte] at h ⊢
      cases hVac : acceptsFrameVacuous f with
      | true =>
        simp only [hVac, ↓reduceIte] at h ⊢
        exact ih false (f :: past) h
      | false =>
        simp only [hVac, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hNL : (isIdentityLambdaCopy f || isScopedKeyLambdaCopy ⟨f.before, past⟩ f) with
        | false => simp [hNL] at h
        | true =>
          simp only [hNL, ↓reduceIte] at h ⊢
          exact ih true (f :: past) h
    | true =>
      simp only [hKN, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hAcc : acceptsInKeyedMode29H ⟨f.before, past⟩ f with
      | false => simp [hAcc] at h
      | true =>
        simp only [hAcc, ↓reduceIte] at h
        rw [stepStackMode31H_of_29H hAcc]
        exact ih true (f :: past) h

theorem coveredStackIndexed31H_of_coveredKeyedCommBeta29H {fs : List Frame}
    (h : coveredKeyedCommBeta29H fs = true) : coveredStackIndexed31H fs = true :=
  coveredStackIndexedAux31H_of_29H false [] fs h

theorem coveredUnbalancedStack_of_coveredKeyedCommBeta29H {fs : List Frame}
    (h : coveredKeyedCommBeta29H fs = true) : coveredUnbalancedStack fs = true :=
  coveredUnbalancedStack_of_coveredStackIndexed31H (coveredStackIndexed31H_of_coveredKeyedCommBeta29H h)

private theorem coveredKeyedCommBetaAux29H_of_coveredLinearAux (inKeyed : Bool) (past : List Frame)
    (fs : List Frame) (h : coveredLinearAux inKeyed past fs = true) :
    coveredKeyedCommBetaAux29H inKeyed past fs = true := by
  induction fs generalizing inKeyed past with
  | nil => rfl
  | cons f fs ih =>
    unfold coveredLinearAux at h
    unfold coveredKeyedCommBetaAux29H
    dsimp only at h ⊢
    cases hKN : (inKeyed && !noRootDupPos f.before) with
    | false =>
      simp only [hKN, Bool.not_false, ↓reduceIte] at h ⊢
      cases hVac : acceptsFrameVacuous f with
      | true =>
        simp only [hVac, ↓reduceIte] at h ⊢; exact ih false (f :: past) h
      | false =>
        simp only [hVac, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hNL : (isIdentityLambdaCopy f || isUniqueKeyLambdaCopy ⟨f.before, past⟩ f) with
        | false => simp [hNL] at h
        | true =>
          simp only [hNL, ↓reduceIte] at h
          have hNL' : (isIdentityLambdaCopy f || isScopedKeyLambdaCopy ⟨f.before, past⟩ f) = true := by
            rcases Bool.or_eq_true_iff.mp hNL with hId | hUniq
            · simp [hId]
            · simp [isScopedKeyLambdaCopy_of_unique hUniq]
          simp only [hNL', ↓reduceIte]
          exact ih true (f :: past) h
    | true =>
      simp only [hKN, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hAcc : acceptsInKeyedMode28I ⟨f.before, past⟩ f with
      | false => simp [hAcc] at h
      | true =>
        simp only [hAcc, ↓reduceIte] at h
        simp only [acceptsInKeyedMode29H_of_28I hAcc, ↓reduceIte]
        exact ih true (f :: past) h

theorem coveredKeyedCommBeta29H_of_coveredLinear {fs : List Frame}
    (h : coveredLinear fs = true) : coveredKeyedCommBeta29H fs = true :=
  coveredKeyedCommBetaAux29H_of_coveredLinearAux false [] fs h

theorem coveredUnbalancedStack_of_coveredLinear {fs : List Frame}
    (h : coveredLinear fs = true) : coveredUnbalancedStack fs = true :=
  coveredUnbalancedStack_of_coveredKeyedCommBeta29H (coveredKeyedCommBeta29H_of_coveredLinear h)

private theorem coveredLinearAux_of_vacuous (past : List Frame) (fs : List Frame)
    (h : noNonVacuousRootLambdaCopy fs = true) :
    coveredLinearAux false past fs = true := by
  induction fs generalizing past with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨hd, tl⟩ := Bool.and_eq_true_iff.mp h
    simp only [coveredLinearAux, Bool.false_and, Bool.not_false, ↓reduceIte, hd]
    exact ih (f :: past) tl

theorem coveredUnbalancedStack_of_vacuous {fs : List Frame}
    (h : noNonVacuousRootLambdaCopy fs = true) : coveredUnbalancedStack fs = true :=
  coveredUnbalancedStack_of_coveredLinear (coveredLinearAux_of_vacuous [] fs h)

theorem hasRemainingStackIndexed31H_of_hasRemainingUnbalancedStack {fs : List Frame}
    (h : hasRemainingUnbalancedStack fs = true) : hasRemainingStackIndexed31H fs = true := by
  unfold hasRemainingUnbalancedStack at h; unfold hasRemainingStackIndexed31H
  cases hc : coveredStackIndexed31H fs with
  | false => rfl
  | true => simp [coveredUnbalancedStack_of_coveredStackIndexed31H hc] at h

theorem hasRemainingKeyedCommBeta29H_of_hasRemainingStackIndexed31H {fs : List Frame}
    (h : hasRemainingStackIndexed31H fs = true) : hasRemainingKeyedCommBeta29H fs = true := by
  unfold hasRemainingStackIndexed31H at h; unfold hasRemainingKeyedCommBeta29H
  cases hc : coveredKeyedCommBeta29H fs with
  | false => rfl
  | true => simp [coveredStackIndexed31H_of_coveredKeyedCommBeta29H hc] at h

theorem hasRemainingKeyedCommBeta29H_of_hasRemainingUnbalancedStack {fs : List Frame}
    (h : hasRemainingUnbalancedStack fs = true) : hasRemainingKeyedCommBeta29H fs = true :=
  hasRemainingKeyedCommBeta29H_of_hasRemainingStackIndexed31H
    (hasRemainingStackIndexed31H_of_hasRemainingUnbalancedStack h)

theorem hasRemainingRootLambdaCopy_of_hasRemainingKeyedCommBeta29H {fs : List Frame}
    (h : hasRemainingKeyedCommBeta29H fs = true) : hasRemainingRootLambdaCopy fs = true := by
  unfold hasRemainingKeyedCommBeta29H at h; unfold hasRemainingRootLambdaCopy
  cases hc : coveredLinear fs with
  | false => rfl
  | true => simp [coveredKeyedCommBeta29H_of_coveredLinear hc] at h

theorem hasNonVacuous_of_hasRemainingKeyedCommBeta29H {fs : List Frame}
    (h : hasRemainingKeyedCommBeta29H fs = true) : hasNonVacuousRootLambdaCopy fs = true := by
  have h28 := hasRemainingRootLambdaCopy_of_hasRemainingKeyedCommBeta29H h
  unfold hasRemainingRootLambdaCopy at h28; unfold hasNonVacuousRootLambdaCopy
  cases hc : noNonVacuousRootLambdaCopy fs with
  | false => rfl
  | true => simp [coveredLinear, coveredLinearAux_of_vacuous [] fs hc] at h28

theorem hasRootLambdaCopy_of_hasRemainingKeyedCommBeta29H {fs : List Frame}
    (h : hasRemainingKeyedCommBeta29H fs = true) :
    NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true := by
  have hnv := hasNonVacuous_of_hasRemainingKeyedCommBeta29H h
  unfold hasNonVacuousRootLambdaCopy noNonVacuousRootLambdaCopy acceptsFrameVacuous at hnv
  unfold NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy NativeNoRootLambdaCopyCoverage.noRootLambdaCopy
  simp only [Bool.not_eq_true', List.all_eq_false] at hnv ⊢
  obtain ⟨f, hmem, hf⟩ := hnv
  exact ⟨f, hmem, by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hf)).1⟩

theorem hasRemainingRootLambdaCopy_of_hasRemainingUnbalancedStack {fs : List Frame}
    (h : hasRemainingUnbalancedStack fs = true) : hasRemainingRootLambdaCopy fs = true :=
  hasRemainingRootLambdaCopy_of_hasRemainingKeyedCommBeta29H
    (hasRemainingKeyedCommBeta29H_of_hasRemainingUnbalancedStack h)

theorem hasNonVacuous_of_hasRemainingUnbalancedStack {fs : List Frame}
    (h : hasRemainingUnbalancedStack fs = true) : hasNonVacuousRootLambdaCopy fs = true :=
  hasNonVacuous_of_hasRemainingKeyedCommBeta29H
    (hasRemainingKeyedCommBeta29H_of_hasRemainingUnbalancedStack h)

theorem hasRootLambdaCopy_of_hasRemainingUnbalancedStack {fs : List Frame}
    (h : hasRemainingUnbalancedStack fs = true) :
    NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true :=
  hasRootLambdaCopy_of_hasRemainingKeyedCommBeta29H
    (hasRemainingKeyedCommBeta29H_of_hasRemainingUnbalancedStack h)

/-! ### 4.4 Trace Soundness, Adequacy, Confluence & Drop-In `contract_iff` Sharpening -/

private theorem rawStackRead_downgrade_nonLam [DecidableEq K] {useStack : Nat → Bool}
    {g : Net Tag} {keyFn : Nat → Tag → K} {lamId : Nat}
    (hDead : Readback.label g lamId ≠ some .lam)
    {fuel : Nat} {env : List (Nat × FanStack K)} {st : FanStack K} {e : Endpoint} :
    rawStackRead (fun m => if m = lamId then false else useStack m) g keyFn fuel env st e =
      rawStackRead useStack g keyFn fuel env st e := by
  induction fuel generalizing env st e with
  | zero => rfl
  | succ k ih =>
    rw [rawStackRead_succ, rawStackRead_succ]
    unfold stackMove
    cases hm : Readback.mate g e with
    | none => rfl
    | some ep =>
      cases ep with
      | pin _ => rfl
      | port i slot =>
        dsimp only
        cases hlab : Readback.label g i with
        | none => dsimp only; rcases slot with _ | _ | _ | _ <;> rfl
        | some tag =>
          cases tag with
          | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> rfl
          | frc | nfrcPos | nfrcNeg =>
            rcases slot with _ | s1
            · exact ih
            · rcases s1 with _ | _
              · exact ih
              · rfl
          | lam =>
            rcases slot with _ | s1
            · simp only [classify, @ih ((i, st) :: env) st (.port i 2)]
            · rcases s1 with _ | _
              · have hne : i ≠ lamId := fun eq => hDead (eq ▸ hlab)
                simp only [classify, stackPositions, hne, ↓reduceIte]
              · rfl
          | app =>
            rcases slot with _ | s1
            · rfl
            · rcases s1 with _ | s2
              · rfl
              · rcases s2 with _ | _
                · simp only [classify, @ih env st (.port i 0), @ih env st (.port i 1)]
                · rfl
          | lapp =>
            rcases slot with _ | _
            · simp only [classify, @ih env st (.port i 2), @ih env st (.port i 1)]
            · rfl
          | dupNeg =>
            by_cases h1 : slot = 1
            · subst h1; simp only [beq_self_eq_true, ↓reduceIte]; exact ih
            · by_cases h2 : slot = 2
              · subst h2; simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                exact ih
              · simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
          | dupPos =>
            by_cases h0 : slot = 0
            · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
              cases hP : lPop (keyFn i .dupPos) st with
              | none => rfl
              | some pr => exact ih
            · simp [beq_eq_false_iff_ne.mpr h0]

private theorem downgrade_list_droppable {r : RefState} {v : Term}
    (base : Nat → Bool) (xs : List Nat)
    (hDrop : ∀ x ∈ xs, Readback.label r.net x ≠ some .lam ∨ isNonSelfNestedLam r.net x = true)
    (hs : stackReadWith base r v) :
    stackReadWith (fun m => if xs.contains m then false else base m) r v := by
  induction xs generalizing base with
  | nil => simpa using hs
  | cons a tl ih =>
    have hs1 : stackReadWith (fun m => if m = a then false else base m) r v := by
      rcases hDrop a List.mem_cons_self with hDead | hNon
      · obtain ⟨fuel, hit⟩ := hs
        exact ⟨fuel, by rw [rawStackRead_downgrade_nonLam hDead]; exact hit⟩
      · exact stackRead_downgrade_nonSelfNested hNon hs
    have hs2 := ih (fun m => if m = a then false else base m)
      (fun x hx => hDrop x (List.mem_cons_of_mem _ hx)) hs1
    refine useStack_ext (fun m => ?_) hs2
    by_cases hma : m = a
    · subst hma; simp
    · simp [hma]

private theorem downgrade_filter_live_selfNested {r : RefState} {v : Term} (sc0 : List Nat)
    (hs : stackReadWith (fun m => sc0.contains m) r v) :
    stackReadWith (fun m => (sc0.filter (fun x => Readback.label r.net x == some .lam && !isNonSelfNestedLam r.net x)).contains m) r v := by
  let keep := fun x => Readback.label r.net x == some .lam && !isNonSelfNestedLam r.net x
  let dropped := sc0.filter (fun x => !keep x)
  have hDrop : ∀ x ∈ dropped, Readback.label r.net x ≠ some .lam ∨ isNonSelfNestedLam r.net x = true := by
    intro x hx
    have hK := (List.mem_filter.mp hx).2
    simp only [keep, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, Bool.not_eq_false'] at hK
    exact hK
  have hs' := downgrade_list_droppable (fun m => sc0.contains m) dropped hDrop hs
  refine useStack_ext (fun m => ?_) hs'
  cases hD : dropped.contains m with
  | true =>
    have hMem := List.mem_filter.mp (List.contains_iff_mem.mp hD)
    simp only [↓reduceIte]
    symm
    cases hF : (sc0.filter keep).contains m with
    | false => rfl
    | true =>
      have hM2 := List.mem_filter.mp (List.contains_iff_mem.mp hF)
      rw [hM2.2] at hMem; cases hMem.2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.mem_filter]
    constructor
    · intro hm
      refine ⟨hm, ?_⟩
      cases hK : keep m with
      | true => exact hK
      | false =>
        have hInD : m ∈ dropped := List.mem_filter.mpr ⟨hm, by simp [hK]⟩
        exact Bool.noConfusion ((List.contains_iff_mem.mpr hInD).symm.trans hD)
    · exact And.left

private theorem step_unbalanced_stack_mode {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} {sc0 sc' : List Nat} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hStep : stepUnbalancedStackMode sc0 r f = some sc')
    (input : stackReadWith (fun m => sc0.contains m) r v) :
    ∃ n w, Steps Term.Beta n v w ∧ stackReadWith (fun m => sc'.contains m) s w := by
  have hWf := reference_compiled_wellFormed ct pre
  have hBefore : f.before = r.net := by cases fire; rfl
  let sc := sc0.filter (fun x => Readback.label r.net x == some .lam && !isNonSelfNestedLam r.net x)
  have hLt : ∀ x ∈ sc, x < r.net.nextId := fun x hx =>
    r.net.lt_nextId_of_mem (PassiveReadNormal.label_live (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hx).2).1))
  have hDown : stackReadWith (fun m => sc.contains m) r v := downgrade_filter_live_selfNested sc0 input
  unfold stepUnbalancedStackMode at hStep
  dsimp only at hStep
  change (if _ then some sc else _) = some sc' at hStep
  split at hStep
  · next hCase1 =>
    have hScEq : sc = sc' := Option.some.inj hStep
    subst hScEq
    simp only [Bool.or_eq_true] at hCase1
    rcases hCase1 with (((((((((((((((((hOut | hVac) | hId) | hAnn) | hComm) | hIdBeta) | hEra) | hDA) | hLD) | hLA) | hLF) | hLN) | hNN) | hNA) | hNF) | hND) | hDN) | hDF)
    · have hOff : f.positiveId ∉ RootComponentProjection.names r.net := by
        unfold isOutsideRoot at hOut; rw [hBefore] at hOut
        simp only [Bool.not_eq_true'] at hOut
        exact fun hm => Bool.noConfusion ((List.contains_iff_mem.mpr hm).symm.trans hOut)
      exact ⟨0, v, .nil, step_outside_stackRead hWf fire hOff hDown⟩
    · exact ⟨0, v, .nil, step_vacuous_lambdaCopy_stackRead ct pre fire hVac hDown⟩
    · exact ⟨0, v, .nil, step_identity_lambdaCopy_stackRead ct pre fire hId hDown⟩
    · exact ⟨0, v, .nil, step_matching_annihilation_stackRead ct pre fire hAnn hDown⟩
    · exact ⟨0, v, .nil, step_comm_stackRead ct pre fire hComm hDown⟩
    · exact step_stack_identity_beta ct pre fire hIdBeta hDown
    · have hEr : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg := by
        unfold isEraserAction at hEra; simpa [Bool.or_eq_true, beq_iff_eq] using hEra
      exact ⟨0, v, .nil, step_eraser_stackRead hWf fire hEr hDown⟩
    · exact ⟨0, v, .nil, step_dupPos_app_stackRead ct pre fire (beq_iff_eq.mp hDA) hDown⟩
    · exact ⟨0, v, .nil, step_lapp_dupNeg_stackRead ct pre fire (beq_iff_eq.mp hLD) hDown⟩
    · exact ⟨0, v, .nil, step_lapp_rotate_stackRead (.inl rfl) hWf fire (beq_iff_eq.mp hLA) hDown⟩
    · exact ⟨0, v, .nil, step_lapp_rotate_stackRead (.inr (.inl rfl)) hWf fire (beq_iff_eq.mp hLF) hDown⟩
    · exact ⟨0, v, .nil, step_lapp_rotate_stackRead (.inr (.inr rfl)) hWf fire (beq_iff_eq.mp hLN) hDown⟩
    · exact ⟨0, v, .nil, step_nfrc_ann_stackRead hWf fire (beq_iff_eq.mp hNN) hDown⟩
    · exact ⟨0, v, .nil, step_nfrc_app_stackRead hWf fire (beq_iff_eq.mp hNA) hDown⟩
    · exact ⟨0, v, .nil, step_nfrc_frc_stackRead hWf fire (beq_iff_eq.mp hNF) hDown⟩
    · exact ⟨0, v, .nil, step_nfrc_dupNeg_stackRead ct pre fire (beq_iff_eq.mp hND) hDown⟩
    · exact ⟨0, v, .nil, step_dupPos_unary_stackRead ct (.inr rfl) pre fire (beq_iff_eq.mp hDN) hDown⟩
    · exact ⟨0, v, .nil, step_dupPos_unary_stackRead ct (.inl rfl) pre fire (beq_iff_eq.mp hDF) hDown⟩
  · split at hStep
    · next hLamFrc =>
      have hScEq := Option.some.inj hStep
      subst hScEq
      have hNotIn : sc.contains r.net.nextId = false := by
        cases hc : sc.contains r.net.nextId with
        | false => rfl
        | true => exact (Nat.lt_irrefl _ (hLt _ (List.contains_iff_mem.mp hc))).elim
      have hRemapEq : ∀ m, remapUseStack (fun k => sc.contains k) f.positiveId r.net.nextId m =
          (if sc.contains f.positiveId then r.net.nextId :: sc else sc).contains m := by
        intro m
        unfold remapUseStack
        cases hCp : sc.contains f.positiveId with
        | true =>
          simp only [↓reduceIte]
          by_cases hmb : m = r.net.nextId
          · subst hmb; simp [List.contains_iff_mem.mp hCp]
          · simp [hmb]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hmb : m = r.net.nextId
          · subst hmb; rw [if_pos rfl, hCp, hNotIn]
          · simp [hmb]
      rcases Bool.or_eq_true_iff.mp hLamFrc with hLN | hLF
      · exact ⟨0, v, .nil, useStack_ext hRemapEq (step_lam_nfrc_stackRead hWf fire (beq_iff_eq.mp hLN) hDown)⟩
      · exact ⟨0, v, .nil, useStack_ext hRemapEq (step_lam_frc_stackRead hWf fire (beq_iff_eq.mp hLF) hDown)⟩
    · split at hStep
      · next hLCB =>
        have hAct := beq_iff_eq.mp hLCB
        split at hStep
        · next hInP =>
          have hScEq := Option.some.inj hStep; subst hScEq
          have hSplitEq : ∀ m, splitUseStack (fun k => sc.contains k) r.net.nextId m =
              (r.net.nextId :: (r.net.nextId + 1) :: sc).contains m := by
            intro m; unfold splitUseStack
            apply Bool.eq_iff_iff.mpr
            simp only [List.contains_iff_mem, List.mem_cons]
            by_cases h1 : m = r.net.nextId
            · subst h1; simp
            · by_cases h2 : m = r.net.nextId + 1
              · subst h2; simp
              · simp [h1, h2]
          exact ⟨0, v, .nil, useStack_ext hSplitEq (step_stack_lambdaCopy ct pre fire hAct hInP hDown)⟩
        · next hNotInP =>
          split at hStep
          · next hScop =>
            have hScEq := Option.some.inj hStep; subst hScEq
            have hUp : sc.contains f.positiveId = false := Bool.eq_false_iff.mpr hNotInP
            have hUb0 : sc.contains r.net.nextId = false := by
              cases hc : sc.contains r.net.nextId with
              | false => rfl | true => exact (Nat.lt_irrefl _ (hLt _ (List.contains_iff_mem.mp hc))).elim
            have hUb1 : sc.contains (r.net.nextId + 1) = false := by
              cases hc : sc.contains (r.net.nextId + 1) with
              | false => rfl | true => exact (Nat.not_lt.mpr (Nat.le_succ _) (hLt _ (List.contains_iff_mem.mp hc))).elim
            exact ⟨0, v, .nil, step_scopedKey_lambdaCopy_stackRead ct pre fire hScop hUp hUb0 hUb1 hDown⟩
          · split at hStep
            · next hBalOrDelta =>
              have hScEq := Option.some.inj hStep; subst hScEq
              have hUp1 : stackReadWith (fun m => (f.positiveId :: sc).contains m) r v := by
                have hU : stackReadWith (fun m => if m = f.positiveId then true else sc.contains m) r v := by
                  rcases Bool.or_eq_true_iff.mp hBalOrDelta with hBal | hDeltaBal
                  · exact stackRead_upgrade_balanced hBal hDown
                  · exact stackRead_upgrade_delta_balanced hDeltaBal hDown
                refine useStack_ext (fun m => ?_) hU
                by_cases hmp : m = f.positiveId
                · subst hmp; simp
                · simp [hmp]
              have hInP1 : (f.positiveId :: sc).contains f.positiveId = true := by simp
              have hSplitEq : ∀ m, splitUseStack (fun k => (f.positiveId :: sc).contains k) r.net.nextId m =
                  (r.net.nextId :: (r.net.nextId + 1) :: f.positiveId :: sc).contains m := by
                intro m; unfold splitUseStack
                apply Bool.eq_iff_iff.mpr
                simp only [List.contains_iff_mem, List.mem_cons]
                by_cases h1 : m = r.net.nextId
                · subst h1; simp
                · by_cases h2 : m = r.net.nextId + 1
                  · subst h2; simp
                  · simp [h1, h2]
              exact ⟨0, v, .nil, useStack_ext hSplitEq (step_stack_lambdaCopy ct pre fire hAct hInP1 hUp1)⟩
            · cases hStep
      · split at hStep
        · next h29 =>
          have hScEq := Option.some.inj hStep; subst hScEq
          obtain ⟨hEmpB, hSB⟩ := Bool.and_eq_true_iff.mp h29
          have hEmp : sc = [] := List.isEmpty_iff.mp hEmpB
          have hDownF : stackReadWith (fun _ => false) r v := by
            refine useStack_ext (fun m => ?_) hDown
            simp [hEmp]
          obtain ⟨c, w, hB, hPost⟩ := step_stack_beta_29H ct pre fire hSB hDownF
          exact ⟨c, w, hB, useStack_ext (fun _ => rfl) hPost⟩
        · cases h31 : checkStackSelfNestedBeta r sc f with
          | some sc'' =>
            rw [h31] at hStep
            cases Option.some.inj hStep
            exact step_stack_self_nested_beta ct pre fire h31 hDown
          | none =>
            rw [h31] at hStep
            exact step_stack_unbalanced_self_nested_beta ct pre fire hStep hDown

private theorem step_unbalanced_covered_state {A : Placement} {t v : Term} {o : Oracle} {k : Nat}
    {r mid : RefState} {f : Frame} {inStack inStack' : Bool} {sc sc' : List Nat}
    (ct : t.Closed)
    (pre : Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f mid)
    (hStep : stepUnbalancedCoveredState inStack sc r.past f = some (inStack', sc'))
    (input : if inStack then stackReadWith (fun m => sc.contains m) r v else DemandTransparentRead.ReadsRoot r.net v) :
    ∃ n u, Steps Term.Beta n v u ∧
      (if inStack' then stackReadWith (fun m => sc'.contains m) mid u else DemandTransparentRead.ReadsRoot mid.net u) := by
  have hWf := reference_compiled_wellFormed ct pre
  have hBefore : f.before = r.net := by cases fire; rfl
  have hRefEq : ({ net := f.before, past := r.past } : RefState) = r := by
    cases r; cases hBefore; rfl
  unfold stepUnbalancedCoveredState at hStep
  dsimp only at hStep
  rw [hRefEq] at hStep
  cases hSN : (inStack && !noRootDupPos f.before) with
  | false =>
    simp only [hSN, Bool.not_false, ↓reduceIte] at hStep
    have hRR : DemandTransparentRead.ReadsRoot r.net v := by
      cases inStack with
      | false => exact input
      | true =>
        have hNoDP : noRootDupPos r.net = true := by
          rw [← hBefore]
          simp only [Bool.true_and, Bool.not_eq_false'] at hSN
          exact hSN
        exact stackRead_to_readsRoot_of_noDupPos hWf hNoDP (stackRead_of_stackReadWith input)
    cases hVac : acceptsFrameVacuous f with
    | true =>
      simp only [hVac, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      unfold acceptsFrameVacuous at hVac
      rcases Bool.or_eq_true_iff.mp hVac with hUp | hVacLC
      · exact NativeNoRootLambdaCopyCoverage.step_accepted hWf fire hUp hRR
      · exact ⟨0, v, .nil, step_vacuous_lambdaCopy_readsRoot ct pre fire hVacLC hRR⟩
    | false =>
      simp only [hVac, Bool.false_eq_true, ↓reduceIte] at hStep
      have hSR0 : stackReadWith (fun _ => false) r v := by
        obtain ⟨fuel, hit⟩ := readsRoot_implies_keyedRead hRR
        exact ⟨fuel, rawStackRead_of_rawRead hit⟩
      cases hNL : (isIdentityLambdaCopy f || isScopedKeyLambdaCopy r f) with
      | true =>
        simp only [hNL, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        refine ⟨0, v, .nil, ?_⟩
        rcases Bool.or_eq_true_iff.mp hNL with hId | hScop
        · exact useStack_ext (fun _ => rfl) (step_identity_lambdaCopy_stackRead ct pre fire hId hSR0)
        · exact useStack_ext (fun _ => rfl) (step_scopedKey_lambdaCopy_stackRead ct pre fire hScop rfl rfl rfl hSR0)
      | false =>
        simp only [hNL, Bool.false_eq_true, ↓reduceIte] at hStep
        cases hBal : (f.action == lambdaCopy && (isStackBalancedLamAway r f.positiveId none || isDeltaBalancedLam r f.positiveId)) with
        | false => simp [hBal] at hStep
        | true =>
          simp only [hBal, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
          rcases hStep with ⟨rfl, rfl⟩
          obtain ⟨hLCB, hBalOrDelta⟩ := Bool.and_eq_true_iff.mp hBal
          have hAct := beq_iff_eq.mp hLCB
          have hUp1 : stackReadWith (fun m => ([f.positiveId] : List Nat).contains m) r v := by
            have hU : stackReadWith (fun m => if m = f.positiveId then true else false) r v := by
              rcases Bool.or_eq_true_iff.mp hBalOrDelta with hBalP | hDeltaP
              · exact stackRead_upgrade_balanced hBalP hSR0
              · exact stackRead_upgrade_delta_balanced hDeltaP hSR0
            refine useStack_ext (fun m => ?_) hU
            by_cases hmp : m = f.positiveId <;> simp [hmp]
          have hMidSplit := step_stack_lambdaCopy ct pre fire hAct (by simp) hUp1
          have hSplitEq : ∀ m, splitUseStack (fun k => ([f.positiveId] : List Nat).contains k) r.net.nextId m =
              ([r.net.nextId, r.net.nextId + 1, f.positiveId] : List Nat).contains m := by
            intro m; unfold splitUseStack
            apply Bool.eq_iff_iff.mpr
            simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
            by_cases h1 : m = r.net.nextId
            · subst h1; simp
            · by_cases h2 : m = r.net.nextId + 1
              · subst h2; simp
              · simp [h1, h2]
          rw [hBefore]
          exact ⟨0, v, .nil, useStack_ext hSplitEq hMidSplit⟩
  | true =>
    simp only [hSN, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
    have hInS : inStack = true := (Bool.and_eq_true_iff.mp hSN).1
    subst hInS
    cases hSM : stepUnbalancedStackMode sc r f with
    | none => simp [hSM] at hStep
    | some sc'' =>
      simp only [hSM, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      exact step_unbalanced_stack_mode ct pre fire hSM input

private theorem trace_coveredUnbalancedStackAux {A : Placement} {t v : Term} {o : Oracle}
    (ct : t.Closed) (inStack : Bool) (sc : List Nat) {k : Nat} {fs : List Frame} {r z : RefState}
    (pre : Steps (RefStep o) k (refInit A t) r)
    (run : Trace (RefFire o) fs r z)
    (ok : coveredUnbalancedStackAux inStack sc r.past fs = true)
    (input : if inStack then stackReadWith (fun m => sc.contains m) r v else DemandTransparentRead.ReadsRoot r.net v) :
    ∃ n w, Steps Term.Beta n v w ∧ stackRead z w := by
  induction run generalizing inStack sc k v with
  | nil =>
    cases inStack with
    | false => exact ⟨0, v, .nil, stackRead_of_stackReadWith (readsRoot_implies_stackRead input)⟩
    | true => exact ⟨0, v, .nil, stackRead_of_stackReadWith input⟩
  | @cons r f mid fs z fire rest ih =>
    have preMid : Steps (RefStep o) (k + 1) (refInit A t) mid := pre.snoc ⟨f, fire⟩
    have hPast : mid.past = f :: r.past := by cases fire; rfl
    change (match stepUnbalancedCoveredState inStack sc r.past f with
      | some (inStack', sc') => coveredUnbalancedStackAux inStack' sc' (f :: r.past) fs
      | none => false) = true at ok
    cases hCS : stepUnbalancedCoveredState inStack sc r.past f with
    | none => simp [hCS] at ok
    | some pair =>
      rcases pair with ⟨inStack', sc'⟩
      simp only [hCS] at ok
      obtain ⟨n, u, hBeta, hMid⟩ := step_unbalanced_covered_state ct pre fire hCS input
      obtain ⟨m, w, hBeta2, hEnd⟩ := ih inStack' sc' preMid (hPast ▸ ok) hMid
      exact ⟨n + m, w, NativeResidualBeta.append_steps hBeta hBeta2, hEnd⟩

/-- **Finite-Prefix Adequacy for Unbalanced Stack-Delta Traces (`finite_prefix_unbalancedStack`)**:
    Every compiled trace with `coveredUnbalancedStack fs = true` reconstructs an actual source
    `Term.Reduces` path, yields `stackRead z w`, and uniquely determines the public reading! -/
theorem finite_prefix_unbalancedStack {A : Placement} {t : Term} {o : Oracle} {fs : List Frame}
    {z : RefState} (ct : t.Closed) (run : Trace (RefFire o) fs (refInit A t) z)
    (ok : coveredUnbalancedStack fs = true) :
    ∃ w, t.Reduces w ∧ stackRead z w ∧
      ∀ v, reading.denotes (retained z) v ↔ v = w := by
  have initRead : DemandTransparentRead.ReadsRoot (refInit A t).net t :=
    ⟨_, DemandTransparentRead.compile_at_bound A ct⟩
  obtain ⟨_, w, steps, seen⟩ :=
    trace_coveredUnbalancedStackAux ct false [] .nil run ok initRead
  have out : reading.denotes (retained z) w :=
    stackRead_reachable ct run.steps seen
  exact ⟨w, NativeResidualBeta.reduces steps, seen,
    fun _ => ⟨fun h => reading.unique h out, fun eq => eq ▸ out⟩⟩

/-- **Whole-Net Halt Adequacy (`halt_unbalancedStack`)**:
    Every whole-net halt with `coveredUnbalancedStack fs = true` yields the unique source β-normal
    form via `stackRead` AND unconditionally satisfies `projects t (retained z)` — discharging
    BOTH ordinary `O2` halts AND `.dupPos`-carrying `O3` (`remainingScopes`) halts! -/
theorem halt_unbalancedStack {D : Reports} {A : Placement} {t : Term} {fs : List Frame}
    {z : RefState} (ct : t.Closed) (done_ : Halt D A t fs z)
    (ok : coveredUnbalancedStack fs = true) :
    ∃ w, stackRead z w ∧ t.NormalFormOf w ∧ projects t (retained z) := by
  obtain ⟨o, run⟩ := FiniteNativeReplay.fixed done_.1
  obtain ⟨w, red, hs, obs⟩ := finite_prefix_unbalancedStack ct run ok
  have stop := (ref_terminal_iff o z).mpr done_.2
  have hNorm : w.normal = true := stackRead_terminal_normal ct run.steps stop hs
  have nf : t.NormalFormOf w := ⟨red, hNorm⟩
  have hProj : projects t (retained z) :=
    (ScopedReferenceReading.projects_iff ct).mpr ⟨w, (obs w).mpr rfl, nf⟩
  exact ⟨w, hs, nf, hProj⟩

/-- **Confluence of Covered Unbalanced-Stack Readings (`reads_join_unbalancedStack`)**. -/
theorem reads_join_unbalancedStack {A B : Placement} {t v w : Term} {o q : Oracle}
    {fs gs : List Frame} {r s : RefState} (ct : t.Closed)
    (left : Trace (RefFire o) fs (refInit A t) r)
    (right : Trace (RefFire q) gs (refInit B t) s)
    (lhs : coveredUnbalancedStack fs = true) (rhs : coveredUnbalancedStack gs = true)
    (first : reading.denotes (retained r) v) (second : reading.denotes (retained s) w) :
    ∃ z, v.Reduces z ∧ w.Reduces z := by
  obtain ⟨_, red, _, obs⟩ := finite_prefix_unbalancedStack ct left lhs
  obtain ⟨_, other, _, view⟩ := finite_prefix_unbalancedStack ct right rhs
  exact ((obs _).mp first ▸ (view _).mp second ▸ red.confluent other)

/-- **Whole-Net Halt Agreement Across Placements, Schedules & Oracles (`halts_agree_unbalancedStack`)**. -/
theorem halts_agree_unbalancedStack {D E : Reports} {A B : Placement} {t : Term}
    {fs gs : List Frame} {r s : RefState} (ct : t.Closed)
    (left : Halt D A t fs r) (right : Halt E B t gs s)
    (lhs : coveredUnbalancedStack fs = true) (rhs : coveredUnbalancedStack gs = true) :
    ∃ v, t.NormalFormOf v ∧ (∀ a, reading.denotes (retained r) a ↔ a = v) ∧
      (∀ a, reading.denotes (retained s) a ↔ a = v) := by
  obtain ⟨v, _, nf, pl⟩ := halt_unbalancedStack ct left lhs
  obtain ⟨w, _, other, pr⟩ := halt_unbalancedStack ct right rhs
  obtain ⟨a, readA, na⟩ := (ScopedReferenceReading.projects_iff ct).mp pl
  obtain ⟨b, readB, nb⟩ := (ScopedReferenceReading.projects_iff ct).mp pr
  have eqA := na.unique nf
  have eqB := nb.unique nf
  subst a; subst b
  exact ⟨v, nf, fun _ => ⟨fun h => reading.unique h readA, fun eq => eq ▸ readA⟩,
    fun _ => ⟨fun h => reading.unique h readB, fun eq => eq ▸ readB⟩⟩

/-- **DROP-IN STRICT SHARPENING OF UPSTREAM `NativeNoRootLambdaCopyCoverage.contract_iff` AND
    TRACK 31H'S `contract_iff_stack_indexed_sharpening` (`contract_iff_unbalanced_stack_sharpening`)**:
    Eliminates ALL traces covered by `coveredUnbalancedStack` — strictly subsuming Track 31H's
    `coveredStackIndexed31H` AND adding symbolic `(popped, pushed)` `StackDelta` unbalanced
    pop-across-binder self-nested β-steps (`noPopB = false` / `noPopS = false`), already-self-nested
    ambient `Γ` separation (`checkGammaSep` + `deltaComp`), and delta-balanced dynamic scope upgrades
    (`isDeltaBalancedLam`) — from BOTH Obligation (b) (`O2`) AND Obligation (c) (`O3`), leaving
    ONLY `hasRemainingUnbalancedStack fs = true`! -/
theorem contract_iff_unbalanced_stack_sharpening (D : Reports) :
    Contract D (reading.observe retained) ↔
      LampingReportAgreement.StableBindings (reader D) ReachableSourceReference.closedInputs ∧
      (∀ {A t fs r v}, t.Closed → Halt D A t fs r → hasRemainingUnbalancedStack fs = true →
        ReadsRoot r.net v → Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {A t fs r}, t.Closed → Halt D A t fs r → hasRemainingUnbalancedStack fs = true →
        (¬ ∃ v, ReadsRoot r.net v) → remainingScopes t r) ∧
      (∀ {t u}, t.Closed → ¬ t.Affine → ¬ LampingCommCriterion.Covered t → t.nextBeta = some u →
        frontier (reader D) u → frontier (reader D) t) := by
  rw [NativeNoRootLambdaCopyCoverage.contract_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨ordinary, scopes, expand⟩
    exact ⟨fun ct hd hrem raw => ordinary ct hd (hasRootLambdaCopy_of_hasRemainingUnbalancedStack hrem) raw,
           fun ct hd hrem miss => scopes ct hd (hasRootLambdaCopy_of_hasRemainingUnbalancedStack hrem) miss,
           expand⟩
  · rintro ⟨ordinary, scopes, expand⟩
    refine ⟨?_, ?_, expand⟩
    · intro A t fs r v ct hd _ raw
      cases test : coveredUnbalancedStack fs with
      | false =>
        have hrem : hasRemainingUnbalancedStack fs = true := by simp [hasRemainingUnbalancedStack, test]
        exact ordinary ct hd hrem raw
      | true =>
        obtain ⟨_, _, _, proj⟩ := halt_unbalancedStack ct hd test
        obtain ⟨o, run⟩ := FiniteNativeReplay.fixed hd.1
        exact (NativePrefixPublicRead.ordinary_halt_iff_conversion ct run.steps
          ((ref_terminal_iff o _).mpr hd.2) raw).mp proj
    · intro A t fs r ct hd _ miss
      cases test : coveredUnbalancedStack fs with
      | false =>
        have hrem : hasRemainingUnbalancedStack fs = true := by simp [hasRemainingUnbalancedStack, test]
        exact scopes ct hd hrem miss
      | true =>
        obtain ⟨_, _, _, proj⟩ := halt_unbalancedStack ct hd test
        obtain ⟨o, run⟩ := FiniteNativeReplay.fixed hd.1
        exact (NativeReferenceCoverage.remainingScopes_iff ct run.steps).mpr
          ((NativeReferenceObligations.scopedResult_iff ct).mpr proj)

end Part4UnbalancedCoverage


/-! ============================================================================
    PART 3.9 — Parallel Self-Nested Argument β-Development (`argAway = false`):
               `checkStackArgSelfNestedBeta`, `stack_parallel_self_nested_beta_develop`,
               `step_stack_arg_self_nested_beta`
    ============================================================================ -/

section Part39ArgSelfNestedBeta

/-- Symbolic `StackDelta` ambient-lambda reachability step that propagates through seam 1
    (`(.port p 1) → (.port n 1)`) and seam 2 (`(.port n 2) → (.port p 2), (.port n 1)`),
    preserving `DeltaGammaInv` across arbitrary parallel self-nested argument β-developments! -/
def lamReachStepDeltaArg (r : RefState) (p n : Nat)
    (st : Endpoint × StackDelta (Option ForkKey)) :
    List (Endpoint × StackDelta (Option ForkKey)) :=
  let (e, d) := st
  match Readback.mate r.net e with
  | some (.port i s) =>
    if i == p then
      if s == 1 then [(.port n 1, d)] else []
    else if i == n then
      if s == 2 then [(.port p 2, d), (.port n 1, d)] else []
    else match Readback.label r.net i with
    | some .lam => if s == 0 then [(.port i 2, d)] else []
    | some .app => if s == 2 then [(.port i 0, d), (.port i 1, d)] else []
    | some .lapp => if s == 0 then [(.port i 2, d), (.port i 1, d)] else []
    | some .frc | some .nfrcPos | some .nfrcNeg =>
      if s == 0 then [(.port i 1, d)] else if s == 1 then [(.port i 0, d)] else []
    | some .dupNeg =>
      if s == 1 then [(.port i 0, dPush (labelKey r i .dupNeg) false d)]
      else if s == 2 then [(.port i 0, dPush (labelKey r i .dupNeg) true d)]
      else []
    | some .dupPos =>
      if s == 0 then
        let k := labelKey r i .dupPos
        match dPopLocal k d with
        | some (b, d') => [(.port i (if b then 2 else 1), d')]
        | none => [(.port i 1, dPopAmb k false d), (.port i 2, dPopAmb k true d)]
      else []
    | _ => []
  | _ => []

/-- Executable `StackDelta` ambient-`Γ` separation check for parallel self-nested argument β. -/
def checkGammaSepArg (r : RefState) (lamId p n : Nat) (bannedKeys : List (Option ForkKey))
    (substSites : List (StackDelta (Option ForkKey))) (lsA : FanStack (Option ForkKey)) : Bool :=
  let stS := expandWorklist (lamReachStepDeltaArg r p n) 128 64 [(.port lamId 2, [])] [(.port lamId 2, [])]
  let closed := stS.contains (.port lamId 2, []) &&
    stS.all fun s => (lamReachStepDeltaArg r p n s).all (stS.contains ·)
  let hitsN := stS.filterMap fun (e, d) =>
    match Readback.mate r.net e with
    | some (.port i 2) => if i == n then some d else none
    | _ => none
  closed && hitsN.all fun dG =>
    deltaDisjointOff bannedKeys [] dG lsA &&
    substSites.all fun dS =>
      match deltaComp dG dS with
      | none => true
      | some dGS => deltaDisjointOff bannedKeys [] dGS lsA

/-- **Executable Parallel Self-Nested Argument β Checker (`checkStackArgSelfNestedBeta`)**:
    Strictly generalizes Track 32G's `checkStackUnbalancedBeta` to allow `arg` ITSELF to reach
    the contracting active redex `(.port n 2)` (`argAway = false`) under a distinct fan stack,
    simultaneously developing the redex across BOTH `body` AND arbitrarily nested occurrences
    inside `arg`! -/
def checkStackArgSelfNestedBeta (r : RefState) (scopedLams : List Nat) (f : Frame) : Option (List Nat) :=
  if f.action == beta && !isIdentityBeta f then
    let g := r.net
    let p := f.positiveId
    let n := f.negativeId
    let pairA := expandBetaArgFast r p n 128 64 [(.port n 1, [])] [(.port n 1, [])] []
    let argS := pairA.1
    let argExp := pairA.2
    let bodyS := expandWorklist (betaBodyStepDelta r p n) 128 64 [(.port p 2, [])] [(.port p 2, [])]
    let argClosed := argS.contains (.port n 1, []) && argS.all fun s =>
      let (kids, ks) := betaArgStep r p n s
      kids.all (argS.contains ·) && ks.all (argExp.contains ·)
    let bodyClosed := bodyS.contains (.port p 2, []) && bodyS.all fun s =>
      (betaBodyStepDelta r p n s).all (bodyS.contains ·)
    let argHeadAway :=
      match Readback.mate g (.port n 1) with
      | some (.port i _) => i != p && i != n
      | _ => true
    let argAwayOrRedex := argS.all fun (e, _) =>
      match Readback.mate g e with
      | some (.port i s) => (i == n && s == 2) || (i != p && i != n)
      | _ => true
    let argRedexHits := argS.filterMap fun (e, ls) =>
      match Readback.mate g e with
      | some (.port i 2) => if i == n then some ls else none
      | _ => none
    let bodyExp := bodyS.flatMap fun (e, d) =>
      match Readback.mate g e with
      | some (.port i 0) =>
        if i != p && i != n && Readback.label g i == some .dupPos then
          let k := labelKey r i .dupPos
          match dPopLocal k d with
          | none => [k]
          | some _ => []
        else []
      | _ => []
    let allExp := cond argRedexHits.isEmpty argExp (argExp ++ bodyExp)
    let cycleMod :=
      cond argRedexHits.isEmpty []
        ((argRedexHits.flatMap fun ls => ls.map Prod.fst) ++
         (bodyS.flatMap fun (_, d) => d.map Prod.fst))
    let bannedKeys := allExp ++ cycleMod
    let bodyAway := bodyS.all fun (e, d) =>
      match Readback.mate g e with
      | some (.port i s) =>
        if i == p && s == 1 then allExp.all (fun k => (dGet d k).1 == (dGet d k).2)
        else i != p && i != n
      | _ => true
    let substSites := bodyS.filterMap fun (e, d) =>
      match Readback.mate g e with | some (.port i 1) => if i == p then some d else none | _ => none
    let argBinders := argS.filterMap fun (e, lsA) =>
      match Readback.mate g e with
      | some (.port i 1) => if Readback.label g i == some .lam then some (i, lsA) else none
      | _ => none
    let bodyBinders :=
      cond argRedexHits.isEmpty [] <|
        bodyS.filterMap fun (e, _) =>
          match Readback.mate g e with
          | some (.port i 1) =>
            if i != p && Readback.label g i == some .lam then some (i, ([] : FanStack (Option ForkKey))) else none
          | _ => none
    let allSubBinders := argBinders ++ bodyBinders
    let bodyLams := bodyS.filterMap fun (e, dB) =>
      match Readback.mate g e with
      | some (.port i 0) => if Readback.label g i == some .lam then some (i, dB) else none
      | _ => none
    let overlap := dedupNat (bodyLams.filterMap fun (i, _) =>
      if allSubBinders.any (fun (j, _) => j == i) then some i else none)
    let scoped' := dedupNat (scopedLams ++ overlap)
    let overlapOk := overlap.all fun i =>
      (scopedLams.contains i || isDeltaBalancedLam r i) &&
      (bodyLams.all fun (j, dB) =>
        if j == i then
          substSites.all fun dS =>
            allSubBinders.all fun (k, lsA) =>
              if k == i then deltaDisjointOff bannedKeys dB dS lsA else true
        else true)
    let scopedArgOk := allSubBinders.all fun (i, lsA) =>
      if scoped'.contains i then
        substSites.all deltaIsIdentity || checkGammaSepArg r i p n bannedKeys substSites lsA
      else true
    if argClosed && bodyClosed && argHeadAway && argAwayOrRedex && bodyAway && overlapOk && scopedArgOk then
      some (scoped'.filter (· != p))
    else none
  else none

private structure OffShiftLocalRel [DecidableEq K] (Exp : K → Prop)
    (stApp stSubst : FanStack K) (l₁ l₂ : List (Nat × FanStack K)) : Prop where
  len_eq : l₁.length = l₂.length
  entry_rel : ∀ (q : Nat) (hq1 : q < l₁.length) (hq2 : q < l₂.length),
    let p₁ := l₁[q]'hq1
    let p₂ := l₂[q]'hq2
    p₁.1 = p₂.1 ∧
    (∀ k, Exp k → lGet p₁.2 k = lGet p₂.2 k) ∧
    (∀ k, ¬ Exp k → ∃ pref, lGet p₁.2 k = pref ++ lGet stApp k ∧ lGet p₂.2 k = pref ++ lGet stSubst k)

private theorem offShiftLocalRel_nil [DecidableEq K] (Exp : K → Prop) (stApp stSubst : FanStack K) :
    OffShiftLocalRel Exp stApp stSubst [] [] :=
  ⟨rfl, fun _ h => nomatch h⟩

private theorem offShiftLocalRel_cons [DecidableEq K] {Exp : K → Prop}
    {stApp stSubst st₁ st₂ : FanStack K} {l₁ l₂ : List (Nat × FanStack K)} {i : Nat}
    (hRel : OffShiftLocalRel Exp stApp stSubst l₁ l₂)
    (hExpAgree : ∀ k, Exp k → lGet st₂ k = lGet st₁ k)
    (hOffShift : ∀ k, ¬ Exp k → ∃ pref, lGet st₁ k = pref ++ lGet stApp k ∧ lGet st₂ k = pref ++ lGet stSubst k) :
    OffShiftLocalRel Exp stApp stSubst ((i, st₁) :: l₁) ((i, st₂) :: l₂) := by
  refine ⟨by simp [hRel.len_eq], fun q hq1 hq2 => ?_⟩
  cases q with
  | zero =>
    refine ⟨rfl, fun k hk => (hExpAgree k hk).symm, fun k hk => hOffShift k hk⟩
  | succ q' =>
    exact hRel.entry_rel q' (Nat.lt_of_succ_lt_succ hq1) (Nat.lt_of_succ_lt_succ hq2)

private theorem stackEq_offShift_iff [DecidableEq K] {Exp : K → Prop}
    {stApp stSubst st₁ st₂ xst₁ xst₂ : FanStack K}
    (hOn : ∀ k, Exp k → lGet xst₁ k = lGet xst₂ k)
    (hOff : ∀ k, ¬ Exp k → ∃ pref, lGet xst₁ k = pref ++ lGet stApp k ∧ lGet xst₂ k = pref ++ lGet stSubst k)
    (hCurOn : ∀ k, Exp k → lGet st₂ k = lGet st₁ k)
    (hCurOff : ∀ k, ¬ Exp k → ∃ pref, lGet st₁ k = pref ++ lGet stApp k ∧ lGet st₂ k = pref ++ lGet stSubst k) :
    stackEq xst₁ st₁ = true ↔ stackEq xst₂ st₂ = true := by
  rw [stackEq_iff, stackEq_iff]
  constructor <;> intro hall k
  · have hk := hall k
    by_cases hE : Exp k
    · rw [← hOn k hE, hCurOn k hE]; exact hk
    · obtain ⟨pX, hx1, hx2⟩ := hOff k hE
      obtain ⟨pC, hc1, hc2⟩ := hCurOff k hE
      rw [hx1, hc1] at hk
      have hP : pX = pC := List.append_cancel_right hk
      rw [hx2, hc2, hP]
  · have hk := hall k
    by_cases hE : Exp k
    · rw [hOn k hE, ← hCurOn k hE]; exact hk
    · obtain ⟨pX, hx1, hx2⟩ := hOff k hE
      obtain ⟨pC, hc1, hc2⟩ := hCurOff k hE
      rw [hx2, hc2] at hk
      have hP : pX = pC := List.append_cancel_right hk
      rw [hx1, hc1, hP]

private theorem stackPositions_weaken_offShift [DecidableEq K]
    (useStack : Nat → Bool) {Exp : K → Prop}
    {stApp stSubst st₁ st₂ : FanStack K}
    {locals'₁ locals'₂ locals Γ : List (Nat × FanStack K)} {i idx : Nat}
    (hRel : OffShiftLocalRel Exp stApp stSubst locals'₁ locals'₂)
    (hExpAgree : ∀ k, Exp k → lGet st₂ k = lGet st₁ k)
    (hOffShift : ∀ k, ¬ Exp k → ∃ pref, lGet st₁ k = pref ++ lGet stApp k ∧ lGet st₂ k = pref ++ lGet stSubst k)
    (hLocalsAvoid : ∀ xst, (i, xst) ∈ locals →
      useStack i = true ∧ ∃ k, ¬ Exp k ∧ lGet xst k ≠ lGet st₂ k)
    (hGammaOk : useStack i = true →
      stackEq stSubst stApp = true ∨
      ∀ xst, (i, xst) ∈ Γ →
        (∃ k, ¬ Exp k ∧ lGet xst k ≠ lGet st₁ k) ∧
        (∃ k, ¬ Exp k ∧ lGet xst k ≠ lGet st₂ k))
    (hpos : stackPositions useStack (locals'₁ ++ Γ) i st₁ = [idx]) :
    stackPositions useStack (locals'₂ ++ locals ++ Γ) i st₂ =
      [shiftAbove locals'₁.length locals.length idx] := by
  have hGammaStEq : useStack i = true → stackEq stSubst stApp = true → stackEq st₂ st₁ = true := by
    intro _ hSA
    rw [stackEq_iff]; intro k
    by_cases hE : Exp k
    · exact hExpAgree k hE
    · obtain ⟨pref, h1, h2⟩ := hOffShift k hE
      rw [h2, h1, (stackEq_iff _ _).mp hSA k]
  obtain ⟨xst0, hAt0, hSt0⟩ := mem_stackPositions.mp (by rw [hpos]; exact List.mem_cons_self)
  have hMemNew : shiftAbove locals'₁.length locals.length idx ∈ stackPositions useStack (locals'₂ ++ locals ++ Γ) i st₂ := by
    unfold shiftAbove
    by_cases hlt : idx < locals'₁.length
    · have hlt2 : idx < locals'₂.length := hRel.len_eq ▸ hlt
      simp only [hlt, ↓reduceIte]
      rw [List.getElem?_append_left hlt] at hAt0
      have hEntry := hRel.entry_rel idx hlt hlt2
      have hAt1 : locals'₁[idx]'hlt = (i, xst0) := (List.getElem?_eq_some_iff.mp hAt0).2
      have hFst2 : (locals'₂[idx]'hlt2).1 = i := by rw [← hEntry.1, hAt1]
      have hAt2 : (locals'₂ ++ locals ++ Γ)[idx]? = some (i, (locals'₂[idx]'hlt2).2) := by
        rw [List.append_assoc, List.getElem?_append_left hlt2, List.getElem?_eq_getElem hlt2]
        congr 1; exact Prod.ext hFst2 rfl
      refine mem_stackPositions.mpr ⟨(locals'₂[idx]'hlt2).2, hAt2, fun hu => ?_⟩
      have hOn : ∀ k, Exp k → lGet xst0 k = lGet (locals'₂[idx]'hlt2).2 k := by
        intro k hk; have := hEntry.2.1 k hk; rwa [hAt1] at this
      have hOff : ∀ k, ¬ Exp k → ∃ pref, lGet xst0 k = pref ++ lGet stApp k ∧
          lGet (locals'₂[idx]'hlt2).2 k = pref ++ lGet stSubst k := by
        intro k hk; have := hEntry.2.2 k hk; rwa [hAt1] at this
      exact (stackEq_offShift_iff hOn hOff hExpAgree hOffShift).mp (hSt0 hu)
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_append_right (by omega)] at hAt0
      have hAt2 : (locals'₂ ++ locals ++ Γ)[locals.length + idx]? = some (i, xst0) := by
        have hLen := hRel.len_eq
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        rw [List.getElem?_append_right (by omega)]
        have hSub : locals.length + idx - locals'₂.length - locals.length = idx - locals'₁.length := by omega
        rw [hSub]; exact hAt0
      refine mem_stackPositions.mpr ⟨xst0, hAt2, fun hu => ?_⟩
      rcases hGammaOk hu with hSA | hSep
      · exact stackEq_trans (hSt0 hu) (stackEq_symm (hGammaStEq hu hSA))
      · obtain ⟨⟨k, _, hNe⟩, _⟩ := hSep xst0 (List.mem_of_getElem? hAt0)
        exact (hNe ((stackEq_iff _ _).mp (hSt0 hu) k)).elim
  refine UniqueSourceUse.only_one (stackPositions_nodup useStack (locals'₂ ++ locals ++ Γ) i st₂) hMemNew ?_
  intro j hj
  obtain ⟨xstJ, hAtJ, hStJ⟩ := mem_stackPositions.mp hj
  rw [List.append_assoc] at hAtJ
  by_cases hj1 : j < locals'₂.length
  · have hj1' : j < locals'₁.length := hRel.len_eq.symm ▸ hj1
    rw [List.getElem?_append_left hj1] at hAtJ
    have hEntry := hRel.entry_rel j hj1' hj1
    have hAt2 : locals'₂[j]'hj1 = (i, xstJ) := (List.getElem?_eq_some_iff.mp hAtJ).2
    have hFst1 : (locals'₁[j]'hj1').1 = i := by rw [hEntry.1, hAt2]
    have hAtOld : (locals'₁ ++ Γ)[j]? = some (i, (locals'₁[j]'hj1').2) := by
      rw [List.getElem?_append_left hj1', List.getElem?_eq_getElem hj1']
      congr 1; exact Prod.ext hFst1 rfl
    have hMemOld : j ∈ stackPositions useStack (locals'₁ ++ Γ) i st₁ := by
      refine mem_stackPositions.mpr ⟨(locals'₁[j]'hj1').2, hAtOld, fun hu => ?_⟩
      have hOn : ∀ k, Exp k → lGet (locals'₁[j]'hj1').2 k = lGet xstJ k := by
        intro k hk; have := hEntry.2.1 k hk; rwa [hAt2] at this
      have hOff : ∀ k, ¬ Exp k → ∃ pref, lGet (locals'₁[j]'hj1').2 k = pref ++ lGet stApp k ∧
          lGet xstJ k = pref ++ lGet stSubst k := by
        intro k hk; have := hEntry.2.2 k hk; rwa [hAt2] at this
      exact (stackEq_offShift_iff hOn hOff hExpAgree hOffShift).mpr (hStJ hu)
    rw [hpos, List.mem_singleton] at hMemOld
    subst hMemOld; simp [shiftAbove, hj1']
  · rw [List.getElem?_append_right (by omega)] at hAtJ
    by_cases hj2 : j - locals'₂.length < locals.length
    · rw [List.getElem?_append_left hj2] at hAtJ
      obtain ⟨hu, k, _, hNe⟩ := hLocalsAvoid xstJ (List.mem_of_getElem? hAtJ)
      exact (hNe ((stackEq_iff _ _).mp (hStJ hu) k)).elim
    · rw [List.getElem?_append_right (by omega)] at hAtJ
      have hAtOld : (locals'₁ ++ Γ)[j - locals.length]? = some (i, xstJ) := by
        rw [List.getElem?_append_right (by have := hRel.len_eq; omega)]
        have hSub : j - locals.length - locals'₁.length = j - locals'₂.length - locals.length := by
          have := hRel.len_eq; omega
        rw [hSub]; exact hAtJ
      have hMemOld : j - locals.length ∈ stackPositions useStack (locals'₁ ++ Γ) i st₁ := by
        refine mem_stackPositions.mpr ⟨xstJ, hAtOld, fun hu => ?_⟩
        rcases hGammaOk hu with hSA | hSep
        · exact stackEq_trans (hStJ hu) (hGammaStEq hu hSA)
        · obtain ⟨_, ⟨k, _, hNe⟩⟩ := hSep xstJ (List.mem_of_getElem? hAtJ)
          exact (hNe ((stackEq_iff _ _).mp (hStJ hu) k)).elim
      rw [hpos, List.mem_singleton] at hMemOld
      have hNlt : ¬ (idx < locals'₁.length) := by have := hRel.len_eq; omega
      simp only [shiftAbove, hNlt, ↓reduceIte]; omega

private inductive ArgTransferMode (K : Type)
  | inArg (ls : FanStack K)
  | inBody (d : StackDelta K)

/-- **Stage 1: Same-Graph Transfer Across Arbitrarily Nested `(p, n)` Occurrences Inside `arg`
    (`stack_same_graph_transfer_arg_self_nested`)**:
    Transfers `rawStackRead` in the SAME graph `g` from `(Γ, stApp)` to `(locals ++ Γ, stSubst)`
    even when `arg` traverses the contracting redex `(.port n 2)` arbitrarily many times! -/
private theorem stack_same_graph_transfer_arg_self_nested [DecidableEq K]
    {useStack : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g p n .lam .app)
    (keyFn : Nat → Tag → K)
    (ArgS : Endpoint → FanStack K → Prop)
    (BodyS : Endpoint → StackDelta K → Prop)
    (Exp CycleMod : K → Prop)
    (hArgSeed : ArgS (.port n 1) [])
    (hBodySeed : BodyS (.port p 2) [])
    (hArgAwayOrRedex : ∀ e ls i slot, ArgS e ls → g.HasWire e (.port i slot) →
      (i = n ∧ slot = 2) ∨ (i ≠ p ∧ i ≠ n))
    (hArgRedexCycle : ∀ e ls, ArgS e ls → g.HasWire e (.port n 2) →
      ∀ k, ¬ CycleMod k → lGet ls k = [])
    (hArgStep : ∀ e ls i slot tag, ArgS e ls → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
      (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
      (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
      (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (keyFn i .dupNeg) false ls)) ∧
                       (slot = 2 → ArgS (.port i 0) (lPush (keyFn i .dupNeg) true ls))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
        (lPop (keyFn i .dupPos) ls = none →
          Exp (keyFn i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)))
    (hBodyAway : ∀ e d i slot, BodyS e d → g.HasWire e (.port i slot) →
      (i = p ∧ slot = 1) ∨ (i ≠ p ∧ i ≠ n))
    (hBodyStep : ∀ e d i slot tag, BodyS e d → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → BodyS (.port i 2) d) ∧
      (tag = .app → slot = 2 → BodyS (.port i 0) d ∧ BodyS (.port i 1) d) ∧
      (tag = .lapp → slot = 0 → BodyS (.port i 2) d ∧ BodyS (.port i 1) d) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → BodyS (.port i 1) d) ∧ (slot = 1 → BodyS (.port i 0) d)) ∧
      (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (dPush (keyFn i .dupNeg) false d)) ∧
                       (slot = 2 → BodyS (.port i 0) (dPush (keyFn i .dupNeg) true d))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b d', dPopLocal (keyFn i .dupPos) d = some (b, d') → BodyS (.port i (if b then 2 else 1)) d') ∧
        (dPopLocal (keyFn i .dupPos) d = none →
          BodyS (.port i 1) (dPopAmb (keyFn i .dupPos) false d) ∧
          BodyS (.port i 2) (dPopAmb (keyFn i .dupPos) true d))))
    (hBodyExpOfRedex : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
      ∀ e d i, BodyS e d → g.HasWire e (.port i 0) → (i, .dupPos) ∈ g.nodes →
        i ≠ p → i ≠ n → dPopLocal (keyFn i .dupPos) d = none → Exp (keyFn i .dupPos))
    (hBodyCycleOfRedex : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
      ∀ e d k, BodyS e d → (dGet d k).2 ≠ [] → CycleMod k)
    (locals Γ : List (Nat × FanStack K)) (stApp stSubst : FanStack K)
    (hFreshLoc : ∀ xst, (p, xst) ∉ locals)
    (hFreshΓ : ∀ xst, (p, xst) ∉ Γ)
    (hLocalsAvoidArg : ∀ e ls i xst, ArgS e ls → g.HasWire e (.port i 1) → (i, .lam) ∈ g.nodes →
      (i, xst) ∈ locals →
      useStack i = true ∧ ∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧ lGet xst k ≠ lGet ls k ++ lGet stSubst k)
    (hLocalsAvoidBody : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
      ∀ e d i xst, BodyS e d → g.HasWire e (.port i 1) → (i, .lam) ∈ g.nodes → i ≠ p →
      (i, xst) ∈ locals →
      useStack i = true ∧ ∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧ lGet xst k ≠ lGet stSubst k)
    (hGammaOkArg : ∀ e ls i, ArgS e ls → g.HasWire e (.port i 1) → (i, .lam) ∈ g.nodes →
      useStack i = true →
      stackEq stSubst stApp = true ∨
      ∀ xst, (i, xst) ∈ Γ →
        (∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧ lGet xst k ≠ lGet ls k ++ lGet stApp k) ∧
        (∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧ lGet xst k ≠ lGet ls k ++ lGet stSubst k))
    (hGammaOkBody : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
      ∀ e d i, BodyS e d → g.HasWire e (.port i 1) → (i, .lam) ∈ g.nodes → i ≠ p →
      useStack i = true →
      stackEq stSubst stApp = true ∨
      ∀ xst, (i, xst) ∈ Γ →
        (∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧ lGet xst k ≠ lGet stApp k) ∧
        (∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧ lGet xst k ≠ lGet stSubst k))
    (fuel : Nat) (mode : ArgTransferMode K) (locals'₁ locals'₂ : List (Nat × FanStack K))
    (st₁ st₂ : FanStack K) (e : Endpoint) (a : Term)
    (hRel : OffShiftLocalRel Exp stApp stSubst locals'₁ locals'₂)
    (hExpAgree : ∀ k, Exp k → lGet st₂ k = lGet st₁ k)
    (hMode : match mode with
      | .inArg ls =>
        ArgS e ls ∧
        (∀ k, ∃ r, lGet st₁ k = lGet ls k ++ r) ∧
        (∀ k, ¬ Exp k → ∃ bp, lGet st₁ k = lGet ls k ++ bp ++ lGet stApp k ∧
                              lGet st₂ k = lGet ls k ++ bp ++ lGet stSubst k) ∧
        (∀ k, ¬ Exp k → ¬ CycleMod k →
          lGet st₁ k = lGet ls k ++ lGet stApp k ∧ lGet st₂ k = lGet ls k ++ lGet stSubst k)
      | .inBody d =>
        (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) ∧
        BodyS e d ∧
        (∀ k, ∃ r, lGet st₁ k = (dGet d k).2 ++ r) ∧
        (∀ k, ¬ Exp k → ∃ bp, lGet st₁ k = (dGet d k).2 ++ bp ++ lGet stApp k ∧
                              lGet st₂ k = (dGet d k).2 ++ bp ++ lGet stSubst k) ∧
        (∀ k, ¬ Exp k → ¬ CycleMod k → lGet st₁ k = lGet stApp k ∧ lGet st₂ k = lGet stSubst k))
    (hit : rawStackRead useStack g keyFn fuel (locals'₁ ++ Γ) st₁ e = some a) :
    rawStackRead useStack g keyFn fuel (locals'₂ ++ locals ++ Γ) st₂ e =
      some (a.rename (shiftAbove locals'₁.length locals.length)) := by
  have reg := Regular.of_wellFormed wf
  induction fuel using Nat.strongRecOn generalizing mode locals'₁ locals'₂ st₁ st₂ e a with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      rw [rawStackRead_succ] at hit ⊢
      unfold stackMove at hit ⊢
      cases hm : Readback.mate g e with
      | none => simp [hm] at hit
      | some target =>
        cases target with
        | pin _ => simp [hm] at hit
        | port i slot =>
          have w : g.HasWire e (.port i slot) := PassiveReadNormal.mate_wire hm
          simp only [hm] at hit ⊢
          cases mode with
          | inArg ls =>
            rcases hMode with ⟨hIn, hPref, hOff, hGuard⟩
            have hOffSimple : ∀ l, ¬ Exp l → ∃ pref, lGet st₁ l = pref ++ lGet stApp l ∧ lGet st₂ l = pref ++ lGet stSubst l := by
              intro l hl; obtain ⟨bp, h1, h2⟩ := hOff l hl
              exact ⟨lGet ls l ++ bp, by simpa [List.append_assoc] using h1, by simpa [List.append_assoc] using h2⟩
            rcases hArgAwayOrRedex e ls i slot hIn w with ⟨hiEq, hsEq⟩ | ⟨hp, hn⟩
            · -- Nested redex `(.port n 2)` inside `arg`!
              subst i; subst slot
              rw [ReadbackSockets.label_of_mem reg live.2.2.1] at hit ⊢
              simp only [classify] at hit ⊢
              obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg1, hA1, rfl⟩ := Option.map_eq_some_iff.mp hR
              have hHasRedex : ∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2) := ⟨e, ls, hIn, w⟩
              have hGuardNil : ∀ l, ¬ Exp l → ¬ CycleMod l → lGet st₁ l = lGet stApp l ∧ lGet st₂ l = lGet stSubst l := by
                intro l hl hnc
                have hls0 := hArgRedexCycle e ls hIn w l hnc
                obtain ⟨h1, h2⟩ := hGuard l hl hnc
                rw [hls0, List.nil_append] at h1 h2; exact ⟨h1, h2⟩
              -- First handle `arg1` at `(.port n 1)` with fuel `k < k + 1`
              have hArg1Rec : rawStackRead useStack g keyFn k (locals'₂ ++ locals ++ Γ) st₂ (.port n 1) =
                  some (arg1.rename (shiftAbove locals'₁.length locals.length)) :=
                ih k (Nat.lt_succ_self k) (.inArg []) locals'₁ locals'₂ st₁ st₂ (.port n 1) arg1 hRel hExpAgree
                  ⟨hArgSeed, fun l => ⟨lGet st₁ l, rfl⟩,
                   fun l hl => by obtain ⟨pr, h1, h2⟩ := hOffSimple l hl; exact ⟨pr, h1, h2⟩,
                   fun l hl hnc => by simpa [lGet_nil] using hGuardNil l hl hnc⟩ hA1
              -- Next handle `fn` at `(.port n 0)` -> `(.port p 0)` -> `(.port p 2)` with fuel `k₁ < k < k + 1`
              cases k with
              | zero => cases hF
              | succ k1 =>
                have hFnM1 : stackMove g keyFn (.port n 0) st₁ = (.abstraction p, st₁) := by
                  rw [stackMove_of_wire reg keyFn live.2.2.2.2.2.symm live.2.1 st₁]; rfl
                have hFnM2 : stackMove g keyFn (.port n 0) st₂ = (.abstraction p, st₂) := by
                  rw [stackMove_of_wire reg keyFn live.2.2.2.2.2.symm live.2.1 st₂]; rfl
                rw [rawStackRead_succ, hFnM1] at hF; dsimp only at hF
                obtain ⟨b1, hB1, rfl⟩ := Option.map_eq_some_iff.mp hF
                have hB1Rec : rawStackRead useStack g keyFn k1 (((p, st₂) :: locals'₂) ++ locals ++ Γ) st₂ (.port p 2) =
                    some (b1.rename (shiftAbove (locals'₁.length + 1) locals.length)) :=
                  ih k1 (Nat.lt_trans (Nat.lt_succ_self k1) (Nat.lt_succ_self _)) (.inBody [])
                    ((p, st₁) :: locals'₁) ((p, st₂) :: locals'₂) st₁ st₂ (.port p 2) b1
                    (offShiftLocalRel_cons hRel hExpAgree hOffSimple) hExpAgree
                    ⟨hHasRedex, hBodySeed, fun l => ⟨lGet st₁ l, rfl⟩,
                     fun l hl => by obtain ⟨pr, h1, h2⟩ := hOffSimple l hl; exact ⟨pr, h1, h2⟩,
                     hGuardNil⟩ hB1
                rw [rawStackRead_succ, hFnM2]; dsimp only
                simp only [List.cons_append, ← liftRename_shiftAbove] at hB1Rec
                rw [hB1Rec, hArg1Rec]; rfl
            · -- Surviving node `i ∉ {p, n}` in `.inArg ls`
              cases hlab : Readback.label g i with
              | none =>
                simp only [hlab] at hit ⊢
                rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
              | some tag =>
                have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
                have hStep := hArgStep e ls i slot tag hIn w liveI hp hn
                simp only [hlab] at hit ⊢
                cases tag with
                | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
                | frc =>
                  rcases slot with _ | s1
                  · simp only [classify] at hit ⊢
                    exact ih k (Nat.lt_succ_self k) (.inArg ls) locals'₁ locals'₂ st₁ st₂ (.port i 1) a
                      hRel hExpAgree ⟨(hStep.2.2.2.1 (.inl rfl)).1 rfl, hPref, hOff, hGuard⟩ hit
                  · rcases s1 with _ | _
                    · simp only [classify] at hit ⊢
                      exact ih k (Nat.lt_succ_self k) (.inArg ls) locals'₁ locals'₂ st₁ st₂ (.port i 0) a
                        hRel hExpAgree ⟨(hStep.2.2.2.1 (.inl rfl)).2 rfl, hPref, hOff, hGuard⟩ hit
                    · simp [classify] at hit
                | nfrcPos =>
                  rcases slot with _ | s1
                  · simp only [classify] at hit ⊢
                    exact ih k (Nat.lt_succ_self k) (.inArg ls) locals'₁ locals'₂ st₁ st₂ (.port i 1) a
                      hRel hExpAgree ⟨(hStep.2.2.2.1 (.inr (.inl rfl))).1 rfl, hPref, hOff, hGuard⟩ hit
                  · rcases s1 with _ | _
                    · simp only [classify] at hit ⊢
                      exact ih k (Nat.lt_succ_self k) (.inArg ls) locals'₁ locals'₂ st₁ st₂ (.port i 0) a
                        hRel hExpAgree ⟨(hStep.2.2.2.1 (.inr (.inl rfl))).2 rfl, hPref, hOff, hGuard⟩ hit
                    · simp [classify] at hit
                | nfrcNeg =>
                  rcases slot with _ | s1
                  · simp only [classify] at hit ⊢
                    exact ih k (Nat.lt_succ_self k) (.inArg ls) locals'₁ locals'₂ st₁ st₂ (.port i 1) a
                      hRel hExpAgree ⟨(hStep.2.2.2.1 (.inr (.inr rfl))).1 rfl, hPref, hOff, hGuard⟩ hit
                  · rcases s1 with _ | _
                    · simp only [classify] at hit ⊢
                      exact ih k (Nat.lt_succ_self k) (.inArg ls) locals'₁ locals'₂ st₁ st₂ (.port i 0) a
                        hRel hExpAgree ⟨(hStep.2.2.2.1 (.inr (.inr rfl))).2 rfl, hPref, hOff, hGuard⟩ hit
                    · simp [classify] at hit
                | lam =>
                  rcases slot with _ | s1
                  · simp only [classify] at hit ⊢
                    obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                    have hRec := ih k (Nat.lt_succ_self k) (.inArg ls)
                      ((i, st₁) :: locals'₁) ((i, st₂) :: locals'₂) st₁ st₂ (.port i 2) body
                      (offShiftLocalRel_cons hRel hExpAgree hOffSimple) hExpAgree
                      ⟨hStep.1 rfl rfl, hPref, hOff, hGuard⟩ hB
                    simp only [List.cons_append, List.length_cons, ← liftRename_shiftAbove] at hRec
                    rw [hRec]; rfl
                  · rcases s1 with _ | _
                    · simp only [classify] at hit ⊢
                      cases hpos : stackPositions useStack (locals'₁ ++ Γ) i st₁ with
                      | nil => simp [hpos] at hit
                      | cons idx tl =>
                        cases tl with
                        | cons _ _ => simp [hpos] at hit
                        | nil =>
                          rw [hpos] at hit; dsimp only at hit; cases hit
                          have hLA : ∀ xst, (i, xst) ∈ locals → useStack i = true ∧ ∃ l, ¬ Exp l ∧ lGet xst l ≠ lGet st₂ l := by
                            intro xst hx
                            obtain ⟨hu, l, hNE, hNC, hNe⟩ := hLocalsAvoidArg e ls i xst hIn w liveI hx
                            exact ⟨hu, l, hNE, by rw [(hGuard l hNE hNC).2]; exact hNe⟩
                          have hGO : useStack i = true → stackEq stSubst stApp = true ∨
                              ∀ xst, (i, xst) ∈ Γ → (∃ l, ¬ Exp l ∧ lGet xst l ≠ lGet st₁ l) ∧ (∃ l, ¬ Exp l ∧ lGet xst l ≠ lGet st₂ l) := by
                            intro hu
                            rcases hGammaOkArg e ls i hIn w liveI hu with hSA | hSep
                            · exact .inl hSA
                            · right; intro xst hx
                              obtain ⟨⟨l1, hNE1, hNC1, hN1⟩, ⟨l2, hNE2, hNC2, hN2⟩⟩ := hSep xst hx
                              exact ⟨⟨l1, hNE1, by rw [(hGuard l1 hNE1 hNC1).1]; exact hN1⟩,
                                     ⟨l2, hNE2, by rw [(hGuard l2 hNE2 hNC2).2]; exact hN2⟩⟩
                          rw [stackPositions_weaken_offShift useStack hRel hExpAgree hOffSimple hLA hGO hpos]; rfl
                    · simp [classify] at hit
                | app =>
                  rcases slot with _ | s1
                  · simp [classify] at hit
                  · rcases s1 with _ | s2
                    · simp [classify] at hit
                    · rcases s2 with _ | _
                      · simp only [classify] at hit ⊢
                        obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                        obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                        obtain ⟨hS0, hS1⟩ := hStep.2.1 rfl rfl
                        rw [ih k (Nat.lt_succ_self k) (.inArg ls) locals'₁ locals'₂ st₁ st₂ (.port i 0) fn
                              hRel hExpAgree ⟨hS0, hPref, hOff, hGuard⟩ hF,
                            ih k (Nat.lt_succ_self k) (.inArg ls) locals'₁ locals'₂ st₁ st₂ (.port i 1) arg
                              hRel hExpAgree ⟨hS1, hPref, hOff, hGuard⟩ hA]; rfl
                      · simp [classify] at hit
                | lapp =>
                  rcases slot with _ | _
                  · simp only [classify] at hit ⊢
                    obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                    obtain ⟨hS2, hS1⟩ := hStep.2.2.1 rfl rfl
                    rw [ih k (Nat.lt_succ_self k) (.inArg ls) locals'₁ locals'₂ st₁ st₂ (.port i 2) fn
                          hRel hExpAgree ⟨hS2, hPref, hOff, hGuard⟩ hF,
                        ih k (Nat.lt_succ_self k) (.inArg ls) locals'₁ locals'₂ st₁ st₂ (.port i 1) arg
                          hRel hExpAgree ⟨hS1, hPref, hOff, hGuard⟩ hA]; rfl
                  · simp [classify] at hit
                | dupNeg =>
                  have mkPush : ∀ (b : Bool), ArgS (.port i 0) (lPush (keyFn i .dupNeg) b ls) →
                      rawStackRead useStack g keyFn k (locals'₁ ++ Γ) (lPush (keyFn i .dupNeg) b st₁) (.port i 0) = some a →
                      rawStackRead useStack g keyFn k (locals'₂ ++ locals ++ Γ) (lPush (keyFn i .dupNeg) b st₂) (.port i 0) =
                        some (a.rename (shiftAbove locals'₁.length locals.length)) := by
                    intro b hSb hRec
                    refine ih k (Nat.lt_succ_self k) (.inArg (lPush (keyFn i .dupNeg) b ls))
                      locals'₁ locals'₂ (lPush (keyFn i .dupNeg) b st₁) (lPush (keyFn i .dupNeg) b st₂) (.port i 0) a hRel ?_ ⟨hSb, ?_, ?_, ?_⟩ hRec
                    · intro l hl; rw [lGet_lPush, lGet_lPush]
                      by_cases hlk : l = keyFn i .dupNeg
                      · subst hlk; simp [hExpAgree _ hl]
                      · simp [hlk, hExpAgree l hl]
                    · intro l; obtain ⟨r, hr⟩ := hPref l; rw [lGet_lPush, lGet_lPush]
                      by_cases hlk : l = keyFn i .dupNeg
                      · subst hlk; simp only [↓reduceIte]; exact ⟨r, by simpa [List.cons_append] using congrArg (b :: ·) hr⟩
                      · simp only [hlk, ↓reduceIte]; exact ⟨r, hr⟩
                    · intro l hl; obtain ⟨bp, h1, h2⟩ := hOff l hl; rw [lGet_lPush, lGet_lPush, lGet_lPush]
                      by_cases hlk : l = keyFn i .dupNeg
                      · subst hlk; simp only [↓reduceIte]
                        exact ⟨bp, by simpa [List.cons_append] using congrArg (b :: ·) h1,
                                   by simpa [List.cons_append] using congrArg (b :: ·) h2⟩
                      · simp only [hlk, ↓reduceIte]; exact ⟨bp, h1, h2⟩
                    · intro l hl hnc; obtain ⟨h1, h2⟩ := hGuard l hl hnc; rw [lGet_lPush, lGet_lPush, lGet_lPush]
                      by_cases hlk : l = keyFn i .dupNeg
                      · subst hlk; simp only [↓reduceIte]
                        exact ⟨by simpa [List.cons_append] using congrArg (b :: ·) h1,
                               by simpa [List.cons_append] using congrArg (b :: ·) h2⟩
                      · simp only [hlk, ↓reduceIte]; exact ⟨h1, h2⟩
                  rcases slot with _ | s1
                  · simp at hit
                  · rcases s1 with _ | s2
                    · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                      exact mkPush false ((hStep.2.2.2.2.1 rfl).1 rfl) hit
                    · rcases s2 with _ | _
                      · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit ⊢
                        exact mkPush true ((hStep.2.2.2.2.1 rfl).2 rfl) hit
                      · simp at hit
                | dupPos =>
                  rcases slot with _ | _
                  · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                    let k0 := keyFn i .dupPos
                    cases hPop : lPop k0 ls with
                    | some res =>
                      rcases res with ⟨b, ls'⟩
                      obtain ⟨tailLs, hGetLs, rfl⟩ := lPop_eq_some_iff.mp hPop
                      obtain ⟨r0, hr0⟩ := hPref k0
                      rw [hGetLs, List.cons_append] at hr0
                      have hPop1 : lPop k0 st₁ = some (b, lSet st₁ k0 (tailLs ++ r0)) :=
                        lPop_eq_some_iff.mpr ⟨tailLs ++ r0, hr0, rfl⟩
                      rw [hPop1] at hit; dsimp only at hit
                      have hPop2 : ∃ st₂', lPop k0 st₂ = some (b, st₂') ∧
                          (∀ l, Exp l → lGet st₂' l = lGet (lSet st₁ k0 (tailLs ++ r0)) l) ∧
                          (∀ l, ¬ Exp l → ∃ bp, lGet (lSet st₁ k0 (tailLs ++ r0)) l = lGet (lSet ls k0 tailLs) l ++ bp ++ lGet stApp l ∧
                                                lGet st₂' l = lGet (lSet ls k0 tailLs) l ++ bp ++ lGet stSubst l) ∧
                          (∀ l, ¬ Exp l → ¬ CycleMod l →
                            lGet (lSet st₁ k0 (tailLs ++ r0)) l = lGet (lSet ls k0 tailLs) l ++ lGet stApp l ∧
                            lGet st₂' l = lGet (lSet ls k0 tailLs) l ++ lGet stSubst l) := by
                        by_cases hE0 : Exp k0
                        · have hGet2 : lGet st₂ k0 = b :: (tailLs ++ r0) := (hExpAgree k0 hE0).trans hr0
                          refine ⟨lSet st₂ k0 (tailLs ++ r0), lPop_eq_some_iff.mpr ⟨tailLs ++ r0, hGet2, rfl⟩, ?_, ?_, ?_⟩
                          · intro l hl; rw [lGet_lSet, lGet_lSet]; split
                            · rfl
                            · exact hExpAgree l hl
                          · intro l hl
                            have hne : l ≠ k0 := fun eq => hl (eq ▸ hE0)
                            rw [lGet_lSet, lGet_lSet, lGet_lSet, if_neg hne, if_neg hne, if_neg hne]; exact hOff l hl
                          · intro l hl hnc
                            have hne : l ≠ k0 := fun eq => hl (eq ▸ hE0)
                            rw [lGet_lSet, lGet_lSet, lGet_lSet, if_neg hne, if_neg hne, if_neg hne]; exact hGuard l hl hnc
                        · obtain ⟨bp0, h10, h20⟩ := hOff k0 hE0
                          rw [hGetLs, List.cons_append] at h10 h20
                          have hTailEq : tailLs ++ r0 = tailLs ++ bp0 ++ lGet stApp k0 := List.cons.inj (hr0.symm.trans h10) |>.2
                          refine ⟨lSet st₂ k0 (tailLs ++ bp0 ++ lGet stSubst k0),
                            lPop_eq_some_iff.mpr ⟨tailLs ++ bp0 ++ lGet stSubst k0, by simpa [List.append_assoc] using h20, rfl⟩,
                            ?_, ?_, ?_⟩
                          · intro l hl
                            have hne : l ≠ k0 := fun eq => hE0 (eq ▸ hl)
                            rw [lGet_lSet, lGet_lSet, if_neg hne, if_neg hne]; exact hExpAgree l hl
                          · intro l hl
                            rw [lGet_lSet, lGet_lSet, lGet_lSet]
                            by_cases hlk : l = k0
                            · subst hlk; simp only [↓reduceIte]; exact ⟨bp0, hTailEq, rfl⟩
                            · simp only [hlk, ↓reduceIte]; exact hOff l hl
                          · intro l hl hnc
                            rw [lGet_lSet, lGet_lSet, lGet_lSet]
                            by_cases hlk : l = k0
                            · subst hlk; simp only [↓reduceIte]
                              obtain ⟨hg1, hg2⟩ := hGuard k0 hl hnc
                              rw [hGetLs, List.cons_append] at hg1 hg2
                              have h1' : tailLs ++ r0 = tailLs ++ lGet stApp k0 := (List.cons.inj (hr0.symm.trans hg1)).2
                              have h2' : tailLs ++ bp0 ++ lGet stSubst k0 = tailLs ++ lGet stSubst k0 := by
                                have h2a : b :: (tailLs ++ bp0 ++ lGet stSubst k0) = b :: (tailLs ++ lGet stSubst k0) := by
                                  simpa [List.append_assoc] using h20.symm.trans hg2
                                exact (List.cons.inj h2a).2
                              exact ⟨h1', h2'⟩
                            · simp only [hlk, ↓reduceIte]; exact hGuard l hl hnc
                      obtain ⟨st₂', hP2, hEA', hOff', hG'⟩ := hPop2
                      rw [hP2]; dsimp only
                      have hPref' : ∀ l, ∃ r, lGet (lSet st₁ k0 (tailLs ++ r0)) l = lGet (lSet ls k0 tailLs) l ++ r := by
                        intro l; rw [lGet_lSet, lGet_lSet]
                        by_cases hlk : l = k0
                        · subst hlk; simp only [↓reduceIte]; exact ⟨r0, rfl⟩
                        · simp only [hlk, ↓reduceIte]; exact hPref l
                      exact ih k (Nat.lt_succ_self k) (.inArg (lSet ls k0 tailLs))
                        locals'₁ locals'₂ (lSet st₁ k0 (tailLs ++ r0)) st₂'
                        (.port i (if b then 2 else 1)) a hRel hEA'
                        ⟨(hStep.2.2.2.2.2 rfl rfl).1 b (lSet ls k0 tailLs) hPop, hPref', hOff', hG'⟩ hit
                    | none =>
                      obtain ⟨hExp0, hS1, hS2⟩ := (hStep.2.2.2.2.2 rfl rfl).2 hPop
                      have hGetLs0 : lGet ls k0 = [] := lPop_eq_none_iff.mp hPop
                      have hEq12 : lGet st₂ (keyFn i .dupPos) = lGet st₁ (keyFn i .dupPos) := hExpAgree k0 hExp0
                      unfold lPop at hit ⊢
                      rw [hEq12]
                      cases hTop : lGet st₁ (keyFn i .dupPos) with
                      | nil => simp [hTop] at hit
                      | cons b tail =>
                        simp only [hTop] at hit ⊢
                        have hEA' : ∀ l, Exp l → lGet (lSet st₂ k0 tail) l = lGet (lSet st₁ k0 tail) l := by
                          intro l hl; rw [lGet_lSet, lGet_lSet]; split
                          · rfl
                          · exact hExpAgree l hl
                        have hPref' : ∀ l, ∃ r, lGet (lSet st₁ k0 tail) l = lGet ls l ++ r := by
                          intro l; rw [lGet_lSet]
                          by_cases hlk : l = k0
                          · subst hlk; simp only [↓reduceIte, hGetLs0, List.nil_append]; exact ⟨tail, rfl⟩
                          · simp only [hlk, ↓reduceIte]; exact hPref l
                        have hOff' : ∀ l, ¬ Exp l → ∃ bp, lGet (lSet st₁ k0 tail) l = lGet ls l ++ bp ++ lGet stApp l ∧
                            lGet (lSet st₂ k0 tail) l = lGet ls l ++ bp ++ lGet stSubst l := by
                          intro l hl
                          have hne : l ≠ k0 := fun eq => hl (eq ▸ hExp0)
                          rw [lGet_lSet, lGet_lSet, if_neg hne, if_neg hne]; exact hOff l hl
                        have hG' : ∀ l, ¬ Exp l → ¬ CycleMod l →
                            lGet (lSet st₁ k0 tail) l = lGet ls l ++ lGet stApp l ∧
                            lGet (lSet st₂ k0 tail) l = lGet ls l ++ lGet stSubst l := by
                          intro l hl hnc
                          have hne : l ≠ k0 := fun eq => hl (eq ▸ hExp0)
                          rw [lGet_lSet, lGet_lSet, if_neg hne, if_neg hne]; exact hGuard l hl hnc
                        have hSb : ArgS (.port i (if b then 2 else 1)) ls := by
                          cases b with | false => exact hS1 | true => exact hS2
                        exact ih k (Nat.lt_succ_self k) (.inArg ls) locals'₁ locals'₂
                          (lSet st₁ k0 tail) (lSet st₂ k0 tail) (.port i (if b then 2 else 1)) a
                          hRel hEA' ⟨hSb, hPref', hOff', hG'⟩ hit
                  · simp at hit
          | inBody d =>
            rcases hMode with ⟨hHasRedex, hIn, hPref, hOff, hGuard⟩
            have hOffSimple : ∀ l, ¬ Exp l → ∃ pref, lGet st₁ l = pref ++ lGet stApp l ∧ lGet st₂ l = pref ++ lGet stSubst l := by
              intro l hl; obtain ⟨bp, h1, h2⟩ := hOff l hl
              exact ⟨(dGet d l).2 ++ bp, by simpa [List.append_assoc] using h1, by simpa [List.append_assoc] using h2⟩
            rcases hBodyAway e d i slot hIn w with ⟨rfl, rfl⟩ | ⟨hp, hn⟩
            · -- Binder leaf `(.port p 1)` inside nested `body`: `p ∉ locals` and `p ∉ Γ`!
              rw [ReadbackSockets.label_of_mem reg live.2.1] at hit ⊢
              simp only [classify] at hit ⊢
              cases hpos : stackPositions useStack (locals'₁ ++ Γ) i st₁ with
              | nil => simp [hpos] at hit
              | cons idx tl =>
                cases tl with
                | cons _ _ => simp [hpos] at hit
                | nil =>
                  rw [hpos] at hit; dsimp only at hit; cases hit
                  rw [stackPositions_weaken_offShift useStack hRel hExpAgree hOffSimple
                    (fun xst hx => (hFreshLoc xst hx).elim)
                    (fun _ => .inr fun xst hx => (hFreshΓ xst hx).elim) hpos]; rfl
            · -- Surviving node `i ∉ {p, n}` in `.inBody d`
              cases hlab : Readback.label g i with
              | none =>
                simp only [hlab] at hit ⊢
                rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
              | some tag =>
                have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
                have hStep := hBodyStep e d i slot tag hIn w liveI hp hn
                simp only [hlab] at hit ⊢
                cases tag with
                | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
                | frc =>
                  rcases slot with _ | s1
                  · simp only [classify] at hit ⊢
                    exact ih k (Nat.lt_succ_self k) (.inBody d) locals'₁ locals'₂ st₁ st₂ (.port i 1) a
                      hRel hExpAgree ⟨hHasRedex, (hStep.2.2.2.1 (.inl rfl)).1 rfl, hPref, hOff, hGuard⟩ hit
                  · rcases s1 with _ | _
                    · simp only [classify] at hit ⊢
                      exact ih k (Nat.lt_succ_self k) (.inBody d) locals'₁ locals'₂ st₁ st₂ (.port i 0) a
                        hRel hExpAgree ⟨hHasRedex, (hStep.2.2.2.1 (.inl rfl)).2 rfl, hPref, hOff, hGuard⟩ hit
                    · simp [classify] at hit
                | nfrcPos =>
                  rcases slot with _ | s1
                  · simp only [classify] at hit ⊢
                    exact ih k (Nat.lt_succ_self k) (.inBody d) locals'₁ locals'₂ st₁ st₂ (.port i 1) a
                      hRel hExpAgree ⟨hHasRedex, (hStep.2.2.2.1 (.inr (.inl rfl))).1 rfl, hPref, hOff, hGuard⟩ hit
                  · rcases s1 with _ | _
                    · simp only [classify] at hit ⊢
                      exact ih k (Nat.lt_succ_self k) (.inBody d) locals'₁ locals'₂ st₁ st₂ (.port i 0) a
                        hRel hExpAgree ⟨hHasRedex, (hStep.2.2.2.1 (.inr (.inl rfl))).2 rfl, hPref, hOff, hGuard⟩ hit
                    · simp [classify] at hit
                | nfrcNeg =>
                  rcases slot with _ | s1
                  · simp only [classify] at hit ⊢
                    exact ih k (Nat.lt_succ_self k) (.inBody d) locals'₁ locals'₂ st₁ st₂ (.port i 1) a
                      hRel hExpAgree ⟨hHasRedex, (hStep.2.2.2.1 (.inr (.inr rfl))).1 rfl, hPref, hOff, hGuard⟩ hit
                  · rcases s1 with _ | _
                    · simp only [classify] at hit ⊢
                      exact ih k (Nat.lt_succ_self k) (.inBody d) locals'₁ locals'₂ st₁ st₂ (.port i 0) a
                        hRel hExpAgree ⟨hHasRedex, (hStep.2.2.2.1 (.inr (.inr rfl))).2 rfl, hPref, hOff, hGuard⟩ hit
                    · simp [classify] at hit
                | lam =>
                  rcases slot with _ | s1
                  · simp only [classify] at hit ⊢
                    obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                    have hRec := ih k (Nat.lt_succ_self k) (.inBody d)
                      ((i, st₁) :: locals'₁) ((i, st₂) :: locals'₂) st₁ st₂ (.port i 2) body
                      (offShiftLocalRel_cons hRel hExpAgree hOffSimple) hExpAgree
                      ⟨hHasRedex, hStep.1 rfl rfl, hPref, hOff, hGuard⟩ hB
                    simp only [List.cons_append, List.length_cons, ← liftRename_shiftAbove] at hRec
                    rw [hRec]; rfl
                  · rcases s1 with _ | _
                    · simp only [classify] at hit ⊢
                      cases hpos : stackPositions useStack (locals'₁ ++ Γ) i st₁ with
                      | nil => simp [hpos] at hit
                      | cons idx tl =>
                        cases tl with
                        | cons _ _ => simp [hpos] at hit
                        | nil =>
                          rw [hpos] at hit; dsimp only at hit; cases hit
                          have hLA : ∀ xst, (i, xst) ∈ locals → useStack i = true ∧ ∃ l, ¬ Exp l ∧ lGet xst l ≠ lGet st₂ l := by
                            intro xst hx
                            obtain ⟨hu, l, hNE, hNC, hNe⟩ := hLocalsAvoidBody hHasRedex e d i xst hIn w liveI hp hx
                            exact ⟨hu, l, hNE, by rw [(hGuard l hNE hNC).2]; exact hNe⟩
                          have hGO : useStack i = true → stackEq stSubst stApp = true ∨
                              ∀ xst, (i, xst) ∈ Γ → (∃ l, ¬ Exp l ∧ lGet xst l ≠ lGet st₁ l) ∧ (∃ l, ¬ Exp l ∧ lGet xst l ≠ lGet st₂ l) := by
                            intro hu
                            rcases hGammaOkBody hHasRedex e d i hIn w liveI hp hu with hSA | hSep
                            · exact .inl hSA
                            · right; intro xst hx
                              obtain ⟨⟨l1, hNE1, hNC1, hN1⟩, ⟨l2, hNE2, hNC2, hN2⟩⟩ := hSep xst hx
                              exact ⟨⟨l1, hNE1, by rw [(hGuard l1 hNE1 hNC1).1]; exact hN1⟩,
                                     ⟨l2, hNE2, by rw [(hGuard l2 hNE2 hNC2).2]; exact hN2⟩⟩
                          rw [stackPositions_weaken_offShift useStack hRel hExpAgree hOffSimple hLA hGO hpos]; rfl
                    · simp [classify] at hit
                | app =>
                  rcases slot with _ | s1
                  · simp [classify] at hit
                  · rcases s1 with _ | s2
                    · simp [classify] at hit
                    · rcases s2 with _ | _
                      · simp only [classify] at hit ⊢
                        obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                        obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                        obtain ⟨hS0, hS1⟩ := hStep.2.1 rfl rfl
                        rw [ih k (Nat.lt_succ_self k) (.inBody d) locals'₁ locals'₂ st₁ st₂ (.port i 0) fn
                              hRel hExpAgree ⟨hHasRedex, hS0, hPref, hOff, hGuard⟩ hF,
                            ih k (Nat.lt_succ_self k) (.inBody d) locals'₁ locals'₂ st₁ st₂ (.port i 1) arg
                              hRel hExpAgree ⟨hHasRedex, hS1, hPref, hOff, hGuard⟩ hA]; rfl
                      · simp [classify] at hit
                | lapp =>
                  rcases slot with _ | _
                  · simp only [classify] at hit ⊢
                    obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                    obtain ⟨hS2, hS1⟩ := hStep.2.2.1 rfl rfl
                    rw [ih k (Nat.lt_succ_self k) (.inBody d) locals'₁ locals'₂ st₁ st₂ (.port i 2) fn
                          hRel hExpAgree ⟨hHasRedex, hS2, hPref, hOff, hGuard⟩ hF,
                        ih k (Nat.lt_succ_self k) (.inBody d) locals'₁ locals'₂ st₁ st₂ (.port i 1) arg
                          hRel hExpAgree ⟨hHasRedex, hS1, hPref, hOff, hGuard⟩ hA]; rfl
                  · simp [classify] at hit
                | dupNeg =>
                  have mkPushB : ∀ (b : Bool), BodyS (.port i 0) (dPush (keyFn i .dupNeg) b d) →
                      rawStackRead useStack g keyFn k (locals'₁ ++ Γ) (lPush (keyFn i .dupNeg) b st₁) (.port i 0) = some a →
                      rawStackRead useStack g keyFn k (locals'₂ ++ locals ++ Γ) (lPush (keyFn i .dupNeg) b st₂) (.port i 0) =
                        some (a.rename (shiftAbove locals'₁.length locals.length)) := by
                    intro b hSb hRec
                    let k0 := keyFn i .dupNeg
                    have hCyc0 : CycleMod k0 :=
                      hBodyCycleOfRedex hHasRedex (.port i 0) (dPush k0 b d) k0 hSb
                        (by unfold dPush; rw [dGet_dSet]; simp)
                    refine ih k (Nat.lt_succ_self k) (.inBody (dPush k0 b d))
                      locals'₁ locals'₂ (lPush k0 b st₁) (lPush k0 b st₂) (.port i 0) a hRel ?_ ⟨hHasRedex, hSb, ?_, ?_, ?_⟩ hRec
                    · intro l hl; rw [lGet_lPush, lGet_lPush]
                      by_cases hlk : l = k0
                      · subst hlk; simp [hExpAgree k0 hl]
                      · simp [hlk, hExpAgree l hl]
                    · intro l; obtain ⟨r, hr⟩ := hPref l; unfold dPush; rw [dGet_dSet, lGet_lPush]
                      by_cases hlk : l = k0
                      · subst hlk; simp only [↓reduceIte]; exact ⟨r, by simpa [List.cons_append] using congrArg (b :: ·) hr⟩
                      · simp only [hlk, ↓reduceIte]; exact ⟨r, hr⟩
                    · intro l hl; obtain ⟨bp, h1, h2⟩ := hOff l hl; unfold dPush; rw [dGet_dSet, lGet_lPush, lGet_lPush]
                      by_cases hlk : l = k0
                      · subst hlk; simp only [↓reduceIte]
                        exact ⟨bp, by simpa [List.cons_append] using congrArg (b :: ·) h1,
                                   by simpa [List.cons_append] using congrArg (b :: ·) h2⟩
                      · simp only [hlk, ↓reduceIte]; exact ⟨bp, h1, h2⟩
                    · intro l hl hnc
                      have hne : l ≠ k0 := fun eq => hnc (eq ▸ hCyc0)
                      rw [lGet_lPush, lGet_lPush, if_neg hne, if_neg hne]; exact hGuard l hl hnc
                  rcases slot with _ | s1
                  · simp at hit
                  · rcases s1 with _ | s2
                    · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                      exact mkPushB false ((hStep.2.2.2.2.1 rfl).1 rfl) hit
                    · rcases s2 with _ | _
                      · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit ⊢
                        exact mkPushB true ((hStep.2.2.2.2.1 rfl).2 rfl) hit
                      · simp at hit
                | dupPos =>
                  rcases slot with _ | _
                  · simp only [beq_self_eq_true, ↓reduceIte] at hit ⊢
                    let k0 := keyFn i .dupPos
                    cases hDL : dPopLocal k0 d with
                    | some pr =>
                      rcases pr with ⟨b, d'⟩
                      have hD2 : ∃ tl, (dGet d k0).2 = b :: tl ∧ d' = dSet d k0 (dGet d k0).1 tl := by
                        unfold dPopLocal at hDL
                        cases hP : (dGet d k0).2 with
                        | nil => simp [hP] at hDL
                        | cons b0 tl =>
                          simp only [hP, Option.some.injEq, Prod.mk.injEq] at hDL
                          rcases hDL with ⟨rfl, rfl⟩; exact ⟨tl, rfl, rfl⟩
                      obtain ⟨tl, hGetD2, rfl⟩ := hD2
                      have hCyc0 : CycleMod k0 := hBodyCycleOfRedex hHasRedex e d k0 hIn (by rw [hGetD2]; simp)
                      obtain ⟨r0, hr0⟩ := hPref k0
                      rw [hGetD2, List.cons_append] at hr0
                      have hPop1 : lPop k0 st₁ = some (b, lSet st₁ k0 (tl ++ r0)) :=
                        lPop_eq_some_iff.mpr ⟨tl ++ r0, hr0, rfl⟩
                      rw [hPop1] at hit; dsimp only at hit
                      have hPop2 : ∃ st₂', lPop k0 st₂ = some (b, st₂') ∧
                          (∀ l, Exp l → lGet st₂' l = lGet (lSet st₁ k0 (tl ++ r0)) l) ∧
                          (∀ l, ¬ Exp l → ∃ bp, lGet (lSet st₁ k0 (tl ++ r0)) l = (dGet (dSet d k0 (dGet d k0).1 tl) l).2 ++ bp ++ lGet stApp l ∧
                                                lGet st₂' l = (dGet (dSet d k0 (dGet d k0).1 tl) l).2 ++ bp ++ lGet stSubst l) ∧
                          (∀ l, ¬ Exp l → ¬ CycleMod l →
                            lGet (lSet st₁ k0 (tl ++ r0)) l = lGet stApp l ∧ lGet st₂' l = lGet stSubst l) := by
                        by_cases hE0 : Exp k0
                        · have hGet2 : lGet st₂ k0 = b :: (tl ++ r0) := (hExpAgree k0 hE0).trans hr0
                          refine ⟨lSet st₂ k0 (tl ++ r0), lPop_eq_some_iff.mpr ⟨tl ++ r0, hGet2, rfl⟩, ?_, ?_, ?_⟩
                          · intro l hl; rw [lGet_lSet, lGet_lSet]; split
                            · rfl
                            · exact hExpAgree l hl
                          · intro l hl
                            have hne : l ≠ k0 := fun eq => hl (eq ▸ hE0)
                            rw [dGet_dSet, lGet_lSet, lGet_lSet, if_neg hne, if_neg hne, if_neg hne]; exact hOff l hl
                          · intro l hl hnc
                            have hne : l ≠ k0 := fun eq => hnc (eq ▸ hCyc0)
                            rw [lGet_lSet, lGet_lSet, if_neg hne, if_neg hne]; exact hGuard l hl hnc
                        · obtain ⟨bp0, h10, h20⟩ := hOff k0 hE0
                          rw [hGetD2, List.cons_append] at h10 h20
                          have hTailEq : tl ++ r0 = tl ++ bp0 ++ lGet stApp k0 := (List.cons.inj (hr0.symm.trans h10)).2
                          refine ⟨lSet st₂ k0 (tl ++ bp0 ++ lGet stSubst k0),
                            lPop_eq_some_iff.mpr ⟨tl ++ bp0 ++ lGet stSubst k0, by simpa [List.append_assoc] using h20, rfl⟩,
                            ?_, ?_, ?_⟩
                          · intro l hl
                            have hne : l ≠ k0 := fun eq => hE0 (eq ▸ hl)
                            rw [lGet_lSet, lGet_lSet, if_neg hne, if_neg hne]; exact hExpAgree l hl
                          · intro l hl
                            rw [dGet_dSet, lGet_lSet, lGet_lSet]
                            by_cases hlk : l = k0
                            · subst hlk; simp only [↓reduceIte]; exact ⟨bp0, hTailEq, rfl⟩
                            · simp only [hlk, ↓reduceIte]; exact hOff l hl
                          · intro l hl hnc
                            have hne : l ≠ k0 := fun eq => hnc (eq ▸ hCyc0)
                            rw [lGet_lSet, lGet_lSet, if_neg hne, if_neg hne]; exact hGuard l hl hnc
                      obtain ⟨st₂', hP2, hEA', hOff', hG'⟩ := hPop2
                      rw [hP2]; dsimp only
                      have hPref' : ∀ l, ∃ r, lGet (lSet st₁ k0 (tl ++ r0)) l = (dGet (dSet d k0 (dGet d k0).1 tl) l).2 ++ r := by
                        intro l; rw [dGet_dSet, lGet_lSet]
                        by_cases hlk : l = k0
                        · subst hlk; simp only [↓reduceIte]; exact ⟨r0, rfl⟩
                        · simp only [hlk, ↓reduceIte]; exact hPref l
                      exact ih k (Nat.lt_succ_self k) (.inBody (dSet d k0 (dGet d k0).1 tl))
                        locals'₁ locals'₂ (lSet st₁ k0 (tl ++ r0)) st₂'
                        (.port i (if b then 2 else 1)) a hRel hEA'
                        ⟨hHasRedex, (hStep.2.2.2.2.2 rfl rfl).1 b _ hDL, hPref', hOff', hG'⟩ hit
                    | none =>
                      have hExp0 : Exp k0 := hBodyExpOfRedex hHasRedex e d i hIn w liveI hp hn hDL
                      have hPushNil : (dGet d k0).2 = [] := by
                        unfold dPopLocal at hDL
                        cases hP : (dGet d k0).2 with | nil => rfl | cons _ _ => simp [hP] at hDL
                      obtain ⟨hS1, hS2⟩ := (hStep.2.2.2.2.2 rfl rfl).2 hDL
                      have hEq12 : lGet st₂ (keyFn i .dupPos) = lGet st₁ (keyFn i .dupPos) := hExpAgree k0 hExp0
                      unfold lPop at hit ⊢
                      rw [hEq12]
                      cases hTop : lGet st₁ (keyFn i .dupPos) with
                      | nil => simp [hTop] at hit
                      | cons b tail =>
                        simp only [hTop] at hit ⊢
                        have hEA' : ∀ l, Exp l → lGet (lSet st₂ k0 tail) l = lGet (lSet st₁ k0 tail) l := by
                          intro l hl; rw [lGet_lSet, lGet_lSet]; split
                          · rfl
                          · exact hExpAgree l hl
                        have hPref' : ∀ l, ∃ r, lGet (lSet st₁ k0 tail) l = (dGet (dPopAmb k0 b d) l).2 ++ r := by
                          intro l; unfold dPopAmb; rw [dGet_dSet, lGet_lSet]
                          by_cases hlk : l = k0
                          · subst hlk; simp only [↓reduceIte, hPushNil, List.nil_append]; exact ⟨tail, rfl⟩
                          · simp only [hlk, ↓reduceIte]; exact hPref l
                        have hOff' : ∀ l, ¬ Exp l → ∃ bp, lGet (lSet st₁ k0 tail) l = (dGet (dPopAmb k0 b d) l).2 ++ bp ++ lGet stApp l ∧
                            lGet (lSet st₂ k0 tail) l = (dGet (dPopAmb k0 b d) l).2 ++ bp ++ lGet stSubst l := by
                          intro l hl
                          have hne : l ≠ k0 := fun eq => hl (eq ▸ hExp0)
                          unfold dPopAmb; rw [dGet_dSet, lGet_lSet, lGet_lSet, if_neg hne, if_neg hne, if_neg hne]; exact hOff l hl
                        have hG' : ∀ l, ¬ Exp l → ¬ CycleMod l →
                            lGet (lSet st₁ k0 tail) l = lGet stApp l ∧ lGet (lSet st₂ k0 tail) l = lGet stSubst l := by
                          intro l hl hnc
                          have hne : l ≠ k0 := fun eq => hl (eq ▸ hExp0)
                          rw [lGet_lSet, lGet_lSet, if_neg hne, if_neg hne]; exact hGuard l hl hnc
                        have hSb : BodyS (.port i (if b then 2 else 1)) (dPopAmb k0 b d) := by
                          cases b with | false => exact hS1 | true => exact hS2
                        exact ih k (Nat.lt_succ_self k) (.inBody (dPopAmb k0 b d)) locals'₁ locals'₂
                          (lSet st₁ k0 tail) (lSet st₂ k0 tail) (.port i (if b then 2 else 1)) a
                          hRel hEA' ⟨hHasRedex, hSb, hPref', hOff', hG'⟩ hit
                  · simp at hit

/-- Symbolic `StackDelta` ambient-`Γ` invariant for Part 3.9 (propagating across seam 1 and seam 2). -/
private def DeltaGammaInvArg [DecidableEq K] (GammaN : Nat → Prop)
    (GammaReach : Nat → Endpoint → StackDelta K → Prop)
    (env : List (Nat × FanStack K)) (st : FanStack K) (e : Endpoint) : Prop :=
  ∀ j, GammaN j → ∀ xst, (j, xst) ∈ env →
    ∃ d, GammaReach j e d ∧ DeltaRel d xst st

/-- **Stage 2a: Body Substitution with Parallel Argument β-Development
    (`stack_body_substitute_delta_parallel`)**:
    At every binder leaf `(.port p 1)`, transfers `argHit` in `g` via Stage 1 and then invokes
    the strong-induction callback `hDevArg` to simultaneously develop all nested occurrences of
    `(p, n)` inside `arg`! -/
private theorem stack_body_substitute_delta_parallel [DecidableEq K]
    {useStack₁ useStack₂ : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g p n .lam .app)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hUseEq : ∀ m, m ≠ p → useStack₂ m = useStack₁ m)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (ArgS : Endpoint → FanStack K → Prop)
    (BodyS : Endpoint → StackDelta K → Prop)
    (Exp CycleMod : K → Prop)
    (GammaN : Nat → Prop) (GammaReach : Nat → Endpoint → StackDelta K → Prop)
    (hArgSeed : ArgS (.port n 1) [])
    (hBodySeed : BodyS (.port p 2) [])
    (hArgHeadAway : ∀ i slot, g.HasWire (.port n 1) (.port i slot) → i ≠ p ∧ i ≠ n)
    (hArgAwayOrRedex : ∀ e ls i slot, ArgS e ls → g.HasWire e (.port i slot) →
      (i = n ∧ slot = 2) ∨ (i ≠ p ∧ i ≠ n))
    (hArgRedexCycle : ∀ e ls, ArgS e ls → g.HasWire e (.port n 2) →
      ∀ k, ¬ CycleMod k → lGet ls k = [])
    (hArgStep : ∀ e ls i slot tag, ArgS e ls → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
      (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
      (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
      (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls)) ∧
                       (slot = 2 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
        (lPop (keyFn₁ i .dupPos) ls = none →
          Exp (keyFn₁ i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)))
    (hBodyAway : ∀ e d i slot, BodyS e d → g.HasWire e (.port i slot) →
      (i = p ∧ slot = 1 ∧ ∀ k, Exp k → (dGet d k).1 = (dGet d k).2) ∨ (i ≠ p ∧ i ≠ n))
    (hBodyStep : ∀ e d i slot tag, BodyS e d → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → BodyS (.port i 2) d) ∧
      (tag = .app → slot = 2 → BodyS (.port i 0) d ∧ BodyS (.port i 1) d) ∧
      (tag = .lapp → slot = 0 → BodyS (.port i 2) d ∧ BodyS (.port i 1) d) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → BodyS (.port i 1) d) ∧ (slot = 1 → BodyS (.port i 0) d)) ∧
      (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (dPush (keyFn₁ i .dupNeg) false d)) ∧
                       (slot = 2 → BodyS (.port i 0) (dPush (keyFn₁ i .dupNeg) true d))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b d', dPopLocal (keyFn₁ i .dupPos) d = some (b, d') → BodyS (.port i (if b then 2 else 1)) d') ∧
        (dPopLocal (keyFn₁ i .dupPos) d = none →
          BodyS (.port i 1) (dPopAmb (keyFn₁ i .dupPos) false d) ∧
          BodyS (.port i 2) (dPopAmb (keyFn₁ i .dupPos) true d))))
    (hBodyExpOfRedex : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
      ∀ e d i, BodyS e d → g.HasWire e (.port i 0) → (i, .dupPos) ∈ g.nodes →
        i ≠ p → i ≠ n → dPopLocal (keyFn₁ i .dupPos) d = none → Exp (keyFn₁ i .dupPos))
    (hBodyCycleOfRedex : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
      ∀ e d k, BodyS e d → (dGet d k).2 ≠ [] → CycleMod k)
    (hOverlapArg : ∀ eb dB i, BodyS eb dB → g.HasWire eb (.port i 0) → (i, .lam) ∈ g.nodes →
      ∀ ea lsA, ArgS ea lsA → g.HasWire ea (.port i 1) →
      ∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
      useStack₁ i = true ∧
      ∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧
        deltaDisjointOnKey (dGet dB k).1 (dGet dB k).2 (dGet dS k).1 (dGet dS k).2 (lGet lsA k) = true)
    (hOverlapBody : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
      ∀ eb dB i, BodyS eb dB → g.HasWire eb (.port i 0) → (i, .lam) ∈ g.nodes →
      ∀ eb' dB', BodyS eb' dB' → g.HasWire eb' (.port i 1) → i ≠ p →
      ∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
      useStack₁ i = true ∧
      ∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧
        deltaDisjointOnKey (dGet dB k).1 (dGet dB k).2 (dGet dS k).1 (dGet dS k).2 [] = true)
    (hGammaSeed : ∀ j, GammaN j → GammaReach j (.port j 2) [])
    (hGammaP1 : ∀ j, GammaN j → ∀ e d, GammaReach j e d → g.HasWire e (.port p 1) → GammaReach j (.port n 1) d)
    (hGammaStep : ∀ j, GammaN j → ∀ e d i slot tag, GammaReach j e d →
      g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes → i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → GammaReach j (.port i 2) d) ∧
      (tag = .app → slot = 2 → GammaReach j (.port i 0) d ∧ GammaReach j (.port i 1) d) ∧
      (tag = .lapp → slot = 0 → GammaReach j (.port i 2) d ∧ GammaReach j (.port i 1) d) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → GammaReach j (.port i 1) d) ∧ (slot = 1 → GammaReach j (.port i 0) d)) ∧
      (tag = .dupNeg → (slot = 1 → GammaReach j (.port i 0) (dPush (keyFn₁ i .dupNeg) false d)) ∧
                       (slot = 2 → GammaReach j (.port i 0) (dPush (keyFn₁ i .dupNeg) true d))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b d', dPopLocal (keyFn₁ i .dupPos) d = some (b, d') → GammaReach j (.port i (if b then 2 else 1)) d') ∧
        (dPopLocal (keyFn₁ i .dupPos) d = none →
          GammaReach j (.port i 1) (dPopAmb (keyFn₁ i .dupPos) false d) ∧
          GammaReach j (.port i 2) (dPopAmb (keyFn₁ i .dupPos) true d))))
    {Γ : List (Nat × FanStack K)} {stApp : FanStack K} {argFuel : Nat} {a : Term}
    (hFreshΓ : ∀ xst, (p, xst) ∉ Γ)
    (hGammaOkArg : ∀ ea lsA i, ArgS ea lsA → g.HasWire ea (.port i 1) → (i, .lam) ∈ g.nodes →
      useStack₁ i = true →
      (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
      ∀ xst, (i, xst) ∈ Γ →
        ∃ dG, DeltaRel dG xst stApp ∧
          (∃ k1, ¬ Exp k1 ∧ ¬ CycleMod k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 (lGet lsA k1) = true) ∧
          (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
            ∀ dGS, deltaComp dG dS = some dGS →
              ∃ k2, ¬ Exp k2 ∧ ¬ CycleMod k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 (lGet lsA k2) = true))
    (hGammaOkBody : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
      ∀ eb' dB' i, BodyS eb' dB' → g.HasWire eb' (.port i 1) → (i, .lam) ∈ g.nodes → i ≠ p →
      useStack₁ i = true →
      (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
      ∀ xst, (i, xst) ∈ Γ →
        ∃ dG, DeltaRel dG xst stApp ∧
          (∃ k1, ¬ Exp k1 ∧ ¬ CycleMod k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 [] = true) ∧
          (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
            ∀ dGS, deltaComp dG dS = some dGS →
              ∃ k2, ¬ Exp k2 ∧ ¬ CycleMod k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 [] = true))
    (argHit : rawStackRead useStack₁ g keyFn₁ argFuel Γ stApp (.port n 1) = some a)
    (hDevArg : ∀ (env' : List (Nat × FanStack K)) (st' : FanStack K) (e' : Endpoint) (v' : Term),
      (∀ xst, (p, xst) ∉ env') →
      (∀ i s, g.HasWire (.port n 1) (.port i s) → i ≠ p → i ≠ n → (IdentityBetaContext.after g p n).HasWire e' (.port i s)) →
      DeltaGammaInvArg GammaN GammaReach env' st' (.port n 1) →
      rawStackRead useStack₁ g keyFn₁ argFuel env' st' (.port n 1) = some v' →
      ∃ c w, Steps Term.Beta c v' w ∧
        ∃ fuel', rawStackRead useStack₂ (IdentityBetaContext.after g p n) keyFn₂ fuel' env' st' e' = some w)
    (fuel : Nat) (locals : List (Nat × FanStack K)) (d : StackDelta K) (st : FanStack K)
    (e e' : Endpoint) (t : Term)
    (hIn : BodyS e d)
    (hDelta : DeltaRel d stApp st)
    (hFreshLoc : ∀ xst, (p, xst) ∉ locals)
    (hLocalsBody : ∀ x xst, (x, xst) ∈ locals →
      ∃ eb dB, BodyS eb dB ∧ g.HasWire eb (.port x 0) ∧ (x, .lam) ∈ g.nodes ∧ DeltaRel dB stApp xst)
    (hGInvB : DeltaGammaInvArg GammaN GammaReach (locals ++ Γ) st e)
    (hLink : (g.HasWire e (.port p 1) → e' = e ∧ e.away p n) ∧
             (∀ i s, g.HasWire e (.port i s) → i ≠ p → i ≠ n → (IdentityBetaContext.after g p n).HasWire e' (.port i s)))
    (hit : rawStackRead useStack₁ g keyFn₁ fuel (locals ++ (p, stApp) :: Γ) st e = some t) :
    ∃ c w, Steps Term.Beta c (t.substitute (NativeBetaBodySubstitution.replacement a locals.length)) w ∧
      ∃ fuel', rawStackRead useStack₂ (IdentityBetaContext.after g p n) keyFn₂ fuel' (locals ++ Γ) st e' = some w := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have hRetain : ∀ {u w : Endpoint}, g.HasWire u w → u.away p n → w.away p n →
      (IdentityBetaContext.after g p n).HasWire u w := fun hw hu hwa =>
    hw.elim (fun m => .inl (contract_retains_wire m hu hwa)) (fun m => .inr (contract_retains_wire m hwa hu))
  have mkChildLink : ∀ (c : Endpoint), c.away p n →
      (g.HasWire c (.port p 1) → c = c ∧ c.away p n) ∧
      (∀ m s, g.HasWire c (.port m s) → m ≠ p → m ≠ n → (IdentityBetaContext.after g p n).HasWire c (.port m s)) :=
    fun c hc => ⟨fun _ => ⟨rfl, hc⟩, fun m s hw hmp hmn => hRetain hw hc ⟨hmp, hmn⟩⟩
  have hBodyAwaySimple : ∀ e d i slot, BodyS e d → g.HasWire e (.port i slot) →
      (i = p ∧ slot = 1) ∨ (i ≠ p ∧ i ≠ n) := fun e d i slot hS hw =>
    (hBodyAway e d i slot hS hw).elim (fun ⟨h1, h2, _⟩ => .inl ⟨h1, h2⟩) .inr
  induction fuel generalizing locals d st e e' t with
  | zero => cases hit
  | succ k ih =>
    rw [rawStackRead_succ] at hit
    unfold stackMove at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some target =>
      cases target with
      | pin _ => simp [hm] at hit
      | port i slot =>
        have w : g.HasWire e (.port i slot) := PassiveReadNormal.mate_wire hm
        simp only [hm] at hit
        rcases hBodyAway e d i slot hIn w with ⟨rfl, rfl, hExpId⟩ | ⟨hp, hn⟩
        · -- Binder leaf `(.port p 1)`: Stage 1 same-graph transfer + Stage 2 parallel development!
          rw [ReadbackSockets.label_of_mem reg live.2.1] at hit
          simp only [classify] at hit
          cases hpos : stackPositions useStack₁ (locals ++ (i, stApp) :: Γ) i st with
          | nil => simp [hpos] at hit
          | cons idx tl =>
            cases tl with
            | cons _ _ => simp [hpos] at hit
            | nil =>
              rw [hpos] at hit; dsimp only at hit; cases hit
              have hIdxEq : idx = locals.length := stackPositions_cut_eq useStack₁ hFreshLoc hFreshΓ hpos
              subst hIdxEq
              obtain ⟨rfl, heAway⟩ := hLink.1 w
              have hExpMatch : ∀ l, Exp l → lGet st l = lGet stApp l := by
                intro l hl
                obtain ⟨rem, hr0, hr1⟩ := hDelta l
                rw [hr1, hr0, hExpId l hl]
              have hArgHead : ∀ m s, g.HasWire (.port n 1) (.port m s) → m ≠ i → m ≠ n →
                  (IdentityBetaContext.after g i n).HasWire e' (.port m s) := fun m s hwm hmi hmn =>
                NativeResidualBetaNonDirect.seam wf live 1 (.inl rfl) w.symm hwm heAway ⟨hmi, hmn⟩
              have hLocAvArg : ∀ ea lsA m xst, ArgS ea lsA → g.HasWire ea (.port m 1) → (m, .lam) ∈ g.nodes →
                  (m, xst) ∈ locals →
                  useStack₁ m = true ∧ ∃ l, ¬ Exp l ∧ ¬ CycleMod l ∧ lGet xst l ≠ lGet lsA l ++ lGet st l := by
                intro ea lsA m xst hSa hwa hMLive hInLoc
                obtain ⟨eb, dB, hSb, hwb, _, hRelB⟩ := hLocalsBody m xst hInLoc
                obtain ⟨hUm, l, hNE, hNC, hKeyDisj⟩ := hOverlapArg eb dB m hSb hwb hMLive ea lsA hSa hwa e' d hIn w
                obtain ⟨remB, hAppB, hXstB⟩ := hRelB l
                obtain ⟨remS, hAppS, hSubS⟩ := hDelta l
                exact ⟨hUm, l, hNE, hNC, deltaDisjointOnKey_sound hAppB hXstB hAppS hSubS hKeyDisj⟩
              have hLocAvBody : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
                  ∀ eb' dB' m xst, BodyS eb' dB' → g.HasWire eb' (.port m 1) → (m, .lam) ∈ g.nodes → m ≠ i →
                  (m, xst) ∈ locals →
                  useStack₁ m = true ∧ ∃ l, ¬ Exp l ∧ ¬ CycleMod l ∧ lGet xst l ≠ lGet st l := by
                intro hHR eb' dB' m xst hSb' hwb' hMLive hmi hInLoc
                obtain ⟨eb, dB, hSb, hwb, _, hRelB⟩ := hLocalsBody m xst hInLoc
                obtain ⟨hUm, l, hNE, hNC, hKeyDisj⟩ := hOverlapBody hHR eb dB m hSb hwb hMLive eb' dB' hSb' hwb' hmi e' d hIn w
                obtain ⟨remB, hAppB, hXstB⟩ := hRelB l
                obtain ⟨remS, hAppS, hSubS⟩ := hDelta l
                exact ⟨hUm, l, hNE, hNC, by simpa using deltaDisjointOnKey_sound hAppB hXstB hAppS hSubS hKeyDisj⟩
              have hGamOkA : ∀ ea lsA m, ArgS ea lsA → g.HasWire ea (.port m 1) → (m, .lam) ∈ g.nodes →
                  useStack₁ m = true →
                  stackEq st stApp = true ∨
                  ∀ xst, (m, xst) ∈ Γ →
                    (∃ l, ¬ Exp l ∧ ¬ CycleMod l ∧ lGet xst l ≠ lGet lsA l ++ lGet stApp l) ∧
                    (∃ l, ¬ Exp l ∧ ¬ CycleMod l ∧ lGet xst l ≠ lGet lsA l ++ lGet st l) := by
                intro ea lsA m hSa hwa hMLive hUm
                rcases hGammaOkArg ea lsA m hSa hwa hMLive hUm with hIdAll | hSepAll
                · exact .inl (deltaRel_identity_stackEq hDelta (hIdAll e' d hIn w))
                · right; intro xst hMemG
                  obtain ⟨dG, hRelG, ⟨l1, hNE1, hNC1, hD1⟩, hPostAll⟩ := hSepAll xst hMemG
                  obtain ⟨remG1, hX1, hA1⟩ := hRelG l1
                  have hPre : lGet xst l1 ≠ lGet lsA l1 ++ lGet stApp l1 :=
                    deltaDisjointOnKey_sound (remB := lGet xst l1) rfl rfl hX1 hA1 hD1
                  obtain ⟨dGS, hCompEq, hRelGS⟩ := deltaComp_sound hRelG hDelta
                  obtain ⟨l2, hNE2, hNC2, hD2⟩ := hPostAll e' d hIn w dGS hCompEq
                  obtain ⟨remGS, hX2, hS2⟩ := hRelGS l2
                  have hPost : lGet xst l2 ≠ lGet lsA l2 ++ lGet st l2 :=
                    deltaDisjointOnKey_sound (remB := lGet xst l2) rfl rfl hX2 hS2 hD2
                  exact ⟨⟨l1, hNE1, hNC1, hPre⟩, ⟨l2, hNE2, hNC2, hPost⟩⟩
              have hGamOkB : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
                  ∀ eb' dB' m, BodyS eb' dB' → g.HasWire eb' (.port m 1) → (m, .lam) ∈ g.nodes → m ≠ i →
                  useStack₁ m = true →
                  stackEq st stApp = true ∨
                  ∀ xst, (m, xst) ∈ Γ →
                    (∃ l, ¬ Exp l ∧ ¬ CycleMod l ∧ lGet xst l ≠ lGet stApp l) ∧
                    (∃ l, ¬ Exp l ∧ ¬ CycleMod l ∧ lGet xst l ≠ lGet st l) := by
                intro hHR eb' dB' m hSb' hwb' hMLive hmi hUm
                rcases hGammaOkBody hHR eb' dB' m hSb' hwb' hMLive hmi hUm with hIdAll | hSepAll
                · exact .inl (deltaRel_identity_stackEq hDelta (hIdAll e' d hIn w))
                · right; intro xst hMemG
                  obtain ⟨dG, hRelG, ⟨l1, hNE1, hNC1, hD1⟩, hPostAll⟩ := hSepAll xst hMemG
                  obtain ⟨remG1, hX1, hA1⟩ := hRelG l1
                  have hPre : lGet xst l1 ≠ lGet stApp l1 := by
                    simpa using deltaDisjointOnKey_sound (remB := lGet xst l1) rfl rfl hX1 hA1 hD1
                  obtain ⟨dGS, hCompEq, hRelGS⟩ := deltaComp_sound hRelG hDelta
                  obtain ⟨l2, hNE2, hNC2, hD2⟩ := hPostAll e' d hIn w dGS hCompEq
                  obtain ⟨remGS, hX2, hS2⟩ := hRelGS l2
                  have hPost : lGet xst l2 ≠ lGet st l2 := by
                    simpa using deltaDisjointOnKey_sound (remB := lGet xst l2) rfl rfl hX2 hS2 hD2
                  exact ⟨⟨l1, hNE1, hNC1, hPre⟩, ⟨l2, hNE2, hNC2, hPost⟩⟩
              -- Stage 1: Transfer `argHit` in `g` from `(Γ, stApp)` to `(locals ++ Γ, st)`
              have hArgTr := stack_same_graph_transfer_arg_self_nested wf live keyFn₁
                ArgS BodyS Exp CycleMod hArgSeed hBodySeed hArgAwayOrRedex hArgRedexCycle hArgStep
                hBodyAwaySimple hBodyStep hBodyExpOfRedex hBodyCycleOfRedex
                locals Γ stApp st hFreshLoc hFreshΓ hLocAvArg hLocAvBody hGamOkA hGamOkB
                argFuel (.inArg []) [] [] stApp st (.port n 1) a
                (offShiftLocalRel_nil Exp stApp st) hExpMatch
                ⟨hArgSeed, fun l => ⟨lGet stApp l, rfl⟩,
                 fun l _ => ⟨[], rfl, rfl⟩, fun l _ _ => ⟨rfl, rfl⟩⟩
                argHit
              rw [List.nil_append, List.length_nil, shiftAbove_zero] at hArgTr
              -- Stage 2: Develop the transferred `arg` via strong-induction callback `hDevArg`!
              have hFreshAll : ∀ xst, (i, xst) ∉ locals ++ Γ := by
                intro xst hm'; rcases List.mem_append.mp hm' with hL | hG
                · exact hFreshLoc xst hL
                · exact hFreshΓ xst hG
              have hGInvArg : DeltaGammaInvArg GammaN GammaReach (locals ++ Γ) st (.port n 1) := by
                intro j hj xst hx
                obtain ⟨dj, hRj, hRelj⟩ := hGInvB j hj xst hx
                exact ⟨dj, hGammaP1 j hj e' dj hRj w, hRelj⟩
              obtain ⟨cA, wA, hBetaA, fA, hReadA⟩ := hDevArg (locals ++ Γ) st e' _ hFreshAll hArgHead hGInvArg hArgTr
              refine ⟨cA, wA, ?_, fA, hReadA⟩
              simpa only [Term.substitute, NativeBetaBodySubstitution.replacement_cut] using hBetaA
        · -- Surviving node `i ∉ {p, n}`
          cases hlab : Readback.label g i with
          | none =>
            simp only [hlab] at hit
            rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
          | some tag =>
            have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
            have hlt : i < g.nextId := g.lt_nextId_of_mem liveI
            have hNewW := hLink.2 i slot w hp hn
            have hNewM := stackMove_of_wire after keyFn₂ hNewW (contract_retains_node liveI hp hn) st
            rw [hKeySurv i .dupNeg hlt hp hn, hKeySurv i .dupPos hlt hp hn] at hNewM
            have hStep := hBodyStep e d i slot tag hIn w liveI hp hn
            simp only [hlab] at hit
            have gStepSame : ∀ c,
                (∀ j, GammaN j → ∀ dg, GammaReach j e dg → GammaReach j c dg) →
                DeltaGammaInvArg GammaN GammaReach (locals ++ Γ) st c := by
              intro c hStepC j hj xst hx
              obtain ⟨dg, hR, hRel⟩ := hGInvB j hj xst hx
              exact ⟨dg, hStepC j hj dg hR, hRel⟩
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
            | frc =>
              rcases slot with _ | s1
              · simp only [classify] at hit
                have hG' := gStepSame (.port i 1) (fun j hj dg hR => ((hGammaStep j hj e dg i 0 .frc hR w liveI hp hn).2.2.2.1 (.inl rfl)).1 rfl)
                obtain ⟨c, w', hB, f', hRec⟩ := ih locals d st (.port i 1) (.port i 1) t
                  ((hStep.2.2.2.1 (.inl rfl)).1 rfl) hDelta hFreshLoc hLocalsBody hG' (mkChildLink (.port i 1) ⟨hp, hn⟩) hit
                exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit
                  have hG' := gStepSame (.port i 0) (fun j hj dg hR => ((hGammaStep j hj e dg i 1 .frc hR w liveI hp hn).2.2.2.1 (.inl rfl)).2 rfl)
                  obtain ⟨c, w', hB, f', hRec⟩ := ih locals d st (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.1 (.inl rfl)).2 rfl) hDelta hFreshLoc hLocalsBody hG' (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
                · simp [classify] at hit
            | nfrcPos =>
              rcases slot with _ | s1
              · simp only [classify] at hit
                have hG' := gStepSame (.port i 1) (fun j hj dg hR => ((hGammaStep j hj e dg i 0 .nfrcPos hR w liveI hp hn).2.2.2.1 (.inr (.inl rfl))).1 rfl)
                obtain ⟨c, w', hB, f', hRec⟩ := ih locals d st (.port i 1) (.port i 1) t
                  ((hStep.2.2.2.1 (.inr (.inl rfl))).1 rfl) hDelta hFreshLoc hLocalsBody hG' (mkChildLink (.port i 1) ⟨hp, hn⟩) hit
                exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit
                  have hG' := gStepSame (.port i 0) (fun j hj dg hR => ((hGammaStep j hj e dg i 1 .nfrcPos hR w liveI hp hn).2.2.2.1 (.inr (.inl rfl))).2 rfl)
                  obtain ⟨c, w', hB, f', hRec⟩ := ih locals d st (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.1 (.inr (.inl rfl))).2 rfl) hDelta hFreshLoc hLocalsBody hG' (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
                · simp [classify] at hit
            | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [classify] at hit
                have hG' := gStepSame (.port i 1) (fun j hj dg hR => ((hGammaStep j hj e dg i 0 .nfrcNeg hR w liveI hp hn).2.2.2.1 (.inr (.inr rfl))).1 rfl)
                obtain ⟨c, w', hB, f', hRec⟩ := ih locals d st (.port i 1) (.port i 1) t
                  ((hStep.2.2.2.1 (.inr (.inr rfl))).1 rfl) hDelta hFreshLoc hLocalsBody hG' (mkChildLink (.port i 1) ⟨hp, hn⟩) hit
                exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
              · rcases s1 with _ | _
                · simp only [classify] at hit
                  have hG' := gStepSame (.port i 0) (fun j hj dg hR => ((hGammaStep j hj e dg i 1 .nfrcNeg hR w liveI hp hn).2.2.2.1 (.inr (.inr rfl))).2 rfl)
                  obtain ⟨c, w', hB, f', hRec⟩ := ih locals d st (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.1 (.inr (.inr rfl))).2 rfl) hDelta hFreshLoc hLocalsBody hG' (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hRec⟩
                · simp [classify] at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [classify] at hit
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hFreshLoc' : ∀ xst, (p, xst) ∉ (i, st) :: locals := by
                  intro xst hm'
                  rcases List.mem_cons.mp hm' with hEq | htl
                  · exact hp (Prod.mk.inj hEq).1.symm
                  · exact hFreshLoc xst htl
                have hLocBody' : ∀ x xst, (x, xst) ∈ (i, st) :: locals →
                    ∃ eb dB, BodyS eb dB ∧ g.HasWire eb (.port x 0) ∧ (x, .lam) ∈ g.nodes ∧ DeltaRel dB stApp xst := by
                  intro x xst hm'
                  rcases List.mem_cons.mp hm' with hEq | htl
                  · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                    exact ⟨e, d, hIn, w, liveI, hDelta⟩
                  · exact hLocalsBody x xst htl
                have hG' : DeltaGammaInvArg GammaN GammaReach (((i, st) :: locals) ++ Γ) st (.port i 2) := by
                  intro j hj xst hx
                  rw [List.cons_append] at hx
                  rcases List.mem_cons.mp hx with hEq | htl
                  · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                    exact ⟨[], hGammaSeed j hj, deltaRel_nil xst⟩
                  · obtain ⟨dg, hR, hRel⟩ := hGInvB j hj xst htl
                    exact ⟨dg, (hGammaStep j hj e dg i 0 .lam hR w liveI hp hn).1 rfl rfl, hRel⟩
                obtain ⟨c, w', hBeta, f', hRec⟩ := ih ((i, st) :: locals) d st (.port i 2) (.port i 2) body
                  (hStep.1 rfl rfl) hDelta hFreshLoc' hLocBody' hG' (mkChildLink (.port i 2) ⟨hp, hn⟩) hB
                refine ⟨c, .lam w', ?_, f' + 1, ?_⟩
                · simp only [Term.substitute, List.length_cons] at hBeta ⊢
                  exact beta_context Term.lam Term.Beta.body hBeta
                · rw [rawStackRead_succ, hNewM]
                  simp only [classify, List.cons_append] at hRec ⊢
                  rw [hRec]; rfl
              · rcases s1 with _ | _
                · simp only [classify] at hit
                  cases hpos : stackPositions useStack₁ (locals ++ (p, stApp) :: Γ) i st with
                  | nil => simp [hpos] at hit
                  | cons idx tl =>
                    cases tl with
                    | cons _ _ => simp [hpos] at hit
                    | nil =>
                      rw [hpos] at hit; dsimp only at hit; cases hit
                      obtain ⟨hNeLen, hDel⟩ := stackPositions_delete useStack₁ useStack₂ hp (hUseEq i hp) hpos
                      refine ⟨0, _, .nil, 1, ?_⟩
                      rw [rawStackRead_succ, hNewM]
                      simp only [classify, hDel, Term.substitute,
                        NativeBetaBodySubstitution.replacement_other a hNeLen]
                · simp [classify] at hit
            | app =>
              rcases slot with _ | s1
              · simp [classify] at hit
              · rcases s1 with _ | s2
                · simp [classify] at hit
                · rcases s2 with _ | _
                  · simp only [classify] at hit
                    obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                    obtain ⟨hS0, hS1⟩ := hStep.2.1 rfl rfl
                    have hG0 := gStepSame (.port i 0) (fun j hj dg hR => ((hGammaStep j hj e dg i 2 .app hR w liveI hp hn).2.1 rfl rfl).1)
                    have hG1 := gStepSame (.port i 1) (fun j hj dg hR => ((hGammaStep j hj e dg i 2 .app hR w liveI hp hn).2.1 rfl rfl).2)
                    obtain ⟨c1, fn', hBF, f1, rF⟩ := ih locals d st (.port i 0) (.port i 0) fn
                      hS0 hDelta hFreshLoc hLocalsBody hG0 (mkChildLink (.port i 0) ⟨hp, hn⟩) hF
                    obtain ⟨c2, arg', hBA, f2, rA⟩ := ih locals d st (.port i 1) (.port i 1) arg
                      hS1 hDelta hFreshLoc hLocalsBody hG1 (mkChildLink (.port i 1) ⟨hp, hn⟩) hA
                    refine ⟨c1 + c2, .app fn' arg',
                      NativeResidualBeta.append_steps
                        (beta_context (.app · _) Term.Beta.fn hBF)
                        (beta_context (.app fn') Term.Beta.arg hBA),
                      max f1 f2 + 1, ?_⟩
                    rw [rawStackRead_succ, hNewM]
                    simp only [classify,
                      rawStackRead_mono rF (Nat.le_max_left f1 f2),
                      rawStackRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some, Option.map_some]
                  · simp [classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [classify] at hit
                obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                obtain ⟨hS2, hS1⟩ := hStep.2.2.1 rfl rfl
                have hG2 := gStepSame (.port i 2) (fun j hj dg hR => ((hGammaStep j hj e dg i 0 .lapp hR w liveI hp hn).2.2.1 rfl rfl).1)
                have hG1 := gStepSame (.port i 1) (fun j hj dg hR => ((hGammaStep j hj e dg i 0 .lapp hR w liveI hp hn).2.2.1 rfl rfl).2)
                obtain ⟨c1, fn', hBF, f1, rF⟩ := ih locals d st (.port i 2) (.port i 2) fn
                  hS2 hDelta hFreshLoc hLocalsBody hG2 (mkChildLink (.port i 2) ⟨hp, hn⟩) hF
                obtain ⟨c2, arg', hBA, f2, rA⟩ := ih locals d st (.port i 1) (.port i 1) arg
                  hS1 hDelta hFreshLoc hLocalsBody hG1 (mkChildLink (.port i 1) ⟨hp, hn⟩) hA
                refine ⟨c1 + c2, .app fn' arg',
                  NativeResidualBeta.append_steps
                    (beta_context (.app · _) Term.Beta.fn hBF)
                    (beta_context (.app fn') Term.Beta.arg hBA),
                  max f1 f2 + 1, ?_⟩
                rw [rawStackRead_succ, hNewM]
                simp only [classify,
                  rawStackRead_mono rF (Nat.le_max_left f1 f2),
                  rawStackRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some, Option.map_some]
              · simp [classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · simp at hit
              · rcases s1 with _ | s2
                · simp only [beq_self_eq_true, ↓reduceIte] at hit
                  have hG' : DeltaGammaInvArg GammaN GammaReach (locals ++ Γ) (lPush (keyFn₁ i .dupNeg) false st) (.port i 0) := by
                    intro j hj xst hx
                    obtain ⟨dg, hR, hRel⟩ := hGInvB j hj xst hx
                    exact ⟨dPush (keyFn₁ i .dupNeg) false dg,
                      ((hGammaStep j hj e dg i 1 .dupNeg hR w liveI hp hn).2.2.2.2.1 rfl).1 rfl,
                      deltaRel_push hRel _ false⟩
                  obtain ⟨c, w', hB, f', hRec⟩ := ih locals (dPush (keyFn₁ i .dupNeg) false d)
                    (lPush (keyFn₁ i .dupNeg) false st) (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.2.1 rfl).1 rfl) (deltaRel_push hDelta _ false)
                    hFreshLoc hLocalsBody hG' (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa only [beq_self_eq_true, ↓reduceIte] using hRec⟩
                · rcases s2 with _ | _
                  · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                    have hG' : DeltaGammaInvArg GammaN GammaReach (locals ++ Γ) (lPush (keyFn₁ i .dupNeg) true st) (.port i 0) := by
                      intro j hj xst hx
                      obtain ⟨dg, hR, hRel⟩ := hGInvB j hj xst hx
                      exact ⟨dPush (keyFn₁ i .dupNeg) true dg,
                        ((hGammaStep j hj e dg i 2 .dupNeg hR w liveI hp hn).2.2.2.2.1 rfl).2 rfl,
                        deltaRel_push hRel _ true⟩
                    obtain ⟨c, w', hB, f', hRec⟩ := ih locals (dPush (keyFn₁ i .dupNeg) true d)
                      (lPush (keyFn₁ i .dupNeg) true st) (.port i 0) (.port i 0) t
                      ((hStep.2.2.2.2.1 rfl).2 rfl) (deltaRel_push hDelta _ true)
                      hFreshLoc hLocalsBody hG' (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                    exact ⟨c, w', hB, f' + 1,
                      by rw [rawStackRead_succ, hNewM]; simpa only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] using hRec⟩
                  · simp at hit
            | dupPos =>
              rcases slot with _ | _
              · simp only [beq_self_eq_true, ↓reduceIte] at hit
                cases hPop : lPop (keyFn₁ i .dupPos) st with
                | none => simp [hPop] at hit
                | some res =>
                  rcases res with ⟨b, st'⟩
                  simp only [hPop] at hit
                  have hG' : DeltaGammaInvArg GammaN GammaReach (locals ++ Γ) st' (.port i (if b then 2 else 1)) := by
                    intro j hj xst hx
                    obtain ⟨dg, hR, hRel⟩ := hGInvB j hj xst hx
                    cases hDL : dPopLocal (keyFn₁ i .dupPos) dg with
                    | some pr =>
                      rcases pr with ⟨b0, dg'⟩
                      obtain ⟨st1', hP1, hRel'⟩ := deltaRel_popLocal hRel hDL
                      rw [hPop] at hP1
                      rcases Prod.mk.inj (Option.some.inj hP1) with ⟨rfl, rfl⟩
                      exact ⟨dg', ((hGammaStep j hj e dg i 0 .dupPos hR w liveI hp hn).2.2.2.2.2 rfl rfl).1 b dg' hDL, hRel'⟩
                    | none =>
                      obtain ⟨hS1, hS2⟩ := ((hGammaStep j hj e dg i 0 .dupPos hR w liveI hp hn).2.2.2.2.2 rfl rfl).2 hDL
                      have hRel' := deltaRel_popAmb hRel hDL hPop
                      cases b with | false => exact ⟨_, hS1, hRel'⟩ | true => exact ⟨_, hS2, hRel'⟩
                  cases hDL : dPopLocal (keyFn₁ i .dupPos) d with
                  | some pr =>
                    rcases pr with ⟨b0, d'⟩
                    obtain ⟨st1', hPop1, hDelta'⟩ := deltaRel_popLocal hDelta hDL
                    rw [hPop] at hPop1
                    rcases Prod.mk.inj (Option.some.inj hPop1) with ⟨rfl, rfl⟩
                    obtain ⟨c, w', hB, f', hRec⟩ := ih locals d' st' (.port i (if b then 2 else 1))
                      (.port i (if b then 2 else 1)) t
                      ((hStep.2.2.2.2.2 rfl rfl).1 b d' hDL) hDelta' hFreshLoc hLocalsBody hG'
                      (mkChildLink (.port i (if b then 2 else 1)) ⟨hp, hn⟩) hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa only [beq_self_eq_true, ↓reduceIte, hPop] using hRec⟩
                  | none =>
                    obtain ⟨hS1, hS2⟩ := (hStep.2.2.2.2.2 rfl rfl).2 hDL
                    have hDelta' := deltaRel_popAmb hDelta hDL hPop
                    have hSb : BodyS (.port i (if b then 2 else 1)) (dPopAmb (keyFn₁ i .dupPos) b d) := by
                      cases b with | false => exact hS1 | true => exact hS2
                    obtain ⟨c, w', hB, f', hRec⟩ := ih locals (dPopAmb (keyFn₁ i .dupPos) b d) st'
                      (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) t
                      hSb hDelta' hFreshLoc hLocalsBody hG'
                      (mkChildLink (.port i (if b then 2 else 1)) ⟨hp, hn⟩) hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa only [beq_self_eq_true, ↓reduceIte, hPop] using hRec⟩
              · simp at hit

/-- **Core Parallel Self-Nested Argument β-Development Theorem
    (`stack_parallel_self_nested_beta_develop`)**:
    Strictly generalizes Track 32G's `stack_unbalanced_beta_develop` via strong induction on
    `fuel` so that active redexes `(p, n)` occurring inside their OWN argument (`argAway = false`)
    are developed in parallel across BOTH `body` AND arbitrarily nested occurrences inside `arg`! -/
theorem stack_parallel_self_nested_beta_develop [DecidableEq K]
    {useStack₁ useStack₂ : Nat → Bool}
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g p n .lam .app)
    (nonIdent : ¬ g.HasWire (.port p 1) (.port p 2))
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hUseEq : ∀ m, m ≠ p → useStack₂ m = useStack₁ m)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (ArgS : Endpoint → FanStack K → Prop)
    (BodyS : Endpoint → StackDelta K → Prop)
    (Exp CycleMod : K → Prop)
    (GammaN : Nat → Prop) (GammaReach : Nat → Endpoint → StackDelta K → Prop)
    (hArgSeed : ArgS (.port n 1) [])
    (hBodySeed : BodyS (.port p 2) [])
    (hArgHeadAway : ∀ i slot, g.HasWire (.port n 1) (.port i slot) → i ≠ p ∧ i ≠ n)
    (hArgAwayOrRedex : ∀ e ls i slot, ArgS e ls → g.HasWire e (.port i slot) →
      (i = n ∧ slot = 2) ∨ (i ≠ p ∧ i ≠ n))
    (hArgRedexCycle : ∀ e ls, ArgS e ls → g.HasWire e (.port n 2) →
      ∀ k, ¬ CycleMod k → lGet ls k = [])
    (hArgStep : ∀ e ls i slot tag, ArgS e ls → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
      (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
      (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
      (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls)) ∧
                       (slot = 2 → ArgS (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
        (lPop (keyFn₁ i .dupPos) ls = none →
          Exp (keyFn₁ i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)))
    (hBodyAway : ∀ e d i slot, BodyS e d → g.HasWire e (.port i slot) →
      (i = p ∧ slot = 1 ∧ ∀ k, Exp k → (dGet d k).1 = (dGet d k).2) ∨ (i ≠ p ∧ i ≠ n))
    (hBodyStep : ∀ e d i slot tag, BodyS e d → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → BodyS (.port i 2) d) ∧
      (tag = .app → slot = 2 → BodyS (.port i 0) d ∧ BodyS (.port i 1) d) ∧
      (tag = .lapp → slot = 0 → BodyS (.port i 2) d ∧ BodyS (.port i 1) d) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → BodyS (.port i 1) d) ∧ (slot = 1 → BodyS (.port i 0) d)) ∧
      (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (dPush (keyFn₁ i .dupNeg) false d)) ∧
                       (slot = 2 → BodyS (.port i 0) (dPush (keyFn₁ i .dupNeg) true d))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b d', dPopLocal (keyFn₁ i .dupPos) d = some (b, d') → BodyS (.port i (if b then 2 else 1)) d') ∧
        (dPopLocal (keyFn₁ i .dupPos) d = none →
          BodyS (.port i 1) (dPopAmb (keyFn₁ i .dupPos) false d) ∧
          BodyS (.port i 2) (dPopAmb (keyFn₁ i .dupPos) true d))))
    (hBodyExpOfRedex : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
      ∀ e d i, BodyS e d → g.HasWire e (.port i 0) → (i, .dupPos) ∈ g.nodes →
        i ≠ p → i ≠ n → dPopLocal (keyFn₁ i .dupPos) d = none → Exp (keyFn₁ i .dupPos))
    (hBodyCycleOfRedex : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
      ∀ e d k, BodyS e d → (dGet d k).2 ≠ [] → CycleMod k)
    (hOverlapArg : ∀ eb dB i, BodyS eb dB → g.HasWire eb (.port i 0) → (i, .lam) ∈ g.nodes →
      ∀ ea lsA, ArgS ea lsA → g.HasWire ea (.port i 1) →
      ∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
      useStack₁ i = true ∧
      ∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧
        deltaDisjointOnKey (dGet dB k).1 (dGet dB k).2 (dGet dS k).1 (dGet dS k).2 (lGet lsA k) = true)
    (hOverlapBody : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
      ∀ eb dB i, BodyS eb dB → g.HasWire eb (.port i 0) → (i, .lam) ∈ g.nodes →
      ∀ eb' dB', BodyS eb' dB' → g.HasWire eb' (.port i 1) → i ≠ p →
      ∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
      useStack₁ i = true ∧
      ∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧
        deltaDisjointOnKey (dGet dB k).1 (dGet dB k).2 (dGet dS k).1 (dGet dS k).2 [] = true)
    (hGammaSeed : ∀ j, GammaN j → GammaReach j (.port j 2) [])
    (hGammaP1 : ∀ j, GammaN j → ∀ e d, GammaReach j e d → g.HasWire e (.port p 1) → GammaReach j (.port n 1) d)
    (hGammaN2 : ∀ j, GammaN j → ∀ e d, GammaReach j e d → g.HasWire e (.port n 2) → GammaReach j (.port p 2) d)
    (hGammaStep : ∀ j, GammaN j → ∀ e d i slot tag, GammaReach j e d →
      g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes → i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → GammaReach j (.port i 2) d) ∧
      (tag = .app → slot = 2 → GammaReach j (.port i 0) d ∧ GammaReach j (.port i 1) d) ∧
      (tag = .lapp → slot = 0 → GammaReach j (.port i 2) d ∧ GammaReach j (.port i 1) d) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → GammaReach j (.port i 1) d) ∧ (slot = 1 → GammaReach j (.port i 0) d)) ∧
      (tag = .dupNeg → (slot = 1 → GammaReach j (.port i 0) (dPush (keyFn₁ i .dupNeg) false d)) ∧
                       (slot = 2 → GammaReach j (.port i 0) (dPush (keyFn₁ i .dupNeg) true d))) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b d', dPopLocal (keyFn₁ i .dupPos) d = some (b, d') → GammaReach j (.port i (if b then 2 else 1)) d') ∧
        (dPopLocal (keyFn₁ i .dupPos) d = none →
          GammaReach j (.port i 1) (dPopAmb (keyFn₁ i .dupPos) false d) ∧
          GammaReach j (.port i 2) (dPopAmb (keyFn₁ i .dupPos) true d))))
    (hScopedArg : ∀ ea lsA i, ArgS ea lsA → g.HasWire ea (.port i 1) → (i, .lam) ∈ g.nodes →
      useStack₁ i = true →
      (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
      (GammaN i ∧ ∀ eg dG, GammaReach i eg dG → g.HasWire eg (.port n 2) →
        (∃ k1, ¬ Exp k1 ∧ ¬ CycleMod k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 (lGet lsA k1) = true) ∧
        (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
          ∀ dGS, deltaComp dG dS = some dGS →
            ∃ k2, ¬ Exp k2 ∧ ¬ CycleMod k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 (lGet lsA k2) = true)))
    (hScopedBody : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
      ∀ eb' dB' i, BodyS eb' dB' → g.HasWire eb' (.port i 1) → (i, .lam) ∈ g.nodes → i ≠ p →
      useStack₁ i = true →
      (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
      (GammaN i ∧ ∀ eg dG, GammaReach i eg dG → g.HasWire eg (.port n 2) →
        (∃ k1, ¬ Exp k1 ∧ ¬ CycleMod k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 [] = true) ∧
        (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
          ∀ dGS, deltaComp dG dS = some dGS →
            ∃ k2, ¬ Exp k2 ∧ ¬ CycleMod k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 [] = true)))
    (fuel : Nat) (env : List (Nat × FanStack K)) (st : FanStack K) (e e' : Endpoint) (v : Term)
    (hFresh : ∀ xst, (p, xst) ∉ env)
    (hLink : (g.HasWire e (.port n 2) → e' = e ∧ e.away p n) ∧
             (g.HasWire e (.port p 0) → False) ∧
             (∀ i s, g.HasWire e (.port i s) → i ≠ p → i ≠ n → (IdentityBetaContext.after g p n).HasWire e' (.port i s)))
    (hGInv : DeltaGammaInvArg GammaN GammaReach env st e)
    (hit : rawStackRead useStack₁ g keyFn₁ fuel env st e = some v) :
    ∃ count w, Steps Term.Beta count v w ∧
      ∃ fuel', rawStackRead useStack₂ (IdentityBetaContext.after g p n) keyFn₂ fuel' env st e' = some w := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have hRetain : ∀ {u w : Endpoint}, g.HasWire u w → u.away p n → w.away p n →
      (IdentityBetaContext.after g p n).HasWire u w := fun hw hu hwa =>
    hw.elim (fun m => .inl (contract_retains_wire m hu hwa)) (fun m => .inr (contract_retains_wire m hwa hu))
  have mkAwayLink : ∀ (c : Endpoint), c.away p n →
      (g.HasWire c (.port n 2) → c = c ∧ c.away p n) ∧
      (g.HasWire c (.port p 0) → False) ∧
      (∀ i s, g.HasWire c (.port i s) → i ≠ p → i ≠ n → (IdentityBetaContext.after g p n).HasWire c (.port i s)) := by
    intro c hc
    refine ⟨fun _ => ⟨rfl, hc⟩, fun hw => ?_, fun i s hw hip hin => hRetain hw hc ⟨hip, hin⟩⟩
    have eq := other_unique reg hw.symm live.2.2.2.2.2
    rw [eq] at hc; exact hc.2 rfl
  induction fuel using Nat.strongRecOn generalizing env st e e' v with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      rw [rawStackRead_succ] at hit
      unfold stackMove at hit
      cases hm : Readback.mate g e with
      | none => simp [hm] at hit
      | some target =>
        cases target with
        | pin _ => simp [hm] at hit
        | port i slot =>
          have w : g.HasWire e (.port i slot) := PassiveReadNormal.mate_wire hm
          simp only [hm] at hit
          by_cases hp : i = p
          · subst i
            rw [ReadbackSockets.label_of_mem reg live.2.1] at hit
            rcases slot with _ | s1
            · exact (hLink.2.1 w).elim
            · rcases s1 with _ | _
              · simp only [classify] at hit
                have hNil : stackPositions useStack₁ env p st = [] :=
                  stackPositions_nil_of_forall_ne useStack₁ (fun x hx eq => hFresh x.2 (by rcases x with ⟨a, b⟩; cases eq; exact hx))
                simp [hNil] at hit
              · simp [classify] at hit
          · by_cases hn : i = n
            · subst i
              rw [ReadbackSockets.label_of_mem reg live.2.2.1] at hit
              rcases slot with _ | s1
              · simp [classify] at hit
              · rcases s1 with _ | s2
                · simp [classify] at hit
                · rcases s2 with _ | _
                  · simp only [classify] at hit
                    obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                    cases k with
                    | zero => cases hF
                    | succ k1 =>
                      obtain ⟨rfl, hAway⟩ := hLink.1 w
                      have hFnM : stackMove g keyFn₁ (.port n 0) st = (.abstraction p, st) := by
                        rw [stackMove_of_wire reg keyFn₁ live.2.2.2.2.2.symm live.2.1 st]; rfl
                      rw [rawStackRead_succ, hFnM] at hF; dsimp only at hF
                      obtain ⟨b, hBody, rfl⟩ := Option.map_eq_some_iff.mp hF
                      have hGammaOkA : ∀ ea lsA m, ArgS ea lsA → g.HasWire ea (.port m 1) → (m, .lam) ∈ g.nodes →
                          useStack₁ m = true →
                          (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
                          ∀ xst, (m, xst) ∈ env →
                            ∃ dG, DeltaRel dG xst st ∧
                              (∃ k1, ¬ Exp k1 ∧ ¬ CycleMod k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 (lGet lsA k1) = true) ∧
                              (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
                                ∀ dGS, deltaComp dG dS = some dGS →
                                  ∃ k2, ¬ Exp k2 ∧ ¬ CycleMod k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 (lGet lsA k2) = true) := by
                        intro ea lsA m hSa hwa hMLive hUm
                        rcases hScopedArg ea lsA m hSa hwa hMLive hUm with hIdAll | ⟨hGN, hSepAll⟩
                        · exact .inl hIdAll
                        · right; intro xst hInEnv
                          obtain ⟨dG, hRG, hRelG⟩ := hGInv m hGN xst hInEnv
                          obtain ⟨hPre, hPost⟩ := hSepAll e' dG hRG w
                          exact ⟨dG, hRelG, hPre, hPost⟩
                      have hGammaOkB : (∃ er lsr, ArgS er lsr ∧ g.HasWire er (.port n 2)) →
                          ∀ eb' dB' m, BodyS eb' dB' → g.HasWire eb' (.port m 1) → (m, .lam) ∈ g.nodes → m ≠ p →
                          useStack₁ m = true →
                          (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
                          ∀ xst, (m, xst) ∈ env →
                            ∃ dG, DeltaRel dG xst st ∧
                              (∃ k1, ¬ Exp k1 ∧ ¬ CycleMod k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 [] = true) ∧
                              (∀ es dS, BodyS es dS → g.HasWire es (.port p 1) →
                                ∀ dGS, deltaComp dG dS = some dGS →
                                  ∃ k2, ¬ Exp k2 ∧ ¬ CycleMod k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 [] = true) := by
                        intro hHR eb' dB' m hSb' hwb' hMLive hmp hUm
                        rcases hScopedBody hHR eb' dB' m hSb' hwb' hMLive hmp hUm with hIdAll | ⟨hGN, hSepAll⟩
                        · exact .inl hIdAll
                        · right; intro xst hInEnv
                          obtain ⟨dG, hRG, hRelG⟩ := hGInv m hGN xst hInEnv
                          obtain ⟨hPre, hPost⟩ := hSepAll e' dG hRG w
                          exact ⟨dG, hRelG, hPre, hPost⟩
                      have hGInvBody : DeltaGammaInvArg GammaN GammaReach ([] ++ env) st (.port p 2) := by
                        intro j hj xst hx
                        obtain ⟨dG, hRG, hRelG⟩ := hGInv j hj xst hx
                        exact ⟨dG, hGammaN2 j hj e' dG hRG w, hRelG⟩
                      have hBodyLink : (g.HasWire (.port p 2) (.port p 1) → e' = .port p 2 ∧ (Endpoint.port p 2).away p n) ∧
                          (∀ m s, g.HasWire (.port p 2) (.port m s) → m ≠ p → m ≠ n →
                            (IdentityBetaContext.after g p n).HasWire e' (.port m s)) :=
                        ⟨fun hw => (nonIdent hw.symm).elim,
                         fun m s hw hmp hmn =>
                           (NativeResidualBetaNonDirect.seam wf live 2 (.inr rfl) hw w.symm ⟨hmp, hmn⟩ hAway).symm⟩
                      have hDevArg : ∀ (env' : List (Nat × FanStack K)) (st' : FanStack K) (e'' : Endpoint) (v' : Term),
                          (∀ xst, (p, xst) ∉ env') →
                          (∀ m s, g.HasWire (.port n 1) (.port m s) → m ≠ p → m ≠ n →
                            (IdentityBetaContext.after g p n).HasWire e'' (.port m s)) →
                          DeltaGammaInvArg GammaN GammaReach env' st' (.port n 1) →
                          rawStackRead useStack₁ g keyFn₁ (k1 + 1) env' st' (.port n 1) = some v' →
                          ∃ c w, Steps Term.Beta c v' w ∧
                            ∃ fuel', rawStackRead useStack₂ (IdentityBetaContext.after g p n) keyFn₂ fuel' env' st' e'' = some w := by
                        intro env' st' e'' v' hFr' hHead' hGI' hHit'
                        have hL' : (g.HasWire (.port n 1) (.port n 2) → e'' = .port n 1 ∧ (Endpoint.port n 1).away p n) ∧
                                   (g.HasWire (.port n 1) (.port p 0) → False) ∧
                                   (∀ m s, g.HasWire (.port n 1) (.port m s) → m ≠ p → m ≠ n →
                                     (IdentityBetaContext.after g p n).HasWire e'' (.port m s)) :=
                          ⟨fun hw => ((hArgHeadAway n 2 hw).2 rfl).elim,
                           fun hw => (hArgHeadAway p 0 hw).1 rfl,
                           hHead'⟩
                        exact ih (k1 + 1) (Nat.lt_succ_self (k1 + 1)) env' st' (.port n 1) e'' v' hFr' hL' hGI' hHit'
                      obtain ⟨cPost, wPost, hBetaPost, f', hPost⟩ := stack_body_substitute_delta_parallel
                        wf live keyFn₁ keyFn₂ hUseEq hKeySurv ArgS BodyS Exp CycleMod GammaN GammaReach
                        hArgSeed hBodySeed hArgHeadAway hArgAwayOrRedex hArgRedexCycle hArgStep
                        hBodyAway hBodyStep hBodyExpOfRedex hBodyCycleOfRedex hOverlapArg hOverlapBody
                        hGammaSeed hGammaP1 hGammaStep hFresh hGammaOkA hGammaOkB hA hDevArg
                        k1 [] [] st (.port p 2) e' b hBodySeed (deltaRel_nil st)
                        (fun _ hm => nomatch hm) (fun _ _ hm => nomatch hm) hGInvBody hBodyLink hBody
                      rw [List.nil_append] at hPost
                      exact ⟨1 + cPost, wPost,
                        NativeResidualBeta.append_steps (.cons (.contract b arg) .nil) hBetaPost, f', hPost⟩
                  · simp [classify] at hit
            · -- Surviving node `i ∉ {p, n}`
              cases hlab : Readback.label g i with
              | none =>
                simp only [hlab] at hit
                rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
              | some tag =>
                have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
                have hlt : i < g.nextId := g.lt_nextId_of_mem liveI
                have hNewW := hLink.2.2 i slot w hp hn
                have hNewM := stackMove_of_wire after keyFn₂ hNewW (contract_retains_node liveI hp hn) st
                rw [hKeySurv i .dupNeg hlt hp hn, hKeySurv i .dupPos hlt hp hn] at hNewM
                simp only [hlab] at hit
                have gStepSame : ∀ c,
                    (∀ j, GammaN j → ∀ d, GammaReach j e d → GammaReach j c d) →
                    DeltaGammaInvArg GammaN GammaReach env st c := by
                  intro c hStepC j hj xst hx
                  obtain ⟨d, hR, hRel⟩ := hGInv j hj xst hx
                  exact ⟨d, hStepC j hj d hR, hRel⟩
                cases tag with
                | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
                | frc =>
                  rcases slot with _ | s1
                  · simp only [classify] at hit
                    have hG' := gStepSame (.port i 1) (fun j hj d hR => ((hGammaStep j hj e d i 0 .frc hR w liveI hp hn).2.2.2.1 (.inl rfl)).1 rfl)
                    obtain ⟨c, w', hB, f', hR⟩ := ih k (Nat.lt_succ_self k) env st (.port i 1) (.port i 1) v hFresh (mkAwayLink _ ⟨hp, hn⟩) hG' hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                  · rcases s1 with _ | _
                    · simp only [classify] at hit
                      have hG' := gStepSame (.port i 0) (fun j hj d hR => ((hGammaStep j hj e d i 1 .frc hR w liveI hp hn).2.2.2.1 (.inl rfl)).2 rfl)
                      obtain ⟨c, w', hB, f', hR⟩ := ih k (Nat.lt_succ_self k) env st (.port i 0) (.port i 0) v hFresh (mkAwayLink _ ⟨hp, hn⟩) hG' hit
                      exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                    · simp [classify] at hit
                | nfrcPos =>
                  rcases slot with _ | s1
                  · simp only [classify] at hit
                    have hG' := gStepSame (.port i 1) (fun j hj d hR => ((hGammaStep j hj e d i 0 .nfrcPos hR w liveI hp hn).2.2.2.1 (.inr (.inl rfl))).1 rfl)
                    obtain ⟨c, w', hB, f', hR⟩ := ih k (Nat.lt_succ_self k) env st (.port i 1) (.port i 1) v hFresh (mkAwayLink _ ⟨hp, hn⟩) hG' hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                  · rcases s1 with _ | _
                    · simp only [classify] at hit
                      have hG' := gStepSame (.port i 0) (fun j hj d hR => ((hGammaStep j hj e d i 1 .nfrcPos hR w liveI hp hn).2.2.2.1 (.inr (.inl rfl))).2 rfl)
                      obtain ⟨c, w', hB, f', hR⟩ := ih k (Nat.lt_succ_self k) env st (.port i 0) (.port i 0) v hFresh (mkAwayLink _ ⟨hp, hn⟩) hG' hit
                      exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                    · simp [classify] at hit
                | nfrcNeg =>
                  rcases slot with _ | s1
                  · simp only [classify] at hit
                    have hG' := gStepSame (.port i 1) (fun j hj d hR => ((hGammaStep j hj e d i 0 .nfrcNeg hR w liveI hp hn).2.2.2.1 (.inr (.inr rfl))).1 rfl)
                    obtain ⟨c, w', hB, f', hR⟩ := ih k (Nat.lt_succ_self k) env st (.port i 1) (.port i 1) v hFresh (mkAwayLink _ ⟨hp, hn⟩) hG' hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                  · rcases s1 with _ | _
                    · simp only [classify] at hit
                      have hG' := gStepSame (.port i 0) (fun j hj d hR => ((hGammaStep j hj e d i 1 .nfrcNeg hR w liveI hp hn).2.2.2.1 (.inr (.inr rfl))).2 rfl)
                      obtain ⟨c, w', hB, f', hR⟩ := ih k (Nat.lt_succ_self k) env st (.port i 0) (.port i 0) v hFresh (mkAwayLink _ ⟨hp, hn⟩) hG' hit
                      exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa [classify] using hR⟩
                    · simp [classify] at hit
                | lam =>
                  rcases slot with _ | s1
                  · simp only [classify] at hit
                    obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                    have hFresh' : ∀ xst, (p, xst) ∉ (i, st) :: env := by
                      intro xst hm'
                      rcases List.mem_cons.mp hm' with hEq | htl
                      · exact hp (Prod.mk.inj hEq).1.symm
                      · exact hFresh xst htl
                    have hG' : DeltaGammaInvArg GammaN GammaReach ((i, st) :: env) st (.port i 2) := by
                      intro j hj xst hx
                      rcases List.mem_cons.mp hx with hEq | htl
                      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                        exact ⟨[], hGammaSeed j hj, deltaRel_nil xst⟩
                      · obtain ⟨d, hR, hRel⟩ := hGInv j hj xst htl
                        exact ⟨d, (hGammaStep j hj e d i 0 .lam hR w liveI hp hn).1 rfl rfl, hRel⟩
                    obtain ⟨c, b', hBeta, f', hR⟩ := ih k (Nat.lt_succ_self k) ((i, st) :: env) st (.port i 2) (.port i 2) body hFresh' (mkAwayLink _ ⟨hp, hn⟩) hG' hB
                    exact ⟨c, .lam b', beta_context Term.lam Term.Beta.body hBeta, f' + 1,
                      by rw [rawStackRead_succ, hNewM]; simp only [classify, hR, Option.map_some]⟩
                  · rcases s1 with _ | _
                    · simp only [classify] at hit
                      have hEqPos : stackPositions useStack₂ env i st = stackPositions useStack₁ env i st := by
                        simp [stackPositions, hUseEq i hp]
                      exact ⟨0, v, .nil, 1, by rw [rawStackRead_succ, hNewM]; simpa [classify, hEqPos] using hit⟩
                    · simp [classify] at hit
                | app =>
                  rcases slot with _ | s1
                  · simp [classify] at hit
                  · rcases s1 with _ | s2
                    · simp [classify] at hit
                    · rcases s2 with _ | _
                      · simp only [classify] at hit
                        obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                        obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                        have hG0 := gStepSame (.port i 0) (fun j hj d hR => ((hGammaStep j hj e d i 2 .app hR w liveI hp hn).2.1 rfl rfl).1)
                        have hG1 := gStepSame (.port i 1) (fun j hj d hR => ((hGammaStep j hj e d i 2 .app hR w liveI hp hn).2.1 rfl rfl).2)
                        obtain ⟨c1, fn', hBF, f1, rF⟩ := ih k (Nat.lt_succ_self k) env st (.port i 0) (.port i 0) fn hFresh (mkAwayLink _ ⟨hp, hn⟩) hG0 hF
                        obtain ⟨c2, arg', hBA, f2, rA⟩ := ih k (Nat.lt_succ_self k) env st (.port i 1) (.port i 1) arg hFresh (mkAwayLink _ ⟨hp, hn⟩) hG1 hA
                        exact ⟨c1 + c2, .app fn' arg',
                          NativeResidualBeta.append_steps
                            (beta_context (.app · arg) Term.Beta.fn hBF)
                            (beta_context (.app fn') Term.Beta.arg hBA),
                          max f1 f2 + 1,
                          by rw [rawStackRead_succ, hNewM]
                             simp only [classify,
                               rawStackRead_mono rF (Nat.le_max_left f1 f2),
                               rawStackRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some, Option.map_some]⟩
                      · simp [classify] at hit
                | lapp =>
                  rcases slot with _ | _
                  · simp only [classify] at hit
                    obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                    have hG2 := gStepSame (.port i 2) (fun j hj d hR => ((hGammaStep j hj e d i 0 .lapp hR w liveI hp hn).2.2.1 rfl rfl).1)
                    have hG1 := gStepSame (.port i 1) (fun j hj d hR => ((hGammaStep j hj e d i 0 .lapp hR w liveI hp hn).2.2.1 rfl rfl).2)
                    obtain ⟨c1, fn', hBF, f1, rF⟩ := ih k (Nat.lt_succ_self k) env st (.port i 2) (.port i 2) fn hFresh (mkAwayLink _ ⟨hp, hn⟩) hG2 hF
                    obtain ⟨c2, arg', hBA, f2, rA⟩ := ih k (Nat.lt_succ_self k) env st (.port i 1) (.port i 1) arg hFresh (mkAwayLink _ ⟨hp, hn⟩) hG1 hA
                    exact ⟨c1 + c2, .app fn' arg',
                      NativeResidualBeta.append_steps
                        (beta_context (.app · arg) Term.Beta.fn hBF)
                        (beta_context (.app fn') Term.Beta.arg hBA),
                      max f1 f2 + 1,
                      by rw [rawStackRead_succ, hNewM]
                         simp only [classify,
                           rawStackRead_mono rF (Nat.le_max_left f1 f2),
                           rawStackRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some, Option.map_some]⟩
                  · simp [classify] at hit
                | dupNeg =>
                  rcases slot with _ | s1
                  · simp at hit
                  · rcases s1 with _ | s2
                    · simp only [beq_self_eq_true, ↓reduceIte] at hit
                      have hG' : DeltaGammaInvArg GammaN GammaReach env (lPush (keyFn₁ i .dupNeg) false st) (.port i 0) := by
                        intro j hj xst hx
                        obtain ⟨d, hR, hRel⟩ := hGInv j hj xst hx
                        exact ⟨dPush (keyFn₁ i .dupNeg) false d,
                          ((hGammaStep j hj e d i 1 .dupNeg hR w liveI hp hn).2.2.2.2.1 rfl).1 rfl,
                          deltaRel_push hRel _ false⟩
                      obtain ⟨c, w', hB, f', hR⟩ := ih k (Nat.lt_succ_self k) env _ (.port i 0) (.port i 0) v hFresh (mkAwayLink _ ⟨hp, hn⟩) hG' hit
                      exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa only [beq_self_eq_true, ↓reduceIte] using hR⟩
                    · rcases s2 with _ | _
                      · simp only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hit
                        have hG' : DeltaGammaInvArg GammaN GammaReach env (lPush (keyFn₁ i .dupNeg) true st) (.port i 0) := by
                          intro j hj xst hx
                          obtain ⟨d, hR, hRel⟩ := hGInv j hj xst hx
                          exact ⟨dPush (keyFn₁ i .dupNeg) true d,
                            ((hGammaStep j hj e d i 2 .dupNeg hR w liveI hp hn).2.2.2.2.1 rfl).2 rfl,
                            deltaRel_push hRel _ true⟩
                        obtain ⟨c, w', hB, f', hR⟩ := ih k (Nat.lt_succ_self k) env _ (.port i 0) (.port i 0) v hFresh (mkAwayLink _ ⟨hp, hn⟩) hG' hit
                        exact ⟨c, w', hB, f' + 1,
                          by rw [rawStackRead_succ, hNewM]; simpa only [show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] using hR⟩
                      · simp at hit
                | dupPos =>
                  rcases slot with _ | _
                  · simp only [beq_self_eq_true, ↓reduceIte] at hit
                    cases hPop : lPop (keyFn₁ i .dupPos) st with
                    | none => simp [hPop] at hit
                    | some pr =>
                      rcases pr with ⟨b, st'⟩
                      simp only [hPop] at hit
                      have hG' : DeltaGammaInvArg GammaN GammaReach env st' (.port i (if b then 2 else 1)) := by
                        intro j hj xst hx
                        obtain ⟨d, hR, hRel⟩ := hGInv j hj xst hx
                        cases hDL : dPopLocal (keyFn₁ i .dupPos) d with
                        | some res =>
                          rcases res with ⟨b0, d'⟩
                          obtain ⟨st1', hP1, hRel'⟩ := deltaRel_popLocal hRel hDL
                          rw [hPop] at hP1
                          rcases Prod.mk.inj (Option.some.inj hP1) with ⟨rfl, rfl⟩
                          exact ⟨d', ((hGammaStep j hj e d i 0 .dupPos hR w liveI hp hn).2.2.2.2.2 rfl rfl).1 b d' hDL, hRel'⟩
                        | none =>
                          obtain ⟨hS1, hS2⟩ := ((hGammaStep j hj e d i 0 .dupPos hR w liveI hp hn).2.2.2.2.2 rfl rfl).2 hDL
                          have hRel' := deltaRel_popAmb hRel hDL hPop
                          cases b with | false => exact ⟨_, hS1, hRel'⟩ | true => exact ⟨_, hS2, hRel'⟩
                      obtain ⟨c, w', hB, f', hR⟩ := ih k (Nat.lt_succ_self k) env st' (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) v hFresh (mkAwayLink _ ⟨hp, hn⟩) hG' hit
                      exact ⟨c, w', hB, f' + 1, by rw [rawStackRead_succ, hNewM]; simpa only [beq_self_eq_true, ↓reduceIte, hPop] using hR⟩
                  · simp at hit

private theorem mem_fst_of_lGet_ne_nil [DecidableEq K] {ls : FanStack K} {k : K}
    (h : lGet ls k ≠ []) : k ∈ ls.map Prod.fst := by
  unfold lGet at h
  cases hl : ls.lookup k with
  | none => simp [hl] at h
  | some bs => exact List.mem_map.mpr ⟨(k, bs), mem_of_lookup_some hl, rfl⟩

private theorem mem_fst_of_dGet_snd_ne_nil [DecidableEq K] {d : StackDelta K} {k : K}
    (h : (dGet d k).2 ≠ []) : k ∈ d.map Prod.fst := by
  unfold dGet at h
  cases hl : d.lookup k with
  | none => simp [hl] at h
  | some pr => exact List.mem_map.mpr ⟨(k, pr), dMem_of_lookup_some hl, rfl⟩

/-- **Step-Level Parallel Self-Nested Argument β-Development
    (`step_stack_arg_self_nested_beta`)**:
    Closes Sprint 32 Track 32G's #1 explicit open frontier (`argAway = false`: active redex
    `(p, n)` occurring inside its OWN argument under a distinct fan stack)! -/
theorem step_stack_arg_self_nested_beta {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} {sc sc' : List Nat} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hCheck : checkStackArgSelfNestedBeta r sc f = some sc')
    (input : stackReadWith (fun m => sc.contains m) r v) :
    ∃ count w, Steps Term.Beta count v w ∧ stackReadWith (fun m => sc'.contains m) s w := by
  have hWf := reference_compiled_wellFormed ct pre
  have hReg := Regular.of_wellFormed hWf
  have hBefore : f.before = r.net := by cases fire; rfl
  unfold checkStackArgSelfNestedBeta at hCheck
  split at hCheck
  · next hCond =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCond
    rcases hCond with ⟨hAct, hNotIdB⟩
    have hNonIdent : ¬ r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2) := by
      unfold isIdentityBeta at hNotIdB
      simp only [hAct, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff] at hNotIdB
      rw [hBefore] at hNotIdB
      exact fun hw => hw.elim
        (fun m => Bool.noConfusion ((List.contains_iff_mem.mpr m).symm.trans hNotIdB.1))
        (fun m => Bool.noConfusion ((List.contains_iff_mem.mpr m).symm.trans hNotIdB.2))
    let p := f.positiveId
    let n := f.negativeId
    let pairA := expandBetaArgFast r p n 128 64 [(.port n 1, [])] [(.port n 1, [])] []
    let argS := pairA.1
    let argExp := pairA.2
    let bodyS := expandWorklist (betaBodyStepDelta r p n) 128 64 [(.port p 2, [])] [(.port p 2, [])]
    let argClosed := argS.contains (.port n 1, []) && argS.all fun s =>
      let (kids, ks) := betaArgStep r p n s
      kids.all (argS.contains ·) && ks.all (argExp.contains ·)
    let bodyClosed := bodyS.contains (.port p 2, []) && bodyS.all fun s =>
      (betaBodyStepDelta r p n s).all (bodyS.contains ·)
    let argHeadAway :=
      match Readback.mate r.net (.port n 1) with
      | some (.port i _) => i != p && i != n
      | _ => true
    let argAwayOrRedex := argS.all fun (e, _) =>
      match Readback.mate r.net e with
      | some (.port i s) => (i == n && s == 2) || (i != p && i != n)
      | _ => true
    let argRedexHits := argS.filterMap fun (e, ls) =>
      match Readback.mate r.net e with | some (.port i 2) => if i == n then some ls else none | _ => none
    let bodyExp := bodyS.flatMap fun (e, d) =>
      match Readback.mate r.net e with
      | some (.port i 0) =>
        if i != p && i != n && Readback.label r.net i == some .dupPos then
          let k := labelKey r i .dupPos
          match dPopLocal k d with | none => [k] | some _ => []
        else []
      | _ => []
    let allExp := cond argRedexHits.isEmpty argExp (argExp ++ bodyExp)
    let cycleMod :=
      cond argRedexHits.isEmpty []
        ((argRedexHits.flatMap fun ls => ls.map Prod.fst) ++
         (bodyS.flatMap fun (_, d) => d.map Prod.fst))
    let bannedKeys := allExp ++ cycleMod
    let bodyAway := bodyS.all fun (e, d) =>
      match Readback.mate r.net e with
      | some (.port i s) =>
        if i == p && s == 1 then allExp.all (fun k => (dGet d k).1 == (dGet d k).2)
        else i != p && i != n
      | _ => true
    let substSites := bodyS.filterMap fun (e, d) =>
      match Readback.mate r.net e with | some (.port i 1) => if i == p then some d else none | _ => none
    let argBinders := argS.filterMap fun (e, lsA) =>
      match Readback.mate r.net e with
      | some (.port i 1) => if Readback.label r.net i == some .lam then some (i, lsA) else none
      | _ => none
    let bodyBinders :=
      cond argRedexHits.isEmpty [] <|
        bodyS.filterMap fun (e, _) =>
          match Readback.mate r.net e with
          | some (.port i 1) =>
            if i != p && Readback.label r.net i == some .lam then some (i, ([] : FanStack (Option ForkKey))) else none
          | _ => none
    let allSubBinders := argBinders ++ bodyBinders
    let bodyLams := bodyS.filterMap fun (e, dB) =>
      match Readback.mate r.net e with
      | some (.port i 0) => if Readback.label r.net i == some .lam then some (i, dB) else none
      | _ => none
    let overlap := dedupNat (bodyLams.filterMap fun (i, _) =>
      if allSubBinders.any (fun (j, _) => j == i) then some i else none)
    let scoped' := dedupNat (sc ++ overlap)
    let overlapOk := overlap.all fun i =>
      (sc.contains i || isDeltaBalancedLam r i) &&
      (bodyLams.all fun (j, dB) =>
        if j == i then
          substSites.all fun dS =>
            allSubBinders.all fun (k, lsA) =>
              if k == i then deltaDisjointOff bannedKeys dB dS lsA else true
        else true)
    let scopedArgOk := allSubBinders.all fun (i, lsA) =>
      if scoped'.contains i then
        substSites.all deltaIsIdentity || checkGammaSepArg r i p n bannedKeys substSites lsA
      else true
    have hIf : (if (argClosed && bodyClosed && argHeadAway && argAwayOrRedex && bodyAway && overlapOk && scopedArgOk) = true then
        some (scoped'.filter (· != p)) else none) = some sc' := hCheck
    cases hAll : (argClosed && bodyClosed && argHeadAway && argAwayOrRedex && bodyAway && overlapOk && scopedArgOk) with
    | false => simp [hAll] at hIf
    | true =>
      simp only [hAll, ↓reduceIte, Option.some.injEq] at hIf
      subst hIf
      simp only [argClosed, bodyClosed, argAwayOrRedex, bodyAway, overlapOk, scopedArgOk,
        Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hAll
      rcases hAll with ⟨⟨⟨⟨⟨⟨⟨hArgSeed, hArgCl⟩, ⟨hBodySeed, hBodyCl⟩⟩, hHeadAw⟩, hArgAwR⟩, hBodyAw⟩, hOverlapB⟩, hScopedArgB⟩
      have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
          labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
      have hUp : stackReadWith (fun m => scoped'.contains m) r v := by
        have hBal : ∀ x ∈ overlap, sc.contains x = true ∨ isDeltaBalancedLam r x = true := by
          intro x hx
          have hxOk := (hOverlapB x hx).1
          rcases Bool.or_eq_true_iff.mp hxOk with hIn | hB
          · exact .inl (List.contains_iff_mem.mpr (List.contains_iff_mem.mp hIn))
          · exact .inr hB
        have hUp1 := upgrade_list_delta_balanced (fun m => sc.contains m) overlap hBal input
        refine useStack_ext ?_ hUp1
        intro m
        apply Bool.eq_iff_iff.mpr
        simp only [scoped', Bool.or_eq_true, List.contains_iff_mem, mem_dedupNat, List.mem_append]
        exact Or.comm
      let ArgS : Endpoint → FanStack (Option ForkKey) → Prop := fun e ls => (e, ls) ∈ argS
      let BodyS : Endpoint → StackDelta (Option ForkKey) → Prop := fun e d => (e, d) ∈ bodyS
      let Exp : Option ForkKey → Prop := fun k => k ∈ allExp
      let CycleMod : Option ForkKey → Prop := fun k => k ∈ cycleMod
      let GammaReach : Nat → Endpoint → StackDelta (Option ForkKey) → Prop := fun j e d =>
        (e, d) ∈ expandWorklist (lamReachStepDeltaArg r p n) 128 64 [(.port j 2, [])] [(.port j 2, [])]
      let GammaN : Nat → Prop := fun j =>
        let stS := expandWorklist (lamReachStepDeltaArg r p n) 128 64 [(.port j 2, [])] [(.port j 2, [])]
        (stS.contains (.port j 2, []) && stS.all fun st => (lamReachStepDeltaArg r p n st).all (stS.contains ·)) = true
      have hArgRedexNonEmpty : (∃ er lsr, ArgS er lsr ∧ r.net.HasWire er (.port n 2)) → argRedexHits.isEmpty = false := by
        rintro ⟨er, lsr, hIn, hw⟩
        have hMem : lsr ∈ argRedexHits :=
          List.mem_filterMap.mpr ⟨(er, lsr), hIn, by simp [ReadbackSockets.mate_of_wire hReg hw]⟩
        cases hE : argRedexHits.isEmpty with
        | false => rfl
        | true => rw [List.isEmpty_iff.mp hE] at hMem; cases hMem
      have hNotBanned : ∀ k, bannedKeys.contains k = false → ¬ Exp k ∧ ¬ CycleMod k := by
        intro k hb
        have hNotM : k ∉ bannedKeys := fun hm => Bool.noConfusion ((List.contains_iff_mem.mpr hm).symm.trans hb)
        rw [List.mem_append] at hNotM
        exact ⟨fun h1 => hNotM (.inl h1), fun h2 => hNotM (.inr h2)⟩
      have hHA : ∀ i slot, r.net.HasWire (.port n 1) (.port i slot) → i ≠ p ∧ i ≠ n := by
        intro i slot hw
        dsimp only [argHeadAway] at hHeadAw
        rw [ReadbackSockets.mate_of_wire hReg hw] at hHeadAw
        simpa [Bool.and_eq_true, bne_iff_ne] using hHeadAw
      have hAAR : ∀ e ls i slot, ArgS e ls → r.net.HasWire e (.port i slot) →
          (i = n ∧ slot = 2) ∨ (i ≠ p ∧ i ≠ n) := by
        intro e ls i slot hIn hw
        have h := hArgAwR (e, ls) hIn; dsimp only at h
        rw [ReadbackSockets.mate_of_wire hReg hw] at h
        simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] using h
      have hARC : ∀ e ls, ArgS e ls → r.net.HasWire e (.port n 2) →
          ∀ k, ¬ CycleMod k → lGet ls k = [] := by
        intro e ls hIn hw k hNC
        have hNE := hArgRedexNonEmpty ⟨e, ls, hIn, hw⟩
        have hMemHit : ls ∈ argRedexHits :=
          List.mem_filterMap.mpr ⟨(e, ls), hIn, by simp [ReadbackSockets.mate_of_wire hReg hw]⟩
        by_cases hEmpty : lGet ls k = []
        · exact hEmpty
        · exfalso; apply hNC
          show k ∈ cycleMod
          simp only [cycleMod, hNE, cond_false, List.mem_append, List.mem_flatMap]
          exact .inl ⟨ls, hMemHit, mem_fst_of_lGet_ne_nil hEmpty⟩
      have hArgExpSub : ∀ k, k ∈ argExp → Exp k := by
        intro k hk
        show k ∈ allExp
        dsimp only [allExp]
        cases argRedexHits.isEmpty with
        | true => exact hk
        | false => rw [cond_false, List.mem_append]; exact .inl hk
      have hAS : ∀ e ls i slot tag, ArgS e ls → r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes →
          i ≠ p → i ≠ n →
          (tag = .lam → slot = 0 → ArgS (.port i 2) ls) ∧
          (tag = .app → slot = 2 → ArgS (.port i 0) ls ∧ ArgS (.port i 1) ls) ∧
          (tag = .lapp → slot = 0 → ArgS (.port i 2) ls ∧ ArgS (.port i 1) ls) ∧
          ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
            (slot = 0 → ArgS (.port i 1) ls) ∧ (slot = 1 → ArgS (.port i 0) ls)) ∧
          (tag = .dupNeg → (slot = 1 → ArgS (.port i 0) (lPush (labelKey r i .dupNeg) false ls)) ∧
                           (slot = 2 → ArgS (.port i 0) (lPush (labelKey r i .dupNeg) true ls))) ∧
          (tag = .dupPos → slot = 0 →
            (∀ b ls', lPop (labelKey r i .dupPos) ls = some (b, ls') → ArgS (.port i (if b then 2 else 1)) ls') ∧
            (lPop (labelKey r i .dupPos) ls = none →
              Exp (labelKey r i .dupPos) ∧ ArgS (.port i 1) ls ∧ ArgS (.port i 2) ls)) := by
        intro e ls i slot tag hIn hw liveI hp hn
        have hC := hArgCl (e, ls) hIn
        have hne : (i == p || i == n) = false := by simp [hp, hn]
        simp only [betaArgStep, ReadbackSockets.mate_of_wire hReg hw, hne, Bool.false_eq_true,
          ↓reduceIte, ReadbackSockets.label_of_mem hReg liveI] at hC
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl rfl; exact hC.1 _ (by simp)
        · rintro rfl rfl; exact ⟨hC.1 _ (by simp), hC.1 _ (by simp)⟩
        · rintro rfl rfl; exact ⟨hC.1 _ (by simp), hC.1 _ (by simp)⟩
        · intro hT; rcases hT with rfl | rfl | rfl <;>
            exact ⟨fun hs => by subst hs; exact hC.1 _ (by simp), fun hs => by subst hs; exact hC.1 _ (by simp)⟩
        · rintro rfl; exact ⟨fun hs => by subst hs; exact hC.1 _ (by simp), fun hs => by subst hs; exact hC.1 _ (by simp)⟩
        · rintro rfl rfl
          refine ⟨fun b ls' hpop => ?_, fun hpop => ?_⟩
          · simp only [hpop] at hC; exact hC.1 _ (by simp)
          · simp only [hpop] at hC; exact ⟨hArgExpSub _ (hC.2 _ (by simp)), hC.1 _ (by simp), hC.1 _ (by simp)⟩
      have hBA : ∀ e d i slot, BodyS e d → r.net.HasWire e (.port i slot) →
          (i = p ∧ slot = 1 ∧ ∀ k, Exp k → (dGet d k).1 = (dGet d k).2) ∨ (i ≠ p ∧ i ≠ n) := by
        intro e d i slot hIn hw
        have h := hBodyAw (e, d) hIn; dsimp only at h
        rw [ReadbackSockets.mate_of_wire hReg hw] at h; dsimp only at h
        by_cases hLeaf : i = p ∧ slot = 1
        · rcases hLeaf with ⟨rfl, rfl⟩
          simp only [beq_self_eq_true, and_self, ↓reduceIte, List.all_eq_true, beq_iff_eq] at h
          exact .inl ⟨rfl, rfl, h⟩
        · have hLeafF : ¬ ((i == p) = true ∧ (slot == 1) = true) := by
            simp only [beq_iff_eq]; exact hLeaf
          simp only [hLeafF, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h
          exact .inr h
      have hBS : ∀ e d i slot tag, BodyS e d → r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes →
          i ≠ p → i ≠ n →
          (tag = .lam → slot = 0 → BodyS (.port i 2) d) ∧
          (tag = .app → slot = 2 → BodyS (.port i 0) d ∧ BodyS (.port i 1) d) ∧
          (tag = .lapp → slot = 0 → BodyS (.port i 2) d ∧ BodyS (.port i 1) d) ∧
          ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
            (slot = 0 → BodyS (.port i 1) d) ∧ (slot = 1 → BodyS (.port i 0) d)) ∧
          (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (dPush (labelKey r i .dupNeg) false d)) ∧
                           (slot = 2 → BodyS (.port i 0) (dPush (labelKey r i .dupNeg) true d))) ∧
          (tag = .dupPos → slot = 0 →
            (∀ b d', dPopLocal (labelKey r i .dupPos) d = some (b, d') → BodyS (.port i (if b then 2 else 1)) d') ∧
            (dPopLocal (labelKey r i .dupPos) d = none →
              BodyS (.port i 1) (dPopAmb (labelKey r i .dupPos) false d) ∧
              BodyS (.port i 2) (dPopAmb (labelKey r i .dupPos) true d))) := by
        intro e d i slot tag hIn hw liveI hp hn
        have hC := hBodyCl (e, d) hIn
        have hne : (i == p || i == n) = false := by simp [hp, hn]
        simp only [betaBodyStepDelta, ReadbackSockets.mate_of_wire hReg hw, hne, Bool.false_eq_true,
          ↓reduceIte, ReadbackSockets.label_of_mem hReg liveI] at hC
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl rfl; exact hC _ (by simp)
        · rintro rfl rfl; exact ⟨hC _ (by simp), hC _ (by simp)⟩
        · rintro rfl rfl; exact ⟨hC _ (by simp), hC _ (by simp)⟩
        · intro hT; rcases hT with rfl | rfl | rfl <;>
            exact ⟨fun hs => by subst hs; exact hC _ (by simp), fun hs => by subst hs; exact hC _ (by simp)⟩
        · rintro rfl; exact ⟨fun hs => by subst hs; exact hC _ (by simp), fun hs => by subst hs; exact hC _ (by simp)⟩
        · rintro rfl rfl
          refine ⟨fun b d' hpop => ?_, fun hpop => ?_⟩
          · simp only [hpop] at hC; exact hC _ (by simp)
          · simp only [hpop] at hC; exact ⟨hC _ (by simp), hC _ (by simp)⟩
      have hBE : (∃ er lsr, ArgS er lsr ∧ r.net.HasWire er (.port n 2)) →
          ∀ e d i, BodyS e d → r.net.HasWire e (.port i 0) → (i, .dupPos) ∈ r.net.nodes →
            i ≠ p → i ≠ n → dPopLocal (labelKey r i .dupPos) d = none → Exp (labelKey r i .dupPos) := by
        intro hHR e d i hIn hw liveI hp hn hDL
        have hNE := hArgRedexNonEmpty hHR
        show labelKey r i .dupPos ∈ allExp
        simp only [allExp, hNE, cond_false, List.mem_append]
        right
        rw [List.mem_flatMap]
        refine ⟨(e, d), hIn, ?_⟩
        simp [ReadbackSockets.mate_of_wire hReg hw, ReadbackSockets.label_of_mem hReg liveI, hp, hn, hDL]
      have hBC : (∃ er lsr, ArgS er lsr ∧ r.net.HasWire er (.port n 2)) →
          ∀ e d k, BodyS e d → (dGet d k).2 ≠ [] → CycleMod k := by
        intro hHR e d k hIn hNeNil
        have hNE := hArgRedexNonEmpty hHR
        show k ∈ cycleMod
        simp only [cycleMod, hNE, cond_false, List.mem_append, List.mem_flatMap]
        exact .inr ⟨(e, d), hIn, mem_fst_of_dGet_snd_ne_nil hNeNil⟩
      have hOverlapSub : ∀ eb dB i, BodyS eb dB → r.net.HasWire eb (.port i 0) → (i, .lam) ∈ r.net.nodes →
          ∀ lsA, (i, lsA) ∈ allSubBinders →
          ∀ es dS, BodyS es dS → r.net.HasWire es (.port p 1) →
          scoped'.contains i = true ∧
          ∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧
            deltaDisjointOnKey (dGet dB k).1 (dGet dB k).2 (dGet dS k).1 (dGet dS k).2 (lGet lsA k) = true := by
        intro eb dB i hSb hwb hILive lsA hMemSub es dS hSs hws
        have hMemBL : (i, dB) ∈ bodyLams :=
          List.mem_filterMap.mpr ⟨(eb, dB), hSb, by
            simp [ReadbackSockets.mate_of_wire hReg hwb, ReadbackSockets.label_of_mem hReg hILive]⟩
        have hMemSS : dS ∈ substSites :=
          List.mem_filterMap.mpr ⟨(es, dS), hSs, by simp [ReadbackSockets.mate_of_wire hReg hws]⟩
        have hMemOv : i ∈ overlap := by
          rw [mem_dedupNat, List.mem_filterMap]
          refine ⟨(i, dB), hMemBL, ?_⟩
          have hAny : allSubBinders.any (fun (j, _) => j == i) = true :=
            List.any_eq_true.mpr ⟨(i, lsA), hMemSub, by simp⟩
          simp [hAny]
        have hInSc' : scoped'.contains i = true := by
          rw [List.contains_iff_mem, mem_dedupNat, List.mem_append]; exact .inr hMemOv
        have hOvI := (hOverlapB i hMemOv).2 (i, dB) hMemBL
        simp only [beq_self_eq_true, ↓reduceIte, List.all_eq_true] at hOvI
        have hOvS := hOvI dS hMemSS
        have hDisj := hOvS (i, lsA) hMemSub
        simp only [beq_self_eq_true, ↓reduceIte] at hDisj
        unfold deltaDisjointOff at hDisj
        obtain ⟨k, _, hKCond⟩ := List.any_eq_true.mp hDisj
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hKCond
        obtain ⟨hNE, hNC⟩ := hNotBanned k hKCond.1
        exact ⟨hInSc', k, hNE, hNC, hKCond.2⟩
      have hOvArg : ∀ eb dB i, BodyS eb dB → r.net.HasWire eb (.port i 0) → (i, .lam) ∈ r.net.nodes →
          ∀ ea lsA, ArgS ea lsA → r.net.HasWire ea (.port i 1) →
          ∀ es dS, BodyS es dS → r.net.HasWire es (.port p 1) →
          scoped'.contains i = true ∧
          ∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧
            deltaDisjointOnKey (dGet dB k).1 (dGet dB k).2 (dGet dS k).1 (dGet dS k).2 (lGet lsA k) = true := by
        intro eb dB i hSb hwb hILive ea lsA hSa hwa es dS hSs hws
        have hMemAB : (i, lsA) ∈ allSubBinders := List.mem_append_left _ <|
          List.mem_filterMap.mpr ⟨(ea, lsA), hSa, by
            simp [ReadbackSockets.mate_of_wire hReg hwa, ReadbackSockets.label_of_mem hReg hILive]⟩
        exact hOverlapSub eb dB i hSb hwb hILive lsA hMemAB es dS hSs hws
      have hOvBody : (∃ er lsr, ArgS er lsr ∧ r.net.HasWire er (.port n 2)) →
          ∀ eb dB i, BodyS eb dB → r.net.HasWire eb (.port i 0) → (i, .lam) ∈ r.net.nodes →
          ∀ eb' dB', BodyS eb' dB' → r.net.HasWire eb' (.port i 1) → i ≠ p →
          ∀ es dS, BodyS es dS → r.net.HasWire es (.port p 1) →
          scoped'.contains i = true ∧
          ∃ k, ¬ Exp k ∧ ¬ CycleMod k ∧
            deltaDisjointOnKey (dGet dB k).1 (dGet dB k).2 (dGet dS k).1 (dGet dS k).2 [] = true := by
        intro hHR eb dB i hSb hwb hILive eb' dB' hSb' hwb' hip es dS hSs hws
        have hNE := hArgRedexNonEmpty hHR
        have hMemBB : (i, ([] : FanStack (Option ForkKey))) ∈ allSubBinders := List.mem_append_right _ <| by
          simp only [bodyBinders, hNE, cond_false, List.mem_filterMap]
          exact ⟨(eb', dB'), hSb', by simp [ReadbackSockets.mate_of_wire hReg hwb', ReadbackSockets.label_of_mem hReg hILive, hip]⟩
        exact hOverlapSub eb dB i hSb hwb hILive [] hMemBB es dS hSs hws
      have hGSeed : ∀ j, GammaN j → GammaReach j (.port j 2) [] := by
        intro j hj; simp only [GammaN, Bool.and_eq_true, List.contains_iff_mem] at hj; exact hj.1
      have hGP1 : ∀ j, GammaN j → ∀ e d, GammaReach j e d → r.net.HasWire e (.port p 1) → GammaReach j (.port n 1) d := by
        intro j hj e d hIn hw
        simp only [GammaN, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hj
        have hC := hj.2 (e, d) hIn
        simp only [lamReachStepDeltaArg, ReadbackSockets.mate_of_wire hReg hw, beq_self_eq_true, ↓reduceIte] at hC
        exact hC _ (by simp)
      have hGN2 : ∀ j, GammaN j → ∀ e d, GammaReach j e d → r.net.HasWire e (.port n 2) → GammaReach j (.port p 2) d := by
        intro j hj e d hIn hw
        have hnp : n ≠ p := by cases fire with | @fire _ _ _ _ _ cut _ => exact cut.1.symm
        simp only [GammaN, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hj
        have hC := hj.2 (e, d) hIn
        simp only [lamReachStepDeltaArg, ReadbackSockets.mate_of_wire hReg hw,
          beq_eq_false_iff_ne.mpr hnp, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hC
        exact hC _ (by simp)
      have hGStep : ∀ j, GammaN j → ∀ e d i slot tag, GammaReach j e d →
          r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes → i ≠ p → i ≠ n →
          (tag = .lam → slot = 0 → GammaReach j (.port i 2) d) ∧
          (tag = .app → slot = 2 → GammaReach j (.port i 0) d ∧ GammaReach j (.port i 1) d) ∧
          (tag = .lapp → slot = 0 → GammaReach j (.port i 2) d ∧ GammaReach j (.port i 1) d) ∧
          ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
            (slot = 0 → GammaReach j (.port i 1) d) ∧ (slot = 1 → GammaReach j (.port i 0) d)) ∧
          (tag = .dupNeg → (slot = 1 → GammaReach j (.port i 0) (dPush (labelKey r i .dupNeg) false d)) ∧
                           (slot = 2 → GammaReach j (.port i 0) (dPush (labelKey r i .dupNeg) true d))) ∧
          (tag = .dupPos → slot = 0 →
            (∀ b d', dPopLocal (labelKey r i .dupPos) d = some (b, d') → GammaReach j (.port i (if b then 2 else 1)) d') ∧
            (dPopLocal (labelKey r i .dupPos) d = none →
              GammaReach j (.port i 1) (dPopAmb (labelKey r i .dupPos) false d) ∧
              GammaReach j (.port i 2) (dPopAmb (labelKey r i .dupPos) true d))) := by
        intro j hj e d i slot tag hIn hw liveI hp hn
        simp only [GammaN, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hj
        have hC := hj.2 (e, d) hIn
        simp only [lamReachStepDeltaArg, ReadbackSockets.mate_of_wire hReg hw,
          beq_eq_false_iff_ne.mpr hp, beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true,
          ↓reduceIte, ReadbackSockets.label_of_mem hReg liveI] at hC
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl rfl; exact hC _ (by simp)
        · rintro rfl rfl; exact ⟨hC _ (by simp), hC _ (by simp)⟩
        · rintro rfl rfl; exact ⟨hC _ (by simp), hC _ (by simp)⟩
        · intro hT; rcases hT with rfl | rfl | rfl <;>
            exact ⟨fun hs => by subst hs; exact hC _ (by simp), fun hs => by subst hs; exact hC _ (by simp)⟩
        · rintro rfl; exact ⟨fun hs => by subst hs; exact hC _ (by simp), fun hs => by subst hs; exact hC _ (by simp)⟩
        · rintro rfl rfl
          refine ⟨fun b d' hpop => ?_, fun hpop => ?_⟩
          · simp only [hpop] at hC; exact hC _ (by simp)
          · simp only [hpop] at hC; exact ⟨hC _ (by simp), hC _ (by simp)⟩
      have hScSub : ∀ i lsA, (i, lsA) ∈ allSubBinders → scoped'.contains i = true →
          (∀ es dS, BodyS es dS → r.net.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
          (GammaN i ∧ ∀ eg dG, GammaReach i eg dG → r.net.HasWire eg (.port n 2) →
            (∃ k1, ¬ Exp k1 ∧ ¬ CycleMod k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 (lGet lsA k1) = true) ∧
            (∀ es dS, BodyS es dS → r.net.HasWire es (.port p 1) →
              ∀ dGS, deltaComp dG dS = some dGS →
                ∃ k2, ¬ Exp k2 ∧ ¬ CycleMod k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 (lGet lsA k2) = true)) := by
        intro i lsA hMemSub hInSc
        have h := hScopedArgB (i, lsA) hMemSub
        have hInMem : i ∈ scoped' := List.contains_iff_mem.mp hInSc
        dsimp only at h
        rw [if_pos hInMem] at h
        rcases Bool.or_eq_true_iff.mp h with hIdAll | hSep
        · left; intro es dS hSs hws
          have hMemSS : dS ∈ substSites :=
            List.mem_filterMap.mpr ⟨(es, dS), hSs, by simp [ReadbackSockets.mate_of_wire hReg hws]⟩
          exact List.all_eq_true.mp hIdAll dS hMemSS
        · right
          unfold checkGammaSepArg at hSep
          simp only [Bool.and_eq_true] at hSep
          refine ⟨by simpa [GammaN, Bool.and_eq_true] using hSep.1, ?_⟩
          intro eg dG hRG hwg
          have hMemHN : dG ∈ (expandWorklist (lamReachStepDeltaArg r p n) 128 64 [(.port i 2, [])] [(.port i 2, [])]).filterMap fun (e, d) =>
              match Readback.mate r.net e with | some (.port j 2) => if j == n then some d else none | _ => none :=
            List.mem_filterMap.mpr ⟨(eg, dG), hRG, by simp [ReadbackSockets.mate_of_wire hReg hwg]⟩
          have hHitOk := List.all_eq_true.mp hSep.2 dG hMemHN
          obtain ⟨hD1B, hPostB⟩ := Bool.and_eq_true_iff.mp hHitOk
          constructor
          · unfold deltaDisjointOff at hD1B
            obtain ⟨k1, _, hK1⟩ := List.any_eq_true.mp hD1B
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hK1
            obtain ⟨hNE1, hNC1⟩ := hNotBanned k1 hK1.1
            exact ⟨k1, hNE1, hNC1, hK1.2⟩
          · intro es dS hSs hws dGS hCompEq
            have hMemSS : dS ∈ substSites :=
              List.mem_filterMap.mpr ⟨(es, dS), hSs, by simp [ReadbackSockets.mate_of_wire hReg hws]⟩
            have hPostS := List.all_eq_true.mp hPostB dS hMemSS
            rw [hCompEq] at hPostS
            unfold deltaDisjointOff at hPostS
            obtain ⟨k2, _, hK2⟩ := List.any_eq_true.mp hPostS
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hK2
            obtain ⟨hNE2, hNC2⟩ := hNotBanned k2 hK2.1
            exact ⟨k2, hNE2, hNC2, hK2.2⟩
      have hScArg : ∀ ea lsA i, ArgS ea lsA → r.net.HasWire ea (.port i 1) → (i, .lam) ∈ r.net.nodes →
          scoped'.contains i = true →
          (∀ es dS, BodyS es dS → r.net.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
          (GammaN i ∧ ∀ eg dG, GammaReach i eg dG → r.net.HasWire eg (.port n 2) →
            (∃ k1, ¬ Exp k1 ∧ ¬ CycleMod k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 (lGet lsA k1) = true) ∧
            (∀ es dS, BodyS es dS → r.net.HasWire es (.port p 1) →
              ∀ dGS, deltaComp dG dS = some dGS →
                ∃ k2, ¬ Exp k2 ∧ ¬ CycleMod k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 (lGet lsA k2) = true)) := by
        intro ea lsA i hSa hwa hILive hInSc
        have hMemAB : (i, lsA) ∈ allSubBinders := List.mem_append_left _ <|
          List.mem_filterMap.mpr ⟨(ea, lsA), hSa, by
            simp [ReadbackSockets.mate_of_wire hReg hwa, ReadbackSockets.label_of_mem hReg hILive]⟩
        exact hScSub i lsA hMemAB hInSc
      have hScBody : (∃ er lsr, ArgS er lsr ∧ r.net.HasWire er (.port n 2)) →
          ∀ eb' dB' i, BodyS eb' dB' → r.net.HasWire eb' (.port i 1) → (i, .lam) ∈ r.net.nodes → i ≠ p →
          scoped'.contains i = true →
          (∀ es dS, BodyS es dS → r.net.HasWire es (.port p 1) → deltaIsIdentity dS = true) ∨
          (GammaN i ∧ ∀ eg dG, GammaReach i eg dG → r.net.HasWire eg (.port n 2) →
            (∃ k1, ¬ Exp k1 ∧ ¬ CycleMod k1 ∧ deltaDisjointOnKey [] [] (dGet dG k1).1 (dGet dG k1).2 [] = true) ∧
            (∀ es dS, BodyS es dS → r.net.HasWire es (.port p 1) →
              ∀ dGS, deltaComp dG dS = some dGS →
                ∃ k2, ¬ Exp k2 ∧ ¬ CycleMod k2 ∧ deltaDisjointOnKey [] [] (dGet dGS k2).1 (dGet dGS k2).2 [] = true)) := by
        intro hHR eb' dB' i hSb' hwb' hILive hip hInSc
        have hNE := hArgRedexNonEmpty hHR
        have hMemBB : (i, ([] : FanStack (Option ForkKey))) ∈ allSubBinders := List.mem_append_right _ <| by
          simp only [bodyBinders, hNE, cond_false, List.mem_filterMap]
          exact ⟨(eb', dB'), hSb', by simp [ReadbackSockets.mate_of_wire hReg hwb', ReadbackSockets.label_of_mem hReg hILive, hip]⟩
        exact hScSub i [] hMemBB hInSc
      have hUseDrop : ∀ m, m ≠ p → (scoped'.filter (· != p)).contains m = scoped'.contains m := by
        intro m hm
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem, List.mem_filter, bne_iff_ne]
        exact ⟨fun h => h.1, fun h => ⟨h, hm⟩⟩
      cases fire with
      | @fire i j a b rhs cut rule =>
        have ha : a = .lam := congrArg Action.positive hAct
        have hb : b = .app := congrArg Action.negative hAct
        subst ha; subst hb
        rw [IdentityBetaContext.native_patch] at rule; cases rule
        obtain ⟨fuel, hit⟩ := hUp
        have hRet : ∀ {u w : Endpoint}, r.net.HasWire u w → u.away i j → w.away i j →
            (IdentityBetaContext.after r.net i j).HasWire u w := fun hw hu hwa =>
          hw.elim (fun m => .inl (contract_retains_wire m hu hwa)) (fun m => .inr (contract_retains_wire m hwa hu))
        have hRootLink :
            (r.net.HasWire (.pin 0) (.port j 2) → (.pin 0 : Endpoint) = .pin 0 ∧ (Endpoint.pin 0).away i j) ∧
            (r.net.HasWire (.pin 0) (.port i 0) → False) ∧
            (∀ m s', r.net.HasWire (.pin 0) (.port m s') → m ≠ i → m ≠ j →
              (IdentityBetaContext.after r.net i j).HasWire (.pin 0) (.port m s')) := by
          refine ⟨fun _ => ⟨rfl, trivial⟩, fun hw => ?_, fun m s' hw hmi hmj => hRet hw trivial ⟨hmi, hmj⟩⟩
          have eq := other_unique hReg hw.symm cut.2.2.2.2.2
          cases eq
        exact stack_parallel_self_nested_beta_develop hWf cut hNonIdent (labelKey r) _ hUseDrop hSurv
          ArgS BodyS Exp CycleMod GammaN GammaReach hArgSeed hBodySeed hHA hAAR hARC hAS
          hBA hBS hBE hBC hOvArg hOvBody hGSeed hGP1 hGN2 hGStep hScArg hScBody
          fuel [] [] (.pin 0) (.pin 0) v (fun _ hm => nomatch hm) hRootLink (fun _ _ _ hm => nomatch hm) hit
  · cases hCheck

end Part39ArgSelfNestedBeta

/-! ============================================================================
    PART 4B — Track 33G Parallel Self-Nested Argument Trace Coverage
              (`coveredArgSelfNested`), Strict Conservative Extension over
              Track 32G (`coveredUnbalancedStack`), & Drop-In
              `contract_iff_arg_self_nested_sharpening`
    ============================================================================ -/

section Part4ArgSelfNestedCoverage

abbrev hasRemainingUnbalancedStack32G (fs : List Frame) : Bool :=
  hasRemainingUnbalancedStack fs

/-- **Track 33G Parallel Self-Nested Argument Stack-Indexed Step Checker
    (`stepArgSelfNestedStackMode`)**:
    Strictly extends Track 32G's `stepUnbalancedStackMode` with `checkStackArgSelfNestedBeta`,
    unlocking `argAway = false` parallel self-nested β-development inside `arg`! -/
def stepArgSelfNestedStackMode (sc0 : List Nat) (r : RefState) (f : Frame) : Option (List Nat) :=
  match stepUnbalancedStackMode sc0 r f with
  | some sc' => some sc'
  | none =>
    let sc := sc0.filter (fun x => Readback.label r.net x == some .lam && !isNonSelfNestedLam r.net x)
    checkStackArgSelfNestedBeta r sc f

def stepArgSelfNestedCoveredState (inStack : Bool) (sc : List Nat) (past : List Frame) (f : Frame) :
    Option (Bool × List Nat) :=
  let r : RefState := ⟨f.before, past⟩
  let stackNow := inStack && !noRootDupPos f.before
  if !stackNow then
    stepUnbalancedCoveredState inStack sc past f
  else
    match stepArgSelfNestedStackMode sc r f with
    | some sc' => some (true, sc')
    | none => none

def coveredArgSelfNestedAux (inStack : Bool) (sc : List Nat) (past : List Frame) : List Frame → Bool
  | [] => true
  | f :: fs =>
    match stepArgSelfNestedCoveredState inStack sc past f with
    | some (inStack', sc') => coveredArgSelfNestedAux inStack' sc' (f :: past) fs
    | none => false

/-- Executable Track 33G trace coverage predicate strictly subsuming Track 32G's
    `coveredUnbalancedStack`, Track 31H's `coveredStackIndexed31H`, Track 29H's
    `coveredKeyedCommBeta29H`, Track 28I's `coveredLinear`, Track 27D's
    `noNonVacuousRootLambdaCopy`, and upstream `noRootLambdaCopy`! -/
def coveredArgSelfNested (fs : List Frame) : Bool :=
  coveredArgSelfNestedAux false [] [] fs

/-- Residual Track 33G uncovered trace predicate (strictly smaller than Track 32G's
    `hasRemainingUnbalancedStack`!). -/
def hasRemainingArgSelfNested (fs : List Frame) : Bool :=
  !coveredArgSelfNested fs

theorem stepArgSelfNestedStackMode_of_32G {sc0 sc' : List Nat} {r : RefState} {f : Frame}
    (h : stepUnbalancedStackMode sc0 r f = some sc') :
    stepArgSelfNestedStackMode sc0 r f = some sc' := by
  unfold stepArgSelfNestedStackMode; rw [h]

private theorem stepArgSelfNestedCoveredState_of_32G {inStack : Bool} {sc : List Nat}
    {past : List Frame} {f : Frame} {res : Bool × List Nat}
    (h : stepUnbalancedCoveredState inStack sc past f = some res) :
    stepArgSelfNestedCoveredState inStack sc past f = some res := by
  unfold stepArgSelfNestedCoveredState
  dsimp only
  split
  · exact h
  · next hSN =>
    unfold stepUnbalancedCoveredState at h
    dsimp only at h
    rw [if_neg hSN] at h
    cases hSM : stepUnbalancedStackMode sc ⟨f.before, past⟩ f with
    | none => simp [hSM] at h
    | some sc' =>
      rw [hSM] at h
      rw [stepArgSelfNestedStackMode_of_32G hSM]
      exact h

private theorem coveredArgSelfNestedAux_of_32G (inStack : Bool) (sc : List Nat) (past : List Frame)
    (fs : List Frame) (h : coveredUnbalancedStackAux inStack sc past fs = true) :
    coveredArgSelfNestedAux inStack sc past fs = true := by
  induction fs generalizing inStack sc past with
  | nil => rfl
  | cons f fs ih =>
    unfold coveredUnbalancedStackAux at h
    unfold coveredArgSelfNestedAux
    cases hStep : stepUnbalancedCoveredState inStack sc past f with
    | none => simp [hStep] at h
    | some pr =>
      rcases pr with ⟨inS', sc'⟩
      simp only [hStep] at h
      rw [stepArgSelfNestedCoveredState_of_32G hStep]
      exact ih inS' sc' (f :: past) h

/-- **Strict Conservative Extension over Sprint 32 Track 32G
    (`coveredArgSelfNested_of_coveredUnbalancedStack`)**:
    EVERY Track 32G covered trace is unconditionally covered by Track 33G! -/
theorem coveredArgSelfNested_of_coveredUnbalancedStack {fs : List Frame}
    (h : coveredUnbalancedStack fs = true) : coveredArgSelfNested fs = true :=
  coveredArgSelfNestedAux_of_32G false [] [] fs h

theorem coveredArgSelfNested_of_coveredStackIndexed31H {fs : List Frame}
    (h : coveredStackIndexed31H fs = true) : coveredArgSelfNested fs = true :=
  coveredArgSelfNested_of_coveredUnbalancedStack (coveredUnbalancedStack_of_coveredStackIndexed31H h)

theorem coveredArgSelfNested_of_coveredKeyedCommBeta29H {fs : List Frame}
    (h : coveredKeyedCommBeta29H fs = true) : coveredArgSelfNested fs = true :=
  coveredArgSelfNested_of_coveredUnbalancedStack (coveredUnbalancedStack_of_coveredKeyedCommBeta29H h)

theorem coveredArgSelfNested_of_coveredLinear {fs : List Frame}
    (h : coveredLinear fs = true) : coveredArgSelfNested fs = true :=
  coveredArgSelfNested_of_coveredUnbalancedStack (coveredUnbalancedStack_of_coveredLinear h)

theorem coveredArgSelfNested_of_vacuous {fs : List Frame}
    (h : noNonVacuousRootLambdaCopy fs = true) : coveredArgSelfNested fs = true :=
  coveredArgSelfNested_of_coveredUnbalancedStack (coveredUnbalancedStack_of_vacuous h)

theorem hasRemainingUnbalancedStack_of_hasRemainingArgSelfNested {fs : List Frame}
    (h : hasRemainingArgSelfNested fs = true) : hasRemainingUnbalancedStack fs = true := by
  unfold hasRemainingArgSelfNested at h; unfold hasRemainingUnbalancedStack
  cases hc : coveredUnbalancedStack fs with
  | false => rfl
  | true => simp [coveredArgSelfNested_of_coveredUnbalancedStack hc] at h

theorem hasRemainingStackIndexed31H_of_hasRemainingArgSelfNested {fs : List Frame}
    (h : hasRemainingArgSelfNested fs = true) : hasRemainingStackIndexed31H fs = true :=
  hasRemainingStackIndexed31H_of_hasRemainingUnbalancedStack
    (hasRemainingUnbalancedStack_of_hasRemainingArgSelfNested h)

theorem hasRemainingKeyedCommBeta29H_of_hasRemainingArgSelfNested {fs : List Frame}
    (h : hasRemainingArgSelfNested fs = true) : hasRemainingKeyedCommBeta29H fs = true :=
  hasRemainingKeyedCommBeta29H_of_hasRemainingUnbalancedStack
    (hasRemainingUnbalancedStack_of_hasRemainingArgSelfNested h)

theorem hasRemainingRootLambdaCopy_of_hasRemainingArgSelfNested {fs : List Frame}
    (h : hasRemainingArgSelfNested fs = true) : hasRemainingRootLambdaCopy fs = true :=
  hasRemainingRootLambdaCopy_of_hasRemainingUnbalancedStack
    (hasRemainingUnbalancedStack_of_hasRemainingArgSelfNested h)

theorem hasNonVacuous_of_hasRemainingArgSelfNested {fs : List Frame}
    (h : hasRemainingArgSelfNested fs = true) : hasNonVacuousRootLambdaCopy fs = true :=
  hasNonVacuous_of_hasRemainingUnbalancedStack
    (hasRemainingUnbalancedStack_of_hasRemainingArgSelfNested h)

theorem hasRootLambdaCopy_of_hasRemainingArgSelfNested {fs : List Frame}
    (h : hasRemainingArgSelfNested fs = true) :
    NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true :=
  hasRootLambdaCopy_of_hasRemainingUnbalancedStack
    (hasRemainingUnbalancedStack_of_hasRemainingArgSelfNested h)

private theorem step_arg_self_nested_stack_mode {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} {sc0 sc' : List Nat} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hStep : stepArgSelfNestedStackMode sc0 r f = some sc')
    (input : stackReadWith (fun m => sc0.contains m) r v) :
    ∃ n w, Steps Term.Beta n v w ∧ stackReadWith (fun m => sc'.contains m) s w := by
  unfold stepArgSelfNestedStackMode at hStep
  cases h32 : stepUnbalancedStackMode sc0 r f with
  | some sc'' =>
    rw [h32] at hStep
    cases Option.some.inj hStep
    exact step_unbalanced_stack_mode ct pre fire h32 input
  | none =>
    rw [h32] at hStep
    have hDown := downgrade_filter_live_selfNested sc0 input
    exact step_stack_arg_self_nested_beta ct pre fire hStep hDown

private theorem step_arg_self_nested_covered_state {A : Placement} {t v : Term} {o : Oracle} {k : Nat}
    {r mid : RefState} {f : Frame} {inStack inStack' : Bool} {sc sc' : List Nat}
    (ct : t.Closed)
    (pre : Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f mid)
    (hStep : stepArgSelfNestedCoveredState inStack sc r.past f = some (inStack', sc'))
    (input : if inStack then stackReadWith (fun m => sc.contains m) r v else DemandTransparentRead.ReadsRoot r.net v) :
    ∃ n u, Steps Term.Beta n v u ∧
      (if inStack' then stackReadWith (fun m => sc'.contains m) mid u else DemandTransparentRead.ReadsRoot mid.net u) := by
  have hBefore : f.before = r.net := by cases fire; rfl
  have hRefEq : ({ net := f.before, past := r.past } : RefState) = r := by
    cases r; cases hBefore; rfl
  unfold stepArgSelfNestedCoveredState at hStep
  dsimp only at hStep
  cases hSN : (inStack && !noRootDupPos f.before) with
  | false =>
    simp only [hSN, Bool.not_false, ↓reduceIte] at hStep
    exact step_unbalanced_covered_state ct pre fire hStep input
  | true =>
    simp only [hSN, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
    rw [hRefEq] at hStep
    have hInS : inStack = true := (Bool.and_eq_true_iff.mp hSN).1
    subst hInS
    cases hSM : stepArgSelfNestedStackMode sc r f with
    | none => simp [hSM] at hStep
    | some sc'' =>
      simp only [hSM, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      exact step_arg_self_nested_stack_mode ct pre fire hSM input

private theorem trace_coveredArgSelfNestedAux {A : Placement} {t v : Term} {o : Oracle}
    (ct : t.Closed) (inStack : Bool) (sc : List Nat) {k : Nat} {fs : List Frame} {r z : RefState}
    (pre : Steps (RefStep o) k (refInit A t) r)
    (run : Trace (RefFire o) fs r z)
    (ok : coveredArgSelfNestedAux inStack sc r.past fs = true)
    (input : if inStack then stackReadWith (fun m => sc.contains m) r v else DemandTransparentRead.ReadsRoot r.net v) :
    ∃ n w, Steps Term.Beta n v w ∧ stackRead z w := by
  induction run generalizing inStack sc k v with
  | nil =>
    cases inStack with
    | false => exact ⟨0, v, .nil, stackRead_of_stackReadWith (readsRoot_implies_stackRead input)⟩
    | true => exact ⟨0, v, .nil, stackRead_of_stackReadWith input⟩
  | @cons r f mid fs z fire rest ih =>
    have preMid : Steps (RefStep o) (k + 1) (refInit A t) mid := pre.snoc ⟨f, fire⟩
    have hPast : mid.past = f :: r.past := by cases fire; rfl
    change (match stepArgSelfNestedCoveredState inStack sc r.past f with
      | some (inStack', sc') => coveredArgSelfNestedAux inStack' sc' (f :: r.past) fs
      | none => false) = true at ok
    cases hCS : stepArgSelfNestedCoveredState inStack sc r.past f with
    | none => simp [hCS] at ok
    | some pair =>
      rcases pair with ⟨inStack', sc'⟩
      simp only [hCS] at ok
      obtain ⟨n, u, hBeta, hMid⟩ := step_arg_self_nested_covered_state ct pre fire hCS input
      obtain ⟨m, w, hBeta2, hEnd⟩ := ih inStack' sc' preMid (hPast ▸ ok) hMid
      exact ⟨n + m, w, NativeResidualBeta.append_steps hBeta hBeta2, hEnd⟩

theorem finite_prefix_argSelfNested {A : Placement} {t : Term} {o : Oracle} {fs : List Frame}
    {z : RefState} (ct : t.Closed) (run : Trace (RefFire o) fs (refInit A t) z)
    (ok : coveredArgSelfNested fs = true) :
    ∃ w, t.Reduces w ∧ stackRead z w ∧
      ∀ v, reading.denotes (retained z) v ↔ v = w := by
  have initRead : DemandTransparentRead.ReadsRoot (refInit A t).net t :=
    ⟨_, DemandTransparentRead.compile_at_bound A ct⟩
  obtain ⟨_, w, steps, seen⟩ :=
    trace_coveredArgSelfNestedAux ct false [] .nil run ok initRead
  have out : reading.denotes (retained z) w :=
    stackRead_reachable ct run.steps seen
  exact ⟨w, NativeResidualBeta.reduces steps, seen,
    fun _ => ⟨fun h => reading.unique h out, fun eq => eq ▸ out⟩⟩

theorem halt_argSelfNested {D : Reports} {A : Placement} {t : Term} {fs : List Frame}
    {z : RefState} (ct : t.Closed) (done_ : Halt D A t fs z)
    (ok : coveredArgSelfNested fs = true) :
    ∃ w, stackRead z w ∧ t.NormalFormOf w ∧ projects t (retained z) := by
  obtain ⟨o, run⟩ := FiniteNativeReplay.fixed done_.1
  obtain ⟨w, red, hs, obs⟩ := finite_prefix_argSelfNested ct run ok
  have stop := (ref_terminal_iff o z).mpr done_.2
  have hNorm : w.normal = true := stackRead_terminal_normal ct run.steps stop hs
  have nf : t.NormalFormOf w := ⟨red, hNorm⟩
  have hProj : projects t (retained z) :=
    (ScopedReferenceReading.projects_iff ct).mpr ⟨w, (obs w).mpr rfl, nf⟩
  exact ⟨w, hs, nf, hProj⟩

theorem reads_join_argSelfNested {A B : Placement} {t v w : Term} {o q : Oracle}
    {fs gs : List Frame} {r s : RefState} (ct : t.Closed)
    (left : Trace (RefFire o) fs (refInit A t) r)
    (right : Trace (RefFire q) gs (refInit B t) s)
    (lhs : coveredArgSelfNested fs = true) (rhs : coveredArgSelfNested gs = true)
    (first : reading.denotes (retained r) v) (second : reading.denotes (retained s) w) :
    ∃ z, v.Reduces z ∧ w.Reduces z := by
  obtain ⟨_, red, _, obs⟩ := finite_prefix_argSelfNested ct left lhs
  obtain ⟨_, other, _, view⟩ := finite_prefix_argSelfNested ct right rhs
  exact ((obs _).mp first ▸ (view _).mp second ▸ red.confluent other)

theorem halts_agree_argSelfNested {D E : Reports} {A B : Placement} {t : Term}
    {fs gs : List Frame} {r s : RefState} (ct : t.Closed)
    (left : Halt D A t fs r) (right : Halt E B t gs s)
    (lhs : coveredArgSelfNested fs = true) (rhs : coveredArgSelfNested gs = true) :
    ∃ v, t.NormalFormOf v ∧ (∀ a, reading.denotes (retained r) a ↔ a = v) ∧
      (∀ a, reading.denotes (retained s) a ↔ a = v) := by
  obtain ⟨v, _, nf, pl⟩ := halt_argSelfNested ct left lhs
  obtain ⟨w, _, other, pr⟩ := halt_argSelfNested ct right rhs
  obtain ⟨a, readA, na⟩ := (ScopedReferenceReading.projects_iff ct).mp pl
  obtain ⟨b, readB, nb⟩ := (ScopedReferenceReading.projects_iff ct).mp pr
  have eqA := na.unique nf
  have eqB := nb.unique nf
  subst a; subst b
  exact ⟨v, nf, fun _ => ⟨fun h => reading.unique h readA, fun eq => eq ▸ readA⟩,
    fun _ => ⟨fun h => reading.unique h readB, fun eq => eq ▸ readB⟩⟩

/-- **DROP-IN STRICT SHARPENING OF UPSTREAM `NativeNoRootLambdaCopyCoverage.contract_iff` AND
    TRACK 32G'S `contract_iff_unbalanced_stack_sharpening` (`contract_iff_arg_self_nested_sharpening`)**:
    Eliminates ALL traces covered by `coveredArgSelfNested` — strictly subsuming Track 32G's
    `coveredUnbalancedStack` AND adding parallel self-nested argument β-development
    (`argAway = false`) — from BOTH Obligation (b) (`O2`) AND Obligation (c) (`O3`), leaving
    ONLY `hasRemainingArgSelfNested fs = true`! -/
theorem contract_iff_arg_self_nested_sharpening (D : Reports) :
    Contract D (reading.observe retained) ↔
      LampingReportAgreement.StableBindings (reader D) ReachableSourceReference.closedInputs ∧
      (∀ {A t fs r v}, t.Closed → Halt D A t fs r → hasRemainingArgSelfNested fs = true →
        ReadsRoot r.net v → Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {A t fs r}, t.Closed → Halt D A t fs r → hasRemainingArgSelfNested fs = true →
        (¬ ∃ v, ReadsRoot r.net v) → remainingScopes t r) ∧
      (∀ {t u}, t.Closed → ¬ t.Affine → ¬ LampingCommCriterion.Covered t → t.nextBeta = some u →
        frontier (reader D) u → frontier (reader D) t) := by
  rw [NativeNoRootLambdaCopyCoverage.contract_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨ordinary, scopes, expand⟩
    exact ⟨fun ct hd hrem raw => ordinary ct hd (hasRootLambdaCopy_of_hasRemainingArgSelfNested hrem) raw,
           fun ct hd hrem miss => scopes ct hd (hasRootLambdaCopy_of_hasRemainingArgSelfNested hrem) miss,
           expand⟩
  · rintro ⟨ordinary, scopes, expand⟩
    refine ⟨?_, ?_, expand⟩
    · intro A t fs r v ct hd _ raw
      cases test : coveredArgSelfNested fs with
      | false =>
        have hrem : hasRemainingArgSelfNested fs = true := by simp [hasRemainingArgSelfNested, test]
        exact ordinary ct hd hrem raw
      | true =>
        obtain ⟨_, _, _, proj⟩ := halt_argSelfNested ct hd test
        obtain ⟨o, run⟩ := FiniteNativeReplay.fixed hd.1
        exact (NativePrefixPublicRead.ordinary_halt_iff_conversion ct run.steps
          ((ref_terminal_iff o _).mpr hd.2) raw).mp proj
    · intro A t fs r ct hd _ miss
      cases test : coveredArgSelfNested fs with
      | false =>
        have hrem : hasRemainingArgSelfNested fs = true := by simp [hasRemainingArgSelfNested, test]
        exact scopes ct hd hrem miss
      | true =>
        obtain ⟨_, _, _, proj⟩ := halt_argSelfNested ct hd test
        obtain ⟨o, run⟩ := FiniteNativeReplay.fixed hd.1
        exact (NativeReferenceCoverage.remainingScopes_iff ct run.steps).mpr
          ((NativeReferenceObligations.scopedResult_iff ct).mpr proj)

end Part4ArgSelfNestedCoverage

/-! ============================================================================
    PART 5 — Parametric Church Adequacy & Concrete Live Upstream Whole-Net
             Witnesses (`C3 C2 → C8` Head-First, Copy-First, Schedule-Independent
             Agreement, `argAway = false` Self-Nested-In-Argument Witness, and
             Triple-Schedule `O3` Agreement)
    ============================================================================ -/

section Part5Witnesses33G

def churchBody : Nat → Term
  | 0 => .var 0
  | m + 1 => .app (.var 1) (churchBody m)

def churchNumeral (m : Nat) : Term :=
  .lam (.lam (churchBody m))

theorem churchBody_scoped (m : Nat) : (churchBody m).Scoped 2 := by
  induction m with
  | zero => simp [churchBody, Term.Scoped]
  | succ m ih => exact ⟨by simp [Term.Scoped], ih⟩

theorem churchNumeral_closed (m : Nat) : (churchNumeral m).Closed :=
  churchBody_scoped m

private theorem churchBody_normal (m : Nat) : (churchBody m).normal = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [churchBody, Term.normal, ih, Bool.and_true]; rfl

theorem churchNumeral_normal (m : Nat) : (churchNumeral m).normal = true :=
  churchBody_normal m

def c3c2Term : Term :=
  .app (churchNumeral 3) (churchNumeral 2)

theorem c3c2Term_closed : c3c2Term.Closed :=
  ⟨churchNumeral_closed 3, churchNumeral_closed 2⟩

theorem c3c2Term_normalForm : c3c2Term.NormalFormOf (churchNumeral 8) :=
  Term.normalizeFor_sound (fuel := 40) (by decide +kernel)

/-- **Parametric Church Application Adequacy (`church_app_halt_adequacy_argSelfNested`)**. -/
theorem church_app_halt_adequacy_argSelfNested {m n k : Nat}
    (hNF : (Term.app (churchNumeral m) (churchNumeral n)).NormalFormOf (churchNumeral k))
    {D : Reports} {A : Placement} {fs : List Frame} {z : RefState}
    (done_ : Halt D A (.app (churchNumeral m) (churchNumeral n)) fs z)
    (ok : coveredArgSelfNested fs = true) :
    stackRead z (churchNumeral k) ∧
    projects (.app (churchNumeral m) (churchNumeral n)) (retained z) ∧
    (∀ v, reading.denotes (retained z) v ↔ v = churchNumeral k) := by
  have hCl : (Term.app (churchNumeral m) (churchNumeral n)).Closed :=
    ⟨churchNumeral_closed m, churchNumeral_closed n⟩
  obtain ⟨w, hs, nf, proj⟩ := halt_argSelfNested hCl done_ ok
  have hEq : w = churchNumeral k := nf.unique hNF
  subst hEq
  obtain ⟨o, run⟩ := FiniteNativeReplay.fixed done_.1
  obtain ⟨w', _, _, obs⟩ := finite_prefix_argSelfNested hCl run ok
  obtain ⟨a, ha, nfa⟩ := (ScopedReferenceReading.projects_iff hCl).mp proj
  have hEqA : a = churchNumeral k := nfa.unique hNF
  subst hEqA
  have hEqW' : w' = churchNumeral k := ((obs _).mp ha).symm
  subst hEqW'
  exact ⟨hs, proj, obs⟩

def allAppPlacement : Placement := fun _ => true

def keyOracle : Oracle := fun r i j =>
  if Readback.label r.net i == some .dupPos && Readback.label r.net j == some .dupNeg then
    labelKey r i .dupPos == labelKey r j .dupNeg
  else false

private def runSchedule (o : Oracle) :
    List (Nat × Nat × Tag × Tag) → RefState → Option (List Frame × RefState)
  | [], r => some ([], r)
  | (i, j, a, b) :: rest, r =>
    if i != j then
      if r.net.nodes.contains (i, a) then
        if r.net.nodes.contains (j, b) then
          if nativeSignature.principal a == .pos then
            if nativeSignature.principal b == .neg then
              if r.net.wires.contains (.port i 0, .port j 0) || r.net.wires.contains (.port j 0, .port i 0) then
                match nativeRhs (o r i j) a b with
                | none => none
                | some rhs =>
                  let f := frameOf o r i j a b
                  let s : RefState := ⟨contract nativeSignature r.net i j a b rhs, f :: r.past⟩
                  match runSchedule o rest s with
                  | none => none
                  | some (fs, z) => some (f :: fs, z)
              else none
            else none
          else none
        else none
      else none
    else none

private theorem runSchedule_sound {o : Oracle} {sched : List (Nat × Nat × Tag × Tag)}
    {r z : RefState} {fs : List Frame}
    (h : runSchedule o sched r = some (fs, z)) : Trace (RefFire o) fs r z := by
  induction sched generalizing r fs z with
  | nil => cases h; exact .nil
  | cons step rest ih =>
    rcases step with ⟨i, j, a, b⟩
    unfold runSchedule at h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> try cases h
    cases hRhs : nativeRhs (o r i j) a b with
    | none => simp [hRhs] at h
    | some rhs =>
      simp only [hRhs] at h
      cases hRest : runSchedule o rest
          ⟨contract nativeSignature r.net i j a b rhs, frameOf o r i j a b :: r.past⟩ with
      | none => simp [hRest] at h
      | some pair =>
        rcases pair with ⟨fs', z'⟩
        simp only [hRest, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hne : i ≠ j := bne_iff_ne.mp (by assumption)
        have hI : (i, a) ∈ r.net.nodes := List.contains_iff_mem.mp (by assumption)
        have hJ : (j, b) ∈ r.net.nodes := List.contains_iff_mem.mp (by assumption)
        have hPos : nativeSignature.principal a = .pos := beq_iff_eq.mp (by assumption)
        have hNeg : nativeSignature.principal b = .neg := beq_iff_eq.mp (by assumption)
        have hW : r.net.HasWire (.port i 0) (.port j 0) := by
          rcases Bool.or_eq_true_iff.mp (by assumption) with h1 | h2
          · exact .inl (List.contains_iff_mem.mp h1)
          · exact .inr (List.contains_iff_mem.mp h2)
        have hFire : RefFire o r (frameOf o r i j a b)
            ⟨contract nativeSignature r.net i j a b rhs, frameOf o r i j a b :: r.past⟩ :=
          RefFire.fire ⟨hne, hI, hJ, hPos, hNeg, hW⟩ hRhs
        exact .cons hFire (ih hRest)

private def readBlocked (g : Net Tag) : Nat → List Nat → Endpoint → Bool
  | 0, _, _ => false
  | k + 1, env, sink =>
    match Readback.view g sink with
    | .stuck => true
    | .binder n => (env.finIdxOf? n).isNone
    | .abstraction n => readBlocked g k (n :: env) (.port n 2)
    | .application fn arg => readBlocked g k env fn || readBlocked g k env arg
    | .follow source => readBlocked g k env source

private theorem readBlocked_sound {g : Net Tag} {b : Nat} {env : List Nat} {sink : Endpoint}
    (hb : readBlocked g b env sink = true) :
    ∀ k v, Readback.readAt g k env sink ≠ some v := by
  induction b generalizing env sink with
  | zero => cases hb
  | succ b ih =>
    intro k v hRead
    cases k with
    | zero => cases hRead
    | succ k =>
      simp only [readBlocked] at hb
      simp only [Readback.readAt] at hRead
      cases hv : Readback.view g sink with
      | stuck => simp [hv] at hRead
      | binder n =>
        simp only [hv] at hb hRead
        cases hf : env.finIdxOf? n with
        | none => simp [hf] at hRead
        | some _ => simp [hf] at hb
      | abstraction n =>
        simp only [hv] at hb hRead
        obtain ⟨body, hB, _⟩ := Option.map_eq_some_iff.mp hRead
        exact ih hb k body hB
      | application fn arg =>
        simp only [hv] at hb hRead
        obtain ⟨f, hF, hRest⟩ := Option.bind_eq_some_iff.mp hRead
        obtain ⟨a, hA, _⟩ := Option.map_eq_some_iff.mp hRest
        rcases Bool.or_eq_true_iff.mp hb with hbf | hba
        · exact ih hbf k f hF
        · exact ih hba k a hA
      | follow src =>
        simp only [hv] at hb hRead
        exact ih hb k v hRead

private theorem no_readsRoot_of_readBlocked {g : Net Tag} {b : Nat}
    (hb : readBlocked g b [] (.pin 0) = true) : ¬ ∃ v, ReadsRoot g v := by
  rintro ⟨v, k, hk⟩
  exact readBlocked_sound hb k v hk

private theorem terminal_of_passive_wires {o : Oracle} {z : RefState}
    (hPassive : z.net.wires.all PassiveGraph.passive = true) :
    Terminal (RefStep o) z :=
  (ref_terminal_iff o z).mpr fun _ _ _ _ act =>
    act.2.2.2.2.2.elim
      (fun w => Bool.noConfusion (List.all_eq_true.mp hPassive _ w))
      (fun w => Bool.noConfusion (List.all_eq_true.mp hPassive _ w))

/-- Executable witness predicate certifying that a frame `f` at state `r` is a self-nested
    active `LAM × APP` β-redex `(p, n)` that occurs INSIDE ITS OWN ARGUMENT (`argAway = false`,
    specifically reaching `(.port n 2)` from `(.port n 1)`!). -/
def isArgSelfNestedBetaFrame (r : RefState) (f : Frame) : Bool :=
  if f.action == beta && !isIdentityBeta f then
    let g := r.net; let p := f.positiveId; let n := f.negativeId
    let pairA := expandBetaArgFast r p n 128 64 [(.port n 1, [])] [(.port n 1, [])] []
    pairA.1.any fun (e, _) =>
      match Readback.mate g e with
      | some (.port i 2) => i == n
      | _ => false
  else false

def hasArgSelfNestedBetaAux (past : List Frame) : List Frame → Bool
  | [] => false
  | f :: rest =>
    isArgSelfNestedBetaFrame ⟨f.before, past⟩ f ||
    hasArgSelfNestedBetaAux (f :: past) rest

def hasArgSelfNestedBeta (fs : List Frame) : Bool :=
  hasArgSelfNestedBetaAux [] fs

/-! ### Witness 1: HEAD-FIRST `C3 C2 → C8` (40-Step `O3` Halt, Strictly Outside Track 31H) -/

private def c3c2HeadFirstSched : List (Nat × Nat × Tag × Tag) :=
  [(2, 1, .lam, .app), (3, 0, .lam, .nfrcNeg), (9, 7, .lam, .dupNeg),
   (17, 4, .lam, .app), (18, 8, .lam, .dupNeg), (22, 6, .lam, .app),
   (21, 5, .lam, .app), (19, 13, .dupPos, .dupNeg), (23, 26, .dupPos, .dupNeg),
   (10, 20, .lam, .dupNeg), (34, 24, .lam, .dupNeg), (38, 29, .lam, .dupNeg),
   (37, 25, .lam, .dupNeg), (28, 12, .dupPos, .app), (35, 51, .dupPos, .dupNeg),
   (32, 50, .dupPos, .app), (39, 55, .dupPos, .dupNeg), (27, 11, .dupPos, .app),
   (60, 36, .dupPos, .dupNeg), (52, 59, .dupPos, .dupNeg), (31, 58, .dupPos, .app),
   (62, 40, .dupPos, .dupNeg), (56, 61, .dupPos, .dupNeg), (41, 59, .lam, .app),
   (42, 53, .lam, .app), (45, 57, .lam, .app), (46, 49, .lam, .app),
   (33, 16, .lam, .nfrcNeg), (15, 30, .nfrcPos, .dupNeg), (65, 54, .nfrcPos, .app),
   (64, 60, .nfrcPos, .app), (72, 44, .nfrcPos, .dupNeg), (73, 48, .nfrcPos, .dupNeg),
   (76, 63, .nfrcPos, .nfrcNeg), (69, 71, .nfrcPos, .nfrcNeg), (43, 68, .dupPos, .nfrcNeg),
   (74, 79, .nfrcPos, .nfrcNeg), (47, 80, .dupPos, .nfrcNeg), (62, 83, .nfrcPos, .nfrcNeg),
   (77, 82, .nfrcPos, .nfrcNeg)]

set_option maxRecDepth 600000 in
set_option maxHeartbeats 24000000 in
private def c3c2HeadFirstResult :=
  runSchedule keyOracle c3c2HeadFirstSched (refInit allAppPlacement c3c2Term)

set_option maxRecDepth 600000 in
set_option maxHeartbeats 24000000 in
private theorem c3c2HeadFirstResult_some : c3c2HeadFirstResult.isSome = true := by decide +kernel

set_option maxRecDepth 600000 in
set_option maxHeartbeats 24000000 in
private theorem c3c2HeadFirst_checks :
    let pair := c3c2HeadFirstResult.get c3c2HeadFirstResult_some
    (pair.2.net.wires.all PassiveGraph.passive &&
     hasRemainingStackIndexed31H pair.1 &&
     coveredUnbalancedStack pair.1 &&
     readBlocked pair.2.net 20 [] (.pin 0)) = true := by decide +kernel

set_option maxRecDepth 600000 in
theorem c3_c2_head_first_to_c8_full_halt_o3 :
    ∃ (fs : List Frame) (z : RefState),
      Trace (RefFire keyOracle) fs (refInit allAppPlacement c3c2Term) z ∧
      Terminal (RefStep keyOracle) z ∧
      hasRemainingStackIndexed31H fs = true ∧
      coveredUnbalancedStack fs = true ∧
      coveredArgSelfNested fs = true ∧
      (¬ ∃ v, ReadsRoot z.net v) ∧
      remainingScopes c3c2Term z ∧
      stackRead z (churchNumeral 8) ∧
      c3c2Term.NormalFormOf (churchNumeral 8) ∧
      projects c3c2Term (retained z) := by
  let pair := c3c2HeadFirstResult.get c3c2HeadFirstResult_some
  let fs := pair.1
  let z := pair.2
  have hTr : Trace (RefFire keyOracle) fs (refInit allAppPlacement c3c2Term) z :=
    runSchedule_sound (Option.some_get c3c2HeadFirstResult_some).symm
  have hChecks := c3c2HeadFirst_checks
  simp only [Bool.and_eq_true] at hChecks
  rcases hChecks with ⟨⟨⟨hPass, hOut31⟩, hCov32⟩, hBlkB⟩
  have hTerm : Terminal (RefStep keyOracle) z := terminal_of_passive_wires hPass
  have hCov : coveredArgSelfNested fs = true := coveredArgSelfNested_of_coveredUnbalancedStack hCov32
  have hBlocked : ¬ ∃ v, ReadsRoot z.net v := no_readsRoot_of_readBlocked hBlkB
  obtain ⟨w, hRed, hs, hObs⟩ := finite_prefix_argSelfNested c3c2Term_closed hTr hCov
  have hNorm : w.normal = true := stackRead_terminal_normal c3c2Term_closed hTr.steps hTerm hs
  have hNF : c3c2Term.NormalFormOf w := ⟨hRed, hNorm⟩
  have hEqW : w = churchNumeral 8 := hNF.unique c3c2Term_normalForm
  subst hEqW
  have hProj : projects c3c2Term (retained z) :=
    (ScopedReferenceReading.projects_iff c3c2Term_closed).mpr
      ⟨churchNumeral 8, (hObs _).mpr rfl, hNF⟩
  have hO3 : remainingScopes c3c2Term z :=
    (NativeReferenceCoverage.remainingScopes_iff c3c2Term_closed hTr.steps).mpr
      ((NativeReferenceObligations.scopedResult_iff c3c2Term_closed).mpr hProj)
  exact ⟨fs, z, hTr, hTerm, hOut31, hCov32, hCov, hBlocked, hO3, hs, hNF, hProj⟩

/-! ### Witness 2: COPY-FIRST `C3 C2 → C8` (40-Step `O3` Halt, Strictly Outside Track 31H!) -/

private def c3c2CopyFirstSched : List (Nat × Nat × Tag × Tag) :=
  [(2, 1, .lam, .app), (9, 7, .lam, .dupNeg), (16, 13, .dupPos, .dupNeg),
   (21, 12, .dupPos, .app), (20, 11, .dupPos, .app), (25, 28, .dupPos, .dupNeg),
   (15, 8, .lam, .dupNeg), (32, 19, .dupPos, .dupNeg), (37, 23, .dupPos, .app),
   (36, 27, .dupPos, .app), (41, 44, .dupPos, .dupNeg), (10, 17, .lam, .dupNeg),
   (29, 49, .dupPos, .dupNeg), (48, 24, .dupPos, .dupNeg), (47, 33, .lam, .dupNeg),
   (45, 51, .dupPos, .dupNeg), (50, 40, .dupPos, .dupNeg), (31, 6, .lam, .app),
   (30, 5, .lam, .app), (49, 34, .lam, .dupNeg), (51, 38, .lam, .app),
   (50, 42, .lam, .app), (14, 4, .lam, .app), (48, 18, .lam, .dupNeg),
   (55, 22, .lam, .app), (54, 26, .lam, .app), (3, 0, .lam, .nfrcNeg),
   (46, 60, .lam, .nfrcNeg), (59, 35, .nfrcPos, .dupNeg), (65, 39, .nfrcPos, .app),
   (64, 43, .nfrcPos, .app), (72, 53, .nfrcPos, .dupNeg), (73, 57, .nfrcPos, .dupNeg),
   (76, 63, .nfrcPos, .nfrcNeg), (69, 71, .nfrcPos, .nfrcNeg), (52, 68, .dupPos, .nfrcNeg),
   (74, 79, .nfrcPos, .nfrcNeg), (56, 80, .dupPos, .nfrcNeg), (62, 83, .nfrcPos, .nfrcNeg),
   (77, 82, .nfrcPos, .nfrcNeg)]

set_option maxRecDepth 600000 in
set_option maxHeartbeats 24000000 in
private def c3c2CopyFirstResult :=
  runSchedule keyOracle c3c2CopyFirstSched (refInit allAppPlacement c3c2Term)

set_option maxRecDepth 600000 in
set_option maxHeartbeats 24000000 in
private theorem c3c2CopyFirstResult_some : c3c2CopyFirstResult.isSome = true := by decide +kernel

set_option maxRecDepth 600000 in
set_option maxHeartbeats 24000000 in
private theorem c3c2CopyFirst_checks :
    let pair := c3c2CopyFirstResult.get c3c2CopyFirstResult_some
    (pair.2.net.wires.all PassiveGraph.passive &&
     hasRemainingStackIndexed31H pair.1 &&
     coveredUnbalancedStack pair.1 &&
     readBlocked pair.2.net 20 [] (.pin 0)) = true := by decide +kernel

set_option maxRecDepth 600000 in
/-- **Witness 2 (COPY-FIRST `C3 C2 → C8` 40-Step Full Whole-Net `O3` Halt — STRICTLY OUTSIDE TRACK 31H!)**:
    Duplicates `C2` across all three copies and commutes fans BEFORE firing the inner β-redexes,
    reaching a genuine `O3` halt (`remainingScopes`, `¬ ∃ v, ReadsRoot`) uniquely denoting
    `churchNumeral 8`! -/
theorem c3_c2_copy_first_to_c8_full_halt_o3 :
    ∃ (fs : List Frame) (z : RefState),
      Trace (RefFire keyOracle) fs (refInit allAppPlacement c3c2Term) z ∧
      Terminal (RefStep keyOracle) z ∧
      NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true ∧
      hasNonVacuousRootLambdaCopy fs = true ∧
      hasRemainingRootLambdaCopy fs = true ∧
      hasRemainingKeyedCommBeta29H fs = true ∧
      hasRemainingStackIndexed31H fs = true ∧
      coveredUnbalancedStack fs = true ∧
      coveredArgSelfNested fs = true ∧
      (¬ ∃ v, ReadsRoot z.net v) ∧
      remainingScopes c3c2Term z ∧
      stackRead z (churchNumeral 8) ∧
      c3c2Term.NormalFormOf (churchNumeral 8) ∧
      projects c3c2Term (retained z) := by
  let pair := c3c2CopyFirstResult.get c3c2CopyFirstResult_some
  let fs := pair.1
  let z := pair.2
  have hTr : Trace (RefFire keyOracle) fs (refInit allAppPlacement c3c2Term) z :=
    runSchedule_sound (Option.some_get c3c2CopyFirstResult_some).symm
  have hChecks := c3c2CopyFirst_checks
  simp only [Bool.and_eq_true] at hChecks
  rcases hChecks with ⟨⟨⟨hPass, hOut31⟩, hCov32⟩, hBlkB⟩
  have hTerm : Terminal (RefStep keyOracle) z := terminal_of_passive_wires hPass
  have hOut29 : hasRemainingKeyedCommBeta29H fs = true :=
    hasRemainingKeyedCommBeta29H_of_hasRemainingStackIndexed31H hOut31
  have hHasRoot : NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true :=
    hasRootLambdaCopy_of_hasRemainingKeyedCommBeta29H hOut29
  have hHasNonVac : hasNonVacuousRootLambdaCopy fs = true :=
    hasNonVacuous_of_hasRemainingKeyedCommBeta29H hOut29
  have hOutside28I : hasRemainingRootLambdaCopy fs = true :=
    hasRemainingRootLambdaCopy_of_hasRemainingKeyedCommBeta29H hOut29
  have hCov : coveredArgSelfNested fs = true := coveredArgSelfNested_of_coveredUnbalancedStack hCov32
  have hBlocked : ¬ ∃ v, ReadsRoot z.net v := no_readsRoot_of_readBlocked hBlkB
  obtain ⟨w, hRed, hs, hObs⟩ := finite_prefix_argSelfNested c3c2Term_closed hTr hCov
  have hNorm : w.normal = true := stackRead_terminal_normal c3c2Term_closed hTr.steps hTerm hs
  have hNF : c3c2Term.NormalFormOf w := ⟨hRed, hNorm⟩
  have hEqW : w = churchNumeral 8 := hNF.unique c3c2Term_normalForm
  subst hEqW
  have hProj : projects c3c2Term (retained z) :=
    (ScopedReferenceReading.projects_iff c3c2Term_closed).mpr
      ⟨churchNumeral 8, (hObs _).mpr rfl, hNF⟩
  have hO3 : remainingScopes c3c2Term z :=
    (NativeReferenceCoverage.remainingScopes_iff c3c2Term_closed hTr.steps).mpr
      ((NativeReferenceObligations.scopedResult_iff c3c2Term_closed).mpr hProj)
  exact ⟨fs, z, hTr, hTerm, hHasRoot, hHasNonVac, hOutside28I, hOut29, hOut31, hCov32, hCov,
    hBlocked, hO3, hs, hNF, hProj⟩

set_option maxRecDepth 600000 in
set_option maxHeartbeats 24000000 in
private theorem c3c2_hf_ne_cf_posIds :
    ((c3c2HeadFirstResult.get c3c2HeadFirstResult_some).1.map Frame.positiveId ==
     (c3c2CopyFirstResult.get c3c2CopyFirstResult_some).1.map Frame.positiveId) = false := by
  decide +kernel

set_option maxRecDepth 600000 in
/-- **Schedule-Independent `O3` Agreement on `C3 C2 → C8` (`c3_c2_schedule_independent_agreement`)**:
    Exhibits BOTH distinct 40-step whole-net schedules — **HEAD-FIRST** AND **COPY-FIRST**
    (BOTH strictly outside Track 31H!) — reaching genuine `O3` halts `z_hf` and `z_cf` whose
    retained public readings BOTH uniquely denote `churchNumeral 8`! -/
theorem c3_c2_schedule_independent_agreement :
    ∃ (fs_hf fs_cf : List Frame) (z_hf z_cf : RefState),
      fs_hf ≠ fs_cf ∧
      Trace (RefFire keyOracle) fs_hf (refInit allAppPlacement c3c2Term) z_hf ∧
      Trace (RefFire keyOracle) fs_cf (refInit allAppPlacement c3c2Term) z_cf ∧
      Terminal (RefStep keyOracle) z_hf ∧
      Terminal (RefStep keyOracle) z_cf ∧
      coveredArgSelfNested fs_hf = true ∧
      coveredArgSelfNested fs_cf = true ∧
      remainingScopes c3c2Term z_hf ∧
      remainingScopes c3c2Term z_cf ∧
      (∀ a, reading.denotes (retained z_hf) a ↔ a = churchNumeral 8) ∧
      (∀ a, reading.denotes (retained z_cf) a ↔ a = churchNumeral 8) := by
  let pairH := c3c2HeadFirstResult.get c3c2HeadFirstResult_some
  let pairC := c3c2CopyFirstResult.get c3c2CopyFirstResult_some
  have hTrH : Trace (RefFire keyOracle) pairH.1 (refInit allAppPlacement c3c2Term) pairH.2 :=
    runSchedule_sound (Option.some_get c3c2HeadFirstResult_some).symm
  have hTrC : Trace (RefFire keyOracle) pairC.1 (refInit allAppPlacement c3c2Term) pairC.2 :=
    runSchedule_sound (Option.some_get c3c2CopyFirstResult_some).symm
  have hNe : pairH.1 ≠ pairC.1 := by
    intro eq
    have hDiff := c3c2_hf_ne_cf_posIds
    change (pairH.1.map Frame.positiveId == pairC.1.map Frame.positiveId) = false at hDiff
    rw [eq, beq_self_eq_true] at hDiff; cases hDiff
  have hChecksH := c3c2HeadFirst_checks
  have hChecksC := c3c2CopyFirst_checks
  simp only [Bool.and_eq_true] at hChecksH hChecksC
  rcases hChecksH with ⟨⟨⟨hPassH, _⟩, hCov32H⟩, _⟩
  rcases hChecksC with ⟨⟨⟨hPassC, _⟩, hCov32C⟩, _⟩
  have hTermH : Terminal (RefStep keyOracle) pairH.2 := terminal_of_passive_wires hPassH
  have hTermC : Terminal (RefStep keyOracle) pairC.2 := terminal_of_passive_wires hPassC
  have hCovH := coveredArgSelfNested_of_coveredUnbalancedStack hCov32H
  have hCovC := coveredArgSelfNested_of_coveredUnbalancedStack hCov32C
  obtain ⟨wH, hRedH, hsH, obsH⟩ := finite_prefix_argSelfNested c3c2Term_closed hTrH hCovH
  obtain ⟨wC, hRedC, hsC, obsC⟩ := finite_prefix_argSelfNested c3c2Term_closed hTrC hCovC
  have hNFH : c3c2Term.NormalFormOf wH := ⟨hRedH, stackRead_terminal_normal c3c2Term_closed hTrH.steps hTermH hsH⟩
  have hNFC : c3c2Term.NormalFormOf wC := ⟨hRedC, stackRead_terminal_normal c3c2Term_closed hTrC.steps hTermC hsC⟩
  have hEqH : wH = churchNumeral 8 := hNFH.unique c3c2Term_normalForm
  have hEqC : wC = churchNumeral 8 := hNFC.unique c3c2Term_normalForm
  subst hEqH; subst hEqC
  have hProjH : projects c3c2Term (retained pairH.2) :=
    (ScopedReferenceReading.projects_iff c3c2Term_closed).mpr ⟨churchNumeral 8, (obsH _).mpr rfl, hNFH⟩
  have hProjC : projects c3c2Term (retained pairC.2) :=
    (ScopedReferenceReading.projects_iff c3c2Term_closed).mpr ⟨churchNumeral 8, (obsC _).mpr rfl, hNFC⟩
  have hO3H : remainingScopes c3c2Term pairH.2 :=
    (NativeReferenceCoverage.remainingScopes_iff c3c2Term_closed hTrH.steps).mpr
      ((NativeReferenceObligations.scopedResult_iff c3c2Term_closed).mpr hProjH)
  have hO3C : remainingScopes c3c2Term pairC.2 :=
    (NativeReferenceCoverage.remainingScopes_iff c3c2Term_closed hTrC.steps).mpr
      ((NativeReferenceObligations.scopedResult_iff c3c2Term_closed).mpr hProjC)
  exact ⟨pairH.1, pairC.1, pairH.2, pairC.2, hNe, hTrH, hTrC, hTermH, hTermC,
    hCovH, hCovC, hO3H, hO3C, obsH, obsC⟩

/-! ### Witness 3: `argAway = false` SELF-NESTED-IN-ARGUMENT WHOLE-NET WITNESS
         (BETA-FIRST `C3 C2 → C8` 40-Step `O3` Halt — STRICTLY OUTSIDE TRACK 32G!) -/

private def c3c2BetaFirstSched : List (Nat × Nat × Tag × Tag) :=
  [(2, 1, .lam, .app), (9, 7, .lam, .dupNeg), (14, 4, .lam, .app),
   (15, 8, .lam, .dupNeg), (19, 6, .lam, .app), (18, 5, .lam, .app),
   (10, 17, .lam, .dupNeg), (23, 21, .lam, .dupNeg), (16, 13, .dupPos, .dupNeg),
   (26, 30, .lam, .dupNeg), (20, 31, .dupPos, .dupNeg), (27, 38, .lam, .dupNeg),
   (33, 12, .dupPos, .app), (35, 46, .lam, .app), (24, 48, .dupPos, .dupNeg),
   (41, 47, .dupPos, .app), (43, 50, .lam, .app), (28, 52, .dupPos, .dupNeg),
   (32, 11, .dupPos, .app), (34, 54, .lam, .app), (57, 25, .dupPos, .dupNeg),
   (49, 56, .dupPos, .dupNeg), (40, 55, .dupPos, .app), (42, 56, .lam, .app),
   (59, 29, .dupPos, .dupNeg), (53, 58, .dupPos, .dupNeg), (3, 0, .lam, .nfrcNeg),
   (22, 60, .lam, .nfrcNeg), (59, 39, .nfrcPos, .dupNeg), (65, 51, .nfrcPos, .app),
   (64, 57, .nfrcPos, .app), (72, 45, .nfrcPos, .dupNeg), (73, 37, .nfrcPos, .dupNeg),
   (76, 63, .nfrcPos, .nfrcNeg), (69, 71, .nfrcPos, .nfrcNeg), (44, 68, .dupPos, .nfrcNeg),
   (74, 79, .nfrcPos, .nfrcNeg), (36, 80, .dupPos, .nfrcNeg), (62, 83, .nfrcPos, .nfrcNeg),
   (77, 82, .nfrcPos, .nfrcNeg)]

set_option maxRecDepth 600000 in
set_option maxHeartbeats 24000000 in
private def c3c2BetaFirstResult :=
  runSchedule keyOracle c3c2BetaFirstSched (refInit allAppPlacement c3c2Term)

set_option maxRecDepth 600000 in
set_option maxHeartbeats 24000000 in
private theorem c3c2BetaFirstResult_some : c3c2BetaFirstResult.isSome = true := by decide +kernel

set_option maxRecDepth 600000 in
set_option maxHeartbeats 24000000 in
private theorem c3c2BetaFirst_checks :
    let pair := c3c2BetaFirstResult.get c3c2BetaFirstResult_some
    (pair.2.net.wires.all PassiveGraph.passive &&
     hasArgSelfNestedBeta pair.1 &&
     hasRemainingUnbalancedStack32G pair.1 &&
     coveredArgSelfNested pair.1 &&
     readBlocked pair.2.net 20 [] (.pin 0)) = true := by decide +kernel

set_option maxRecDepth 600000 in
/-- **Witness 3 (CONCRETE `argAway = false` SELF-NESTED-IN-ARGUMENT WHOLE-NET WITNESS —
    STRICTLY OUTSIDE TRACK 32G!)**:
    On `C3 C2 → C8` under the 40-step beta-first schedule, Step 23 fires active β `(42, 56)`
    whose OWN argument reaches `(.port 56 2)` from `(.port 59 1)` under fan stack `[true]`:
    1. Genuine 40-step whole-net `RefFire keyOracle` trace to `Terminal`,
    2. **`hasArgSelfNestedBeta fs = true`** (explicitly certifies `argAway = false` hitting `(.port n 2)`!),
    3. **`hasRemainingUnbalancedStack32G fs = true`** (STRICTLY OUTSIDE Track 32G — and hence
       strictly outside Tracks 31H, 29H, 28I, 27D, and upstream!),
    4. **`coveredArgSelfNested fs = true`** (UNCONDITIONALLY COVERED by Track 33G's
       `checkStackArgSelfNestedBeta` + `stack_parallel_self_nested_beta_develop`!),
    5. Genuine `O3` halt (`¬ ∃ v, ReadsRoot z.net v`, `remainingScopes c3c2Term z`),
       `stackRead z (churchNumeral 8)`, `c3c2Term.NormalFormOf (churchNumeral 8)`, and
       `projects c3c2Term (retained z)`! -/
theorem arg_self_nested_beta_full_halt :
    ∃ (fs : List Frame) (z : RefState),
      Trace (RefFire keyOracle) fs (refInit allAppPlacement c3c2Term) z ∧
      Terminal (RefStep keyOracle) z ∧
      hasArgSelfNestedBeta fs = true ∧
      NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true ∧
      hasNonVacuousRootLambdaCopy fs = true ∧
      hasRemainingRootLambdaCopy fs = true ∧
      hasRemainingKeyedCommBeta29H fs = true ∧
      hasRemainingStackIndexed31H fs = true ∧
      hasRemainingUnbalancedStack32G fs = true ∧
      coveredArgSelfNested fs = true ∧
      (¬ ∃ v, ReadsRoot z.net v) ∧
      remainingScopes c3c2Term z ∧
      stackRead z (churchNumeral 8) ∧
      c3c2Term.NormalFormOf (churchNumeral 8) ∧
      projects c3c2Term (retained z) := by
  let pair := c3c2BetaFirstResult.get c3c2BetaFirstResult_some
  let fs := pair.1
  let z := pair.2
  have hTr : Trace (RefFire keyOracle) fs (refInit allAppPlacement c3c2Term) z :=
    runSchedule_sound (Option.some_get c3c2BetaFirstResult_some).symm
  have hChecks := c3c2BetaFirst_checks
  simp only [Bool.and_eq_true] at hChecks
  rcases hChecks with ⟨⟨⟨⟨hPass, hArgSN⟩, hOut32⟩, hCov⟩, hBlkB⟩
  have hTerm : Terminal (RefStep keyOracle) z := terminal_of_passive_wires hPass
  have hOut31 : hasRemainingStackIndexed31H fs = true :=
    hasRemainingStackIndexed31H_of_hasRemainingUnbalancedStack hOut32
  have hOut29 : hasRemainingKeyedCommBeta29H fs = true :=
    hasRemainingKeyedCommBeta29H_of_hasRemainingUnbalancedStack hOut32
  have hOutside28I : hasRemainingRootLambdaCopy fs = true :=
    hasRemainingRootLambdaCopy_of_hasRemainingUnbalancedStack hOut32
  have hHasNonVac : hasNonVacuousRootLambdaCopy fs = true :=
    hasNonVacuous_of_hasRemainingUnbalancedStack hOut32
  have hHasRoot : NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true :=
    hasRootLambdaCopy_of_hasRemainingUnbalancedStack hOut32
  have hBlocked : ¬ ∃ v, ReadsRoot z.net v := no_readsRoot_of_readBlocked hBlkB
  obtain ⟨w, hRed, hs, hObs⟩ := finite_prefix_argSelfNested c3c2Term_closed hTr hCov
  have hNorm : w.normal = true := stackRead_terminal_normal c3c2Term_closed hTr.steps hTerm hs
  have hNF : c3c2Term.NormalFormOf w := ⟨hRed, hNorm⟩
  have hEqW : w = churchNumeral 8 := hNF.unique c3c2Term_normalForm
  subst hEqW
  have hProj : projects c3c2Term (retained z) :=
    (ScopedReferenceReading.projects_iff c3c2Term_closed).mpr
      ⟨churchNumeral 8, (hObs _).mpr rfl, hNF⟩
  have hO3 : remainingScopes c3c2Term z :=
    (NativeReferenceCoverage.remainingScopes_iff c3c2Term_closed hTr.steps).mpr
      ((NativeReferenceObligations.scopedResult_iff c3c2Term_closed).mpr hProj)
  exact ⟨fs, z, hTr, hTerm, hArgSN, hHasRoot, hHasNonVac, hOutside28I, hOut29, hOut31, hOut32,
    hCov, hBlocked, hO3, hs, hNF, hProj⟩

set_option maxRecDepth 600000 in
set_option maxHeartbeats 24000000 in
/-- **Triple-Schedule `O3` Agreement on `C3 C2 → C8` (`c3_c2_triple_schedule_agreement`)**:
    Exhibits THREE pairwise distinct 40-step whole-net schedules on `C3 C2 → C8` —
    **HEAD-FIRST** (Track 32G), **COPY-FIRST** (Track 32G), AND **BETA-FIRST** (`argAway = false`,
    strictly outside Track 32G!) — ALL reaching genuine `O3` halts whose retained public readings
    ALL uniquely denote `churchNumeral 8`! -/
theorem c3_c2_triple_schedule_agreement :
    ∃ (fs_hf fs_cf fs_bf : List Frame) (z_hf z_cf z_bf : RefState),
      fs_hf ≠ fs_cf ∧ fs_hf ≠ fs_bf ∧ fs_cf ≠ fs_bf ∧
      Trace (RefFire keyOracle) fs_hf (refInit allAppPlacement c3c2Term) z_hf ∧
      Trace (RefFire keyOracle) fs_cf (refInit allAppPlacement c3c2Term) z_cf ∧
      Trace (RefFire keyOracle) fs_bf (refInit allAppPlacement c3c2Term) z_bf ∧
      Terminal (RefStep keyOracle) z_hf ∧
      Terminal (RefStep keyOracle) z_cf ∧
      Terminal (RefStep keyOracle) z_bf ∧
      coveredUnbalancedStack fs_hf = true ∧
      coveredUnbalancedStack fs_cf = true ∧
      hasRemainingUnbalancedStack32G fs_bf = true ∧
      hasArgSelfNestedBeta fs_bf = true ∧
      coveredArgSelfNested fs_hf = true ∧
      coveredArgSelfNested fs_cf = true ∧
      coveredArgSelfNested fs_bf = true ∧
      remainingScopes c3c2Term z_hf ∧
      remainingScopes c3c2Term z_cf ∧
      remainingScopes c3c2Term z_bf ∧
      (∀ a, reading.denotes (retained z_hf) a ↔ a = churchNumeral 8) ∧
      (∀ a, reading.denotes (retained z_cf) a ↔ a = churchNumeral 8) ∧
      (∀ a, reading.denotes (retained z_bf) a ↔ a = churchNumeral 8) := by
  let pairH := c3c2HeadFirstResult.get c3c2HeadFirstResult_some
  let pairC := c3c2CopyFirstResult.get c3c2CopyFirstResult_some
  let pairB := c3c2BetaFirstResult.get c3c2BetaFirstResult_some
  have hTrH : Trace (RefFire keyOracle) pairH.1 (refInit allAppPlacement c3c2Term) pairH.2 :=
    runSchedule_sound (Option.some_get c3c2HeadFirstResult_some).symm
  have hTrC : Trace (RefFire keyOracle) pairC.1 (refInit allAppPlacement c3c2Term) pairC.2 :=
    runSchedule_sound (Option.some_get c3c2CopyFirstResult_some).symm
  have hTrB : Trace (RefFire keyOracle) pairB.1 (refInit allAppPlacement c3c2Term) pairB.2 :=
    runSchedule_sound (Option.some_get c3c2BetaFirstResult_some).symm
  have hChecksH := c3c2HeadFirst_checks
  have hChecksC := c3c2CopyFirst_checks
  have hChecksB := c3c2BetaFirst_checks
  simp only [Bool.and_eq_true] at hChecksH hChecksC hChecksB
  rcases hChecksH with ⟨⟨⟨hPassH, _⟩, hCov32H⟩, _⟩
  rcases hChecksC with ⟨⟨⟨hPassC, _⟩, hCov32C⟩, _⟩
  rcases hChecksB with ⟨⟨⟨⟨hPassB, hArgSNB⟩, hOut32B⟩, hCovB⟩, _⟩
  have hNeHC : pairH.1 ≠ pairC.1 := by
    intro eq
    have hDiff := c3c2_hf_ne_cf_posIds
    change (pairH.1.map Frame.positiveId == pairC.1.map Frame.positiveId) = false at hDiff
    rw [eq, beq_self_eq_true] at hDiff; cases hDiff
  have hNeHB : pairH.1 ≠ pairB.1 := by
    intro eq; rw [eq] at hCov32H
    unfold hasRemainingUnbalancedStack32G hasRemainingUnbalancedStack at hOut32B
    rw [hCov32H] at hOut32B; cases hOut32B
  have hNeCB : pairC.1 ≠ pairB.1 := by
    intro eq; rw [eq] at hCov32C
    unfold hasRemainingUnbalancedStack32G hasRemainingUnbalancedStack at hOut32B
    rw [hCov32C] at hOut32B; cases hOut32B
  have hTermH : Terminal (RefStep keyOracle) pairH.2 := terminal_of_passive_wires hPassH
  have hTermC : Terminal (RefStep keyOracle) pairC.2 := terminal_of_passive_wires hPassC
  have hTermB : Terminal (RefStep keyOracle) pairB.2 := terminal_of_passive_wires hPassB
  have hCovH := coveredArgSelfNested_of_coveredUnbalancedStack hCov32H
  have hCovC := coveredArgSelfNested_of_coveredUnbalancedStack hCov32C
  obtain ⟨wH, hRedH, hsH, obsH⟩ := finite_prefix_argSelfNested c3c2Term_closed hTrH hCovH
  obtain ⟨wC, hRedC, hsC, obsC⟩ := finite_prefix_argSelfNested c3c2Term_closed hTrC hCovC
  obtain ⟨wB, hRedB, hsB, obsB⟩ := finite_prefix_argSelfNested c3c2Term_closed hTrB hCovB
  have hNFH : c3c2Term.NormalFormOf wH := ⟨hRedH, stackRead_terminal_normal c3c2Term_closed hTrH.steps hTermH hsH⟩
  have hNFC : c3c2Term.NormalFormOf wC := ⟨hRedC, stackRead_terminal_normal c3c2Term_closed hTrC.steps hTermC hsC⟩
  have hNFB : c3c2Term.NormalFormOf wB := ⟨hRedB, stackRead_terminal_normal c3c2Term_closed hTrB.steps hTermB hsB⟩
  have hEqH : wH = churchNumeral 8 := hNFH.unique c3c2Term_normalForm
  have hEqC : wC = churchNumeral 8 := hNFC.unique c3c2Term_normalForm
  have hEqB : wB = churchNumeral 8 := hNFB.unique c3c2Term_normalForm
  subst hEqH; subst hEqC; subst hEqB
  have hO3H : remainingScopes c3c2Term pairH.2 :=
    (NativeReferenceCoverage.remainingScopes_iff c3c2Term_closed hTrH.steps).mpr
      ((NativeReferenceObligations.scopedResult_iff c3c2Term_closed).mpr
        ((ScopedReferenceReading.projects_iff c3c2Term_closed).mpr ⟨churchNumeral 8, (obsH _).mpr rfl, hNFH⟩))
  have hO3C : remainingScopes c3c2Term pairC.2 :=
    (NativeReferenceCoverage.remainingScopes_iff c3c2Term_closed hTrC.steps).mpr
      ((NativeReferenceObligations.scopedResult_iff c3c2Term_closed).mpr
        ((ScopedReferenceReading.projects_iff c3c2Term_closed).mpr ⟨churchNumeral 8, (obsC _).mpr rfl, hNFC⟩))
  have hO3B : remainingScopes c3c2Term pairB.2 :=
    (NativeReferenceCoverage.remainingScopes_iff c3c2Term_closed hTrB.steps).mpr
      ((NativeReferenceObligations.scopedResult_iff c3c2Term_closed).mpr
        ((ScopedReferenceReading.projects_iff c3c2Term_closed).mpr ⟨churchNumeral 8, (obsB _).mpr rfl, hNFB⟩))
  exact ⟨pairH.1, pairC.1, pairB.1, pairH.2, pairC.2, pairB.2, hNeHC, hNeHB, hNeCB,
    hTrH, hTrC, hTrB, hTermH, hTermC, hTermB, hCov32H, hCov32C, hOut32B, hArgSNB,
    hCovH, hCovC, hCovB, hO3H, hO3C, hO3B, obsH, obsC, obsB⟩

end Part5Witnesses33G
end S8S10.PortOrigin.ArgSelfNestedBetaCoverage
