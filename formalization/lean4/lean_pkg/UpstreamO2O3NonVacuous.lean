import S8S10.NativeNoRootLambdaCopyCoverage

/-!
# Sprint 28 Track 28I — Advancing Upstream `O2/O3` Beyond Vacuous `LAM × DUP-`
# to Non-Vacuous Identity & Linear/Single-Use Root `LAM × DUP-` Coverage

This module compiles directly against the read-only upstream `s8s10-bookkeeping` + `lamping`
`.olean`s (`S8S10.NativeNoRootLambdaCopyCoverage` and transitive modules) and strictly extends
BOTH upstream `S8S10.PortOrigin.NativeNoRootLambdaCopyCoverage.contract_iff` AND Sprint 27
Track 27D's vacuous-only sharpening (`hasNonVacuousRootLambdaCopy`) into genuinely
**non-vacuous** root-component `LAM × DUP-` traces!

## Core Results

1. **Part 0 — `labelKey` Evolution, `ReadsRoot ↔ keyedRead` Bridge & Keyed Terminal Normality**:
   - Proves exact `NativeRetainedFanNames.labelKey` preservation for surviving nodes under any
     `RefFire`, and proves that under any `LAM × DUP-`, BOTH newborn fronts
     `(base + 2, .dupPos)` (binder front) and `(base + 3, .dupNeg)` (body front) inherit the
     **exact same `ForkKey`** as the consumed negative fan `n`.
   - Proves `readsRoot_implies_keyedRead` (exact same fuel) and
     `keyedRead_to_readsRoot_of_noDupPos` (exact same fuel whenever the root component has no
     `.dupPos`).
   - Proves `keyedRead_terminal_normal`: at any reachable whole-net halt, `keyedRead z v`
     unconditionally guarantees `v.normal = true` (extending `DemandPhase.terminal_normal`
     to `.dupPos`-carrying keyed reads!).

2. **Part 1 — Case 1: Non-Vacuous Identity Root `LAM × DUP-` (`λx. x`) Preservation**:
   - Proves `step_identity_lambdaCopy_keyedRead` (exact `keyedRead` preservation at fuel `2 * k`
     across arbitrary nesting, sharing, and ambient `.dupPos` corridors, with ZERO key-uniqueness
     assumption!).
   - Proves `step_identity_copy_ann_readsRoot`: an identity `LAM × DUP-` paired with its matching
     `DUP+ × DUP-` annihilation produces two disjoint alpha-equivalent identity copies and
     preserves `DemandTransparentRead.ReadsRoot` at the **exact same fuel**.

3. **Part 2 — Case 2: Non-Vacuous Linear-Binder / Unique-Key Root `LAM × DUP-` (`λx. C[x]`)
   & Keyed-Mode Step Transport**:
   - Proves `step_uniqueKey_lambdaCopy_keyedRead`: ANY non-vacuous `LAM × DUP-` where the moving
     fan `n`'s `ForkKey` is unique among resident fans (covering all linear/single-use abstractions
     `λx. C[x]` such as `λx. λy. x`, `λx. (λy. y) x`, `λx. x (λy. y)`, and even distinct-key
     nonlinear bodies like `λx. x x`!) preserves `keyedRead` across arbitrary nesting!
   - Proves `step_vacuous_lambdaCopy_keyedRead`, `step_matching_annihilation_keyedRead` (for
     matching-key `DUP+ × DUP-` annihilation, including arbitrary cross-wire topologies!),
     `step_outside_keyedRead`, and `step_eraser_keyedRead`.

4. **Part 3 — Unified `ReadsRoot ↔ keyedRead` Trace Coverage & Drop-In Strict Sharpening of
   `contract_iff`**:
   - Combines `ReadsRoot` mode (all upstream `NativeNoRootLambdaCopyCoverage` steps + vacuous
     `LAM × DUP-`) and `keyedRead` mode (identity/unique-key/vacuous `LAM × DUP-` + matching
     `DUP+ × DUP-` annihilation + erasers + outside-root steps), automatically returning from
     `keyedRead` to `ReadsRoot` whenever `noRootDupPos` holds!
   - Proves `finite_prefix_linear`, `halt_linear`, `reads_join_linear`, `halts_agree_linear`, and
     the drop-in strict sharpening `contract_iff_linear_nonvacuous_sharpening` (strictly stronger
     than BOTH `NativeNoRootLambdaCopyCoverage.contract_iff` AND `contract_iff_vacuous_sharpening`).

5. **Part 4 — Concrete Strict-Extension Witnesses (Full Halting Traces!)**:
   - **Witness 1 (Identity non-vacuous root `LAM × DUP-`)**: `(λf. f f) (λx. x)` — complete live
     halting trace to normal form `λx. x`, unconditionally discharged by `halt_linear`!
   - **Witness 2 (Non-identity linear-binder root `LAM × DUP-`)**: `(λf. f f) (λx. λy. x)` —
     complete live halting trace through non-identity non-vacuous `LAM × DUP-`, vacuous inner
     `LAM × DUP-`, `DUP+ × DUP-` annihilation, `DUP+ × ERA-` erasure, beta, and NFRC wave to
     normal form `λy. λx. λz. x`, unconditionally discharged by `halt_linear`!
-/

namespace S8S10.PortOrigin.NonVacuousLambdaCopyCoverage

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
    PART 0 — `labelKey` Evolution, `ReadsRoot ↔ keyedRead` Bridge &
             Keyed Terminal Normality
    ============================================================================ -/

section Helpers

private theorem rawRead_succ [DecidableEq K] (g : Net Tag) (keyFn : Nat → Tag → K)
    (k : Nat) (env : List Nat) (st : FanContext.Context K) (e : Endpoint) :
    rawRead g keyFn (k + 1) env st e =
      let (v, next) := rawMove g keyFn e st
      match v with
      | .stuck => none
      | .binder n => match positions env n with | [i] => some (.var i) | _ => none
      | .abstraction n => (rawRead g keyFn k (n :: env) next (.port n 2)).map .lam
      | .application f a => (rawRead g keyFn k env next f).bind fun fn =>
          (rawRead g keyFn k env next a).map (.app fn)
      | .follow p => rawRead g keyFn k env next p := rfl

theorem rawRead_mono [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    {k m : Nat} {env : List Nat} {st : FanContext.Context K} {e : Endpoint} {v : Term}
    (hit : rawRead g keyFn k env st e = some v) (hle : k ≤ m) :
    rawRead g keyFn m env st e = some v := by
  induction k generalizing m env st e v with
  | zero => contradiction
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hsm : k ≤ m := Nat.le_of_succ_le_succ hle
    rw [rawRead_succ] at hit ⊢
    dsimp only at hit ⊢
    cases hm : rawMove g keyFn e st with
    | mk layer next =>
      rw [hm] at hit
      dsimp only at hit ⊢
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

private theorem rawMove_of_wire [DecidableEq K] {g : Net Tag} (reg : Regular g)
    (keyFn : Nat → Tag → K) {s : Endpoint} {i slot : Nat} {t : Tag}
    (w : g.HasWire s (.port i slot)) (m : (i, t) ∈ g.nodes) (st : FanContext.Context K) :
    rawMove g keyFn s st = action (some (t, keyFn i t)) i slot st := by
  simp only [rawMove, ReadbackSockets.mate_of_wire reg w, ReadbackSockets.label_of_mem reg m,
    Option.map_some]

private theorem zipIdx_succ (k : Nat) (xs : List Nat) :
    xs.zipIdx (k + 1) = (xs.zipIdx k).map fun (x, i) => (x, i + 1) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.zipIdx_cons, List.map_cons, ih (k + 1)]

private theorem positions_cons (a : Nat) (env : List Nat) (n : Nat) :
    positions (a :: env) n =
      (if a = n then [0] else []) ++ (positions env n).map (· + 1) := by
  unfold positions
  rw [List.zipIdx_cons, List.filterMap_cons, zipIdx_succ 0 env, List.filterMap_map]
  have hMap :
      (env.zipIdx.filterMap ((fun (x, i) => if x = n then some i else none) ∘
        fun (x, i) => (x, i + 1))) =
      (env.zipIdx.filterMap fun (x, i) => if x = n then some i else none).map (· + 1) := by
    rw [List.map_filterMap]
    congr 1
    funext ⟨x, i⟩
    by_cases h : x = n <;> simp [h]
  by_cases ha : a = n <;> simp [ha, hMap]

private theorem positions_cons_ne {a n : Nat} (hne : a ≠ n) (env : List Nat) :
    positions (a :: env) n = (positions env n).map (· + 1) := by
  simp [positions_cons, hne]

private theorem positions_cons_eq (n : Nat) (env : List Nat) :
    positions (n :: env) n = 0 :: (positions env n).map (· + 1) := by
  simp [positions_cons]

private theorem positions_nil_of_forall_ne {env : List Nat} {n : Nat}
    (hall : ∀ x ∈ env, x ≠ n) : positions env n = [] := by
  induction env with
  | nil => rfl
  | cons a tl ih =>
    rw [positions_cons_ne (hall a List.mem_cons_self),
      ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
    rfl

end Helpers

section KeyEvolution

private theorem refFire_source_eq {o : Oracle} {r s : RefState} {f : Frame}
    (fire : RefFire o r f s) : s.source? = r.source? := by
  unfold RefState.source?
  rw [fire.initialNet_eq]

private theorem refFire_placement_eq {o : Oracle} {r s : RefState} {f : Frame}
    (fire : RefFire o r f s) :
    SourcePlacementRecovery.placement s = SourcePlacementRecovery.placement r := by
  unfold SourcePlacementRecovery.placement
  rw [fire.initialNet_eq]

/-- Every surviving node `i < r.net.nextId` distinct from both contracted principals keeps its
    exact `NativeRetainedFanNames.labelKey` across ANY `RefFire` step. -/
theorem labelKey_surviving {o : Oracle} {r s : RefState} {f : Frame}
    (fire : RefFire o r f s) {i : Nat} {tag : Tag}
    (hlt : i < r.net.nextId) (hp : i ≠ f.positiveId) (hn : i ≠ f.negativeId) :
    labelKey s i tag = labelKey r i tag := by
  have hBefore : f.before = r.net := by cases fire; rfl
  have hPast : s.past = f :: r.past := by cases fire; rfl
  have hSrc : s.source? = r.source? := refFire_source_eq fire
  have hPl : SourcePlacementRecovery.placement s = SourcePlacementRecovery.placement r :=
    refFire_placement_eq fire
  have hInit : s.initialNet = r.initialNet := fire.initialNet_eq
  unfold labelKey key record
  congr 1
  rw [hSrc]
  cases r.source? with
  | none => rfl
  | some src =>
    simp only [Option.bind_some]
    have hVtx : CompleteMeetingKeys.vertex src s i tag = CompleteMeetingKeys.vertex src r i tag := by
      unfold CompleteMeetingKeys.vertex
      rw [hPl, hInit, hPast]
      simp only [TotalProducerHistory.extract, hBefore, if_pos hlt]
      have hne : (i != f.positiveId && i != f.negativeId) = true := by
        simp [hp, hn]
      simp [hne, guard]
    rw [hVtx]

private def lamPatch : Net Tag := (nativeRhs false .lam .dupNeg).getD ⟨[], []⟩

private theorem lam_native_patch (choice : Bool) : nativeRhs choice .lam .dupNeg = some lamPatch := by
  cases choice <;> rfl

private theorem lamPatch_lookup_2 : lamPatch.nodes.lookup 2 = some .dupPos := by decide
private theorem lamPatch_lookup_3 : lamPatch.nodes.lookup 3 = some .dupNeg := by decide

/-- Under ANY reachable `LAM × DUP-` step, the newborn binder front `(base + 2, .dupPos)`
    inherits the **exact same `labelKey`** as the consumed negative fan `n`. -/
theorem labelKey_lamCopy_binderFront {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r s : RefState} {f : Frame}
    (pre : Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f s) (isCopy : f.action = lambdaCopy) :
    labelKey s (r.net.nextId + 2) .dupPos = labelKey r f.negativeId .dupNeg := by
  have hSrcR : r.source? = some t := RefState.source_of_steps ct pre
  have hSrcS : s.source? = some t := (refFire_source_eq fire).trans hSrcR
  have hPl : SourcePlacementRecovery.placement s = SourcePlacementRecovery.placement r :=
    refFire_placement_eq fire
  have hInit : s.initialNet = r.initialNet := fire.initialNet_eq
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive isCopy
    have hb : b = .dupNeg := congrArg Action.negative isCopy
    subst ha; subst hb
    rw [lam_native_patch] at rule
    cases rule
    obtain ⟨trP, hTrP⟩ := (CompleteMeetingKeys.resident ct pre).mp cut.2.1
    obtain ⟨trN, hTrN⟩ := (CompleteMeetingKeys.resident ct pre).mp cut.2.2.1
    have hRhs : TotalProducerHistory.rhs lambdaCopy = some lamPatch := rfl
    have hVtx2 : CompleteMeetingKeys.vertex t
        ⟨contract nativeSignature r.net p n .lam .dupNeg lamPatch,
          frameOf o r p n .lam .dupNeg :: r.past⟩
        (r.net.nextId + 2) .dupPos =
        some (.output lambdaCopy 2 trP trN) := by
      unfold CompleteMeetingKeys.vertex
      rw [hPl, hInit]
      have hNotLt : ¬ r.net.nextId + 2 < r.net.nextId := by omega
      have hSub : r.net.nextId + 2 - r.net.nextId = 2 := by omega
      simp only [TotalProducerHistory.extract, frameOf, if_neg hNotLt, hSub, guard]
      change (CompleteMeetingKeys.vertex t r p .lam >>= fun x =>
        CompleteMeetingKeys.vertex t r n .dupNeg >>= fun y =>
          some (TotalProducerHistory.Tree.output lambdaCopy 2 x y)) = _
      rw [hTrP, hTrN]
      rfl
    unfold labelKey key record
    rw [hSrcS, hSrcR]
    simp only [nativeFan, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte,
      Option.bind_some]
    rw [hVtx2]
    change Option.map Prod.fst (fork (.output lambdaCopy 2 trP trN)) =
      Option.map Prod.fst ((CompleteMeetingKeys.vertex t r n .dupNeg).bind fork)
    rw [hTrN]
    simp only [Option.bind_some, fork]
    cases fork trN <;> simp

/-- Under ANY reachable `LAM × DUP-` step, the newborn body front `(base + 3, .dupNeg)`
    inherits the **exact same `labelKey`** as the consumed negative fan `n`. -/
theorem labelKey_lamCopy_bodyFront {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r s : RefState} {f : Frame}
    (pre : Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f s) (isCopy : f.action = lambdaCopy) :
    labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg := by
  have hSrcR : r.source? = some t := RefState.source_of_steps ct pre
  have hSrcS : s.source? = some t := (refFire_source_eq fire).trans hSrcR
  have hPl : SourcePlacementRecovery.placement s = SourcePlacementRecovery.placement r :=
    refFire_placement_eq fire
  have hInit : s.initialNet = r.initialNet := fire.initialNet_eq
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive isCopy
    have hb : b = .dupNeg := congrArg Action.negative isCopy
    subst ha; subst hb
    rw [lam_native_patch] at rule
    cases rule
    obtain ⟨trP, hTrP⟩ := (CompleteMeetingKeys.resident ct pre).mp cut.2.1
    obtain ⟨trN, hTrN⟩ := (CompleteMeetingKeys.resident ct pre).mp cut.2.2.1
    have hRhs : TotalProducerHistory.rhs lambdaCopy = some lamPatch := rfl
    have hVtx3 : CompleteMeetingKeys.vertex t
        ⟨contract nativeSignature r.net p n .lam .dupNeg lamPatch,
          frameOf o r p n .lam .dupNeg :: r.past⟩
        (r.net.nextId + 3) .dupNeg =
        some (.output lambdaCopy 3 trP trN) := by
      unfold CompleteMeetingKeys.vertex
      rw [hPl, hInit]
      have hNotLt : ¬ r.net.nextId + 3 < r.net.nextId := by omega
      have hSub : r.net.nextId + 3 - r.net.nextId = 3 := by omega
      simp only [TotalProducerHistory.extract, frameOf, if_neg hNotLt, hSub, guard]
      change (CompleteMeetingKeys.vertex t r p .lam >>= fun x =>
        CompleteMeetingKeys.vertex t r n .dupNeg >>= fun y =>
          some (TotalProducerHistory.Tree.output lambdaCopy 3 x y)) = _
      rw [hTrP, hTrN]
      rfl
    unfold labelKey key record
    rw [hSrcS, hSrcR]
    simp only [nativeFan, beq_self_eq_true, Bool.or_true, ↓reduceIte,
      Option.bind_some]
    rw [hVtx3]
    change Option.map Prod.fst (fork (.output lambdaCopy 3 trP trN)) =
      Option.map Prod.fst ((CompleteMeetingKeys.vertex t r n .dupNeg).bind fork)
    rw [hTrN]
    simp only [Option.bind_some, fork]
    cases fork trN <;> simp

end KeyEvolution

/-! ### 0.2 `DemandTransparentRead.ReadsRoot ↔ keyedRead` Bridge -/

section ReadsKeyedBridge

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
  have indices : (env.zipIdx.map Prod.snd).Nodup := by simp [List.zipIdx_map_snd, List.nodup_range']
  exact indices.sublist sub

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

private theorem finIdxOf_of_positions_singleton {env : List Nat} {n i : Nat}
    (hpos : positions env n = [i]) :
    ∃ hlt : i < env.length, env.finIdxOf? n = some ⟨i, hlt⟩ := by
  have hAt : env[i]? = some n := NativeBalancedFanRead.mem_positions.mp (by simp [hpos])
  obtain ⟨hlt, hEq⟩ := List.getElem?_eq_some_iff.mp hAt
  refine ⟨hlt, List.finIdxOf?_eq_some_iff.mpr ⟨hEq, ?_⟩⟩
  intro j hj hEqJ
  have hMemJ : j.val ∈ positions env n :=
    NativeBalancedFanRead.mem_positions.mpr ((List.getElem?_eq_getElem j.isLt).trans (congrArg some hEqJ))
  rw [hpos, List.mem_singleton] at hMemJ
  have hjlt : j.val < i := hj
  omega

/-- Every successful `DemandTransparentRead.readAt` yields an identical `rawRead` at the **exact
    same fuel** for ANY key function and ANY initial fan stack `st`. -/
theorem readAt_to_rawRead [DecidableEq K] {g : Net Tag} (keyFn : Nat → Tag → K)
    {fuel : Nat} {env : List Nat} {e : Endpoint} {v : Term}
    (hit : readAt g fuel env e = some v) (hnd : env.Nodup) (hold : OlderRead g env v)
    (st : FanContext.Context K) :
    rawRead g keyFn fuel env st e = some v := by
  induction fuel generalizing env e v st with
  | zero => contradiction
  | succ k ih =>
    rw [rawRead_succ]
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
          | dupPos =>
            rcases s with _ | _ | _ | s <;> simp [classify] at hit
          | eraPos | eraNeg =>
            rcases s with _ | _ | _ | s <;> simp [classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp [classify] at hit
            · rcases s1 with _ | s2
              · simp only [classify] at hit
                simp only [action]
                exact ih hit hnd hold _
              · rcases s2 with _ | s3
                · simp only [classify] at hit
                  simp only [action]
                  exact ih hit hnd hold _
                · simp [classify] at hit
          | frc | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · simp only [classify] at hit
              simp only [action, classify]
              exact ih hit hnd hold st
            · rcases s1 with _ | s2
              · simp only [classify] at hit
                simp only [action, classify]
                exact ih hit hnd hold st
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
              rw [ih hBody (List.nodup_cons.mpr ⟨hFresh, hnd⟩) hOld' st]
              rfl
            · rcases s1 with _ | s2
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
              · rcases s2 with _ | s3
                · simp only [classify] at hit
                  simp only [action, classify, Option.map_some]
                  obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  have hOF := olderRead_mono (s := fn) hold (by simp [termSize]; omega)
                  have hOA := olderRead_mono (s := arg) hold (by simp [termSize]; omega)
                  rw [ih hFn hnd hOF st, ih hArg hnd hOA st]
                  rfl
                · simp [classify] at hit
          | lapp =>
            rcases s with _ | s1
            · simp only [classify] at hit
              simp only [action, classify, Option.map_some]
              obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
              have hOF := olderRead_mono (s := fn) hold (by simp [termSize]; omega)
              have hOA := olderRead_mono (s := arg) hold (by simp [termSize]; omega)
              rw [ih hFn hnd hOF st, ih hArg hnd hOA st]
              rfl
            · simp [classify] at hit

/-- Every demand-transparent root read is immediately a `keyedRead` at the exact same fuel. -/
theorem readsRoot_implies_keyedRead {r : RefState} {v : Term}
    (h : DemandTransparentRead.ReadsRoot r.net v) : keyedRead r v := by
  obtain ⟨fuel, hit⟩ := h
  exact ⟨fuel, readAt_to_rawRead (labelKey r) hit List.nodup_nil (fun _ hm => nomatch hm) (fun _ => [])⟩

/-- Executable check: the root component of `g` contains NO `.dupPos` node. -/
def noRootDupPos (g : Net Tag) : Bool :=
  (RootComponentProjection.names g).all fun i => Readback.label g i != some .dupPos

/-- Whenever the root component has no `.dupPos` (`noRootDupPos g = true`), any successful
    `rawRead` lifts directly back to `DemandTransparentRead.readAt` at the **exact same fuel**. -/
theorem rawRead_to_readAt_of_noDupPos [DecidableEq K] {g : Net Tag} {pol : Polarity}
    (wf : g.WellFormed nativeSignature [pol]) (keyFn : Nat → Tag → K)
    (hNoPos : noRootDupPos g = true)
    {fuel : Nat} {env : List Nat} {st : FanContext.Context K} {e : Endpoint} {v : Term}
    (vis : Visible g e) (hit : rawRead g keyFn fuel env st e = some v) :
    readAt g fuel env e = some v := by
  induction fuel generalizing env st e v with
  | zero => contradiction
  | succ k ih =>
    rw [rawRead_succ] at hit
    unfold rawMove at hit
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
          have hAll := List.all_eq_true.mp hNoPos n hInRoot
          simpa using hAll
        cases hlab : Readback.label g n with
        | none =>
          simp only [hlab, Option.map_none] at hit ⊢
          rcases s with _ | _ | _ | s <;> simp [action, classify] at hit
        | some tag =>
          have hTagNe : tag ≠ .dupPos := fun eq => hNotPos (by rw [hlab, eq])
          simp only [hlab, Option.map_some] at hit ⊢
          cases tag with
          | dupPos => exact (hTagNe rfl).elim
          | eraPos | eraNeg =>
            rcases s with _ | _ | _ | s <;> simp [action, classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp [action, classify] at hit
            · rcases s1 with _ | s2
              · simp only [action] at hit
                simp only [classify]
                exact ih ⟨hInRoot, by decide⟩ hit
              · rcases s2 with _ | s3
                · simp only [action] at hit
                  simp only [classify]
                  exact ih ⟨hInRoot, by decide⟩ hit
                · simp [action, classify] at hit
          | frc | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · simp only [action, classify] at hit ⊢
              exact ih ⟨hInRoot, by decide⟩ hit
            · rcases s1 with _ | s2
              · simp only [action, classify] at hit ⊢
                exact ih ⟨hInRoot, by decide⟩ hit
              · simp [action, classify] at hit
          | lam =>
            rcases s with _ | s1
            · simp only [action, classify, Option.map_some] at hit ⊢
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              rw [ih (e := .port n 2) ⟨hInRoot, by decide⟩ hBody]; rfl
            · rcases s1 with _ | s2
              · simp only [action, classify, Option.map_some] at hit ⊢
                cases hp : positions env n with
                | nil => simp [hp] at hit
                | cons i tl =>
                  cases tl with
                  | cons _ _ => simp [hp] at hit
                  | nil =>
                    rw [hp] at hit
                    dsimp only at hit
                    cases hit
                    obtain ⟨hlt, hfin⟩ := finIdxOf_of_positions_singleton hp
                    simp [hfin]
              · simp [action, classify] at hit
          | app =>
            rcases s with _ | s1
            · simp [action, classify] at hit
            · rcases s1 with _ | s2
              · simp [action, classify] at hit
              · rcases s2 with _ | s3
                · simp only [action, classify, Option.map_some] at hit ⊢
                  obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  rw [ih (e := .port n 0) ⟨hInRoot, by decide⟩ hFn,
                      ih (e := .port n 1) ⟨hInRoot, by decide⟩ hArg]; rfl
                · simp [action, classify] at hit
          | lapp =>
            rcases s with _ | s1
            · simp only [action, classify, Option.map_some] at hit ⊢
              obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
              rw [ih (e := .port n 2) ⟨hInRoot, by decide⟩ hFn,
                  ih (e := .port n 1) ⟨hInRoot, by decide⟩ hArg]; rfl
            · simp [action, classify] at hit

/-- Automatic return from `keyedRead` mode back to `DemandTransparentRead.ReadsRoot` whenever
    the root component is `.dupPos`-free (`noRootDupPos r.net = true`). -/
theorem keyedRead_to_readsRoot_of_noDupPos {r : RefState} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (hNoPos : noRootDupPos r.net = true)
    (hk : keyedRead r v) : DemandTransparentRead.ReadsRoot r.net v := by
  obtain ⟨fuel, hit⟩ := hk
  exact ⟨fuel, rawRead_to_readAt_of_noDupPos wf (labelKey r) hNoPos rfl hit⟩

/-! ### 0.3 Keyed Terminal Normality (`keyedRead_terminal_normal`) -/

private theorem color_along {g : Net Tag} (c : DemandPhase.Coloring g) {u v : Endpoint}
    (w : g.HasWire u v) : c.color u = c.color v :=
  w.elim (c.wires _ _) (fun h => (c.wires _ _ h).symm)

private theorem raw_cold_impossible [DecidableEq K] {g : Net Tag} (keyFn : Nat → Tag → K)
    (c : DemandPhase.Coloring g)
    (passive : ∀ i j, ¬ g.HasWire (.port i 0) (.port j 0))
    (noFrc : ∀ n, (n, .frc) ∉ g.nodes)
    {fuel i : Nat} {env : List Nat} {st : FanContext.Context K} {v : Term}
    (cold : c.color (.port i 0) = false)
    (envHot : DemandTransparentTerminal.HotEnv c env)
    (hit : rawRead g keyFn fuel env st (.port i 0) = some v) : False := by
  induction fuel generalizing i env st v with
  | zero => contradiction
  | succ k ih =>
    rw [rawRead_succ] at hit
    unfold rawMove at hit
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
        | none =>
          simp only [hlab, Option.map_none] at hit
          rcases s with _ | _ | _ | s <;> simp [action, classify] at hit
        | some tag =>
          have hLive : (n, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
          simp only [hlab, Option.map_some] at hit
          rcases s with _ | s1
          · exact passive i n hWire
          · cases tag with
            | eraPos | eraNeg | lapp | dupPos =>
              rcases s1 with _ | _ | _ <;> simp [action, classify] at hit
            | frc => exact noFrc n hLive
            | nfrcPos | nfrcNeg =>
              rcases s1 with _ | _
              · have hHot1 : c.color (.port n 1) = true := c.ports n _ hLive 1
                exact Bool.false_ne_true (hColS.symm.trans hHot1)
              · simp [action, classify] at hit
            | lam =>
              rcases s1 with _ | _
              · simp only [action, classify] at hit
                cases hp : positions env n with
                | nil => simp [hp] at hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => simp [hp] at hit
                  | nil =>
                    have hAt : env[idx]? = some n := NativeBalancedFanRead.mem_positions.mp (by rw [hp]; exact List.mem_cons_self)
                    have hMem : n ∈ env := List.mem_of_getElem? hAt
                    exact Bool.false_ne_true (hColS.symm.trans (envHot n hMem))
              · simp [action, classify] at hit
            | app =>
              rcases s1 with _ | s2
              · simp [action, classify] at hit
              · rcases s2 with _ | _
                · simp only [action, classify] at hit
                  obtain ⟨fn, hFn, _⟩ := Option.bind_eq_some_iff.mp hit
                  have hCol0 : c.color (.port n 0) = false :=
                    (c.ports n .app hLive 0).trans ((c.ports n .app hLive 2).symm.trans hColS)
                  exact ih hCol0 envHot hFn
                · simp [action, classify] at hit
            | dupNeg =>
              rcases s1 with _ | s2
              · simp only [action] at hit
                have hCol0 : c.color (.port n 0) = false :=
                  (c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 1).symm.trans hColS)
                exact ih hCol0 envHot hit
              · rcases s2 with _ | _
                · simp only [action] at hit
                  have hCol0 : c.color (.port n 0) = false :=
                    (c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 2).symm.trans hColS)
                  exact ih hCol0 envHot hit
                · simp [action, classify] at hit

private theorem raw_neutral_of_principal [DecidableEq K] {g : Net Tag} (keyFn : Nat → Tag → K)
    (c : DemandPhase.Coloring g)
    (passive : ∀ i j, ¬ g.HasWire (.port i 0) (.port j 0))
    (noFrc : ∀ n, (n, .frc) ∉ g.nodes)
    {fuel i : Nat} {env : List Nat} {st : FanContext.Context K} {v : Term}
    (envHot : DemandTransparentTerminal.HotEnv c env)
    (hit : rawRead g keyFn fuel env st (.port i 0) = some v) : v.isLam = false := by
  induction fuel generalizing i env st v with
  | zero => contradiction
  | succ k ih =>
    rw [rawRead_succ] at hit
    unfold rawMove at hit
    cases hm : Readback.mate g (.port i 0) with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin _ => simp [hm] at hit
      | port n s =>
        simp only [hm] at hit
        have hWire : g.HasWire (.port i 0) (.port n s) := PassiveReadNormal.mate_wire hm
        cases hlab : Readback.label g n with
        | none =>
          simp only [hlab, Option.map_none] at hit
          rcases s with _ | _ | _ | s <;> simp [action, classify] at hit
        | some tag =>
          have hLive : (n, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
          simp only [hlab, Option.map_some] at hit
          rcases s with _ | s1
          · exact (passive i n hWire).elim
          · cases tag with
            | eraPos | eraNeg | lapp | dupPos =>
              rcases s1 with _ | _ | _ <;> simp [action, classify] at hit
            | frc => exact (noFrc n hLive).elim
            | nfrcPos | nfrcNeg =>
              rcases s1 with _ | _
              · simp only [action, classify] at hit
                have hCold0 : c.color (.port n 0) = false := c.ports n _ hLive 0
                exact (raw_cold_impossible keyFn c passive noFrc hCold0 envHot hit).elim
              · simp [action, classify] at hit
            | lam =>
              rcases s1 with _ | _
              · simp only [action, classify] at hit
                cases hp : positions env n with
                | nil => simp [hp] at hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => simp [hp] at hit
                  | nil => simp [hp] at hit; subst hit; rfl
              · simp [action, classify] at hit
            | app =>
              rcases s1 with _ | s2
              · simp [action, classify] at hit
              · rcases s2 with _ | _
                · simp only [action, classify] at hit
                  obtain ⟨_, _, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  rfl
                · simp [action, classify] at hit
            | dupNeg =>
              rcases s1 with _ | s2
              · simp only [action] at hit; exact ih envHot hit
              · rcases s2 with _ | _
                · simp only [action] at hit; exact ih envHot hit
                · simp [action, classify] at hit

private theorem raw_normal_of_hot [DecidableEq K] {g : Net Tag} (keyFn : Nat → Tag → K)
    (c : DemandPhase.Coloring g)
    (passive : ∀ i j, ¬ g.HasWire (.port i 0) (.port j 0))
    (noFrc : ∀ n, (n, .frc) ∉ g.nodes)
    {fuel : Nat} {env : List Nat} {st : FanContext.Context K} {e : Endpoint} {v : Term}
    (hot : c.color e = true) (envHot : DemandTransparentTerminal.HotEnv c env)
    (hit : rawRead g keyFn fuel env st e = some v) : v.normal = true := by
  induction fuel generalizing env st e v with
  | zero => contradiction
  | succ k ih =>
    rw [rawRead_succ] at hit
    unfold rawMove at hit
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
        | none =>
          simp only [hlab, Option.map_none] at hit
          rcases s with _ | _ | _ | s <;> simp [action, classify] at hit
        | some tag =>
          have hLive : (n, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
          simp only [hlab, Option.map_some] at hit
          cases tag with
          | eraPos | eraNeg =>
            rcases s with _ | _ | _ | _ <;> simp [action, classify] at hit
          | frc => exact (noFrc n hLive).elim
          | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · have hCold0 : c.color (.port n 0) = false := c.ports n _ hLive 0
              exact (Bool.false_ne_true (hCold0.symm.trans hHotS)).elim
            · rcases s1 with _ | _
              · simp only [action, classify] at hit
                have hCold0 : c.color (.port n 0) = false := c.ports n _ hLive 0
                exact (raw_cold_impossible keyFn c passive noFrc hCold0 envHot hit).elim
              · simp [action, classify] at hit
          | lapp =>
            rcases s with _ | _
            · have hCold0 : c.color (.port n 0) = false :=
                (c.ports n .lapp hLive 0).trans (c.allowed n .lapp hLive rfl)
              exact (Bool.false_ne_true (hCold0.symm.trans hHotS)).elim
            · simp [action, classify] at hit
          | lam =>
            rcases s with _ | s1
            · simp only [action, classify] at hit
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hNode : c.nodePhase n = true := (c.ports n .lam hLive 0).symm.trans hHotS
              have hHot2 : c.color (.port n 2) = true := (c.ports n .lam hLive 2).trans hNode
              have hEnv' : DemandTransparentTerminal.HotEnv c (n :: env) := by
                intro m hm
                rcases List.mem_cons.mp hm with hmn | htl
                · subst hmn; exact (c.ports m .lam hLive 1).trans hNode
                · exact envHot m htl
              simpa [Term.normal] using ih hHot2 hEnv' hBody
            · rcases s1 with _ | _
              · simp only [action, classify] at hit
                cases hp : positions env n with
                | nil => simp [hp] at hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => simp [hp] at hit
                  | nil => simp [hp] at hit; subst hit; rfl
              · simp [action, classify] at hit
          | app =>
            rcases s with _ | s1
            · simp [action, classify] at hit
            · rcases s1 with _ | s2
              · simp [action, classify] at hit
              · rcases s2 with _ | _
                · simp only [action, classify] at hit
                  obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  have hNode : c.nodePhase n = true := (c.ports n .app hLive 2).symm.trans hHotS
                  have hHot0 : c.color (.port n 0) = true := (c.ports n .app hLive 0).trans hNode
                  have hHot1 : c.color (.port n 1) = true := (c.ports n .app hLive 1).trans hNode
                  have hNotLam : fn.isLam = false :=
                    raw_neutral_of_principal keyFn c passive noFrc envHot hFn
                  have hNormFn := ih hHot0 envHot hFn
                  have hNormArg := ih hHot1 envHot hArg
                  simp [Term.normal, hNotLam, hNormFn, hNormArg]
                · simp [action, classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp [action, classify] at hit
            · rcases s1 with _ | s2
              · simp only [action] at hit
                have hHot0 : c.color (.port n 0) = true :=
                  (c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 1).symm.trans hHotS)
                exact ih hHot0 envHot hit
              · rcases s2 with _ | _
                · simp only [action] at hit
                  have hHot0 : c.color (.port n 0) = true :=
                    (c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 2).symm.trans hHotS)
                  exact ih hHot0 envHot hit
                · simp [action, classify] at hit
          | dupPos =>
            rcases s with _ | _
            · simp only [action] at hit
              cases hst : st (keyFn n .dupPos) with
              | nil => simp [hst] at hit
              | cons b tl =>
                simp only [hst] at hit
                have hNode : c.nodePhase n = true := (c.ports n .dupPos hLive 0).symm.trans hHotS
                cases b with
                | false =>
                  have hHot1 : c.color (.port n 1) = true := (c.ports n .dupPos hLive 1).trans hNode
                  exact ih hHot1 envHot hit
                | true =>
                  have hHot2 : c.color (.port n 2) = true := (c.ports n .dupPos hLive 2).trans hNode
                  exact ih hHot2 envHot hit
            · simp [action, classify] at hit

/-- **Keyed Terminal Normality**: At ANY reachable whole-net halt `r` (even WITH surviving
    `.dupPos` corridors where ordinary `ReadsRoot` fails!), `keyedRead r v` unconditionally
    guarantees `v.normal = true`! -/
theorem keyedRead_terminal_normal {A : Placement} {t v : Term} {o : Oracle} {k : Nat} {r : RefState}
    (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (stop : Terminal (RefStep o) r) (hk : keyedRead r v) : v.normal = true := by
  obtain ⟨fuel, hit⟩ := hk
  obtain ⟨phase⟩ := DemandPhase.reachable ct pre
  have hPassive := DemandTransparentTerminal.passive_of_terminal
    (reference_compiled_wellFormed ct pre) ((ref_terminal_iff o r).mp stop)
  exact raw_normal_of_hot (labelKey r) phase hPassive
    (DemandTransparentTerminal.reachable_no_frc pre) phase.pin (by simp [DemandTransparentTerminal.HotEnv]) hit

end ReadsKeyedBridge

/-! ============================================================================
    PART 1 — `LAM × DUP-` Wire Infrastructure & Case 1: Identity `λx. x`
             Non-Vacuous Root `LAM × DUP-` Preservation
    ============================================================================ -/

section LamCopyGeometry

private abbrev lamOutput (g : Net Tag) (p n : Nat) :=
  contract nativeSignature g p n .lam .dupNeg lamPatch

private abbrev lamRouted (g : Net Tag) (p n : Nat) :=
  route .lam p n g.nextId

private theorem lam_wires (reg : Regular g) (active : ActiveAt nativeSignature g p n .lam .dupNeg)
    (u v : Endpoint) :
    (lamOutput g p n).HasWire u v ↔
      (∃ e d, g.HasWire e d ∧ lamRouted g p n e = some u ∧ lamRouted g p n d = some v) ∨
        Grid g.nextId u v :=
  FanNativeWires.wire_iff reg active (.inr rfl) (lam_native_patch false) u v

private theorem lam_move (reg : Regular g) (active : ActiveAt nativeSignature g p n .lam .dupNeg)
    (w : g.HasWire e d) (first : lamRouted g p n e = some u) (second : lamRouted g p n d = some v) :
    (lamOutput g p n).HasWire u v :=
  (lam_wires reg active _ _).mpr (.inl ⟨e, d, w, first, second⟩)

private theorem lam_born {g : Net Tag} (m : (i, t) ∈ lamPatch.nodes) :
    (g.nextId + i, t) ∈ (lamOutput g p n).nodes :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (g.nextId + j, t)) m)

private theorem lam_copy_node (g : Net Tag) (p n : Nat) (b : Bool) :
    (g.nextId + b.toNat, Tag.lam) ∈ (lamOutput g p n).nodes := by
  apply lam_born; cases b <;> decide

private theorem lam_binder_front_node (g : Net Tag) (p n : Nat) :
    (g.nextId + 2, Tag.dupPos) ∈ (lamOutput g p n).nodes := by
  apply lam_born; decide

private theorem lam_body_front_node (g : Net Tag) (p n : Nat) :
    (g.nextId + 3, Tag.dupNeg) ∈ (lamOutput g p n).nodes := by
  apply lam_born; decide

private theorem lam_binder_grid_wire (reg : Regular g)
    (active : ActiveAt nativeSignature g p n .lam .dupNeg) (b : Bool) :
    (lamOutput g p n).HasWire (.port (g.nextId + b.toNat) 1)
      (.port (g.nextId + 2) (b.toNat + 1)) :=
  (lam_wires reg active _ _).mpr (.inr ⟨b.toNat, 0, by cases b <;> decide, by decide, .inl ⟨rfl, rfl⟩⟩)

private theorem lam_body_grid_wire (reg : Regular g)
    (active : ActiveAt nativeSignature g p n .lam .dupNeg) (b : Bool) :
    (lamOutput g p n).HasWire (.port (g.nextId + b.toNat) 2)
      (.port (g.nextId + 3) (b.toNat + 1)) :=
  (lam_wires reg active _ _).mpr (.inr ⟨b.toNat, 1, by cases b <;> decide, by decide, .inl ⟨rfl, rfl⟩⟩)

private theorem lam_unchanged (hp : i ≠ p) (hn : i ≠ n) (s : Nat) :
    lamRouted g p n (.port i s) = some (.port i s) := by
  simp [lamRouted, route, hp, hn]

private theorem lam_binder_route :
    lamRouted g p n (.port p 1) = some (.port (g.nextId + 2) 0) := by
  simp [lamRouted, route]

private theorem lam_body_route :
    lamRouted g p n (.port p 2) = some (.port (g.nextId + 3) 0) := by
  simp [lamRouted, route]

private theorem lam_arm_route (ne : p ≠ n) (b : Bool) :
    lamRouted g p n (.port n (b.toNat + 1)) = some (.port (g.nextId + b.toNat) 0) := by
  cases b <;> simp [lamRouted, route, Ne.symm ne]

private theorem lam_other_unique (reg : Regular g) (w : g.HasWire x y) (v : g.HasWire x z) : y = z :=
  Option.some.inj ((ReadbackSockets.mate_of_wire reg w).symm.trans (ReadbackSockets.mate_of_wire reg v))

private theorem lam_aux_of (reg : Regular g) (node : (i, t) ∈ g.nodes) (w : g.HasWire s (.port i k))
    (nz : k ≠ 0) : ∃ b : Bool, k = b.toNat + 1 := by
  have le := FanNativeWires.slot_of_wire reg node w.symm
  have width : t.aux.length ≤ 2 := by cases t <;> decide
  by_cases one : k = 1
  · exact ⟨false, one⟩
  · exact ⟨true, by change k = 2; omega⟩

/-- Executable check: frame `f` is a vacuous `LAM × DUP-` (`λ_. M`, binder wired to `.eraNeg`). -/
def isVacuousLambdaCopy (f : Frame) : Bool :=
  f.action == lambdaCopy &&
  match Readback.mate f.before (.port f.positiveId 1) with
  | some (.port e 0) => Readback.label f.before e == some .eraNeg
  | _ => false

/-- Executable check: frame `f` is a non-vacuous **identity** `LAM × DUP-` (`λx. x`, binder port
    `(.port p 1)` directly wired to body port `(.port p 2)`!). -/
def isIdentityLambdaCopy (f : Frame) : Bool :=
  f.action == lambdaCopy &&
  (f.before.wires.contains (.port f.positiveId 1, .port f.positiveId 2) ||
   f.before.wires.contains (.port f.positiveId 2, .port f.positiveId 1))

private theorem isIdentityLambdaCopy_wire {f : Frame} (h : isIdentityLambdaCopy f = true) :
    f.action = lambdaCopy ∧ f.before.HasWire (.port f.positiveId 1) (.port f.positiveId 2) := by
  unfold isIdentityLambdaCopy at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  exact ⟨h.1, h.2⟩

/-! ### 1.1 Case 1 — Identity Root `LAM × DUP-` Keyed-Read Preservation (Zero Key-Uniqueness Needed!) -/

/-- **Core Case 1 Theorem (`identity_lambdaCopy_rawRead`)**:
    When an identity lambda `p` (`λx. x`, `(.port p 1) -- (.port p 2)`) interacts with a negative
    fan `n` (`LAM × DUP-`), EVERY successful `rawRead` from any routed non-body socket is
    preserved at fuel `2 * fuel` for ANY initial stack `st` and ANY ambient `.dupPos` corridors —
    with **ZERO key-uniqueness assumption**! -/
theorem identity_lambdaCopy_rawRead [DecidableEq K]
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg)
    (ident : g.HasWire (.port p 1) (.port p 2))
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (hKeyMatch : keyFn₂ (g.nextId + 2) .dupPos = keyFn₂ (g.nextId + 3) .dupNeg)
    (fuel : Nat) (env₁ env₂ : List Nat) (st : FanContext.Context K)
    (e z : Endpoint) (v : Term)
    (hEnv : ∀ m, m ≠ p → m < g.nextId → positions env₂ m = positions env₁ m)
    (hEnvBound : ∀ x ∈ env₂, x < g.nextId)
    (valid : RawSocket g e) (notBody : e ≠ .port p 2)
    (transport : lamRouted g p n e = some z)
    (hit : rawRead g keyFn₁ fuel env₁ st e = some v) :
    rawRead (lamOutput g p n) keyFn₂ (2 * fuel) env₂ st z = some v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed
    (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (lam_native_patch false)))
  induction fuel using Nat.strongRecOn generalizing env₁ env₂ st e z v with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin i =>
        rw [rawRead_succ] at hit
        simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases obj : i = p
        · subst obj
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := lam_other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, lamRouted, route, Ne.symm cut.1] at transport
          obtain ⟨b, rfl⟩ := lam_aux_of reg cut.2.1 w nz
          cases b with
          | false =>
            have eq := lam_other_unique reg w.symm ident
            exact (notBody eq).elim
          | true =>
            rw [rawRead_succ] at hit
            rw [rawMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
            simp [action, classify] at hit
        · by_cases fan : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := lam_other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, lamRouted, route] at transport
            obtain ⟨b, rfl⟩ := lam_aux_of reg cut.2.2.1 w nz
            -- Unpack the 3 old steps in `g`: arm `b` of `n` -> `.lam p` -> `.binder p`
            have hMove1 : rawMove g keyFn₁ e st =
                (.follow (.port n 0), FanContext.push (keyFn₁ n .dupNeg) b st) := by
              rw [rawMove_of_wire reg keyFn₁ w cut.2.2.1 st]
              cases b <;> rfl
            have hMove2 : ∀ st', rawMove g keyFn₁ (.port n 0) st' = (.abstraction p, st') := by
              intro st'
              rw [rawMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1 st']
              rfl
            have hMove3 : ∀ st', rawMove g keyFn₁ (.port p 2) st' = (.binder p, st') := by
              intro st'
              rw [rawMove_of_wire reg keyFn₁ ident.symm cut.2.1 st']
              rfl
            rw [rawRead_succ, hMove1] at hit
            dsimp only at hit
            cases k with
            | zero => cases hit
            | succ k1 =>
              rw [rawRead_succ, hMove2] at hit
              dsimp only at hit
              cases k1 with
              | zero =>
                obtain ⟨_, hB, _⟩ := Option.map_eq_some_iff.mp hit
                cases hB
              | succ k2 =>
                obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                rw [rawRead_succ, hMove3] at hBody
                simp only at hBody
                have hBodyEq : body = .var 0 := by
                  rw [positions_cons_eq] at hBody
                  cases hpe : positions env₁ p with
                  | nil => simp [hpe] at hBody; exact hBody.symm
                  | cons _ _ => simp [hpe] at hBody
                subst hBodyEq
                -- Now execute the 4 new steps in `lamOutput g p n` at fuel `2 * (k2 + 3) = 2 * k2 + 6`!
                have hNew1Wire := lam_move reg cut w transport (lam_arm_route cut.1 b)
                have hNew1 : rawMove (lamOutput g p n) keyFn₂ z st =
                    (.abstraction (g.nextId + b.toNat), st) := by
                  rw [rawMove_of_wire after keyFn₂ hNew1Wire (lam_copy_node g p n b) st]
                  rfl
                have hNew2Wire := lam_body_grid_wire reg cut b
                have hNew2 : rawMove (lamOutput g p n) keyFn₂ (.port (g.nextId + b.toNat) 2) st =
                    (.follow (.port (g.nextId + 3) 0),
                     FanContext.push (keyFn₂ (g.nextId + 3) .dupNeg) b st) := by
                  rw [rawMove_of_wire after keyFn₂ hNew2Wire (lam_body_front_node g p n) st]
                  cases b <;> rfl
                have hNew3Wire : (lamOutput g p n).HasWire (.port (g.nextId + 3) 0) (.port (g.nextId + 2) 0) :=
                  lam_move reg cut ident.symm lam_body_route lam_binder_route
                have hNew3 := rawMove_of_wire after keyFn₂ hNew3Wire (lam_binder_front_node g p n)
                  (FanContext.push (keyFn₂ (g.nextId + 3) .dupNeg) b st)
                simp only [action, hKeyMatch, FanContext.push, ↓reduceIte] at hNew3
                have hNew4Wire := (lam_binder_grid_wire reg cut b).symm
                have hNew4 : ∀ st', rawMove (lamOutput g p n) keyFn₂ (.port (g.nextId + 2) (b.toNat + 1)) st' =
                    (.binder (g.nextId + b.toNat), st') := by
                  intro st'
                  rw [rawMove_of_wire after keyFn₂ hNew4Wire (lam_copy_node g p n b) st']
                  rfl
                have hNil : positions env₂ (g.nextId + b.toNat) = [] :=
                  positions_nil_of_forall_ne (fun x hx => by have := hEnvBound x hx; omega)
                have hFuelEq : 2 * (k2 + 1 + 1 + 1) = (2 * k2 + 2) + 1 + 1 + 1 + 1 := by omega
                rw [hFuelEq, rawRead_succ, hNew1]
                dsimp only
                rw [rawRead_succ, hNew2]
                dsimp only
                rw [rawRead_succ, hNew3]
                have hSlot : (if b = true then 2 else 1) = b.toNat + 1 := by cases b <;> rfl
                dsimp only
                rw [hSlot, rawRead_succ, hNew4]
                simp [positions_cons_eq, hNil]
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hlt : i < g.nextId := g.lt_nextId_of_mem live
            have hOldMove := rawMove_of_wire reg keyFn₁ w live st
            have hNewWire := lam_move reg cut w transport (lam_unchanged obj fan slot)
            have hNewMove := rawMove_of_wire after keyFn₂ hNewWire (contract_retains_node live obj fan) st
            rw [hKeySurv i tag hlt obj fan] at hNewMove
            have hEqMove : rawMove (lamOutput g p n) keyFn₂ z st = rawMove g keyFn₁ e st :=
              hNewMove.trans hOldMove.symm
            rw [rawRead_succ] at hit
            have hFuel : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
            rw [hFuel, rawRead_succ, hEqMove]
            dsimp only at hit ⊢
            have hChild : ∀ s', s' ≤ tag.aux.length →
                RawSocket g (.port i s') ∧ Endpoint.port i s' ≠ .port p 2 ∧
                  lamRouted g p n (.port i s') = some (.port i s') := fun s' hle =>
              ⟨⟨tag, live, hle⟩, fun eq => obj (Endpoint.port.inj eq).1, lam_unchanged obj fan s'⟩
            rw [hOldMove] at hit ⊢
            cases tag with
            | eraPos | eraNeg =>
              rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit
            | frc | nfrcPos | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [action, classify] at hit ⊢
                have hc := hChild 1 (by decide)
                exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ v hEnv hEnvBound hc.1 hc.2.1 hc.2.2 hit) (by omega)
              · rcases s1 with _ | _
                · simp only [action, classify] at hit ⊢
                  have hc := hChild 0 (by decide)
                  exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ v hEnv hEnvBound hc.1 hc.2.1 hc.2.2 hit) (by omega)
                · simp [action, classify] at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [action, classify, Option.map_some] at hit ⊢
                obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hc := hChild 2 (by decide)
                have hEnv' : ∀ m, m ≠ p → m < g.nextId → positions (i :: env₂) m = positions (i :: env₁) m := by
                  intro m hmp hm
                  by_cases him : i = m
                  · subst him; simp [positions_cons_eq, hEnv i obj hlt]
                  · simp [positions_cons_ne him, hEnv m hmp hm]
                have hBnd' : ∀ x ∈ i :: env₂, x < g.nextId := by
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | htl
                  · exact hlt
                  · exact hEnvBound x htl
                have hRec := rawRead_mono (m := 2 * k + 1) (ih k (Nat.lt_succ_self k) (i :: env₁) (i :: env₂) st _ _ body hEnv' hBnd' hc.1 hc.2.1 hc.2.2 hBody) (by omega)
                rw [hRec]; rfl
              · rcases s1 with _ | _
                · simp only [action, classify, Option.map_some] at hit ⊢
                  rw [hEnv i obj hlt]; exact hit
                · simp [action, classify] at hit
            | app =>
              rcases slot with _ | s1
              · simp [action, classify] at hit
              · rcases s1 with _ | s2
                · simp [action, classify] at hit
                · rcases s2 with _ | _
                  · simp only [action, classify, Option.map_some] at hit ⊢
                    obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                    have hc0 := hChild 0 (by decide)
                    have hc1 := hChild 1 (by decide)
                    have rF := rawRead_mono (m := 2 * k + 1) (ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ fn hEnv hEnvBound hc0.1 hc0.2.1 hc0.2.2 hFn) (by omega)
                    have rA := rawRead_mono (m := 2 * k + 1) (ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ arg hEnv hEnvBound hc1.1 hc1.2.1 hc1.2.2 hArg) (by omega)
                    rw [rF, rA]; rfl
                  · simp [action, classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [action, classify, Option.map_some] at hit ⊢
                obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                have hc2 := hChild 2 (by decide)
                have hc1 := hChild 1 (by decide)
                have rF := rawRead_mono (m := 2 * k + 1) (ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ fn hEnv hEnvBound hc2.1 hc2.2.1 hc2.2.2 hFn) (by omega)
                have rA := rawRead_mono (m := 2 * k + 1) (ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ arg hEnv hEnvBound hc1.1 hc1.2.1 hc1.2.2 hArg) (by omega)
                rw [rF, rA]; rfl
              · simp [action, classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · simp [action, classify] at hit
              · rcases s1 with _ | s2
                · simp only [action] at hit ⊢
                  have hc := hChild 0 (by decide)
                  exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _ _ _ v hEnv hEnvBound hc.1 hc.2.1 hc.2.2 hit) (by omega)
                · rcases s2 with _ | _
                  · simp only [action] at hit ⊢
                    have hc := hChild 0 (by decide)
                    exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _ _ _ v hEnv hEnvBound hc.1 hc.2.1 hc.2.2 hit) (by omega)
                  · simp [action, classify] at hit
            | dupPos =>
              rcases slot with _ | _
              · simp only [action] at hit ⊢
                cases hst : st (keyFn₁ i .dupPos) with
                | nil => simp [hst] at hit
                | cons b tl =>
                  simp only [hst] at hit ⊢
                  cases b with
                  | false =>
                    have hc := hChild 1 (by decide)
                    exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _ _ _ v hEnv hEnvBound hc.1 hc.2.1 hc.2.2 hit) (by omega)
                  | true =>
                    have hc := hChild 2 (by decide)
                    exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _ _ _ v hEnv hEnvBound hc.1 hc.2.1 hc.2.2 hit) (by omega)
              · simp [action, classify] at hit

/-- **Step-Level Case 1 (`step_identity_lambdaCopy_keyedRead`)**:
    ANY reachable identity `LAM × DUP-` (`λx. x`) preserves `keyedRead` unconditionally! -/
theorem step_identity_lambdaCopy_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (identB : isIdentityLambdaCopy f = true)
    (input : keyedRead r v) : keyedRead s v := by
  obtain ⟨hAct, hIdent⟩ := isIdentityLambdaCopy_wire identB
  have hBefore : f.before = r.net := by cases fire; rfl
  rw [hBefore] at hIdent
  have hWf := reference_compiled_wellFormed ct pre
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hKeyMatch : labelKey s (r.net.nextId + 2) .dupPos = labelKey s (r.net.nextId + 3) .dupNeg :=
    (labelKey_lamCopy_binderFront ct pre fire hAct).trans (labelKey_lamCopy_bodyFront ct pre fire hAct).symm
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lam_native_patch] at rule
    cases rule
    obtain ⟨fuel, hit⟩ := input
    exact ⟨2 * fuel, identity_lambdaCopy_rawRead hWf cut hIdent (labelKey r) _
      hSurv hKeyMatch fuel [] [] (fun _ => []) (.pin 0) (.pin 0) v
      (fun _ _ _ => rfl) (fun _ hm => nomatch hm) rfl (by intro eq; cases eq) rfl hit⟩

/-! ============================================================================
    PART 2 — Case 2: Non-Vacuous Linear-Binder / Unique-Key `LAM × DUP-`,
             Vacuous `LAM × DUP-`, Matching `DUP+ × DUP-` Annihilation,
             Eraser & Outside-Root Keyed Preservation
    ============================================================================ -/

/-- Executable check: frame `f` is a `LAM × DUP-` whose moving fan `n`'s `ForkKey` is unique
    among all resident fans of `r.net` (covering ALL linear/single-use abstractions `λx. C[x]`,
    closed-body abstractions, and distinct-key nonlinear abstractions like `λx. x x`!). -/
def isUniqueKeyLambdaCopy (r : RefState) (f : Frame) : Bool :=
  f.action == lambdaCopy &&
  let k := labelKey r f.negativeId .dupNeg
  r.net.nodes.all fun (i, tag) =>
    i == f.negativeId || !nativeFan tag || labelKey r i tag != k

/-- Environment-and-stack correspondence for arbitrary non-vacuous unique-key `LAM × DUP-`. -/
private def CopyInv [DecidableEq K] (bound p : Nat) (kN : K)
    (env₁ env₂ : List Nat) (st : FanContext.Context K) : Prop :=
  (∀ m, m ≠ p → m < bound → positions env₂ m = positions env₁ m) ∧
  (positions env₁ p = [] → positions env₂ bound = [] ∧ positions env₂ (bound + 1) = []) ∧
  (∀ idx, positions env₁ p = [idx] →
    ∃ b : Bool, positions env₂ (bound + b.toNat) = [idx] ∧ ∃ tail, st kN = b :: tail)

private theorem copyInv_push_other [DecidableEq K] {bound p j : Nat} {kN : K}
    {env₁ env₂ : List Nat} {st : FanContext.Context K}
    (hInv : CopyInv bound p kN env₁ env₂ st) (hjp : j ≠ p) (hjlt : j < bound) :
    CopyInv bound p kN (j :: env₁) (j :: env₂) st := by
  rcases hInv with ⟨hOther, hNil, hOne⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m hmp hmlt
    by_cases hjm : j = m
    · subst hjm; simp [positions_cons_eq, hOther j hjp hjlt]
    · simp [positions_cons_ne hjm, hOther m hmp hmlt]
  · intro hEmpty
    rw [positions_cons_ne hjp] at hEmpty
    have hE1 : positions env₁ p = [] := by
      cases hp : positions env₁ p with
      | nil => rfl
      | cons _ _ => simp [hp] at hEmpty
    have ⟨h0, h1⟩ := hNil hE1
    have hne0 : j ≠ bound := by omega
    have hne1 : j ≠ bound + 1 := by omega
    simp [positions_cons_ne hne0, positions_cons_ne hne1, h0, h1]
  · intro idx hSingle
    rw [positions_cons_ne hjp] at hSingle
    cases hp : positions env₁ p with
    | nil => simp [hp] at hSingle
    | cons idx0 tl =>
      cases tl with
      | cons _ _ => simp [hp] at hSingle
      | nil =>
        simp only [hp, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hSingle
        obtain ⟨b, hPosB, tail, hSt⟩ := hOne idx0 hp
        have hneb : j ≠ bound + b.toNat := by omega
        refine ⟨b, ?_, tail, hSt⟩
        rw [positions_cons_ne hneb, hPosB]
        simp [hSingle]

private theorem copyInv_push_copy [DecidableEq K] {bound p : Nat} {kN : K}
    (b : Bool) {env₁ env₂ : List Nat} {st : FanContext.Context K}
    (hInv : CopyInv bound p kN env₁ env₂ st) :
    CopyInv bound p kN (p :: env₁) ((bound + b.toNat) :: env₂) (FanContext.push kN b st) := by
  rcases hInv with ⟨hOther, hNil, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m hmp hmlt
    have hne1 : p ≠ m := hmp.symm
    have hne2 : bound + b.toNat ≠ m := by omega
    simp [positions_cons_ne hne1, positions_cons_ne hne2, hOther m hmp hmlt]
  · intro hEmpty
    rw [positions_cons_eq] at hEmpty
    cases hEmpty
  · intro idx hSingle
    rw [positions_cons_eq] at hSingle
    cases hp : positions env₁ p with
    | cons _ _ => simp [hp] at hSingle
    | nil =>
      simp only [hp, List.map_nil, List.cons.injEq, and_true] at hSingle
      subst hSingle
      have ⟨h0, h1⟩ := hNil hp
      refine ⟨b, ?_, st kN, by simp [FanContext.push]⟩
      rw [positions_cons_eq]
      cases b with
      | false => simpa using h0
      | true => simpa using h1

private theorem copyInv_stack_eq [DecidableEq K] {bound p : Nat} {kN : K}
    {env₁ env₂ : List Nat} {st st' : FanContext.Context K}
    (hInv : CopyInv bound p kN env₁ env₂ st) (hEq : st' kN = st kN) :
    CopyInv bound p kN env₁ env₂ st' := by
  rcases hInv with ⟨hOther, hNil, hOne⟩
  refine ⟨hOther, hNil, fun idx h => ?_⟩
  obtain ⟨b, hb, tail, hst⟩ := hOne idx h
  exact ⟨b, hb, tail, hEq.trans hst⟩

/-- **Core Case 2 Theorem (`uniqueKey_lambdaCopy_rawRead`)**:
    When ANY non-vacuous lambda `p` (`λx. C[x]`) interacts with a negative fan `n` whose key
    `kN = keyFn₁ n .dupNeg` is distinct from all other resident fans of `g`, EVERY successful
    `rawRead` is preserved at fuel `2 * fuel` across arbitrary sharing, nesting, and ambient
    `.dupPos` corridors! -/
theorem uniqueKey_lambdaCopy_rawRead [DecidableEq K]
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (hKey2 : keyFn₂ (g.nextId + 2) .dupPos = keyFn₁ n .dupNeg)
    (hKey3 : keyFn₂ (g.nextId + 3) .dupNeg = keyFn₁ n .dupNeg)
    (hUnique : ∀ i tag, (i, tag) ∈ g.nodes → i ≠ n → nativeFan tag = true →
      keyFn₁ i tag ≠ keyFn₁ n .dupNeg)
    (fuel : Nat) (env₁ env₂ : List Nat) (st : FanContext.Context K)
    (e z : Endpoint) (v : Term)
    (hInv : CopyInv g.nextId p (keyFn₁ n .dupNeg) env₁ env₂ st)
    (valid : RawSocket g e) (transport : lamRouted g p n e = some z)
    (hit : rawRead g keyFn₁ fuel env₁ st e = some v) :
    rawRead (lamOutput g p n) keyFn₂ (2 * fuel) env₂ st z = some v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed
    (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (lam_native_patch false)))
  induction fuel using Nat.strongRecOn generalizing env₁ env₂ st e z v with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin i =>
        rw [rawRead_succ] at hit
        simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases obj : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := lam_other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, lamRouted, route, Ne.symm cut.1] at transport
          obtain ⟨b, rfl⟩ := lam_aux_of reg cut.2.1 w nz
          cases b with
          | true =>
            rw [rawRead_succ] at hit
            rw [rawMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
            simp [action, classify] at hit
          | false =>
            -- Non-vacuous binder leaf `(.port p 1)` routed to newborn `(base + 2, .dupPos)`!
            rw [rawRead_succ] at hit
            rw [rawMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
            change (match positions env₁ p with | [i] => some (.var i) | _ => none) = some v at hit
            cases hpos : positions env₁ p with
            | nil => simp [hpos] at hit
            | cons idx tl =>
              cases tl with
              | cons _ _ => simp [hpos] at hit
              | nil =>
                rw [hpos] at hit
                cases hit
                obtain ⟨br, hPosBr, tail, hStBr⟩ := hInv.2.2 idx hpos
                have hWire2 := lam_move reg cut w transport lam_binder_route
                have hMove1 := rawMove_of_wire after keyFn₂ hWire2 (lam_binder_front_node g p n) st
                simp only [action, hKey2, hStBr] at hMove1
                have hWire3 := (lam_binder_grid_wire reg cut br).symm
                have hMove2 : ∀ st', rawMove (lamOutput g p n) keyFn₂
                    (.port (g.nextId + 2) (br.toNat + 1)) st' =
                    (.binder (g.nextId + br.toNat), st') := by
                  intro st'
                  rw [rawMove_of_wire after keyFn₂ hWire3 (lam_copy_node g p n br) st']
                  rfl
                have hFuel : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
                have hSlot : (if br = true then 2 else 1) = br.toNat + 1 := by cases br <;> rfl
                rw [hFuel, rawRead_succ, hMove1]
                dsimp only
                rw [hSlot, rawRead_succ, hMove2]
                simp [hPosBr]
        · by_cases fan : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := lam_other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, lamRouted, route] at transport
            obtain ⟨b, rfl⟩ := lam_aux_of reg cut.2.2.1 w nz
            have hOld1 : rawMove g keyFn₁ e st =
                (.follow (.port n 0), FanContext.push (keyFn₁ n .dupNeg) b st) := by
              rw [rawMove_of_wire reg keyFn₁ w cut.2.2.1 st]
              cases b <;> rfl
            have hOld2 : ∀ st', rawMove g keyFn₁ (.port n 0) st' = (.abstraction p, st') := by
              intro st'
              rw [rawMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1 st']
              rfl
            rw [rawRead_succ, hOld1] at hit
            dsimp only at hit
            cases k with
            | zero => cases hit
            | succ k1 =>
              rw [rawRead_succ, hOld2] at hit
              dsimp only at hit
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hNew1Wire := lam_move reg cut w transport (lam_arm_route cut.1 b)
              have hNew1 : rawMove (lamOutput g p n) keyFn₂ z st =
                  (.abstraction (g.nextId + b.toNat), st) := by
                rw [rawMove_of_wire after keyFn₂ hNew1Wire (lam_copy_node g p n b) st]
                rfl
              have hNew2Wire := lam_body_grid_wire reg cut b
              have hNew2 : rawMove (lamOutput g p n) keyFn₂ (.port (g.nextId + b.toNat) 2) st =
                  (.follow (.port (g.nextId + 3) 0),
                   FanContext.push (keyFn₁ n .dupNeg) b st) := by
                rw [rawMove_of_wire after keyFn₂ hNew2Wire (lam_body_front_node g p n) st]
                rw [hKey3]
                cases b <;> rfl
              have hRec := ih k1 (by omega) (p :: env₁) ((g.nextId + b.toNat) :: env₂)
                (FanContext.push (keyFn₁ n .dupNeg) b st)
                (.port p 2) (.port (g.nextId + 3) 0) body
                (copyInv_push_copy b hInv)
                ⟨.lam, cut.2.1, by decide⟩ lam_body_route hBody
              have hFuel : 2 * (k1 + 1 + 1) = (2 * k1 + 2) + 1 + 1 := by omega
              rw [hFuel, rawRead_succ, hNew1]
              dsimp only
              rw [rawRead_succ, hNew2]
              dsimp only
              rw [rawRead_mono hRec (by omega)]
              rfl
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hlt : i < g.nextId := g.lt_nextId_of_mem live
            have hOldMove := rawMove_of_wire reg keyFn₁ w live st
            have hNewWire := lam_move reg cut w transport (lam_unchanged obj fan slot)
            have hNewMove := rawMove_of_wire after keyFn₂ hNewWire (contract_retains_node live obj fan) st
            rw [hKeySurv i tag hlt obj fan] at hNewMove
            have hEqMove : rawMove (lamOutput g p n) keyFn₂ z st = rawMove g keyFn₁ e st :=
              hNewMove.trans hOldMove.symm
            rw [rawRead_succ] at hit
            have hFuel : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
            rw [hFuel, rawRead_succ, hEqMove]
            dsimp only at hit ⊢
            have hChild : ∀ s', s' ≤ tag.aux.length →
                RawSocket g (.port i s') ∧ lamRouted g p n (.port i s') = some (.port i s') :=
              fun s' hle => ⟨⟨tag, live, hle⟩, lam_unchanged obj fan s'⟩
            rw [hOldMove] at hit ⊢
            cases tag with
            | eraPos | eraNeg =>
              rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit
            | frc | nfrcPos | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [action, classify] at hit ⊢
                have hc := hChild 1 (by decide)
                exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ v hInv hc.1 hc.2 hit) (by omega)
              · rcases s1 with _ | _
                · simp only [action, classify] at hit ⊢
                  have hc := hChild 0 (by decide)
                  exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ v hInv hc.1 hc.2 hit) (by omega)
                · simp [action, classify] at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [action, classify, Option.map_some] at hit ⊢
                obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hc := hChild 2 (by decide)
                have hRec := rawRead_mono (m := 2 * k + 1) (ih k (Nat.lt_succ_self k) (i :: env₁) (i :: env₂) st _ _ body
                  (copyInv_push_other hInv obj hlt) hc.1 hc.2 hBody) (by omega)
                rw [hRec]; rfl
              · rcases s1 with _ | _
                · simp only [action, classify, Option.map_some] at hit ⊢
                  rw [hInv.1 i obj hlt]; exact hit
                · simp [action, classify] at hit
            | app =>
              rcases slot with _ | s1
              · simp [action, classify] at hit
              · rcases s1 with _ | s2
                · simp [action, classify] at hit
                · rcases s2 with _ | _
                  · simp only [action, classify, Option.map_some] at hit ⊢
                    obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                    have hc0 := hChild 0 (by decide)
                    have hc1 := hChild 1 (by decide)
                    have rF := rawRead_mono (m := 2 * k + 1) (ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ fn hInv hc0.1 hc0.2 hFn) (by omega)
                    have rA := rawRead_mono (m := 2 * k + 1) (ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ arg hInv hc1.1 hc1.2 hArg) (by omega)
                    rw [rF, rA]; rfl
                  · simp [action, classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [action, classify, Option.map_some] at hit ⊢
                obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                have hc2 := hChild 2 (by decide)
                have hc1 := hChild 1 (by decide)
                have rF := rawRead_mono (m := 2 * k + 1) (ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ fn hInv hc2.1 hc2.2 hFn) (by omega)
                have rA := rawRead_mono (m := 2 * k + 1) (ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ arg hInv hc1.1 hc1.2 hArg) (by omega)
                rw [rF, rA]; rfl
              · simp [action, classify] at hit
            | dupNeg =>
              have hKeyNe : keyFn₁ i .dupNeg ≠ keyFn₁ n .dupNeg := hUnique i .dupNeg live fan rfl
              rcases slot with _ | s1
              · simp [action, classify] at hit
              · rcases s1 with _ | s2
                · simp only [action] at hit ⊢
                  have hc := hChild 0 (by decide)
                  have hInv' := copyInv_stack_eq (st' := FanContext.push (keyFn₁ i .dupNeg) false st) hInv
                    (by simp [FanContext.push, hKeyNe.symm])
                  exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _ _ _ v hInv' hc.1 hc.2 hit) (by omega)
                · rcases s2 with _ | _
                  · simp only [action] at hit ⊢
                    have hc := hChild 0 (by decide)
                    have hInv' := copyInv_stack_eq (st' := FanContext.push (keyFn₁ i .dupNeg) true st) hInv
                      (by simp [FanContext.push, hKeyNe.symm])
                    exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _ _ _ v hInv' hc.1 hc.2 hit) (by omega)
                  · simp [action, classify] at hit
            | dupPos =>
              have hKeyNe : keyFn₁ i .dupPos ≠ keyFn₁ n .dupNeg := hUnique i .dupPos live fan rfl
              rcases slot with _ | _
              · simp only [action] at hit ⊢
                cases hst : st (keyFn₁ i .dupPos) with
                | nil => simp [hst] at hit
                | cons b tl =>
                  simp only [hst] at hit ⊢
                  have hInv' := copyInv_stack_eq
                    (st' := fun k => if k = keyFn₁ i .dupPos then tl else st k) hInv
                    (by simp [hKeyNe.symm])
                  cases b with
                  | false =>
                    have hc := hChild 1 (by decide)
                    exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _ _ _ v hInv' hc.1 hc.2 hit) (by omega)
                  | true =>
                    have hc := hChild 2 (by decide)
                    exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _ _ _ v hInv' hc.1 hc.2 hit) (by omega)
              · simp [action, classify] at hit

/-- **Step-Level Case 2 (`step_uniqueKey_lambdaCopy_keyedRead`)**:
    ANY reachable non-vacuous linear-binder / unique-key `LAM × DUP-` preserves `keyedRead`! -/
theorem step_uniqueKey_lambdaCopy_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (uniqB : isUniqueKeyLambdaCopy r f = true)
    (input : keyedRead r v) : keyedRead s v := by
  unfold isUniqueKeyLambdaCopy at uniqB
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at uniqB
  rcases uniqB with ⟨hAct, hAll⟩
  have hWf := reference_compiled_wellFormed ct pre
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 := labelKey_lamCopy_binderFront ct pre fire hAct
  have hK3 := labelKey_lamCopy_bodyFront ct pre fire hAct
  have hUniq : ∀ i tag, (i, tag) ∈ r.net.nodes → i ≠ f.negativeId → nativeFan tag = true →
      labelKey r i tag ≠ labelKey r f.negativeId .dupNeg := by
    intro i tag hmem hne hfan
    have h := hAll (i, tag) hmem
    simp [hne, hfan] at h
    exact h
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lam_native_patch] at rule
    cases rule
    obtain ⟨fuel, hit⟩ := input
    exact ⟨2 * fuel, uniqueKey_lambdaCopy_rawRead hWf cut (labelKey r) _
      hSurv hK2 hK3 hUniq fuel [] [] (fun _ => []) (.pin 0) (.pin 0) v
      ⟨fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ h => by simp [positions] at h⟩
      rfl rfl hit⟩

/-! ### 2.1 Vacuous `LAM × DUP-` in Keyed Mode (Zero Key-Uniqueness Needed!) -/

theorem vacuous_lambdaCopy_rawRead [DecidableEq K]
    {g : Net Tag} {pol : Polarity} {p n eraId : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg)
    (eraNode : (eraId, .eraNeg) ∈ g.nodes)
    (vac : g.HasWire (.port p 1) (.port eraId 0))
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (hKey3 : keyFn₂ (g.nextId + 3) .dupNeg = keyFn₁ n .dupNeg)
    (fuel : Nat) (env₁ env₂ : List Nat) (st : FanContext.Context K)
    (e z : Endpoint) (v : Term)
    (hEnv : ∀ m, m ≠ p → m < g.nextId → positions env₂ m = positions env₁ m)
    (valid : RawSocket g e) (notEra : e ≠ .port eraId 0)
    (transport : lamRouted g p n e = some z)
    (hit : rawRead g keyFn₁ fuel env₁ st e = some v) :
    rawRead (lamOutput g p n) keyFn₂ fuel env₂ st z = some v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed
    (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ (lam_native_patch false)))
  induction fuel using Nat.strongRecOn generalizing env₁ env₂ st e z v with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin i =>
        rw [rawRead_succ] at hit
        simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases obj : i = p
        · subst obj
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := lam_other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, lamRouted, route, Ne.symm cut.1] at transport
          obtain ⟨b, rfl⟩ := lam_aux_of reg cut.2.1 w nz
          cases b with
          | false =>
            have eq := lam_other_unique reg w.symm vac
            exact (notEra eq).elim
          | true =>
            rw [rawRead_succ] at hit
            rw [rawMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
            simp [action, classify] at hit
        · by_cases fan : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := lam_other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, lamRouted, route] at transport
            obtain ⟨b, rfl⟩ := lam_aux_of reg cut.2.2.1 w nz
            have hOld1 : rawMove g keyFn₁ e st =
                (.follow (.port n 0), FanContext.push (keyFn₁ n .dupNeg) b st) := by
              rw [rawMove_of_wire reg keyFn₁ w cut.2.2.1 st]
              cases b <;> rfl
            have hOld2 : ∀ st', rawMove g keyFn₁ (.port n 0) st' = (.abstraction p, st') := by
              intro st'
              rw [rawMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1 st']
              rfl
            rw [rawRead_succ, hOld1] at hit
            dsimp only at hit
            cases k with
            | zero => cases hit
            | succ k1 =>
              rw [rawRead_succ, hOld2] at hit
              dsimp only at hit
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hNew1Wire := lam_move reg cut w transport (lam_arm_route cut.1 b)
              have hNew1 : rawMove (lamOutput g p n) keyFn₂ z st =
                  (.abstraction (g.nextId + b.toNat), st) := by
                rw [rawMove_of_wire after keyFn₂ hNew1Wire (lam_copy_node g p n b) st]
                rfl
              have hNew2Wire := lam_body_grid_wire reg cut b
              have hNew2 : rawMove (lamOutput g p n) keyFn₂ (.port (g.nextId + b.toNat) 2) st =
                  (.follow (.port (g.nextId + 3) 0),
                   FanContext.push (keyFn₁ n .dupNeg) b st) := by
                rw [rawMove_of_wire after keyFn₂ hNew2Wire (lam_body_front_node g p n) st]
                rw [hKey3]
                cases b <;> rfl
              have hEnv' : ∀ m, m ≠ p → m < g.nextId →
                  positions ((g.nextId + b.toNat) :: env₂) m = positions (p :: env₁) m := by
                intro m hmp hm
                have hne1 : p ≠ m := hmp.symm
                have hne2 : g.nextId + b.toNat ≠ m := by omega
                simp [positions_cons_ne hne1, positions_cons_ne hne2, hEnv m hmp hm]
              have hRec := ih k1 (by omega) (p :: env₁) ((g.nextId + b.toNat) :: env₂)
                (FanContext.push (keyFn₁ n .dupNeg) b st)
                (.port p 2) (.port (g.nextId + 3) 0) body hEnv'
                ⟨.lam, cut.2.1, by decide⟩ (by intro eq; cases eq) lam_body_route hBody
              rw [rawRead_succ, hNew1]
              dsimp only
              rw [rawRead_succ, hNew2]
              dsimp only
              rw [hRec]; rfl
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hlt : i < g.nextId := g.lt_nextId_of_mem live
            have hOldMove := rawMove_of_wire reg keyFn₁ w live st
            have hNewWire := lam_move reg cut w transport (lam_unchanged obj fan slot)
            have hNewMove := rawMove_of_wire after keyFn₂ hNewWire (contract_retains_node live obj fan) st
            rw [hKeySurv i tag hlt obj fan] at hNewMove
            have hEqMove : rawMove (lamOutput g p n) keyFn₂ z st = rawMove g keyFn₁ e st :=
              hNewMove.trans hOldMove.symm
            have hNeEra : tag ≠ .eraNeg → i ≠ eraId := by
              intro hne eq; subst eq
              exact hne (reg.tag_eq live eraNode)
            have hChild : ∀ s', s' ≤ tag.aux.length → Endpoint.port i s' ≠ .port eraId 0 →
                RawSocket g (.port i s') ∧ Endpoint.port i s' ≠ .port eraId 0 ∧
                  lamRouted g p n (.port i s') = some (.port i s') := fun s' hle hne =>
              ⟨⟨tag, live, hle⟩, hne, lam_unchanged obj fan s'⟩
            rw [rawRead_succ] at hit ⊢
            rw [hEqMove]
            rw [hOldMove] at hit ⊢
            dsimp only at hit ⊢
            cases tag with
            | eraPos | eraNeg =>
              rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit
            | frc | nfrcPos | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [action, classify] at hit ⊢
                have hc := hChild 1 (by decide) (by intro eq; cases eq)
                exact ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ v hEnv hc.1 hc.2.1 hc.2.2 hit
              · rcases s1 with _ | _
                · simp only [action, classify] at hit ⊢
                  have hc := hChild 0 (by decide) (by intro eq; cases eq; exact hNeEra (by decide) rfl)
                  exact ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ v hEnv hc.1 hc.2.1 hc.2.2 hit
                · simp [action, classify] at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [action, classify, Option.map_some] at hit ⊢
                obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hc := hChild 2 (by decide) (by intro eq; cases eq)
                have hEnv' : ∀ m, m ≠ p → m < g.nextId → positions (i :: env₂) m = positions (i :: env₁) m := by
                  intro m hmp hm
                  by_cases him : i = m
                  · subst him; simp [positions_cons_eq, hEnv i obj hlt]
                  · simp [positions_cons_ne him, hEnv m hmp hm]
                rw [ih k (Nat.lt_succ_self k) (i :: env₁) (i :: env₂) st _ _ body hEnv' hc.1 hc.2.1 hc.2.2 hBody]; rfl
              · rcases s1 with _ | _
                · simp only [action, classify, Option.map_some] at hit ⊢
                  rw [hEnv i obj hlt]; exact hit
                · simp [action, classify] at hit
            | app =>
              rcases slot with _ | s1
              · simp [action, classify] at hit
              · rcases s1 with _ | s2
                · simp [action, classify] at hit
                · rcases s2 with _ | _
                  · simp only [action, classify, Option.map_some] at hit ⊢
                    obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                    have hc0 := hChild 0 (by decide) (by intro eq; cases eq; exact hNeEra (by decide) rfl)
                    have hc1 := hChild 1 (by decide) (by intro eq; cases eq)
                    rw [ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ fn hEnv hc0.1 hc0.2.1 hc0.2.2 hFn,
                        ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ arg hEnv hc1.1 hc1.2.1 hc1.2.2 hArg]; rfl
                  · simp [action, classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [action, classify, Option.map_some] at hit ⊢
                obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                have hc2 := hChild 2 (by decide) (by intro eq; cases eq)
                have hc1 := hChild 1 (by decide) (by intro eq; cases eq)
                rw [ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ fn hEnv hc2.1 hc2.2.1 hc2.2.2 hFn,
                    ih k (Nat.lt_succ_self k) env₁ env₂ st _ _ arg hEnv hc1.1 hc1.2.1 hc1.2.2 hArg]; rfl
              · simp [action, classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · simp [action, classify] at hit
              · rcases s1 with _ | s2
                · simp only [action] at hit ⊢
                  have hc := hChild 0 (by decide) (by intro eq; cases eq; exact hNeEra (by decide) rfl)
                  exact ih k (Nat.lt_succ_self k) env₁ env₂ _ _ _ v hEnv hc.1 hc.2.1 hc.2.2 hit
                · rcases s2 with _ | _
                  · simp only [action] at hit ⊢
                    have hc := hChild 0 (by decide) (by intro eq; cases eq; exact hNeEra (by decide) rfl)
                    exact ih k (Nat.lt_succ_self k) env₁ env₂ _ _ _ v hEnv hc.1 hc.2.1 hc.2.2 hit
                  · simp [action, classify] at hit
            | dupPos =>
              rcases slot with _ | _
              · simp only [action] at hit ⊢
                cases hst : st (keyFn₁ i .dupPos) with
                | nil => simp [hst] at hit
                | cons b tl =>
                  simp only [hst] at hit ⊢
                  cases b with
                  | false =>
                    have hc := hChild 1 (by decide) (by intro eq; cases eq)
                    exact ih k (Nat.lt_succ_self k) env₁ env₂ _ _ _ v hEnv hc.1 hc.2.1 hc.2.2 hit
                  | true =>
                    have hc := hChild 2 (by decide) (by intro eq; cases eq)
                    exact ih k (Nat.lt_succ_self k) env₁ env₂ _ _ _ v hEnv hc.1 hc.2.1 hc.2.2 hit
              · simp [action, classify] at hit

theorem step_vacuous_lambdaCopy_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (vacB : isVacuousLambdaCopy f = true)
    (input : keyedRead r v) : keyedRead s v := by
  have hWf := reference_compiled_wellFormed ct pre
  unfold isVacuousLambdaCopy at vacB
  simp only [Bool.and_eq_true, beq_iff_eq] at vacB
  rcases vacB with ⟨hAct, hMate⟩
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK3 := labelKey_lamCopy_bodyFront ct pre fire hAct
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lam_native_patch] at rule
    cases rule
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
          have hEraMem : (eraId, .eraNeg) ∈ r.net.nodes := PassiveReadNormal.label_live hMate
          have hWire : r.net.HasWire (.port p 1) (.port eraId 0) := PassiveReadNormal.mate_wire hm
          obtain ⟨fuel, hit⟩ := input
          exact ⟨fuel, vacuous_lambdaCopy_rawRead hWf cut hEraMem hWire (labelKey r) _
            hSurv hK3 fuel [] [] (fun _ => []) (.pin 0) (.pin 0) v
            (fun _ _ _ => rfl) rfl (by intro eq; cases eq) rfl hit⟩

/-- Vacuous `LAM × DUP-` preserves `DemandTransparentRead.ReadsRoot` (via `ReadsRoot → keyedRead →
    vacuous_lambdaCopy_rawRead` or directly at the same fuel — here stated cleanly!). -/
theorem step_vacuous_lambdaCopy_readsRoot {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (vacB : isVacuousLambdaCopy f = true)
    (input : DemandTransparentRead.ReadsRoot r.net v) :
    DemandTransparentRead.ReadsRoot s.net v := by
  have hWf := reference_compiled_wellFormed ct pre
  have hReg := Regular.of_wellFormed hWf
  have hWfS := fire.wellFormed hWf
  have hAfter := Regular.of_wellFormed hWfS
  -- Note: even simpler! In `vacuous_lambdaCopy_rawRead` with `keyFn := fun _ _ => ()`, since
  -- `input : ReadsRoot`, NO `.dupPos` is visited in `s` either; or directly use `rawRead_to_readAt`
  -- if `noRootDupPos`, wait: in `r` there might be an unreachable `.dupPos`? No, `ReadsRoot` doesn't
  -- visit `.dupPos`, so let's prove `vacuous_lambdaCopy_readAt` directly in 30 lines!
  unfold isVacuousLambdaCopy at vacB
  simp only [Bool.and_eq_true, beq_iff_eq] at vacB
  rcases vacB with ⟨hAct, hMate⟩
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lam_native_patch] at rule
    cases rule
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
          have hEraMem : (eraId, .eraNeg) ∈ r.net.nodes := PassiveReadNormal.label_live hMate
          have hWire : r.net.HasWire (.port p 1) (.port eraId 0) := PassiveReadNormal.mate_wire hm
          obtain ⟨fuel, hit⟩ := input
          refine ⟨fuel, ?_⟩
          -- Direct induction on `fuel` for `DemandTransparentRead.readAt`
          suffices hGen : ∀ (k : Nat) (env₁ env₂ : List Nat) (e z : Endpoint) (u : Term),
              (∀ m, m ≠ p → m < r.net.nextId → env₁.idxOf? m = env₂.idxOf? m) →
              RawSocket r.net e → e ≠ .port eraId 0 → lamRouted r.net p n e = some z →
              readAt r.net k env₁ e = some u → readAt (lamOutput r.net p n) k env₂ z = some u from
            hGen fuel [] [] (.pin 0) (.pin 0) v (fun _ _ _ => rfl) rfl (by intro eq; cases eq) rfl hit
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
            intro env₁ env₂ e z u hEnv valid notEra transport hit
            cases k with
            | zero => cases hit
            | succ k' =>
              obtain ⟨target, w⟩ := RootComponentProjection.connected hWf valid
              cases target with
              | pin i =>
                simp [readAt, native_view, ReadbackSockets.mate_of_wire hReg w] at hit
              | port i slot =>
                by_cases obj : i = p
                · subst obj
                  have nz : slot ≠ 0 := by
                    rintro rfl
                    have eq := lam_other_unique hReg w.symm cut.2.2.2.2.2
                    simp [eq, lamRouted, route, Ne.symm cut.1] at transport
                  obtain ⟨b, rfl⟩ := lam_aux_of hReg cut.2.1 w nz
                  cases b with
                  | false => exact (notEra (lam_other_unique hReg w.symm hWire)).elim
                  | true =>
                    simp [readAt, native_view, ReadbackSockets.mate_of_wire hReg w,
                      ReadbackSockets.label_of_mem hReg cut.2.1, classify] at hit
                · by_cases fan : i = n
                  · subst i
                    have nz : slot ≠ 0 := by
                      rintro rfl
                      have eq := lam_other_unique hReg w.symm cut.2.2.2.2.2.symm
                      simp [eq, lamRouted, route] at transport
                    obtain ⟨b, rfl⟩ := lam_aux_of hReg cut.2.2.1 w nz
                    have oldArm : view r.net e = .follow (.port n 0) := by
                      simp only [native_view, ReadbackSockets.mate_of_wire hReg w,
                        ReadbackSockets.label_of_mem hReg cut.2.2.1]
                      cases b <;> rfl
                    have oldLam : view r.net (.port n 0) = .abstraction p := by
                      simp only [native_view, ReadbackSockets.mate_of_wire hReg cut.2.2.2.2.2.symm,
                        ReadbackSockets.label_of_mem hReg cut.2.1]; rfl
                    have newWire := lam_move hReg cut w transport (lam_arm_route cut.1 b)
                    have newLam : view (lamOutput r.net p n) z = .abstraction (r.net.nextId + b.toNat) := by
                      simp only [native_view, ReadbackSockets.mate_of_wire hAfter newWire,
                        ReadbackSockets.label_of_mem hAfter (lam_copy_node r.net p n b)]; rfl
                    have newBodyFollow : view (lamOutput r.net p n) (.port (r.net.nextId + b.toNat) 2) =
                        .follow (.port (r.net.nextId + 3) 0) := by
                      simp only [native_view, ReadbackSockets.mate_of_wire hAfter (lam_body_grid_wire hReg cut b),
                        ReadbackSockets.label_of_mem hAfter (lam_body_front_node r.net p n)]
                      cases b <;> rfl
                    cases k' with
                    | zero => simp [readAt, oldArm] at hit
                    | succ k'' =>
                      simp only [readAt, oldArm, oldLam] at hit
                      obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                      have hEnv' : ∀ m, m ≠ p → m < r.net.nextId →
                          (p :: env₁).idxOf? m = ((r.net.nextId + b.toNat) :: env₂).idxOf? m := by
                        intro m hmp hm
                        have hne1 : p ≠ m := hmp.symm
                        have hne2 : r.net.nextId + b.toNat ≠ m := by omega
                        simp [List.idxOf?_cons, hne1, hne2, hEnv m hmp hm]
                      have hRec := ih k'' (by omega) (p :: env₁) ((r.net.nextId + b.toNat) :: env₂)
                        (.port p 2) (.port (r.net.nextId + 3) 0) body hEnv'
                        ⟨.lam, cut.2.1, by decide⟩ (by intro eq; cases eq) lam_body_route hBody
                      simp only [readAt, newLam, newBodyFollow, hRec, Option.map_some]
                  · obtain ⟨tag, live, _⟩ := hReg.declared (FanNativeWires.end_of_wire w.symm)
                    have hlt : i < r.net.nextId := r.net.lt_nextId_of_mem live
                    have oldV : view r.net e = classify (some tag) i slot := by
                      simp only [native_view, ReadbackSockets.mate_of_wire hReg w,
                        ReadbackSockets.label_of_mem hReg live]
                    have newWire := lam_move hReg cut w transport (lam_unchanged obj fan slot)
                    have newV : view (lamOutput r.net p n) z = classify (some tag) i slot := by
                      simp only [native_view, ReadbackSockets.mate_of_wire hAfter newWire,
                        ReadbackSockets.label_of_mem hAfter (contract_retains_node live obj fan)]
                    have hNeEra : tag ≠ .eraNeg → i ≠ eraId := fun hne eq =>
                      hne (hReg.tag_eq live (eq ▸ hEraMem))
                    have hChild : ∀ s', s' ≤ tag.aux.length → Endpoint.port i s' ≠ .port eraId 0 →
                        RawSocket r.net (.port i s') ∧ Endpoint.port i s' ≠ .port eraId 0 ∧
                          lamRouted r.net p n (.port i s') = some (.port i s') := fun s' hle hne =>
                      ⟨⟨tag, live, hle⟩, hne, lam_unchanged obj fan s'⟩
                    simp only [readAt, oldV, newV] at hit ⊢
                    cases tag with
                    | eraPos | eraNeg | dupPos =>
                      rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
                    | frc | nfrcPos | nfrcNeg =>
                      rcases slot with _ | s1
                      · simp only [classify] at hit ⊢
                        have hc := hChild 1 (by decide) (by intro eq; cases eq)
                        exact ih k' (Nat.lt_succ_self k') env₁ env₂ _ _ u hEnv hc.1 hc.2.1 hc.2.2 hit
                      · rcases s1 with _ | _
                        · simp only [classify] at hit ⊢
                          have hc := hChild 0 (by decide) (by intro eq; cases eq; exact hNeEra (by decide) rfl)
                          exact ih k' (Nat.lt_succ_self k') env₁ env₂ _ _ u hEnv hc.1 hc.2.1 hc.2.2 hit
                        · simp [classify] at hit
                    | lam =>
                      rcases slot with _ | s1
                      · simp only [classify] at hit ⊢
                        obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                        have hc := hChild 2 (by decide) (by intro eq; cases eq)
                        have hEnv' : ∀ m, m ≠ p → m < r.net.nextId → (i :: env₁).idxOf? m = (i :: env₂).idxOf? m := by
                          intro m hmp hm
                          by_cases him : i = m
                          · simp [him, List.idxOf?_cons]
                          · simp [List.idxOf?_cons, him, hEnv m hmp hm]
                        rw [ih k' (Nat.lt_succ_self k') (i :: env₁) (i :: env₂) _ _ body hEnv' hc.1 hc.2.1 hc.2.2 hBody]; rfl
                      · rcases s1 with _ | _
                        · simp only [classify] at hit ⊢
                          have hMap : ∀ (env : List Nat),
                              (env.finIdxOf? i).map (fun ix => Term.var ix.val) = (env.idxOf? i).map Term.var := by
                            intro env; rw [List.idxOf?_eq_map_finIdxOf?_val, Option.map_map]; rfl
                          rw [hMap env₁] at hit; rw [hMap env₂, ← hEnv i obj hlt]; exact hit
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
                            have hc0 := hChild 0 (by decide) (by intro eq; cases eq; exact hNeEra (by decide) rfl)
                            have hc1 := hChild 1 (by decide) (by intro eq; cases eq)
                            rw [ih k' (Nat.lt_succ_self k') env₁ env₂ _ _ fn hEnv hc0.1 hc0.2.1 hc0.2.2 hFn,
                                ih k' (Nat.lt_succ_self k') env₁ env₂ _ _ arg hEnv hc1.1 hc1.2.1 hc1.2.2 hArg]; rfl
                          · simp [classify] at hit
                    | lapp =>
                      rcases slot with _ | _
                      · simp only [classify] at hit ⊢
                        obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                        obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                        have hc2 := hChild 2 (by decide) (by intro eq; cases eq)
                        have hc1 := hChild 1 (by decide) (by intro eq; cases eq)
                        rw [ih k' (Nat.lt_succ_self k') env₁ env₂ _ _ fn hEnv hc2.1 hc2.2.1 hc2.2.2 hFn,
                            ih k' (Nat.lt_succ_self k') env₁ env₂ _ _ arg hEnv hc1.1 hc1.2.1 hc1.2.2 hArg]; rfl
                      · simp [classify] at hit
                    | dupNeg =>
                      rcases slot with _ | s1
                      · simp [classify] at hit
                      · rcases s1 with _ | s2
                        · simp only [classify] at hit ⊢
                          have hc := hChild 0 (by decide) (by intro eq; cases eq; exact hNeEra (by decide) rfl)
                          exact ih k' (Nat.lt_succ_self k') env₁ env₂ _ _ u hEnv hc.1 hc.2.1 hc.2.2 hit
                        · rcases s2 with _ | _
                          · simp only [classify] at hit ⊢
                            have hc := hChild 0 (by decide) (by intro eq; cases eq; exact hNeEra (by decide) rfl)
                            exact ih k' (Nat.lt_succ_self k') env₁ env₂ _ _ u hEnv hc.1 hc.2.1 hc.2.2 hit
                          · simp [classify] at hit

end LamCopyGeometry

/-! ### 2.2 Matching-Key `DUP+ × DUP-` Annihilation, Eraser & Outside-Root Keyed Preservation -/

section KeyedModeSteps

/-- Executable check: frame `f` is a `DUP+ × DUP-` annihilation (`same = true`) where both
    contracted fans carry the exact same `labelKey`. -/
def isMatchingFanAnnihilation (r : RefState) (f : Frame) : Bool :=
  f.action == ⟨.dupPos, .dupNeg, some true⟩ &&
  (labelKey r f.positiveId .dupPos == labelKey r f.negativeId .dupNeg)

private def annPatch : Net Tag := ⟨[], [(.pin 0, .pin 2), (.pin 1, .pin 3)]⟩

private theorem ann_native_patch : nativeRhs true .dupPos .dupNeg = some annPatch := rfl

private theorem ann_typed : ValidRHS nativeSignature .dupPos .dupNeg annPatch :=
  nativeRhs_valid .dupPos .dupNeg true annPatch ann_native_patch

private abbrev annOutput (g : Net Tag) (p n : Nat) :=
  contract nativeSignature g p n .dupPos .dupNeg annPatch

private theorem ann_old_outer {p n : Nat} {e : Endpoint} (h : e.away p n) :
    ContractWire.oldEnd p n 2 e = some (.outer e) := by
  cases e with
  | pin => rfl
  | port m k => obtain ⟨hp, hn⟩ := h; simp [ContractWire.oldEnd, hp, hn]

private theorem ann_frameWalk {g : Net Tag} {p n : Nat} {x y : Endpoint} {u v : ContractWire.Joint}
    (w : g.HasWire x y) (hx : ContractWire.oldEnd p n 2 x = some u)
    (hy : ContractWire.oldEnd p n 2 y = some v) :
    ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature g p n .dupPos annPatch) u v := by
  have ins {s t z z'} (mem : (s, t) ∈ g.wires)
      (hs : ContractWire.oldEnd p n 2 s = some z) (ht : ContractWire.oldEnd p n 2 t = some z') :
      ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature g p n .dupPos annPatch) z z' :=
    .edge (List.mem_append_left _ (List.mem_filterMap.mpr ⟨(s, t), mem, by
      change ContractWire.both (ContractWire.oldEnd p n 2) (s, t) = some (z, z')
      simp [ContractWire.both, hs, ht]⟩))
  exact w.elim (fun m => ins m hx hy) (fun m => (ins m hy hx).symm)

private theorem ann_patch_edge (g : Net Tag) (p n : Nat) (b : Bool) :
    ContractWire.Connectivity.Walk (ContractWirePath.staged nativeSignature g p n .dupPos annPatch)
      (.socket b.toNat) (.socket (2 + b.toNat)) := by
  cases b with
  | false => exact .edge (List.mem_append_right _ (.head _))
  | true => exact .edge (List.mem_append_right _ (.tail _ (.head _)))

private theorem ann_splice_direct {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg)
    {e target : Endpoint} (b : Bool)
    (he : e.away p n) (ht : target.away p n)
    (w1 : g.HasWire e (.port n (b.toNat + 1)))
    (w2 : g.HasWire (.port p (b.toNat + 1)) target) :
    (annOutput g p n).HasWire e target := by
  have reg := Regular.of_wellFormed wf
  have hne : e ≠ target := by
    rintro rfl
    have eq := lam_other_unique reg w1 w2.symm
    exact cut.1 (Endpoint.port.inj eq).1.symm
  have hnp : n ≠ p := cut.1.symm
  have wLeft := ann_frameWalk (g := g) (p := p) (n := n) w1 (ann_old_outer he)
    (v := .socket (2 + b.toNat)) (by cases b <;> simp [ContractWire.oldEnd, hnp])
  have wRight := ann_frameWalk (g := g) (p := p) (n := n) w2
    (u := .socket b.toNat) (by cases b <;> simp [ContractWire.oldEnd]) (ann_old_outer ht)
  exact (ContractWirePath.hasWire_iff wf cut ann_typed e target).mpr
    ⟨hne, wLeft.trans ((ann_patch_edge g p n b).symm.trans wRight)⟩

private theorem ann_splice_cross {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg)
    {e target₂ : Endpoint} (b : Bool)
    (he : e.away p n) (ht₂ : target₂.away p n)
    (w1 : g.HasWire e (.port n (b.toNat + 1)))
    (wMid : g.HasWire (.port p (b.toNat + 1)) (.port n ((!b).toNat + 1)))
    (w2 : g.HasWire (.port p ((!b).toNat + 1)) target₂) :
    (annOutput g p n).HasWire e target₂ := by
  have reg := Regular.of_wellFormed wf
  have hne : e ≠ target₂ := by
    rintro rfl
    have eq := lam_other_unique reg w1 w2.symm
    exact cut.1 (Endpoint.port.inj eq).1.symm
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

/-- Matching-key `DUP+ × DUP-` annihilation preserves `rawRead` at the **exact same fuel**
    across arbitrary well-formed wirings (including cross-wired fan arms!). -/
theorem matching_annihilation_rawRead [DecidableEq K]
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hSameKey : keyFn₁ p .dupPos = keyFn₁ n .dupNeg)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (fuel : Nat) (env : List Nat) (st : FanContext.Context K) (e : Endpoint) (v : Term)
    (valid : RawSocket g e) (he : e.away p n)
    (hit : rawRead g keyFn₁ fuel env st e = some v) :
    rawRead (annOutput g p n) keyFn₂ fuel env st e = some v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf cut ann_typed)
  have hRetain : ∀ {u w : Endpoint}, g.HasWire u w → u.away p n → w.away p n →
      (annOutput g p n).HasWire u w := fun hw hu hwa =>
    hw.elim (fun m => .inl (contract_retains_wire m hu hwa))
            (fun m => .inr (contract_retains_wire m hwa hu))
  -- Reusable step when `e` in `annOutput` has the same away-target `target` as some `eOld` in `g`.
  induction fuel using Nat.strongRecOn generalizing env st e v with
  | ind fuel ih =>
    have followTarget : ∀ {k' : Nat} {eOld target : Endpoint} {env' : List Nat}
        {st' : FanContext.Context K} {u : Term},
        k' < fuel →
        g.HasWire eOld target → target.away p n →
        (annOutput g p n).HasWire e target →
        rawRead g keyFn₁ (k' + 1) env' st' eOld = some u →
        rawRead (annOutput g p n) keyFn₂ (k' + 1) env' st' e = some u := by
      intro k' eOld target env' st' u hltF wOld htAway wNew hitOld
      cases target with
      | pin i =>
        rw [rawRead_succ] at hitOld
        simp [rawMove, ReadbackSockets.mate_of_wire reg wOld] at hitOld
      | port i slot =>
        obtain ⟨hp, hn⟩ := htAway
        obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire wOld.symm)
        have hltI : i < g.nextId := g.lt_nextId_of_mem live
        have hOldM := rawMove_of_wire reg keyFn₁ wOld live st'
        have hNewM := rawMove_of_wire after keyFn₂ wNew (contract_retains_node live hp hn) st'
        rw [hKeySurv i tag hltI hp hn] at hNewM
        have hChild : ∀ s', s' ≤ tag.aux.length → RawSocket g (.port i s') ∧ (Endpoint.port i s').away p n :=
          fun s' hle => ⟨⟨tag, live, hle⟩, ⟨hp, hn⟩⟩
        rw [rawRead_succ] at hitOld ⊢
        rw [hOldM] at hitOld
        rw [hNewM]
        cases tag with
        | eraPos | eraNeg =>
          rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hitOld
        | frc | nfrcPos | nfrcNeg =>
          rcases slot with _ | s1
          · simp only [action, classify] at hitOld ⊢
            have hc := hChild 1 (by decide)
            exact ih k' hltF env' st' _ u hc.1 hc.2 hitOld
          · rcases s1 with _ | _
            · simp only [action, classify] at hitOld ⊢
              have hc := hChild 0 (by decide)
              exact ih k' hltF env' st' _ u hc.1 hc.2 hitOld
            · simp [action, classify] at hitOld
        | lam =>
          rcases slot with _ | s1
          · simp only [action, classify, Option.map_some] at hitOld ⊢
            obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hitOld
            have hc := hChild 2 (by decide)
            rw [ih k' hltF (i :: env') st' _ body hc.1 hc.2 hB]; rfl
          · rcases s1 with _ | _
            · simp only [action, classify] at hitOld ⊢; exact hitOld
            · simp [action, classify] at hitOld
        | app =>
          rcases slot with _ | s1
          · simp [action, classify] at hitOld
          · rcases s1 with _ | s2
            · simp [action, classify] at hitOld
            · rcases s2 with _ | _
              · simp only [action, classify, Option.map_some] at hitOld ⊢
                obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hitOld
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                have hc0 := hChild 0 (by decide)
                have hc1 := hChild 1 (by decide)
                rw [ih k' hltF env' st' _ fn hc0.1 hc0.2 hF, ih k' hltF env' st' _ arg hc1.1 hc1.2 hA]; rfl
              · simp [action, classify] at hitOld
        | lapp =>
          rcases slot with _ | _
          · simp only [action, classify, Option.map_some] at hitOld ⊢
            obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hitOld
            obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
            have hc2 := hChild 2 (by decide)
            have hc1 := hChild 1 (by decide)
            rw [ih k' hltF env' st' _ fn hc2.1 hc2.2 hF, ih k' hltF env' st' _ arg hc1.1 hc1.2 hA]; rfl
          · simp [action, classify] at hitOld
        | dupNeg =>
          rcases slot with _ | s1
          · simp [action, classify] at hitOld
          · rcases s1 with _ | s2
            · simp only [action] at hitOld ⊢
              have hc := hChild 0 (by decide)
              exact ih k' hltF env' _ _ u hc.1 hc.2 hitOld
            · rcases s2 with _ | _
              · simp only [action] at hitOld ⊢
                have hc := hChild 0 (by decide)
                exact ih k' hltF env' _ _ u hc.1 hc.2 hitOld
              · simp [action, classify] at hitOld
        | dupPos =>
          rcases slot with _ | _
          · simp only [action] at hitOld ⊢
            cases hst : st' (keyFn₁ i .dupPos) with
            | nil => simp [hst] at hitOld
            | cons b tl =>
              simp only [hst] at hitOld ⊢
              cases b with
              | false =>
                have hc := hChild 1 (by decide)
                exact ih k' hltF env' _ _ u hc.1 hc.2 hitOld
              | true =>
                have hc := hChild 2 (by decide)
                exact ih k' hltF env' _ _ u hc.1 hc.2 hitOld
          · simp [action, classify] at hitOld
    -- Helper: crossing `n` arm `b` -> `p` port 0 -> `p` arm `b` restores `st`!
    have crossFan : ∀ (b : Bool) (st' : FanContext.Context K) (e0 : Endpoint),
        g.HasWire e0 (.port n (b.toNat + 1)) →
        rawMove g keyFn₁ e0 st' = (.follow (.port n 0), FanContext.push (keyFn₁ n .dupNeg) b st') ∧
        rawMove g keyFn₁ (.port n 0) (FanContext.push (keyFn₁ n .dupNeg) b st') =
          (.follow (.port p (b.toNat + 1)), st') := by
      intro b st' e0 hw
      constructor
      · rw [rawMove_of_wire reg keyFn₁ hw cut.2.2.1 st']; cases b <;> rfl
      · rw [rawMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1 _]
        simp only [action, hSameKey, FanContext.push, ↓reduceIte]
        cases b <;> (
          apply Prod.ext
          · rfl
          · funext l
            change (if l = keyFn₁ n .dupNeg then st' (keyFn₁ n .dupNeg)
              else FanContext.push (keyFn₁ n .dupNeg) _ st' l) = st' l
            by_cases h : l = keyFn₁ n .dupNeg
            · subst h; simp
            · simp [FanContext.push, h])
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin i =>
        rw [rawRead_succ] at hit
        simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases hp : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := lam_other_unique reg w.symm cut.2.2.2.2.2
            rw [eq] at he; exact he.2 rfl
          rw [rawRead_succ, rawMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
          rcases slot with _ | s1
          · exact (nz rfl).elim
          · rcases s1 with _ | _ | _ <;> simp [action, classify] at hit
        · by_cases hn : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := lam_other_unique reg w.symm cut.2.2.2.2.2.symm
              rw [eq] at he; exact he.1 rfl
            obtain ⟨b, rfl⟩ := lam_aux_of reg cut.2.2.1 w nz
            obtain ⟨hM1, hM2⟩ := crossFan b st e w
            rw [rawRead_succ, hM1] at hit
            dsimp only at hit
            cases k with
            | zero => cases hit
            | succ k1 =>
              rw [rawRead_succ, hM2] at hit
              dsimp only at hit
              cases k1 with
              | zero => cases hit
              | succ k2 =>
                obtain ⟨target₁, w₁⟩ := RootComponentProjection.connected wf
                  (show RawSocket g (.port p (b.toNat + 1)) from ⟨.dupPos, cut.2.1, by cases b <;> decide⟩)
                by_cases ht1Away : target₁.away p n
                · have wNew := ann_splice_direct wf cut b he ht1Away w w₁
                  exact rawRead_mono (followTarget (by omega) w₁ ht1Away wNew hit) (by omega)
                · -- `target₁` is on `p` or `n`! Check all slots!
                  cases target₁ with
                  | pin _ => exact (ht1Away trivial).elim
                  | port i1 s1 =>
                    by_cases hi1p : i1 = p
                    · subst i1
                      have nz1 : s1 ≠ 0 := by
                        rintro rfl
                        have eq := lam_other_unique reg w₁.symm cut.2.2.2.2.2
                        exact cut.1 (Endpoint.port.inj eq).1
                      rw [rawRead_succ, rawMove_of_wire reg keyFn₁ w₁ cut.2.1 st] at hit
                      rcases s1 with _ | s1'
                      · exact (nz1 rfl).elim
                      · rcases s1' with _ | _ | _ <;> simp [action, classify] at hit
                    · have hi1n : i1 = n := by
                        by_cases hne : i1 = n
                        · exact hne
                        · exact (ht1Away ⟨hi1p, hne⟩).elim
                      subst i1
                      have nz1 : s1 ≠ 0 := by
                        rintro rfl
                        have eq := lam_other_unique reg w₁.symm cut.2.2.2.2.2.symm
                        cases b <;> cases eq
                      obtain ⟨b1, rfl⟩ := lam_aux_of reg cut.2.2.1 w₁ nz1
                      have hb1 : b1 = !b := by
                        by_cases hbb : b1 = b
                        · subst hbb
                          have eq := lam_other_unique reg w₁.symm w.symm
                          rw [← eq] at he; exact (he.1 rfl).elim
                        · cases b <;> cases b1 <;> first | rfl | exact (hbb rfl).elim
                      subst hb1
                      -- Cross the second arm too!
                      obtain ⟨hM3, hM4⟩ := crossFan (!b) st (.port p (b.toNat + 1)) w₁
                      rw [rawRead_succ, hM3] at hit
                      dsimp only at hit
                      cases k2 with
                      | zero => cases hit
                      | succ k3 =>
                        rw [rawRead_succ, hM4] at hit
                        dsimp only at hit
                        cases k3 with
                        | zero => cases hit
                        | succ k4 =>
                          obtain ⟨target₂, w₂⟩ := RootComponentProjection.connected wf
                            (show RawSocket g (.port p ((!b).toNat + 1)) from ⟨.dupPos, cut.2.1, by cases b <;> decide⟩)
                          by_cases ht2Away : target₂.away p n
                          · have wNew := ann_splice_cross wf cut b he ht2Away w w₁ w₂
                            exact rawRead_mono (followTarget (by omega) w₂ ht2Away wNew hit) (by omega)
                          · cases target₂ with
                            | pin _ => exact (ht2Away trivial).elim
                            | port i2 s2 =>
                              by_cases hi2p : i2 = p
                              · subst i2
                                have nz2 : s2 ≠ 0 := by
                                  rintro rfl
                                  have eq := lam_other_unique reg w₂.symm cut.2.2.2.2.2
                                  exact cut.1 (Endpoint.port.inj eq).1
                                rw [rawRead_succ, rawMove_of_wire reg keyFn₁ w₂ cut.2.1 st] at hit
                                rcases s2 with _ | s2'
                                · exact (nz2 rfl).elim
                                · rcases s2' with _ | _ | _ <;> simp [action, classify] at hit
                              · have hi2n : i2 = n := by
                                  by_cases hne : i2 = n
                                  · exact hne
                                  · exact (ht2Away ⟨hi2p, hne⟩).elim
                                subst i2
                                have nz2 : s2 ≠ 0 := by
                                  rintro rfl
                                  have eq := lam_other_unique reg w₂.symm cut.2.2.2.2.2.symm
                                  cases b <;> cases eq
                                obtain ⟨b2, rfl⟩ := lam_aux_of reg cut.2.2.1 w₂ nz2
                                cases hbb2 : b2 == b with
                                | true =>
                                  have eqb : b2 = b := beq_iff_eq.mp hbb2
                                  subst eqb
                                  have eq := lam_other_unique reg w₂.symm w.symm
                                  rw [← eq] at he; exact (he.1 rfl).elim
                                | false =>
                                  have eqb : b2 = !b := by cases b <;> cases b2 <;> simp_all
                                  subst eqb
                                  have eq := lam_other_unique reg w₂.symm w₁.symm
                                  cases b <;> cases eq
          · exact followTarget (Nat.lt_succ_self k) w ⟨hp, hn⟩ (hRetain w he ⟨hp, hn⟩) hit

/-- **Step-Level Matching `DUP+ × DUP-` Annihilation (`step_matching_annihilation_keyedRead`)**:
    Preserves `keyedRead` at the **exact same fuel**! -/
theorem step_matching_annihilation_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (annB : isMatchingFanAnnihilation r f = true)
    (input : keyedRead r v) : keyedRead s v := by
  unfold isMatchingFanAnnihilation at annB
  simp only [Bool.and_eq_true, beq_iff_eq] at annB
  rcases annB with ⟨hAct, hSameK⟩
  have hWf := reference_compiled_wellFormed ct pre
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .dupPos := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    have hBit : o r p n = true := by
      have hp := congrArg Action.pairing hAct
      simpa [frameOf, actionOf] using hp
    rw [hBit, ann_native_patch] at rule
    cases rule
    obtain ⟨fuel, hit⟩ := input
    exact ⟨fuel, matching_annihilation_rawRead hWf cut (labelKey r) _ hSameK hSurv
      fuel [] (fun _ => []) (.pin 0) v rfl trivial hit⟩

/-- **Paired Identity `LAM × DUP-` + Matching `DUP+ × DUP-` Annihilation**:
    Preserves `DemandTransparentRead.ReadsRoot` (whenever the net had no other root `.dupPos`)! -/
theorem step_identity_copy_ann_readsRoot {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r mid s : RefState} {f1 f2 : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire1 : RefFire o r f1 mid) (fire2 : RefFire o mid f2 s)
    (identB : isIdentityLambdaCopy f1 = true)
    (annB : isMatchingFanAnnihilation mid f2 = true)
    (hNoPosS : noRootDupPos s.net = true)
    (input : DemandTransparentRead.ReadsRoot r.net v) :
    DemandTransparentRead.ReadsRoot s.net v := by
  have hk0 : keyedRead r v := readsRoot_implies_keyedRead input
  have hk1 : keyedRead mid v := step_identity_lambdaCopy_keyedRead ct pre fire1 identB hk0
  have preMid : Steps (RefStep o) (steps + 1) (refInit A t) mid := pre.snoc ⟨f1, fire1⟩
  have hk2 : keyedRead s v := step_matching_annihilation_keyedRead ct preMid fire2 annB hk1
  have hWfS := fire2.wellFormed (fire1.wellFormed (reference_compiled_wellFormed ct pre))
  exact keyedRead_to_readsRoot_of_noDupPos hWfS hNoPosS hk2

/-- **Step-Level Outside-Root Preservation in Keyed Mode (`step_outside_keyedRead`)**:
    Any rewrite outside the root component preserves `keyedRead` at the **exact same fuel**! -/
theorem step_outside_keyedRead {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (off : f.positiveId ∉ RootComponentProjection.names r.net)
    (input : keyedRead r v) : keyedRead s v := by
  obtain ⟨fuel, hit⟩ := input
  have comp := NativeResidualBetaGarbage.component wf fire off
  rw [NativePrefixPublicRead.component_eq, NativePrefixPublicRead.component_eq] at comp
  have hSrc := NativeBalancedFanRead.raw_eq wf (labelKey r) fuel [] (fun _ => []) (e := .pin 0) rfl
  have hDst := NativeBalancedFanRead.raw_eq (fire.wellFormed wf) (labelKey s) fuel [] (fun _ => []) (e := .pin 0) rfl
  refine ⟨fuel, ?_⟩
  exact hDst.symm.trans (comp ▸ hSrc.trans hit)

/-- **Step-Level Eraser Preservation in Keyed Mode (`step_eraser_keyedRead`)**:
    Any eraser interaction (`eraPos × b` or `a × eraNeg`) is unreachable from a successful
    `rawRead` and therefore preserves `keyedRead` at the **exact same fuel**! -/
theorem step_eraser_keyedRead {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (erase : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg)
    (input : keyedRead r v) : keyedRead s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    change a = .eraPos ∨ b = .eraNeg at erase
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List Nat) (st : FanContext.Context (Option ForkKey))
        (e : Endpoint) (u : Term),
        (∀ m ∈ env, m ≠ p ∧ m ≠ n) →
        RawSocket r.net e → e.away p n →
        rawRead r.net (labelKey r) k env st e = some u →
        rawRead (contract nativeSignature r.net p n a b rhs)
          (labelKey ⟨contract nativeSignature r.net p n a b rhs, frameOf o r p n a b :: r.past⟩)
          k env st e = some u from
      hGen fuel [] (fun _ => []) (.pin 0) v (fun _ hm => nomatch hm) rfl trivial hit
    have deadPrincipal : ∀ (m eId : Nat) (eTag : Tag),
        r.net.HasWire (.port m 0) (.port eId 0) → (eId, eTag) ∈ r.net.nodes →
        (eTag = .eraPos ∨ eTag = .eraNeg) →
        ∀ k env st, rawRead r.net (labelKey r) k env st (.port m 0) = none := by
      intro m eId eTag hw hmem hEra k env st
      cases k with
      | zero => rfl
      | succ k' =>
        rw [rawRead_succ, rawMove_of_wire reg (labelKey r) hw hmem st]
        rcases hEra with rfl | rfl <;> rfl
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _ h; cases h
    | succ k ih =>
      intro env st e u hEnv valid he hit
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin _ =>
        rw [rawRead_succ] at hit
        simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
        have hNotEra : tag ≠ .eraPos ∧ tag ≠ .eraNeg := by
          constructor <;> rintro rfl <;>
            (rw [rawRead_succ, rawMove_of_wire reg (labelKey r) w live st] at hit
             rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit)
        have hiAway : i ≠ p ∧ i ≠ n := by
          constructor
          · intro hip
            subst i
            have hTagEq : tag = a := reg.tag_eq live cut.2.1
            subst hTagEq
            have hOther : b = .eraNeg := erase.resolve_left hNotEra.1
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := lam_other_unique reg w.symm cut.2.2.2.2.2
              rw [eq] at he; exact he.2 rfl
            have hDead := deadPrincipal p n b cut.2.2.2.2.2 cut.2.2.1 (.inr hOther)
            rw [rawRead_succ, rawMove_of_wire reg (labelKey r) w live st] at hit
            have hPosNil : positions env p = [] := positions_nil_of_forall_ne (fun x hx => (hEnv x hx).1)
            cases tag with
            | eraPos => exact hNotEra.1 rfl
            | eraNeg => exact hNotEra.2 rfl
            | app | frc | nfrcNeg | dupNeg => cases cut.2.2.2.1
            | lapp | dupPos =>
              rcases slot with _ | s1
              · exact nz rfl
              · rcases s1 with _ | _ | _ <;> simp [action, classify] at hit
            | nfrcPos =>
              rcases slot with _ | s1
              · exact nz rfl
              · rcases s1 with _ | _
                · simp only [action, classify, Option.map_some] at hit; rw [hDead] at hit; cases hit
                · simp [action, classify] at hit
            | lam =>
              rcases slot with _ | s1
              · exact nz rfl
              · rcases s1 with _ | _
                · simp [action, classify, hPosNil] at hit
                · simp [action, classify] at hit
          · intro hin
            subst i
            have hTagEq : tag = b := reg.tag_eq live cut.2.2.1
            subst hTagEq
            have hOther : a = .eraPos := erase.resolve_right hNotEra.2
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := lam_other_unique reg w.symm cut.2.2.2.2.2.symm
              rw [eq] at he; exact he.1 rfl
            have hDead := deadPrincipal n p a cut.2.2.2.2.2.symm cut.2.1 (.inl hOther)
            rw [rawRead_succ, rawMove_of_wire reg (labelKey r) w live st] at hit
            cases tag with
            | eraPos => exact hNotEra.1 rfl
            | eraNeg => exact hNotEra.2 rfl
            | lam | lapp | nfrcPos | dupPos => cases cut.2.2.2.2.1
            | frc | nfrcNeg =>
              rcases slot with _ | s1
              · exact nz rfl
              · rcases s1 with _ | _
                · simp only [action, classify, Option.map_some] at hit; rw [hDead] at hit; cases hit
                · simp [action, classify] at hit
            | app =>
              rcases slot with _ | s1
              · exact nz rfl
              · rcases s1 with _ | s2
                · simp [action, classify] at hit
                · rcases s2 with _ | _
                  · simp only [action, classify, Option.map_some] at hit; rw [hDead] at hit; cases hit
                  · simp [action, classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · exact nz rfl
              · rcases s1 with _ | s2
                · simp only [action] at hit; rw [hDead] at hit; cases hit
                · rcases s2 with _ | _
                  · simp only [action] at hit; rw [hDead] at hit; cases hit
                  · simp [action, classify] at hit
        have hltI : i < r.net.nextId := r.net.lt_nextId_of_mem live
        have hNewWire : (contract nativeSignature r.net p n a b rhs).HasWire e (.port i slot) :=
          w.elim (fun m => .inl (contract_retains_wire m he hiAway))
                 (fun m => .inr (contract_retains_wire m hiAway he))
        have hOldM := rawMove_of_wire reg (labelKey r) w live st
        have hNewM := rawMove_of_wire after
          (labelKey ⟨contract nativeSignature r.net p n a b rhs, frameOf o r p n a b :: r.past⟩)
          hNewWire (contract_retains_node live hiAway.1 hiAway.2) st
        rw [hSurv i tag hltI hiAway.1 hiAway.2] at hNewM
        have hChild : ∀ s', s' ≤ tag.aux.length → RawSocket r.net (.port i s') ∧ (Endpoint.port i s').away p n :=
          fun s' hle => ⟨⟨tag, live, hle⟩, hiAway⟩
        rw [rawRead_succ] at hit ⊢
        rw [hOldM] at hit
        rw [hNewM]
        cases tag with
        | eraPos => exact (hNotEra.1 rfl).elim
        | eraNeg => exact (hNotEra.2 rfl).elim
        | frc | nfrcPos | nfrcNeg =>
          rcases slot with _ | s1
          · simp only [action, classify] at hit ⊢
            have hc := hChild 1 (by decide)
            exact ih env st _ u hEnv hc.1 hc.2 hit
          · rcases s1 with _ | _
            · simp only [action, classify] at hit ⊢
              have hc := hChild 0 (by decide)
              exact ih env st _ u hEnv hc.1 hc.2 hit
            · simp [action, classify] at hit
        | lam =>
          rcases slot with _ | s1
          · simp only [action, classify, Option.map_some] at hit ⊢
            obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
            have hc := hChild 2 (by decide)
            have hEnv' : ∀ m ∈ i :: env, m ≠ p ∧ m ≠ n := by
              intro m hm; rcases List.mem_cons.mp hm with rfl | htl
              · exact hiAway
              · exact hEnv m htl
            rw [ih (i :: env) st _ body hEnv' hc.1 hc.2 hB]; rfl
          · rcases s1 with _ | _
            · simp only [action, classify] at hit ⊢; exact hit
            · simp [action, classify] at hit
        | app =>
          rcases slot with _ | s1
          · simp [action, classify] at hit
          · rcases s1 with _ | s2
            · simp [action, classify] at hit
            · rcases s2 with _ | _
              · simp only [action, classify, Option.map_some] at hit ⊢
                obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                have hc0 := hChild 0 (by decide)
                have hc1 := hChild 1 (by decide)
                rw [ih env st _ fn hEnv hc0.1 hc0.2 hF, ih env st _ arg hEnv hc1.1 hc1.2 hA]; rfl
              · simp [action, classify] at hit
        | lapp =>
          rcases slot with _ | _
          · simp only [action, classify, Option.map_some] at hit ⊢
            obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
            obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
            have hc2 := hChild 2 (by decide)
            have hc1 := hChild 1 (by decide)
            rw [ih env st _ fn hEnv hc2.1 hc2.2 hF, ih env st _ arg hEnv hc1.1 hc1.2 hA]; rfl
          · simp [action, classify] at hit
        | dupNeg =>
          rcases slot with _ | s1
          · simp [action, classify] at hit
          · rcases s1 with _ | s2
            · simp only [action] at hit ⊢
              have hc := hChild 0 (by decide)
              exact ih env _ _ u hEnv hc.1 hc.2 hit
            · rcases s2 with _ | _
              · simp only [action] at hit ⊢
                have hc := hChild 0 (by decide)
                exact ih env _ _ u hEnv hc.1 hc.2 hit
              · simp [action, classify] at hit
        | dupPos =>
          rcases slot with _ | _
          · simp only [action] at hit ⊢
            cases hst : st (labelKey r i .dupPos) with
            | nil => simp [hst] at hit
            | cons b tl =>
              simp only [hst] at hit ⊢
              cases b with
              | false =>
                have hc := hChild 1 (by decide)
                exact ih env _ _ u hEnv hc.1 hc.2 hit
              | true =>
                have hc := hChild 2 (by decide)
                exact ih env _ _ u hEnv hc.1 hc.2 hit
          · simp [action, classify] at hit

end KeyedModeSteps

/-! ============================================================================
    PART 3 — Unified `ReadsRoot ↔ keyedRead` Trace Coverage &
             Drop-In Strict Sharpening of `contract_iff`
    ============================================================================ -/

section TraceCoverage

/-- Sprint 27 Track 27D vacuous-only acceptance predicate (reproduced verbatim for strict
    comparison). -/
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

/-- Single-step keyed-mode acceptance predicate: accepts outside-root steps, vacuous `LAM × DUP-`,
    non-vacuous identity `LAM × DUP-`, non-vacuous linear/unique-key `LAM × DUP-`, matching-key
    `DUP+ × DUP-` annihilation, and eraser steps! -/
def acceptsInKeyedMode (r : RefState) (f : Frame) : Bool :=
  isOutsideRoot f ||
  isVacuousLambdaCopy f ||
  isIdentityLambdaCopy f ||
  isUniqueKeyLambdaCopy r f ||
  isMatchingFanAnnihilation r f ||
  isEraserAction f.action

/-- Two-mode executable trace checker (`ReadsRoot` mode ↔ `keyedRead` mode):
    automatically returns to `ReadsRoot` mode whenever `noRootDupPos f.before = true`! -/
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
      if acceptsInKeyedMode r f then
        coveredLinearAux true (f :: past) fs
      else
        false

/-- Executable trace coverage predicate strictly extending BOTH upstream `noRootLambdaCopy` AND
    Track 27D's `noNonVacuousRootLambdaCopy`! -/
def coveredLinear (fs : List Frame) : Bool :=
  coveredLinearAux false [] fs

/-- Residual uncovered trace predicate (strictly smaller than BOTH `hasRootLambdaCopy` AND
    `hasNonVacuousRootLambdaCopy`!). -/
def hasRemainingRootLambdaCopy (fs : List Frame) : Bool :=
  !coveredLinear fs

private theorem coveredLinearAux_of_vacuous (past : List Frame) (fs : List Frame)
    (h : noNonVacuousRootLambdaCopy fs = true) :
    coveredLinearAux false past fs = true := by
  induction fs generalizing past with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨hd, tl⟩ := Bool.and_eq_true_iff.mp h
    simp only [coveredLinearAux, Bool.false_and, Bool.not_false, ↓reduceIte, hd]
    exact ih (f :: past) tl

theorem coveredLinear_of_vacuous {fs : List Frame} (h : noNonVacuousRootLambdaCopy fs = true) :
    coveredLinear fs = true :=
  coveredLinearAux_of_vacuous [] fs h

theorem hasNonVacuous_of_hasRemaining {fs : List Frame}
    (h : hasRemainingRootLambdaCopy fs = true) :
    hasNonVacuousRootLambdaCopy fs = true := by
  unfold hasRemainingRootLambdaCopy at h
  unfold hasNonVacuousRootLambdaCopy
  cases hnv : noNonVacuousRootLambdaCopy fs with
  | false => rfl
  | true =>
    have hc := coveredLinear_of_vacuous hnv
    simp [hc] at h

theorem hasRootLambdaCopy_of_hasRemaining {fs : List Frame}
    (h : hasRemainingRootLambdaCopy fs = true) :
    NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true := by
  have hnv := hasNonVacuous_of_hasRemaining h
  unfold hasNonVacuousRootLambdaCopy noNonVacuousRootLambdaCopy acceptsFrameVacuous at hnv
  unfold NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy NativeNoRootLambdaCopyCoverage.noRootLambdaCopy
  simp only [Bool.not_eq_true', List.all_eq_false] at hnv ⊢
  obtain ⟨f, hmem, hf⟩ := hnv
  exact ⟨f, hmem, by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hf)).1⟩

private theorem step_keyed_mode {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (acc : acceptsInKeyedMode r f = true)
    (hk : keyedRead r v) : keyedRead s v := by
  have hWf := reference_compiled_wellFormed ct pre
  have hBefore : f.before = r.net := by cases fire; rfl
  unfold acceptsInKeyedMode at acc
  simp only [Bool.or_eq_true] at acc
  rcases acc with ((((hOut | hVac) | hId) | hUniq) | hAnn) | hEra
  · have hOff : f.positiveId ∉ RootComponentProjection.names r.net := by
      unfold isOutsideRoot at hOut; simpa [hBefore] using hOut
    exact step_outside_keyedRead hWf fire hOff hk
  · exact step_vacuous_lambdaCopy_keyedRead ct pre fire hVac hk
  · exact step_identity_lambdaCopy_keyedRead ct pre fire hId hk
  · exact step_uniqueKey_lambdaCopy_keyedRead ct pre fire hUniq hk
  · exact step_matching_annihilation_keyedRead ct pre fire hAnn hk
  · have hE : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg := by
      unfold isEraserAction at hEra; simpa using hEra
    exact step_eraser_keyedRead hWf fire hE hk

/-- State-machine invariant along any covered trace:
    - `inKeyed = false` carries `DemandTransparentRead.ReadsRoot r.net v`,
    - `inKeyed = true` carries `keyedRead r v`. -/
private def ModeRead (inKeyed : Bool) (r : RefState) (v : Term) : Prop :=
  if inKeyed then keyedRead r v else DemandTransparentRead.ReadsRoot r.net v

private theorem trace_coveredLinearAux {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r z : RefState} {fs : List Frame} (ct : t.Closed)
    (inKeyed : Bool)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (run : Trace (RefFire o) fs r z)
    (ok : coveredLinearAux inKeyed r.past fs = true)
    (input : ModeRead inKeyed r v) :
    ∃ n w, Steps Term.Beta n v w ∧ keyedRead z w := by
  induction run generalizing steps inKeyed v with
  | nil =>
    cases inKeyed with
    | false => exact ⟨0, v, .nil, readsRoot_implies_keyedRead input⟩
    | true => exact ⟨0, v, .nil, input⟩
  | @cons r f mid tail z fire rest ih =>
    have hBefore : f.before = r.net := by cases fire; rfl
    have hPast : mid.past = f :: r.past := by cases fire; rfl
    have hStateEq : (⟨f.before, r.past⟩ : RefState) = r := by
      cases r; simp [hBefore]
    have hWf := reference_compiled_wellFormed ct pre
    have preMid : Steps (RefStep o) (steps + 1) (refInit A t) mid := pre.snoc ⟨f, fire⟩
    unfold coveredLinearAux at ok
    rw [hStateEq, hBefore] at ok
    cases hKN : (inKeyed && !noRootDupPos r.net) with
    | false =>
      simp only [hKN, Bool.not_false, ↓reduceIte] at ok
      have hRR : DemandTransparentRead.ReadsRoot r.net v := by
        cases inKeyed with
        | false => exact input
        | true =>
          have hNoPos : noRootDupPos r.net = true := by simpa using hKN
          exact keyedRead_to_readsRoot_of_noDupPos hWf hNoPos input
      cases hVac : acceptsFrameVacuous f with
      | true =>
        simp only [hVac, ↓reduceIte] at ok
        have hStep : ∃ n u, Steps Term.Beta n v u ∧ DemandTransparentRead.ReadsRoot mid.net u := by
          unfold acceptsFrameVacuous at hVac
          rcases Bool.or_eq_true_iff.mp hVac with hOld | hV
          · exact NativeNoRootLambdaCopyCoverage.step_accepted hWf fire hOld hRR
          · exact ⟨0, v, .nil, step_vacuous_lambdaCopy_readsRoot ct pre fire hV hRR⟩
        obtain ⟨n, u, hBeta, hMid⟩ := hStep
        obtain ⟨m, w, hBeta2, hEnd⟩ := ih false preMid (hPast ▸ ok) hMid
        exact ⟨n + m, w, NativeResidualBeta.append_steps hBeta hBeta2, hEnd⟩
      | false =>
        simp only [hVac, Bool.false_eq_true, ↓reduceIte] at ok
        cases hNL : (isIdentityLambdaCopy f || isUniqueKeyLambdaCopy r f) with
        | false => simp [hNL] at ok
        | true =>
          simp only [hNL, ↓reduceIte] at ok
          have hkR : keyedRead r v := readsRoot_implies_keyedRead hRR
          have hkMid : keyedRead mid v := by
            rcases Bool.or_eq_true_iff.mp hNL with hId | hUniq
            · exact step_identity_lambdaCopy_keyedRead ct pre fire hId hkR
            · exact step_uniqueKey_lambdaCopy_keyedRead ct pre fire hUniq hkR
          exact ih true preMid (hPast ▸ ok) hkMid
    | true =>
      simp only [hKN, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
      have hInK : inKeyed = true := (Bool.and_eq_true_iff.mp hKN).1
      subst hInK
      cases hAcc : acceptsInKeyedMode r f with
      | false => simp [hAcc] at ok
      | true =>
        simp only [hAcc, ↓reduceIte] at ok
        have hkMid : keyedRead mid v := step_keyed_mode ct pre fire hAcc input
        exact ih true preMid (hPast ▸ ok) hkMid

/-- **Finite-Prefix Adequacy for Non-Vacuous Linear/Identity `LAM × DUP-` Traces**:
    Every compiled trace with `coveredLinear fs = true` reconstructs an actual source
    `Term.Reduces` path, yields `keyedRead z w`, and uniquely determines the public reading! -/
theorem finite_prefix_linear {A : Placement} {t : Term} {o : Oracle} {fs : List Frame} {z : RefState}
    (ct : t.Closed) (run : Trace (RefFire o) fs (refInit A t) z)
    (ok : coveredLinear fs = true) :
    ∃ w, t.Reduces w ∧ keyedRead z w ∧
      ∀ v, reading.denotes (retained z) v ↔ v = w := by
  have initRead : DemandTransparentRead.ReadsRoot (refInit A t).net t :=
    ⟨_, DemandTransparentRead.compile_at_bound A ct⟩
  obtain ⟨_, w, steps, seen⟩ := trace_coveredLinearAux ct false .nil run ok initRead
  obtain ⟨fuel, hit⟩ := seen
  have out : reading.denotes (retained z) w :=
    NativeBalancedFanRead.raw_reachable ct run.steps hit
  exact ⟨w, NativeResidualBeta.reduces steps, ⟨fuel, hit⟩,
    fun _ => ⟨fun h => reading.unique h out, fun eq => eq ▸ out⟩⟩

/-- **Whole-Net Halt Adequacy (`halt_linear`)**:
    Every whole-net halt with `coveredLinear fs = true` yields the unique source β-normal form
    via `keyedRead` AND unconditionally satisfies `projects t (retained z)` (discharging BOTH
    ordinary `O2` halts AND `.dupPos`-carrying `O3` halts)! -/
theorem halt_linear {D : Reports} {A : Placement} {t : Term} {fs : List Frame} {z : RefState}
    (ct : t.Closed) (done_ : Halt D A t fs z) (ok : coveredLinear fs = true) :
    ∃ w, keyedRead z w ∧ t.NormalFormOf w ∧ projects t (retained z) := by
  obtain ⟨o, run⟩ := FiniteNativeReplay.fixed done_.1
  obtain ⟨w, red, hk, obs⟩ := finite_prefix_linear ct run ok
  have stop := (ref_terminal_iff o z).mpr done_.2
  have hNorm : w.normal = true := keyedRead_terminal_normal ct run.steps stop hk
  have nf : t.NormalFormOf w := ⟨red, hNorm⟩
  have hProj : projects t (retained z) :=
    (ScopedReferenceReading.projects_iff ct).mpr ⟨w, (obs w).mpr rfl, nf⟩
  exact ⟨w, hk, nf, hProj⟩

theorem reads_join_linear {A B : Placement} {t v w : Term} {o q : Oracle}
    {fs gs : List Frame} {r s : RefState} (ct : t.Closed)
    (left : Trace (RefFire o) fs (refInit A t) r)
    (right : Trace (RefFire q) gs (refInit B t) s)
    (lhs : coveredLinear fs = true) (rhs : coveredLinear gs = true)
    (first : reading.denotes (retained r) v) (second : reading.denotes (retained s) w) :
    ∃ z, v.Reduces z ∧ w.Reduces z := by
  obtain ⟨_, red, _, obs⟩ := finite_prefix_linear ct left lhs
  obtain ⟨_, other, _, view⟩ := finite_prefix_linear ct right rhs
  exact ((obs _).mp first ▸ (view _).mp second ▸ red.confluent other)

theorem halts_agree_linear {D E : Reports} {A B : Placement} {t : Term}
    {fs gs : List Frame} {r s : RefState} (ct : t.Closed)
    (left : Halt D A t fs r) (right : Halt E B t gs s)
    (lhs : coveredLinear fs = true) (rhs : coveredLinear gs = true) :
    ∃ v, t.NormalFormOf v ∧ (∀ a, reading.denotes (retained r) a ↔ a = v) ∧
      (∀ a, reading.denotes (retained s) a ↔ a = v) := by
  obtain ⟨v, _, nf, pl⟩ := halt_linear ct left lhs
  obtain ⟨w, _, other, pr⟩ := halt_linear ct right rhs
  obtain ⟨a, readA, na⟩ := (ScopedReferenceReading.projects_iff ct).mp pl
  obtain ⟨b, readB, nb⟩ := (ScopedReferenceReading.projects_iff ct).mp pr
  have eqA := na.unique nf
  have eqB := nb.unique nf
  subst a; subst b
  exact ⟨v, nf, fun _ => ⟨fun h => reading.unique h readA, fun eq => eq ▸ readA⟩,
    fun _ => ⟨fun h => reading.unique h readB, fun eq => eq ▸ readB⟩⟩

/-- **DROP-IN STRICT SHARPENING OF UPSTREAM `NativeNoRootLambdaCopyCoverage.contract_iff` AND
    TRACK 27D'S `contract_iff_vacuous_sharpening` (`contract_iff_linear_nonvacuous_sharpening`)**:
    Eliminates ALL vacuous root `LAM × DUP-` traces AND ALL non-vacuous identity & linear-binder /
    unique-key root `LAM × DUP-` traces from BOTH Obligations (b) (`O2`) and (c) (`O3`), leaving
    ONLY `hasRemainingRootLambdaCopy fs = true`! -/
theorem contract_iff_linear_nonvacuous_sharpening (D : Reports) :
    Contract D (reading.observe retained) ↔
      LampingReportAgreement.StableBindings (reader D) ReachableSourceReference.closedInputs ∧
      (∀ {A t fs r v}, t.Closed → Halt D A t fs r → hasRemainingRootLambdaCopy fs = true →
        ReadsRoot r.net v → Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {A t fs r}, t.Closed → Halt D A t fs r → hasRemainingRootLambdaCopy fs = true →
        (¬ ∃ v, ReadsRoot r.net v) → remainingScopes t r) ∧
      (∀ {t u}, t.Closed → ¬ t.Affine → ¬ LampingCommCriterion.Covered t → t.nextBeta = some u →
        frontier (reader D) u → frontier (reader D) t) := by
  rw [NativeNoRootLambdaCopyCoverage.contract_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨ordinary, scopes, expand⟩
    exact ⟨fun ct hd hrem raw => ordinary ct hd (hasRootLambdaCopy_of_hasRemaining hrem) raw,
           fun ct hd hrem miss => scopes ct hd (hasRootLambdaCopy_of_hasRemaining hrem) miss,
           expand⟩
  · rintro ⟨ordinary, scopes, expand⟩
    refine ⟨?_, ?_, expand⟩
    · intro A t fs r v ct hd _ raw
      cases test : coveredLinear fs with
      | false =>
        have hrem : hasRemainingRootLambdaCopy fs = true := by
          simp [hasRemainingRootLambdaCopy, test]
        exact ordinary ct hd hrem raw
      | true =>
        obtain ⟨_, _, _, proj⟩ := halt_linear ct hd test
        obtain ⟨o, run⟩ := FiniteNativeReplay.fixed hd.1
        exact (NativePrefixPublicRead.ordinary_halt_iff_conversion ct run.steps
          ((ref_terminal_iff o _).mpr hd.2) raw).mp proj
    · intro A t fs r ct hd _ miss
      cases test : coveredLinear fs with
      | false =>
        have hrem : hasRemainingRootLambdaCopy fs = true := by
          simp [hasRemainingRootLambdaCopy, test]
        exact scopes ct hd hrem miss
      | true =>
        obtain ⟨_, _, _, proj⟩ := halt_linear ct hd test
        obtain ⟨o, run⟩ := FiniteNativeReplay.fixed hd.1
        exact (NativeReferenceCoverage.remainingScopes_iff ct run.steps).mpr
          ((NativeReferenceObligations.scopedResult_iff ct).mpr proj)

end TraceCoverage

/-! ============================================================================
    PART 4 — Concrete Strict-Extension Witnesses (Full Halting & Linear Traces!)
    ============================================================================ -/

section ConcreteWitnesses

def allAppPlacement : Placement := fun _ => true

def constTrueOracle : Oracle := fun _ _ _ => true

/-- Witness 1: Closed non-affine UTLC term `(λf. f f) (λx. x)` whose live native trace performs
    a **non-vacuous identity** root-component `LAM × DUP-` and halts at normal form `λx. x`. -/
def idCopyWitnessTerm : Term :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.var 0))

theorem idCopyWitnessTerm_closed : idCopyWitnessTerm.Closed := by
  simp [idCopyWitnessTerm, Term.Closed, Term.Scoped]

private def stepState (r : RefState) (i j : Nat) (a b : Tag) : Frame × RefState :=
  let f := frameOf constTrueOracle r i j a b
  let rhs := (nativeRhs (constTrueOracle r i j) a b).getD ⟨[], []⟩
  (f, ⟨contract nativeSignature r.net i j a b rhs, f :: r.past⟩)

private theorem mkRefStep {r : RefState} {i j : Nat} {a b : Tag}
    (hAct : ActiveAt nativeSignature r.net i j a b)
    (hRhs : nativeRhs (constTrueOracle r i j) a b =
      some ((nativeRhs (constTrueOracle r i j) a b).getD ⟨[], []⟩)) :
    RefFire constTrueOracle r (stepState r i j a b).1 (stepState r i j a b).2 :=
  RefFire.fire hAct hRhs

/-- **Strict-Extension Witness 1 (Full Whole-Net Halt of `(λf. f f) (λx. x)`)**:
    Exhibits an explicit 6-step live compiled halting trace `fs` from
    `refInit allAppPlacement idCopyWitnessTerm` to terminal normal form `λx. x` such that:
    1. `Terminal (RefStep constTrueOracle) z` (genuine whole-net halt!),
    2. `NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true` (OUTSIDE upstream!),
    3. `hasNonVacuousRootLambdaCopy fs = true` (OUTSIDE Track 27D's vacuous sharpening!),
    4. `coveredLinear fs = true` (**UNCONDITIONALLY COVERED by Track 28I!**),
    5. Reconstructs the exact normal form `λx. x`, `keyedRead z (.lam (.var 0))`, and
       `projects idCopyWitnessTerm (retained z)` directly via `finite_prefix_linear` +
       `keyedRead_terminal_normal`! -/
theorem id_copy_strict_extension_full_halt :
    ∃ (fs : List Frame) (z : RefState),
      Trace (RefFire constTrueOracle) fs (refInit allAppPlacement idCopyWitnessTerm) z ∧
      Terminal (RefStep constTrueOracle) z ∧
      NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true ∧
      hasNonVacuousRootLambdaCopy fs = true ∧
      coveredLinear fs = true ∧
      keyedRead z (.lam (.var 0)) ∧
      idCopyWitnessTerm.NormalFormOf (.lam (.var 0)) ∧
      projects idCopyWitnessTerm (retained z) := by
  let r0 := refInit allAppPlacement idCopyWitnessTerm
  -- Step 1: β `(2, .lam) >< (1, .app)`
  let s1 := stepState r0 2 1 .lam .app
  have h1 : RefFire constTrueOracle r0 s1.1 s1.2 :=
    mkRefStep ⟨by decide, by decide, by decide, rfl, rfl, by unfold Net.HasWire; decide⟩ rfl
  -- Step 2: NON-VACUOUS IDENTITY root `LAM × DUP-` `(5, .lam) >< (4, .dupNeg)`
  let s2 := stepState s1.2 5 4 .lam .dupNeg
  have h2 : RefFire constTrueOracle s1.2 s2.1 s2.2 :=
    mkRefStep ⟨by decide, by decide, by decide, rfl, rfl, by unfold Net.HasWire; decide⟩ rfl
  -- Step 3: Matching `DUP+ × DUP-` annihilation `(8, .dupPos) >< (9, .dupNeg)`
  let s3 := stepState s2.2 8 9 .dupPos .dupNeg
  have h3 : RefFire constTrueOracle s2.2 s3.1 s3.2 :=
    mkRefStep ⟨by decide, by decide, by decide, rfl, rfl, by unfold Net.HasWire; decide⟩ rfl
  -- Step 4: β `(6, .lam) >< (3, .app)` (back in `ReadsRoot` mode!)
  let s4 := stepState s3.2 6 3 .lam .app
  have h4 : RefFire constTrueOracle s3.2 s4.1 s4.2 :=
    mkRefStep ⟨by decide, by decide, by decide, rfl, rfl, by unfold Net.HasWire; decide⟩ rfl
  -- Step 5: `LAM × NFRC-` `(7, .lam) >< (0, .nfrcNeg)`
  let s5 := stepState s4.2 7 0 .lam .nfrcNeg
  have h5 : RefFire constTrueOracle s4.2 s5.1 s5.2 :=
    mkRefStep ⟨by decide, by decide, by decide, rfl, rfl, by unfold Net.HasWire; decide⟩ rfl
  -- Step 6: `NFRC+ × NFRC-` `(9, .nfrcPos) >< (10, .nfrcNeg)` -> WHOLE-NET HALT!
  let s6 := stepState s5.2 9 10 .nfrcPos .nfrcNeg
  have h6 : RefFire constTrueOracle s5.2 s6.1 s6.2 :=
    mkRefStep ⟨by decide, by decide, by decide, rfl, rfl, by unfold Net.HasWire; decide⟩ rfl
  let fs : List Frame := [s1.1, s2.1, s3.1, s4.1, s5.1, s6.1]
  have hTr : Trace (RefFire constTrueOracle) fs r0 s6.2 :=
    .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 .nil)))))
  have hPassive : s6.2.net.wires.all PassiveGraph.passive = true := by decide +kernel
  have hTerm : Terminal (RefStep constTrueOracle) s6.2 :=
    (ref_terminal_iff constTrueOracle s6.2).mpr fun i j a b act =>
      act.2.2.2.2.2.elim
        (fun w => Bool.noConfusion (List.all_eq_true.mp hPassive _ w))
        (fun w => Bool.noConfusion (List.all_eq_true.mp hPassive _ w))
  have hHasRoot : NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true := by decide +kernel
  have hHasNonVac : hasNonVacuousRootLambdaCopy fs = true := by decide +kernel
  have hCov : coveredLinear fs = true := by decide +kernel
  obtain ⟨w, hRed, hk, hObs⟩ := finite_prefix_linear idCopyWitnessTerm_closed hTr hCov
  have hNorm : w.normal = true := keyedRead_terminal_normal idCopyWitnessTerm_closed hTr.steps hTerm hk
  have hNF : idCopyWitnessTerm.NormalFormOf w := ⟨hRed, hNorm⟩
  have hNFId : idCopyWitnessTerm.NormalFormOf (.lam (.var 0)) := by
    refine ⟨.step (.contract _ _) (.step (.contract _ _) (.refl _)), rfl⟩
  have hEqW : w = .lam (.var 0) := hNF.unique hNFId
  subst hEqW
  have hProj : projects idCopyWitnessTerm (retained s6.2) :=
    (ScopedReferenceReading.projects_iff idCopyWitnessTerm_closed).mpr ⟨.lam (.var 0), (hObs _).mpr rfl, hNF⟩
  exact ⟨fs, s6.2, hTr, hTerm, hHasRoot, hHasNonVac, hCov, hk, hNF, hProj⟩

/-- Witness 2: Closed non-affine UTLC term `(λf. f f) (λx. λy. x)` (Church K) whose live native
    trace performs a **non-vacuous, non-identity, linear-binder** root-component `LAM × DUP-`! -/
def linearKCopyWitnessTerm : Term :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.lam (.var 1)))

theorem linearKCopyWitnessTerm_closed : linearKCopyWitnessTerm.Closed := by
  simp [linearKCopyWitnessTerm, Term.Closed, Term.Scoped]

/-- **Strict-Extension Witness 2 (Non-Identity Linear-Binder `LAM × DUP-` on `(λf. f f) (λx. λy. x)`)**:
    Exhibits a live 6-step compiled trace through:
    - Step 1: β `(λf. f f) (λx. λy. x)`
    - Step 2: **Non-vacuous, non-identity, linear-binder** `LAM × DUP-` on `λx. λy. x`
      (`isVacuousLambdaCopy = false` AND `isIdentityLambdaCopy = false`, discharged by Case 2
      `isUniqueKeyLambdaCopy`!)
    - Step 3: Inner vacuous `LAM × DUP-` on `λy` (in keyed mode!)
    - Step 4: Matching-key `DUP+ × DUP-` annihilation (in keyed mode!)
    - Step 5: `DUP+ × ERA-` erasure (in keyed mode, restoring `noRootDupPos = true`!)
    - Step 6: β `(λx. λy. x) (λx. λy. x)` (automatically back in `ReadsRoot` mode!)
    Strictly outside upstream `NativeNoRootLambdaCopyCoverage`, strictly outside Track 27D's
    `VacuousLambdaCopyCoverage`, AND strictly beyond Case 1 identity-only copying! -/
theorem linear_k_copy_strict_extension :
    ∃ (fs : List Frame) (z : RefState),
      Trace (RefFire constTrueOracle) fs (refInit allAppPlacement linearKCopyWitnessTerm) z ∧
      NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true ∧
      hasNonVacuousRootLambdaCopy fs = true ∧
      (∃ f ∈ fs, f.action = lambdaCopy ∧ isVacuousLambdaCopy f = false ∧ isIdentityLambdaCopy f = false) ∧
      coveredLinear fs = true ∧
      ∃ w, linearKCopyWitnessTerm.Reduces w ∧ keyedRead z w ∧
        ∀ v, reading.denotes (retained z) v ↔ v = w := by
  let r0 := refInit allAppPlacement linearKCopyWitnessTerm
  -- Step 1: β `(2, .lam) >< (1, .app)`
  let s1 := stepState r0 2 1 .lam .app
  have h1 : RefFire constTrueOracle r0 s1.1 s1.2 :=
    mkRefStep ⟨by decide, by decide, by decide, rfl, rfl, by unfold Net.HasWire; decide⟩ rfl
  -- Step 2: NON-VACUOUS, NON-IDENTITY, LINEAR-BINDER `LAM × DUP-` `(5, .lam) >< (4, .dupNeg)`
  let s2 := stepState s1.2 5 4 .lam .dupNeg
  have h2 : RefFire constTrueOracle s1.2 s2.1 s2.2 :=
    mkRefStep ⟨by decide, by decide, by decide, rfl, rfl, by unfold Net.HasWire; decide⟩ rfl
  -- Step 3: Inner vacuous `LAM × DUP-` `(6, .lam) >< (11, .dupNeg)` (in keyed mode!)
  let s3 := stepState s2.2 6 11 .lam .dupNeg
  have h3 : RefFire constTrueOracle s2.2 s3.1 s3.2 :=
    mkRefStep ⟨by decide, by decide, by decide, rfl, rfl, by unfold Net.HasWire; decide⟩ rfl
  -- Step 4: Matching-key `DUP+ × DUP-` annihilation `(10, .dupPos) >< (15, .dupNeg)`
  let s4 := stepState s3.2 10 15 .dupPos .dupNeg
  have h4 : RefFire constTrueOracle s3.2 s4.1 s4.2 :=
    mkRefStep ⟨by decide, by decide, by decide, rfl, rfl, by unfold Net.HasWire; decide⟩ rfl
  -- Step 5: `DUP+ × ERA-` erasure `(14, .dupPos) >< (7, .eraNeg)` (restoring `noRootDupPos = true`!)
  let s5 := stepState s4.2 14 7 .dupPos .eraNeg
  have h5 : RefFire constTrueOracle s4.2 s5.1 s5.2 :=
    mkRefStep ⟨by decide, by decide, by decide, rfl, rfl, by unfold Net.HasWire; decide⟩ rfl
  -- Step 6: β `(8, .lam) >< (3, .app)` (automatically back in `ReadsRoot` mode!)
  let s6 := stepState s5.2 8 3 .lam .app
  have h6 : RefFire constTrueOracle s5.2 s6.1 s6.2 :=
    mkRefStep ⟨by decide, by decide, by decide, rfl, rfl, by unfold Net.HasWire; decide⟩ rfl
  let fs : List Frame := [s1.1, s2.1, s3.1, s4.1, s5.1, s6.1]
  have hTr : Trace (RefFire constTrueOracle) fs r0 s6.2 :=
    .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 .nil)))))
  have hHasRoot : NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true := by decide +kernel
  have hHasNonVac : hasNonVacuousRootLambdaCopy fs = true := by decide +kernel
  have hBeyondId : s2.1.action = lambdaCopy ∧ isVacuousLambdaCopy s2.1 = false ∧
      isIdentityLambdaCopy s2.1 = false := ⟨rfl, by decide +kernel, by decide +kernel⟩
  have hCov : coveredLinear fs = true := by decide +kernel
  exact ⟨fs, s6.2, hTr, hHasRoot, hHasNonVac,
    ⟨s2.1, List.mem_cons_of_mem _ List.mem_cons_self, hBeyondId⟩,
    hCov, finite_prefix_linear linearKCopyWitnessTerm_closed hTr hCov⟩

end ConcreteWitnesses

end S8S10.PortOrigin.NonVacuousLambdaCopyCoverage
