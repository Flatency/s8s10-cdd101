import S8S10.NativeNoRootLambdaCopyCoverage

/-!
# Sprint 29 Track 29H — Keyed-Mode `DUP+ × DUP-` Commutation (`COMM`),
# Keyed-Mode `LAM × APP` β-Development with Live Root `.dupPos`, and
# Concrete `O2`/`O3` Strict-Extension Witnesses (`C2 C2 → C4`, `(λf. f (f (λy. y))) (λx. x)`)

This module compiles directly against the read-only upstream `s8s10-bookkeeping` + `lamping`
`.olean`s (`S8S10.NativeNoRootLambdaCopyCoverage` and transitive modules) and strictly extends
Sprint 28 Track 28I (`NonVacuousLambdaCopyCoverage.contract_iff_linear_nonvacuous_sharpening`),
Sprint 27 Track 27D (`VacuousLambdaCopyCoverage`), and upstream
`S8S10.PortOrigin.NativeNoRootLambdaCopyCoverage.contract_iff`.

## Core Results

1. **Part 0 — `labelKey` Evolution for All Native Rules, `ReadsRoot ↔ keyedRead` Bridge,
   Keyed Terminal Normality & Generic Pendant-Plug Wire Infrastructure**:
   - Proves exact `labelKey` preservation for surviving nodes and exact newborn `ForkKey`
     inheritance across `LAM × DUP-`, `DUP+ × DUP-` (`COMM`, `same = false`), `DUP+ × b`
     (`b ∈ {app, frc, nfrcNeg}`), `LAPP × DUP-`, and `NFRC+ × DUP-`.
   - Proves `readsRoot_implies_keyedRead`, `keyedRead_to_readsRoot_of_noDupPos`, and
     `keyedRead_terminal_normal`.
   - Proves `pendant_wire_iff`: a reusable generic wire-characterization theorem built directly
     on `FanNativeWires.simple_fold` for arbitrary pendant-plug native patches.

2. **Part 1 — Keyed-Mode `DUP+ × DUP-` Commutation (`same = false`), Fan-Spread &
   Demand-Wave Preservation**:
   - **`comm_rawRead` & `step_comm_keyedRead`**: Keyed-mode `DUP+ × DUP-` commutation
     (`same = false`) preserves `keyedRead` at the **exact same fuel** under both `front = true`
     (retained inner key) and `front = false` (fresh `.copy outer side inner` keys!).
   - **`dupPos_app_rawRead` & `step_dupPos_app_keyedRead`**: Keyed-mode `DUP+ × APP` fan
     duplication preserves `keyedRead` at fuel `2 * fuel` with zero side conditions.
   - **`lapp_dupNeg_rawRead` & `step_lapp_dupNeg_keyedRead`**: Keyed-mode `LAPP × DUP-`
     preserves `keyedRead` at exact same fuel with zero side conditions.
   - **Keyed-mode demand & rotation preservation**: `NFRC+ × NFRC-`, `LAM × NFRC-`,
     `NFRC+ × APP`, `NFRC+ × DUP-`, `DUP+ × NFRC-`, `DUP+ × FRC`, `LAM × FRC`, `NFRC+ × FRC`,
     and `LAPP × c` (`c ∈ {app, frc, nfrcNeg}`) all preserve `keyedRead` unconditionally!

3. **Part 2 — Scoped-Corridor (Shared-Key) Non-Vacuous `LAM × DUP-` & Inherited Keyed Steps**:
   - **`scopedKey_lambdaCopy_rawRead` & `step_scopedKey_lambdaCopy_keyedRead`**: Strictly
     generalizes Track 28I's `uniqueKey_lambdaCopy_rawRead` to **shared-key** non-vacuous
     `LAM × DUP-` via an executable read-direction escaped-endpoint barrier `isScopedKeyLambdaCopy`
     (discharging inner lambda copying such as `λy. g (g y)` inside `C2 C2` while `λg`'s `.dupPos`
     carries the exact same `ForkKey`!).
   - Also proves `step_identity_lambdaCopy_keyedRead`, `step_vacuous_lambdaCopy_keyedRead`,
     `step_matching_annihilation_keyedRead`, `step_outside_keyedRead`, and `step_eraser_keyedRead`.

4. **Part 3 — Keyed-Mode `LAM × APP` β-Development with Live Root `.dupPos`**:
   - **`keyed_identity_beta_rawRead` & `step_keyed_identity_beta`**: Unconditional keyed-mode
     direct identity β-development at exact same fuel under arbitrary live `.dupPos` topologies.
   - **`keyed_beta_develop` & `step_keyed_beta`**: General non-direct keyed-mode `LAM × APP`
     β-development with live root `.dupPos` (including `.dupPos` directly attached to the
     contracted lambda's binder!), certified by stack-aware finite abstract exploration
     `isStackSafeBeta` (`LocalCtx`) with zero fuel assumptions!

5. **Part 4 — Unified Two-Mode Trace Coverage & Drop-In Strict Sharpening of `contract_iff`**:
   - Proves strict inclusion chain:
     `hasRemainingKeyedCommBeta → hasRemainingRootLambdaCopy (28I) → hasNonVacuousRootLambdaCopy (27D) → hasRootLambdaCopy (upstream)`.
   - Proves `finite_prefix_keyedCommBeta`, `halt_keyedCommBeta`, `reads_join_keyedCommBeta`,
     `halts_agree_keyedCommBeta`, and the drop-in strict sharpening
     `contract_iff_keyed_comm_beta_sharpening`.

6. **Part 5 — Parametric Families & Concrete End-to-End `O2`/`O3` Full-Halt Witnesses**:
   - Parametric iterated-application family `iterAppTerm m = (λf. f^m (λy. y)) (λx. x)` and
     Church numeral family `churchNumeral m = λf. λx. f^m x` for all `m : Nat`.
   - **Witness 1 (`O2` full halt)**: `(λf. f (f (λy. y))) (λx. x) → λy. y` (7 steps, keyed-mode
     non-direct β with live root `.dupPos`, strictly outside 28I).
   - **Witness 2 (`O3` full halt)**: `C2 C2 → C4` (25 steps, shared-key `LAM × DUP-` + `COMM`
     (`same = false`) spawning `.copy` keys + `DUP+ × APP` + `ANN` + keyed-mode non-direct β with
     live root `.dupPos` + keyed-mode `NFRC` demand wave, genuine `O3` `¬ ∃ v, ReadsRoot z.net v`
     and `remainingScopes c2c2 z`, strictly outside 28I!).
   - **Witness 3 (`O2` multi-fan 3-occurrence full halt)**: `iterAppTerm 3 → λy. y`!
-/

namespace S8S10.PortOrigin.KeyedCommBetaCoverage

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
    PART 0 — Shared Helpers, `labelKey` Evolution, `ReadsRoot ↔ keyedRead`
             Bridge, Keyed Terminal Normality & Pendant-Plug Wire Engine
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

end Helpers

/-! ### 0.1 `labelKey` Evolution Across All Native Rules -/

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
  have hRec : record s i tag = record r i tag := by
    unfold record
    rw [hSrc]
    congr 1
    funext src
    unfold CompleteMeetingKeys.vertex
    rw [hPl, hInit, hPast]
    exact extract_surviving _ _ _ _ _ _ (hBefore ▸ hlt) hp hn
  unfold labelKey key
  rw [hRec]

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
  have hPl : SourcePlacementRecovery.placement
      ⟨contract nativeSignature r.net p n a b rhs, frameOf o r p n a b :: r.past⟩ =
      SourcePlacementRecovery.placement r :=
    refFire_placement_eq (RefFire.fire cut rule)
  have hInit : (⟨contract nativeSignature r.net p n a b rhs,
      frameOf o r p n a b :: r.past⟩ : RefState).initialNet = r.initialNet :=
    (RefFire.fire cut rule).initialNet_eq
  obtain ⟨trP, hTrP⟩ := (CompleteMeetingKeys.resident ct pre).mp cut.2.1
  obtain ⟨trN, hTrN⟩ := (CompleteMeetingKeys.resident ct pre).mp cut.2.2.1
  have hRhs : TotalProducerHistory.rhs (frameOf o r p n a b).action = some rhs := by
    unfold TotalProducerHistory.rhs frameOf actionOf
    by_cases hFan : a = .dupPos ∧ b = .dupNeg
    · rcases hFan with ⟨rfl, rfl⟩
      simpa using rule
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

/-- Under ANY reachable `a × DUP-` step (`a ∈ {lam, lapp, nfrcPos}`), every newborn fan node at
    `slot` in `rhs` inherits the **exact same `labelKey`** as the consumed negative fan `n`. -/
theorem labelKey_negFan_born {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r s : RefState} {f : Frame}
    (pre : Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f s)
    {a tag : Tag} {slot : Nat} {rhs : Net Tag}
    (hPos : f.action.positive = a) (hNotDupPos : a ≠ .dupPos)
    (hNeg : f.action.negative = .dupNeg)
    (hFan : nativeFan tag = true)
    (hRule : nativeRhs false a .dupNeg = some rhs)
    (hLook : rhs.nodes.lookup slot = some tag) :
    labelKey s (r.net.nextId + slot) tag = labelKey r f.negativeId .dupNeg := by
  have hSrcR : r.source? = some t := RefState.source_of_steps ct pre
  have hSrcS : s.source? = some t := (refFire_source_eq fire).trans hSrcR
  cases fire with
  | @fire p n a' b' rhs' cut rule =>
    have ha : a' = a := hPos
    have hb : b' = .dupNeg := hNeg
    subst a'; subst b'
    have hOff : ¬ (a = .dupPos ∧ Tag.dupNeg = .dupNeg) := fun h => hNotDupPos h.1
    have hRhsEq : rhs' = rhs := by
      have r0 : nativeRhs false a .dupNeg = some rhs' := by
        cases hBit : o r p n
        · simpa [hBit] using rule
        · rw [oracle_irrelevant_off_fans a .dupNeg hOff]; simpa [hBit] using rule
      exact Option.some.inj (r0.symm.trans hRule)
    subst rhs'
    obtain ⟨trP, trN, _, hTrN, hVtx⟩ := born_vertex ct pre cut rule hLook
    have hPair : (frameOf o r p n a .dupNeg).action.pairing = none := by
      simp [frameOf, actionOf, hNotDupPos]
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

/-- Under ANY reachable `DUP+ × b` step (`b ∈ {app, frc, nfrcNeg}`), every newborn fan node at
    `slot` in `rhs` inherits the **exact same `labelKey`** as the consumed positive fan `p`. -/
theorem labelKey_posFan_born {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r s : RefState} {f : Frame}
    (pre : Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f s)
    {b tag : Tag} {slot : Nat} {rhs : Net Tag}
    (hPos : f.action.positive = .dupPos)
    (hNeg : f.action.negative = b) (hNotDupNeg : b ≠ .dupNeg)
    (hFan : nativeFan tag = true)
    (hRule : nativeRhs false .dupPos b = some rhs)
    (hLook : rhs.nodes.lookup slot = some tag) :
    labelKey s (r.net.nextId + slot) tag = labelKey r f.positiveId .dupPos := by
  have hSrcR : r.source? = some t := RefState.source_of_steps ct pre
  have hSrcS : s.source? = some t := (refFire_source_eq fire).trans hSrcR
  cases fire with
  | @fire p n a' b' rhs' cut rule =>
    have ha : a' = .dupPos := hPos
    have hb : b' = b := hNeg
    subst a'; subst b'
    have hOff : ¬ (Tag.dupPos = .dupPos ∧ b = .dupNeg) := fun h => hNotDupNeg h.2
    have hRhsEq : rhs' = rhs := by
      have r0 : nativeRhs false .dupPos b = some rhs' := by
        cases hBit : o r p n
        · simpa [hBit] using rule
        · rw [oracle_irrelevant_off_fans .dupPos b hOff]; simpa [hBit] using rule
      exact Option.some.inj (r0.symm.trans hRule)
    subst rhs'
    obtain ⟨trP, trN, hTrP, _, hVtx⟩ := born_vertex ct pre cut rule hLook
    have hPair : (frameOf o r p n .dupPos b).action.pairing = none := by
      simp [frameOf, actionOf, hNotDupNeg]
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

/-- Under ANY reachable `DUP+ × DUP-` commutation (`same = false`), when `n` has a valid `ForkKey`,
    BOTH newborn `.dupPos` fronts `(base + 2)` and `(base + 3)` inherit the **exact same
    `labelKey`** as the consumed positive fan `p`. -/
theorem labelKey_comm_front {A : Placement} {t : Term} (ct : t.Closed)
    {o : Oracle} {k : Nat} {r s : RefState} {f : Frame}
    (pre : Steps (RefStep o) k (refInit A t) r)
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.dupPos, .dupNeg, some false⟩)
    (hNegSome : (labelKey r f.negativeId .dupNeg).isSome = true)
    (j : Bool) :
    labelKey s (r.net.nextId + (2 + j.toNat)) .dupPos = labelKey r f.positiveId .dupPos := by
  have hSrcR : r.source? = some t := RefState.source_of_steps ct pre
  have hSrcS : s.source? = some t := (refFire_source_eq fire).trans hSrcR
  cases fire with
  | @fire p n a' b' rhs' cut rule =>
    have ha : a' = .dupPos := congrArg Action.positive hAct
    have hb : b' = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    have hBit : o r p n = false := by
      have hp := congrArg Action.pairing hAct
      simpa [frameOf, actionOf] using hp
    have hRhs : nativeRhs false .dupPos .dupNeg = some rhs' := by simpa [hBit] using rule
    have hLook : rhs'.nodes.lookup (2 + j.toNat) = some .dupPos := by
      have hPatch : rhs' = (nativeRhs false .dupPos .dupNeg).getD ⟨[], []⟩ := by
        rw [hRhs]; rfl
      rw [hPatch]; cases j <;> decide
    obtain ⟨trP, trN, hTrP, hTrN, hVtx⟩ := born_vertex ct pre cut rule hLook
    unfold labelKey key record at hNegSome ⊢
    rw [hSrcR] at hNegSome
    rw [hSrcS, hSrcR]
    simp only [nativeFan, beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte,
      Option.bind_some] at hNegSome ⊢
    change (Option.map Prod.fst ((CompleteMeetingKeys.vertex t r n .dupNeg).bind fork)).isSome = true at hNegSome
    rw [hTrN] at hNegSome
    simp only [Option.bind_some] at hNegSome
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
      | some fpPair =>
        cases j <;> simp

end KeyEvolution

/-! ### 0.2 `DemandTransparentRead.ReadsRoot ↔ keyedRead` Bridge & Keyed Terminal Normality -/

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
          | dupPos | eraPos | eraNeg =>
            rcases s with _ | _ | _ | s <;> simp [classify] at hit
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
                  have hOF := olderRead_mono (s := fn) hold (by simp [termSize]; omega)
                  have hOA := olderRead_mono (s := arg) hold (by simp [termSize]; omega)
                  rw [ih hFn hnd hOF st, ih hArg hnd hOA st]; rfl
                · simp [classify] at hit
          | lapp =>
            rcases s with _ | _
            · simp only [classify] at hit
              simp only [action, classify, Option.map_some]
              obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
              have hOF := olderRead_mono (s := fn) hold (by simp [termSize]; omega)
              have hOA := olderRead_mono (s := arg) hold (by simp [termSize]; omega)
              rw [ih hFn hnd hOF st, ih hArg hnd hOA st]; rfl
            · simp [classify] at hit

theorem readsRoot_implies_keyedRead {r : RefState} {v : Term}
    (h : DemandTransparentRead.ReadsRoot r.net v) : keyedRead r v := by
  obtain ⟨fuel, hit⟩ := h
  exact ⟨fuel, readAt_to_rawRead (labelKey r) hit List.nodup_nil (fun _ hm => nomatch hm) (fun _ => [])⟩

/-- Executable check: the root component of `g` contains NO `.dupPos` node. -/
def noRootDupPos (g : Net Tag) : Bool :=
  (RootComponentProjection.names g).all fun i => Readback.label g i != some .dupPos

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
              · simp only [action] at hit; simp only [classify]; exact ih ⟨hInRoot, by decide⟩ hit
              · rcases s2 with _ | _
                · simp only [action] at hit; simp only [classify]; exact ih ⟨hInRoot, by decide⟩ hit
                · simp [action, classify] at hit
          | frc | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · simp only [action, classify] at hit ⊢; exact ih ⟨hInRoot, by decide⟩ hit
            · rcases s1 with _ | _
              · simp only [action, classify] at hit ⊢; exact ih ⟨hInRoot, by decide⟩ hit
              · simp [action, classify] at hit
          | lam =>
            rcases s with _ | s1
            · simp only [action, classify, Option.map_some] at hit ⊢
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              rw [ih (e := .port n 2) ⟨hInRoot, by decide⟩ hBody]; rfl
            · rcases s1 with _ | _
              · simp only [action, classify, Option.map_some] at hit ⊢
                cases hp : positions env n with
                | nil => simp [hp] at hit
                | cons i tl =>
                  cases tl with
                  | cons _ _ => simp [hp] at hit
                  | nil =>
                    rw [hp] at hit; dsimp only at hit; cases hit
                    obtain ⟨hlt, hfin⟩ := finIdxOf_of_positions_singleton hp
                    simp [hfin]
              · simp [action, classify] at hit
          | app =>
            rcases s with _ | s1
            · simp [action, classify] at hit
            · rcases s1 with _ | s2
              · simp [action, classify] at hit
              · rcases s2 with _ | _
                · simp only [action, classify, Option.map_some] at hit ⊢
                  obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  rw [ih (e := .port n 0) ⟨hInRoot, by decide⟩ hFn,
                      ih (e := .port n 1) ⟨hInRoot, by decide⟩ hArg]; rfl
                · simp [action, classify] at hit
          | lapp =>
            rcases s with _ | _
            · simp only [action, classify, Option.map_some] at hit ⊢
              obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
              rw [ih (e := .port n 2) ⟨hInRoot, by decide⟩ hFn,
                  ih (e := .port n 1) ⟨hInRoot, by decide⟩ hArg]; rfl
            · simp [action, classify] at hit

theorem keyedRead_to_readsRoot_of_noDupPos {r : RefState} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (hNoPos : noRootDupPos r.net = true)
    (hk : keyedRead r v) : DemandTransparentRead.ReadsRoot r.net v := by
  obtain ⟨fuel, hit⟩ := hk
  exact ⟨fuel, rawRead_to_readAt_of_noDupPos wf (labelKey r) hNoPos rfl hit⟩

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
              · exact Bool.false_ne_true (hColS.symm.trans (c.ports n _ hLive 1))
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
                    exact Bool.false_ne_true (hColS.symm.trans (envHot n (List.mem_of_getElem? hAt)))
              · simp [action, classify] at hit
            | app =>
              rcases s1 with _ | s2
              · simp [action, classify] at hit
              · rcases s2 with _ | _
                · simp only [action, classify] at hit
                  obtain ⟨fn, hFn, _⟩ := Option.bind_eq_some_iff.mp hit
                  exact ih ((c.ports n .app hLive 0).trans ((c.ports n .app hLive 2).symm.trans hColS)) envHot hFn
                · simp [action, classify] at hit
            | dupNeg =>
              rcases s1 with _ | s2
              · simp only [action] at hit
                exact ih ((c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 1).symm.trans hColS)) envHot hit
              · rcases s2 with _ | _
                · simp only [action] at hit
                  exact ih ((c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 2).symm.trans hColS)) envHot hit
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
                exact (raw_cold_impossible keyFn c passive noFrc (c.ports n _ hLive 0) envHot hit).elim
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
          | eraPos | eraNeg => rcases s with _ | _ | _ | _ <;> simp [action, classify] at hit
          | frc => exact (noFrc n hLive).elim
          | nfrcPos | nfrcNeg =>
            rcases s with _ | s1
            · exact (Bool.false_ne_true ((c.ports n _ hLive 0).symm.trans hHotS)).elim
            · rcases s1 with _ | _
              · simp only [action, classify] at hit
                exact (raw_cold_impossible keyFn c passive noFrc (c.ports n _ hLive 0) envHot hit).elim
              · simp [action, classify] at hit
          | lapp =>
            rcases s with _ | _
            · exact (Bool.false_ne_true (((c.ports n .lapp hLive 0).trans (c.allowed n .lapp hLive rfl)).symm.trans hHotS)).elim
            · simp [action, classify] at hit
          | lam =>
            rcases s with _ | s1
            · simp only [action, classify] at hit
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hNode : c.nodePhase n = true := (c.ports n .lam hLive 0).symm.trans hHotS
              have hEnv' : DemandTransparentTerminal.HotEnv c (n :: env) := by
                intro m hm
                rcases List.mem_cons.mp hm with rfl | htl
                · exact (c.ports m .lam hLive 1).trans hNode
                · exact envHot m htl
              simpa [Term.normal] using ih ((c.ports n .lam hLive 2).trans hNode) hEnv' hBody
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
                  have hNotLam := raw_neutral_of_principal keyFn c passive noFrc envHot hFn
                  simp [Term.normal, hNotLam, ih ((c.ports n .app hLive 0).trans hNode) envHot hFn,
                    ih ((c.ports n .app hLive 1).trans hNode) envHot hArg]
                · simp [action, classify] at hit
          | dupNeg =>
            rcases s with _ | s1
            · simp [action, classify] at hit
            · rcases s1 with _ | s2
              · simp only [action] at hit
                exact ih ((c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 1).symm.trans hHotS)) envHot hit
              · rcases s2 with _ | _
                · simp only [action] at hit
                  exact ih ((c.ports n .dupNeg hLive 0).trans ((c.ports n .dupNeg hLive 2).symm.trans hHotS)) envHot hit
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
                | false => exact ih ((c.ports n .dupPos hLive 1).trans hNode) envHot hit
                | true => exact ih ((c.ports n .dupPos hLive 2).trans hNode) envHot hit
            · simp [action, classify] at hit

/-- At ANY reachable whole-net halt `r` (including non-ordinary `.dupPos`-carrying `O3` halts!),
    `keyedRead r v` unconditionally certifies `v.normal = true`. -/
theorem keyedRead_terminal_normal {A : Placement} {t v : Term} {o : Oracle} {k : Nat} {r : RefState}
    (ct : t.Closed) (pre : Steps (RefStep o) k (refInit A t) r)
    (stop : Terminal (RefStep o) r) (hk : keyedRead r v) : v.normal = true := by
  obtain ⟨fuel, hit⟩ := hk
  obtain ⟨phase⟩ := DemandPhase.reachable ct pre
  have hPassive := DemandTransparentTerminal.passive_of_terminal
    (reference_compiled_wellFormed ct pre) ((ref_terminal_iff o r).mp stop)
  exact raw_normal_of_hot (labelKey r) phase hPassive
    (DemandTransparentTerminal.reachable_no_frc pre) phase.pin
    (by simp [DemandTransparentTerminal.HotEnv]) hit

end ReadsKeyedBridge

/-! ### 0.3 Generic Pendant-Plug Wire Engine (`pendant_wire_iff`) -/

section PendantWireEngine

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
    intro e
    unfold FanNativeWires.plugAll
    generalize ps = qs
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.foldl_cons, FanNativeWires.plugSub, FanNativeWires.replace, reduceCtorEq, ↓reduceIte]
      exact ih
  simp only [List.map_map]
  apply List.map_congr_left
  intro ⟨u, v⟩ _
  simp [pOuterWire, FanNativeWires.relink, hPlug]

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

/-- Generic pendant-plug wire characterization for ANY native contraction whose RHS patch consists
    of distinct pendant socket plugs `ps` (covering `List.range (a.aux.length + b.aux.length)`)
    plus internal wires `intern` (no pins). -/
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
    have p2 := p1.append_left (frame.map FanNativeWires.pack)
    simpa only [FanNativeWires.Cong, List.map_append, List.append_assoc] using p2
  have hDeg : ∀ k, FanNativeWires.deg (.socket k) (frame ++ intern.map pOuterWire) ≤ 1 := by
    intro k
    have hAdd : ∀ (us vs : List Link),
        FanNativeWires.deg (.socket k) (us ++ vs) =
          FanNativeWires.deg (.socket k) us + FanNativeWires.deg (.socket k) vs := by
      intro us vs
      induction us with
      | nil => simp [FanNativeWires.deg]
      | cons x xs ih => simp only [List.cons_append, FanNativeWires.deg, ih]; omega
    rw [hAdd, deg_pOuter, Nat.add_zero]
    exact frame_deg_le_one reg cut k
  have hSF := FanNativeWires.simple_fold ps hUniq (frame ++ intern.map pOuterWire) hDeg
  rw [hIds] at hSF
  have hFold := (FanNativeWires.fold_cong hOrder holes).trans hSF
  have hFrameMap : frame.map (FanNativeWires.relink (FanNativeWires.plugAll ps)) =
      (g.wires.filterMap (FanNativeWires.routedEdge rt)).map pOuterWire := by
    simp only [frame, List.map_filterMap]
    have hCon : ∀ {f h : Wire → Option Link} {ws : List Wire},
        (∀ w ∈ ws, f w = h w) → ws.filterMap f = ws.filterMap h := by
      intro f h ws eq
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        simp only [List.filterMap_cons, eq w List.mem_cons_self,
          ih (fun x hx => eq x (List.mem_cons_of_mem _ hx))]
    apply hCon
    intro ⟨e, d⟩ hw
    have he := hRt e (FanNativeWires.end_of_wire (.inl hw))
    have hd := hRt d (FanNativeWires.end_of_wire (.inr hw))
    cases oe : oldEnd p n a.aux.length e <;> cases od : oldEnd p n a.aux.length d <;>
      cases re : rt e <;> cases rd : rt d <;>
      simp_all [both, FanNativeWires.routedEdge, FanNativeWires.relink, pOuterWire]
  rw [List.map_append, map_relink_plugAll_pOuter, hFrameMap, ← List.map_append] at hFold
  let mdl := g.wires.filterMap (FanNativeWires.routedEdge rt) ++ intern
  have hHas : (contract nativeSignature g p n a b rhs).HasWire u v ↔ ((u, v) ∈ mdl ∨ (v, u) ∈ mdl) := by
    unfold Net.HasWire contract
    dsimp only
    rw [← FanNativeWires.remote_mem, ← pOuter_leave mdl, ← FanNativeWires.remote_mem]
    exact (FanNativeWires.remote_cong hFold _).mem_iff
  rw [hHas]
  simp only [mdl, List.mem_append, List.mem_filterMap, FanNativeWires.routedEdge]
  constructor
  · rintro ((⟨⟨e, d⟩, hw, hEq⟩ | hIn) | (⟨⟨e, d⟩, hw, hEq⟩ | hIn))
    · cases he : rt e <;> cases hd : rt d <;> simp [he, hd] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact .inl ⟨e, d, .inl hw, he, hd⟩
    · exact .inr (.inl hIn)
    · cases he : rt e <;> cases hd : rt d <;> simp [he, hd] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact .inl ⟨d, e, .inr hw, hd, he⟩
    · exact .inr (.inr hIn)
  · rintro (⟨e, d, hw, he, hd⟩ | hIn)
    · rcases hw with m | m
      · exact .inl (.inl ⟨(e, d), m, by simp [he, hd]⟩)
      · exact .inr (.inl ⟨(d, e), m, by simp [he, hd]⟩)
    · rcases hIn with m | m
      · exact .inl (.inr m)
      · exact .inr (.inr m)

end PendantWireEngine

/-! ============================================================================
    PART 1 — Keyed-Mode `DUP+ × DUP-` Commutation (`same = false`),
             `DUP+ × APP`, `LAPP × DUP-`, & Keyed Demand/Rotation Steps
    ============================================================================ -/

section KeyedCommAndSpreads

/-! ### 1.1 Keyed-Mode `DUP+ × DUP-` Commutation (`same = false`) -/

private def commPatch : Net Tag := (nativeRhs false .dupPos .dupNeg).getD ⟨[], []⟩

private theorem comm_native_patch : nativeRhs false .dupPos .dupNeg = some commPatch := rfl

private abbrev commOutput (g : Net Tag) (p n : Nat) :=
  contract nativeSignature g p n .dupPos .dupNeg commPatch

private abbrev commRouted (g : Net Tag) (p n : Nat) :=
  route .dupPos p n g.nextId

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

/-- Two fan stacks agree on every key carried by any `.dupPos` node in `g`. -/
private def StackAgree [DecidableEq K] (g : Net Tag) (keyFn : Nat → Tag → K)
    (st₁ st₂ : FanContext.Context K) : Prop :=
  ∀ k, (∃ i, (i, .dupPos) ∈ g.nodes ∧ keyFn i .dupPos = k) → st₁ k = st₂ k

private theorem stackAgree_push [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    {st₁ st₂ : FanContext.Context K} (h : StackAgree g keyFn st₁ st₂) (k : K) (b : Bool) :
    StackAgree g keyFn (FanContext.push k b st₁) (FanContext.push k b st₂) := by
  intro l hl
  by_cases hlk : l = k
  · subst hlk; simp [FanContext.push, h l hl]
  · simp [FanContext.push, hlk, h l hl]

private theorem stackAgree_pop [DecidableEq K] {g : Net Tag} {keyFn : Nat → Tag → K}
    {st₁ st₂ : FanContext.Context K} (h : StackAgree g keyFn st₁ st₂) (k : K) (tl : List Bool) :
    StackAgree g keyFn (fun l => if l = k then tl else st₁ l) (fun l => if l = k then tl else st₂ l) := by
  intro l hl
  by_cases hlk : l = k
  · simp [hlk]
  · simp [hlk, h l hl]

/-- **Core Goal 1 Theorem (`comm_rawRead`)**:
    Keyed-mode `DUP+ × DUP-` commutation (`same = false`) preserves `rawRead` at the **exact same
    fuel** under BOTH `front = true` (`kCopy b = kN`) AND `front = false` (`kCopy b = .copy kP b kN`
    whenever no `.dupPos` in `g` carries `kN`, `kCopy false`, or `kCopy true`) — across arbitrary
    cross-wirings, nesting, and ambient `.dupPos` corridors! -/
theorem comm_rawRead [DecidableEq K]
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
    (fuel : Nat) (env : List Nat) (st₁ st₂ : FanContext.Context K)
    (e z : Endpoint) (v : Term)
    (hAgree : StackAgree g keyFn₁ st₁ st₂)
    (valid : RawSocket g e) (transport : commRouted g p n e = some z)
    (hit : rawRead g keyFn₁ fuel env st₁ e = some v) :
    rawRead (commOutput g p n) keyFn₂ fuel env st₂ z = some v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed
    (contract_wellFormed wf cut (nativeRhs_valid _ _ false _ comm_native_patch))
  induction fuel using Nat.strongRecOn generalizing env st₁ st₂ e z v with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin _ =>
        rw [rawRead_succ] at hit
        simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases hp : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, commRouted, route, Ne.symm cut.1] at transport
          rw [rawRead_succ, rawMove_of_wire reg keyFn₁ w cut.2.1 st₁] at hit
          rcases slot with _ | s1
          · exact (nz rfl).elim
          · rcases s1 with _ | _ | _ <;> simp [action, classify] at hit
        · by_cases hn : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, commRouted, route] at transport
            obtain ⟨c, rfl⟩ := aux_of reg cut.2.2.1 w nz
            have hOld1 : rawMove g keyFn₁ e st₁ =
                (.follow (.port n 0), FanContext.push (keyFn₁ n .dupNeg) c st₁) := by
              rw [rawMove_of_wire reg keyFn₁ w cut.2.2.1 st₁]
              cases c <;> rfl
            rw [rawRead_succ, hOld1] at hit
            dsimp only at hit
            cases k with
            | zero => cases hit
            | succ k1 =>
              have hOld2 := rawMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1
                (FanContext.push (keyFn₁ n .dupNeg) c st₁)
              have hPushNe : FanContext.push (keyFn₁ n .dupNeg) c st₁ (keyFn₁ p .dupPos) =
                  st₁ (keyFn₁ p .dupPos) := by
                simp [FanContext.push, hKeyNe]
              rw [rawRead_succ, hOld2] at hit
              simp only [action, hPushNe] at hit
              cases hStP : st₁ (keyFn₁ p .dupPos) with
              | nil => simp [hStP] at hit
              | cons b tail =>
                simp only [hStP] at hit
                have hSt2P : st₂ (keyFn₁ p .dupPos) = b :: tail :=
                  (hAgree (keyFn₁ p .dupPos) ⟨p, cut.2.1, rfl⟩).symm.trans hStP
                have hNew1Wire := comm_move reg cut w transport (comm_neg_route cut.1 c)
                have hNew1 := rawMove_of_wire after keyFn₂ hNew1Wire (comm_front_node g p n c) st₂
                simp only [action, hKeyFront c, hSt2P] at hNew1
                have hSlot : (if b = true then 2 else 1) = b.toNat + 1 := by cases b <;> rfl
                have hNew2Wire := (comm_grid_wire reg cut b c).symm
                have hNew2 : ∀ st', rawMove (commOutput g p n) keyFn₂
                    (.port (g.nextId + (2 + c.toNat)) (b.toNat + 1)) st' =
                    (.follow (.port (g.nextId + b.toNat) 0),
                     FanContext.push (keyFn₂ (g.nextId + b.toNat) .dupNeg) c st') := by
                  intro st'
                  rw [rawMove_of_wire after keyFn₂ hNew2Wire (comm_copy_node g p n b) st']
                  cases c <;> rfl
                rw [rawRead_succ, hNew1]
                dsimp only
                rw [hSlot, rawRead_succ, hNew2]
                dsimp only
                rw [hSlot] at hit
                have hAgree' : StackAgree g keyFn₁
                    (fun l => if l = keyFn₁ p .dupPos then tail else FanContext.push (keyFn₁ n .dupNeg) c st₁ l)
                    (FanContext.push (keyFn₂ (g.nextId + b.toNat) .dupNeg) c
                      (fun l => if l = keyFn₁ p .dupPos then tail else st₂ l)) := by
                  intro l hl
                  rcases hCopyCompat b with hEqK | hNoDupPos
                  · rw [hEqK]
                    by_cases hlp : l = keyFn₁ p .dupPos
                    · subst l; simp [FanContext.push, hKeyNe]
                    · by_cases hln : l = keyFn₁ n .dupNeg
                      · subst l; simp [FanContext.push, hlp, hAgree _ hl]
                      · simp [FanContext.push, hlp, hln, hAgree _ hl]
                  · obtain ⟨i0, hi0, rfl⟩ := hl
                    have hneN : keyFn₁ i0 .dupPos ≠ keyFn₁ n .dupNeg := (hNoDupPos i0 hi0).1
                    have hneC : keyFn₁ i0 .dupPos ≠ keyFn₂ (g.nextId + b.toNat) .dupNeg := (hNoDupPos i0 hi0).2
                    by_cases hlp : keyFn₁ i0 .dupPos = keyFn₁ p .dupPos
                    · have hneP : keyFn₁ p .dupPos ≠ keyFn₂ (g.nextId + b.toNat) .dupNeg := hlp ▸ hneC
                      simp [FanContext.push, hlp, hneP]
                    · simp [FanContext.push, hlp, hneN, hneC, hAgree _ ⟨i0, hi0, rfl⟩]
                exact ih k1 (by omega) env _ _ (.port p (b.toNat + 1)) (.port (g.nextId + b.toNat) 0) v
                  hAgree' ⟨.dupPos, cut.2.1, by cases b <;> decide⟩ (comm_pos_route b) hit
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hlt : i < g.nextId := g.lt_nextId_of_mem live
            have hOldM := rawMove_of_wire reg keyFn₁ w live st₁
            have hNewW := comm_move reg cut w transport (comm_unchanged hp hn slot)
            have hNewM := rawMove_of_wire after keyFn₂ hNewW (contract_retains_node live hp hn) st₂
            rw [hKeySurv i tag hlt hp hn] at hNewM
            have hChild : ∀ s', s' ≤ tag.aux.length →
                RawSocket g (.port i s') ∧ commRouted g p n (.port i s') = some (.port i s') :=
              fun s' hle => ⟨⟨tag, live, hle⟩, comm_unchanged hp hn s'⟩
            rw [rawRead_succ, hOldM] at hit
            rw [rawRead_succ, hNewM]
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit
            | frc | nfrcPos | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [action, classify] at hit ⊢
                have hc := hChild 1 (by decide)
                exact ih k (Nat.lt_succ_self k) env st₁ st₂ _ _ v hAgree hc.1 hc.2 hit
              · rcases s1 with _ | _
                · simp only [action, classify] at hit ⊢
                  have hc := hChild 0 (by decide)
                  exact ih k (Nat.lt_succ_self k) env st₁ st₂ _ _ v hAgree hc.1 hc.2 hit
                · simp [action, classify] at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [action, classify, Option.map_some] at hit ⊢
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hc := hChild 2 (by decide)
                rw [ih k (Nat.lt_succ_self k) (i :: env) st₁ st₂ _ _ body hAgree hc.1 hc.2 hB]; rfl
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
                    rw [ih k (Nat.lt_succ_self k) env st₁ st₂ _ _ fn hAgree hc0.1 hc0.2 hF,
                        ih k (Nat.lt_succ_self k) env st₁ st₂ _ _ arg hAgree hc1.1 hc1.2 hA]; rfl
                  · simp [action, classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [action, classify, Option.map_some] at hit ⊢
                obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                have hc2 := hChild 2 (by decide)
                have hc1 := hChild 1 (by decide)
                rw [ih k (Nat.lt_succ_self k) env st₁ st₂ _ _ fn hAgree hc2.1 hc2.2 hF,
                    ih k (Nat.lt_succ_self k) env st₁ st₂ _ _ arg hAgree hc1.1 hc1.2 hA]; rfl
              · simp [action, classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · simp [action, classify] at hit
              · rcases s1 with _ | s2
                · simp only [action] at hit ⊢
                  have hc := hChild 0 (by decide)
                  exact ih k (Nat.lt_succ_self k) env _ _ _ _ v
                    (stackAgree_push hAgree (keyFn₁ i .dupNeg) false) hc.1 hc.2 hit
                · rcases s2 with _ | _
                  · simp only [action] at hit ⊢
                    have hc := hChild 0 (by decide)
                    exact ih k (Nat.lt_succ_self k) env _ _ _ _ v
                      (stackAgree_push hAgree (keyFn₁ i .dupNeg) true) hc.1 hc.2 hit
                  · simp [action, classify] at hit
            | dupPos =>
              rcases slot with _ | _
              · simp only [action] at hit ⊢
                have hEqS := hAgree (keyFn₁ i .dupPos) ⟨i, live, rfl⟩
                rw [← hEqS]
                cases hst : st₁ (keyFn₁ i .dupPos) with
                | nil => simp [hst] at hit
                | cons b tl =>
                  simp only [hst] at hit ⊢
                  cases b with
                  | false =>
                    have hc := hChild 1 (by decide)
                    exact ih k (Nat.lt_succ_self k) env _ _ _ _ v
                      (stackAgree_pop hAgree (keyFn₁ i .dupPos) tl) hc.1 hc.2 hit
                  | true =>
                    have hc := hChild 2 (by decide)
                    exact ih k (Nat.lt_succ_self k) env _ _ _ _ v
                      (stackAgree_pop hAgree (keyFn₁ i .dupPos) tl) hc.1 hc.2 hit
              · simp [action, classify] at hit

/-- Executable checker for valid keyed-mode `DUP+ × DUP-` commutation (`same = false`):
    accepts BOTH `front = true` (copy retains inner key) AND `front = false` (copy spawns fresh
    `.copy outer side inner` keys disjoint from all resident `.dupPos` keys). -/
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

/-- **Step-Level Goal 1 Theorem (`step_comm_keyedRead`)**:
    Any reachable `DUP+ × DUP-` commutation (`same = false`) with `isValidFanComm r f = true`
    preserves `keyedRead` at the **exact same fuel**! -/
theorem step_comm_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (commB : isValidFanComm r f = true)
    (input : keyedRead r v) : keyedRead s v := by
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
        have hp := congrArg Action.pairing hAct
        simpa [frameOf, actionOf] using hp
      rw [hBit, comm_native_patch] at rule
      cases rule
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
      exact ⟨fuel, comm_rawRead hWf cut (labelKey r) _ hSurv hKeyNe hFront hCompat
        fuel [] (fun _ => []) (fun _ => []) (.pin 0) (.pin 0) v (fun _ _ => rfl) rfl rfl hit⟩
  · cases commB

/-! ### 1.2 Keyed-Mode `DUP+ × APP` Preservation (Zero Side Conditions!) -/

private def dupAppPatch : Net Tag := (nativeRhs false .dupPos .app).getD ⟨[], []⟩

private theorem dupApp_native_patch (choice : Bool) :
    nativeRhs choice .dupPos .app = some dupAppPatch := by
  cases choice <;> rfl

private abbrev dupAppOutput (g : Net Tag) (p n : Nat) :=
  contract nativeSignature g p n .dupPos .app dupAppPatch

private abbrev dupAppRouted (g : Net Tag) (p n : Nat) :=
  route .dupPos p n g.nextId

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

/-- Keyed-mode `DUP+ × APP` preserves `rawRead` at fuel `3 * fuel` with zero side conditions. -/
theorem dupPos_app_rawRead [DecidableEq K]
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .dupPos .app)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (hKey2 : keyFn₂ (g.nextId + 2) .dupNeg = keyFn₁ p .dupPos)
    (hKey3 : keyFn₂ (g.nextId + 3) .dupPos = keyFn₁ p .dupPos)
    (fuel : Nat) (env : List Nat) (st : FanContext.Context K)
    (e z : Endpoint) (v : Term)
    (valid : RawSocket g e) (transport : dupAppRouted g p n e = some z)
    (hit : rawRead g keyFn₁ fuel env st e = some v) :
    rawRead (dupAppOutput g p n) keyFn₂ (3 * fuel) env st z = some v := by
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
        rw [rawRead_succ] at hit
        simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases hp : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, dupAppRouted, route, Ne.symm cut.1] at transport
          rw [rawRead_succ, rawMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
          rcases slot with _ | s1
          · exact (nz rfl).elim
          · rcases s1 with _ | _ | _ <;> simp [action, classify] at hit
        · by_cases hn : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, dupAppRouted, route] at transport
            obtain ⟨c, rfl⟩ := aux_of reg cut.2.2.1 w nz
            cases c with
            | false =>
              rw [rawRead_succ, rawMove_of_wire reg keyFn₁ w cut.2.2.1 st] at hit
              simp [action, classify] at hit
            | true =>
              rw [rawRead_succ, rawMove_of_wire reg keyFn₁ w cut.2.2.1 st] at hit
              simp only [action, classify] at hit
              obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
              cases k with
              | zero => cases hFn
              | succ k1 =>
                have hFnMove := rawMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1 st
                rw [rawRead_succ, hFnMove] at hFn
                simp only [action] at hFn
                cases hStP : st (keyFn₁ p .dupPos) with
                | nil => simp [hStP] at hFn
                | cons b tail =>
                  simp only [hStP] at hFn
                  have hSlot : (if b = true then 2 else 1) = b.toNat + 1 := by cases b <;> rfl
                  rw [hSlot] at hFn
                  let st' : FanContext.Context K := fun l => if l = keyFn₁ p .dupPos then tail else st l
                  have hPushRestore : FanContext.push (keyFn₁ p .dupPos) b st' = st := by
                    funext l
                    by_cases hlp : l = keyFn₁ p .dupPos
                    · subst hlp; simp [FanContext.push, st', hStP]
                    · simp [FanContext.push, st', hlp]
                  have hNew1W : (dupAppOutput g p n).HasWire z (.port (g.nextId + 3) 0) :=
                    dupApp_move reg cut w transport (comm_neg_route cut.1 true)
                  have hNew1 := rawMove_of_wire after keyFn₂ hNew1W
                    (dupApp_born (i := 3) (t := .dupPos) (by decide)) st
                  simp only [action, hKey3, hStP] at hNew1
                  have hNew2W : (dupAppOutput g p n).HasWire
                      (.port (g.nextId + 3) (b.toNat + 1)) (.port (g.nextId + b.toNat) 2) :=
                    (dupApp_grid_wire reg cut b true).symm
                  have hNew2 : rawMove (dupAppOutput g p n) keyFn₂
                      (.port (g.nextId + 3) (b.toNat + 1)) st' =
                      (.application (.port (g.nextId + b.toNat) 0) (.port (g.nextId + b.toNat) 1), st') := by
                    rw [rawMove_of_wire after keyFn₂ hNew2W
                      (dupApp_born (i := b.toNat) (t := .app) (by cases b <;> decide)) st']
                    rfl
                  have hNewArgW : (dupAppOutput g p n).HasWire
                      (.port (g.nextId + b.toNat) 1) (.port (g.nextId + 2) (b.toNat + 1)) :=
                    dupApp_grid_wire reg cut b false
                  have hNewArgM : rawMove (dupAppOutput g p n) keyFn₂
                      (.port (g.nextId + b.toNat) 1) st' =
                      (.follow (.port (g.nextId + 2) 0), st) := by
                    rw [rawMove_of_wire after keyFn₂ hNewArgW
                      (dupApp_born (i := 2) (t := .dupNeg) (by decide)) st']
                    have hPushEq : FanContext.push (keyFn₂ (g.nextId + 2) .dupNeg) b st' = st := by
                      rw [hKey2]; exact hPushRestore
                    cases b <;> simpa [action] using hPushEq
                  have hArgRt : dupAppRouted g p n (.port n 1) = some (.port (g.nextId + 2) 0) :=
                    comm_neg_route cut.1 false
                  have rFn := ih k1 (by omega) env st' (.port p (b.toNat + 1)) (.port (g.nextId + b.toNat) 0) fn
                    ⟨.dupPos, cut.2.1, by cases b <;> decide⟩ (comm_pos_route b) hFn
                  have rArg := ih (k1 + 1) (by omega) env st (.port n 1) (.port (g.nextId + 2) 0) arg
                    ⟨.app, cut.2.2.1, by decide⟩ hArgRt hArg
                  have hFuel : 3 * (k1 + 1 + 1) = (3 * k1 + 4) + 1 + 1 := by omega
                  rw [hFuel, rawRead_succ, hNew1]
                  dsimp only
                  rw [hSlot]
                  change rawRead (dupAppOutput g p n) keyFn₂ (3 * k1 + 4 + 1) env st' (.port (g.nextId + 3) (b.toNat + 1)) = _
                  rw [rawRead_succ, hNew2]
                  dsimp only
                  rw [rawRead_mono rFn (show 3 * k1 ≤ 3 * k1 + 4 by omega)]
                  simp only [Option.bind_some]
                  have hArgFuel : 3 * k1 + 4 = (3 * (k1 + 1)) + 1 := by omega
                  rw [hArgFuel, rawRead_succ, hNewArgM]
                  dsimp only
                  rw [rArg]; rfl
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hlt : i < g.nextId := g.lt_nextId_of_mem live
            have hNewW := dupApp_move reg cut w transport (comm_unchanged hp hn slot)
            have hChild : ∀ s', s' ≤ tag.aux.length →
                RawSocket g (.port i s') ∧ dupAppRouted g p n (.port i s') = some (.port i s') :=
              fun s' hle => ⟨⟨tag, live, hle⟩, comm_unchanged hp hn s'⟩
            have hFuel : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
            rw [hFuel]
            have hOldM := rawMove_of_wire reg keyFn₁ w live st
            have hNewM := rawMove_of_wire after keyFn₂ hNewW (contract_retains_node live hp hn) st
            rw [hKeySurv i tag hlt hp hn] at hNewM
            rw [rawRead_succ, hOldM] at hit
            rw [rawRead_succ, hNewM]
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit
            | frc | nfrcPos | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [action, classify] at hit ⊢
                have hc := hChild 1 (by decide)
                exact rawRead_mono (ih k (Nat.lt_succ_self k) env st _ _ v hc.1 hc.2 hit) (by omega)
              · rcases s1 with _ | _
                · simp only [action, classify] at hit ⊢
                  have hc := hChild 0 (by decide)
                  exact rawRead_mono (ih k (Nat.lt_succ_self k) env st _ _ v hc.1 hc.2 hit) (by omega)
                · simp [action, classify] at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [action, classify, Option.map_some] at hit ⊢
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hc := hChild 2 (by decide)
                rw [rawRead_mono (m := 3 * k + 2) (ih k (Nat.lt_succ_self k) (i :: env) st _ _ body hc.1 hc.2 hB) (by omega)]; rfl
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
                    rw [rawRead_mono (m := 3 * k + 2) (ih k (Nat.lt_succ_self k) env st _ _ fn hc0.1 hc0.2 hF) (by omega),
                        rawRead_mono (m := 3 * k + 2) (ih k (Nat.lt_succ_self k) env st _ _ arg hc1.1 hc1.2 hA) (by omega)]; rfl
                  · simp [action, classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [action, classify, Option.map_some] at hit ⊢
                obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                have hc2 := hChild 2 (by decide)
                have hc1 := hChild 1 (by decide)
                rw [rawRead_mono (m := 3 * k + 2) (ih k (Nat.lt_succ_self k) env st _ _ fn hc2.1 hc2.2 hF) (by omega),
                    rawRead_mono (m := 3 * k + 2) (ih k (Nat.lt_succ_self k) env st _ _ arg hc1.1 hc1.2 hA) (by omega)]; rfl
              · simp [action, classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · simp [action, classify] at hit
              · rcases s1 with _ | s2
                · simp only [action] at hit ⊢
                  have hc := hChild 0 (by decide)
                  exact rawRead_mono (ih k (Nat.lt_succ_self k) env _ _ _ v hc.1 hc.2 hit) (by omega)
                · rcases s2 with _ | _
                  · simp only [action] at hit ⊢
                    have hc := hChild 0 (by decide)
                    exact rawRead_mono (ih k (Nat.lt_succ_self k) env _ _ _ v hc.1 hc.2 hit) (by omega)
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
                    exact rawRead_mono (ih k (Nat.lt_succ_self k) env _ _ _ v hc.1 hc.2 hit) (by omega)
                  | true =>
                    have hc := hChild 2 (by decide)
                    exact rawRead_mono (ih k (Nat.lt_succ_self k) env _ _ _ v hc.1 hc.2 hit) (by omega)
              · simp [action, classify] at hit

theorem step_dupPos_app_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.dupPos, .app, none⟩)
    (input : keyedRead r v) : keyedRead s v := by
  have hWf := reference_compiled_wellFormed ct pre
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupNeg = labelKey r f.positiveId .dupPos :=
    labelKey_posFan_born ct pre fire (b := .app) (rhs := dupAppPatch)
      (congrArg Action.positive hAct) (congrArg Action.negative hAct)
      (by decide) rfl (dupApp_native_patch false) (by decide)
  have hK3 : labelKey s (r.net.nextId + 3) .dupPos = labelKey r f.positiveId .dupPos :=
    labelKey_posFan_born ct pre fire (b := .app) (rhs := dupAppPatch)
      (congrArg Action.positive hAct) (congrArg Action.negative hAct)
      (by decide) rfl (dupApp_native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .dupPos := congrArg Action.positive hAct
    have hb : b = .app := congrArg Action.negative hAct
    subst ha; subst hb
    rw [dupApp_native_patch] at rule
    cases rule
    obtain ⟨fuel, hit⟩ := input
    exact ⟨3 * fuel, dupPos_app_rawRead hWf cut (labelKey r) _ hSurv hK2 hK3
      fuel [] (fun _ => []) (.pin 0) (.pin 0) v rfl rfl hit⟩

/-! ### 1.3 Reusable Surviving-Node Step Lemma -/

private theorem rawRead_surviving_step [DecidableEq K]
    {g h : Net Tag} (reg : Regular g) (after : Regular h)
    {keyFn₁ keyFn₂ : Nat → Tag → K}
    {k k' : Nat} {env₁ env₂ : List Nat} {st₁ st₂ : FanContext.Context K}
    {e z : Endpoint} {i slot : Nat} {tag : Tag} {v : Term}
    (w : g.HasWire e (.port i slot)) (live : (i, tag) ∈ g.nodes)
    (w' : h.HasWire z (.port i slot)) (live' : (i, tag) ∈ h.nodes)
    (hKey : keyFn₂ i tag = keyFn₁ i tag)
    (hEnv : positions env₂ i = positions env₁ i)
    (hStPos : tag = .dupPos → st₂ (keyFn₁ i .dupPos) = st₁ (keyFn₁ i .dupPos))
    (hit : rawRead g keyFn₁ (k + 1) env₁ st₁ e = some v)
    (hLam : tag = .lam → slot = 0 → ∀ body,
      rawRead g keyFn₁ k (i :: env₁) st₁ (.port i 2) = some body →
      rawRead h keyFn₂ k' (i :: env₂) st₂ (.port i 2) = some body)
    (hApp : tag = .app → slot = 2 → ∀ fn arg,
      rawRead g keyFn₁ k env₁ st₁ (.port i 0) = some fn →
      rawRead g keyFn₁ k env₁ st₁ (.port i 1) = some arg →
      rawRead h keyFn₂ k' env₂ st₂ (.port i 0) = some fn ∧
      rawRead h keyFn₂ k' env₂ st₂ (.port i 1) = some arg)
    (hLapp : tag = .lapp → slot = 0 → ∀ fn arg,
      rawRead g keyFn₁ k env₁ st₁ (.port i 2) = some fn →
      rawRead g keyFn₁ k env₁ st₁ (.port i 1) = some arg →
      rawRead h keyFn₂ k' env₂ st₂ (.port i 2) = some fn ∧
      rawRead h keyFn₂ k' env₂ st₂ (.port i 1) = some arg)
    (hUnary : (tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) → ∀ s',
      ((slot = 0 ∧ s' = 1) ∨ (slot = 1 ∧ s' = 0)) →
      rawRead g keyFn₁ k env₁ st₁ (.port i s') = some v →
      rawRead h keyFn₂ k' env₂ st₂ (.port i s') = some v)
    (hDupNeg : tag = .dupNeg → ∀ b : Bool,
      rawRead g keyFn₁ k env₁ (FanContext.push (keyFn₁ i .dupNeg) b st₁) (.port i 0) = some v →
      rawRead h keyFn₂ k' env₂ (FanContext.push (keyFn₁ i .dupNeg) b st₂) (.port i 0) = some v)
    (hDupPos : tag = .dupPos → slot = 0 → ∀ b tail,
      st₁ (keyFn₁ i .dupPos) = b :: tail →
      rawRead g keyFn₁ k env₁ (fun l => if l = keyFn₁ i .dupPos then tail else st₁ l) (.port i (if b then 2 else 1)) = some v →
      rawRead h keyFn₂ k' env₂ (fun l => if l = keyFn₁ i .dupPos then tail else st₂ l) (.port i (if b then 2 else 1)) = some v) :
    rawRead h keyFn₂ (k' + 1) env₂ st₂ z = some v := by
  have hOldM := rawMove_of_wire reg keyFn₁ w live st₁
  have hNewM := rawMove_of_wire after keyFn₂ w' live' st₂
  rw [hKey] at hNewM
  rw [rawRead_succ, hOldM] at hit
  rw [rawRead_succ, hNewM]
  cases tag with
  | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit
  | frc =>
    rcases slot with _ | s1
    · simp only [action, classify] at hit ⊢; exact hUnary (.inl rfl) 1 (.inl ⟨rfl, rfl⟩) hit
    · rcases s1 with _ | _
      · simp only [action, classify] at hit ⊢; exact hUnary (.inl rfl) 0 (.inr ⟨rfl, rfl⟩) hit
      · simp [action, classify] at hit
  | nfrcPos =>
    rcases slot with _ | s1
    · simp only [action, classify] at hit ⊢; exact hUnary (.inr (.inl rfl)) 1 (.inl ⟨rfl, rfl⟩) hit
    · rcases s1 with _ | _
      · simp only [action, classify] at hit ⊢; exact hUnary (.inr (.inl rfl)) 0 (.inr ⟨rfl, rfl⟩) hit
      · simp [action, classify] at hit
  | nfrcNeg =>
    rcases slot with _ | s1
    · simp only [action, classify] at hit ⊢; exact hUnary (.inr (.inr rfl)) 1 (.inl ⟨rfl, rfl⟩) hit
    · rcases s1 with _ | _
      · simp only [action, classify] at hit ⊢; exact hUnary (.inr (.inr rfl)) 0 (.inr ⟨rfl, rfl⟩) hit
      · simp [action, classify] at hit
  | lam =>
    rcases slot with _ | s1
    · simp only [action, classify, Option.map_some] at hit ⊢
      obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
      rw [hLam rfl rfl body hB]; rfl
    · rcases s1 with _ | _
      · simp only [action, classify, Option.map_some] at hit ⊢; rw [hEnv]; exact hit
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
          obtain ⟨rF, rA⟩ := hApp rfl rfl fn arg hF hA
          rw [rF, rA]; rfl
        · simp [action, classify] at hit
  | lapp =>
    rcases slot with _ | _
    · simp only [action, classify, Option.map_some] at hit ⊢
      obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
      obtain ⟨rF, rA⟩ := hLapp rfl rfl fn arg hF hA
      rw [rF, rA]; rfl
    · simp [action, classify] at hit
  | dupNeg =>
    rcases slot with _ | s1
    · simp [action, classify] at hit
    · rcases s1 with _ | s2
      · simp only [action] at hit ⊢; exact hDupNeg rfl false hit
      · rcases s2 with _ | _
        · simp only [action] at hit ⊢; exact hDupNeg rfl true hit
        · simp [action, classify] at hit
  | dupPos =>
    rcases slot with _ | _
    · simp only [action] at hit ⊢
      rw [hStPos rfl]
      cases hst : st₁ (keyFn₁ i .dupPos) with
      | nil => simp [hst] at hit
      | cons b tl =>
        simp only [hst] at hit ⊢
        exact hDupPos rfl rfl b tl hst hit
    · simp [action, classify] at hit

/-! ### 1.4 Keyed-Mode `LAPP × DUP-` Preservation (Zero Side Conditions!) -/

theorem lapp_dupNeg_rawRead [DecidableEq K]
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .lapp .dupNeg)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (hKey2 : keyFn₂ (g.nextId + 2) .dupNeg = keyFn₁ n .dupNeg)
    (hKey3 : keyFn₂ (g.nextId + 3) .dupNeg = keyFn₁ n .dupNeg)
    (fuel : Nat) (env : List Nat) (st : FanContext.Context K)
    (e z : Endpoint) (v : Term)
    (valid : RawSocket g e) (transport : FrozenCopyRead.routed g p n e = some z)
    (hit : rawRead g keyFn₁ fuel env st e = some v) :
    rawRead (FrozenCopyRead.output g p n) keyFn₂ fuel env st z = some v := by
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
    (FrozenCopyRead.wires reg cut _ _).mpr (.inr ⟨b.toNat, j.toNat, by cases b <;> decide, by cases j <;> decide, .inl ⟨rfl, rfl⟩⟩)
  induction fuel using Nat.strongRecOn generalizing env st e z v with
  | ind fuel ih =>
    cases fuel with
    | zero => cases hit
    | succ k =>
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin _ => rw [rawRead_succ] at hit; simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases hp : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl
            have eq := other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, FrozenCopyRead.routed, route, Ne.symm cut.1] at transport
          rw [rawRead_succ, rawMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
          rcases slot with _ | s1
          · exact (nz rfl).elim
          · rcases s1 with _ | _ | _ <;> simp [action, classify] at hit
        · by_cases hn : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, FrozenCopyRead.routed, route] at transport
            obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
            have hOld1 : rawMove g keyFn₁ e st =
                (.follow (.port n 0), FanContext.push (keyFn₁ n .dupNeg) b st) := by
              rw [rawMove_of_wire reg keyFn₁ w cut.2.2.1 st]; cases b <;> rfl
            rw [rawRead_succ, hOld1] at hit
            dsimp only at hit
            cases k with
            | zero => cases hit
            | succ k1 =>
              have hOld2 : rawMove g keyFn₁ (.port n 0) (FanContext.push (keyFn₁ n .dupNeg) b st) =
                  (.application (.port p 2) (.port p 1), FanContext.push (keyFn₁ n .dupNeg) b st) := by
                rw [rawMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1]; rfl
              rw [rawRead_succ, hOld2] at hit
              dsimp only at hit
              obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
              have hArmRt : FrozenCopyRead.routed g p n (.port n (b.toNat + 1)) =
                  some (.port (g.nextId + b.toNat) 0) := by
                cases b <;> simp [FrozenCopyRead.routed, route, Ne.symm cut.1]
              have hNew1 : rawMove (FrozenCopyRead.output g p n) keyFn₂ z st =
                  (.application (.port (g.nextId + b.toNat) 2) (.port (g.nextId + b.toNat) 1), st) := by
                rw [rawMove_of_wire after keyFn₂ (hMove w transport hArmRt)
                  (hBorn (j := b.toNat) (t := .lapp) (by cases b <;> decide))]; rfl
              have hFnW : (FrozenCopyRead.output g p n).HasWire
                  (.port (g.nextId + b.toNat) 2) (.port (g.nextId + 3) (b.toNat + 1)) := hGrid b true
              have hFnM : rawMove (FrozenCopyRead.output g p n) keyFn₂ (.port (g.nextId + b.toNat) 2) st =
                  (.follow (.port (g.nextId + 3) 0), FanContext.push (keyFn₁ n .dupNeg) b st) := by
                rw [rawMove_of_wire after keyFn₂ hFnW (hBorn (j := 3) (t := .dupNeg) (by decide)), hKey3]
                cases b <;> rfl
              have hArgW : (FrozenCopyRead.output g p n).HasWire
                  (.port (g.nextId + b.toNat) 1) (.port (g.nextId + 2) (b.toNat + 1)) := hGrid b false
              have hArgM : rawMove (FrozenCopyRead.output g p n) keyFn₂ (.port (g.nextId + b.toNat) 1) st =
                  (.follow (.port (g.nextId + 2) 0), FanContext.push (keyFn₁ n .dupNeg) b st) := by
                rw [rawMove_of_wire after keyFn₂ hArgW (hBorn (j := 2) (t := .dupNeg) (by decide)), hKey2]
                cases b <;> rfl
              have rFn := ih k1 (by omega) env _ (.port p 2) (.port (g.nextId + 3) 0) fn
                ⟨.lapp, cut.2.1, by decide⟩ (by simp [FrozenCopyRead.routed, route]) hFn
              have rArg := ih k1 (by omega) env _ (.port p 1) (.port (g.nextId + 2) 0) arg
                ⟨.lapp, cut.2.1, by decide⟩ (by simp [FrozenCopyRead.routed, route]) hArg
              rw [rawRead_succ, hNew1]
              dsimp only
              rw [rawRead_succ, hFnM]
              dsimp only
              rw [rFn]
              simp only [Option.bind_some]
              rw [rawRead_succ, hArgM]
              dsimp only
              rw [rArg]; rfl
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hlt : i < g.nextId := g.lt_nextId_of_mem live
            have hUnch : ∀ s', FrozenCopyRead.routed g p n (.port i s') = some (.port i s') :=
              fun s' => by simp [FrozenCopyRead.routed, route, hp, hn]
            exact rawRead_surviving_step reg after w live
              (hMove w transport (hUnch slot)) (contract_retains_node live hp hn)
              (hKeySurv i tag hlt hp hn) rfl (fun _ => rfl) hit
              (fun hT _ body hB => ih k (Nat.lt_succ_self k) (i :: env) st (.port i 2) (.port i 2) body
                ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hB)
              (fun hT _ fn arg hF hA =>
                ⟨ih k (Nat.lt_succ_self k) env st (.port i 0) (.port i 0) fn ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hF,
                 ih k (Nat.lt_succ_self k) env st (.port i 1) (.port i 1) arg ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA⟩)
              (fun hT _ fn arg hF hA =>
                ⟨ih k (Nat.lt_succ_self k) env st (.port i 2) (.port i 2) fn ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hF,
                 ih k (Nat.lt_succ_self k) env st (.port i 1) (.port i 1) arg ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA⟩)
              (fun hT s' hs' hU => ih k (Nat.lt_succ_self k) env st (.port i s') (.port i s') v
                ⟨tag, live, by rcases hT with rfl | rfl | rfl <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩ (hUnch s') hU)
              (fun hT b hD => ih k (Nat.lt_succ_self k) env _ (.port i 0) (.port i 0) v
                ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hD)
              (fun hT _ b tl _ hD => ih k (Nat.lt_succ_self k) env _
                (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) v
                ⟨tag, live, by subst hT; cases b <;> decide⟩ (hUnch _) hD)

theorem step_lapp_dupNeg_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.lapp, .dupNeg, none⟩)
    (input : keyedRead r v) : keyedRead s v := by
  have hWf := reference_compiled_wellFormed ct pre
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (a := .lapp) (rhs := FrozenCopyRead.patch)
      (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (FrozenCopyRead.native_patch false) (by decide)
  have hK3 : labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (a := .lapp) (rhs := FrozenCopyRead.patch)
      (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl (FrozenCopyRead.native_patch false) (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lapp := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [FrozenCopyRead.native_patch] at rule
    cases rule
    obtain ⟨fuel, hit⟩ := input
    exact ⟨fuel, lapp_dupNeg_rawRead hWf cut (labelKey r) _ hSurv hK2 hK3
      fuel [] (fun _ => []) (.pin 0) (.pin 0) v rfl rfl hit⟩

/-! ### 1.5 Keyed-Mode Demand & Frozen-Application Rotation Preservation -/

private def nfrcAnnPatch : Net Tag := ⟨[], [(.pin 0, .pin 1)]⟩
private theorem nfrcAnn_native_patch (choice : Bool) :
    nativeRhs choice .nfrcPos .nfrcNeg = some nfrcAnnPatch := by cases choice <;> rfl
private theorem nfrcAnn_typed : ValidRHS nativeSignature .nfrcPos .nfrcNeg nfrcAnnPatch :=
  nativeRhs_valid .nfrcPos .nfrcNeg false nfrcAnnPatch (nfrcAnn_native_patch false)

private theorem nfrcAnn_splice {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .nfrcPos .nfrcNeg)
    {u v : Endpoint} (hu : u.away p n) (hv : v.away p n)
    (w1 : g.HasWire u (.port p 1)) (w2 : g.HasWire (.port n 1) v) :
    (contract nativeSignature g p n .nfrcPos .nfrcNeg nfrcAnnPatch).HasWire u v := by
  have reg := Regular.of_wellFormed wf
  have hne : u ≠ v := by
    rintro rfl
    have eq := other_unique reg w1 w2.symm
    exact cut.1 (Endpoint.port.inj eq).1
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

/-- Keyed-mode `NFRC+ × NFRC-` annihilation preserves `keyedRead` at the **exact same fuel**. -/
theorem step_nfrc_ann_keyedRead {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.nfrcPos, .nfrcNeg, none⟩)
    (input : keyedRead r v) : keyedRead s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .nfrcPos := congrArg Action.positive hAct
    have hb : b = .nfrcNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [nfrcAnn_native_patch] at rule
    cases rule
    let outG := contract nativeSignature r.net p n .nfrcPos .nfrcNeg nfrcAnnPatch
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .nfrcPos .nfrcNeg :: r.past⟩
    have hRetain : ∀ {u w : Endpoint}, r.net.HasWire u w → u.away p n → w.away p n → outG.HasWire u w :=
      fun hw hu hw' => hw.elim (fun m => .inl (contract_retains_wire m hu hw'))
                               (fun m => .inr (contract_retains_wire m hw' hu))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List Nat) (st : FanContext.Context (Option ForkKey))
        (e : Endpoint) (u : Term),
        RawSocket r.net e → e.away p n →
        rawRead r.net kf1 k env st e = some u → rawRead outG kf2 k env st e = some u from
      hGen fuel [] (fun _ => []) (.pin 0) v rfl trivial hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e u valid he hit
      have followTarget : ∀ {k' : Nat} {eOld target : Endpoint} {env' : List Nat}
          {st' : FanContext.Context (Option ForkKey)} {u' : Term},
          k' < k → r.net.HasWire eOld target → target.away p n → outG.HasWire e target →
          rawRead r.net kf1 (k' + 1) env' st' eOld = some u' →
          rawRead outG kf2 (k' + 1) env' st' e = some u' := by
        intro k' eOld target env' st' u' hltF wOld htAway wNew hitOld
        cases target with
        | pin _ => rw [rawRead_succ] at hitOld; simp [rawMove, ReadbackSockets.mate_of_wire reg wOld] at hitOld
        | port i slot =>
          obtain ⟨hp, hn⟩ := htAway
          obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire wOld.symm)
          have hltI : i < r.net.nextId := r.net.lt_nextId_of_mem live
          exact rawRead_surviving_step reg after wOld live wNew (contract_retains_node live hp hn)
            (hSurv i tag hltI hp hn) rfl (fun _ => rfl) hitOld
            (fun hT _ body hB => ih k' hltF (i :: env') st' (.port i 2) body ⟨tag, live, by subst hT; decide⟩ ⟨hp, hn⟩ hB)
            (fun hT _ fn arg hF hA =>
              ⟨ih k' hltF env' st' (.port i 0) fn ⟨tag, live, by subst hT; decide⟩ ⟨hp, hn⟩ hF,
               ih k' hltF env' st' (.port i 1) arg ⟨tag, live, by subst hT; decide⟩ ⟨hp, hn⟩ hA⟩)
            (fun hT _ fn arg hF hA =>
              ⟨ih k' hltF env' st' (.port i 2) fn ⟨tag, live, by subst hT; decide⟩ ⟨hp, hn⟩ hF,
               ih k' hltF env' st' (.port i 1) arg ⟨tag, live, by subst hT; decide⟩ ⟨hp, hn⟩ hA⟩)
            (fun hT s' hs' hU => ih k' hltF env' st' (.port i s') u'
              ⟨tag, live, by rcases hT with rfl | rfl | rfl <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩ ⟨hp, hn⟩ hU)
            (fun hT b hD => ih k' hltF env' _ (.port i 0) u' ⟨tag, live, by subst hT; decide⟩ ⟨hp, hn⟩ hD)
            (fun hT _ b tl _ hD => ih k' hltF env' _ (.port i (if b then 2 else 1)) u'
              ⟨tag, live, by subst hT; cases b <;> decide⟩ ⟨hp, hn⟩ hD)
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawRead_succ] at hit; simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl
              have eq := other_unique reg w.symm cut.2.2.2.2.2
              rw [eq] at he; exact he.2 rfl
            have hs1 : slot = 1 := aux_unary reg cut.2.1 w rfl nz
            subst hs1
            have hM1 : rawMove r.net kf1 e st = (.follow (.port p 0), st) := by
              rw [rawMove_of_wire reg kf1 w cut.2.1 st]; rfl
            have hM2 : rawMove r.net kf1 (.port p 0) st = (.follow (.port n 1), st) := by
              rw [rawMove_of_wire reg kf1 cut.2.2.2.2.2 cut.2.2.1 st]; rfl
            rw [rawRead_succ, hM1] at hit; dsimp only at hit
            cases k0 with
            | zero => cases hit
            | succ k1 =>
              rw [rawRead_succ, hM2] at hit; dsimp only at hit
              cases k1 with
              | zero => cases hit
              | succ k2 =>
                obtain ⟨t1, w1⟩ := RootComponentProjection.connected wf
                  (show RawSocket r.net (.port n 1) from ⟨.nfrcNeg, cut.2.2.1, by decide⟩)
                by_cases ht1 : t1.away p n
                · exact rawRead_mono (followTarget (by omega) w1 ht1 (nfrcAnn_splice wf cut he ht1 w w1) hit) (by omega)
                · cases t1 with
                  | pin _ => exact (ht1 trivial).elim
                  | port i1 s1 =>
                    by_cases hi1p : i1 = p
                    · subst i1
                      have nz1 : s1 ≠ 0 := by
                        rintro rfl; have eq := other_unique reg w1.symm cut.2.2.2.2.2
                        cases eq
                      have hs1' : s1 = 1 := aux_unary reg cut.2.1 w1 rfl nz1
                      subst hs1'
                      have eq := other_unique reg w.symm w1.symm
                      rw [eq] at he; exact (he.2 rfl).elim
                    · have hi1n : i1 = n := by
                        by_cases hne : i1 = n; exact hne; exact (ht1 ⟨hi1p, hne⟩).elim
                      subst i1
                      have nz1 : s1 ≠ 0 := by
                        rintro rfl; have eq := other_unique reg w1.symm cut.2.2.2.2.2.symm
                        exact cut.1 (Endpoint.port.inj eq).1.symm
                      have hs1' : s1 = 1 := aux_unary reg cut.2.2.1 w1 rfl nz1
                      subst hs1'
                      exact (no_self_loop reg w1).elim
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl
                have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                rw [eq] at he; exact he.1 rfl
              have hs1 : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz
              subst hs1
              have hM1 : rawMove r.net kf1 e st = (.follow (.port n 0), st) := by
                rw [rawMove_of_wire reg kf1 w cut.2.2.1 st]; rfl
              have hM2 : rawMove r.net kf1 (.port n 0) st = (.follow (.port p 1), st) := by
                rw [rawMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st]; rfl
              rw [rawRead_succ, hM1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawRead_succ, hM2] at hit; dsimp only at hit
                cases k1 with
                | zero => cases hit
                | succ k2 =>
                  obtain ⟨t1, w1⟩ := RootComponentProjection.connected wf
                    (show RawSocket r.net (.port p 1) from ⟨.nfrcPos, cut.2.1, by decide⟩)
                  by_cases ht1 : t1.away p n
                  · exact rawRead_mono (followTarget (by omega) w1 ht1 (nfrcAnn_splice wf cut ht1 he w1.symm w.symm).symm hit) (by omega)
                  · cases t1 with
                    | pin _ => exact (ht1 trivial).elim
                    | port i1 s1 =>
                      by_cases hi1p : i1 = p
                      · subst i1
                        have nz1 : s1 ≠ 0 := by
                          rintro rfl; have eq := other_unique reg w1.symm cut.2.2.2.2.2
                          exact cut.1 (Endpoint.port.inj eq).1
                        have hs1' : s1 = 1 := aux_unary reg cut.2.1 w1 rfl nz1
                        subst hs1'
                        exact (no_self_loop reg w1).elim
                      · have hi1n : i1 = n := by
                          by_cases hne : i1 = n; exact hne; exact (ht1 ⟨hi1p, hne⟩).elim
                        subst i1
                        have nz1 : s1 ≠ 0 := by
                          rintro rfl; have eq := other_unique reg w1.symm cut.2.2.2.2.2.symm
                          cases eq
                        have hs1' : s1 = 1 := aux_unary reg cut.2.2.1 w1 rfl nz1
                        subst hs1'
                        have eq := other_unique reg w.symm w1.symm
                        rw [eq] at he; exact (he.1 rfl).elim
            · exact followTarget (Nat.lt_succ_self k0) w ⟨hp, hn⟩ (hRetain w he ⟨hp, hn⟩) hit

/-- Helper to evaluate `plugAll` on a socket in 3-plug / 2-plug / 4-plug pendant rules. -/
private theorem plugAll_mem_of_nodup {ps : List FanNativeWires.Plug} {k : Nat} {t : Endpoint}
    (hnd : (ps.map Prod.fst).Nodup) (hmem : (k, t) ∈ ps) :
    FanNativeWires.plugAll ps (.socket k) = .outer t := by
  induction ps with
  | nil => cases hmem
  | cons p ps ih =>
    obtain ⟨hNotIn, hTail⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [FanNativeWires.plugAll, List.foldl_cons, FanNativeWires.plugSub,
        FanNativeWires.replace, ↓reduceIte]
      generalize ps = qs
      induction qs with
      | nil => rfl
      | cons q qs ih2 =>
        simp only [List.foldl_cons, reduceCtorEq, ↓reduceIte]
        exact ih2
    · have hne : k ≠ p.1 := fun eq => hNotIn (eq ▸ List.mem_map_of_mem (f := Prod.fst) htl)
      simp only [FanNativeWires.plugAll, List.foldl_cons, FanNativeWires.plugSub,
        FanNativeWires.replace, ContractWire.Joint.socket.injEq, hne, ↓reduceIte]
      exact ih hTail htl

private theorem plugAll_outer (ps : List FanNativeWires.Plug) (e : Endpoint) :
    FanNativeWires.plugAll ps (.outer e) = .outer e := by
  unfold FanNativeWires.plugAll
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, FanNativeWires.plugSub, FanNativeWires.replace, reduceCtorEq, ↓reduceIte]
    exact ih

/-- Keyed-mode `LAM × NFRC-` preserves `keyedRead` at fuel `2 * fuel` unconditionally! -/
theorem step_lam_nfrc_keyedRead {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.lam, .nfrcNeg, none⟩)
    (input : keyedRead r v) : keyedRead s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .nfrcNeg := congrArg Action.negative hAct
    subst ha; subst hb
    have hPatch : nativeRhs false .lam .nfrcNeg = some ((nativeRhs false .lam .nfrcNeg).getD ⟨[], []⟩) := rfl
    have hRhsEq : rhs = (nativeRhs false .lam .nfrcNeg).getD ⟨[], []⟩ := by
      have r0 : nativeRhs false .lam .nfrcNeg = some rhs := by
        cases hBit : o r p n <;> simpa [hBit, oracle_irrelevant_off_fans .lam .nfrcNeg (by decide)] using rule
      exact Option.some.inj (r0.symm.trans hPatch)
    subst rhs
    let base := r.net.nextId
    let outG := contract nativeSignature r.net p n .lam .nfrcNeg ((nativeRhs false .lam .nfrcNeg).getD ⟨[], []⟩)
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .lam .nfrcNeg :: r.past⟩
    let ps : List FanNativeWires.Plug :=
      [(0, .port (base + 1) 0), (1, .port (base + 2) 0), (2, .port (base + 0) 0)]
    let intern : List Wire :=
      [(.port (base + 0) 1, .port (base + 1) 1), (.port (base + 0) 2, .port (base + 2) 1)]
    let rt : Endpoint → Option Endpoint
      | .pin k => some (.pin k)
      | .port i s =>
        if i = p then if s = 1 then some (.port (base + 1) 0) else if s = 2 then some (.port (base + 2) 0) else none
        else if i = n then if s = 1 then some (.port (base + 0) 0) else none
        else some (.port i s)
    have hWires : ∀ u w, outG.HasWire u w ↔
        (∃ e d, r.net.HasWire e d ∧ rt e = some u ∧ rt d = some w) ∨ ((u, w) ∈ intern ∨ (w, u) ∈ intern) := by
      apply pendant_wire_iff reg cut ps intern rfl
      · apply List.Perm.map FanNativeWires.pack
        change ([(.socket 2, .outer (.port (base + 0) 0)), (.socket 0, .outer (.port (base + 1) 0)),
          (.socket 1, .outer (.port (base + 2) 0)), (.outer (.port (base + 0) 1), .outer (.port (base + 1) 1)),
          (.outer (.port (base + 0) 2), .outer (.port (base + 2) 1))] : List ContractWire.Link).Perm
          [(.socket 0, .outer (.port (base + 1) 0)), (.socket 1, .outer (.port (base + 2) 0)),
           (.socket 2, .outer (.port (base + 0) 0)), (.outer (.port (base + 0) 1), .outer (.port (base + 1) 1)),
           (.outer (.port (base + 0) 2), .outer (.port (base + 2) 1))]
        exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      · intro e mem
        have hNod : (ps.map Prod.fst).Nodup := by simp [ps]
        cases e with
        | pin k => rfl
        | port i s =>
          by_cases ip : i = p
          · subst i
            have hW : ∃ d, r.net.HasWire (.port p s) d := by
              obtain ⟨⟨u, w⟩, mw, hmem⟩ := List.mem_flatMap.mp mem
              rcases List.mem_cons.mp hmem with rfl | h2
              · exact ⟨w, .inl mw⟩
              · obtain rfl := List.mem_singleton.mp h2; exact ⟨u, .inr mw⟩
            obtain ⟨d, edge⟩ := hW
            have hle : s ≤ 2 := FanNativeWires.slot_of_wire reg cut.2.1 edge
            have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
            rcases hcases with rfl | rfl | rfl
            · simp [ContractWire.oldEnd, rt]
            · simp [ContractWire.oldEnd, rt, plugAll_mem_of_nodup hNod (k := 0) (t := .port (base + 1) 0) (by simp [ps])]
            · simp [ContractWire.oldEnd, rt, plugAll_mem_of_nodup hNod (k := 1) (t := .port (base + 2) 0) (by simp [ps])]
          · by_cases ineg : i = n
            · subst i
              have hW : ∃ d, r.net.HasWire (.port n s) d := by
                obtain ⟨⟨u, w⟩, mw, hmem⟩ := List.mem_flatMap.mp mem
                rcases List.mem_cons.mp hmem with rfl | h2
                · exact ⟨w, .inl mw⟩
                · obtain rfl := List.mem_singleton.mp h2; exact ⟨u, .inr mw⟩
              obtain ⟨d, edge⟩ := hW
              have hle : s ≤ 1 := FanNativeWires.slot_of_wire reg cut.2.2.1 edge
              have hcases : s = 0 ∨ s = 1 := by omega
              rcases hcases with rfl | rfl
              · simp [ContractWire.oldEnd, rt, ip]
              · simp [ContractWire.oldEnd, Tag.aux, rt, ip, plugAll_mem_of_nodup hNod (k := 2) (t := .port (base + 0) 0) (by simp [ps])]
            · simp [ContractWire.oldEnd, rt, ip, ineg, plugAll_outer]
    have hMove : ∀ {e d u w}, r.net.HasWire e d → rt e = some u → rt d = some w → outG.HasWire u w :=
      fun hw h1 h2 => (hWires _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBorn : ∀ {j t}, (j, t) ∈ ((nativeRhs false .lam .nfrcNeg).getD ⟨[], []⟩).nodes →
        (base + j, t) ∈ outG.nodes := fun m =>
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (base + j, t)) m)
    obtain ⟨fuel, hit⟩ := input
    refine ⟨2 * fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env₁ env₂ : List Nat) (st : FanContext.Context (Option ForkKey))
        (e z : Endpoint) (u : Term),
        (∀ m, m ≠ p → m < base → positions env₂ m = positions env₁ m) →
        positions env₂ (base + 0) = positions env₁ p →
        RawSocket r.net e → rt e = some z →
        rawRead r.net kf1 k env₁ st e = some u → rawRead outG kf2 (2 * k) env₂ st z = some u from
      hGen fuel [] [] (fun _ => []) (.pin 0) (.pin 0) v (fun _ _ _ => rfl) rfl rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env₁ env₂ st e z u hEnvOther hEnvP valid hrt hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawRead_succ] at hit; simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, rt, Ne.symm cut.1] at hrt
            obtain ⟨b, rfl⟩ := aux_of reg cut.2.1 w nz
            cases b with
            | true =>
              rw [rawRead_succ, rawMove_of_wire reg kf1 w cut.2.1 st] at hit
              simp [action, classify] at hit
            | false =>
              rw [rawRead_succ, rawMove_of_wire reg kf1 w cut.2.1 st] at hit
              have hW1 : outG.HasWire z (.port (base + 1) 0) := hMove w hrt (by simp [rt])
              have hM1 : rawMove outG kf2 z st = (.follow (.port (base + 1) 1), st) := by
                rw [rawMove_of_wire after kf2 hW1 (hBorn (j := 1) (t := .nfrcPos) (by decide)) st]; rfl
              have hW2 : outG.HasWire (.port (base + 1) 1) (.port (base + 0) 1) :=
                (hWires _ _).mpr (.inr (.inr (by simp [intern])))
              have hM2 : rawMove outG kf2 (.port (base + 1) 1) st = (.binder (base + 0), st) := by
                rw [rawMove_of_wire after kf2 hW2 (hBorn (j := 0) (t := .lam) (by decide)) st]; rfl
              have hFuel : 2 * (k0 + 1) = (2 * k0) + 1 + 1 := by omega
              rw [hFuel, rawRead_succ, hM1]; dsimp only; rw [rawRead_succ, hM2]
              dsimp only
              rw [hEnvP]
              simpa [action, classify] using hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, rt] at hrt
              have hs1 : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz
              subst hs1
              have hOld1 : rawMove r.net kf1 e st = (.follow (.port n 0), st) := by
                rw [rawMove_of_wire reg kf1 w cut.2.2.1 st]; rfl
              rw [rawRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                have hOld2 : rawMove r.net kf1 (.port n 0) st = (.abstraction p, st) := by
                  rw [rawMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st]; rfl
                rw [rawRead_succ, hOld2] at hit; dsimp only at hit
                obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hNew1W : outG.HasWire z (.port (base + 0) 0) := hMove w hrt (by simp [rt, Ne.symm cut.1])
                have hNew1 : rawMove outG kf2 z st = (.abstraction (base + 0), st) := by
                  rw [rawMove_of_wire after kf2 hNew1W (hBorn (j := 0) (t := .lam) (by decide)) st]; rfl
                have hNew2W : outG.HasWire (.port (base + 0) 2) (.port (base + 2) 1) :=
                  (hWires _ _).mpr (.inr (.inl (by simp [intern])))
                have hNew2 : rawMove outG kf2 (.port (base + 0) 2) st = (.follow (.port (base + 2) 0), st) := by
                  rw [rawMove_of_wire after kf2 hNew2W (hBorn (j := 2) (t := .nfrcNeg) (by decide)) st]; rfl
                have hEnvOther' : ∀ m, m ≠ p → m < base →
                    positions ((base + 0) :: env₂) m = positions (p :: env₁) m := by
                  intro m hmp hm
                  have hne1 : p ≠ m := hmp.symm
                  have hne2 : base + 0 ≠ m := by omega
                  rw [positions_cons_ne hne1, positions_cons_ne hne2, hEnvOther m hmp hm]
                have hEnvP' : positions ((base + 0) :: env₂) (base + 0) = positions (p :: env₁) p := by
                  rw [positions_cons_eq, positions_cons_eq, hEnvP]
                have rBody := ih k1 (by omega) (p :: env₁) ((base + 0) :: env₂) st
                  (.port p 2) (.port (base + 2) 0) body hEnvOther' hEnvP'
                  ⟨.lam, cut.2.1, by decide⟩ (by simp [rt]) hBody
                have hFuel : 2 * (k1 + 1 + 1) = (2 * k1 + 2) + 1 + 1 := by omega
                rw [hFuel, rawRead_succ, hNew1]; dsimp only
                rw [rawRead_succ, hNew2]; dsimp only
                rw [rawRead_mono rBody (by omega)]; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hlt : i < base := r.net.lt_nextId_of_mem live
              have hUnch : ∀ s', rt (.port i s') = some (.port i s') := fun s' => by simp [rt, hp, hn]
              have hFuel : 2 * (k0 + 1) = (2 * k0 + 1) + 1 := by omega
              rw [hFuel]
              refine rawRead_surviving_step reg after w live
                (hMove w hrt (hUnch slot)) (contract_retains_node live hp hn)
                (hSurv i tag hlt hp hn) (hEnvOther i hp hlt) (fun _ => rfl) hit ?_ ?_ ?_ ?_ ?_ ?_
              · intro hT _ body hB
                have hEO' : ∀ m, m ≠ p → m < base → positions (i :: env₂) m = positions (i :: env₁) m := by
                  intro m hmp hm
                  by_cases him : i = m
                  · subst him; simp [positions_cons_eq, hEnvOther i hp hlt]
                  · simp [positions_cons_ne him, hEnvOther m hmp hm]
                have hEP' : positions (i :: env₂) (base + 0) = positions (i :: env₁) p := by
                  have hne1 : i ≠ p := hp
                  have hne2 : i ≠ base + 0 := by omega
                  rw [positions_cons_ne hne1, positions_cons_ne hne2, hEnvP]
                exact rawRead_mono (ih k0 (Nat.lt_succ_self k0) (i :: env₁) (i :: env₂) st (.port i 2) (.port i 2) body
                  hEO' hEP' ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hB) (by omega)
              · intro hT _ fn arg hF hA
                exact ⟨rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 0) (.port i 0) fn hEnvOther hEnvP
                         ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hF) (by omega),
                       rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 1) (.port i 1) arg hEnvOther hEnvP
                         ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA) (by omega)⟩
              · intro hT _ fn arg hF hA
                exact ⟨rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 2) (.port i 2) fn hEnvOther hEnvP
                         ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hF) (by omega),
                       rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 1) (.port i 1) arg hEnvOther hEnvP
                         ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA) (by omega)⟩
              · intro hT s' hs' hU
                exact rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i s') (.port i s') u hEnvOther hEnvP
                  ⟨tag, live, by rcases hT with rfl | rfl | rfl <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩ (hUnch s') hU) (by omega)
              · intro hT b hD
                exact rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ _ (.port i 0) (.port i 0) u hEnvOther hEnvP
                  ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hD) (by omega)
              · intro hT _ b tl _ hD
                exact rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ _
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) u hEnvOther hEnvP
                  ⟨tag, live, by subst hT; cases b <;> decide⟩ (hUnch _) hD) (by omega)

/-- Keyed-mode `NFRC+ × APP` preserves `keyedRead` at fuel `3 * fuel` unconditionally! -/
theorem step_nfrc_app_keyedRead {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.nfrcPos, .app, none⟩)
    (input : keyedRead r v) : keyedRead s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .nfrcPos := congrArg Action.positive hAct
    have hb : b = .app := congrArg Action.negative hAct
    subst ha; subst hb
    have hPatch : nativeRhs false .nfrcPos .app = some ((nativeRhs false .nfrcPos .app).getD ⟨[], []⟩) := rfl
    have hRhsEq : rhs = (nativeRhs false .nfrcPos .app).getD ⟨[], []⟩ := by
      have r0 : nativeRhs false .nfrcPos .app = some rhs := by
        cases hBit : o r p n <;> simpa [hBit, oracle_irrelevant_off_fans .nfrcPos .app (by decide)] using rule
      exact Option.some.inj (r0.symm.trans hPatch)
    subst rhs
    let base := r.net.nextId
    let outG := contract nativeSignature r.net p n .nfrcPos .app ((nativeRhs false .nfrcPos .app).getD ⟨[], []⟩)
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .nfrcPos .app :: r.past⟩
    let ps : List FanNativeWires.Plug :=
      [(0, .port (base + 0) 0), (1, .port (base + 1) 0), (2, .port (base + 2) 0)]
    let intern : List Wire :=
      [(.port (base + 0) 1, .port (base + 1) 1), (.port (base + 0) 2, .port (base + 2) 1)]
    let rt : Endpoint → Option Endpoint
      | .pin k => some (.pin k)
      | .port i s =>
        if i = p then if s = 1 then some (.port (base + 0) 0) else none
        else if i = n then if s = 1 then some (.port (base + 1) 0) else if s = 2 then some (.port (base + 2) 0) else none
        else some (.port i s)
    have hWires : ∀ u w, outG.HasWire u w ↔
        (∃ e d, r.net.HasWire e d ∧ rt e = some u ∧ rt d = some w) ∨ ((u, w) ∈ intern ∨ (w, u) ∈ intern) := by
      apply pendant_wire_iff reg cut ps intern rfl (by exact List.Perm.refl _)
      intro e mem
      have hNod : (ps.map Prod.fst).Nodup := by simp [ps]
      cases e with
      | pin k => rfl
      | port i s =>
        by_cases ip : i = p
        · subst i
          have hW : ∃ d, r.net.HasWire (.port p s) d := by
            obtain ⟨⟨u, w⟩, mw, hmem⟩ := List.mem_flatMap.mp mem
            rcases List.mem_cons.mp hmem with rfl | h2
            · exact ⟨w, .inl mw⟩
            · obtain rfl := List.mem_singleton.mp h2; exact ⟨u, .inr mw⟩
          obtain ⟨d, edge⟩ := hW
          have hle : s ≤ 1 := FanNativeWires.slot_of_wire reg cut.2.1 edge
          have hcases : s = 0 ∨ s = 1 := by omega
          rcases hcases with rfl | rfl
          · simp [ContractWire.oldEnd, rt]
          · simp [ContractWire.oldEnd, rt, plugAll_mem_of_nodup hNod (k := 0) (t := .port (base + 0) 0) (by simp [ps])]
        · by_cases ineg : i = n
          · subst i
            have hW : ∃ d, r.net.HasWire (.port n s) d := by
              obtain ⟨⟨u, w⟩, mw, hmem⟩ := List.mem_flatMap.mp mem
              rcases List.mem_cons.mp hmem with rfl | h2
              · exact ⟨w, .inl mw⟩
              · obtain rfl := List.mem_singleton.mp h2; exact ⟨u, .inr mw⟩
            obtain ⟨d, edge⟩ := hW
            have hle : s ≤ 2 := FanNativeWires.slot_of_wire reg cut.2.2.1 edge
            have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
            rcases hcases with rfl | rfl | rfl
            · simp [ContractWire.oldEnd, rt, ip]
            · simp [ContractWire.oldEnd, Tag.aux, rt, ip, plugAll_mem_of_nodup hNod (k := 1) (t := .port (base + 1) 0) (by simp [ps])]
            · simp [ContractWire.oldEnd, Tag.aux, rt, ip, plugAll_mem_of_nodup hNod (k := 2) (t := .port (base + 2) 0) (by simp [ps])]
          · simp [ContractWire.oldEnd, rt, ip, ineg, plugAll_outer]
    have hMove : ∀ {e d u w}, r.net.HasWire e d → rt e = some u → rt d = some w → outG.HasWire u w :=
      fun hw h1 h2 => (hWires _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBorn : ∀ {j t}, (j, t) ∈ ((nativeRhs false .nfrcPos .app).getD ⟨[], []⟩).nodes →
        (base + j, t) ∈ outG.nodes := fun m =>
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (base + j, t)) m)
    obtain ⟨fuel, hit⟩ := input
    refine ⟨3 * fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List Nat) (st : FanContext.Context (Option ForkKey))
        (e z : Endpoint) (u : Term),
        RawSocket r.net e → rt e = some z →
        rawRead r.net kf1 k env st e = some u → rawRead outG kf2 (3 * k) env st z = some u from
      hGen fuel [] (fun _ => []) (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid hrt hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawRead_succ] at hit; simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, rt, Ne.symm cut.1] at hrt
            have hs1 : slot = 1 := aux_unary reg cut.2.1 w rfl nz
            subst hs1
            have hOld1 : rawMove r.net kf1 e st = (.follow (.port p 0), st) := by
              rw [rawMove_of_wire reg kf1 w cut.2.1 st]; rfl
            rw [rawRead_succ, hOld1] at hit; dsimp only at hit
            cases k0 with
            | zero => cases hit
            | succ k1 =>
              rw [rawRead_succ, rawMove_of_wire reg kf1 cut.2.2.2.2.2 cut.2.2.1 st] at hit
              simp [action, classify] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, rt] at hrt
              obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
              cases b with
              | false =>
                rw [rawRead_succ, rawMove_of_wire reg kf1 w cut.2.2.1 st] at hit
                simp [action, classify] at hit
              | true =>
                rw [rawRead_succ, rawMove_of_wire reg kf1 w cut.2.2.1 st] at hit
                simp only [action, classify] at hit
                obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                cases k0 with
                | zero => cases hFn
                | succ k1 =>
                  have hFnM : rawMove r.net kf1 (.port n 0) st = (.follow (.port p 1), st) := by
                    rw [rawMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st]; rfl
                  rw [rawRead_succ, hFnM] at hFn; dsimp only at hFn
                  have hNew1W : outG.HasWire z (.port (base + 2) 0) :=
                    hMove w hrt (by simp [rt, Ne.symm cut.1])
                  have hNew1 : rawMove outG kf2 z st = (.follow (.port (base + 2) 1), st) := by
                    rw [rawMove_of_wire after kf2 hNew1W (hBorn (j := 2) (t := .nfrcPos) (by decide)) st]; rfl
                  have hNew2W : outG.HasWire (.port (base + 2) 1) (.port (base + 0) 2) :=
                    (hWires _ _).mpr (.inr (.inr (by simp [intern])))
                  have hNew2 : rawMove outG kf2 (.port (base + 2) 1) st =
                      (.application (.port (base + 0) 0) (.port (base + 0) 1), st) := by
                    rw [rawMove_of_wire after kf2 hNew2W (hBorn (j := 0) (t := .app) (by decide)) st]; rfl
                  have hArgW : outG.HasWire (.port (base + 0) 1) (.port (base + 1) 1) :=
                    (hWires _ _).mpr (.inr (.inl (by simp [intern])))
                  have hArgM : rawMove outG kf2 (.port (base + 0) 1) st = (.follow (.port (base + 1) 0), st) := by
                    rw [rawMove_of_wire after kf2 hArgW (hBorn (j := 1) (t := .nfrcNeg) (by decide)) st]; rfl
                  have rFn := ih k1 (by omega) env st (.port p 1) (.port (base + 0) 0) fn
                    ⟨.nfrcPos, cut.2.1, by decide⟩ (by simp [rt]) hFn
                  have rArg := ih (k1 + 1) (by omega) env st (.port n 1) (.port (base + 1) 0) arg
                    ⟨.app, cut.2.2.1, by decide⟩ (by simp [rt, Ne.symm cut.1]) hArg
                  have hFuel : 3 * (k1 + 1 + 1) = (3 * k1 + 4) + 1 + 1 := by omega
                  rw [hFuel, rawRead_succ, hNew1]; dsimp only
                  rw [rawRead_succ, hNew2]; dsimp only
                  rw [rawRead_mono rFn (show 3 * k1 ≤ 3 * k1 + 4 by omega)]
                  simp only [Option.bind_some]
                  have hArgFuel : 3 * k1 + 4 = (3 * (k1 + 1)) + 1 := by omega
                  rw [hArgFuel, rawRead_succ, hArgM]; dsimp only
                  rw [rArg]; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hlt : i < base := r.net.lt_nextId_of_mem live
              have hUnch : ∀ s', rt (.port i s') = some (.port i s') := fun s' => by simp [rt, hp, hn]
              have hFuel : 3 * (k0 + 1) = (3 * k0 + 2) + 1 := by omega
              rw [hFuel]
              exact rawRead_surviving_step reg after w live
                (hMove w hrt (hUnch slot)) (contract_retains_node live hp hn)
                (hSurv i tag hlt hp hn) rfl (fun _ => rfl) hit
                (fun hT _ body hB => rawRead_mono (ih k0 (Nat.lt_succ_self k0) (i :: env) st (.port i 2) (.port i 2) body ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hB) (by omega))
                (fun hT _ fn arg hF hA =>
                  ⟨rawRead_mono (ih k0 (Nat.lt_succ_self k0) env st (.port i 0) (.port i 0) fn ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hF) (by omega),
                   rawRead_mono (ih k0 (Nat.lt_succ_self k0) env st (.port i 1) (.port i 1) arg ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA) (by omega)⟩)
                (fun hT _ fn arg hF hA =>
                  ⟨rawRead_mono (ih k0 (Nat.lt_succ_self k0) env st (.port i 2) (.port i 2) fn ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hF) (by omega),
                   rawRead_mono (ih k0 (Nat.lt_succ_self k0) env st (.port i 1) (.port i 1) arg ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA) (by omega)⟩)
                (fun hT s' hs' hU => rawRead_mono (ih k0 (Nat.lt_succ_self k0) env st (.port i s') (.port i s') u
                  ⟨tag, live, by rcases hT with rfl | rfl | rfl <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩ (hUnch s') hU) (by omega))
                (fun hT b hD => rawRead_mono (ih k0 (Nat.lt_succ_self k0) env _ (.port i 0) (.port i 0) u
                  ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hD) (by omega))
                (fun hT _ b tl _ hD => rawRead_mono (ih k0 (Nat.lt_succ_self k0) env _
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) u
                  ⟨tag, live, by subst hT; cases b <;> decide⟩ (hUnch _) hD) (by omega))

/-- Keyed-mode `NFRC+ × DUP-` preserves `keyedRead` at the **exact same fuel** unconditionally! -/
theorem step_nfrc_dupNeg_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.nfrcPos, .dupNeg, none⟩)
    (input : keyedRead r v) : keyedRead s v := by
  have wf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (a := .nfrcPos)
      (rhs := (nativeRhs false .nfrcPos .dupNeg).getD ⟨[], []⟩)
      (congrArg Action.positive hAct) (by decide)
      (congrArg Action.negative hAct) rfl rfl (by decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .nfrcPos := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    have hPatch : nativeRhs false .nfrcPos .dupNeg = some ((nativeRhs false .nfrcPos .dupNeg).getD ⟨[], []⟩) := rfl
    have hRhsEq : rhs = (nativeRhs false .nfrcPos .dupNeg).getD ⟨[], []⟩ := by
      have r0 : nativeRhs false .nfrcPos .dupNeg = some rhs := by
        cases hBit : o r p n <;> simpa [hBit, oracle_irrelevant_off_fans .nfrcPos .dupNeg (by decide)] using rule
      exact Option.some.inj (r0.symm.trans hPatch)
    subst rhs
    let base := r.net.nextId
    let outG := contract nativeSignature r.net p n .nfrcPos .dupNeg ((nativeRhs false .nfrcPos .dupNeg).getD ⟨[], []⟩)
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .nfrcPos .dupNeg :: r.past⟩
    let ps : List FanNativeWires.Plug :=
      [(0, .port (base + 2) 0), (1, .port (base + 0) 0), (2, .port (base + 1) 0)]
    let intern : List Wire :=
      [(.port (base + 0) 1, .port (base + 2) 1), (.port (base + 1) 1, .port (base + 2) 2)]
    let rt : Endpoint → Option Endpoint
      | .pin k => some (.pin k)
      | .port i s =>
        if i = p then if s = 1 then some (.port (base + 2) 0) else none
        else if i = n then if s = 1 then some (.port (base + 0) 0) else if s = 2 then some (.port (base + 1) 0) else none
        else some (.port i s)
    have hWires : ∀ u w, outG.HasWire u w ↔
        (∃ e d, r.net.HasWire e d ∧ rt e = some u ∧ rt d = some w) ∨ ((u, w) ∈ intern ∨ (w, u) ∈ intern) := by
      apply pendant_wire_iff reg cut ps intern rfl
      · apply List.Perm.map FanNativeWires.pack
        change ([(.socket 1, .outer (.port (base + 0) 0)), (.socket 2, .outer (.port (base + 1) 0)),
          (.socket 0, .outer (.port (base + 2) 0)), (.outer (.port (base + 0) 1), .outer (.port (base + 2) 1)),
          (.outer (.port (base + 1) 1), .outer (.port (base + 2) 2))] : List ContractWire.Link).Perm
          [(.socket 0, .outer (.port (base + 2) 0)), (.socket 1, .outer (.port (base + 0) 0)),
           (.socket 2, .outer (.port (base + 1) 0)), (.outer (.port (base + 0) 1), .outer (.port (base + 2) 1)),
           (.outer (.port (base + 1) 1), .outer (.port (base + 2) 2))]
        exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      · intro e mem
        have hNod : (ps.map Prod.fst).Nodup := by simp [ps]
        cases e with
        | pin k => rfl
        | port i s =>
          by_cases ip : i = p
          · subst i
            have hW : ∃ d, r.net.HasWire (.port p s) d := by
              obtain ⟨⟨u, w⟩, mw, hmem⟩ := List.mem_flatMap.mp mem
              rcases List.mem_cons.mp hmem with rfl | h2
              · exact ⟨w, .inl mw⟩
              · obtain rfl := List.mem_singleton.mp h2; exact ⟨u, .inr mw⟩
            obtain ⟨d, edge⟩ := hW
            have hle : s ≤ 1 := FanNativeWires.slot_of_wire reg cut.2.1 edge
            have hcases : s = 0 ∨ s = 1 := by omega
            rcases hcases with rfl | rfl
            · simp [ContractWire.oldEnd, rt]
            · simp [ContractWire.oldEnd, rt, plugAll_mem_of_nodup hNod (k := 0) (t := .port (base + 2) 0) (by simp [ps])]
          · by_cases ineg : i = n
            · subst i
              have hW : ∃ d, r.net.HasWire (.port n s) d := by
                obtain ⟨⟨u, w⟩, mw, hmem⟩ := List.mem_flatMap.mp mem
                rcases List.mem_cons.mp hmem with rfl | h2
                · exact ⟨w, .inl mw⟩
                · obtain rfl := List.mem_singleton.mp h2; exact ⟨u, .inr mw⟩
              obtain ⟨d, edge⟩ := hW
              have hle : s ≤ 2 := FanNativeWires.slot_of_wire reg cut.2.2.1 edge
              have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
              rcases hcases with rfl | rfl | rfl
              · simp [ContractWire.oldEnd, rt, ip]
              · simp [ContractWire.oldEnd, Tag.aux, rt, ip, plugAll_mem_of_nodup hNod (k := 1) (t := .port (base + 0) 0) (by simp [ps])]
              · simp [ContractWire.oldEnd, Tag.aux, rt, ip, plugAll_mem_of_nodup hNod (k := 2) (t := .port (base + 1) 0) (by simp [ps])]
            · simp [ContractWire.oldEnd, rt, ip, ineg, plugAll_outer]
    have hMove : ∀ {e d u w}, r.net.HasWire e d → rt e = some u → rt d = some w → outG.HasWire u w :=
      fun hw h1 h2 => (hWires _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBorn : ∀ {j t}, (j, t) ∈ ((nativeRhs false .nfrcPos .dupNeg).getD ⟨[], []⟩).nodes →
        (base + j, t) ∈ outG.nodes := fun m =>
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (base + j, t)) m)
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List Nat) (st : FanContext.Context (Option ForkKey))
        (e z : Endpoint) (u : Term),
        RawSocket r.net e → rt e = some z →
        rawRead r.net kf1 k env st e = some u → rawRead outG kf2 k env st z = some u from
      hGen fuel [] (fun _ => []) (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid hrt hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawRead_succ] at hit; simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, rt, Ne.symm cut.1] at hrt
            have hs1 : slot = 1 := aux_unary reg cut.2.1 w rfl nz
            subst hs1
            have hOld1 : rawMove r.net kf1 e st = (.follow (.port p 0), st) := by
              rw [rawMove_of_wire reg kf1 w cut.2.1 st]; rfl
            rw [rawRead_succ, hOld1] at hit; dsimp only at hit
            cases k0 with
            | zero => cases hit
            | succ k1 =>
              rw [rawRead_succ, rawMove_of_wire reg kf1 cut.2.2.2.2.2 cut.2.2.1 st] at hit
              simp [action, classify] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, rt] at hrt
              obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
              have hOld1 : rawMove r.net kf1 e st =
                  (.follow (.port n 0), FanContext.push (kf1 n .dupNeg) b st) := by
                rw [rawMove_of_wire reg kf1 w cut.2.2.1 st]; cases b <;> rfl
              rw [rawRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                have hOld2 : rawMove r.net kf1 (.port n 0) (FanContext.push (kf1 n .dupNeg) b st) =
                    (.follow (.port p 1), FanContext.push (kf1 n .dupNeg) b st) := by
                  rw [rawMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1]; rfl
                rw [rawRead_succ, hOld2] at hit; dsimp only at hit
                have hRtArm : rt (.port n (b.toNat + 1)) = some (.port (base + b.toNat) 0) := by
                  cases b <;> simp [rt, Ne.symm cut.1]
                have hNew1 : rawMove outG kf2 z st = (.follow (.port (base + b.toNat) 1), st) := by
                  rw [rawMove_of_wire after kf2 (hMove w hrt hRtArm)
                    (hBorn (j := b.toNat) (t := .nfrcPos) (by cases b <;> decide)) st]; rfl
                have hNew2W : outG.HasWire (.port (base + b.toNat) 1) (.port (base + 2) (b.toNat + 1)) :=
                  (hWires _ _).mpr (.inr (.inl (by cases b <;> simp [intern])))
                have hNew2 : rawMove outG kf2 (.port (base + b.toNat) 1) st =
                    (.follow (.port (base + 2) 0), FanContext.push (kf1 n .dupNeg) b st) := by
                  have hK2' : kf2 (base + 2) .dupNeg = kf1 n .dupNeg := hK2
                  rw [rawMove_of_wire after kf2 hNew2W (hBorn (j := 2) (t := .dupNeg) (by decide)) st, hK2']
                  cases b <;> rfl
                rw [rawRead_succ, hNew1]; dsimp only
                rw [rawRead_succ, hNew2]; dsimp only
                exact ih k1 (by omega) env _ (.port p 1) (.port (base + 2) 0) u
                  ⟨.nfrcPos, cut.2.1, by decide⟩ (by simp [rt]) hit
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hlt : i < base := r.net.lt_nextId_of_mem live
              have hUnch : ∀ s', rt (.port i s') = some (.port i s') := fun s' => by simp [rt, hp, hn]
              exact rawRead_surviving_step reg after w live
                (hMove w hrt (hUnch slot)) (contract_retains_node live hp hn)
                (hSurv i tag hlt hp hn) rfl (fun _ => rfl) hit
                (fun hT _ body hB => ih k0 (Nat.lt_succ_self k0) (i :: env) st (.port i 2) (.port i 2) body ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hB)
                (fun hT _ fn arg hF hA =>
                  ⟨ih k0 (Nat.lt_succ_self k0) env st (.port i 0) (.port i 0) fn ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hF,
                   ih k0 (Nat.lt_succ_self k0) env st (.port i 1) (.port i 1) arg ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA⟩)
                (fun hT _ fn arg hF hA =>
                  ⟨ih k0 (Nat.lt_succ_self k0) env st (.port i 2) (.port i 2) fn ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hF,
                   ih k0 (Nat.lt_succ_self k0) env st (.port i 1) (.port i 1) arg ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA⟩)
                (fun hT s' hs' hU => ih k0 (Nat.lt_succ_self k0) env st (.port i s') (.port i s') u
                  ⟨tag, live, by rcases hT with rfl | rfl | rfl <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩ (hUnch s') hU)
                (fun hT b hD => ih k0 (Nat.lt_succ_self k0) env _ (.port i 0) (.port i 0) u
                  ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hD)
                (fun hT _ b tl _ hD => ih k0 (Nat.lt_succ_self k0) env _
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) u
                  ⟨tag, live, by subst hT; cases b <;> decide⟩ (hUnch _) hD)

/-- Keyed-mode `DUP+ × b` (`b ∈ {.nfrcNeg, .frc}`) preserves `keyedRead` at the **exact same fuel**
    unconditionally! -/
theorem step_dupPos_unary_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} {bTag : Tag} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hbKind : bTag = .nfrcNeg ∨ bTag = .frc)
    (hAct : f.action = ⟨.dupPos, bTag, none⟩)
    (input : keyedRead r v) : keyedRead s v := by
  have wf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hNotDupNeg : bTag ≠ .dupNeg := by rcases hbKind with rfl | rfl <;> decide
  have hK2 : labelKey s (r.net.nextId + 2) .dupPos = labelKey r f.positiveId .dupPos :=
    labelKey_posFan_born ct pre fire (b := bTag)
      (rhs := (nativeRhs false .dupPos bTag).getD ⟨[], []⟩)
      (congrArg Action.positive hAct) (congrArg Action.negative hAct)
      hNotDupNeg rfl (by rcases hbKind with rfl | rfl <;> rfl) (by rcases hbKind with rfl | rfl <;> decide)
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .dupPos := congrArg Action.positive hAct
    have hb : b = bTag := congrArg Action.negative hAct
    subst a; subst b
    have hPatch : nativeRhs false .dupPos bTag = some ((nativeRhs false .dupPos bTag).getD ⟨[], []⟩) := by
      rcases hbKind with rfl | rfl <;> rfl
    have hRhsEq : rhs = (nativeRhs false .dupPos bTag).getD ⟨[], []⟩ := by
      have r0 : nativeRhs false .dupPos bTag = some rhs := by
        cases hBit : o r p n <;> simpa [hBit, oracle_irrelevant_off_fans .dupPos bTag (fun h => hNotDupNeg h.2)] using rule
      exact Option.some.inj (r0.symm.trans hPatch)
    subst rhs
    let base := r.net.nextId
    let outG := contract nativeSignature r.net p n .dupPos bTag ((nativeRhs false .dupPos bTag).getD ⟨[], []⟩)
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .dupPos bTag :: r.past⟩
    let ps : List FanNativeWires.Plug :=
      [(0, .port (base + 0) 0), (1, .port (base + 1) 0), (2, .port (base + 2) 0)]
    let intern : List Wire :=
      [(.port (base + 0) 1, .port (base + 2) 1), (.port (base + 1) 1, .port (base + 2) 2)]
    let rt : Endpoint → Option Endpoint
      | .pin k => some (.pin k)
      | .port i s =>
        if i = p then if s = 1 then some (.port (base + 0) 0) else if s = 2 then some (.port (base + 1) 0) else none
        else if i = n then if s = 1 then some (.port (base + 2) 0) else none
        else some (.port i s)
    have hAuxLen : bTag.aux.length = 1 := by rcases hbKind with rfl | rfl <;> rfl
    have hWires : ∀ u w, outG.HasWire u w ↔
        (∃ e d, r.net.HasWire e d ∧ rt e = some u ∧ rt d = some w) ∨ ((u, w) ∈ intern ∨ (w, u) ∈ intern) := by
      apply pendant_wire_iff reg cut ps intern (by rw [hAuxLen]; rfl)
        (by rcases hbKind with rfl | rfl <;> exact List.Perm.refl _)
      intro e mem
      have hNod : (ps.map Prod.fst).Nodup := by simp [ps]
      cases e with
      | pin k => rfl
      | port i s =>
        by_cases ip : i = p
        · subst i
          have hW : ∃ d, r.net.HasWire (.port p s) d := by
            obtain ⟨⟨u, w⟩, mw, hmem⟩ := List.mem_flatMap.mp mem
            rcases List.mem_cons.mp hmem with rfl | h2
            · exact ⟨w, .inl mw⟩
            · obtain rfl := List.mem_singleton.mp h2; exact ⟨u, .inr mw⟩
          obtain ⟨d, edge⟩ := hW
          have hle : s ≤ 2 := FanNativeWires.slot_of_wire reg cut.2.1 edge
          have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
          rcases hcases with rfl | rfl | rfl
          · simp [ContractWire.oldEnd, rt]
          · simp [ContractWire.oldEnd, rt, plugAll_mem_of_nodup hNod (k := 0) (t := .port (base + 0) 0) (by simp [ps])]
          · simp [ContractWire.oldEnd, rt, plugAll_mem_of_nodup hNod (k := 1) (t := .port (base + 1) 0) (by simp [ps])]
        · by_cases ineg : i = n
          · subst i
            have hW : ∃ d, r.net.HasWire (.port n s) d := by
              obtain ⟨⟨u, w⟩, mw, hmem⟩ := List.mem_flatMap.mp mem
              rcases List.mem_cons.mp hmem with rfl | h2
              · exact ⟨w, .inl mw⟩
              · obtain rfl := List.mem_singleton.mp h2; exact ⟨u, .inr mw⟩
            obtain ⟨d, edge⟩ := hW
            have hle : s ≤ 1 := by rw [← hAuxLen]; exact FanNativeWires.slot_of_wire reg cut.2.2.1 edge
            have hcases : s = 0 ∨ s = 1 := by omega
            rcases hcases with rfl | rfl
            · simp [ContractWire.oldEnd, rt, ip]
            · simp [ContractWire.oldEnd, Tag.aux, rt, ip, plugAll_mem_of_nodup hNod (k := 2) (t := .port (base + 2) 0) (by simp [ps])]
          · simp [ContractWire.oldEnd, rt, ip, ineg, plugAll_outer]
    have hMove : ∀ {e d u w}, r.net.HasWire e d → rt e = some u → rt d = some w → outG.HasWire u w :=
      fun hw h1 h2 => (hWires _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBorn : ∀ {j t}, (j, t) ∈ ((nativeRhs false .dupPos bTag).getD ⟨[], []⟩).nodes →
        (base + j, t) ∈ outG.nodes := fun m =>
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (base + j, t)) m)
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List Nat) (st : FanContext.Context (Option ForkKey))
        (e z : Endpoint) (u : Term),
        RawSocket r.net e → rt e = some z →
        rawRead r.net kf1 k env st e = some u → rawRead outG kf2 k env st z = some u from
      hGen fuel [] (fun _ => []) (.pin 0) (.pin 0) v rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e z u valid hrt hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawRead_succ] at hit; simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, rt, Ne.symm cut.1] at hrt
            rw [rawRead_succ, rawMove_of_wire reg kf1 w cut.2.1 st] at hit
            rcases slot with _ | s1
            · exact (nz rfl).elim
            · rcases s1 with _ | _ | _ <;> simp [action, classify] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, rt] at hrt
              have hs1 : slot = 1 := aux_unary reg cut.2.2.1 w hAuxLen nz
              subst hs1
              have hOld1 : rawMove r.net kf1 e st = (.follow (.port n 0), st) := by
                rw [rawMove_of_wire reg kf1 w cut.2.2.1 st]
                rcases hbKind with rfl | rfl <;> rfl
              rw [rawRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                have hOld2 := rawMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st
                rw [rawRead_succ, hOld2] at hit
                simp only [action] at hit
                cases hStP : st (kf1 p .dupPos) with
                | nil => simp [hStP] at hit
                | cons b tail =>
                  simp only [hStP] at hit
                  have hSlot : (if b = true then 2 else 1) = b.toNat + 1 := by cases b <;> rfl
                  rw [hSlot] at hit
                  have hNew1W : outG.HasWire z (.port (base + 2) 0) :=
                    hMove w hrt (by simp [rt, Ne.symm cut.1])
                  have hK2' : kf2 (base + 2) .dupPos = kf1 p .dupPos := hK2
                  have hNew1 := rawMove_of_wire after kf2 hNew1W
                    (hBorn (j := 2) (t := .dupPos) (by rcases hbKind with rfl | rfl <;> decide)) st
                  simp only [action, hK2', hStP] at hNew1
                  have hNew2W : outG.HasWire (.port (base + 2) (b.toNat + 1)) (.port (base + b.toNat) 1) :=
                    (hWires _ _).mpr (.inr (.inr (by cases b <;> simp [intern])))
                  have hNew2 : ∀ st', rawMove outG kf2 (.port (base + 2) (b.toNat + 1)) st' =
                      (.follow (.port (base + b.toNat) 0), st') := by
                    intro st'
                    rw [rawMove_of_wire after kf2 hNew2W
                      (hBorn (j := b.toNat) (t := bTag) (by rcases hbKind with rfl | rfl <;> cases b <;> decide)) st']
                    rcases hbKind with rfl | rfl <;> rfl
                  rw [rawRead_succ, hNew1]; dsimp only
                  rw [hSlot, rawRead_succ, hNew2]; dsimp only
                  exact ih k1 (by omega) env _ (.port p (b.toNat + 1)) (.port (base + b.toNat) 0) u
                    ⟨.dupPos, cut.2.1, by cases b <;> decide⟩ (by cases b <;> simp [rt]) hit
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hlt : i < base := r.net.lt_nextId_of_mem live
              have hUnch : ∀ s', rt (.port i s') = some (.port i s') := fun s' => by simp [rt, hp, hn]
              exact rawRead_surviving_step reg after w live
                (hMove w hrt (hUnch slot)) (contract_retains_node live hp hn)
                (hSurv i tag hlt hp hn) rfl (fun _ => rfl) hit
                (fun hT _ body hB => ih k0 (Nat.lt_succ_self k0) (i :: env) st (.port i 2) (.port i 2) body ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hB)
                (fun hT _ fn arg hF hA =>
                  ⟨ih k0 (Nat.lt_succ_self k0) env st (.port i 0) (.port i 0) fn ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hF,
                   ih k0 (Nat.lt_succ_self k0) env st (.port i 1) (.port i 1) arg ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA⟩)
                (fun hT _ fn arg hF hA =>
                  ⟨ih k0 (Nat.lt_succ_self k0) env st (.port i 2) (.port i 2) fn ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hF,
                   ih k0 (Nat.lt_succ_self k0) env st (.port i 1) (.port i 1) arg ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA⟩)
                (fun hT s' hs' hU => ih k0 (Nat.lt_succ_self k0) env st (.port i s') (.port i s') u
                  ⟨tag, live, by rcases hT with rfl | rfl | rfl <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩ (hUnch s') hU)
                (fun hT b hD => ih k0 (Nat.lt_succ_self k0) env _ (.port i 0) (.port i 0) u
                  ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hD)
                (fun hT _ b tl _ hD => ih k0 (Nat.lt_succ_self k0) env _
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) u
                  ⟨tag, live, by subst hT; cases b <;> decide⟩ (hUnch _) hD)

/-- Keyed-mode `LAM × FRC` preserves `keyedRead` at the **exact same fuel** unconditionally! -/
theorem step_lam_frc_keyedRead {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol])
    (fire : RefFire o r f s)
    (hAct : f.action = ⟨.lam, .frc, none⟩)
    (input : keyedRead r v) : keyedRead s v := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (fire.wellFormed wf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .frc := congrArg Action.negative hAct
    subst ha; subst hb
    have hPatch : nativeRhs false .lam .frc = some ((nativeRhs false .lam .frc).getD ⟨[], []⟩) := rfl
    have hRhsEq : rhs = (nativeRhs false .lam .frc).getD ⟨[], []⟩ := by
      have r0 : nativeRhs false .lam .frc = some rhs := by
        cases hBit : o r p n <;> simpa [hBit, oracle_irrelevant_off_fans .lam .frc (by decide)] using rule
      exact Option.some.inj (r0.symm.trans hPatch)
    subst rhs
    let base := r.net.nextId
    let outG := contract nativeSignature r.net p n .lam .frc ((nativeRhs false .lam .frc).getD ⟨[], []⟩)
    let kf1 := labelKey r
    let kf2 := labelKey ⟨outG, frameOf o r p n .lam .frc :: r.past⟩
    let ps : List FanNativeWires.Plug :=
      [(0, .port (base + 0) 1), (1, .port (base + 0) 2), (2, .port (base + 0) 0)]
    let rt : Endpoint → Option Endpoint
      | .pin k => some (.pin k)
      | .port i s =>
        if i = p then if s = 1 then some (.port (base + 0) 1) else if s = 2 then some (.port (base + 0) 2) else none
        else if i = n then if s = 1 then some (.port (base + 0) 0) else none
        else some (.port i s)
    have hWires : ∀ u w, outG.HasWire u w ↔
        (∃ e d, r.net.HasWire e d ∧ rt e = some u ∧ rt d = some w) ∨ ((u, w) ∈ ([] : List Wire) ∨ (w, u) ∈ ([] : List Wire)) := by
      apply pendant_wire_iff reg cut ps [] rfl
      · change ([(.outer (.port (base + 0) 0), .socket 2), (.outer (.port (base + 0) 1), .socket 0),
          (.outer (.port (base + 0) 2), .socket 1)].map FanNativeWires.pack).Perm
          ([(.socket 0, .outer (.port (base + 0) 1)), (.socket 1, .outer (.port (base + 0) 2)),
            (.socket 2, .outer (.port (base + 0) 0))].map FanNativeWires.pack)
        simp only [List.map_cons, List.map_nil, FanNativeWires.flip (.outer _) (.socket _)]
        exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      · intro e mem
        have hNod : (ps.map Prod.fst).Nodup := by simp [ps]
        cases e with
        | pin k => rfl
        | port i s =>
          by_cases ip : i = p
          · subst i
            have hW : ∃ d, r.net.HasWire (.port p s) d := by
              obtain ⟨⟨u, w⟩, mw, hmem⟩ := List.mem_flatMap.mp mem
              rcases List.mem_cons.mp hmem with rfl | h2
              · exact ⟨w, .inl mw⟩
              · obtain rfl := List.mem_singleton.mp h2; exact ⟨u, .inr mw⟩
            obtain ⟨d, edge⟩ := hW
            have hle : s ≤ 2 := FanNativeWires.slot_of_wire reg cut.2.1 edge
            have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
            rcases hcases with rfl | rfl | rfl
            · simp [ContractWire.oldEnd, rt]
            · simp [ContractWire.oldEnd, rt, plugAll_mem_of_nodup hNod (k := 0) (t := .port (base + 0) 1) (by simp [ps])]
            · simp [ContractWire.oldEnd, rt, plugAll_mem_of_nodup hNod (k := 1) (t := .port (base + 0) 2) (by simp [ps])]
          · by_cases ineg : i = n
            · subst i
              have hW : ∃ d, r.net.HasWire (.port n s) d := by
                obtain ⟨⟨u, w⟩, mw, hmem⟩ := List.mem_flatMap.mp mem
                rcases List.mem_cons.mp hmem with rfl | h2
                · exact ⟨w, .inl mw⟩
                · obtain rfl := List.mem_singleton.mp h2; exact ⟨u, .inr mw⟩
              obtain ⟨d, edge⟩ := hW
              have hle : s ≤ 1 := FanNativeWires.slot_of_wire reg cut.2.2.1 edge
              have hcases : s = 0 ∨ s = 1 := by omega
              rcases hcases with rfl | rfl
              · simp [ContractWire.oldEnd, rt, ip]
              · simp [ContractWire.oldEnd, Tag.aux, rt, ip, plugAll_mem_of_nodup hNod (k := 2) (t := .port (base + 0) 0) (by simp [ps])]
            · simp [ContractWire.oldEnd, rt, ip, ineg, plugAll_outer]
    have hMove : ∀ {e d u w}, r.net.HasWire e d → rt e = some u → rt d = some w → outG.HasWire u w :=
      fun hw h1 h2 => (hWires _ _).mpr (.inl ⟨_, _, hw, h1, h2⟩)
    have hBorn : (base + 0, Tag.lam) ∈ outG.nodes :=
      List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (base + j, t))
        (by decide : (0, Tag.lam) ∈ ((nativeRhs false .lam .frc).getD ⟨[], []⟩).nodes))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env₁ env₂ : List Nat) (st : FanContext.Context (Option ForkKey))
        (e z : Endpoint) (u : Term),
        (∀ m, m ≠ p → m < base → positions env₂ m = positions env₁ m) →
        positions env₂ (base + 0) = positions env₁ p →
        RawSocket r.net e → rt e = some z →
        rawRead r.net kf1 k env₁ st e = some u → rawRead outG kf2 k env₂ st z = some u from
      hGen fuel [] [] (fun _ => []) (.pin 0) (.pin 0) v (fun _ _ _ => rfl) rfl rfl rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env₁ env₂ st e z u hEnvOther hEnvP valid hrt hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
        cases target with
        | pin _ => rw [rawRead_succ] at hit; simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, rt, Ne.symm cut.1] at hrt
            obtain ⟨b, rfl⟩ := aux_of reg cut.2.1 w nz
            cases b with
            | true =>
              rw [rawRead_succ, rawMove_of_wire reg kf1 w cut.2.1 st] at hit
              simp [action, classify] at hit
            | false =>
              rw [rawRead_succ, rawMove_of_wire reg kf1 w cut.2.1 st] at hit
              have hW1 : outG.HasWire z (.port (base + 0) 1) := hMove w hrt (by simp [rt])
              have hM1 : rawMove outG kf2 z st = (.binder (base + 0), st) := by
                rw [rawMove_of_wire after kf2 hW1 hBorn st]; rfl
              rw [rawRead_succ, hM1]
              dsimp only
              rw [hEnvP]
              simpa [action, classify] using hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, rt] at hrt
              have hs1 : slot = 1 := aux_unary reg cut.2.2.1 w rfl nz
              subst hs1
              have hOld1 : rawMove r.net kf1 e st = (.follow (.port n 0), st) := by
                rw [rawMove_of_wire reg kf1 w cut.2.2.1 st]; rfl
              rw [rawRead_succ, hOld1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                have hOld2 : rawMove r.net kf1 (.port n 0) st = (.abstraction p, st) := by
                  rw [rawMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st]; rfl
                rw [rawRead_succ, hOld2] at hit; dsimp only at hit
                obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hNew1W : outG.HasWire z (.port (base + 0) 0) :=
                  hMove w hrt (by simp [rt, Ne.symm cut.1])
                have hNew1 : rawMove outG kf2 z st = (.abstraction (base + 0), st) := by
                  rw [rawMove_of_wire after kf2 hNew1W hBorn st]; rfl
                have hEnvOther' : ∀ m, m ≠ p → m < base →
                    positions ((base + 0) :: env₂) m = positions (p :: env₁) m := by
                  intro m hmp hm
                  have hne1 : p ≠ m := hmp.symm
                  have hne2 : base + 0 ≠ m := by omega
                  rw [positions_cons_ne hne1, positions_cons_ne hne2, hEnvOther m hmp hm]
                have hEnvP' : positions ((base + 0) :: env₂) (base + 0) = positions (p :: env₁) p := by
                  rw [positions_cons_eq, positions_cons_eq, hEnvP]
                have rBody := ih k1 (by omega) (p :: env₁) ((base + 0) :: env₂) st
                  (.port p 2) (.port (base + 0) 2) body hEnvOther' hEnvP'
                  ⟨.lam, cut.2.1, by decide⟩ (by simp [rt]) hBody
                rw [rawRead_succ, hNew1]; dsimp only
                rw [rawRead_mono rBody (by omega)]; rfl
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hlt : i < base := r.net.lt_nextId_of_mem live
              have hUnch : ∀ s', rt (.port i s') = some (.port i s') := fun s' => by simp [rt, hp, hn]
              refine rawRead_surviving_step reg after w live
                (hMove w hrt (hUnch slot)) (contract_retains_node live hp hn)
                (hSurv i tag hlt hp hn) (hEnvOther i hp hlt) (fun _ => rfl) hit ?_ ?_ ?_ ?_ ?_ ?_
              · intro hT _ body hB
                have hEO' : ∀ m, m ≠ p → m < base → positions (i :: env₂) m = positions (i :: env₁) m := by
                  intro m hmp hm
                  by_cases him : i = m
                  · subst him; simp [positions_cons_eq, hEnvOther i hp hlt]
                  · simp [positions_cons_ne him, hEnvOther m hmp hm]
                have hEP' : positions (i :: env₂) (base + 0) = positions (i :: env₁) p := by
                  have hne1 : i ≠ p := hp
                  have hne2 : i ≠ base + 0 := by omega
                  rw [positions_cons_ne hne1, positions_cons_ne hne2, hEnvP]
                exact ih k0 (Nat.lt_succ_self k0) (i :: env₁) (i :: env₂) st (.port i 2) (.port i 2) body
                  hEO' hEP' ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hB
              · intro hT _ fn arg hF hA
                exact ⟨ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 0) (.port i 0) fn hEnvOther hEnvP ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hF,
                       ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 1) (.port i 1) arg hEnvOther hEnvP ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA⟩
              · intro hT _ fn arg hF hA
                exact ⟨ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 2) (.port i 2) fn hEnvOther hEnvP ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hF,
                       ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 1) (.port i 1) arg hEnvOther hEnvP ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA⟩
              · intro hT s' hs' hU
                exact ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i s') (.port i s') u hEnvOther hEnvP
                  ⟨tag, live, by rcases hT with rfl | rfl | rfl <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩ (hUnch s') hU
              · intro hT b hD
                exact ih k0 (Nat.lt_succ_self k0) env₁ env₂ _ (.port i 0) (.port i 0) u hEnvOther hEnvP ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hD
              · intro hT _ b tl _ hD
                exact ih k0 (Nat.lt_succ_self k0) env₁ env₂ _
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) u hEnvOther hEnvP ⟨tag, live, by subst hT; cases b <;> decide⟩ (hUnch _) hD

end KeyedCommAndSpreads

/-! ============================================================================
    PART 2 — Scoped-Corridor (Shared-Key) Non-Vacuous `LAM × DUP-`,
             Identity/Vacuous `LAM × DUP-`, Matching `ANN`, Eraser & Outside
    ============================================================================ -/

section ScopedLambdaCopy

private def lamPatch : Net Tag := (nativeRhs false .lam .dupNeg).getD ⟨[], []⟩
private theorem lam_native_patch (choice : Bool) : nativeRhs choice .lam .dupNeg = some lamPatch := by
  cases choice <;> rfl
private abbrev lamOutput (g : Net Tag) (p n : Nat) := contract nativeSignature g p n .lam .dupNeg lamPatch
private abbrev lamRouted (g : Net Tag) (p n : Nat) := route .lam p n g.nextId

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
    (lamOutput g p n).HasWire u v := (lam_wires reg cut _ _).mpr (.inl ⟨e, d, w, h1, h2⟩)

private theorem lam_born {g : Net Tag} {i : Nat} {t : Tag} (m : (i, t) ∈ lamPatch.nodes) :
    (g.nextId + i, t) ∈ (lamOutput g p n).nodes :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun (j, t) => (g.nextId + j, t)) m)

private theorem lam_copy_node (g : Net Tag) (p n : Nat) (b : Bool) :
    (g.nextId + b.toNat, Tag.lam) ∈ (lamOutput g p n).nodes := by apply lam_born; cases b <;> decide
private theorem lam_binder_front_node (g : Net Tag) (p n : Nat) :
    (g.nextId + 2, Tag.dupPos) ∈ (lamOutput g p n).nodes := by apply lam_born; decide
private theorem lam_body_front_node (g : Net Tag) (p n : Nat) :
    (g.nextId + 3, Tag.dupNeg) ∈ (lamOutput g p n).nodes := by apply lam_born; decide

private theorem lam_binder_grid_wire {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg) (b : Bool) :
    (lamOutput g p n).HasWire (.port (g.nextId + b.toNat) 1) (.port (g.nextId + 2) (b.toNat + 1)) :=
  (lam_wires reg cut _ _).mpr (.inr ⟨b.toNat, 0, by cases b <;> decide, by decide, .inl ⟨rfl, rfl⟩⟩)

private theorem lam_body_grid_wire {g : Net Tag} (reg : Regular g)
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg) (b : Bool) :
    (lamOutput g p n).HasWire (.port (g.nextId + b.toNat) 2) (.port (g.nextId + 3) (b.toNat + 1)) :=
  (lam_wires reg cut _ _).mpr (.inr ⟨b.toNat, 1, by cases b <;> decide, by decide, .inl ⟨rfl, rfl⟩⟩)

private theorem lam_unchanged {g : Net Tag} {p n i : Nat} (hp : i ≠ p) (hn : i ≠ n) (s : Nat) :
    lamRouted g p n (.port i s) = some (.port i s) := by simp [lamRouted, route, hp, hn]

private theorem lam_binder_route {g : Net Tag} {p n : Nat} :
    lamRouted g p n (.port p 1) = some (.port (g.nextId + 2) 0) := by simp [lamRouted, route]

private theorem lam_body_route {g : Net Tag} {p n : Nat} :
    lamRouted g p n (.port p 2) = some (.port (g.nextId + 3) 0) := by simp [lamRouted, route]

private theorem lam_arm_route {g : Net Tag} {p n : Nat} (ne : p ≠ n) (b : Bool) :
    lamRouted g p n (.port n (b.toNat + 1)) = some (.port (g.nextId + b.toNat) 0) := by
  cases b <;> simp [lamRouted, route, Ne.symm ne]

/-- Track 27D vacuous `LAM × DUP-` check (`λ_. M`). -/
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

/-- Track 28I unique-key `LAM × DUP-` check (strictly subsumed by `isScopedKeyLambdaCopy`!). -/
def isUniqueKeyLambdaCopy (r : RefState) (f : Frame) : Bool :=
  f.action == lambdaCopy &&
  let k := labelKey r f.negativeId .dupNeg
  r.net.nodes.all fun (i, tag) =>
    i == f.negativeId || !nativeFan tag || labelKey r i tag != k

/-! ### 2.1 Scoped-Corridor (Shared-Key) Non-Vacuous `LAM × DUP-` -/

/-- Scoped environment-and-stack invariant generalizing Track 28I's `CopyInv` with an escaped-scope
    barrier `Out : Endpoint → Prop` (allowing arbitrary shared-key `.dupPos`/`.dupNeg` fans outside
    the binder path of `p`, such as copying `λy. g (g y)` in `C2 C2` while `λg`'s `.dupPos` shares
    the exact same `ForkKey`!). -/
private def ScopedCopyInv [DecidableEq K] (bound p : Nat) (kN : K) (Out : Endpoint → Prop)
    (e : Endpoint) (env₁ env₂ : List Nat) (st : FanContext.Context K) : Prop :=
  (∀ m, m ≠ p → m < bound → positions env₂ m = positions env₁ m) ∧
  (positions env₁ p = [] → positions env₂ bound = [] ∧ positions env₂ (bound + 1) = []) ∧
  (¬ Out e → ∀ idx, positions env₁ p = [idx] →
    ∃ b : Bool, positions env₂ (bound + b.toNat) = [idx] ∧ ∃ tail, st kN = b :: tail)

private theorem scopedCopyInv_weaken [DecidableEq K] {bound p : Nat} {kN : K} {Out : Endpoint → Prop}
    {e c : Endpoint} {env₁ env₂ : List Nat} {st st' : FanContext.Context K}
    (hInv : ScopedCopyInv bound p kN Out e env₁ env₂ st)
    (hSt : st' kN = st kN) (hClosed : Out e → Out c) :
    ScopedCopyInv bound p kN Out c env₁ env₂ st' := by
  rcases hInv with ⟨hO, hN, hS⟩
  refine ⟨hO, hN, fun hNotOut idx hIdx => ?_⟩
  obtain ⟨b, hb, tail, hst⟩ := hS (fun he => hNotOut (hClosed he)) idx hIdx
  exact ⟨b, hb, tail, hSt.trans hst⟩

private theorem scopedCopyInv_escape [DecidableEq K] {bound p : Nat} {kN : K} {Out : Endpoint → Prop}
    {e c : Endpoint} {env₁ env₂ : List Nat} {st st' : FanContext.Context K}
    (hInv : ScopedCopyInv bound p kN Out e env₁ env₂ st) (hOut : Out c) :
    ScopedCopyInv bound p kN Out c env₁ env₂ st' :=
  ⟨hInv.1, hInv.2.1, fun hNot => (hNot hOut).elim⟩

private theorem scopedCopyInv_push_other [DecidableEq K] {bound p j : Nat} {kN : K}
    {Out : Endpoint → Prop} {e c : Endpoint} {env₁ env₂ : List Nat} {st : FanContext.Context K}
    (hInv : ScopedCopyInv bound p kN Out e env₁ env₂ st)
    (hjp : j ≠ p) (hjlt : j < bound) (hClosed : Out e → Out c) :
    ScopedCopyInv bound p kN Out c (j :: env₁) (j :: env₂) st := by
  rcases hInv with ⟨hOther, hNil, hOne⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m hmp hmlt
    by_cases hjm : j = m
    · subst hjm; simp [positions_cons_eq, hOther j hjp hjlt]
    · simp [positions_cons_ne hjm, hOther m hmp hmlt]
  · intro hEmpty
    rw [positions_cons_ne hjp] at hEmpty
    have hE1 : positions env₁ p = [] := by
      cases hp : positions env₁ p with | nil => rfl | cons _ _ => simp [hp] at hEmpty
    have ⟨h0, h1⟩ := hNil hE1
    have hne0 : j ≠ bound := by omega
    have hne1 : j ≠ bound + 1 := by omega
    simp [positions_cons_ne hne0, positions_cons_ne hne1, h0, h1]
  · intro hNotOut idx hSingle
    rw [positions_cons_ne hjp] at hSingle
    cases hp : positions env₁ p with
    | nil => simp [hp] at hSingle
    | cons idx0 tl =>
      cases tl with
      | cons _ _ => simp [hp] at hSingle
      | nil =>
        simp only [hp, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hSingle
        obtain ⟨b, hPosB, tail, hSt⟩ := hOne (fun he => hNotOut (hClosed he)) idx0 hp
        have hneb : j ≠ bound + b.toNat := by omega
        refine ⟨b, ?_, tail, hSt⟩
        rw [positions_cons_ne hneb, hPosB]; simp [hSingle]

private theorem scopedCopyInv_push_copy [DecidableEq K] {bound p : Nat} {kN : K}
    {Out : Endpoint → Prop} {e c : Endpoint} (b : Bool)
    {env₁ env₂ : List Nat} {st : FanContext.Context K}
    (hInv : ScopedCopyInv bound p kN Out e env₁ env₂ st) :
    ScopedCopyInv bound p kN Out c (p :: env₁) ((bound + b.toNat) :: env₂) (FanContext.push kN b st) := by
  rcases hInv with ⟨hOther, hNil, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m hmp hmlt
    have hne1 : p ≠ m := hmp.symm
    have hne2 : bound + b.toNat ≠ m := by omega
    simp [positions_cons_ne hne1, positions_cons_ne hne2, hOther m hmp hmlt]
  · intro hEmpty; rw [positions_cons_eq] at hEmpty; cases hEmpty
  · intro _ idx hSingle
    rw [positions_cons_eq] at hSingle
    cases hp : positions env₁ p with
    | cons _ _ => simp [hp] at hSingle
    | nil =>
      simp only [hp, List.map_nil, List.cons.injEq, and_true] at hSingle
      subst hSingle
      have ⟨h0, h1⟩ := hNil hp
      refine ⟨b, ?_, st kN, by simp [FanContext.push]⟩
      rw [positions_cons_eq]
      cases b with | false => simpa using h0 | true => simpa using h1

/-- **Core Scoped-Corridor (Shared-Key) `LAM × DUP-` Theorem (`scopedKey_lambdaCopy_rawRead`)**:
    Strictly generalizes Track 28I's `uniqueKey_lambdaCopy_rawRead` by allowing OTHER resident fans
    to carry the exact same `ForkKey` as `n`, provided their read-direction descendants form an
    escaped barrier `Out` that cannot reach `(.port p 1)`! -/
theorem scopedKey_lambdaCopy_rawRead [DecidableEq K]
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (cut : ActiveAt nativeSignature g p n .lam .dupNeg)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (Out : Endpoint → Prop)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (hKey2 : keyFn₂ (g.nextId + 2) .dupPos = keyFn₁ n .dupNeg)
    (hKey3 : keyFn₂ (g.nextId + 3) .dupNeg = keyFn₁ n .dupNeg)
    (hOutNoBinder : ∀ e, Out e → ¬ g.HasWire e (.port p 1))
    (hOutFanNeg : ∀ i, (i, .dupNeg) ∈ g.nodes → i ≠ n → keyFn₁ i .dupNeg = keyFn₁ n .dupNeg → Out (.port i 0))
    (hOutFanPos : ∀ i, (i, .dupPos) ∈ g.nodes → keyFn₁ i .dupPos = keyFn₁ n .dupNeg →
      Out (.port i 1) ∧ Out (.port i 2))
    (hOutStep : ∀ e i slot tag c, Out e → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      ((tag = .lam ∧ slot = 0 ∧ c = .port i 2) ∨
       (tag = .app ∧ slot = 2 ∧ (c = .port i 0 ∨ c = .port i 1)) ∨
       (tag = .lapp ∧ slot = 0 ∧ (c = .port i 2 ∨ c = .port i 1)) ∨
       ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) ∧ ((slot = 0 ∧ c = .port i 1) ∨ (slot = 1 ∧ c = .port i 0))) ∨
       (tag = .dupNeg ∧ (slot = 1 ∨ slot = 2) ∧ c = .port i 0) ∨
       (tag = .dupPos ∧ slot = 0 ∧ (c = .port i 1 ∨ c = .port i 2))) → Out c)
    (fuel : Nat) (env₁ env₂ : List Nat) (st : FanContext.Context K)
    (e z : Endpoint) (v : Term)
    (hInv : ScopedCopyInv g.nextId p (keyFn₁ n .dupNeg) Out e env₁ env₂ st)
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
      | pin _ => rw [rawRead_succ] at hit; simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        by_cases obj : i = p
        · subst i
          have nz : slot ≠ 0 := by
            rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
            simp [eq, lamRouted, route, Ne.symm cut.1] at transport
          obtain ⟨b, rfl⟩ := aux_of reg cut.2.1 w nz
          cases b with
          | true =>
            rw [rawRead_succ, rawMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
            simp [action, classify] at hit
          | false =>
            rw [rawRead_succ, rawMove_of_wire reg keyFn₁ w cut.2.1 st] at hit
            change (match positions env₁ p with | [i] => some (.var i) | _ => none) = some v at hit
            cases hpos : positions env₁ p with
            | nil => simp [hpos] at hit
            | cons idx tl =>
              cases tl with
              | cons _ _ => simp [hpos] at hit
              | nil =>
                rw [hpos] at hit; cases hit
                have hNotOut : ¬ Out e := fun hO => hOutNoBinder e hO w
                obtain ⟨br, hPosBr, tail, hStBr⟩ := hInv.2.2 hNotOut idx hpos
                have hWire2 := lam_move reg cut w transport lam_binder_route
                have hMove1 := rawMove_of_wire after keyFn₂ hWire2 (lam_binder_front_node g p n) st
                simp only [action, hKey2, hStBr] at hMove1
                have hWire3 := (lam_binder_grid_wire reg cut br).symm
                have hMove2 : ∀ st', rawMove (lamOutput g p n) keyFn₂
                    (.port (g.nextId + 2) (br.toNat + 1)) st' =
                    (.binder (g.nextId + br.toNat), st') := by
                  intro st'; rw [rawMove_of_wire after keyFn₂ hWire3 (lam_copy_node g p n br) st']; rfl
                have hFuel : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
                have hSlot : (if br = true then 2 else 1) = br.toNat + 1 := by cases br <;> rfl
                rw [hFuel, rawRead_succ, hMove1]; dsimp only
                rw [hSlot, rawRead_succ, hMove2]; simp [hPosBr]
        · by_cases fan : i = n
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
              simp [eq, lamRouted, route] at transport
            obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
            have hOld1 : rawMove g keyFn₁ e st =
                (.follow (.port n 0), FanContext.push (keyFn₁ n .dupNeg) b st) := by
              rw [rawMove_of_wire reg keyFn₁ w cut.2.2.1 st]; cases b <;> rfl
            have hOld2 : ∀ st', rawMove g keyFn₁ (.port n 0) st' = (.abstraction p, st') := by
              intro st'; rw [rawMove_of_wire reg keyFn₁ cut.2.2.2.2.2.symm cut.2.1 st']; rfl
            rw [rawRead_succ, hOld1] at hit; dsimp only at hit
            cases k with
            | zero => cases hit
            | succ k1 =>
              rw [rawRead_succ, hOld2] at hit; dsimp only at hit
              obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hNew1 : rawMove (lamOutput g p n) keyFn₂ z st =
                  (.abstraction (g.nextId + b.toNat), st) := by
                rw [rawMove_of_wire after keyFn₂ (lam_move reg cut w transport (lam_arm_route cut.1 b))
                  (lam_copy_node g p n b) st]; rfl
              have hNew2 : rawMove (lamOutput g p n) keyFn₂ (.port (g.nextId + b.toNat) 2) st =
                  (.follow (.port (g.nextId + 3) 0), FanContext.push (keyFn₁ n .dupNeg) b st) := by
                rw [rawMove_of_wire after keyFn₂ (lam_body_grid_wire reg cut b) (lam_body_front_node g p n) st, hKey3]
                cases b <;> rfl
              have hRec := ih k1 (by omega) (p :: env₁) ((g.nextId + b.toNat) :: env₂)
                (FanContext.push (keyFn₁ n .dupNeg) b st) (.port p 2) (.port (g.nextId + 3) 0) body
                (scopedCopyInv_push_copy b hInv) ⟨.lam, cut.2.1, by decide⟩ lam_body_route hBody
              have hFuel : 2 * (k1 + 1 + 1) = (2 * k1 + 2) + 1 + 1 := by omega
              rw [hFuel, rawRead_succ, hNew1]; dsimp only
              rw [rawRead_succ, hNew2]; dsimp only
              rw [rawRead_mono hRec (by omega)]; rfl
          · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
            have hlt : i < g.nextId := g.lt_nextId_of_mem live
            have hUnch : ∀ s', lamRouted g p n (.port i s') = some (.port i s') := fun s' => lam_unchanged obj fan s'
            have hFuel : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
            rw [hFuel]
            refine rawRead_surviving_step reg after w live
              (lam_move reg cut w transport (hUnch slot)) (contract_retains_node live obj fan)
              (hKeySurv i tag hlt obj fan) (hInv.1 i obj hlt) (fun _ => rfl) hit ?_ ?_ ?_ ?_ ?_ ?_
            · intro hT hS body hB
              exact rawRead_mono (ih k (Nat.lt_succ_self k) (i :: env₁) (i :: env₂) st (.port i 2) (.port i 2) body
                (scopedCopyInv_push_other hInv obj hlt (fun hO => hOutStep e i slot tag (.port i 2) hO w live obj fan (.inl ⟨hT, hS, rfl⟩)))
                ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hB) (by omega)
            · intro hT hS fn arg hF hA
              exact ⟨rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i 0) (.port i 0) fn
                       (scopedCopyInv_weaken hInv rfl (fun hO => hOutStep e i slot tag (.port i 0) hO w live obj fan (.inr (.inl ⟨hT, hS, .inl rfl⟩))))
                       ⟨tag, live, by subst hT; decide⟩ (hUnch 0) hF) (by omega),
                     rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i 1) (.port i 1) arg
                       (scopedCopyInv_weaken hInv rfl (fun hO => hOutStep e i slot tag (.port i 1) hO w live obj fan (.inr (.inl ⟨hT, hS, .inr rfl⟩))))
                       ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA) (by omega)⟩
            · intro hT hS fn arg hF hA
              exact ⟨rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i 2) (.port i 2) fn
                       (scopedCopyInv_weaken hInv rfl (fun hO => hOutStep e i slot tag (.port i 2) hO w live obj fan (.inr (.inr (.inl ⟨hT, hS, .inl rfl⟩)))))
                       ⟨tag, live, by subst hT; decide⟩ (hUnch 2) hF) (by omega),
                     rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i 1) (.port i 1) arg
                       (scopedCopyInv_weaken hInv rfl (fun hO => hOutStep e i slot tag (.port i 1) hO w live obj fan (.inr (.inr (.inl ⟨hT, hS, .inr rfl⟩)))))
                       ⟨tag, live, by subst hT; decide⟩ (hUnch 1) hA) (by omega)⟩
            · intro hT s' hs' hU
              have hStepU : Out e → Out (.port i s') := fun hO =>
                hOutStep e i slot tag (.port i s') hO w live obj fan
                  (.inr (.inr (.inr (.inl ⟨hT, by
                    rcases hs' with ⟨h0, rfl⟩ | ⟨h1, rfl⟩
                    · exact .inl ⟨h0, rfl⟩
                    · exact .inr ⟨h1, rfl⟩⟩))))
              exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ st (.port i s') (.port i s') v
                (scopedCopyInv_weaken hInv rfl hStepU)
                ⟨tag, live, by rcases hT with rfl | rfl | rfl <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩ (hUnch s') hU) (by omega)
            · intro hT b hD
              subst hT
              have hInv' : ScopedCopyInv g.nextId p (keyFn₁ n .dupNeg) Out (.port i 0) env₁ env₂
                  (FanContext.push (keyFn₁ i .dupNeg) b st) := by
                by_cases hEqK : keyFn₁ i .dupNeg = keyFn₁ n .dupNeg
                · exact scopedCopyInv_escape hInv (hOutFanNeg i live fan hEqK)
                · have hSlot : slot = 1 ∨ slot = 2 := by
                    have hle := FanNativeWires.slot_of_wire reg live w.symm
                    have hnz : slot ≠ 0 := by
                      rintro rfl
                      rw [rawRead_succ, rawMove_of_wire reg keyFn₁ w live st] at hit
                      simp [action, classify] at hit
                    change slot ≤ 2 at hle; omega
                  exact scopedCopyInv_weaken hInv (by simp [FanContext.push, Ne.symm hEqK])
                    (fun hO => hOutStep e i slot .dupNeg (.port i 0) hO w live obj fan (.inr (.inr (.inr (.inr (.inl ⟨rfl, hSlot, rfl⟩))))))
              exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _ (.port i 0) (.port i 0) v
                hInv' ⟨.dupNeg, live, by decide⟩ (hUnch 0) hD) (by omega)
            · intro hT hS b tl _ hD
              subst hT
              have hInv' : ScopedCopyInv g.nextId p (keyFn₁ n .dupNeg) Out (.port i (if b then 2 else 1)) env₁ env₂
                  (fun l => if l = keyFn₁ i .dupPos then tl else st l) := by
                by_cases hEqK : keyFn₁ i .dupPos = keyFn₁ n .dupNeg
                · have hO := hOutFanPos i live hEqK
                  cases b <;> exact scopedCopyInv_escape hInv (by first | exact hO.1 | exact hO.2)
                · exact scopedCopyInv_weaken hInv (by simp [Ne.symm hEqK])
                    (fun hO => hOutStep e i slot .dupPos (.port i (if b then 2 else 1)) hO w live obj fan
                      (.inr (.inr (.inr (.inr (.inr ⟨rfl, hS, by cases b <;> simp⟩))))))
              exact rawRead_mono (ih k (Nat.lt_succ_self k) env₁ env₂ _
                (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) v
                hInv' ⟨.dupPos, live, by cases b <;> decide⟩ (hUnch _) hD) (by omega)

/-- Read-direction successors of `e` avoiding contracted pair `(p, n)`. -/
def readStepAway (g : Net Tag) (p n : Nat) (e : Endpoint) : List Endpoint :=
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

/-- Seed escaped endpoints for all OTHER resident fans carrying `n`'s exact `ForkKey`. -/
def escapedSeeds (r : RefState) (n : Nat) : List Endpoint :=
  let k := labelKey r n .dupNeg
  r.net.nodes.flatMap fun (i, tag) =>
    if i == n then []
    else if tag == .dupNeg && labelKey r i .dupNeg == k then [.port i 0]
    else if tag == .dupPos && labelKey r i .dupPos == k then [.port i 1, .port i 2]
    else []

private def expandEndpoints (g : Net Tag) (p n : Nat) : Nat → List Endpoint → List Endpoint
  | 0, acc => acc
  | k + 1, acc =>
    let added := (acc.flatMap (readStepAway g p n)).filter (fun x => !acc.contains x)
    if added.isEmpty then acc else expandEndpoints g p n k (acc ++ added.eraseDups)

/-- Executable scoped-corridor (shared-key) `LAM × DUP-` checker:
    strictly generalizes Track 28I's `isUniqueKeyLambdaCopy`! -/
def isScopedKeyLambdaCopy (r : RefState) (f : Frame) : Bool :=
  if f.action == lambdaCopy then
    let p := f.positiveId
    let n := f.negativeId
    let seeds := escapedSeeds r n
    let esc := expandEndpoints r.net p n (3 * r.net.nodes.length + 2) seeds
    seeds.all (esc.contains ·) &&
    esc.all (fun e => (readStepAway r.net p n e).all (esc.contains ·)) &&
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
      · simp [hin]
        cases tag <;> simp_all
  have hExpEmpty : ∀ m, expandEndpoints r.net f.positiveId f.negativeId m [] = [] := by
    intro m; cases m <;> rfl
  unfold isScopedKeyLambdaCopy
  simp [hAct, hSeedsEmpty, hExpEmpty]

/-- **Step-Level Shared-Key `LAM × DUP-` (`step_scopedKey_lambdaCopy_keyedRead`)**:
    Discharges BOTH unique-key AND shared-key non-vacuous `LAM × DUP-` steps! -/
theorem step_scopedKey_lambdaCopy_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (scB : isScopedKeyLambdaCopy r f = true)
    (input : keyedRead r v) : keyedRead s v := by
  unfold isScopedKeyLambdaCopy at scB
  split at scB
  · next hActB =>
    have hAct : f.action = lambdaCopy := beq_iff_eq.mp hActB
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, bne_iff_ne] at scB
    rcases scB with ⟨⟨hSeedsIn, hClosed⟩, hNoBind⟩
    have hWf := reference_compiled_wellFormed ct pre
    have hReg := Regular.of_wellFormed hWf
    have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
        labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
    have hK2 : labelKey s (r.net.nextId + 2) .dupPos = labelKey r f.negativeId .dupNeg :=
      labelKey_negFan_born ct pre fire (a := .lam) (rhs := lamPatch)
        (congrArg Action.positive hAct) (by decide) (congrArg Action.negative hAct)
        (by decide) (lam_native_patch false) (by decide)
    have hK3 : labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg :=
      labelKey_negFan_born ct pre fire (a := .lam) (rhs := lamPatch)
        (congrArg Action.positive hAct) (by decide) (congrArg Action.negative hAct)
        (by decide) (lam_native_patch false) (by decide)
    let esc := expandEndpoints r.net f.positiveId f.negativeId (3 * r.net.nodes.length + 2) (escapedSeeds r f.negativeId)
    let Out : Endpoint → Prop := fun e => e ∈ esc
    have hNoB : ∀ e, Out e → ¬ r.net.HasWire e (.port f.positiveId 1) := by
      intro e he hw
      exact hNoBind e he (ReadbackSockets.mate_of_wire hReg hw)
    have hFanNeg : ∀ i, (i, .dupNeg) ∈ r.net.nodes → i ≠ f.negativeId →
        labelKey r i .dupNeg = labelKey r f.negativeId .dupNeg → Out (.port i 0) := by
      intro i hmem hne hkeq
      apply hSeedsIn
      unfold escapedSeeds
      exact List.mem_flatMap.mpr ⟨(i, .dupNeg), hmem, by simp [hne, hkeq]⟩
    have hFanPos : ∀ i, (i, .dupPos) ∈ r.net.nodes →
        labelKey r i .dupPos = labelKey r f.negativeId .dupNeg →
        Out (.port i 1) ∧ Out (.port i 2) := by
      intro i hmem hkeq
      cases fire with
      | @fire p n a b rhs cut rule =>
        have hb : b = .dupNeg := congrArg Action.negative hAct
        subst hb
        have hne : i ≠ n := by rintro rfl; cases hReg.tag_eq hmem cut.2.2.1
        constructor <;> (
          apply hSeedsIn
          unfold escapedSeeds
          exact List.mem_flatMap.mpr ⟨(i, .dupPos), hmem, by simp [frameOf, hne, hkeq]⟩)
    have hStep : ∀ e i slot tag c, Out e → r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes →
        i ≠ f.positiveId → i ≠ f.negativeId →
        ((tag = .lam ∧ slot = 0 ∧ c = .port i 2) ∨
         (tag = .app ∧ slot = 2 ∧ (c = .port i 0 ∨ c = .port i 1)) ∨
         (tag = .lapp ∧ slot = 0 ∧ (c = .port i 2 ∨ c = .port i 1)) ∨
         ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) ∧ ((slot = 0 ∧ c = .port i 1) ∨ (slot = 1 ∧ c = .port i 0))) ∨
         (tag = .dupNeg ∧ (slot = 1 ∨ slot = 2) ∧ c = .port i 0) ∨
         (tag = .dupPos ∧ slot = 0 ∧ (c = .port i 1 ∨ c = .port i 2))) → Out c := by
      intro e i slot tag c he hw hlive hp hn hcase
      apply hClosed e he c
      unfold readStepAway
      rw [ReadbackSockets.mate_of_wire hReg hw]
      have hne : (i == f.positiveId || i == f.negativeId) = false := by simp [hp, hn]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, ReadbackSockets.label_of_mem hReg hlive]
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ |
          ⟨rfl | rfl | rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl | rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ <;>
        simp
    cases fire with
    | @fire p n a b rhs cut rule =>
      have ha : a = .lam := congrArg Action.positive hAct
      have hb : b = .dupNeg := congrArg Action.negative hAct
      subst ha; subst hb
      rw [lam_native_patch] at rule
      cases rule
      obtain ⟨fuel, hit⟩ := input
      exact ⟨2 * fuel, scopedKey_lambdaCopy_rawRead hWf cut (labelKey r) _ Out
        hSurv hK2 hK3 hNoB hFanNeg hFanPos hStep fuel [] [] (fun _ => []) (.pin 0) (.pin 0) v
        ⟨fun _ _ _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ h => by simp [positions] at h⟩
        rfl rfl hit⟩
  · cases scB

/-! ### 2.2 Identity `LAM × DUP-`, Vacuous `LAM × DUP-`, Matching `ANN`, Outside & Eraser -/

theorem step_identity_lambdaCopy_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (identB : isIdentityLambdaCopy f = true)
    (input : keyedRead r v) : keyedRead s v := by
  unfold isIdentityLambdaCopy at identB
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at identB
  rcases identB with ⟨hAct, hIdent⟩
  have hBefore : f.before = r.net := by cases fire; rfl
  rw [hBefore] at hIdent
  have hWf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed hWf
  have after := Regular.of_wellFormed (fire.wellFormed hWf)
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK2 : labelKey s (r.net.nextId + 2) .dupPos = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (a := .lam) (rhs := lamPatch)
      (congrArg Action.positive hAct) (by decide) (congrArg Action.negative hAct)
      (by decide) (lam_native_patch false) (by decide)
  have hK3 : labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (a := .lam) (rhs := lamPatch)
      (congrArg Action.positive hAct) (by decide) (congrArg Action.negative hAct)
      (by decide) (lam_native_patch false) (by decide)
  have hKeyMatch : labelKey s (r.net.nextId + 2) .dupPos = labelKey s (r.net.nextId + 3) .dupNeg :=
    hK2.trans hK3.symm
  cases fire with
  | @fire p n a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .dupNeg := congrArg Action.negative hAct
    subst ha; subst hb
    rw [lam_native_patch] at rule
    cases rule
    have hIdentP : r.net.HasWire (.port p 1) (.port p 2) := hIdent
    let kf1 := labelKey r
    let kf2 := labelKey ⟨lamOutput r.net p n, frameOf o r p n .lam .dupNeg :: r.past⟩
    obtain ⟨fuel, hit⟩ := input
    refine ⟨2 * fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env₁ env₂ : List Nat) (st : FanContext.Context (Option ForkKey))
        (e z : Endpoint) (u : Term),
        (∀ m, m ≠ p → m < r.net.nextId → positions env₂ m = positions env₁ m) →
        (∀ x ∈ env₂, x < r.net.nextId) →
        RawSocket r.net e → e ≠ .port p 2 → lamRouted r.net p n e = some z →
        rawRead r.net kf1 k env₁ st e = some u → rawRead (lamOutput r.net p n) kf2 (2 * k) env₂ st z = some u from
      hGen fuel [] [] (fun _ => []) (.pin 0) (.pin 0) v (fun _ _ _ => rfl) (fun _ hm => nomatch hm)
        rfl (by intro eq; cases eq) rfl hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env₁ env₂ st e z u hEnv hBnd valid notBody transport hit
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected hWf valid
        cases target with
        | pin _ => rw [rawRead_succ] at hit; simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases obj : i = p
          · subst i
            have nz : slot ≠ 0 := by
              rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
              simp [eq, lamRouted, route, Ne.symm cut.1] at transport
            obtain ⟨b, rfl⟩ := aux_of reg cut.2.1 w nz
            cases b with
            | false => exact (notBody (other_unique reg w.symm hIdent)).elim
            | true => rw [rawRead_succ, rawMove_of_wire reg kf1 w cut.2.1 st] at hit; simp [action, classify] at hit
          · by_cases fan : i = n
            · subst i
              have nz : slot ≠ 0 := by
                rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                simp [eq, lamRouted, route] at transport
              obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
              have hM1 : rawMove r.net kf1 e st = (.follow (.port n 0), FanContext.push (kf1 n .dupNeg) b st) := by
                rw [rawMove_of_wire reg kf1 w cut.2.2.1 st]; cases b <;> rfl
              have hM2 : ∀ st', rawMove r.net kf1 (.port n 0) st' = (.abstraction p, st') := fun st' => by
                rw [rawMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st']; rfl
              have hM3 : ∀ st', rawMove r.net kf1 (.port p 2) st' = (.binder p, st') := fun st' => by
                rw [rawMove_of_wire reg kf1 hIdentP.symm cut.2.1 st']; rfl
              rw [rawRead_succ, hM1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawRead_succ, hM2] at hit; dsimp only at hit
                cases k1 with
                | zero => obtain ⟨_, hB, _⟩ := Option.map_eq_some_iff.mp hit; cases hB
                | succ k2 =>
                  obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                  rw [rawRead_succ, hM3] at hBody; simp only at hBody
                  have hBEq : body = .var 0 := by
                    rw [positions_cons_eq] at hBody
                    cases hpe : positions env₁ p with
                    | nil => simp [hpe] at hBody; exact hBody.symm
                    | cons _ _ => simp [hpe] at hBody
                  subst hBEq
                  have hN1 : rawMove (lamOutput r.net p n) kf2 z st = (.abstraction (r.net.nextId + b.toNat), st) := by
                    rw [rawMove_of_wire after kf2 (lam_move reg cut w transport (lam_arm_route cut.1 b)) (lam_copy_node r.net p n b) st]; rfl
                  have hN2 : rawMove (lamOutput r.net p n) kf2 (.port (r.net.nextId + b.toNat) 2) st =
                      (.follow (.port (r.net.nextId + 3) 0), FanContext.push (kf2 (r.net.nextId + 3) .dupNeg) b st) := by
                    rw [rawMove_of_wire after kf2 (lam_body_grid_wire reg cut b) (lam_body_front_node r.net p n) st]; cases b <;> rfl
                  have hN3W : (lamOutput r.net p n).HasWire (.port (r.net.nextId + 3) 0) (.port (r.net.nextId + 2) 0) :=
                    lam_move reg cut hIdent.symm lam_body_route lam_binder_route
                  have hN3 := rawMove_of_wire after kf2 hN3W (lam_binder_front_node r.net p n)
                    (FanContext.push (kf2 (r.net.nextId + 3) .dupNeg) b st)
                  have hKM : kf2 (r.net.nextId + 2) .dupPos = kf2 (r.net.nextId + 3) .dupNeg := hKeyMatch
                  simp only [action, hKM, FanContext.push, ↓reduceIte] at hN3
                  have hN4 : ∀ st', rawMove (lamOutput r.net p n) kf2 (.port (r.net.nextId + 2) (b.toNat + 1)) st' =
                      (.binder (r.net.nextId + b.toNat), st') := fun st' => by
                    rw [rawMove_of_wire after kf2 (lam_binder_grid_wire reg cut b).symm (lam_copy_node r.net p n b) st']; rfl
                  have hNil : positions env₂ (r.net.nextId + b.toNat) = [] :=
                    positions_nil_of_forall_ne (fun x hx => by have := hBnd x hx; omega)
                  have hFuel : 2 * (k2 + 1 + 1 + 1) = (2 * k2 + 2) + 1 + 1 + 1 + 1 := by omega
                  have hSlot : (if b = true then 2 else 1) = b.toNat + 1 := by cases b <;> rfl
                  rw [hFuel, rawRead_succ, hN1]; dsimp only
                  rw [rawRead_succ, hN2]; dsimp only
                  rw [rawRead_succ, hN3]; dsimp only
                  rw [hSlot, rawRead_succ, hN4]; simp [positions_cons_eq, hNil]
            · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
              have hlt : i < r.net.nextId := r.net.lt_nextId_of_mem live
              have hUnch : ∀ s', lamRouted r.net p n (.port i s') = some (.port i s') := fun s' => lam_unchanged obj fan s'
              have hNotB : ∀ s', Endpoint.port i s' ≠ .port p 2 := fun _ eq => obj (Endpoint.port.inj eq).1
              have hFuel : 2 * (k0 + 1) = (2 * k0 + 1) + 1 := by omega
              rw [hFuel]
              refine rawRead_surviving_step reg after w live
                (lam_move reg cut w transport (hUnch slot)) (contract_retains_node live obj fan)
                (hSurv i tag hlt obj fan) (hEnv i obj hlt) (fun _ => rfl) hit ?_ ?_ ?_ ?_ ?_ ?_
              · intro hT _ body hB
                have hEnv' : ∀ m, m ≠ p → m < r.net.nextId → positions (i :: env₂) m = positions (i :: env₁) m := by
                  intro m hmp hm; by_cases him : i = m
                  · subst him; simp [positions_cons_eq, hEnv i obj hlt]
                  · simp [positions_cons_ne him, hEnv m hmp hm]
                have hBnd' : ∀ x ∈ i :: env₂, x < r.net.nextId := by
                  intro x hx; rcases List.mem_cons.mp hx with rfl | htl; exact hlt; exact hBnd x htl
                exact rawRead_mono (ih k0 (Nat.lt_succ_self k0) (i :: env₁) (i :: env₂) st (.port i 2) (.port i 2) body
                  hEnv' hBnd' ⟨tag, live, by subst hT; decide⟩ (hNotB 2) (hUnch 2) hB) (by omega)
              · intro hT _ fn arg hF hA
                exact ⟨rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 0) (.port i 0) fn hEnv hBnd ⟨tag, live, by subst hT; decide⟩ (hNotB 0) (hUnch 0) hF) (by omega),
                       rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 1) (.port i 1) arg hEnv hBnd ⟨tag, live, by subst hT; decide⟩ (hNotB 1) (hUnch 1) hA) (by omega)⟩
              · intro hT _ fn arg hF hA
                exact ⟨rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 2) (.port i 2) fn hEnv hBnd ⟨tag, live, by subst hT; decide⟩ (hNotB 2) (hUnch 2) hF) (by omega),
                       rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 1) (.port i 1) arg hEnv hBnd ⟨tag, live, by subst hT; decide⟩ (hNotB 1) (hUnch 1) hA) (by omega)⟩
              · intro hT s' hs' hU
                exact rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i s') (.port i s') u hEnv hBnd
                  ⟨tag, live, by rcases hT with rfl | rfl | rfl <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩ (hNotB s') (hUnch s') hU) (by omega)
              · intro hT b hD
                exact rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ _ (.port i 0) (.port i 0) u hEnv hBnd ⟨tag, live, by subst hT; decide⟩ (hNotB 0) (hUnch 0) hD) (by omega)
              · intro hT _ b tl _ hD
                exact rawRead_mono (ih k0 (Nat.lt_succ_self k0) env₁ env₂ _
                  (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) u hEnv hBnd ⟨tag, live, by subst hT; cases b <;> decide⟩ (hNotB _) (hUnch _) hD) (by omega)

theorem step_vacuous_lambdaCopy_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (vacB : isVacuousLambdaCopy f = true)
    (input : keyedRead r v) : keyedRead s v := by
  have hWf := reference_compiled_wellFormed ct pre
  have reg := Regular.of_wellFormed hWf
  have after := Regular.of_wellFormed (fire.wellFormed hWf)
  unfold isVacuousLambdaCopy at vacB
  simp only [Bool.and_eq_true, beq_iff_eq] at vacB
  rcases vacB with ⟨hAct, hMate⟩
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag := fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  have hK3 : labelKey s (r.net.nextId + 3) .dupNeg = labelKey r f.negativeId .dupNeg :=
    labelKey_negFan_born ct pre fire (a := .lam) (rhs := lamPatch)
      (congrArg Action.positive hAct) (by decide) (congrArg Action.negative hAct)
      (by decide) (lam_native_patch false) (by decide)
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
          have hEraMem : (eraId, .eraNeg) ∈ r.net.nodes := PassiveReadNormal.label_live hMate
          have hWire : r.net.HasWire (.port p 1) (.port eraId 0) := PassiveReadNormal.mate_wire hm
          let kf1 := labelKey r
          let kf2 := labelKey ⟨lamOutput r.net p n, frameOf o r p n .lam .dupNeg :: r.past⟩
          obtain ⟨fuel, hit⟩ := input
          refine ⟨fuel, ?_⟩
          suffices hGen : ∀ (k : Nat) (env₁ env₂ : List Nat) (st : FanContext.Context (Option ForkKey))
              (e z : Endpoint) (u : Term),
              (∀ m, m ≠ p → m < r.net.nextId → positions env₂ m = positions env₁ m) →
              RawSocket r.net e → e ≠ .port eraId 0 → lamRouted r.net p n e = some z →
              rawRead r.net kf1 k env₁ st e = some u → rawRead (lamOutput r.net p n) kf2 k env₂ st z = some u from
            hGen fuel [] [] (fun _ => []) (.pin 0) (.pin 0) v (fun _ _ _ => rfl) rfl (by intro eq; cases eq) rfl hit
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
            intro env₁ env₂ st e z u hEnv valid notEra transport hit
            cases k with
            | zero => cases hit
            | succ k0 =>
              obtain ⟨target, w⟩ := RootComponentProjection.connected hWf valid
              cases target with
              | pin _ => rw [rawRead_succ] at hit; simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
              | port i slot =>
                by_cases obj : i = p
                · subst i
                  have nz : slot ≠ 0 := by
                    rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2
                    simp [eq, lamRouted, route, Ne.symm cut.1] at transport
                  obtain ⟨b, rfl⟩ := aux_of reg cut.2.1 w nz
                  cases b with
                  | false => exact (notEra (other_unique reg w.symm hWire)).elim
                  | true => rw [rawRead_succ, rawMove_of_wire reg kf1 w cut.2.1 st] at hit; simp [action, classify] at hit
                · by_cases fan : i = n
                  · subst i
                    have nz : slot ≠ 0 := by
                      rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm
                      simp [eq, lamRouted, route] at transport
                    obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
                    have hM1 : rawMove r.net kf1 e st = (.follow (.port n 0), FanContext.push (kf1 n .dupNeg) b st) := by
                      rw [rawMove_of_wire reg kf1 w cut.2.2.1 st]; cases b <;> rfl
                    have hM2 : ∀ st', rawMove r.net kf1 (.port n 0) st' = (.abstraction p, st') := fun st' => by
                      rw [rawMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 st']; rfl
                    rw [rawRead_succ, hM1] at hit; dsimp only at hit
                    cases k0 with
                    | zero => cases hit
                    | succ k1 =>
                      rw [rawRead_succ, hM2] at hit; dsimp only at hit
                      obtain ⟨body, hBody, rfl⟩ := Option.map_eq_some_iff.mp hit
                      have hN1 : rawMove (lamOutput r.net p n) kf2 z st = (.abstraction (r.net.nextId + b.toNat), st) := by
                        rw [rawMove_of_wire after kf2 (lam_move reg cut w transport (lam_arm_route cut.1 b)) (lam_copy_node r.net p n b) st]; rfl
                      have hN2 : rawMove (lamOutput r.net p n) kf2 (.port (r.net.nextId + b.toNat) 2) st =
                          (.follow (.port (r.net.nextId + 3) 0), FanContext.push (kf1 n .dupNeg) b st) := by
                        have hK3' : kf2 (r.net.nextId + 3) .dupNeg = kf1 n .dupNeg := hK3
                        rw [rawMove_of_wire after kf2 (lam_body_grid_wire reg cut b) (lam_body_front_node r.net p n) st, hK3']
                        cases b <;> rfl
                      have hEnv' : ∀ m, m ≠ p → m < r.net.nextId →
                          positions ((r.net.nextId + b.toNat) :: env₂) m = positions (p :: env₁) m := by
                        intro m hmp hm
                        have hne1 : p ≠ m := hmp.symm
                        have hne2 : r.net.nextId + b.toNat ≠ m := by omega
                        simp [positions_cons_ne hne1, positions_cons_ne hne2, hEnv m hmp hm]
                      have hRec := ih k1 (by omega) (p :: env₁) ((r.net.nextId + b.toNat) :: env₂) _
                        (.port p 2) (.port (r.net.nextId + 3) 0) body hEnv'
                        ⟨.lam, cut.2.1, by decide⟩ (by intro eq; cases eq) lam_body_route hBody
                      rw [rawRead_succ, hN1]; dsimp only
                      rw [rawRead_succ, hN2]; dsimp only
                      rw [hRec]; rfl
                  · obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
                    have hlt : i < r.net.nextId := r.net.lt_nextId_of_mem live
                    have hUnch : ∀ s', lamRouted r.net p n (.port i s') = some (.port i s') := fun s' => lam_unchanged obj fan s'
                    have hNeEra : tag ≠ .eraNeg → i ≠ eraId := fun hne eq => hne (reg.tag_eq live (eq ▸ hEraMem))
                    refine rawRead_surviving_step reg after w live
                      (lam_move reg cut w transport (hUnch slot)) (contract_retains_node live obj fan)
                      (hSurv i tag hlt obj fan) (hEnv i obj hlt) (fun _ => rfl) hit ?_ ?_ ?_ ?_ ?_ ?_
                    · intro hT _ body hB
                      have hEnv' : ∀ m, m ≠ p → m < r.net.nextId → positions (i :: env₂) m = positions (i :: env₁) m := by
                        intro m hmp hm; by_cases him : i = m
                        · subst him; simp [positions_cons_eq, hEnv i obj hlt]
                        · simp [positions_cons_ne him, hEnv m hmp hm]
                      exact ih k0 (Nat.lt_succ_self k0) (i :: env₁) (i :: env₂) st (.port i 2) (.port i 2) body
                        hEnv' ⟨tag, live, by subst hT; decide⟩ (by intro eq; cases eq) (hUnch 2) hB
                    · intro hT _ fn arg hF hA
                      exact ⟨ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 0) (.port i 0) fn hEnv ⟨tag, live, by subst hT; decide⟩
                               (by intro eq; cases eq; exact hNeEra (by subst hT; decide) rfl) (hUnch 0) hF,
                             ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 1) (.port i 1) arg hEnv ⟨tag, live, by subst hT; decide⟩
                               (by intro eq; cases eq) (hUnch 1) hA⟩
                    · intro hT _ fn arg hF hA
                      exact ⟨ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 2) (.port i 2) fn hEnv ⟨tag, live, by subst hT; decide⟩
                               (by intro eq; cases eq) (hUnch 2) hF,
                             ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i 1) (.port i 1) arg hEnv ⟨tag, live, by subst hT; decide⟩
                               (by intro eq; cases eq) (hUnch 1) hA⟩
                    · intro hT s' hs' hU
                      exact ih k0 (Nat.lt_succ_self k0) env₁ env₂ st (.port i s') (.port i s') u hEnv
                        ⟨tag, live, by rcases hT with rfl | rfl | rfl <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩
                        (by rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩
                            · intro eq; cases eq
                            · intro eq; cases eq; exact hNeEra (by rcases hT with rfl | rfl | rfl <;> decide) rfl) (hUnch s') hU
                    · intro hT b hD
                      exact ih k0 (Nat.lt_succ_self k0) env₁ env₂ _ (.port i 0) (.port i 0) u hEnv ⟨tag, live, by subst hT; decide⟩
                        (by intro eq; cases eq; exact hNeEra (by subst hT; decide) rfl) (hUnch 0) hD
                    · intro hT _ b tl _ hD
                      exact ih k0 (Nat.lt_succ_self k0) env₁ env₂ _
                        (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) u hEnv
                        ⟨tag, live, by subst hT; cases b <;> decide⟩ (by cases b <;> intro eq <;> cases eq) (hUnch _) hD

theorem step_vacuous_lambdaCopy_readsRoot {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (vacB : isVacuousLambdaCopy f = true)
    (input : DemandTransparentRead.ReadsRoot r.net v) :
    DemandTransparentRead.ReadsRoot s.net v := by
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
          have hEraMem : (eraId, .eraNeg) ∈ r.net.nodes := PassiveReadNormal.label_live hMate
          have hWire : r.net.HasWire (.port p 1) (.port eraId 0) := PassiveReadNormal.mate_wire hm
          obtain ⟨fuel, hit⟩ := input
          refine ⟨fuel, ?_⟩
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
              | pin _ => simp [DemandTransparentRead.readAt, native_view, ReadbackSockets.mate_of_wire hReg w] at hit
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
                      simp only [native_view, ReadbackSockets.mate_of_wire hReg w, ReadbackSockets.label_of_mem hReg live]
                    have newV : view (lamOutput r.net p n) z = classify (some tag) i slot := by
                      simp only [native_view, ReadbackSockets.mate_of_wire hAfter (lam_move hReg cut w transport (lam_unchanged obj fan slot)),
                        ReadbackSockets.label_of_mem hAfter (contract_retains_node live obj fan)]
                    have hNeEra : tag ≠ .eraNeg → i ≠ eraId := fun hne eq => hne (hReg.tag_eq live (eq ▸ hEraMem))
                    have hChild : ∀ s', s' ≤ tag.aux.length → Endpoint.port i s' ≠ .port eraId 0 →
                        RawSocket r.net (.port i s') ∧ Endpoint.port i s' ≠ .port eraId 0 ∧
                          lamRouted r.net p n (.port i s') = some (.port i s') := fun s' hle hne =>
                      ⟨⟨tag, live, hle⟩, hne, lam_unchanged obj fan s'⟩
                    simp only [DemandTransparentRead.readAt, oldV, newV] at hit ⊢
                    cases tag with
                    | eraPos | eraNeg | dupPos => rcases slot with _ | _ | _ | _ <;> simp [classify] at hit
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
                          intro m hmp hm; by_cases him : i = m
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

/-- Executable check: matching-key `DUP+ × DUP-` annihilation (`same = true`). -/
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
  cases e with | pin => rfl | port m k => obtain ⟨hp, hn⟩ := h; simp [ContractWire.oldEnd, hp, hn]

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
    (wf : g.WellFormed nativeSignature [pol]) (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg)
    {e target : Endpoint} (b : Bool) (he : e.away p n) (ht : target.away p n)
    (w1 : g.HasWire e (.port n (b.toNat + 1))) (w2 : g.HasWire (.port p (b.toNat + 1)) target) :
    (annOutput g p n).HasWire e target := by
  have reg := Regular.of_wellFormed wf
  have hne : e ≠ target := by rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w1 w2.symm)).1.symm
  have hnp : n ≠ p := cut.1.symm
  have wL := ann_frameWalk (g := g) (p := p) (n := n) w1 (ann_old_outer he)
    (v := .socket (2 + b.toNat)) (by cases b <;> simp [ContractWire.oldEnd, hnp])
  have wR := ann_frameWalk (g := g) (p := p) (n := n) w2
    (u := .socket b.toNat) (by cases b <;> simp [ContractWire.oldEnd]) (ann_old_outer ht)
  exact (ContractWirePath.hasWire_iff wf cut ann_typed e target).mpr ⟨hne, wL.trans ((ann_patch_edge g p n b).symm.trans wR)⟩

private theorem ann_splice_cross {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol]) (cut : ActiveAt nativeSignature g p n .dupPos .dupNeg)
    {e target₂ : Endpoint} (b : Bool) (he : e.away p n) (ht₂ : target₂.away p n)
    (w1 : g.HasWire e (.port n (b.toNat + 1)))
    (wMid : g.HasWire (.port p (b.toNat + 1)) (.port n ((!b).toNat + 1)))
    (w2 : g.HasWire (.port p ((!b).toNat + 1)) target₂) :
    (annOutput g p n).HasWire e target₂ := by
  have reg := Regular.of_wellFormed wf
  have hne : e ≠ target₂ := by rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w1 w2.symm)).1.symm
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

theorem step_matching_annihilation_keyedRead {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (annB : isMatchingFanAnnihilation r f = true)
    (input : keyedRead r v) : keyedRead s v := by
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
      fun hw hu hw' => hw.elim (fun m => .inl (contract_retains_wire m hu hw')) (fun m => .inr (contract_retains_wire m hw' hu))
    obtain ⟨fuel, hit⟩ := input
    refine ⟨fuel, ?_⟩
    suffices hGen : ∀ (k : Nat) (env : List Nat) (st : FanContext.Context (Option ForkKey))
        (e : Endpoint) (u : Term),
        RawSocket r.net e → e.away p n →
        rawRead r.net kf1 k env st e = some u → rawRead (annOutput r.net p n) kf2 k env st e = some u from
      hGen fuel [] (fun _ => []) (.pin 0) v rfl trivial hit
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro env st e u valid he hit
      have followTarget : ∀ {k' : Nat} {eOld target : Endpoint} {env' : List Nat}
          {st' : FanContext.Context (Option ForkKey)} {u' : Term},
          k' < k → r.net.HasWire eOld target → target.away p n → (annOutput r.net p n).HasWire e target →
          rawRead r.net kf1 (k' + 1) env' st' eOld = some u' →
          rawRead (annOutput r.net p n) kf2 (k' + 1) env' st' e = some u' := by
        intro k' eOld target env' st' u' hltF wOld htAway wNew hitOld
        cases target with
        | pin _ => rw [rawRead_succ] at hitOld; simp [rawMove, ReadbackSockets.mate_of_wire reg wOld] at hitOld
        | port i slot =>
          obtain ⟨hp, hn⟩ := htAway
          obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire wOld.symm)
          exact rawRead_surviving_step reg after wOld live wNew (contract_retains_node live hp hn)
            (hSurv i tag (r.net.lt_nextId_of_mem live) hp hn) rfl (fun _ => rfl) hitOld
            (fun hT _ body hB => ih k' hltF (i :: env') st' (.port i 2) body ⟨tag, live, by subst hT; decide⟩ ⟨hp, hn⟩ hB)
            (fun hT _ fn arg hF hA =>
              ⟨ih k' hltF env' st' (.port i 0) fn ⟨tag, live, by subst hT; decide⟩ ⟨hp, hn⟩ hF,
               ih k' hltF env' st' (.port i 1) arg ⟨tag, live, by subst hT; decide⟩ ⟨hp, hn⟩ hA⟩)
            (fun hT _ fn arg hF hA =>
              ⟨ih k' hltF env' st' (.port i 2) fn ⟨tag, live, by subst hT; decide⟩ ⟨hp, hn⟩ hF,
               ih k' hltF env' st' (.port i 1) arg ⟨tag, live, by subst hT; decide⟩ ⟨hp, hn⟩ hA⟩)
            (fun hT s' hs' hU => ih k' hltF env' st' (.port i s') u'
              ⟨tag, live, by rcases hT with rfl | rfl | rfl <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩ ⟨hp, hn⟩ hU)
            (fun hT b hD => ih k' hltF env' _ (.port i 0) u' ⟨tag, live, by subst hT; decide⟩ ⟨hp, hn⟩ hD)
            (fun hT _ b tl _ hD => ih k' hltF env' _ (.port i (if b then 2 else 1)) u'
              ⟨tag, live, by subst hT; cases b <;> decide⟩ ⟨hp, hn⟩ hD)
      have crossFan : ∀ (b : Bool) (st' : FanContext.Context (Option ForkKey)) (e0 : Endpoint),
          r.net.HasWire e0 (.port n (b.toNat + 1)) →
          rawMove r.net kf1 e0 st' = (.follow (.port n 0), FanContext.push (kf1 n .dupNeg) b st') ∧
          rawMove r.net kf1 (.port n 0) (FanContext.push (kf1 n .dupNeg) b st') = (.follow (.port p (b.toNat + 1)), st') := by
        intro b st' e0 hw
        constructor
        · rw [rawMove_of_wire reg kf1 hw cut.2.2.1 st']; cases b <;> rfl
        · rw [rawMove_of_wire reg kf1 cut.2.2.2.2.2.symm cut.2.1 _]
          have hSK : kf1 p .dupPos = kf1 n .dupNeg := hSameK
          simp only [action, hSK, FanContext.push, ↓reduceIte]
          cases b <;> (
            apply Prod.ext; rfl
            funext l
            change (if l = kf1 n .dupNeg then st' (kf1 n .dupNeg) else FanContext.push (kf1 n .dupNeg) _ st' l) = st' l
            by_cases h : l = kf1 n .dupNeg; subst h; simp; simp [FanContext.push, h])
      cases k with
      | zero => cases hit
      | succ k0 =>
        obtain ⟨target, w⟩ := RootComponentProjection.connected hWf valid
        cases target with
        | pin _ => rw [rawRead_succ] at hit; simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
        | port i slot =>
          by_cases hp : i = p
          · subst i
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; rw [eq] at he; exact he.2 rfl
            rw [rawRead_succ, rawMove_of_wire reg kf1 w cut.2.1 st] at hit
            rcases slot with _ | s1; exact (nz rfl).elim; rcases s1 with _ | _ | _ <;> simp [action, classify] at hit
          · by_cases hn : i = n
            · subst i
              have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; rw [eq] at he; exact he.1 rfl
              obtain ⟨b, rfl⟩ := aux_of reg cut.2.2.1 w nz
              obtain ⟨hM1, hM2⟩ := crossFan b st e w
              rw [rawRead_succ, hM1] at hit; dsimp only at hit
              cases k0 with
              | zero => cases hit
              | succ k1 =>
                rw [rawRead_succ, hM2] at hit; dsimp only at hit
                cases k1 with
                | zero => cases hit
                | succ k2 =>
                  obtain ⟨t1, w1⟩ := RootComponentProjection.connected hWf
                    (show RawSocket r.net (.port p (b.toNat + 1)) from ⟨.dupPos, cut.2.1, by cases b <;> decide⟩)
                  by_cases ht1 : t1.away p n
                  · exact rawRead_mono (followTarget (by omega) w1 ht1 (ann_splice_direct hWf cut b he ht1 w w1) hit) (by omega)
                  · cases t1 with
                    | pin _ => exact (ht1 trivial).elim
                    | port i1 s1 =>
                      by_cases hi1p : i1 = p
                      · subst i1
                        have nz1 : s1 ≠ 0 := by rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w1.symm cut.2.2.2.2.2)).1
                        rw [rawRead_succ, rawMove_of_wire reg kf1 w1 cut.2.1 st] at hit
                        rcases s1 with _ | s1'; exact (nz1 rfl).elim; rcases s1' with _ | _ | _ <;> simp [action, classify] at hit
                      · have hi1n : i1 = n := by by_cases hne : i1 = n; exact hne; exact (ht1 ⟨hi1p, hne⟩).elim
                        subst i1
                        have nz1 : s1 ≠ 0 := by rintro rfl; cases other_unique reg w1.symm cut.2.2.2.2.2.symm
                        obtain ⟨b1, rfl⟩ := aux_of reg cut.2.2.1 w1 nz1
                        by_cases hbb : b1 = b
                        · subst hbb; have eq := other_unique reg w.symm w1.symm; rw [eq] at he; exact (he.1 rfl).elim
                        · have hb1eq : b1 = !b := by cases b <;> cases b1 <;> simp_all
                          subst hb1eq
                          obtain ⟨hM3, hM4⟩ := crossFan (!b) st (.port p (b.toNat + 1)) w1
                          rw [rawRead_succ, hM3] at hit; dsimp only at hit
                          cases k2 with
                          | zero => cases hit
                          | succ k3 =>
                            rw [rawRead_succ, hM4] at hit; dsimp only at hit
                            cases k3 with
                            | zero => cases hit
                            | succ k4 =>
                              obtain ⟨t2, w2⟩ := RootComponentProjection.connected hWf
                                (show RawSocket r.net (.port p ((!b).toNat + 1)) from ⟨.dupPos, cut.2.1, by cases b <;> decide⟩)
                              by_cases ht2 : t2.away p n
                              · exact rawRead_mono (followTarget (by omega) w2 ht2 (ann_splice_cross hWf cut b he ht2 w w1 w2) hit) (by omega)
                              · cases t2 with
                                | pin _ => exact (ht2 trivial).elim
                                | port i2 s2 =>
                                  by_cases hi2p : i2 = p
                                  · subst i2
                                    have nz2 : s2 ≠ 0 := by rintro rfl; exact cut.1 (Endpoint.port.inj (other_unique reg w2.symm cut.2.2.2.2.2)).1
                                    rw [rawRead_succ, rawMove_of_wire reg kf1 w2 cut.2.1 st] at hit
                                    rcases s2 with _ | s2'; exact (nz2 rfl).elim; rcases s2' with _ | _ | _ <;> simp [action, classify] at hit
                                  · have hi2n : i2 = n := by by_cases hne : i2 = n; exact hne; exact (ht2 ⟨hi2p, hne⟩).elim
                                    subst i2
                                    have nz2 : s2 ≠ 0 := by rintro rfl; cases other_unique reg w2.symm cut.2.2.2.2.2.symm
                                    obtain ⟨b2, rfl⟩ := aux_of reg cut.2.2.1 w2 nz2
                                    by_cases hb2 : b2 = b
                                    · subst hb2; have eq := other_unique reg w.symm w2.symm; rw [eq] at he; exact (he.1 rfl).elim
                                    · have hb2eq : b2 = !b := by cases b <;> cases b2 <;> simp_all
                                      subst hb2eq
                                      have eq := other_unique reg w2.symm w1.symm
                                      cases b <;> cases eq
            · exact followTarget (Nat.lt_succ_self k0) w ⟨hp, hn⟩ (hRetain w he ⟨hp, hn⟩) hit

theorem step_outside_keyedRead {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (off : f.positiveId ∉ RootComponentProjection.names r.net)
    (input : keyedRead r v) : keyedRead s v := by
  obtain ⟨fuel, hit⟩ := input
  have comp := NativeResidualBetaGarbage.component wf fire off
  rw [NativePrefixPublicRead.component_eq, NativePrefixPublicRead.component_eq] at comp
  have hSrc := NativeBalancedFanRead.raw_eq wf (labelKey r) fuel [] (fun _ => []) (e := .pin 0) rfl
  have hDst := NativeBalancedFanRead.raw_eq (fire.wellFormed wf) (labelKey s) fuel [] (fun _ => []) (e := .pin 0) rfl
  exact ⟨fuel, hDst.symm.trans (comp ▸ hSrc.trans hit)⟩

theorem step_eraser_keyedRead {r s : RefState} {o : Oracle} {f : Frame} {pol : Polarity} {v : Term}
    (wf : r.net.WellFormed nativeSignature [pol]) (fire : RefFire o r f s)
    (erase : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg)
    (input : keyedRead r v) : keyedRead s v := by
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
    suffices hGen : ∀ (k : Nat) (env : List Nat) (st : FanContext.Context (Option ForkKey))
        (e : Endpoint) (u : Term),
        (∀ m ∈ env, m ≠ p ∧ m ≠ n) → RawSocket r.net e → e.away p n →
        rawRead r.net kf1 k env st e = some u → rawRead outG kf2 k env st e = some u from
      hGen fuel [] (fun _ => []) (.pin 0) v (fun _ hm => nomatch hm) rfl trivial hit
    have deadPrincipal : ∀ (m eId : Nat) (eTag : Tag),
        r.net.HasWire (.port m 0) (.port eId 0) → (eId, eTag) ∈ r.net.nodes →
        (eTag = .eraPos ∨ eTag = .eraNeg) →
        ∀ k env st, rawRead r.net kf1 k env st (.port m 0) = none := by
      intro m eId eTag hw hmem hEra k env st
      cases k with | zero => rfl | succ k' =>
        rw [rawRead_succ, rawMove_of_wire reg kf1 hw hmem st]; rcases hEra with rfl | rfl <;> rfl
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ _ h; cases h
    | succ k ih =>
      intro env st e u hEnv valid he hit
      obtain ⟨target, w⟩ := RootComponentProjection.connected wf valid
      cases target with
      | pin _ => rw [rawRead_succ] at hit; simp [rawMove, ReadbackSockets.mate_of_wire reg w] at hit
      | port i slot =>
        obtain ⟨tag, live, _⟩ := reg.declared (FanNativeWires.end_of_wire w.symm)
        have hNotEra : tag ≠ .eraPos ∧ tag ≠ .eraNeg := by
          constructor <;> rintro rfl <;>
            (rw [rawRead_succ, rawMove_of_wire reg kf1 w live st] at hit
             rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit)
        have hiAway : i ≠ p ∧ i ≠ n := by
          constructor
          · intro hip; subst i; have hTagEq : tag = a := reg.tag_eq live cut.2.1; subst hTagEq
            have hOther : b = .eraNeg := erase.resolve_left hNotEra.1
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2; rw [eq] at he; exact he.2 rfl
            have hDead := deadPrincipal p n b cut.2.2.2.2.2 cut.2.2.1 (.inr hOther)
            rw [rawRead_succ, rawMove_of_wire reg kf1 w live st] at hit
            have hPosNil : positions env p = [] := positions_nil_of_forall_ne (fun x hx => (hEnv x hx).1)
            cases tag with
            | eraPos => exact hNotEra.1 rfl | eraNeg => exact hNotEra.2 rfl
            | app | frc | nfrcNeg | dupNeg => cases cut.2.2.2.1
            | lapp | dupPos => rcases slot with _ | s1; exact nz rfl; rcases s1 with _ | _ | _ <;> simp [action, classify] at hit
            | nfrcPos => rcases slot with _ | s1; exact nz rfl; rcases s1 with _ | _; simp only [action, classify, Option.map_some] at hit; rw [hDead] at hit; cases hit; simp [action, classify] at hit
            | lam => rcases slot with _ | s1; exact nz rfl; rcases s1 with _ | _; simp [action, classify, hPosNil] at hit; simp [action, classify] at hit
          · intro hin; subst i; have hTagEq : tag = b := reg.tag_eq live cut.2.2.1; subst hTagEq
            have hOther : a = .eraPos := erase.resolve_right hNotEra.2
            have nz : slot ≠ 0 := by rintro rfl; have eq := other_unique reg w.symm cut.2.2.2.2.2.symm; rw [eq] at he; exact he.1 rfl
            have hDead := deadPrincipal n p a cut.2.2.2.2.2.symm cut.2.1 (.inl hOther)
            rw [rawRead_succ, rawMove_of_wire reg kf1 w live st] at hit
            cases tag with
            | eraPos => exact hNotEra.1 rfl | eraNeg => exact hNotEra.2 rfl
            | lam | lapp | nfrcPos | dupPos => cases cut.2.2.2.2.1
            | frc | nfrcNeg => rcases slot with _ | s1; exact nz rfl; rcases s1 with _ | _; simp only [action, classify, Option.map_some] at hit; rw [hDead] at hit; cases hit; simp [action, classify] at hit
            | app => rcases slot with _ | s1; exact nz rfl; rcases s1 with _ | s2; simp [action, classify] at hit; rcases s2 with _ | _; simp only [action, classify, Option.map_some] at hit; rw [hDead] at hit; cases hit; simp [action, classify] at hit
            | dupNeg => rcases slot with _ | s1; exact nz rfl; rcases s1 with _ | s2; simp only [action] at hit; rw [hDead] at hit; cases hit; rcases s2 with _ | _; simp only [action] at hit; rw [hDead] at hit; cases hit; simp [action, classify] at hit
        have hNewWire : outG.HasWire e (.port i slot) :=
          w.elim (fun m => .inl (contract_retains_wire m he hiAway)) (fun m => .inr (contract_retains_wire m hiAway he))
        exact rawRead_surviving_step reg after w live hNewWire (contract_retains_node live hiAway.1 hiAway.2)
          (hSurv i tag (r.net.lt_nextId_of_mem live) hiAway.1 hiAway.2) rfl (fun _ => rfl) hit
          (fun hT _ body hB => ih (i :: env) st (.port i 2) body
            (fun m hm => by rcases List.mem_cons.mp hm with rfl | htl; exact hiAway; exact hEnv m htl)
            ⟨tag, live, by subst hT; decide⟩ hiAway hB)
          (fun hT _ fn arg hF hA =>
            ⟨ih env st (.port i 0) fn hEnv ⟨tag, live, by subst hT; decide⟩ hiAway hF,
             ih env st (.port i 1) arg hEnv ⟨tag, live, by subst hT; decide⟩ hiAway hA⟩)
          (fun hT _ fn arg hF hA =>
            ⟨ih env st (.port i 2) fn hEnv ⟨tag, live, by subst hT; decide⟩ hiAway hF,
             ih env st (.port i 1) arg hEnv ⟨tag, live, by subst hT; decide⟩ hiAway hA⟩)
          (fun hT s' hs' hU => ih env st (.port i s') u hEnv
            ⟨tag, live, by rcases hT with rfl | rfl | rfl <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩ hiAway hU)
          (fun hT b hD => ih env _ (.port i 0) u hEnv ⟨tag, live, by subst hT; decide⟩ hiAway hD)
          (fun hT _ b tl _ hD => ih env _ (.port i (if b then 2 else 1)) u hEnv ⟨tag, live, by subst hT; cases b <;> decide⟩ hiAway hD)

end ScopedLambdaCopy

/-! ============================================================================
    PART 3 — Keyed-Mode `LAM × APP` β-Development with Live Root `.dupPos`
             (Direct Identity β & General Stack-Aware Non-Direct β!)
    ============================================================================ -/

section KeyedBetaDevelopment

/-! ### 3.1 Unconditional Direct Identity β in Keyed Mode -/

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

/-- **Goal 2A — Unconditional Keyed-Mode Direct Identity β-Development**:
    Under ANY live `.dupPos` topology and ANY fan stacks, a direct identity `LAM × APP` develops
    all visible occurrences of the redex along `Steps Term.Beta` and preserves `rawRead` at the
    **exact same fuel**! -/
theorem keyed_identity_beta_rawRead [DecidableEq K]
    {g : Net Tag} {pol : Polarity} {i j : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g i j .lam .app)
    (body : g.HasWire (.port i 1) (.port i 2))
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ m tag, m < g.nextId → m ≠ i → m ≠ j → keyFn₂ m tag = keyFn₁ m tag)
    (fuel : Nat) (env : List Nat) (st : FanContext.Context K)
    (e e' : Endpoint) (v : Term)
    (cur : BetaCursor g i j e e')
    (hit : rawRead g keyFn₁ fuel env st e = some v) :
    ∃ w count, Steps Term.Beta count v w ∧
      rawRead (IdentityBetaContext.after g i j) keyFn₂ fuel env st e' = some w := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  induction fuel generalizing e e' env st v with
  | zero => cases hit
  | succ k ih =>
    have hHit := hit
    rw [rawRead_succ] at hit
    unfold rawMove at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some ep =>
      cases ep with
      | pin idx => simp [hm] at hit
      | port m slot =>
        have hW : g.HasWire e (.port m slot) := PassiveReadNormal.mate_wire hm
        have hmi : m ≠ i := beta_outside_lam reg live body cur hW
        cases hLab : Readback.label g m with
        | none =>
          simp only [hm, hLab, Option.map_none] at hit
          cases slot <;> simp [action, classify] at hit
        | some tag =>
          have hMem : (m, tag) ∈ g.nodes := PassiveReadNormal.label_live hLab
          by_cases hmj : m = j
          · subst m
            have hTag : tag = .app := reg.tag_eq hMem live.2.2.1
            subst hTag
            have hOld : rawMove g keyFn₁ e st = (classify (some .app) j slot, st) := by
              rw [rawMove_of_wire reg keyFn₁ hW live.2.2.1 st]; rfl
            rw [rawRead_succ, hOld] at hHit
            rcases slot with _ | s1
            · simp [classify] at hHit
            · rcases s1 with _ | s2
              · simp [classify] at hHit
              · rcases s2 with _ | _
                · simp only [classify] at hHit
                  obtain ⟨fn, hFn, hRest⟩ := Option.bind_eq_some_iff.mp hHit
                  obtain ⟨arg, hArg, rfl⟩ := Option.map_eq_some_iff.mp hRest
                  -- Show `fn = .lam (.var 0)` directly from `hFn`!
                  have hFnEq : fn = .lam (.var 0) := by
                    cases k with
                    | zero => cases hFn
                    | succ k1 =>
                      rw [rawRead_succ, rawMove_of_wire reg keyFn₁ live.2.2.2.2.2.symm live.2.1 st] at hFn
                      simp only [action, classify] at hFn
                      obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hFn
                      cases k1 with
                      | zero => cases hb
                      | succ k2 =>
                        rw [rawRead_succ, rawMove_of_wire reg keyFn₁ body.symm live.2.1 st] at hb
                        simp only [action, classify, Option.map_some] at hb
                        rw [positions_cons_eq] at hb
                        cases hPos : positions env i with
                        | nil =>
                          simp only [hPos, List.map_nil, Option.some.injEq] at hb
                          exact congrArg Term.lam hb.symm
                        | cons _ _ =>
                          rw [hPos] at hb; simp at hb
                  subst hFnEq
                  obtain ⟨w, count, hSteps, hAfter⟩ := ih env st (.port j 1) e' arg (beta_entering reg cur hW) hArg
                  have hBeta : Term.Beta (.app (.lam (.var 0)) arg) arg := by
                    simpa [Term.instantiate, Term.substitute] using Term.Beta.contract (.var 0) arg
                  exact ⟨w, count + 1, .cons hBeta hSteps, rawRead_mono hAfter (Nat.le_succ k)⟩
                · simp [classify] at hHit
          · have hW' : (IdentityBetaContext.after g i j).HasWire e' (.port m slot) :=
              beta_move_wire wf live body cur hW hmi hmj
            have hMem' : (m, tag) ∈ (IdentityBetaContext.after g i j).nodes :=
              contract_retains_node hMem hmi hmj
            have hKey : keyFn₂ m tag = keyFn₁ m tag :=
              hKeySurv m tag (g.lt_nextId_of_mem hMem) hmi hmj
            have hMove1 : rawMove g keyFn₁ e st = action (some (tag, keyFn₁ m tag)) m slot st :=
              rawMove_of_wire reg keyFn₁ hW hMem st
            have hMove2 : rawMove (IdentityBetaContext.after g i j) keyFn₂ e' st =
                action (some (tag, keyFn₁ m tag)) m slot st := by
              rw [rawMove_of_wire after keyFn₂ hW' hMem' st, hKey]
            rw [rawRead_succ, hMove1] at hHit
            rw [rawRead_succ, hMove2]
            have hKeep : ∀ s, BetaCursor g i j (.port m s) (.port m s) :=
              fun s => .keep ⟨hmi, hmj⟩
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hHit
            | frc =>
              rcases slot with _ | s1
              · simp only [action, classify] at hHit ⊢
                exact ih env st (.port m 1) (.port m 1) v (hKeep 1) hHit
              · rcases s1 with _ | _
                · simp only [action, classify] at hHit ⊢
                  exact ih env st (.port m 0) (.port m 0) v (hKeep 0) hHit
                · simp [action, classify] at hHit
            | nfrcPos =>
              rcases slot with _ | s1
              · simp only [action, classify] at hHit ⊢
                exact ih env st (.port m 1) (.port m 1) v (hKeep 1) hHit
              · rcases s1 with _ | _
                · simp only [action, classify] at hHit ⊢
                  exact ih env st (.port m 0) (.port m 0) v (hKeep 0) hHit
                · simp [action, classify] at hHit
            | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [action, classify] at hHit ⊢
                exact ih env st (.port m 1) (.port m 1) v (hKeep 1) hHit
              · rcases s1 with _ | _
                · simp only [action, classify] at hHit ⊢
                  exact ih env st (.port m 0) (.port m 0) v (hKeep 0) hHit
                · simp [action, classify] at hHit
            | lam =>
              rcases slot with _ | s1
              · simp only [action, classify] at hHit ⊢
                obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hHit
                obtain ⟨b', c, hSt, hA⟩ := ih (m :: env) st (.port m 2) (.port m 2) b (hKeep 2) hb
                exact ⟨.lam b', c, beta_context Term.lam Term.Beta.body hSt,
                  by simp only [Option.map_some, hA]⟩
              · rcases s1 with _ | _
                · simp only [action, classify] at hHit ⊢
                  exact ⟨v, 0, .nil, hHit⟩
                · simp [action, classify] at hHit
            | app =>
              rcases slot with _ | s1
              · simp [action, classify] at hHit
              · rcases s1 with _ | s2
                · simp [action, classify] at hHit
                · rcases s2 with _ | _
                  · simp only [action, classify] at hHit ⊢
                    obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hHit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                    obtain ⟨fn', cf, hSf, hAf⟩ := ih env st (.port m 0) (.port m 0) fn (hKeep 0) hF
                    obtain ⟨arg', ca, hSa, hAa⟩ := ih env st (.port m 1) (.port m 1) arg (hKeep 1) hA
                    exact ⟨.app fn' arg', cf + ca,
                      NativeResidualBeta.append_steps
                        (beta_context (fun x => .app x arg) Term.Beta.fn hSf)
                        (beta_context (fun x => .app fn' x) Term.Beta.arg hSa),
                      by simp only [Option.bind_some, Option.map_some, hAf, hAa]⟩
                  · simp [action, classify] at hHit
            | lapp =>
              rcases slot with _ | _
              · simp only [action, classify] at hHit ⊢
                obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hHit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                obtain ⟨fn', cf, hSf, hAf⟩ := ih env st (.port m 2) (.port m 2) fn (hKeep 2) hF
                obtain ⟨arg', ca, hSa, hAa⟩ := ih env st (.port m 1) (.port m 1) arg (hKeep 1) hA
                exact ⟨.app fn' arg', cf + ca,
                  NativeResidualBeta.append_steps
                    (beta_context (fun x => .app x arg) Term.Beta.fn hSf)
                    (beta_context (fun x => .app fn' x) Term.Beta.arg hSa),
                  by simp only [Option.bind_some, Option.map_some, hAf, hAa]⟩
              · simp [action, classify] at hHit
            | dupNeg =>
              rcases slot with _ | s1
              · simp [action, classify] at hHit
              · rcases s1 with _ | s2
                · simp only [action] at hHit ⊢
                  exact ih env _ (.port m 0) (.port m 0) v (hKeep 0) hHit
                · rcases s2 with _ | _
                  · simp only [action] at hHit ⊢
                    exact ih env _ (.port m 0) (.port m 0) v (hKeep 0) hHit
                  · simp [action, classify] at hHit
            | dupPos =>
              rcases slot with _ | _
              · simp only [action] at hHit ⊢
                cases hst : st (keyFn₁ m .dupPos) with
                | nil => simp [hst] at hHit
                | cons b tl =>
                  simp only [hst] at hHit ⊢
                  cases b with
                  | false => exact ih env _ (.port m 1) (.port m 1) v (hKeep 1) hHit
                  | true => exact ih env _ (.port m 2) (.port m 2) v (hKeep 2) hHit
              · simp [action, classify] at hHit

/-- Reference-step wrapper for Goal 2A (unconditional keyed-mode direct identity β-development). -/
theorem step_keyed_identity_beta {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s)
    (hIdent : isIdentityBeta f = true)
    (input : keyedRead r v) :
    ∃ count w, Steps Term.Beta count v w ∧ keyedRead s w := by
  have hWf := reference_compiled_wellFormed ct pre
  have hSurv : ∀ i tag, i < r.net.nextId → i ≠ f.positiveId → i ≠ f.negativeId →
      labelKey s i tag = labelKey r i tag :=
    fun i tag hlt hp hn => labelKey_surviving fire hlt hp hn
  simp only [isIdentityBeta, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    List.contains_iff_mem] at hIdent
  rcases hIdent with ⟨hAct, hBodyMem⟩
  have hBody : r.net.HasWire (.port f.positiveId 1) (.port f.positiveId 2) := by
    have hBefore : f.before = r.net := by cases fire; rfl
    rw [hBefore] at hBodyMem
    exact hBodyMem
  cases fire with
  | @fire i j a b rhs cut rule =>
    have ha : a = .lam := congrArg Action.positive hAct
    have hb : b = .app := congrArg Action.negative hAct
    subst ha; subst hb
    rw [IdentityBetaContext.native_patch] at rule
    cases rule
    obtain ⟨fuel, hit⟩ := input
    obtain ⟨w, count, hSteps, hAfter⟩ :=
      keyed_identity_beta_rawRead hWf cut hBody (labelKey r) _ hSurv
        fuel [] (fun _ => []) (.pin 0) (.pin 0) v (.keep trivial) hit
    exact ⟨count, w, hSteps, fuel, hAfter⟩

/-! ### 3.2 General Non-Direct Keyed-Mode β-Development with Live Root `.dupPos`! -/

/-- Local finite fan-stack prefix pushed inside a sub-traversal (`arg` or `body`). -/
abbrev LocalCtx (K : Type) := List (K × List Bool)

def lGet [DecidableEq K] (ls : LocalCtx K) (k : K) : List Bool :=
  match ls.lookup k with
  | some bs => bs
  | none => []

def lSet [DecidableEq K] (ls : LocalCtx K) (k : K) (bs : List Bool) : LocalCtx K :=
  let rest := ls.filter (fun p => p.1 != k)
  if bs.isEmpty then rest else (k, bs) :: rest

def lPush [DecidableEq K] (k : K) (b : Bool) (ls : LocalCtx K) : LocalCtx K :=
  lSet ls k (b :: lGet ls k)

def lPop [DecidableEq K] (k : K) (ls : LocalCtx K) : Option (Bool × LocalCtx K) :=
  match lGet ls k with
  | [] => none
  | b :: tl => some (b, lSet ls k tl)

def applyLocal [DecidableEq K] (ls : LocalCtx K) (st : FanContext.Context K) : FanContext.Context K :=
  fun k => lGet ls k ++ st k

private theorem lookup_filter_ne [DecidableEq K] (ls : LocalCtx K) {k l : K} (hne : l ≠ k) :
    (ls.filter (fun p => p.1 != k)).lookup l = ls.lookup l := by
  induction ls with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, bs⟩
    by_cases hak : a = k
    · subst hak
      have hne' : (l == a) = false := beq_eq_false_iff_ne.mpr hne
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.lookup, hne', ih]
    · have hneK : (a != k) = true := bne_iff_ne.mpr hak
      simp only [List.filter_cons, hneK, ↓reduceIte, List.lookup]
      by_cases hla : l = a
      · subst hla; simp
      · simp [beq_eq_false_iff_ne.mpr hla, ih]

private theorem lookup_filter_eq [DecidableEq K] (ls : LocalCtx K) (k : K) :
    (ls.filter (fun p => p.1 != k)).lookup k = none := by
  induction ls with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨a, bs⟩
    by_cases hak : a = k
    · subst hak; simp [ih]
    · have hneK : (a != k) = true := bne_iff_ne.mpr hak
      have hneKA : (k == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hak)
      simp only [List.filter_cons, hneK, ↓reduceIte, List.lookup, hneKA, ih]

private theorem lGet_lSet [DecidableEq K] (ls : LocalCtx K) (k l : K) (bs : List Bool) :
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

private theorem applyLocal_nil [DecidableEq K] (st : FanContext.Context K) :
    applyLocal ([] : LocalCtx K) st = st := by
  funext k; rfl

private theorem applyLocal_lPush [DecidableEq K] (ls : LocalCtx K) (st : FanContext.Context K)
    (k : K) (b : Bool) :
    FanContext.push k b (applyLocal ls st) = applyLocal (lPush k b ls) st := by
  funext l
  unfold FanContext.push applyLocal lPush
  rw [lGet_lSet]
  by_cases hlk : l = k
  · subst hlk; simp
  · simp [hlk]

private theorem applyLocal_lPop_some [DecidableEq K] {ls ls' : LocalCtx K} {k : K} {b : Bool}
    (hpop : lPop k ls = some (b, ls')) (st : FanContext.Context K) :
    applyLocal ls st k = b :: applyLocal ls' st k ∧
    (fun l => if l = k then applyLocal ls' st k else applyLocal ls st l) = applyLocal ls' st := by
  unfold lPop at hpop
  cases hget : lGet ls k with
  | nil => simp [hget] at hpop
  | cons b0 tl =>
    simp only [hget, Option.some.injEq, Prod.mk.injEq] at hpop
    rcases hpop with ⟨rfl, rfl⟩
    constructor
    · simp [applyLocal, hget, lGet_lSet]
    · funext l
      by_cases hlk : l = k
      · subst hlk; simp [applyLocal, lGet_lSet]
      · simp [applyLocal, lGet_lSet, hlk]

private theorem applyLocal_lPop_none [DecidableEq K] {ls : LocalCtx K} {k : K}
    (hpop : lPop k ls = none) (st : FanContext.Context K) (tail : List Bool) :
    lGet ls k = [] ∧ applyLocal ls st k = st k ∧
    (fun l => if l = k then tail else applyLocal ls st l) =
      applyLocal ls (fun l => if l = k then tail else st l) := by
  unfold lPop at hpop
  cases hget : lGet ls k with
  | cons _ _ => simp [hget] at hpop
  | nil =>
    refine ⟨rfl, by simp [applyLocal, hget], ?_⟩
    funext l
    by_cases hlk : l = k
    · subst hlk; simp [applyLocal, hget]
    · simp [applyLocal, hlk]

/-! ### 3.3 `positions` Algebra for Deletion and Weakening -/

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
  funext k
  cases k with
  | zero => rfl
  | succ k' => rfl

private theorem positions_cut_eq {locals Γ : List Nat} {p idx : Nat}
    (hpos : positions (locals ++ p :: Γ) p = [idx]) : idx = locals.length := by
  have hAt : (locals ++ p :: Γ)[locals.length]? = some p := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hMem : locals.length ∈ positions (locals ++ p :: Γ) p :=
    NativeBalancedFanRead.mem_positions.mpr hAt
  rw [hpos, List.mem_singleton] at hMem
  exact hMem.symm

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

private theorem positions_delete {locals Γ : List Nat} {p m idx : Nat}
    (hne : m ≠ p) (hpos : positions (locals ++ p :: Γ) m = [idx]) :
    idx ≠ locals.length ∧
    positions (locals ++ Γ) m = [NativeBetaBinderDelete.lower locals.length idx] := by
  have hAtIdx : (locals ++ p :: Γ)[idx]? = some m :=
    NativeBalancedFanRead.mem_positions.mp (by rw [hpos]; exact List.mem_cons_self)
  have hIdxNe : idx ≠ locals.length := by
    intro eq; subst eq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hAtIdx
    exact hne (Option.some.inj hAtIdx).symm
  refine ⟨hIdxNe, ?_⟩
  have hAtNew : (locals ++ Γ)[NativeBetaBinderDelete.lower locals.length idx]? = some m := by
    by_cases hlt : idx < locals.length
    · rw [lower_of_lt hlt, List.getElem?_append_left hlt]
      rwa [List.getElem?_append_left hlt] at hAtIdx
    · have hgt : locals.length < idx := by omega
      rw [lower_of_gt hgt, List.getElem?_append_right (by omega)]
      rw [List.getElem?_append_right (by omega)] at hAtIdx
      have hSub : idx - locals.length = (idx - 1 - locals.length) + 1 := by omega
      rw [hSub] at hAtIdx
      exact hAtIdx
  have hMemNew : NativeBetaBinderDelete.lower locals.length idx ∈ positions (locals ++ Γ) m :=
    NativeBalancedFanRead.mem_positions.mpr hAtNew
  refine UniqueSourceUse.only_one (positions_nodup (locals ++ Γ) m) hMemNew ?_
  intro j hj
  have hAtJ : (locals ++ Γ)[j]? = some m := NativeBalancedFanRead.mem_positions.mp hj
  by_cases hjlt : j < locals.length
  · have hAtOld : (locals ++ p :: Γ)[j]? = some m := by
      rw [List.getElem?_append_left hjlt]; rwa [List.getElem?_append_left hjlt] at hAtJ
    have hMemOld : j ∈ positions (locals ++ p :: Γ) m := NativeBalancedFanRead.mem_positions.mpr hAtOld
    rw [hpos, List.mem_singleton] at hMemOld
    subst hMemOld
    exact (lower_of_lt hjlt).symm
  · have hAtOld : (locals ++ p :: Γ)[j + 1]? = some m := by
      rw [List.getElem?_append_right (by omega)]
      have hSub : j + 1 - locals.length = (j - locals.length) + 1 := by omega
      rw [hSub]
      rwa [List.getElem?_append_right (by omega)] at hAtJ
    have hMemOld : j + 1 ∈ positions (locals ++ p :: Γ) m := NativeBalancedFanRead.mem_positions.mpr hAtOld
    rw [hpos, List.mem_singleton] at hMemOld
    have hgt : locals.length < idx := by omega
    rw [lower_of_gt hgt]
    omega

private theorem positions_weaken {locals' locals Γ : List Nat} {x idx : Nat}
    (hNotIn : x ∉ locals) (hpos : positions (locals' ++ Γ) x = [idx]) :
    positions (locals' ++ locals ++ Γ) x = [shiftAbove locals'.length locals.length idx] := by
  have hAtIdx : (locals' ++ Γ)[idx]? = some x :=
    NativeBalancedFanRead.mem_positions.mp (by rw [hpos]; exact List.mem_cons_self)
  have hAtNew : (locals' ++ locals ++ Γ)[shiftAbove locals'.length locals.length idx]? = some x := by
    unfold shiftAbove
    by_cases hlt : idx < locals'.length
    · simp only [hlt, ↓reduceIte, List.append_assoc, List.getElem?_append_left hlt]
      rwa [List.getElem?_append_left hlt] at hAtIdx
    · simp only [hlt, ↓reduceIte, List.append_assoc]
      rw [List.getElem?_append_right (by omega)]
      have hGe : locals.length ≤ locals.length + idx - locals'.length := by omega
      rw [List.getElem?_append_right hGe]
      have hSub : locals.length + idx - locals'.length - locals.length = idx - locals'.length := by omega
      rw [hSub]
      rwa [List.getElem?_append_right (by omega)] at hAtIdx
  have hMemNew : shiftAbove locals'.length locals.length idx ∈ positions (locals' ++ locals ++ Γ) x :=
    NativeBalancedFanRead.mem_positions.mpr hAtNew
  refine UniqueSourceUse.only_one (positions_nodup (locals' ++ locals ++ Γ) x) hMemNew ?_
  intro j hj
  have hAtJ : (locals' ++ locals ++ Γ)[j]? = some x := NativeBalancedFanRead.mem_positions.mp hj
  rw [List.append_assoc] at hAtJ
  by_cases hj1 : j < locals'.length
  · rw [List.getElem?_append_left hj1] at hAtJ
    have hMemOld : j ∈ positions (locals' ++ Γ) x :=
      NativeBalancedFanRead.mem_positions.mpr (by rw [List.getElem?_append_left hj1]; exact hAtJ)
    rw [hpos, List.mem_singleton] at hMemOld
    subst hMemOld
    simp [shiftAbove, hj1]
  · rw [List.getElem?_append_right (by omega)] at hAtJ
    by_cases hj2 : j - locals'.length < locals.length
    · rw [List.getElem?_append_left hj2] at hAtJ
      exact (hNotIn (List.mem_of_getElem? hAtJ)).elim
    · rw [List.getElem?_append_right (by omega)] at hAtJ
      have hAtOld : (locals' ++ Γ)[j - locals.length]? = some x := by
        rw [List.getElem?_append_right (by omega)]
        have hSub : j - locals.length - locals'.length = j - locals'.length - locals.length := by omega
        rw [hSub]; exact hAtJ
      have hMemOld : j - locals.length ∈ positions (locals' ++ Γ) x :=
        NativeBalancedFanRead.mem_positions.mpr hAtOld
      rw [hpos, List.mem_singleton] at hMemOld
      have hNlt : ¬ (idx < locals'.length) := by omega
      simp only [shiftAbove, hNlt, ↓reduceIte]
      omega

/-! ### 3.4 Stack-Aware Argument Transfer, Body Substitution & Keyed β-Development -/

/-- Executable stack-aware exploration step for argument of active β `(p, n)`. -/
def betaArgStep (r : RefState) (p n : Nat) (st : Endpoint × LocalCtx (Option ForkKey)) :
    List (Endpoint × LocalCtx (Option ForkKey)) × List (Option ForkKey) :=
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
    Nat → List (Endpoint × LocalCtx (Option ForkKey)) → List (Option ForkKey) →
    List (Endpoint × LocalCtx (Option ForkKey)) × List (Option ForkKey)
  | 0, acc, exp => (acc, exp)
  | k + 1, acc, exp =>
    let res := acc.map (betaArgStep r p n)
    let nextS := (res.flatMap Prod.fst).filter (fun x => !acc.contains x)
    let nextK := (res.flatMap Prod.snd).filter (fun x => !exp.contains x)
    if nextS.isEmpty && nextK.isEmpty then (acc, exp)
    else expandBetaArg r p n k (acc ++ nextS.eraseDups) (exp ++ nextK.eraseDups)

/-- Executable stack-aware exploration step for body of active β `(p, n)`. -/
def betaBodyStep (r : RefState) (p n : Nat) (argExp : List (Option ForkKey))
    (st : Endpoint × LocalCtx (Option ForkKey) × Bool) :
    List (Endpoint × LocalCtx (Option ForkKey) × Bool) :=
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

private def expandBetaBody (r : RefState) (p n : Nat) (argExp : List (Option ForkKey)) :
    Nat → List (Endpoint × LocalCtx (Option ForkKey) × Bool) →
    List (Endpoint × LocalCtx (Option ForkKey) × Bool)
  | 0, acc => acc
  | k + 1, acc =>
    let nextS := (acc.flatMap (betaBodyStep r p n argExp)).filter (fun x => !acc.contains x)
    if nextS.isEmpty then acc else expandBetaBody r p n argExp k (acc ++ nextS.eraseDups)

/-- Executable stack-aware safety checker for general non-direct keyed-mode `LAM × APP` β-steps
    with live root `.dupPos` nodes (zero fuel dependence!). -/
def isStackSafeBeta (r : RefState) (f : Frame) : Bool :=
  if f.action == beta && !isIdentityBeta f then
    let g := r.net
    let p := f.positiveId
    let n := f.negativeId
    let fuel := 4 * g.nodes.length + 4
    let (argS, argExp) := expandBetaArg r p n fuel [(.port n 1, [])] []
    let bodyS := expandBetaBody r p n argExp fuel [(.port p 2, [], true)]
    let argClosed := argS.contains (.port n 1, []) && argS.all fun s =>
      let (kids, ks) := betaArgStep r p n s
      kids.all (argS.contains ·) && ks.all (argExp.contains ·)
    let bodyClosed := bodyS.contains (.port p 2, [], true) && bodyS.all fun s =>
      (betaBodyStep r p n argExp s).all (bodyS.contains ·)
    let argAway := argS.all fun (e, _) =>
      match Readback.mate g e with
      | some (.port i _) => i != p && i != n
      | _ => true
    let bodyAway := bodyS.all fun (e, ls, clean) =>
      match Readback.mate g e with
      | some (.port i s) =>
        if i == p && s == 1 then
          clean && argExp.all (fun k => (lGet ls k).isEmpty)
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

private theorem keyed_arg_transfer [DecidableEq K]
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g p n .lam .app)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (ArgS : Endpoint → LocalCtx K → Prop) (ArgExp : K → Prop)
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
    (locals Γ : List Nat)
    (hNoBindLocal : ∀ e ls i, ArgS e ls → g.HasWire e (.port i 1) → (i, .lam) ∈ g.nodes → i ∉ locals)
    (fuel : Nat) (locals' : List Nat) (ls : LocalCtx K) (st₁ st₂ : FanContext.Context K)
    (e e' : Endpoint) (a : Term)
    (hIn : ArgS e ls)
    (hExpAgree : ∀ k, ArgExp k → st₂ k = st₁ k)
    (hHead : ∀ i s, g.HasWire e (.port i s) → (IdentityBetaContext.after g p n).HasWire e' (.port i s))
    (hit : rawRead g keyFn₁ fuel (locals' ++ Γ) (applyLocal ls st₁) e = some a) :
    rawRead (IdentityBetaContext.after g p n) keyFn₂ fuel (locals' ++ locals ++ Γ) (applyLocal ls st₂) e' =
      some (a.rename (shiftAbove locals'.length locals.length)) := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have hRetain : ∀ {u w : Endpoint}, g.HasWire u w → u.away p n → w.away p n →
      (IdentityBetaContext.after g p n).HasWire u w := fun hw hu hwa =>
    hw.elim (fun m => .inl (contract_retains_wire m hu hwa)) (fun m => .inr (contract_retains_wire m hwa hu))
  induction fuel generalizing locals' ls st₁ st₂ e e' a with
  | zero => cases hit
  | succ k ih =>
    rw [rawRead_succ] at hit
    unfold rawMove at hit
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
          simp only [hlab, Option.map_none] at hit
          rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit
        | some tag =>
          have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
          have hlt : i < g.nextId := g.lt_nextId_of_mem liveI
          have hOldM := rawMove_of_wire reg keyFn₁ w liveI (applyLocal ls st₁)
          have hNewW := hHead i slot w
          have hNewM := rawMove_of_wire after keyFn₂ hNewW (contract_retains_node liveI hp hn) (applyLocal ls st₂)
          rw [hKeySurv i tag hlt hp hn] at hNewM
          have hStep := hArgStep e ls i slot tag hIn w liveI hp hn
          have hNextHead : ∀ (s' : Nat) (ls' : LocalCtx K), ArgS (.port i s') ls' →
              ∀ m s'', g.HasWire (.port i s') (.port m s'') →
                (IdentityBetaContext.after g p n).HasWire (.port i s') (.port m s'') :=
            fun s' ls' hS' m s'' hw' => hRetain hw' ⟨hp, hn⟩ (hArgAway _ _ m s'' hS' hw')
          simp only [hlab, Option.map_some] at hit
          rw [rawRead_succ, hNewM]
          cases tag with
          | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit
          | frc =>
            rcases slot with _ | s1
            · simp only [action, classify] at hit ⊢
              have hS1 := (hStep.2.2.2.1 (.inl rfl)).1 rfl
              exact ih locals' ls st₁ st₂ (.port i 1) (.port i 1) a hS1 hExpAgree (hNextHead 1 ls hS1) hit
            · rcases s1 with _ | _
              · simp only [action, classify] at hit ⊢
                have hS0 := (hStep.2.2.2.1 (.inl rfl)).2 rfl
                exact ih locals' ls st₁ st₂ (.port i 0) (.port i 0) a hS0 hExpAgree (hNextHead 0 ls hS0) hit
              · simp [action, classify] at hit
          | nfrcPos =>
            rcases slot with _ | s1
            · simp only [action, classify] at hit ⊢
              have hS1 := (hStep.2.2.2.1 (.inr (.inl rfl))).1 rfl
              exact ih locals' ls st₁ st₂ (.port i 1) (.port i 1) a hS1 hExpAgree (hNextHead 1 ls hS1) hit
            · rcases s1 with _ | _
              · simp only [action, classify] at hit ⊢
                have hS0 := (hStep.2.2.2.1 (.inr (.inl rfl))).2 rfl
                exact ih locals' ls st₁ st₂ (.port i 0) (.port i 0) a hS0 hExpAgree (hNextHead 0 ls hS0) hit
              · simp [action, classify] at hit
          | nfrcNeg =>
            rcases slot with _ | s1
            · simp only [action, classify] at hit ⊢
              have hS1 := (hStep.2.2.2.1 (.inr (.inr rfl))).1 rfl
              exact ih locals' ls st₁ st₂ (.port i 1) (.port i 1) a hS1 hExpAgree (hNextHead 1 ls hS1) hit
            · rcases s1 with _ | _
              · simp only [action, classify] at hit ⊢
                have hS0 := (hStep.2.2.2.1 (.inr (.inr rfl))).2 rfl
                exact ih locals' ls st₁ st₂ (.port i 0) (.port i 0) a hS0 hExpAgree (hNextHead 0 ls hS0) hit
              · simp [action, classify] at hit
          | lam =>
            rcases slot with _ | s1
            · simp only [action, classify, Option.map_some] at hit ⊢
              obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
              have hS2 := hStep.1 rfl rfl
              have hRec := ih (i :: locals') ls st₁ st₂ (.port i 2) (.port i 2) body hS2 hExpAgree (hNextHead 2 ls hS2) hB
              simp only [List.cons_append, List.length_cons, ← liftRename_shiftAbove] at hRec
              rw [hRec]; rfl
            · rcases s1 with _ | _
              · simp only [action, classify, Option.map_some] at hit ⊢
                cases hpos : positions (locals' ++ Γ) i with
                | nil => simp [hpos] at hit
                | cons idx tl =>
                  cases tl with
                  | cons _ _ => simp [hpos] at hit
                  | nil =>
                    rw [hpos] at hit; dsimp only at hit; cases hit
                    have hNotIn : i ∉ locals := hNoBindLocal e ls i hIn w liveI
                    rw [positions_weaken hNotIn hpos]; rfl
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
                  obtain ⟨hS0, hS1⟩ := hStep.2.1 rfl rfl
                  rw [ih locals' ls st₁ st₂ (.port i 0) (.port i 0) fn hS0 hExpAgree (hNextHead 0 ls hS0) hF,
                      ih locals' ls st₁ st₂ (.port i 1) (.port i 1) arg hS1 hExpAgree (hNextHead 1 ls hS1) hA]
                  rfl
                · simp [action, classify] at hit
          | lapp =>
            rcases slot with _ | _
            · simp only [action, classify, Option.map_some] at hit ⊢
              obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
              obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
              obtain ⟨hS2, hS1⟩ := hStep.2.2.1 rfl rfl
              rw [ih locals' ls st₁ st₂ (.port i 2) (.port i 2) fn hS2 hExpAgree (hNextHead 2 ls hS2) hF,
                  ih locals' ls st₁ st₂ (.port i 1) (.port i 1) arg hS1 hExpAgree (hNextHead 1 ls hS1) hA]
              rfl
            · simp [action, classify] at hit
          | dupNeg =>
            rcases slot with _ | s1
            · simp [action, classify] at hit
            · rcases s1 with _ | s2
              · simp only [action] at hit ⊢
                rw [applyLocal_lPush] at hit ⊢
                have hS0 := (hStep.2.2.2.2.1 rfl).1 rfl
                exact ih locals' _ st₁ st₂ (.port i 0) (.port i 0) a hS0 hExpAgree (hNextHead 0 _ hS0) hit
              · rcases s2 with _ | _
                · simp only [action] at hit ⊢
                  rw [applyLocal_lPush] at hit ⊢
                  have hS0 := (hStep.2.2.2.2.1 rfl).2 rfl
                  exact ih locals' _ st₁ st₂ (.port i 0) (.port i 0) a hS0 hExpAgree (hNextHead 0 _ hS0) hit
                · simp [action, classify] at hit
          | dupPos =>
            rcases slot with _ | _
            · simp only [action] at hit ⊢
              cases hPop : lPop (keyFn₁ i .dupPos) ls with
              | some res =>
                rcases res with ⟨b, ls'⟩
                obtain ⟨hAt1, hSet1⟩ := applyLocal_lPop_some hPop st₁
                obtain ⟨hAt2, hSet2⟩ := applyLocal_lPop_some hPop st₂
                rw [hAt1] at hit; rw [hAt2]
                dsimp only at hit ⊢
                have hS := (hStep.2.2.2.2.2 rfl rfl).1 b ls' hPop
                have hEq1 : (fun l => if l = keyFn₁ i .dupPos then applyLocal ls' st₁ (keyFn₁ i .dupPos) else applyLocal ls st₁ l) =
                    applyLocal ls' st₁ := hSet1
                have hEq2 : (fun l => if l = keyFn₁ i .dupPos then applyLocal ls' st₂ (keyFn₁ i .dupPos) else applyLocal ls st₂ l) =
                    applyLocal ls' st₂ := hSet2
                change rawRead g keyFn₁ k (locals' ++ Γ)
                    (fun l => if l = keyFn₁ i .dupPos then applyLocal ls' st₁ (keyFn₁ i .dupPos) else applyLocal ls st₁ l)
                    (.port i (if b then 2 else 1)) = some a at hit
                change rawRead (IdentityBetaContext.after g p n) keyFn₂ k (locals' ++ locals ++ Γ)
                    (fun l => if l = keyFn₁ i .dupPos then applyLocal ls' st₂ (keyFn₁ i .dupPos) else applyLocal ls st₂ l)
                    (.port i (if b then 2 else 1)) = _
                rw [hEq1] at hit; rw [hEq2]
                exact ih locals' ls' st₁ st₂ (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) a
                  hS hExpAgree (hNextHead _ ls' hS) hit
              | none =>
                obtain ⟨hExp, hS1, hS2⟩ := (hStep.2.2.2.2.2 rfl rfl).2 hPop
                have hNone1 := applyLocal_lPop_none hPop st₁
                have hNone2 := applyLocal_lPop_none hPop st₂
                rw [(hNone1 []).2.1] at hit
                rw [(hNone2 []).2.1, hExpAgree _ hExp]
                cases hst1 : st₁ (keyFn₁ i .dupPos) with
                | nil => simp [hst1] at hit
                | cons b tail =>
                  simp only [hst1] at hit ⊢
                  have hEq1 := (hNone1 tail).2.2
                  have hEq2 := (hNone2 tail).2.2
                  change rawRead g keyFn₁ k (locals' ++ Γ)
                      (fun l => if l = keyFn₁ i .dupPos then tail else applyLocal ls st₁ l)
                      (.port i (if b then 2 else 1)) = some a at hit
                  change rawRead (IdentityBetaContext.after g p n) keyFn₂ k (locals' ++ locals ++ Γ)
                      (fun l => if l = keyFn₁ i .dupPos then tail else applyLocal ls st₂ l)
                      (.port i (if b then 2 else 1)) = _
                  rw [hEq1] at hit; rw [hEq2]
                  have hAgree' : ∀ k', ArgExp k' →
                      (fun l => if l = keyFn₁ i .dupPos then tail else st₂ l) k' =
                      (fun l => if l = keyFn₁ i .dupPos then tail else st₁ l) k' := by
                    intro k' hk'; by_cases hEqK : k' = keyFn₁ i .dupPos
                    · simp [hEqK]
                    · simp [hEqK, hExpAgree k' hk']
                  cases b with
                  | false => exact ih locals' ls _ _ (.port i 1) (.port i 1) a hS1 hAgree' (hNextHead 1 ls hS1) hit
                  | true => exact ih locals' ls _ _ (.port i 2) (.port i 2) a hS2 hAgree' (hNextHead 2 ls hS2) hit
            · simp [action, classify] at hit

private theorem keyed_body_substitute [DecidableEq K]
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g p n .lam .app)
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (ArgS : Endpoint → LocalCtx K → Prop) (ArgExp : K → Prop)
    (BodyS : Endpoint → LocalCtx K → Bool → Prop)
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
    (hBodyAway : ∀ e ls clean i slot, BodyS e ls clean → g.HasWire e (.port i slot) →
      (i = p ∧ slot = 1 ∧ clean = true ∧ ∀ k, ArgExp k → lGet ls k = []) ∨ (i ≠ p ∧ i ≠ n))
    (hBodyStep : ∀ e ls clean i slot tag, BodyS e ls clean → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → BodyS (.port i 2) ls clean) ∧
      (tag = .app → slot = 2 → BodyS (.port i 0) ls clean ∧ BodyS (.port i 1) ls clean) ∧
      (tag = .lapp → slot = 0 → BodyS (.port i 2) ls clean ∧ BodyS (.port i 1) ls clean) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → BodyS (.port i 1) ls clean) ∧ (slot = 1 → BodyS (.port i 0) ls clean)) ∧
      (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls) clean) ∧
                       (slot = 2 → BodyS (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls) clean)) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → BodyS (.port i (if b then 2 else 1)) ls' clean) ∧
        (lPop (keyFn₁ i .dupPos) ls = none →
          ∃ clean', (clean' = true → clean = true ∧ ¬ ArgExp (keyFn₁ i .dupPos)) ∧
            BodyS (.port i 1) ls clean' ∧ BodyS (.port i 2) ls clean')))
    (hLamDisj : ∀ e ls clean i, BodyS e ls clean → g.HasWire e (.port i 0) → (i, .lam) ∈ g.nodes →
      ∀ ea lsa, ArgS ea lsa → g.HasWire ea (.port i 1) → False)
    {argFuel : Nat} {Γ : List Nat} {stApp : FanContext.Context K} {a : Term}
    (argHit : rawRead g keyFn₁ argFuel Γ stApp (.port n 1) = some a)
    (fuel : Nat) (locals : List Nat) (ls : LocalCtx K) (clean : Bool)
    (stBase : FanContext.Context K) (e e' : Endpoint) (t : Term)
    (hIn : BodyS e ls clean)
    (hClean : clean = true → ∀ k, ArgExp k → stBase k = stApp k)
    (hLocalsDisj : ∀ ea lsa x, ArgS ea lsa → g.HasWire ea (.port x 1) → (x, .lam) ∈ g.nodes → x ∉ locals)
    (hLink : (g.HasWire e (.port p 1) → e' = e ∧ e.away p n) ∧
             (∀ i s, g.HasWire e (.port i s) → i ≠ p → i ≠ n → (IdentityBetaContext.after g p n).HasWire e' (.port i s)))
    (hit : rawRead g keyFn₁ fuel (locals ++ p :: Γ) (applyLocal ls stBase) e = some t) :
    ∃ fuel', rawRead (IdentityBetaContext.after g p n) keyFn₂ fuel' (locals ++ Γ) (applyLocal ls stBase) e' =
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
  induction fuel generalizing locals ls clean stBase e e' t with
  | zero => cases hit
  | succ k ih =>
    rw [rawRead_succ] at hit
    unfold rawMove at hit
    cases hm : Readback.mate g e with
    | none => simp [hm] at hit
    | some target =>
      cases target with
      | pin _ => simp [hm] at hit
      | port i slot =>
        have w : g.HasWire e (.port i slot) := PassiveReadNormal.mate_wire hm
        simp only [hm] at hit
        rcases hBodyAway e ls clean i slot hIn w with ⟨rfl, rfl, hClTrue, hLsEmpty⟩ | ⟨hp, hn⟩
        · -- Binder leaf `(.port p 1)`! Substitute `arg` across binder seam 1!
          rw [ReadbackSockets.label_of_mem reg live.2.1] at hit
          simp only [Option.map_some, action, classify] at hit
          cases hpos : positions (locals ++ i :: Γ) i with
          | nil => simp [hpos] at hit
          | cons idx tl =>
            cases tl with
            | cons _ _ => simp [hpos] at hit
            | nil =>
              rw [hpos] at hit; dsimp only at hit; cases hit
              have hIdxEq : idx = locals.length := positions_cut_eq hpos
              subst hIdxEq
              obtain ⟨rfl, heAway⟩ := hLink.1 w
              have hExpMatch : ∀ k, ArgExp k → applyLocal ls stBase k = stApp k := by
                intro k hk
                simp [applyLocal, hLsEmpty k hk, hClean hClTrue k hk]
              have hArgHead : ∀ m s, g.HasWire (.port n 1) (.port m s) →
                  (IdentityBetaContext.after g i n).HasWire e' (.port m s) := fun m s hwm =>
                NativeResidualBetaNonDirect.seam wf live 1 (.inl rfl) w.symm hwm heAway (hArgAway _ _ m s hArgSeed hwm)
              have hTr := keyed_arg_transfer wf live keyFn₁ keyFn₂ hKeySurv ArgS ArgExp hArgAway hArgStep
                locals Γ hLocalsDisj argFuel [] [] stApp (applyLocal ls stBase) (.port n 1) e' a
                hArgSeed hExpMatch hArgHead (by simpa [applyLocal_nil] using argHit)
              refine ⟨argFuel, ?_⟩
              simpa only [Term.substitute, NativeBetaBodySubstitution.replacement_cut,
                shiftAbove_zero, List.nil_append, applyLocal_nil] using hTr
        · -- Surviving node `i ∉ {p, n}`!
          cases hlab : Readback.label g i with
          | none =>
            simp only [hlab, Option.map_none] at hit
            rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit
          | some tag =>
            have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
            have hlt : i < g.nextId := g.lt_nextId_of_mem liveI
            have hNewW := hLink.2 i slot w hp hn
            have hNewM := rawMove_of_wire after keyFn₂ hNewW (contract_retains_node liveI hp hn) (applyLocal ls stBase)
            rw [hKeySurv i tag hlt hp hn] at hNewM
            have hStep := hBodyStep e ls clean i slot tag hIn w liveI hp hn
            simp only [hlab, Option.map_some] at hit
            cases tag with
            | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit
            | frc =>
              rcases slot with _ | s1
              · simp only [action, classify] at hit
                obtain ⟨f', hRec⟩ := ih locals ls clean stBase (.port i 1) (.port i 1) t
                  ((hStep.2.2.2.1 (.inl rfl)).1 rfl) hClean hLocalsDisj (mkChildLink (.port i 1) ⟨hp, hn⟩) hit
                exact ⟨f' + 1, by rw [rawRead_succ, hNewM]; simpa [action, classify] using hRec⟩
              · rcases s1 with _ | _
                · simp only [action, classify] at hit
                  obtain ⟨f', hRec⟩ := ih locals ls clean stBase (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.1 (.inl rfl)).2 rfl) hClean hLocalsDisj (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨f' + 1, by rw [rawRead_succ, hNewM]; simpa [action, classify] using hRec⟩
                · simp [action, classify] at hit
            | nfrcPos =>
              rcases slot with _ | s1
              · simp only [action, classify] at hit
                obtain ⟨f', hRec⟩ := ih locals ls clean stBase (.port i 1) (.port i 1) t
                  ((hStep.2.2.2.1 (.inr (.inl rfl))).1 rfl) hClean hLocalsDisj (mkChildLink (.port i 1) ⟨hp, hn⟩) hit
                exact ⟨f' + 1, by rw [rawRead_succ, hNewM]; simpa [action, classify] using hRec⟩
              · rcases s1 with _ | _
                · simp only [action, classify] at hit
                  obtain ⟨f', hRec⟩ := ih locals ls clean stBase (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.1 (.inr (.inl rfl))).2 rfl) hClean hLocalsDisj (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨f' + 1, by rw [rawRead_succ, hNewM]; simpa [action, classify] using hRec⟩
                · simp [action, classify] at hit
            | nfrcNeg =>
              rcases slot with _ | s1
              · simp only [action, classify] at hit
                obtain ⟨f', hRec⟩ := ih locals ls clean stBase (.port i 1) (.port i 1) t
                  ((hStep.2.2.2.1 (.inr (.inr rfl))).1 rfl) hClean hLocalsDisj (mkChildLink (.port i 1) ⟨hp, hn⟩) hit
                exact ⟨f' + 1, by rw [rawRead_succ, hNewM]; simpa [action, classify] using hRec⟩
              · rcases s1 with _ | _
                · simp only [action, classify] at hit
                  obtain ⟨f', hRec⟩ := ih locals ls clean stBase (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.1 (.inr (.inr rfl))).2 rfl) hClean hLocalsDisj (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  exact ⟨f' + 1, by rw [rawRead_succ, hNewM]; simpa [action, classify] using hRec⟩
                · simp [action, classify] at hit
            | lam =>
              rcases slot with _ | s1
              · simp only [action, classify, Option.map_some] at hit
                obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                have hDisj' : ∀ ea lsa x, ArgS ea lsa → g.HasWire ea (.port x 1) → (x, .lam) ∈ g.nodes → x ∉ i :: locals := by
                  intro ea lsa x hSa hwa hLx hmem
                  rcases List.mem_cons.mp hmem with rfl | htl
                  · exact hLamDisj e ls clean x hIn w liveI ea lsa hSa hwa
                  · exact hLocalsDisj ea lsa x hSa hwa hLx htl
                obtain ⟨f', hRec⟩ := ih (i :: locals) ls clean stBase (.port i 2) (.port i 2) body
                  (hStep.1 rfl rfl) hClean hDisj' (mkChildLink (.port i 2) ⟨hp, hn⟩) hB
                refine ⟨f' + 1, ?_⟩
                rw [rawRead_succ, hNewM]
                simp only [action, classify, Option.map_some, Term.substitute]
                simpa only [List.cons_append, List.length_cons, NativeBetaBodySubstitution.replacement] using congrArg (Option.map Term.lam) hRec
              · rcases s1 with _ | _
                · simp only [action, classify, Option.map_some] at hit
                  cases hpos : positions (locals ++ p :: Γ) i with
                  | nil => simp [hpos] at hit
                  | cons idx tl =>
                    cases tl with
                    | cons _ _ => simp [hpos] at hit
                    | nil =>
                      rw [hpos] at hit; dsimp only at hit; cases hit
                      obtain ⟨hNeLen, hDel⟩ := positions_delete hp hpos
                      refine ⟨1, ?_⟩
                      rw [rawRead_succ, hNewM]
                      simp only [action, classify, Option.map_some, hDel, Term.substitute,
                        NativeBetaBodySubstitution.replacement_other a hNeLen]
                · simp [action, classify] at hit
            | app =>
              rcases slot with _ | s1
              · simp [action, classify] at hit
              · rcases s1 with _ | s2
                · simp [action, classify] at hit
                · rcases s2 with _ | _
                  · simp only [action, classify, Option.map_some] at hit
                    obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                    obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                    obtain ⟨hS0, hS1⟩ := hStep.2.1 rfl rfl
                    obtain ⟨f1, rF⟩ := ih locals ls clean stBase (.port i 0) (.port i 0) fn
                      hS0 hClean hLocalsDisj (mkChildLink (.port i 0) ⟨hp, hn⟩) hF
                    obtain ⟨f2, rA⟩ := ih locals ls clean stBase (.port i 1) (.port i 1) arg
                      hS1 hClean hLocalsDisj (mkChildLink (.port i 1) ⟨hp, hn⟩) hA
                    refine ⟨max f1 f2 + 1, ?_⟩
                    rw [rawRead_succ, hNewM]
                    simp only [action, classify, Option.map_some, Term.substitute,
                      rawRead_mono rF (Nat.le_max_left f1 f2),
                      rawRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some]
                  · simp [action, classify] at hit
            | lapp =>
              rcases slot with _ | _
              · simp only [action, classify, Option.map_some] at hit
                obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                obtain ⟨hS2, hS1⟩ := hStep.2.2.1 rfl rfl
                obtain ⟨f1, rF⟩ := ih locals ls clean stBase (.port i 2) (.port i 2) fn
                  hS2 hClean hLocalsDisj (mkChildLink (.port i 2) ⟨hp, hn⟩) hF
                obtain ⟨f2, rA⟩ := ih locals ls clean stBase (.port i 1) (.port i 1) arg
                  hS1 hClean hLocalsDisj (mkChildLink (.port i 1) ⟨hp, hn⟩) hA
                refine ⟨max f1 f2 + 1, ?_⟩
                rw [rawRead_succ, hNewM]
                simp only [action, classify, Option.map_some, Term.substitute,
                  rawRead_mono rF (Nat.le_max_left f1 f2),
                  rawRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some]
              · simp [action, classify] at hit
            | dupNeg =>
              rcases slot with _ | s1
              · simp [action, classify] at hit
              · rcases s1 with _ | s2
                · simp only [action] at hit
                  rw [applyLocal_lPush] at hit
                  obtain ⟨f', hRec⟩ := ih locals _ clean stBase (.port i 0) (.port i 0) t
                    ((hStep.2.2.2.2.1 rfl).1 rfl) hClean hLocalsDisj (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                  refine ⟨f' + 1, ?_⟩
                  rw [rawRead_succ, hNewM]
                  simp only [action, applyLocal_lPush]; exact hRec
                · rcases s2 with _ | _
                  · simp only [action] at hit
                    rw [applyLocal_lPush] at hit
                    obtain ⟨f', hRec⟩ := ih locals _ clean stBase (.port i 0) (.port i 0) t
                      ((hStep.2.2.2.2.1 rfl).2 rfl) hClean hLocalsDisj (mkChildLink (.port i 0) ⟨hp, hn⟩) hit
                    refine ⟨f' + 1, ?_⟩
                    rw [rawRead_succ, hNewM]
                    simp only [action, applyLocal_lPush]; exact hRec
                  · simp [action, classify] at hit
            | dupPos =>
              rcases slot with _ | _
              · simp only [action] at hit
                cases hPop : lPop (keyFn₁ i .dupPos) ls with
                | some res =>
                  rcases res with ⟨b, ls'⟩
                  obtain ⟨hAt, hSet⟩ := applyLocal_lPop_some hPop stBase
                  rw [hAt] at hit; dsimp only at hit
                  change rawRead g keyFn₁ k (locals ++ p :: Γ)
                      (fun l => if l = keyFn₁ i .dupPos then applyLocal ls' stBase (keyFn₁ i .dupPos) else applyLocal ls stBase l)
                      (.port i (if b then 2 else 1)) = some t at hit
                  rw [hSet] at hit
                  obtain ⟨f', hRec⟩ := ih locals ls' clean stBase
                    (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) t
                    ((hStep.2.2.2.2.2 rfl rfl).1 b ls' hPop) hClean hLocalsDisj
                    (mkChildLink (.port i (if b then 2 else 1)) ⟨hp, hn⟩) hit
                  refine ⟨f' + 1, ?_⟩
                  rw [rawRead_succ, hNewM]
                  simp only [action, hAt]
                  change rawRead (IdentityBetaContext.after g p n) keyFn₂ f' (locals ++ Γ)
                      (fun l => if l = keyFn₁ i .dupPos then applyLocal ls' stBase (keyFn₁ i .dupPos) else applyLocal ls stBase l)
                      (.port i (if b then 2 else 1)) = _
                  rw [hSet]; exact hRec
                | none =>
                  obtain ⟨clean', hCl', hS1, hS2⟩ := (hStep.2.2.2.2.2 rfl rfl).2 hPop
                  have hNone := applyLocal_lPop_none hPop stBase
                  rw [(hNone []).2.1] at hit
                  cases hstB : stBase (keyFn₁ i .dupPos) with
                  | nil => simp [hstB] at hit
                  | cons b tail =>
                    simp only [hstB] at hit
                    change rawRead g keyFn₁ k (locals ++ p :: Γ)
                        (fun l => if l = keyFn₁ i .dupPos then tail else applyLocal ls stBase l)
                        (.port i (if b then 2 else 1)) = some t at hit
                    rw [(hNone tail).2.2] at hit
                    have hClean' : clean' = true → ∀ k', ArgExp k' →
                        (fun l => if l = keyFn₁ i .dupPos then tail else stBase l) k' = stApp k' := by
                      intro hct k' hk'
                      obtain ⟨hcl, hneK⟩ := hCl' hct
                      have hne : k' ≠ keyFn₁ i .dupPos := fun eq => hneK (eq ▸ hk')
                      simp [hne, hClean hcl k' hk']
                    have hSb : BodyS (.port i (if b then 2 else 1)) ls clean' := by
                      cases b with | false => exact hS1 | true => exact hS2
                    obtain ⟨f', hRec⟩ := ih locals ls clean'
                      (fun l => if l = keyFn₁ i .dupPos then tail else stBase l)
                      (.port i (if b then 2 else 1)) (.port i (if b then 2 else 1)) t
                      hSb hClean' hLocalsDisj (mkChildLink (.port i (if b then 2 else 1)) ⟨hp, hn⟩) hit
                    refine ⟨f' + 1, ?_⟩
                    rw [rawRead_succ, hNewM]
                    simp only [action, (hNone []).2.1, hstB]
                    change rawRead (IdentityBetaContext.after g p n) keyFn₂ f' (locals ++ Γ)
                        (fun l => if l = keyFn₁ i .dupPos then tail else applyLocal ls stBase l)
                        (.port i (if b then 2 else 1)) = _
                    rw [(hNone tail).2.2]; exact hRec
              · simp [action, classify] at hit

/-- **Core Goal 2B Theorem (`keyed_beta_develop`)**:
    General non-direct keyed-mode `LAM × APP` β-development with live root `.dupPos` nodes
    (including `.dupPos` directly attached to the contracted lambda's own binder!), developing
    all visible occurrences of `(p, n)` along `Steps Term.Beta`! -/
theorem keyed_beta_develop [DecidableEq K]
    {g : Net Tag} {pol : Polarity} {p n : Nat}
    (wf : g.WellFormed nativeSignature [pol])
    (live : ActiveAt nativeSignature g p n .lam .app)
    (nonIdent : ¬ g.HasWire (.port p 1) (.port p 2))
    (keyFn₁ keyFn₂ : Nat → Tag → K)
    (hKeySurv : ∀ i tag, i < g.nextId → i ≠ p → i ≠ n → keyFn₂ i tag = keyFn₁ i tag)
    (ArgS : Endpoint → LocalCtx K → Prop) (ArgExp : K → Prop)
    (BodyS : Endpoint → LocalCtx K → Bool → Prop)
    (hArgSeed : ArgS (.port n 1) [])
    (hBodySeed : BodyS (.port p 2) [] true)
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
    (hBodyAway : ∀ e ls clean i slot, BodyS e ls clean → g.HasWire e (.port i slot) →
      (i = p ∧ slot = 1 ∧ clean = true ∧ ∀ k, ArgExp k → lGet ls k = []) ∨ (i ≠ p ∧ i ≠ n))
    (hBodyStep : ∀ e ls clean i slot tag, BodyS e ls clean → g.HasWire e (.port i slot) → (i, tag) ∈ g.nodes →
      i ≠ p → i ≠ n →
      (tag = .lam → slot = 0 → BodyS (.port i 2) ls clean) ∧
      (tag = .app → slot = 2 → BodyS (.port i 0) ls clean ∧ BodyS (.port i 1) ls clean) ∧
      (tag = .lapp → slot = 0 → BodyS (.port i 2) ls clean ∧ BodyS (.port i 1) ls clean) ∧
      ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
        (slot = 0 → BodyS (.port i 1) ls clean) ∧ (slot = 1 → BodyS (.port i 0) ls clean)) ∧
      (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (lPush (keyFn₁ i .dupNeg) false ls) clean) ∧
                       (slot = 2 → BodyS (.port i 0) (lPush (keyFn₁ i .dupNeg) true ls) clean)) ∧
      (tag = .dupPos → slot = 0 →
        (∀ b ls', lPop (keyFn₁ i .dupPos) ls = some (b, ls') → BodyS (.port i (if b then 2 else 1)) ls' clean) ∧
        (lPop (keyFn₁ i .dupPos) ls = none →
          ∃ clean', (clean' = true → clean = true ∧ ¬ ArgExp (keyFn₁ i .dupPos)) ∧
            BodyS (.port i 1) ls clean' ∧ BodyS (.port i 2) ls clean')))
    (hLamDisj : ∀ e ls clean i, BodyS e ls clean → g.HasWire e (.port i 0) → (i, .lam) ∈ g.nodes →
      ∀ ea lsa, ArgS ea lsa → g.HasWire ea (.port i 1) → False)
    (fuel : Nat) (env : List Nat) (st : FanContext.Context K) (e : Endpoint) (v : Term)
    (hFresh : p ∉ env) (hAway : e.away p n)
    (hit : rawRead g keyFn₁ fuel env st e = some v) :
    ∃ count w, Steps Term.Beta count v w ∧
      ∃ fuel', rawRead (IdentityBetaContext.after g p n) keyFn₂ fuel' env st e = some w := by
  have reg := Regular.of_wellFormed wf
  have after := Regular.of_wellFormed (contract_wellFormed wf live
    (nativeRhs_valid _ _ false _ (IdentityBetaContext.native_patch false)))
  have hRetain : ∀ {u w : Endpoint}, g.HasWire u w → u.away p n → w.away p n →
      (IdentityBetaContext.after g p n).HasWire u w := fun hw hu hwa =>
    hw.elim (fun m => .inl (contract_retains_wire m hu hwa)) (fun m => .inr (contract_retains_wire m hwa hu))
  induction fuel generalizing env st e v with
  | zero => cases hit
  | succ k ih =>
    rw [rawRead_succ] at hit
    unfold rawMove at hit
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
          simp only [Option.map_some] at hit
          rcases slot with _ | s1
          · have eq := other_unique reg w.symm live.2.2.2.2.2
            rw [eq] at hAway; exact (hAway.2 rfl).elim
          · rcases s1 with _ | _
            · simp only [action, classify] at hit
              have hNil : positions env p = [] := positions_nil_of_forall_ne (fun x hx eq => hFresh (eq ▸ hx))
              simp [hNil] at hit
            · simp [action, classify] at hit
        · by_cases hn : i = n
          · subst i
            rw [ReadbackSockets.label_of_mem reg live.2.2.1] at hit
            simp only [Option.map_some] at hit
            rcases slot with _ | s1
            · simp [action, classify] at hit
            · rcases s1 with _ | s2
              · simp [action, classify] at hit
              · rcases s2 with _ | _
                · simp only [action, classify] at hit
                  obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                  cases k with
                  | zero => cases hF
                  | succ k1 =>
                    have hFnM : rawMove g keyFn₁ (.port n 0) st = (.abstraction p, st) := by
                      rw [rawMove_of_wire reg keyFn₁ live.2.2.2.2.2.symm live.2.1 st]; rfl
                    rw [rawRead_succ, hFnM] at hF; dsimp only at hF
                    obtain ⟨b, hBody, rfl⟩ := Option.map_eq_some_iff.mp hF
                    have hBodyLink : (g.HasWire (.port p 2) (.port p 1) → e = .port p 2 ∧ (Endpoint.port p 2).away p n) ∧
                        (∀ m s, g.HasWire (.port p 2) (.port m s) → m ≠ p → m ≠ n →
                          (IdentityBetaContext.after g p n).HasWire e (.port m s)) :=
                      ⟨fun hw => (nonIdent hw.symm).elim,
                       fun m s hw hmp hmn =>
                         (NativeResidualBetaNonDirect.seam wf live 2 (.inr rfl) hw w.symm ⟨hmp, hmn⟩ hAway).symm⟩
                    obtain ⟨f', hPost⟩ := keyed_body_substitute wf live keyFn₁ keyFn₂ hKeySurv
                      ArgS ArgExp BodyS hArgSeed hArgAway hArgStep hBodyAway hBodyStep hLamDisj
                      hA k1 [] [] true st (.port p 2) e b hBodySeed (fun _ _ _ => rfl)
                      (fun _ _ _ _ _ _ hm => nomatch hm) hBodyLink
                      (by simpa [applyLocal_nil] using hBody)
                    exact ⟨1, b.instantiate arg, .cons (.contract b arg) .nil, f',
                      by simpa [applyLocal_nil] using hPost⟩
                · simp [action, classify] at hit
          · -- Surviving node `i ∉ {p, n}`
            cases hlab : Readback.label g i with
            | none =>
              simp only [hlab, Option.map_none] at hit
              rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit
            | some tag =>
              have liveI : (i, tag) ∈ g.nodes := PassiveReadNormal.label_live hlab
              have hlt : i < g.nextId := g.lt_nextId_of_mem liveI
              have hNewW := hRetain w hAway ⟨hp, hn⟩
              have hNewM := rawMove_of_wire after keyFn₂ hNewW (contract_retains_node liveI hp hn) st
              rw [hKeySurv i tag hlt hp hn] at hNewM
              simp only [hlab, Option.map_some] at hit
              cases tag with
              | eraPos | eraNeg => rcases slot with _ | _ | _ | _ <;> simp [action, classify] at hit
              | frc | nfrcPos | nfrcNeg =>
                rcases slot with _ | s1
                · simp only [action, classify] at hit
                  obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 1) v hFresh ⟨hp, hn⟩ hit
                  exact ⟨c, w', hB, f' + 1, by rw [rawRead_succ, hNewM]; simpa [action, classify] using hR⟩
                · rcases s1 with _ | _
                  · simp only [action, classify] at hit
                    obtain ⟨c, w', hB, f', hR⟩ := ih env st (.port i 0) v hFresh ⟨hp, hn⟩ hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawRead_succ, hNewM]; simpa [action, classify] using hR⟩
                  · simp [action, classify] at hit
              | lam =>
                rcases slot with _ | s1
                · simp only [action, classify, Option.map_some] at hit
                  obtain ⟨body, hB, rfl⟩ := Option.map_eq_some_iff.mp hit
                  have hFresh' : p ∉ i :: env := fun hm => by
                    rcases List.mem_cons.mp hm with hpi | htl; exact hp hpi.symm; exact hFresh htl
                  obtain ⟨c, b', hBeta, f', hR⟩ := ih (i :: env) st (.port i 2) body hFresh' ⟨hp, hn⟩ hB
                  exact ⟨c, .lam b', beta_context Term.lam Term.Beta.body hBeta, f' + 1,
                    by rw [rawRead_succ, hNewM]; simp only [action, classify, Option.map_some, hR]⟩
                · rcases s1 with _ | _
                  · simp only [action, classify, Option.map_some] at hit
                    exact ⟨0, v, .nil, 1, by rw [rawRead_succ, hNewM]; simpa [action, classify] using hit⟩
                  · simp [action, classify] at hit
              | app =>
                rcases slot with _ | s1
                · simp [action, classify] at hit
                · rcases s1 with _ | s2
                  · simp [action, classify] at hit
                  · rcases s2 with _ | _
                    · simp only [action, classify, Option.map_some] at hit
                      obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                      obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                      obtain ⟨c1, fn', hBF, f1, rF⟩ := ih env st (.port i 0) fn hFresh ⟨hp, hn⟩ hF
                      obtain ⟨c2, arg', hBA, f2, rA⟩ := ih env st (.port i 1) arg hFresh ⟨hp, hn⟩ hA
                      exact ⟨c1 + c2, .app fn' arg',
                        NativeResidualBeta.append_steps
                          (beta_context (.app · arg) Term.Beta.fn hBF)
                          (beta_context (.app fn') Term.Beta.arg hBA),
                        max f1 f2 + 1,
                        by rw [rawRead_succ, hNewM]
                           simp only [action, classify, Option.map_some,
                             rawRead_mono rF (Nat.le_max_left f1 f2),
                             rawRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some]⟩
                    · simp [action, classify] at hit
              | lapp =>
                rcases slot with _ | _
                · simp only [action, classify, Option.map_some] at hit
                  obtain ⟨fn, hF, hR⟩ := Option.bind_eq_some_iff.mp hit
                  obtain ⟨arg, hA, rfl⟩ := Option.map_eq_some_iff.mp hR
                  obtain ⟨c1, fn', hBF, f1, rF⟩ := ih env st (.port i 2) fn hFresh ⟨hp, hn⟩ hF
                  obtain ⟨c2, arg', hBA, f2, rA⟩ := ih env st (.port i 1) arg hFresh ⟨hp, hn⟩ hA
                  exact ⟨c1 + c2, .app fn' arg',
                    NativeResidualBeta.append_steps
                      (beta_context (.app · arg) Term.Beta.fn hBF)
                      (beta_context (.app fn') Term.Beta.arg hBA),
                    max f1 f2 + 1,
                    by rw [rawRead_succ, hNewM]
                       simp only [action, classify, Option.map_some,
                         rawRead_mono rF (Nat.le_max_left f1 f2),
                         rawRead_mono rA (Nat.le_max_right f1 f2), Option.bind_some]⟩
                · simp [action, classify] at hit
              | dupNeg =>
                rcases slot with _ | s1
                · simp [action, classify] at hit
                · rcases s1 with _ | s2
                  · simp only [action] at hit
                    obtain ⟨c, w', hB, f', hR⟩ := ih env _ (.port i 0) v hFresh ⟨hp, hn⟩ hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawRead_succ, hNewM]; simpa [action] using hR⟩
                  · rcases s2 with _ | _
                    · simp only [action] at hit
                      obtain ⟨c, w', hB, f', hR⟩ := ih env _ (.port i 0) v hFresh ⟨hp, hn⟩ hit
                      exact ⟨c, w', hB, f' + 1, by rw [rawRead_succ, hNewM]; simpa [action] using hR⟩
                    · simp [action, classify] at hit
              | dupPos =>
                rcases slot with _ | _
                · simp only [action] at hit
                  cases hst : st (keyFn₁ i .dupPos) with
                  | nil => simp [hst] at hit
                  | cons b tl =>
                    simp only [hst] at hit
                    obtain ⟨c, w', hB, f', hR⟩ := ih env _ (.port i (if b then 2 else 1)) v hFresh ⟨hp, hn⟩ hit
                    exact ⟨c, w', hB, f' + 1, by rw [rawRead_succ, hNewM]; simpa [action, hst] using hR⟩
                · simp [action, classify] at hit

/-- **Step-Level Goal 2B Theorem (`step_keyed_beta`)**:
    Any reachable non-direct `LAM × APP` with `isStackSafeBeta r f = true` (even with live root
    `.dupPos` nodes attached to the contracted lambda!) advances `keyedRead` along `Steps Term.Beta`! -/
theorem step_keyed_beta {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (betaB : isStackSafeBeta r f = true)
    (input : keyedRead r v) :
    ∃ count w, Steps Term.Beta count v w ∧ keyedRead s w := by
  have hWf := reference_compiled_wellFormed ct pre
  have hReg := Regular.of_wellFormed hWf
  have hBefore : f.before = r.net := by cases fire; rfl
  unfold isStackSafeBeta at betaB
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
    let bodyS := expandBetaBody r p n argExp fuelB [(.port p 2, [], true)]
    let ArgS : Endpoint → LocalCtx (Option ForkKey) → Prop := fun e ls => (e, ls) ∈ argS
    let ArgExp : Option ForkKey → Prop := fun k => k ∈ argExp
    let BodyS : Endpoint → LocalCtx (Option ForkKey) → Bool → Prop := fun e ls cl => (e, ls, cl) ∈ bodyS
    have hAA : ∀ e ls i slot, ArgS e ls → r.net.HasWire e (.port i slot) → i ≠ p ∧ i ≠ n := by
      intro e ls i slot hIn hw
      have h := hArgAw (e, ls) hIn
      rw [ReadbackSockets.mate_of_wire hReg hw] at h
      simpa using h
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
    have hBA : ∀ e ls clean i slot, BodyS e ls clean → r.net.HasWire e (.port i slot) →
        (i = p ∧ slot = 1 ∧ clean = true ∧ ∀ k, ArgExp k → lGet ls k = []) ∨ (i ≠ p ∧ i ≠ n) := by
      intro e ls clean i slot hIn hw
      have h := hBodyAw (e, ls, clean) hIn
      dsimp only at h
      rw [ReadbackSockets.mate_of_wire hReg hw] at h
      dsimp only at h
      by_cases hLeaf : i = p ∧ slot = 1
      · rcases hLeaf with ⟨rfl, rfl⟩
        simp only [p, beq_self_eq_true, and_self, ↓reduceIte, Bool.and_eq_true,
          List.all_eq_true, List.isEmpty_iff] at h
        exact .inl ⟨rfl, rfl, h.1, h.2⟩
      · have hLeafF : ¬ ((i == f.positiveId) = true ∧ (slot == 1) = true) := by
          simp only [beq_iff_eq]
          exact hLeaf
        simp only [hLeafF, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h
        exact .inr h
    have hBS : ∀ e ls clean i slot tag, BodyS e ls clean → r.net.HasWire e (.port i slot) → (i, tag) ∈ r.net.nodes →
        i ≠ p → i ≠ n →
        (tag = .lam → slot = 0 → BodyS (.port i 2) ls clean) ∧
        (tag = .app → slot = 2 → BodyS (.port i 0) ls clean ∧ BodyS (.port i 1) ls clean) ∧
        (tag = .lapp → slot = 0 → BodyS (.port i 2) ls clean ∧ BodyS (.port i 1) ls clean) ∧
        ((tag = .frc ∨ tag = .nfrcPos ∨ tag = .nfrcNeg) →
          (slot = 0 → BodyS (.port i 1) ls clean) ∧ (slot = 1 → BodyS (.port i 0) ls clean)) ∧
        (tag = .dupNeg → (slot = 1 → BodyS (.port i 0) (lPush (labelKey r i .dupNeg) false ls) clean) ∧
                         (slot = 2 → BodyS (.port i 0) (lPush (labelKey r i .dupNeg) true ls) clean)) ∧
        (tag = .dupPos → slot = 0 →
          (∀ b ls', lPop (labelKey r i .dupPos) ls = some (b, ls') → BodyS (.port i (if b then 2 else 1)) ls' clean) ∧
          (lPop (labelKey r i .dupPos) ls = none →
            ∃ clean', (clean' = true → clean = true ∧ ¬ ArgExp (labelKey r i .dupPos)) ∧
              BodyS (.port i 1) ls clean' ∧ BodyS (.port i 2) ls clean')) := by
      intro e ls clean i slot tag hIn hw liveI hp hn
      have hC := hBodyCl (e, ls, clean) hIn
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
    have hLD : ∀ e ls clean i, BodyS e ls clean → r.net.HasWire e (.port i 0) → (i, .lam) ∈ r.net.nodes →
        ∀ ea lsa, ArgS ea lsa → r.net.HasWire ea (.port i 1) → False := by
      intro e ls clean i hIn hw liveI ea lsa hSa hwa
      have h := hLamDisjB (e, ls, clean) hIn
      dsimp only at h
      simp only [ReadbackSockets.mate_of_wire hReg hw, ReadbackSockets.label_of_mem hReg liveI,
        beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at h
      have hMem : i ∈ argS.filterMap fun (e, _) =>
          match Readback.mate r.net e with
          | some (.port j 1) => if Readback.label r.net j == some Tag.lam then some j else none
          | _ => none :=
        List.mem_filterMap.mpr ⟨(ea, lsa), hSa, by
          simp [ReadbackSockets.mate_of_wire hReg hwa, ReadbackSockets.label_of_mem hReg liveI]⟩
      exact Bool.noConfusion ((List.contains_iff_mem.mpr hMem).symm.trans h)
    cases fire with
    | @fire i j a b rhs cut rule =>
      have ha : a = .lam := congrArg Action.positive hAct
      have hb : b = .app := congrArg Action.negative hAct
      subst ha; subst hb
      rw [IdentityBetaContext.native_patch] at rule
      cases rule
      obtain ⟨fuel, hit⟩ := input
      exact keyed_beta_develop hWf cut hNonIdent (labelKey r) _ hSurv
        ArgS ArgExp BodyS hArgSeed hBodySeed hAA hAS hBA hBS hLD
        fuel [] (fun _ => []) (.pin 0) v (by simp) trivial hit
  · cases betaB

end KeyedBetaDevelopment

/-! ============================================================================
    PART 4 — Unified Two-Mode Coverage (`ReadsRoot ↔ keyedRead`),
             Strict Inclusion Chain, and Drop-In `contract_iff` Sharpening
    ============================================================================ -/

section TraceCoverage29H

/-- Sprint 27 Track 27D vacuous-only acceptance predicate (reproduced verbatim for strict
    inclusion proofs). -/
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

/-- Sprint 28 Track 28I keyed-mode acceptance predicate (reproduced verbatim for strict
    inclusion comparison). -/
def acceptsInKeyedMode28I (r : RefState) (f : Frame) : Bool :=
  isOutsideRoot f ||
  isVacuousLambdaCopy f ||
  isIdentityLambdaCopy f ||
  isUniqueKeyLambdaCopy r f ||
  isMatchingFanAnnihilation r f ||
  isEraserAction f.action

/-- Sprint 28 Track 28I two-mode trace checker (reproduced verbatim for strict comparison). -/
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

/-- Sprint 28 Track 28I residual uncovered predicate. -/
def hasRemainingRootLambdaCopy (fs : List Frame) : Bool :=
  !coveredLinear fs

/-- **Sprint 29 Track 29H Keyed-Mode Acceptance Predicate (`acceptsInKeyedMode29H`)**:
    Strictly extends Track 28I with:
    - Scoped-corridor shared-key `LAM × DUP-` (`isScopedKeyLambdaCopy`),
    - Keyed-mode `DUP+ × DUP-` commutation `same = false` (`isValidFanComm`),
    - Unconditional direct identity keyed β (`isIdentityBeta`),
    - General stack-aware non-direct keyed β with live root `.dupPos` (`isStackSafeBeta`),
    - Keyed-mode `DUP+ × APP`, `LAPP × DUP-`, and all demand/forcing rules! -/
def acceptsInKeyedMode29H (r : RefState) (f : Frame) : Bool :=
  isOutsideRoot f ||
  isVacuousLambdaCopy f ||
  isIdentityLambdaCopy f ||
  isScopedKeyLambdaCopy r f ||
  isMatchingFanAnnihilation r f ||
  isValidFanComm r f ||
  isIdentityBeta f ||
  isStackSafeBeta r f ||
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

/-- Two-mode executable trace checker (`ReadsRoot` mode ↔ `keyedRead` mode) for Track 29H:
    automatically returns to `ReadsRoot` mode whenever `noRootDupPos f.before = true`. -/
def coveredKeyedCommBetaAux (inKeyed : Bool) (past : List Frame) : List Frame → Bool
  | [] => true
  | f :: fs =>
    let r : RefState := ⟨f.before, past⟩
    let keyedNow := inKeyed && !noRootDupPos f.before
    if !keyedNow then
      if acceptsFrameVacuous f then
        coveredKeyedCommBetaAux false (f :: past) fs
      else if isIdentityLambdaCopy f || isScopedKeyLambdaCopy r f then
        coveredKeyedCommBetaAux true (f :: past) fs
      else
        false
    else
      if acceptsInKeyedMode29H r f then
        coveredKeyedCommBetaAux true (f :: past) fs
      else
        false

/-- Executable trace coverage predicate strictly extending upstream `noRootLambdaCopy`,
    Track 27D's `noNonVacuousRootLambdaCopy`, AND Track 28I's `coveredLinear`! -/
def coveredKeyedCommBeta (fs : List Frame) : Bool :=
  coveredKeyedCommBetaAux false [] fs

/-- Residual uncovered trace predicate (strictly smaller than upstream `hasRootLambdaCopy`,
    Track 27D's `hasNonVacuousRootLambdaCopy`, AND Track 28I's `hasRemainingRootLambdaCopy`!). -/
def hasRemainingKeyedCommBeta (fs : List Frame) : Bool :=
  !coveredKeyedCommBeta fs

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

private theorem coveredKeyedCommBetaAux_of_coveredLinearAux (inKeyed : Bool) (past : List Frame)
    (fs : List Frame) (h : coveredLinearAux inKeyed past fs = true) :
    coveredKeyedCommBetaAux inKeyed past fs = true := by
  induction fs generalizing inKeyed past with
  | nil => rfl
  | cons f fs ih =>
    unfold coveredLinearAux at h
    unfold coveredKeyedCommBetaAux
    dsimp only at h ⊢
    cases hKN : (inKeyed && !noRootDupPos f.before) with
    | false =>
      simp only [hKN, Bool.not_false, ↓reduceIte] at h ⊢
      cases hVac : acceptsFrameVacuous f with
      | true =>
        simp only [hVac, ↓reduceIte] at h ⊢
        exact ih false (f :: past) h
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
        have hAcc' := acceptsInKeyedMode29H_of_28I hAcc
        simp only [hAcc', ↓reduceIte]
        exact ih true (f :: past) h

/-- Strict inclusion (1): every Track 28I covered trace is covered by Track 29H. -/
theorem coveredKeyedCommBeta_of_coveredLinear {fs : List Frame} (h : coveredLinear fs = true) :
    coveredKeyedCommBeta fs = true :=
  coveredKeyedCommBetaAux_of_coveredLinearAux false [] fs h

private theorem coveredLinearAux_of_vacuous (past : List Frame) (fs : List Frame)
    (h : noNonVacuousRootLambdaCopy fs = true) :
    coveredLinearAux false past fs = true := by
  induction fs generalizing past with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨hd, tl⟩ := Bool.and_eq_true_iff.mp h
    simp only [coveredLinearAux, Bool.false_and, Bool.not_false, ↓reduceIte, hd]
    exact ih (f :: past) tl

/-- Strict inclusion (2): every Track 27D vacuous-covered trace is covered by Track 29H. -/
theorem coveredKeyedCommBeta_of_vacuous {fs : List Frame} (h : noNonVacuousRootLambdaCopy fs = true) :
    coveredKeyedCommBeta fs = true :=
  coveredKeyedCommBeta_of_coveredLinear (coveredLinearAux_of_vacuous [] fs h)

theorem hasRemainingRootLambdaCopy_of_hasRemainingKeyedCommBeta {fs : List Frame}
    (h : hasRemainingKeyedCommBeta fs = true) :
    hasRemainingRootLambdaCopy fs = true := by
  unfold hasRemainingKeyedCommBeta at h
  unfold hasRemainingRootLambdaCopy
  cases hLin : coveredLinear fs with
  | false => rfl
  | true =>
    have hc := coveredKeyedCommBeta_of_coveredLinear hLin
    simp [hc] at h

theorem hasNonVacuous_of_hasRemainingKeyedCommBeta {fs : List Frame}
    (h : hasRemainingKeyedCommBeta fs = true) :
    hasNonVacuousRootLambdaCopy fs = true := by
  unfold hasRemainingKeyedCommBeta at h
  unfold hasNonVacuousRootLambdaCopy
  cases hnv : noNonVacuousRootLambdaCopy fs with
  | false => rfl
  | true =>
    have hc := coveredKeyedCommBeta_of_vacuous hnv
    simp [hc] at h

theorem hasRootLambdaCopy_of_hasRemainingKeyedCommBeta {fs : List Frame}
    (h : hasRemainingKeyedCommBeta fs = true) :
    NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true := by
  have hnv := hasNonVacuous_of_hasRemainingKeyedCommBeta h
  unfold hasNonVacuousRootLambdaCopy noNonVacuousRootLambdaCopy acceptsFrameVacuous at hnv
  unfold NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy NativeNoRootLambdaCopyCoverage.noRootLambdaCopy
  simp only [Bool.not_eq_true', List.all_eq_false] at hnv ⊢
  obtain ⟨f, hmem, hf⟩ := hnv
  exact ⟨f, hmem, by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hf)).1⟩

private theorem step_keyed_mode_29H {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r s : RefState} {f : Frame} (ct : t.Closed)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (fire : RefFire o r f s) (acc : acceptsInKeyedMode29H r f = true)
    (hk : keyedRead r v) :
    ∃ n w, Steps Term.Beta n v w ∧ keyedRead s w := by
  have hWf := reference_compiled_wellFormed ct pre
  have hBefore : f.before = r.net := by cases fire; rfl
  unfold acceptsInKeyedMode29H at acc
  simp only [Bool.or_eq_true, beq_iff_eq] at acc
  rcases acc with (((((((((((((((((hOut | hVac) | hId) | hScop) | hAnn) | hComm) | hIdB) | hSafeB) | hEra) | hDupApp) | hLappDup) | hNfrcAnn) | hLamNfrc) | hNfrcApp) | hNfrcDup) | hDupNfrc) | hDupFrc) | hLamFrc)
  · have hOff : f.positiveId ∉ RootComponentProjection.names r.net := by
      unfold isOutsideRoot at hOut; simpa [hBefore] using hOut
    exact ⟨0, v, .nil, step_outside_keyedRead hWf fire hOff hk⟩
  · exact ⟨0, v, .nil, step_vacuous_lambdaCopy_keyedRead ct pre fire hVac hk⟩
  · exact ⟨0, v, .nil, step_identity_lambdaCopy_keyedRead ct pre fire hId hk⟩
  · exact ⟨0, v, .nil, step_scopedKey_lambdaCopy_keyedRead ct pre fire hScop hk⟩
  · exact ⟨0, v, .nil, step_matching_annihilation_keyedRead ct pre fire hAnn hk⟩
  · exact ⟨0, v, .nil, step_comm_keyedRead ct pre fire hComm hk⟩
  · exact step_keyed_identity_beta ct pre fire hIdB hk
  · exact step_keyed_beta ct pre fire hSafeB hk
  · have hE : f.action.positive = .eraPos ∨ f.action.negative = .eraNeg := by
      unfold isEraserAction at hEra; simpa using hEra
    exact ⟨0, v, .nil, step_eraser_keyedRead hWf fire hE hk⟩
  · exact ⟨0, v, .nil, step_dupPos_app_keyedRead ct pre fire hDupApp hk⟩
  · exact ⟨0, v, .nil, step_lapp_dupNeg_keyedRead ct pre fire hLappDup hk⟩
  · exact ⟨0, v, .nil, step_nfrc_ann_keyedRead hWf fire hNfrcAnn hk⟩
  · exact ⟨0, v, .nil, step_lam_nfrc_keyedRead hWf fire hLamNfrc hk⟩
  · exact ⟨0, v, .nil, step_nfrc_app_keyedRead hWf fire hNfrcApp hk⟩
  · exact ⟨0, v, .nil, step_nfrc_dupNeg_keyedRead ct pre fire hNfrcDup hk⟩
  · exact ⟨0, v, .nil, step_dupPos_unary_keyedRead ct pre fire (.inl rfl) hDupNfrc hk⟩
  · exact ⟨0, v, .nil, step_dupPos_unary_keyedRead ct pre fire (.inr rfl) hDupFrc hk⟩
  · exact ⟨0, v, .nil, step_lam_frc_keyedRead hWf fire hLamFrc hk⟩

private def ModeRead (inKeyed : Bool) (r : RefState) (v : Term) : Prop :=
  if inKeyed then keyedRead r v else DemandTransparentRead.ReadsRoot r.net v

private theorem trace_coveredKeyedCommBetaAux {A : Placement} {t v : Term} {o : Oracle} {steps : Nat}
    {r z : RefState} {fs : List Frame} (ct : t.Closed)
    (inKeyed : Bool)
    (pre : Steps (RefStep o) steps (refInit A t) r)
    (run : Trace (RefFire o) fs r z)
    (ok : coveredKeyedCommBetaAux inKeyed r.past fs = true)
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
    unfold coveredKeyedCommBetaAux at ok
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
        cases hNL : (isIdentityLambdaCopy f || isScopedKeyLambdaCopy r f) with
        | false => simp [hNL] at ok
        | true =>
          simp only [hNL, ↓reduceIte] at ok
          have hkR : keyedRead r v := readsRoot_implies_keyedRead hRR
          have hkMid : keyedRead mid v := by
            rcases Bool.or_eq_true_iff.mp hNL with hId | hScop
            · exact step_identity_lambdaCopy_keyedRead ct pre fire hId hkR
            · exact step_scopedKey_lambdaCopy_keyedRead ct pre fire hScop hkR
          exact ih true preMid (hPast ▸ ok) hkMid
    | true =>
      simp only [hKN, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ok
      have hInK : inKeyed = true := (Bool.and_eq_true_iff.mp hKN).1
      subst hInK
      cases hAcc : acceptsInKeyedMode29H r f with
      | false => simp [hAcc] at ok
      | true =>
        simp only [hAcc, ↓reduceIte] at ok
        obtain ⟨n, u, hBeta, hkMid⟩ := step_keyed_mode_29H ct pre fire hAcc input
        obtain ⟨m, w, hBeta2, hEnd⟩ := ih true preMid (hPast ▸ ok) hkMid
        exact ⟨n + m, w, NativeResidualBeta.append_steps hBeta hBeta2, hEnd⟩

/-- **Finite-Prefix Adequacy for Keyed `COMM` + Keyed β Traces (`finite_prefix_keyedCommBeta`)**:
    Every compiled trace with `coveredKeyedCommBeta fs = true` reconstructs an actual source
    `Term.Reduces` path, yields `keyedRead z w`, and uniquely determines the public reading! -/
theorem finite_prefix_keyedCommBeta {A : Placement} {t : Term} {o : Oracle} {fs : List Frame}
    {z : RefState} (ct : t.Closed) (run : Trace (RefFire o) fs (refInit A t) z)
    (ok : coveredKeyedCommBeta fs = true) :
    ∃ w, t.Reduces w ∧ keyedRead z w ∧
      ∀ v, reading.denotes (retained z) v ↔ v = w := by
  have initRead : DemandTransparentRead.ReadsRoot (refInit A t).net t :=
    ⟨_, DemandTransparentRead.compile_at_bound A ct⟩
  obtain ⟨_, w, steps, seen⟩ := trace_coveredKeyedCommBetaAux ct false .nil run ok initRead
  obtain ⟨fuel, hit⟩ := seen
  have out : reading.denotes (retained z) w :=
    NativeBalancedFanRead.raw_reachable ct run.steps hit
  exact ⟨w, NativeResidualBeta.reduces steps, ⟨fuel, hit⟩,
    fun _ => ⟨fun h => reading.unique h out, fun eq => eq ▸ out⟩⟩

/-- **Whole-Net Halt Adequacy (`halt_keyedCommBeta`)**:
    Every whole-net halt with `coveredKeyedCommBeta fs = true` yields the unique source β-normal
    form via `keyedRead` AND unconditionally satisfies `projects t (retained z)` — discharging
    BOTH ordinary `O2` halts AND `.dupPos`-carrying `O3` (`remainingScopes`) halts! -/
theorem halt_keyedCommBeta {D : Reports} {A : Placement} {t : Term} {fs : List Frame}
    {z : RefState} (ct : t.Closed) (done_ : Halt D A t fs z)
    (ok : coveredKeyedCommBeta fs = true) :
    ∃ w, keyedRead z w ∧ t.NormalFormOf w ∧ projects t (retained z) := by
  obtain ⟨o, run⟩ := FiniteNativeReplay.fixed done_.1
  obtain ⟨w, red, hk, obs⟩ := finite_prefix_keyedCommBeta ct run ok
  have stop := (ref_terminal_iff o z).mpr done_.2
  have hNorm : w.normal = true := keyedRead_terminal_normal ct run.steps stop hk
  have nf : t.NormalFormOf w := ⟨red, hNorm⟩
  have hProj : projects t (retained z) :=
    (ScopedReferenceReading.projects_iff ct).mpr ⟨w, (obs w).mpr rfl, nf⟩
  exact ⟨w, hk, nf, hProj⟩

/-- **Confluence of Covered Keyed `COMM` + β Readings (`reads_join_keyedCommBeta`)**. -/
theorem reads_join_keyedCommBeta {A B : Placement} {t v w : Term} {o q : Oracle}
    {fs gs : List Frame} {r s : RefState} (ct : t.Closed)
    (left : Trace (RefFire o) fs (refInit A t) r)
    (right : Trace (RefFire q) gs (refInit B t) s)
    (lhs : coveredKeyedCommBeta fs = true) (rhs : coveredKeyedCommBeta gs = true)
    (first : reading.denotes (retained r) v) (second : reading.denotes (retained s) w) :
    ∃ z, v.Reduces z ∧ w.Reduces z := by
  obtain ⟨_, red, _, obs⟩ := finite_prefix_keyedCommBeta ct left lhs
  obtain ⟨_, other, _, view⟩ := finite_prefix_keyedCommBeta ct right rhs
  exact ((obs _).mp first ▸ (view _).mp second ▸ red.confluent other)

/-- **Whole-Net Halt Agreement Across Placements & Oracles (`halts_agree_keyedCommBeta`)**. -/
theorem halts_agree_keyedCommBeta {D E : Reports} {A B : Placement} {t : Term}
    {fs gs : List Frame} {r s : RefState} (ct : t.Closed)
    (left : Halt D A t fs r) (right : Halt E B t gs s)
    (lhs : coveredKeyedCommBeta fs = true) (rhs : coveredKeyedCommBeta gs = true) :
    ∃ v, t.NormalFormOf v ∧ (∀ a, reading.denotes (retained r) a ↔ a = v) ∧
      (∀ a, reading.denotes (retained s) a ↔ a = v) := by
  obtain ⟨v, _, nf, pl⟩ := halt_keyedCommBeta ct left lhs
  obtain ⟨w, _, other, pr⟩ := halt_keyedCommBeta ct right rhs
  obtain ⟨a, readA, na⟩ := (ScopedReferenceReading.projects_iff ct).mp pl
  obtain ⟨b, readB, nb⟩ := (ScopedReferenceReading.projects_iff ct).mp pr
  have eqA := na.unique nf
  have eqB := nb.unique nf
  subst a; subst b
  exact ⟨v, nf, fun _ => ⟨fun h => reading.unique h readA, fun eq => eq ▸ readA⟩,
    fun _ => ⟨fun h => reading.unique h readB, fun eq => eq ▸ readB⟩⟩

/-- **DROP-IN STRICT SHARPENING OF UPSTREAM `NativeNoRootLambdaCopyCoverage.contract_iff` AND
    TRACK 28I'S `contract_iff_linear_nonvacuous_sharpening` (`contract_iff_keyed_comm_beta_sharpening`)**:
    Eliminates ALL traces covered by `coveredKeyedCommBeta` — including shared-key `LAM × DUP-`,
    keyed-mode `DUP+ × DUP-` `COMM` (`same = false`), keyed-mode `DUP+ × APP` / `LAPP × DUP-` /
    demand rules, direct identity keyed β, AND stack-safe non-direct keyed β with live root
    `.dupPos` — from BOTH Obligation (b) (`O2`) AND Obligation (c) (`O3`), leaving ONLY
    `hasRemainingKeyedCommBeta fs = true`! -/
theorem contract_iff_keyed_comm_beta_sharpening (D : Reports) :
    Contract D (reading.observe retained) ↔
      LampingReportAgreement.StableBindings (reader D) ReachableSourceReference.closedInputs ∧
      (∀ {A t fs r v}, t.Closed → Halt D A t fs r → hasRemainingKeyedCommBeta fs = true →
        ReadsRoot r.net v → Quot.mk Term.Beta t = Quot.mk Term.Beta v) ∧
      (∀ {A t fs r}, t.Closed → Halt D A t fs r → hasRemainingKeyedCommBeta fs = true →
        (¬ ∃ v, ReadsRoot r.net v) → remainingScopes t r) ∧
      (∀ {t u}, t.Closed → ¬ t.Affine → ¬ LampingCommCriterion.Covered t → t.nextBeta = some u →
        frontier (reader D) u → frontier (reader D) t) := by
  rw [NativeNoRootLambdaCopyCoverage.contract_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨ordinary, scopes, expand⟩
    exact ⟨fun ct hd hrem raw => ordinary ct hd (hasRootLambdaCopy_of_hasRemainingKeyedCommBeta hrem) raw,
           fun ct hd hrem miss => scopes ct hd (hasRootLambdaCopy_of_hasRemainingKeyedCommBeta hrem) miss,
           expand⟩
  · rintro ⟨ordinary, scopes, expand⟩
    refine ⟨?_, ?_, expand⟩
    · intro A t fs r v ct hd _ raw
      cases test : coveredKeyedCommBeta fs with
      | false =>
        have hrem : hasRemainingKeyedCommBeta fs = true := by
          simp [hasRemainingKeyedCommBeta, test]
        exact ordinary ct hd hrem raw
      | true =>
        obtain ⟨_, _, _, proj⟩ := halt_keyedCommBeta ct hd test
        obtain ⟨o, run⟩ := FiniteNativeReplay.fixed hd.1
        exact (NativePrefixPublicRead.ordinary_halt_iff_conversion ct run.steps
          ((ref_terminal_iff o _).mpr hd.2) raw).mp proj
    · intro A t fs r ct hd _ miss
      cases test : coveredKeyedCommBeta fs with
      | false =>
        have hrem : hasRemainingKeyedCommBeta fs = true := by
          simp [hasRemainingKeyedCommBeta, test]
        exact scopes ct hd hrem miss
      | true =>
        obtain ⟨_, _, _, proj⟩ := halt_keyedCommBeta ct hd test
        obtain ⟨o, run⟩ := FiniteNativeReplay.fixed hd.1
        exact (NativeReferenceCoverage.remainingScopes_iff ct run.steps).mpr
          ((NativeReferenceObligations.scopedResult_iff ct).mpr proj)

end TraceCoverage29H

/-! ============================================================================
    PART 5 — Parametric Families & Concrete End-to-End `O2`/`O3` Full-Halt
             Strict-Extension Witnesses (`ffiy` and `C2 C2 → C4`!)
    ============================================================================ -/

section ParametricAndConcreteWitnesses

/-! ### 5.1 Parametric Family 1: Multi-Occurrence Iterated Identity Application `(λf. f^m (λy. y)) (λx. x)` -/

def iterAppBody : Nat → Term
  | 0 => .lam (.var 0)
  | m + 1 => .app (.var 0) (iterAppBody m)

/-- Closed non-affine UTLC family `(λf. f^m (λy. y)) (λx. x)` for arbitrary `m : Nat`
    (with `m` occurrences of `f`, strictly extending Track 28I's single-occurrence `λx. C[x]`). -/
def iterAppTerm (m : Nat) : Term :=
  .app (.lam (iterAppBody m)) (.lam (.var 0))

theorem iterAppBody_scoped (m : Nat) : (iterAppBody m).Scoped 1 := by
  induction m with
  | zero => simp [iterAppBody, Term.Scoped]
  | succ m ih => exact ⟨by simp [Term.Scoped], ih⟩

theorem iterAppTerm_closed (m : Nat) : (iterAppTerm m).Closed :=
  ⟨iterAppBody_scoped m, by simp [Term.Scoped]⟩

private theorem iterAppBody_instantiate_reduces (m : Nat) :
    ((iterAppBody m).instantiate (.lam (.var 0))).Reduces (.lam (.var 0)) := by
  induction m with
  | zero =>
    change (Term.lam (Term.var 0)).Reduces (Term.lam (Term.var 0))
    exact .refl _
  | succ m ih =>
    have hEq : (iterAppBody (m + 1)).instantiate (.lam (.var 0)) =
        .app (.lam (.var 0)) ((iterAppBody m).instantiate (.lam (.var 0))) := by
      simp [iterAppBody, Term.instantiate, Term.substitute]
    rw [hEq]
    have hStep : Term.Beta (.app (.lam (.var 0)) ((iterAppBody m).instantiate (.lam (.var 0))))
        ((iterAppBody m).instantiate (.lam (.var 0))) := by
      simpa [Term.instantiate, Term.substitute] using
        Term.Beta.contract (.var 0) ((iterAppBody m).instantiate (.lam (.var 0)))
    exact .step hStep ih

theorem iterAppTerm_normalForm (m : Nat) : (iterAppTerm m).NormalFormOf (.lam (.var 0)) :=
  ⟨.step (.contract (iterAppBody m) (.lam (.var 0))) (iterAppBody_instantiate_reduces m), rfl⟩

/-- **Parametric Family 1 Adequacy (`iterAppTerm_halt_adequacy`)**:
    For EVERY `m : Nat`, ANY placement `A`, ANY report `D`, and ANY covered whole-net halt of
    `(λf. f^m (λy. y)) (λx. x)`, the retained net uniquely reads `λy. y` via `keyedRead` AND
    satisfies `projects` (discharging BOTH `O2` and `O3`)! -/
theorem iterAppTerm_halt_adequacy (m : Nat) {D : Reports} {A : Placement}
    {fs : List Frame} {z : RefState}
    (done_ : Halt D A (iterAppTerm m) fs z) (ok : coveredKeyedCommBeta fs = true) :
    keyedRead z (.lam (.var 0)) ∧
    projects (iterAppTerm m) (retained z) ∧
    (∀ v, reading.denotes (retained z) v ↔ v = .lam (.var 0)) := by
  obtain ⟨w, hk, nf, proj⟩ := halt_keyedCommBeta (iterAppTerm_closed m) done_ ok
  have hEq : w = .lam (.var 0) := nf.unique (iterAppTerm_normalForm m)
  subst hEq
  obtain ⟨o, run⟩ := FiniteNativeReplay.fixed done_.1
  obtain ⟨w', _, _, obs⟩ := finite_prefix_keyedCommBeta (iterAppTerm_closed m) run ok
  have hProj' := (ScopedReferenceReading.projects_iff (iterAppTerm_closed m)).mp proj
  obtain ⟨a, ha, nfa⟩ := hProj'
  have hEqA : a = .lam (.var 0) := nfa.unique (iterAppTerm_normalForm m)
  subst hEqA
  have hEqW' : w' = .lam (.var 0) := ((obs _).mp ha).symm
  subst hEqW'
  exact ⟨hk, proj, obs⟩

/-! ### 5.2 Parametric Family 2: Church Numerals `C_m = λf. λx. f^m x` & `C_2 C_2 → C_4` -/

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
    simp only [churchBody, Term.normal, ih, Bool.and_true]
    rfl

theorem churchNumeral_normal (m : Nat) : (churchNumeral m).normal = true :=
  churchBody_normal m

/-- Closed non-affine UTLC benchmark `C2 C2 = (λf. λx. f (f x)) (λf. λx. f (f x))`. -/
def c2c2Term : Term :=
  .app (churchNumeral 2) (churchNumeral 2)

theorem c2c2Term_closed : c2c2Term.Closed :=
  ⟨churchNumeral_closed 2, churchNumeral_closed 2⟩

theorem c2c2Term_normalForm : c2c2Term.NormalFormOf (churchNumeral 4) :=
  Term.normalizeFor_sound (fuel := 16) (by decide +kernel)

/-- **Parametric Family 2 Adequacy (`church_app_halt_adequacy`)**:
    For ANY `m n k : Nat` with `(C_m C_n).NormalFormOf C_k`, ANY placement `A`, ANY report `D`,
    and ANY covered whole-net halt of `C_m C_n`, the retained net uniquely reads `C_k` via
    `keyedRead` and unconditionally satisfies `projects` (discharging BOTH `O2` and `O3`)! -/
theorem church_app_halt_adequacy {m n k : Nat}
    (hNF : (Term.app (churchNumeral m) (churchNumeral n)).NormalFormOf (churchNumeral k))
    {D : Reports} {A : Placement} {fs : List Frame} {z : RefState}
    (done_ : Halt D A (.app (churchNumeral m) (churchNumeral n)) fs z)
    (ok : coveredKeyedCommBeta fs = true) :
    keyedRead z (churchNumeral k) ∧
    projects (.app (churchNumeral m) (churchNumeral n)) (retained z) ∧
    (∀ v, reading.denotes (retained z) v ↔ v = churchNumeral k) := by
  have hCl : (Term.app (churchNumeral m) (churchNumeral n)).Closed :=
    ⟨churchNumeral_closed m, churchNumeral_closed n⟩
  obtain ⟨w, hk, nf, proj⟩ := halt_keyedCommBeta hCl done_ ok
  have hEq : w = churchNumeral k := nf.unique hNF
  subst hEq
  obtain ⟨o, run⟩ := FiniteNativeReplay.fixed done_.1
  obtain ⟨w', _, _, obs⟩ := finite_prefix_keyedCommBeta hCl run ok
  obtain ⟨a, ha, nfa⟩ := (ScopedReferenceReading.projects_iff hCl).mp proj
  have hEqA : a = churchNumeral k := nfa.unique hNF
  subst hEqA
  have hEqW' : w' = churchNumeral k := ((obs _).mp ha).symm
  subst hEqW'
  exact ⟨hk, proj, obs⟩

/-! ### 5.3 Reusable Executable Trace Runner & Ordinary-Readback Blocker -/

def allAppPlacement : Placement := fun _ => true

/-- Semantic key-matching pairing oracle: on every live `DUP+ × DUP-` pair, compares the
    canonical `NativeRetainedFanNames.labelKey` tags (and short-circuits off fan pairs). -/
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
  | nil =>
    cases h; exact .nil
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

/-- Executable witness that ordinary `Readback.readAt` hits `.stuck` (e.g., a live `.dupPos`)
    for EVERY finite fuel `k : Nat`, certifying `¬ ∃ v, ReadsRoot g v` (genuine `O3`!). -/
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

/-! ### 5.4 Concrete Witness 1 (Full `O2` Halt): `(λf. f (f (λy. y))) (λx. x) → λy. y` -/

private def ffiySched : List (Nat × Nat × Tag × Tag) :=
  [(2, 1, .lam, .app),
   (7, 6, .lam, .dupNeg),
   (9, 4, .lam, .app),
   (8, 3, .lam, .app),
   (10, 11, .dupPos, .dupNeg),
   (5, 0, .lam, .nfrcNeg),
   (7, 8, .nfrcPos, .nfrcNeg)]

private def ffiyResult := runSchedule keyOracle ffiySched (refInit allAppPlacement (iterAppTerm 2))
private theorem ffiyResult_some : ffiyResult.isSome = true := by decide +kernel

/-- **Concrete Strict-Extension Witness 1 (Full Whole-Net `O2` Halt of `(λf. f (f (λy. y))) (λx. x)`)**:
    Exhibits an explicit 7-step live `RefFire keyOracle` trace to whole-net halt `z` such that:
    1. `Terminal (RefStep keyOracle) z` (genuine whole-net halt!),
    2. `hasRootLambdaCopy = true` AND `hasNonVacuousRootLambdaCopy = true` AND
       **`hasRemainingRootLambdaCopy = true`** (STRICTLY OUTSIDE Sprint 28 Track 28I!),
    3. Contains genuine keyed-mode non-direct `LAM × APP` β-steps with a LIVE root `.dupPos`
       (`noRootDupPos f.before = false`),
    4. `coveredKeyedCommBeta fs = true` (UNCONDITIONALLY COVERED by Track 29H!),
    5. Reconstructs the exact normal form `λy. y`, `keyedRead z (.lam (.var 0))`, ordinary
       `ReadsRoot z.net (.lam (.var 0))`, and `projects (iterAppTerm 2) (retained z)`! -/
theorem ffiy_keyed_beta_full_halt :
    ∃ (fs : List Frame) (z : RefState),
      Trace (RefFire keyOracle) fs (refInit allAppPlacement (iterAppTerm 2)) z ∧
      Terminal (RefStep keyOracle) z ∧
      NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true ∧
      hasNonVacuousRootLambdaCopy fs = true ∧
      hasRemainingRootLambdaCopy fs = true ∧
      (∃ f ∈ fs, f.action = beta ∧ noRootDupPos f.before = false) ∧
      coveredKeyedCommBeta fs = true ∧
      keyedRead z (.lam (.var 0)) ∧
      ReadsRoot z.net (.lam (.var 0)) ∧
      (iterAppTerm 2).NormalFormOf (.lam (.var 0)) ∧
      projects (iterAppTerm 2) (retained z) := by
  let pair := ffiyResult.get ffiyResult_some
  let fs := pair.1
  let z := pair.2
  have hTr : Trace (RefFire keyOracle) fs (refInit allAppPlacement (iterAppTerm 2)) z :=
    runSchedule_sound (Option.some_get ffiyResult_some).symm
  have hTerm : Terminal (RefStep keyOracle) z :=
    terminal_of_passive_wires (by decide +kernel)
  have hHasRoot : NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true := by decide +kernel
  have hHasNonVac : hasNonVacuousRootLambdaCopy fs = true := by decide +kernel
  have hOutside28I : hasRemainingRootLambdaCopy fs = true := by decide +kernel
  have hKeyedBeta : ∃ f ∈ fs, f.action = beta ∧ noRootDupPos f.before = false := by
    have hAny : fs.any (fun f => f.action == beta && !noRootDupPos f.before) = true := by decide +kernel
    obtain ⟨f, hmem, hf⟩ := List.any_eq_true.mp hAny
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hf
    exact ⟨f, hmem, hf.1, hf.2⟩
  have hCov : coveredKeyedCommBeta fs = true := by decide +kernel
  obtain ⟨w, hRed, hk, hObs⟩ := finite_prefix_keyedCommBeta (iterAppTerm_closed 2) hTr hCov
  have hNorm : w.normal = true := keyedRead_terminal_normal (iterAppTerm_closed 2) hTr.steps hTerm hk
  have hNF : (iterAppTerm 2).NormalFormOf w := ⟨hRed, hNorm⟩
  have hEqW : w = .lam (.var 0) := hNF.unique (iterAppTerm_normalForm 2)
  subst hEqW
  have hOrd : ReadsRoot z.net (.lam (.var 0)) := ⟨8, by decide +kernel⟩
  have hProj : projects (iterAppTerm 2) (retained z) :=
    (ScopedReferenceReading.projects_iff (iterAppTerm_closed 2)).mpr
      ⟨.lam (.var 0), (hObs _).mpr rfl, hNF⟩
  exact ⟨fs, z, hTr, hTerm, hHasRoot, hHasNonVac, hOutside28I, hKeyedBeta, hCov, hk, hOrd, hNF, hProj⟩

/-! ### 5.5 Concrete Witness 2 (Full `O3` `remainingScopes` Halt): `C2 C2 → C4` (25 Steps!) -/

private def c2c2Sched : List (Nat × Nat × Tag × Tag) :=
  [(2, 1, .lam, .app),
   (7, 6, .lam, .dupNeg),
   (8, 15, .lam, .dupNeg),
   (14, 11, .dupPos, .dupNeg),
   (23, 10, .dupPos, .app),
   (18, 26, .dupPos, .dupNeg),
   (22, 9, .dupPos, .app),
   (31, 19, .dupPos, .dupNeg),
   (27, 30, .dupPos, .dupNeg),
   (13, 5, .lam, .app),
   (12, 4, .lam, .app),
   (17, 20, .lam, .dupNeg),
   (31, 24, .lam, .app),
   (30, 28, .lam, .app),
   (3, 0, .lam, .nfrcNeg),
   (16, 36, .lam, .nfrcNeg),
   (35, 21, .nfrcPos, .dupNeg),
   (41, 25, .nfrcPos, .app),
   (32, 44, .dupPos, .nfrcNeg),
   (38, 47, .nfrcPos, .nfrcNeg),
   (40, 29, .nfrcPos, .app),
   (51, 33, .nfrcPos, .dupNeg),
   (53, 46, .nfrcPos, .nfrcNeg),
   (52, 39, .nfrcPos, .nfrcNeg),
   (45, 50, .nfrcPos, .nfrcNeg)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private def c2c2Result := runSchedule keyOracle c2c2Sched (refInit allAppPlacement c2c2Term)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem c2c2Result_some : c2c2Result.isSome = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- **Concrete Strict-Extension Witness 2 (Full Whole-Net `O3` `remainingScopes` Halt of `C2 C2 → C4`)**:
    Exhibits an explicit 25-step live `RefFire keyOracle` trace from `refInit allAppPlacement c2c2Term`
    to whole-net halt `z` exercising ALL three Track 29H frontiers in a single end-to-end run:
    - Step 3: Shared-key root `LAM × DUP-` with live `.dupPos` (`isScopedKeyLambdaCopy`),
    - Step 4: Keyed-mode `DUP+ × DUP-` `COMM` (`same = false`, `isValidFanComm`),
    - Steps 13–14: Keyed-mode non-direct `LAM × APP` β-development with live root `.dupPos`
      (`isStackSafeBeta`),
    - Steps 5, 7, 15–25: Keyed-mode `DUP+ × APP` and demand rules (`LAM × NFRC-`, `NFRC+ × DUP-`,
      `NFRC+ × APP`, `DUP+ × NFRC-`, `NFRC+ × NFRC-`),
    and proves:
    1. `Terminal (RefStep keyOracle) z` (genuine whole-net halt!),
    2. `hasRootLambdaCopy = true`, `hasNonVacuousRootLambdaCopy = true`, AND
       **`hasRemainingRootLambdaCopy = true`** (STRICTLY OUTSIDE Sprint 28 Track 28I!),
    3. Explicit `COMM` (`same = false`) frame AND explicit keyed-mode β frame with live `.dupPos`,
    4. **`coveredKeyedCommBeta fs = true`** (UNCONDITIONALLY COVERED by Track 29H!),
    5. **`¬ ∃ v, ReadsRoot z.net v`** (ordinary readback is permanently blocked by retained `.dupPos`!),
    6. **`remainingScopes c2c2Term z`** (genuine `O3` Obligation (c) machine-checked witness!),
    7. `keyedRead z (churchNumeral 4)`, `c2c2Term.NormalFormOf (churchNumeral 4)`, and
       `projects c2c2Term (retained z)`! -/
theorem c2_c2_to_c4_full_halt_o3 :
    ∃ (fs : List Frame) (z : RefState),
      Trace (RefFire keyOracle) fs (refInit allAppPlacement c2c2Term) z ∧
      Terminal (RefStep keyOracle) z ∧
      NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true ∧
      hasNonVacuousRootLambdaCopy fs = true ∧
      hasRemainingRootLambdaCopy fs = true ∧
      (∃ f ∈ fs, f.action = ⟨.dupPos, .dupNeg, some false⟩) ∧
      (∃ f ∈ fs, f.action = beta ∧ noRootDupPos f.before = false) ∧
      coveredKeyedCommBeta fs = true ∧
      (¬ ∃ v, ReadsRoot z.net v) ∧
      remainingScopes c2c2Term z ∧
      keyedRead z (churchNumeral 4) ∧
      c2c2Term.NormalFormOf (churchNumeral 4) ∧
      projects c2c2Term (retained z) := by
  let pair := c2c2Result.get c2c2Result_some
  let fs := pair.1
  let z := pair.2
  have hTr : Trace (RefFire keyOracle) fs (refInit allAppPlacement c2c2Term) z :=
    runSchedule_sound (Option.some_get c2c2Result_some).symm
  have hTerm : Terminal (RefStep keyOracle) z :=
    terminal_of_passive_wires (by decide +kernel)
  have hHasRoot : NativeNoRootLambdaCopyCoverage.hasRootLambdaCopy fs = true := by decide +kernel
  have hHasNonVac : hasNonVacuousRootLambdaCopy fs = true := by decide +kernel
  have hOutside28I : hasRemainingRootLambdaCopy fs = true := by decide +kernel
  have hHasComm : ∃ f ∈ fs, f.action = ⟨.dupPos, .dupNeg, some false⟩ := by
    have hAny : fs.any (fun f => f.action == ⟨.dupPos, .dupNeg, some false⟩) = true := by decide +kernel
    obtain ⟨f, hmem, hf⟩ := List.any_eq_true.mp hAny
    exact ⟨f, hmem, beq_iff_eq.mp hf⟩
  have hKeyedBeta : ∃ f ∈ fs, f.action = beta ∧ noRootDupPos f.before = false := by
    have hAny : fs.any (fun f => f.action == beta && !noRootDupPos f.before) = true := by decide +kernel
    obtain ⟨f, hmem, hf⟩ := List.any_eq_true.mp hAny
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hf
    exact ⟨f, hmem, hf.1, hf.2⟩
  have hCov : coveredKeyedCommBeta fs = true := by decide +kernel
  have hBlocked : ¬ ∃ v, ReadsRoot z.net v :=
    no_readsRoot_of_readBlocked (b := 20) (by decide +kernel)
  obtain ⟨w, hRed, hk, hObs⟩ := finite_prefix_keyedCommBeta c2c2Term_closed hTr hCov
  have hNorm : w.normal = true := keyedRead_terminal_normal c2c2Term_closed hTr.steps hTerm hk
  have hNF : c2c2Term.NormalFormOf w := ⟨hRed, hNorm⟩
  have hEqW : w = churchNumeral 4 := hNF.unique c2c2Term_normalForm
  subst hEqW
  have hProj : projects c2c2Term (retained z) :=
    (ScopedReferenceReading.projects_iff c2c2Term_closed).mpr
      ⟨churchNumeral 4, (hObs _).mpr rfl, hNF⟩
  have hO3 : remainingScopes c2c2Term z :=
    (NativeReferenceCoverage.remainingScopes_iff c2c2Term_closed hTr.steps).mpr
      ((NativeReferenceObligations.scopedResult_iff c2c2Term_closed).mpr hProj)
  exact ⟨fs, z, hTr, hTerm, hHasRoot, hHasNonVac, hOutside28I, hHasComm, hKeyedBeta, hCov,
    hBlocked, hO3, hk, hNF, hProj⟩

end ParametricAndConcreteWitnesses

end S8S10.PortOrigin.KeyedCommBetaCoverage
