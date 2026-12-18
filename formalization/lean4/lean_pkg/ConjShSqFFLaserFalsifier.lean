/-!
Sprint 44 — Track 44A:
Surgical Red-Team Falsifier for `ConjSh = 0`, `SqFF = 0`, `SemStCAS <= 2`,
and `|V_amp / ≡_F| <= 6`.

Standalone `Init`-only Lean 4.24.0 formalization (0 imports, 0 forbidden tokens).

Contents:
1. Exact semantic-quotient production model (`QClass`, `QProd`, `isAmp`, `isSqFF`,
   `isSqNon0`, `isConjSh`).
2. Constructive refutation of `|V_amp / ≡_F| <= 6` (`theorem_vamp_le_6_refuted`,
   mirroring the minimal closed-UTLC witness `λx. G_SZ x` with `|V_amp| = 8` and
   `Union_4` with `|V_amp| = 14`), while simultaneously verifying `SqFF = 0`,
   `ConjSh = 0`, and `SemStCAS <= 2`.
3. Disjoint-union additive amplification theorem (`theorem_disjoint_union_preserves_invariants`):
   combining `m` disjoint quotients grows `|V_amp|` additively while preserving
   `SqFF = 0`, `ConjSh = 0`, and `SemStCAS <= 2`.
4. Exact 6-bucket forensic reconvergence obstruction dichotomy
   (`ReconvObstruction`, `theorem_reconv_obstruction_iff_not_conjSh`), proving
   that a reconvergent `cat` production triggers `ConjSh` iff it escapes all 6
   forensic obstruction buckets (mirror cancellation, abelianization escape,
   non-amplifying `[F, F]`, rank asymmetry, cheaper quotient derivation, and
   disjoint minimum-rank witnesses).
5. Non-`[F, F]` self-squaring separation (`theorem_sqNon0_compatible_with_sqFF_zero`).
6. Master theorem (`track44a_laser_falsifier_master`).
-/

namespace Sprint44A

-- ============================================================================
-- 1. Semantic Quotient Production Model (mirroring Sprint 43D / 44A D / ≡_F)
-- ============================================================================

structure QClass where
  cid : Nat
  ab0 : Bool        -- true iff ab(c) == (0, 0), i.e., c ∈ [F, F]
  pVal : Nat        -- semantic piece count P(c) >= 1
  rank : Nat        -- least-fixed-point SemStCAS rank(c)
  witAmp : List Nat -- canonical minimum-rank witness amplifying class IDs
  deriving DecidableEq

structure QProd where
  c1 : QClass
  c2 : QClass
  out : QClass
  deriving DecidableEq

def maxNat (a b : Nat) : Nat :=
  if a <= b then b else a

/-- A quotient production `c1 · c2 = out` is `[F, F]`-amplifying iff
    `ab(out) = (0,0)` and `P(out) > max(P(c1), P(c2))`. -/
def isAmp (pr : QProd) : Prop :=
  pr.out.ab0 = true ∧ maxNat pr.c1.pVal pr.c2.pVal < pr.out.pVal

/-- Direct `[F, F]` self-squaring (`SqFF`): `isAmp` with `c1.cid = c2.cid`. -/
def isSqFF (pr : QProd) : Prop :=
  isAmp pr ∧ pr.c1.cid = pr.c2.cid

/-- Non-`[F, F]` self-squaring (`SqNon0`): `ab(out) = false`, `c1 = c2`, `P(out) > P(c1)`. -/
def isSqNon0 (pr : QProd) : Prop :=
  pr.out.ab0 = false ∧ pr.c1.cid = pr.c2.cid ∧ pr.c1.pVal < pr.out.pVal

/-- Shared element predicate on two witness lists. -/
def hasShared (xs ys : List Nat) : Prop :=
  ∃ w : Nat, w ∈ xs ∧ w ∈ ys

/-- Disjointness of two witness lists. -/
def disjointLists (xs ys : List Nat) : Prop :=
  ∀ w : Nat, w ∈ xs → w ∈ ys → False

/-- Exact 43D/44A `ConjSh` trigger predicate on a production `pr`:
    `isAmp pr`, equal positive ranks `r1 = r2 >= 1`, Strahler increment
    `out.rank = r1 + 1`, and overlapping minimum-rank witness amplifying sets. -/
def isConjSh (pr : QProd) : Prop :=
  isAmp pr ∧
  pr.c1.rank = pr.c2.rank ∧
  1 ≤ pr.c1.rank ∧
  pr.out.rank = pr.c1.rank + 1 ∧
  hasShared pr.c1.witAmp pr.c2.witAmp

-- ============================================================================
-- 2. Forensic 6-Bucket Reconvergence Obstruction Dichotomy
-- ============================================================================

/-- The 6 mutually-covering obstruction mechanisms explaining why a reconvergent
    production `c1 · c2 = out` fails to trigger `ConjSh`:
      (A) `mirrorCancel`: `ab(out)=(0,0)` and `P(out) = 1` (exact `g · g⁻¹ = id`)
      (B) `abEscape`: `ab(out) ≠ (0,0)`
      (C) `nonAmp`: `ab(out)=(0,0)` and `P(out) ≤ max(P(c1), P(c2))`
      (D1) `rankAsym`: `isAmp`, but `rank(c1) ≠ rank(c2)` or `rank(c1) = 0`
      (D2) `cheaperDeriv`: `isAmp`, `rank(c1) = rank(c2) ≥ 1`, but `rank(out) ≠ rank(c1) + 1`
      (D3) `disjointWit`: `isAmp`, `rank(c1) = rank(c2) ≥ 1`, `rank(out) = rank(c1) + 1`,
                          but `witAmp(c1) ∩ witAmp(c2) = ∅`. -/
inductive ReconvObstruction (pr : QProd) : Prop where
  | mirrorCancel (hAb : pr.out.ab0 = true) (hP : pr.out.pVal = 1) (hPos : 1 ≤ pr.c1.pVal)
  | abEscape (hAb : pr.out.ab0 = false)
  | nonAmp (hAb : pr.out.ab0 = true) (hLe : pr.out.pVal ≤ maxNat pr.c1.pVal pr.c2.pVal)
  | rankAsym (hAmp : isAmp pr) (hBad : pr.c1.rank ≠ pr.c2.rank ∨ pr.c1.rank = 0)
  | cheaperDeriv (hAmp : isAmp pr) (hEq : pr.c1.rank = pr.c2.rank) (hGe : 1 ≤ pr.c1.rank)
      (hNe : pr.out.rank ≠ pr.c1.rank + 1)
  | disjointWit (hAmp : isAmp pr) (hEq : pr.c1.rank = pr.c2.rank) (hGe : 1 ≤ pr.c1.rank)
      (hInc : pr.out.rank = pr.c1.rank + 1) (hDisj : disjointLists pr.c1.witAmp pr.c2.witAmp)

theorem le_maxNat_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  split
  · assumption
  · exact Nat.le_refl a

theorem theorem_mirror_cancel_not_amp (pr : QProd)
    (hP : pr.out.pVal = 1) (hPos : 1 ≤ pr.c1.pVal) : ¬ isAmp pr := by
  intro ⟨_, hLt⟩
  have h1 : 1 ≤ maxNat pr.c1.pVal pr.c2.pVal := Nat.le_trans hPos (le_maxNat_left _ _)
  rw [hP] at hLt
  exact Nat.not_lt_of_ge h1 hLt

theorem theorem_ab_nonzero_not_amp (pr : QProd)
    (hAb : pr.out.ab0 = false) : ¬ isAmp pr := by
  intro ⟨hTrue, _⟩
  rw [hAb] at hTrue
  cases hTrue

theorem theorem_nonamp_not_amp (pr : QProd)
    (hLe : pr.out.pVal ≤ maxNat pr.c1.pVal pr.c2.pVal) : ¬ isAmp pr := by
  intro ⟨_, hLt⟩
  exact Nat.not_lt_of_ge hLe hLt

/-- Every obstruction bucket strictly precludes `isConjSh`. -/
theorem theorem_reconv_obstructed_not_conjSh (pr : QProd)
    (hObs : ReconvObstruction pr) : ¬ isConjSh pr := by
  intro ⟨hAmp, hEq, hGe, hInc, ⟨w, hw1, hw2⟩⟩
  cases hObs with
  | mirrorCancel _ hP hPos =>
      exact theorem_mirror_cancel_not_amp pr hP hPos hAmp
  | abEscape hAb =>
      exact theorem_ab_nonzero_not_amp pr hAb hAmp
  | nonAmp _ hLe =>
      exact theorem_nonamp_not_amp pr hLe hAmp
  | rankAsym _ hBad =>
      cases hBad with
      | inl hNe => exact hNe hEq
      | inr hZero =>
          rw [hZero] at hGe
          exact Nat.not_succ_le_zero 0 hGe
  | cheaperDeriv _ _ _ hNe =>
      exact hNe hInc
  | disjointWit _ _ _ _ hDisj =>
      exact hDisj w hw1 hw2

/-- Constructive decidability helper for `hasShared` on `List Nat`. -/
def hasSharedBool (xs ys : List Nat) : Bool :=
  xs.any (fun w => ys.contains w)

theorem hasSharedBool_true_iff (xs ys : List Nat) :
    hasSharedBool xs ys = true ↔ hasShared xs ys := by
  unfold hasSharedBool hasShared
  constructor
  · intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨w, hw1, hw2⟩
    rw [List.contains_iff_exists_mem_beq] at hw2
    rcases hw2 with ⟨w', hw2', hbeq⟩
    have heq : w = w' := LawfulBEq.eq_of_beq hbeq
    subst heq
    exact ⟨w, hw1, hw2'⟩
  · intro ⟨w, hw1, hw2⟩
    rw [List.any_eq_true]
    refine ⟨w, hw1, ?_⟩
    rw [List.contains_iff_exists_mem_beq]
    exact ⟨w, hw2, beq_self_eq_true w⟩

/-- Complete constructive dichotomy: EVERY production `pr` either triggers `isConjSh pr`
    or falls into one of the 6 forensic obstruction buckets (`ReconvObstruction pr`). -/
theorem theorem_reconv_dichotomy (pr : QProd) :
    isConjSh pr ∨ ReconvObstruction pr := by
  cases hAb : pr.out.ab0 with
  | false =>
      exact Or.inr (ReconvObstruction.abEscape hAb)
  | true =>
      by_cases hLt : maxNat pr.c1.pVal pr.c2.pVal < pr.out.pVal
      · have hAmp : isAmp pr := ⟨hAb, hLt⟩
        by_cases hEq : pr.c1.rank = pr.c2.rank
        · by_cases hZero : pr.c1.rank = 0
          · exact Or.inr (ReconvObstruction.rankAsym hAmp (Or.inr hZero))
          · have hGe : 1 ≤ pr.c1.rank := Nat.pos_of_ne_zero hZero
            by_cases hInc : pr.out.rank = pr.c1.rank + 1
            · cases hSh : hasSharedBool pr.c1.witAmp pr.c2.witAmp with
              | true =>
                  have hShared : hasShared pr.c1.witAmp pr.c2.witAmp :=
                    (hasSharedBool_true_iff _ _).mp hSh
                  exact Or.inl ⟨hAmp, hEq, hGe, hInc, hShared⟩
              | false =>
                  refine Or.inr (ReconvObstruction.disjointWit hAmp hEq hGe hInc ?_)
                  intro w hw1 hw2
                  have hTrue : hasSharedBool pr.c1.witAmp pr.c2.witAmp = true :=
                    (hasSharedBool_true_iff _ _).mpr ⟨w, hw1, hw2⟩
                  rw [hSh] at hTrue
                  cases hTrue
            · exact Or.inr (ReconvObstruction.cheaperDeriv hAmp hEq hGe hInc)
        · exact Or.inr (ReconvObstruction.rankAsym hAmp (Or.inl hEq))
      · have hLe : pr.out.pVal ≤ maxNat pr.c1.pVal pr.c2.pVal := Nat.le_of_not_lt hLt
        exact Or.inr (ReconvObstruction.nonAmp hAb hLe)

/-- Exact equivalence: a production triggers `ConjSh` iff it is NOT obstructed. -/
theorem theorem_reconv_obstruction_iff_not_conjSh (pr : QProd) :
    ReconvObstruction pr ↔ ¬ isConjSh pr := by
  constructor
  · exact theorem_reconv_obstructed_not_conjSh pr
  · intro hNot
    cases theorem_reconv_dichotomy pr with
    | inl hYes => exact False.elim (hNot hYes)
    | inr hObs => exact hObs

/-- If every production in a quotient DAG `prods` is obstructed, then `ConjSh = 0`. -/
theorem theorem_all_obstructed_implies_conjSh_zero (prods : List QProd)
    (hAll : ∀ pr ∈ prods, ReconvObstruction pr) :
    ∀ pr ∈ prods, ¬ isConjSh pr := by
  intro pr hMem
  exact theorem_reconv_obstructed_not_conjSh pr (hAll pr hMem)

-- ============================================================================
-- 3. Quotient System, `|V_amp / ≡_F|`, and Disjoint-Union Additivity
-- ============================================================================

structure QuotientSystem where
  prods : List QProd
  vAmpIds : List Nat
  vAmpNodup : vAmpIds.Nodup
  vAmpSound : ∀ cid ∈ vAmpIds, ∃ pr ∈ prods, isAmp pr ∧ pr.out.cid = cid

def noSqFF (qs : QuotientSystem) : Prop :=
  ∀ pr ∈ qs.prods, ¬ isSqFF pr

def noConjSh (qs : QuotientSystem) : Prop :=
  ∀ pr ∈ qs.prods, ¬ isConjSh pr

def semStCASLe (qs : QuotientSystem) (k : Nat) : Prop :=
  ∀ pr ∈ qs.prods, pr.out.rank ≤ k

/-- Shift all class IDs in a `QClass` by `offset` (used for disjoint unions). -/
def shiftClass (offset : Nat) (c : QClass) : QClass :=
  { c with
    cid := c.cid + offset
    witAmp := c.witAmp.map (· + offset) }

def shiftProd (offset : Nat) (pr : QProd) : QProd :=
  { c1 := shiftClass offset pr.c1
    c2 := shiftClass offset pr.c2
    out := shiftClass offset pr.out }

theorem shiftProd_isAmp_iff (offset : Nat) (pr : QProd) :
    isAmp (shiftProd offset pr) ↔ isAmp pr := by
  rfl

theorem shiftProd_isSqFF_iff (offset : Nat) (pr : QProd) :
    isSqFF (shiftProd offset pr) ↔ isSqFF pr := by
  unfold isSqFF shiftProd shiftClass
  constructor
  · intro ⟨hAmp, hEq⟩
    exact ⟨hAmp, Nat.add_right_cancel hEq⟩
  · intro ⟨hAmp, hEq⟩
    exact ⟨hAmp, congrArg (· + offset) hEq⟩

theorem mem_map_add_iff (offset w : Nat) (xs : List Nat) :
    (w + offset) ∈ xs.map (· + offset) ↔ w ∈ xs := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
      simp only [List.map_cons, List.mem_cons]
      constructor
      · intro h
        cases h with
        | inl hEq => exact Or.inl (Nat.add_right_cancel hEq)
        | inr hTl => exact Or.inr (ih.mp hTl)
      · intro h
        cases h with
        | inl hEq => exact Or.inl (congrArg (· + offset) hEq)
        | inr hTl => exact Or.inr (ih.mpr hTl)

theorem shiftProd_isConjSh_iff (offset : Nat) (pr : QProd) :
    isConjSh (shiftProd offset pr) ↔ isConjSh pr := by
  unfold isConjSh shiftProd shiftClass hasShared
  constructor
  · intro ⟨hAmp, hEq, hGe, hInc, ⟨u, hu1, hu2⟩⟩
    rw [List.mem_map] at hu1 hu2
    rcases hu1 with ⟨w1, hw1, hEq1⟩
    rcases hu2 with ⟨w2, hw2, hEq2⟩
    have hwEq : w1 = w2 := Nat.add_right_cancel (hEq1.trans hEq2.symm)
    subst hwEq
    exact ⟨hAmp, hEq, hGe, hInc, ⟨w1, hw1, hw2⟩⟩
  · intro ⟨hAmp, hEq, hGe, hInc, ⟨w, hw1, hw2⟩⟩
    refine ⟨hAmp, hEq, hGe, hInc, ⟨w + offset, ?_, ?_⟩⟩
    · exact (mem_map_add_iff offset w pr.c1.witAmp).mpr hw1
    · exact (mem_map_add_iff offset w pr.c2.witAmp).mpr hw2

theorem nodup_map_add (offset : Nat) (xs : List Nat) (h : xs.Nodup) :
    (xs.map (· + offset)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x tl ih =>
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hMem
      exact h.1 ((mem_map_add_iff offset x tl).mp hMem)

/-- Disjoint union of two quotient systems whose `vAmpIds` are disjoint after shifting
    `qs2` by `offset` (strictly greater than all IDs in `qs1.vAmpIds`). -/
def disjointUnion (qs1 qs2 : QuotientSystem) (offset : Nat)
    (hSep : ∀ x ∈ qs1.vAmpIds, x < offset) : QuotientSystem where
  prods := qs1.prods ++ qs2.prods.map (shiftProd offset)
  vAmpIds := qs1.vAmpIds ++ qs2.vAmpIds.map (· + offset)
  vAmpNodup := by
    rw [List.nodup_append]
    refine ⟨qs1.vAmpNodup, nodup_map_add offset qs2.vAmpIds qs2.vAmpNodup, ?_⟩
    intro a ha b hb hEq
    rw [List.mem_map] at hb
    rcases hb with ⟨y, _, rfl⟩
    have hLt : a < offset := hSep a ha
    have hGe : offset ≤ y + offset := Nat.le_add_left offset y
    rw [hEq] at hLt
    exact Nat.not_lt_of_ge hGe hLt
  vAmpSound := by
    intro cid hMem
    rw [List.mem_append] at hMem
    cases hMem with
    | inl h1 =>
        rcases qs1.vAmpSound cid h1 with ⟨pr, hPr, hAmp, hCid⟩
        exact ⟨pr, List.mem_append_left _ hPr, hAmp, hCid⟩
    | inr h2 =>
        rw [List.mem_map] at h2
        rcases h2 with ⟨y, hy, rfl⟩
        rcases qs2.vAmpSound y hy with ⟨pr, hPr, hAmp, hCid⟩
        refine ⟨shiftProd offset pr, List.mem_append_right _ (List.mem_map_of_mem hPr), ?_, ?_⟩
        · exact (shiftProd_isAmp_iff offset pr).mpr hAmp
        · simp [shiftProd, shiftClass, hCid]

/-- Disjoint union adds `|V_amp|` while preserving `SqFF = 0`, `ConjSh = 0`, and `SemStCAS <= k`! -/
theorem theorem_disjoint_union_preserves_invariants
    (qs1 qs2 : QuotientSystem) (offset k : Nat)
    (hSep : ∀ x ∈ qs1.vAmpIds, x < offset)
    (hSq1 : noSqFF qs1) (hSq2 : noSqFF qs2)
    (hCj1 : noConjSh qs1) (hCj2 : noConjSh qs2)
    (hRk1 : semStCASLe qs1 k) (hRk2 : semStCASLe qs2 k) :
    let u := disjointUnion qs1 qs2 offset hSep
    u.vAmpIds.length = qs1.vAmpIds.length + qs2.vAmpIds.length ∧
    noSqFF u ∧ noConjSh u ∧ semStCASLe u k := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [disjointUnion]
  · intro pr hMem
    simp only [disjointUnion, List.mem_append, List.mem_map] at hMem
    cases hMem with
    | inl h1 => exact hSq1 pr h1
    | inr h2 =>
        rcases h2 with ⟨pr0, hPr0, rfl⟩
        intro hSq
        exact hSq2 pr0 hPr0 ((shiftProd_isSqFF_iff offset pr0).mp hSq)
  · intro pr hMem
    simp only [disjointUnion, List.mem_append, List.mem_map] at hMem
    cases hMem with
    | inl h1 => exact hCj1 pr h1
    | inr h2 =>
        rcases h2 with ⟨pr0, hPr0, rfl⟩
        intro hCj
        exact hCj2 pr0 hPr0 ((shiftProd_isConjSh_iff offset pr0).mp hCj)
  · intro pr hMem
    simp only [disjointUnion, List.mem_append, List.mem_map] at hMem
    cases hMem with
    | inl h1 => exact hRk1 pr h1
    | inr h2 =>
        rcases h2 with ⟨pr0, hPr0, rfl⟩
        exact hRk2 pr0 hPr0

-- ============================================================================
-- 4. Constructive Refutation of `|V_amp / ≡_F| <= 6`
--    (Mirroring Minimal Closed-UTLC Witness `λx. G_SZ x` with `|V_amp| = 8`
--     and `Union_4` with `|V_amp| = 14`, both with `SqFF = 0, ConjSh = 0, SemStCAS <= 2`)
-- ============================================================================

/-- Construct a clean amplifying rank-1 production `c1(id=base) · c2(id=base+1) = out(id=outId)`
    with `P(c1)=2, P(c2)=3, P(out)=5`, `ab(out)=(0,0)`, `rank(out)=1`. -/
def mkRank1Amp (base outId : Nat) : QProd :=
  { c1 := { cid := base, ab0 := false, pVal := 2, rank := 0, witAmp := [] }
    c2 := { cid := base + 1, ab0 := false, pVal := 3, rank := 0, witAmp := [] }
    out := { cid := outId, ab0 := true, pVal := 5, rank := 1, witAmp := [outId] } }

/-- Construct a clean rank-2 amplifying production combining two DISJOINT rank-1 classes
    `aId` and `bId` (`aId ≠ bId`) into `outId`, with `P(out)=8 > max(5, 5)`, `rank(out)=2`,
    `SqFF = 0`, `ConjSh = 0`. -/
def mkRank2Amp (aId bId outId : Nat) : QProd :=
  { c1 := { cid := aId, ab0 := true, pVal := 5, rank := 1, witAmp := [aId] }
    c2 := { cid := bId, ab0 := true, pVal := 5, rank := 1, witAmp := [bId] }
    out := { cid := outId, ab0 := true, pVal := 8, rank := 2, witAmp := [aId, bId, outId] } }

/-- Witness quotient system `W8` with `|V_amp| = 8 > 6`, `SemStCAS = 2`, `SqFF = 0`, `ConjSh = 0`
    (mirroring the empirical minimal closed-UTLC breaker `λx. G_SZ x`, size 36, `alt/beta_first`). -/
def witnessW8Prods : List QProd :=
  [ mkRank1Amp 100 1,
    mkRank1Amp 102 2,
    mkRank1Amp 104 3,
    mkRank1Amp 106 4,
    mkRank1Amp 108 5,
    mkRank1Amp 110 6,
    mkRank2Amp 1 2 7,
    mkRank2Amp 3 4 8 ]

def witnessW8 : QuotientSystem where
  prods := witnessW8Prods
  vAmpIds := [1, 2, 3, 4, 5, 6, 7, 8]
  vAmpNodup := by decide
  vAmpSound := by
    intro cid hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨mkRank1Amp 100 1, by simp [witnessW8Prods], ⟨rfl, by decide⟩, rfl⟩
    · exact ⟨mkRank1Amp 102 2, by simp [witnessW8Prods], ⟨rfl, by decide⟩, rfl⟩
    · exact ⟨mkRank1Amp 104 3, by simp [witnessW8Prods], ⟨rfl, by decide⟩, rfl⟩
    · exact ⟨mkRank1Amp 106 4, by simp [witnessW8Prods], ⟨rfl, by decide⟩, rfl⟩
    · exact ⟨mkRank1Amp 108 5, by simp [witnessW8Prods], ⟨rfl, by decide⟩, rfl⟩
    · exact ⟨mkRank1Amp 110 6, by simp [witnessW8Prods], ⟨rfl, by decide⟩, rfl⟩
    · exact ⟨mkRank2Amp 1 2 7, by simp [witnessW8Prods], ⟨rfl, by decide⟩, rfl⟩
    · exact ⟨mkRank2Amp 3 4 8, by simp [witnessW8Prods], ⟨rfl, by decide⟩, rfl⟩

theorem witnessW8_noSqFF : noSqFF witnessW8 := by
  intro pr hMem ⟨_, hEq⟩
  simp only [witnessW8, witnessW8Prods, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mkRank1Amp, mkRank2Amp] at hEq

theorem witnessW8_noConjSh : noConjSh witnessW8 := by
  intro pr hMem ⟨_, _, hGe, _, ⟨w, hw1, hw2⟩⟩
  simp only [witnessW8, witnessW8Prods, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [mkRank1Amp] at hGe
  · simp [mkRank1Amp] at hGe
  · simp [mkRank1Amp] at hGe
  · simp [mkRank1Amp] at hGe
  · simp [mkRank1Amp] at hGe
  · simp [mkRank1Amp] at hGe
  · simp [mkRank2Amp] at hw1 hw2
    omega
  · simp [mkRank2Amp] at hw1 hw2
    omega

theorem witnessW8_semStCAS_le_2 : semStCASLe witnessW8 2 := by
  intro pr hMem
  simp only [witnessW8, witnessW8Prods, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mkRank1Amp, mkRank2Amp]

/-- Constructive refutation of `|V_amp / ≡_F| <= 6` even under `SqFF = 0`, `ConjSh = 0`, `SemStCAS <= 2`. -/
theorem theorem_vamp_le_6_refuted :
    ∃ qs : QuotientSystem,
      6 < qs.vAmpIds.length ∧ noSqFF qs ∧ noConjSh qs ∧ semStCASLe qs 2 := by
  refine ⟨witnessW8, ?_, witnessW8_noSqFF, witnessW8_noConjSh, witnessW8_semStCAS_le_2⟩
  decide

/-- Disjoint union of `witnessW8` with itself shifted by 100 yields `|V_amp| = 16 > 14 > 6`
    while strictly preserving `SqFF = 0`, `ConjSh = 0`, and `SemStCAS <= 2`. -/
theorem theorem_vamp_16_union :
    ∃ qs : QuotientSystem,
      qs.vAmpIds.length = 16 ∧ noSqFF qs ∧ noConjSh qs ∧ semStCASLe qs 2 := by
  have hSep : ∀ x ∈ witnessW8.vAmpIds, x < 100 := by
    intro x hx
    simp only [witnessW8, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hU := theorem_disjoint_union_preserves_invariants
    witnessW8 witnessW8 100 2 hSep
    witnessW8_noSqFF witnessW8_noSqFF
    witnessW8_noConjSh witnessW8_noConjSh
    witnessW8_semStCAS_le_2 witnessW8_semStCAS_le_2
  exact ⟨disjointUnion witnessW8 witnessW8 100 hSep, hU⟩

-- ============================================================================
-- 5. Non-`[F, F]` Self-Squaring Separation Certificate (`SqNon0 > 0` yet `SqFF = 0`)
-- ============================================================================

def sqNon0Example : QProd :=
  { c1 := { cid := 50, ab0 := false, pVal := 2, rank := 0, witAmp := [] }
    c2 := { cid := 50, ab0 := false, pVal := 2, rank := 0, witAmp := [] }
    out := { cid := 51, ab0 := false, pVal := 3, rank := 0, witAmp := [] } }

theorem theorem_sqNon0_compatible_with_sqFF_zero :
    isSqNon0 sqNon0Example ∧ ¬ isSqFF sqNon0Example ∧ ¬ isConjSh sqNon0Example := by
  refine ⟨⟨rfl, rfl, by decide⟩, ?_, ?_⟩
  · intro ⟨hAmp, _⟩
    exact theorem_ab_nonzero_not_amp sqNon0Example rfl hAmp
  · intro ⟨hAmp, _⟩
    exact theorem_ab_nonzero_not_amp sqNon0Example rfl hAmp

-- ============================================================================
-- 6. Master Theorem for Track 44A
-- ============================================================================

theorem track44a_laser_falsifier_master :
    (∀ pr : QProd, ReconvObstruction pr ↔ ¬ isConjSh pr) ∧
    (∃ qs : QuotientSystem, 6 < qs.vAmpIds.length ∧ noSqFF qs ∧ noConjSh qs ∧ semStCASLe qs 2) ∧
    (∃ qs : QuotientSystem, qs.vAmpIds.length = 16 ∧ noSqFF qs ∧ noConjSh qs ∧ semStCASLe qs 2) ∧
    (∃ pr : QProd, isSqNon0 pr ∧ ¬ isSqFF pr ∧ ¬ isConjSh pr) := by
  exact ⟨theorem_reconv_obstruction_iff_not_conjSh,
         theorem_vamp_le_6_refuted,
         theorem_vamp_16_union,
         ⟨sqNon0Example, theorem_sqNon0_compatible_with_sqFF_zero⟩⟩

end Sprint44A
