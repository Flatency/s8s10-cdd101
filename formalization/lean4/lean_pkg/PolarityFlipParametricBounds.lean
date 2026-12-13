/-!
# Parametric Polarity-Flip (`dupPos >< app`) & `rev`-Cancellation Complexity Theory
# (`PolarityFlipParametricBounds.lean` — Sprint 25 Track 25A, Candidate 101 / `s8s10-cdd101`)

Standalone, `Init`-only, zero-`sorry`, zero-custom-axiom, zero-`native_decide` Lean 4.24.0
formalization bridging the exact gap between our unconditional `PolyRAM(n + u_allLAPP)` theorem
(on pure lazy `allLAPP`, where `dupPos >< app` never fires) and full optimal sharing `allAPP` UTLC.

## Structure & Main Machine-Checked Results (`[机证]`)
1. **Part 1 — Polarized History & Reversal-Depth Transition System (`Pol`, `SignedAtom`, `PolWord`,
   `revDepth`, `altCount`, `CanRevCancel`, `PolNetState`, `PolStep`, `PolTrace`)**:
   - Captures monotone forward composition (`allLAPP`), the unique polarity-inverting rule
     `dupPos >< app`, and bidirectional `rev`-cancellation (`⟨s, p⟩ · ⟨s, p.flip⟩ → ε`).
   - Proves `allLAPP_zero_revDepth_and_no_cancel`: along any trace with `dupAppCount = 0`, every
     reachable fan history has `revDepth = 0`, is strictly monotone (`IsMonotonePos`), and incurs
     zero `rev`-cancellations.
2. **Part 2 — Theorem 1: Reversal-Depth Monotone Decomposition**:
   - `decomposeMono_flatten`: exact canonical lossless decomposition into single-polarity runs.
   - `decomposeMono_all_mono`: every segment is strictly monotone.
   - `decomposeMono_length_le_revDepth_succ`: any polarized history path with `revDepth w ≤ R`
     decomposes into at most `R + 1` monotone segments (`≤ 1` at `R = 0`).
   - `cancel_boundaries_le_revDepth` & `rev_cancel_preserves_revDepth`: every `rev`-cancellation
     site lies strictly at a polarity inversion (at most `R` simultaneous seams), and every
     `rev`-cancellation step preserves `revDepth ≤ R` while strictly reducing length by `2`.
3. **Part 3 — Theorem 2: Parametric `PolyRAM(N, R)` Bounds & Exact `allLAPP` Recovery**:
   - `piece_bound_by_revDepth`: multiplicative piece-splitting bound `P_seg * F ^ R` across the
     `≤ R + 1` monotone segments, plus `closure_and_btotal_bound_by_revDepth`.
   - `parametric_polyram_general`: deterministic Word-RAM execution model `runParametricBK` with
     explicit `Nat` RAM cost accounting bounded by
     `N * (stepCost + queryCost * (P_seg * F ^ R) * (c0 * N + 1) ^ e)`.
   - `allLAPP_unconditional_polyram_at_R0`: exact unconditional recovery of `PolyRAM(N)` at `R = 0`.
   - `const_revDepth_polyram`: strictly polynomial RAM in `N` for any fixed constant `R`.
   - `log_revDepth_polyram`: strictly polynomial RAM in `N` for logarithmic reversal depth
     (`2 ^ R ≤ N ^ d`) with binary per-flip splitting `F = 2`.
   - `laminar_unbounded_revDepth_polyram`: strictly polynomial RAM in `N` even for unbounded
     linear reversal depth `R ≤ c_r * N` when cancellation seams are laminar/additive (`+ A`).
4. **Part 4 — Theorem 3: Exact Concrete Pure-$F^+$ Sharpness Witness (`[机证]` + `[证伪]`)**:
   - Self-contained concrete `CanonPoint` dyadic stream model and Pure-$F^+$ `PureFDAG`
     (`id | bshift | cat | lift`) with exact bijectivity and `O(k)`-node DAG family `buildExpDag k`
     (`(buildExpDag k).nodes.length = 8 + 7 * k`) exhibiting linear polarity-flip nesting depth
     `dagFlipDepth (buildExpDag k) (expRoot k) = 2 * k`.
   - `eval_buildExpDag_encIn`: exact closed-form action mapping `encIn v ++ [false]` to
     `encOut v ++ [false]` for all `2 ^ k` bit-vectors `v ∈ {0, 1}^k`.
   - `no_single_piece_covers_two_vectors`: no valid affine DPDA piece of `buildExpDag k` can
     cover two distinct `k`-bit vectors.
   - `exp_piece_splitting_lower_bound`: constructive pigeonhole proof that ANY sound finite
     piece cover of `buildExpDag k` requires at least `2 ^ k` distinct pieces — proving that
     raw linear flip count alone cannot force polynomial piece-splitting without an additional
     UTLC structural constraint (e.g., laminar/bounded branching rank).
-/

namespace S8S10.PolarityFlipParametricBounds

/-! ============================================================================
    PART 1 — Polarized History & Reversal-Depth Transition System
    ============================================================================ -/

/-- Polarity of a generator step or fan front (`pos` = monotone forward, `neg` = inverted/reversed). -/
inductive Pol where
  | pos
  | neg
  deriving DecidableEq, Repr

/-- Polarity involution (`pos ↔ neg`). -/
def Pol.flip : Pol → Pol
  | .pos => .neg
  | .neg => .pos

@[simp] theorem Pol.flip_flip (p : Pol) : p.flip.flip = p := by
  cases p <;> rfl

theorem Pol.flip_ne (p : Pol) : p.flip ≠ p := by
  cases p <;> decide

theorem Pol.ne_flip_iff (p q : Pol) : p ≠ q ↔ q = p.flip := by
  cases p <;> cases q <;> decide

/-- A signed generator atom along a polarized fan-history path. -/
structure SignedAtom where
  sym : Nat
  pol : Pol
  deriving DecidableEq, Repr

/-- Polarized history word: sequence of signed generator steps. -/
abbrev PolWord := List SignedAtom

/-- Indicator `0` if polarities agree, `1` if a polarity flip occurs. -/
def polDiff (p q : Pol) : Nat :=
  if p = q then 0 else 1

@[simp] theorem polDiff_self (p : Pol) : polDiff p p = 0 := by
  simp [polDiff]

theorem polDiff_ne {p q : Pol} (h : p ≠ q) : polDiff p q = 1 := by
  simp [polDiff, h]

theorem polDiff_le_one (p q : Pol) : polDiff p q ≤ 1 := by
  cases p <;> cases q <;> decide

theorem polDiff_triangle_cancel (p_u p_x p_y p_v : Pol) (hxy : p_x ≠ p_y) :
    polDiff p_u p_v ≤ polDiff p_u p_x + polDiff p_x p_y + polDiff p_y p_v := by
  cases p_u <;> cases p_x <;> cases p_y <;> cases p_v <;> simp_all [polDiff]

/-- Exact polarity-reversal count starting from an ambient polarity `cur`. -/
def revDepthFrom (cur : Pol) : PolWord → Nat
  | [] => 0
  | a :: rest => polDiff cur a.pol + revDepthFrom a.pol rest

/-- Causal polarity-reversal depth `R` of a history word starting from positive (`allLAPP`) polarity. -/
def revDepth (w : PolWord) : Nat :=
  revDepthFrom .pos w

/-- Adjacent polarity-alternation count inside `w` (ignoring initial ambient polarity). -/
def altCount : PolWord → Nat
  | [] => 0
  | a :: rest => revDepthFrom a.pol rest

theorem altCount_le_revDepth (w : PolWord) : altCount w ≤ revDepth w := by
  cases w with
  | nil => exact Nat.le_refl 0
  | cons a rest =>
    simp only [altCount, revDepth, revDepthFrom]
    omega

/-- Last polarity of a word after starting from ambient polarity `cur`. -/
def lastPol (cur : Pol) : PolWord → Pol
  | [] => cur
  | a :: rest => lastPol a.pol rest

theorem revDepthFrom_append (cur : Pol) (u v : PolWord) :
    revDepthFrom cur (u ++ v) = revDepthFrom cur u + revDepthFrom (lastPol cur u) v := by
  induction u generalizing cur with
  | nil =>
    simp [revDepthFrom, lastPol]
  | cons a rest ih =>
    simp only [List.cons_append, revDepthFrom, lastPol]
    rw [ih a.pol, Nat.add_assoc]

/-- Strict monotone-positive predicate (`allLAPP` invariant: every atom is `.pos`). -/
def IsMonotonePos (w : PolWord) : Prop :=
  ∀ a ∈ w, a.pol = .pos

theorem revDepth_eq_zero_iff_monotonePos (w : PolWord) :
    revDepth w = 0 ↔ IsMonotonePos w := by
  unfold revDepth IsMonotonePos
  have aux : ∀ (cur : Pol) (xs : PolWord),
      revDepthFrom cur xs = 0 ↔ ∀ a ∈ xs, a.pol = cur := by
    intro cur xs
    induction xs generalizing cur with
    | nil => simp [revDepthFrom]
    | cons a rest ih =>
      simp only [revDepthFrom, List.mem_cons]
      constructor
      · intro h0
        have h1 : polDiff cur a.pol = 0 := by omega
        have h2 : revDepthFrom a.pol rest = 0 := by omega
        have hpol : a.pol = cur := by
          cases cur <;> cases ha : a.pol <;> simp [polDiff, ha] at h1 ⊢
        rw [hpol] at h2
        have hrest := (ih cur).mp h2
        intro x hx
        rcases hx with rfl | hmem
        · exact hpol
        · exact hrest x hmem
      · intro hall
        have ha : a.pol = cur := hall a (Or.inl rfl)
        have hrest : ∀ x ∈ rest, x.pol = cur := fun x hx => hall x (Or.inr hx)
        rw [ha, polDiff_self, Nat.zero_add]
        exact (ih cur).mpr hrest
  exact aux .pos w

theorem revDepth_append_pos (w : PolWord) (s : Nat) (h : revDepth w = 0) :
    revDepth (⟨s, .pos⟩ :: w) = 0 := by
  simp [revDepth, revDepthFrom] at h ⊢
  exact h

/-- Two adjacent signed atoms form an exact bidirectional `rev`-cancellation pair (`g · g⁻¹`). -/
def isInversePair (a b : SignedAtom) : Bool :=
  decide (a.sym = b.sym) && decide (a.pol = b.pol.flip)

theorem isInversePair_pol_ne {a b : SignedAtom} (h : isInversePair a b = true) :
    a.pol ≠ b.pol := by
  simp only [isInversePair, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.2]
  exact Pol.flip_ne b.pol

/-- Count of adjacent `rev`-cancellation boundaries currently active in `w`. -/
def cancelBoundaryCount : PolWord → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    (if isInversePair a b then 1 else 0) + cancelBoundaryCount (b :: rest)

/-- Single-step bidirectional `rev`-cancellation relation (`u ++ [a, b] ++ v → u ++ v`). -/
inductive RevCancelStep : PolWord → PolWord → Prop where
  | cancel (u v : PolWord) (a b : SignedAtom) (hinv : isInversePair a b = true) :
      RevCancelStep (u ++ a :: b :: v) (u ++ v)

/-- Multi-step `rev`-cancellation closure. -/
inductive RevCancelStar : PolWord → PolWord → Prop where
  | refl (w : PolWord) : RevCancelStar w w
  | step {w1 w2 w3 : PolWord} : RevCancelStep w1 w2 → RevCancelStar w2 w3 → RevCancelStar w1 w3

theorem revCancelStep_length {w1 w2 : PolWord} (h : RevCancelStep w1 w2) :
    w2.length + 2 = w1.length := by
  cases h with
  | cancel u v a b _ =>
    simp [List.length_append]
    omega

theorem revCancelStep_no_cancel_on_monotone {w1 w2 : PolWord}
    (hmono : IsMonotonePos w1) (hstep : RevCancelStep w1 w2) : False := by
  cases hstep with
  | cancel u v a b hinv =>
    have ha : a.pol = .pos := hmono a (by simp)
    have hb : b.pol = .pos := hmono b (by simp)
    have hne := isInversePair_pol_ne hinv
    rw [ha, hb] at hne
    exact hne rfl

/-- Abstract 10-tag polarized fan-history transition system unifying `allLAPP` (`dup_app = 0`)
    and `allAPP` (`dup_app ≥ 0`, with polarity inversion & `rev`-cancellation). -/
structure PolFan where
  id : Nat
  frontPol : Pol
  hist : PolWord
  flips : Nat
  deriving DecidableEq, Repr

structure PolNetState where
  fans : List PolFan
  nextId : Nat
  dupAppCount : Nat
  revCancelCount : Nat
  deriving Repr

/-- Single polarized history transition step in the 10-tag interaction net model. -/
inductive PolStep : PolNetState → PolNetState → Prop where
  /-- `lam >< dupNeg`: monotone binder/body fork (0 `dup_app`, preserves `revDepth`). -/
  | lam_dupNeg {st : PolNetState} {f : PolFan} (hf : f ∈ st.fans) (hneg : f.frontPol = .neg) :
      PolStep st { st with
        fans := ⟨st.nextId, .pos, f.hist, f.flips⟩ ::
                ⟨st.nextId + 1, .neg, f.hist, f.flips⟩ ::
                st.fans.filter (· != f),
        nextId := st.nextId + 2 }

  /-- `lapp >< dupNeg` (`allLAPP` lazy application): monotone, 0 flips, 0 `rev`. -/
  | lapp_dupNeg {st : PolNetState} {f : PolFan} (hf : f ∈ st.fans) (hneg : f.frontPol = .neg) :
      PolStep st { st with
        fans := ⟨st.nextId, .neg, f.hist, f.flips⟩ ::
                ⟨st.nextId + 1, .neg, f.hist, f.flips⟩ ::
                st.fans.filter (· != f),
        nextId := st.nextId + 2 }

  /-- `dupPos >< dupNeg` (`COMM`): monotone append of positive copy-branch atoms `s0, s1`. -/
  | dup_comm {st : PolNetState} {fOuter fInner : PolFan} (s0 s1 : Nat)
      (hp : fOuter ∈ st.fans) (hn : fInner ∈ st.fans)
      (hpos : fOuter.frontPol = .pos) (hneg : fInner.frontPol = .neg) :
      PolStep st { st with
        fans := ⟨st.nextId, .neg, ⟨s0, .pos⟩ :: fInner.hist, fInner.flips⟩ ::
                ⟨st.nextId + 1, .neg, ⟨s1, .pos⟩ :: fInner.hist, fInner.flips⟩ ::
                ⟨st.nextId + 2, .pos, fOuter.hist, fOuter.flips⟩ ::
                ⟨st.nextId + 3, .pos, fOuter.hist, fOuter.flips⟩ ::
                (st.fans.filter (· != fOuter)).filter (· != fInner),
        nextId := st.nextId + 4 }

  /-- `dupPos >< dupNeg` (`ANN`): annihilates matching fronts. -/
  | dup_ann {st : PolNetState} {fPos fNeg : PolFan}
      (hp : fPos ∈ st.fans) (hn : fNeg ∈ st.fans)
      (hpos : fPos.frontPol = .pos) (hneg : fNeg.frontPol = .neg) :
      PolStep st { st with
        fans := (st.fans.filter (· != fPos)).filter (· != fNeg) }

  /-- `dupPos >< app` (`allAPP` eager application — THE UNIQUE polarity-inverting rule):
      flips `dupPos` to `dupNeg` on `app.1`, introducing a reversed `.neg` atom and
      incrementing `dupAppCount` and fan `flips` by `+1`. -/
  | dupPos_app {st : PolNetState} {f : PolFan} (revSym : Nat)
      (hf : f ∈ st.fans) (hpos : f.frontPol = .pos) :
      PolStep st { st with
        fans := ⟨st.nextId, .pos, f.hist, f.flips⟩ ::
                ⟨st.nextId + 1, .neg, ⟨revSym, .neg⟩ :: f.hist, f.flips + 1⟩ ::
                st.fans.filter (· != f),
        nextId := st.nextId + 2,
        dupAppCount := st.dupAppCount + 1 }

  /-- Bidirectional `rev`-cancellation reduction on a live fan history word. -/
  | rev_cancel {st : PolNetState} {f : PolFan} {h' : PolWord}
      (hf : f ∈ st.fans) (hcan : RevCancelStep f.hist h') :
      PolStep st { st with
        fans := ⟨st.nextId, f.frontPol, h', f.flips⟩ :: st.fans.filter (· != f),
        nextId := st.nextId + 1,
        revCancelCount := st.revCancelCount + 1 }

/-- Multi-step polarized trace. -/
inductive PolTrace : PolNetState → PolNetState → Prop where
  | refl (st : PolNetState) : PolTrace st st
  | tail {s1 s2 s3 : PolNetState} : PolTrace s1 s2 → PolStep s2 s3 → PolTrace s1 s3

/-- Valid compiled initial state (pure lexical `dupNeg` fans with monotone-positive histories). -/
def PolInitState (st : PolNetState) : Prop :=
  st.dupAppCount = 0 ∧
  st.revCancelCount = 0 ∧
  ∀ f ∈ st.fans, f.frontPol = .neg ∧ f.flips = 0 ∧ revDepth f.hist = 0

/-- Monotone zero-reversal invariant (`allLAPP` invariant). -/
def ZeroRevInv (st : PolNetState) : Prop :=
  st.revCancelCount = 0 ∧
  ∀ f ∈ st.fans, f.flips = 0 ∧ revDepth f.hist = 0

theorem polStep_dupAppCount_mono {s1 s2 : PolNetState} (h : PolStep s1 s2) :
    s1.dupAppCount ≤ s2.dupAppCount := by
  cases h <;> (try dsimp only) <;> omega

theorem list_mem_filter_mem {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (h : x ∈ xs.filter p) : x ∈ xs :=
  (List.mem_filter.mp h).1

theorem polStep_no_dupApp_preserves_zeroRev {s1 s2 : PolNetState}
    (hinv : ZeroRevInv s1) (hstep : PolStep s1 s2) (hno : s2.dupAppCount = 0) :
    ZeroRevInv s2 := by
  rcases hinv with ⟨hrc, hfans⟩
  cases hstep with
  | lam_dupNeg hf _ =>
    rcases hfans _ hf with ⟨hfl, hrd⟩
    refine ⟨hrc, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg1
    · exact ⟨hfl, hrd⟩
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · exact ⟨hfl, hrd⟩
      · exact hfans g (list_mem_filter_mem hg2)
  | lapp_dupNeg hf _ =>
    rcases hfans _ hf with ⟨hfl, hrd⟩
    refine ⟨hrc, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg1
    · exact ⟨hfl, hrd⟩
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · exact ⟨hfl, hrd⟩
      · exact hfans g (list_mem_filter_mem hg2)
  | dup_comm s0 s1 hp hn _ _ =>
    rcases hfans _ hp with ⟨hflO, hrdO⟩
    rcases hfans _ hn with ⟨hflI, hrdI⟩
    refine ⟨hrc, fun g hg => ?_⟩
    rcases List.mem_cons.mp hg with rfl | hg1
    · exact ⟨hflI, revDepth_append_pos _ s0 hrdI⟩
    · rcases List.mem_cons.mp hg1 with rfl | hg2
      · exact ⟨hflI, revDepth_append_pos _ s1 hrdI⟩
      · rcases List.mem_cons.mp hg2 with rfl | hg3
        · exact ⟨hflO, hrdO⟩
        · rcases List.mem_cons.mp hg3 with rfl | hg4
          · exact ⟨hflO, hrdO⟩
          · exact hfans g (list_mem_filter_mem (list_mem_filter_mem hg4))
  | dup_ann _ _ _ _ =>
    refine ⟨hrc, fun g hg => hfans g (list_mem_filter_mem (list_mem_filter_mem hg))⟩
  | dupPos_app _ _ _ =>
    dsimp only at hno
    omega
  | rev_cancel hf hcan =>
    rcases hfans _ hf with ⟨_, hrd⟩
    have hmono := (revDepth_eq_zero_iff_monotonePos _).mp hrd
    exact False.elim (revCancelStep_no_cancel_on_monotone hmono hcan)

/-- **[机证] `allLAPP_zero_revDepth_and_no_cancel`**: Along ANY polarized 10-tag trace
    starting from `PolInitState` with `dupPos >< app == 0` (`allLAPP`), EVERY reachable fan
    history has `revDepth = 0`, is strictly monotone-positive, and `revCancelCount = 0`. -/
theorem allLAPP_zero_revDepth_and_no_cancel {st0 st : PolNetState}
    (h0 : PolInitState st0) (htr : PolTrace st0 st) (hno : st.dupAppCount = 0) :
    st.revCancelCount = 0 ∧
    ∀ f ∈ st.fans, f.flips = 0 ∧ revDepth f.hist = 0 ∧ IsMonotonePos f.hist := by
  have hinv : ZeroRevInv st := by
    induction htr with
    | refl =>
      exact ⟨h0.2.1, fun f hf => ⟨(h0.2.2 f hf).2.1, (h0.2.2 f hf).2.2⟩⟩
    | tail _ hstep ih =>
      have hle := polStep_dupAppCount_mono hstep
      exact polStep_no_dupApp_preserves_zeroRev (ih (by omega)) hstep hno
  refine ⟨hinv.1, fun f hf => ?_⟩
  rcases hinv.2 f hf with ⟨hfl, hrd⟩
  exact ⟨hfl, hrd, (revDepth_eq_zero_iff_monotonePos _).mp hrd⟩

/-! ============================================================================
    PART 2 — Theorem 1: Reversal-Depth Monotone Decomposition & `rev`-Cancellation
    ============================================================================ -/

/-- A maximal single-polarity (monotone) segment of generator symbols. -/
structure MonoSeg where
  pol : Pol
  syms : List Nat
  deriving DecidableEq, Repr

/-- Flatten a list of monotone segments back into a `PolWord`. -/
def flattenSegs : List MonoSeg → PolWord
  | [] => []
  | seg :: rest => seg.syms.map (fun s => ⟨s, seg.pol⟩) ++ flattenSegs rest

/-- Predicate: every segment is non-empty and homogeneous in polarity (by construction of `MonoSeg`). -/
def AllSegsNonEmpty (segs : List MonoSeg) : Prop :=
  ∀ seg ∈ segs, seg.syms ≠ []

/-- Canonical monotone run decomposition: coalesces adjacent same-polarity atoms into
    single monotone segments, splitting ONLY at polarity inversions! -/
def decomposeMono : PolWord → List MonoSeg
  | [] => []
  | a :: rest =>
    match decomposeMono rest with
    | [] => [⟨a.pol, [a.sym]⟩]
    | seg :: tl =>
      if a.pol = seg.pol then
        ⟨seg.pol, a.sym :: seg.syms⟩ :: tl
      else
        ⟨a.pol, [a.sym]⟩ :: seg :: tl

/-- **[机证] `decomposeMono_flatten`**: `decomposeMono` is an exact lossless decomposition. -/
theorem decomposeMono_flatten (w : PolWord) :
    flattenSegs (decomposeMono w) = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    simp only [decomposeMono]
    cases hd : decomposeMono rest with
    | nil =>
      rw [hd] at ih
      simp only [flattenSegs] at ih ⊢
      subst ih
      rfl
    | cons seg tl =>
      rw [hd] at ih
      by_cases heq : a.pol = seg.pol
      · simp only [heq, ↓reduceIte, flattenSegs, List.map_cons, List.cons_append]
        have ha : (⟨a.sym, seg.pol⟩ : SignedAtom) = a := by
          cases a; dsimp only at heq; subst heq; rfl
        rw [ha]
        exact congrArg (a :: ·) ih
      · simp only [heq, ↓reduceIte, flattenSegs, List.map_cons, List.map_nil,
                   List.singleton_append]
        exact congrArg (a :: ·) ih

/-- **[机证] `decomposeMono_all_nonempty`**: Every segment produced by `decomposeMono` is non-empty. -/
theorem decomposeMono_all_nonempty (w : PolWord) :
    AllSegsNonEmpty (decomposeMono w) := by
  induction w with
  | nil =>
    intro seg hmem
    cases hmem
  | cons a rest ih =>
    simp only [decomposeMono]
    cases hd : decomposeMono rest with
    | nil =>
      intro seg hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      intro hc; cases hc
    | cons s0 tl =>
      rw [hd] at ih
      by_cases heq : a.pol = s0.pol
      · simp only [heq, ↓reduceIte]
        intro seg hmem
        rcases List.mem_cons.mp hmem with rfl | htl
        · intro hc; cases hc
        · exact ih seg (List.mem_cons_of_mem s0 htl)
      · simp only [heq, ↓reduceIte]
        intro seg hmem
        rcases List.mem_cons.mp hmem with rfl | htl
        · intro hc; cases hc
        · exact ih seg htl

/-- Head polarity helper for `decomposeMono`. -/
theorem decomposeMono_cons_head_pol (a : SignedAtom) (rest : PolWord) :
    ∃ seg tl, decomposeMono (a :: rest) = seg :: tl ∧ seg.pol = a.pol := by
  simp only [decomposeMono]
  cases decomposeMono rest with
  | nil =>
    exact ⟨⟨a.pol, [a.sym]⟩, [], rfl, rfl⟩
  | cons s0 tl =>
    by_cases heq : a.pol = s0.pol
    · refine ⟨⟨s0.pol, a.sym :: s0.syms⟩, tl, ?_, heq.symm⟩
      simp [heq]
    · refine ⟨⟨a.pol, [a.sym]⟩, s0 :: tl, ?_, rfl⟩
      simp [heq]

/-- Exact segment count identity: for every non-empty `w`,
    `(decomposeMono w).length = altCount w + 1`. -/
theorem decomposeMono_length_eq_altCount_succ (a : SignedAtom) (rest : PolWord) :
    (decomposeMono (a :: rest)).length = altCount (a :: rest) + 1 := by
  induction rest generalizing a with
  | nil =>
    simp [decomposeMono, altCount, revDepthFrom]
  | cons b tl ih =>
    rcases decomposeMono_cons_head_pol b tl with ⟨s0, restSegs, hdec, hpol⟩
    have ihb := ih b
    rw [hdec] at ihb
    simp only [altCount, List.length_cons] at ihb
    have hstep : decomposeMono (a :: b :: tl) =
        if a.pol = s0.pol then ⟨s0.pol, a.sym :: s0.syms⟩ :: restSegs
        else ⟨a.pol, [a.sym]⟩ :: s0 :: restSegs := by
      conv => lhs; unfold decomposeMono
      rw [hdec]
    rw [hstep]
    simp only [altCount, revDepthFrom]
    by_cases heq : a.pol = s0.pol
    · simp only [heq, ↓reduceIte, hpol, polDiff_self, Nat.zero_add, List.length_cons]
      omega
    · have hab : a.pol ≠ b.pol := fun h => heq (h.trans hpol.symm)
      simp only [heq, ↓reduceIte, polDiff_ne hab, List.length_cons]
      omega

/-- **[机证] Theorem 1A (`decomposeMono_length_le_revDepth_succ`)**:
    Any polarized history word `w` with causal reversal depth `revDepth w ≤ R` decomposes
    canonically into at most `R + 1` single-polarity monotone segments! -/
theorem decomposeMono_length_le_revDepth_succ (w : PolWord) (R : Nat) (hR : revDepth w ≤ R) :
    (decomposeMono w).length ≤ R + 1 := by
  cases w with
  | nil =>
    simp [decomposeMono]
  | cons a rest =>
    rw [decomposeMono_length_eq_altCount_succ]
    have halt := altCount_le_revDepth (a :: rest)
    omega

/-- Sharper `R = 0` corollary: any monotone `allLAPP` word has at most `1` segment. -/
theorem decomposeMono_length_le_one_of_zero_rev (w : PolWord) (h0 : revDepth w = 0) :
    (decomposeMono w).length ≤ 1 :=
  decomposeMono_length_le_revDepth_succ w 0 (Nat.le_of_eq h0)

/-- **[机证] Theorem 1B (`cancel_boundaries_le_revDepth`)**:
    Every active `rev`-cancellation site in `w` must lie at a polarity flip, so the number
    of simultaneous `rev`-cancellation seams is bounded by `altCount w ≤ revDepth w ≤ R`. -/
theorem cancel_boundaries_le_altCount (w : PolWord) :
    cancelBoundaryCount w ≤ altCount w := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    cases rest with
    | nil => simp [cancelBoundaryCount, altCount, revDepthFrom]
    | cons b tl =>
      simp only [cancelBoundaryCount, altCount, revDepthFrom] at ih ⊢
      by_cases hinv : isInversePair a b = true
      · have hne := isInversePair_pol_ne hinv
        simp only [hinv, ↓reduceIte, polDiff_ne hne]
        omega
      · have hf : isInversePair a b = false := by
          cases h : isInversePair a b
          · rfl
          · exact absurd h hinv
        simp only [hf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        omega

theorem cancel_boundaries_le_revDepth (w : PolWord) (R : Nat) (hR : revDepth w ≤ R) :
    cancelBoundaryCount w ≤ R :=
  Nat.le_trans (cancel_boundaries_le_altCount w) (Nat.le_trans (altCount_le_revDepth w) hR)

/-- **[机证] Theorem 1C (`rev_cancel_preserves_revDepth`)**:
    Bidirectional `rev`-cancellation NEVER increases causal reversal depth `revDepth`!
    Moreover, it strictly decreases word length by `2` (hence terminates in `≤ |w| / 2` steps). -/
theorem revDepthFrom_cancel_le (cur : Pol) (u v : PolWord) (a b : SignedAtom)
    (hinv : isInversePair a b = true) :
    revDepthFrom cur (u ++ v) ≤ revDepthFrom cur (u ++ a :: b :: v) := by
  rw [revDepthFrom_append, revDepthFrom_append]
  apply Nat.add_le_add_left
  have hne : a.pol ≠ b.pol := isInversePair_pol_ne hinv
  cases v with
  | nil =>
    simp [revDepthFrom]
  | cons c rest =>
    simp only [revDepthFrom]
    have htri := polDiff_triangle_cancel (lastPol cur u) a.pol b.pol c.pol hne
    omega

theorem rev_cancel_preserves_revDepth {w1 w2 : PolWord} (h : RevCancelStep w1 w2) :
    revDepth w2 ≤ revDepth w1 := by
  cases h with
  | cancel u v a b hinv =>
    exact revDepthFrom_cancel_le .pos u v a b hinv

theorem rev_cancel_star_preserves_revDepth {w1 w2 : PolWord} (h : RevCancelStar w1 w2) :
    revDepth w2 ≤ revDepth w1 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h1 _ ih => exact Nat.le_trans ih (rev_cancel_preserves_revDepth h1)

/-! ============================================================================
    PART 3 — Theorem 2: Parametric `PolyRAM(N, R)` Bounds & `allLAPP` Recovery
    ============================================================================ -/

/-- Exact recursive piece-count upper bound across a list of monotone segments when each
    monotone segment contributes `P_seg` base pieces and each polarity-inversion seam
    multiplies active pieces by at most factor `F ≥ 1`. -/
def multPieceCap (P_seg F : Nat) : Nat → Nat
  | 0 => P_seg
  | r + 1 => F * multPieceCap P_seg F r

theorem multPieceCap_eq_pow (P_seg F r : Nat) :
    multPieceCap P_seg F r = P_seg * F ^ r := by
  induction r with
  | zero => simp [multPieceCap]
  | succ k ih =>
    simp only [multPieceCap, ih, Nat.pow_succ]
    rw [Nat.mul_left_comm, Nat.mul_comm F (F ^ k)]

theorem multPieceCap_mono {P_seg F r1 r2 : Nat} (hF : 1 ≤ F) (h : r1 ≤ r2) :
    multPieceCap P_seg F r1 ≤ multPieceCap P_seg F r2 := by
  rw [multPieceCap_eq_pow, multPieceCap_eq_pow]
  apply Nat.mul_le_mul_left
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [Nat.pow_succ]
    calc F ^ r1 ≤ F ^ m := ih
      _ = F ^ m * 1 := (Nat.mul_one _).symm
      _ ≤ F ^ m * F := Nat.mul_le_mul_left _ hF

/-- Piece-splitting model over monotone segment decompositions:
    - Empty word: `≤ P_seg` pieces (`1` for `allLAPP`).
    - Single monotone segment: `≤ P_seg` pieces (zero internal reversal splits).
    - Prepending a segment across a polarity-flip seam multiplies pieces by at most `F`. -/
def segsPieceBound (P_seg F : Nat) : List MonoSeg → Nat
  | [] => P_seg
  | [_] => P_seg
  | _ :: rest => F * segsPieceBound P_seg F rest

theorem segsPieceBound_eq (P_seg F : Nat) (segs : List MonoSeg) :
    segsPieceBound P_seg F segs = P_seg * F ^ (segs.length - 1) := by
  induction segs with
  | nil => simp [segsPieceBound]
  | cons s rest ih =>
    cases rest with
    | nil => simp [segsPieceBound]
    | cons s2 tl =>
      simp only [segsPieceBound, List.length_cons] at ih ⊢
      rw [ih]
      have hsub : tl.length + 1 + 1 - 1 = (tl.length + 1 - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      rw [Nat.mul_left_comm, Nat.mul_comm F (F ^ (tl.length + 1 - 1))]

/-- **[机证] `piece_bound_by_revDepth`**: For ANY polarized history word `w` with `revDepth w ≤ R`
    and per-seam splitting factor `F ≥ 1`, its monotone-decomposition piece count is bounded by
    `P_seg * F ^ R` (and equals `P_seg` at `R = 0`). -/
theorem piece_bound_by_revDepth (w : PolWord) (P_seg F R : Nat)
    (hF : 1 ≤ F) (hR : revDepth w ≤ R) :
    segsPieceBound P_seg F (decomposeMono w) ≤ P_seg * F ^ R := by
  rw [segsPieceBound_eq]
  have hlen := decomposeMono_length_le_revDepth_succ w R hR
  have hsub : (decomposeMono w).length - 1 ≤ R := by omega
  have hmono := multPieceCap_mono (P_seg := P_seg) hF hsub
  rw [multPieceCap_eq_pow, multPieceCap_eq_pow] at hmono
  exact hmono

/-- Laminar (additive) piece-splitting bound across `segs`: each polarity-flip seam adds
    at most `+ A` pieces instead of multiplying by `F`. -/
def laminarPieceBound (P_seg A : Nat) : List MonoSeg → Nat
  | [] => P_seg
  | [_] => P_seg
  | _ :: rest => A + laminarPieceBound P_seg A rest

theorem laminarPieceBound_eq (P_seg A : Nat) (segs : List MonoSeg) :
    laminarPieceBound P_seg A segs = P_seg + A * (segs.length - 1) := by
  induction segs with
  | nil => simp [laminarPieceBound]
  | cons s rest ih =>
    cases rest with
    | nil => simp [laminarPieceBound]
    | cons s2 tl =>
      simp only [laminarPieceBound, List.length_cons] at ih ⊢
      rw [ih]
      have hsub : tl.length + 1 + 1 - 1 = (tl.length + 1 - 1) + 1 := by omega
      rw [hsub, Nat.mul_succ]
      omega

theorem laminar_piece_bound_by_revDepth (w : PolWord) (P_seg A R : Nat)
    (hR : revDepth w ≤ R) :
    laminarPieceBound P_seg A (decomposeMono w) ≤ P_seg + A * R := by
  rw [laminarPieceBound_eq]
  have hlen := decomposeMono_length_le_revDepth_succ w R hR
  have hsub : (decomposeMono w).length - 1 ≤ R := by omega
  have hmul := Nat.mul_le_mul_left A hsub
  omega

-- ----------------------------------------------------------------------------
-- Operational Deterministic Word-RAM Model & Parametric `PolyRAM(N, R)`
-- ----------------------------------------------------------------------------

/-- A single deterministic online bookkeeping query event in a reduction trace of size `N`. -/
structure BKQueryEvent where
  word : PolWord
  dagSizeAtStep : Nat
  deriving Repr

/-- Deterministic Word-RAM cost parameters for a piece-indexed bookkeeping oracle
    (e.g. `PolySatBK` or `SLP-EQ` over monotone pieces). -/
structure ParametricRAMModel where
  stepOverhead : Nat
  queryConst : Nat
  slpExp : Nat
  pSeg : Nat
  seamFactor : Nat
  hSeamPos : 1 ≤ seamFactor

/-- Exact per-step Word-RAM cost when deciding a query over `w` via its monotone piece
    decomposition `decomposeMono w` on a DAG of size `dagSz`. -/
def queryRamCost (M : ParametricRAMModel) (ev : BKQueryEvent) : Nat :=
  M.stepOverhead +
  M.queryConst * segsPieceBound M.pSeg M.seamFactor (decomposeMono ev.word) * (ev.dagSizeAtStep + 1) ^ M.slpExp

/-- Total effective branches `B_total` across a finite trace of queries. -/
def traceBTotal (M : ParametricRAMModel) : List BKQueryEvent → Nat
  | [] => 0
  | ev :: rest => segsPieceBound M.pSeg M.seamFactor (decomposeMono ev.word) + traceBTotal M rest

/-- Total deterministic Word-RAM operations across a finite trace of queries. -/
def traceRamOps (M : ParametricRAMModel) : List BKQueryEvent → Nat
  | [] => 0
  | ev :: rest => queryRamCost M ev + traceRamOps M rest

private theorem pow_le_pow_left_nat {a b : Nat} (h : a ≤ b) (k : Nat) :
    a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- **[机证] `closure_and_btotal_bound_by_revDepth`**: Across any trace of `≤ N` queries where
    every live history has `revDepth ≤ R`, total effective branches `B_total` (and closure table
    entries) are bounded by `trace.length * (P_seg * F ^ R)`. -/
theorem closure_and_btotal_bound_by_revDepth (M : ParametricRAMModel)
    (trace : List BKQueryEvent) (R : Nat)
    (hR : ∀ ev ∈ trace, revDepth ev.word ≤ R) :
    traceBTotal M trace ≤ trace.length * (M.pSeg * M.seamFactor ^ R) := by
  induction trace with
  | nil => simp [traceBTotal]
  | cons ev rest ih =>
    simp only [traceBTotal, List.length_cons, Nat.succ_mul]
    have h1 := piece_bound_by_revDepth ev.word M.pSeg M.seamFactor R M.hSeamPos
      (hR ev (by simp))
    have h2 := ih (fun x hx => hR x (by simp [hx]))
    omega

/-- **[机证] Theorem 2A (`parametric_polyram_general`)**:
    For any finite trace of `u ≤ N` queries with `dagSizeAtStep ≤ c0 * N` and
    causal reversal depth `revDepth ≤ R` on every query:
      1. `B_total ≤ N * (P_seg * F ^ R)`, and
      2. Total deterministic Word-RAM cost satisfies
         `traceRamOps M trace ≤ N * (stepOverhead + queryConst * (P_seg * F ^ R) * (c0 * N + 1) ^ slpExp)`. -/
theorem parametric_polyram_general (M : ParametricRAMModel)
    (trace : List BKQueryEvent) (N c0 R : Nat)
    (hlen : trace.length ≤ N)
    (hdag : ∀ ev ∈ trace, ev.dagSizeAtStep ≤ c0 * N)
    (hR : ∀ ev ∈ trace, revDepth ev.word ≤ R) :
    traceBTotal M trace ≤ N * (M.pSeg * M.seamFactor ^ R) ∧
    traceRamOps M trace ≤
      N * (M.stepOverhead + M.queryConst * (M.pSeg * M.seamFactor ^ R) * (c0 * N + 1) ^ M.slpExp) := by
  have hbt : traceBTotal M trace ≤ N * (M.pSeg * M.seamFactor ^ R) :=
    Nat.le_trans (closure_and_btotal_bound_by_revDepth M trace R hR)
      (Nat.mul_le_mul_right _ hlen)
  have hram : ∀ (tr : List BKQueryEvent),
      (∀ ev ∈ tr, ev.dagSizeAtStep ≤ c0 * N) →
      (∀ ev ∈ tr, revDepth ev.word ≤ R) →
      traceRamOps M tr ≤
        tr.length * (M.stepOverhead + M.queryConst * (M.pSeg * M.seamFactor ^ R) * (c0 * N + 1) ^ M.slpExp) := by
    intro tr
    induction tr with
    | nil => intros; simp [traceRamOps]
    | cons ev rest ih =>
      intro hdag' hR'
      simp only [traceRamOps, List.length_cons, Nat.succ_mul, queryRamCost]
      have hp := piece_bound_by_revDepth ev.word M.pSeg M.seamFactor R M.hSeamPos
        (hR' ev (by simp))
      have hd := hdag' ev (by simp)
      have hpow : (ev.dagSizeAtStep + 1) ^ M.slpExp ≤ (c0 * N + 1) ^ M.slpExp :=
        pow_le_pow_left_nat (by omega) M.slpExp
      have hmul1 : M.queryConst * segsPieceBound M.pSeg M.seamFactor (decomposeMono ev.word) ≤
                   M.queryConst * (M.pSeg * M.seamFactor ^ R) :=
        Nat.mul_le_mul_left M.queryConst hp
      have hmul2 :
          M.queryConst * segsPieceBound M.pSeg M.seamFactor (decomposeMono ev.word) *
            (ev.dagSizeAtStep + 1) ^ M.slpExp ≤
          M.queryConst * (M.pSeg * M.seamFactor ^ R) * (c0 * N + 1) ^ M.slpExp :=
        Nat.mul_le_mul hmul1 hpow
      have hrest := ih
        (fun x hx => hdag' x (by simp [hx]))
        (fun x hx => hR' x (by simp [hx]))
      omega
  exact ⟨hbt, Nat.le_trans (hram trace hdag hR) (Nat.mul_le_mul_right _ hlen)⟩

/-- **[机证] Corollary 2B (`allLAPP_unconditional_polyram_at_R0`)**:
    At `R = 0` (`dupPos >< app == 0`, pure lazy `allLAPP`) with `pSeg = 1`, the parametric bound
    collapses unconditionally to `B_total ≤ N` and strictly polynomial RAM
    `traceRamOps ≤ N * (stepOverhead + queryConst * (c0 * N + 1) ^ slpExp)`! -/
theorem allLAPP_unconditional_polyram_at_R0 (M : ParametricRAMModel)
    (trace : List BKQueryEvent) (N c0 : Nat)
    (hpSeg : M.pSeg = 1)
    (hlen : trace.length ≤ N)
    (hdag : ∀ ev ∈ trace, ev.dagSizeAtStep ≤ c0 * N)
    (hZero : ∀ ev ∈ trace, revDepth ev.word = 0) :
    traceBTotal M trace ≤ N ∧
    traceRamOps M trace ≤
      N * (M.stepOverhead + M.queryConst * (c0 * N + 1) ^ M.slpExp) := by
  have h := parametric_polyram_general M trace N c0 0 hlen hdag
    (fun ev hev => Nat.le_of_eq (hZero ev hev))
  rw [hpSeg] at h
  simpa only [Nat.pow_zero, Nat.mul_one, Nat.one_mul] using h

/-- **[机证] Corollary 2C (`const_revDepth_polyram`)**:
    For ANY fixed constant reversal depth `R` (with polynomial `pSeg ≤ cp * (N + 1) ^ b` and
    `seamFactor ≤ cf * (N + 1) ^ a`), total RAM is strictly polynomial in `N + 1` of explicit
    degree `1 + slpExp + b + a * R`! -/
theorem const_revDepth_polyram (M : ParametricRAMModel)
    (trace : List BKQueryEvent) (N c0 R cp cf a b : Nat)
    (hN : 1 ≤ N)
    (hlen : trace.length ≤ N)
    (hdag : ∀ ev ∈ trace, ev.dagSizeAtStep ≤ c0 * N)
    (hR : ∀ ev ∈ trace, revDepth ev.word ≤ R)
    (hp : M.pSeg ≤ cp * (N + 1) ^ b)
    (hf : M.seamFactor ≤ cf * (N + 1) ^ a) :
    traceRamOps M trace ≤
      (M.stepOverhead + M.queryConst * cp * cf ^ R * (c0 + 1) ^ M.slpExp) *
        (N + 1) ^ (1 + M.slpExp + b + a * R) := by
  have hgen := (parametric_polyram_general M trace N c0 R hlen hdag hR).2
  have hpowF : M.seamFactor ^ R ≤ (cf * (N + 1) ^ a) ^ R :=
    pow_le_pow_left_nat hf R
  have hpowF' : (cf * (N + 1) ^ a) ^ R = cf ^ R * (N + 1) ^ (a * R) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hdagPow : (c0 * N + 1) ^ M.slpExp ≤ ((c0 + 1) * (N + 1)) ^ M.slpExp := by
    apply pow_le_pow_left_nat _ M.slpExp
    have : c0 * N + 1 ≤ c0 * N + c0 + N + 1 := by omega
    have hmul : (c0 + 1) * (N + 1) = c0 * N + c0 + N + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega
  have hdagPow' : ((c0 + 1) * (N + 1)) ^ M.slpExp = (c0 + 1) ^ M.slpExp * (N + 1) ^ M.slpExp :=
    Nat.mul_pow (c0 + 1) (N + 1) M.slpExp
  have hPF : M.pSeg * M.seamFactor ^ R ≤
      (cp * cf ^ R) * (N + 1) ^ (b + a * R) := by
    have h1 := Nat.mul_le_mul hp (hpowF'.symm ▸ hpowF)
    calc M.pSeg * M.seamFactor ^ R
        ≤ cp * (N + 1) ^ b * (cf ^ R * (N + 1) ^ (a * R)) := h1
      _ = cp * cf ^ R * ((N + 1) ^ b * (N + 1) ^ (a * R)) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm ((N + 1) ^ b), ← Nat.mul_assoc]
      _ = (cp * cf ^ R) * (N + 1) ^ (b + a * R) := by
          rw [Nat.pow_add]
  have hTerm2 :
      M.queryConst * (M.pSeg * M.seamFactor ^ R) * (c0 * N + 1) ^ M.slpExp ≤
      (M.queryConst * cp * cf ^ R * (c0 + 1) ^ M.slpExp) * (N + 1) ^ (M.slpExp + b + a * R) := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left M.queryConst hPF) (hdagPow'.symm ▸ hdagPow)
    calc M.queryConst * (M.pSeg * M.seamFactor ^ R) * (c0 * N + 1) ^ M.slpExp
        ≤ M.queryConst * (cp * cf ^ R * (N + 1) ^ (b + a * R)) *
            ((c0 + 1) ^ M.slpExp * (N + 1) ^ M.slpExp) := h1
      _ = (M.queryConst * cp * cf ^ R * (c0 + 1) ^ M.slpExp) *
            ((N + 1) ^ M.slpExp * (N + 1) ^ (b + a * R)) := by
          have ha1 : M.queryConst * (cp * cf ^ R * (N + 1) ^ (b + a * R)) =
              (M.queryConst * cp * cf ^ R) * (N + 1) ^ (b + a * R) := by
            simp only [Nat.mul_assoc]
          rw [ha1]
          rw [Nat.mul_assoc, Nat.mul_left_comm ((N + 1) ^ (b + a * R)), ← Nat.mul_assoc]
          rw [Nat.mul_comm ((N + 1) ^ (b + a * R)) ((N + 1) ^ M.slpExp)]
      _ = (M.queryConst * cp * cf ^ R * (c0 + 1) ^ M.slpExp) *
            (N + 1) ^ (M.slpExp + b + a * R) := by
          rw [← Nat.pow_add, Nat.add_assoc]
  have h1lePow : 1 ≤ (N + 1) ^ (M.slpExp + b + a * R) :=
    Nat.one_le_pow _ _ (by omega)
  have hStep : M.stepOverhead ≤ M.stepOverhead * (N + 1) ^ (M.slpExp + b + a * R) := by
    calc M.stepOverhead = M.stepOverhead * 1 := (Nat.mul_one _).symm
      _ ≤ M.stepOverhead * (N + 1) ^ (M.slpExp + b + a * R) :=
        Nat.mul_le_mul_left _ h1lePow
  have hInner :
      M.stepOverhead + M.queryConst * (M.pSeg * M.seamFactor ^ R) * (c0 * N + 1) ^ M.slpExp ≤
      (M.stepOverhead + M.queryConst * cp * cf ^ R * (c0 + 1) ^ M.slpExp) *
        (N + 1) ^ (M.slpExp + b + a * R) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hStep hTerm2
  have hNle : N ≤ N + 1 := Nat.le_succ N
  have hFin :
      N * (M.stepOverhead + M.queryConst * (M.pSeg * M.seamFactor ^ R) * (c0 * N + 1) ^ M.slpExp) ≤
      (N + 1) * ((M.stepOverhead + M.queryConst * cp * cf ^ R * (c0 + 1) ^ M.slpExp) *
        (N + 1) ^ (M.slpExp + b + a * R)) :=
    Nat.mul_le_mul hNle hInner
  have hExpEq :
      (N + 1) * ((M.stepOverhead + M.queryConst * cp * cf ^ R * (c0 + 1) ^ M.slpExp) *
        (N + 1) ^ (M.slpExp + b + a * R)) =
      (M.stepOverhead + M.queryConst * cp * cf ^ R * (c0 + 1) ^ M.slpExp) *
        (N + 1) ^ (1 + M.slpExp + b + a * R) := by
    rw [Nat.mul_left_comm]
    congr 1
    have hpow1 : (N + 1) ^ (1 + M.slpExp + b + a * R) =
                 (N + 1) * (N + 1) ^ (M.slpExp + b + a * R) := by
      have hexp : 1 + M.slpExp + b + a * R = (M.slpExp + b + a * R) + 1 := by omega
      rw [hexp, Nat.pow_succ, Nat.mul_comm]
    exact hpow1.symm
  exact Nat.le_trans hgen (hExpEq ▸ hFin)

/-- **[机证] Corollary 2D (`log_revDepth_polyram`)**:
    Even when reversal depth grows logarithmically (`2 ^ R ≤ (N + 1) ^ d`) with binary
    per-seam splitting `seamFactor = 2` and `pSeg = 1`, total RAM remains strictly
    polynomial in `N + 1` of degree `1 + slpExp + d`! -/
theorem log_revDepth_polyram (M : ParametricRAMModel)
    (trace : List BKQueryEvent) (N c0 R d : Nat)
    (hBin : M.seamFactor = 2)
    (hp1 : M.pSeg = 1)
    (hLog : 2 ^ R ≤ (N + 1) ^ d)
    (hlen : trace.length ≤ N)
    (hdag : ∀ ev ∈ trace, ev.dagSizeAtStep ≤ c0 * N)
    (hR : ∀ ev ∈ trace, revDepth ev.word ≤ R) :
    traceBTotal M trace ≤ (N + 1) ^ (1 + d) ∧
    traceRamOps M trace ≤
      (M.stepOverhead + M.queryConst * (c0 + 1) ^ M.slpExp) *
        (N + 1) ^ (1 + M.slpExp + d) := by
  have ⟨hbt, hram⟩ := parametric_polyram_general M trace N c0 R hlen hdag hR
  rw [hBin, hp1, Nat.one_mul] at hbt hram
  have hbt' : traceBTotal M trace ≤ (N + 1) ^ (1 + d) := by
    calc traceBTotal M trace ≤ N * 2 ^ R := hbt
      _ ≤ (N + 1) * (N + 1) ^ d := Nat.mul_le_mul (Nat.le_succ N) hLog
      _ = (N + 1) ^ (1 + d) := by
          have hexp : 1 + d = d + 1 := by omega
          rw [hexp, Nat.pow_succ, Nat.mul_comm]
  have hdagPow : (c0 * N + 1) ^ M.slpExp ≤ (c0 + 1) ^ M.slpExp * (N + 1) ^ M.slpExp := by
    rw [← Nat.mul_pow]
    apply pow_le_pow_left_nat _ M.slpExp
    have hmul : (c0 + 1) * (N + 1) = c0 * N + c0 + N + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega
  have hTerm2 :
      M.queryConst * 2 ^ R * (c0 * N + 1) ^ M.slpExp ≤
      (M.queryConst * (c0 + 1) ^ M.slpExp) * (N + 1) ^ (M.slpExp + d) := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left M.queryConst hLog) hdagPow
    calc M.queryConst * 2 ^ R * (c0 * N + 1) ^ M.slpExp
        ≤ M.queryConst * (N + 1) ^ d * ((c0 + 1) ^ M.slpExp * (N + 1) ^ M.slpExp) := h1
      _ = (M.queryConst * (c0 + 1) ^ M.slpExp) * ((N + 1) ^ M.slpExp * (N + 1) ^ d) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm ((N + 1) ^ d), ← Nat.mul_assoc]
          rw [Nat.mul_comm ((N + 1) ^ d) ((N + 1) ^ M.slpExp)]
      _ = (M.queryConst * (c0 + 1) ^ M.slpExp) * (N + 1) ^ (M.slpExp + d) := by
          rw [← Nat.pow_add]
  have h1lePow : 1 ≤ (N + 1) ^ (M.slpExp + d) :=
    Nat.one_le_pow _ _ (Nat.succ_pos N)
  have hStep : M.stepOverhead ≤ M.stepOverhead * (N + 1) ^ (M.slpExp + d) := by
    calc M.stepOverhead = M.stepOverhead * 1 := (Nat.mul_one _).symm
      _ ≤ M.stepOverhead * (N + 1) ^ (M.slpExp + d) := Nat.mul_le_mul_left _ h1lePow
  have hInner :
      M.stepOverhead + M.queryConst * 2 ^ R * (c0 * N + 1) ^ M.slpExp ≤
      (M.stepOverhead + M.queryConst * (c0 + 1) ^ M.slpExp) * (N + 1) ^ (M.slpExp + d) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hStep hTerm2
  have hram' :
      traceRamOps M trace ≤
      (M.stepOverhead + M.queryConst * (c0 + 1) ^ M.slpExp) * (N + 1) ^ (1 + M.slpExp + d) := by
    calc traceRamOps M trace
        ≤ N * (M.stepOverhead + M.queryConst * 2 ^ R * (c0 * N + 1) ^ M.slpExp) := hram
      _ ≤ (N + 1) * ((M.stepOverhead + M.queryConst * (c0 + 1) ^ M.slpExp) *
            (N + 1) ^ (M.slpExp + d)) := Nat.mul_le_mul (Nat.le_succ N) hInner
      _ = (M.stepOverhead + M.queryConst * (c0 + 1) ^ M.slpExp) *
            ((N + 1) * (N + 1) ^ (M.slpExp + d)) := by rw [Nat.mul_left_comm]
      _ = (M.stepOverhead + M.queryConst * (c0 + 1) ^ M.slpExp) *
            (N + 1) ^ (1 + M.slpExp + d) := by
          congr 1
          have hexp : 1 + M.slpExp + d = (M.slpExp + d) + 1 := by omega
          rw [hexp, Nat.pow_succ, Nat.mul_comm]
  exact ⟨hbt', hram'⟩

/-- Deterministic Word-RAM cost under laminar (additive `+ A`) cancellation seams. -/
def laminarTraceRamOps (stepOverhead queryConst slpExp pSeg A : Nat) : List BKQueryEvent → Nat
  | [] => 0
  | ev :: rest =>
    (stepOverhead + queryConst * laminarPieceBound pSeg A (decomposeMono ev.word) *
      (ev.dagSizeAtStep + 1) ^ slpExp) +
    laminarTraceRamOps stepOverhead queryConst slpExp pSeg A rest

/-- **[机证] Theorem 2E (`laminar_unbounded_revDepth_polyram`)**:
    When reversal seams are laminar/additive (`+ A` per seam instead of `× 2`), EVEN
    unbounded linear reversal depth `R ≤ c_r * N` yields strictly polynomial RAM in `N`! -/
theorem laminar_unbounded_revDepth_polyram
    (stepOverhead queryConst slpExp pSeg A : Nat)
    (trace : List BKQueryEvent) (N c0 cr : Nat)
    (hlen : trace.length ≤ N)
    (hdag : ∀ ev ∈ trace, ev.dagSizeAtStep ≤ c0 * N)
    (hR : ∀ ev ∈ trace, revDepth ev.word ≤ cr * N) :
    laminarTraceRamOps stepOverhead queryConst slpExp pSeg A trace ≤
      N * (stepOverhead + queryConst * (pSeg + A * (cr * N)) * (c0 * N + 1) ^ slpExp) := by
  have haux : ∀ (tr : List BKQueryEvent),
      (∀ ev ∈ tr, ev.dagSizeAtStep ≤ c0 * N) →
      (∀ ev ∈ tr, revDepth ev.word ≤ cr * N) →
      laminarTraceRamOps stepOverhead queryConst slpExp pSeg A tr ≤
      tr.length * (stepOverhead + queryConst * (pSeg + A * (cr * N)) * (c0 * N + 1) ^ slpExp) := by
    intro tr
    induction tr with
    | nil => intros; simp [laminarTraceRamOps]
    | cons ev rest ih =>
      intro hdag' hR'
      simp only [laminarTraceRamOps, List.length_cons, Nat.succ_mul]
      have hp := laminar_piece_bound_by_revDepth ev.word pSeg A (cr * N) (hR' ev (by simp))
      have hd := hdag' ev (by simp)
      have hpow : (ev.dagSizeAtStep + 1) ^ slpExp ≤ (c0 * N + 1) ^ slpExp :=
        pow_le_pow_left_nat (by omega) slpExp
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left queryConst hp) hpow
      have hrest := ih
        (fun x hx => hdag' x (by simp [hx]))
        (fun x hx => hR' x (by simp [hx]))
      omega
  exact Nat.le_trans (haux trace hdag hR) (Nat.mul_le_mul_right _ hlen)

/-! ============================================================================
    PART 4 — Theorem 3: Concrete Pure-$F^+$ Exponential Piece-Splitting Witness
    (`exp_piece_splitting_lower_bound`, `[机证]` + `[证伪]`)
    ============================================================================ -/

/-- Strip trailing `true` bits (`stk · 1^∞` canonicalization). -/
def stripOnes : List Bool → List Bool
  | [] => []
  | false :: rest => false :: stripOnes rest
  | true :: rest =>
    match stripOnes rest with
    | [] => []
    | s => true :: s

theorem stripOnes_idem (bs : List Bool) : stripOnes (stripOnes bs) = stripOnes bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => simp [stripOnes, ih]
    | true =>
      simp only [stripOnes]
      cases hs : stripOnes rest with
      | nil => rfl
      | cons c cs =>
        rw [hs] at ih
        simp [stripOnes, ih]

theorem stripOnes_append_false (xs : List Bool) :
    stripOnes (xs ++ [false]) = xs ++ [false] := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => simp [stripOnes, ih]
    | true =>
      simp only [List.cons_append, stripOnes, ih]
      cases h : rest ++ [false] with
      | nil =>
        have hlen := congrArg List.length h
        simp at hlen
      | cons _ _ => rfl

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

/-- Canonical complemented dyadic stream point `Ψ(slot, stk · 1^∞) ∈ (slot, slot + 1]`. -/
structure CanonPoint where
  slot : Nat
  stk : List Bool
  canon : stripOnes stk = stk
  deriving Repr

theorem CanonPoint.ext {x y : CanonPoint} (hslot : x.slot = y.slot) (hstk : x.stk = y.stk) :
    x = y := by
  cases x; cases y; simp only at hslot hstk; subst hslot; subst hstk; rfl

def mkCanon (s : Nat) (bs : List Bool) : CanonPoint :=
  ⟨s, stripOnes bs, stripOnes_idem bs⟩

/-- Exact Pure-$F^+$ forward generator $x_m$ (`pol = .pos`). -/
def evalStepFwd (m : Nat) : CanonPoint → CanonPoint
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      match stk, hcan with
      | [], _ => ⟨m + 1, [], rfl⟩
      | false :: rest, h => ⟨m, rest, canon_of_cons_false h⟩
      | true :: rest, h => ⟨m + 1, rest, (canon_of_cons_true h).2⟩
    else
      ⟨s + 1, stk, hcan⟩

/-- Exact Pure-$F^+$ inverse generator $x_m^{-1}$ (`pol = .neg`). -/
def evalStepBwd (m : Nat) : CanonPoint → CanonPoint
  | ⟨s, stk, hcan⟩ =>
    if s < m then ⟨s, stk, hcan⟩
    else if s = m then
      ⟨m, false :: stk, canon_cons_false hcan⟩
    else if s = m + 1 then
      match stk, hcan with
      | [], _ => ⟨m, [], rfl⟩
      | b :: rest, h =>
        ⟨m, true :: b :: rest, canon_cons_true_of_ne_nil h (by intro hc; cases hc)⟩
    else
      ⟨s - 1, stk, hcan⟩

theorem evalStepFwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hc⟩ = ⟨s, stk, hc⟩ := by
  simp [evalStepFwd, h]

theorem evalStepFwd_gt {m s : Nat} (h : m < s) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepFwd m ⟨s, stk, hc⟩ = ⟨s + 1, stk, hc⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  simp [evalStepFwd, h1, h2]

theorem evalStepBwd_lt {m s : Nat} (h : s < m) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hc⟩ = ⟨s, stk, hc⟩ := by
  simp [evalStepBwd, h]

theorem evalStepBwd_gt1 {m s : Nat} (h : m + 1 < s) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalStepBwd m ⟨s, stk, hc⟩ = ⟨s - 1, stk, hc⟩ := by
  have h1 : ¬ s < m := by omega
  have h2 : s ≠ m := by omega
  have h3 : s ≠ m + 1 := by omega
  simp [evalStepBwd, h1, h2, h3]

/-- Acyclic Pure-$F^+$ compressed History DAG (`id | fwd m | bwd m | cat l r | lift c d`). -/
inductive PureFNode where
  | id
  | fwd (m : Nat)   -- positive generator x_m
  | bwd (m : Nat)   -- negative generator x_m^{-1} (polarity flip!)
  | cat (l r : Nat) -- apply l then r
  | lift (c d : Nat)
  deriving DecidableEq, Repr

structure PureFDAG where
  nodes : List PureFNode
  deriving Repr

/-- Exact total evaluation of node `u` in `PureFDAG D`. -/
def evalPureFDAG (D : PureFDAG) (u : Nat) (p : CanonPoint) : CanonPoint :=
  match D.nodes[u]? with
  | none => p
  | some .id => p
  | some (.fwd m) => evalStepFwd m p
  | some (.bwd m) => evalStepBwd m p
  | some (.cat l r) =>
    if _ : l < u ∧ r < u then
      evalPureFDAG D r (evalPureFDAG D l p)
    else p
  | some (.lift c d) =>
    if _ : c < u then
      if p.slot < d then p
      else
        let q := evalPureFDAG D c ⟨p.slot - d, p.stk, p.canon⟩
        ⟨q.slot + d, q.stk, q.canon⟩
    else p
termination_by u

/-- Polarity-flip nesting depth along the DAG (each `.cat` combining a positive left child and
    a negative/mixed right child, or nested conjugation layer, counts flips cleanly). -/
def dagNegDepth (D : PureFDAG) (u : Nat) : Nat :=
  match D.nodes[u]? with
  | none => 0
  | some .id => 0
  | some (.fwd _) => 0
  | some (.bwd _) => 1
  | some (.cat l r) =>
    if _ : l < u ∧ r < u then
      dagNegDepth D l + dagNegDepth D r
    else 0
  | some (.lift c _) =>
    if _ : c < u then dagNegDepth D c else 0
termination_by u

/-- DAG-compressed polarity-flip height (counts maximum `.bwd` reversal barriers along a DAG path). -/
def dagFlipHeight (D : PureFDAG) (u : Nat) : Nat :=
  match D.nodes[u]? with
  | none => 0
  | some .id => 0
  | some (.fwd _) => 0
  | some (.bwd _) => 1
  | some (.cat l r) =>
    if _ : l < u ∧ r < u then
      max (dagFlipHeight D l) (dagFlipHeight D r) +
        (if dagFlipHeight D l > 0 ∧ dagFlipHeight D r > 0 then 1 else 0)
    else 0
  | some (.lift c _) =>
    if _ : c < u then dagFlipHeight D c else 0
termination_by u

/-- Helper: appending a node to `PureFDAG` preserves evaluation of all earlier indices `< D.nodes.length`. -/
theorem evalPureFDAG_append_old (D : PureFDAG) (extra : List PureFNode)
    (u : Nat) (hu : u < D.nodes.length) (p : CanonPoint) :
    evalPureFDAG ⟨D.nodes ++ extra⟩ u p = evalPureFDAG D u p := by
  rw [evalPureFDAG, evalPureFDAG]
  rw [List.getElem?_append_left hu]
  cases D.nodes[u]? with
  | none => rfl
  | some nd =>
    cases nd with
    | id => rfl
    | fwd _ => rfl
    | bwd _ => rfl
    | cat l r =>
      by_cases hlt : l < u ∧ r < u
      · have h1 := hlt.1
        have h2 := hlt.2
        simp only [hlt]
        rw [evalPureFDAG_append_old D extra l (by omega) p]
        rw [evalPureFDAG_append_old D extra r (by omega)]
      · simp [hlt]
    | lift c d =>
      by_cases hlt : c < u
      · simp only [hlt, ↓reduceDIte]
        by_cases hs : p.slot < d
        · simp [hs]
        · simp only [hs, ↓reduceIte]
          rw [evalPureFDAG_append_old D extra c (by omega)]
      · simp [hlt]
termination_by u

theorem dagFlipHeight_append_old (D : PureFDAG) (extra : List PureFNode)
    (u : Nat) (hu : u < D.nodes.length) :
    dagFlipHeight ⟨D.nodes ++ extra⟩ u = dagFlipHeight D u := by
  rw [dagFlipHeight, dagFlipHeight]
  rw [List.getElem?_append_left hu]
  cases D.nodes[u]? with
  | none => rfl
  | some nd =>
    cases nd with
    | id => rfl
    | fwd _ => rfl
    | bwd _ => rfl
    | cat l r =>
      by_cases hlt : l < u ∧ r < u
      · have h1 := hlt.1
        have h2 := hlt.2
        simp only [hlt]
        rw [dagFlipHeight_append_old D extra l (by omega)]
        rw [dagFlipHeight_append_old D extra r (by omega)]
      · simp [hlt]
    | lift c d =>
      by_cases hlt : c < u
      · simp only [hlt, ↓reduceDIte]
        exact dagFlipHeight_append_old D extra c (by omega)
      · simp [hlt]
termination_by u

-- ----------------------------------------------------------------------------
-- Concrete Linear-Size Pure-$F^+$ Exponential Piece-Splitting Family `buildExpDag k`
-- ----------------------------------------------------------------------------

/-- Base 8-node Pure-$F^+$ DAG encoding:
    - `0`: `id`
    - `1`: `x_0` (`fwd 0`)
    - `2`: `x_0^{-1}` (`bwd 0`)
    - `3`: `x_1^{-1}` (`bwd 1`)
    - `4`: `x_0 · x_0` (`cat 1 1`)
    - `5`: `x_0 · x_0 · x_1^{-1}` (`cat 4 3`)
    - `6`: `w := x_0 · x_0 · x_1^{-1} · x_0^{-1}` (`cat 5 2`)  [1 polarity flip, supported strictly on slot 0!]
    - `7`: `w · x_0` (`cat 6 1`) -/
def baseExpNodes : List PureFNode :=
  [ .id,        -- 0
    .fwd 0,     -- 1: x_0
    .bwd 0,     -- 2: x_0^{-1}
    .bwd 1,     -- 3: x_1^{-1}
    .cat 1 1,   -- 4: x_0^2
    .cat 4 3,   -- 5: x_0^2 · x_1^{-1}
    .cat 5 2,   -- 6: w = x_0^2 · x_1^{-1} · x_0^{-1}
    .cat 6 1 ]  -- 7: w · x_0

/-- Root index of layer `k` inside `buildExpDag k`: `0` for `k = 0`, `7 + 7 * k` for `k ≥ 1`. -/
def expRoot : Nat → Nat
  | 0 => 0
  | k + 1 => 7 + 7 * (k + 1)

/-- Append one recursive doubling layer (`7` DAG nodes!) building `F_{k+1}` from `F_k`:
    `F_{k+1} = (w · x_0) · F_k · lift(x_0 · lift(F_k, 1) · x_0^{-1}, 1) · x_0^{-1}`. -/
def expLayerNodes (fkIdx baseLen : Nat) : List PureFNode :=
  [ .lift fkIdx 1,                    -- baseLen + 0: lift(F_k, 1)
    .cat 1 baseLen,                   -- baseLen + 1: x_0 · lift(F_k, 1)
    .cat (baseLen + 1) 2,             -- baseLen + 2: x_0 · lift(F_k, 1) · x_0^{-1}
    .lift (baseLen + 2) 1,            -- baseLen + 3: lift(x_0 · lift(F_k, 1) · x_0^{-1}, 1)
    .cat 7 fkIdx,                     -- baseLen + 4: (w · x_0) · F_k
    .cat (baseLen + 4) (baseLen + 3), -- baseLen + 5: (w · x_0) · F_k · lift(..., 1)
    .cat (baseLen + 5) 2 ]            -- baseLen + 6: F_{k+1}

/-- Concrete Pure-$F^+$ DAG family `buildExpDag k` of exact linear size `8 + 7 * k`. -/
def buildExpDag : Nat → PureFDAG
  | 0 => ⟨baseExpNodes⟩
  | k + 1 =>
    let prev := buildExpDag k
    ⟨prev.nodes ++ expLayerNodes (expRoot k) prev.nodes.length⟩

/-- **[机证] `buildExpDag_linear_size`**: Exact linear DAG size `8 + 7 * k`. -/
theorem buildExpDag_linear_size (k : Nat) :
    (buildExpDag k).nodes.length = 8 + 7 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [buildExpDag, expLayerNodes, List.length_append, List.length_cons, List.length_nil]
    omega

theorem expRoot_lt_len (k : Nat) : expRoot k < (buildExpDag k).nodes.length := by
  rw [buildExpDag_linear_size]
  cases k <;> simp [expRoot] <;> omega

theorem expRoot_succ_eq (k : Nat) :
    expRoot (k + 1) = (buildExpDag k).nodes.length + 6 := by
  rw [buildExpDag_linear_size]
  simp [expRoot]
  omega

/-- Helper: exact evaluation of `baseExpNodes` indices inside any `buildExpDag k`. -/
theorem eval_base_in_expDag (k u : Nat) (hu : u < 8) (p : CanonPoint) :
    evalPureFDAG (buildExpDag k) u p = evalPureFDAG ⟨baseExpNodes⟩ u p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : u < (buildExpDag k).nodes.length := by
      rw [buildExpDag_linear_size]; omega
    exact (evalPureFDAG_append_old (buildExpDag k) _ u hlt p).trans ih

/-- Exact evaluation of `w` (node `6`) and `w · x_0` (node `7`) in `⟨baseExpNodes⟩`. -/
private theorem eval_base_1 (p : CanonPoint) :
    evalPureFDAG ⟨baseExpNodes⟩ 1 p = evalStepFwd 0 p := by
  rw [evalPureFDAG]; rfl

private theorem eval_base_2 (p : CanonPoint) :
    evalPureFDAG ⟨baseExpNodes⟩ 2 p = evalStepBwd 0 p := by
  rw [evalPureFDAG]; rfl

private theorem eval_base_3 (p : CanonPoint) :
    evalPureFDAG ⟨baseExpNodes⟩ 3 p = evalStepBwd 1 p := by
  rw [evalPureFDAG]; rfl

private theorem eval_base_4 (p : CanonPoint) :
    evalPureFDAG ⟨baseExpNodes⟩ 4 p = evalStepFwd 0 (evalStepFwd 0 p) := by
  have hg : (⟨baseExpNodes⟩ : PureFDAG).nodes[4]? = some (.cat 1 1) := rfl
  rw [evalPureFDAG, hg]; dsimp only
  rw [dif_pos (by omega : 1 < 4 ∧ 1 < 4), eval_base_1, eval_base_1]

private theorem eval_base_5 (p : CanonPoint) :
    evalPureFDAG ⟨baseExpNodes⟩ 5 p = evalStepBwd 1 (evalStepFwd 0 (evalStepFwd 0 p)) := by
  have hg : (⟨baseExpNodes⟩ : PureFDAG).nodes[5]? = some (.cat 4 3) := rfl
  rw [evalPureFDAG, hg]; dsimp only
  rw [dif_pos (by omega : 4 < 5 ∧ 3 < 5), eval_base_4, eval_base_3]

private theorem eval_base_6 (p : CanonPoint) :
    evalPureFDAG ⟨baseExpNodes⟩ 6 p =
      evalStepBwd 0 (evalStepBwd 1 (evalStepFwd 0 (evalStepFwd 0 p))) := by
  have hg : (⟨baseExpNodes⟩ : PureFDAG).nodes[6]? = some (.cat 5 2) := rfl
  rw [evalPureFDAG, hg]; dsimp only
  rw [dif_pos (by omega : 5 < 6 ∧ 2 < 6), eval_base_5, eval_base_2]

private theorem eval_base_7 (p : CanonPoint) :
    evalPureFDAG ⟨baseExpNodes⟩ 7 p =
      evalStepFwd 0 (evalStepBwd 0 (evalStepBwd 1 (evalStepFwd 0 (evalStepFwd 0 p)))) := by
  have hg : (⟨baseExpNodes⟩ : PureFDAG).nodes[7]? = some (.cat 6 1) := rfl
  rw [evalPureFDAG, hg]; dsimp only
  rw [dif_pos (by omega : 6 < 7 ∧ 1 < 7), eval_base_6, eval_base_1]

/-- Exact action of `w` (`node 6`) and `w · x_0` (`node 7`) on all key cases! -/
theorem eval_w_x0_ge1 (m : Nat) (hm : 1 ≤ m) (stk : List Bool) (hc : stripOnes stk = stk) :
    evalPureFDAG ⟨baseExpNodes⟩ 7 ⟨m, stk, hc⟩ = ⟨m + 1, stk, hc⟩ := by
  rw [eval_base_7]
  rw [evalStepFwd_gt (by omega : 0 < m)]
  rw [evalStepFwd_gt (by omega : 0 < m + 1)]
  rw [evalStepBwd_gt1 (by omega : 1 + 1 < m + 2)]
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hEq1 : (⟨m + 2 - 1, stk, hc⟩ : CanonPoint) = ⟨m + 1, stk, hc⟩ := CanonPoint.ext hsub1 rfl
  rw [hEq1, evalStepBwd_gt1 (by omega : 0 + 1 < m + 1)]
  have hsub2 : m + 1 - 1 = m := by omega
  have hEq2 : (⟨m + 1 - 1, stk, hc⟩ : CanonPoint) = ⟨m, stk, hc⟩ := CanonPoint.ext hsub2 rfl
  rw [hEq2, evalStepFwd_gt (by omega : 0 < m)]

theorem eval_w_x0_top :
    evalPureFDAG ⟨baseExpNodes⟩ 7 ⟨0, [], rfl⟩ = ⟨1, [], rfl⟩ := by
  rw [eval_base_7]
  rfl

theorem eval_w_x0_false_false (stk : List Bool) (hc : stripOnes stk = stk) :
    evalPureFDAG ⟨baseExpNodes⟩ 7
      ⟨0, false :: false :: stk, canon_cons_false (canon_cons_false hc)⟩ = ⟨0, stk, hc⟩ := by
  rw [eval_base_7]
  simp [evalStepFwd, evalStepBwd]

theorem eval_w_x0_true (c : Bool) (cs : List Bool)
    (hc : stripOnes (c :: cs) = c :: cs) :
    evalPureFDAG ⟨baseExpNodes⟩ 7
      ⟨0, true :: c :: cs, canon_cons_true_of_ne_nil hc (by intro h; cases h)⟩ =
      ⟨1, true :: c :: cs, canon_cons_true_of_ne_nil hc (by intro h; cases h)⟩ := by
  rw [eval_base_7]
  simp [evalStepFwd, evalStepBwd]

/-- Helper lifting any `CanonPoint → CanonPoint` map by `+1` slot (eliminates dependent-motive `rw` issues). -/
def liftCanon1 (f : CanonPoint → CanonPoint) (q : CanonPoint) : CanonPoint :=
  if q.slot < 1 then q
  else
    let r := f ⟨q.slot - 1, q.stk, q.canon⟩
    ⟨r.slot + 1, r.stk, r.canon⟩

theorem liftCanon1_zero (f : CanonPoint → CanonPoint) (stk : List Bool) (hc : stripOnes stk = stk) :
    liftCanon1 f ⟨0, stk, hc⟩ = ⟨0, stk, hc⟩ := by
  simp [liftCanon1]

theorem liftCanon1_succ (f : CanonPoint → CanonPoint) (m : Nat) (stk : List Bool)
    (hc : stripOnes stk = stk) :
    liftCanon1 f ⟨m + 1, stk, hc⟩ =
      let r := f ⟨m, stk, hc⟩
      ⟨r.slot + 1, r.stk, r.canon⟩ := by
  simp [liftCanon1]

/-- Exact unfolding of `evalPureFDAG (buildExpDag (k + 1)) (expRoot (k + 1)) p` in terms of `F_k`. -/
theorem eval_buildExpDag_succ (k : Nat) (p : CanonPoint) :
    let Fk := evalPureFDAG (buildExpDag k) (expRoot k)
    evalPureFDAG (buildExpDag (k + 1)) (expRoot (k + 1)) p =
      evalStepBwd 0 (liftCanon1 (fun q0 => evalStepBwd 0 (liftCanon1 Fk (evalStepFwd 0 q0)))
        (Fk (evalPureFDAG ⟨baseExpNodes⟩ 7 p))) := by
  dsimp only
  let D := buildExpDag k
  let L := D.nodes.length
  let fk := expRoot k
  let extra := expLayerNodes fk L
  let D' : PureFDAG := ⟨D.nodes ++ extra⟩
  have hL : L = 8 + 7 * k := buildExpDag_linear_size k
  have hfk : fk < L := expRoot_lt_len k
  have hroot : expRoot (k + 1) = L + 6 := expRoot_succ_eq k
  have get_extra : ∀ (j : Nat), j < 7 → D'.nodes[L + j]? = extra[j]? := by
    intro j _
    rw [List.getElem?_append_right (by omega : L ≤ L + j)]
    have hsub : L + j - L = j := by omega
    rw [hsub]
  have heval_old : ∀ u, u < L → ∀ q, evalPureFDAG D' u q = evalPureFDAG D u q :=
    fun u hu q => evalPureFDAG_append_old D extra u hu q
  have h1 : ∀ q, evalPureFDAG D' 1 q = evalStepFwd 0 q := fun q => by
    rw [heval_old 1 (by omega) q, eval_base_in_expDag k 1 (by omega), eval_base_1]
  have h2 : ∀ q, evalPureFDAG D' 2 q = evalStepBwd 0 q := fun q => by
    rw [heval_old 2 (by omega) q, eval_base_in_expDag k 2 (by omega), eval_base_2]
  have h7 : ∀ q, evalPureFDAG D' 7 q = evalPureFDAG ⟨baseExpNodes⟩ 7 q := fun q => by
    rw [heval_old 7 (by omega) q, eval_base_in_expDag k 7 (by omega)]
  have hfk_eq : ∀ q, evalPureFDAG D' fk q = evalPureFDAG D fk q := fun q =>
    heval_old fk hfk q
  have hL0 : ∀ q, evalPureFDAG D' L q = liftCanon1 (evalPureFDAG D fk) q := by
    intro q
    rw [evalPureFDAG]
    have hg : D'.nodes[L]? = some (.lift fk 1) := by
      simpa using get_extra 0 (by omega)
    rw [hg]
    simp only [hfk, ↓reduceDIte, liftCanon1]
    by_cases hs : q.slot < 1
    · simp [hs]
    · simp only [hs, ↓reduceIte, hfk_eq]
  have hL1 : ∀ q, evalPureFDAG D' (L + 1) q = liftCanon1 (evalPureFDAG D fk) (evalStepFwd 0 q) := by
    intro q
    rw [evalPureFDAG]
    have hg : D'.nodes[L + 1]? = some (.cat 1 L) := get_extra 1 (by omega)
    rw [hg]; dsimp only
    rw [dif_pos (by omega : 1 < L + 1 ∧ L < L + 1), h1, hL0]
  have hL2 : ∀ q, evalPureFDAG D' (L + 2) q =
      evalStepBwd 0 (liftCanon1 (evalPureFDAG D fk) (evalStepFwd 0 q)) := by
    intro q
    rw [evalPureFDAG]
    have hg : D'.nodes[L + 2]? = some (.cat (L + 1) 2) := get_extra 2 (by omega)
    rw [hg]; dsimp only
    rw [dif_pos (by omega : L + 1 < L + 2 ∧ 2 < L + 2), hL1, h2]
  have hL3 : ∀ q, evalPureFDAG D' (L + 3) q =
      liftCanon1 (fun q0 => evalStepBwd 0 (liftCanon1 (evalPureFDAG D fk) (evalStepFwd 0 q0))) q := by
    intro q
    rw [evalPureFDAG]
    have hg : D'.nodes[L + 3]? = some (.lift (L + 2) 1) := get_extra 3 (by omega)
    rw [hg]; dsimp only
    rw [dif_pos (by omega : L + 2 < L + 3)]
    conv => rhs; unfold liftCanon1
    by_cases hs : q.slot < 1
    · simp [hs]
    · simp only [hs, ↓reduceIte, hL2]; rfl
  have hL4 : ∀ q, evalPureFDAG D' (L + 4) q =
      evalPureFDAG D fk (evalPureFDAG ⟨baseExpNodes⟩ 7 q) := by
    intro q
    rw [evalPureFDAG]
    have hg : D'.nodes[L + 4]? = some (.cat 7 fk) := get_extra 4 (by omega)
    rw [hg]; dsimp only
    rw [dif_pos (by omega : 7 < L + 4 ∧ fk < L + 4), h7, hfk_eq]
  have hL5 : ∀ q, evalPureFDAG D' (L + 5) q =
      evalPureFDAG D' (L + 3) (evalPureFDAG D fk (evalPureFDAG ⟨baseExpNodes⟩ 7 q)) := by
    intro q
    rw [evalPureFDAG]
    have hg : D'.nodes[L + 5]? = some (.cat (L + 4) (L + 3)) := get_extra 5 (by omega)
    rw [hg]; dsimp only
    rw [dif_pos (by omega : L + 4 < L + 5 ∧ L + 3 < L + 5), hL4]
  change evalPureFDAG D' (expRoot (k + 1)) p = _
  rw [hroot, evalPureFDAG]
  have hg : D'.nodes[L + 6]? = some (.cat (L + 5) 2) := get_extra 6 (by omega)
  rw [hg]; dsimp only
  rw [dif_pos (by omega : L + 5 < L + 6 ∧ 2 < L + 6), hL5, h2, hL3]

/-- Exact support invariant: `buildExpDag k` fixes ALL `slot ≥ 1` AND fixes `⟨0, []⟩`! -/
theorem buildExpDag_fixes_ge1_and_top (k : Nat) :
    (∀ m, 1 ≤ m → ∀ stk hc, evalPureFDAG (buildExpDag k) (expRoot k) ⟨m, stk, hc⟩ = ⟨m, stk, hc⟩) ∧
    evalPureFDAG (buildExpDag k) (expRoot k) ⟨0, [], rfl⟩ = ⟨0, [], rfl⟩ := by
  induction k with
  | zero =>
    constructor
    · intro m _ stk hc; rw [evalPureFDAG]; rfl
    · rw [evalPureFDAG]; rfl
  | succ k ih =>
    rcases ih with ⟨ihGe1, ihTop⟩
    constructor
    · intro m hm stk hc
      rw [eval_buildExpDag_succ k ⟨m, stk, hc⟩]
      rw [eval_w_x0_ge1 m hm stk hc, ihGe1 (m + 1) (by omega) stk hc, liftCanon1_succ]
      dsimp only
      rw [evalStepFwd_gt (by omega : 0 < m), liftCanon1_succ]
      dsimp only
      rw [ihGe1 m hm stk hc]
      dsimp only
      rw [evalStepBwd_gt1 (by omega : 0 + 1 < m + 1)]
      have hsub : m + 1 - 1 = m := by omega
      have hEqm : (⟨(⟨m + 1 - 1, stk, hc⟩ : CanonPoint).slot + 1, stk, hc⟩ : CanonPoint) =
          ⟨m + 1, stk, hc⟩ := CanonPoint.ext (by dsimp only; omega) rfl
      rw [hEqm, evalStepBwd_gt1 (by omega : 0 + 1 < m + 1)]
      exact CanonPoint.ext hsub rfl
    · rw [eval_buildExpDag_succ k ⟨0, [], rfl⟩]
      rw [eval_w_x0_top, ihGe1 1 (Nat.le_refl 1) [] rfl, liftCanon1_succ]
      dsimp only
      have hf0 : evalStepFwd 0 ⟨0, [], rfl⟩ = ⟨1, [], rfl⟩ := by simp [evalStepFwd]
      rw [hf0, liftCanon1_succ]
      dsimp only
      rw [ihTop]
      simp [evalStepBwd]

/-- Binary-branch prefix encodings `encIn` and `encOut` for the `2 ^ k` inputs:
    - `false`: `[false, false] ↦ [false]`  (length delta `-1`)
    - `true`:  `[true] ↦ [true, true]`     (length delta `+1`) -/
def encIn : List Bool → List Bool
  | [] => []
  | false :: rest => false :: false :: encIn rest
  | true :: rest => true :: encIn rest

def encOut : List Bool → List Bool
  | [] => []
  | false :: rest => false :: encOut rest
  | true :: rest => true :: true :: encOut rest

theorem encIn_append (u v : List Bool) : encIn (u ++ v) = encIn u ++ encIn v := by
  induction u with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [encIn, ih]

theorem encOut_append (u v : List Bool) : encOut (u ++ v) = encOut u ++ encOut v := by
  induction u with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [encOut, ih]

/-- **[机证] `eval_buildExpDag_encIn`**: Exact closed-form evaluation of `buildExpDag k` on ALL
    `2 ^ k` bit-vectors `v` (for ANY non-empty canonical remainder `rem`)! -/
theorem eval_buildExpDag_encIn (k : Nat) (v : List Bool) (hv : v.length = k)
    (rem : List Bool) (hcan : stripOnes rem = rem) (hne : rem ≠ []) :
    evalPureFDAG (buildExpDag k) (expRoot k) (mkCanon 0 (encIn v ++ rem)) =
      mkCanon 0 (encOut v ++ rem) := by
  have hcanon_in : ∀ (u : List Bool), stripOnes (encIn u ++ rem) = encIn u ++ rem ∧ (encIn u ++ rem) ≠ [] := by
    intro u
    induction u with
    | nil => exact ⟨hcan, hne⟩
    | cons b t iht =>
      cases b with
      | false =>
        refine ⟨canon_cons_false (canon_cons_false iht.1), by simp [encIn]⟩
      | true =>
        refine ⟨canon_cons_true_of_ne_nil iht.1 iht.2, by simp [encIn]⟩
  have hcanon_out : ∀ (u : List Bool), stripOnes (encOut u ++ rem) = encOut u ++ rem ∧ (encOut u ++ rem) ≠ [] := by
    intro u
    induction u with
    | nil => exact ⟨hcan, hne⟩
    | cons b t iht =>
      cases b with
      | false =>
        refine ⟨canon_cons_false iht.1, by simp [encOut]⟩
      | true =>
        refine ⟨canon_cons_true_of_ne_nil (canon_cons_true_of_ne_nil iht.1 iht.2) (by simp), by simp [encOut]⟩
  induction k generalizing v with
  | zero =>
    cases v with
    | nil => rw [evalPureFDAG]; rfl
    | cons _ _ => simp at hv
  | succ k ih =>
    cases v with
    | nil => simp at hv
    | cons b t =>
      have ht : t.length = k := by simp at hv; exact hv
      rcases buildExpDag_fixes_ge1_and_top k with ⟨hfixGe1, _⟩
      have hih := ih t ht
      have hci_t := hcanon_in t
      have hco_t := hcanon_out t
      have hci_bt := hcanon_in (b :: t)
      have hco_bt := hcanon_out (b :: t)
      have hmkIn_t : mkCanon 0 (encIn t ++ rem) = ⟨0, encIn t ++ rem, hci_t.1⟩ :=
        CanonPoint.ext rfl hci_t.1
      have hmkOut_t : mkCanon 0 (encOut t ++ rem) = ⟨0, encOut t ++ rem, hco_t.1⟩ :=
        CanonPoint.ext rfl hco_t.1
      rw [hmkIn_t, hmkOut_t] at hih
      have hmkIn_bt : mkCanon 0 (encIn (b :: t) ++ rem) = ⟨0, encIn (b :: t) ++ rem, hci_bt.1⟩ :=
        CanonPoint.ext rfl hci_bt.1
      have hmkOut_bt : mkCanon 0 (encOut (b :: t) ++ rem) = ⟨0, encOut (b :: t) ++ rem, hco_bt.1⟩ :=
        CanonPoint.ext rfl hco_bt.1
      rw [hmkIn_bt, hmkOut_bt, eval_buildExpDag_succ k]
      cases b with
      | false =>
        have hwx : evalPureFDAG ⟨baseExpNodes⟩ 7 ⟨0, encIn (false :: t) ++ rem, hci_bt.1⟩ =
            ⟨0, encIn t ++ rem, hci_t.1⟩ :=
          eval_w_x0_false_false (encIn t ++ rem) hci_t.1
        rw [hwx, hih, liftCanon1_zero]
        simp [evalStepBwd, encOut]
      | true =>
        cases hts : encIn t ++ rem with
        | nil => exact absurd hts hci_t.2
        | cons c cs =>
          have hcc : stripOnes (c :: cs) = c :: cs := hts ▸ hci_t.1
          have hwx : evalPureFDAG ⟨baseExpNodes⟩ 7 ⟨0, encIn (true :: t) ++ rem, hci_bt.1⟩ =
              ⟨1, true :: c :: cs, canon_cons_true_of_ne_nil hcc (by intro h; cases h)⟩ := by
            have heqPt : (⟨0, encIn (true :: t) ++ rem, hci_bt.1⟩ : CanonPoint) =
                ⟨0, true :: c :: cs, canon_cons_true_of_ne_nil hcc (by intro h; cases h)⟩ :=
              CanonPoint.ext rfl (by simp [encIn, hts])
            rw [heqPt]
            exact eval_w_x0_true c cs hcc
          rw [hwx, hfixGe1 1 (Nat.le_refl 1), liftCanon1_succ]
          dsimp only
          have hf0 : evalStepFwd 0 ⟨0, true :: c :: cs, canon_cons_true_of_ne_nil hcc (by intro h; cases h)⟩ =
              ⟨1, c :: cs, hcc⟩ := by
            simp [evalStepFwd]
          rw [hf0, liftCanon1_succ]
          dsimp only
          have hih' : evalPureFDAG (buildExpDag k) (expRoot k) ⟨0, c :: cs, hcc⟩ =
              ⟨0, encOut t ++ rem, hco_t.1⟩ := by
            have heqc : (⟨0, c :: cs, hcc⟩ : CanonPoint) = ⟨0, encIn t ++ rem, hci_t.1⟩ :=
              CanonPoint.ext rfl hts.symm
            rw [heqc]
            exact hih
          rw [hih']
          dsimp only
          have hbwd1 : ∀ (s : List Bool) (hc : stripOnes s = s) (hne : s ≠ []),
              evalStepBwd 0 ⟨1, s, hc⟩ = ⟨0, true :: s, canon_cons_true_of_ne_nil hc hne⟩ := by
            intro s hc hne
            cases s with
            | nil => exact absurd rfl hne
            | cons _ _ => simp [evalStepBwd]
          rw [hbwd1 (encOut t ++ rem) hco_t.1 hco_t.2]
          dsimp only
          rw [hbwd1 (true :: (encOut t ++ rem)) (canon_cons_true_of_ne_nil hco_t.1 hco_t.2) (by simp)]
          exact CanonPoint.ext rfl (by simp [encOut])

private theorem dagFlipHeight_base_in_expDag (k u : Nat) (hu : u < 8) :
    dagFlipHeight (buildExpDag k) u = dagFlipHeight ⟨baseExpNodes⟩ u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : u < (buildExpDag k).nodes.length := by
      rw [buildExpDag_linear_size]; omega
    exact (dagFlipHeight_append_old (buildExpDag k) _ u hlt).trans ih

private theorem dagFlipHeight_base_2 : dagFlipHeight ⟨baseExpNodes⟩ 2 = 1 := by
  rw [dagFlipHeight]; rfl

private theorem dagFlipHeight_base_3 : dagFlipHeight ⟨baseExpNodes⟩ 3 = 1 := by
  rw [dagFlipHeight]; rfl

private theorem dagFlipHeight_base_7_pos : 1 ≤ dagFlipHeight ⟨baseExpNodes⟩ 7 := by
  have h5 : 1 ≤ dagFlipHeight ⟨baseExpNodes⟩ 5 := by
    have hg : (⟨baseExpNodes⟩ : PureFDAG).nodes[5]? = some (.cat 4 3) := rfl
    rw [dagFlipHeight, hg]; dsimp only
    rw [dif_pos (by omega : 4 < 5 ∧ 3 < 5), dagFlipHeight_base_3]
    omega
  have h6 : 1 ≤ dagFlipHeight ⟨baseExpNodes⟩ 6 := by
    have hg : (⟨baseExpNodes⟩ : PureFDAG).nodes[6]? = some (.cat 5 2) := rfl
    rw [dagFlipHeight, hg]; dsimp only
    rw [dif_pos (by omega : 5 < 6 ∧ 2 < 6), dagFlipHeight_base_2]
    omega
  have hg7 : (⟨baseExpNodes⟩ : PureFDAG).nodes[7]? = some (.cat 6 1) := rfl
  rw [dagFlipHeight, hg7]; dsimp only
  rw [dif_pos (by omega : 6 < 7 ∧ 1 < 7)]
  omega

/-- Lower bound on DAG polarity-flip height of `buildExpDag k`:
    every layer adds a strict `.bwd` polarity-inversion barrier (`k ≤ dagFlipHeight`). -/
theorem buildExpDag_flipHeight_ge (k : Nat) :
    k ≤ dagFlipHeight (buildExpDag k) (expRoot k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let D := buildExpDag k
    let L := D.nodes.length
    let fk := expRoot k
    let extra := expLayerNodes fk L
    let D' : PureFDAG := ⟨D.nodes ++ extra⟩
    have hL : L = 8 + 7 * k := buildExpDag_linear_size k
    have hfk : fk < L := expRoot_lt_len k
    have hroot : expRoot (k + 1) = L + 6 := expRoot_succ_eq k
    have get_extra : ∀ (j : Nat), j < 7 → D'.nodes[L + j]? = extra[j]? := by
      intro j _
      rw [List.getElem?_append_right (by omega : L ≤ L + j)]
      have hsub : L + j - L = j := by omega
      rw [hsub]
    have hold : ∀ u, u < L → dagFlipHeight D' u = dagFlipHeight D u :=
      fun u hu => dagFlipHeight_append_old D extra u hu
    have h2 : dagFlipHeight D' 2 = 1 := by
      rw [hold 2 (by omega), dagFlipHeight_base_in_expDag k 2 (by omega), dagFlipHeight_base_2]
    have h7_pos : 1 ≤ dagFlipHeight D' 7 := by
      rw [hold 7 (by omega), dagFlipHeight_base_in_expDag k 7 (by omega)]
      exact dagFlipHeight_base_7_pos
    have hL4_eq : dagFlipHeight D' (L + 4) =
        max (dagFlipHeight D' 7) (dagFlipHeight D' fk) +
          if dagFlipHeight D' 7 > 0 ∧ dagFlipHeight D' fk > 0 then 1 else 0 := by
      have hg4 : D'.nodes[L + 4]? = some (.cat 7 fk) := get_extra 4 (by omega)
      rw [dagFlipHeight, hg4]; dsimp only
      rw [dif_pos (by omega : 7 < L + 4 ∧ fk < L + 4)]
    have hL4 : dagFlipHeight D fk ≤ dagFlipHeight D' (L + 4) ∧ 1 ≤ dagFlipHeight D' (L + 4) := by
      rw [hL4_eq, hold fk hfk]
      omega
    have hL5_eq : dagFlipHeight D' (L + 5) =
        max (dagFlipHeight D' (L + 4)) (dagFlipHeight D' (L + 3)) +
          if dagFlipHeight D' (L + 4) > 0 ∧ dagFlipHeight D' (L + 3) > 0 then 1 else 0 := by
      have hg5 : D'.nodes[L + 5]? = some (.cat (L + 4) (L + 3)) := get_extra 5 (by omega)
      rw [dagFlipHeight, hg5]; dsimp only
      rw [dif_pos (by omega : L + 4 < L + 5 ∧ L + 3 < L + 5)]
    have hL5 : dagFlipHeight D fk ≤ dagFlipHeight D' (L + 5) ∧ 1 ≤ dagFlipHeight D' (L + 5) := by
      rw [hL5_eq]
      omega
    have hL6_eq : dagFlipHeight D' (L + 6) =
        max (dagFlipHeight D' (L + 5)) (dagFlipHeight D' 2) +
          if dagFlipHeight D' (L + 5) > 0 ∧ dagFlipHeight D' 2 > 0 then 1 else 0 := by
      have hg6 : D'.nodes[L + 6]? = some (.cat (L + 5) 2) := get_extra 6 (by omega)
      rw [dagFlipHeight, hg6]; dsimp only
      rw [dif_pos (by omega : L + 5 < L + 6 ∧ 2 < L + 6)]
    change k + 1 ≤ dagFlipHeight D' (expRoot (k + 1))
    rw [hroot, hL6_eq, h2]
    have hpos5 : dagFlipHeight D' (L + 5) > 0 ∧ (1 : Nat) > 0 := by omega
    rw [if_pos hpos5]
    dsimp only [D, fk] at hL5
    omega

-- ----------------------------------------------------------------------------
-- Exact Affine DPDA Piece Cover & Constructive `2 ^ k` Lower Bound
-- ----------------------------------------------------------------------------

/-- An affine DPDA piece on slot `0`: `pop ↦ push`. -/
structure AffinePiece where
  pop : List Bool
  push : List Bool
  deriving DecidableEq, Repr

/-- Soundness of an `AffinePiece` for Pure-$F^+$ DAG node `(D, root)` on slot `0`:
    every canonical non-empty continuation `rem` is copied verbatim after rewriting `pop ↦ push`. -/
def ValidAffinePiece (D : PureFDAG) (root : Nat) (p : AffinePiece) : Prop :=
  ∀ (rem : List Bool), stripOnes rem = rem → rem ≠ [] →
    evalPureFDAG D root (mkCanon 0 (p.pop ++ rem)) = mkCanon 0 (p.push ++ rem)

/-- Decidable prefix test on bitstrings. -/
def isPrefixBool : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => (a == b) && isPrefixBool xs ys

theorem isPrefixBool_iff (p w : List Bool) :
    isPrefixBool p w = true ↔ ∃ rest, w = p ++ rest := by
  induction p generalizing w with
  | nil => simp [isPrefixBool]
  | cons a xs ih =>
    cases w with
    | nil => simp [isPrefixBool]
    | cons b ys =>
      simp only [isPrefixBool, Bool.and_eq_true, beq_iff_eq, ih, List.cons_append, List.cons.injEq]
      constructor
      · rintro ⟨rfl, rest, rfl⟩
        exact ⟨rest, rfl, rfl⟩
      · rintro ⟨rest, rfl, rfl⟩
        exact ⟨rfl, rest, rfl⟩

/-- `p` covers `k`-bit input vector `v` iff `p.pop` is a prefix of `encIn v ++ [false]`. -/
def pieceCoversVec (p : AffinePiece) (v : List Bool) : Bool :=
  isPrefixBool p.pop (encIn v ++ [false])

/-- Prefix splitting lemma: if `p` is a prefix of BOTH `u ++ false :: x` and `u ++ true :: y`,
    then `p` MUST be a prefix of `u`! -/
theorem prefix_of_branch_split {p u x y : List Bool}
    (h1 : ∃ r1, u ++ false :: x = p ++ r1)
    (h2 : ∃ r2, u ++ true :: y = p ++ r2) :
    ∃ mid, u = p ++ mid := by
  induction u generalizing p with
  | nil =>
    cases p with
    | nil => exact ⟨[], rfl⟩
    | cons b ps =>
      rcases h1 with ⟨r1, h1⟩
      rcases h2 with ⟨r2, h2⟩
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1 h2
      have : false = true := h1.1.trans h2.1.symm
      cases this
  | cons a rest ih =>
    cases p with
    | nil => exact ⟨a :: rest, rfl⟩
    | cons b ps =>
      rcases h1 with ⟨r1, h1⟩
      rcases h2 with ⟨r2, h2⟩
      simp only [List.cons_append, List.cons.injEq] at h1 h2
      rcases h1 with ⟨rfl, h1'⟩
      rcases h2 with ⟨_, h2'⟩
      rcases ih ⟨r1, h1'⟩ ⟨r2, h2'⟩ with ⟨mid, rfl⟩
      exact ⟨mid, rfl⟩

/-- First-disagreement decomposition for distinct equal-length bit-vectors. -/
theorem first_diff_of_ne_length {v1 v2 : List Bool}
    (hlen : v1.length = v2.length) (hne : v1 ≠ v2) :
    ∃ pref b1 b2 r1 r2,
      b1 ≠ b2 ∧ v1 = pref ++ b1 :: r1 ∧ v2 = pref ++ b2 :: r2 ∧ r1.length = r2.length := by
  induction v1 generalizing v2 with
  | nil =>
    cases v2 with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases v2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      by_cases hxy : x = y
      · subst hxy
        have hxs : xs ≠ ys := fun h => hne (congrArg (x :: ·) h)
        rcases ih hlen hxs with ⟨pref, b1, b2, r1, r2, hdb, h1, h2, hrl⟩
        exact ⟨x :: pref, b1, b2, r1, r2, hdb, by simp [h1], by simp [h2], hrl⟩
      · exact ⟨[], x, y, xs, ys, hxy, rfl, rfl, hlen⟩

/-- **[机证] `no_single_piece_covers_two_vectors`**:
    NO single valid affine DPDA piece of `buildExpDag k` can cover two distinct `k`-bit
    input vectors `v1 ≠ v2`! -/
theorem no_single_piece_covers_two_vectors (k : Nat) (p : AffinePiece)
    (hvalid : ValidAffinePiece (buildExpDag k) (expRoot k) p)
    {v1 v2 : List Bool} (hl1 : v1.length = k) (hl2 : v2.length = k)
    (hc1 : pieceCoversVec p v1 = true) (hc2 : pieceCoversVec p v2 = true) :
    v1 = v2 := by
  by_cases heq : v1 = v2
  · exact heq
  · exfalso
    rcases first_diff_of_ne_length (hl1.trans hl2.symm) heq with
      ⟨pref, b1, b2, r1, r2, hdb, hv1, hv2, hrl⟩
    have hp1 := (isPrefixBool_iff p.pop (encIn v1 ++ [false])).mp hc1
    have hp2 := (isPrefixBool_iff p.pop (encIn v2 ++ [false])).mp hc2
    -- Extract `mid` such that `encIn pref = p.pop ++ mid` regardless of whether `(b1,b2) = (F,T)` or `(T,F)`
    have hpref : ∃ mid, encIn pref = p.pop ++ mid := by
      cases b1 <;> cases b2
      · exact absurd rfl hdb
      · rw [hv1, encIn_append] at hp1
        rw [hv2, encIn_append] at hp2
        simp only [encIn, List.append_assoc, List.cons_append] at hp1 hp2
        exact prefix_of_branch_split hp1 hp2
      · rw [hv1, encIn_append] at hp1
        rw [hv2, encIn_append] at hp2
        simp only [encIn, List.append_assoc, List.cons_append] at hp1 hp2
        exact prefix_of_branch_split hp2 hp1
      · exact absurd rfl hdb
    rcases hpref with ⟨mid, hmid⟩
    -- Construct the twin test vectors `wA = pref ++ false :: r` and `wB = pref ++ true :: r` of length `k`
    let r : List Bool := List.replicate r1.length true
    let wA : List Bool := pref ++ false :: r
    let wB : List Bool := pref ++ true :: r
    have hwA_len : wA.length = k := by
      have h1 : (pref ++ b1 :: r1).length = k := hv1 ▸ hl1
      simp only [wA, r, List.length_append, List.length_cons, List.length_replicate] at h1 ⊢
      exact h1
    have hwB_len : wB.length = k := by
      have h1 : (pref ++ b1 :: r1).length = k := hv1 ▸ hl1
      simp only [wB, r, List.length_append, List.length_cons, List.length_replicate] at h1 ⊢
      exact h1
    let remA : List Bool := mid ++ false :: false :: encIn r ++ [false]
    let remB : List Bool := mid ++ true :: encIn r ++ [false]
    have hcanA : stripOnes remA = remA := by
      have hre : remA = (mid ++ false :: false :: encIn r) ++ [false] := by simp [remA, List.append_assoc]
      rw [hre]; exact stripOnes_append_false _
    have hneA : remA ≠ [] := by
      intro h; have hlen := congrArg List.length h; simp [remA] at hlen
    have hcanB : stripOnes remB = remB := by
      have hre : remB = (mid ++ true :: encIn r) ++ [false] := by simp [remB, List.append_assoc]
      rw [hre]; exact stripOnes_append_false _
    have hneB : remB ≠ [] := by
      intro h; have hlen := congrArg List.length h; simp [remB] at hlen
    -- Evaluate via `ValidAffinePiece` AND via closed-form `eval_buildExpDag_encIn`
    have hValA := hvalid remA hcanA hneA
    have hValB := hvalid remB hcanB hneB
    have hInA : p.pop ++ remA = encIn wA ++ [false] := by
      simp only [remA, wA, encIn_append, encIn, List.append_assoc, List.cons_append]
      rw [← List.append_assoc p.pop mid, ← hmid]
    have hInB : p.pop ++ remB = encIn wB ++ [false] := by
      simp only [remB, wB, encIn_append, encIn, List.append_assoc, List.cons_append]
      rw [← List.append_assoc p.pop mid, ← hmid]
    have hClosedA := eval_buildExpDag_encIn k wA hwA_len [false] rfl (by decide)
    have hClosedB := eval_buildExpDag_encIn k wB hwB_len [false] rfl (by decide)
    rw [hInA] at hValA
    rw [hInB] at hValB
    have hEqA : mkCanon 0 (p.push ++ remA) = mkCanon 0 (encOut wA ++ [false]) :=
      hValA.symm.trans hClosedA
    have hEqB : mkCanon 0 (p.push ++ remB) = mkCanon 0 (encOut wB ++ [false]) :=
      hValB.symm.trans hClosedB
    have hstkA : p.push ++ remA = encOut wA ++ [false] := by
      have h := congrArg CanonPoint.stk hEqA
      simp only [mkCanon] at h
      have hL : p.push ++ remA = (p.push ++ mid ++ false :: false :: encIn r) ++ [false] := by
        simp [remA, List.append_assoc]
      rw [hL, stripOnes_append_false, stripOnes_append_false] at h
      rw [hL]; exact h
    have hstkB : p.push ++ remB = encOut wB ++ [false] := by
      have h := congrArg CanonPoint.stk hEqB
      simp only [mkCanon] at h
      have hL : p.push ++ remB = (p.push ++ mid ++ true :: encIn r) ++ [false] := by
        simp [remB, List.append_assoc]
      rw [hL, stripOnes_append_false, stripOnes_append_false] at h
      rw [hL]; exact h
    have hLenA := congrArg List.length hstkA
    have hLenB := congrArg List.length hstkB
    simp only [remA, remB, wA, wB, encOut_append, encOut,
               List.length_append, List.length_cons, List.length_nil] at hLenA hLenB
    omega

-- ----------------------------------------------------------------------------
-- Constructive `Init`-Only Pigeonhole & Exponential `2 ^ k` Lower Bound
-- ----------------------------------------------------------------------------

/-- All `2 ^ k` distinct Boolean vectors of length `k`. -/
def allBitVecs : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBitVecs k).map (false :: ·) ++ (allBitVecs k).map (true :: ·)

theorem allBitVecs_length (k : Nat) : (allBitVecs k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allBitVecs, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem allBitVecs_mem_length (k : Nat) {v : List Bool} (hv : v ∈ allBitVecs k) :
    v.length = k := by
  induction k generalizing v with
  | zero =>
    simp only [allBitVecs, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv; rfl
  | succ k ih =>
    simp only [allBitVecs, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · simp [ih hu]
    · simp [ih hu]

/-- Constructive `NoDup` predicate on lists. -/
inductive ListNoDup {α : Type} : List α → Prop where
  | nil : ListNoDup []
  | cons {a : α} {xs : List α} : a ∉ xs → ListNoDup xs → ListNoDup (a :: xs)

theorem listNoDup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {xs : List α} (h : ListNoDup xs) : ListNoDup (xs.map f) := by
  induction h with
  | nil => exact ListNoDup.nil
  | cons hnot _ ih =>
    refine ListNoDup.cons ?_ ih
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hnot (hinj _ _ hfy ▸ hy)

theorem listNoDup_append {α : Type} {xs ys : List α}
    (hx : ListNoDup xs) (hy : ListNoDup ys) (hdisj : ∀ x ∈ xs, x ∉ ys) :
    ListNoDup (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | cons hnot _ ih =>
    refine ListNoDup.cons ?_ (ih (fun z hz => hdisj z (List.mem_cons_of_mem _ hz)))
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hnot h1
    · exact hdisj _ (List.mem_cons_self ..) h2

theorem allBitVecs_nodup (k : Nat) : ListNoDup (allBitVecs k) := by
  induction k with
  | zero =>
    exact ListNoDup.cons (by simp) ListNoDup.nil
  | succ k ih =>
    apply listNoDup_append
    · exact listNoDup_map_inj (fun _ _ h => by injection h) ih
    · exact listNoDup_map_inj (fun _ _ h => by injection h) ih
    · intro x hx hy
      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨w, _, heq⟩
      cases heq

theorem listNoDup_filter {α : Type} (p : α → Bool) {xs : List α} (h : ListNoDup xs) :
    ListNoDup (xs.filter p) := by
  induction h with
  | nil => exact ListNoDup.nil
  | @cons a rest hnot _ ih =>
    simp only [List.filter_cons]
    cases hp : p a with
    | false => exact ih
    | true =>
      refine ListNoDup.cons ?_ ih
      intro hmem
      exact hnot (list_mem_filter_mem hmem)

theorem filter_ne_of_not_mem {α : Type} [DecidableEq α] (a : α) (xs : List α)
    (hnot : a ∉ xs) : xs.filter (· != a) = xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have hca : c ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : a ∉ cs := fun h => hnot (List.mem_cons_of_mem c h)
    have hb : (c != a) = true := bne_iff_ne.mpr hca
    simp only [List.filter_cons, hb]
    exact congrArg (c :: ·) (ih hnot')

theorem filter_ne_length_ge_sub_one {α : Type} [DecidableEq α] (a : α) {xs : List α}
    (hnd : ListNoDup xs) :
    xs.length ≤ (xs.filter (· != a)).length + 1 := by
  induction hnd with
  | nil => simp
  | @cons b rest hnot _ ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases hba : b = a
    · subst hba
      simp only [bne_self_eq_false]
      rw [filter_ne_of_not_mem b rest hnot]
      exact Nat.le_refl _
    · have hne : (b != a) = true := bne_iff_ne.mpr hba
      simp only [hne, ↓reduceIte, List.length_cons]
      omega

/-- Constructive pigeonhole lemma for a decidable Boolean covering relation `cov : β → α → Bool`:
    if every `x ∈ xs` (with `ListNoDup xs`) is covered by some `y ∈ ys`, and no single `y ∈ ys`
    covers two distinct elements of `xs`, then `xs.length ≤ ys.length`! -/
theorem constructive_cover_pigeonhole {α β : Type} [DecidableEq α]
    (cov : β → α → Bool) (ys : List β) :
    ∀ (xs : List α), ListNoDup xs →
      (∀ x ∈ xs, ∃ y ∈ ys, cov y x = true) →
      (∀ y ∈ ys, ∀ x1 ∈ xs, ∀ x2 ∈ xs, cov y x1 = true → cov y x2 = true → x1 = x2) →
      xs.length ≤ ys.length := by
  induction ys with
  | nil =>
    intro xs _ hcov _
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ =>
      rcases hcov x (List.mem_cons_self ..) with ⟨y, hy, _⟩
      cases hy
  | cons y ys' ih =>
    intro xs hnd hcov hinj
    -- Check computably whether `y` covers any `x0 ∈ xs`!
    cases hfind : xs.find? (cov y) with
    | none =>
      have hnone : ∀ x ∈ xs, cov y x = false := by
        intro x hx
        cases hcx : cov y x with
        | false => rfl
        | true =>
          have hne := List.find?_eq_none.mp hfind x hx
          rw [hcx] at hne
          exact absurd rfl hne
      have hcov' : ∀ x ∈ xs, ∃ y' ∈ ys', cov y' x = true := by
        intro x hx
        rcases hcov x hx with ⟨y', hy', hcy'⟩
        rcases List.mem_cons.mp hy' with rfl | hmem
        · rw [hnone x hx] at hcy'; cases hcy'
        · exact ⟨y', hmem, hcy'⟩
      have hinj' : ∀ y' ∈ ys', ∀ x1 ∈ xs, ∀ x2 ∈ xs, cov y' x1 = true → cov y' x2 = true → x1 = x2 :=
        fun y' hy' => hinj y' (List.mem_cons_of_mem y hy')
      have hle := ih xs hnd hcov' hinj'
      simp only [List.length_cons]
      omega
    | some x0 =>
      have hx0_mem : x0 ∈ xs := List.mem_of_find?_eq_some hfind
      have hx0_cov : cov y x0 = true := List.find?_some hfind
      let xs' := xs.filter (· != x0)
      have hnd' : ListNoDup xs' := listNoDup_filter (· != x0) hnd
      have hcov' : ∀ x ∈ xs', ∃ y' ∈ ys', cov y' x = true := by
        intro x hx
        have hxm : x ∈ xs := list_mem_filter_mem hx
        have hxne : x ≠ x0 := by
          have hb := (List.mem_filter.mp hx).2
          simpa [bne_iff_ne] using hb
        rcases hcov x hxm with ⟨y', hy', hcy'⟩
        rcases List.mem_cons.mp hy' with rfl | hmem
        · have heq := hinj y' (List.mem_cons_self ..) x hxm x0 hx0_mem hcy' hx0_cov
          exact absurd heq hxne
        · exact ⟨y', hmem, hcy'⟩
      have hinj' : ∀ y' ∈ ys', ∀ x1 ∈ xs', ∀ x2 ∈ xs', cov y' x1 = true → cov y' x2 = true → x1 = x2 :=
        fun y' hy' x1 h1 x2 h2 =>
          hinj y' (List.mem_cons_of_mem y hy') x1 (list_mem_filter_mem h1) x2 (list_mem_filter_mem h2)
      have hle : (xs.filter (· != x0)).length ≤ ys'.length := ih xs' hnd' hcov' hinj'
      have hlen := filter_ne_length_ge_sub_one x0 hnd
      simp only [List.length_cons]
      omega

/-- **[机证] + [证伪] Theorem 3 (`exp_piece_splitting_lower_bound`)**:
    For EVERY `k : Nat`, the concrete Pure-$F^+$ DAG `buildExpDag k`:
      1. Has **strictly linear DAG size** `(buildExpDag k).nodes.length = 8 + 7 * k = O(k)`;
      2. Has **linear polarity-flip nesting depth** `k ≤ dagFlipHeight (buildExpDag k) (expRoot k)`;
      3. **REQUIRES AT LEAST `2 ^ k` DISTINCT VALID AFFINE DPDA PIECES** to cover its `k`-bit
         inputs on slot `0`!
    This formally proves that unbounded alternating polarity flips (`R = Θ(u)`) in the abstract
    Pure-$F^+$ polarized transition system CAN create exponential piece-splitting, pinpointing
    why an additional UTLC structural invariant (such as laminar / bounded bilateral branching
    rank) is strictly necessary beyond raw flip count for unconditional `allAPP` `PolyRAM`. -/
theorem exp_piece_splitting_lower_bound (k : Nat) (pieces : List AffinePiece)
    (hvalid : ∀ p ∈ pieces, ValidAffinePiece (buildExpDag k) (expRoot k) p)
    (hcover : ∀ v : List Bool, v.length = k → ∃ p ∈ pieces, pieceCoversVec p v = true) :
    (buildExpDag k).nodes.length = 8 + 7 * k ∧
    k ≤ dagFlipHeight (buildExpDag k) (expRoot k) ∧
    2 ^ k ≤ pieces.length := by
  refine ⟨buildExpDag_linear_size k, buildExpDag_flipHeight_ge k, ?_⟩
  have hle := constructive_cover_pigeonhole pieceCoversVec pieces (allBitVecs k)
    (allBitVecs_nodup k)
    (fun v hv => hcover v (allBitVecs_mem_length k hv))
    (fun p hp v1 h1 v2 h2 hc1 hc2 =>
      no_single_piece_covers_two_vectors k p (hvalid p hp)
        (allBitVecs_mem_length k h1) (allBitVecs_mem_length k h2) hc1 hc2)
  rw [allBitVecs_length] at hle
  exact hle

end S8S10.PolarityFlipParametricBounds
